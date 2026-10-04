(* ooomon frontend: policy + optional signature + token stream -> verdicts.
   Unverified glue around the verified core exported from Isabelle. *)

module M = Ooomon.OOOMon

let nat n = M.nat_of_integer (Z.of_int n)
let int_of_nat n = Z.to_int (M.integer_of_nat n)

exception Parse of string

(* Sum over the policy's intervals of the right bound, or of the left bound
   for an unbounded one: no single interval reaches further, so a time-stamp
   more than this far from every time-stamp of the trace lies outside every
   bounded interval and inside every unbounded one (see [close_trace]). *)
let interval_reach = ref Z.zero

(* the policy has an UNTIL or NEGUNTIL with an unbounded interval: under
   -trace-end its windows never close, and a witness at the sentinel can
   decide them (see [close_trace]); MonPoly rejects such policies *)
let unbounded_until = ref false

(* ------------------------------------------------------------------ *)
(* policy parser: fragment-direct s-expressions                        *)
(* ------------------------------------------------------------------ *)

let tokenize (s : string) : string list =
  let buf = Buffer.create 16 in
  let toks = ref [] in
  let flush_buf () =
    if Buffer.length buf > 0 then begin
      toks := Buffer.contents buf :: !toks; Buffer.clear buf
    end
  in
  String.iter
    (fun c ->
      match c with
      | '(' | ')' | '[' | ']' | ',' ->
          flush_buf (); toks := String.make 1 c :: !toks
      | ' ' | '\t' | '\n' | '\r' -> flush_buf ()
      | _ -> Buffer.add_char buf c)
    s;
  flush_buf ();
  List.rev !toks

let is_int s = match Z.of_string s with _ -> true | exception _ -> false

let parse_formula (toks : string list) : M.tra =
  let rest = ref toks in
  let peek () = match !rest with [] -> raise (Parse "unexpected end") | t :: _ -> t in
  let next () = match !rest with
    | [] -> raise (Parse "unexpected end")
    | t :: ts -> rest := ts; t
  in
  let expect t =
    let u = next () in
    if u <> t then raise (Parse (Printf.sprintf "expected %s, got %s" t u))
  in
  let parse_nat_tok t =
    match int_of_string t with
    | n when n >= 0 -> n
    | _ -> raise (Parse ("expected a natural number, got " ^ t))
    | exception _ -> raise (Parse ("expected a natural number, got " ^ t))
  in
  let parse_term t =
    let len = String.length t in
    if len > 1 && t.[0] = 'x' && is_int (String.sub t 1 (len - 1)) then
      M.Var (nat (int_of_string (String.sub t 1 (len - 1))))
    else if len >= 2 && t.[0] = '"' && t.[len - 1] = '"' then
      M.Const (M.EString (String.sub t 1 (len - 2)))
    else if String.contains t '.' then
      (match float_of_string t with
       | f -> M.Const (M.EFloat f)
       | exception _ -> raise (Parse ("bad term: " ^ t)))
    else
      (match Z.of_string t with
       | z -> M.Const (M.EInt z)
       | exception _ -> raise (Parse ("bad term: " ^ t)))
  in
  let parse_interval ?(until = false) () =
    expect "[";
    let l = parse_nat_tok (next ()) in
    expect ",";
    let rt = next () in
    let r =
      if rt = "*" then M.Infinity_enat
      else M.Enat (nat (parse_nat_tok rt))
    in
    expect "]";
    interval_reach :=
      Z.add !interval_reach (Z.of_int (if rt = "*" then l else parse_nat_tok rt));
    if until && rt = "*" then unbounded_until := true;
    M.interval (nat l) r
  in
  let rec parse () =
    expect "(";
    let kw = String.uppercase_ascii (next ()) in
    let res =
      match kw with
      | "PRED" ->
          let name = next () in
          let args = ref [] in
          while peek () <> ")" do args := parse_term (next ()) :: !args done;
          M.Pred (name, List.rev !args)
      | "EQ" ->
          let t1 = parse_term (next ()) in
          let t2 = parse_term (next ()) in
          M.Equality (t1, t2)
      | "FILTEREQ" ->
          let a = parse () in
          let neg = bool_of_string (String.lowercase_ascii (next ())) in
          let t1 = parse_term (next ()) in
          let t2 = parse_term (next ()) in
          M.FilterEq (a, neg, t1, t2)
      | "EXTENDEQ" ->
          let a = parse () in
          let x = parse_nat_tok (next ()) in
          let t = parse_term (next ()) in
          M.ExtendEq (a, nat x, t)
      | "EXISTS" -> M.Exists (parse ())
      | "UNION" -> let a = parse () in let b = parse () in M.Union (a, b)
      | "JOIN" -> let a = parse () in let b = parse () in M.Join (a, b)
      | "ANTIJOIN" -> let a = parse () in let b = parse () in M.AntiJoin (a, b)
      | "PREV" -> let iv = parse_interval () in let b = parse () in M.Prev (iv, b)
      | "NEXT" -> let iv = parse_interval () in let b = parse () in M.Next (iv, b)
      | "SINCE" ->
          let a = parse () in let iv = parse_interval () in let b = parse () in
          M.Since (a, iv, b)
      | "UNTIL" ->
          let a = parse () in let iv = parse_interval ~until:true () in
          let b = parse () in
          M.Until (a, iv, b)
      | "NEGSINCE" ->
          let a = parse () in let iv = parse_interval () in let b = parse () in
          M.NegSince (a, iv, b)
      | "NEGUNTIL" ->
          let a = parse () in let iv = parse_interval ~until:true () in
          let b = parse () in
          M.NegUntil (a, iv, b)
      | _ -> raise (Parse ("unknown operator: " ^ kw))
    in
    expect ")";
    res
  in
  let phi = parse () in
  (match !rest with
   | [] -> ()
   | t :: _ -> raise (Parse ("trailing input: " ^ t)));
  phi

(* ------------------------------------------------------------------ *)
(* optional signature: name(arity check only)                          *)
(* ------------------------------------------------------------------ *)

let signature_tbl : (string, int) Hashtbl.t = Hashtbl.create 16

let parse_signature file =
  let ic = open_in file in
  (try
     while true do
       let line = String.trim (input_line ic) in
       if line <> "" && line.[0] <> '#' then begin
         match String.index_opt line '(' with
         | None -> failwith ("bad signature line: " ^ line)
         | Some i ->
             let name = String.trim (String.sub line 0 i) in
             let rest = String.sub line (i + 1) (String.length line - i - 1) in
             let rest =
               match String.index_opt rest ')' with
               | Some j -> String.sub rest 0 j
               | None -> failwith ("bad signature line: " ^ line)
             in
             let arity =
               if String.trim rest = "" then 0
               else List.length (String.split_on_char ',' rest)
             in
             Hashtbl.replace signature_tbl name arity
       end
     done
   with End_of_file -> ());
  close_in ic

(* ------------------------------------------------------------------ *)
(* token stream: "t TP TS" | "v TP NAME ARG.." | "c LO HI"             *)
(* ------------------------------------------------------------------ *)

let parse_data t =
  let len = String.length t in
  if len >= 2 && ((t.[0] = '"' && t.[len - 1] = '"') || (t.[0] = '\'' && t.[len - 1] = '\'')) then
    M.EString (String.sub t 1 (len - 2))
  else if String.contains t '.' then
    (match float_of_string t with
     | f -> M.EFloat f
     | exception _ -> M.EString t)
  else
    (match Z.of_string t with
     | z -> M.EInt z
     | exception _ -> M.EString t)

let parse_line lineno line : M.event_data M.pinput list =
  let parts = String.split_on_char ' ' line |> List.filter (fun s -> s <> "") in
  match parts with
  | [] -> []
  | c :: _ when String.length c > 0 && c.[0] = '#' -> []
  | ["t"; tp; ts] -> [M.PTS (nat (int_of_string tp), nat (int_of_string ts))]
  | ["c"; lo; hi] -> [M.PCmp (nat (int_of_string lo), nat (int_of_string hi))]
  | "v" :: tp :: name :: args ->
      (if Hashtbl.length signature_tbl > 0 then
         match Hashtbl.find_opt signature_tbl name with
         | None ->
             Printf.eprintf "line %d: unknown predicate %s\n%!" lineno name;
             exit 1
         | Some a when a <> List.length args ->
             Printf.eprintf "line %d: %s expects %d arguments, got %d\n%!"
               lineno name a (List.length args);
             exit 1
         | _ -> ());
      [M.PVal (name, nat (int_of_string tp), List.map parse_data args)]
  | _ ->
      Printf.eprintf "line %d: cannot parse: %s\n%!" lineno line;
      exit 1

(* ------------------------------------------------------------------ *)
(* output                                                              *)
(* ------------------------------------------------------------------ *)

(* ------------------------------------------------------------------ *)
(* TimelyMon wire format: "name, tp=N[, ts=N][, k=v ...]" event lines  *)
(* and "watermark N" time-point watermarks (optional "12'" step prefix *)
(* and ">" "<" decorations).  Watermarks become prefix claims; the ts  *)
(* of a time-point is emitted once and checked for consistency.        *)
(* ------------------------------------------------------------------ *)

let tm_seen_ts : (int, int) Hashtbl.t = Hashtbl.create 64
let tm_last_wm = ref 0
let tm_max_tp = ref 0

let tm_strip_prefix line =
  (* optional "NNN'" step-counter prefix *)
  match String.index_opt line '\'' with
  | Some i when i > 0 &&
      (let ok = ref true in
       String.iteri (fun j c -> if j < i && not ('0' <= c && c <= '9') then ok := false) line;
       !ok) ->
      String.sub line (i + 1) (String.length line - i - 1)
  | _ -> line

let tm_is_watermark line =
  let l = String.trim (tm_strip_prefix line) in
  let l = if String.length l > 0 && l.[0] = '>' then String.trim (String.sub l 1 (String.length l - 1)) else l in
  let lower = String.lowercase_ascii l in
  if String.length lower >= 9 && String.sub lower 0 9 = "watermark" then
    let rest = String.trim (String.sub l 9 (String.length l - 9)) in
    let rest =
      if String.length rest > 0 && rest.[String.length rest - 1] = '<'
      then String.trim (String.sub rest 0 (String.length rest - 1))
      else rest
    in
    (match int_of_string rest with
     | n -> Some (max n 0)
     | exception _ -> None)
  else None

let tm_is_elapsed line =
  (* ">ELAPSED tp @ ts<": TimelyMon's native point-completeness claim.  The
     ts is the claimed time-point's timestamp (a valid stream carries every
     tp's ts, empty time-points included). *)
  let l = String.trim (tm_strip_prefix line) in
  let l = if String.length l > 0 && l.[0] = '>' then String.trim (String.sub l 1 (String.length l - 1)) else l in
  let l =
    if String.length l > 0 && l.[String.length l - 1] = '<'
    then String.trim (String.sub l 0 (String.length l - 1))
    else l
  in
  let lower = String.lowercase_ascii l in
  if String.length lower >= 7 && String.sub lower 0 7 = "elapsed" then
    let rest = String.trim (String.sub l 7 (String.length l - 7)) in
    match String.index_opt rest '@' with
    | Some i ->
        let tp = String.trim (String.sub rest 0 i) in
        let ts = String.trim (String.sub rest (i + 1) (String.length rest - i - 1)) in
        (match (int_of_string tp, int_of_string ts) with
         | tp, ts -> Some (max tp 0, max ts 0)
         | exception _ -> None)
    | None -> None
  else None

(* Splits "name, k=v, ..." at the commas outside quoted values, with
   TimelyMon's value grammar: a value opening with '"' runs to the next '"',
   one opening with '\'' closes at a '\'' followed by spaces and a comma or
   the end, a bare value runs to the next comma.  Real logs carry commas
   inside quoted values (Wikimedia page titles, for one). *)
let tm_split_fields s =
  let n = String.length s in
  let fields = ref [] and start = ref 0 in
  let in_dq = ref false and in_sq = ref false and value_start = ref false in
  for i = 0 to n - 1 do
    let c = s.[i] in
    if !in_dq then (if c = '"' then in_dq := false)
    else if !in_sq then begin
      if c = '\'' then begin
        let j = ref (i + 1) in
        while !j < n && s.[!j] = ' ' do incr j done;
        if !j >= n || s.[!j] = ',' then in_sq := false
      end
    end else
      match c with
      | ',' ->
          fields := String.sub s !start (i - !start) :: !fields;
          start := i + 1;
          value_start := false
      | '=' -> value_start := true
      | ' ' -> ()
      | '"' when !value_start -> in_dq := true; value_start := false
      | '\'' when !value_start -> in_sq := true; value_start := false
      | _ -> value_start := false
  done;
  List.rev (String.sub s !start (n - !start) :: !fields)

let tm_parse_line lineno line : M.event_data M.pinput list =
  let line = String.trim line in
  if line = "" || line.[0] = '#' || line = ";;" then []
  else match tm_is_elapsed line with
  | Some (tp, ts) ->
      let pts =
        match Hashtbl.find_opt tm_seen_ts tp with
        | None -> Hashtbl.add tm_seen_ts tp ts;
                  [M.PTS (nat tp, nat ts)]
        | Some ts' when ts' = ts -> []
        | Some ts' ->
            Printf.eprintf "line %d: tp %d claim re-stamped %d (was %d)\n%!"
              lineno tp ts ts';
            exit 1
      in
      if tp > !tm_max_tp then tm_max_tp := tp;
      pts @ [M.PCmp (nat tp, nat (tp + 1))]
  | None ->
  match tm_is_watermark line with
    | Some w ->
        if w > !tm_last_wm then begin
          let lo = !tm_last_wm in
          tm_last_wm := w;
          [M.PCmp (nat lo, nat w)]
        end else []
    | None ->
        let body = tm_strip_prefix line in
        let fields = tm_split_fields body |> List.map String.trim in
        (match fields with
         | name :: rest when name <> "" ->
             let tp = ref None and ts = ref None and args = ref [] in
             List.iter
               (fun f ->
                 match String.index_opt f '=' with
                 | None ->
                     Printf.eprintf "line %d: bad field %s\n%!" lineno f; exit 1
                 | Some i ->
                     let k = String.trim (String.sub f 0 i) in
                     let v = String.trim (String.sub f (i + 1) (String.length f - i - 1)) in
                     (match k with
                      | "tp" -> tp := Some (int_of_string v)
                      | "ts" -> ts := Some (int_of_string v)
                      | _ -> args := parse_data v :: !args))
               rest;
             (match !tp with
              | None ->
                  Printf.eprintf "line %d: event without tp\n%!" lineno; exit 1
              | Some tp ->
                  let pts =
                    match !ts with
                    | None -> []
                    | Some ts ->
                        (match Hashtbl.find_opt tm_seen_ts tp with
                         | None -> Hashtbl.add tm_seen_ts tp ts;
                                   [M.PTS (nat tp, nat ts)]
                         | Some ts' when ts' = ts -> []
                         | Some ts' ->
                             Printf.eprintf
                               "line %d: tp %d re-stamped %d (was %d)\n%!"
                               lineno tp ts ts';
                             exit 1)
                  in
                  (if Hashtbl.length signature_tbl > 0 then
                     match Hashtbl.find_opt signature_tbl name with
                     | None ->
                         Printf.eprintf "line %d: unknown predicate %s\n%!" lineno name;
                         exit 1
                     | Some a when a <> List.length !args ->
                         Printf.eprintf "line %d: %s expects %d arguments, got %d\n%!"
                           lineno name a (List.length !args);
                         exit 1
                     | _ -> ());
                  if tp > !tm_max_tp then tm_max_tp := tp;
                  pts @ [M.PVal (name, nat tp, List.rev !args)])
         | _ ->
             Printf.eprintf "line %d: cannot parse: %s\n%!" lineno line; exit 1)

(* ------------------------------------------------------------------ *)
(* output                                                              *)
(* ------------------------------------------------------------------ *)

let string_of_data = function
  | M.EInt z -> Z.to_string z
  | M.EFloat f -> string_of_float f
  | M.EString s -> "\"" ^ s ^ "\""

let raw_of_data = function
  | M.EInt z -> Z.to_string z
  | M.EFloat f -> string_of_float f
  | M.EString s -> s

let show_claims = ref true
let canon = ref false
let ack = ref false

let print_output = function
  | M.OVal (tp, args) ->
      if !canon then
        (match args with
         | [] -> Printf.printf "%d\n" (int_of_nat tp)
         | _ ->
             Printf.printf "%d|%s\n" (int_of_nat tp)
               (String.concat "|" (List.map raw_of_data args)))
      else
        Printf.printf "@%d (%s)\n" (int_of_nat tp)
          (String.concat "," (List.map string_of_data args))
  | M.OCmp (lo, hi) ->
      if !show_claims && not !canon then begin
        let lo = int_of_nat lo and hi = int_of_nat hi in
        if hi = lo + 1 then Printf.printf "!complete %d\n" lo
        else if hi > lo then Printf.printf "!complete [%d,%d]\n" lo (hi - 1)
        (* an empty claim [lo,lo) carries no information; print nothing *)
      end

(* ------------------------------------------------------------------ *)
(* source guard                                                        *)
(* ------------------------------------------------------------------ *)

(* A completion claim promises that its time-points receive no further
   events, and the proven core is correct only for inputs that keep that
   promise.  A fact arriving at an already completed time-point breaks it
   (a grace period that was too short, say), so the unverified glue drops it
   before the core and counts it, as TimelyMon's source guard does.
   Completed = every tp below [cmp_below], plus the points and the wider
   ranges claimed above it, absorbed into the prefix as it reaches them. *)
let cmp_below = ref 0
let cmp_points : (int, unit) Hashtbl.t = Hashtbl.create 1024
let cmp_ranges = ref []
let late_dropped = ref 0

let rec absorb () =
  if Hashtbl.mem cmp_points !cmp_below then begin
    Hashtbl.remove cmp_points !cmp_below;
    incr cmp_below;
    absorb ()
  end else
    match List.find_opt (fun (lo, hi) -> lo <= !cmp_below && !cmp_below < hi) !cmp_ranges with
    | Some (_, hi) -> cmp_below := hi; absorb ()
    | None -> ()

let note_completion lo hi =
  if hi > lo then begin
    if lo <= !cmp_below then (if hi > !cmp_below then cmp_below := hi)
    else if hi = lo + 1 then Hashtbl.replace cmp_points lo ()
    else cmp_ranges := (lo, hi) :: !cmp_ranges;
    absorb ();
    cmp_ranges := List.filter (fun (_, hi) -> hi > !cmp_below) !cmp_ranges
  end

let completed tp =
  tp < !cmp_below || Hashtbl.mem cmp_points tp
  || List.exists (fun (lo, hi) -> lo <= tp && tp < hi) !cmp_ranges

(* ------------------------------------------------------------------ *)
(* -trace-end: the end of the input is the end of the trace            *)
(* ------------------------------------------------------------------ *)

(* By default the input is a prefix of an infinite trace: a window of a
   future operator that reaches past the last time-stamp stays open, and the
   verdicts that depend on it are never given.  With -trace-end the end of
   the input ends the trace, as for MonPoly (whose end of log is an empty
   time-point at time-stamp infinity) and TimelyMon.  At EOF the glue claims
   every time-point of the input complete and appends ONE sentinel
   time-point s = last + 1 without events, dated

     ts(s) = (largest time-stamp of the input) + interval_reach + 1

   and claimed complete.  These are ordinary input tokens processed by the
   proven core, so its guarantee (every verdict holds on every trace
   consistent with the input) covers the extended input.  No interval bound
   exceeds interval_reach and ts(s) - ts(i) > interval_reach for every dated
   real time-point i, so for every interval of the policy the sentinel sits
   where time-stamp infinity would:
   - outside every bounded interval, past or future, of every dated real
     time-point.  A bounded window of a real time-point holds only real
     time-points, all complete, and is decided as on the finite trace.
     Subformulas evaluated AT the sentinel (a negation, true on its empty
     database) never reach a real verdict through a bounded window, at any
     nesting depth: each step from a real time-point either stays among the
     real time-points or crosses to the sentinel, outside every bounded
     interval;
   - inside every unbounded interval [a,*].  Such a window also holds the
     time-points after the sentinel, which the input never dates or claims,
     so a verdict that needs the whole window (UNTIL or NEGUNTIL false at a
     real time-point) stays open.  A verdict that a witness AT the sentinel
     decides IS given: it holds on the trace followed by one empty
     time-point, MonPoly's convention (MonPoly rejects unbounded UNTIL and
     EVENTUALLY, not NEXT);
   - NEXT [a,b] at the last real time-point is false (the gap to the
     sentinel exceeds b: the strong next of a finite trace); NEXT [a,*]
     there reads its operand at the empty sentinel, as MonPoly does;
   - a past window AT the sentinel reaches a real time-point only when it
     is unbounded.
   Time-stamp ties: ts(s) lies strictly above every time-stamp, so even a
   [0,0] window of the last time-point excludes the sentinel; ties among
   real time-points are untouched.
   The sentinel and everything at or above it is fiction: no verdict or
   claim there is printed.  A verdict at a time-point the input has not
   named yet (PREV [0,*] at last + 1, decided once last completes) is held
   back until the input names that time-point, and dropped at EOF, when it
   lies at or beyond the sentinel.  Events, time-stamps and completion
   claims name time-points (a watermark n names all below n), so the trace
   is [0, s).  Empty input names nothing: nothing is appended or printed.
   Point claims (ELAPSED) date every time-point they complete; watermarks
   date nothing, so under watermarks a time-point without events stays
   undated.  Its time-stamp is then only known to lie between its dated
   neighbours (for a trailing one: between the last dated time-point and
   the sentinel), and its windows are decided only when every such
   time-stamp gives the same verdict.  Both input formats, stdin or -log. *)
let trace_end = ref false
let named_hi = ref 0             (* 1 + highest time-point the input named *)
let max_ts = ref Z.zero          (* largest time-stamp the input carried *)
let held : M.event_data M.output list ref = ref []   (* newest first *)

let rec emit out =
  if not !trace_end then print_output out
  else
    match out with
    | M.OVal (tp, _) ->
        if int_of_nat tp < !named_hi then print_output out
        else held := out :: !held
    | M.OCmp (lo, hi) ->
        let lo' = int_of_nat lo and hi' = int_of_nat hi in
        let cut = max lo' (min hi' !named_hi) in
        if cut > lo' then print_output (M.OCmp (lo, nat cut));
        if hi' > cut then held := M.OCmp (nat cut, hi) :: !held

and name_below n =
  if n > !named_hi then begin
    named_hi := n;
    let pending = List.rev !held in
    held := [];
    List.iter emit pending
  end

let note_token = function
  | M.PVal (_, tp, _) -> name_below (int_of_nat tp + 1)
  | M.PTS (tp, ts) ->
      let ts = M.integer_of_nat ts in
      if Z.gt ts !max_ts then max_ts := ts;
      name_below (int_of_nat tp + 1)
  | M.PCmp (lo, hi) ->
      if int_of_nat hi > int_of_nat lo then name_below (int_of_nat hi)

let close_trace op =
  let s = !named_hi in
  if s > 0 then begin
    let ts = Z.add (Z.add !max_ts !interval_reach) Z.one in
    let toks =
      (if !cmp_below < s then [M.PCmp (nat !cmp_below, nat s)] else [])
      @ [M.PTS (nat s, M.nat_of_integer ts); M.PCmp (nat s, nat (s + 1))]
    in
    ignore
      (List.fold_left
         (fun op tok -> let outs, op' = M.step op tok in List.iter emit outs; op')
         op toks)
  end;
  held := [];
  flush stdout

(* ------------------------------------------------------------------ *)
(* main loop                                                           *)
(* ------------------------------------------------------------------ *)

let tm_format = ref false

(* In timelymon mode EOF means the stream is over: mirror TimelyMon's EOF flush
   by claiming completion of every time-point seen.  Unverified glue, like the
   parsers: the claim token itself is processed by the proven core.  With
   -trace-end, [close_trace] then appends the sentinel (both formats). *)
let run phi ic =
  let rec loop op lineno =
    match input_line ic with
    | line ->
        let toks =
          if !tm_format then tm_parse_line lineno line
          else parse_line lineno line
        in
        let op =
          List.fold_left
            (fun op tok ->
              match tok with
              | M.PVal (_, tp, _) when completed (int_of_nat tp) ->
                  incr late_dropped;
                  if !late_dropped <= 20 then
                    Printf.eprintf "warning: line %d: fact at completed tp %d dropped\n%!"
                      lineno (int_of_nat tp);
                  op
              | _ ->
                  (match tok with
                   | M.PCmp (lo, hi) -> note_completion (int_of_nat lo) (int_of_nat hi)
                   | _ -> ());
                  if !trace_end then note_token tok;
                  let outs, op' = M.step op tok in
                  List.iter emit outs;
                  op')
            op toks
        in
        if !ack then Printf.printf "Event count %d\n" lineno;
        flush stdout;
        loop op (lineno + 1)
    | exception End_of_file ->
        if !late_dropped > 0 then
          Printf.eprintf "source guard: %d late fact(s) dropped\n%!" !late_dropped;
        let op =
          if !tm_format then begin
            let hi = !tm_max_tp + 1 in
            if hi > !tm_last_wm then begin
              note_completion !tm_last_wm hi;
              let outs, op' = M.step op (M.PCmp (nat !tm_last_wm, nat hi)) in
              List.iter emit outs;
              flush stdout;
              op'
            end else op
          end else op
        in
        if !trace_end then close_trace op
  in
  loop (M.build phi) 1

let () =
  let formula_file = ref "" in
  let log_file = ref "" in
  let sig_file = ref "" in
  let columns_only = ref false in
  let usage =
    "ooomon -formula FILE [-sig FILE] [-log FILE] [-no-claims] [-trace-end]" in
  Arg.parse
    [ ("-formula", Arg.Set_string formula_file, "policy file (fragment s-expression)");
      ("-sig", Arg.Set_string sig_file, "signature file (arity checks)");
      ("-log", Arg.Set_string log_file, "token log file (default: stdin)");
      ("-no-claims", Arg.Clear show_claims, "suppress completion claims");
      ("-ack", Arg.Set ack,
       "acknowledge every input line (Event count N) for lockstep drivers");
      ("-trace-end", Arg.Set trace_end,
       "end of input ends the trace: decide windows reaching past the last \
        time-stamp as on the finite trace (sentinel time-point, never printed)");
      ("-format", Arg.String (fun s ->
           match s with
           | "timelymon" -> tm_format := true
           | "native" -> tm_format := false
           | _ -> raise (Arg.Bad ("unknown format: " ^ s))),
       "input format: native (default) or timelymon");
      ("-canon", Arg.Set canon,
       "canonical verdict output (tp|v1|v2..., no claims, no header)");
      ("-columns", Arg.Set columns_only,
       "print the output column order (the # columns header) and exit") ]
    (fun a -> raise (Arg.Bad ("unexpected argument: " ^ a)))
    usage;
  if !formula_file = "" then begin
    prerr_endline usage; exit 2
  end;
  let text =
    let ic = open_in !formula_file in
    let n = in_channel_length ic in
    let s = really_input_string ic n in
    close_in ic; s
  in
  let phi =
    try parse_formula (tokenize text)
    with Parse m -> Printf.eprintf "policy parse error: %s\n%!" m; exit 2
  in
  if not (M.wf_tra phi) then begin
    prerr_endline
      "policy rejected: not in the well-formed fragment (wf_tra), \
       the correctness theorems do not cover it";
    exit 2
  end;
  if !sig_file <> "" then parse_signature !sig_file;
  if !columns_only then begin
    Printf.printf "# columns: %s\n%!"
      (String.concat " "
         (List.map (fun n -> "x" ^ string_of_int (int_of_nat n)) (M.fv_tra phi)));
    exit 0
  end;
  if !trace_end && !unbounded_until then
    prerr_endline
      "warning: -trace-end: the policy has an UNTIL with an unbounded \
       interval; such windows never close, and a witness at the sentinel \
       decides them as on the trace followed by one empty time-point";
  if not !canon then
    Printf.printf "# columns: %s\n%!"
      (String.concat " "
         (List.map (fun n -> "x" ^ string_of_int (int_of_nat n)) (M.fv_tra phi)));
  let ic = if !log_file = "" then stdin else open_in !log_file in
  run phi ic
