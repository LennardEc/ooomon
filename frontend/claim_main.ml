(* claimmon frontend: policy + optional signature + token stream -> verdicts.
   Unverified glue around the verified claim network exported from Isabelle
   (Progress/ClaimExport.thy).  The policy parser, signature checks, log
   readers and the main loop are taken from ooomon's main.ml; what is new is
   the input claim syntax (the granularity ladder) and the claim printer. *)

module M = Claimcore.TimelyMonClaim

let nat n = M.nat_of_integer (Z.of_int n)
let int_of_nat n = Z.to_int (M.integer_of_nat n)

exception Parse of string

(* ------------------------------------------------------------------ *)
(* policy parser: fragment-direct s-expressions (verbatim from ooomon)  *)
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
  let parse_interval () =
    expect "[";
    let l = parse_nat_tok (next ()) in
    expect ",";
    let rt = next () in
    let r =
      if rt = "*" then M.Infinity_enat
      else M.Enat (nat (parse_nat_tok rt))
    in
    expect "]";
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
          let a = parse () in let iv = parse_interval () in let b = parse () in
          M.Until (a, iv, b)
      | "NEGSINCE" ->
          let a = parse () in let iv = parse_interval () in let b = parse () in
          M.NegSince (a, iv, b)
      | "NEGUNTIL" ->
          let a = parse () in let iv = parse_interval () in let b = parse () in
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

let check_name lineno name =
  if Hashtbl.length signature_tbl > 0 then
    match Hashtbl.find_opt signature_tbl name with
    | None ->
        Printf.eprintf "line %d: unknown predicate %s\n%!" lineno name;
        exit 1
    | Some _ -> ()

let check_arity lineno name n =
  if Hashtbl.length signature_tbl > 0 then
    match Hashtbl.find_opt signature_tbl name with
    | None ->
        Printf.eprintf "line %d: unknown predicate %s\n%!" lineno name;
        exit 1
    | Some a when a <> n ->
        Printf.eprintf "line %d: %s expects %d arguments, got %d\n%!"
          lineno name a n;
        exit 1
    | _ -> ()

(* ------------------------------------------------------------------ *)
(* token stream.  Beyond ooomon's three tokens the claim network       *)
(* accepts the finer rungs of the granularity ladder:                  *)
(*   t TP TS              time-stamp                                   *)
(*   v TP NAME A..        event                                        *)
(*   c LO HI              whole time-points [LO,HI) settled            *)
(*   cp LO HI NAME        predicate NAME settled on [LO,HI)            *)
(*   cv LO HI NAME A..    the fact NAME(A..) settled on [LO,HI)        *)
(* A column argument is a value, "_" for any value, or "!v" / "!{a,b}" *)
(* for every value except those.  A NAME position is a predicate, "*"  *)
(* for every predicate, or "!{p,q}" for every predicate except those.  *)
(* Several tokens union, so a region needing many intervals is just    *)
(* several tokens.                                                     *)
(* ------------------------------------------------------------------ *)

let parse_data t =
  let len = String.length t in
  if len >= 2 && t.[0] = '"' && t.[len - 1] = '"' then
    M.EString (String.sub t 1 (len - 2))
  else if String.contains t '.' then
    (match float_of_string t with
     | f -> M.EFloat f
     | exception _ -> M.EString t)
  else
    (match Z.of_string t with
     | z -> M.EInt z
     | exception _ -> M.EString t)

(* a braced or bare list after "!": !3  or  !{1,2,3} *)
let parse_excl body =
  if String.length body >= 2 && body.[0] = '{' && body.[String.length body - 1] = '}'
  then List.map String.trim
         (String.split_on_char ',' (String.sub body 1 (String.length body - 2)))
  else [body]

let parse_cell t =
  if t = "_" then M.CAny
  else if String.length t > 1 && t.[0] = '!' then
    M.CNot (List.map parse_data
              (parse_excl (String.sub t 1 (String.length t - 1))))
  else M.CIs (parse_data t)

(* a name position: NAME, * for any predicate, !{A,B} for all but these *)
let parse_nsel lineno t =
  if t = "*" then M.NAny
  else if String.length t > 1 && t.[0] = '!' then
    M.NNot (parse_excl (String.sub t 1 (String.length t - 1)))
  else (check_name lineno t; M.NIs t)

(* [lo, hi) as a region; an empty range carries no information.  Half-open is
   what a watermark means, since it settles strictly below its value, and it is
   also what ooomon's imported "c" token means. *)
let cadv fs lo hi =
  if hi > lo then [M.GAdv [(fs, M.Region (nat 0, [(nat lo, nat (hi - 1))]))]]
  else []

(* [lo, hi] as a region, which is what a region actually carries: rdenot reads
   an interval pair inclusively.  The tokens a user writes by hand use this. *)
let cadv_in fs lo hi = cadv fs lo (hi + 1)

let parse_line lineno line : M.asel M.gcpin list =
  let parts = String.split_on_char ' ' line |> List.filter (fun s -> s <> "") in
  match parts with
  | [] -> []
  | c :: _ when String.length c > 0 && c.[0] = '#' -> []
  | ["t"; tp; ts] -> [M.GTS (nat (int_of_string tp), nat (int_of_string ts))]
  | ["c"; lo; hi] ->
      cadv (M.GFSel (M.NAny, M.AAny)) (int_of_string lo) (int_of_string hi)
  | ["ct"; lo; hi] ->
      cadv_in (M.GFSel (M.NAny, M.AAny)) (int_of_string lo) (int_of_string hi)
  | ["cp"; lo; hi; name] ->
      cadv_in (M.GFSel (parse_nsel lineno name, M.AAny))
        (int_of_string lo) (int_of_string hi)
  | "cv" :: lo :: hi :: name :: args ->
      (* arity is only checkable when the name position names one predicate *)
      if String.length name > 0 && name.[0] <> '!' && name <> "*" then
        check_arity lineno name (List.length args);
      cadv_in (M.GFSel (parse_nsel lineno name, M.ACell (List.map parse_cell args)))
        (int_of_string lo) (int_of_string hi)
  | "v" :: tp :: name :: args ->
      check_arity lineno name (List.length args);
      [M.GVal (name, nat (int_of_string tp), List.map parse_data args)]
  | _ ->
      Printf.eprintf "line %d: cannot parse: %s\n%!" lineno line;
      exit 1

(* ------------------------------------------------------------------ *)
(* TimelyMon wire format, verbatim from ooomon: "name, tp=N[, ts=N]    *)
(* [, k=v ...]" event lines and "watermark N" time-point watermarks.   *)
(* Watermarks become whole-time-point claims.                          *)
(* ------------------------------------------------------------------ *)

let tm_seen_ts : (int, int) Hashtbl.t = Hashtbl.create 64
let tm_last_wm = ref 0
let tm_max_tp = ref 0

let tm_strip_prefix line =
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

let tm_parse_line lineno line : M.asel M.gcpin list =
  let line = String.trim line in
  if line = "" || line.[0] = '#' || line = ";;" then []
  else match tm_is_watermark line with
    | Some w ->
        if w > !tm_last_wm then begin
          let lo = !tm_last_wm in
          tm_last_wm := w;
          cadv (M.GFSel (M.NAny, M.AAny)) lo w
        end else []
    | None ->
        let body = tm_strip_prefix line in
        let fields = String.split_on_char ',' body |> List.map String.trim in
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
                  let cts =
                    match !ts with
                    | None -> []
                    | Some ts ->
                        (match Hashtbl.find_opt tm_seen_ts tp with
                         | None -> Hashtbl.add tm_seen_ts tp ts;
                                   [M.GTS (nat tp, nat ts)]
                         | Some ts' when ts' = ts -> []
                         | Some ts' ->
                             Printf.eprintf
                               "line %d: tp %d re-stamped %d (was %d)\n%!"
                               lineno tp ts ts';
                             exit 1)
                  in
                  check_arity lineno name (List.length !args);
                  if tp > !tm_max_tp then tm_max_tp := tp;
                  cts @ [M.GVal (name, nat tp, List.rev !args)])
         | _ ->
             Printf.eprintf "line %d: cannot parse: %s\n%!" lineno line; exit 1)

(* ------------------------------------------------------------------ *)
(* output.  Verdicts print as in ooomon; the advance channel carries   *)
(* CLAIMS rather than time-point ranges, so a claim prints one line    *)
(* per stripe: the tuple selector and the time-point region.           *)
(* ------------------------------------------------------------------ *)

let string_of_data = function
  | M.EInt z -> Z.to_string z
  | M.EFloat f -> string_of_float f
  | M.EString s -> "\"" ^ s ^ "\""

let raw_of_data = function
  | M.EInt z -> Z.to_string z
  | M.EFloat f -> string_of_float f
  | M.EString s -> s

let string_of_csel = function
  | M.CAny -> "_"
  | M.CIs d -> string_of_data d
  | M.CNot ds -> "!{" ^ String.concat "," (List.map string_of_data ds) ^ "}"

let string_of_cell g =
  "(" ^ String.concat "," (List.map string_of_csel g) ^ ")"

let string_of_asel = function
  | M.AAny -> "*"
  | M.ACell g -> string_of_cell g
  | M.ANot gs -> "!{" ^ String.concat "," (List.map string_of_cell gs) ^ "}"
  | M.ACellNot (g, gs) ->
      string_of_cell g ^ "\\{" ^ String.concat "," (List.map string_of_cell gs) ^ "}"

let ranges_of_region (M.Region (h, gaps)) =
  let h = int_of_nat h in
  let base = if h > 0 then [(0, h - 1)] else [] in
  base
  @ List.filter_map
      (fun (a, b) ->
        let a = int_of_nat a and b = int_of_nat b in
        if a <= b then Some (a, b) else None)
      gaps

let string_of_ranges rs =
  String.concat " "
    (List.map
       (fun (a, b) ->
         if a = b then string_of_int a else Printf.sprintf "[%d,%d]" a b)
       rs)

let show_claims = ref true
let canon = ref false

let print_output = function
  | M.GoVal (tp, args) ->
      if !canon then
        (match args with
         | [] -> Printf.printf "%d\n" (int_of_nat tp)
         | _ ->
             Printf.printf "%d|%s\n" (int_of_nat tp)
               (String.concat "|" (List.map raw_of_data args)))
      else
        Printf.printf "@%d (%s)\n" (int_of_nat tp)
          (String.concat "," (List.map string_of_data args))
  | M.GoAdv stripes ->
      if !show_claims && not !canon then
        List.iter
          (fun (a, r) ->
            let rs = ranges_of_region r in
            if rs <> [] then
              Printf.printf "!claim %s @ %s\n" (string_of_asel a)
                (string_of_ranges rs))
          stripes

(* ------------------------------------------------------------------ *)
(* main loop (verbatim from ooomon, over the claim network)            *)
(* ------------------------------------------------------------------ *)

let tm_format = ref false

(* In timelymon mode EOF means the stream is over: mirror TimelyMon's EOF flush
   by claiming completion of every time-point seen.  Unverified glue, like the
   parsers: the claim token itself is processed by the proven core. *)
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
              let outs, op' = M.step op tok in
              List.iter print_output outs;
              op')
            op toks
        in
        flush stdout;
        loop op lineno
    | exception End_of_file ->
        if !tm_format then begin
          let hi = !tm_max_tp + 1 in
          if hi > !tm_last_wm then
            List.iter
              (fun tok ->
                let outs, _ = M.step op tok in
                List.iter print_output outs)
              (cadv (M.GFSel (M.NAny, M.AAny)) !tm_last_wm hi);
          flush stdout
        end
  in
  loop (M.a_gbuild_c phi) 1

let () =
  let formula_file = ref "" in
  let log_file = ref "" in
  let sig_file = ref "" in
  let columns_only = ref false in
  let usage = "claimmon -formula FILE [-sig FILE] [-log FILE] [-no-claims]" in
  Arg.parse
    [ ("-formula", Arg.Set_string formula_file, "policy file (fragment s-expression)");
      ("-sig", Arg.Set_string sig_file, "signature file (arity checks)");
      ("-log", Arg.Set_string log_file, "token log file (default: stdin)");
      ("-no-claims", Arg.Clear show_claims, "suppress claims");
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
  if not !canon then
    Printf.printf "# columns: %s\n%!"
      (String.concat " "
         (List.map (fun n -> "x" ^ string_of_int (int_of_nat n)) (M.fv_tra phi)));
  let ic = if !log_file = "" then stdin else open_in !log_file in
  run phi ic
