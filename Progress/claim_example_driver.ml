open Timelymon_example.TimelyMonExample

let show_ed = function
  | EInt z -> Z.to_string z
  | EFloat f -> string_of_float f
  | EString s -> "\"" ^ s ^ "\""

let () =
  print_endline "verdicts of  P(x) AND NOT Q(x):";
  List.iter
    (fun (tp, tup) ->
       Printf.printf "  tp %s  ->  x = %s\n"
         (Z.to_string (integer_of_nat tp))
         (String.concat ", " (List.map show_ed tup)))
    ex_run
