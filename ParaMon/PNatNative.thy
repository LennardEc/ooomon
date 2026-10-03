theory PNatNative
  imports "HOL-Library.Code_Target_Nat"
begin

section \<open>Natural numbers as native checked OCaml integers (decision D31)\<close>

text \<open>A printing-only setup, in the manner of the Native Word library: the type @{typ nat} is
  printed as the OCaml type \<open>int\<close>, and its primitive operations as the functions of the module
  \<open>NatNative\<close> below.  Nothing here is proved; the printed constants are part of the trusted base.

  The obligation each printed constant carries: on arguments and results in [0, 2^62) it computes
  what the HOL constant computes, and when the HOL result is 2^62 or more it raises the OCaml
  exception \<open>NatNative.Overflow\<close> instead of returning.  The program is therefore fail-stop: every
  output it prints before the exception is the output of the proven program.

  Only @{typ nat} changes.  @{typ integer}, which carries integer event data, stays the Zarith
  type, and the conversions between the two are checked.  This theory is imported only by an
  export theory, never by a proof.\<close>

code_printing
  code_module "NatNative" \<rightharpoonup> (OCaml) \<open>module NatNative : sig
  exception Overflow
  val of_z : Z.t -> int
  val to_z : int -> Z.t
  val suc : int -> int
  val add : int -> int -> int
  val sub : int -> int -> int
  val mul : int -> int -> int
  val div : int -> int -> int
  val md : int -> int -> int
  val divmod : int -> int -> int * int
  val eq : int -> int -> bool
  val le : int -> int -> bool
  val lt : int -> int -> bool
end = struct

exception Overflow;;

(* HOL Nat clamps a negative integer to 0; beyond max_int = 2^62 - 1 we stop. *)
let of_z z = if Z.sign z <= 0 then 0 else if Z.fits_int z then Z.to_int z else raise Overflow;;

let to_z (n : int) = Z.of_int n;;

let suc (n : int) = if n = max_int then raise Overflow else n + 1;;

(* both arguments lie in [0, max_int], so a wrapped sum is negative *)
let add (m : int) (n : int) = let s = m + n in if s < 0 then raise Overflow else s;;

let sub (m : int) (n : int) = if m <= n then 0 else m - n;;

let mul (m : int) (n : int) = if m <> 0 && n > max_int / m then raise Overflow else m * n;;

let div (m : int) (n : int) = if n = 0 then 0 else m / n;;

let md (m : int) (n : int) = if n = 0 then m else m mod n;;

let divmod (m : int) (n : int) = if n = 0 then (0, m) else (m / n, m mod n);;

let eq (m : int) (n : int) = m = n;;

let le (m : int) (n : int) = m <= n;;

let lt (m : int) (n : int) = m < n;;

end;; (*struct NatNative*)\<close>
| type_constructor nat \<rightharpoonup> (OCaml) "int"
| constant "Code_Target_Nat.Nat" \<rightharpoonup> (OCaml) "NatNative.of'_z"
| constant "Code_Numeral.nat_of_integer" \<rightharpoonup> (OCaml) "NatNative.of'_z"
| constant "Code_Numeral.integer_of_nat" \<rightharpoonup> (OCaml) "NatNative.to'_z"
| constant "0 :: nat" \<rightharpoonup> (OCaml) "0"
| constant "1 :: nat" \<rightharpoonup> (OCaml) "1"
| constant "Suc" \<rightharpoonup> (OCaml) "NatNative.suc"
| constant "(+) :: nat \<Rightarrow> nat \<Rightarrow> nat" \<rightharpoonup> (OCaml) "NatNative.add"
| constant "(-) :: nat \<Rightarrow> nat \<Rightarrow> nat" \<rightharpoonup> (OCaml) "NatNative.sub"
| constant "(*) :: nat \<Rightarrow> nat \<Rightarrow> nat" \<rightharpoonup> (OCaml) "NatNative.mul"
| constant "(div) :: nat \<Rightarrow> nat \<Rightarrow> nat" \<rightharpoonup> (OCaml) "NatNative.div"
| constant "(mod) :: nat \<Rightarrow> nat \<Rightarrow> nat" \<rightharpoonup> (OCaml) "NatNative.md"
| constant "Euclidean_Rings.divmod_nat" \<rightharpoonup> (OCaml) "NatNative.divmod"
| constant "HOL.equal :: nat \<Rightarrow> nat \<Rightarrow> bool" \<rightharpoonup> (OCaml) "NatNative.eq"
| constant "(\<le>) :: nat \<Rightarrow> nat \<Rightarrow> bool" \<rightharpoonup> (OCaml) "NatNative.le"
| constant "(<) :: nat \<Rightarrow> nat \<Rightarrow> bool" \<rightharpoonup> (OCaml) "NatNative.lt"

end
