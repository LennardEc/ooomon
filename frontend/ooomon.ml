module Uint32 : sig
  val less : int32 -> int32 -> bool
  val less_eq : int32 -> int32 -> bool
  val shiftl : int32 -> Z.t -> int32
  val shiftr : int32 -> Z.t -> int32
  val shiftr_signed : int32 -> Z.t -> int32
  val test_bit : int32 -> Z.t -> bool
end = struct

(* negative numbers have their highest bit set, 
   so they are greater than positive ones *)
let less x y =
  if Int32.compare x Int32.zero < 0 then
    Int32.compare y Int32.zero < 0 && Int32.compare x y < 0
  else Int32.compare y Int32.zero < 0 || Int32.compare x y < 0;;

let less_eq x y =
  if Int32.compare x Int32.zero < 0 then
    Int32.compare y Int32.zero < 0 && Int32.compare x y <= 0
  else Int32.compare y Int32.zero < 0 || Int32.compare x y <= 0;;

let shiftl x n = Int32.shift_left x (Z.to_int n);;

let shiftr x n = Int32.shift_right_logical x (Z.to_int n);;

let shiftr_signed x n = Int32.shift_right x (Z.to_int n);;

let test_bit x n =
  Int32.compare 
    (Int32.logand x (Int32.shift_left Int32.one (Z.to_int n)))
    Int32.zero
  <> 0;;

end;; (*struct Uint32*)

module FloatUtil : sig
  val iszero : float -> bool
  val isinfinite : float -> bool
  val isnan : float -> bool
  val copysign : float -> float -> float
  val compare : float -> float -> Z.t
end = struct
  let iszero x = (Pervasives.classify_float x = Pervasives.FP_zero);;
  let isinfinite x = (Pervasives.classify_float x = Pervasives.FP_infinite);;
  let isnan x = (Pervasives.classify_float x = Pervasives.FP_nan);;
  let copysign x y = if isnan y then Pervasives.nan else Pervasives.copysign x y;;
  let compare x y = Z.of_int (Pervasives.compare x y);;
end;;

module Str_Literal : sig
  val literal_of_asciis : Z.t list -> string
  val asciis_of_literal: string -> Z.t list
end = struct

(* deliberate clones not relying on List._ module *)

let rec length xs = match xs with
    [] -> 0
  | x :: xs -> 1 + length xs;;

let rec nth xs n = match xs with
  (x :: xs) -> if n <= 0 then x else nth xs (n - 1);;

let rec map_range f n =
  if n <= 0
    then []
    else
      let m = n - 1
    in map_range f m @ [f m];;

let implode f xs =
  String.init (length xs) (fun n -> f (nth xs n));;

let explode f s =
  map_range (fun n -> f (String.get s n)) (String.length s);;

let z_128 = Z.of_int 128;;

let check_ascii k =
  if 0 <= k && k < 128
  then k
  else failwith "Non-ASCII character in literal";;

let char_of_ascii k = Char.chr (Z.to_int (Z.rem k z_128));;

let ascii_of_char c = Z.of_int (check_ascii (Char.code c));;

let literal_of_asciis ks = implode char_of_ascii ks;;

let asciis_of_literal s = explode ascii_of_char s;;

end;;

module OOOMon : sig
  type nat
  val integer_of_nat : nat -> Z.t
  type 'a bit0
  val nat_of_integer : Z.t -> nat
  type num1
  type event_data = EInt of Z.t | EFloat of float | EString of string
  type ('a, 'b) op
  type 'a set
  type enat = Enat of nat | Infinity_enat
  type i
  type trm = Var of nat | Const of event_data | Plus of trm * trm |
    Minus of trm * trm | UMinus of trm | Mult of trm * trm | Div of trm * trm |
    Mod of trm * trm | F2i of trm | I2f of trm
  type tra = Pred of string * trm list | ExtendEq of tra * nat * trm |
    FilterEq of tra * bool * trm * trm | Equality of trm * trm |
    Union of tra * tra | Join of tra * tra | AntiJoin of tra * tra |
    Exists of tra | Next of i * tra | Prev of i * tra | Since of tra * i * tra |
    Until of tra * i * tra | NegSince of tra * i * tra |
    NegUntil of tra * i * tra
  type ('a, 'b) input
  type tpset
  type 'a output = OVal of nat * 'a list | OStl of nat
  type 'a pinput = PVal of string * nat * 'a list | PTS of nat * nat |
    PStl of nat
  type sats
  type obs
  val step : ('a, 'b) op -> 'a -> 'b list * ('a, 'b) op
  val steps : ('a, 'b) op -> 'a list -> 'b list * ('a, 'b) op
  val fv_tra : tra -> nat list
  val wf_tra : tra -> bool
  val build : tra -> (event_data pinput, event_data output) op
  val interval : nat -> enat -> i
end = struct

type nat = Nat of Z.t;;

let rec integer_of_nat (Nat x) = x;;

let rec equal_nata m n = Z.equal (integer_of_nat m) (integer_of_nat n);;

type 'a equal = {equal : 'a -> 'a -> bool};;
let equal _A = _A.equal;;

let equal_nat = ({equal = equal_nata} : nat equal);;

let rec times_nata m n = Nat (Z.mul (integer_of_nat m) (integer_of_nat n));;

type 'a times = {times : 'a -> 'a -> 'a};;
let times _A = _A.times;;

type 'a dvd = {times_dvd : 'a times};;

let times_nat = ({times = times_nata} : nat times);;

let dvd_nat = ({times_dvd = times_nat} : nat dvd);;

type num = One | Bit0 of num | Bit1 of num;;

let one_nata : nat = Nat (Z.of_int 1);;

type 'a one = {one : 'a};;
let one _A = _A.one;;

let one_nat = ({one = one_nata} : nat one);;

let rec plus_nata m n = Nat (Z.add (integer_of_nat m) (integer_of_nat n));;

type 'a plus = {plus : 'a -> 'a -> 'a};;
let plus _A = _A.plus;;

let plus_nat = ({plus = plus_nata} : nat plus);;

let zero_nata : nat = Nat Z.zero;;

type 'a zero = {zero : 'a};;
let zero _A = _A.zero;;

let zero_nat = ({zero = zero_nata} : nat zero);;

type 'a semigroup_add = {plus_semigroup_add : 'a plus};;

type 'a numeral =
  {one_numeral : 'a one; semigroup_add_numeral : 'a semigroup_add};;

let semigroup_add_nat = ({plus_semigroup_add = plus_nat} : nat semigroup_add);;

let numeral_nat =
  ({one_numeral = one_nat; semigroup_add_numeral = semigroup_add_nat} :
    nat numeral);;

type 'a power = {one_power : 'a one; times_power : 'a times};;

let power_nat = ({one_power = one_nat; times_power = times_nat} : nat power);;

type 'a ord = {less_eq : 'a -> 'a -> bool; less : 'a -> 'a -> bool};;
let less_eq _A = _A.less_eq;;
let less _A = _A.less;;

let rec max _A a b = (if less_eq _A a b then b else a);;

let ord_integer = ({less_eq = Z.leq; less = Z.lt} : Z.t ord);;

let rec minus_nata
  m n = Nat (max ord_integer Z.zero
              (Z.sub (integer_of_nat m) (integer_of_nat n)));;

type 'a minus = {minus : 'a -> 'a -> 'a};;
let minus _A = _A.minus;;

let minus_nat = ({minus = minus_nata} : nat minus);;

let rec less_eq_nat m n = Z.leq (integer_of_nat m) (integer_of_nat n);;

let rec less_nat m n = Z.lt (integer_of_nat m) (integer_of_nat n);;

type 'a cancel_semigroup_add =
  {semigroup_add_cancel_semigroup_add : 'a semigroup_add};;

type 'a ab_semigroup_add = {semigroup_add_ab_semigroup_add : 'a semigroup_add};;

type 'a cancel_ab_semigroup_add =
  {ab_semigroup_add_cancel_ab_semigroup_add : 'a ab_semigroup_add;
    cancel_semigroup_add_cancel_ab_semigroup_add : 'a cancel_semigroup_add;
    minus_cancel_ab_semigroup_add : 'a minus};;

type 'a monoid_add =
  {semigroup_add_monoid_add : 'a semigroup_add; zero_monoid_add : 'a zero};;

type 'a comm_monoid_add =
  {ab_semigroup_add_comm_monoid_add : 'a ab_semigroup_add;
    monoid_add_comm_monoid_add : 'a monoid_add};;

type 'a cancel_comm_monoid_add =
  {cancel_ab_semigroup_add_cancel_comm_monoid_add : 'a cancel_ab_semigroup_add;
    comm_monoid_add_cancel_comm_monoid_add : 'a comm_monoid_add};;

type 'a mult_zero = {times_mult_zero : 'a times; zero_mult_zero : 'a zero};;

type 'a semigroup_mult = {times_semigroup_mult : 'a times};;

type 'a semiring =
  {ab_semigroup_add_semiring : 'a ab_semigroup_add;
    semigroup_mult_semiring : 'a semigroup_mult};;

type 'a semiring_0 =
  {comm_monoid_add_semiring_0 : 'a comm_monoid_add;
    mult_zero_semiring_0 : 'a mult_zero; semiring_semiring_0 : 'a semiring};;

type 'a semiring_0_cancel =
  {cancel_comm_monoid_add_semiring_0_cancel : 'a cancel_comm_monoid_add;
    semiring_0_semiring_0_cancel : 'a semiring_0};;

type 'a ab_semigroup_mult =
  {semigroup_mult_ab_semigroup_mult : 'a semigroup_mult};;

type 'a comm_semiring =
  {ab_semigroup_mult_comm_semiring : 'a ab_semigroup_mult;
    semiring_comm_semiring : 'a semiring};;

type 'a comm_semiring_0 =
  {comm_semiring_comm_semiring_0 : 'a comm_semiring;
    semiring_0_comm_semiring_0 : 'a semiring_0};;

type 'a comm_semiring_0_cancel =
  {comm_semiring_0_comm_semiring_0_cancel : 'a comm_semiring_0;
    semiring_0_cancel_comm_semiring_0_cancel : 'a semiring_0_cancel};;

type 'a monoid_mult =
  {semigroup_mult_monoid_mult : 'a semigroup_mult;
    power_monoid_mult : 'a power};;

type 'a semiring_numeral =
  {monoid_mult_semiring_numeral : 'a monoid_mult;
    numeral_semiring_numeral : 'a numeral;
    semiring_semiring_numeral : 'a semiring};;

type 'a zero_neq_one =
  {one_zero_neq_one : 'a one; zero_zero_neq_one : 'a zero};;

type 'a semiring_1 =
  {semiring_numeral_semiring_1 : 'a semiring_numeral;
    semiring_0_semiring_1 : 'a semiring_0;
    zero_neq_one_semiring_1 : 'a zero_neq_one};;

type 'a semiring_1_cancel =
  {semiring_0_cancel_semiring_1_cancel : 'a semiring_0_cancel;
    semiring_1_semiring_1_cancel : 'a semiring_1};;

type 'a comm_monoid_mult =
  {ab_semigroup_mult_comm_monoid_mult : 'a ab_semigroup_mult;
    monoid_mult_comm_monoid_mult : 'a monoid_mult;
    dvd_comm_monoid_mult : 'a dvd};;

type 'a comm_semiring_1 =
  {comm_monoid_mult_comm_semiring_1 : 'a comm_monoid_mult;
    comm_semiring_0_comm_semiring_1 : 'a comm_semiring_0;
    semiring_1_comm_semiring_1 : 'a semiring_1};;

type 'a comm_semiring_1_cancel =
  {comm_semiring_0_cancel_comm_semiring_1_cancel : 'a comm_semiring_0_cancel;
    comm_semiring_1_comm_semiring_1_cancel : 'a comm_semiring_1;
    semiring_1_cancel_comm_semiring_1_cancel : 'a semiring_1_cancel};;

type 'a preorder = {ord_preorder : 'a ord};;

type 'a order = {preorder_order : 'a preorder};;

type 'a linorder = {order_linorder : 'a order};;

type 'a interval =
  {linorder_interval : 'a linorder;
    comm_semiring_1_cancel_interval : 'a comm_semiring_1_cancel};;

let cancel_semigroup_add_nat =
  ({semigroup_add_cancel_semigroup_add = semigroup_add_nat} :
    nat cancel_semigroup_add);;

let ab_semigroup_add_nat =
  ({semigroup_add_ab_semigroup_add = semigroup_add_nat} :
    nat ab_semigroup_add);;

let cancel_ab_semigroup_add_nat =
  ({ab_semigroup_add_cancel_ab_semigroup_add = ab_semigroup_add_nat;
     cancel_semigroup_add_cancel_ab_semigroup_add = cancel_semigroup_add_nat;
     minus_cancel_ab_semigroup_add = minus_nat}
    : nat cancel_ab_semigroup_add);;

let monoid_add_nat =
  ({semigroup_add_monoid_add = semigroup_add_nat; zero_monoid_add = zero_nat} :
    nat monoid_add);;

let comm_monoid_add_nat =
  ({ab_semigroup_add_comm_monoid_add = ab_semigroup_add_nat;
     monoid_add_comm_monoid_add = monoid_add_nat}
    : nat comm_monoid_add);;

let cancel_comm_monoid_add_nat =
  ({cancel_ab_semigroup_add_cancel_comm_monoid_add =
      cancel_ab_semigroup_add_nat;
     comm_monoid_add_cancel_comm_monoid_add = comm_monoid_add_nat}
    : nat cancel_comm_monoid_add);;

let mult_zero_nat =
  ({times_mult_zero = times_nat; zero_mult_zero = zero_nat} : nat mult_zero);;

let semigroup_mult_nat =
  ({times_semigroup_mult = times_nat} : nat semigroup_mult);;

let semiring_nat =
  ({ab_semigroup_add_semiring = ab_semigroup_add_nat;
     semigroup_mult_semiring = semigroup_mult_nat}
    : nat semiring);;

let semiring_0_nat =
  ({comm_monoid_add_semiring_0 = comm_monoid_add_nat;
     mult_zero_semiring_0 = mult_zero_nat; semiring_semiring_0 = semiring_nat}
    : nat semiring_0);;

let semiring_0_cancel_nat =
  ({cancel_comm_monoid_add_semiring_0_cancel = cancel_comm_monoid_add_nat;
     semiring_0_semiring_0_cancel = semiring_0_nat}
    : nat semiring_0_cancel);;

let ab_semigroup_mult_nat =
  ({semigroup_mult_ab_semigroup_mult = semigroup_mult_nat} :
    nat ab_semigroup_mult);;

let comm_semiring_nat =
  ({ab_semigroup_mult_comm_semiring = ab_semigroup_mult_nat;
     semiring_comm_semiring = semiring_nat}
    : nat comm_semiring);;

let comm_semiring_0_nat =
  ({comm_semiring_comm_semiring_0 = comm_semiring_nat;
     semiring_0_comm_semiring_0 = semiring_0_nat}
    : nat comm_semiring_0);;

let comm_semiring_0_cancel_nat =
  ({comm_semiring_0_comm_semiring_0_cancel = comm_semiring_0_nat;
     semiring_0_cancel_comm_semiring_0_cancel = semiring_0_cancel_nat}
    : nat comm_semiring_0_cancel);;

let monoid_mult_nat =
  ({semigroup_mult_monoid_mult = semigroup_mult_nat;
     power_monoid_mult = power_nat}
    : nat monoid_mult);;

let semiring_numeral_nat =
  ({monoid_mult_semiring_numeral = monoid_mult_nat;
     numeral_semiring_numeral = numeral_nat;
     semiring_semiring_numeral = semiring_nat}
    : nat semiring_numeral);;

let zero_neq_one_nat =
  ({one_zero_neq_one = one_nat; zero_zero_neq_one = zero_nat} :
    nat zero_neq_one);;

let semiring_1_nat =
  ({semiring_numeral_semiring_1 = semiring_numeral_nat;
     semiring_0_semiring_1 = semiring_0_nat;
     zero_neq_one_semiring_1 = zero_neq_one_nat}
    : nat semiring_1);;

let semiring_1_cancel_nat =
  ({semiring_0_cancel_semiring_1_cancel = semiring_0_cancel_nat;
     semiring_1_semiring_1_cancel = semiring_1_nat}
    : nat semiring_1_cancel);;

let comm_monoid_mult_nat =
  ({ab_semigroup_mult_comm_monoid_mult = ab_semigroup_mult_nat;
     monoid_mult_comm_monoid_mult = monoid_mult_nat;
     dvd_comm_monoid_mult = dvd_nat}
    : nat comm_monoid_mult);;

let comm_semiring_1_nat =
  ({comm_monoid_mult_comm_semiring_1 = comm_monoid_mult_nat;
     comm_semiring_0_comm_semiring_1 = comm_semiring_0_nat;
     semiring_1_comm_semiring_1 = semiring_1_nat}
    : nat comm_semiring_1);;

let comm_semiring_1_cancel_nat =
  ({comm_semiring_0_cancel_comm_semiring_1_cancel = comm_semiring_0_cancel_nat;
     comm_semiring_1_comm_semiring_1_cancel = comm_semiring_1_nat;
     semiring_1_cancel_comm_semiring_1_cancel = semiring_1_cancel_nat}
    : nat comm_semiring_1_cancel);;

let ord_nat = ({less_eq = less_eq_nat; less = less_nat} : nat ord);;

let preorder_nat = ({ord_preorder = ord_nat} : nat preorder);;

let order_nat = ({preorder_order = preorder_nat} : nat order);;

let linorder_nat = ({order_linorder = order_nat} : nat linorder);;

let interval_nat =
  ({linorder_interval = linorder_nat;
     comm_semiring_1_cancel_interval = comm_semiring_1_cancel_nat}
    : nat interval);;

let ceq_nata : (nat -> nat -> bool) option = Some equal_nata;;

type 'a ceq = {ceq : ('a -> 'a -> bool) option};;
let ceq _A = _A.ceq;;

let ceq_nat = ({ceq = ceq_nata} : nat ceq);;

type ('a, 'b) phantom = Phantom of 'b;;

type set_impla = Set_Choose | Set_Collect | Set_DList | Set_RBT | Set_Monada;;

let set_impl_nata : (nat, set_impla) phantom = Phantom Set_RBT;;

type 'a set_impl = {set_impl : ('a, set_impla) phantom};;
let set_impl _A = _A.set_impl;;

let set_impl_nat = ({set_impl = set_impl_nata} : nat set_impl);;

let cEnum_nat :
  (nat list * (((nat -> bool) -> bool) * ((nat -> bool) -> bool))) option
  = None;;

type 'a cenum =
  {cEnum :
     ('a list * ((('a -> bool) -> bool) * (('a -> bool) -> bool))) option};;
let cEnum _A = _A.cEnum;;

let cenum_nat = ({cEnum = cEnum_nat} : nat cenum);;

type ordera = Eq | Lt | Gt;;

let rec eq _A a b = equal _A a b;;

let rec comparator_of (_A1, _A2)
  x y = (if less _A2.order_linorder.preorder_order.ord_preorder x y then Lt
          else (if eq _A1 x y then Eq else Gt));;

let rec compare_nat x = comparator_of (equal_nat, linorder_nat) x;;

let ccompare_nata : (nat -> nat -> ordera) option = Some compare_nat;;

type 'a ccompare = {ccompare : ('a -> 'a -> ordera) option};;
let ccompare _A = _A.ccompare;;

let ccompare_nat = ({ccompare = ccompare_nata} : nat ccompare);;

let rec equal_lista _A
  x0 x1 = match x0, x1 with [], x21 :: x22 -> false
    | x21 :: x22, [] -> false
    | x21 :: x22, y21 :: y22 -> eq _A x21 y21 && equal_lista _A x22 y22
    | [], [] -> true;;

let rec equal_list _A = ({equal = equal_lista _A} : ('a list) equal);;

let rec equality_list
  eq_a x1 x2 = match eq_a, x1, x2 with eq_a, [], [] -> true
    | eq_a, [], y :: ya -> false
    | eq_a, x :: xa, [] -> false
    | eq_a, x :: xa, y :: ya -> eq_a x y && equality_list eq_a xa ya;;

let rec ceq_lista _A
  = (match ceq _A with None -> None | Some eq_a -> Some (equality_list eq_a));;

let rec ceq_list _A = ({ceq = ceq_lista _A} : ('a list) ceq);;

let rec comparator_list
  comp_a x1 x2 = match comp_a, x1, x2 with comp_a, [], [] -> Eq
    | comp_a, [], y :: ya -> Lt
    | comp_a, x :: xa, [] -> Gt
    | comp_a, x :: xa, y :: ya ->
        (match comp_a x y with Eq -> comparator_list comp_a xa ya | Lt -> Lt
          | Gt -> Gt);;

let rec ccompare_lista _A
  = (match ccompare _A with None -> None
      | Some comp_a -> Some (comparator_list comp_a));;

let rec ccompare_list _A =
  ({ccompare = ccompare_lista _A} : ('a list) ccompare);;

let equal_literal = ({equal = (fun a b -> ((a : string) = b))} : string equal);;

let ord_literal =
  ({less_eq = (fun a b -> ((a : string) <= b));
     less = (fun a b -> ((a : string) < b))}
    : string ord);;

let preorder_literal = ({ord_preorder = ord_literal} : string preorder);;

let order_literal = ({preorder_order = preorder_literal} : string order);;

let linorder_literal = ({order_linorder = order_literal} : string linorder);;

let rec of_phantom (Phantom x) = x;;

type int = Int_of_integer of Z.t;;

let rec int_of_nat n = Int_of_integer (integer_of_nat n);;

let rec apsnd f (x, y) = (x, f y);;

let rec divmod_integer
  k l = (if Z.equal k Z.zero then (Z.zero, Z.zero)
          else (if Z.lt Z.zero l
                 then (if Z.lt Z.zero k
                        then (fun k l -> if Z.equal Z.zero l then
                               (Z.zero, l) else Z.div_rem (Z.abs k) (Z.abs l))
                               k l
                        else (let (r, s) =
                                (fun k l -> if Z.equal Z.zero l then
                                  (Z.zero, l) else Z.div_rem (Z.abs k)
                                  (Z.abs l))
                                  k l
                                in
                               (if Z.equal s Z.zero then (Z.neg r, Z.zero)
                                 else (Z.sub (Z.neg r) (Z.of_int 1),
Z.sub l s))))
                 else (if Z.equal l Z.zero then (Z.zero, k)
                        else apsnd Z.neg
                               (if Z.lt k Z.zero
                                 then (fun k l -> if Z.equal Z.zero l then
(Z.zero, l) else Z.div_rem (Z.abs k) (Z.abs l))
k l
                                 else (let (r, s) =
 (fun k l -> if Z.equal Z.zero l then (Z.zero, l) else Z.div_rem (Z.abs k)
   (Z.abs l))
   k l
 in
(if Z.equal s Z.zero then (Z.neg r, Z.zero)
  else (Z.sub (Z.neg r) (Z.of_int 1), Z.sub (Z.neg l) s)))))));;

let rec snd (x1, x2) = x2;;

let rec modulo_integer k l = snd (divmod_integer k l);;

let rec integer_of_int (Int_of_integer k) = k;;

let rec modulo_int
  k l = Int_of_integer (modulo_integer (integer_of_int k) (integer_of_int l));;

type 'a countable = unit;;

type 'a finite = {countable_finite : 'a countable};;

type 'a bit0 = Abs_bit0 of int;;

type 'a finite_UNIV = {finite_UNIV : ('a, bool) phantom};;
let finite_UNIV _A = _A.finite_UNIV;;

type 'a card_UNIV =
  {finite_UNIV_card_UNIV : 'a finite_UNIV; card_UNIVa : ('a, nat) phantom};;
let card_UNIVa _A = _A.card_UNIVa;;

let rec card_UNIV _A = card_UNIVa _A;;

let rec finite_UNIV_bit0a _A = Phantom true;;

let rec nat_of_integer k = Nat (max ord_integer Z.zero k);;

let rec card_UNIV_bit0a (_A1, _A2)
  = Phantom
      (times_nata (nat_of_integer (Z.of_int 2)) (of_phantom (card_UNIVa _A1)));;

let rec finite_UNIV_bit0 _A =
  ({finite_UNIV = finite_UNIV_bit0a _A} : 'a bit0 finite_UNIV);;

let rec card_UNIV_bit0 (_A1, _A2) =
  ({finite_UNIV_card_UNIV = (finite_UNIV_bit0 _A2);
     card_UNIVa = card_UNIV_bit0a (_A1, _A2)}
    : 'a bit0 card_UNIV);;

let rec abs_bit0 (_A1, _A2)
  x = Abs_bit0
        (modulo_int x
          (int_of_nat (of_phantom (card_UNIV (card_UNIV_bit0 (_A1, _A2))))));;

let rec map f x1 = match f, x1 with f, [] -> []
              | f, x21 :: x22 -> f x21 :: map f x22;;

let rec suc n = plus_nata n one_nata;;

let rec upt i j = (if less_nat i j then i :: upt (suc i) j else []);;

let rec comp f g = (fun x -> f (g x));;

let rec enum_bit0a (_A1, _A2)
  = map (comp (abs_bit0 (_A1, _A2)) int_of_nat)
      (upt zero_nata (of_phantom (card_UNIV (card_UNIV_bit0 (_A1, _A2)))));;

let rec list_all p x1 = match p, x1 with p, [] -> true
                   | p, x :: xs -> p x && list_all p xs;;

let rec enum_all_bit0 (_A1, _A2) p = list_all p (enum_bit0a (_A1, _A2));;

let rec list_ex p x1 = match p, x1 with p, [] -> false
                  | p, x :: xs -> p x || list_ex p xs;;

let rec enum_ex_bit0 (_A1, _A2) p = list_ex p (enum_bit0a (_A1, _A2));;

type 'a enum =
  {finite_enum : 'a finite; enum : 'a list; enum_all : ('a -> bool) -> bool;
    enum_ex : ('a -> bool) -> bool};;
let enum _A = _A.enum;;
let enum_all _A = _A.enum_all;;
let enum_ex _A = _A.enum_ex;;

let rec countable_bit0 _A = (() : 'a bit0 countable);;

let rec finite_bit0 _A =
  ({countable_finite = (countable_bit0 _A)} : 'a bit0 finite);;

let rec enum_bit0 (_A1, _A2) =
  ({finite_enum = (finite_bit0 _A2); enum = enum_bit0a (_A1, _A2);
     enum_all = enum_all_bit0 (_A1, _A2); enum_ex = enum_ex_bit0 (_A1, _A2)}
    : 'a bit0 enum);;

let rec equal_int k l = Z.equal (integer_of_int k) (integer_of_int l);;

let rec rep_bit0 _A (Abs_bit0 x) = x;;

let rec equal_bit0a _A x y = equal_int (rep_bit0 _A x) (rep_bit0 _A y);;

let rec equal_bit0 _A = ({equal = equal_bit0a _A} : 'a bit0 equal);;

let one_int : int = Int_of_integer (Z.of_int 1);;

let rec one_bit0a _A = Abs_bit0 one_int;;

let rec one_bit0 _A = ({one = one_bit0a _A} : 'a bit0 one);;

let rec plus_int
  k l = Int_of_integer (Z.add (integer_of_int k) (integer_of_int l));;

let rec plus_bit0a (_A1, _A2)
  x y = abs_bit0 (_A1, _A2) (plus_int (rep_bit0 _A2 x) (rep_bit0 _A2 y));;

let rec plus_bit0 (_A1, _A2) = ({plus = plus_bit0a (_A1, _A2)} : 'a bit0 plus);;

let rec semigroup_add_bit0 (_A1, _A2) =
  ({plus_semigroup_add = (plus_bit0 (_A1, _A2))} : 'a bit0 semigroup_add);;

let rec numeral_bit0 (_A1, _A2) =
  ({one_numeral = (one_bit0 _A2);
     semigroup_add_numeral = (semigroup_add_bit0 (_A1, _A2))}
    : 'a bit0 numeral);;

type num1 = One_num1;;

let rec enum_all_num1 p = p One_num1;;

let rec enum_ex_num1 p = p One_num1;;

let enum_num1a : num1 list = [One_num1];;

let countable_num1 = (() : num1 countable);;

let finite_num1 = ({countable_finite = countable_num1} : num1 finite);;

let enum_num1 =
  ({finite_enum = finite_num1; enum = enum_num1a; enum_all = enum_all_num1;
     enum_ex = enum_ex_num1}
    : num1 enum);;

let rec equal_num1a One_num1 One_num1 = true;;

let equal_num1 = ({equal = equal_num1a} : num1 equal);;

let finite_UNIV_num1a : (num1, bool) phantom = Phantom true;;

let card_UNIV_num1a : (num1, nat) phantom = Phantom one_nata;;

let finite_UNIV_num1 = ({finite_UNIV = finite_UNIV_num1a} : num1 finite_UNIV);;

let card_UNIV_num1 =
  ({finite_UNIV_card_UNIV = finite_UNIV_num1; card_UNIVa = card_UNIV_num1a} :
    num1 card_UNIV);;

let rec equal_unita u v = true;;

let equal_unit = ({equal = equal_unita} : unit equal);;

let equal_integer = ({equal = Z.equal} : Z.t equal);;

let preorder_integer = ({ord_preorder = ord_integer} : Z.t preorder);;

let order_integer = ({preorder_order = preorder_integer} : Z.t order);;

let linorder_integer = ({order_linorder = order_integer} : Z.t linorder);;

let rec lcompare_double
  x y = (if FloatUtil.iszero x && FloatUtil.iszero y
          then FloatUtil.compare (FloatUtil.copysign 1.0 x)
                 (FloatUtil.copysign 1.0 y)
          else FloatUtil.compare x y);;

let rec equal_double x y = Z.equal (lcompare_double x y) Z.zero;;

type event_data = EInt of Z.t | EFloat of float | EString of string;;

let rec equal_event_dataa
  x0 x1 = match x0, x1 with EFloat x2, EString x3 -> false
    | EString x3, EFloat x2 -> false
    | EInt x1, EString x3 -> false
    | EString x3, EInt x1 -> false
    | EInt x1, EFloat x2 -> false
    | EFloat x2, EInt x1 -> false
    | EString x3, EString y3 -> ((x3 : string) = y3)
    | EFloat x2, EFloat y2 -> equal_double x2 y2
    | EInt x1, EInt y1 -> Z.equal x1 y1;;

let equal_event_data = ({equal = equal_event_dataa} : event_data equal);;

let ceq_event_dataa : (event_data -> event_data -> bool) option
  = Some equal_event_dataa;;

let ceq_event_data = ({ceq = ceq_event_dataa} : event_data ceq);;

let rec comparator_double
  x y = (let c = lcompare_double x y in
          (if Z.equal c Z.zero then Eq
            else (if Z.lt c Z.zero then Lt else Gt)));;

let rec comparator_event_data
  x0 x1 = match x0, x1 with
    EInt x, EInt y -> comparator_of (equal_integer, linorder_integer) x y
    | EInt x, EFloat ya -> Lt
    | EInt x, EString yb -> Lt
    | EFloat x, EInt y -> Gt
    | EFloat x, EFloat ya -> comparator_double x ya
    | EFloat x, EString yb -> Lt
    | EString x, EInt y -> Gt
    | EString x, EFloat ya -> Gt
    | EString x, EString yb ->
        comparator_of (equal_literal, linorder_literal) x yb;;

let ccompare_event_dataa : (event_data -> event_data -> ordera) option
  = Some comparator_event_data;;

let ccompare_event_data =
  ({ccompare = ccompare_event_dataa} : event_data ccompare);;

type ('a, 'b) op = Op of ('a -> 'b list * ('a, 'b) op);;

type color = R | B;;

type ('a, 'b) rbt = Empty |
  Branch of color * ('a, 'b) rbt * 'a * 'b * ('a, 'b) rbt;;

type ('b, 'a) mapping_rbt = Mapping_RBT of ('b, 'a) rbt;;

type 'a set_dlist = Abs_dlist of 'a list;;

type 'a set = Collect_set of ('a -> bool) | DList_set of 'a set_dlist |
  RBT_set of ('a, unit) mapping_rbt | Set_Monad of 'a list |
  Complement of 'a set;;

type enat = Enat of nat | Infinity_enat;;

type i = Abs_I of (nat * enat);;

type trm = Var of nat | Const of event_data | Plus of trm * trm |
  Minus of trm * trm | UMinus of trm | Mult of trm * trm | Div of trm * trm |
  Mod of trm * trm | F2i of trm | I2f of trm;;

type tra = Pred of string * trm list | ExtendEq of tra * nat * trm |
  FilterEq of tra * bool * trm * trm | Equality of trm * trm |
  Union of tra * tra | Join of tra * tra | AntiJoin of tra * tra | Exists of tra
  | Next of i * tra | Prev of i * tra | Since of tra * i * tra |
  Until of tra * i * tra | NegSince of tra * i * tra |
  NegUntil of tra * i * tra;;

type ('a, 'b) input = Val of 'a * nat * 'b list | TS of nat * nat |
  Stl of 'a * nat;;

type tpset = Abs_tpset of nat list;;

type tpi = TPI of nat * (nat * enat) * bool * bool * bool;;

type 'a output = OVal of nat * 'a list | OStl of nat;;

type 'a pinput = PVal of string * nat * 'a list | PTS of nat * nat |
  PStl of nat;;

type ('a, 'b) sum = Inl of 'a | Inr of 'b;;

type sat = Sat of nat * nat * nat * nat * nat;;

type seq = Seq of nat * nat;;

type sats = Sats of sat list * seq list;;

type ranges = Emptya | Range of nat * nat;;

type temporal = Future | Past;;

type ('a, 'b) generator = Generator of (('b -> bool) * ('b -> 'a * 'b));;

type obs = Literal of nat * nat | Interval of nat * nat * nat * nat |
  InfInterval of nat * nat;;

type orderb = Less | Equal | Greater;;

let rec id x = (fun xa -> xa) x;;

let rec oi k x1 = match k, x1 with k, OVal (i, v) -> Val (k, i, v)
             | k, OStl i -> Stl (k, i);;

let rec nth
  (x :: xs) n =
    (if equal_nata n zero_nata then x else nth xs (minus_nata n one_nata));;

let rec fold f x1 s = match f, x1, s with f, [], s -> s
               | f, x :: xs, s -> fold f xs (f x s);;

let rec rev xs = fold (fun a b -> a :: b) xs [];;

let rec zip xs ys = match xs, ys with [], ys -> []
              | xs, [] -> []
              | x :: xs, y :: ys -> (x, y) :: zip xs ys;;

let rec drop
  n x1 = match n, x1 with n, [] -> []
    | n, x :: xs ->
        (if equal_nata n zero_nata then x :: xs
          else drop (minus_nata n one_nata) xs);;

let rec find uu x1 = match uu, x1 with uu, [] -> None
               | p, x :: xs -> (if p x then Some x else find p xs);;

let rec maps f x1 = match f, x1 with f, [] -> []
               | f, x :: xs -> f x @ maps f xs;;

let rec null = function [] -> true
               | x :: xs -> false;;

let rec take
  n x1 = match n, x1 with n, [] -> []
    | n, x :: xs ->
        (if equal_nata n zero_nata then []
          else x :: take (minus_nata n one_nata) xs);;

let rec step (Op x) = x;;

let rec steps
  op x1 = match op, x1 with op, [] -> ([], op)
    | op, x :: xs -> (let (out, opa) = step op x in
                      let (outa, a) = steps opa xs in
                       (out @ outa, a));;

let rec these
  = function [] -> []
    | x :: xs -> (match x with None -> these xs | Some y -> y :: these xs);;

let rec ii = function PTS (i, t) -> [TS (i, t)]
             | PVal (v, va, vb) -> []
             | PStl v -> [];;

let rec foldl f a x2 = match f, a, x2 with f, a, [] -> a
                | f, a, x :: xs -> foldl f (f a x) xs;;

let rec membera _A x0 y = match x0, y with [], y -> false
                     | x :: xs, y -> eq _A x y || membera _A xs y;;

let rec inserta _A x xs = (if membera _A xs x then xs else x :: xs);;

let rec union _A = fold (inserta _A);;

let rec map_of _A
  x0 k = match x0, k with [], k -> None
    | (l, v) :: ps, k -> (if eq _A l k then Some v else map_of _A ps k);;

let rec list_of_dlist _A (Abs_dlist x) = x;;

let rec list_member
  equal x1 y = match equal, x1, y with equal, [], y -> false
    | equal, x :: xs, y -> equal x y || list_member equal xs y;;

let rec uminus_set = function Complement b -> b
                     | Collect_set p -> Collect_set (fun x -> not (p x))
                     | a -> Complement a;;

let rec balance
  x0 s t x3 = match x0, s, t, x3 with
    Branch (R, a, w, x, b), s, t, Branch (R, c, y, z, d) ->
      Branch (R, Branch (B, a, w, x, b), s, t, Branch (B, c, y, z, d))
    | Branch (R, Branch (R, a, w, x, b), s, t, c), y, z, Empty ->
        Branch (R, Branch (B, a, w, x, b), s, t, Branch (B, c, y, z, Empty))
    | Branch (R, Branch (R, a, w, x, b), s, t, c), y, z,
        Branch (B, va, vb, vc, vd)
        -> Branch
             (R, Branch (B, a, w, x, b), s, t,
               Branch (B, c, y, z, Branch (B, va, vb, vc, vd)))
    | Branch (R, Empty, w, x, Branch (R, b, s, t, c)), y, z, Empty ->
        Branch (R, Branch (B, Empty, w, x, b), s, t, Branch (B, c, y, z, Empty))
    | Branch (R, Branch (B, va, vb, vc, vd), w, x, Branch (R, b, s, t, c)), y,
        z, Empty
        -> Branch
             (R, Branch (B, Branch (B, va, vb, vc, vd), w, x, b), s, t,
               Branch (B, c, y, z, Empty))
    | Branch (R, Empty, w, x, Branch (R, b, s, t, c)), y, z,
        Branch (B, va, vb, vc, vd)
        -> Branch
             (R, Branch (B, Empty, w, x, b), s, t,
               Branch (B, c, y, z, Branch (B, va, vb, vc, vd)))
    | Branch (R, Branch (B, ve, vf, vg, vh), w, x, Branch (R, b, s, t, c)), y,
        z, Branch (B, va, vb, vc, vd)
        -> Branch
             (R, Branch (B, Branch (B, ve, vf, vg, vh), w, x, b), s, t,
               Branch (B, c, y, z, Branch (B, va, vb, vc, vd)))
    | Empty, w, x, Branch (R, b, s, t, Branch (R, c, y, z, d)) ->
        Branch (R, Branch (B, Empty, w, x, b), s, t, Branch (B, c, y, z, d))
    | Branch (B, va, vb, vc, vd), w, x,
        Branch (R, b, s, t, Branch (R, c, y, z, d))
        -> Branch
             (R, Branch (B, Branch (B, va, vb, vc, vd), w, x, b), s, t,
               Branch (B, c, y, z, d))
    | Empty, w, x, Branch (R, Branch (R, b, s, t, c), y, z, Empty) ->
        Branch (R, Branch (B, Empty, w, x, b), s, t, Branch (B, c, y, z, Empty))
    | Empty, w, x,
        Branch (R, Branch (R, b, s, t, c), y, z, Branch (B, va, vb, vc, vd))
        -> Branch
             (R, Branch (B, Empty, w, x, b), s, t,
               Branch (B, c, y, z, Branch (B, va, vb, vc, vd)))
    | Branch (B, va, vb, vc, vd), w, x,
        Branch (R, Branch (R, b, s, t, c), y, z, Empty)
        -> Branch
             (R, Branch (B, Branch (B, va, vb, vc, vd), w, x, b), s, t,
               Branch (B, c, y, z, Empty))
    | Branch (B, va, vb, vc, vd), w, x,
        Branch (R, Branch (R, b, s, t, c), y, z, Branch (B, ve, vf, vg, vh))
        -> Branch
             (R, Branch (B, Branch (B, va, vb, vc, vd), w, x, b), s, t,
               Branch (B, c, y, z, Branch (B, ve, vf, vg, vh)))
    | Empty, s, t, Empty -> Branch (B, Empty, s, t, Empty)
    | Empty, s, t, Branch (B, va, vb, vc, vd) ->
        Branch (B, Empty, s, t, Branch (B, va, vb, vc, vd))
    | Empty, s, t, Branch (v, Empty, vb, vc, Empty) ->
        Branch (B, Empty, s, t, Branch (v, Empty, vb, vc, Empty))
    | Empty, s, t, Branch (v, Branch (B, ve, vf, vg, vh), vb, vc, Empty) ->
        Branch
          (B, Empty, s, t,
            Branch (v, Branch (B, ve, vf, vg, vh), vb, vc, Empty))
    | Empty, s, t, Branch (v, Empty, vb, vc, Branch (B, vf, vg, vh, vi)) ->
        Branch
          (B, Empty, s, t,
            Branch (v, Empty, vb, vc, Branch (B, vf, vg, vh, vi)))
    | Empty, s, t,
        Branch
          (v, Branch (B, ve, vj, vk, vl), vb, vc, Branch (B, vf, vg, vh, vi))
        -> Branch
             (B, Empty, s, t,
               Branch
                 (v, Branch (B, ve, vj, vk, vl), vb, vc,
                   Branch (B, vf, vg, vh, vi)))
    | Branch (B, va, vb, vc, vd), s, t, Empty ->
        Branch (B, Branch (B, va, vb, vc, vd), s, t, Empty)
    | Branch (B, va, vb, vc, vd), s, t, Branch (B, ve, vf, vg, vh) ->
        Branch (B, Branch (B, va, vb, vc, vd), s, t, Branch (B, ve, vf, vg, vh))
    | Branch (B, va, vb, vc, vd), s, t, Branch (v, Empty, vf, vg, Empty) ->
        Branch
          (B, Branch (B, va, vb, vc, vd), s, t,
            Branch (v, Empty, vf, vg, Empty))
    | Branch (B, va, vb, vc, vd), s, t,
        Branch (v, Branch (B, vi, vj, vk, vl), vf, vg, Empty)
        -> Branch
             (B, Branch (B, va, vb, vc, vd), s, t,
               Branch (v, Branch (B, vi, vj, vk, vl), vf, vg, Empty))
    | Branch (B, va, vb, vc, vd), s, t,
        Branch (v, Empty, vf, vg, Branch (B, vj, vk, vl, vm))
        -> Branch
             (B, Branch (B, va, vb, vc, vd), s, t,
               Branch (v, Empty, vf, vg, Branch (B, vj, vk, vl, vm)))
    | Branch (B, va, vb, vc, vd), s, t,
        Branch
          (v, Branch (B, vi, vn, vo, vp), vf, vg, Branch (B, vj, vk, vl, vm))
        -> Branch
             (B, Branch (B, va, vb, vc, vd), s, t,
               Branch
                 (v, Branch (B, vi, vn, vo, vp), vf, vg,
                   Branch (B, vj, vk, vl, vm)))
    | Branch (v, Empty, vb, vc, Empty), s, t, Empty ->
        Branch (B, Branch (v, Empty, vb, vc, Empty), s, t, Empty)
    | Branch (v, Empty, vb, vc, Branch (B, ve, vf, vg, vh)), s, t, Empty ->
        Branch
          (B, Branch (v, Empty, vb, vc, Branch (B, ve, vf, vg, vh)), s, t,
            Empty)
    | Branch (v, Branch (B, vf, vg, vh, vi), vb, vc, Empty), s, t, Empty ->
        Branch
          (B, Branch (v, Branch (B, vf, vg, vh, vi), vb, vc, Empty), s, t,
            Empty)
    | Branch
        (v, Branch (B, vf, vg, vh, vi), vb, vc, Branch (B, ve, vj, vk, vl)),
        s, t, Empty
        -> Branch
             (B, Branch
                   (v, Branch (B, vf, vg, vh, vi), vb, vc,
                     Branch (B, ve, vj, vk, vl)),
               s, t, Empty)
    | Branch (v, Empty, vf, vg, Empty), s, t, Branch (B, va, vb, vc, vd) ->
        Branch
          (B, Branch (v, Empty, vf, vg, Empty), s, t,
            Branch (B, va, vb, vc, vd))
    | Branch (v, Empty, vf, vg, Branch (B, vi, vj, vk, vl)), s, t,
        Branch (B, va, vb, vc, vd)
        -> Branch
             (B, Branch (v, Empty, vf, vg, Branch (B, vi, vj, vk, vl)), s, t,
               Branch (B, va, vb, vc, vd))
    | Branch (v, Branch (B, vj, vk, vl, vm), vf, vg, Empty), s, t,
        Branch (B, va, vb, vc, vd)
        -> Branch
             (B, Branch (v, Branch (B, vj, vk, vl, vm), vf, vg, Empty), s, t,
               Branch (B, va, vb, vc, vd))
    | Branch
        (v, Branch (B, vj, vk, vl, vm), vf, vg, Branch (B, vi, vn, vo, vp)),
        s, t, Branch (B, va, vb, vc, vd)
        -> Branch
             (B, Branch
                   (v, Branch (B, vj, vk, vl, vm), vf, vg,
                     Branch (B, vi, vn, vo, vp)),
               s, t, Branch (B, va, vb, vc, vd));;

let rec rbt_comp_ins
  c f k v x4 = match c, f, k, v, x4 with
    c, f, k, v, Empty -> Branch (R, Empty, k, v, Empty)
    | c, f, k, v, Branch (B, l, x, y, r) ->
        (match c k x with Eq -> Branch (B, l, x, f k y v, r)
          | Lt -> balance (rbt_comp_ins c f k v l) x y r
          | Gt -> balance l x y (rbt_comp_ins c f k v r))
    | c, f, k, v, Branch (R, l, x, y, r) ->
        (match c k x with Eq -> Branch (R, l, x, f k y v, r)
          | Lt -> Branch (R, rbt_comp_ins c f k v l, x, y, r)
          | Gt -> Branch (R, l, x, y, rbt_comp_ins c f k v r));;

let rec paint c x1 = match c, x1 with c, Empty -> Empty
                | c, Branch (uu, l, k, v, r) -> Branch (c, l, k, v, r);;

let rec rbt_comp_insert_with_key c f k v t = paint B (rbt_comp_ins c f k v t);;

let rec rbt_comp_insert c = rbt_comp_insert_with_key c (fun _ _ nv -> nv);;

let rec impl_of _B (Mapping_RBT x) = x;;

let rec the (Some x2) = x2;;

let rec insertc _A
  xc xd xe =
    Mapping_RBT (rbt_comp_insert (the (ccompare _A)) xc xd (impl_of _A xe));;

let rec rbt_baliR
  t1 ab bb x3 = match t1, ab, bb, x3 with
    t1, ab, bb, Branch (R, t2, aa, ba, Branch (R, t3, a, b, t4)) ->
      Branch (R, Branch (B, t1, ab, bb, t2), aa, ba, Branch (B, t3, a, b, t4))
    | t1, ab, bb, Branch (R, Branch (R, t2, aa, ba, t3), a, b, Empty) ->
        Branch
          (R, Branch (B, t1, ab, bb, t2), aa, ba, Branch (B, t3, a, b, Empty))
    | t1, ab, bb,
        Branch (R, Branch (R, t2, aa, ba, t3), a, b, Branch (B, va, vb, vc, vd))
        -> Branch
             (R, Branch (B, t1, ab, bb, t2), aa, ba,
               Branch (B, t3, a, b, Branch (B, va, vb, vc, vd)))
    | t1, a, b, Empty -> Branch (B, t1, a, b, Empty)
    | t1, a, b, Branch (B, va, vb, vc, vd) ->
        Branch (B, t1, a, b, Branch (B, va, vb, vc, vd))
    | t1, a, b, Branch (v, Empty, vb, vc, Empty) ->
        Branch (B, t1, a, b, Branch (v, Empty, vb, vc, Empty))
    | t1, a, b, Branch (v, Branch (B, ve, vf, vg, vh), vb, vc, Empty) ->
        Branch
          (B, t1, a, b, Branch (v, Branch (B, ve, vf, vg, vh), vb, vc, Empty))
    | t1, a, b, Branch (v, Empty, vb, vc, Branch (B, vf, vg, vh, vi)) ->
        Branch
          (B, t1, a, b, Branch (v, Empty, vb, vc, Branch (B, vf, vg, vh, vi)))
    | t1, a, b,
        Branch
          (v, Branch (B, ve, vj, vk, vl), vb, vc, Branch (B, vf, vg, vh, vi))
        -> Branch
             (B, t1, a, b,
               Branch
                 (v, Branch (B, ve, vj, vk, vl), vb, vc,
                   Branch (B, vf, vg, vh, vi)));;

let rec equal_color x0 x1 = match x0, x1 with R, B -> false
                      | B, R -> false
                      | B, B -> true
                      | R, R -> true;;

let rec bheight
  = function Empty -> zero_nata
    | Branch (c, lt, k, v, rt) ->
        (if equal_color c B then suc (bheight lt) else bheight lt);;

let rec rbt_joinR
  l a b r =
    (if less_eq_nat (bheight l) (bheight r) then Branch (R, l, a, b, r)
      else (match l
             with Branch (R, la, ab, ba, ra) ->
               Branch (R, la, ab, ba, rbt_joinR ra a b r)
             | Branch (B, la, ab, ba, ra) ->
               rbt_baliR la ab ba (rbt_joinR ra a b r)));;

let rec rbt_baliL
  x0 a b t4 = match x0, a, b, t4 with
    Branch (R, Branch (R, t1, ab, bb, t2), aa, ba, t3), a, b, t4 ->
      Branch (R, Branch (B, t1, ab, bb, t2), aa, ba, Branch (B, t3, a, b, t4))
    | Branch (R, Empty, ab, bb, Branch (R, t2, aa, ba, t3)), a, b, t4 ->
        Branch
          (R, Branch (B, Empty, ab, bb, t2), aa, ba, Branch (B, t3, a, b, t4))
    | Branch
        (R, Branch (B, va, vb, vc, vd), ab, bb, Branch (R, t2, aa, ba, t3)),
        a, b, t4
        -> Branch
             (R, Branch (B, Branch (B, va, vb, vc, vd), ab, bb, t2), aa, ba,
               Branch (B, t3, a, b, t4))
    | Empty, a, b, t2 -> Branch (B, Empty, a, b, t2)
    | Branch (B, va, vb, vc, vd), a, b, t2 ->
        Branch (B, Branch (B, va, vb, vc, vd), a, b, t2)
    | Branch (v, Empty, vb, vc, Empty), a, b, t2 ->
        Branch (B, Branch (v, Empty, vb, vc, Empty), a, b, t2)
    | Branch (v, Empty, vb, vc, Branch (B, ve, vf, vg, vh)), a, b, t2 ->
        Branch
          (B, Branch (v, Empty, vb, vc, Branch (B, ve, vf, vg, vh)), a, b, t2)
    | Branch (v, Branch (B, vf, vg, vh, vi), vb, vc, Empty), a, b, t2 ->
        Branch
          (B, Branch (v, Branch (B, vf, vg, vh, vi), vb, vc, Empty), a, b, t2)
    | Branch
        (v, Branch (B, vf, vg, vh, vi), vb, vc, Branch (B, ve, vj, vk, vl)),
        a, b, t2
        -> Branch
             (B, Branch
                   (v, Branch (B, vf, vg, vh, vi), vb, vc,
                     Branch (B, ve, vj, vk, vl)),
               a, b, t2);;

let rec rbt_joinL
  l a b r =
    (if less_eq_nat (bheight r) (bheight l) then Branch (R, l, a, b, r)
      else (match r
             with Branch (R, la, ab, ba, ra) ->
               Branch (R, rbt_joinL l a b la, ab, ba, ra)
             | Branch (B, la, ab, ba, ra) ->
               rbt_baliL (rbt_joinL l a b la) ab ba ra));;

let rec rbt_join
  l a b r =
    (let bhl = bheight l in
     let bhr = bheight r in
      (if less_nat bhr bhl then paint B (rbt_joinR l a b r)
        else (if less_nat bhl bhr then paint B (rbt_joinL l a b r)
               else Branch (B, l, a, b, r))));;

let rec rbt_split_comp
  c x1 k = match c, x1, k with c, Empty, k -> (Empty, (None, Empty))
    | c, Branch (uu, l, a, b, r), x ->
        (match c x a with Eq -> (l, (Some b, r))
          | Lt ->
            (let (l1, (beta, l2)) = rbt_split_comp c l x in
              (l1, (beta, rbt_join l2 a b r)))
          | Gt ->
            (let (r1, (beta, r2)) = rbt_split_comp c r x in
              (rbt_join l a b r1, (beta, r2))));;

let rec folda
  f xa1 x = match f, xa1, x with f, Empty, x -> x
    | f, Branch (c, lt, k, v, rt), x -> folda f rt (f k v (folda f lt x));;

let rec rbt_comp_union_swap_rec
  c f gamma t1 t2 =
    (let bh1 = bheight t1 in
     let bh2 = bheight t2 in
     let (gammaa, (t2a, (bh2a, (t1a, _)))) =
       (if less_nat bh1 bh2 then (not gamma, (t1, (bh1, (t2, bh2))))
         else (gamma, (t2, (bh2, (t1, bh1)))))
       in
     let fa = (if gammaa then (fun k v va -> f k va v) else f) in
      (if less_nat bh2a (nat_of_integer (Z.of_int 4))
        then folda (rbt_comp_insert_with_key c fa) t2a t1a
        else (match t1a with Empty -> t2a
               | Branch (_, l1, a, b, r1) ->
                 (let (l2, (beta, r2)) = rbt_split_comp c t2a a in
                   rbt_join (rbt_comp_union_swap_rec c f gammaa l1 l2) a
                     (match beta with None -> b | Some ca -> fa a b ca)
                     (rbt_comp_union_swap_rec c f gammaa r1 r2)))));;

let rec rbt_comp_union_with_key
  c f t1 t2 = paint B (rbt_comp_union_swap_rec c f false t1 t2);;

let rec join _A
  xc xd xe =
    Mapping_RBT
      (rbt_comp_union_with_key (the (ccompare _A)) xc (impl_of _A xd)
        (impl_of _A xe));;

let rec list_insert
  equal x xs = (if list_member equal xs x then xs else x :: xs);;

let rec insertb _A
  xb xc = Abs_dlist (list_insert (the (ceq _A)) xb (list_of_dlist _A xc));;

let rec foldb _A x xc = fold x (list_of_dlist _A xc);;

let rec uniona _A = foldb _A (insertb _A);;

let rec memberc _A xa = list_member (the (ceq _A)) (list_of_dlist _A xa);;

let rec equal_option _A x0 x1 = match x0, x1 with None, Some x2 -> false
                          | Some x2, None -> false
                          | Some x2, Some y2 -> eq _A x2 y2
                          | None, None -> true;;

let rec rbt_comp_lookup
  c x1 k = match c, x1, k with c, Empty, k -> None
    | c, Branch (uu, l, x, y, r), k ->
        (match c k x with Eq -> Some y | Lt -> rbt_comp_lookup c l k
          | Gt -> rbt_comp_lookup c r k);;

let rec lookup _A xa = rbt_comp_lookup (the (ccompare _A)) (impl_of _A xa);;

let rec memberb _A t x = equal_option equal_unit (lookup _A t x) (Some ());;

let rec member (_A1, _A2)
  x xa1 = match x, xa1 with
    x, Set_Monad xs ->
      (match ceq _A1
        with None ->
          failwith "member Set_Monad: ceq = None"
            (fun _ -> member (_A1, _A2) x (Set_Monad xs))
        | Some eq -> list_member eq xs x)
    | xa, Complement x -> not (member (_A1, _A2) xa x)
    | x, RBT_set rbt -> memberb _A2 rbt x
    | x, DList_set dxs -> memberc _A1 dxs x
    | x, Collect_set a -> a x;;

let rec fst (x1, x2) = x1;;

let rec is_none = function None -> true
                  | Some x -> false;;

let rec filtera
  p x1 = match p, x1 with p, [] -> []
    | p, x :: xs -> (if p x then x :: filtera p xs else filtera p xs);;

let rec inter_list _A
  xb xc =
    Mapping_RBT
      (fold (fun k -> rbt_comp_insert (the (ccompare _A)) k ())
        (filtera
          (fun x ->
            not (is_none
                  (rbt_comp_lookup (the (ccompare _A)) (impl_of _A xb) x)))
          xc)
        Empty);;

let rec length_tailrec x0 n = match x0, n with [], n -> n
                         | x :: xs, n -> length_tailrec xs (suc n);;

let rec size_list xs = length_tailrec xs zero_nata;;

let rec map_prod f g (a, b) = (f a, g b);;

let rec divmod_nat
  m n = (let k = integer_of_nat m in
         let l = integer_of_nat n in
          map_prod nat_of_integer nat_of_integer
            (if Z.equal k Z.zero then (Z.zero, Z.zero)
              else (if Z.equal l Z.zero then (Z.zero, k)
                     else (fun k l -> if Z.equal Z.zero l then (Z.zero, l) else
                            Z.div_rem (Z.abs k) (Z.abs l))
                            k l)));;

let rec apfst f (x, y) = (f x, y);;

let rec rbtreeify_g
  n kvs =
    (if equal_nata n zero_nata || equal_nata n one_nata then (Empty, kvs)
      else (let (na, r) = divmod_nat n (nat_of_integer (Z.of_int 2)) in
             (if equal_nata r zero_nata
               then (let (t1, (k, v) :: kvsa) = rbtreeify_g na kvs in
                      apfst (fun a -> Branch (B, t1, k, v, a))
                        (rbtreeify_g na kvsa))
               else (let (t1, (k, v) :: kvsa) = rbtreeify_f na kvs in
                      apfst (fun a -> Branch (B, t1, k, v, a))
                        (rbtreeify_g na kvsa)))))
and rbtreeify_f
  n kvs =
    (if equal_nata n zero_nata then (Empty, kvs)
      else (if equal_nata n one_nata
             then (let (k, v) :: kvsa = kvs in
                    (Branch (R, Empty, k, v, Empty), kvsa))
             else (let (na, r) = divmod_nat n (nat_of_integer (Z.of_int 2)) in
                    (if equal_nata r zero_nata
                      then (let (t1, (k, v) :: kvsa) = rbtreeify_f na kvs in
                             apfst (fun a -> Branch (B, t1, k, v, a))
                               (rbtreeify_g na kvsa))
                      else (let (t1, (k, v) :: kvsa) = rbtreeify_f na kvs in
                             apfst (fun a -> Branch (B, t1, k, v, a))
                               (rbtreeify_f na kvsa))))));;

let rec rbtreeify kvs = fst (rbtreeify_g (suc (size_list kvs)) kvs);;

let rec gen_entries
  kvts x1 = match kvts, x1 with [], Empty -> []
    | (kv, t) :: kvts, Empty -> kv :: gen_entries kvts t
    | kvts, Branch (c, l, k, v, r) -> gen_entries (((k, v), r) :: kvts) l;;

let rec entries x = gen_entries [] x;;

let rec filterc _A
  xb xc = Mapping_RBT (rbtreeify (filtera xb (entries (impl_of _A xc))));;

let rec map_filter
  f x1 = match f, x1 with f, [] -> []
    | f, x :: xs ->
        (match f x with None -> map_filter f xs
          | Some y -> y :: map_filter f xs);;

let rec map_filter_comp_inter
  c f t1 t2 =
    map_filter
      (fun (k, v) ->
        (match rbt_comp_lookup c t1 k with None -> None
          | Some va -> Some (k, f k va v)))
      (entries t2);;

let rec is_rbt_empty
  t = (match t with Empty -> true | Branch (_, _, _, _, _) -> false);;

let rec rbt_split_min
  = function Empty -> failwith "undefined"
    | Branch (uu, l, a, b, r) ->
        (if is_rbt_empty l then (a, (b, r))
          else (let (aa, (ba, la)) = rbt_split_min l in
                 (aa, (ba, rbt_join la a b r))));;

let rec rbt_join2
  l r = (if is_rbt_empty r then l
          else (let (a, (b, c)) = rbt_split_min r in rbt_join l a b c));;

let rec rbt_comp_inter_swap_rec
  c f gamma t1 t2 =
    (let bh1 = bheight t1 in
     let bh2 = bheight t2 in
     let (gammaa, (t2a, (bh2a, (t1a, _)))) =
       (if less_nat bh1 bh2 then (not gamma, (t1, (bh1, (t2, bh2))))
         else (gamma, (t2, (bh2, (t1, bh1)))))
       in
     let fa = (if gammaa then (fun k v va -> f k va v) else f) in
      (if less_nat bh2a (nat_of_integer (Z.of_int 4))
        then rbtreeify (map_filter_comp_inter c fa t1a t2a)
        else (match t1a with Empty -> Empty
               | Branch (_, l1, a, b, r1) ->
                 (let (l2, (beta, r2)) = rbt_split_comp c t2a a in
                  let l = rbt_comp_inter_swap_rec c f gammaa l1 l2 in
                  let r = rbt_comp_inter_swap_rec c f gammaa r1 r2 in
                   (match beta with None -> rbt_join2 l r
                     | Some ba -> rbt_join l a (fa a b ba) r)))));;

let rec rbt_comp_inter_with_key
  c f t1 t2 = paint B (rbt_comp_inter_swap_rec c f false t1 t2);;

let rec meet _A
  xc xd xe =
    Mapping_RBT
      (rbt_comp_inter_with_key (the (ccompare _A)) xc (impl_of _A xd)
        (impl_of _A xe));;

let rec filterb _A xb xc = Abs_dlist (filtera xb (list_of_dlist _A xc));;

let rec inf_set (_A1, _A2)
  g ga = match g, ga with
    RBT_set rbt1, Set_Monad xs ->
      (match ccompare _A2
        with None ->
          failwith "inter RBT_set Set_Monad: ccompare = None"
            (fun _ -> inf_set (_A1, _A2) (RBT_set rbt1) (Set_Monad xs))
        | Some _ -> RBT_set (inter_list _A2 rbt1 xs))
    | Set_Monad xs, RBT_set rbt1 ->
        (match ccompare _A2
          with None ->
            failwith "inter Set_Monad RBT_set: ccompare = None"
              (fun _ -> inf_set (_A1, _A2) (RBT_set rbt1) (Set_Monad xs))
          | Some _ -> RBT_set (inter_list _A2 rbt1 xs))
    | Set_Monad xs, DList_set dxs2 ->
        (match ceq _A1
          with None ->
            failwith "inter Set_Monad DList_set: ceq = None"
              (fun _ -> inf_set (_A1, _A2) (Set_Monad xs) (DList_set dxs2))
          | Some eq -> DList_set (filterb _A1 (list_member eq xs) dxs2))
    | Set_Monad xs1, Set_Monad xs2 ->
        (match ceq _A1
          with None ->
            failwith "inter Set_Monad Set_Monad: ceq = None"
              (fun _ -> inf_set (_A1, _A2) (Set_Monad xs1) (Set_Monad xs2))
          | Some eq -> Set_Monad (filtera (list_member eq xs2) xs1))
    | RBT_set rbt, DList_set dxs ->
        (match ccompare _A2
          with None ->
            failwith "inter RBT_set DList_set: ccompare = None"
              (fun _ -> inf_set (_A1, _A2) (RBT_set rbt) (DList_set dxs))
          | Some _ ->
            (match ceq _A1
              with None ->
                failwith "inter RBT_set DList_set: ceq = None"
                  (fun _ -> inf_set (_A1, _A2) (RBT_set rbt) (DList_set dxs))
              | Some _ -> RBT_set (inter_list _A2 rbt (list_of_dlist _A1 dxs))))
    | RBT_set rbt1, RBT_set rbt2 ->
        (match ccompare _A2
          with None ->
            failwith "inter RBT_set RBT_set: ccompare = None"
              (fun _ -> inf_set (_A1, _A2) (RBT_set rbt1) (RBT_set rbt2))
          | Some _ -> RBT_set (meet _A2 (fun _ _ -> id) rbt1 rbt2))
    | DList_set dxs1, Set_Monad xs ->
        (match ceq _A1
          with None ->
            failwith "inter DList_set Set_Monad: ceq = None"
              (fun _ -> inf_set (_A1, _A2) (DList_set dxs1) (Set_Monad xs))
          | Some eq -> DList_set (filterb _A1 (list_member eq xs) dxs1))
    | DList_set dxs1, DList_set dxs2 ->
        (match ceq _A1
          with None ->
            failwith "inter DList_set DList_set: ceq = None"
              (fun _ -> inf_set (_A1, _A2) (DList_set dxs1) (DList_set dxs2))
          | Some _ -> DList_set (filterb _A1 (memberc _A1 dxs2) dxs1))
    | DList_set dxs, RBT_set rbt ->
        (match ccompare _A2
          with None ->
            failwith "inter DList_set RBT_set: ccompare = None"
              (fun _ -> inf_set (_A1, _A2) (DList_set dxs) (RBT_set rbt))
          | Some _ ->
            (match ceq _A1
              with None ->
                failwith "inter DList_set RBT_set: ceq = None"
                  (fun _ -> inf_set (_A1, _A2) (DList_set dxs) (RBT_set rbt))
              | Some _ -> RBT_set (inter_list _A2 rbt (list_of_dlist _A1 dxs))))
    | Complement ba, Complement b -> Complement (sup_set (_A1, _A2) ba b)
    | g, RBT_set rbt2 ->
        (match ccompare _A2
          with None ->
            failwith "inter RBT_set2: ccompare = None"
              (fun _ -> inf_set (_A1, _A2) g (RBT_set rbt2))
          | Some _ ->
            RBT_set
              (filterc _A2 (comp (fun x -> member (_A1, _A2) x g) fst) rbt2))
    | RBT_set rbt1, g ->
        (match ccompare _A2
          with None ->
            failwith "inter RBT_set1: ccompare = None"
              (fun _ -> inf_set (_A1, _A2) (RBT_set rbt1) g)
          | Some _ ->
            RBT_set
              (filterc _A2 (comp (fun x -> member (_A1, _A2) x g) fst) rbt1))
    | h, DList_set dxs2 ->
        (match ceq _A1
          with None ->
            failwith "inter DList_set2: ceq = None"
              (fun _ -> inf_set (_A1, _A2) h (DList_set dxs2))
          | Some _ ->
            DList_set (filterb _A1 (fun x -> member (_A1, _A2) x h) dxs2))
    | DList_set dxs1, h ->
        (match ceq _A1
          with None ->
            failwith "inter DList_set1: ceq = None"
              (fun _ -> inf_set (_A1, _A2) (DList_set dxs1) h)
          | Some _ ->
            DList_set (filterb _A1 (fun x -> member (_A1, _A2) x h) dxs1))
    | i, Set_Monad xs -> Set_Monad (filtera (fun x -> member (_A1, _A2) x i) xs)
    | Set_Monad xs, i -> Set_Monad (filtera (fun x -> member (_A1, _A2) x i) xs)
    | j, Collect_set a -> Collect_set (fun x -> a x && member (_A1, _A2) x j)
    | Collect_set a, j -> Collect_set (fun x -> a x && member (_A1, _A2) x j)
and sup_set (_A1, _A2)
  ba b = match ba, b with
    ba, Complement b -> Complement (inf_set (_A1, _A2) (uminus_set ba) b)
    | Complement ba, b -> Complement (inf_set (_A1, _A2) ba (uminus_set b))
    | RBT_set rbt1, RBT_set rbt2 ->
        (match ccompare _A2
          with None ->
            failwith "union RBT_set RBT_set: ccompare = None"
              (fun _ -> sup_set (_A1, _A2) (RBT_set rbt1) (RBT_set rbt2))
          | Some _ -> RBT_set (join _A2 (fun _ _ -> id) rbt1 rbt2))
    | RBT_set rbt, DList_set dxs ->
        (match ccompare _A2
          with None ->
            failwith "union RBT_set DList_set: ccompare = None"
              (fun _ -> sup_set (_A1, _A2) (RBT_set rbt) (DList_set dxs))
          | Some _ ->
            (match ceq _A1
              with None ->
                failwith "union RBT_set DList_set: ceq = None"
                  (fun _ -> sup_set (_A1, _A2) (RBT_set rbt) (DList_set dxs))
              | Some _ ->
                RBT_set (foldb _A1 (fun k -> insertc _A2 k ()) dxs rbt)))
    | DList_set dxs, RBT_set rbt ->
        (match ccompare _A2
          with None ->
            failwith "union DList_set RBT_set: ccompare = None"
              (fun _ -> sup_set (_A1, _A2) (RBT_set rbt) (DList_set dxs))
          | Some _ ->
            (match ceq _A1
              with None ->
                failwith "union DList_set RBT_set: ceq = None"
                  (fun _ -> sup_set (_A1, _A2) (RBT_set rbt) (DList_set dxs))
              | Some _ ->
                RBT_set (foldb _A1 (fun k -> insertc _A2 k ()) dxs rbt)))
    | DList_set dxs1, DList_set dxs2 ->
        (match ceq _A1
          with None ->
            failwith "union DList_set DList_set: ceq = None"
              (fun _ -> sup_set (_A1, _A2) (DList_set dxs1) (DList_set dxs2))
          | Some _ -> DList_set (uniona _A1 dxs1 dxs2))
    | Set_Monad zs, RBT_set rbt2 ->
        (match ccompare _A2
          with None ->
            failwith "union Set_Monad RBT_set: ccompare = None"
              (fun _ -> sup_set (_A1, _A2) (Set_Monad zs) (RBT_set rbt2))
          | Some _ -> RBT_set (fold (fun k -> insertc _A2 k ()) zs rbt2))
    | RBT_set rbt1, Set_Monad zs ->
        (match ccompare _A2
          with None ->
            failwith "union RBT_set Set_Monad: ccompare = None"
              (fun _ -> sup_set (_A1, _A2) (RBT_set rbt1) (Set_Monad zs))
          | Some _ -> RBT_set (fold (fun k -> insertc _A2 k ()) zs rbt1))
    | Set_Monad ws, DList_set dxs2 ->
        (match ceq _A1
          with None ->
            failwith "union Set_Monad DList_set: ceq = None"
              (fun _ -> sup_set (_A1, _A2) (Set_Monad ws) (DList_set dxs2))
          | Some _ -> DList_set (fold (insertb _A1) ws dxs2))
    | DList_set dxs1, Set_Monad ws ->
        (match ceq _A1
          with None ->
            failwith "union DList_set Set_Monad: ceq = None"
              (fun _ -> sup_set (_A1, _A2) (DList_set dxs1) (Set_Monad ws))
          | Some _ -> DList_set (fold (insertb _A1) ws dxs1))
    | Set_Monad xs, Set_Monad ys -> Set_Monad (xs @ ys)
    | b, Collect_set a -> Collect_set (fun x -> a x || member (_A1, _A2) x b)
    | Collect_set a, b -> Collect_set (fun x -> a x || member (_A1, _A2) x b);;

let rec filter (_A1, _A2) p a = inf_set (_A1, _A2) a (Collect_set p);;

let rec fun_upda equal f aa b a = (if equal aa a then b else f a);;

let rec balance_right
  a k x xa3 = match a, k, x, xa3 with
    a, k, x, Branch (R, b, s, y, c) ->
      Branch (R, a, k, x, Branch (B, b, s, y, c))
    | Branch (B, a, k, x, b), s, y, Empty ->
        balance (Branch (R, a, k, x, b)) s y Empty
    | Branch (B, a, k, x, b), s, y, Branch (B, va, vb, vc, vd) ->
        balance (Branch (R, a, k, x, b)) s y (Branch (B, va, vb, vc, vd))
    | Branch (R, a, k, x, Branch (B, b, s, y, c)), t, z, Empty ->
        Branch (R, balance (paint R a) k x b, s, y, Branch (B, c, t, z, Empty))
    | Branch (R, a, k, x, Branch (B, b, s, y, c)), t, z,
        Branch (B, va, vb, vc, vd)
        -> Branch
             (R, balance (paint R a) k x b, s, y,
               Branch (B, c, t, z, Branch (B, va, vb, vc, vd)))
    | Empty, k, x, Empty -> Empty
    | Branch (R, va, vb, vc, Empty), k, x, Empty -> Empty
    | Branch (R, va, vb, vc, Branch (R, ve, vf, vg, vh)), k, x, Empty -> Empty
    | Empty, k, x, Branch (B, va, vb, vc, vd) -> Empty
    | Branch (R, ve, vf, vg, Empty), k, x, Branch (B, va, vb, vc, vd) -> Empty
    | Branch (R, ve, vf, vg, Branch (R, vi, vj, vk, vl)), k, x,
        Branch (B, va, vb, vc, vd)
        -> Empty;;

let rec balance_left
  x0 s y c = match x0, s, y, c with
    Branch (R, a, k, x, b), s, y, c ->
      Branch (R, Branch (B, a, k, x, b), s, y, c)
    | Empty, k, x, Branch (B, a, s, y, b) ->
        balance Empty k x (Branch (R, a, s, y, b))
    | Branch (B, va, vb, vc, vd), k, x, Branch (B, a, s, y, b) ->
        balance (Branch (B, va, vb, vc, vd)) k x (Branch (R, a, s, y, b))
    | Empty, k, x, Branch (R, Branch (B, a, s, y, b), t, z, c) ->
        Branch (R, Branch (B, Empty, k, x, a), s, y, balance b t z (paint R c))
    | Branch (B, va, vb, vc, vd), k, x,
        Branch (R, Branch (B, a, s, y, b), t, z, c)
        -> Branch
             (R, Branch (B, Branch (B, va, vb, vc, vd), k, x, a), s, y,
               balance b t z (paint R c))
    | Empty, k, x, Empty -> Empty
    | Empty, k, x, Branch (R, Empty, vb, vc, vd) -> Empty
    | Empty, k, x, Branch (R, Branch (R, ve, vf, vg, vh), vb, vc, vd) -> Empty
    | Branch (B, va, vb, vc, vd), k, x, Empty -> Empty
    | Branch (B, va, vb, vc, vd), k, x, Branch (R, Empty, vf, vg, vh) -> Empty
    | Branch (B, va, vb, vc, vd), k, x,
        Branch (R, Branch (R, vi, vj, vk, vl), vf, vg, vh)
        -> Empty;;

let rec combine
  xa0 x = match xa0, x with Empty, x -> x
    | Branch (v, va, vb, vc, vd), Empty -> Branch (v, va, vb, vc, vd)
    | Branch (R, a, k, x, b), Branch (R, c, s, y, d) ->
        (match combine b c
          with Empty -> Branch (R, a, k, x, Branch (R, Empty, s, y, d))
          | Branch (R, b2, t, z, c2) ->
            Branch (R, Branch (R, a, k, x, b2), t, z, Branch (R, c2, s, y, d))
          | Branch (B, b2, t, z, c2) ->
            Branch (R, a, k, x, Branch (R, Branch (B, b2, t, z, c2), s, y, d)))
    | Branch (B, a, k, x, b), Branch (B, c, s, y, d) ->
        (match combine b c
          with Empty -> balance_left a k x (Branch (B, Empty, s, y, d))
          | Branch (R, b2, t, z, c2) ->
            Branch (R, Branch (B, a, k, x, b2), t, z, Branch (B, c2, s, y, d))
          | Branch (B, b2, t, z, c2) ->
            balance_left a k x (Branch (B, Branch (B, b2, t, z, c2), s, y, d)))
    | Branch (B, va, vb, vc, vd), Branch (R, b, k, x, c) ->
        Branch (R, combine (Branch (B, va, vb, vc, vd)) b, k, x, c)
    | Branch (R, a, k, x, b), Branch (B, va, vb, vc, vd) ->
        Branch (R, a, k, x, combine b (Branch (B, va, vb, vc, vd)));;

let rec rbt_comp_del
  c x xa2 = match c, x, xa2 with c, x, Empty -> Empty
    | c, x, Branch (uu, a, y, s, b) ->
        (match c x y with Eq -> combine a b
          | Lt -> rbt_comp_del_from_left c x a y s b
          | Gt -> rbt_comp_del_from_right c x a y s b)
and rbt_comp_del_from_left
  c x xa2 y s b = match c, x, xa2, y, s, b with
    c, x, Branch (B, lt, z, v, rt), y, s, b ->
      balance_left (rbt_comp_del c x (Branch (B, lt, z, v, rt))) y s b
    | c, x, Empty, y, s, b -> Branch (R, rbt_comp_del c x Empty, y, s, b)
    | c, x, Branch (R, va, vb, vc, vd), y, s, b ->
        Branch (R, rbt_comp_del c x (Branch (R, va, vb, vc, vd)), y, s, b)
and rbt_comp_del_from_right
  c x a y s xa5 = match c, x, a, y, s, xa5 with
    c, x, a, y, s, Branch (B, lt, z, v, rt) ->
      balance_right a y s (rbt_comp_del c x (Branch (B, lt, z, v, rt)))
    | c, x, a, y, s, Empty -> Branch (R, a, y, s, rbt_comp_del c x Empty)
    | c, x, a, y, s, Branch (R, va, vb, vc, vd) ->
        Branch (R, a, y, s, rbt_comp_del c x (Branch (R, va, vb, vc, vd)));;

let rec rbt_comp_delete c k t = paint B (rbt_comp_del c k t);;

let rec delete _A
  xb xc = Mapping_RBT (rbt_comp_delete (the (ccompare _A)) xb (impl_of _A xc));;

let rec list_remove1
  equal x xa2 = match equal, x, xa2 with equal, x, [] -> []
    | equal, x, y :: xs ->
        (if equal x y then xs else y :: list_remove1 equal x xs);;

let rec removea _A
  xb xc = Abs_dlist (list_remove1 (the (ceq _A)) xb (list_of_dlist _A xc));;

let rec insert (_A1, _A2)
  xa x1 = match xa, x1 with
    xa, Complement x -> Complement (remove (_A1, _A2) xa x)
    | x, RBT_set rbt ->
        (match ccompare _A2
          with None ->
            failwith "insert RBT_set: ccompare = None"
              (fun _ -> insert (_A1, _A2) x (RBT_set rbt))
          | Some _ -> RBT_set (insertc _A2 x () rbt))
    | x, DList_set dxs ->
        (match ceq _A1
          with None ->
            failwith "insert DList_set: ceq = None"
              (fun _ -> insert (_A1, _A2) x (DList_set dxs))
          | Some _ -> DList_set (insertb _A1 x dxs))
    | x, Set_Monad xs -> Set_Monad (x :: xs)
    | x, Collect_set a ->
        (match ceq _A1
          with None ->
            failwith "insert Collect_set: ceq = None"
              (fun _ -> insert (_A1, _A2) x (Collect_set a))
          | Some eq -> Collect_set (fun_upda eq a x true))
and remove (_A1, _A2)
  x xa1 = match x, xa1 with
    x, Complement a -> Complement (insert (_A1, _A2) x a)
    | x, RBT_set rbt ->
        (match ccompare _A2
          with None ->
            failwith "remove RBT_set: ccompare = None"
              (fun _ -> remove (_A1, _A2) x (RBT_set rbt))
          | Some _ -> RBT_set (delete _A2 x rbt))
    | x, DList_set dxs ->
        (match ceq _A1
          with None ->
            failwith "remove DList_set: ceq = None"
              (fun _ -> remove (_A1, _A2) x (DList_set dxs))
          | Some _ -> DList_set (removea _A1 x dxs))
    | x, Collect_set a ->
        (match ceq _A1
          with None ->
            failwith "remove Collect: ceq = None"
              (fun _ -> remove (_A1, _A2) x (Collect_set a))
          | Some eq -> Collect_set (fun_upda eq a x false));;

let rec numeral _A
  = function One -> one _A.one_numeral
    | Bit0 n ->
        (let m = numeral _A n in
          plus _A.semigroup_add_numeral.plus_semigroup_add m m)
    | Bit1 n ->
        (let m = numeral _A n in
          plus _A.semigroup_add_numeral.plus_semigroup_add
            (plus _A.semigroup_add_numeral.plus_semigroup_add m m)
            (one _A.one_numeral));;

let rec other
  k = (if equal_bit0a finite_num1 k (one_bit0a finite_num1)
        then numeral (numeral_bit0 (card_UNIV_num1, finite_num1)) (Bit0 One)
        else one_bit0a finite_num1);;

let rec remdups _A
  = function [] -> []
    | x :: xs ->
        (if membera _A xs x then remdups _A xs else x :: remdups _A xs);;

let rec sane_remdups _A = comp (comp rev (remdups _A)) rev;;

let rec sane_union _A l r = rev (union _A r (rev l));;

let rec fvi_trm
  b x1 = match b, x1 with
    b, Var x -> (if less_eq_nat b x then [minus_nata x b] else [])
    | b, Const uu -> []
    | b, Plus (x, y) -> sane_union equal_nat (fvi_trm b x) (fvi_trm b y)
    | b, Minus (x, y) -> sane_union equal_nat (fvi_trm b x) (fvi_trm b y)
    | b, UMinus x -> fvi_trm b x
    | b, Mult (x, y) -> sane_union equal_nat (fvi_trm b x) (fvi_trm b y)
    | b, Div (x, y) -> sane_union equal_nat (fvi_trm b x) (fvi_trm b y)
    | b, Mod (x, y) -> sane_union equal_nat (fvi_trm b x) (fvi_trm b y)
    | b, F2i x -> fvi_trm b x
    | b, I2f x -> fvi_trm b x;;

let rec fvi_tra
  i x1 = match i, x1 with
    i, Pred (r, ts) -> sane_remdups equal_nat (maps (fvi_trm i) ts)
    | i, ExtendEq (alpha, x, t) ->
        sane_union equal_nat (fvi_tra i alpha)
          (sane_union equal_nat (fvi_trm i (Var x)) (fvi_trm i t))
    | i, FilterEq (alpha, neg, t1, t2) ->
        sane_union equal_nat
          (sane_union equal_nat (fvi_tra i alpha) (fvi_trm i t1)) (fvi_trm i t2)
    | i, Equality (t1, t2) -> sane_union equal_nat (fvi_trm i t1) (fvi_trm i t2)
    | i, Union (alpha, beta) ->
        sane_union equal_nat (fvi_tra i alpha) (fvi_tra i beta)
    | i, Join (alpha, beta) ->
        sane_union equal_nat (fvi_tra i alpha) (fvi_tra i beta)
    | i, AntiJoin (alpha, beta) ->
        sane_union equal_nat (fvi_tra i alpha) (fvi_tra i beta)
    | i, Exists alpha -> fvi_tra (plus_nata i one_nata) alpha
    | ia, Next (i, beta) -> fvi_tra ia beta
    | ia, Prev (i, beta) -> fvi_tra ia beta
    | ia, Since (alpha, i, beta) ->
        sane_union equal_nat (fvi_tra ia alpha) (fvi_tra ia beta)
    | ia, Until (alpha, i, beta) ->
        sane_union equal_nat (fvi_tra ia alpha) (fvi_tra ia beta)
    | ia, NegSince (alpha, i, beta) ->
        sane_union equal_nat (fvi_tra ia alpha) (fvi_tra ia beta)
    | ia, NegUntil (alpha, i, beta) ->
        sane_union equal_nat (fvi_tra ia alpha) (fvi_tra ia beta);;

let rec fv_tra alpha = fvi_tra zero_nata alpha;;

let rec rep_tpset (Abs_tpset x) = x;;

let rec emptya _A = Mapping_RBT Empty;;

let rec empty _A = Abs_dlist [];;

let rec set_empty_choose (_A1, _A2)
  = (match ccompare _A2
      with None ->
        (match ceq _A1 with None -> Set_Monad []
          | Some _ -> DList_set (empty _A1))
      | Some _ -> RBT_set (emptya _A2));;

let rec set_empty (_A1, _A2)
  = function Set_Collect -> Collect_set (fun _ -> false)
    | Set_DList -> DList_set (empty _A1)
    | Set_RBT -> RBT_set (emptya _A2)
    | Set_Monada -> Set_Monad []
    | Set_Choose -> set_empty_choose (_A1, _A2);;

let rec set_aux (_A1, _A2)
  = function Set_Monada -> (fun a -> Set_Monad a)
    | Set_Choose ->
        (match ccompare _A2
          with None ->
            (match ceq _A1 with None -> (fun a -> Set_Monad a)
              | Some _ ->
                foldl (fun s x -> insert (_A1, _A2) x s)
                  (DList_set (empty _A1)))
          | Some _ ->
            foldl (fun s x -> insert (_A1, _A2) x s) (RBT_set (emptya _A2)))
    | impl ->
        foldl (fun s x -> insert (_A1, _A2) x s) (set_empty (_A1, _A2) impl);;

let rec set (_A1, _A2, _A3)
  xs = set_aux (_A1, _A2) (of_phantom (set_impl _A3)) xs;;

let rec set_of x = set (ceq_nat, ccompare_nat, set_impl_nat) (rep_tpset x);;

let rec equal_order x0 x1 = match x0, x1 with Lt, Gt -> false
                      | Gt, Lt -> false
                      | Eq, Gt -> false
                      | Gt, Eq -> false
                      | Eq, Lt -> false
                      | Lt, Eq -> false
                      | Gt, Gt -> true
                      | Lt, Lt -> true
                      | Eq, Eq -> true;;

let rec generator (Generator x) = x;;

let rec has_next g = fst (generator g);;

let rec next g = snd (generator g);;

let rec sorted_list_subset_fusion
  less eq g1 g2 s1 s2 =
    (if has_next g1 s1
      then (let (x, s1a) = next g1 s1 in
             has_next g2 s2 &&
               (let (y, s2a) = next g2 s2 in
                 (if eq x y then sorted_list_subset_fusion less eq g1 g2 s1a s2a
                   else less y x &&
                          sorted_list_subset_fusion less eq g1 g2 s1 s2a)))
      else true);;

let rec list_all_fusion
  g p s =
    (if has_next g s
      then (let (x, sa) = next g s in p x && list_all_fusion g p sa)
      else true);;

let rec rbt_keys_next
  = function ((k, t) :: kts, Empty) -> (k, (kts, t))
    | (kts, Branch (c, l, k, v, r)) -> rbt_keys_next ((k, r) :: kts, l);;

let rec rbt_has_next = function ([], Empty) -> false
                       | (vb :: vc, va) -> true
                       | (v, Branch (vb, vc, vd, ve, vf)) -> true;;

let rbt_keys_generator :
  ('a, (('a * ('a, 'b) rbt) list * ('a, 'b) rbt)) generator
  = Generator (rbt_has_next, rbt_keys_next);;

let rec lt_of_comp
  acomp x y = (match acomp x y with Eq -> false | Lt -> true | Gt -> false);;

let rec dlist_all _A x xc = list_all x (list_of_dlist _A xc);;

let rec rbt_init x = ([], x);;

let rec init _A xa = rbt_init (impl_of _A xa);;

let rec collect _A
  p = (match cEnum _A with None -> Collect_set p
        | Some (enum, _) -> Set_Monad (filtera p enum));;

let rec less_eq_set (_A1, _A2, _A3)
  x0 b = match x0, b with
    RBT_set rbt1, RBT_set rbt2 ->
      (match ccompare _A3
        with None ->
          failwith "subset RBT_set RBT_set: ccompare = None"
            (fun _ -> less_eq_set (_A1, _A2, _A3) (RBT_set rbt1) (RBT_set rbt2))
        | Some c ->
          (match ceq _A2
            with None ->
              sorted_list_subset_fusion (lt_of_comp c)
                (fun x y -> equal_order (c x y) Eq) rbt_keys_generator
                rbt_keys_generator (init _A3 rbt1) (init _A3 rbt2)
            | Some eq ->
              sorted_list_subset_fusion (lt_of_comp c) eq rbt_keys_generator
                rbt_keys_generator (init _A3 rbt1) (init _A3 rbt2)))
    | Complement a1, Complement a2 -> less_eq_set (_A1, _A2, _A3) a2 a1
    | Collect_set p, Complement a ->
        less_eq_set (_A1, _A2, _A3) a (collect _A1 (fun x -> not (p x)))
    | RBT_set rbt, b ->
        (match ccompare _A3
          with None ->
            failwith "subset RBT_set1: ccompare = None"
              (fun _ -> less_eq_set (_A1, _A2, _A3) (RBT_set rbt) b)
          | Some _ ->
            list_all_fusion rbt_keys_generator (fun x -> member (_A2, _A3) x b)
              (init _A3 rbt))
    | DList_set dxs, c ->
        (match ceq _A2
          with None ->
            failwith "subset DList_set1: ceq = None"
              (fun _ -> less_eq_set (_A1, _A2, _A3) (DList_set dxs) c)
          | Some _ -> dlist_all _A2 (fun x -> member (_A2, _A3) x c) dxs)
    | Set_Monad xs, c -> list_all (fun x -> member (_A2, _A3) x c) xs;;

let rec is_Const = function Var x1 -> false
                   | Const x2 -> true
                   | Plus (x31, x32) -> false
                   | Minus (x41, x42) -> false
                   | UMinus x5 -> false
                   | Mult (x61, x62) -> false
                   | Div (x71, x72) -> false
                   | Mod (x81, x82) -> false
                   | F2i x9 -> false
                   | I2f x10 -> false;;

let rec list_all2_fusion
  p g1 g2 s1 s2 =
    (if has_next g1 s1
      then has_next g2 s2 &&
             (let (x, s1a) = next g1 s1 in
              let (y, s2a) = next g2 s2 in
               p x y && list_all2_fusion p g1 g2 s1a s2a)
      else not (has_next g2 s2));;

let rec set_eq (_A1, _A2, _A3)
  a b = match a, b with
    RBT_set rbt1, RBT_set rbt2 ->
      (match ccompare _A3
        with None ->
          failwith "set_eq RBT_set RBT_set: ccompare = None"
            (fun _ -> set_eq (_A1, _A2, _A3) (RBT_set rbt1) (RBT_set rbt2))
        | Some c ->
          (match ceq _A2
            with None ->
              list_all2_fusion (fun x y -> equal_order (c x y) Eq)
                rbt_keys_generator rbt_keys_generator (init _A3 rbt1)
                (init _A3 rbt2)
            | Some eq ->
              list_all2_fusion eq rbt_keys_generator rbt_keys_generator
                (init _A3 rbt1) (init _A3 rbt2)))
    | Complement a, Complement b -> set_eq (_A1, _A2, _A3) a b
    | a, b ->
        less_eq_set (_A1, _A2, _A3) a b && less_eq_set (_A1, _A2, _A3) b a;;

let rec is_Var = function Var x1 -> true
                 | Const x2 -> false
                 | Plus (x31, x32) -> false
                 | Minus (x41, x42) -> false
                 | UMinus x5 -> false
                 | Mult (x61, x62) -> false
                 | Div (x71, x72) -> false
                 | Mod (x81, x82) -> false
                 | F2i x9 -> false
                 | I2f x10 -> false;;

let rec fvi_trma
  b x1 = match b, x1 with
    b, Var x ->
      (if less_eq_nat b x
        then insert (ceq_nat, ccompare_nat) (minus_nata x b)
               (set_empty (ceq_nat, ccompare_nat) (of_phantom set_impl_nata))
        else set_empty (ceq_nat, ccompare_nat) (of_phantom set_impl_nata))
    | b, Const uu ->
        set_empty (ceq_nat, ccompare_nat) (of_phantom set_impl_nata)
    | b, Plus (x, y) ->
        sup_set (ceq_nat, ccompare_nat) (fvi_trma b x) (fvi_trma b y)
    | b, Minus (x, y) ->
        sup_set (ceq_nat, ccompare_nat) (fvi_trma b x) (fvi_trma b y)
    | b, UMinus x -> fvi_trma b x
    | b, Mult (x, y) ->
        sup_set (ceq_nat, ccompare_nat) (fvi_trma b x) (fvi_trma b y)
    | b, Div (x, y) ->
        sup_set (ceq_nat, ccompare_nat) (fvi_trma b x) (fvi_trma b y)
    | b, Mod (x, y) ->
        sup_set (ceq_nat, ccompare_nat) (fvi_trma b x) (fvi_trma b y)
    | b, F2i x -> fvi_trma b x
    | b, I2f x -> fvi_trma b x;;

let rec superset _A xs = list_all (membera _A xs);;

let rec wf_tra
  = function Pred (r, ts) -> list_all (fun t -> is_Const t || is_Var t) ts
    | ExtendEq (alpha, x, t) ->
        wf_tra alpha &&
          less_eq_set (cenum_nat, ceq_nat, ccompare_nat) (fvi_trma zero_nata t)
            (set (ceq_nat, ccompare_nat, set_impl_nat) (fv_tra alpha))
    | FilterEq (alpha, neg, t1, t2) ->
        wf_tra alpha &&
          (less_eq_set (cenum_nat, ceq_nat, ccompare_nat)
             (fvi_trma zero_nata t1)
             (set (ceq_nat, ccompare_nat, set_impl_nat) (fv_tra alpha)) &&
            less_eq_set (cenum_nat, ceq_nat, ccompare_nat)
              (fvi_trma zero_nata t2)
              (set (ceq_nat, ccompare_nat, set_impl_nat) (fv_tra alpha)))
    | Equality (t1, t2) ->
        is_Const t1 && is_Const t2 ||
          (is_Var t1 || is_Var t2) && (is_Const t1 || is_Const t2)
    | Union (alpha, beta) ->
        wf_tra alpha &&
          (wf_tra beta &&
            set_eq (cenum_nat, ceq_nat, ccompare_nat)
              (set (ceq_nat, ccompare_nat, set_impl_nat) (fv_tra alpha))
              (set (ceq_nat, ccompare_nat, set_impl_nat) (fv_tra beta)))
    | Join (alpha, beta) -> wf_tra alpha && wf_tra beta
    | AntiJoin (alpha, beta) ->
        wf_tra alpha &&
          (wf_tra beta && superset equal_nat (fv_tra alpha) (fv_tra beta))
    | Exists alpha -> wf_tra alpha
    | Next (i, beta) -> wf_tra beta
    | Prev (i, beta) -> wf_tra beta
    | Since (alpha, i, beta) ->
        wf_tra alpha &&
          (wf_tra beta && superset equal_nat (fv_tra beta) (fv_tra alpha))
    | Until (alpha, i, beta) ->
        wf_tra alpha &&
          (wf_tra beta && superset equal_nat (fv_tra beta) (fv_tra alpha))
    | NegSince (alpha, i, beta) ->
        wf_tra alpha &&
          (wf_tra beta && superset equal_nat (fv_tra beta) (fv_tra alpha))
    | NegUntil (alpha, i, beta) ->
        wf_tra alpha &&
          (wf_tra beta && superset equal_nat (fv_tra beta) (fv_tra alpha));;

let rec tpi_s2 (TPI (x1, x2, x3, x4, x5)) = x4;;

let rec tpi_s1 (TPI (x1, x2, x3, x4, x5)) = x3;;

let rec first_open r = find (fun ra -> not (tpi_s1 ra && tpi_s2 ra)) r;;

let rec tpi_k (TPI (x1, x2, x3, x4, x5)) = x1;;

let rec tpi_bk (TPI (x1, x2, x3, x4, x5)) = x5;;

let rec less_eq_enat q x1 = match q, x1 with Enat m, Enat n -> less_eq_nat m n
                       | q, Infinity_enat -> true
                       | Infinity_enat, Enat n -> false;;

let rec tpi_box (TPI (x1, x2, x3, x4, x5)) = x2;;

let zero_enat : enat = Enat zero_nata;;

let rec minus_enat
  x0 n = match x0, n with Enat a, Enat b -> Enat (minus_nata a b)
    | Infinity_enat, n -> Infinity_enat
    | Enat a, Infinity_enat -> zero_enat;;

let rec less_enat x0 q = match x0, q with Enat m, Enat n -> less_nat m n
                    | Enat m, Infinity_enat -> true
                    | Infinity_enat, q -> false;;

let rec rep_I (Abs_I x) = x;;

let rec right x = snd (rep_I x);;

let rec left x = fst (rep_I x);;

let rec box_fails
  bi bj i =
    (let (li, ui) = bi in
     let (lj, uj) = bj in
      less_enat ui (Enat li) ||
        (less_enat uj (Enat lj) ||
          (less_enat (minus_enat ui (Enat lj)) (Enat (left i)) ||
            (match uj
              with Enat u -> less_enat (right i) (Enat (minus_nata li u))
              | Infinity_enat -> false))));;

let rec cand_bx
  i e l =
    not (equal_nata (tpi_k e) (tpi_k l) &&
           not (less_eq_nat (left i) zero_nata &&
                 less_eq_enat (Enat zero_nata) (right i)) ||
          box_fails (tpi_box l) (tpi_box e) i);;

let rec cand_a lat i a r = (if lat then cand_bx i r a else cand_bx i a r);;

let rec far_bx
  i be bl =
    (match snd be
      with Enat u -> less_enat (right i) (Enat (minus_nata (fst bl) u))
      | Infinity_enat -> false);;

let rec far_a
  lat i a r =
    (if lat then far_bx i (tpi_box r) (tpi_box a)
      else far_bx i (tpi_box a) (tpi_box r));;

let rec ext_scan
  lat i a x3 c best = match lat, i, a, x3, c, best with
    lat, i, a, [], c, best -> best
    | lat, i, a, r :: rs, c, best ->
        (if far_a lat i a r then best
          else (let besta =
                  (if cand_a lat i a r &&
                        (not c ||
                          (not (tpi_s2 r) || not (tpi_s1 a || tpi_s2 a)))
                    then Some (tpi_k r) else best)
                  in
                 (if tpi_bk r then besta
                   else ext_scan lat i a rs (c && tpi_s1 r) besta)));;

let rec exts_past
  i f acc x3 = match i, f, acc, x3 with i, f, acc, [] -> []
    | i, f, acc, r :: rs ->
        (let acca = r :: acc in
          (tpi_k r,
            (if less_nat (tpi_k r) f then None
              else ext_scan true i r acca true None)) ::
            exts_past i f acca rs);;

let rec skip_far
  i fo r =
    (match fo with None -> true | Some f -> far_bx i (tpi_box r) (tpi_box f));;

let rec exts_fut
  i fo x2 = match i, fo, x2 with i, fo, [] -> []
    | i, fo, r :: rs ->
        (tpi_k r,
          (if skip_far i fo r then None
            else ext_scan false i r (r :: rs) true None)) ::
          exts_fut i fo rs;;

let rec exts
  lat i r =
    (let fo = first_open r in
      (if lat
        then exts_past i (match fo with None -> size_list r | Some a -> tpi_k a)
               [] r
        else exts_fut i fo r));;

let rec fun_upd _A f a b = (fun x -> (if eq _A x a then b else f x));;

let rec map_add
  m1 m2 = (fun x -> (match m2 x with None -> m1 x | Some a -> Some a));;

let rec stored_alphas
  sats a =
    (match sats a
      with None -> set_empty (ceq_nat, ccompare_nat) (of_phantom set_impl_nata)
      | Some (_, aa) -> set (ceq_nat, ccompare_nat, set_impl_nat) aa);;

let rec tps_list x = rep_tpset x;;

let rec equal_Temporal x0 x1 = match x0, x1 with Future, Past -> false
                         | Past, Future -> false
                         | Past, Past -> true
                         | Future, Future -> true;;

let rec pair_chain
  mode j i =
    set (ceq_nat, ccompare_nat, set_impl_nat)
      (if equal_Temporal mode Past then upt (suc j) (suc i) else upt i j);;

let rec pair_closed
  mode s1 s2 j i =
    member (ceq_nat, ccompare_nat) j s2 &&
      (less_eq_set (cenum_nat, ceq_nat, ccompare_nat) (pair_chain mode j i)
         s1 &&
        member (ceq_nat, ccompare_nat) i
          (sup_set (ceq_nat, ccompare_nat) s1 s2));;

let rec to_ts_range
  = function Literal (uu, ts) -> (let (x, y) = (ts, ts) in (x, Enat y))
    | Interval (uv, a, uw, b) -> (let (x, y) = (a, b) in (x, Enat y))
    | InfInterval (ux, a) -> (a, Infinity_enat);;

let rec inside_tp
  tp interval =
    (match interval with Literal (a, _) -> equal_nata a tp
      | Interval (a, _, b, _) -> less_eq_nat a tp && less_eq_nat tp b
      | InfInterval (a, _) -> less_eq_nat a tp);;

let rec approximate_ts tp obs = to_ts_range (the (find (inside_tp tp) obs));;

let rec tp_fails
  ia obs j i =
    equal_nata i j &&
      not (less_eq_nat (left ia) zero_nata &&
            less_eq_enat (Enat zero_nata) (right ia)) ||
      (let (li, ui) = approximate_ts i obs in
       let (lj, uj) = approximate_ts j obs in
        less_enat ui (Enat li) ||
          (less_enat uj (Enat lj) ||
            (less_enat (minus_enat ui (Enat lj)) (Enat (left ia)) ||
              (match uj
                with Enat u -> less_enat (right ia) (Enat (minus_nata li u))
                | Infinity_enat -> false))));;

let rec pair_cand
  mode ia obs j i =
    (if equal_Temporal mode Past
      then less_eq_nat j i && not (tp_fails ia obs j i)
      else less_eq_nat i j && not (tp_fails ia obs i j));;

let rec pair_open
  mode ia obs s1 s2 bk j i =
    pair_cand mode ia obs j i &&
      (set_eq (cenum_nat, ceq_nat, ccompare_nat)
         (inf_set (ceq_nat, ccompare_nat) (pair_chain mode j i) bk)
         (set_empty (ceq_nat, ccompare_nat) (of_phantom set_impl_nata)) &&
        not (pair_closed mode s1 s2 j i));;

let rec obs_end = function Literal (a, uu) -> a
                  | Interval (uv, uw, b, ux) -> b
                  | InfInterval (a, uy) -> a;;

let rec liv_bound
  obs xs p =
    suc (fold (comp (max ord_nat) obs_end) obs (fold (max ord_nat) xs p));;

let rec live_pt_l
  mode i obs xs ys zs p =
    (let b = liv_bound obs (xs @ ys @ zs) p in
      (if equal_Temporal mode Past
        then list_ex
               (fun j ->
                 list_ex
                   (pair_open mode i obs
                     (set (ceq_nat, ccompare_nat, set_impl_nat) xs)
                     (set (ceq_nat, ccompare_nat, set_impl_nat) ys)
                     (set (ceq_nat, ccompare_nat, set_impl_nat) zs) j)
                   (upt p (suc b)))
               (upt zero_nata p)
        else list_ex
               (fun ia ->
                 list_ex
                   (fun j ->
                     pair_open mode i obs
                       (set (ceq_nat, ccompare_nat, set_impl_nat) xs)
                       (set (ceq_nat, ccompare_nat, set_impl_nat) ys)
                       (set (ceq_nat, ccompare_nat, set_impl_nat) zs) j ia)
                   (upt (suc p) (suc b)))
               (upt zero_nata (suc p))));;

let rec min _A a b = (if less_eq _A a b then a else b);;

let rec min_opt x0 m = match x0, m with None, m -> m
                  | Some x, None -> Some x
                  | Some x, Some y -> Some (min ord_nat x y);;

let rec below e y = (match e with None -> false | Some x -> less_nat x y);;

let rec live_past
  = function [] -> ([], None)
    | (i, e) :: xs ->
        (let (l, m) = live_past xs in
         let ma = min_opt e m in
          ((if below ma i then i :: l else l), ma));;

let rec max_opt x0 m = match x0, m with None, m -> m
                  | Some x, None -> Some x
                  | Some x, Some y -> Some (max ord_nat x y);;

let rec above e y = (match e with None -> false | Some a -> less_nat y a);;

let rec live_fut
  m x1 = match m, x1 with m, [] -> []
    | m, (i, e) :: xs ->
        (let ma = max_opt e m in
          (if above ma i then i :: live_fut ma xs else live_fut ma xs));;

let rec live_list
  lat i r =
    (if lat then fst (live_past (exts lat i r))
      else live_fut None (exts lat i r));;

let rec obs_dead j x1 = match j, x1 with j, Literal (a, uu) -> less_nat a j
                   | j, Interval (uv, uw, b, ux) -> less_nat b j
                   | j, InfInterval (uy, uz) -> false;;

let rec dropWhile p x1 = match p, x1 with p, [] -> []
                    | p, x :: xs -> (if p x then dropWhile p xs else x :: xs);;

let rec cover_walk
  rest j n =
    (if equal_nata n zero_nata then true
      else (let r = dropWhile (obs_dead j) rest in
             not (is_none (find (inside_tp j) r)) &&
               cover_walk r (suc j) (minus_nata n one_nata)));;

let rec successively p x1 = match p, x1 with p, [] -> true
                       | p, [x] -> true
                       | p, x :: y :: xs -> p x y && successively p (y :: xs);;

let rec box_le
  ba b = less_eq_nat (fst ba) (fst b) && less_eq_enat (snd ba) (snd b);;

let rec mono_tpis
  t = successively (fun r s -> box_le (tpi_box r) (tpi_box s)) t;;

let rec mem_head j ys = (match ys with [] -> false | y :: _ -> equal_nata y j);;

let rec info_walk
  rest c1 c2 j n =
    (if equal_nata n zero_nata then []
      else (let r = dropWhile (obs_dead j) rest in
            let e1 = dropWhile (fun x -> less_nat x j) c1 in
            let e2 = dropWhile (fun x -> less_nat x j) c2 in
             TPI (j, to_ts_range (the (find (inside_tp j) r)), mem_head j e1,
                   mem_head j e2, false) ::
               info_walk r e1 e2 (suc j) (minus_nata n one_nata)));;

let rec liv_top
  dn obs =
    fold (comp (max ord_nat) obs_end) obs
      (fold (max ord_nat)
        (tps_list
          (dn (numeral (numeral_bit0 (card_UNIV_num1, finite_num1))
                (Bit0 One))))
        (fold (max ord_nat) (tps_list (dn (one_bit0a finite_num1)))
          zero_nata));;

let rec liv_prep
  dn obs =
    (let n = plus_nata (liv_top dn obs) (nat_of_integer (Z.of_int 3)) in
      (if cover_walk obs zero_nata n
        then (let t =
                info_walk obs (tps_list (dn (one_bit0a finite_num1)))
                  (tps_list
                    (dn (numeral (numeral_bit0 (card_UNIV_num1, finite_num1))
                          (Bit0 One))))
                  zero_nata n
                in
               (if mono_tpis t then Some t else None))
        else None));;

let rec with_bk
  p t = map (fun r -> TPI (tpi_k r, tpi_box r, tpi_s1 r, tpi_s2 r, p r)) t;;

let rec op_LA
  i dn obs sats =
    (let m = liv_top dn obs in
     let g = liv_prep dn obs in
      (fun a ->
        (let st = stored_alphas sats a in
          (match g
            with None ->
              live_pt_l Past i obs (tps_list (dn (one_bit0a finite_num1)))
                (tps_list
                  (dn (numeral (numeral_bit0 (card_UNIV_num1, finite_num1))
                        (Bit0 One))))
                (filtera (fun k -> not (member (ceq_nat, ccompare_nat) k st))
                  (tps_list (dn (one_bit0a finite_num1))))
            | Some t ->
              (let l =
                 set (ceq_nat, ccompare_nat, set_impl_nat)
                   (live_list true i
                     (with_bk
                       (fun r ->
                         tpi_s1 r &&
                           not (member (ceq_nat, ccompare_nat) (tpi_k r) st))
                       t))
                 in
                (fun p ->
                  (if less_eq_nat p m then member (ceq_nat, ccompare_nat) p l
                    else live_pt_l Past i obs
                           (tps_list (dn (one_bit0a finite_num1)))
                           (tps_list
                             (dn (numeral
                                   (numeral_bit0 (card_UNIV_num1, finite_num1))
                                   (Bit0 One))))
                           (filtera
                             (fun k ->
                               not (member (ceq_nat, ccompare_nat) k st))
                             (tps_list (dn (one_bit0a finite_num1))))
                           p)))))));;

let rec keep_wit_l
  mode i obs xs ys zs j =
    (let b = liv_bound obs (xs @ ys @ zs) j in
      (if equal_Temporal mode Past
        then list_ex
               (fun ia ->
                 pair_cand mode i obs j ia &&
                   list_ex
                     (fun ja ->
                       pair_open mode i obs
                         (set (ceq_nat, ccompare_nat, set_impl_nat) xs)
                         (set (ceq_nat, ccompare_nat, set_impl_nat) ys)
                         (set (ceq_nat, ccompare_nat, set_impl_nat) zs) ja ia)
                     (upt zero_nata (suc ia)))
               (upt j (suc (suc b)))
        else list_ex
               (fun ia ->
                 pair_cand mode i obs j ia &&
                   list_ex
                     (fun ja ->
                       pair_open mode i obs
                         (set (ceq_nat, ccompare_nat, set_impl_nat) xs)
                         (set (ceq_nat, ccompare_nat, set_impl_nat) ys)
                         (set (ceq_nat, ccompare_nat, set_impl_nat) zs) ja ia)
                     (upt ia (suc b)))
               (upt zero_nata (suc j))));;

let rec keep_scan
  lat i a x3 = match lat, i, a, x3 with lat, i, a, [] -> false
    | lat, i, a, (r, lo) :: rs ->
        not (far_a lat i a r) &&
          (cand_a lat i a r && lo || keep_scan lat i a rs);;

let rec keeps_past
  i fo x2 = match i, fo, x2 with i, fo, [] -> []
    | i, fo, x :: xs ->
        (if not (skip_far i fo (fst x)) && keep_scan false i (fst x) (x :: xs)
          then tpi_k (fst x) :: keeps_past i fo xs else keeps_past i fo xs);;

let rec keeps_fut
  i fo acc x3 = match i, fo, acc, x3 with i, fo, acc, [] -> []
    | i, fo, acc, x :: xs ->
        (let acca = x :: acc in
          (if not (skip_far i fo (fst x)) && keep_scan true i (fst x) acca
            then tpi_k (fst x) :: keeps_fut i fo acca xs
            else keeps_fut i fo acca xs));;

let rec keep_list
  lat i r =
    (let fo = first_open r in
     let z = zip r (map (fun x -> not (is_none (snd x))) (exts lat i r)) in
      (if lat then keeps_past i fo z else keeps_fut i fo [] z));;

let rec op_LB
  i dn obs sats =
    (let m = liv_top dn obs in
     let g = liv_prep dn obs in
      (fun a ->
        (let st = stored_alphas sats a in
          (match g
            with None ->
              keep_wit_l Past i obs (tps_list (dn (one_bit0a finite_num1)))
                (tps_list
                  (dn (numeral (numeral_bit0 (card_UNIV_num1, finite_num1))
                        (Bit0 One))))
                (filtera (fun k -> not (member (ceq_nat, ccompare_nat) k st))
                  (tps_list (dn (one_bit0a finite_num1))))
            | Some t ->
              (let k =
                 set (ceq_nat, ccompare_nat, set_impl_nat)
                   (keep_list true i
                     (with_bk
                       (fun r ->
                         tpi_s1 r &&
                           not (member (ceq_nat, ccompare_nat) (tpi_k r) st))
                       t))
                 in
                (fun j ->
                  (if less_eq_nat j m then member (ceq_nat, ccompare_nat) j k
                    else keep_wit_l Past i obs
                           (tps_list (dn (one_bit0a finite_num1)))
                           (tps_list
                             (dn (numeral
                                   (numeral_bit0 (card_UNIV_num1, finite_num1))
                                   (Bit0 One))))
                           (filtera
                             (fun ka ->
                               not (member (ceq_nat, ccompare_nat) ka st))
                             (tps_list (dn (one_bit0a finite_num1))))
                           j)))))));;

let rec strict_desc _B
  f x1 = match f, x1 with f, [] -> true
    | f, [x] -> true
    | f, x :: y :: zs ->
        less _B.order_linorder.preorder_order.ord_preorder (f y) (f x) &&
          strict_desc _B f (y :: zs);;

let rec divide_integer k l = fst (divmod_integer k l);;

let rec divide_nat
  m n = Nat (divide_integer (integer_of_nat m) (integer_of_nat n));;

let rec merge_key _B
  f x1 ys = match f, x1, ys with f, [], ys -> ys
    | f, v :: va, [] -> v :: va
    | f, x :: xs, y :: ys ->
        (if less_eq _B.order_linorder.preorder_order.ord_preorder (f x) (f y)
          then x :: merge_key _B f xs (y :: ys)
          else y :: merge_key _B f (x :: xs) ys);;

let rec msort_key _B
  f x1 = match f, x1 with f, [] -> []
    | f, [x] -> [x]
    | f, v :: vb :: vc ->
        merge_key _B f
          (msort_key _B f
            (take (divide_nat (size_list (v :: vb :: vc))
                    (nat_of_integer (Z.of_int 2)))
              (v :: vb :: vc)))
          (msort_key _B f
            (drop (divide_nat (size_list (v :: vb :: vc))
                    (nat_of_integer (Z.of_int 2)))
              (v :: vb :: vc)));;

let rec sorted_wrt p x1 = match p, x1 with p, [] -> true
                     | p, x :: ys -> list_all (p x) ys && sorted_wrt p ys;;

let rec sort_key _B
  f xs =
    (if sorted_wrt (less_eq _B.order_linorder.preorder_order.ord_preorder)
          (map f xs)
      then xs
      else (if strict_desc _B f xs then rev xs else msort_key _B f xs));;

let rec gen_keys kts x1 = match kts, x1 with [], Empty -> []
                   | (k, t) :: kts, Empty -> k :: gen_keys kts t
                   | kts, Branch (c, l, k, v, r) -> gen_keys ((k, r) :: kts) l;;

let rec keys x = gen_keys [] x;;

let rec keysa _A xa = keys (impl_of _A xa);;

let rec sorted_list_of_set (_A1, _A2, _A3, _A4)
  = function
    RBT_set rbt ->
      (match ccompare _A2
        with None ->
          failwith "sorted_list_of_set RBT_set: ccompare = None"
            (fun _ -> sorted_list_of_set (_A1, _A2, _A3, _A4) (RBT_set rbt))
        | Some _ -> sort_key _A4 (fun x -> x) (keysa _A2 rbt))
    | DList_set dxs ->
        (match ceq _A1
          with None ->
            failwith "sorted_list_of_set DList_set: ceq = None"
              (fun _ -> sorted_list_of_set (_A1, _A2, _A3, _A4) (DList_set dxs))
          | Some _ -> sort_key _A4 (fun x -> x) (list_of_dlist _A1 dxs))
    | Set_Monad xs -> sort_key _A4 (fun x -> x) (remdups _A3 xs);;

let rec settle
  j = map (fun a -> OStl a)
        (sorted_list_of_set (ceq_nat, ccompare_nat, equal_nat, linorder_nat)
          j);;

let rec covered t i = membera equal_nat (rep_tpset t) i;;

let rec plus_enat
  q qa = match q, qa with Enat m, Enat n -> Enat (plus_nata m n)
    | Infinity_enat, q -> Infinity_enat
    | q, Infinity_enat -> Infinity_enat;;

let rec tq_bx
  ia jw bw i bi =
    equal_nata i jw &&
      (less_eq_nat (left ia) zero_nata &&
        less_eq_enat (Enat zero_nata) (right ia)) ||
      (equal_nata (left ia) zero_nata ||
        less_eq_enat (plus_enat (snd bw) (Enat (left ia))) (Enat (fst bi))) &&
        less_eq_enat (snd bi) (plus_enat (Enat (fst bw)) (right ia));;

let rec map_option f x1 = match f, x1 with f, None -> None
                     | f, Some x2 -> Some (f x2);;

let rec join_keys _B
  kvs (x, c) s =
    (match s with None -> None
      | Some v ->
        (match kvs x with None -> Some (c :: v)
          | Some d -> (if eq _B c d then Some v else None)));;

let rec join_tuple _A
  a1 v1 a2 v2 =
    (let kvs =
       map_of equal_nat
         (filtera (fun (x, _) -> membera equal_nat a2 x) (zip a1 v1))
       in
     let a = fold (join_keys _A kvs) (zip a2 v2) (Some []) in
      map_option (fun v -> v1 @ rev v) a);;

let rec join_with_buffer_rhs _A
  a1 v1 a2 vs = these (map (join_tuple _A a1 v1 a2) vs);;

let rec join_with_buffer_lhs _A
  a1 vs a2 v2 = these (map (fun v1 -> join_tuple _A a1 v1 a2 v2) vs);;

let rec newly_joint_dn
  k c dn =
    filter (ceq_nat, ccompare_nat) (covered (dn (other k)))
      (insert (ceq_nat, ccompare_nat) c
        (set_empty (ceq_nat, ccompare_nat) (of_phantom set_impl_nata)));;

let rec buf_clear
  k i bufs =
    fun_upd (equal_bit0 finite_num1) bufs k
      (fun_upd equal_nat (bufs k) i None);;

let rec buf_at bufs k i = (match bufs k i with None -> [] | Some vs -> vs);;

let rec buf_add
  k i v bufs =
    fun_upd (equal_bit0 finite_num1) bufs k
      (fun_upd equal_nat (bufs k) i (Some (v :: buf_at bufs k i)));;

let rec insort_key _B
  f x xa2 = match f, x, xa2 with f, x, [] -> [x]
    | f, x, y :: ys ->
        (if less_eq _B.order_linorder.preorder_order.ord_preorder (f x) (f y)
          then x :: y :: ys else y :: insort_key _B f x ys);;

let rec tps_insert
  x xa =
    Abs_tpset
      (if membera equal_nat (rep_tpset xa) x then rep_tpset xa
        else insort_key linorder_nat (fun xb -> xb) x (rep_tpset xa));;

let rec join_op _A
  dn attrs bufs =
    Op (fun a ->
         (match a
           with Val (k, i, v) ->
             (let join_res =
                (if equal_bit0a finite_num1 k (one_bit0a finite_num1)
                  then join_with_buffer_rhs _A (attrs (one_bit0a finite_num1)) v
                         (attrs
                           (numeral (numeral_bit0 (card_UNIV_num1, finite_num1))
                             (Bit0 One)))
                         (buf_at bufs
                           (numeral (numeral_bit0 (card_UNIV_num1, finite_num1))
                             (Bit0 One))
                           i)
                  else join_with_buffer_lhs _A (attrs (one_bit0a finite_num1))
                         (buf_at bufs (one_bit0a finite_num1) i)
                         (attrs
                           (numeral (numeral_bit0 (card_UNIV_num1, finite_num1))
                             (Bit0 One)))
                         v)
                in
               (map (fun aa -> OVal (i, aa)) join_res,
                 join_op _A dn attrs
                   (if covered (dn (other k)) i then bufs
                     else buf_add k i v bufs)))
           | TS (_, _) -> ([], join_op _A dn attrs bufs)
           | Stl (k, c) ->
             (let dna =
                fun_upd (equal_bit0 finite_num1) dn k (tps_insert c (dn k)) in
               (settle (newly_joint_dn k c dn),
                 join_op _A dna attrs (buf_clear (other k) c bufs)))));;

let rec butlast = function [] -> []
                  | x :: xs -> (if null xs then [] else x :: butlast xs);;

let rec map_upds _A m xs ys = map_add m (map_of _A (rev (zip xs ys)));;

let rec matcha
  x0 uv = match x0, uv with [], [] -> Some (fun _ -> None)
    | Const x :: ts, y :: ys ->
        (if equal_event_dataa x y then matcha ts ys else None)
    | Var x :: ts, y :: ys ->
        (match matcha ts ys with None -> None
          | Some f ->
            (match f x with None -> Some (fun_upd equal_nat f x (Some y))
              | Some z -> (if equal_event_dataa y z then Some f else None)))
    | Var vb :: va, [] -> None
    | Plus (vb, vc) :: va, uv -> None
    | Minus (vb, vc) :: va, uv -> None
    | UMinus vb :: va, uv -> None
    | Mult (vb, vc) :: va, uv -> None
    | Div (vb, vc) :: va, uv -> None
    | Mod (vb, vc) :: va, uv -> None
    | F2i vb :: va, uv -> None
    | I2f vb :: va, uv -> None
    | v :: va, [] -> None
    | [], v :: va -> None;;

let rec pred_op
  p ts =
    Op (fun a ->
         (match a
           with PVal (q, i, v) ->
             ((if ((p : string) = q)
                then map (fun aa -> OVal (i, aa))
                       (match matcha ts v with None -> []
                         | Some f ->
                           [map (comp the f) (fv_tra (Pred ("", ts)))])
                else []),
               pred_op p ts)
           | PTS (_, _) -> ([], pred_op p ts)
           | PStl c -> ([OStl c], pred_op p ts)));;

let rec tgt past tp = (if past then suc tp else minus_nata tp one_nata);;

let rec thi past tp = (if past then suc tp else tp);;

let rec tlo past tp = (if past then tp else minus_nata tp one_nata);;

let rec uminus_event_data = function EInt x -> EInt (Z.neg x)
                            | EFloat x -> EFloat (Pervasives.(~-.) x)
                            | EString v -> EFloat Pervasives.nan;;

let rec mod_to_zero
  x y = (let z =
           snd ((fun k l -> if Z.equal Z.zero l then (Z.zero, l) else Z.div_rem
                  (Z.abs k) (Z.abs l))
                 x y)
           in
          (if Z.lt x Z.zero then Z.neg z else z));;

let rec modulo_event_data
  uu uv = match uu, uv with EInt x, EInt y -> EInt (mod_to_zero x y)
    | EFloat v, uv -> EFloat Pervasives.nan
    | EString v, uv -> EFloat Pervasives.nan
    | uu, EFloat v -> EFloat Pervasives.nan
    | uu, EString v -> EFloat Pervasives.nan;;

let rec equal_bool p pa = match p, pa with false, p -> not p
                     | true, p -> p
                     | p, false -> not p
                     | p, true -> p;;

let rec div_to_zero
  x y = (let z =
           fst ((fun k l -> if Z.equal Z.zero l then (Z.zero, l) else Z.div_rem
                  (Z.abs k) (Z.abs l))
                 x y)
           in
          (if not (equal_bool (Z.lt x Z.zero) (Z.lt y Z.zero)) then Z.neg z
            else z));;

let rec divide_event_data
  uu uv = match uu, uv with EInt x, EInt y -> EInt (div_to_zero x y)
    | EInt x, EFloat y -> EFloat (Pervasives.(/.) (Z.to_float x) y)
    | EFloat x, EInt y -> EFloat (Pervasives.(/.) x (Z.to_float y))
    | EFloat x, EFloat y -> EFloat (Pervasives.(/.) x y)
    | EFloat v, EString va -> EFloat Pervasives.nan
    | EString v, uv -> EFloat Pervasives.nan
    | uu, EString v -> EFloat Pervasives.nan;;

let rec times_event_data
  uu uv = match uu, uv with EInt x, EInt y -> EInt (Z.mul x y)
    | EInt x, EFloat y -> EFloat (Pervasives.( *. ) (Z.to_float x) y)
    | EFloat x, EInt y -> EFloat (Pervasives.( *. ) x (Z.to_float y))
    | EFloat x, EFloat y -> EFloat (Pervasives.( *. ) x y)
    | EFloat v, EString va -> EFloat Pervasives.nan
    | EString v, uv -> EFloat Pervasives.nan
    | uu, EString v -> EFloat Pervasives.nan;;

let rec minus_event_data
  uu uv = match uu, uv with EInt x, EInt y -> EInt (Z.sub x y)
    | EInt x, EFloat y -> EFloat (Pervasives.(-.) (Z.to_float x) y)
    | EFloat x, EInt y -> EFloat (Pervasives.(-.) x (Z.to_float y))
    | EFloat x, EFloat y -> EFloat (Pervasives.(-.) x y)
    | EFloat v, EString va -> EFloat Pervasives.nan
    | EString v, uv -> EFloat Pervasives.nan
    | uu, EString v -> EFloat Pervasives.nan;;

let rec plus_event_data
  uu uv = match uu, uv with EInt x, EInt y -> EInt (Z.add x y)
    | EInt x, EFloat y -> EFloat (Pervasives.(+.) (Z.to_float x) y)
    | EFloat x, EInt y -> EFloat (Pervasives.(+.) x (Z.to_float y))
    | EFloat x, EFloat y -> EFloat (Pervasives.(+.) x y)
    | EFloat v, EString va -> EFloat Pervasives.nan
    | EString v, uv -> EFloat Pervasives.nan
    | uu, EString v -> EFloat Pervasives.nan;;

let rec integer_of_event_data = function EInt x -> x
                                | EFloat x -> Z.of_float x
                                | EString uu -> Z.zero;;

let rec double_of_event_data = function EInt x -> Z.to_float x
                               | EFloat x -> x
                               | EString uu -> Pervasives.nan;;

let rec eval_trm
  v x1 = match v, x1 with v, Var x -> the (v x)
    | v, Const x -> x
    | v, Plus (x, y) -> plus_event_data (eval_trm v x) (eval_trm v y)
    | v, Minus (x, y) -> minus_event_data (eval_trm v x) (eval_trm v y)
    | v, UMinus x -> uminus_event_data (eval_trm v x)
    | v, Mult (x, y) -> times_event_data (eval_trm v x) (eval_trm v y)
    | v, Div (x, y) -> divide_event_data (eval_trm v x) (eval_trm v y)
    | v, Mod (x, y) -> modulo_event_data (eval_trm v x) (eval_trm v y)
    | v, F2i x -> EInt (integer_of_event_data (eval_trm v x))
    | v, I2f x -> EFloat (double_of_event_data (eval_trm v x));;

let tps_empty : tpset = Abs_tpset [];;

let rec equal_ordera x0 x1 = match x0, x1 with Equal, Greater -> false
                       | Greater, Equal -> false
                       | Less, Greater -> false
                       | Greater, Less -> false
                       | Less, Equal -> false
                       | Equal, Less -> false
                       | Greater, Greater -> true
                       | Equal, Equal -> true
                       | Less, Less -> true;;

let rec find_index_helper
  tp index compare x3 = match tp, index, compare, x3 with
    tp, index, compare, [] -> index
    | tp, index, compare, [x] ->
        (if equal_ordera (compare x tp) Greater then plus_nata index one_nata
          else index)
    | tp, index, compare, x :: v :: va ->
        (let comp = compare x tp in
          (if equal_ordera comp Greater
            then find_index_helper tp (plus_nata index one_nata) compare
                   (v :: va)
            else (if equal_ordera comp Less then minus_nata index one_nata
                   else index)));;

let rec find_index_obs
  tp compare pseq = find_index_helper tp zero_nata compare pseq;;

let rec compare_tp
  interval tp =
    (match interval
      with Literal (a, _) ->
        (if less_nat tp a then Less
          else (if less_nat a tp then Greater else Equal))
      | Interval (a, _, b, _) ->
        (if less_nat tp a then Less
          else (if less_nat b tp then Greater else Equal))
      | InfInterval (a, _) -> (if less_nat tp a then Less else Equal));;

let rec insert_into_obsseq
  tp ts obs =
    (if equal_nata tp zero_nata
      then (let elems =
              (match nth obs zero_nata
                with Literal (tpa, tsa) -> [Literal (tpa, tsa)]
                | Interval (_, _, tpa, tsa) ->
                  (if equal_nata tpa tp then [Literal (tp, ts)]
                    else [Literal (tp, ts);
                           Interval (plus_nata tp one_nata, ts, tpa, tsa)])
                | InfInterval (_, _) ->
                  [Literal (tp, ts); InfInterval (plus_nata tp one_nata, ts)])
              in
             elems @
               (if less_nat one_nata (size_list obs)
                 then rev (butlast (rev obs)) else []))
      else (let index = find_index_obs tp compare_tp obs in
            let elems =
              (match nth obs index
                with Literal (tpa, tsa) ->
                  (if less_nat tpa tp
                    then [Literal (tpa, tsa); Literal (tp, ts)]
                    else [Literal (tp, ts); Literal (tpa, tsa)])
                | Interval (tpa, tsa, tpb, tsb) ->
                  (if equal_nata tpa tp
                    then (if equal_nata tpa tpb then [Literal (tp, ts)]
                           else [Literal (tp, ts);
                                  Interval
                                    (plus_nata tp one_nata, ts, tpb, tsb)])
                    else (if equal_nata tpb (plus_nata tp one_nata)
                           then [Interval
                                   (tpa, tsa, minus_nata tp one_nata, ts);
                                  Literal (tp, ts);
                                  Interval
                                    (plus_nata tp one_nata, ts, tpb, tsb)]
                           else (if equal_nata tpb tp
                                  then [Interval
  (tpa, tsa, minus_nata tp one_nata, ts);
 Literal (tp, ts)]
                                  else [Interval
  (tpa, tsa, minus_nata tp one_nata, ts);
 Literal (tp, ts); Interval (plus_nata tp one_nata, ts, tpb, tsb)])))
                | InfInterval (tpa, tsa) ->
                  (if equal_nata tpa tp
                    then [Literal (tp, ts);
                           InfInterval (plus_nata tp one_nata, ts)]
                    else [Interval (tpa, tsa, minus_nata tp one_nata, ts);
                           Literal (tp, ts);
                           InfInterval (plus_nata tp one_nata, ts)]))
              in
            let prefix = take index obs in
            let suffix =
              (if equal_nata (plus_nata index one_nata) (size_list obs) then []
                else rev (take (minus_nata (minus_nata (size_list obs) index)
                                 one_nata)
                           (rev obs)))
              in
             prefix @ elems @ suffix));;

let rec back_index_add_alpha _A
  alpha back_index =
    (match find (fun (vala, _) -> equal_lista _A vala alpha) back_index
      with None -> [(alpha, [])] @ back_index | Some _ -> back_index);;

let rec back_index_add_beta _A
  alpha beta back_index =
    (match find (fun (vala, _) -> equal_lista _A vala alpha) back_index
      with None -> [(alpha, [beta])] @ back_index
      | Some _ ->
        map (fun (vala, vals) ->
              (if equal_lista _A vala alpha
                then (vala, inserta (equal_list _A) beta vals)
                else (vala, vals)))
          back_index);;

let rec back_index_all_alpha
  back_index = map (fun (vala, _) -> vala) back_index;;

let rec back_index_all_beta _A
  alpha back_index =
    (match find (fun (vala, _) -> equal_lista _A vala alpha) back_index
      with None -> [] | Some (_, vals) -> vals);;

let rec equal_Ranges
  x0 x1 = match x0, x1 with Emptya, Range (x21, x22) -> false
    | Range (x21, x22), Emptya -> false
    | Range (x21, x22), Range (y21, y22) ->
        equal_nata x21 y21 && equal_nata x22 y22
    | Emptya, Emptya -> true;;

let rec sequence (Seq (x1, x2)) = x2;;

let rec walk_scan
  p rest j n =
    (if equal_nata n zero_nata then (None, None)
      else (let r = dropWhile (obs_dead j) rest in
            let bx = to_ts_range (the (find (inside_tp j) r)) in
            let lh = walk_scan p r (suc j) (minus_nata n one_nata) in
             (if p j bx
               then (Some j,
                      (match snd lh with None -> Some j | Some a -> Some a))
               else lh)));;

let rec tq_bx_fut
  ia jw bw i bi =
    equal_nata jw i &&
      (less_eq_nat (left ia) zero_nata &&
        less_eq_enat (Enat zero_nata) (right ia)) ||
      (equal_nata (left ia) zero_nata ||
        less_eq_enat (plus_enat (snd bi) (Enat (left ia))) (Enat (fst bw))) &&
        less_eq_enat (snd bw) (plus_enat (Enat (fst bi)) (right ia));;

let rec qual_band_fut
  i obs j r =
    (match r with Emptya -> Emptya
      | Range (a, b) ->
        (let bw = approximate_ts j obs in
          (match
            walk_scan (tq_bx_fut i j bw) obs a
              (minus_nata (suc (min ord_nat b j)) a)
            with (None, _) -> Emptya | (Some lo, x) -> Range (lo, the x))));;

let rec low (Range (x21, x22)) = x21;;

let rec qual_band
  i obs j r =
    (match r with Emptya -> Emptya
      | Range (a, b) ->
        (let bw = approximate_ts j obs in
          (match
            walk_scan (tq_bx i j bw) obs (max ord_nat a j)
              (minus_nata (suc b) (max ord_nat a j))
            with (None, _) -> Emptya | (Some lo, x) -> Range (lo, the x))));;

let rec up (Range (x21, x22)) = x22;;

let rec count_seq
  mode tp x2 cmp n = match mode, tp, x2, cmp, n with mode, tp, [], cmp, n -> n
    | mode, tp, x :: xs, cmp, n ->
        (if cmp tp x
          then count_seq mode
                 (if equal_Temporal mode Past then plus_nata tp one_nata
                   else minus_nata tp one_nata)
                 xs cmp (suc n)
          else n);;

let rec get_pseq
  mode tp sequences =
    (if equal_Temporal mode Past
      then Range (tp, plus_nata tp
                        (count_seq mode tp
                          (filtera (less_nat tp)
                            (sort_key linorder_nat (fun x -> x) sequences))
                          (fun i -> equal_nata (plus_nata i one_nata))
                          zero_nata))
      else Range (minus_nata tp
                    (count_seq mode tp
                      (filtera (fun i -> less_nat i tp)
                        (rev (sort_key linorder_nat (fun x -> x) sequences)))
                      (fun i -> equal_nata (minus_nata i one_nata)) zero_nata),
                   tp));;

let rec compute_sat
  mode tp i obs seqs =
    (let seqsa = get_pseq mode tp seqs in
     let overlap =
       (if equal_Temporal mode Past then qual_band i obs tp seqsa
         else qual_band_fut i obs tp seqsa)
       in
     let seq = (if equal_Temporal Past mode then up seqsa else low seqsa) in
      ((if equal_Ranges overlap Emptya then Inl (Seq (tp, seq))
         else Inr (Sat (tp, tp, seq, low overlap, up overlap))),
        overlap));;

let rec beta_tp (Seq (x1, x2)) = x1;;

let rec split_on_opt_time_passive
  mode x1 old newa acc obs_seq i = match mode, x1, old, newa, acc, obs_seq, i
    with mode, [], old, newa, acc, obs_seq, i -> (old, (newa, acc))
    | mode, sat :: xs, old, newa, acc, obs_seq, i ->
        (let (seq_sat, out) =
           compute_sat mode (beta_tp sat) i obs_seq
             (if equal_Temporal mode Past
               then upt (beta_tp sat) (plus_nata (sequence sat) one_nata)
               else upt (sequence sat) (plus_nata (beta_tp sat) one_nata))
           in
         let outa =
           (if equal_Ranges out Emptya then []
             else upt (low out) (plus_nata (up out) one_nata))
           in
         let acca = remdups equal_nat (outa @ acc) in
          (match seq_sat
            with Inl seq_val ->
              split_on_opt_time_passive mode xs (old @ [seq_val]) newa acc
                obs_seq i
            | Inr sat_val ->
              split_on_opt_time_passive mode xs old (sat_val :: newa) acca
                obs_seq i));;

let rec highest_out (Sat (x1, x2, x3, x4, x5)) = x5;;

let rec lowest_out (Sat (x1, x2, x3, x4, x5)) = x4;;

let rec highest_tp (Sat (x1, x2, x3, x4, x5)) = x2;;

let rec overlapping
  l r = (match (l, r) with (Emptya, Emptya) -> Emptya
          | (Emptya, Range (_, _)) -> Emptya | (Range (_, _), Emptya) -> Emptya
          | (Range (ll, lr), Range (rl, rr)) ->
            (if less_eq_nat (max ord_nat ll rl) (min ord_nat lr rr)
              then Range (max ord_nat ll rl, min ord_nat lr rr) else Emptya));;

let rec seq (Sat (x1, x2, x3, x4, x5)) = x3;;

let rec new_output_fut
  sat r =
    (match overlapping r (Range (seq sat, highest_tp sat)) with Emptya -> false
      | Range (a, b) ->
        less_nat a (lowest_out sat) || less_nat (highest_out sat) b);;

let rec lowest_tp (Sat (x1, x2, x3, x4, x5)) = x1;;

let rec update_sat
  mode sat prev_r curr_r =
    (let (new_l, (new_u, out)) =
       (match (prev_r, curr_r)
         with (Emptya, Emptya) -> (lowest_out sat, (highest_out sat, []))
         | (Emptya, Range (_, d)) ->
           (lowest_out sat,
             (max ord_nat d (highest_out sat),
               upt (plus_nata (highest_out sat) one_nata) (suc d)))
         | (Range (a, _), Emptya) ->
           (min ord_nat a (lowest_out sat),
             (highest_out sat, upt a (lowest_out sat)))
         | (Range (a, _), Range (_, d)) ->
           (min ord_nat a (lowest_out sat),
             (max ord_nat d (highest_out sat),
               upt a (lowest_out sat) @
                 upt (plus_nata (highest_out sat) one_nata) (suc d))))
       in
     let new_la =
       (if equal_Temporal mode Past then max ord_nat new_l (lowest_tp sat)
         else max ord_nat new_l (seq sat))
       in
     let new_ua =
       (if equal_Temporal mode Past then min ord_nat new_u (seq sat)
         else min ord_nat new_u (highest_tp sat))
       in
     let a = filtera (fun v -> less_eq_nat new_la v && less_eq_nat v new_ua) out
       in
      (Sat (lowest_tp sat, highest_tp sat, seq sat, new_la, new_ua), a));;

let rec new_output
  sat r =
    (match overlapping r (Range (lowest_tp sat, seq sat)) with Emptya -> false
      | Range (a, b) ->
        less_nat a (lowest_out sat) || less_nat (highest_out sat) b);;

let rec split_on_opt_time_active
  mode x1 old newa acc obs_seq i = match mode, x1, old, newa, acc, obs_seq, i
    with mode, [], old, newa, acc, obs_seq, i -> (old, (newa, acc))
    | mode, sat :: xs, old, newa, acc, obs_seq, i ->
        (let prev_approx =
           (if equal_Temporal mode Past
             then qual_band i obs_seq (lowest_tp sat)
                    (Range (lowest_tp sat, seq sat))
             else qual_band_fut i obs_seq (lowest_tp sat)
                    (Range (seq sat, highest_tp sat)))
           in
         let curr_approx =
           (if equal_Temporal mode Past
             then qual_band i obs_seq (highest_tp sat)
                    (Range (lowest_tp sat, seq sat))
             else qual_band_fut i obs_seq (highest_tp sat)
                    (Range (seq sat, highest_tp sat)))
           in
          (if (if equal_Temporal mode Past
                then new_output sat prev_approx || new_output sat curr_approx
                else new_output_fut sat prev_approx ||
                       new_output_fut sat curr_approx)
            then (let (sata, out) = update_sat mode sat prev_approx curr_approx
                    in
                  let acca = remdups equal_nat (out @ acc) in
                   split_on_opt_time_active mode xs old (sata :: newa) acca
                     obs_seq i)
            else split_on_opt_time_active mode xs (old @ [sat]) newa acc obs_seq
                   i));;

let rec novel_output a b = filtera (fun i -> not (membera equal_nat b i)) a;;

let rec merge_sat
  mode a b =
    (let sat =
       Sat (min ord_nat (lowest_tp a) (lowest_tp b),
             max ord_nat (highest_tp a) (highest_tp b),
             (if equal_Temporal Past mode then max ord_nat (seq a) (seq b)
               else min ord_nat (seq a) (seq b)),
             min ord_nat (lowest_out a) (lowest_out b),
             max ord_nat (highest_out a) (highest_out b))
       in
     let aa = upt (lowest_out b) (plus_nata (highest_out b) one_nata) in
      (sat, aa));;

let rec chain_merge
  mode sat x2 acc = match mode, sat, x2, acc with
    mode, sat, [], acc -> (sat, acc)
    | mode, sat, x :: xs, acc ->
        (let (sata, out) = merge_sat mode sat x in
          chain_merge mode sata xs (union equal_nat out acc));;

let rec takeWhile p x1 = match p, x1 with p, [] -> []
                    | p, x :: xs -> (if p x then x :: takeWhile p xs else []);;

let rec merge_sat_into_active
  mode sat connects sats =
    (let prefix = takeWhile (fun (b, _) -> not b) (zip connects sats) in
     let without_prefix = dropWhile (fun (b, _) -> not b) (zip connects sats) in
     let connectsa = takeWhile (fun (b, _) -> b) without_prefix in
     let postfix = dropWhile (fun (b, _) -> b) without_prefix in
     let prefixa = map snd prefix in
     let connectsb = map snd connectsa in
     let postfixa = map snd postfix in
     let new_out = upt (lowest_out sat) (plus_nata (highest_out sat) one_nata)
       in
     let (connectsc, old_out) = chain_merge mode sat connectsb [] in
     let a = novel_output new_out old_out in
      (prefixa @ [connectsc] @ postfixa, a));;

let rec wf_overlapping
  a b c d =
    less_eq_nat (min ord_nat a b) (max ord_nat c d) &&
      less_eq_nat (min ord_nat c d) (max ord_nat a b);;

let rec future_overlap_pair
  s1 s2 =
    wf_overlapping (seq s1) (plus_nata (highest_tp s1) one_nata) (seq s2)
      (highest_tp s2) &&
      wf_overlapping (lowest_out s1) (plus_nata (highest_out s1) one_nata)
        (lowest_out s2) (highest_out s2);;

let rec past_overlap_pair
  s1 s2 =
    wf_overlapping (lowest_tp s1) (plus_nata (seq s1) one_nata) (lowest_tp s2)
      (seq s2) &&
      wf_overlapping (lowest_out s1) (plus_nata (highest_out s1) one_nata)
        (lowest_out s2) (highest_out s2);;

let rec is_connected
  mode newa old =
    (if equal_Temporal mode Past then past_overlap_pair newa old
      else future_overlap_pair newa old);;

let rec insert_into_active_inner
  mode sats sat init_f =
    (let connecting =
       map (fun sa -> is_connected mode sat sa || is_connected mode sa sat) sats
       in
      (match list_all not connecting
        with true ->
          (sort_key linorder_nat highest_tp (sats @ [sat]),
            (if init_f
              then upt (lowest_out sat) (plus_nata (highest_out sat) one_nata)
              else []))
        | false -> merge_sat_into_active mode sat connecting sats));;

let rec apply_updates_list
  mode sats x2 res = match mode, sats, x2, res with
    mode, sats, [], res -> (sats, res)
    | mode, sats, x :: xs, res ->
        (let (satsa, resa) = insert_into_active_inner mode sats x false in
          apply_updates_list mode satsa xs (res @ resa));;

let rec parked (Sats (x1, x2)) = x2;;

let rec active (Sats (x1, x2)) = x1;;

let rec update_sats_time
  mode sats obs_seq i =
    (let old_reach =
       maps (fun s -> upt (lowest_out s) (plus_nata (highest_out s) one_nata))
         (active sats)
       in
     let (parkeda, (unparked, out)) =
       split_on_opt_time_passive mode (parked sats) [] [] [] obs_seq i in
     let (activea, (updated, outa)) =
       split_on_opt_time_active mode (active sats) [] [] [] obs_seq i in
     let (new_active, outb) =
       apply_updates_list mode activea (unparked @ updated) [] in
      (Sats (new_active, parkeda),
        filtera (fun m -> not (membera equal_nat old_reach m))
          (remdups equal_nat (out @ outa @ outb))));;

let rec pseq_fn_seq
  mode seq_val pseq =
    (let fix = beta_tp seq_val in
     let seq = get_pseq mode fix pseq in
     let a =
       (if equal_Temporal Past mode then max ord_nat (sequence seq_val) (up seq)
         else min ord_nat (sequence seq_val) (low seq))
       in
      Seq (beta_tp seq_val, a));;

let rec pseq_fn_sat
  mode sat pseq =
    (let fix =
       (if equal_Temporal mode Past then highest_tp sat else lowest_tp sat) in
     let seqa = get_pseq mode fix pseq in
     let seqb =
       (if equal_Temporal Past mode then max ord_nat (seq sat) (up seqa)
         else min ord_nat (seq sat) (low seqa))
       in
      Sat (lowest_tp sat, highest_tp sat, seqb, lowest_out sat,
            highest_out sat));;

let rec update_alpha_sats
  mode sats pseq obs_seq i =
    (let parkeda = map (fun sat -> pseq_fn_seq mode sat pseq) (parked sats) in
     let activea = map (fun sat -> pseq_fn_sat mode sat pseq) (active sats) in
     let satsa = Sats (activea, parkeda) in
      update_sats_time mode satsa obs_seq i);;

let rec neg_run
  mode i dn obs p t =
    (let m = liv_top dn obs in
     let ps = set (ceq_nat, ccompare_nat, set_impl_nat) p in
      (match liv_prep dn obs
        with None ->
          filtera
            (fun k ->
              not (member (ceq_nat, ccompare_nat) k ps) &&
                live_pt_l mode i obs (tps_list (dn (one_bit0a finite_num1)))
                  (tps_list
                    (dn (numeral (numeral_bit0 (card_UNIV_num1, finite_num1))
                          (Bit0 One))))
                  (filtera (fun ka -> member (ceq_nat, ccompare_nat) ka ps)
                    (tps_list (dn (one_bit0a finite_num1))))
                  k)
            (tps_list t)
        | Some ta ->
          (let l =
             set (ceq_nat, ccompare_nat, set_impl_nat)
               (live_list (equal_Temporal mode Past) i
                 (with_bk
                   (fun r ->
                     tpi_s1 r && member (ceq_nat, ccompare_nat) (tpi_k r) ps)
                   ta))
             in
            filtera
              (fun k ->
                not (member (ceq_nat, ccompare_nat) k ps) &&
                  (if less_eq_nat k m then member (ceq_nat, ccompare_nat) k l
                    else live_pt_l mode i obs
                           (tps_list (dn (one_bit0a finite_num1)))
                           (tps_list
                             (dn (numeral
                                   (numeral_bit0 (card_UNIV_num1, finite_num1))
                                   (Bit0 One))))
                           (filtera
                             (fun ka -> member (ceq_nat, ccompare_nat) ka ps)
                             (tps_list (dn (one_bit0a finite_num1))))
                           k))
              (tps_list t))));;

let rec neg_settle_alpha _A
  mode i dn obs c back_index mapping =
    (let alpha_s = back_index_all_alpha back_index in
     let res =
       map (fun alpha ->
             (let Some (inner, p) = mapping alpha in
              let ps =
                neg_run mode i dn obs p
                  (tps_insert c (dn (one_bit0a finite_num1)))
                in
              let beta_s = back_index_all_beta _A alpha back_index in
              let new_inner =
                map (fun beta ->
                      (match inner beta with None -> (Sats ([], []), [])
                        | Some sats -> update_alpha_sats mode sats ps obs i))
                  beta_s
                in
               ((map_of (equal_list _A) (zip beta_s (map fst new_inner)), p),
                 zip beta_s (map snd new_inner))))
         alpha_s
       in
      (map_of (equal_list _A) (zip alpha_s (map fst res)), maps snd res));;

let rec insert_into_parked
  sats sat =
    (if list_ex (fun s -> equal_nata (beta_tp s) (beta_tp sat)) (parked sats)
      then (sats, [])
      else (let parkeda = sort_key linorder_nat beta_tp (parked sats @ [sat]) in
             (Sats (active sats, parkeda), [])));;

let rec insert_into_active
  mode sats sat init_f =
    (let (satsa, a) = insert_into_active_inner mode (active sats) sat init_f in
      (Sats (satsa, parked sats), a));;

let rec insert_beta_in_sats
  sats mode tp i obs seqs =
    (match compute_sat mode tp i obs seqs
      with (Inl a, _) -> insert_into_parked sats a
      | (Inr sat_val, _) -> insert_into_active mode sats sat_val true);;

let rec insert_neg_beta _A
  mode alpha_key beta_key tp i obs ps mapping =
    (match mapping alpha_key
      with None ->
        (let (sats, a) = insert_beta_in_sats (Sats ([], [])) mode tp i obs ps in
          (fun_upd (equal_list _A) mapping alpha_key
             (Some (fun_upd (equal_list _A) (fun _ -> None) beta_key
                      (Some sats),
                     [])),
            a))
      | Some (inner, p) ->
        (let sats =
           (match inner beta_key with None -> Sats ([], []) | Some s -> s) in
         let (satsa, a) = insert_beta_in_sats sats mode tp i obs ps in
          (fun_upd (equal_list _A) mapping alpha_key
             (Some (fun_upd (equal_list _A) inner beta_key (Some satsa), p)),
            a)));;

let rec alive_park l s = l (beta_tp s);;

let rec all_interval (_A1, _A2)
  p a b =
    (if less _A2.linorder_interval.order_linorder.preorder_order.ord_preorder a
          b
      then p a &&
             all_interval (_A1, _A2) p
               (plus _A2.comm_semiring_1_cancel_interval.comm_semiring_1_comm_semiring_1_cancel.semiring_1_comm_semiring_1.semiring_numeral_semiring_1.numeral_semiring_numeral.semigroup_add_numeral.plus_semigroup_add
                 a (one _A2.comm_semiring_1_cancel_interval.comm_semiring_1_comm_semiring_1_cancel.semiring_1_comm_semiring_1.semiring_numeral_semiring_1.numeral_semiring_numeral.one_numeral))
               b
      else true) &&
      (if eq _A1 a b then p a else true);;

let rec alive_act
  l s = not (all_interval (equal_nat, interval_nat) (comp not l) (lowest_tp s)
              (highest_tp s));;

let rec clean_up_sats
  l beta sats =
    (let activea = filtera (alive_act l) (active sats) in
     let parkeda = filtera (alive_park l) (parked sats) in
      (if null activea && null parkeda then None
        else Some (beta, Sats (activea, parkeda))));;

let rec clean_up_inner_mapping _A
  l beta_s mapping =
    (let flat_mapping =
       map (fun beta ->
             (match mapping beta with None -> None
               | Some a -> clean_up_sats l beta a))
         beta_s
       in
     let flat_mappinga = filtera (fun i -> not (is_none i)) flat_mapping in
     let flat_mappingb = map the flat_mappinga in
     let beta_sa = map (fun (beta, _) -> beta) flat_mappingb in
      (beta_sa, map_of (equal_list _A) flat_mappingb));;

let rec clean_up_temporal _A
  lb la back_index mapping =
    (let alpha_s = back_index_all_alpha back_index in
     let mappinga =
       map (fun alpha ->
             (match mapping alpha with None -> None
               | Some (inner, pseq) ->
                 (let pseqa = filtera (la alpha) pseq in
                  let (beta_s, innera) =
                    clean_up_inner_mapping _A (lb alpha)
                      (back_index_all_beta _A alpha back_index) inner
                    in
                   (if null beta_s && null pseqa then None
                     else Some ((alpha, beta_s), (innera, pseqa))))))
         alpha_s
       in
     let mappingb = filtera (fun entry -> not (is_none entry)) mappinga in
     let mappingc = map the mappingb in
     let back_indexa = map fst mappingc in
     let new_map =
       map (fun (a, b) -> (let (alpha, _) = a in (fun aa -> (alpha, aa))) b)
         mappingc
       in
      (back_indexa, map_of (equal_list _A) new_map));;

let rec insert_neg_alpha _A
  alpha_key tp obs_seq i back_index mapping =
    (match mapping alpha_key
      with None ->
        fun_upd (equal_list _A) mapping alpha_key (Some ((fun _ -> None), [tp]))
      | Some (inner_map, pseq) ->
        fun_upd (equal_list _A) mapping alpha_key
          (Some (inner_map, inserta equal_nat tp pseq)));;

let rec neg_stored sats a = (match sats a with None -> [] | Some (_, p) -> p);;

let rec op_LB_neg
  mode i dn obs sats =
    (let m = liv_top dn obs in
     let g = liv_prep dn obs in
      (fun a ->
        (let st = stored_alphas sats a in
          (match g
            with None ->
              keep_wit_l mode i obs (tps_list (dn (one_bit0a finite_num1)))
                (tps_list
                  (dn (numeral (numeral_bit0 (card_UNIV_num1, finite_num1))
                        (Bit0 One))))
                (filtera (fun k -> member (ceq_nat, ccompare_nat) k st)
                  (tps_list (dn (one_bit0a finite_num1))))
            | Some t ->
              (let k =
                 set (ceq_nat, ccompare_nat, set_impl_nat)
                   (keep_list (equal_Temporal mode Past) i
                     (with_bk
                       (fun r ->
                         tpi_s1 r &&
                           member (ceq_nat, ccompare_nat) (tpi_k r) st)
                       t))
                 in
                (fun j ->
                  (if less_eq_nat j m then member (ceq_nat, ccompare_nat) j k
                    else keep_wit_l mode i obs
                           (tps_list (dn (one_bit0a finite_num1)))
                           (tps_list
                             (dn (numeral
                                   (numeral_bit0 (card_UNIV_num1, finite_num1))
                                   (Bit0 One))))
                           (filtera
                             (fun ka -> member (ceq_nat, ccompare_nat) ka st)
                             (tps_list (dn (one_bit0a finite_num1))))
                           j)))))));;

let rec insert_time _A
  mode tp obs_seq i back_index mapping =
    (let alpha_s = back_index_all_alpha back_index in
     let res =
       map (fun alpha ->
             (let Some (inner, pseq) = mapping alpha in
              let beta_s = back_index_all_beta _A alpha back_index in
              let new_inner =
                map (fun beta ->
                      (match inner beta with None -> (Sats ([], []), [])
                        | Some sats -> update_sats_time mode sats obs_seq i))
                  beta_s
                in
              let new_sats = map fst new_inner in
              let outputs = zip beta_s (map snd new_inner) in
              let mappinga = map_of (equal_list _A) (zip beta_s new_sats) in
               ((mappinga, pseq), outputs)))
         alpha_s
       in
     let new_mappings = map fst res in
     let a = maps snd res in
      (map_of (equal_list _A) (zip alpha_s new_mappings), a));;

let rec neg_LP
  mode i dn obs =
    (let m = liv_top dn obs in
      (match liv_prep dn obs
        with None ->
          live_pt_l mode i obs (tps_list (dn (one_bit0a finite_num1)))
            (tps_list
              (dn (numeral (numeral_bit0 (card_UNIV_num1, finite_num1))
                    (Bit0 One))))
            []
        | Some t ->
          (let l =
             set (ceq_nat, ccompare_nat, set_impl_nat)
               (live_list (equal_Temporal mode Past) i t)
             in
            (fun p ->
              (if less_eq_nat p m then member (ceq_nat, ccompare_nat) p l
                else live_pt_l mode i obs
                       (tps_list (dn (one_bit0a finite_num1)))
                       (tps_list
                         (dn (numeral
                               (numeral_bit0 (card_UNIV_num1, finite_num1))
                               (Bit0 One))))
                       [] p)))));;

let rec until_walk
  ia i bi rest ca cb acc j n =
    (if equal_nata n zero_nata then true
      else (let r = dropWhile (obs_dead j) rest in
            let bj = to_ts_range (the (find (inside_tp j) r)) in
            let e1 = dropWhile (fun x -> less_nat x j) ca in
            let e2 = dropWhile (fun x -> less_nat x j) cb in
             (equal_nata j i &&
                not (less_eq_nat (left ia) zero_nata &&
                      less_eq_enat (Enat zero_nata) (right ia)) ||
               (box_fails bj bi ia || mem_head j e2 && acc)) &&
               until_walk ia i bi r e1 e2 (acc && mem_head j e1) (suc j)
                 (minus_nata n one_nata)));;

let rec until_ok
  dn obs ia i =
    (let j0 = suc (fold (comp (max ord_nat) obs_end) obs i) in
     let bi = approximate_ts i obs in
      (if box_fails (approximate_ts j0 obs) bi ia
        then (covered (dn (one_bit0a finite_num1)) i ||
               covered
                 (dn (numeral (numeral_bit0 (card_UNIV_num1, finite_num1))
                       (Bit0 One)))
                 i) &&
               until_walk ia i bi obs (rep_tpset (dn (one_bit0a finite_num1)))
                 (rep_tpset
                   (dn (numeral (numeral_bit0 (card_UNIV_num1, finite_num1))
                         (Bit0 One))))
                 true i (minus_nata j0 i)
        else false));;

let rec newly_until
  dna obsa dn obs i =
    filter (ceq_nat, ccompare_nat)
      (fun ia -> until_ok dn obs i ia && not (until_ok dna obsa i ia))
      (sup_set (ceq_nat, ccompare_nat) (set_of (dn (one_bit0a finite_num1)))
        (set_of
          (dn (numeral (numeral_bit0 (card_UNIV_num1, finite_num1))
                (Bit0 One)))));;

let rec find_index
  uu x1 = match uu, x1 with uu, [] -> zero_nata
    | p, x :: xs ->
        (if p x then zero_nata else plus_nata (find_index p xs) one_nata);;

let rec index _A xs = (fun a -> find_index (fun x -> eq _A x a) xs);;

let rec perm_tuple _A a b x = map (fun ba -> nth x (index _A a ba)) b;;

let rec neg_until_op _A
  dn proj i obs attrs back_index sats =
    Op (fun a ->
         (match a
           with Val (k, ia, v) ->
             (if equal_bit0a finite_num1 k (one_bit0a finite_num1)
               then (if neg_LP Future i dn obs ia
                      then (let bi = back_index_add_alpha _A v back_index in
                             ([], neg_until_op _A dn proj i obs attrs bi
                                    (insert_neg_alpha _A v ia obs i bi sats)))
                      else ([], neg_until_op _A dn proj i obs attrs back_index
                                  sats))
               else (if op_LB_neg Future i dn obs sats (proj v) ia
                      then (let ak = proj v in
                            let bi = back_index_add_beta _A ak v back_index in
                            let (satsa, out) =
                              insert_neg_beta _A Future ak v ia i obs
                                (neg_run Future i dn obs (neg_stored sats ak)
                                  (dn (one_bit0a finite_num1)))
                                sats
                              in
                             (map (fun j ->
                                    OVal (j,
   perm_tuple equal_nat
     (attrs (numeral (numeral_bit0 (card_UNIV_num1, finite_num1)) (Bit0 One)))
     (sane_union equal_nat (attrs (one_bit0a finite_num1))
       (attrs
         (numeral (numeral_bit0 (card_UNIV_num1, finite_num1)) (Bit0 One))))
     v))
                                out,
                               neg_until_op _A dn proj i obs attrs bi satsa))
                      else ([], neg_until_op _A dn proj i obs attrs back_index
                                  sats)))
           | TS (ia, t) ->
             (let obsa = insert_into_obsseq ia t obs in
              let (satsa, out) = insert_time _A Future ia obsa i back_index sats
                in
              let (bi, satsb) =
                clean_up_temporal _A (op_LB_neg Future i dn obsa satsa)
                  (fun _ -> neg_LP Future i dn obsa) back_index satsa
                in
               (maps (fun (w, aa) ->
                       map (fun j ->
                             OVal (j, perm_tuple equal_nat
(attrs (numeral (numeral_bit0 (card_UNIV_num1, finite_num1)) (Bit0 One)))
(sane_union equal_nat (attrs (one_bit0a finite_num1))
  (attrs (numeral (numeral_bit0 (card_UNIV_num1, finite_num1)) (Bit0 One))))
w))
                         aa)
                  out @
                  settle (newly_until dn obs dn obsa i),
                 neg_until_op _A dn proj i obsa attrs bi satsb))
           | Stl (k, c) ->
             (let dna =
                fun_upd (equal_bit0 finite_num1) dn k (tps_insert c (dn k)) in
              let (satsa, out) =
                (if equal_bit0a finite_num1 k (one_bit0a finite_num1)
                  then neg_settle_alpha _A Future i dn obs c back_index sats
                  else (sats, []))
                in
              let (bi, satsb) =
                clean_up_temporal _A (op_LB_neg Future i dna obs satsa)
                  (fun _ -> neg_LP Future i dna obs) back_index satsa
                in
               (maps (fun (w, aa) ->
                       map (fun j ->
                             OVal (j, perm_tuple equal_nat
(attrs (numeral (numeral_bit0 (card_UNIV_num1, finite_num1)) (Bit0 One)))
(sane_union equal_nat (attrs (one_bit0a finite_num1))
  (attrs (numeral (numeral_bit0 (card_UNIV_num1, finite_num1)) (Bit0 One))))
w))
                         aa)
                  out @
                  settle (newly_until dn obs dna obs i),
                 neg_until_op _A dna proj i obs attrs bi satsb))));;

let rec since_walk
  ia i bi c rest cb j n =
    (if equal_nata n zero_nata then true
      else (let r = dropWhile (obs_dead j) rest in
            let bj = to_ts_range (the (find (inside_tp j) r)) in
            let e2 = dropWhile (fun x -> less_nat x j) cb in
             (less_enat (plus_enat (snd bj) (right ia)) (Enat (fst bi)) ||
               (equal_nata i j &&
                  not (less_eq_nat (left ia) zero_nata &&
                        less_eq_enat (Enat zero_nata) (right ia)) ||
                 (box_fails bi bj ia ||
                   mem_head j e2 && less_eq_nat i (plus_nata j c)))) &&
               since_walk ia i bi c r e2 (suc j) (minus_nata n one_nata)));;

let rec run_len
  k x1 = match k, x1 with k, [] -> zero_nata
    | k, x :: xs ->
        (if equal_nata (suc x) k then suc (run_len x xs)
          else (if equal_nata x k then run_len k xs else zero_nata));;

let rec since_ok
  dn obs ia i =
    (covered (dn (one_bit0a finite_num1)) i ||
      covered
        (dn (numeral (numeral_bit0 (card_UNIV_num1, finite_num1)) (Bit0 One)))
        i) &&
      (let bi = approximate_ts i obs in
       let c =
         run_len (suc i)
           (rev (filtera (fun x -> less_eq_nat x i)
                  (rep_tpset (dn (one_bit0a finite_num1)))))
         in
        since_walk ia i bi c obs
          (rep_tpset
            (dn (numeral (numeral_bit0 (card_UNIV_num1, finite_num1))
                  (Bit0 One))))
          zero_nata (suc i));;

let rec newly_since
  dna obsa dn obs i =
    filter (ceq_nat, ccompare_nat)
      (fun ia -> since_ok dn obs i ia && not (since_ok dna obsa i ia))
      (sup_set (ceq_nat, ccompare_nat) (set_of (dn (one_bit0a finite_num1)))
        (set_of
          (dn (numeral (numeral_bit0 (card_UNIV_num1, finite_num1))
                (Bit0 One)))));;

let rec neg_since_op _A
  dn proj i obs attrs back_index sats =
    Op (fun a ->
         (match a
           with Val (k, ia, v) ->
             (if equal_bit0a finite_num1 k (one_bit0a finite_num1)
               then (if neg_LP Past i dn obs ia
                      then (let bi = back_index_add_alpha _A v back_index in
                             ([], neg_since_op _A dn proj i obs attrs bi
                                    (insert_neg_alpha _A v ia obs i bi sats)))
                      else ([], neg_since_op _A dn proj i obs attrs back_index
                                  sats))
               else (if op_LB_neg Past i dn obs sats (proj v) ia
                      then (let ak = proj v in
                            let bi = back_index_add_beta _A ak v back_index in
                            let (satsa, out) =
                              insert_neg_beta _A Past ak v ia i obs
                                (neg_run Past i dn obs (neg_stored sats ak)
                                  (dn (one_bit0a finite_num1)))
                                sats
                              in
                             (map (fun j ->
                                    OVal (j,
   perm_tuple equal_nat
     (attrs (numeral (numeral_bit0 (card_UNIV_num1, finite_num1)) (Bit0 One)))
     (sane_union equal_nat (attrs (one_bit0a finite_num1))
       (attrs
         (numeral (numeral_bit0 (card_UNIV_num1, finite_num1)) (Bit0 One))))
     v))
                                out,
                               neg_since_op _A dn proj i obs attrs bi satsa))
                      else ([], neg_since_op _A dn proj i obs attrs back_index
                                  sats)))
           | TS (ia, t) ->
             (let obsa = insert_into_obsseq ia t obs in
              let (satsa, out) = insert_time _A Past ia obsa i back_index sats
                in
              let (bi, satsb) =
                clean_up_temporal _A (op_LB_neg Past i dn obsa satsa)
                  (fun _ -> neg_LP Past i dn obsa) back_index satsa
                in
               (maps (fun (w, aa) ->
                       map (fun j ->
                             OVal (j, perm_tuple equal_nat
(attrs (numeral (numeral_bit0 (card_UNIV_num1, finite_num1)) (Bit0 One)))
(sane_union equal_nat (attrs (one_bit0a finite_num1))
  (attrs (numeral (numeral_bit0 (card_UNIV_num1, finite_num1)) (Bit0 One))))
w))
                         aa)
                  out @
                  settle (newly_since dn obs dn obsa i),
                 neg_since_op _A dn proj i obsa attrs bi satsb))
           | Stl (k, c) ->
             (let dna =
                fun_upd (equal_bit0 finite_num1) dn k (tps_insert c (dn k)) in
              let (satsa, out) =
                (if equal_bit0a finite_num1 k (one_bit0a finite_num1)
                  then neg_settle_alpha _A Past i dn obs c back_index sats
                  else (sats, []))
                in
              let (bi, satsb) =
                clean_up_temporal _A (op_LB_neg Past i dna obs satsa)
                  (fun _ -> neg_LP Past i dna obs) back_index satsa
                in
               (maps (fun (w, aa) ->
                       map (fun j ->
                             OVal (j, perm_tuple equal_nat
(attrs (numeral (numeral_bit0 (card_UNIV_num1, finite_num1)) (Bit0 One)))
(sane_union equal_nat (attrs (one_bit0a finite_num1))
  (attrs (numeral (numeral_bit0 (card_UNIV_num1, finite_num1)) (Bit0 One))))
w))
                         aa)
                  out @
                  settle (newly_since dn obs dna obs i),
                 neg_since_op _A dna proj i obs attrs bi satsb))));;

let rec filtereq_op
  attrs neg t1 t2 =
    Op (fun a ->
         (match a
           with Val (_, i, v) ->
             ((if (if neg then not else id)
                    (equal_event_dataa
                      (eval_trm (map_upds equal_nat (fun _ -> None) attrs v) t1)
                      (eval_trm (map_upds equal_nat (fun _ -> None) attrs v)
                        t2))
                then [OVal (i, v)] else []),
               filtereq_op attrs neg t1 t2)
           | TS (_, _) -> ([], filtereq_op attrs neg t1 t2)
           | Stl (_, c) -> ([OStl c], filtereq_op attrs neg t1 t2)));;

let rec ext_tuple
  attrs out_attrs x t w =
    map (comp the
          (fun_upd equal_nat (map_upds equal_nat (fun _ -> None) attrs w) x
            (Some (eval_trm (map_upds equal_nat (fun _ -> None) attrs w) t))))
      out_attrs;;

let rec ext_ok
  attrs x t w =
    not (membera equal_nat attrs x) ||
      equal_option equal_event_data
        (map_upds equal_nat (fun _ -> None) attrs w x)
        (Some (eval_trm (map_upds equal_nat (fun _ -> None) attrs w) t));;

let rec extendeq_op
  attrs out_attrs x t =
    Op (fun a ->
         (match a
           with Val (_, i, v) ->
             ((if ext_ok attrs x t v
                then [OVal (i, ext_tuple attrs out_attrs x t v)] else []),
               extendeq_op attrs out_attrs x t)
           | TS (_, _) -> ([], extendeq_op attrs out_attrs x t)
           | Stl (_, c) -> ([OStl c], extendeq_op attrs out_attrs x t)));;

let rec get_val
  t1 t2 =
    (match t1 with Var _ -> (let Const y = t2 in y) | Const x -> x
      | Plus (_, _) -> (let Const y = t2 in y)
      | Minus (_, _) -> (let Const y = t2 in y)
      | UMinus _ -> (let Const y = t2 in y)
      | Mult (_, _) -> (let Const y = t2 in y)
      | Div (_, _) -> (let Const y = t2 in y)
      | Mod (_, _) -> (let Const y = t2 in y) | F2i _ -> (let Const y = t2 in y)
      | I2f _ -> (let Const y = t2 in y));;

let rec eq_ok
  t1 t2 =
    (match t1 with Var _ -> false
      | Const x ->
        (match t2 with Var _ -> false | Const a -> equal_event_dataa x a
          | Plus (_, _) -> false | Minus (_, _) -> false | UMinus _ -> false
          | Mult (_, _) -> false | Div (_, _) -> false | Mod (_, _) -> false
          | F2i _ -> false | I2f _ -> false)
      | Plus (_, _) -> false | Minus (_, _) -> false | UMinus _ -> false
      | Mult (_, _) -> false | Div (_, _) -> false | Mod (_, _) -> false
      | F2i _ -> false | I2f _ -> false);;

let rec eq_batch
  t1 t2 n m =
    (if is_Const t1 && is_Const t2
      then (if eq_ok t1 t2 then map (fun j -> OVal (j, [])) (upt n m) else [])
      else map (fun j -> OVal (j, [get_val t1 t2])) (upt n m));;

let rec equality_op
  t1 t2 n =
    Op (fun a ->
         (match a
           with PVal (_, i, _) ->
             (eq_batch t1 t2 n (suc i),
               equality_op t1 t2 (max ord_nat n (suc i)))
           | PTS (i, _) ->
             (eq_batch t1 t2 n (suc i),
               equality_op t1 t2 (max ord_nat n (suc i)))
           | PStl c -> ([OStl c], equality_op t1 t2 n)));;

let rec antijoin_op _A
  dn proj bufs =
    Op (fun a ->
         (match a
           with Val (k, i, v) ->
             (if equal_bit0a finite_num1 k (one_bit0a finite_num1)
               then (if covered
                          (dn (numeral
                                (numeral_bit0 (card_UNIV_num1, finite_num1))
                                (Bit0 One)))
                          i
                      then ((if membera (equal_list _A)
                                  (buf_at bufs
                                    (numeral
                                      (numeral_bit0
(card_UNIV_num1, finite_num1))
                                      (Bit0 One))
                                    i)
                                  (proj v)
                              then [] else [OVal (i, v)]),
                             antijoin_op _A dn proj bufs)
                      else ([], antijoin_op _A dn proj
                                  (if membera (equal_list _A)
(buf_at bufs (numeral (numeral_bit0 (card_UNIV_num1, finite_num1)) (Bit0 One))
  i)
(proj v)
                                    then bufs
                                    else buf_add (one_bit0a finite_num1) i v
   bufs)))
               else ([], antijoin_op _A dn proj
                           (fun_upd (equal_bit0 finite_num1)
                             (if covered (dn (one_bit0a finite_num1)) i
                               then bufs
                               else buf_add
                                      (numeral
(numeral_bit0 (card_UNIV_num1, finite_num1)) (Bit0 One))
                                      i v bufs)
                             (one_bit0a finite_num1)
                             (fun_upd equal_nat (bufs (one_bit0a finite_num1)) i
                               (Some (filtera
                                       (fun va ->
 not (equal_lista _A (proj va) v))
                                       (buf_at bufs (one_bit0a finite_num1)
 i)))))))
           | TS (_, _) -> ([], antijoin_op _A dn proj bufs)
           | Stl (k, c) ->
             (let dna =
                fun_upd (equal_bit0 finite_num1) dn k (tps_insert c (dn k)) in
              let rel =
                (if equal_bit0a finite_num1 k
                      (numeral (numeral_bit0 (card_UNIV_num1, finite_num1))
                        (Bit0 One))
                  then map_filter
                         (fun x ->
                           (if not (membera (equal_list _A)
                                     (buf_at bufs
                                       (numeral
 (numeral_bit0 (card_UNIV_num1, finite_num1)) (Bit0 One))
                                       c)
                                     (proj x))
                             then Some (OVal (c, x)) else None))
                         (buf_at bufs (one_bit0a finite_num1) c)
                  else [])
                in
              let cmp = settle (newly_joint_dn k c dn) in
              let bufsa =
                (if equal_bit0a finite_num1 k
                      (numeral (numeral_bit0 (card_UNIV_num1, finite_num1))
                        (Bit0 One))
                  then buf_clear (one_bit0a finite_num1) c bufs
                  else buf_clear
                         (numeral (numeral_bit0 (card_UNIV_num1, finite_num1))
                           (Bit0 One))
                         c bufs)
                in
               (rel @ cmp, antijoin_op _A dna proj bufsa))));;

let rec special_ok
  past t i =
    covered t i &&
      (if past then equal_nata i zero_nata || covered t (minus_nata i one_nata)
        else covered t (suc i));;

let rec newly_special
  past c t =
    filter (ceq_nat, ccompare_nat)
      (fun i -> special_ok past (tps_insert c t) i && not (special_ok past t i))
      (set (ceq_nat, ccompare_nat, set_impl_nat)
        (upt (minus_nata c one_nata) (suc (suc c))));;

let rec tp_qualifies
  ia obs j i =
    equal_nata i j &&
      (less_eq_nat (left ia) zero_nata &&
        less_eq_enat (Enat zero_nata) (right ia)) ||
      (equal_nata (left ia) zero_nata ||
        less_eq_enat (plus_enat (snd (approximate_ts j obs)) (Enat (left ia)))
          (Enat (fst (approximate_ts i obs)))) &&
        less_eq_enat (snd (approximate_ts i obs))
          (plus_enat (Enat (fst (approximate_ts j obs))) (right ia));;

let rec qualifies
  past i obs tp = tp_qualifies i obs (tlo past tp) (thi past tp);;

let rec partition
  p x1 = match p, x1 with p, [] -> ([], [])
    | p, x :: xs ->
        (let (yes, no) = partition p xs in
          (if p x then (x :: yes, no) else (yes, x :: no)));;

let rec special_op
  past i dnc obs pend =
    Op (fun a ->
         (match a
           with Val (_, tp, v) ->
             (if not past && equal_nata tp zero_nata
               then ([], special_op past i dnc obs pend)
               else (if qualifies past i obs tp
                      then ([OVal (tgt past tp, v)],
                             special_op past i dnc obs pend)
                      else ([], special_op past i dnc obs (pend @ [(v, tp)]))))
           | TS (ia, t) ->
             (let obsa = insert_into_obsseq ia t obs in
              let (fired, penda) =
                partition (fun (_, aa) -> qualifies past i obsa aa) pend in
               (map (fun (v, tp) -> OVal (tgt past tp, v)) fired,
                 special_op past i dnc obsa penda))
           | Stl (_, c) ->
             (let dnca = tps_insert c dnc in
              let newly = newly_special past c dnc in
              let penda =
                filtera (fun x -> not (special_ok past dnca (tgt past (snd x))))
                  pend
                in
               (settle newly, special_op past i dnca obs penda))));;

let set_impl_list : (('a list), set_impla) phantom = Phantom Set_Choose;;

let rec exists_op
  attrs dnc bufs =
    Op (fun a ->
         (match a
           with Val (_, i, v) ->
             (let va =
                perm_tuple equal_nat attrs
                  (filtera (fun x -> not (equal_nata x zero_nata)) attrs) v
                in
               (if member
                     ((ceq_list ceq_event_data),
                       (ccompare_list ccompare_event_data))
                     va (match bufs i
                          with None ->
                            set_empty
                              ((ceq_list ceq_event_data),
                                (ccompare_list ccompare_event_data))
                              (of_phantom set_impl_list)
                          | Some s -> s)
                 then ([], exists_op attrs dnc bufs)
                 else ([OVal (i, va)],
                        exists_op attrs dnc
                          (fun_upd equal_nat bufs i
                            (Some (insert
                                    ((ceq_list ceq_event_data),
                                      (ccompare_list ccompare_event_data))
                                    va (match bufs i
 with None ->
   set_empty ((ceq_list ceq_event_data), (ccompare_list ccompare_event_data))
     (of_phantom set_impl_list)
 | Some s -> s)))))))
           | TS (_, _) -> ([], exists_op attrs dnc bufs)
           | Stl (_, c) ->
             ([OStl c],
               exists_op attrs (tps_insert c dnc)
                 (fun_upd equal_nat bufs c None))));;

let rec comp_op (_A1, _A2)
  ops op =
    Op (fun ev ->
         (let (vsi, opi) = steps op (ii ev) in
          let (vs, (opsa, opa)) =
            fold (fun k (vs, (opsa, opa)) ->
                   (let (vsk, opk) = step (opsa k) ev in
                    let (vsa, opb) = steps opa (map (oi k) vsk) in
                     (vs @ vsa, (fun_upd _A2 opsa k opk, opb))))
              (enum _A1) (vsi, (ops, opi))
            in
           (vs, comp_op (_A1, _A2) opsa opa)));;

let rec insert_alpha _A
  mode alpha_key tp obs_seq i back_index mapping =
    (match mapping alpha_key
      with None ->
        (fun_upd (equal_list _A) mapping alpha_key
           (Some ((fun _ -> None), [tp])),
          [])
      | Some (inner_map, pseq) ->
        (let pseqa = inserta equal_nat tp pseq in
         let all_beta = back_index_all_beta _A alpha_key back_index in
         let beta_sats_output =
           map (fun beta ->
                 (let sats =
                    (match inner_map beta with None -> Sats ([], [])
                      | Some x -> x)
                    in
                  let (satsa, output) =
                    update_alpha_sats mode sats pseqa obs_seq i in
                   (beta, (satsa, output))))
             all_beta
           in
         let output = map (fun (beta, (_, a)) -> (beta, a)) beta_sats_output in
         let satss =
           map (fun (beta, (sats, _)) -> (beta, sats)) beta_sats_output in
          (fun_upd (equal_list _A) mapping alpha_key
             (Some (map_of (equal_list _A) satss, pseqa)),
            output)));;

let rec insert_beta _A
  mode alpha_key beta_key tp i obs_seq mapping =
    (match mapping alpha_key
      with None ->
        (let (sats, output) =
           insert_beta_in_sats (Sats ([], [])) mode tp i obs_seq [] in
         let new_mapping =
           fun_upd (equal_list _A) mapping alpha_key
             (Some (fun_upd (equal_list _A) (fun _ -> None) beta_key
                      (Some sats),
                     []))
           in
          (new_mapping, output))
      | Some (inner_map, pseq) ->
        (let sats =
           (match inner_map beta_key with None -> Sats ([], [])
             | Some sats -> sats)
           in
         let (satsa, output) = insert_beta_in_sats sats mode tp i obs_seq pseq
           in
         let new_mapping =
           fun_upd (equal_list _A) mapping alpha_key
             (Some (fun_upd (equal_list _A) inner_map beta_key (Some satsa),
                     pseq))
           in
          (new_mapping, output)));;

let rec op_LB_fut
  i dn obs sats =
    (let m = liv_top dn obs in
     let g = liv_prep dn obs in
      (fun a ->
        (let st = stored_alphas sats a in
          (match g
            with None ->
              keep_wit_l Future i obs (tps_list (dn (one_bit0a finite_num1)))
                (tps_list
                  (dn (numeral (numeral_bit0 (card_UNIV_num1, finite_num1))
                        (Bit0 One))))
                (filtera (fun k -> not (member (ceq_nat, ccompare_nat) k st))
                  (tps_list (dn (one_bit0a finite_num1))))
            | Some t ->
              (let k =
                 set (ceq_nat, ccompare_nat, set_impl_nat)
                   (keep_list false i
                     (with_bk
                       (fun r ->
                         tpi_s1 r &&
                           not (member (ceq_nat, ccompare_nat) (tpi_k r) st))
                       t))
                 in
                (fun j ->
                  (if less_eq_nat j m then member (ceq_nat, ccompare_nat) j k
                    else keep_wit_l Future i obs
                           (tps_list (dn (one_bit0a finite_num1)))
                           (tps_list
                             (dn (numeral
                                   (numeral_bit0 (card_UNIV_num1, finite_num1))
                                   (Bit0 One))))
                           (filtera
                             (fun ka ->
                               not (member (ceq_nat, ccompare_nat) ka st))
                             (tps_list (dn (one_bit0a finite_num1))))
                           j)))))));;

let rec op_LA_fut
  i dn obs sats =
    (let m = liv_top dn obs in
     let g = liv_prep dn obs in
      (fun a ->
        (let st = stored_alphas sats a in
          (match g
            with None ->
              live_pt_l Future i obs (tps_list (dn (one_bit0a finite_num1)))
                (tps_list
                  (dn (numeral (numeral_bit0 (card_UNIV_num1, finite_num1))
                        (Bit0 One))))
                (filtera (fun k -> not (member (ceq_nat, ccompare_nat) k st))
                  (tps_list (dn (one_bit0a finite_num1))))
            | Some t ->
              (let l =
                 set (ceq_nat, ccompare_nat, set_impl_nat)
                   (live_list false i
                     (with_bk
                       (fun r ->
                         tpi_s1 r &&
                           not (member (ceq_nat, ccompare_nat) (tpi_k r) st))
                       t))
                 in
                (fun p ->
                  (if less_eq_nat p m then member (ceq_nat, ccompare_nat) p l
                    else live_pt_l Future i obs
                           (tps_list (dn (one_bit0a finite_num1)))
                           (tps_list
                             (dn (numeral
                                   (numeral_bit0 (card_UNIV_num1, finite_num1))
                                   (Bit0 One))))
                           (filtera
                             (fun k ->
                               not (member (ceq_nat, ccompare_nat) k st))
                             (tps_list (dn (one_bit0a finite_num1))))
                           p)))))));;

let rec until_op _A
  dn proj i obs attrs back_index sats =
    Op (fun a ->
         (match a
           with Val (k, ia, v) ->
             (if equal_bit0a finite_num1 k (one_bit0a finite_num1)
               then (if op_LA_fut i dn obs sats v ia
                      then (let bi = back_index_add_alpha _A v back_index in
                            let (satsa, out) =
                              insert_alpha _A Future v ia obs i bi sats in
                             (maps (fun (w, aa) ->
                                     map (fun j ->
   OVal (j, perm_tuple equal_nat
              (attrs
                (numeral (numeral_bit0 (card_UNIV_num1, finite_num1))
                  (Bit0 One)))
              (sane_union equal_nat (attrs (one_bit0a finite_num1))
                (attrs
                  (numeral (numeral_bit0 (card_UNIV_num1, finite_num1))
                    (Bit0 One))))
              w))
                                       aa)
                                out,
                               until_op _A dn proj i obs attrs bi satsa))
                      else ([], until_op _A dn proj i obs attrs back_index
                                  sats))
               else (if op_LB_fut i dn obs sats (proj v) ia
                      then (let ak = proj v in
                            let bi = back_index_add_beta _A ak v back_index in
                            let (satsa, out) =
                              insert_beta _A Future ak v ia i obs sats in
                             (map (fun j ->
                                    OVal (j,
   perm_tuple equal_nat
     (attrs (numeral (numeral_bit0 (card_UNIV_num1, finite_num1)) (Bit0 One)))
     (sane_union equal_nat (attrs (one_bit0a finite_num1))
       (attrs
         (numeral (numeral_bit0 (card_UNIV_num1, finite_num1)) (Bit0 One))))
     v))
                                out,
                               until_op _A dn proj i obs attrs bi satsa))
                      else ([], until_op _A dn proj i obs attrs back_index
                                  sats)))
           | TS (ia, t) ->
             (let obsa = insert_into_obsseq ia t obs in
              let (satsa, out) = insert_time _A Future ia obsa i back_index sats
                in
              let (bi, satsb) =
                clean_up_temporal _A (op_LB_fut i dn obsa satsa)
                  (op_LA_fut i dn obsa satsa) back_index satsa
                in
               (maps (fun (w, aa) ->
                       map (fun j ->
                             OVal (j, perm_tuple equal_nat
(attrs (numeral (numeral_bit0 (card_UNIV_num1, finite_num1)) (Bit0 One)))
(sane_union equal_nat (attrs (one_bit0a finite_num1))
  (attrs (numeral (numeral_bit0 (card_UNIV_num1, finite_num1)) (Bit0 One))))
w))
                         aa)
                  out @
                  settle (newly_until dn obs dn obsa i),
                 until_op _A dn proj i obsa attrs bi satsb))
           | Stl (k, c) ->
             (let dna =
                fun_upd (equal_bit0 finite_num1) dn k (tps_insert c (dn k)) in
              let (bi, satsa) =
                clean_up_temporal _A (op_LB_fut i dna obs sats)
                  (op_LA_fut i dna obs sats) back_index sats
                in
               (settle (newly_until dn obs dna obs i),
                 until_op _A dna proj i obs attrs bi satsa))));;

let rec union_op
  dn attrs x =
    Op (fun a ->
         (match a
           with Val (k, i, v) ->
             (let va =
                (if equal_bit0a finite_num1 k (one_bit0a finite_num1) then v
                  else perm_tuple equal_nat
                         (attrs
                           (numeral (numeral_bit0 (card_UNIV_num1, finite_num1))
                             (Bit0 One)))
                         (attrs (one_bit0a finite_num1)) v)
                in
               (if member
                     ((ceq_list ceq_event_data),
                       (ccompare_list ccompare_event_data))
                     va (match x i
                          with None ->
                            set_empty
                              ((ceq_list ceq_event_data),
                                (ccompare_list ccompare_event_data))
                              (of_phantom set_impl_list)
                          | Some s -> s)
                 then ([], union_op dn attrs x)
                 else ([OVal (i, va)],
                        union_op dn attrs
                          (fun_upd equal_nat x i
                            (Some (match x i
                                    with None ->
                                      insert
((ceq_list ceq_event_data), (ccompare_list ccompare_event_data)) va
(set_empty ((ceq_list ceq_event_data), (ccompare_list ccompare_event_data))
  (of_phantom set_impl_list))
                                    | Some aa ->
                                      insert
((ceq_list ceq_event_data), (ccompare_list ccompare_event_data)) va aa))))))
           | TS (_, _) -> ([], union_op dn attrs x)
           | Stl (k, c) ->
             (let dna =
                fun_upd (equal_bit0 finite_num1) dn k (tps_insert c (dn k)) in
               (settle (newly_joint_dn k c dn),
                 union_op dna attrs
                   (if covered (dn (other k)) c then fun_upd equal_nat x c None
                     else x)))));;

let rec since_op _A
  dn proj i obs attrs back_index sats =
    Op (fun a ->
         (match a
           with Val (k, ia, v) ->
             (if equal_bit0a finite_num1 k (one_bit0a finite_num1)
               then (if op_LA i dn obs sats v ia
                      then (let bi = back_index_add_alpha _A v back_index in
                            let (satsa, out) =
                              insert_alpha _A Past v ia obs i bi sats in
                             (maps (fun (w, aa) ->
                                     map (fun j ->
   OVal (j, perm_tuple equal_nat
              (attrs
                (numeral (numeral_bit0 (card_UNIV_num1, finite_num1))
                  (Bit0 One)))
              (sane_union equal_nat (attrs (one_bit0a finite_num1))
                (attrs
                  (numeral (numeral_bit0 (card_UNIV_num1, finite_num1))
                    (Bit0 One))))
              w))
                                       aa)
                                out,
                               since_op _A dn proj i obs attrs bi satsa))
                      else ([], since_op _A dn proj i obs attrs back_index
                                  sats))
               else (if op_LB i dn obs sats (proj v) ia
                      then (let ak = proj v in
                            let bi = back_index_add_beta _A ak v back_index in
                            let (satsa, out) =
                              insert_beta _A Past ak v ia i obs sats in
                             (map (fun j ->
                                    OVal (j,
   perm_tuple equal_nat
     (attrs (numeral (numeral_bit0 (card_UNIV_num1, finite_num1)) (Bit0 One)))
     (sane_union equal_nat (attrs (one_bit0a finite_num1))
       (attrs
         (numeral (numeral_bit0 (card_UNIV_num1, finite_num1)) (Bit0 One))))
     v))
                                out,
                               since_op _A dn proj i obs attrs bi satsa))
                      else ([], since_op _A dn proj i obs attrs back_index
                                  sats)))
           | TS (ia, t) ->
             (let obsa = insert_into_obsseq ia t obs in
              let (satsa, out) = insert_time _A Past ia obsa i back_index sats
                in
              let (bi, satsb) =
                clean_up_temporal _A (op_LB i dn obsa satsa)
                  (op_LA i dn obsa satsa) back_index satsa
                in
               (maps (fun (w, aa) ->
                       map (fun j ->
                             OVal (j, perm_tuple equal_nat
(attrs (numeral (numeral_bit0 (card_UNIV_num1, finite_num1)) (Bit0 One)))
(sane_union equal_nat (attrs (one_bit0a finite_num1))
  (attrs (numeral (numeral_bit0 (card_UNIV_num1, finite_num1)) (Bit0 One))))
w))
                         aa)
                  out @
                  settle (newly_since dn obs dn obsa i),
                 since_op _A dn proj i obsa attrs bi satsb))
           | Stl (k, c) ->
             (let dna =
                fun_upd (equal_bit0 finite_num1) dn k (tps_insert c (dn k)) in
              let (bi, satsa) =
                clean_up_temporal _A (op_LB i dna obs sats)
                  (op_LA i dna obs sats) back_index sats
                in
               (settle (newly_since dn obs dna obs i),
                 since_op _A dna proj i obs attrs bi satsa))));;

let rec build
  = function Pred (p, ts) -> pred_op p ts
    | Equality (t1, t2) -> equality_op t1 t2 zero_nata
    | FilterEq (alpha, neg, t1, t2) ->
        comp_op (enum_num1, equal_num1) (fun _ -> build alpha)
          (filtereq_op (fv_tra alpha) neg t1 t2)
    | ExtendEq (alpha, x, t) ->
        comp_op (enum_num1, equal_num1) (fun _ -> build alpha)
          (extendeq_op (fv_tra alpha) (fv_tra (ExtendEq (alpha, x, t))) x t)
    | Exists alpha ->
        comp_op (enum_num1, equal_num1) (fun _ -> build alpha)
          (exists_op (fv_tra alpha) tps_empty (fun _ -> None))
    | Union (alpha, beta) ->
        comp_op
          ((enum_bit0 (card_UNIV_num1, finite_num1)), (equal_bit0 finite_num1))
          (fun k ->
            (if equal_bit0a finite_num1 k (one_bit0a finite_num1)
              then build alpha else build beta))
          (union_op (fun _ -> tps_empty)
            (fun k ->
              (if equal_bit0a finite_num1 k (one_bit0a finite_num1)
                then fv_tra alpha else fv_tra beta))
            (fun _ -> None))
    | Join (alpha, beta) ->
        comp_op
          ((enum_bit0 (card_UNIV_num1, finite_num1)), (equal_bit0 finite_num1))
          (fun k ->
            (if equal_bit0a finite_num1 k (one_bit0a finite_num1)
              then build alpha else build beta))
          (join_op equal_event_data (fun _ -> tps_empty)
            (fun k ->
              (if equal_bit0a finite_num1 k (one_bit0a finite_num1)
                then fv_tra alpha else fv_tra beta))
            (fun _ _ -> None))
    | AntiJoin (alpha, beta) ->
        comp_op
          ((enum_bit0 (card_UNIV_num1, finite_num1)), (equal_bit0 finite_num1))
          (fun k ->
            (if equal_bit0a finite_num1 k (one_bit0a finite_num1)
              then build alpha else build beta))
          (antijoin_op equal_event_data (fun _ -> tps_empty)
            (perm_tuple equal_nat (fv_tra alpha) (fv_tra beta))
            (fun _ _ -> None))
    | Prev (i, beta) ->
        comp_op (enum_num1, equal_num1) (fun _ -> build beta)
          (special_op true i tps_empty [InfInterval (zero_nata, zero_nata)] [])
    | Next (i, beta) ->
        comp_op (enum_num1, equal_num1) (fun _ -> build beta)
          (special_op false i tps_empty [InfInterval (zero_nata, zero_nata)] [])
    | Since (alpha, i, beta) ->
        comp_op
          ((enum_bit0 (card_UNIV_num1, finite_num1)), (equal_bit0 finite_num1))
          (fun k ->
            (if equal_bit0a finite_num1 k (one_bit0a finite_num1)
              then build alpha else build beta))
          (since_op equal_event_data (fun _ -> tps_empty)
            (perm_tuple equal_nat (fv_tra beta) (fv_tra alpha)) i
            [InfInterval (zero_nata, zero_nata)]
            (fun k ->
              (if equal_bit0a finite_num1 k (one_bit0a finite_num1)
                then fv_tra alpha else fv_tra beta))
            [] (fun _ -> None))
    | Until (alpha, i, beta) ->
        comp_op
          ((enum_bit0 (card_UNIV_num1, finite_num1)), (equal_bit0 finite_num1))
          (fun k ->
            (if equal_bit0a finite_num1 k (one_bit0a finite_num1)
              then build alpha else build beta))
          (until_op equal_event_data (fun _ -> tps_empty)
            (perm_tuple equal_nat (fv_tra beta) (fv_tra alpha)) i
            [InfInterval (zero_nata, zero_nata)]
            (fun k ->
              (if equal_bit0a finite_num1 k (one_bit0a finite_num1)
                then fv_tra alpha else fv_tra beta))
            [] (fun _ -> None))
    | NegSince (alpha, i, beta) ->
        comp_op
          ((enum_bit0 (card_UNIV_num1, finite_num1)), (equal_bit0 finite_num1))
          (fun k ->
            (if equal_bit0a finite_num1 k (one_bit0a finite_num1)
              then build alpha else build beta))
          (neg_since_op equal_event_data (fun _ -> tps_empty)
            (perm_tuple equal_nat (fv_tra beta) (fv_tra alpha)) i
            [InfInterval (zero_nata, zero_nata)]
            (fun k ->
              (if equal_bit0a finite_num1 k (one_bit0a finite_num1)
                then fv_tra alpha else fv_tra beta))
            [] (fun _ -> None))
    | NegUntil (alpha, i, beta) ->
        comp_op
          ((enum_bit0 (card_UNIV_num1, finite_num1)), (equal_bit0 finite_num1))
          (fun k ->
            (if equal_bit0a finite_num1 k (one_bit0a finite_num1)
              then build alpha else build beta))
          (neg_until_op equal_event_data (fun _ -> tps_empty)
            (perm_tuple equal_nat (fv_tra beta) (fv_tra alpha)) i
            [InfInterval (zero_nata, zero_nata)]
            (fun k ->
              (if equal_bit0a finite_num1 k (one_bit0a finite_num1)
                then fv_tra alpha else fv_tra beta))
            [] (fun _ -> None));;

let rec interval
  l r = Abs_I (if less_eq_enat (Enat l) r then (l, r)
                else rep_I (failwith "undefined"));;

end;; (*struct OOOMon*)
