theory JoinRefined
  imports BaseRefined
begin

section ‹Pure join combinatorics (decoupled copy from the frozen Join theory)›

fun join_keys where "join_keys kvs (x, c) s = (case_option None (λv.
            case kvs x of None ⇒ Some (c # v) | Some d ⇒ if c = d then Some v else None) s)"

definition join_tuple :: "nat list ⇒ 'a list ⇒ nat list ⇒ 'a list ⇒ 'a list option" where
  "join_tuple a1 v1 a2 v2 =
     (let kvs = map_of (filter (λ(x, v). x ∈ set a2) (zip a1 v1));
          rhs = fold (join_keys kvs) (zip a2 v2) (Some [])
     in map_option (λv. v1 @ rev v) rhs)"
  
definition join_with_buffer_lhs :: "nat list ⇒ 'a list list ⇒ nat list ⇒ 'a list ⇒ 'a list list" where 
  "join_with_buffer_lhs a1 vs a2 v2 = these (map (λv1. join_tuple a1 v1 a2 v2) vs)"

definition join_with_buffer_rhs :: "nat list ⇒ 'a list ⇒ nat list ⇒ 'a list list ⇒ 'a list list" where 
  "join_with_buffer_rhs a1 v1 a2 vs = these (map (λv2. join_tuple a1 v1 a2 v2) vs)"


definition JOIN :: "(2 ⇒ nat list) ⇒ ('a list × nat) set ⇒ ('a list × nat) set ⇒ ('a list × nat) set" where
  "JOIN attrs A B = {(u, i). length u = length (sane_union (attrs 1) (attrs 2)) ∧
    (∃v w. (v, i) ∈ A ∧ (w, i) ∈ B ∧
    Map.empty(attrs 1 [↦] v) = (Map.empty(sane_union (attrs 1) (attrs 2) [↦] u) |` set (attrs 1)) ∧
    Map.empty(attrs 2 [↦] w) = (Map.empty(sane_union (attrs 1) (attrs 2) [↦] u) |` set (attrs 2)))}"


lemma join_with_buffer_Nil[simp]:
  "join_with_buffer_rhs a v b [] = []" "join_with_buffer_lhs a [] b v = []"
  by (auto simp: join_with_buffer_rhs_def join_with_buffer_lhs_def)

lemma join_tuple_id: "length a = length b ⟹ distinct a ⟹ 
  join_tuple a b [] [] = Some b" 
  by (induction a b rule: list_induct2) (auto simp: join_tuple_def)

lemma join_keys_None[simp]:  "fold (join_keys kvs) xys None = None"
  by (induct xys) auto

lemma fold_join_keys_cong: "xys = xys' ⟹ acc = acc' ⟹ ∀x ∈ fst ` set xys. m x = m' x ⟹
 fold (join_keys m) xys acc = fold (join_keys m') xys' acc'"
  by (induction xys arbitrary: xys' acc acc') (auto split: option.splits)

lemma with_some_acc: "distinct a ⟹  x ∉ set xs ⟹ distinct xs ⟹ x ∉ set a ⟹
fold (join_keys (map_of (filter (λ(xa, v). xa = x ∨ xa ∈ set xs) (zip a v)))) (zip xs ys) (Some [y])
= fold (join_keys (map_of (filter (λ(xa, v). xa ∈ set xs) (zip a v)))) (zip xs ys) (Some [y])"
  by (smt (verit, ccfv_threshold) filter_cong in_set_zip nth_mem split_beta)

lemma without_some_acc:  "distinct a ⟹  x ∉ set xs ⟹ distinct xs ⟹ x ∉ set a ⟹
fold (join_keys (map_of (filter (λ(xa, v). xa = x ∨ xa ∈ set xs) (zip a v)))) (zip xs ys) (Some [])
= fold (join_keys (map_of (filter (λ(xa, v). xa ∈ set xs) (zip a v)))) (zip xs ys) (Some [])"
  by (smt (verit, ccfv_threshold) filter_cong in_set_zip nth_mem split_beta)

lemma fold_dangling_same_acc:  "distinct a ⟹ x ∉ set xs ⟹ distinct xs ⟹ x ∉ set a ⟹
fold (join_keys (map_of (filter (λ(xa, v). xa = x ∨ xa ∈ set xs) (zip a v)))) (zip xs ys) acc
= fold (join_keys (map_of (filter (λ(xa, v). xa ∈ set xs) (zip a v)))) (zip xs ys) acc"
  by (smt (verit, best) filter_cong in_set_zip nth_mem split_beta)

lemma fold_join_keys_some_acc: "fold (join_keys m) xys (Some (zs @ zs')) = Some z ⟹ 
  ∃z'. fold (join_keys m) xys (Some zs) = Some z' ∧ z = z' @ zs'"
  by (induction xys arbitrary: zs z) (auto split: option.splits)

lemma fold_join_keys_some_acc_rev: "fold (join_keys m) xys (Some zs) = Some z ⟹ 
  ∃z'. fold (join_keys m) xys (Some (zs @ zs')) = Some z' ∧ z @ zs' = z'" 
proof (induction xys arbitrary: zs z)
  case Nil
  then show ?case by fastforce
next
  case (Cons xy xys)
  obtain x c where xy: "xy = (x, c)" by (cases xy)
  from Cons.prems have "fold (join_keys m) xys (join_keys m (x, c) (Some zs)) = Some z"
    by (simp add: xy)
  then obtain a where a: "join_keys m (x, c) (Some zs) = Some a"
    and fold_a: "fold (join_keys m) xys (Some a) = Some z"
    by (cases "join_keys m (x, c) (Some zs)") auto
  have shift: "join_keys m (x, c) (Some (zs @ zs')) = Some (a @ zs')"
    using a by (auto split: option.splits if_splits)
  from Cons.IH[OF fold_a] obtain z' where
    "fold (join_keys m) xys (Some (a @ zs')) = Some z'" "z @ zs' = z'"
    by blast
  then show ?case using shift by (auto simp: xy)
qed

lemma map_of_filter_fst: "map_of (filter (λ(k, v). P k) l) x = (if P x then map_of l x else None)"
  by (induction l) auto

lemma map_upds_eq_map_of_zip:
  "distinct xs ⟹ length xs = length ys ⟹ [xs [↦] ys] = map_of (zip xs ys)"
  by (simp add: map_upds_def distinct_map_of_rev)

lemma fold_join_keys_acc_append:
  "fold (join_keys m) xys (Some (zs @ zs'))
     = map_option (λr. r @ zs') (fold (join_keys m) xys (Some zs))"
proof (induction xys arbitrary: zs)
  case Nil then show ?case by simp
next
  case (Cons xy xys) obtain x c where xy: "xy = (x, c)" by (cases xy)
  have "join_keys m (x, c) (Some (zs @ zs')) = map_option (λr. r @ zs') (join_keys m (x, c) (Some zs))"
    by (auto split: option.splits if_splits)
  then show ?case using Cons.IH by (auto simp: xy split: option.splits) (metis append_Cons)
qed

lemma join_tuple_Cons: "length a = length v ⟹ length xs = length ys ⟹
  distinct a ⟹ distinct (x # xs) ⟹
  join_tuple a v (x # xs) (y # ys) = Some u ⟷
  (x ∈ set a ⟶ [a [↦] v] x = Some y) ∧
  join_tuple (if x ∈ set a then a else a @ [x]) (if x ∈ set a then v else v @ [y]) xs ys = Some u"
proof -
  assume la: "length a = length v" and lxy: "length xs = length ys"
    and da: "distinct a" and dx: "distinct (x # xs)"
  from dx have xxs: "x ∉ set xs" and dxs: "distinct xs" by auto
  define kvs where "kvs = map_of (filter (λ(z, vz). z ∈ set (x # xs)) (zip a v))"
  define kvst where "kvst = map_of (filter (λ(z, vz). z ∈ set xs) (zip a v))"
  have cong: "fold (join_keys kvs) (zip xs ys) acc = fold (join_keys kvst) (zip xs ys) acc" for acc
    by (rule fold_join_keys_cong[OF refl refl]) (auto simp: kvs_def kvst_def map_of_filter_fst dest: set_zip_leftD)
  have kvsx: "kvs x = [a [↦] v] x" by (simp add: kvs_def map_of_filter_fst map_upds_eq_map_of_zip[OF da la])
  have dom: "([a [↦] v] x = None) = (x ∉ set a)"
  proof -
    have "dom [a [↦] v] = set a" using la by simp
    then show ?thesis by blast
  qed
  have head: "join_keys kvs (x, y) (Some []) =
      (if x ∈ set a then (if [a [↦] v] x = Some y then Some [] else None) else Some [y])"
    using dom by (auto simp: kvsx split: option.splits)
  have lhs: "join_tuple a v (x # xs) (y # ys)
      = map_option (λr. v @ rev r) (fold (join_keys kvst) (zip xs ys) (join_keys kvs (x, y) (Some [])))"
    using kvs_def local.cong by (simp add: join_tuple_def Let_def kvs_def[symmetric] cong) 
  have rhs_kvs: "map_of (filter (λ(z, vz). z ∈ set xs)
        (zip (if x ∈ set a then a else a @ [x]) (if x ∈ set a then v else v @ [y]))) = kvst"
  proof (cases "x ∈ set a")
    case True then show ?thesis by (simp add: kvst_def)
  next
    case False
    have "zip (a @ [x]) (v @ [y]) = zip a v @ [(x, y)]" using la by simp
    then show ?thesis using xxs False by (simp add: kvst_def)
  qed
  have rhs: "join_tuple (if x ∈ set a then a else a @ [x]) (if x ∈ set a then v else v @ [y]) xs ys
      = map_option (λr. (if x ∈ set a then v else v @ [y]) @ rev r)
          (fold (join_keys kvst) (zip xs ys) (Some []))"
    by (simp add: join_tuple_def Let_def rhs_kvs)
  show ?thesis
  proof (cases "x ∈ set a")
    case True
    have baseT: "join_tuple a v xs ys
        = map_option (λr. v @ rev r) (fold (join_keys kvst) (zip xs ys) (Some []))"
      using rhs True by simp
    from True show ?thesis
      by (cases "[a [↦] v] x = Some y") (simp_all add: lhs baseT head del: join_keys.simps)
  next
    case False
    have base: "join_tuple a v (x # xs) (y # ys)
        = map_option (λr. v @ rev r) (fold (join_keys kvst) (zip xs ys) (Some [y]))"
      using False by (simp add: lhs head del: join_keys.simps)
    have rhsF: "join_tuple (a @ [x]) (v @ [y]) xs ys
        = map_option (λr. (v @ [y]) @ rev r) (fold (join_keys kvst) (zip xs ys) (Some []))" using rhs False by simp
    from base have "join_tuple a v (x # xs) (y # ys) = join_tuple (a @ [x]) (v @ [y]) xs ys"
      by (simp add: rhsF fold_join_keys_acc_append[where zs="[]" and zs'="[y]", simplified] option.map_comp o_def)
    then show ?thesis using False by simp
  qed
qed

lemma map_upds_snoc:
  "length xs = length ys ⟹ m(xs @ [x] [↦] ys @ [y]) = (m(xs [↦] ys))(x ↦ y)"
  by (induction xs ys arbitrary: m rule: list_induct2) (auto)

lemma join_tuple_Some: "length a = length v
   ⟹ length b = length w
   ⟹ distinct a ⟹ distinct b ⟹
  join_tuple a v b w = Some u ⟷
  length u = length (sane_union a b) ∧
  Map.empty(a [↦] v) = (Map.empty(sane_union a b [↦] u) |` set a) ∧
  Map.empty(b [↦] w) = (Map.empty(sane_union a b [↦] u) |` set b)"
proof -
  assume la: "length a = length v" and lbw: "length b = length w"
    and da: "distinct a" and db: "distinct b"
  from lbw la da db show ?thesis
  proof (induction b w arbitrary: a v u rule: list_induct2)
    case Nil
    then show ?case by (auto simp: join_tuple_id sane_union_Cons map_upds_eqD)
  next
    case (Cons x xs y ys)
    from Cons.prems have la0: "length a = length v" and da0: "distinct a"
      and dxxs: "distinct (x # xs)" by auto
    from dxxs have xxs: "x ∉ set xs" and dxs: "distinct xs" by auto
    define a' where "a' = (if x ∈ set a then a else a @ [x])"
    define v' where "v' = (if x ∈ set a then v else v @ [y])"
    define SU where "SU = sane_union a' xs"
    have la': "length a' = length v'" using la0 by (simp add: a'_def v'_def)
    have da': "distinct a'" using da0 by (simp add: a'_def)
    have su: "sane_union a (x # xs) = SU"
      unfolding SU_def a'_def by (rule sane_union_Cons[OF xxs dxs])
    have peel: "(join_tuple a v (x # xs) (y # ys) = Some u)
        = ((x ∈ set a ⟶ [a [↦] v] x = Some y) ∧ join_tuple a' v' xs ys = Some u)"
      unfolding a'_def v'_def by (rule join_tuple_Cons[OF la0 Cons.hyps da0 dxxs])
    have IH: "(join_tuple a' v' xs ys = Some u)
        = (length u = length SU ∧ [a' [↦] v'] = [SU [↦] u] |` set a' ∧ [xs [↦] ys] = [SU [↦] u] |` set xs)"
      unfolding SU_def by (rule Cons.IH[OF la' da' dxs])
    have nx1: "[xs [↦] ys] x = None" and nx2: "([SU [↦] u] |` set xs) x = None"
      using xxs by (simp_all)
    have mapbC: "([x # xs [↦] y # ys] = [SU [↦] u] |` set (x # xs))
        = ([SU [↦] u] x = Some y ∧ [xs [↦] ys] = [SU [↦] u] |` set xs)"
      unfolding list.set map_upds_Cons map_upds_twist[OF xxs] restrict_map_insert
      using nx1 nx2 by (metis fun_upd_same fun_upd_triv fun_upd_upd)
    show ?case
    proof (cases "x ∈ set a")
      case True
      then have a'a: "a' = a" "v' = v" by (simp_all add: a'_def v'_def)
      have keyx: "[a [↦] v] = [SU [↦] u] |` set a ⟹ [SU [↦] u] x = [a [↦] v] x"
        using True by simp
      show ?thesis
        unfolding peel IH su a'a using keyx True using IH a'a(1,2) mapbC by auto
    next
      case False
      then have a'a: "a' = a @ [x]" "v' = v @ [y]" by (simp_all add: a'_def v'_def)
      have na1: "[a [↦] v] x = None" and na2: "([SU [↦] u] |` set a) x = None"
        using False by (simp_all)
      have seta: "set (a @ [x]) = insert x (set a)" by simp
      have mapaC: "([a @ [x] [↦] v @ [y]] = [SU [↦] u] |` set (a @ [x]))
          = ([SU [↦] u] x = Some y ∧ [a [↦] v] = [SU [↦] u] |` set a)"
        unfolding seta map_upds_snoc[OF la0] restrict_map_insert
        using na1 na2 by auto (metis fun_upd_eqD fun_upd_triv fun_upd_upd)+
      note peel' = peel[unfolded a'a] and IH' = IH[unfolded a'a]
      show ?thesis
        unfolding peel' IH' su using False mapaC mapbC by linarith
    qed
  qed
qed

lemma set_join_with_buffer_rhs:
  "set (join_with_buffer_rhs a1 v1 a2 vs) = {u. ∃v2 ∈ set vs. join_tuple a1 v1 a2 v2 = Some u}"
  by (force simp: join_with_buffer_rhs_def in_these_eq image_iff)

lemma set_join_with_buffer_lhs:
  "set (join_with_buffer_lhs a1 vs a2 v2) = {u. ∃v1 ∈ set vs. join_tuple a1 v1 a2 v2 = Some u}"
  by (force simp: join_with_buffer_lhs_def in_these_eq image_iff)

lemma add_to_buf_contents:
  "{(w, tp). w ∈ case_option {} set (add_to_buf k i v bufs k tp)} =
   insert (v, i) {(w, tp). w ∈ case_option {} set (bufs k tp)}"
  by (auto simp: add_to_buf_alt split: option.splits)

section ‹The join operator on per-valuation progress›

text ‹The positive conjunction ‹α ∧ β› at pair granularity, reusing the pure tuple combinatorics
  (‹join_tuple›, ‹join_with_buffer_lhs/rhs›, ‹JOIN›) of the frozen ‹Join› theory.  A combined
  tuple ‹u› is a verdict when its ‹α›-projection is an ‹α›-verdict and its ‹β›-projection a
  ‹β›-verdict; it is SETTLED when both projections are settled — i.e. the settled combined set is
  ‹JOIN attrs dnα dnβ›.  A claim on an incoming ‹Adv A› is the fresh slice of that join.›

definition "SSJ dnα dnβ attrs = JOIN attrs dnα dnβ"

lemma JOIN_Un_left: "JOIN attrs (A ∪ A') B = JOIN attrs A B ∪ JOIN attrs A' B"
  by (auto simp: JOIN_def)

lemma JOIN_Un_right: "JOIN attrs A (B ∪ B') = JOIN attrs A B ∪ JOIN attrs A B'"
  by (auto simp: JOIN_def)

lemma JOIN_mono_left: "A ⊆ A' ⟹ JOIN attrs A B ⊆ JOIN attrs A' B"
  by (auto simp: JOIN_def)

lemma JOIN_mono_right: "B ⊆ B' ⟹ JOIN attrs A B ⊆ JOIN attrs A B'"
  by (auto simp: JOIN_def)

lemma JOIN_proj_left_unique:
  assumes dA: "distinct (attrs 1)"
  assumes u1: "(u, i) ∈ JOIN attrs A dnβ" and u2: "(u, i) ∈ JOIN attrs A' dnβ'"
  assumes lA: "⋀v tp. (v, tp) ∈ A ⟹ length v = length (attrs 1)"
  assumes lA': "⋀v tp. (v, tp) ∈ A' ⟹ length v = length (attrs 1)"
  shows "∃v. (v, i) ∈ A ∧ (v, i) ∈ A'"
proof -
  from u1 obtain v w where vA: "(v, i) ∈ A"
    and mv: "Map.empty(attrs 1 [↦] v) = (Map.empty(sane_union (attrs 1) (attrs 2) [↦] u) |` set (attrs 1))"
    by (auto simp: JOIN_def)
  from u2 obtain v' w' where vA': "(v', i) ∈ A'"
    and mv': "Map.empty(attrs 1 [↦] v') = (Map.empty(sane_union (attrs 1) (attrs 2) [↦] u) |` set (attrs 1))"
    by (auto simp: JOIN_def)
  have "v = v'"
  proof (rule map_upds_eqD[of "attrs 1" v v'])
    show "length (attrs 1) = length v" using lA[OF vA] by simp
    show "length v = length v'" using lA[OF vA] lA'[OF vA'] by simp
    show "distinct (attrs 1)" by (rule dA)
    show "[attrs 1 [↦] v] = [attrs 1 [↦] v']" using mv mv' by simp
  qed
  then show ?thesis using vA vA' by auto
qed

lemma JOIN_delta_left:
  assumes fresh: "A ∩ dnα = {}" and dA: "distinct (attrs 1)"
  assumes lA: "⋀v tp. (v, tp) ∈ A ⟹ length v = length (attrs 1)"
  assumes ldnα: "⋀v tp. (v, tp) ∈ dnα ⟹ length v = length (attrs 1)"
  shows "JOIN attrs (dnα ∪ A) dnβ - JOIN attrs dnα dnβ = JOIN attrs A dnβ"
proof -
  have disj: "JOIN attrs A dnβ ∩ JOIN attrs dnα dnβ = {}"
  proof (rule ccontr)
    assume "JOIN attrs A dnβ ∩ JOIN attrs dnα dnβ ≠ {}"
    then obtain u i where c1: "(u, i) ∈ JOIN attrs A dnβ" and c2: "(u, i) ∈ JOIN attrs dnα dnβ" by auto
    obtain v where vA: "(v, i) ∈ A"
      and mv: "Map.empty(attrs 1 [↦] v) = (Map.empty(sane_union (attrs 1) (attrs 2) [↦] u) |` set (attrs 1))"
      using c1 by (auto simp: JOIN_def)
    obtain v' where vd: "(v', i) ∈ dnα"
      and mv': "Map.empty(attrs 1 [↦] v') = (Map.empty(sane_union (attrs 1) (attrs 2) [↦] u) |` set (attrs 1))"
      using c2 by (auto simp: JOIN_def)
    have "v = v'"
    proof (rule map_upds_eqD[of "attrs 1" v v'])
      show "length (attrs 1) = length v" using lA[OF vA] by simp
      show "length v = length v'" using lA[OF vA] ldnα[OF vd] by simp
      show "distinct (attrs 1)" by (rule dA)
      show "[attrs 1 [↦] v] = [attrs 1 [↦] v']" using mv mv' by simp
    qed
    then show False using vA vd fresh by auto
  qed
  show ?thesis using JOIN_Un_left[of attrs dnα A dnβ] disj by auto
qed

lemma JOIN_delta_right:
  assumes fresh: "A ∩ dnβ = {}" and dB: "distinct (attrs 2)"
  assumes lA: "⋀v tp. (v, tp) ∈ A ⟹ length v = length (attrs 2)"
  assumes ldnβ: "⋀v tp. (v, tp) ∈ dnβ ⟹ length v = length (attrs 2)"
  shows "JOIN attrs dnα (dnβ ∪ A) - JOIN attrs dnα dnβ = JOIN attrs dnα A"
proof -
  have disj: "JOIN attrs dnα A ∩ JOIN attrs dnα dnβ = {}"
  proof (rule ccontr)
    assume "JOIN attrs dnα A ∩ JOIN attrs dnα dnβ ≠ {}"
    then obtain u i where c1: "(u, i) ∈ JOIN attrs dnα A" and c2: "(u, i) ∈ JOIN attrs dnα dnβ" by auto
    obtain w where wA: "(w, i) ∈ A"
      and mw: "Map.empty(attrs 2 [↦] w) = (Map.empty(sane_union (attrs 1) (attrs 2) [↦] u) |` set (attrs 2))"
      using c1 by (auto simp: JOIN_def)
    obtain w' where wd: "(w', i) ∈ dnβ"
      and mw': "Map.empty(attrs 2 [↦] w') = (Map.empty(sane_union (attrs 1) (attrs 2) [↦] u) |` set (attrs 2))"
      using c2 by (auto simp: JOIN_def)
    have "w = w'"
    proof (rule map_upds_eqD[of "attrs 2" w w'])
      show "length (attrs 2) = length w" using lA[OF wA] by simp
      show "length w = length w'" using lA[OF wA] ldnβ[OF wd] by simp
      show "distinct (attrs 2)" by (rule dB)
      show "[attrs 2 [↦] w] = [attrs 2 [↦] w']" using mw mw' by simp
    qed
    then show False using wA wd fresh by auto
  qed
  show ?thesis using JOIN_Un_right[of attrs dnα dnβ A] disj by auto
qed

lemma JOIN_empty_left[simp]: "JOIN attrs {} B = {}"
  by (auto simp: JOIN_def)

lemma JOIN_empty_right[simp]: "JOIN attrs A {} = {}"
  by (auto simp: JOIN_def)

primcorec join_op_r ::
  "(2 ⇒ ('a list × nat) set) ⇒ (2 ⇒ nat list) ⇒ (2 ⇒ (tp ⇀ 'a list list)) ⇒ 'a rbinary_operator" where
  "join_op_r dn attrs bufs = Op (λx. case x of
    rinput.Val k i v ⇒
      (let k' = (if k = 1 then 2 else 1);
           join_res = (if k = 1
             then join_with_buffer_rhs (attrs k) v (attrs k') (get_buf_epoch k' i bufs)
             else join_with_buffer_lhs (attrs k') (get_buf_epoch k' i bufs) (attrs k) v)
       in (if v ∈ case_option {} set (bufs k i) then [] else map (λval. routput.Val i val) join_res,
           join_op_r dn attrs (add_to_buf k i v bufs)))
   | rinput.Adv k A ⇒
       ([routput.Adv (JOIN attrs ((dn(k := dn k ∪ A)) 1) ((dn(k := dn k ∪ A)) 2) - JOIN attrs (dn 1) (dn 2))],
        join_op_r (dn(k := dn k ∪ A)) attrs bufs)
   | rinput.TS i t ⇒ ([], join_op_r dn attrs bufs))"

section ‹The invariant›

text ‹Each side's buffer holds exactly that side's verdicts (kept in full, so a later verdict on
  the other side can still join with them).›

definition "wf_joini_r dnα dnβ ooovα ooovβ α β dn attrs bufs ⟷
  dn (1 :: 2) = dnα ∧
  dn (2 :: 2) = dnβ ∧
  attrs (1 :: 2) = fv_tra α ∧
  attrs (2 :: 2) = fv_tra β ∧
  distinct (attrs 1) ∧ distinct (attrs 2) ∧
  (∀(v,_) ∈ ooovα. length v = length (attrs 1)) ∧
  (∀(v,_) ∈ ooovβ. length v = length (attrs 2)) ∧
  {(v, tp). v ∈ case_option {} set (bufs (1 :: 2) tp)} = ooovα ∧
  {(v, tp). v ∈ case_option {} set (bufs (2 :: 2) tp)} = ooovβ"

lemma wf_joini_r_cong:
  assumes "wf_joini_r dnα dnβ ooovα ooovβ α β dn attrs bufs"
  assumes "ooovα' = ooovα" "ooovβ' = ooovβ"
  shows "wf_joini_r dnα dnβ ooovα' ooovβ' α β dn attrs bufs"
  unfolding assms(2) assms(3) by (rule assms(1))

section ‹The timestamp step›

lemma join_op_r_step_TS:
  "wf_joini_r dnα dnβ ooovα ooovβ α β dn attrs bufs ⟹
   step (join_op_r dn attrs bufs) (rinput.TS i ts) = (out, M) ⟹
   M = join_op_r dn attrs bufs ∧ wf_joini_r dnα dnβ ooovα ooovβ α β dn attrs bufs ∧ out = []"
  unfolding join_op_r.simps rinput.case by blast

section ‹The verdict step›

lemma join_op_r_step_Val:
  assumes wf: "wf_joini_r dnα dnβ ooovα ooovβ α β dn attrs bufs"
  assumes len_v: "length v = length (attrs k)"
  assumes step: "step (join_op_r dn attrs bufs) (rinput.Val k i v) = (out, M)"
  shows "∃bufs'. M = join_op_r dn attrs bufs' ∧
     wf_joini_r dnα dnβ (if k = 1 then insert (v, i) ooovα else ooovα)
       (if k = 2 then insert (v, i) ooovβ else ooovβ) α β dn attrs bufs' ∧
     set out = (λ(u, j). routput.Val j u) `
       (if k = 1 then JOIN attrs (insert (v, i) ooovα) ooovβ - JOIN attrs ooovα ooovβ
                  else JOIN attrs ooovα (insert (v, i) ooovβ) - JOIN attrs ooovα ooovβ) ∧
     claims_of out = {}"
proof -
  have dn1: "dn 1 = dnα" and dn2: "dn 2 = dnβ" and at1: "attrs 1 = fv_tra α" and at2: "attrs 2 = fv_tra β"
    and dist1: "distinct (attrs 1)" and dist2: "distinct (attrs 2)"
    and b1: "{(w, tp). w ∈ case_option {} set (bufs 1 tp)} = ooovα"
    and b2: "{(w, tp). w ∈ case_option {} set (bufs 2 tp)} = ooovβ"
    using wf unfolding wf_joini_r_def by auto
  have lα: "∀(w,_) ∈ ooovα. length w = length (attrs 1)"
    using wf unfolding wf_joini_r_def by (elim conjE) blast
  have lβ: "∀(w,_) ∈ ooovβ. length w = length (attrs 2)"
    using wf unfolding wf_joini_r_def by (elim conjE) blast
  show ?thesis
  proof (cases "k = 1")
    case k1: True
    define bufs' where "bufs' = add_to_buf 1 i v bufs"
    have res: "step (join_op_r dn attrs bufs) (rinput.Val k i v)
             = (if v ∈ case_option {} set (bufs 1 i) then []
                else map (routput.Val i) (join_with_buffer_rhs (attrs 1) v (attrs 2) (get_buf_epoch 2 i bufs)),
                join_op_r dn attrs (add_to_buf 1 i v bufs))"
      unfolding join_op_r.simps rinput.case Let_def by (simp add: k1)
    have M: "M = join_op_r dn attrs bufs'" using step res by (simp add: bufs'_def)
    have staleq: "(v ∈ case_option {} set (bufs 1 i)) = ((v, i) ∈ ooovα)"
      using b1[THEN eqset_imp_iff, of "(v, i)"] by auto
    have new_wf: "wf_joini_r dnα dnβ (insert (v, i) ooovα) ooovβ α β dn attrs bufs'"
      unfolding wf_joini_r_def
    proof (intro conjI)
      show "dn 1 = dnα" "dn 2 = dnβ" "attrs 1 = fv_tra α" "attrs 2 = fv_tra β" "distinct (attrs 1)" "distinct (attrs 2)"
        by (rule dn1, rule dn2, rule at1, rule at2, rule dist1, rule dist2)
      show "∀(w,_) ∈ insert (v, i) ooovα. length w = length (attrs 1)" using lα len_v k1 by auto
      show "∀(w,_) ∈ ooovβ. length w = length (attrs 2)" by (rule lβ)
      show "{(w, tp). w ∈ case_option {} set (bufs' 1 tp)} = insert (v, i) ooovα"
        unfolding bufs'_def using add_to_buf_contents[of 1 i v bufs] b1 by simp
      show "{(w, tp). w ∈ case_option {} set (bufs' 2 tp)} = ooovβ"
        unfolding bufs'_def using b2 by (simp add: add_to_buf_set_other_r)
    qed
    have setout: "set out = (λ(u, j). routput.Val j u) ` (JOIN attrs (insert (v, i) ooovα) ooovβ - JOIN attrs ooovα ooovβ)"
    proof (cases "(v, i) ∈ ooovα")
      case True
      have "out = []" using step res staleq True by simp
      moreover have "JOIN attrs (insert (v, i) ooovα) ooovβ - JOIN attrs ooovα ooovβ = {}"
        using True by (simp add: insert_absorb)
      ultimately show ?thesis by simp
    next
      case False
      have out_eq: "out = map (routput.Val i) (join_with_buffer_rhs (attrs 1) v (attrs 2) (get_buf_epoch 2 i bufs))"
        using step res staleq False by simp
      have gbe: "set (get_buf_epoch 2 i bufs) = {w. (w, i) ∈ ooovβ}"
      proof -
        have mem: "w ∈ case_option {} set (bufs 2 i) ⟷ (w, i) ∈ ooovβ" for w
          using b2[THEN eqset_imp_iff, of "(w, i)"] by auto
        have "set (get_buf_epoch 2 i bufs) = case_option {} set (bufs 2 i)"
          by (simp add: get_buf_epoch_def split: option.splits)
        also have "... = {w. (w, i) ∈ ooovβ}" using mem by auto
        finally show ?thesis .
      qed
      have joinres: "set (join_with_buffer_rhs (attrs 1) v (attrs 2) (get_buf_epoch 2 i bufs))
                   = {u. ∃w. (w, i) ∈ ooovβ ∧ join_tuple (attrs 1) v (attrs 2) w = Some u}"
        by (auto simp: set_join_with_buffer_rhs gbe)
      have JOINeq: "JOIN attrs {(v, i)} ooovβ = {(u, i) |u w. (w, i) ∈ ooovβ ∧ join_tuple (attrs 1) v (attrs 2) w = Some u}"
        using len_v k1 lβ dist1 dist2 by (fastforce simp: JOIN_def join_tuple_Some)
      have raw: "set out = (λ(u, j). routput.Val j u) ` JOIN attrs {(v, i)} ooovβ"
        unfolding out_eq JOINeq by (auto simp: joinres image_iff)
      have delta: "JOIN attrs (insert (v, i) ooovα) ooovβ - JOIN attrs ooovα ooovβ = JOIN attrs {(v, i)} ooovβ"
      proof -
        have "JOIN attrs (ooovα ∪ {(v, i)}) ooovβ - JOIN attrs ooovα ooovβ = JOIN attrs {(v, i)} ooovβ"
        proof (rule JOIN_delta_left)
          show "{(v, i)} ∩ ooovα = {}" using False by auto
          show "distinct (attrs 1)" by (rule dist1)
          show "⋀v' tp. (v', tp) ∈ {(v, i)} ⟹ length v' = length (attrs 1)" using len_v k1 by auto
          show "⋀v' tp. (v', tp) ∈ ooovα ⟹ length v' = length (attrs 1)" using lα by auto
        qed
        then show ?thesis by auto
      qed
      show ?thesis unfolding delta using raw by simp
    qed
    have cl: "claims_of out = {}"
    proof (cases "(v, i) ∈ ooovα")
      case True
      then have "out = []" using step res staleq by simp
      then show ?thesis by simp
    next
      case False
      then have oo: "out = map (routput.Val i) (join_with_buffer_rhs (attrs 1) v (attrs 2) (get_buf_epoch 2 i bufs))"
        using step res staleq by simp
      show ?thesis unfolding oo by (rule claims_of_all_Val_list) auto
    qed
    show ?thesis using M new_wf setout cl k1 by (intro exI[of _ bufs']) simp
  next
    case False
    then have k2: "k = 2" using not1_2_eq_2 by blast
    define bufs' where "bufs' = add_to_buf 2 i v bufs"
    have res: "step (join_op_r dn attrs bufs) (rinput.Val k i v)
             = (if v ∈ case_option {} set (bufs 2 i) then []
                else map (routput.Val i) (join_with_buffer_lhs (attrs 1) (get_buf_epoch 1 i bufs) (attrs 2) v),
                join_op_r dn attrs (add_to_buf 2 i v bufs))"
      unfolding join_op_r.simps rinput.case Let_def by (simp add: k2)
    have M: "M = join_op_r dn attrs bufs'" using step res by (simp add: bufs'_def)
    have staleq: "(v ∈ case_option {} set (bufs 2 i)) = ((v, i) ∈ ooovβ)"
      using b2[THEN eqset_imp_iff, of "(v, i)"] by auto
    have new_wf: "wf_joini_r dnα dnβ ooovα (insert (v, i) ooovβ) α β dn attrs bufs'"
      unfolding wf_joini_r_def
    proof (intro conjI)
      show "dn 1 = dnα" "dn 2 = dnβ" "attrs 1 = fv_tra α" "attrs 2 = fv_tra β" "distinct (attrs 1)" "distinct (attrs 2)"
        by (rule dn1, rule dn2, rule at1, rule at2, rule dist1, rule dist2)
      show "∀(w,_) ∈ ooovα. length w = length (attrs 1)" by (rule lα)
      show "∀(w,_) ∈ insert (v, i) ooovβ. length w = length (attrs 2)" using lβ len_v k2 by auto
      show "{(w, tp). w ∈ case_option {} set (bufs' 1 tp)} = ooovα"
        unfolding bufs'_def using b1 by (simp add: add_to_buf_set_other_r)
      show "{(w, tp). w ∈ case_option {} set (bufs' 2 tp)} = insert (v, i) ooovβ"
        unfolding bufs'_def using add_to_buf_contents[of 2 i v bufs] b2 by simp
    qed
    have setout: "set out = (λ(u, j). routput.Val j u) ` (JOIN attrs ooovα (insert (v, i) ooovβ) - JOIN attrs ooovα ooovβ)"
    proof (cases "(v, i) ∈ ooovβ")
      case True
      have "out = []" using step res staleq True by simp
      moreover have "JOIN attrs ooovα (insert (v, i) ooovβ) - JOIN attrs ooovα ooovβ = {}"
        using True by (simp add: insert_absorb)
      ultimately show ?thesis by simp
    next
      case False
      have out_eq: "out = map (routput.Val i) (join_with_buffer_lhs (attrs 1) (get_buf_epoch 1 i bufs) (attrs 2) v)"
        using step res staleq False by simp
      have gbe: "set (get_buf_epoch 1 i bufs) = {w. (w, i) ∈ ooovα}"
      proof -
        have mem: "w ∈ case_option {} set (bufs 1 i) ⟷ (w, i) ∈ ooovα" for w
          using b1[THEN eqset_imp_iff, of "(w, i)"] by auto
        have "set (get_buf_epoch 1 i bufs) = case_option {} set (bufs 1 i)"
          by (simp add: get_buf_epoch_def split: option.splits)
        also have "... = {w. (w, i) ∈ ooovα}" using mem by auto
        finally show ?thesis .
      qed
      have joinres: "set (join_with_buffer_lhs (attrs 1) (get_buf_epoch 1 i bufs) (attrs 2) v)
                   = {u. ∃w. (w, i) ∈ ooovα ∧ join_tuple (attrs 1) w (attrs 2) v = Some u}"
        by (auto simp: set_join_with_buffer_lhs gbe)
      have JOINeq: "JOIN attrs ooovα {(v, i)} = {(u, i) |u w. (w, i) ∈ ooovα ∧ join_tuple (attrs 1) w (attrs 2) v = Some u}"
        using len_v k2 lα dist1 dist2 by (fastforce simp: JOIN_def join_tuple_Some)
      have raw: "set out = (λ(u, j). routput.Val j u) ` JOIN attrs ooovα {(v, i)}"
        unfolding out_eq JOINeq by (auto simp: joinres image_iff)
      have delta: "JOIN attrs ooovα (insert (v, i) ooovβ) - JOIN attrs ooovα ooovβ = JOIN attrs ooovα {(v, i)}"
      proof -
        have "JOIN attrs ooovα (ooovβ ∪ {(v, i)}) - JOIN attrs ooovα ooovβ = JOIN attrs ooovα {(v, i)}"
        proof (rule JOIN_delta_right)
          show "{(v, i)} ∩ ooovβ = {}" using False by auto
          show "distinct (attrs 2)" by (rule dist2)
          show "⋀v' tp. (v', tp) ∈ {(v, i)} ⟹ length v' = length (attrs 2)" using len_v k2 by auto
          show "⋀v' tp. (v', tp) ∈ ooovβ ⟹ length v' = length (attrs 2)" using lβ by auto
        qed
        then show ?thesis by auto
      qed
      show ?thesis unfolding delta using raw by simp
    qed
    have cl: "claims_of out = {}"
    proof (cases "(v, i) ∈ ooovβ")
      case True
      then have "out = []" using step res staleq by simp
      then show ?thesis by simp
    next
      case False
      then have oo: "out = map (routput.Val i) (join_with_buffer_lhs (attrs 1) (get_buf_epoch 1 i bufs) (attrs 2) v)"
        using step res staleq by simp
      show ?thesis unfolding oo by (rule claims_of_all_Val_list) auto
    qed
    show ?thesis using M new_wf setout cl False k2 by (intro exI[of _ bufs']) simp
  qed
qed

section ‹The completion step›

lemma join_op_r_step_Adv:
  assumes wf: "wf_joini_r dnα dnβ ooovα ooovβ α β dn attrs bufs"
  assumes fresh: "A ∩ dn k = {}"
  assumes step: "step (join_op_r dn attrs bufs) (rinput.Adv k A) = (out, M)"
  shows "M = join_op_r (dn(k := dn k ∪ A)) attrs bufs ∧
     wf_joini_r (if k = 1 then dnα ∪ A else dnα) (if k = 2 then dnβ ∪ A else dnβ) ooovα ooovβ α β
       (dn(k := dn k ∪ A)) attrs bufs ∧
     out = [routput.Adv (SSJ (if k = 1 then dnα ∪ A else dnα) (if k = 2 then dnβ ∪ A else dnβ) attrs
                          - SSJ dnα dnβ attrs)] ∧
     claims_of out = SSJ (if k = 1 then dnα ∪ A else dnα) (if k = 2 then dnβ ∪ A else dnβ) attrs - SSJ dnα dnβ attrs"
proof -
  have dn1: "dn 1 = dnα" and dn2: "dn 2 = dnβ" using wf unfolding wf_joini_r_def by simp_all
  have dnup1: "(dn(k := dn k ∪ A)) 1 = (if k = 1 then dnα ∪ A else dnα)"
    using dn1 by (cases "k = 1") (auto dest: not1_2_eq_2)
  have dnup2: "(dn(k := dn k ∪ A)) 2 = (if k = 2 then dnβ ∪ A else dnβ)"
    using dn2 by (cases "k = 2") (auto dest: not1_2_eq_2)
  have step': "([routput.Adv (JOIN attrs ((dn(k := dn k ∪ A)) 1) ((dn(k := dn k ∪ A)) 2) - JOIN attrs (dn 1) (dn 2))],
                join_op_r (dn(k := dn k ∪ A)) attrs bufs) = (out, M)"
    using step unfolding join_op_r.simps rinput.case by simp
  have claimeq: "JOIN attrs ((dn(k := dn k ∪ A)) 1) ((dn(k := dn k ∪ A)) 2) - JOIN attrs (dn 1) (dn 2)
               = SSJ (if k = 1 then dnα ∪ A else dnα) (if k = 2 then dnβ ∪ A else dnβ) attrs - SSJ dnα dnβ attrs"
    unfolding SSJ_def dnup1 dnup2 dn1 dn2 by (rule refl)
  have out_eq: "out = [routput.Adv (SSJ (if k = 1 then dnα ∪ A else dnα) (if k = 2 then dnβ ∪ A else dnβ) attrs
                          - SSJ dnα dnβ attrs)]"
    using step'[unfolded claimeq] by simp
  have M_eq: "M = join_op_r (dn(k := dn k ∪ A)) attrs bufs" using step' by simp
  have wf': "wf_joini_r (if k = 1 then dnα ∪ A else dnα) (if k = 2 then dnβ ∪ A else dnβ) ooovα ooovβ α β
       (dn(k := dn k ∪ A)) attrs bufs"
    unfolding wf_joini_r_def
  proof (intro conjI)
    show "(dn(k := dn k ∪ A)) (1::2) = (if k = 1 then dnα ∪ A else dnα)"
      using dn1 by (cases "k = 1") (auto dest: not1_2_eq_2)
    show "(dn(k := dn k ∪ A)) (2::2) = (if k = 2 then dnβ ∪ A else dnβ)"
      using dn2 by (cases "k = 2") (auto dest: not1_2_eq_2)
    show "attrs (1::2) = fv_tra α" "attrs (2::2) = fv_tra β" "distinct (attrs 1)" "distinct (attrs 2)"
      "{(v, tp). v ∈ case_option {} set (bufs (1::2) tp)} = ooovα"
      "{(v, tp). v ∈ case_option {} set (bufs (2::2) tp)} = ooovβ"
      using wf unfolding wf_joini_r_def by auto
    show "∀(v,_) ∈ ooovα. length v = length (attrs 1)"
      using wf unfolding wf_joini_r_def by (elim conjE) blast
    show "∀(v,_) ∈ ooovβ. length v = length (attrs 2)"
      using wf unfolding wf_joini_r_def by (elim conjE) blast
  qed
  show ?thesis using M_eq wf' out_eq by (simp add: claims_of_append)
qed

section ‹The completion capstone: state evolution›

lemma join_op_r_steps_state:
  "wf_joini_r dnα dnβ ooovα ooovβ α β dn attrs bufs ⟹ rvalid_inputs dn attrs is ⟹
   steps (join_op_r dn attrs bufs) is = (out, M) ⟹
   ∃dn' bufs'. M = join_op_r dn' attrs bufs' ∧
     wf_joini_r (dnα ∪ InA 1 is) (dnβ ∪ InA 2 is) (ooovα ∪ InV 1 is) (ooovβ ∪ InV 2 is) α β dn' attrs bufs'"
proof (induct "is" arbitrary: dnα dnβ ooovα ooovβ dn bufs out M)
  case Nil
  then have "M = join_op_r dn attrs bufs" by simp
  then show ?case using Nil.prems(1) by (intro exI[of _ dn] exI[of _ bufs]) simp
next
  case (Cons x xs)
  obtain o1 M1 where s1: "step (join_op_r dn attrs bufs) x = (o1, M1)" by (metis surj_pair)
  obtain o2 M2 where s2: "steps M1 xs = (o2, M2)" by (metis surj_pair)
  have decomp: "steps (join_op_r dn attrs bufs) (x # xs) = (o1 @ o2, M2)"
    by (simp only: steps_Cons Let_def prod.case s1 s2)
  have MM: "M = M2" using Cons.prems(3) decomp by simp
  show ?case
  proof (cases x)
    case (Val k i v)
    have len_v: "length v = length (attrs k)" and vit: "rvalid_inputs dn attrs xs"
      using Cons.prems(2) unfolding Val by auto
    from join_op_r_step_Val[OF Cons.prems(1) len_v s1[unfolded Val]] obtain bufs1 where
      M1: "M1 = join_op_r dn attrs bufs1" and
      wf1: "wf_joini_r dnα dnβ (if k = 1 then insert (v, i) ooovα else ooovα)
              (if k = 2 then insert (v, i) ooovβ else ooovβ) α β dn attrs bufs1" by auto
    from Cons.hyps[OF wf1 vit s2[unfolded M1]] obtain dn' bufs' where
      IH: "M2 = join_op_r dn' attrs bufs'"
      "wf_joini_r (dnα ∪ InA 1 xs) (dnβ ∪ InA 2 xs)
         ((if k = 1 then insert (v, i) ooovα else ooovα) ∪ InV 1 xs)
         ((if k = 2 then insert (v, i) ooovβ else ooovβ) ∪ InV 2 xs) α β dn' attrs bufs'" by auto
    have sets: "(if k = 1 then insert (v, i) ooovα else ooovα) ∪ InV 1 xs = ooovα ∪ InV 1 (x # xs)"
      "(if k = 2 then insert (v, i) ooovβ else ooovβ) ∪ InV 2 xs = ooovβ ∪ InV 2 (x # xs)"
      "dnα ∪ InA 1 xs = dnα ∪ InA 1 (x # xs)" "dnβ ∪ InA 2 xs = dnβ ∪ InA 2 (x # xs)"
      unfolding Val by (auto simp: InV_Cons_Val)
    show ?thesis using IH unfolding MM sets by (intro exI[of _ dn'] exI[of _ bufs']) simp
  next
    case (Adv k A)
    have fresh: "A ∩ dn k = {}" and vit: "rvalid_inputs (dn(k := dn k ∪ A)) attrs xs"
      using Cons.prems(2) unfolding Adv by auto
    from join_op_r_step_Adv[OF Cons.prems(1) fresh s1[unfolded Adv]] have
      M1: "M1 = join_op_r (dn(k := dn k ∪ A)) attrs bufs" and
      wf1: "wf_joini_r (if k = 1 then dnα ∪ A else dnα) (if k = 2 then dnβ ∪ A else dnβ)
              ooovα ooovβ α β (dn(k := dn k ∪ A)) attrs bufs" by blast+
    from Cons.hyps[OF wf1 vit s2[unfolded M1]] obtain dn' bufs' where
      IH: "M2 = join_op_r dn' attrs bufs'"
      "wf_joini_r ((if k = 1 then dnα ∪ A else dnα) ∪ InA 1 xs) ((if k = 2 then dnβ ∪ A else dnβ) ∪ InA 2 xs)
         (ooovα ∪ InV 1 xs) (ooovβ ∪ InV 2 xs) α β dn' attrs bufs'" by auto
    have sets: "(if k = 1 then dnα ∪ A else dnα) ∪ InA 1 xs = dnα ∪ InA 1 (x # xs)"
      "(if k = 2 then dnβ ∪ A else dnβ) ∪ InA 2 xs = dnβ ∪ InA 2 (x # xs)"
      "ooovα ∪ InV 1 xs = ooovα ∪ InV 1 (x # xs)" "ooovβ ∪ InV 2 xs = ooovβ ∪ InV 2 (x # xs)"
      unfolding Adv by (auto simp: InA_Cons_Adv)
    show ?thesis using IH unfolding MM sets by (intro exI[of _ dn'] exI[of _ bufs']) simp
  next
    case (TS i t)
    have vit: "rvalid_inputs dn attrs xs" using Cons.prems(2) unfolding TS by auto
    from join_op_r_step_TS[OF Cons.prems(1) s1[unfolded TS]] have
      M1: "M1 = join_op_r dn attrs bufs" and
      wf1: "wf_joini_r dnα dnβ ooovα ooovβ α β dn attrs bufs" by blast+
    from Cons.hyps[OF wf1 vit s2[unfolded M1]] obtain dn' bufs' where
      IH: "M2 = join_op_r dn' attrs bufs'"
      "wf_joini_r (dnα ∪ InA 1 xs) (dnβ ∪ InA 2 xs) (ooovα ∪ InV 1 xs) (ooovβ ∪ InV 2 xs) α β dn' attrs bufs'" by auto
    show ?thesis using IH unfolding MM TS by (intro exI[of _ dn'] exI[of _ bufs']) simp
  qed
qed

section ‹The completion capstone: claim delta›

lemma join_op_r_steps_claims:
  "wf_joini_r dnα dnβ ooovα ooovβ α β dn attrs bufs ⟹ rvalid_inputs dn attrs is ⟹
   steps (join_op_r dn attrs bufs) is = (out, M) ⟹
   rvalid_claims (claims_of out) (SSJ dnα dnβ attrs) (SSJ (dnα ∪ InA 1 is) (dnβ ∪ InA 2 is) attrs)"
proof (induct "is" arbitrary: dnα dnβ ooovα ooovβ dn bufs out M)
  case Nil then have "out = []" by simp
  then show ?case by (simp add: rvalid_claims_empty)
next
  case (Cons x xs)
  obtain o1 M1 where s1: "step (join_op_r dn attrs bufs) x = (o1, M1)" by (metis surj_pair)
  obtain o2 M2 where s2: "steps M1 xs = (o2, M2)" by (metis surj_pair)
  have decomp: "steps (join_op_r dn attrs bufs) (x # xs) = (o1 @ o2, M2)"
    by (simp only: steps_Cons Let_def prod.case s1 s2)
  have OUT: "out = o1 @ o2" using Cons.prems(3) decomp by simp
  show ?case
  proof (cases x)
    case (Val k i v)
    have len_v: "length v = length (attrs k)" and vit: "rvalid_inputs dn attrs xs"
      using Cons.prems(2) unfolding Val by auto
    from join_op_r_step_Val[OF Cons.prems(1) len_v s1[unfolded Val]] obtain bufs1 where
      M1: "M1 = join_op_r dn attrs bufs1" and
      wf1: "wf_joini_r dnα dnβ (if k = 1 then insert (v, i) ooovα else ooovα)
              (if k = 2 then insert (v, i) ooovβ else ooovβ) α β dn attrs bufs1" and
      cl1: "claims_of o1 = {}" by auto
    from Cons.hyps[OF wf1 vit s2[unfolded M1]]
    have IH: "rvalid_claims (claims_of o2) (SSJ dnα dnβ attrs) (SSJ (dnα ∪ InA 1 xs) (dnβ ∪ InA 2 xs) attrs)" .
    have step_claim: "rvalid_claims (claims_of (o1 @ o2)) (SSJ dnα dnβ attrs) (SSJ (dnα ∪ InA 1 xs) (dnβ ∪ InA 2 xs) attrs)"
      unfolding claims_of_append cl1 using IH by simp
    show ?thesis unfolding OUT Val using step_claim by simp
  next
    case (Adv k A)
    have fresh: "A ∩ dn k = {}" and vit: "rvalid_inputs (dn(k := dn k ∪ A)) attrs xs"
      using Cons.prems(2) unfolding Adv by auto
    from join_op_r_step_Adv[OF Cons.prems(1) fresh s1[unfolded Adv]] have
      M1: "M1 = join_op_r (dn(k := dn k ∪ A)) attrs bufs" and
      wf1: "wf_joini_r (if k = 1 then dnα ∪ A else dnα) (if k = 2 then dnβ ∪ A else dnβ) ooovα ooovβ α β (dn(k := dn k ∪ A)) attrs bufs" and
      cl1: "claims_of o1 = SSJ (if k = 1 then dnα ∪ A else dnα) (if k = 2 then dnβ ∪ A else dnβ) attrs - SSJ dnα dnβ attrs" by blast+
    have psc: "rvalid_claims (claims_of o1) (SSJ dnα dnβ attrs)
                 (SSJ (if k = 1 then dnα ∪ A else dnα) (if k = 2 then dnβ ∪ A else dnβ) attrs)"
      unfolding cl1 rvalid_claims_def SSJ_def by (cases "k = 1") (auto simp: JOIN_def)
    from Cons.hyps[OF wf1 vit s2[unfolded M1]]
    have IH: "rvalid_claims (claims_of o2)
                (SSJ (if k = 1 then dnα ∪ A else dnα) (if k = 2 then dnβ ∪ A else dnβ) attrs)
                (SSJ ((if k = 1 then dnα ∪ A else dnα) ∪ InA 1 xs) ((if k = 2 then dnβ ∪ A else dnβ) ∪ InA 2 xs) attrs)" .
    have trans: "rvalid_claims (claims_of o1 ∪ claims_of o2) (SSJ dnα dnβ attrs)
                (SSJ ((if k = 1 then dnα ∪ A else dnα) ∪ InA 1 xs) ((if k = 2 then dnβ ∪ A else dnβ) ∪ InA 2 xs) attrs)"
      by (rule rvalid_claims_trans[OF psc IH])
    have sets: "(if k = 1 then dnα ∪ A else dnα) ∪ InA 1 xs = dnα ∪ InA 1 (x # xs)"
      "(if k = 2 then dnβ ∪ A else dnβ) ∪ InA 2 xs = dnβ ∪ InA 2 (x # xs)"
      unfolding Adv by (auto simp: InA_Cons_Adv)
    show ?thesis unfolding OUT claims_of_append sets[symmetric] by (rule trans)
  next
    case (TS i t)
    have vit: "rvalid_inputs dn attrs xs" using Cons.prems(2) unfolding TS by auto
    from join_op_r_step_TS[OF Cons.prems(1) s1[unfolded TS]] have
      M1: "M1 = join_op_r dn attrs bufs" and o1e: "o1 = []" by blast+
    from Cons.hyps[OF Cons.prems(1) vit s2[unfolded M1]]
    have IH: "rvalid_claims (claims_of o2) (SSJ dnα dnβ attrs) (SSJ (dnα ∪ InA 1 xs) (dnβ ∪ InA 2 xs) attrs)" .
    show ?thesis unfolding OUT TS o1e using IH by (simp add: claims_of_append)
  qed
qed

section ‹Join-specific input validity: Adv claims are verdict-shaped›

fun jvalid_inputs :: "(2 ⇒ ('a list × nat) set) ⇒ (2 ⇒ nat list) ⇒ (2, 'a) rinput list ⇒ bool" where
  "jvalid_inputs D attrs [] = True"
| "jvalid_inputs D attrs (rinput.Val k i v # is) = ((v, i) ∉ D k ∧ length v = length (attrs k) ∧ jvalid_inputs D attrs is)"
| "jvalid_inputs D attrs (rinput.Adv k A # is) =
     (A ∩ D k = {} ∧ (∀(v,_) ∈ A. length v = length (attrs k)) ∧ jvalid_inputs (D(k := D k ∪ A)) attrs is)"
| "jvalid_inputs D attrs (rinput.TS tp ts # is) = jvalid_inputs D attrs is"

lemma jvalid_inputs_rvalid: "jvalid_inputs D attrs is ⟹ rvalid_inputs D attrs is"
  by (induct D attrs "is" rule: jvalid_inputs.induct) auto

lemma JOIN_proj_right_unique:
  assumes dB: "distinct (attrs 2)"
  assumes u1: "(u, i) ∈ JOIN attrs C B" and u2: "(u, i) ∈ JOIN attrs C' B'"
  assumes lB: "⋀w tp. (w, tp) ∈ B ⟹ length w = length (attrs 2)"
  assumes lB': "⋀w tp. (w, tp) ∈ B' ⟹ length w = length (attrs 2)"
  shows "∃w. (w, i) ∈ B ∧ (w, i) ∈ B'"
proof -
  from u1 obtain w where wB: "(w, i) ∈ B"
    and mw: "Map.empty(attrs 2 [↦] w) = (Map.empty(sane_union (attrs 1) (attrs 2) [↦] u) |` set (attrs 2))"
    by (auto simp: JOIN_def)
  from u2 obtain w' where wB': "(w', i) ∈ B'"
    and mw': "Map.empty(attrs 2 [↦] w') = (Map.empty(sane_union (attrs 1) (attrs 2) [↦] u) |` set (attrs 2))"
    by (auto simp: JOIN_def)
  have "w = w'"
  proof (rule map_upds_eqD[of "attrs 2" w w'])
    show "length (attrs 2) = length w" using lB[OF wB] by simp
    show "length w = length w'" using lB[OF wB] lB'[OF wB'] by simp
    show "distinct (attrs 2)" by (rule dB)
    show "[attrs 2 [↦] w] = [attrs 2 [↦] w']" using mw mw' by simp
  qed
  then show ?thesis using wB wB' by auto
qed

section ‹The completion capstone: output validity›

lemma join_op_r_steps_vo:
  "wf_joini_r dnα dnβ ooovα ooovβ α β dn attrs bufs ⟹ jvalid_inputs dn attrs is ⟹
   (∀(v,_) ∈ dnα. length v = length (attrs 1)) ⟹ (∀(v,_) ∈ dnβ. length v = length (attrs 2)) ⟹
   steps (join_op_r dn attrs bufs) is = (out, M) ⟹
   rvalid_outputs (SSJ dnα dnβ attrs) (length (sane_union (attrs 1) (attrs 2))) out"
proof (induct "is" arbitrary: dnα dnβ ooovα ooovβ dn bufs out M)
  case Nil then have "out = []" by simp
  then show ?case by simp
next
  case (Cons x xs)
  obtain o1 M1 where s1: "step (join_op_r dn attrs bufs) x = (o1, M1)" by (metis surj_pair)
  obtain o2 M2 where s2: "steps M1 xs = (o2, M2)" by (metis surj_pair)
  have decomp: "steps (join_op_r dn attrs bufs) (x # xs) = (o1 @ o2, M2)"
    by (simp only: steps_Cons Let_def prod.case s1 s2)
  have OUT: "out = o1 @ o2" using Cons.prems(5) decomp by simp
  have dn1: "dn 1 = dnα" and dn2: "dn 2 = dnβ" and dist1: "distinct (attrs 1)" and dist2: "distinct (attrs 2)"
    using Cons.prems(1) unfolding wf_joini_r_def by simp_all
  note ldnα = Cons.prems(3) and ldnβ = Cons.prems(4)
  show ?case
  proof (cases x)
    case (Val k i v)
    have len_v: "length v = length (attrs k)" and notin: "(v, i) ∉ dn k" and vit: "jvalid_inputs dn attrs xs"
      using Cons.prems(2) unfolding Val by auto
    from join_op_r_step_Val[OF Cons.prems(1) len_v s1[unfolded Val]] obtain bufs1 where
      M1: "M1 = join_op_r dn attrs bufs1" and
      wf1: "wf_joini_r dnα dnβ (if k = 1 then insert (v, i) ooovα else ooovα)
              (if k = 2 then insert (v, i) ooovβ else ooovβ) α β dn attrs bufs1" and      setout1: "set o1 = (λ(u, j). routput.Val j u) `
                 (if k = 1 then JOIN attrs (insert (v, i) ooovα) ooovβ - JOIN attrs ooovα ooovβ
                            else JOIN attrs ooovα (insert (v, i) ooovβ) - JOIN attrs ooovα ooovβ)" by auto
    have sub1: "set o1 ⊆ (λ(u, j). routput.Val j u) `
                 (if k = 1 then JOIN attrs {(v, i)} ooovβ else JOIN attrs ooovα {(v, i)})"
    proof -
      have "(if k = 1 then JOIN attrs (insert (v, i) ooovα) ooovβ - JOIN attrs ooovα ooovβ
                       else JOIN attrs ooovα (insert (v, i) ooovβ) - JOIN attrs ooovα ooovβ)
          ⊆ (if k = 1 then JOIN attrs {(v, i)} ooovβ else JOIN attrs ooovα {(v, i)})"
      proof (cases "k = 1")
        case True
        have "JOIN attrs (insert (v, i) ooovα) ooovβ = JOIN attrs ooovα ooovβ ∪ JOIN attrs {(v, i)} ooovβ"
          using JOIN_Un_left[of attrs ooovα "{(v, i)}" ooovβ] by auto
        then show ?thesis using True by auto
      next
        case False
        have "JOIN attrs ooovα (insert (v, i) ooovβ) = JOIN attrs ooovα ooovβ ∪ JOIN attrs ooovα {(v, i)}"
          using JOIN_Un_right[of attrs ooovα ooovβ "{(v, i)}"] by auto
        then show ?thesis using False by auto
      qed
      then show ?thesis unfolding setout1 by (rule image_mono)
    qed
    have vo1:
"rvalid_outputs (SSJ dnα dnβ attrs) (length (sane_union (attrs 1) (attrs 2))) o1"
    proof (rule rvalid_outputs_all_Val_gen, clarify)
      fix xo assume "xo ∈ set o1"
      then obtain u j where uj: "(u, j) ∈ (if k = 1 then JOIN attrs {(v, i)} ooovβ else JOIN attrs ooovα {(v, i)})"
        and xoeq: "xo = routput.Val j u" using sub1 by auto
      have lenu: "length u = length (sane_union (attrs 1) (attrs 2))" using uj by (auto simp: JOIN_def split: if_splits)
      have ji: "j = i" using uj by (auto simp: JOIN_def split: if_splits)
      have notSS: "(u, j) ∉ SSJ dnα dnβ attrs"
      proof (cases "k = 1")
        case True
        then have uJ: "(u, i) ∈ JOIN attrs {(v, i)} ooovβ" using uj ji by simp
        have "(v, i) ∉ dnα" using notin dn1 True by simp
        moreover have "(u, i) ∈ JOIN attrs dnα dnβ ⟹ (v, i) ∈ dnα"
        proof -
          assume uD: "(u, i) ∈ JOIN attrs dnα dnβ"
          have "∃v''. (v'', i) ∈ {(v, i)} ∧ (v'', i) ∈ dnα"
          proof (rule JOIN_proj_left_unique[OF dist1 uJ uD])
            fix v' tp assume "(v', tp) ∈ {(v, i)}" then show "length v' = length (attrs 1)" using len_v True by auto
          next
            fix v' tp assume "(v', tp) ∈ dnα" then show "length v' = length (attrs 1)" using ldnα by auto
          qed
          then show "(v, i) ∈ dnα" by auto
        qed
        ultimately show ?thesis unfolding SSJ_def using ji by auto
      next
        case False
        then have k2: "k = 2" using not1_2_eq_2 by blast
        then have uJ: "(u, i) ∈ JOIN attrs ooovα {(v, i)}" using uj ji by simp
        have "(v, i) ∉ dnβ" using notin dn2 k2 by simp
        moreover have "(u, i) ∈ JOIN attrs dnα dnβ ⟹ (v, i) ∈ dnβ"
        proof -
          assume uD: "(u, i) ∈ JOIN attrs dnα dnβ"
          have "∃w''. (w'', i) ∈ {(v, i)} ∧ (w'', i) ∈ dnβ"
          proof (rule JOIN_proj_right_unique[OF dist2 uJ uD])
            fix w' tp assume "(w', tp) ∈ {(v, i)}" then show "length w' = length (attrs 2)" using len_v k2 by auto
          next
            fix w' tp assume "(w', tp) ∈ dnβ" then show "length w' = length (attrs 2)" using ldnβ by auto
          qed
          then show "(v, i) ∈ dnβ" by auto
        qed
        ultimately show ?thesis unfolding SSJ_def using ji by auto
      qed
      show "∃j w. xo = routput.Val j w ∧ (w, j) ∉ SSJ dnα dnβ attrs ∧ length w = length (sane_union (attrs 1) (attrs 2))"
        using xoeq lenu notSS by blast
    qed
    from Cons.hyps[OF wf1 vit Cons.prems(3) Cons.prems(4) s2[unfolded M1]]
    have vo2: "rvalid_outputs (SSJ dnα dnβ attrs) (length (sane_union (attrs 1) (attrs 2))) o2" .
    have cl1: "claims_of o1 = {}"
      using join_op_r_step_Val[OF Cons.prems(1) len_v s1[unfolded Val]] by auto
    show ?thesis unfolding OUT rvalid_outputs_append_iff using vo1 vo2 cl1 by (simp add: rout_D_conv)
  next
    case (Adv k A)
    have fresh: "A ∩ dn k = {}" and lenA: "∀(v,_) ∈ A. length v = length (attrs k)"
      and vit: "jvalid_inputs (dn(k := dn k ∪ A)) attrs xs" using Cons.prems(2) unfolding Adv by auto
    from join_op_r_step_Adv[OF Cons.prems(1) fresh s1[unfolded Adv]] have
      M1: "M1 = join_op_r (dn(k := dn k ∪ A)) attrs bufs" and
      wf1: "wf_joini_r (if k = 1 then dnα ∪ A else dnα) (if k = 2 then dnβ ∪ A else dnβ) ooovα ooovβ α β (dn(k := dn k ∪ A)) attrs bufs" and
      out1: "o1 = [routput.Adv (SSJ (if k = 1 then dnα ∪ A else dnα) (if k = 2 then dnβ ∪ A else dnβ) attrs - SSJ dnα dnβ attrs)]" and
      cl1: "claims_of o1 = SSJ (if k = 1 then dnα ∪ A else dnα) (if k = 2 then dnβ ∪ A else dnβ) attrs - SSJ dnα dnβ attrs" by blast+
    have vo1: "rvalid_outputs (SSJ dnα dnβ attrs) (length (sane_union (attrs 1) (attrs 2))) o1"
      unfolding out1 by auto
    have psc: "rvalid_claims (claims_of o1) (SSJ dnα dnβ attrs) (SSJ (if k = 1 then dnα ∪ A else dnα) (if k = 2 then dnβ ∪ A else dnβ) attrs)"
      unfolding cl1 rvalid_claims_def SSJ_def by (cases "k = 1") (auto simp: JOIN_def)
    have lenα': "∀(v,_) ∈ (if k = 1 then dnα ∪ A else dnα). length v = length (attrs 1)"
      using ldnα lenA dn1 by (cases "k = 1") (auto dest: not1_2_eq_2)
    have lenβ': "∀(v,_) ∈ (if k = 2 then dnβ ∪ A else dnβ). length v = length (attrs 2)"
      using ldnβ lenA dn2 by (cases "k = 2") (auto dest: not1_2_eq_2)
    from Cons.hyps[OF wf1 vit lenα' lenβ' s2[unfolded M1]]
    have vo2: "rvalid_outputs (SSJ (if k = 1 then dnα ∪ A else dnα) (if k = 2 then dnβ ∪ A else dnβ) attrs) (length (sane_union (attrs 1) (attrs 2))) o2" .
    show ?thesis unfolding OUT rvalid_outputs_append_iff rout_D_rvalid_claims[OF psc] using vo1 vo2 by blast
  next
    case (TS i t)
    have vit: "jvalid_inputs dn attrs xs" using Cons.prems(2) unfolding TS by auto
    from join_op_r_step_TS[OF Cons.prems(1) s1[unfolded TS]] have
      M1: "M1 = join_op_r dn attrs bufs" and o1e: "o1 = []" by blast+
    from Cons.hyps[OF Cons.prems(1) vit Cons.prems(3) Cons.prems(4) s2[unfolded M1]]
    have vo2: "rvalid_outputs (SSJ dnα dnβ attrs) (length (sane_union (attrs 1) (attrs 2))) o2" .
    show ?thesis unfolding OUT TS o1e using vo2 by simp
  qed
qed

section ‹Join input validity with per-verdict freshness (no re-arrival)›

fun jok_inputs :: "(2 ⇒ ('a list × nat) set) ⇒ ('a list × nat) set ⇒ ('a list × nat) set
     ⇒ (2 ⇒ nat list) ⇒ (2, 'a) rinput list ⇒ bool" where
  "jok_inputs dn ooovα ooovβ attrs [] = True"
| "jok_inputs dn ooovα ooovβ attrs (rinput.Val k i v # is) =
     ((v, i) ∉ dn k ∧ length v = length (attrs k) ∧ (if k = 1 then (v, i) ∉ ooovα else (v, i) ∉ ooovβ) ∧
      jok_inputs dn (if k = 1 then insert (v, i) ooovα else ooovα) (if k = 2 then insert (v, i) ooovβ else ooovβ) attrs is)"
| "jok_inputs dn ooovα ooovβ attrs (rinput.Adv k A # is) =
     (A ∩ dn k = {} ∧ (∀(v,_) ∈ A. length v = length (attrs k)) ∧ jok_inputs (dn(k := dn k ∪ A)) ooovα ooovβ attrs is)"
| "jok_inputs dn ooovα ooovβ attrs (rinput.TS tp ts # is) = jok_inputs dn ooovα ooovβ attrs is"

lemma jok_inputs_jvalid: "jok_inputs dn ooovα ooovβ attrs is ⟹ jvalid_inputs dn attrs is"
  by (induct dn ooovα ooovβ attrs "is" rule: jok_inputs.induct) auto

lemma jok_inputs_rvalid: "jok_inputs dn ooovα ooovβ attrs is ⟹ rvalid_inputs dn attrs is"
  using jok_inputs_jvalid jvalid_inputs_rvalid by blast

lemma JOIN_disjoint_singleton_left:
  assumes dA: "distinct (attrs 1)" and lv: "length v = length (attrs 1)"
  assumes lA: "⋀v' tp. (v', tp) ∈ A ⟹ length v' = length (attrs 1)"
  assumes notin: "(v, i) ∉ A"
  shows "JOIN attrs {(v, i)} B ∩ JOIN attrs A B' = {}"
proof (rule ccontr)
  assume "JOIN attrs {(v, i)} B ∩ JOIN attrs A B' ≠ {}"
  then obtain u j where c1: "(u, j) ∈ JOIN attrs {(v, i)} B" and c2: "(u, j) ∈ JOIN attrs A B'" by auto
  have "j = i" using c1 by (auto simp: JOIN_def)
  then have c1': "(u, i) ∈ JOIN attrs {(v, i)} B" and c2': "(u, i) ∈ JOIN attrs A B'" using c1 c2 by auto
  have "∃v''. (v'', i) ∈ {(v, i)} ∧ (v'', i) ∈ A"
  proof (rule JOIN_proj_left_unique[OF dA c1' c2'])
    fix v' tp assume "(v', tp) ∈ {(v, i)}" then show "length v' = length (attrs 1)" using lv by auto
  next
    fix v' tp assume "(v', tp) ∈ A" then show "length v' = length (attrs 1)" using lA by auto
  qed
  then show False using notin by auto
qed

lemma JOIN_disjoint_singleton_right:
  assumes dB: "distinct (attrs 2)" and lv: "length v = length (attrs 2)"
  assumes lB: "⋀w' tp. (w', tp) ∈ B ⟹ length w' = length (attrs 2)"
  assumes notin: "(v, i) ∉ B"
  shows "JOIN attrs C {(v, i)} ∩ JOIN attrs C' B = {}"
proof (rule ccontr)
  assume "JOIN attrs C {(v, i)} ∩ JOIN attrs C' B ≠ {}"
  then obtain u j where c1: "(u, j) ∈ JOIN attrs C {(v, i)}" and c2: "(u, j) ∈ JOIN attrs C' B" by auto
  have "j = i" using c1 by (auto simp: JOIN_def)
  then have c1': "(u, i) ∈ JOIN attrs C {(v, i)}" and c2': "(u, i) ∈ JOIN attrs C' B" using c1 c2 by auto
  have "∃w''. (w'', i) ∈ {(v, i)} ∧ (w'', i) ∈ B"
  proof (rule JOIN_proj_right_unique[OF dB c1' c2'])
    fix w' tp assume "(w', tp) ∈ {(v, i)}" then show "length w' = length (attrs 2)" using lv by auto
  next
    fix w' tp assume "(w', tp) ∈ B" then show "length w' = length (attrs 2)" using lB by auto
  qed
  then show False using notin by auto
qed

section ‹The completion capstone: verdict delta›

lemma join_op_r_steps_vd:
  "wf_joini_r dnα dnβ ooovα ooovβ α β dn attrs bufs ⟹ rvalid_inputs dn attrs is ⟹
   steps (join_op_r dn attrs bufs) is = (out, M) ⟹
   {(w, j). routput.Val j w ∈ set out} = JOIN attrs (ooovα ∪ InV 1 is) (ooovβ ∪ InV 2 is) - JOIN attrs ooovα ooovβ"
proof (induct "is" arbitrary: dnα dnβ ooovα ooovβ dn bufs out M)
  case Nil then have "out = []" by simp
  then show ?case by (simp add: JOIN_def)
next
  case (Cons x xs)
  obtain o1 M1 where s1: "step (join_op_r dn attrs bufs) x = (o1, M1)" by (metis surj_pair)
  obtain o2 M2 where s2: "steps M1 xs = (o2, M2)" by (metis surj_pair)
  have decomp: "steps (join_op_r dn attrs bufs) (x # xs) = (o1 @ o2, M2)"
    by (simp only: steps_Cons Let_def prod.case s1 s2)
  have OUT: "out = o1 @ o2" using Cons.prems(3) decomp by simp
  have setout: "{(w, j). routput.Val j w ∈ set out}
      = {(w, j). routput.Val j w ∈ set o1} ∪ {(w, j). routput.Val j w ∈ set o2}"
    unfolding OUT by auto
  show ?case
  proof (cases x)
    case (Val k i v)
    have len_v: "length v = length (attrs k)" and vit: "rvalid_inputs dn attrs xs"
      using Cons.prems(2) unfolding Val by auto
    from join_op_r_step_Val[OF Cons.prems(1) len_v s1[unfolded Val]] obtain bufs1 where
      M1: "M1 = join_op_r dn attrs bufs1" and
      wf1: "wf_joini_r dnα dnβ (if k = 1 then insert (v, i) ooovα else ooovα)
              (if k = 2 then insert (v, i) ooovβ else ooovβ) α β dn attrs bufs1" and
      setout1: "set o1 = (λ(u, j). routput.Val j u) `
                 (if k = 1 then JOIN attrs (insert (v, i) ooovα) ooovβ - JOIN attrs ooovα ooovβ
                            else JOIN attrs ooovα (insert (v, i) ooovβ) - JOIN attrs ooovα ooovβ)" by auto
    show ?thesis
    proof (cases "k = 1")
      case True
      have v1: "{(w, j). routput.Val j w ∈ set o1}
              = JOIN attrs (insert (v, i) ooovα) ooovβ - JOIN attrs ooovα ooovβ"
        using setout1 True by (force simp: image_iff)
      from Cons.hyps[OF wf1 vit s2[unfolded M1]] True
      have ih: "{(w, j). routput.Val j w ∈ set o2}
              = JOIN attrs (insert (v, i) ooovα ∪ InV 1 xs) (ooovβ ∪ InV 2 xs) - JOIN attrs (insert (v, i) ooovα) ooovβ"
        by simp
      have m0: "JOIN attrs ooovα ooovβ ⊆ JOIN attrs (insert (v, i) ooovα) ooovβ" by (auto simp: JOIN_def)
      have m1: "JOIN attrs (insert (v, i) ooovα) ooovβ ⊆ JOIN attrs (insert (v, i) ooovα ∪ InV 1 xs) (ooovβ ∪ InV 2 xs)"
        by (auto simp: JOIN_def)
      have argeq: "insert (v, i) ooovα ∪ InV 1 xs = ooovα ∪ InV 1 (x # xs)"
                  "ooovβ ∪ InV 2 xs = ooovβ ∪ InV 2 (x # xs)"
        unfolding Val True by (auto simp: InV_Cons_Val)
      have "{(w, j). routput.Val j w ∈ set out}
          = (JOIN attrs (insert (v, i) ooovα) ooovβ - JOIN attrs ooovα ooovβ)
            ∪ (JOIN attrs (insert (v, i) ooovα ∪ InV 1 xs) (ooovβ ∪ InV 2 xs) - JOIN attrs (insert (v, i) ooovα) ooovβ)"
        unfolding setout v1 ih by simp
      also have "… = JOIN attrs (insert (v, i) ooovα ∪ InV 1 xs) (ooovβ ∪ InV 2 xs) - JOIN attrs ooovα ooovβ"
        using m0 m1 by blast
      finally show ?thesis unfolding argeq .
    next
      case False
      then have k2: "k = 2" using not1_2_eq_2 by blast
      have v1: "{(w, j). routput.Val j w ∈ set o1}
              = JOIN attrs ooovα (insert (v, i) ooovβ) - JOIN attrs ooovα ooovβ"
        using setout1 k2 by (force simp: image_iff)
      from Cons.hyps[OF wf1 vit s2[unfolded M1]] k2
      have ih: "{(w, j). routput.Val j w ∈ set o2}
              = JOIN attrs (ooovα ∪ InV 1 xs) (insert (v, i) ooovβ ∪ InV 2 xs) - JOIN attrs ooovα (insert (v, i) ooovβ)"
        by simp
      have m0: "JOIN attrs ooovα ooovβ ⊆ JOIN attrs ooovα (insert (v, i) ooovβ)" by (auto simp: JOIN_def)
      have m1: "JOIN attrs ooovα (insert (v, i) ooovβ) ⊆ JOIN attrs (ooovα ∪ InV 1 xs) (insert (v, i) ooovβ ∪ InV 2 xs)"
        by (auto simp: JOIN_def)
      have argeq: "ooovα ∪ InV 1 xs = ooovα ∪ InV 1 (x # xs)"
                  "insert (v, i) ooovβ ∪ InV 2 xs = ooovβ ∪ InV 2 (x # xs)"
        unfolding Val k2 by (auto simp: InV_Cons_Val)
      have "{(w, j). routput.Val j w ∈ set out}
          = (JOIN attrs ooovα (insert (v, i) ooovβ) - JOIN attrs ooovα ooovβ)
            ∪ (JOIN attrs (ooovα ∪ InV 1 xs) (insert (v, i) ooovβ ∪ InV 2 xs) - JOIN attrs ooovα (insert (v, i) ooovβ))"
        unfolding setout v1 ih by simp
      also have "… = JOIN attrs (ooovα ∪ InV 1 xs) (insert (v, i) ooovβ ∪ InV 2 xs) - JOIN attrs ooovα ooovβ"
        using m0 m1 by blast
      finally show ?thesis unfolding argeq .
    qed
  next
    case (Adv k A)
    have fresh: "A ∩ dn k = {}" and vit: "rvalid_inputs (dn(k := dn k ∪ A)) attrs xs"
      using Cons.prems(2) unfolding Adv by auto
    from join_op_r_step_Adv[OF Cons.prems(1) fresh s1[unfolded Adv]] have
      M1: "M1 = join_op_r (dn(k := dn k ∪ A)) attrs bufs" and
      wf1: "wf_joini_r (if k = 1 then dnα ∪ A else dnα) (if k = 2 then dnβ ∪ A else dnβ) ooovα ooovβ α β (dn(k := dn k ∪ A)) attrs bufs" and
      out1: "o1 = [routput.Adv (SSJ (if k = 1 then dnα ∪ A else dnα) (if k = 2 then dnβ ∪ A else dnβ) attrs - SSJ dnα dnβ attrs)]" by blast+
    have v1: "{(w, j). routput.Val j w ∈ set o1} = {}" unfolding out1 by simp
    from Cons.hyps[OF wf1 vit s2[unfolded M1]]
    have ih: "{(w, j). routput.Val j w ∈ set o2} = JOIN attrs (ooovα ∪ InV 1 xs) (ooovβ ∪ InV 2 xs) - JOIN attrs ooovα ooovβ" .
    show ?thesis unfolding setout v1 Adv using ih by simp
  next
    case (TS i t)
    have vit: "rvalid_inputs dn attrs xs" using Cons.prems(2) unfolding TS by auto
    from join_op_r_step_TS[OF Cons.prems(1) s1[unfolded TS]] have
      M1: "M1 = join_op_r dn attrs bufs" and o1e: "o1 = []" by blast+
    from Cons.hyps[OF Cons.prems(1) vit s2[unfolded M1]]
    have ih: "{(w, j). routput.Val j w ∈ set o2} = JOIN attrs (ooovα ∪ InV 1 xs) (ooovβ ∪ InV 2 xs) - JOIN attrs ooovα ooovβ" .
    show ?thesis unfolding setout TS o1e using ih by simp
  qed
qed

section ‹The completion capstone›

lemma join_op_r_steps:
  assumes wf: "wf_joini_r dnα dnβ ooovα ooovβ α β dn attrs bufs"
  assumes ji: "jvalid_inputs dn attrs is"
  assumes ldnα: "∀(v,_) ∈ dnα. length v = length (attrs 1)"
  assumes ldnβ: "∀(v,_) ∈ dnβ. length v = length (attrs 2)"
  assumes step: "steps (join_op_r dn attrs bufs) is = (out, M)"
  shows "rvalid_outputs (SSJ dnα dnβ attrs) (length (sane_union (attrs 1) (attrs 2))) out ∧
    (∃dn' bufs'. M = join_op_r dn' attrs bufs' ∧
      wf_joini_r (dnα ∪ InA 1 is) (dnβ ∪ InA 2 is) (ooovα ∪ InV 1 is) (ooovβ ∪ InV 2 is) α β dn' attrs bufs') ∧
    {(w, j). routput.Val j w ∈ set out} = JOIN attrs (ooovα ∪ InV 1 is) (ooovβ ∪ InV 2 is) - JOIN attrs ooovα ooovβ ∧
    rvalid_claims (claims_of out) (SSJ dnα dnβ attrs) (SSJ (dnα ∪ InA 1 is) (dnβ ∪ InA 2 is) attrs)"
  using join_op_r_steps_vo[OF wf ji ldnα ldnβ step]
        join_op_r_steps_state[OF wf jvalid_inputs_rvalid[OF ji] step]
        join_op_r_steps_vd[OF wf jvalid_inputs_rvalid[OF ji] step]
        join_op_r_steps_claims[OF wf jvalid_inputs_rvalid[OF ji] step]
  by blast

end
