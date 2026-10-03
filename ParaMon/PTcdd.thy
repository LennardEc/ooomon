theory PTcdd
  imports PCddShort
begin

section \<open>The sparse apply on balanced branch maps, step 2b (wave W1, step 4e)\<close>

text \<open>Third refinement of the diagram apply (decision W1-Q1, plain encoding).  A node's branch
  map is a red-black tree ordered by an explicit COMPARATOR, because @{text "\<le>"} on
  @{typ event_data} is not a linear order.  The comparator is a parameter of every operation, not a
  locale assumption, so the code equations carry no premise; lemmas assume
  @{term "comparator c"}.  The apply classifies each side by its default: COPY (the other side's
  branches survive unchanged), DROP (they all equal the result default) or COMPUTE.  The result
  starts from a SHARED base map and visits only the keys a COMPUTE side contributes and the keys
  both maps have, the latter from the library's join-based intersection, so a small operand
  against a large one costs time logarithmic in the large one.  Every node is reached through one
  recursive call shape, the non-tested operand being read as an empty map with itself as default.
  Correctness is set-level and needs well-formed maps, which is why the executable carrier is a
  type of well-formed trees.\<close>

subsection \<open>Diagrams with balanced branch maps\<close>

datatype 'a tcdd = TLeaf runs | TNode nat "('a, 'a tcdd) rbt" "'a tcdd"

text \<open>The only equality test the construction performs: two LEAVES with the same runs.  Generated
  structural equality on trees costs the size of the trees, which would break sparsity, so a
  node branch is never compared with a node default (it is merely kept).\<close>

fun tdrop :: "'a tcdd \<Rightarrow> 'a tcdd \<Rightarrow> bool" where
  "tdrop (TLeaf r1) (TLeaf r2) = (r1 = r2)"
| "tdrop _ _ = False"

lemma tdrop_eq: "tdrop x y \<Longrightarrow> x = y"
  by (cases x; cases y) auto

lemma rbt_comp_lookup_size:
  "rbt_comp_lookup c M k = Some b \<Longrightarrow> size b \<le> size_rbt (\<lambda>x. 0) size M"
  by (induct M) (auto split: Comparator.order.splits)

lemma tcdd_lookup_size:
  "rbt_comp_lookup c M k = Some b \<Longrightarrow> size b < Suc (size_rbt (\<lambda>x. 0) size M + size d)"
  using rbt_comp_lookup_size[of c M k b] by linarith

function tleaf :: "'a comparator \<Rightarrow> 'a tcdd \<Rightarrow> 'a list \<Rightarrow> runs" where
  "tleaf c (TLeaf r) u = r"
| "tleaf c (TNode col M d) u = (if col < length u
      then (case rbt_comp_lookup c M (u ! col) of Some b \<Rightarrow> tleaf c b u | None \<Rightarrow> tleaf c d u)
      else tleaf c d u)"
  by pat_completeness auto
termination
  by (relation "measure (\<lambda>(c, T, u). size T)") (auto dest: tcdd_lookup_size)

lemma cdd_cj_size:
  "(a, b) \<in> set (AList.clearjunk bs) \<Longrightarrow> size b < Suc (size_list (size_prod (\<lambda>x. 0) size) bs + size d)"
  using clearjunk_subset[of bs] cdd_mem_size[of a b bs] by fastforce

function tcdd_of :: "'a comparator \<Rightarrow> 'a cdd \<Rightarrow> 'a tcdd" where
  "tcdd_of c (CLeaf r) = TLeaf r"
| "tcdd_of c (CNode col bs d) =
     (let d' = tcdd_of c d;
          bs' = filter (\<lambda>p. \<not> tdrop (snd p) d') (map (\<lambda>p. (fst p, tcdd_of c (snd p))) (AList.clearjunk bs))
      in if bs' = [] then d' else TNode col (rbt_comp_bulkload c bs') d')"
  by pat_completeness auto
termination
  by (relation "measure (\<lambda>(c, C). size C)") (auto dest: cdd_cj_size)

lemma rbt_comp_lookup_bulkload:
  "comparator c \<Longrightarrow> rbt_comp_lookup c (rbt_comp_bulkload c xs) = map_of xs"
  by (simp add: rbt_comp_lookup rbt_comp_bulkload linorder.rbt_lookup_rbt_bulkload[OF comparator.linorder])

lemma map_of_filter_P:
  "distinct (map fst xs) \<Longrightarrow> map_of (filter (\<lambda>p. P (snd p)) xs) k =
     (case map_of xs k of Some b \<Rightarrow> if P b then Some b else None | None \<Rightarrow> None)"
  by (induct xs) (auto simp: map_of_eq_None_iff)

lemma map_of_filter_map_cj:
  "map_of (filter (\<lambda>p. \<not> tdrop (snd p) z) (map (\<lambda>p. (fst p, g (snd p))) (AList.clearjunk bs))) v =
     (case map_of bs v of Some b \<Rightarrow> if tdrop (g b) z then None else Some (g b) | None \<Rightarrow> None)"
proof -
  have d: "distinct (map fst (map (\<lambda>p. (fst p, g (snd p))) (AList.clearjunk bs)))"
    by (simp add: comp_def)
  show ?thesis
    using map_of_filter_P[OF d, of "\<lambda>x. \<not> tdrop x z" v]
    by (simp add: map_of_map_snd AList.map_of_clearjunk split: option.splits)
qed

lemma tleaf_tcdd_of:
  assumes c: "comparator c"
  shows "tleaf c (tcdd_of c C) u = cleaf C u"
proof (induct C u rule: cleaf.induct)
  case (1 r u) thus ?case by simp
next
  case (2 col bs d u)
  let ?d' = "tcdd_of c d"
  let ?bs' = "filter (\<lambda>p. \<not> tdrop (snd p) ?d') (map (\<lambda>p. (fst p, tcdd_of c (snd p))) (AList.clearjunk bs))"
  have lk: "rbt_comp_lookup c (rbt_comp_bulkload c ?bs') v =
            (case map_of bs v of Some b \<Rightarrow> if tdrop (tcdd_of c b) ?d' then None else Some (tcdd_of c b) | None \<Rightarrow> None)" for v
    by (simp add: rbt_comp_lookup_bulkload[OF c] map_of_filter_map_cj)
  have ne: "?bs' = [] \<Longrightarrow> map_of bs v = None \<or> (\<exists>b. map_of bs v = Some b \<and> tdrop (tcdd_of c b) ?d')" for v
    using map_of_filter_map_cj[of ?d' "tcdd_of c" bs v] by (auto split: option.splits if_splits)
  show ?case
  proof (cases "?bs' = []")
    case True
    have eq: "tcdd_of c (CNode col bs d) = ?d'" using True by (simp add: Let_def)
    show ?thesis
    proof (cases "col < length u")
      case lt: True
      show ?thesis
      proof (cases "map_of bs (u ! col)")
        case None thus ?thesis using eq lt 2 by simp
      next
        case (Some b)
        hence "tdrop (tcdd_of c b) ?d'" using ne[OF True, of "u ! col"] by auto
        hence "tcdd_of c b = ?d'" by (rule tdrop_eq)
        hence "tleaf c ?d' u = tleaf c (tcdd_of c b) u" by simp
        also have "\<dots> = cleaf b u" using 2 lt Some by simp
        finally show ?thesis using eq lt Some by simp
      qed
    next
      case False thus ?thesis using eq 2 by simp
    qed
  next
    case False
    have "tcdd_of c (CNode col bs d) = TNode col (rbt_comp_bulkload c ?bs') ?d'" using False by (simp add: Let_def)
    thus ?thesis using 2 lk by (auto split: option.splits if_splits dest: tdrop_eq)
  qed
qed

lemma rbt_entries_size:
  "(k, b) \<in> set (RBT_Impl.entries M) \<Longrightarrow> size b \<le> size_rbt (\<lambda>x. 0) size M"
  by (induct M) auto

lemma tcdd_entries_size:
  "(k, b) \<in> set (RBT_Impl.entries M) \<Longrightarrow> size b < Suc (size_rbt (\<lambda>x. 0) size M + size d)"
  using rbt_entries_size[of k b M] by linarith

definition tupd :: "'a comparator \<Rightarrow> 'a tcdd \<Rightarrow> 'a \<times> 'a tcdd \<Rightarrow> ('a, 'a tcdd) rbt \<Rightarrow> ('a, 'a tcdd) rbt" where
  "tupd c z kv R = (case kv of (k, v) \<Rightarrow> if tdrop v z then rbt_comp_delete c k R else rbt_comp_insert c k v R)"

lemma tupd_fold:
  assumes c: "comparator c" and R: "ord.is_rbt (lt_of_comp c) R" and dk: "distinct (map fst xs)"
  shows "ord.is_rbt (lt_of_comp c) (fold (tupd c z) xs R) \<and>
         rbt_comp_lookup c (fold (tupd c z) xs R) k =
           (case map_of xs k of Some v \<Rightarrow> if tdrop v z then None else Some v | None \<Rightarrow> rbt_comp_lookup c R k)"
  using R dk
proof (induct xs arbitrary: R)
  case Nil thus ?case by simp
next
  case (Cons kv xs)
  obtain k' v' where kv: "kv = (k', v')" by (cases kv)
  let ?R' = "tupd c z (k', v') R"
  have L: "class.linorder (le_of_comp c) (lt_of_comp c)" by (rule comparator.linorder[OF c])
  have r': "ord.is_rbt (lt_of_comp c) ?R'"
    using Cons.prems(1) by (simp add: tupd_def rbt_comp_insert[OF c] rbt_comp_delete[OF c]
        linorder.rbt_insert_is_rbt[OF L] linorder.rbt_delete_is_rbt[OF L])
  have lk': "rbt_comp_lookup c ?R' k = (if k = k' then (if tdrop v' z then None else Some v') else rbt_comp_lookup c R k)"
    using Cons.prems(1) by (simp add: tupd_def rbt_comp_insert[OF c] rbt_comp_delete[OF c] rbt_comp_lookup[OF c]
        linorder.rbt_lookup_rbt_insert[OF L] linorder.rbt_lookup_rbt_delete[OF L] restrict_map_def)
  have dxs: "distinct (map fst xs)" and nk: "k' \<notin> fst ` set xs" using Cons.prems(2) kv by auto
  have ih: "ord.is_rbt (lt_of_comp c) (fold (tupd c z) xs ?R') \<and>
         rbt_comp_lookup c (fold (tupd c z) xs ?R') k =
           (case map_of xs k of Some v \<Rightarrow> if tdrop v z then None else Some v | None \<Rightarrow> rbt_comp_lookup c ?R' k)"
    by (rule Cons.hyps[OF r' dxs])
  show ?case
  proof (cases "k = k'")
    case True
    hence "map_of xs k = None" using nk by (simp add: map_of_eq_None_iff)
    thus ?thesis using ih lk' True kv by simp
  next
    case False
    thus ?thesis using ih lk' kv by (simp split: option.splits)
  qed
qed

subsection \<open>The sparse apply\<close>

definition tisE :: "'a tcdd \<Rightarrow> bool" where
  "tisE T = (case T of TLeaf r \<Rightarrow> runs_null r | TNode _ _ _ \<Rightarrow> False)"

definition tisF :: "'a tcdd \<Rightarrow> bool" where
  "tisF T = (case T of TLeaf r \<Rightarrow> runs_full r | TNode _ _ _ \<Rightarrow> False)"

definition tfull :: "'a tcdd" where "tfull = TLeaf (runs_tail 0 runs_empty)"

definition tempty :: "'a tcdd" where "tempty = TLeaf runs_empty"

primrec tshort :: "rop \<Rightarrow> 'a tcdd \<Rightarrow> 'a tcdd \<Rightarrow> 'a tcdd option" where
  "tshort RUnion T1 T2 = (if tisE T1 then Some T2 else if tisE T2 then Some T1
      else if tisF T1 \<or> tisF T2 then Some tfull else None)"
| "tshort RInter T1 T2 = (if tisE T1 \<or> tisE T2 then Some tempty
      else if tisF T1 then Some T2 else if tisF T2 then Some T1 else None)"
| "tshort RMinus T1 T2 = (if tisE T1 then Some tempty else if tisE T2 then Some T1
      else if tisF T2 then Some tempty else None)"

datatype scls = SCopy | SDrop | SComp

primrec cls1 :: "rop \<Rightarrow> 'a tcdd \<Rightarrow> scls" where
  "cls1 RUnion d2 = (if tisE d2 then SCopy else if tisF d2 then SDrop else SComp)"
| "cls1 RInter d2 = (if tisF d2 then SCopy else if tisE d2 then SDrop else SComp)"
| "cls1 RMinus d2 = (if tisE d2 then SCopy else if tisF d2 then SDrop else SComp)"

primrec cls2 :: "rop \<Rightarrow> 'a tcdd \<Rightarrow> scls" where
  "cls2 RUnion d1 = (if tisE d1 then SCopy else if tisF d1 then SDrop else SComp)"
| "cls2 RInter d1 = (if tisF d1 then SCopy else if tisE d1 then SDrop else SComp)"
| "cls2 RMinus d1 = (if tisE d1 then SDrop else SComp)"

definition tmincol :: "'a tcdd \<Rightarrow> 'a tcdd \<Rightarrow> nat" where
  "tmincol T1 T2 = (case (T1, T2) of (TNode c1 _ _, TNode c2 _ _) \<Rightarrow> min c1 c2
     | (TNode c1 _ _, TLeaf _) \<Rightarrow> c1 | (TLeaf _, TNode c2 _ _) \<Rightarrow> c2 | _ \<Rightarrow> 0)"

definition tsplit :: "nat \<Rightarrow> 'a tcdd \<Rightarrow> ('a, 'a tcdd) rbt \<times> 'a tcdd" where
  "tsplit col T = (case T of TNode c' M d \<Rightarrow> if c' = col then (M, d) else (RBT_Impl.Empty, T)
     | TLeaf _ \<Rightarrow> (RBT_Impl.Empty, T))"

definition tpick :: "'a comparator \<Rightarrow> ('a, 'a tcdd) rbt \<Rightarrow> 'a tcdd \<Rightarrow> 'a \<Rightarrow> 'a tcdd" where
  "tpick c M d k = (case rbt_comp_lookup c M k of Some b \<Rightarrow> b | None \<Rightarrow> d)"

definition tunion :: "'a comparator \<Rightarrow> ('a, 'b) rbt \<Rightarrow> ('a, 'b) rbt \<Rightarrow> ('a, 'b) rbt" where
  "tunion c M1 M2 = rbt_comp_union_with_key c (\<lambda>_ v _. v) M1 M2"

definition tinter :: "'a comparator \<Rightarrow> ('a, 'b) rbt \<Rightarrow> ('a, 'b) rbt \<Rightarrow> ('a, 'b) rbt" where
  "tinter c M1 M2 = rbt_comp_inter_with_key c (\<lambda>_ v _. v) M1 M2"

text \<open>The plan: which map the result starts from (shared, never copied) and which keys must be
  visited.  Keys of a COPY side keep their branch; keys of a DROP side that the other side lacks
  equal the result default; so only keys of COMPUTE sides and keys in both maps are visited, the
  latter found by the library's join-based intersection, which adapts to the sizes itself.\<close>

definition tplan :: "'a comparator \<Rightarrow> rop \<Rightarrow> ('a, 'a tcdd) rbt \<Rightarrow> 'a tcdd \<Rightarrow> ('a, 'a tcdd) rbt \<Rightarrow> 'a tcdd \<Rightarrow>
    ('a, 'a tcdd) rbt \<times> 'a list" where
  "tplan c op M1 d1 M2 d2 = (case (cls1 op d2, cls2 op d1) of
      (SCopy, SCopy) \<Rightarrow> (tunion c M1 M2, RBT_Impl.keys (tinter c M1 M2))
    | (SCopy, SDrop) \<Rightarrow> (M1, RBT_Impl.keys (tinter c M1 M2))
    | (SCopy, SComp) \<Rightarrow> (M1, RBT_Impl.keys M2)
    | (SDrop, SCopy) \<Rightarrow> (M2, RBT_Impl.keys (tinter c M1 M2))
    | (SComp, SCopy) \<Rightarrow> (M2, RBT_Impl.keys M1)
    | (SDrop, SDrop) \<Rightarrow> (RBT_Impl.Empty, RBT_Impl.keys (tinter c M1 M2))
    | (SDrop, SComp) \<Rightarrow> (RBT_Impl.Empty, RBT_Impl.keys M2)
    | (SComp, SDrop) \<Rightarrow> (RBT_Impl.Empty, RBT_Impl.keys M1)
    | (SComp, SComp) \<Rightarrow> (RBT_Impl.Empty, RBT_Impl.keys (tunion c M1 M2)))"

definition tnode :: "'a comparator \<Rightarrow> nat \<Rightarrow> 'a tcdd \<Rightarrow> ('a, 'a tcdd) rbt \<Rightarrow> ('a \<times> 'a tcdd) list \<Rightarrow> 'a tcdd" where
  "tnode c col dres base vis = (case fold (tupd c dres) vis base of
      RBT_Impl.Empty \<Rightarrow> dres | R \<Rightarrow> TNode col R dres)"

definition tboth_leaves :: "'a tcdd \<Rightarrow> 'a tcdd \<Rightarrow> bool" where
  "tboth_leaves T1 T2 = (case (T1, T2) of (TLeaf _, TLeaf _) \<Rightarrow> True | _ \<Rightarrow> False)"

definition tleafop :: "rop \<Rightarrow> 'a tcdd \<Rightarrow> 'a tcdd \<Rightarrow> 'a tcdd" where
  "tleafop op T1 T2 = (case (T1, T2) of (TLeaf r1, TLeaf r2) \<Rightarrow> TLeaf (ropr op r1 r2) | _ \<Rightarrow> T1)"

lemma tpick_size_le: "size (tpick c (fst (tsplit col T)) (snd (tsplit col T)) k) \<le> size T"
  by (cases T) (auto simp: tpick_def tsplit_def split: option.splits dest!: rbt_comp_lookup_size)

lemma tpick_size_lt: "T = TNode col M d \<Longrightarrow> size (tpick c (fst (tsplit col T)) (snd (tsplit col T)) k) < size T"
  by (auto simp: tpick_def tsplit_def split: option.splits dest!: tcdd_lookup_size)

lemma tsplit_dflt_le: "size (snd (tsplit col T)) \<le> size T"
  by (cases T) (auto simp: tsplit_def)

lemma tsplit_dflt_lt: "T = TNode col M d \<Longrightarrow> size (snd (tsplit col T)) < size T"
  by (simp add: tsplit_def)

lemma tmincol_node:
  "\<not> tboth_leaves T1 T2 \<Longrightarrow>
     (\<exists>M d. T1 = TNode (tmincol T1 T2) M d) \<or> (\<exists>M d. T2 = TNode (tmincol T1 T2) M d)"
  by (cases T1; cases T2) (auto simp: tboth_leaves_def tmincol_def min_def)

lemma tsapply_term_pick:
  "\<not> tboth_leaves T1 T2 \<Longrightarrow> col = tmincol T1 T2 \<Longrightarrow>
     size (tpick c (fst (tsplit col T1)) (snd (tsplit col T1)) k) +
     size (tpick c (fst (tsplit col T2)) (snd (tsplit col T2)) k) < size T1 + size T2"
  using tmincol_node[of T1 T2] tpick_size_le[of c col T1 k] tpick_size_le[of c col T2 k]
    tpick_size_lt[of T1 col _ _ c k] tpick_size_lt[of T2 col _ _ c k]
  by fastforce

lemma tsapply_term_dflt:
  "\<not> tboth_leaves T1 T2 \<Longrightarrow> col = tmincol T1 T2 \<Longrightarrow>
     size (snd (tsplit col T1)) + size (snd (tsplit col T2)) < size T1 + size T2"
  using tmincol_node[of T1 T2] tsplit_dflt_le[of col T1] tsplit_dflt_le[of col T2]
    tsplit_dflt_lt[of T1 col] tsplit_dflt_lt[of T2 col]
  by fastforce

function tsapply :: "'a comparator \<Rightarrow> rop \<Rightarrow> 'a tcdd \<Rightarrow> 'a tcdd \<Rightarrow> 'a tcdd" where
  "tsapply c op T1 T2 = (case tshort op T1 T2 of Some R \<Rightarrow> R | None \<Rightarrow>
     (if tboth_leaves T1 T2 then tleafop op T1 T2 else
      (let col = tmincol T1 T2; S1 = tsplit col T1; S2 = tsplit col T2;
           dres = tsapply c op (snd S1) (snd S2);
           P = tplan c op (fst S1) (snd S1) (fst S2) (snd S2)
       in tnode c col dres (fst P)
            (map (\<lambda>k. (k, tsapply c op (tpick c (fst S1) (snd S1) k) (tpick c (fst S2) (snd S2) k))) (snd P)))))"
  by pat_completeness auto
termination
  by (relation "measure (\<lambda>(c, op, T1, T2). size T1 + size T2)")
     (auto intro: tsapply_term_pick tsapply_term_dflt)

declare tsapply.simps [simp del]

subsection \<open>Well-formed maps and the supporting lemmas\<close>

function twf :: "'a comparator \<Rightarrow> 'a tcdd \<Rightarrow> bool" where
  "twf c (TLeaf r) = True"
| "twf c (TNode col M d) = (ord.is_rbt (lt_of_comp c) M \<and>
      (\<forall>p \<in> set (RBT_Impl.entries M). twf c (snd p)) \<and> twf c d)"
  by pat_completeness auto
termination
  by (relation "measure (\<lambda>(c, T). size T)") (auto dest: tcdd_entries_size)

lemma comp_linorder: "comparator c \<Longrightarrow> class.linorder (le_of_comp c) (lt_of_comp c)"
  by (rule comparator.linorder)

lemma tkeys_lookup:
  "comparator c \<Longrightarrow> ord.is_rbt (lt_of_comp c) M \<Longrightarrow>
     k \<in> set (RBT_Impl.keys M) \<longleftrightarrow> rbt_comp_lookup c M k \<noteq> None"
  using linorder.rbt_lookup_keys[OF comp_linorder, of c M] ord.is_rbt_rbt_sorted[of "lt_of_comp c" M]
  by (auto simp: rbt_comp_lookup)

lemma tkeys_distinct:
  "comparator c \<Longrightarrow> ord.is_rbt (lt_of_comp c) M \<Longrightarrow> distinct (RBT_Impl.keys M)"
  using linorder.distinct_keys[OF comp_linorder, of c M] ord.is_rbt_rbt_sorted[of "lt_of_comp c" M]
  by simp

lemma tlookup_entries:
  "comparator c \<Longrightarrow> ord.is_rbt (lt_of_comp c) M \<Longrightarrow>
     rbt_comp_lookup c M k = Some b \<longleftrightarrow> (k, b) \<in> set (RBT_Impl.entries M)"
  using linorder.rbt_lookup_in_tree[OF comp_linorder, of c M] ord.is_rbt_rbt_sorted[of "lt_of_comp c" M]
  by (simp add: rbt_comp_lookup)

lemma tleaf_tsplit:
  "tleaf c T u = (if col < length u
      then tleaf c (tpick c (fst (tsplit col T)) (snd (tsplit col T)) (u ! col)) u
      else tleaf c (snd (tsplit col T)) u)"
  by (cases T) (auto simp: tsplit_def tpick_def split: option.splits)

lemma twf_tsplit:
  assumes c: "comparator c" and w: "twf c T"
  shows "ord.is_rbt (lt_of_comp c) (fst (tsplit col T))" "twf c (snd (tsplit col T))"
    "twf c (tpick c (fst (tsplit col T)) (snd (tsplit col T)) k)"
proof -
  show "ord.is_rbt (lt_of_comp c) (fst (tsplit col T))"
    using w by (cases T) (auto simp: tsplit_def ord.Empty_is_rbt)
  show "twf c (snd (tsplit col T))"
    using w by (cases T) (auto simp: tsplit_def)
  show "twf c (tpick c (fst (tsplit col T)) (snd (tsplit col T)) k)"
  proof (cases T)
    case (TLeaf r) thus ?thesis using w by (simp add: tsplit_def tpick_def)
  next
    case (TNode col' M d)
    show ?thesis
    proof (cases "col' = col")
      case True
      show ?thesis
      proof (cases "rbt_comp_lookup c M k")
        case None thus ?thesis using w TNode True by (simp add: tsplit_def tpick_def)
      next
        case (Some b)
        hence "(k, b) \<in> set (RBT_Impl.entries M)"
          using tlookup_entries[OF c, of M k b] w TNode by simp
        thus ?thesis using w TNode True Some by (auto simp: tsplit_def tpick_def)
      qed
    next
      case False thus ?thesis using w TNode by (simp add: tsplit_def tpick_def)
    qed
  qed
qed

lemma tisE_tleaf: "tisE T \<Longrightarrow> runs_set (tleaf c T u) = {}"
  by (cases T) (auto simp: tisE_def runs_null_iff)

lemma tisF_tleaf: "tisF T \<Longrightarrow> runs_set (tleaf c T u) = UNIV"
  by (cases T) (auto simp: tisF_def runs_full_set)

lemma tleaf_tfull [simp]: "runs_set (tleaf c tfull u) = UNIV"
  by (simp add: tfull_def)

lemma tleaf_tempty [simp]: "runs_set (tleaf c tempty u) = {}"
  by (simp add: tempty_def)

lemma tshort_sound:
  "tshort op T1 T2 = Some R \<Longrightarrow>
     runs_set (tleaf c R u) = ropS op (runs_set (tleaf c T1 u)) (runs_set (tleaf c T2 u))"
  by (cases op) (auto simp: tisE_tleaf tisF_tleaf split: if_splits)

lemma cls1_copy: "cls1 op d2 = SCopy \<Longrightarrow> ropS op S (runs_set (tleaf c d2 u)) = S"
  by (cases op) (auto simp: tisE_tleaf tisF_tleaf split: if_splits)

lemma cls1_drop: "cls1 op d2 = SDrop \<Longrightarrow> ropS op S (runs_set (tleaf c d2 u)) = (case op of RUnion \<Rightarrow> UNIV | _ \<Rightarrow> {})"
  by (cases op) (auto simp: tisE_tleaf tisF_tleaf split: if_splits)

lemma cls2_copy: "cls2 op d1 = SCopy \<Longrightarrow> ropS op (runs_set (tleaf c d1 u)) S = S"
  by (cases op) (auto simp: tisE_tleaf tisF_tleaf split: if_splits)

lemma cls2_drop: "cls2 op d1 = SDrop \<Longrightarrow> ropS op (runs_set (tleaf c d1 u)) S = (case op of RUnion \<Rightarrow> UNIV | _ \<Rightarrow> {})"
  by (cases op) (auto simp: tisE_tleaf tisF_tleaf split: if_splits)

lemma ropS_kappa_left: "ropS op (case op of RUnion \<Rightarrow> UNIV | _ \<Rightarrow> {}) S = (case op of RUnion \<Rightarrow> UNIV | _ \<Rightarrow> {})"
  by (cases op) auto

lemma ropS_kappa_right_copy2:
  "cls2 op d1 = SCopy \<Longrightarrow> ropS op S (case op of RUnion \<Rightarrow> UNIV | _ \<Rightarrow> {}) = (case op of RUnion \<Rightarrow> UNIV | _ \<Rightarrow> {})"
  by (cases op) (auto split: if_splits)

lemma cls_copy2_drop1:
  "cls2 op d1 = SCopy \<Longrightarrow> cls1 op d2 = SDrop \<Longrightarrow>
     runs_set (tleaf c d2 u) = (case op of RUnion \<Rightarrow> UNIV | _ \<Rightarrow> {})"
  by (cases op) (auto simp: tisE_tleaf tisF_tleaf split: if_splits)

lemma cls_copy1_drop2:
  "cls1 op d2 = SCopy \<Longrightarrow> cls2 op d1 = SDrop \<Longrightarrow>
     runs_set (tleaf c d1 u) = (case op of RUnion \<Rightarrow> UNIV | _ \<Rightarrow> {})"
  by (cases op) (auto simp: tisE_tleaf tisF_tleaf split: if_splits)

lemma tleaf_tnode: "tleaf c (tnode c col dres base vis) u = tleaf c (TNode col (fold (tupd c dres) vis base) dres) u"
  by (auto simp: tnode_def split: rbt.splits)

lemma tunion_rbt:
  "comparator c \<Longrightarrow> ord.is_rbt (lt_of_comp c) M1 \<Longrightarrow> ord.is_rbt (lt_of_comp c) M2 \<Longrightarrow>
     ord.is_rbt (lt_of_comp c) (tunion c M1 M2)"
  by (simp add: tunion_def rbt_comp_union_with_key linorder.is_rbt_rbt_unionwk[OF comp_linorder])

lemma tinter_rbt:
  "comparator c \<Longrightarrow> ord.is_rbt (lt_of_comp c) M1 \<Longrightarrow> ord.is_rbt (lt_of_comp c) M2 \<Longrightarrow>
     ord.is_rbt (lt_of_comp c) (tinter c M1 M2)"
  by (simp add: tinter_def rbt_comp_inter_with_key linorder.rbt_interwk_is_rbt[OF comp_linorder])

lemma tunion_lookup:
  "comparator c \<Longrightarrow> ord.is_rbt (lt_of_comp c) M1 \<Longrightarrow> ord.is_rbt (lt_of_comp c) M2 \<Longrightarrow>
     rbt_comp_lookup c (tunion c M1 M2) k =
       (case rbt_comp_lookup c M1 k of None \<Rightarrow> rbt_comp_lookup c M2 k | Some v \<Rightarrow> Some v)"
  using linorder.rbt_lookup_rbt_unionwk[OF comp_linorder, of c M1 M2 "\<lambda>_ v _. v" k]
    ord.is_rbt_rbt_sorted[of "lt_of_comp c" M1] ord.is_rbt_rbt_sorted[of "lt_of_comp c" M2]
  by (simp add: tunion_def rbt_comp_union_with_key rbt_comp_lookup split: option.splits)

lemma tinter_lookup:
  "comparator c \<Longrightarrow> ord.is_rbt (lt_of_comp c) M1 \<Longrightarrow> ord.is_rbt (lt_of_comp c) M2 \<Longrightarrow>
     rbt_comp_lookup c (tinter c M1 M2) k =
       (case rbt_comp_lookup c M1 k of None \<Rightarrow> None
        | Some v \<Rightarrow> (case rbt_comp_lookup c M2 k of None \<Rightarrow> None | Some _ \<Rightarrow> Some v))"
  using linorder.rbt_lookup_rbt_interwk[OF comp_linorder, of c M1 M2 "\<lambda>_ v _. v" k]
    ord.is_rbt_rbt_sorted[of "lt_of_comp c" M1] ord.is_rbt_rbt_sorted[of "lt_of_comp c" M2]
  by (simp add: tinter_def rbt_comp_inter_with_key rbt_comp_lookup split: option.splits)

lemma tplan_base_rbt:
  "comparator c \<Longrightarrow> ord.is_rbt (lt_of_comp c) M1 \<Longrightarrow> ord.is_rbt (lt_of_comp c) M2 \<Longrightarrow>
     ord.is_rbt (lt_of_comp c) (fst (tplan c op M1 d1 M2 d2))"
  by (auto simp: tplan_def ord.Empty_is_rbt tunion_rbt split: scls.splits)

lemma tplan_base_entries:
  assumes c: "comparator c" and r1: "ord.is_rbt (lt_of_comp c) M1" and r2: "ord.is_rbt (lt_of_comp c) M2"
    and p: "(k, b) \<in> set (RBT_Impl.entries (fst (tplan c op M1 d1 M2 d2)))"
  shows "(k, b) \<in> set (RBT_Impl.entries M1) \<or> (k, b) \<in> set (RBT_Impl.entries M2)"
proof -
  have lk: "rbt_comp_lookup c (fst (tplan c op M1 d1 M2 d2)) k = Some b"
    using tlookup_entries[OF c tplan_base_rbt[OF c r1 r2]] p by blast
  have "rbt_comp_lookup c M1 k = Some b \<or> rbt_comp_lookup c M2 k = Some b"
    using lk by (auto simp: tplan_def tunion_lookup[OF c r1 r2] split: scls.splits option.splits)
  thus ?thesis using tlookup_entries[OF c r1] tlookup_entries[OF c r2] by blast
qed

lemma tplan_distinct:
  assumes c: "comparator c" and r1: "ord.is_rbt (lt_of_comp c) M1" and r2: "ord.is_rbt (lt_of_comp c) M2"
  shows "distinct (snd (tplan c op M1 d1 M2 d2))"
  using tkeys_distinct[OF c r1] tkeys_distinct[OF c r2]
    tkeys_distinct[OF c tunion_rbt[OF c r1 r2]] tkeys_distinct[OF c tinter_rbt[OF c r1 r2]]
  by (auto simp: tplan_def split: scls.splits)

lemma tplan_outside:
  assumes c: "comparator c" and r1: "ord.is_rbt (lt_of_comp c) M1" and r2: "ord.is_rbt (lt_of_comp c) M2"
    and v: "v \<notin> set (snd (tplan c op M1 d1 M2 d2))"
    and dres: "runs_set (tleaf c dres u) = ropS op (runs_set (tleaf c d1 u)) (runs_set (tleaf c d2 u))"
  shows "runs_set (tleaf c (case rbt_comp_lookup c (fst (tplan c op M1 d1 M2 d2)) v of
              Some b \<Rightarrow> b | None \<Rightarrow> dres) u) =
         ropS op (runs_set (tleaf c (tpick c M1 d1 v) u)) (runs_set (tleaf c (tpick c M2 d2 v) u))"
  using v
  by (cases "cls1 op d2"; cases "cls2 op d1")
     (auto simp: tplan_def tpick_def dres tkeys_lookup[OF c r1] tkeys_lookup[OF c r2]
        tkeys_lookup[OF c tunion_rbt[OF c r1 r2]] tkeys_lookup[OF c tinter_rbt[OF c r1 r2]]
        tunion_lookup[OF c r1 r2] tinter_lookup[OF c r1 r2]
        cls1_copy cls2_copy cls1_drop cls2_drop cls_copy2_drop1 cls_copy1_drop2 ropS_kappa_left ropS_kappa_right_copy2
        split: option.splits if_splits)

theorem tleaf_tsapply:
  "comparator c \<Longrightarrow> twf c T1 \<Longrightarrow> twf c T2 \<Longrightarrow>
     runs_set (tleaf c (tsapply c op T1 T2) u) = ropS op (runs_set (tleaf c T1 u)) (runs_set (tleaf c T2 u))"
proof (induct c op T1 T2 rule: tsapply.induct)
  case (1 c op T1 T2)
  note c = "1.prems"(1) and w1 = "1.prems"(2) and w2 = "1.prems"(3)
  show ?case
  proof (cases "tshort op T1 T2")
    case (Some R)
    have "tsapply c op T1 T2 = R" by (subst tsapply.simps) (simp add: Some)
    thus ?thesis using tshort_sound[OF Some] by simp
  next
    case None
    show ?thesis
    proof (cases "tboth_leaves T1 T2")
      case True
      have "tsapply c op T1 T2 = tleafop op T1 T2" by (subst tsapply.simps) (simp add: None True)
      thus ?thesis using True by (cases T1; cases T2) (auto simp: tboth_leaves_def tleafop_def)
    next
      case False
      let ?col = "tmincol T1 T2"
      let ?M1 = "fst (tsplit ?col T1)" and ?d1 = "snd (tsplit ?col T1)"
      let ?M2 = "fst (tsplit ?col T2)" and ?d2 = "snd (tsplit ?col T2)"
      let ?dres = "tsapply c op ?d1 ?d2"
      let ?P = "tplan c op ?M1 ?d1 ?M2 ?d2"
      let ?g = "\<lambda>k. tsapply c op (tpick c ?M1 ?d1 k) (tpick c ?M2 ?d2 k)"
      let ?vis = "map (\<lambda>k. (k, ?g k)) (snd ?P)"
      let ?R = "fold (tupd c ?dres) ?vis (fst ?P)"
      let ?L = "\<lambda>T. runs_set (tleaf c T u)"
      have eq: "tsapply c op T1 T2 = tnode c ?col ?dres (fst ?P) ?vis"
        by (subst tsapply.simps) (simp add: None False Let_def)
      have r1: "ord.is_rbt (lt_of_comp c) ?M1" and wd1: "twf c ?d1" using twf_tsplit[OF c w1] by blast+
      have r2: "ord.is_rbt (lt_of_comp c) ?M2" and wd2: "twf c ?d2" using twf_tsplit[OF c w2] by blast+
      have ihd: "?L ?dres = ropS op (?L ?d1) (?L ?d2)"
        by (rule "1.hyps"(1)[OF None False refl refl refl c wd1 wd2])
      have ihk: "?L (?g k) = ropS op (?L (tpick c ?M1 ?d1 k)) (?L (tpick c ?M2 ?d2 k))"
        if "k \<in> set (snd ?P)" for k
        by (rule "1.hyps"(2)[OF None False refl refl refl refl refl that c
              twf_tsplit(3)[OF c w1] twf_tsplit(3)[OF c w2]])
      have rb: "ord.is_rbt (lt_of_comp c) (fst ?P)"
        by (rule tplan_base_rbt[OF c r1 r2])
      have dv: "distinct (map fst ?vis)"
        by (simp add: comp_def tplan_distinct[OF c r1 r2])
      have lkR: "rbt_comp_lookup c ?R v =
          (case map_of ?vis v of Some x \<Rightarrow> if tdrop x ?dres then None else Some x
           | None \<Rightarrow> rbt_comp_lookup c (fst ?P) v)" for v
        using tupd_fold[OF c rb dv, of ?dres v] by blast
      have mv: "map_of ?vis v = (if v \<in> set (snd ?P) then Some (?g v) else None)" for v
        by (rule map_of_map_keys)
      show ?thesis
      proof (cases "?col < length u")
        case True
        let ?v = "u ! ?col"
        have t1: "?L T1 = ?L (tpick c ?M1 ?d1 ?v)" using tleaf_tsplit[of c T1 u ?col] True by simp
        have t2: "?L T2 = ?L (tpick c ?M2 ?d2 ?v)" using tleaf_tsplit[of c T2 u ?col] True by simp
        have res: "tleaf c (tsapply c op T1 T2) u =
            (case rbt_comp_lookup c ?R ?v of Some b \<Rightarrow> tleaf c b u | None \<Rightarrow> tleaf c ?dres u)"
          unfolding eq tleaf_tnode using True by simp
        show ?thesis
        proof (cases "?v \<in> set (snd ?P)")
          case True
          have "?L (tsapply c op T1 T2) = ?L (?g ?v)"
            using res lkR[of ?v] mv[of ?v] True by (auto split: if_splits dest: tdrop_eq)
          thus ?thesis using ihk[OF True] t1 t2 by simp
        next
          case False
          have "?L (tsapply c op T1 T2) =
                ?L (case rbt_comp_lookup c (fst ?P) ?v of Some b \<Rightarrow> b | None \<Rightarrow> ?dres)"
            using res lkR[of ?v] mv[of ?v] False by (simp split: option.splits)
          also have "\<dots> = ropS op (?L (tpick c ?M1 ?d1 ?v)) (?L (tpick c ?M2 ?d2 ?v))"
            by (rule tplan_outside[OF c r1 r2 False ihd])
          finally show ?thesis using t1 t2 by simp
        qed
      next
        case False
        have t1: "?L T1 = ?L ?d1" using tleaf_tsplit[of c T1 u ?col] False by simp
        have t2: "?L T2 = ?L ?d2" using tleaf_tsplit[of c T2 u ?col] False by simp
        have "tleaf c (tsapply c op T1 T2) u = tleaf c ?dres u"
          unfolding eq tleaf_tnode using False by simp
        thus ?thesis using ihd t1 t2 by simp
      qed
    qed
  qed
qed

lemma tshort_cases:
  "tshort op T1 T2 = Some R \<Longrightarrow> R = T1 \<or> R = T2 \<or> R = tfull \<or> R = tempty"
  by (cases op) (auto split: if_splits)

lemma twf_entries_tsplit:
  "twf c T \<Longrightarrow> p \<in> set (RBT_Impl.entries (fst (tsplit col T))) \<Longrightarrow> twf c (snd p)"
  by (cases T) (auto simp: tsplit_def split: if_splits)

theorem twf_tsapply: "comparator c \<Longrightarrow> twf c T1 \<Longrightarrow> twf c T2 \<Longrightarrow> twf c (tsapply c op T1 T2)"
proof (induct c op T1 T2 rule: tsapply.induct)
  case (1 c op T1 T2)
  note c = "1.prems"(1) and w1 = "1.prems"(2) and w2 = "1.prems"(3)
  show ?case
  proof (cases "tshort op T1 T2")
    case (Some R)
    have "tsapply c op T1 T2 = R" by (subst tsapply.simps) (simp add: Some)
    thus ?thesis using tshort_cases[OF Some] w1 w2 by (auto simp: tfull_def tempty_def)
  next
    case None
    show ?thesis
    proof (cases "tboth_leaves T1 T2")
      case True
      have "tsapply c op T1 T2 = tleafop op T1 T2" by (subst tsapply.simps) (simp add: None True)
      thus ?thesis using True by (cases T1; cases T2) (auto simp: tboth_leaves_def tleafop_def)
    next
      case False
      let ?col = "tmincol T1 T2"
      let ?M1 = "fst (tsplit ?col T1)" and ?d1 = "snd (tsplit ?col T1)"
      let ?M2 = "fst (tsplit ?col T2)" and ?d2 = "snd (tsplit ?col T2)"
      let ?dres = "tsapply c op ?d1 ?d2"
      let ?P = "tplan c op ?M1 ?d1 ?M2 ?d2"
      let ?g = "\<lambda>k. tsapply c op (tpick c ?M1 ?d1 k) (tpick c ?M2 ?d2 k)"
      let ?vis = "map (\<lambda>k. (k, ?g k)) (snd ?P)"
      let ?R = "fold (tupd c ?dres) ?vis (fst ?P)"
      have eq: "tsapply c op T1 T2 = tnode c ?col ?dres (fst ?P) ?vis"
        by (subst tsapply.simps) (simp add: None False Let_def)
      have r1: "ord.is_rbt (lt_of_comp c) ?M1" and wd1: "twf c ?d1" using twf_tsplit[OF c w1] by blast+
      have r2: "ord.is_rbt (lt_of_comp c) ?M2" and wd2: "twf c ?d2" using twf_tsplit[OF c w2] by blast+
      have wdres: "twf c ?dres" by (rule "1.hyps"(1)[OF None False refl refl refl c wd1 wd2])
      have wg: "twf c (?g k)" if "k \<in> set (snd ?P)" for k
        by (rule "1.hyps"(2)[OF None False refl refl refl refl refl that c
              twf_tsplit(3)[OF c w1] twf_tsplit(3)[OF c w2]])
      have rb: "ord.is_rbt (lt_of_comp c) (fst ?P)"
        by (rule tplan_base_rbt[OF c r1 r2])
      have dv: "distinct (map fst ?vis)"
        by (simp add: comp_def tplan_distinct[OF c r1 r2])
      have fR: "ord.is_rbt (lt_of_comp c) ?R \<and>
          rbt_comp_lookup c ?R k = (case map_of ?vis k of Some x \<Rightarrow> if tdrop x ?dres then None else Some x
           | None \<Rightarrow> rbt_comp_lookup c (fst ?P) k)" for k
        by (rule tupd_fold[OF c rb dv])
      have wbase: "twf c (snd p)" if pe: "p \<in> set (RBT_Impl.entries (fst ?P))" for p
      proof -
        obtain k b where pk: "p = (k, b)" by (cases p)
        have "(k, b) \<in> set (RBT_Impl.entries ?M1) \<or> (k, b) \<in> set (RBT_Impl.entries ?M2)"
          by (rule tplan_base_entries[OF c r1 r2 pe[unfolded pk]])
        thus ?thesis using twf_entries_tsplit[OF w1, of "(k, b)" ?col] twf_entries_tsplit[OF w2, of "(k, b)" ?col] pk
          by auto
      qed
      have went: "twf c (snd p)" if p: "p \<in> set (RBT_Impl.entries ?R)" for p
      proof -
        obtain k b where pk: "p = (k, b)" by (cases p)
        have "rbt_comp_lookup c ?R k = Some b" using tlookup_entries[OF c, of ?R k b] fR p pk by blast
        hence "(map_of ?vis k = Some b) \<or> (map_of ?vis k = None \<and> rbt_comp_lookup c (fst ?P) k = Some b)"
          using fR[of k] by (auto split: option.splits if_splits)
        thus ?thesis
        proof
          assume "map_of ?vis k = Some b"
          hence "k \<in> set (snd ?P)" "b = ?g k" using map_of_map_keys[of ?g "snd ?P" k] by (auto split: if_splits)
          thus ?thesis using wg pk by simp
        next
          assume "map_of ?vis k = None \<and> rbt_comp_lookup c (fst ?P) k = Some b"
          hence "(k, b) \<in> set (RBT_Impl.entries (fst ?P))" using tlookup_entries[OF c rb] by blast
          thus ?thesis using wbase pk by fastforce
        qed
      qed
      have "twf c (tnode c ?col ?dres (fst ?P) ?vis)"
        using fR wdres went by (auto simp: tnode_def split: rbt.splits)
      thus ?thesis using eq by simp
    qed
  qed
qed

subsection \<open>Order and reduction are preserved\<close>

lemma tupd_fold_entries:
  assumes c: "comparator c" and rb: "ord.is_rbt (lt_of_comp c) base" and dk: "distinct (map fst vis)"
    and p: "(k, b) \<in> set (RBT_Impl.entries (fold (tupd c z) vis base))"
  shows "(map_of vis k = Some b \<and> \<not> tdrop b z) \<or> (map_of vis k = None \<and> (k, b) \<in> set (RBT_Impl.entries base))"
proof -
  have f: "ord.is_rbt (lt_of_comp c) (fold (tupd c z) vis base) \<and>
      rbt_comp_lookup c (fold (tupd c z) vis base) k =
        (case map_of vis k of Some v \<Rightarrow> if tdrop v z then None else Some v | None \<Rightarrow> rbt_comp_lookup c base k)"
    by (rule tupd_fold[OF c rb dk])
  have "rbt_comp_lookup c (fold (tupd c z) vis base) k = Some b"
    using tlookup_entries[OF c, of "fold (tupd c z) vis base" k b] f p by blast
  thus ?thesis using f tlookup_entries[OF c rb, of k b] by (auto split: option.splits if_splits)
qed

function tord :: "nat \<Rightarrow> 'a tcdd \<Rightarrow> bool" where
  "tord lb (TLeaf r) = True"
| "tord lb (TNode col M d) = (lb \<le> col \<and> (\<forall>p \<in> set (RBT_Impl.entries M). tord (Suc col) (snd p)) \<and>
      tord (Suc col) d)"
  by pat_completeness auto
termination
  by (relation "measure (\<lambda>(lb, T). size T)") (auto dest: tcdd_entries_size)

lemma tord_mono: "tord lb T \<Longrightarrow> lb' \<le> lb \<Longrightarrow> tord lb' T"
  by (cases T) auto

lemma lookup_value_entry: "rbt_comp_lookup c M k = Some b \<Longrightarrow> \<exists>k'. (k', b) \<in> set (RBT_Impl.entries M)"
  by (induct M) (auto split: Comparator.order.splits)

definition ttop_ge :: "nat \<Rightarrow> 'a tcdd \<Rightarrow> bool" where
  "ttop_ge col T = (case T of TNode c' _ _ \<Rightarrow> col \<le> c' | TLeaf _ \<Rightarrow> True)"

lemma tmincol_ge: "ttop_ge (tmincol T1 T2) T1 \<and> ttop_ge (tmincol T1 T2) T2"
  by (cases T1; cases T2) (auto simp: tmincol_def ttop_ge_def)

lemma tmincol_lb: "\<not> tboth_leaves T1 T2 \<Longrightarrow> tord lb T1 \<Longrightarrow> tord lb T2 \<Longrightarrow> lb \<le> tmincol T1 T2"
  by (cases T1; cases T2) (auto simp: tmincol_def tboth_leaves_def)

lemma tord_tsplit:
  assumes o: "tord lb T" and g: "ttop_ge col T"
  shows "tord (Suc col) (snd (tsplit col T))"
    "\<forall>p \<in> set (RBT_Impl.entries (fst (tsplit col T))). tord (Suc col) (snd p)"
    "tord (Suc col) (tpick c (fst (tsplit col T)) (snd (tsplit col T)) k)"
proof -
  show a: "tord (Suc col) (snd (tsplit col T))"
    using o g by (cases T) (auto simp: tsplit_def ttop_ge_def)
  show b: "\<forall>p \<in> set (RBT_Impl.entries (fst (tsplit col T))). tord (Suc col) (snd p)"
    using o g by (cases T) (auto simp: tsplit_def ttop_ge_def)
  show "tord (Suc col) (tpick c (fst (tsplit col T)) (snd (tsplit col T)) k)"
  proof (cases "rbt_comp_lookup c (fst (tsplit col T)) k")
    case None thus ?thesis using a by (simp add: tpick_def)
  next
    case (Some b')
    then obtain k' where "(k', b') \<in> set (RBT_Impl.entries (fst (tsplit col T)))"
      using lookup_value_entry[of c "fst (tsplit col T)" k b'] by blast
    thus ?thesis using b Some by (fastforce simp: tpick_def)
  qed
qed

theorem tord_tsapply:
  "comparator c \<Longrightarrow> twf c T1 \<Longrightarrow> twf c T2 \<Longrightarrow> tord lb T1 \<Longrightarrow> tord lb T2 \<Longrightarrow>
     tord lb (tsapply c op T1 T2)"
proof (induct c op T1 T2 arbitrary: lb rule: tsapply.induct)
  case (1 c op T1 T2)
  note c = "1.prems"(1) and w1 = "1.prems"(2) and w2 = "1.prems"(3)
    and o1 = "1.prems"(4) and o2 = "1.prems"(5)
  show ?case
  proof (cases "tshort op T1 T2")
    case (Some R)
    have "tsapply c op T1 T2 = R" by (subst tsapply.simps) (simp add: Some)
    thus ?thesis using tshort_cases[OF Some] o1 o2 by (auto simp: tfull_def tempty_def)
  next
    case None
    show ?thesis
    proof (cases "tboth_leaves T1 T2")
      case True
      have "tsapply c op T1 T2 = tleafop op T1 T2" by (subst tsapply.simps) (simp add: None True)
      thus ?thesis using True by (cases T1; cases T2) (auto simp: tboth_leaves_def tleafop_def)
    next
      case False
      let ?col = "tmincol T1 T2"
      let ?M1 = "fst (tsplit ?col T1)" and ?d1 = "snd (tsplit ?col T1)"
      let ?M2 = "fst (tsplit ?col T2)" and ?d2 = "snd (tsplit ?col T2)"
      let ?dres = "tsapply c op ?d1 ?d2"
      let ?P = "tplan c op ?M1 ?d1 ?M2 ?d2"
      let ?g = "\<lambda>k. tsapply c op (tpick c ?M1 ?d1 k) (tpick c ?M2 ?d2 k)"
      let ?vis = "map (\<lambda>k. (k, ?g k)) (snd ?P)"
      let ?R = "fold (tupd c ?dres) ?vis (fst ?P)"
      have eq: "tsapply c op T1 T2 = tnode c ?col ?dres (fst ?P) ?vis"
        by (subst tsapply.simps) (simp add: None False Let_def)
      have r1: "ord.is_rbt (lt_of_comp c) ?M1" and wd1: "twf c ?d1" using twf_tsplit[OF c w1] by blast+
      have r2: "ord.is_rbt (lt_of_comp c) ?M2" and wd2: "twf c ?d2" using twf_tsplit[OF c w2] by blast+
      have lbc: "lb \<le> ?col" by (rule tmincol_lb[OF False o1 o2])
      have g1: "ttop_ge ?col T1" and g2: "ttop_ge ?col T2" using tmincol_ge by blast+
      note s1 = tord_tsplit[OF o1 g1] and s2 = tord_tsplit[OF o2 g2]
      have odres: "tord (Suc ?col) ?dres"
        by (rule "1.hyps"(1)[OF None False refl refl refl c wd1 wd2 s1(1) s2(1)])
      have og: "tord (Suc ?col) (?g k)" if "k \<in> set (snd ?P)" for k
        by (rule "1.hyps"(2)[OF None False refl refl refl refl refl that c
              twf_tsplit(3)[OF c w1] twf_tsplit(3)[OF c w2] s1(3) s2(3)])
      have rb: "ord.is_rbt (lt_of_comp c) (fst ?P)"
        by (rule tplan_base_rbt[OF c r1 r2])
      have dv: "distinct (map fst ?vis)"
        by (simp add: comp_def tplan_distinct[OF c r1 r2])
      have obase: "tord (Suc ?col) (snd p)" if pe: "p \<in> set (RBT_Impl.entries (fst ?P))" for p
      proof -
        obtain k b where pk: "p = (k, b)" by (cases p)
        have "(k, b) \<in> set (RBT_Impl.entries ?M1) \<or> (k, b) \<in> set (RBT_Impl.entries ?M2)"
          by (rule tplan_base_entries[OF c r1 r2 pe[unfolded pk]])
        thus ?thesis using s1(2) s2(2) pk by auto
      qed
      have oent: "tord (Suc ?col) (snd p)" if p: "p \<in> set (RBT_Impl.entries ?R)" for p
      proof -
        obtain k b where pk: "p = (k, b)" by (cases p)
        from tupd_fold_entries[OF c rb dv, of k b ?dres] p pk
        consider "map_of ?vis k = Some b" | "(k, b) \<in> set (RBT_Impl.entries (fst ?P))" by blast
        thus ?thesis
        proof cases
          case 1
          hence "k \<in> set (snd ?P)" "b = ?g k" using map_of_map_keys[of ?g "snd ?P" k] by (auto split: if_splits)
          thus ?thesis using og pk by simp
        next
          case 2 thus ?thesis using obase pk by fastforce
        qed
      qed
      have "tord lb (tnode c ?col ?dres (fst ?P) ?vis)"
        using lbc odres oent tord_mono[OF odres, of lb] by (auto simp: tnode_def split: rbt.splits)
      thus ?thesis using eq by simp
    qed
  qed
qed

function tred :: "'a tcdd \<Rightarrow> bool" where
  "tred (TLeaf r) = True"
| "tred (TNode col M d) = (M \<noteq> RBT_Impl.Empty \<and>
      (\<forall>p \<in> set (RBT_Impl.entries M). \<not> tdrop (snd p) d \<and> tred (snd p)) \<and> tred d)"
  by pat_completeness auto
termination
  by (relation "measure size") (auto dest: tcdd_entries_size)

lemma runs_null_eq: "runs_null r \<Longrightarrow> r = runs_empty"
  by transfer (auto simp: onull_def)

lemma runs_full_eq: "runs_full r \<Longrightarrow> r = runs_tail 0 runs_empty"
  by transfer (auto simp: otail_def)

lemma tisE_eq: "tisE T \<Longrightarrow> T = tempty"
  by (cases T) (auto simp: tisE_def tempty_def runs_null_eq)

lemma tisF_eq: "tisF T \<Longrightarrow> T = tfull"
  by (cases T) (auto simp: tisF_def tfull_def runs_full_eq)

lemma tisE_not_tisF: "tisE T \<Longrightarrow> \<not> tisF T"
  by (cases T) (auto simp: tisE_def tisF_def runs_null_iff dest: runs_full_set)

lemma tcopy1_short: "cls1 op d2 = SCopy \<Longrightarrow> tshort op d1 d2 = Some d1"
proof (cases op)
  case RUnion thus "cls1 op d2 = SCopy \<Longrightarrow> tshort op d1 d2 = Some d1"
    using tisE_eq[of d1] tisE_eq[of d2] by (auto split: if_splits)
next
  case RInter thus "cls1 op d2 = SCopy \<Longrightarrow> tshort op d1 d2 = Some d1"
    using tisE_eq[of d1] tisF_eq[of d1] tisF_eq[of d2] tisE_not_tisF[of d2] by (auto split: if_splits)
next
  case RMinus thus "cls1 op d2 = SCopy \<Longrightarrow> tshort op d1 d2 = Some d1"
    using tisE_eq[of d1] by (auto split: if_splits)
qed

lemma tcopy2_short: "cls2 op d1 = SCopy \<Longrightarrow> tshort op d1 d2 = Some d2"
proof (cases op)
  case RUnion thus "cls2 op d1 = SCopy \<Longrightarrow> tshort op d1 d2 = Some d2"
    by (auto split: if_splits)
next
  case RInter thus "cls2 op d1 = SCopy \<Longrightarrow> tshort op d1 d2 = Some d2"
    using tisE_eq[of d2] tisE_not_tisF[of d1] by (auto split: if_splits)
next
  case RMinus thus "cls2 op d1 = SCopy \<Longrightarrow> tshort op d1 d2 = Some d2"
    by (auto split: if_splits)
qed

lemma tcopy1_dres: "cls1 op d2 = SCopy \<Longrightarrow> tsapply c op d1 d2 = d1"
  by (subst tsapply.simps) (simp add: tcopy1_short)

lemma tcopy2_dres: "cls2 op d1 = SCopy \<Longrightarrow> tsapply c op d1 d2 = d2"
  by (subst tsapply.simps) (simp add: tcopy2_short)

lemma tplan_base_cls:
  "(fst (tplan c op M1 d1 M2 d2) = M1 \<and> cls1 op d2 = SCopy) \<or>
   (fst (tplan c op M1 d1 M2 d2) = M2 \<and> cls2 op d1 = SCopy) \<or>
   (fst (tplan c op M1 d1 M2 d2) = tunion c M1 M2 \<and> cls1 op d2 = SCopy \<and> cls2 op d1 = SCopy) \<or>
   fst (tplan c op M1 d1 M2 d2) = RBT_Impl.Empty"
  by (auto simp: tplan_def split: scls.splits)

lemma tred_tsplit_dflt: "tred T \<Longrightarrow> tred (snd (tsplit col T))"
  by (cases T) (auto simp: tsplit_def)

lemma tred_tsplit_entries:
  "tred T \<Longrightarrow> p \<in> set (RBT_Impl.entries (fst (tsplit col T))) \<Longrightarrow>
     \<not> tdrop (snd p) (snd (tsplit col T)) \<and> tred (snd p)"
  by (cases T) (auto simp: tsplit_def split: if_splits)

lemma tred_tsplit_pick: "tred T \<Longrightarrow> tred (tpick c (fst (tsplit col T)) (snd (tsplit col T)) k)"
proof (cases "rbt_comp_lookup c (fst (tsplit col T)) k")
  case None thus "tred T \<Longrightarrow> ?thesis" using tred_tsplit_dflt[of T col] by (simp add: tpick_def)
next
  case (Some b')
  then obtain k' where "(k', b') \<in> set (RBT_Impl.entries (fst (tsplit col T)))"
    using lookup_value_entry[of c "fst (tsplit col T)" k b'] by blast
  thus "tred T \<Longrightarrow> ?thesis" using tred_tsplit_entries[of T _ col] Some by (fastforce simp: tpick_def)
qed

theorem tred_tsapply:
  "comparator c \<Longrightarrow> twf c T1 \<Longrightarrow> twf c T2 \<Longrightarrow> tred T1 \<Longrightarrow> tred T2 \<Longrightarrow>
     tred (tsapply c op T1 T2)"
proof (induct c op T1 T2 rule: tsapply.induct)
  case (1 c op T1 T2)
  note c = "1.prems"(1) and w1 = "1.prems"(2) and w2 = "1.prems"(3)
    and e1 = "1.prems"(4) and e2 = "1.prems"(5)
  show ?case
  proof (cases "tshort op T1 T2")
    case (Some R)
    have "tsapply c op T1 T2 = R" by (subst tsapply.simps) (simp add: Some)
    thus ?thesis using tshort_cases[OF Some] e1 e2 by (auto simp: tfull_def tempty_def)
  next
    case None
    show ?thesis
    proof (cases "tboth_leaves T1 T2")
      case True
      have "tsapply c op T1 T2 = tleafop op T1 T2" by (subst tsapply.simps) (simp add: None True)
      thus ?thesis using True by (cases T1; cases T2) (auto simp: tboth_leaves_def tleafop_def)
    next
      case False
      let ?col = "tmincol T1 T2"
      let ?M1 = "fst (tsplit ?col T1)" and ?d1 = "snd (tsplit ?col T1)"
      let ?M2 = "fst (tsplit ?col T2)" and ?d2 = "snd (tsplit ?col T2)"
      let ?dres = "tsapply c op ?d1 ?d2"
      let ?P = "tplan c op ?M1 ?d1 ?M2 ?d2"
      let ?g = "\<lambda>k. tsapply c op (tpick c ?M1 ?d1 k) (tpick c ?M2 ?d2 k)"
      let ?vis = "map (\<lambda>k. (k, ?g k)) (snd ?P)"
      let ?R = "fold (tupd c ?dres) ?vis (fst ?P)"
      have eq: "tsapply c op T1 T2 = tnode c ?col ?dres (fst ?P) ?vis"
        by (subst tsapply.simps) (simp add: None False Let_def)
      have r1: "ord.is_rbt (lt_of_comp c) ?M1" and wd1: "twf c ?d1" using twf_tsplit[OF c w1] by blast+
      have r2: "ord.is_rbt (lt_of_comp c) ?M2" and wd2: "twf c ?d2" using twf_tsplit[OF c w2] by blast+
      have edres: "tred ?dres"
        by (rule "1.hyps"(1)[OF None False refl refl refl c wd1 wd2 tred_tsplit_dflt[OF e1] tred_tsplit_dflt[OF e2]])
      have eg: "tred (?g k)" if "k \<in> set (snd ?P)" for k
        by (rule "1.hyps"(2)[OF None False refl refl refl refl refl that c
              twf_tsplit(3)[OF c w1] twf_tsplit(3)[OF c w2] tred_tsplit_pick[OF e1] tred_tsplit_pick[OF e2]])
      have rb: "ord.is_rbt (lt_of_comp c) (fst ?P)"
        by (rule tplan_base_rbt[OF c r1 r2])
      have dv: "distinct (map fst ?vis)"
        by (simp add: comp_def tplan_distinct[OF c r1 r2])
      have ebase: "\<not> tdrop (snd p) ?dres \<and> tred (snd p)" if pe: "p \<in> set (RBT_Impl.entries (fst ?P))" for p
      proof -
        consider "fst ?P = ?M1" "cls1 op ?d2 = SCopy" | "fst ?P = ?M2" "cls2 op ?d1 = SCopy"
          | "fst ?P = tunion c ?M1 ?M2" "cls1 op ?d2 = SCopy" "cls2 op ?d1 = SCopy"
          | "fst ?P = RBT_Impl.Empty"
          using tplan_base_cls[of c op ?M1 ?d1 ?M2 ?d2] by blast
        thus ?thesis
        proof cases
          case 1
          hence "p \<in> set (RBT_Impl.entries ?M1)" using pe by simp
          thus ?thesis using tred_tsplit_entries[OF e1] tcopy1_dres[OF 1(2)] by simp
        next
          case 2
          hence "p \<in> set (RBT_Impl.entries ?M2)" using pe by simp
          thus ?thesis using tred_tsplit_entries[OF e2] tcopy2_dres[OF 2(2)] by simp
        next
          case 3
          obtain k b where pk: "p = (k, b)" by (cases p)
          have "(k, b) \<in> set (RBT_Impl.entries ?M1) \<or> (k, b) \<in> set (RBT_Impl.entries ?M2)"
            by (rule tplan_base_entries[OF c r1 r2 pe[unfolded pk]])
          moreover have q1: "?dres = ?d1" by (rule tcopy1_dres[OF 3(2)])
          moreover have q2: "?dres = ?d2" by (rule tcopy2_dres[OF 3(3)])
          ultimately show ?thesis
          proof (elim disjE)
            assume m: "(k, b) \<in> set (RBT_Impl.entries ?M1)"
            show ?thesis using tred_tsplit_entries[OF e1 m] q1 pk by simp
          next
            assume m: "(k, b) \<in> set (RBT_Impl.entries ?M2)"
            show ?thesis using tred_tsplit_entries[OF e2 m] q2 pk by simp
          qed
        next
          case 4 thus ?thesis using pe by simp
        qed
      qed
      have eent: "\<not> tdrop (snd p) ?dres \<and> tred (snd p)" if p: "p \<in> set (RBT_Impl.entries ?R)" for p
      proof -
        obtain k b where pk: "p = (k, b)" by (cases p)
        from tupd_fold_entries[OF c rb dv, of k b ?dres] p pk
        consider "map_of ?vis k = Some b" "\<not> tdrop b ?dres" | "(k, b) \<in> set (RBT_Impl.entries (fst ?P))" by blast
        thus ?thesis
        proof cases
          case 1
          hence "k \<in> set (snd ?P)" "b = ?g k" using map_of_map_keys[of ?g "snd ?P" k] by (auto split: if_splits)
          thus ?thesis using eg pk 1(2) by simp
        next
          case 2 thus ?thesis using ebase pk by fastforce
        qed
      qed
      have "tred (tnode c ?col ?dres (fst ?P) ?vis)"
        using edres eent by (auto simp: tnode_def split: rbt.splits)
      thus ?thesis using eq by simp
    qed
  qed
qed

subsection \<open>Shape of the converted diagram\<close>

lemma bulkload_is_rbt: "comparator c \<Longrightarrow> ord.is_rbt (lt_of_comp c) (rbt_comp_bulkload c xs)"
  by (simp add: rbt_comp_bulkload linorder.rbt_bulkload_is_rbt[OF comparator.linorder])

lemma bulkload_entries:
  "comparator c \<Longrightarrow> (k, b) \<in> set (RBT_Impl.entries (rbt_comp_bulkload c xs)) \<Longrightarrow> map_of xs k = Some b"
  using tlookup_entries[OF _ bulkload_is_rbt, of c xs k b] rbt_comp_lookup_bulkload[of c xs] by simp

lemma bulkload_nonempty: "comparator c \<Longrightarrow> xs \<noteq> [] \<Longrightarrow> rbt_comp_bulkload c xs \<noteq> RBT_Impl.Empty"
proof
  assume c: "comparator c" and ne: "xs \<noteq> []" and e: "rbt_comp_bulkload c xs = RBT_Impl.Empty"
  obtain k v ys where xs: "xs = (k, v) # ys" using ne by (cases xs) auto
  have "rbt_comp_lookup c (rbt_comp_bulkload c xs) k = Some v" by (simp add: rbt_comp_lookup_bulkload[OF c] xs)
  thus False using e by simp
qed

lemma tcdd_of_entry:
  assumes c: "comparator c"
    and p: "(k, b) \<in> set (RBT_Impl.entries (rbt_comp_bulkload c
              (filter (\<lambda>p. \<not> tdrop (snd p) z) (map (\<lambda>p. (fst p, g (snd p))) (AList.clearjunk bs)))))"
  shows "\<exists>b0. (k, b0) \<in> set (AList.clearjunk bs) \<and> b = g b0 \<and> \<not> tdrop (g b0) z"
proof -
  have "map_of (filter (\<lambda>p. \<not> tdrop (snd p) z) (map (\<lambda>p. (fst p, g (snd p))) (AList.clearjunk bs))) k = Some b"
    by (rule bulkload_entries[OF c p])
  hence "(k, b) \<in> set (filter (\<lambda>p. \<not> tdrop (snd p) z) (map (\<lambda>p. (fst p, g (snd p))) (AList.clearjunk bs)))"
    by (rule map_of_SomeD)
  thus ?thesis by auto
qed

theorem twf_tcdd_of: "comparator c \<Longrightarrow> twf c (tcdd_of c C)"
proof (induct c C rule: tcdd_of.induct)
  case (1 c r) thus ?case by simp
next
  case (2 c col bs d)
  let ?d' = "tcdd_of c d"
  let ?bs' = "filter (\<lambda>p. \<not> tdrop (snd p) ?d') (map (\<lambda>p. (fst p, tcdd_of c (snd p))) (AList.clearjunk bs))"
  have wd: "twf c ?d'" using 2 by simp
  have we: "twf c (snd p)" if pe: "p \<in> set (RBT_Impl.entries (rbt_comp_bulkload c ?bs'))" for p
  proof -
    obtain k b where pk: "p = (k, b)" by (cases p)
    obtain b0 where m: "(k, b0) \<in> set (AList.clearjunk bs)" "b = tcdd_of c b0"
      using tcdd_of_entry[OF "2.prems" pe[unfolded pk]] by blast
    have "twf c (tcdd_of c b0)" using "2.hyps"(2)[OF refl m(1)] "2.prems" by simp
    thus ?thesis using m pk by simp
  qed
  show ?case
  proof (cases "?bs' = []")
    case True thus ?thesis using wd by (simp add: Let_def)
  next
    case False thus ?thesis using wd we bulkload_is_rbt[OF "2.prems"] by (simp add: Let_def)
  qed
qed

theorem tord_tcdd_of: "comparator c \<Longrightarrow> cord lb C \<Longrightarrow> tord lb (tcdd_of c C)"
proof (induct c C arbitrary: lb rule: tcdd_of.induct)
  case (1 c r) thus ?case by simp
next
  case (2 c col bs d)
  let ?d' = "tcdd_of c d"
  let ?bs' = "filter (\<lambda>p. \<not> tdrop (snd p) ?d') (map (\<lambda>p. (fst p, tcdd_of c (snd p))) (AList.clearjunk bs))"
  have co: "lb \<le> col" "list_all (\<lambda>p. cord (Suc col) (snd p)) bs" "cord (Suc col) d" using "2.prems"(2) by simp_all
  have od: "tord (Suc col) ?d'" using "2.hyps"(1) "2.prems"(1) co(3) by simp
  have oe: "tord (Suc col) (snd p)" if pe: "p \<in> set (RBT_Impl.entries (rbt_comp_bulkload c ?bs'))" for p
  proof -
    obtain k b where pk: "p = (k, b)" by (cases p)
    obtain b0 where m: "(k, b0) \<in> set (AList.clearjunk bs)" "b = tcdd_of c b0"
      using tcdd_of_entry[OF "2.prems"(1) pe[unfolded pk]] by blast
    have "(k, b0) \<in> set bs" using clearjunk_subset[of bs] m(1) by blast
    hence "cord (Suc col) b0" using co(2) by (auto simp: list_all_iff)
    hence "tord (Suc col) (tcdd_of c b0)" using "2.hyps"(2)[OF refl m(1)] "2.prems"(1) by simp
    thus ?thesis using m pk by simp
  qed
  show ?case
  proof (cases "?bs' = []")
    case True thus ?thesis using tord_mono[OF od, of lb] co(1) by (simp add: Let_def)
  next
    case False thus ?thesis using co(1) od oe by (simp add: Let_def)
  qed
qed

theorem tred_tcdd_of: "comparator c \<Longrightarrow> tred (tcdd_of c C)"
proof (induct c C rule: tcdd_of.induct)
  case (1 c r) thus ?case by simp
next
  case (2 c col bs d)
  let ?d' = "tcdd_of c d"
  let ?bs' = "filter (\<lambda>p. \<not> tdrop (snd p) ?d') (map (\<lambda>p. (fst p, tcdd_of c (snd p))) (AList.clearjunk bs))"
  have rd: "tred ?d'" using 2 by simp
  have re: "\<not> tdrop (snd p) ?d' \<and> tred (snd p)" if pe: "p \<in> set (RBT_Impl.entries (rbt_comp_bulkload c ?bs'))" for p
  proof -
    obtain k b where pk: "p = (k, b)" by (cases p)
    obtain b0 where m: "(k, b0) \<in> set (AList.clearjunk bs)" "b = tcdd_of c b0" "\<not> tdrop (tcdd_of c b0) ?d'"
      using tcdd_of_entry[OF "2.prems" pe[unfolded pk]] by blast
    have "tred (tcdd_of c b0)" using "2.hyps"(2)[OF refl m(1)] "2.prems" by simp
    thus ?thesis using m pk by simp
  qed
  show ?case
  proof (cases "?bs' = []")
    case True thus ?thesis using rd by (simp add: Let_def)
  next
    case False
    have eq: "tcdd_of c (CNode col bs d) = TNode col (rbt_comp_bulkload c ?bs') ?d'"
      using False by (simp add: Let_def)
    have "tred (TNode col (rbt_comp_bulkload c ?bs') ?d')"
      unfolding tred.simps using bulkload_nonempty[OF "2.prems" False] re rd by blast
    thus ?thesis unfolding eq .
  qed
qed

subsection \<open>The code layer\<close>

text \<open>Code equations hold for EVERY value of their argument types, and the sparse apply is only
  correct on well-formed maps, so the executable carrier is a type of well-formed trees over the
  @{typ event_data} comparator.  Every producer is lifted, so the abstraction never appears in an
  ordinary code equation.\<close>

abbreviation ecomp :: "event_data comparator" where "ecomp \<equiv> comparator_event_data"

typedef etcdd = "{T :: event_data tcdd. twf ecomp T}"
  morphisms et_rep Abs_etcdd
  by (rule exI[of _ "TLeaf runs_empty"]) simp

setup_lifting type_definition_etcdd

lift_definition et_apply :: "rop \<Rightarrow> etcdd \<Rightarrow> etcdd \<Rightarrow> etcdd" is "tsapply ecomp"
  by (rule twf_tsapply[OF comparator_event_data])

lift_definition et_of :: "event_data cdd \<Rightarrow> etcdd" is "tcdd_of ecomp"
  by (rule twf_tcdd_of[OF comparator_event_data])

lift_definition et_isE :: "etcdd \<Rightarrow> bool" is tisE .

lift_definition PT :: "nat \<Rightarrow> etcdd \<Rightarrow> pclaim" is
  "\<lambda>n T. {(u, i). length u = n \<and> i \<in> runs_set (tleaf ecomp T u)}" .

lemma pcset_PT: "pcset (PT n T) = {(u, i). length u = n \<and> i \<in> runs_set (tleaf ecomp (et_rep T) u)}"
  by (simp add: PT.rep_eq)

lemma PT_et_of: "PT n (et_of C) = PC n C"
  by (simp add: pcset_inject[symmetric] pcset_PT et_of.rep_eq PC.rep_eq csem_def cmem_cleaf
      tleaf_tcdd_of[OF comparator_event_data])

lemma pcset_PT_union: "pcset (PT n (et_apply RUnion T1 T2)) = pcset (PT n T1) \<union> pcset (PT n T2)"
proof -
  have w1: "twf ecomp (et_rep T1)" and w2: "twf ecomp (et_rep T2)" using et_rep by auto
  show ?thesis
    by (auto simp: pcset_PT et_apply.rep_eq tleaf_tsapply[OF comparator_event_data w1 w2])
qed

lemma pcset_PT_minus: "pcset (PT n (et_apply RMinus T1 T2)) = pcset (PT n T1) - pcset (PT n T2)"
proof -
  have w1: "twf ecomp (et_rep T1)" and w2: "twf ecomp (et_rep T2)" using et_rep by auto
  show ?thesis
    by (auto simp: pcset_PT et_apply.rep_eq tleaf_tsapply[OF comparator_event_data w1 w2])
qed

lemma pcset_PT_isE: "et_isE T \<Longrightarrow> pcset (PT n T) = {}"
  by (auto simp: pcset_PT et_isE.rep_eq tisE_tleaf)

declare [[code drop: pc_empty pc_new pc_pre pc_union pc_minus]]

code_datatype PT

lemma pc_empty_code_tree [code]: "pc_empty = PT 0 (et_of (CLeaf runs_empty))"
  unfolding PT_et_of by (rule pc_empty_code)

lemma pc_union_code_tree [code]:
  "pc_union (PT n T1) (PT m T2) = (if n = m then PT n (et_apply RUnion T1 T2)
     else if et_isE T2 then PT n T1 else if et_isE T1 then PT m T2
     else Code.abort STR ''pc_union: arities differ'' (\<lambda>_. pc_union (PT n T1) (PT m T2)))"
  by (auto simp: pcset_inject[symmetric] pcset_PT_union pcset_PT_isE)

lemma pc_minus_code_tree [code]:
  "pc_minus (PT n T1) (PT m T2) = (if n = m then PT n (et_apply RMinus T1 T2) else PT n T1)"
  by (auto simp: pcset_inject[symmetric] pcset_PT_minus) (auto simp: pcset_PT)

lemma pc_pre_code_tree [code]:
  "pc_pre p ts (FCl F) = (if \<forall>t\<in>set ts. trm.is_Var t \<or> trm.is_Const t
     then PT (length (fv_ptra (PPred p ts)))
             (et_of (creorder (cpull ts (fv_ptra (PPred p ts)) (frestrict F p (length ts)))))
     else Code.abort STR ''pc_pre: argument neither variable nor constant'' (\<lambda>_. pc_pre p ts (FCl F)))"
  unfolding PT_et_of by (rule pc_pre_code_ord)

lemma pc_new_code_tree [code]:
  "pc_new p ts w i = (case Monitor.match ts w of None \<Rightarrow> pc_empty
     | Some f \<Rightarrow> PT (length (fv_ptra (PPred p ts)))
                  (et_of (cpath 0 (map (the \<circ> f) (fv_ptra (PPred p ts))) (runs_ins i (Suc i) runs_empty))))"
  unfolding PT_et_of by (rule pc_new_code)

end
