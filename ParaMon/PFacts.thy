theory PFacts
  imports PTcdd
begin

section \<open>Fact sets on balanced diagrams (wave W1, step 5)\<close>

text \<open>Admission keeps the settled facts and the present unsettled facts (decision D45) as FACT
  diagrams whose argument diagrams are well-formed trees: a predicate-name level and an arity
  level, each a list map with a default, above an @{typ etcdd}.  Unions, differences and
  intersections go through the sparse apply.  Input claims arrive as list fact diagrams and are
  converted; emitted claims are converted back.\<close>

subsection \<open>Reading a tree diagram back as a list diagram\<close>

function cdd_of_tc :: "'a tcdd \<Rightarrow> 'a cdd" where
  "cdd_of_tc (TLeaf r) = CLeaf r"
| "cdd_of_tc (TNode col M d) =
     CNode col (map (\<lambda>p. (fst p, cdd_of_tc (snd p))) (RBT_Impl.entries M)) (cdd_of_tc d)"
  by pat_completeness auto
termination
  by (relation "measure size") (auto dest: tcdd_entries_size)

lemma cleaf_cdd_of_tc:
  assumes c: "comparator c"
  shows "twf c T \<Longrightarrow> cleaf (cdd_of_tc T) u = tleaf c T u"
proof (induct T rule: cdd_of_tc.induct)
  case (1 r) thus ?case by simp
next
  case (2 col M d)
  have rb: "ord.is_rbt (lt_of_comp c) M" and wd: "twf c d"
    and we: "\<forall>p \<in> set (RBT_Impl.entries M). twf c (snd p)" using "2.prems" by simp_all
  have me: "map_of (RBT_Impl.entries M) = rbt_comp_lookup c M"
    using linorder.map_of_entries[OF comp_linorder[OF c], of M] ord.is_rbt_rbt_sorted[OF rb]
    by (simp add: rbt_comp_lookup[OF c])
  have lk: "map_of (map (\<lambda>p. (fst p, cdd_of_tc (snd p))) (RBT_Impl.entries M)) v =
            map_option cdd_of_tc (rbt_comp_lookup c M v)" for v
    by (simp add: map_of_map_snd me)
  have ihd: "cleaf (cdd_of_tc d) u = tleaf c d u" by (rule "2.hyps"(2)[OF wd])
  show ?case
  proof (cases "col < length u")
    case True
    show ?thesis
    proof (cases "rbt_comp_lookup c M (u ! col)")
      case None thus ?thesis using True lk ihd by simp
    next
      case (Some b)
      hence m: "(u ! col, b) \<in> set (RBT_Impl.entries M)" using me map_of_SomeD by metis
      have "twf c b" using we m by auto
      hence "cleaf (cdd_of_tc b) u = tleaf c b u" using "2.hyps"(1)[OF m] by simp
      thus ?thesis using True lk Some by simp
    qed
  next
    case False thus ?thesis using ihd by simp
  qed
qed

subsection \<open>Fact diagrams with tree leaves\<close>

type_synonym etacdd = "(nat \<times> etcdd) list \<times> etcdd"
type_synonym etfcdd = "(Formula.name \<times> etacdd) list \<times> etacdd"

definition etalook :: "etacdd \<Rightarrow> nat \<Rightarrow> etcdd" where
  "etalook A m = (case map_of (fst A) m of Some T \<Rightarrow> T | None \<Rightarrow> snd A)"

definition etflook :: "etfcdd \<Rightarrow> Formula.name \<Rightarrow> etacdd" where
  "etflook F p = (case map_of (fst F) p of Some A \<Rightarrow> A | None \<Rightarrow> snd F)"

definition etrestrict :: "etfcdd \<Rightarrow> Formula.name \<Rightarrow> nat \<Rightarrow> etcdd" where
  "etrestrict F p m = etalook (etflook F p) m"

definition etleaf :: "etcdd \<Rightarrow> event_data list \<Rightarrow> runs" where
  "etleaf T u = tleaf ecomp (et_rep T) u"

definition etfmem :: "etfcdd \<Rightarrow> Formula.name \<Rightarrow> event_data list \<Rightarrow> nat \<Rightarrow> bool" where
  "etfmem F p w i = runs_mem i (etleaf (etrestrict F p (length w)) w)"

definition etfsem :: "etfcdd \<Rightarrow> ((Formula.name \<times> event_data list) \<times> nat) set" where
  "etfsem F = {((p, w), i). etfmem F p w i}"

lemma etfmem_iff: "etfmem F p w i \<longleftrightarrow> i \<in> runs_set (etleaf (etrestrict F p (length w)) w)"
  by (simp add: etfmem_def runs_mem_iff)

lemma etfsem_mem: "((p, w), i) \<in> etfsem F \<longleftrightarrow> etfmem F p w i"
  by (simp add: etfsem_def)

lemma etleaf_apply:
  "runs_set (etleaf (et_apply op T1 T2) u) = ropS op (runs_set (etleaf T1 u)) (runs_set (etleaf T2 u))"
proof -
  have w1: "twf ecomp (et_rep T1)" and w2: "twf ecomp (et_rep T2)" using et_rep by auto
  show ?thesis by (simp add: etleaf_def et_apply.rep_eq tleaf_tsapply[OF comparator_event_data w1 w2])
qed

subsection \<open>Combination, leafwise through the sparse apply\<close>

text \<open>A combination keeps a key only while its entry differs from the default (refinement R4,
  decision W1-Q5): an arity entry that is the same leaf as the arity default, and a name entry
  with no arity entries left whose default is the same leaf as the name default, are dropped.
  The tests are constant-time leaf comparisons, so keys of settled or emptied predicates do not
  accumulate.\<close>

definition et_same :: "etcdd \<Rightarrow> etcdd \<Rightarrow> bool" where
  "et_same T U = tdrop (et_rep T) (et_rep U)"

lemma et_same_eq: "et_same T U \<Longrightarrow> T = U"
  by (simp add: et_same_def et_rep_inject[symmetric] tdrop_eq)

definition eta_same :: "etacdd \<Rightarrow> etacdd \<Rightarrow> bool" where
  "eta_same A B = (fst A = [] \<and> fst B = [] \<and> et_same (snd A) (snd B))"

lemma eta_same_eq: "eta_same A B \<Longrightarrow> A = B"
  by (cases A; cases B) (auto simp: eta_same_def dest: et_same_eq)

definition etacomb :: "rop \<Rightarrow> etacdd \<Rightarrow> etacdd \<Rightarrow> etacdd" where
  "etacomb op A1 A2 = (let d = et_apply op (snd A1) (snd A2) in
     (filter (\<lambda>p. \<not> et_same (snd p) d)
        (map (\<lambda>m. (m, et_apply op (etalook A1 m) (etalook A2 m)))
          (remdups (map fst (fst A1) @ map fst (fst A2)))), d))"

definition etfcomb :: "rop \<Rightarrow> etfcdd \<Rightarrow> etfcdd \<Rightarrow> etfcdd" where
  "etfcomb op F1 F2 = (let d = etacomb op (snd F1) (snd F2) in
     (filter (\<lambda>p. \<not> eta_same (snd p) d)
        (map (\<lambda>p. (p, etacomb op (etflook F1 p) (etflook F2 p)))
          (remdups (map fst (fst F1) @ map fst (fst F2)))), d))"

lemma map_of_pruned:
  "distinct ks \<Longrightarrow> map_of (filter (\<lambda>p. \<not> S (snd p) d) (map (\<lambda>k. (k, g k)) ks)) v =
     (if v \<in> set ks \<and> \<not> S (g v) d then Some (g v) else None)"
  using map_of_filter_P[of "map (\<lambda>k. (k, g k)) ks" "\<lambda>x. \<not> S x d" v]
  by (simp add: comp_def map_of_map_keys)

lemma etalook_comb: "etalook (etacomb op A1 A2) m = et_apply op (etalook A1 m) (etalook A2 m)"
proof -
  let ?ks = "remdups (map fst (fst A1) @ map fst (fst A2))"
  let ?d = "et_apply op (snd A1) (snd A2)"
  let ?g = "\<lambda>m. et_apply op (etalook A1 m) (etalook A2 m)"
  have lk: "etalook (etacomb op A1 A2) m = (if m \<in> set ?ks \<and> \<not> et_same (?g m) ?d then ?g m else ?d)"
    using map_of_pruned[of ?ks et_same ?d ?g m] by (simp add: etacomb_def etalook_def Let_def)
  show ?thesis
  proof (cases "m \<in> set ?ks")
    case True thus ?thesis using lk et_same_eq[of "?g m" ?d] by auto
  next
    case False
    hence "map_of (fst A1) m = None" "map_of (fst A2) m = None" by (auto simp: map_of_eq_None_iff)
    thus ?thesis using lk False by (simp add: etalook_def)
  qed
qed

lemma etflook_comb: "etflook (etfcomb op F1 F2) p = etacomb op (etflook F1 p) (etflook F2 p)"
proof -
  let ?ks = "remdups (map fst (fst F1) @ map fst (fst F2))"
  let ?d = "etacomb op (snd F1) (snd F2)"
  let ?g = "\<lambda>p. etacomb op (etflook F1 p) (etflook F2 p)"
  have lk: "etflook (etfcomb op F1 F2) p = (if p \<in> set ?ks \<and> \<not> eta_same (?g p) ?d then ?g p else ?d)"
    using map_of_pruned[of ?ks eta_same ?d ?g p] by (simp add: etfcomb_def etflook_def Let_def)
  show ?thesis
  proof (cases "p \<in> set ?ks")
    case True thus ?thesis using lk eta_same_eq[of "?g p" ?d] by auto
  next
    case False
    hence "map_of (fst F1) p = None" "map_of (fst F2) p = None" by (auto simp: map_of_eq_None_iff)
    thus ?thesis using lk False by (simp add: etflook_def)
  qed
qed

lemma etrestrict_comb: "etrestrict (etfcomb op F1 F2) p m = et_apply op (etrestrict F1 p m) (etrestrict F2 p m)"
  by (simp add: etrestrict_def etflook_comb etalook_comb)

lemma etfsem_union: "etfsem (etfcomb RUnion F1 F2) = etfsem F1 \<union> etfsem F2"
  by (auto simp: etfsem_def etfmem_iff etrestrict_comb etleaf_apply)

lemma etfsem_minus: "etfsem (etfcomb RMinus F1 F2) = etfsem F1 - etfsem F2"
  by (auto simp: etfsem_def etfmem_iff etrestrict_comb etleaf_apply)

lemma etfsem_inter: "etfsem (etfcomb RInter F1 F2) = etfsem F1 \<inter> etfsem F2"
  by (auto simp: etfsem_def etfmem_iff etrestrict_comb etleaf_apply)

subsection \<open>Conversions from and to list fact diagrams\<close>

definition etaof :: "event_data acdd \<Rightarrow> etacdd" where
  "etaof A = (map (\<lambda>p. (fst p, et_of (snd p))) (fst A), et_of (snd A))"

definition etfof :: "event_data fcdd \<Rightarrow> etfcdd" where
  "etfof F = (map (\<lambda>p. (fst p, etaof (snd p))) (fst F), etaof (snd F))"

lemma etflook_etfof: "etflook (etfof F) p = etaof (flook F p)"
  by (simp add: etflook_def etfof_def flook_def map_of_map_snd split: option.split)

lemma etalook_etaof: "etalook (etaof A) m = et_of (alook A m)"
  by (simp add: etalook_def etaof_def alook_def map_of_map_snd split: option.split)

lemma etrestrict_etfof: "etrestrict (etfof F) p m = et_of (frestrict F p m)"
  by (simp add: etrestrict_def frestrict_def etflook_etfof etalook_etaof)

lemma etleaf_et_of: "etleaf (et_of C) u = cleaf C u"
  by (simp add: etleaf_def et_of.rep_eq tleaf_tcdd_of[OF comparator_event_data])

lemma etfsem_etfof: "etfsem (etfof F) = fsem F"
  by (auto simp: etfsem_def etfmem_iff etrestrict_etfof etleaf_et_of fsem_def cmem_cleaf)

definition acdd_of_et :: "etacdd \<Rightarrow> event_data acdd" where
  "acdd_of_et A = (map (\<lambda>p. (fst p, cdd_of_tc (et_rep (snd p)))) (fst A), cdd_of_tc (et_rep (snd A)))"

definition fcdd_of_et :: "etfcdd \<Rightarrow> event_data fcdd" where
  "fcdd_of_et F = (map (\<lambda>p. (fst p, acdd_of_et (snd p))) (fst F), acdd_of_et (snd F))"

lemma flook_fcdd_of_et: "flook (fcdd_of_et F) p = acdd_of_et (etflook F p)"
  by (simp add: etflook_def fcdd_of_et_def flook_def map_of_map_snd split: option.split)

lemma alook_acdd_of_et: "alook (acdd_of_et A) m = cdd_of_tc (et_rep (etalook A m))"
  by (simp add: etalook_def acdd_of_et_def alook_def map_of_map_snd[where g = "\<lambda>x. cdd_of_tc (et_rep x)"]
      split: option.split)

lemma frestrict_fcdd_of_et: "frestrict (fcdd_of_et F) p m = cdd_of_tc (et_rep (etrestrict F p m))"
  by (simp add: etrestrict_def frestrict_def flook_fcdd_of_et alook_acdd_of_et)

lemma cleaf_cdd_of_et: "cleaf (cdd_of_tc (et_rep T)) u = etleaf T u"
  using cleaf_cdd_of_tc[OF comparator_event_data, of "et_rep T" u] et_rep[of T] by (simp add: etleaf_def)

lemma fsem_fcdd_of_et: "fsem (fcdd_of_et F) = etfsem F"
  by (auto simp: fsem_def cmem_cleaf frestrict_fcdd_of_et cleaf_cdd_of_et etfsem_def etfmem_iff)

subsection \<open>Empty set, single facts, a sound emptiness test\<close>

definition et_empty :: etcdd where "et_empty = et_of (CLeaf runs_empty)"

definition etf_empty :: etfcdd where "etf_empty = ([], ([], et_empty))"

definition etf_single :: "Formula.name \<Rightarrow> event_data list \<Rightarrow> nat \<Rightarrow> etfcdd" where
  "etf_single p w i = ([(p, ([(length w, et_of (cpath 0 w (runs_ins i (Suc i) runs_empty)))], et_empty))],
                       ([], et_empty))"

lemma etleaf_empty [simp]: "runs_set (etleaf et_empty u) = {}"
  by (simp add: et_empty_def etleaf_et_of)

lemma etfsem_empty [simp]: "etfsem etf_empty = {}"
  by (simp add: etfsem_def etfmem_iff etf_empty_def etrestrict_def etflook_def etalook_def)

lemma etfsem_single: "etfsem (etf_single p w i) = {((p, w), i)}"
proof -
  have "etfmem (etf_single p w i) q v j \<longleftrightarrow> q = p \<and> v = w \<and> j = i" for q v j
  proof (cases "q = p \<and> length v = length w")
    case True
    have r: "etrestrict (etf_single p w i) p (length w) = et_of (cpath 0 w (runs_ins i (Suc i) runs_empty))"
      by (simp add: etrestrict_def etflook_def etalook_def etf_single_def)
    have "cmem (cpath 0 w (runs_ins i (Suc i) runs_empty)) v j \<longleftrightarrow> v = w \<and> j = i"
      using cmem_cpath[of v 0 w "runs_ins i (Suc i) runs_empty" j] True by auto
    thus ?thesis using True by (simp add: etfmem_iff r etleaf_et_of cmem_cleaf)
  next
    case False
    have "etrestrict (etf_single p w i) q (length v) = et_empty"
      using False by (auto simp: etrestrict_def etflook_def etalook_def etf_single_def)
    thus ?thesis using False by (auto simp: etfmem_iff)
  qed
  thus ?thesis by (auto simp: etfsem_def)
qed

definition eta_isE :: "etacdd \<Rightarrow> bool" where
  "eta_isE A = (list_all (\<lambda>p. et_isE (snd p)) (fst A) \<and> et_isE (snd A))"

definition etf_isE :: "etfcdd \<Rightarrow> bool" where
  "etf_isE F = (list_all (\<lambda>p. eta_isE (snd p)) (fst F) \<and> eta_isE (snd F))"

lemma etleaf_isE: "et_isE T \<Longrightarrow> runs_set (etleaf T u) = {}"
  by (simp add: etleaf_def et_isE.rep_eq tisE_tleaf)

lemma etalook_isE: "eta_isE A \<Longrightarrow> et_isE (etalook A m)"
proof (cases "map_of (fst A) m")
  case (Some T)
  hence "(m, T) \<in> set (fst A)" by (rule map_of_SomeD)
  thus "eta_isE A \<Longrightarrow> et_isE (etalook A m)" using Some by (auto simp: eta_isE_def etalook_def list_all_iff)
qed (simp add: eta_isE_def etalook_def)

lemma etflook_isE: "etf_isE F \<Longrightarrow> eta_isE (etflook F p)"
proof (cases "map_of (fst F) p")
  case (Some A)
  hence "(p, A) \<in> set (fst F)" by (rule map_of_SomeD)
  thus "etf_isE F \<Longrightarrow> eta_isE (etflook F p)" using Some by (auto simp: etf_isE_def etflook_def list_all_iff)
qed (simp add: etf_isE_def etflook_def)

lemma etf_isE_sound: "etf_isE F \<Longrightarrow> etfsem F = {}"
  by (auto simp: etfsem_def etfmem_iff etrestrict_def etleaf_isE[OF etalook_isE[OF etflook_isE]])

end
