theory PCddCanon
  imports PCdd "HOL-Library.AList"
begin

section \<open>The ordered, reduced form (wave W1, step 4e)\<close>

text \<open>First refinement of the grafting baseline (decision W1-Q1, plain encoding).  A diagram
  is ORDERED when its columns strictly increase along every path, and REDUCED when every node
  has at least one branch, distinct keys, and no branch structurally equal to its default.
  The ordered apply tests the smaller of the two top columns and recurses on the cofactors.  For
  every tuple it reaches the same pair of leaves as grafting, with no precondition; on ordered
  inputs its output is ordered, and its output is always reduced.\<close>

subsection \<open>Shape predicates\<close>

function cord :: "nat \<Rightarrow> 'a cdd \<Rightarrow> bool" where
  "cord lb (CLeaf r) = True"
| "cord lb (CNode c bs d) = (lb \<le> c \<and> list_all (\<lambda>p. cord (Suc c) (snd p)) bs \<and> cord (Suc c) d)"
  by pat_completeness auto
termination
  by (relation "measure (\<lambda>(lb, C). size C)") (auto dest: cdd_mem_size)

lemma cord_mono: "cord lb C \<Longrightarrow> lb' \<le> lb \<Longrightarrow> cord lb' C"
  by (cases C) auto

function cred :: "'a cdd \<Rightarrow> bool" where
  "cred (CLeaf r) = True"
| "cred (CNode c bs d) = (bs \<noteq> [] \<and> distinct (map fst bs) \<and>
      list_all (\<lambda>p. snd p \<noteq> d \<and> cred (snd p)) bs \<and> cred d)"
  by pat_completeness auto
termination
  by (relation "measure size") (auto dest: cdd_mem_size)

subsection \<open>The reducing node constructor\<close>

definition mknode :: "nat \<Rightarrow> ('a \<times> 'a cdd) list \<Rightarrow> 'a cdd \<Rightarrow> 'a cdd" where
  "mknode c bs d = (let bs' = filter (\<lambda>p. snd p \<noteq> d) (AList.clearjunk bs)
                    in if bs' = [] then d else CNode c bs' d)"

lemma map_of_filter_snd:
  "distinct (map fst xs) \<Longrightarrow> map_of (filter (\<lambda>p. snd p \<noteq> d) xs) k =
     (case map_of xs k of Some b \<Rightarrow> if b = d then None else Some b | None \<Rightarrow> None)"
  by (induct xs) (auto simp: map_of_eq_None_iff)

lemma clearjunk_subset: "set (AList.clearjunk al) \<subseteq> set al"
  by (induct al rule: AList.clearjunk.induct) (auto simp: AList.delete_eq)

lemma cleaf_mknode: "cleaf (mknode c bs d) u = cleaf (CNode c bs d) u"
proof -
  let ?bs' = "filter (\<lambda>p. snd p \<noteq> d) (AList.clearjunk bs)"
  have m: "map_of ?bs' k = (case map_of bs k of Some b \<Rightarrow> if b = d then None else Some b | None \<Rightarrow> None)" for k
    using map_of_filter_snd[OF AList.distinct_clearjunk, of d bs k] by (simp add: AList.map_of_clearjunk)
  show ?thesis
  proof (cases "?bs' = []")
    case True
    hence "map_of bs k = None \<or> map_of bs k = Some d" for k
      using m[of k] by (auto split: option.splits if_splits)
    thus ?thesis using True by (auto simp: mknode_def split: option.splits) (metis option.distinct(1) option.inject)+
  next
    case False
    thus ?thesis using m by (auto simp: mknode_def Let_def split: option.splits if_splits)
  qed
qed

lemma cord_mknode:
  assumes "lb \<le> c" "list_all (\<lambda>p. cord (Suc c) (snd p)) bs" "cord (Suc c) d"
  shows "cord lb (mknode c bs d)"
proof -
  have "\<forall>p \<in> set (AList.clearjunk bs). cord (Suc c) (snd p)"
    using assms(2) clearjunk_subset[of bs] by (auto simp: list_all_iff)
  thus ?thesis using assms by (auto simp: mknode_def Let_def list_all_iff intro: cord_mono)
qed

lemma cred_mknode:
  assumes "list_all (\<lambda>p. cred (snd p)) bs" "cred d"
  shows "cred (mknode c bs d)"
proof -
  have "\<forall>p \<in> set (AList.clearjunk bs). cred (snd p)"
    using assms(1) clearjunk_subset[of bs] by (auto simp: list_all_iff)
  thus ?thesis using assms by (auto simp: mknode_def Let_def list_all_iff distinct_map_filter)
qed

subsection \<open>The ordered apply\<close>

definition cpick :: "('a \<times> 'a cdd) list \<Rightarrow> 'a cdd \<Rightarrow> 'a \<Rightarrow> 'a cdd" where
  "cpick bs d k = (case map_of bs k of Some b \<Rightarrow> b | None \<Rightarrow> d)"

lemma cpick_size: "size (cpick bs d k) < Suc (size_list (size_prod (\<lambda>x. 0) size) bs + size d)"
  by (auto simp: cpick_def dest: cdd_map_of_size split: option.splits)

lemma cleaf_cpick: "c < length u \<Longrightarrow> cleaf (CNode c bs d) u = cleaf (cpick bs d (u ! c)) u"
  by (simp add: cpick_def split: option.splits)

lemma cpick_pair_size:
  "size (cpick bs1 d1 k) + size (cpick bs2 d2 k) <
     Suc (Suc (size_list (size_prod (\<lambda>x. 0) size) bs1 + size d1 +
               (size_list (size_prod (\<lambda>x. 0) size) bs2 + size d2)))"
  using cpick_size[of bs1 d1 k] cpick_size[of bs2 d2 k] by linarith

function oapply :: "(runs \<Rightarrow> runs \<Rightarrow> runs) \<Rightarrow> 'a cdd \<Rightarrow> 'a cdd \<Rightarrow> 'a cdd" where
  "oapply f (CLeaf r1) (CLeaf r2) = CLeaf (f r1 r2)"
| "oapply f (CNode c bs d) (CLeaf r) =
     mknode c (map (\<lambda>p. (fst p, oapply f (snd p) (CLeaf r))) bs) (oapply f d (CLeaf r))"
| "oapply f (CLeaf r) (CNode c bs d) =
     mknode c (map (\<lambda>p. (fst p, oapply f (CLeaf r) (snd p))) bs) (oapply f (CLeaf r) d)"
| "oapply f (CNode c1 bs1 d1) (CNode c2 bs2 d2) =
     (if c1 = c2 then
        mknode c1 (map (\<lambda>k. (k, oapply f (cpick bs1 d1 k) (cpick bs2 d2 k)))
                       (remdups (map fst bs1 @ map fst bs2)))
                  (oapply f d1 d2)
      else if c1 < c2 then
        mknode c1 (map (\<lambda>p. (fst p, oapply f (snd p) (CNode c2 bs2 d2))) bs1)
                  (oapply f d1 (CNode c2 bs2 d2))
      else
        mknode c2 (map (\<lambda>p. (fst p, oapply f (CNode c1 bs1 d1) (snd p))) bs2)
                  (oapply f (CNode c1 bs1 d1) d2))"
  by pat_completeness auto
termination
  by (relation "measure (\<lambda>(f, C1, C2). size C1 + size C2)")
     (auto dest: cdd_mem_size intro: cpick_pair_size)

lemma map_of_map_keys: "map_of (map (\<lambda>k. (k, g k)) ks) v = (if v \<in> set ks then Some (g v) else None)"
  by (induct ks) auto

theorem cleaf_oapply: "cleaf (oapply f C1 C2) u = f (cleaf C1 u) (cleaf C2 u)"
proof (induct f C1 C2 rule: oapply.induct)
  case (1 f r1 r2) thus ?case by simp
next
  case (2 f c bs d r)
  show ?case
  proof (cases "c < length u")
    case True
    show ?thesis
    proof (cases "map_of bs (u ! c)")
      case None thus ?thesis using True 2
        by (simp add: cleaf_mknode map_of_map_snd[where g="\<lambda>x. oapply f x (CLeaf r)"])
    next
      case (Some b)
      hence "(u ! c, b) \<in> set bs" by (rule map_of_SomeD)
      thus ?thesis using True Some 2(1)[of "(u ! c, b)"]
        by (simp add: cleaf_mknode map_of_map_snd[where g="\<lambda>x. oapply f x (CLeaf r)"])
    qed
  next
    case False thus ?thesis using 2 by (simp add: cleaf_mknode)
  qed
next
  case (3 f r c bs d)
  show ?case
  proof (cases "c < length u")
    case True
    show ?thesis
    proof (cases "map_of bs (u ! c)")
      case None thus ?thesis using True 3 by (simp add: cleaf_mknode map_of_map_snd)
    next
      case (Some b)
      hence "(u ! c, b) \<in> set bs" by (rule map_of_SomeD)
      thus ?thesis using True Some 3(1)[of "(u ! c, b)"] by (simp add: cleaf_mknode map_of_map_snd)
    qed
  next
    case False thus ?thesis using 3 by (simp add: cleaf_mknode)
  qed
next
  case (4 f c1 bs1 d1 c2 bs2 d2)
  note ih = "4.hyps"
  let ?C1 = "CNode c1 bs1 d1" and ?C2 = "CNode c2 bs2 d2"
  consider (eq) "c1 = c2" | (lt) "c1 \<noteq> c2" "c1 < c2" | (gt) "c1 \<noteq> c2" "\<not> c1 < c2" by blast
  thus ?case
  proof cases
    case eq
    let ?ks = "remdups (map fst bs1 @ map fst bs2)"
    show ?thesis
    proof (cases "c1 < length u")
      case True
      let ?v = "u ! c1"
      have l1: "cleaf ?C1 u = cleaf (cpick bs1 d1 ?v) u" by (rule cleaf_cpick[OF True])
      have l2: "cleaf ?C2 u = cleaf (cpick bs2 d2 ?v) u" using cleaf_cpick[of c2 u bs2 d2] True eq by simp
      show ?thesis
      proof (cases "?v \<in> set ?ks")
        case True
        thus ?thesis using \<open>c1 < length u\<close> eq l1 l2 ih(1)[OF eq True]
          by (simp add: cleaf_mknode map_of_map_keys)
      next
        case False
        hence n1: "map_of bs1 ?v = None" and n2: "map_of bs2 ?v = None"
          by (auto simp: map_of_eq_None_iff)
        thus ?thesis using \<open>c1 < length u\<close> eq ih(2)[OF eq] False
          by (simp add: cleaf_mknode map_of_map_keys)
      qed
    next
      case False
      thus ?thesis using eq ih(2)[OF eq] by (simp add: cleaf_mknode)
    qed
  next
    case lt
    show ?thesis
    proof (cases "c1 < length u")
      case True
      show ?thesis
      proof (cases "map_of bs1 (u ! c1)")
        case None thus ?thesis using True lt ih(4)[OF lt]
          by (simp add: cleaf_mknode map_of_map_snd[where g="\<lambda>x. oapply f x ?C2"])
      next
        case (Some b)
        hence m: "(u ! c1, b) \<in> set bs1" by (rule map_of_SomeD)
        show ?thesis using True Some lt ih(3)[OF lt m]
          by (simp add: cleaf_mknode map_of_map_snd[where g="\<lambda>x. oapply f x ?C2"])
      qed
    next
      case False thus ?thesis using lt ih(4)[OF lt] by (simp add: cleaf_mknode)
    qed
  next
    case gt
    show ?thesis
    proof (cases "c2 < length u")
      case True
      show ?thesis
      proof (cases "map_of bs2 (u ! c2)")
        case None thus ?thesis using True gt ih(6)[OF gt] by (simp add: cleaf_mknode map_of_map_snd)
      next
        case (Some b)
        hence m: "(u ! c2, b) \<in> set bs2" by (rule map_of_SomeD)
        show ?thesis using True Some gt ih(5)[OF gt m] by (simp add: cleaf_mknode map_of_map_snd)
      qed
    next
      case False thus ?thesis using gt ih(6)[OF gt] by (simp add: cleaf_mknode)
    qed
  qed
qed

lemma cord_cpick:
  assumes "list_all (\<lambda>p. cord lb (snd p)) bs" and "cord lb d"
  shows "cord lb (cpick bs d k)"
proof (cases "map_of bs k")
  case None thus ?thesis using assms(2) by (simp add: cpick_def)
next
  case (Some b)
  hence "(k, b) \<in> set bs" by (rule map_of_SomeD)
  thus ?thesis using assms(1) Some by (auto simp: cpick_def list_all_iff)
qed

lemma cord_Node_lower: "cord lb (CNode c bs d) \<Longrightarrow> lb' \<le> c \<Longrightarrow> cord lb' (CNode c bs d)"
  by simp

theorem cord_oapply: "cord lb C1 \<Longrightarrow> cord lb C2 \<Longrightarrow> cord lb (oapply f C1 C2)"
proof (induct f C1 C2 arbitrary: lb rule: oapply.induct)
  case (1 f r1 r2) thus ?case by simp
next
  case (2 f c bs d r)
  note ih = "2.hyps" and pr = "2.prems"
  have k: "cord (Suc c) (oapply f (snd p) (CLeaf r))" if "p \<in> set bs" for p
    using ih(1)[OF that] pr(1) that by (auto simp: list_all_iff)
  show ?case using pr k ih(2)[of "Suc c"] by (auto intro!: cord_mknode simp: list_all_iff)
next
  case (3 f r c bs d)
  note ih = "3.hyps" and pr = "3.prems"
  have k: "cord (Suc c) (oapply f (CLeaf r) (snd p))" if "p \<in> set bs" for p
    using ih(1)[OF that] pr(2) that by (auto simp: list_all_iff)
  show ?case using pr k ih(2)[of "Suc c"] by (auto intro!: cord_mknode simp: list_all_iff)
next
  case (4 f c1 bs1 d1 c2 bs2 d2)
  note ih = "4.hyps" and pr = "4.prems"
  let ?C1 = "CNode c1 bs1 d1" and ?C2 = "CNode c2 bs2 d2"
  consider (eq) "c1 = c2" | (lt) "c1 \<noteq> c2" "c1 < c2" | (gt) "c1 \<noteq> c2" "\<not> c1 < c2" by blast
  thus ?case
  proof cases
    case eq
    have k: "cord (Suc c1) (oapply f (cpick bs1 d1 k) (cpick bs2 d2 k))"
      if "k \<in> set (remdups (map fst bs1 @ map fst bs2))" for k
      using ih(1)[OF eq that] pr eq by (auto intro!: cord_cpick)
    show ?thesis using eq pr k ih(2)[OF eq, of "Suc c1"] by (auto intro!: cord_mknode simp: list_all_iff)
  next
    case lt
    have c2: "cord (Suc c1) ?C2" using pr(2) lt by simp
    have k: "cord (Suc c1) (oapply f (snd p) ?C2)" if "p \<in> set bs1" for p
      using ih(3)[OF lt that] pr(1) c2 that by (auto simp: list_all_iff)
    show ?thesis using lt pr k ih(4)[OF lt, of "Suc c1"] c2 by (auto intro!: cord_mknode simp: list_all_iff)
  next
    case gt
    have c1: "cord (Suc c2) ?C1" using pr(1) gt by simp
    have k: "cord (Suc c2) (oapply f ?C1 (snd p))" if "p \<in> set bs2" for p
      using ih(5)[OF gt that] pr(2) c1 that by (auto simp: list_all_iff)
    show ?thesis using gt pr k ih(6)[OF gt, of "Suc c2"] c1 by (auto intro!: cord_mknode simp: list_all_iff)
  qed
qed

theorem cred_oapply: "cred (oapply f C1 C2)"
proof (induct f C1 C2 rule: oapply.induct)
  case (4 f c1 bs1 d1 c2 bs2 d2)
  thus ?case by (auto intro!: cred_mknode simp: list_all_iff)
qed (auto intro!: cred_mknode simp: list_all_iff)

subsection \<open>Intersection, and the denotations of the ordered apply\<close>

definition runs_inter :: "runs \<Rightarrow> runs \<Rightarrow> runs" where
  "runs_inter a b = runs_minus a (runs_minus a b)"

lemma runs_set_inter [simp]: "runs_set (runs_inter a b) = runs_set a \<inter> runs_set b"
  by (auto simp: runs_inter_def)

lemma csem_oapply_union: "csem n (oapply runs_union C1 C2) = csem n C1 \<union> csem n C2"
  by (auto simp: csem_def cmem_cleaf cleaf_oapply)

lemma csem_oapply_minus: "csem n (oapply runs_minus C1 C2) = csem n C1 - csem n C2"
  by (auto simp: csem_def cmem_cleaf cleaf_oapply)

lemma csem_oapply_inter: "csem n (oapply runs_inter C1 C2) = csem n C1 \<inter> csem n C2"
  by (auto simp: csem_def cmem_cleaf cleaf_oapply)

subsection \<open>Reordering a pulled-back diagram\<close>

text \<open>The pull-back along a pattern tests node columns in argument order, possibly twice.
  Reordering rebuilds a node as the union of its slices: column @{term c} equal to a listed key
  intersected with that branch, plus column @{term c} outside the keys intersected with the
  default.  Each slice is ordered, so the ordered apply returns an ordered diagram that reaches
  a leaf with the same time-points for every tuple.\<close>

definition cfull :: "'a cdd" where "cfull = CLeaf (runs_tail 0 runs_empty)"

definition cempty :: "'a cdd" where "cempty = CLeaf runs_empty"

definition clit :: "nat \<Rightarrow> 'a \<Rightarrow> 'a cdd" where "clit c k = CNode c [(k, cfull)] cempty"

definition clitnot :: "nat \<Rightarrow> 'a list \<Rightarrow> 'a cdd" where
  "clitnot c ks = CNode c (map (\<lambda>k. (k, cempty)) ks) cfull"

function creorder :: "'a cdd \<Rightarrow> 'a cdd" where
  "creorder (CLeaf r) = CLeaf r"
| "creorder (CNode c bs d) =
     foldr (oapply runs_union)
       (map (\<lambda>k. oapply runs_inter (clit c k) (creorder (cpick bs d k))) (remdups (map fst bs)))
       (oapply runs_inter (clitnot c (remdups (map fst bs))) (creorder d))"
  by pat_completeness auto
termination
  by (relation "measure size") (auto intro: cpick_size)

lemma runs_set_cleaf_cfull [simp]: "runs_set (cleaf cfull u) = UNIV"
  by (simp add: cfull_def)

lemma runs_set_cleaf_cempty [simp]: "runs_set (cleaf cempty u) = {}"
  by (simp add: cempty_def)

lemma cleaf_clit: "runs_set (cleaf (clit c k) u) = (if c < length u \<and> u ! c = k then UNIV else {})"
  by (simp add: clit_def cfull_def cempty_def)

lemma cleaf_clitnot:
  "runs_set (cleaf (clitnot c ks) u) = (if c < length u \<and> u ! c \<in> set ks then {} else UNIV)"
  by (simp add: clitnot_def cfull_def cempty_def map_of_map_keys)

lemma cleaf_foldr_union:
  "runs_set (cleaf (foldr (oapply runs_union) Xs B) u) =
     (\<Union>X \<in> set Xs. runs_set (cleaf X u)) \<union> runs_set (cleaf B u)"
  by (induct Xs) (auto simp: cleaf_oapply)

theorem cleaf_creorder: "runs_set (cleaf (creorder C) u) = runs_set (cleaf C u)"
proof (induct C rule: creorder.induct)
  case (1 r) thus ?case by simp
next
  case (2 c bs d)
  let ?ks = "remdups (map fst bs)"
  let ?X = "\<lambda>k. oapply runs_inter (clit c k) (creorder (cpick bs d k))"
  have sl: "runs_set (cleaf (?X k) u) =
            (if c < length u \<and> u ! c = k then runs_set (cleaf (cpick bs d k) u) else {})"
    if "k \<in> set ?ks" for k
    using 2(2)[OF that] by (simp add: cleaf_oapply cleaf_clit)
  have ba: "runs_set (cleaf (oapply runs_inter (clitnot c ?ks) (creorder d)) u) =
            (if c < length u \<and> u ! c \<in> set ?ks then {} else runs_set (cleaf d u))"
    using 2(1) by (simp add: cleaf_oapply cleaf_clitnot)
  have un: "(\<Union>X \<in> set (map ?X ?ks). runs_set (cleaf X u)) =
            (if c < length u \<and> u ! c \<in> set ?ks then runs_set (cleaf (cpick bs d (u ! c)) u) else {})"
  proof (cases "c < length u \<and> u ! c \<in> set ?ks")
    case True
    hence "(\<Union>X \<in> set (map ?X ?ks). runs_set (cleaf X u)) = runs_set (cleaf (cpick bs d (u ! c)) u)"
      using sl by (auto split: if_splits)
    thus ?thesis using True by simp
  next
    case False
    thus ?thesis using sl by auto
  qed
  have split: "runs_set (cleaf (creorder (CNode c bs d)) u) =
        (\<Union>X \<in> set (map ?X ?ks). runs_set (cleaf X u)) \<union>
        runs_set (cleaf (oapply runs_inter (clitnot c ?ks) (creorder d)) u)"
    by (simp only: creorder.simps cleaf_foldr_union)
  show ?case
  proof (cases "c < length u \<and> u ! c \<in> set ?ks")
    case True
    have "runs_set (cleaf (creorder (CNode c bs d)) u) = runs_set (cleaf (cpick bs d (u ! c)) u)"
      unfolding split un ba if_P[OF True] by simp
    thus ?thesis unfolding cleaf_cpick[OF conjunct1[OF True]] .
  next
    case False
    have eqd: "cleaf (CNode c bs d) u = cleaf d u"
    proof (cases "c < length u")
      case True
      hence "map_of bs (u ! c) = None" using False by (simp add: map_of_eq_None_iff)
      thus ?thesis using True by simp
    next
      case False thus ?thesis by simp
    qed
    have "runs_set (cleaf (creorder (CNode c bs d)) u) = runs_set (cleaf d u)"
      unfolding split un ba if_not_P[OF False] by simp
    thus ?thesis unfolding eqd .
  qed
qed

lemma cord_foldr_apply:
  "\<forall>X \<in> set Xs. cord lb X \<Longrightarrow> cord lb B \<Longrightarrow> cord lb (foldr (oapply f) Xs B)"
  by (induct Xs) (auto intro: cord_oapply)

theorem cord_creorder: "cord 0 (creorder C)"
proof (induct C rule: creorder.induct)
  case (1 r) thus ?case by simp
next
  case (2 c bs d)
  let ?ks = "remdups (map fst bs)"
  have k: "cord 0 (oapply runs_inter (clit c k) (creorder (cpick bs d k)))" if "k \<in> set ?ks" for k
    using 2(2)[OF that] by (auto intro!: cord_oapply simp: clit_def cfull_def cempty_def)
  have b: "cord 0 (oapply runs_inter (clitnot c ?ks) (creorder d))"
    using 2(1) by (auto intro!: cord_oapply simp: clitnot_def cfull_def cempty_def list_all_iff)
  have all: "\<forall>X \<in> set (map (\<lambda>k. oapply runs_inter (clit c k) (creorder (cpick bs d k))) ?ks). cord 0 X"
  proof
    fix X assume "X \<in> set (map (\<lambda>k. oapply runs_inter (clit c k) (creorder (cpick bs d k))) ?ks)"
    then obtain k where "k \<in> set ?ks" "X = oapply runs_inter (clit c k) (creorder (cpick bs d k))"
      by (auto simp del: set_remdups)
    thus "cord 0 X" using k by simp
  qed
  show ?case unfolding creorder.simps by (rule cord_foldr_apply[OF all b])
qed

lemma cred_foldr_apply: "cred B \<Longrightarrow> cred (foldr (oapply f) Xs B)"
  by (cases Xs) (auto simp: cred_oapply)

theorem cred_creorder: "cred (creorder C)"
  by (cases C) (auto intro!: cred_foldr_apply simp: cred_oapply)

lemma csem_creorder: "csem n (creorder C) = csem n C"
  by (auto simp: csem_def cmem_cleaf cleaf_creorder)

subsection \<open>The ordered form becomes the code representation\<close>

text \<open>The grafting equations stay proven; generated code now uses the ordered apply and
  reorders every pulled-back claim.\<close>

lemma PC_creorder: "PC n (creorder C) = PC n C"
  by (simp add: pcset_inject[symmetric] PC.rep_eq csem_creorder)

declare [[code drop: pc_union pc_minus pc_pre]]

lemma pc_union_code_ord [code]:
  "pc_union (PC n C1) (PC m C2) = (if n = m then PC n (oapply runs_union C1 C2)
     else if cnull C1 then PC m C2 else if cnull C2 then PC n C1
     else Code.abort STR ''pc_union: arities differ'' (\<lambda>_. pc_union (PC n C1) (PC m C2)))"
  by (auto simp: pcset_inject[symmetric] PC.rep_eq csem_oapply_union csem_cnull)

lemma pc_minus_code_ord [code]:
  "pc_minus (PC n C1) (PC m C2) = (if n = m then PC n (oapply runs_minus C1 C2) else PC n C1)"
proof (cases "n = m")
  case True thus ?thesis by (simp add: pcset_inject[symmetric] PC.rep_eq csem_oapply_minus)
next
  case False thus ?thesis by (auto simp: pcset_inject[symmetric] PC.rep_eq csem_def)
qed

lemma pc_pre_code_ord [code]:
  "pc_pre p ts (FCl F) = (if \<forall>t\<in>set ts. trm.is_Var t \<or> trm.is_Const t
     then PC (length (fv_ptra (PPred p ts)))
             (creorder (cpull ts (fv_ptra (PPred p ts)) (frestrict F p (length ts))))
     else Code.abort STR ''pc_pre: argument neither variable nor constant'' (\<lambda>_. pc_pre p ts (FCl F)))"
  unfolding PC_creorder by (rule pc_pre_code)

end
