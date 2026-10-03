theory PCddShort
  imports PCddCanon
begin

section \<open>The sparse apply, step 2a: leaf shortcuts (wave W1, step 4e)\<close>

text \<open>Second refinement of the diagram apply (decision W1-Q1).  An operand that is an EMPTY
  or FULL leaf decides the result at once: union with an empty leaf returns the other operand,
  intersection with a full leaf returns the other operand, union with a full leaf is full, and
  so on.  The checks are O(1), so an unchanged subtree is returned as it is instead of being
  rebuilt.  The shortcuts fire only when an operand is a leaf, so only the two mixed equations
  differ from the ordered apply.  Correctness is stated on time-point SETS, because a returned
  operand has the same denotation as, but not the same representation as, a recomputed leaf.\<close>

datatype rop = RUnion | RInter | RMinus

primrec ropr :: "rop \<Rightarrow> runs \<Rightarrow> runs \<Rightarrow> runs" where
  "ropr RUnion = runs_union"
| "ropr RInter = runs_inter"
| "ropr RMinus = runs_minus"

primrec ropS :: "rop \<Rightarrow> nat set \<Rightarrow> nat set \<Rightarrow> nat set" where
  "ropS RUnion = (\<union>)"
| "ropS RInter = (\<inter>)"
| "ropS RMinus = (-)"

lemma runs_set_ropr [simp]: "runs_set (ropr op a b) = ropS op (runs_set a) (runs_set b)"
  by (cases op) simp_all

definition cisE :: "'a cdd \<Rightarrow> bool" where
  "cisE C = (case C of CLeaf r \<Rightarrow> runs_null r | CNode _ _ _ \<Rightarrow> False)"

definition cisF :: "'a cdd \<Rightarrow> bool" where
  "cisF C = (case C of CLeaf r \<Rightarrow> runs_full r | CNode _ _ _ \<Rightarrow> False)"

lemma cisE_cleaf: "cisE C \<Longrightarrow> runs_set (cleaf C u) = {}"
  by (cases C) (auto simp: cisE_def runs_null_iff)

lemma cisF_cleaf: "cisF C \<Longrightarrow> runs_set (cleaf C u) = UNIV"
  by (cases C) (auto simp: cisF_def runs_full_set)

primrec cshort :: "rop \<Rightarrow> 'a cdd \<Rightarrow> 'a cdd \<Rightarrow> 'a cdd option" where
  "cshort RUnion C1 C2 = (if cisE C1 then Some C2 else if cisE C2 then Some C1
      else if cisF C1 \<or> cisF C2 then Some cfull else None)"
| "cshort RInter C1 C2 = (if cisE C1 \<or> cisE C2 then Some cempty
      else if cisF C1 then Some C2 else if cisF C2 then Some C1 else None)"
| "cshort RMinus C1 C2 = (if cisE C1 then Some cempty else if cisE C2 then Some C1
      else if cisF C2 then Some cempty else None)"

lemma cshort_sound:
  "cshort op C1 C2 = Some R \<Longrightarrow>
     runs_set (cleaf R u) = ropS op (runs_set (cleaf C1 u)) (runs_set (cleaf C2 u))"
  by (cases op) (auto simp: cisE_cleaf cisF_cleaf split: if_splits)

lemma cshort_cases:
  "cshort op C1 C2 = Some R \<Longrightarrow> R = C1 \<or> R = C2 \<or> R = cfull \<or> R = cempty"
  by (cases op) (auto split: if_splits)

lemma cshort_Node_Node: "cshort op (CNode c1 bs1 d1) (CNode c2 bs2 d2) = None"
  by (cases op) (simp_all add: cisE_def cisF_def)

function sapply :: "rop \<Rightarrow> 'a cdd \<Rightarrow> 'a cdd \<Rightarrow> 'a cdd" where
  "sapply op (CLeaf r1) (CLeaf r2) = CLeaf (ropr op r1 r2)"
| "sapply op (CNode c bs d) (CLeaf r) = (case cshort op (CNode c bs d) (CLeaf r) of
     Some R \<Rightarrow> R
   | None \<Rightarrow> mknode c (map (\<lambda>p. (fst p, sapply op (snd p) (CLeaf r))) bs) (sapply op d (CLeaf r)))"
| "sapply op (CLeaf r) (CNode c bs d) = (case cshort op (CLeaf r) (CNode c bs d) of
     Some R \<Rightarrow> R
   | None \<Rightarrow> mknode c (map (\<lambda>p. (fst p, sapply op (CLeaf r) (snd p))) bs) (sapply op (CLeaf r) d))"
| "sapply op (CNode c1 bs1 d1) (CNode c2 bs2 d2) =
     (if c1 = c2 then
        mknode c1 (map (\<lambda>k. (k, sapply op (cpick bs1 d1 k) (cpick bs2 d2 k)))
                       (remdups (map fst bs1 @ map fst bs2)))
                  (sapply op d1 d2)
      else if c1 < c2 then
        mknode c1 (map (\<lambda>p. (fst p, sapply op (snd p) (CNode c2 bs2 d2))) bs1)
                  (sapply op d1 (CNode c2 bs2 d2))
      else
        mknode c2 (map (\<lambda>p. (fst p, sapply op (CNode c1 bs1 d1) (snd p))) bs2)
                  (sapply op (CNode c1 bs1 d1) d2))"
  by pat_completeness auto
termination
  by (relation "measure (\<lambda>(op, C1, C2). size C1 + size C2)")
     (auto dest: cdd_mem_size intro: cpick_pair_size)

theorem cleaf_sapply:
  "runs_set (cleaf (sapply op C1 C2) u) = ropS op (runs_set (cleaf C1 u)) (runs_set (cleaf C2 u))"
proof (induct op C1 C2 rule: sapply.induct)
  case (1 op r1 r2) thus ?case by simp
next
  case (2 op c bs d r)
  show ?case
  proof (cases "cshort op (CNode c bs d) (CLeaf r)")
    case (Some R) thus ?thesis using cshort_sound[OF Some, of u] by simp
  next
    case None
    note ih1 = "2.hyps"(1)[OF None] and ih2 = "2.hyps"(2)[OF None]
    let ?g = "\<lambda>x. sapply op x (CLeaf r)"
    show ?thesis
    proof (cases "c < length u")
      case True
      show ?thesis
      proof (cases "map_of bs (u ! c)")
        case None
        thus ?thesis using True ih2 \<open>cshort op (CNode c bs d) (CLeaf r) = None\<close>
          by (simp add: cleaf_mknode map_of_map_snd[where g = ?g])
      next
        case (Some b)
        hence m: "(u ! c, b) \<in> set bs" by (rule map_of_SomeD)
        show ?thesis using True Some ih1[OF m] \<open>cshort op (CNode c bs d) (CLeaf r) = None\<close>
          by (simp add: cleaf_mknode map_of_map_snd[where g = ?g])
      qed
    next
      case False thus ?thesis using ih2 None by (simp add: cleaf_mknode)
    qed
  qed
next
  case (3 op r c bs d)
  show ?case
  proof (cases "cshort op (CLeaf r) (CNode c bs d)")
    case (Some R) thus ?thesis using cshort_sound[OF Some, of u] by simp
  next
    case None
    note ih1 = "3.hyps"(1)[OF None] and ih2 = "3.hyps"(2)[OF None]
    show ?thesis
    proof (cases "c < length u")
      case True
      show ?thesis
      proof (cases "map_of bs (u ! c)")
        case None
        thus ?thesis using True ih2 \<open>cshort op (CLeaf r) (CNode c bs d) = None\<close>
          by (simp add: cleaf_mknode map_of_map_snd)
      next
        case (Some b)
        hence m: "(u ! c, b) \<in> set bs" by (rule map_of_SomeD)
        show ?thesis using True Some ih1[OF m] \<open>cshort op (CLeaf r) (CNode c bs d) = None\<close>
          by (simp add: cleaf_mknode map_of_map_snd)
      qed
    next
      case False thus ?thesis using ih2 None by (simp add: cleaf_mknode)
    qed
  qed
next
  case (4 op c1 bs1 d1 c2 bs2 d2)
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
    let ?g = "\<lambda>x. sapply op x ?C2"
    show ?thesis
    proof (cases "c1 < length u")
      case True
      show ?thesis
      proof (cases "map_of bs1 (u ! c1)")
        case None thus ?thesis using True lt ih(4)[OF lt]
          by (simp add: cleaf_mknode map_of_map_snd[where g = ?g])
      next
        case (Some b)
        hence m: "(u ! c1, b) \<in> set bs1" by (rule map_of_SomeD)
        show ?thesis using True Some lt ih(3)[OF lt m]
          by (simp add: cleaf_mknode map_of_map_snd[where g = ?g])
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

lemma cord_cshort:
  "cshort op C1 C2 = Some R \<Longrightarrow> cord lb C1 \<Longrightarrow> cord lb C2 \<Longrightarrow> cord lb R"
  using cshort_cases[of op C1 C2 R] by (auto simp: cfull_def cempty_def)

lemma cred_cshort:
  "cshort op C1 C2 = Some R \<Longrightarrow> cred C1 \<Longrightarrow> cred C2 \<Longrightarrow> cred R"
  using cshort_cases[of op C1 C2 R] by (auto simp: cfull_def cempty_def)

theorem cord_sapply: "cord lb C1 \<Longrightarrow> cord lb C2 \<Longrightarrow> cord lb (sapply op C1 C2)"
proof (induct op C1 C2 arbitrary: lb rule: sapply.induct)
  case (1 op r1 r2) thus ?case by simp
next
  case (2 op c bs d r)
  note pr = "2.prems"
  show ?case
  proof (cases "cshort op (CNode c bs d) (CLeaf r)")
    case (Some R) thus ?thesis using cord_cshort[OF Some pr] by simp
  next
    case None
    note ih1 = "2.hyps"(1)[OF None] and ih2 = "2.hyps"(2)[OF None]
    have k: "cord (Suc c) (sapply op (snd p) (CLeaf r))" if "p \<in> set bs" for p
      using ih1[OF that] pr(1) that by (auto simp: list_all_iff)
    show ?thesis using None pr k ih2[of "Suc c"] by (auto intro!: cord_mknode simp: list_all_iff)
  qed
next
  case (3 op r c bs d)
  note pr = "3.prems"
  show ?case
  proof (cases "cshort op (CLeaf r) (CNode c bs d)")
    case (Some R) thus ?thesis using cord_cshort[OF Some pr] by simp
  next
    case None
    note ih1 = "3.hyps"(1)[OF None] and ih2 = "3.hyps"(2)[OF None]
    have k: "cord (Suc c) (sapply op (CLeaf r) (snd p))" if "p \<in> set bs" for p
      using ih1[OF that] pr(2) that by (auto simp: list_all_iff)
    show ?thesis using None pr k ih2[of "Suc c"] by (auto intro!: cord_mknode simp: list_all_iff)
  qed
next
  case (4 op c1 bs1 d1 c2 bs2 d2)
  note ih = "4.hyps" and pr = "4.prems"
  let ?C1 = "CNode c1 bs1 d1" and ?C2 = "CNode c2 bs2 d2"
  consider (eq) "c1 = c2" | (lt) "c1 \<noteq> c2" "c1 < c2" | (gt) "c1 \<noteq> c2" "\<not> c1 < c2" by blast
  thus ?case
  proof cases
    case eq
    have k: "cord (Suc c1) (sapply op (cpick bs1 d1 k) (cpick bs2 d2 k))"
      if "k \<in> set (remdups (map fst bs1 @ map fst bs2))" for k
      using ih(1)[OF eq that] pr eq by (auto intro!: cord_cpick)
    show ?thesis using eq pr k ih(2)[OF eq, of "Suc c1"] by (auto intro!: cord_mknode simp: list_all_iff)
  next
    case lt
    have c2: "cord (Suc c1) ?C2" using pr(2) lt by simp
    have k: "cord (Suc c1) (sapply op (snd p) ?C2)" if "p \<in> set bs1" for p
      using ih(3)[OF lt that] pr(1) c2 that by (auto simp: list_all_iff)
    show ?thesis using lt pr k ih(4)[OF lt, of "Suc c1"] c2 by (auto intro!: cord_mknode simp: list_all_iff)
  next
    case gt
    have c1: "cord (Suc c2) ?C1" using pr(1) gt by simp
    have k: "cord (Suc c2) (sapply op ?C1 (snd p))" if "p \<in> set bs2" for p
      using ih(5)[OF gt that] pr(2) c1 that by (auto simp: list_all_iff)
    show ?thesis using gt pr k ih(6)[OF gt, of "Suc c2"] c1 by (auto intro!: cord_mknode simp: list_all_iff)
  qed
qed

lemma cred_cpick: "list_all (\<lambda>p. cred (snd p)) bs \<Longrightarrow> cred d \<Longrightarrow> cred (cpick bs d k)"
proof (cases "map_of bs k")
  case (Some b)
  hence "(k, b) \<in> set bs" by (rule map_of_SomeD)
  thus "list_all (\<lambda>p. cred (snd p)) bs \<Longrightarrow> cred d \<Longrightarrow> cred (cpick bs d k)"
    using Some by (auto simp: cpick_def list_all_iff)
qed (simp add: cpick_def)

theorem cred_sapply: "cred C1 \<Longrightarrow> cred C2 \<Longrightarrow> cred (sapply op C1 C2)"
proof (induct op C1 C2 rule: sapply.induct)
  case (1 op r1 r2) thus ?case by simp
next
  case (2 op c bs d r)
  show ?case
  proof (cases "cshort op (CNode c bs d) (CLeaf r)")
    case (Some R) thus ?thesis using cred_cshort[OF Some "2.prems"] by simp
  next
    case None
    have k: "cred (sapply op (snd p) (CLeaf r))" if "p \<in> set bs" for p
      using "2.hyps"(1)[OF None that] "2.prems"(1) that by (auto simp: list_all_iff)
    show ?thesis using None k "2.hyps"(2)[OF None] "2.prems"
      by (auto intro!: cred_mknode simp: list_all_iff)
  qed
next
  case (3 op r c bs d)
  show ?case
  proof (cases "cshort op (CLeaf r) (CNode c bs d)")
    case (Some R) thus ?thesis using cred_cshort[OF Some "3.prems"] by simp
  next
    case None
    have k: "cred (sapply op (CLeaf r) (snd p))" if "p \<in> set bs" for p
      using "3.hyps"(1)[OF None that] "3.prems"(2) that by (auto simp: list_all_iff)
    show ?thesis using None k "3.hyps"(2)[OF None] "3.prems"
      by (auto intro!: cred_mknode simp: list_all_iff)
  qed
next
  case (4 op c1 bs1 d1 c2 bs2 d2)
  note ih = "4.hyps" and pr = "4.prems"
  consider (eq) "c1 = c2" | (lt) "c1 \<noteq> c2" "c1 < c2" | (gt) "c1 \<noteq> c2" "\<not> c1 < c2" by blast
  thus ?case
  proof cases
    case eq
    have a1: "list_all (\<lambda>p. cred (snd p)) bs1" "cred d1"
      and a2: "list_all (\<lambda>p. cred (snd p)) bs2" "cred d2" using pr by (auto simp: list_all_iff)
    have k: "cred (sapply op (cpick bs1 d1 k) (cpick bs2 d2 k))"
      if "k \<in> set (remdups (map fst bs1 @ map fst bs2))" for k
      using ih(1)[OF eq that] cred_cpick[OF a1, of k] cred_cpick[OF a2, of k] by blast
    show ?thesis using eq pr k ih(2)[OF eq] by (auto intro!: cred_mknode simp: list_all_iff)
  next
    case lt
    have k: "cred (sapply op (snd p) (CNode c2 bs2 d2))" if "p \<in> set bs1" for p
      using ih(3)[OF lt that] pr that by (auto simp: list_all_iff)
    show ?thesis using lt pr k ih(4)[OF lt] by (auto intro!: cred_mknode simp: list_all_iff)
  next
    case gt
    have k: "cred (sapply op (CNode c1 bs1 d1) (snd p))" if "p \<in> set bs2" for p
      using ih(5)[OF gt that] pr that by (auto simp: list_all_iff)
    show ?thesis using gt pr k ih(6)[OF gt] by (auto intro!: cred_mknode simp: list_all_iff)
  qed
qed

lemma csem_sapply: "csem n (sapply op C1 C2) = (case op of RUnion \<Rightarrow> csem n C1 \<union> csem n C2
    | RInter \<Rightarrow> csem n C1 \<inter> csem n C2 | RMinus \<Rightarrow> csem n C1 - csem n C2)"
  by (cases op) (auto simp: csem_def cmem_cleaf cleaf_sapply)

declare [[code drop: pc_union pc_minus]]

lemma pc_union_code_short [code]:
  "pc_union (PC n C1) (PC m C2) = (if n = m then PC n (sapply RUnion C1 C2)
     else if cnull C1 then PC m C2 else if cnull C2 then PC n C1
     else Code.abort STR ''pc_union: arities differ'' (\<lambda>_. pc_union (PC n C1) (PC m C2)))"
  by (auto simp: pcset_inject[symmetric] PC.rep_eq csem_sapply csem_cnull)

lemma pc_minus_code_short [code]:
  "pc_minus (PC n C1) (PC m C2) = (if n = m then PC n (sapply RMinus C1 C2) else PC n C1)"
proof (cases "n = m")
  case True thus ?thesis by (simp add: pcset_inject[symmetric] PC.rep_eq csem_sapply)
next
  case False thus ?thesis by (auto simp: pcset_inject[symmetric] PC.rep_eq csem_def)
qed

end
