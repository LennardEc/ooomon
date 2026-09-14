theory RefinedTruth
  imports Base
begin

section \<open>Environment agreement: partial maps versus de Bruijn environments\<close>

text \<open>The refined monitor semantics carries a partial valuation @{typ "nat \<rightharpoonup> event_data"};
  MFODL @{const Formula.sat} carries a de Bruijn environment @{typ "event_data list"}.  The two
  are related by agreement on the free variables, which both the @{const Formula.Exists} shift
  and term evaluation preserve.\<close>

definition env_agree :: "nat set \<Rightarrow> (nat \<rightharpoonup> event_data) \<Rightarrow> event_data list \<Rightarrow> bool" where
  "env_agree X m v \<longleftrightarrow> (\<forall>x \<in> X. v ! x = the (m x))"

lemma env_agree_mono: "env_agree Y m v \<Longrightarrow> X \<subseteq> Y \<Longrightarrow> env_agree X m v"
  unfolding env_agree_def by auto

lemma eval_trm_env_agree:
  "env_agree (Formula.fv_trm t) m v \<Longrightarrow> eval_trm m t = Formula.eval_trm v t"
  unfolding env_agree_def by (induct t) auto

lemma env_agree_Exists:
  "env_agree (FV_tra (Exists \<alpha>)) m v \<Longrightarrow> env_agree (FV_tra \<alpha>) (case_nat (Some z) m) (z # v)"
  unfolding env_agree_def by (auto simp: fvi_Suc split: nat.splits)

section \<open>Positive evidence\<close>

text \<open>A verdict can be decided by the recorded facts alone.  Presence cannot be withdrawn, so a
  formula the trace already satisfies on its own record is satisfied in every completion, and
  that is a claim no source had to make.  The predicate below is that positive fragment.  It
  reads the trace and NOT a settledness family, which is essential.  Every right-hand side of the
  coherence conditions below must stay monotone in the family, or the lattice results and the
  finest family lose their meaning, and @{const ooomon_rt} is not monotone in it.

  The clauses that could only be justified by absence are conservatively @{const False}.  This is
  a lower bound on what presence decides, not a characterisation of it.\<close>

primrec rpos ::
  "(Formula.name \<times> event_data list) rtrace \<Rightarrow> (nat \<rightharpoonup> event_data) \<Rightarrow> nat \<Rightarrow> tra \<Rightarrow> bool" where
  "rpos \<pi> v i (Pred r ts) = ((r, map (eval_trm v) ts) \<in> r\<Gamma> \<pi> i)"
| "rpos \<pi> v i (ExtendEq \<alpha> x t) = (rpos \<pi> v i \<alpha> \<and> the (v x) = eval_trm v t)"
| "rpos \<pi> v i (FilterEq \<alpha> n t1 t2) =
     (rpos \<pi> v i \<alpha> \<and> (if n then Not else id) (eval_trm v t1 = eval_trm v t2))"
| "rpos \<pi> v i (Equality t1 t2) = (r\<tau> \<pi> i \<noteq> None \<and> eval_trm v t1 = eval_trm v t2)"
| "rpos \<pi> v i (tra.Union \<alpha> \<beta>) = (rpos \<pi> v i \<alpha> \<or> rpos \<pi> v i \<beta>)"
| "rpos \<pi> v i (Join \<alpha> \<beta>) = (rpos \<pi> v i \<alpha> \<and> rpos \<pi> v i \<beta>)"
| "rpos \<pi> v i (AntiJoin \<alpha> \<beta>) = False"
| "rpos \<pi> v i (Exists \<alpha>) = (\<exists>z. rpos \<pi> (case_nat (Some z) v) i \<alpha>)"
| "rpos \<pi> v i (Prev I \<beta>) = False"
| "rpos \<pi> v i (Next I \<beta>) = False"
| "rpos \<pi> v i (Since \<alpha> I \<beta>) = False"
| "rpos \<pi> v i (Until \<alpha> I \<beta>) = False"
| "rpos \<pi> v i (NegSince \<alpha> I \<beta>) = False"
| "rpos \<pi> v i (NegUntil \<alpha> I \<beta>) = False"

text \<open>Positive evidence is true in every completion, which is the whole justification for
  admitting it as a claim.  The proof needs no coherence hypothesis and no settledness family,
  because it never consults one.\<close>

theorem rpos_ooosat:
  assumes emb: "rembed \<pi> \<sigma>"
  shows "env_agree (FV_tra \<alpha>) m v \<Longrightarrow> rpos \<pi> m i \<alpha> \<Longrightarrow> ooosat \<sigma> v i \<alpha>"
proof (induction \<alpha> arbitrary: m v i)
  case (Pred r ts)
  have eq: "map (eval_trm m) ts = map (Formula.eval_trm v) ts"
    using Pred.prems(1) by (intro map_cong[OF refl] eval_trm_env_agree) (force simp: env_agree_def)
  have "(r, map (eval_trm m) ts) \<in> r\<Gamma> \<pi> i" using Pred.prems(2) by simp
  hence "(r, map (eval_trm m) ts) \<in> \<Gamma> \<sigma> i" using emb by (rule r\<Gamma>_rembed)
  thus ?case unfolding ooosat_def using eq by simp
next
  case (ExtendEq \<alpha> x t)
  have ag: "env_agree (FV_tra \<alpha>) m v"
    using ExtendEq.prems(1) by (rule env_agree_mono) auto
  have a: "ooosat \<sigma> v i \<alpha>" using ag ExtendEq.prems(2) by (auto intro: ExtendEq.IH)
  have "the (m x) = eval_trm m t" using ExtendEq.prems(2) by simp
  moreover have "v ! x = the (m x)" using ExtendEq.prems(1) by (simp add: env_agree_def)
  moreover have "eval_trm m t = Formula.eval_trm v t"
    using ExtendEq.prems(1) by (intro eval_trm_env_agree) (force simp: env_agree_def)
  ultimately show ?case using a unfolding ooosat_def by simp
next
  case (FilterEq \<alpha> n t1 t2)
  have ag: "env_agree (FV_tra \<alpha>) m v"
    using FilterEq.prems(1) by (rule env_agree_mono) auto
  have a: "ooosat \<sigma> v i \<alpha>" using ag FilterEq.prems(2) by (auto intro: FilterEq.IH)
  have e1: "eval_trm m t1 = Formula.eval_trm v t1"
    using FilterEq.prems(1) by (intro eval_trm_env_agree) (force simp: env_agree_def)
  have e2: "eval_trm m t2 = Formula.eval_trm v t2"
    using FilterEq.prems(1) by (intro eval_trm_env_agree) (force simp: env_agree_def)
  show ?case using a FilterEq.prems(2) e1 e2 unfolding ooosat_def by (auto split: if_splits)
next
  case (Equality t1 t2)
  have e1: "eval_trm m t1 = Formula.eval_trm v t1"
    using Equality.prems(1) by (intro eval_trm_env_agree) (force simp: env_agree_def)
  have e2: "eval_trm m t2 = Formula.eval_trm v t2"
    using Equality.prems(1) by (intro eval_trm_env_agree) (force simp: env_agree_def)
  show ?case using Equality.prems(2) e1 e2 unfolding ooosat_def by simp
next
  case (Union \<alpha> \<beta>)
  have a: "env_agree (FV_tra \<alpha>) m v" using Union.prems(1) by (rule env_agree_mono) auto
  have b: "env_agree (FV_tra \<beta>) m v" using Union.prems(1) by (rule env_agree_mono) auto
  from Union.prems(2) show ?case
    unfolding ooosat_def
    using Union.IH(1)[OF a] Union.IH(2)[OF b] by (auto simp: ooosat_def)
next
  case (Join \<alpha> \<beta>)
  have a: "env_agree (FV_tra \<alpha>) m v" using Join.prems(1) by (rule env_agree_mono) auto
  have b: "env_agree (FV_tra \<beta>) m v" using Join.prems(1) by (rule env_agree_mono) auto
  from Join.prems(2) show ?case
    unfolding ooosat_def
    using Join.IH(1)[OF a] Join.IH(2)[OF b] by (auto simp: ooosat_def)
next
  case (Exists \<alpha>)
  from Exists.prems(2) obtain z where z: "rpos \<pi> (case_nat (Some z) m) i \<alpha>" by auto
  have ag: "env_agree (FV_tra \<alpha>) (case_nat (Some z) m) (z # v)"
    using Exists.prems(1) by (rule env_agree_Exists)
  have "ooosat \<sigma> (z # v) i \<alpha>" using ag z by (rule Exists.IH)
  thus ?case unfolding ooosat_def by auto
qed (simp_all)

text \<open>And it survives growth, since the recorded facts only ever accumulate.\<close>

lemma rpos_rextends:
  assumes e: "rextends \<pi>' \<pi>" and p: "rpos \<pi> m i \<alpha>"
  shows "rpos \<pi>' m i \<alpha>"
  using p
proof (induction \<alpha> arbitrary: m i)
  case (Pred r ts)
  thus ?case using e unfolding rextends_def by auto
next
  case (Equality t1 t2)
  thus ?case using e by (auto dest: rextends_r\<tau>)
qed auto

text \<open>Positive evidence is a lower bound of the semantics at EVERY family: each clause of
  @{const rpos} is the corresponding clause of @{const ooomon_rt}, with the family-consulting
  and temporal cases conservatively false.  A record-satisfied formula is therefore a verdict
  under any notion, the empty one included.  The converse fails: the record also decides
  positive temporal formulas, which @{const rpos} declines, so @{const rpos} is a readable
  fragment and not the whole of what the record can decide.  The escapes below therefore use
  the maximal fragment, defined next, of which @{const rpos} is the non-temporal core; the
  witness separating the two is in RefinedExamples.\<close>

lemma rpos_ooomon_rt: "rpos \<pi> v i \<alpha> \<Longrightarrow> ooomon_rt S \<pi> v i \<alpha>"
  by (induction \<alpha> arbitrary: v i) auto


text \<open>The maximal record fragment.  What the record alone decides is not @{const rpos} but the
  semantics itself, run at the EMPTY family: no claim is consulted, so every verdict rests on
  presence and timestamps only.  This is the widest escape a licence phrased without the family
  can carry, and the two lemmas after the definition are what make it usable: it is a lower
  bound of the semantics at every family, so an escape taken is a verdict every notion already
  reports, and it survives growth, so an escape once open stays open.\<close>

definition rdec ::
  "(Formula.name \<times> event_data list) rtrace \<Rightarrow> (nat \<rightharpoonup> event_data) \<Rightarrow> nat \<Rightarrow> tra \<Rightarrow> bool" where
  "rdec \<pi> v i \<alpha> \<longleftrightarrow> ooomon_rt (\<lambda>_. {}) \<pi> v i \<alpha>"

lemma rdec_Pred [simp]:
  "rdec \<pi> v i (Pred r ts) \<longleftrightarrow> (r, map (eval_trm v) ts) \<in> r\<Gamma> \<pi> i"
  by (simp add: rdec_def)

lemma rpos_rdec: "rpos \<pi> v i \<alpha> \<Longrightarrow> rdec \<pi> v i \<alpha>"
  unfolding rdec_def by (rule rpos_ooomon_rt)

lemma ooomon_rt_bot_le: "ooomon_rt (\<lambda>_. {}) \<pi> v i \<alpha> \<Longrightarrow> ooomon_rt S \<pi> v i \<alpha>"
proof (induction \<alpha> arbitrary: v i)
  case (Since a I b)
  from Since.prems obtain j where ji: "j \<le> i"
    and it: "\<forall>\<tau> \<tau>'. rlower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> rupper \<pi> i \<longrightarrow>
               rlower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> rupper \<pi> j \<longrightarrow> mem (\<tau> - \<tau>') I"
    and ob: "ooomon_rt (\<lambda>_. {}) \<pi> v j b"
    and oa: "\<forall>k \<in> {j <.. i}. ooomon_rt (\<lambda>_. {}) \<pi> v k a"
    by auto
  have "ooomon_rt S \<pi> v j b" by (rule Since.IH(2)[OF ob])
  moreover have "\<forall>k \<in> {j <.. i}. ooomon_rt S \<pi> v k a" using oa Since.IH(1) by blast
  ultimately show ?case using ji it by auto
next
  case (Until a I b)
  from Until.prems obtain j where ji: "i \<le> j"
    and it: "\<forall>\<tau> \<tau>'. rlower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> rupper \<pi> i \<longrightarrow>
               rlower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> rupper \<pi> j \<longrightarrow> mem (\<tau>' - \<tau>) I"
    and ob: "ooomon_rt (\<lambda>_. {}) \<pi> v j b"
    and oa: "\<forall>k \<in> {i ..< j}. ooomon_rt (\<lambda>_. {}) \<pi> v k a"
    by auto
  have "ooomon_rt S \<pi> v j b" by (rule Until.IH(2)[OF ob])
  moreover have "\<forall>k \<in> {i ..< j}. ooomon_rt S \<pi> v k a" using oa Until.IH(1) by blast
  ultimately show ?case using ji it by auto
next
  case (NegSince a I b)
  from NegSince.prems obtain j where ji: "j \<le> i"
    and it: "\<forall>\<tau> \<tau>'. rlower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> rupper \<pi> i \<longrightarrow>
               rlower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> rupper \<pi> j \<longrightarrow> mem (\<tau> - \<tau>') I"
    and ob: "ooomon_rt (\<lambda>_. {}) \<pi> v j b"
    and emp: "\<forall>k \<in> {j <.. i}. False"
    by auto
  have jei: "j = i" using emp ji by auto
  have it2: "\<forall>\<tau> \<tau>'. rlower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> rupper \<pi> i \<longrightarrow>
               rlower \<pi> i \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> rupper \<pi> i \<longrightarrow> mem (\<tau> - \<tau>') I"
    using it by (simp add: jei)
  have ob2: "ooomon_rt S \<pi> v i b" using NegSince.IH(2)[OF ob] by (simp add: jei)
  show ?case using it2 ob2 by auto
next
  case (NegUntil a I b)
  from NegUntil.prems obtain j where ji: "i \<le> j"
    and it: "\<forall>\<tau> \<tau>'. rlower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> rupper \<pi> i \<longrightarrow>
               rlower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> rupper \<pi> j \<longrightarrow> mem (\<tau>' - \<tau>) I"
    and ob: "ooomon_rt (\<lambda>_. {}) \<pi> v j b"
    and emp: "\<forall>k \<in> {i ..< j}. False"
    by auto
  have jei: "j = i" using emp ji by auto
  have it2: "\<forall>\<tau> \<tau>'. rlower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> rupper \<pi> i \<longrightarrow>
               rlower \<pi> i \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> rupper \<pi> i \<longrightarrow> mem (\<tau>' - \<tau>) I"
    using it by (simp add: jei)
  have ob2: "ooomon_rt S \<pi> v i b" using NegUntil.IH(2)[OF ob] by (simp add: jei)
  show ?case using it2 ob2 by auto
qed (auto split: nat.splits)

lemma rdec_ooomon: "rdec \<pi> v i \<alpha> \<Longrightarrow> ooomon_rt S \<pi> v i \<alpha>"
  unfolding rdec_def by (rule ooomon_rt_bot_le)

text \<open>Growth only widens the record fragment.  The recorded facts accumulate, timestamps
  persist, and the admissible timestamp boxes narrow, which weakens the interval tests.\<close>

lemma rextends_rlower_le:
  "rextends \<pi>' \<pi> \<Longrightarrow> rlower \<pi>' a \<le> t \<Longrightarrow> rlower \<pi> a \<le> t"
  by (meson rlower_rextends le_trans)

lemma rextends_rupper_ge:
  "rextends \<pi>' \<pi> \<Longrightarrow> enat t \<le> rupper \<pi>' a \<Longrightarrow> enat t \<le> rupper \<pi> a"
  by (meson rupper_rextends order_trans)

lemma rdec_rextends:
  assumes e: "rextends \<pi>' \<pi>" and d: "rdec \<pi> v i \<alpha>"
  shows "rdec \<pi>' v i \<alpha>"
  using d unfolding rdec_def
proof (induction \<alpha> arbitrary: v i)
  case (Pred r ts)
  thus ?case using e unfolding rextends_def by auto
next
  case (Equality t1 t2)
  thus ?case using e by (auto dest: rextends_r\<tau>)
next
  case (Since a I b)
  from Since.prems obtain j where ji: "j \<le> i"
    and it: "\<forall>\<tau> \<tau>'. rlower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> rupper \<pi> i \<longrightarrow>
               rlower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> rupper \<pi> j \<longrightarrow> mem (\<tau> - \<tau>') I"
    and ob: "ooomon_rt (\<lambda>_. {}) \<pi> v j b"
    and oa: "\<forall>k \<in> {j <.. i}. ooomon_rt (\<lambda>_. {}) \<pi> v k a"
    by auto
  have it': "\<forall>\<tau> \<tau>'. rlower \<pi>' i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> rupper \<pi>' i \<longrightarrow>
               rlower \<pi>' j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> rupper \<pi>' j \<longrightarrow> mem (\<tau> - \<tau>') I"
    using it by (meson rextends_rlower_le[OF e] rextends_rupper_ge[OF e])
  have "ooomon_rt (\<lambda>_. {}) \<pi>' v j b" by (rule Since.IH(2)[OF ob])
  moreover have "\<forall>k \<in> {j <.. i}. ooomon_rt (\<lambda>_. {}) \<pi>' v k a" using oa Since.IH(1) by blast
  ultimately show ?case using ji it' by auto
next
  case (Until a I b)
  from Until.prems obtain j where ji: "i \<le> j"
    and it: "\<forall>\<tau> \<tau>'. rlower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> rupper \<pi> i \<longrightarrow>
               rlower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> rupper \<pi> j \<longrightarrow> mem (\<tau>' - \<tau>) I"
    and ob: "ooomon_rt (\<lambda>_. {}) \<pi> v j b"
    and oa: "\<forall>k \<in> {i ..< j}. ooomon_rt (\<lambda>_. {}) \<pi> v k a"
    by auto
  have it': "\<forall>\<tau> \<tau>'. rlower \<pi>' i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> rupper \<pi>' i \<longrightarrow>
               rlower \<pi>' j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> rupper \<pi>' j \<longrightarrow> mem (\<tau>' - \<tau>) I"
    using it by (meson rextends_rlower_le[OF e] rextends_rupper_ge[OF e])
  have "ooomon_rt (\<lambda>_. {}) \<pi>' v j b" by (rule Until.IH(2)[OF ob])
  moreover have "\<forall>k \<in> {i ..< j}. ooomon_rt (\<lambda>_. {}) \<pi>' v k a" using oa Until.IH(1) by blast
  ultimately show ?case using ji it' by auto
next
  case (NegSince a I b)
  from NegSince.prems obtain j where ji: "j \<le> i"
    and it: "\<forall>\<tau> \<tau>'. rlower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> rupper \<pi> i \<longrightarrow>
               rlower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> rupper \<pi> j \<longrightarrow> mem (\<tau> - \<tau>') I"
    and ob: "ooomon_rt (\<lambda>_. {}) \<pi> v j b"
    and emp: "\<forall>k \<in> {j <.. i}. False"
    by auto
  have jei: "j = i" using emp ji by auto
  have it': "\<forall>\<tau> \<tau>'. rlower \<pi>' i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> rupper \<pi>' i \<longrightarrow>
               rlower \<pi>' i \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> rupper \<pi>' i \<longrightarrow> mem (\<tau> - \<tau>') I"
    using it unfolding jei by (meson rextends_rlower_le[OF e] rextends_rupper_ge[OF e])
  have ob': "ooomon_rt (\<lambda>_. {}) \<pi>' v i b" using NegSince.IH(2)[OF ob] by (simp add: jei)
  show ?case using it' ob' by auto
next
  case (NegUntil a I b)
  from NegUntil.prems obtain j where ji: "i \<le> j"
    and it: "\<forall>\<tau> \<tau>'. rlower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> rupper \<pi> i \<longrightarrow>
               rlower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> rupper \<pi> j \<longrightarrow> mem (\<tau>' - \<tau>) I"
    and ob: "ooomon_rt (\<lambda>_. {}) \<pi> v j b"
    and emp: "\<forall>k \<in> {i ..< j}. False"
    by auto
  have jei: "j = i" using emp ji by auto
  have it': "\<forall>\<tau> \<tau>'. rlower \<pi>' i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> rupper \<pi>' i \<longrightarrow>
               rlower \<pi>' i \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> rupper \<pi>' i \<longrightarrow> mem (\<tau>' - \<tau>) I"
    using it unfolding jei by (meson rextends_rlower_le[OF e] rextends_rupper_ge[OF e])
  have ob': "ooomon_rt (\<lambda>_. {}) \<pi>' v i b" using NegUntil.IH(2)[OF ob] by (simp add: jei)
  show ?case using it' ob' by auto
next
  case (Prev I b)
  show ?case
  proof (cases i)
    case 0 thus ?thesis using Prev.prems by simp
  next
    case (Suc j)
    from Prev.prems Suc have
      it: "\<forall>\<tau> \<tau>'. rlower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> rupper \<pi> i \<longrightarrow>
             rlower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> rupper \<pi> j \<longrightarrow> mem (\<tau> - \<tau>') I"
      and ob: "ooomon_rt (\<lambda>_. {}) \<pi> v j b" by auto
    have it': "\<forall>\<tau> \<tau>'. rlower \<pi>' i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> rupper \<pi>' i \<longrightarrow>
                 rlower \<pi>' j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> rupper \<pi>' j \<longrightarrow> mem (\<tau> - \<tau>') I"
      using it by (meson rextends_rlower_le[OF e] rextends_rupper_ge[OF e])
    show ?thesis using Suc it' Prev.IH[OF ob] by auto
  qed
next
  case (Next I b)
  from Next.prems have
    it: "\<forall>\<tau> \<tau>'. rlower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> rupper \<pi> i \<longrightarrow>
           rlower \<pi> (Suc i) \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> rupper \<pi> (Suc i) \<longrightarrow> mem (\<tau>' - \<tau>) I"
    and ob: "ooomon_rt (\<lambda>_. {}) \<pi> v (Suc i) b" by auto
  have it': "\<forall>\<tau> \<tau>'. rlower \<pi>' i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> rupper \<pi>' i \<longrightarrow>
               rlower \<pi>' (Suc i) \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> rupper \<pi>' (Suc i) \<longrightarrow> mem (\<tau>' - \<tau>) I"
    using it by (meson rextends_rlower_le[OF e] rextends_rupper_ge[OF e])
  show ?case using it' Next.IH[OF ob] by auto
qed auto

text \<open>The window form of the same idea.  A negated window operator asks for a witness below
  (or above) the query point with the negated side failing all the way back to it.  An arriving
  fact at one time-point kills every window that crosses it, and if every candidate window is
  killed then the operator is decided false outright, on the record alone.  As with the
  anti-join the condition mentions the trace only, never the family.\<close>

definition killed_past ::
  "(Formula.name \<times> event_data list) rtrace \<Rightarrow> (nat \<rightharpoonup> event_data) \<Rightarrow> nat \<Rightarrow>
   tra \<Rightarrow> Interval.\<I> \<Rightarrow> bool" where
  "killed_past \<pi> v i \<alpha> I \<longleftrightarrow>
     (\<forall>j \<in> nreach_past \<pi> I i. \<exists>k \<in> {j <.. i}. rdec \<pi> v k \<alpha>)"

definition killed_fut ::
  "(Formula.name \<times> event_data list) rtrace \<Rightarrow> (nat \<rightharpoonup> event_data) \<Rightarrow> nat \<Rightarrow>
   tra \<Rightarrow> Interval.\<I> \<Rightarrow> bool" where
  "killed_fut \<pi> v i \<alpha> I \<longleftrightarrow>
     (\<forall>j \<in> nreach \<pi> I i. \<exists>k \<in> {i ..< j}. rdec \<pi> v k \<alpha>)"

text \<open>Both survive growth, for the two reasons already established: the candidate windows only
  shrink, and the recorded facts only accumulate.\<close>

lemma killed_past_rextends:
  assumes e: "rextends \<pi>' \<pi>" and k: "killed_past \<pi> v i \<alpha> I"
  shows "killed_past \<pi>' v i \<alpha> I"
  using k nreach_past_rextends[OF e] rdec_rextends[OF e]
  unfolding killed_past_def by blast

lemma killed_fut_rextends:
  assumes e: "rextends \<pi>' \<pi>" and k: "killed_fut \<pi> v i \<alpha> I"
  shows "killed_fut \<pi>' v i \<alpha> I"
  using k nreach_rextends[OF e] rdec_rextends[OF e]
  unfolding killed_fut_def by blast

section \<open>Coherence of a settledness family\<close>

definition coherent_rt ::
  "(Formula.name \<times> event_data list) rtrace \<Rightarrow> event_data settled \<Rightarrow> bool" where
  "coherent_rt \<pi> S \<longleftrightarrow>
     (\<forall>r ts. S (Pred r ts) \<subseteq> {(v, i). ((r, map (eval_trm v) ts), i) \<in> rsettled \<pi> \<or>
                                             (r, map (eval_trm v) ts) \<in> r\<Gamma> \<pi> i}) \<and>
     (\<forall>t1 t2. S (Equality t1 t2) \<subseteq> {(v, i). r\<tau> \<pi> i \<noteq> None}) \<and>
     (\<forall>\<alpha> x t. S (ExtendEq \<alpha> x t) \<subseteq> S \<alpha>) \<and>
     (\<forall>\<alpha> n a b. S (FilterEq \<alpha> n a b) \<subseteq> S \<alpha>) \<and>
     (\<forall>\<alpha> \<beta>. S (Union \<alpha> \<beta>) \<subseteq> (S \<alpha> \<inter> S \<beta>) \<union> {(v, i). rdec \<pi> v i (tra.Union \<alpha> \<beta>)}) \<and>
     (\<forall>\<alpha> \<beta>. S (Join \<alpha> \<beta>) \<subseteq> S \<alpha> \<inter> S \<beta>) \<and>
     (\<forall>\<alpha> \<beta>. S (AntiJoin \<alpha> \<beta>) \<subseteq> (S \<alpha> \<inter> S \<beta>) \<union> {(v, i). rdec \<pi> v i \<beta>}) \<and>
     (\<forall>\<alpha>. S (Exists \<alpha>) \<subseteq> {(v, i). \<forall>z. (case_nat (Some z) v, i) \<in> S \<alpha>} \<union> {(v, i). rdec \<pi> v i (Exists \<alpha>)}) \<and>
     (\<forall>I \<beta>. S (Prev I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and> (\<forall>j. i = Suc j \<longrightarrow> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta>)} \<union> {(v, i). rdec \<pi> v i (Prev I \<beta>)}) \<and>
     (\<forall>I \<beta>. S (Next I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> (Suc i) \<noteq> None \<and> (v, Suc i) \<in> S \<beta>} \<union> {(v, i). rdec \<pi> v i (Next I \<beta>)}) \<and>
     (\<forall>\<alpha> I \<beta>. S (Since \<alpha> I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                 (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                    (\<forall>k \<in> {j <.. i}. (v, k) \<in> S \<alpha>))} \<union> {(v, i). rdec \<pi> v i (Since \<alpha> I \<beta>)}) \<and>
     (\<forall>\<alpha> I \<beta>. S (NegSince \<alpha> I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                 (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                    (\<forall>k \<in> {j <.. i}. (v, k) \<in> S \<alpha>))} \<union>
        {(v, i). killed_past \<pi> v i \<alpha> I} \<union> {(v, i). rdec \<pi> v i (NegSince \<alpha> I \<beta>)}) \<and>
     (\<forall>\<alpha> I \<beta>. S (Until \<alpha> I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                 (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                    (\<forall>k \<in> {i ..< j}. (v, k) \<in> S \<alpha>))} \<union> {(v, i). rdec \<pi> v i (Until \<alpha> I \<beta>)}) \<and>
     (\<forall>\<alpha> I \<beta>. S (NegUntil \<alpha> I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                 (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                    (\<forall>k \<in> {i ..< j}. (v, k) \<in> S \<alpha>))} \<union>
        {(v, i). killed_fut \<pi> v i \<alpha> I} \<union> {(v, i). rdec \<pi> v i (NegUntil \<alpha> I \<beta>)})"

section \<open>Reading off a coherent family\<close>

text \<open>One destruction rule per constructor.  Each is the corresponding conjunct of
  @{const coherent_rt}, instantiated and stripped of its set comprehension, so that the
  induction below can quote a single named fact instead of unfolding a fourteen-fold
  conjunction in every case.\<close>

lemma coh_Pred:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (Pred r ts)"
  shows "((r, map (eval_trm v) ts), i) \<in> rsettled \<pi> \<or> (r, map (eval_trm v) ts) \<in> r\<Gamma> \<pi> i"
proof -
  have "S (Pred r ts) \<subseteq> {(v, i). ((r, map (eval_trm v) ts), i) \<in> rsettled \<pi> \<or>
                                  (r, map (eval_trm v) ts) \<in> r\<Gamma> \<pi> i}"
    using c unfolding coherent_rt_def by auto
  thus ?thesis using m by auto
qed

text \<open>A claim at an atom the trace does not hold must still be backed by the settled set, which
  is the form every witness of the hierarchy uses.\<close>

lemma coh_Pred_absent:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (Pred r ts)"
      and a: "(r, map (eval_trm v) ts) \<notin> r\<Gamma> \<pi> i"
  shows "((r, map (eval_trm v) ts), i) \<in> rsettled \<pi>"
  using coh_Pred[OF c m] a by blast

lemma coh_Equality:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (Equality t1 t2)"
  shows "r\<tau> \<pi> i \<noteq> None"
proof -
  have "S (Equality t1 t2) \<subseteq> {(v, i). r\<tau> \<pi> i \<noteq> None}"
    using c unfolding coherent_rt_def by auto
  thus ?thesis using m by auto
qed

lemma coh_ExtendEq:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (ExtendEq \<alpha> x t)"
  shows "(v, i) \<in> S \<alpha>"
proof -
  have "S (ExtendEq \<alpha> x t) \<subseteq> S \<alpha>" using c unfolding coherent_rt_def by auto
  thus ?thesis using m by auto
qed

lemma coh_FilterEq:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (FilterEq \<alpha> n t1 t2)"
  shows "(v, i) \<in> S \<alpha>"
proof -
  have "S (FilterEq \<alpha> n t1 t2) \<subseteq> S \<alpha>" using c unfolding coherent_rt_def by auto
  thus ?thesis using m by auto
qed

lemma coh_Union:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (tra.Union \<alpha> \<beta>)"
  shows "((v, i) \<in> S \<alpha> \<and> (v, i) \<in> S \<beta>) \<or> rdec \<pi> v i (tra.Union \<alpha> \<beta>)"
proof -
  have "S (tra.Union \<alpha> \<beta>) \<subseteq> (S \<alpha> \<inter> S \<beta>) \<union> {(v, i). rdec \<pi> v i (tra.Union \<alpha> \<beta>)}"
    using c unfolding coherent_rt_def by auto
  thus ?thesis using m by auto
qed

lemma coh_Union_absent:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (tra.Union \<alpha> \<beta>)"
      and a: "\<not> rdec \<pi> v i (tra.Union \<alpha> \<beta>)"
  shows "(v, i) \<in> S \<alpha> \<and> (v, i) \<in> S \<beta>"
  using coh_Union[OF c m] a by blast

lemma coh_Join:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (Join \<alpha> \<beta>)"
  shows "(v, i) \<in> S \<alpha> \<and> (v, i) \<in> S \<beta>"
proof -
  have "S (Join \<alpha> \<beta>) \<subseteq> S \<alpha> \<inter> S \<beta>" using c unfolding coherent_rt_def by auto
  thus ?thesis using m by auto
qed

lemma coh_AntiJoin:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (AntiJoin \<alpha> \<beta>)"
  shows "((v, i) \<in> S \<alpha> \<and> (v, i) \<in> S \<beta>) \<or> rdec \<pi> v i \<beta>"
proof -
  have "S (AntiJoin \<alpha> \<beta>) \<subseteq> (S \<alpha> \<inter> S \<beta>) \<union> {(v, i). rdec \<pi> v i \<beta>}"
    using c unfolding coherent_rt_def by auto
  thus ?thesis using m by auto
qed

text \<open>A claim at an anti-join whose negated side the trace does not already satisfy must still be
  backed by both children, which is the form the witnesses of the hierarchy use.\<close>

lemma coh_AntiJoin_absent:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (AntiJoin \<alpha> \<beta>)"
      and a: "\<not> rdec \<pi> v i \<beta>"
  shows "(v, i) \<in> S \<alpha> \<and> (v, i) \<in> S \<beta>"
  using coh_AntiJoin[OF c m] a by blast

lemma coh_Exists:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (Exists \<alpha>)"
  shows "(case_nat (Some z) v, i) \<in> S \<alpha> \<or> rdec \<pi> v i (Exists \<alpha>)"
proof -
  have "S (Exists \<alpha>) \<subseteq> {(v, i). \<forall>z. (case_nat (Some z) v, i) \<in> S \<alpha>} \<union> {(v, i). rdec \<pi> v i (Exists \<alpha>)}"
    using c unfolding coherent_rt_def by auto
  thus ?thesis using m by auto
qed

lemma coh_Exists_absent:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (Exists \<alpha>)"
      and a: "\<not> rdec \<pi> v i (Exists \<alpha>)"
  shows "(case_nat (Some z) v, i) \<in> S \<alpha>"
  using coh_Exists[OF c m] a by blast

lemma coh_Prev:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (Prev I \<beta>)"
  shows "(r\<tau> \<pi> i \<noteq> None \<and> (\<forall>j. i = Suc j \<longrightarrow> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta>)) \<or>
         rdec \<pi> v i (Prev I \<beta>)"
proof -
  have "S (Prev I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and> (\<forall>j. i = Suc j \<longrightarrow> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta>)} \<union> {(v, i). rdec \<pi> v i (Prev I \<beta>)}"
    using c unfolding coherent_rt_def by auto
  thus ?thesis using m by auto
qed

lemma coh_Prev_absent:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (Prev I \<beta>)"
      and a: "\<not> rdec \<pi> v i (Prev I \<beta>)"
  shows "r\<tau> \<pi> i \<noteq> None \<and> (\<forall>j. i = Suc j \<longrightarrow> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta>)"
  using coh_Prev[OF c m] a by blast

lemma coh_Next:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (Next I \<beta>)"
  shows "(r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> (Suc i) \<noteq> None \<and> (v, Suc i) \<in> S \<beta>) \<or>
         rdec \<pi> v i (Next I \<beta>)"
proof -
  have "S (Next I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> (Suc i) \<noteq> None \<and> (v, Suc i) \<in> S \<beta>} \<union> {(v, i). rdec \<pi> v i (Next I \<beta>)}"
    using c unfolding coherent_rt_def by auto
  thus ?thesis using m by auto
qed

lemma coh_Next_absent:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (Next I \<beta>)"
      and a: "\<not> rdec \<pi> v i (Next I \<beta>)"
  shows "r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> (Suc i) \<noteq> None \<and> (v, Suc i) \<in> S \<beta>"
  using coh_Next[OF c m] a by blast

lemma coh_Since:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (Since \<alpha> I \<beta>)"
      and j: "j \<in> nreach_past \<pi> I i"
  shows "(r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
          (\<forall>k \<in> {j <.. i}. (v, k) \<in> S \<alpha>)) \<or> rdec \<pi> v i (Since \<alpha> I \<beta>)"
proof -
  have "S (Since \<alpha> I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                 (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                    (\<forall>k \<in> {j <.. i}. (v, k) \<in> S \<alpha>))} \<union> {(v, i). rdec \<pi> v i (Since \<alpha> I \<beta>)}"
    using c unfolding coherent_rt_def by auto
  thus ?thesis using m j by auto
qed

lemma coh_Since_absent:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (Since \<alpha> I \<beta>)"
      and j: "j \<in> nreach_past \<pi> I i" and a: "\<not> rdec \<pi> v i (Since \<alpha> I \<beta>)"
  shows "r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
         (\<forall>k \<in> {j <.. i}. (v, k) \<in> S \<alpha>)"
  using coh_Since[OF c m j] a by blast

lemma coh_NegSince:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (NegSince \<alpha> I \<beta>)"
      and j: "j \<in> nreach_past \<pi> I i"
  shows "(r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
          (\<forall>k \<in> {j <.. i}. (v, k) \<in> S \<alpha>)) \<or> killed_past \<pi> v i \<alpha> I \<or>
         rdec \<pi> v i (NegSince \<alpha> I \<beta>)"
proof -
  have "S (NegSince \<alpha> I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                 (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                    (\<forall>k \<in> {j <.. i}. (v, k) \<in> S \<alpha>))} \<union> {(v, i). killed_past \<pi> v i \<alpha> I} \<union> {(v, i). rdec \<pi> v i (NegSince \<alpha> I \<beta>)}"
    using c unfolding coherent_rt_def by auto
  thus ?thesis using m j by auto
qed

text \<open>When the record does not already kill every candidate window, a claim at a negated
  window operator must still be backed by the family, which is the form every consumer uses.\<close>

lemma coh_NegSince_absent:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (NegSince \<alpha> I \<beta>)"
      and j: "j \<in> nreach_past \<pi> I i" and a: "\<not> killed_past \<pi> v i \<alpha> I"
      and a2: "\<not> rdec \<pi> v i (NegSince \<alpha> I \<beta>)"
  shows "r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
         (\<forall>k \<in> {j <.. i}. (v, k) \<in> S \<alpha>)"
  using coh_NegSince[OF c m j] a a2 by blast

lemma coh_Until:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (Until \<alpha> I \<beta>)" and j: "j \<in> nreach \<pi> I i"
  shows "(r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
          (\<forall>k \<in> {i ..< j}. (v, k) \<in> S \<alpha>)) \<or> rdec \<pi> v i (Until \<alpha> I \<beta>)"
proof -
  have "S (Until \<alpha> I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                 (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                    (\<forall>k \<in> {i ..< j}. (v, k) \<in> S \<alpha>))} \<union> {(v, i). rdec \<pi> v i (Until \<alpha> I \<beta>)}"
    using c unfolding coherent_rt_def by blast
  thus ?thesis using m j by auto
qed

lemma coh_Until_absent:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (Until \<alpha> I \<beta>)"
      and j: "j \<in> nreach \<pi> I i" and a: "\<not> rdec \<pi> v i (Until \<alpha> I \<beta>)"
  shows "r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
         (\<forall>k \<in> {i ..< j}. (v, k) \<in> S \<alpha>)"
  using coh_Until[OF c m j] a by blast

lemma coh_NegUntil:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (NegUntil \<alpha> I \<beta>)" and j: "j \<in> nreach \<pi> I i"
  shows "(r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
          (\<forall>k \<in> {i ..< j}. (v, k) \<in> S \<alpha>)) \<or> killed_fut \<pi> v i \<alpha> I \<or>
         rdec \<pi> v i (NegUntil \<alpha> I \<beta>)"
proof -
  have "S (NegUntil \<alpha> I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                 (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                    (\<forall>k \<in> {i ..< j}. (v, k) \<in> S \<alpha>))} \<union> {(v, i). killed_fut \<pi> v i \<alpha> I} \<union> {(v, i). rdec \<pi> v i (NegUntil \<alpha> I \<beta>)}"
    using c unfolding coherent_rt_def by blast
  thus ?thesis using m j by auto
qed

text \<open>The four temporal conditions demand a known timestamp at the query point unconditionally,
  outside the quantifier over the window.  The rules above cannot deliver that fact when the window
  is empty, since they take a member of it as a hypothesis, so the unconditional half is extracted
  separately here.\<close>

lemma coh_Since_\<tau>:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (Since \<alpha> I \<beta>)"
      and a: "\<not> rdec \<pi> v i (Since \<alpha> I \<beta>)"
  shows "r\<tau> \<pi> i \<noteq> None"
proof -
  have "S (Since \<alpha> I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                 (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                    (\<forall>k \<in> {j <.. i}. (v, k) \<in> S \<alpha>))} \<union> {(v, i). rdec \<pi> v i (Since \<alpha> I \<beta>)}"
    using c unfolding coherent_rt_def by auto
  thus ?thesis using m a by auto
qed

lemma coh_NegUntil_absent:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (NegUntil \<alpha> I \<beta>)"
      and j: "j \<in> nreach \<pi> I i" and a: "\<not> killed_fut \<pi> v i \<alpha> I"
      and a2: "\<not> rdec \<pi> v i (NegUntil \<alpha> I \<beta>)"
  shows "r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
         (\<forall>k \<in> {i ..< j}. (v, k) \<in> S \<alpha>)"
  using coh_NegUntil[OF c m j] a a2 by blast

lemma coh_NegSince_\<tau>:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (NegSince \<alpha> I \<beta>)"
      and a: "\<not> killed_past \<pi> v i \<alpha> I" and a2: "\<not> rdec \<pi> v i (NegSince \<alpha> I \<beta>)"
  shows "r\<tau> \<pi> i \<noteq> None"
proof -
  have "S (NegSince \<alpha> I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                 (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                    (\<forall>k \<in> {j <.. i}. (v, k) \<in> S \<alpha>))} \<union> {(v, i). killed_past \<pi> v i \<alpha> I} \<union> {(v, i). rdec \<pi> v i (NegSince \<alpha> I \<beta>)}"
    using c unfolding coherent_rt_def by blast
  thus ?thesis using m a a2 by auto
qed

lemma coh_Until_\<tau>:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (Until \<alpha> I \<beta>)"
      and a: "\<not> rdec \<pi> v i (Until \<alpha> I \<beta>)"
  shows "r\<tau> \<pi> i \<noteq> None"
proof -
  have "S (Until \<alpha> I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                 (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                    (\<forall>k \<in> {i ..< j}. (v, k) \<in> S \<alpha>))} \<union> {(v, i). rdec \<pi> v i (Until \<alpha> I \<beta>)}"
    using c unfolding coherent_rt_def by blast
  thus ?thesis using m a by auto
qed

lemma coh_NegUntil_\<tau>:
  assumes c: "coherent_rt \<pi> S" and m: "(v, i) \<in> S (NegUntil \<alpha> I \<beta>)"
      and a: "\<not> killed_fut \<pi> v i \<alpha> I" and a2: "\<not> rdec \<pi> v i (NegUntil \<alpha> I \<beta>)"
  shows "r\<tau> \<pi> i \<noteq> None"
proof -
  have "S (NegUntil \<alpha> I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                 (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                    (\<forall>k \<in> {i ..< j}. (v, k) \<in> S \<alpha>))} \<union> {(v, i). killed_fut \<pi> v i \<alpha> I} \<union> {(v, i). rdec \<pi> v i (NegUntil \<alpha> I \<beta>)}"
    using c unfolding coherent_rt_def by blast
  thus ?thesis using m a a2 by auto
qed

section \<open>Coherence survives growth\<close>

text \<open>A settledness family coherent for a trace stays coherent for every extension of it:
  the settled set only grows, recorded time-stamps persist, the reaches only shrink, and the
  structural conditions never read the trace.  So no legal input step can invalidate a claim
  already admissible, and admissibility is a property a run preserves rather than a snapshot
  accident.\<close>

theorem coherent_rt_rextends:
  assumes e: "rextends \<pi>' \<pi>" and c: "coherent_rt \<pi> S"
  shows "coherent_rt \<pi>' S"
proof -
  have tp: "\<And>i. r\<tau> \<pi> i \<noteq> None \<Longrightarrow> r\<tau> \<pi>' i \<noteq> None"
    using rextends_r\<tau>[OF e] .
  have st: "rsettled \<pi> \<subseteq> rsettled \<pi>'"
    using e unfolding rextends_def by blast
  show ?thesis
    unfolding coherent_rt_def
  proof (intro conjI allI)
    fix r :: Formula.name and ts
    have g: "\<And>k. r\<Gamma> \<pi> k \<subseteq> r\<Gamma> \<pi>' k" using e unfolding rextends_def by blast
    show "S (Pred r ts) \<subseteq> {(v, i). ((r, map (eval_trm v) ts), i) \<in> rsettled \<pi>' \<or>
                                    (r, map (eval_trm v) ts) \<in> r\<Gamma> \<pi>' i}"
      using coh_Pred[OF c] st g by fastforce
  next
    fix t1 t2
    show "S (Equality t1 t2) \<subseteq> {(v, i). r\<tau> \<pi>' i \<noteq> None}"
      using coh_Equality[OF c] tp by fastforce
  next
    fix \<alpha> :: tra and x t
    show "S (ExtendEq \<alpha> x t) \<subseteq> S \<alpha>"
    proof (intro subsetI)
      fix p assume p: "p \<in> S (ExtendEq \<alpha> x t)"
      obtain v i where vi: "p = (v, i)" by (cases p) auto
      show "p \<in> S \<alpha>"
        using coh_ExtendEq[OF c p[unfolded vi]] unfolding vi by simp
    qed
  next
    fix \<alpha> :: tra and n a b
    show "S (FilterEq \<alpha> n a b) \<subseteq> S \<alpha>"
    proof (intro subsetI)
      fix p assume p: "p \<in> S (FilterEq \<alpha> n a b)"
      obtain v i where vi: "p = (v, i)" by (cases p) auto
      show "p \<in> S \<alpha>"
        using coh_FilterEq[OF c p[unfolded vi]] unfolding vi by simp
    qed
  next
    fix \<alpha> \<beta> :: tra
    show "S (tra.Union \<alpha> \<beta>) \<subseteq>
            (S \<alpha> \<inter> S \<beta>) \<union> {(v, i). rdec \<pi>' v i (tra.Union \<alpha> \<beta>)}"
    proof (intro subsetI)
      fix p assume p: "p \<in> S (tra.Union \<alpha> \<beta>)"
      obtain v i where vi: "p = (v, i)" by (cases p) auto
      show "p \<in> (S \<alpha> \<inter> S \<beta>) \<union> {(v, i). rdec \<pi>' v i (tra.Union \<alpha> \<beta>)}"
        using coh_Union[OF c p[unfolded vi]] rdec_rextends[OF e] unfolding vi by auto
    qed
  next
    fix \<alpha> \<beta> :: tra
    show "S (Join \<alpha> \<beta>) \<subseteq> S \<alpha> \<inter> S \<beta>"
    proof (intro subsetI)
      fix p assume p: "p \<in> S (Join \<alpha> \<beta>)"
      obtain v i where vi: "p = (v, i)" by (cases p) auto
      show "p \<in> S \<alpha> \<inter> S \<beta>"
        using coh_Join[OF c p[unfolded vi]] unfolding vi by simp
    qed
  next
    fix \<alpha> \<beta> :: tra
    show "S (AntiJoin \<alpha> \<beta>) \<subseteq>
            (S \<alpha> \<inter> S \<beta>) \<union> {(v, i). rdec \<pi>' v i \<beta>}"
    proof (intro subsetI)
      fix p assume p: "p \<in> S (AntiJoin \<alpha> \<beta>)"
      obtain v i where vi: "p = (v, i)" by (cases p) auto
      show "p \<in> (S \<alpha> \<inter> S \<beta>) \<union> {(v, i). rdec \<pi>' v i \<beta>}"
        using coh_AntiJoin[OF c p[unfolded vi]] rdec_rextends[OF e] unfolding vi by auto
    qed
  next
    fix \<alpha> :: tra
    show "S (Exists \<alpha>) \<subseteq> {(v, i). \<forall>z. (case_nat (Some z) v, i) \<in> S \<alpha>} \<union>
            {(v, i). rdec \<pi>' v i (Exists \<alpha>)}"
    proof (intro subsetI)
      fix p assume p: "p \<in> S (Exists \<alpha>)"
      obtain v i where vi: "p = (v, i)" by (cases p) auto
      show "p \<in> {(v, i). \<forall>z. (case_nat (Some z) v, i) \<in> S \<alpha>} \<union>
              {(v, i). rdec \<pi>' v i (Exists \<alpha>)}"
      proof (cases "rdec \<pi> v i (Exists \<alpha>)")
        case True thus ?thesis unfolding vi using rdec_rextends[OF e] by auto
      next
        case False
        show ?thesis unfolding vi
          using coh_Exists_absent[OF c p[unfolded vi] False] by auto
      qed
    qed
  next
    fix I :: \<I> and \<beta> :: tra
    show "S (Prev I \<beta>) \<subseteq>
            {(v, i). r\<tau> \<pi>' i \<noteq> None \<and> (\<forall>j. i = Suc j \<longrightarrow> r\<tau> \<pi>' j \<noteq> None \<and> (v, j) \<in> S \<beta>)} \<union>
            {(v, i). rdec \<pi>' v i (Prev I \<beta>)}"
    proof (intro subsetI)
      fix p assume p: "p \<in> S (Prev I \<beta>)"
      obtain v i where vi: "p = (v, i)" by (cases p) auto
      show "p \<in> {(v, i). r\<tau> \<pi>' i \<noteq> None \<and>
                  (\<forall>j. i = Suc j \<longrightarrow> r\<tau> \<pi>' j \<noteq> None \<and> (v, j) \<in> S \<beta>)} \<union>
              {(v, i). rdec \<pi>' v i (Prev I \<beta>)}"
      proof (cases "rdec \<pi> v i (Prev I \<beta>)")
        case True thus ?thesis unfolding vi using rdec_rextends[OF e] by auto
      next
        case False
        from coh_Prev_absent[OF c p[unfolded vi] False]
        have "r\<tau> \<pi> i \<noteq> None" and "\<forall>j. i = Suc j \<longrightarrow> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta>" by auto
        thus ?thesis unfolding vi using tp by auto
      qed
    qed
  next
    fix I :: \<I> and \<beta> :: tra
    show "S (Next I \<beta>) \<subseteq>
            {(v, i). r\<tau> \<pi>' i \<noteq> None \<and> r\<tau> \<pi>' (Suc i) \<noteq> None \<and> (v, Suc i) \<in> S \<beta>} \<union>
            {(v, i). rdec \<pi>' v i (Next I \<beta>)}"
    proof (intro subsetI)
      fix p assume p: "p \<in> S (Next I \<beta>)"
      obtain v i where vi: "p = (v, i)" by (cases p) auto
      show "p \<in> {(v, i). r\<tau> \<pi>' i \<noteq> None \<and> r\<tau> \<pi>' (Suc i) \<noteq> None \<and> (v, Suc i) \<in> S \<beta>} \<union>
              {(v, i). rdec \<pi>' v i (Next I \<beta>)}"
      proof (cases "rdec \<pi> v i (Next I \<beta>)")
        case True thus ?thesis unfolding vi using rdec_rextends[OF e] by auto
      next
        case False
        from coh_Next_absent[OF c p[unfolded vi] False]
        have "r\<tau> \<pi> i \<noteq> None" and "r\<tau> \<pi> (Suc i) \<noteq> None" and "(v, Suc i) \<in> S \<beta>" by auto
        thus ?thesis unfolding vi using tp by auto
      qed
    qed
  next
    fix \<alpha> \<beta> :: tra and I :: \<I>
    show "S (Since \<alpha> I \<beta>) \<subseteq>
            {(v, i). r\<tau> \<pi>' i \<noteq> None \<and>
                     (\<forall>j \<in> nreach_past \<pi>' I i. r\<tau> \<pi>' j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                        (\<forall>k \<in> {j <.. i}. (v, k) \<in> S \<alpha>))} \<union>
            {(v, i). rdec \<pi>' v i (Since \<alpha> I \<beta>)}"
    proof (intro subsetI)
      fix p assume p: "p \<in> S (Since \<alpha> I \<beta>)"
      obtain v i where vi: "p = (v, i)" by (cases p) auto
      show "p \<in> {(v, i). r\<tau> \<pi>' i \<noteq> None \<and>
                     (\<forall>j \<in> nreach_past \<pi>' I i. r\<tau> \<pi>' j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                        (\<forall>k \<in> {j <.. i}. (v, k) \<in> S \<alpha>))} \<union>
              {(v, i). rdec \<pi>' v i (Since \<alpha> I \<beta>)}"
      proof (cases "rdec \<pi> v i (Since \<alpha> I \<beta>)")
        case True thus ?thesis unfolding vi using rdec_rextends[OF e] by auto
      next
        case False
        have ti: "r\<tau> \<pi>' i \<noteq> None"
          using coh_Since_\<tau>[OF c p[unfolded vi] False] tp by blast
        have body: "r\<tau> \<pi>' j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and> (\<forall>k \<in> {j <.. i}. (v, k) \<in> S \<alpha>)"
          if j: "j \<in> nreach_past \<pi>' I i" for j
        proof -
          have jpi: "j \<in> nreach_past \<pi> I i"
            using nreach_past_rextends[OF e] j by blast
          from coh_Since_absent[OF c p[unfolded vi] jpi False]
          show ?thesis using tp by blast
        qed
        show ?thesis unfolding vi using ti body by auto
      qed
    qed
  next
    fix \<alpha> \<beta> :: tra and I :: \<I>
    show "S (NegSince \<alpha> I \<beta>) \<subseteq>
            {(v, i). r\<tau> \<pi>' i \<noteq> None \<and>
                     (\<forall>j \<in> nreach_past \<pi>' I i. r\<tau> \<pi>' j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                        (\<forall>k \<in> {j <.. i}. (v, k) \<in> S \<alpha>))} \<union> {(v, i). killed_past \<pi>' v i \<alpha> I} \<union>
            {(v, i). rdec \<pi>' v i (NegSince \<alpha> I \<beta>)}"
    proof (intro subsetI)
      fix p assume p: "p \<in> S (NegSince \<alpha> I \<beta>)"
      obtain v i where vi: "p = (v, i)" by (cases p) auto
      show "p \<in> {(v, i). r\<tau> \<pi>' i \<noteq> None \<and>
                     (\<forall>j \<in> nreach_past \<pi>' I i. r\<tau> \<pi>' j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                        (\<forall>k \<in> {j <.. i}. (v, k) \<in> S \<alpha>))} \<union> {(v, i). killed_past \<pi>' v i \<alpha> I} \<union>
              {(v, i). rdec \<pi>' v i (NegSince \<alpha> I \<beta>)}"
      proof (cases "rdec \<pi> v i (NegSince \<alpha> I \<beta>)")
        case True thus ?thesis unfolding vi using rdec_rextends[OF e] by auto
      next
        case rd: False
        show ?thesis
        proof (cases "killed_past \<pi> v i \<alpha> I")
        case True
        thus ?thesis unfolding vi using killed_past_rextends[OF e] by simp
      next
        case False
        have ti: "r\<tau> \<pi>' i \<noteq> None"
          using coh_NegSince_\<tau>[OF c p[unfolded vi] False rd] tp by blast
        have body: "r\<tau> \<pi>' j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and> (\<forall>k \<in> {j <.. i}. (v, k) \<in> S \<alpha>)"
          if j: "j \<in> nreach_past \<pi>' I i" for j
        proof -
          have jpi: "j \<in> nreach_past \<pi> I i"
            using nreach_past_rextends[OF e] j by blast
          from coh_NegSince_absent[OF c p[unfolded vi] jpi False rd]
          show ?thesis using tp by blast
          qed
          show ?thesis unfolding vi using ti body by auto
        qed
      qed
    qed
  next
    fix \<alpha> \<beta> :: tra and I :: \<I>
    show "S (Until \<alpha> I \<beta>) \<subseteq>
            {(v, i). r\<tau> \<pi>' i \<noteq> None \<and>
                     (\<forall>j \<in> nreach \<pi>' I i. r\<tau> \<pi>' j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                        (\<forall>k \<in> {i ..< j}. (v, k) \<in> S \<alpha>))} \<union>
            {(v, i). rdec \<pi>' v i (Until \<alpha> I \<beta>)}"
    proof (intro subsetI)
      fix p assume p: "p \<in> S (Until \<alpha> I \<beta>)"
      obtain v i where vi: "p = (v, i)" by (cases p) auto
      show "p \<in> {(v, i). r\<tau> \<pi>' i \<noteq> None \<and>
                     (\<forall>j \<in> nreach \<pi>' I i. r\<tau> \<pi>' j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                        (\<forall>k \<in> {i ..< j}. (v, k) \<in> S \<alpha>))} \<union>
              {(v, i). rdec \<pi>' v i (Until \<alpha> I \<beta>)}"
      proof (cases "rdec \<pi> v i (Until \<alpha> I \<beta>)")
        case True thus ?thesis unfolding vi using rdec_rextends[OF e] by auto
      next
        case False
        have ti: "r\<tau> \<pi>' i \<noteq> None"
          using coh_Until_\<tau>[OF c p[unfolded vi] False] tp by blast
        have body: "r\<tau> \<pi>' j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and> (\<forall>k \<in> {i ..< j}. (v, k) \<in> S \<alpha>)"
          if j: "j \<in> nreach \<pi>' I i" for j
        proof -
          have jpi: "j \<in> nreach \<pi> I i"
            using nreach_rextends[OF e] j by blast
          from coh_Until_absent[OF c p[unfolded vi] jpi False]
          show ?thesis using tp by blast
        qed
        show ?thesis unfolding vi using ti body by auto
      qed
    qed
  next
    fix \<alpha> \<beta> :: tra and I :: \<I>
    show "S (NegUntil \<alpha> I \<beta>) \<subseteq>
            {(v, i). r\<tau> \<pi>' i \<noteq> None \<and>
                     (\<forall>j \<in> nreach \<pi>' I i. r\<tau> \<pi>' j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                        (\<forall>k \<in> {i ..< j}. (v, k) \<in> S \<alpha>))} \<union> {(v, i). killed_fut \<pi>' v i \<alpha> I} \<union>
            {(v, i). rdec \<pi>' v i (NegUntil \<alpha> I \<beta>)}"
    proof (intro subsetI)
      fix p assume p: "p \<in> S (NegUntil \<alpha> I \<beta>)"
      obtain v i where vi: "p = (v, i)" by (cases p) auto
      show "p \<in> {(v, i). r\<tau> \<pi>' i \<noteq> None \<and>
                     (\<forall>j \<in> nreach \<pi>' I i. r\<tau> \<pi>' j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                        (\<forall>k \<in> {i ..< j}. (v, k) \<in> S \<alpha>))} \<union> {(v, i). killed_fut \<pi>' v i \<alpha> I} \<union>
              {(v, i). rdec \<pi>' v i (NegUntil \<alpha> I \<beta>)}"
      proof (cases "rdec \<pi> v i (NegUntil \<alpha> I \<beta>)")
        case True thus ?thesis unfolding vi using rdec_rextends[OF e] by auto
      next
        case rd: False
        show ?thesis
        proof (cases "killed_fut \<pi> v i \<alpha> I")
        case True
        thus ?thesis unfolding vi using killed_fut_rextends[OF e] by simp
      next
        case False
        have ti: "r\<tau> \<pi>' i \<noteq> None"
          using coh_NegUntil_\<tau>[OF c p[unfolded vi] False rd] tp by blast
        have body: "r\<tau> \<pi>' j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and> (\<forall>k \<in> {i ..< j}. (v, k) \<in> S \<alpha>)"
          if j: "j \<in> nreach \<pi>' I i" for j
        proof -
          have jpi: "j \<in> nreach \<pi> I i"
            using nreach_rextends[OF e] j by blast
          from coh_NegUntil_absent[OF c p[unfolded vi] jpi False rd]
          show ?thesis using tp by blast
          qed
          show ?thesis unfolding vi using ti body by auto
        qed
      qed
    qed
  qed
qed

section \<open>Soundness and completeness of the refined semantics\<close>

text \<open>The main theorem of the section, and the one that decides whether the refinement is a
  generalisation or a mistake.  Both legs are proved at once, by a single induction on the
  formula, because negation swaps them: the soundness leg of @{term "AntiJoin \<alpha> \<beta>"} needs the
  completeness leg of @{term \<beta>}, and its completeness leg needs the soundness leg of
  @{term \<beta>}.

  Compare the statement with the prefix development's soundness and completeness theorem.  Soundness is unchanged.
  In completeness the hypothesis \<open>i < wm \<pi> \<alpha>\<close> has become @{term "(m, i) \<in> S \<alpha>"}: the
  monitor is required to report a satisfaction not once the whole prefix below @{term i} has
  settled, but once this valuation at this time-point has.  Everything else in the proof is
  the same argument; what changes is where each case gets its settledness from, and that is
  what the coherence conditions supply.\<close>

theorem ooomon_rt_sound_complete:
  assumes emb: "rembed \<pi> \<sigma>" and coh: "coherent_rt \<pi> S"
  shows "(\<forall>m v i. env_agree (FV_tra \<alpha>) m v \<longrightarrow> ooomon_rt S \<pi> m i \<alpha> \<longrightarrow> ooosat \<sigma> v i \<alpha>) \<and>
         (\<forall>m v i. env_agree (FV_tra \<alpha>) m v \<longrightarrow> (m, i) \<in> S \<alpha> \<longrightarrow> ooosat \<sigma> v i \<alpha> \<longrightarrow>
                  ooomon_rt S \<pi> m i \<alpha>)"
proof (induct \<alpha>)
  case (Pred r ts)
  have eq: "map (eval_trm m) ts = map (Formula.eval_trm v) ts"
    if "env_agree (FV_tra (Pred r ts)) m v" for m v
    using that by (intro map_cong[OF refl] eval_trm_env_agree) (force simp: env_agree_def)
  show ?case
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra (Pred r ts)) m v"
      and mon: "ooomon_rt S \<pi> m i (Pred r ts)"
    have "(r, map (eval_trm m) ts) \<in> \<Gamma> \<sigma> i" using mon emb by (auto dest: r\<Gamma>_rembed)
    thus "ooosat \<sigma> v i (Pred r ts)" unfolding ooosat_def by (simp add: eq[OF ag])
  next
    fix m v i assume ag: "env_agree (FV_tra (Pred r ts)) m v"
      and s: "(m, i) \<in> S (Pred r ts)" and sat: "ooosat \<sigma> v i (Pred r ts)"
    have g: "(r, map (eval_trm m) ts) \<in> \<Gamma> \<sigma> i"
      using sat unfolding ooosat_def by (simp add: eq[OF ag])
    have "((r, map (eval_trm m) ts), i) \<in> rsettled \<pi> \<or>
          (r, map (eval_trm m) ts) \<in> r\<Gamma> \<pi> i" using coh s by (rule coh_Pred)
    thus "ooomon_rt S \<pi> m i (Pred r ts)"
    proof
      assume st: "((r, map (eval_trm m) ts), i) \<in> rsettled \<pi>"
      show ?thesis using rsettled_rembed[OF st g emb] by simp
    next
      assume "(r, map (eval_trm m) ts) \<in> r\<Gamma> \<pi> i"
      thus ?thesis by simp
    qed
  qed
next
  case (ExtendEq a x t)
  show ?case
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra (ExtendEq a x t)) m v"
      and mon: "ooomon_rt S \<pi> m i (ExtendEq a x t)"
    have aga: "env_agree (FV_tra a) m v" using ag by (auto simp: env_agree_def)
    have et: "eval_trm m t = Formula.eval_trm v t"
      using ag by (intro eval_trm_env_agree) (auto simp: env_agree_def)
    have vx: "v ! x = the (m x)" using ag by (auto simp: env_agree_def)
    show "ooosat \<sigma> v i (ExtendEq a x t)"
      using ExtendEq mon aga et vx by (auto simp: ooosat_def)
  next
    fix m v i assume ag: "env_agree (FV_tra (ExtendEq a x t)) m v"
      and s: "(m, i) \<in> S (ExtendEq a x t)" and sat: "ooosat \<sigma> v i (ExtendEq a x t)"
    have aga: "env_agree (FV_tra a) m v" using ag by (auto simp: env_agree_def)
    have sa: "(m, i) \<in> S a" using coh s by (rule coh_ExtendEq)
    have et: "eval_trm m t = Formula.eval_trm v t"
      using ag by (intro eval_trm_env_agree) (auto simp: env_agree_def)
    have vx: "v ! x = the (m x)" using ag by (auto simp: env_agree_def)
    show "ooomon_rt S \<pi> m i (ExtendEq a x t)"
      using ExtendEq sat sa aga et vx by (auto simp: ooosat_def)
  qed
next
  case (FilterEq a neg t1 t2)
  show ?case
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra (FilterEq a neg t1 t2)) m v"
      and mon: "ooomon_rt S \<pi> m i (FilterEq a neg t1 t2)"
    have aga: "env_agree (FV_tra a) m v" using ag by (auto simp: env_agree_def)
    have e1: "eval_trm m t1 = Formula.eval_trm v t1"
      using ag by (intro eval_trm_env_agree) (auto simp: env_agree_def)
    have e2: "eval_trm m t2 = Formula.eval_trm v t2"
      using ag by (intro eval_trm_env_agree) (auto simp: env_agree_def)
    show "ooosat \<sigma> v i (FilterEq a neg t1 t2)"
      using FilterEq mon aga e1 e2 by (auto simp: ooosat_def split: if_splits)
  next
    fix m v i assume ag: "env_agree (FV_tra (FilterEq a neg t1 t2)) m v"
      and s: "(m, i) \<in> S (FilterEq a neg t1 t2)" and sat: "ooosat \<sigma> v i (FilterEq a neg t1 t2)"
    have aga: "env_agree (FV_tra a) m v" using ag by (auto simp: env_agree_def)
    have sa: "(m, i) \<in> S a" using coh s by (rule coh_FilterEq)
    have e1: "eval_trm m t1 = Formula.eval_trm v t1"
      using ag by (intro eval_trm_env_agree) (auto simp: env_agree_def)
    have e2: "eval_trm m t2 = Formula.eval_trm v t2"
      using ag by (intro eval_trm_env_agree) (auto simp: env_agree_def)
    show "ooomon_rt S \<pi> m i (FilterEq a neg t1 t2)"
      using FilterEq sat sa aga e1 e2 by (auto simp: ooosat_def split: if_splits)
  qed
next
  case (Equality t1 t2)
  show ?case
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra (Equality t1 t2)) m v"
      and mon: "ooomon_rt S \<pi> m i (Equality t1 t2)"
    have e1: "eval_trm m t1 = Formula.eval_trm v t1"
      using ag by (intro eval_trm_env_agree) (auto simp: env_agree_def)
    have e2: "eval_trm m t2 = Formula.eval_trm v t2"
      using ag by (intro eval_trm_env_agree) (auto simp: env_agree_def)
    show "ooosat \<sigma> v i (Equality t1 t2)" using mon e1 e2 by (auto simp: ooosat_def)
  next
    fix m v i assume ag: "env_agree (FV_tra (Equality t1 t2)) m v"
      and s: "(m, i) \<in> S (Equality t1 t2)" and sat: "ooosat \<sigma> v i (Equality t1 t2)"
    have e1: "eval_trm m t1 = Formula.eval_trm v t1"
      using ag by (intro eval_trm_env_agree) (auto simp: env_agree_def)
    have e2: "eval_trm m t2 = Formula.eval_trm v t2"
      using ag by (intro eval_trm_env_agree) (auto simp: env_agree_def)
    have "r\<tau> \<pi> i \<noteq> None" using coh s by (rule coh_Equality)
    thus "ooomon_rt S \<pi> m i (Equality t1 t2)" using sat e1 e2 by (auto simp: ooosat_def)
  qed
next
  case (Union a b)
  show ?case
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra (tra.Union a b)) m v"
      and mon: "ooomon_rt S \<pi> m i (tra.Union a b)"
    have "env_agree (FV_tra a) m v" and "env_agree (FV_tra b) m v"
      using ag by (auto simp: env_agree_def)
    thus "ooosat \<sigma> v i (tra.Union a b)" using Union mon by (auto simp: ooosat_def)
  next
    fix m v i assume ag: "env_agree (FV_tra (tra.Union a b)) m v"
      and s: "(m, i) \<in> S (tra.Union a b)" and sat: "ooosat \<sigma> v i (tra.Union a b)"
    have ea: "env_agree (FV_tra a) m v" and eb: "env_agree (FV_tra b) m v"
      using ag by (auto simp: env_agree_def)
    show "ooomon_rt S \<pi> m i (tra.Union a b)"
    proof (cases "rdec \<pi> m i (tra.Union a b)")
      case True thus ?thesis by (rule rdec_ooomon)
    next
      case False
      have "(m, i) \<in> S a \<and> (m, i) \<in> S b" using coh_Union[OF coh s] False by blast
      thus ?thesis using Union sat ea eb by (auto simp: ooosat_def)
    qed
  qed
next
  case (Join a b)
  show ?case
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra (Join a b)) m v"
      and mon: "ooomon_rt S \<pi> m i (Join a b)"
    have "env_agree (FV_tra a) m v" and "env_agree (FV_tra b) m v"
      using ag by (auto simp: env_agree_def)
    thus "ooosat \<sigma> v i (Join a b)" using Join mon by (auto simp: ooosat_def)
  next
    fix m v i assume ag: "env_agree (FV_tra (Join a b)) m v"
      and s: "(m, i) \<in> S (Join a b)" and sat: "ooosat \<sigma> v i (Join a b)"
    have "env_agree (FV_tra a) m v" and "env_agree (FV_tra b) m v"
      using ag by (auto simp: env_agree_def)
    thus "ooomon_rt S \<pi> m i (Join a b)"
      using Join sat coh_Join[OF coh s] by (auto simp: ooosat_def)
  qed
next
  case (AntiJoin a b)
  show ?case
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra (AntiJoin a b)) m v"
      and mon: "ooomon_rt S \<pi> m i (AntiJoin a b)"
    have aga: "env_agree (FV_tra a) m v" and agb: "env_agree (FV_tra b) m v"
      using ag by (auto simp: env_agree_def)
    have sb: "(m, i) \<in> S b" using mon by simp
    have "ooosat \<sigma> v i a" using AntiJoin mon aga by (auto simp: ooosat_def)
    moreover have "\<not> ooosat \<sigma> v i b" using AntiJoin mon agb sb by auto
    ultimately show "ooosat \<sigma> v i (AntiJoin a b)" by (auto simp: ooosat_def)
  next
    fix m v i assume ag: "env_agree (FV_tra (AntiJoin a b)) m v"
      and s: "(m, i) \<in> S (AntiJoin a b)" and sat: "ooosat \<sigma> v i (AntiJoin a b)"
    have aga: "env_agree (FV_tra a) m v" and agb: "env_agree (FV_tra b) m v"
      using ag by (auto simp: env_agree_def)
    have nb: "\<not> rdec \<pi> m i b"
    proof
      assume "rdec \<pi> m i b"
      hence "ooomon_rt S \<pi> m i b" unfolding rdec_def by (rule ooomon_rt_bot_le)
      hence "ooosat \<sigma> v i b" using AntiJoin agb by blast
      thus False using sat by (auto simp: ooosat_def)
    qed
    have sa: "(m, i) \<in> S a" and sb: "(m, i) \<in> S b"
      using coh_AntiJoin_absent[OF coh s nb] by auto
    have "ooomon_rt S \<pi> m i a" using AntiJoin sat sa aga by (auto simp: ooosat_def)
    moreover have "\<not> ooomon_rt S \<pi> m i b" using AntiJoin sat agb by (auto simp: ooosat_def)
    ultimately show "ooomon_rt S \<pi> m i (AntiJoin a b)" using sb by auto
  qed
next
  case (Exists a)
  show ?case
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra (Exists a)) m v"
      and mon: "ooomon_rt S \<pi> m i (Exists a)"
    from mon obtain z where z: "ooomon_rt S \<pi> (case_nat (Some z) m) i a" by auto
    have "env_agree (FV_tra a) (case_nat (Some z) m) (z # v)" using ag by (rule env_agree_Exists)
    with Exists z have "ooosat \<sigma> (z # v) i a" by auto
    thus "ooosat \<sigma> v i (Exists a)" by (auto simp: ooosat_def)
  next
    fix m v i assume ag: "env_agree (FV_tra (Exists a)) m v"
      and s: "(m, i) \<in> S (Exists a)" and sat: "ooosat \<sigma> v i (Exists a)"
    from sat obtain z where z: "ooosat \<sigma> (z # v) i a" by (auto simp: ooosat_def)
    show "ooomon_rt S \<pi> m i (Exists a)"
    proof (cases "rdec \<pi> m i (Exists a)")
      case True thus ?thesis by (rule rdec_ooomon)
    next
      case False
      have "env_agree (FV_tra a) (case_nat (Some z) m) (z # v)"
        using ag by (rule env_agree_Exists)
      moreover have "(case_nat (Some z) m, i) \<in> S a"
        by (rule coh_Exists_absent[OF coh s False])
      ultimately have "ooomon_rt S \<pi> (case_nat (Some z) m) i a" using Exists z by auto
      thus ?thesis by auto
    qed
  qed
next
  case (Next Iv a)
  show ?case
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra (Next Iv a)) m v"
      and mon: "ooomon_rt S \<pi> m i (Next Iv a)"
    have aga: "env_agree (FV_tra a) m v" using ag by (auto simp: env_agree_def)
    have "mem (\<tau> \<sigma> (Suc i) - \<tau> \<sigma> i) Iv"
      using mon rembed_rlower_le[OF emb] rembed_le_rupper[OF emb] by auto
    moreover have "ooosat \<sigma> v (Suc i) a" using Next mon aga by auto
    ultimately show "ooosat \<sigma> v i (Next Iv a)" by (auto simp: ooosat_def)
  next
    fix m v i assume ag: "env_agree (FV_tra (Next Iv a)) m v"
      and s: "(m, i) \<in> S (Next Iv a)" and sat: "ooosat \<sigma> v i (Next Iv a)"
    have aga: "env_agree (FV_tra a) m v" using ag by (auto simp: env_agree_def)
    show "ooomon_rt S \<pi> m i (Next Iv a)"
    proof (cases "rdec \<pi> m i (Next Iv a)")
      case True thus ?thesis by (rule rdec_ooomon)
    next
      case False
      have ti: "r\<tau> \<pi> i \<noteq> None" and ts: "r\<tau> \<pi> (Suc i) \<noteq> None" and sa: "(m, Suc i) \<in> S a"
        using coh_Next_absent[OF coh s False] by auto
      have mem: "mem (\<tau> \<sigma> (Suc i) - \<tau> \<sigma> i) Iv" using sat by (auto simp: ooosat_def)
      have "ooomon_rt S \<pi> m (Suc i) a" using Next sat sa aga by (auto simp: ooosat_def)
      thus ?thesis using rts_cond_collapse_fut[OF ti ts emb mem] by auto
    qed
  qed
next
  case (Prev Iv a)
  show ?case
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra (Prev Iv a)) m v"
      and mon: "ooomon_rt S \<pi> m i (Prev Iv a)"
    have aga: "env_agree (FV_tra a) m v" using ag by (auto simp: env_agree_def)
    show "ooosat \<sigma> v i (Prev Iv a)"
      using Prev mon aga rembed_rlower_le[OF emb] rembed_le_rupper[OF emb]
      by (auto simp: ooosat_def split: nat.splits)
  next
    fix m v i assume ag: "env_agree (FV_tra (Prev Iv a)) m v"
      and s: "(m, i) \<in> S (Prev Iv a)" and sat: "ooosat \<sigma> v i (Prev Iv a)"
    have aga: "env_agree (FV_tra a) m v" using ag by (auto simp: env_agree_def)
    from sat obtain j where ij: "i = Suc j" by (auto simp: ooosat_def split: nat.splits)
    show "ooomon_rt S \<pi> m i (Prev Iv a)"
    proof (cases "rdec \<pi> m i (Prev Iv a)")
      case True thus ?thesis by (rule rdec_ooomon)
    next
      case False
      have ti: "r\<tau> \<pi> i \<noteq> None" and tj: "r\<tau> \<pi> j \<noteq> None" and sa: "(m, j) \<in> S a"
        using coh_Prev_absent[OF coh s False] ij by auto
      have mem: "mem (\<tau> \<sigma> i - \<tau> \<sigma> j) Iv" using sat ij by (auto simp: ooosat_def)
      have "ooomon_rt S \<pi> m j a" using Prev sat sa ij aga by (auto simp: ooosat_def)
      thus ?thesis using ij rts_cond_collapse[OF ti tj emb mem] by auto
    qed
  qed
next
  case (Since a Iv b)
  show ?case
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra (Since a Iv b)) m v"
      and mon: "ooomon_rt S \<pi> m i (Since a Iv b)"
    have aga: "env_agree (FV_tra a) m v" and agb: "env_agree (FV_tra b) m v"
      using ag by (auto simp: env_agree_def)
    from mon obtain j where ji: "j \<le> i"
      and ts: "\<forall>t t'. rlower \<pi> i \<le> t \<longrightarrow> enat t \<le> rupper \<pi> i \<longrightarrow>
                      rlower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> rupper \<pi> j \<longrightarrow> mem (t - t') Iv"
      and mb: "ooomon_rt S \<pi> m j b" and ma: "\<forall>k \<in> {j<..i}. ooomon_rt S \<pi> m k a" by auto
    have mem: "mem (\<tau> \<sigma> i - \<tau> \<sigma> j) Iv"
      using ts rembed_rlower_le[OF emb] rembed_le_rupper[OF emb] by blast
    have "ooosat \<sigma> v j b" using Since mb agb by auto
    moreover have "\<And>k. k \<in> {j<..i} \<Longrightarrow> ooosat \<sigma> v k a" using Since ma aga by auto
    ultimately show "ooosat \<sigma> v i (Since a Iv b)" using ji mem by (auto simp: ooosat_def)
  next
    fix m v i assume ag: "env_agree (FV_tra (Since a Iv b)) m v"
      and s: "(m, i) \<in> S (Since a Iv b)" and sat: "ooosat \<sigma> v i (Since a Iv b)"
    have aga: "env_agree (FV_tra a) m v" and agb: "env_agree (FV_tra b) m v"
      using ag by (auto simp: env_agree_def)
    from sat obtain j where ji: "j \<le> i" and mem: "mem (\<tau> \<sigma> i - \<tau> \<sigma> j) Iv"
      and sb: "ooosat \<sigma> v j b" and sa: "\<forall>k \<in> {j<..i}. ooosat \<sigma> v k a"
      by (auto simp: ooosat_def)
    have jr: "j \<in> nreach_past \<pi> Iv i" using nreach_past_witness[OF emb ji mem] .
    show "ooomon_rt S \<pi> m i (Since a Iv b)"
    proof (cases "rdec \<pi> m i (Since a Iv b)")
      case True thus ?thesis by (rule rdec_ooomon)
    next
      case False
      have ti: "r\<tau> \<pi> i \<noteq> None" and tj: "r\<tau> \<pi> j \<noteq> None" and csb: "(m, j) \<in> S b"
        and csa: "\<forall>k \<in> {j<..i}. (m, k) \<in> S a"
        using coh_Since_absent[OF coh s jr False] by auto
      have "ooomon_rt S \<pi> m j b" using Since sb agb csb by auto
      moreover have "\<And>k. k \<in> {j<..i} \<Longrightarrow> ooomon_rt S \<pi> m k a" using Since sa aga csa by auto
      ultimately show ?thesis using ji rts_cond_collapse[OF ti tj emb mem] by auto
    qed
  qed
next
  case (Until a Iv b)
  show ?case
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra (Until a Iv b)) m v"
      and mon: "ooomon_rt S \<pi> m i (Until a Iv b)"
    have aga: "env_agree (FV_tra a) m v" and agb: "env_agree (FV_tra b) m v"
      using ag by (auto simp: env_agree_def)
    from mon obtain j where ij: "i \<le> j"
      and ts: "\<forall>t t'. rlower \<pi> i \<le> t \<longrightarrow> enat t \<le> rupper \<pi> i \<longrightarrow>
                      rlower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> rupper \<pi> j \<longrightarrow> mem (t' - t) Iv"
      and mb: "ooomon_rt S \<pi> m j b" and ma: "\<forall>k \<in> {i..<j}. ooomon_rt S \<pi> m k a" by auto
    have mem: "mem (\<tau> \<sigma> j - \<tau> \<sigma> i) Iv"
      using ts rembed_rlower_le[OF emb] rembed_le_rupper[OF emb] by blast
    have "ooosat \<sigma> v j b" using Until mb agb by auto
    moreover have "\<And>k. k \<in> {i..<j} \<Longrightarrow> ooosat \<sigma> v k a" using Until ma aga by auto
    ultimately show "ooosat \<sigma> v i (Until a Iv b)" using ij mem by (auto simp: ooosat_def)
  next
    fix m v i assume ag: "env_agree (FV_tra (Until a Iv b)) m v"
      and s: "(m, i) \<in> S (Until a Iv b)" and sat: "ooosat \<sigma> v i (Until a Iv b)"
    have aga: "env_agree (FV_tra a) m v" and agb: "env_agree (FV_tra b) m v"
      using ag by (auto simp: env_agree_def)
    from sat obtain j where ij: "i \<le> j" and mem: "mem (\<tau> \<sigma> j - \<tau> \<sigma> i) Iv"
      and sb: "ooosat \<sigma> v j b" and sa: "\<forall>k \<in> {i..<j}. ooosat \<sigma> v k a"
      by (auto simp: ooosat_def)
    have jr: "j \<in> nreach \<pi> Iv i" using nreach_witness[OF emb ij mem] .
    show "ooomon_rt S \<pi> m i (Until a Iv b)"
    proof (cases "rdec \<pi> m i (Until a Iv b)")
      case True thus ?thesis by (rule rdec_ooomon)
    next
      case False
      have ti: "r\<tau> \<pi> i \<noteq> None" and tj: "r\<tau> \<pi> j \<noteq> None" and csb: "(m, j) \<in> S b"
        and csa: "\<forall>k \<in> {i..<j}. (m, k) \<in> S a"
        using coh_Until_absent[OF coh s jr False] by auto
      have "ooomon_rt S \<pi> m j b" using Until sb agb csb by auto
      moreover have "\<And>k. k \<in> {i..<j} \<Longrightarrow> ooomon_rt S \<pi> m k a" using Until sa aga csa by auto
      ultimately show ?thesis using ij rts_cond_collapse_fut[OF ti tj emb mem] by auto
    qed
  qed
next
  case (NegSince a Iv b)
  show ?case
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra (NegSince a Iv b)) m v"
      and mon: "ooomon_rt S \<pi> m i (NegSince a Iv b)"
    have aga: "env_agree (FV_tra a) m v" and agb: "env_agree (FV_tra b) m v"
      using ag by (auto simp: env_agree_def)
    from mon obtain j where ji: "j \<le> i"
      and ts: "\<forall>t t'. rlower \<pi> i \<le> t \<longrightarrow> enat t \<le> rupper \<pi> i \<longrightarrow>
                      rlower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> rupper \<pi> j \<longrightarrow> mem (t - t') Iv"
      and mb: "ooomon_rt S \<pi> m j b"
      and ma: "\<forall>k \<in> {j<..i}. (m, k) \<in> S a \<and> \<not> ooomon_rt S \<pi> m k a" by auto
    have mem: "mem (\<tau> \<sigma> i - \<tau> \<sigma> j) Iv"
      using ts rembed_rlower_le[OF emb] rembed_le_rupper[OF emb] by blast
    have "ooosat \<sigma> v j b" using NegSince mb agb by auto
    moreover have "\<And>k. k \<in> {j<..i} \<Longrightarrow> \<not> ooosat \<sigma> v k a" using NegSince ma aga by blast
    ultimately show "ooosat \<sigma> v i (NegSince a Iv b)" using ji mem by (auto simp: ooosat_def)
  next
    fix m v i assume ag: "env_agree (FV_tra (NegSince a Iv b)) m v"
      and s: "(m, i) \<in> S (NegSince a Iv b)" and sat: "ooosat \<sigma> v i (NegSince a Iv b)"
    have aga: "env_agree (FV_tra a) m v" and agb: "env_agree (FV_tra b) m v"
      using ag by (auto simp: env_agree_def)
    from sat obtain j where ji: "j \<le> i" and mem: "mem (\<tau> \<sigma> i - \<tau> \<sigma> j) Iv"
      and sb: "ooosat \<sigma> v j b" and sa: "\<forall>k \<in> {j<..i}. \<not> ooosat \<sigma> v k a"
      by (auto simp: ooosat_def)
    have jr: "j \<in> nreach_past \<pi> Iv i" using nreach_past_witness[OF emb ji mem] .
    show "ooomon_rt S \<pi> m i (NegSince a Iv b)"
    proof (cases "rdec \<pi> m i (NegSince a Iv b)")
      case True thus ?thesis by (rule rdec_ooomon)
    next
      case rd: False
    have nk: "\<not> killed_past \<pi> m i a Iv"
    proof
      assume "killed_past \<pi> m i a Iv"
      then obtain k where k: "k \<in> {j<..i}" and p: "rdec \<pi> m k a"
        using jr unfolding killed_past_def by blast
      have "ooomon_rt S \<pi> m k a" using p unfolding rdec_def by (rule ooomon_rt_bot_le)
      hence "ooosat \<sigma> v k a" using NegSince aga by blast
      thus False using sa k by auto
    qed
    have ti: "r\<tau> \<pi> i \<noteq> None" and tj: "r\<tau> \<pi> j \<noteq> None" and csb: "(m, j) \<in> S b"
      and csa: "\<forall>k \<in> {j<..i}. (m, k) \<in> S a"
      using coh_NegSince_absent[OF coh s jr nk rd] by auto
    have "ooomon_rt S \<pi> m j b" using NegSince sb agb csb by auto
    moreover have "\<And>k. k \<in> {j<..i} \<Longrightarrow> (m, k) \<in> S a \<and> \<not> ooomon_rt S \<pi> m k a"
    proof -
      fix k assume k: "k \<in> {j<..i}"
      have kwa: "(m, k) \<in> S a" using k csa by auto
      have nsa: "\<not> ooosat \<sigma> v k a" using sa k by auto
      have "ooomon_rt S \<pi> m k a \<Longrightarrow> ooosat \<sigma> v k a" using NegSince(1) aga by blast
      thus "(m, k) \<in> S a \<and> \<not> ooomon_rt S \<pi> m k a" using kwa nsa by auto
    qed
    ultimately show ?thesis using ji rts_cond_collapse[OF ti tj emb mem] by auto
    qed
  qed
next
  case (NegUntil a Iv b)
  show ?case
  proof (intro conjI allI impI)
    fix m v i assume ag: "env_agree (FV_tra (NegUntil a Iv b)) m v"
      and mon: "ooomon_rt S \<pi> m i (NegUntil a Iv b)"
    have aga: "env_agree (FV_tra a) m v" and agb: "env_agree (FV_tra b) m v"
      using ag by (auto simp: env_agree_def)
    from mon obtain j where ij: "i \<le> j"
      and ts: "\<forall>t t'. rlower \<pi> i \<le> t \<longrightarrow> enat t \<le> rupper \<pi> i \<longrightarrow>
                      rlower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> rupper \<pi> j \<longrightarrow> mem (t' - t) Iv"
      and mb: "ooomon_rt S \<pi> m j b"
      and ma: "\<forall>k \<in> {i..<j}. (m, k) \<in> S a \<and> \<not> ooomon_rt S \<pi> m k a" by auto
    have mem: "mem (\<tau> \<sigma> j - \<tau> \<sigma> i) Iv"
      using ts rembed_rlower_le[OF emb] rembed_le_rupper[OF emb] by blast
    have "ooosat \<sigma> v j b" using NegUntil mb agb by auto
    moreover have "\<And>k. k \<in> {i..<j} \<Longrightarrow> \<not> ooosat \<sigma> v k a" using NegUntil ma aga by blast
    ultimately show "ooosat \<sigma> v i (NegUntil a Iv b)" using ij mem by (auto simp: ooosat_def)
  next
    fix m v i assume ag: "env_agree (FV_tra (NegUntil a Iv b)) m v"
      and s: "(m, i) \<in> S (NegUntil a Iv b)" and sat: "ooosat \<sigma> v i (NegUntil a Iv b)"
    have aga: "env_agree (FV_tra a) m v" and agb: "env_agree (FV_tra b) m v"
      using ag by (auto simp: env_agree_def)
    from sat obtain j where ij: "i \<le> j" and mem: "mem (\<tau> \<sigma> j - \<tau> \<sigma> i) Iv"
      and sb: "ooosat \<sigma> v j b" and sa: "\<forall>k \<in> {i..<j}. \<not> ooosat \<sigma> v k a"
      by (auto simp: ooosat_def)
    have jr: "j \<in> nreach \<pi> Iv i" using nreach_witness[OF emb ij mem] .
    show "ooomon_rt S \<pi> m i (NegUntil a Iv b)"
    proof (cases "rdec \<pi> m i (NegUntil a Iv b)")
      case True thus ?thesis by (rule rdec_ooomon)
    next
      case rd: False
    have nk: "\<not> killed_fut \<pi> m i a Iv"
    proof
      assume "killed_fut \<pi> m i a Iv"
      then obtain k where k: "k \<in> {i..<j}" and p: "rdec \<pi> m k a"
        using jr unfolding killed_fut_def by blast
      have "ooomon_rt S \<pi> m k a" using p unfolding rdec_def by (rule ooomon_rt_bot_le)
      hence "ooosat \<sigma> v k a" using NegUntil aga by blast
      thus False using sa k by auto
    qed
    have ti: "r\<tau> \<pi> i \<noteq> None" and tj: "r\<tau> \<pi> j \<noteq> None" and csb: "(m, j) \<in> S b"
      and csa: "\<forall>k \<in> {i..<j}. (m, k) \<in> S a"
      using coh_NegUntil_absent[OF coh s jr nk rd] by auto
    have "ooomon_rt S \<pi> m j b" using NegUntil sb agb csb by auto
    moreover have "\<And>k. k \<in> {i..<j} \<Longrightarrow> (m, k) \<in> S a \<and> \<not> ooomon_rt S \<pi> m k a"
    proof -
      fix k assume k: "k \<in> {i..<j}"
      have kwa: "(m, k) \<in> S a" using k csa by auto
      have nsa: "\<not> ooosat \<sigma> v k a" using sa k by auto
      have "ooomon_rt S \<pi> m k a \<Longrightarrow> ooosat \<sigma> v k a" using NegUntil(1) aga by blast
      thus "(m, k) \<in> S a \<and> \<not> ooomon_rt S \<pi> m k a" using kwa nsa by auto
    qed
    ultimately show ?thesis using ij rts_cond_collapse_fut[OF ti tj emb mem] by auto
    qed
  qed
qed

text \<open>The two legs, separated.  Soundness does not depend on the verdict being SETTLED: the
  hypothesis @{term "(m, i) \<in> S \<alpha>"} is absent, so what the monitor reports is true of every
  completion whether or not the trace has committed to that verdict.

  It does still require the family to be COHERENT, and unavoidably so.  The soundness of an
  @{const AntiJoin} rests on the completeness of its right argument: the monitor may report
  @{term "\<alpha> \<and> \<not> \<beta>"} only because it has established that @{term \<beta>} would have been reported had
  it held, and that is a completeness claim, discharged by the settledness guard.  Soundness and
  completeness can be STATED apart but not PROVED apart, which is why the theorem above is a
  single induction.

  Completeness is where the refinement lives, and its hypothesis is now a statement about the
  single verdict being claimed rather than about the whole prefix beneath it.\<close>

theorem ooomon_rt_sound:
  "ooomon_rt S \<pi> m i \<alpha> \<Longrightarrow> rembed \<pi> \<sigma> \<Longrightarrow> coherent_rt \<pi> S \<Longrightarrow>
   env_agree (FV_tra \<alpha>) m v \<Longrightarrow> ooosat \<sigma> v i \<alpha>"
  using ooomon_rt_sound_complete by blast

theorem ooomon_rt_complete:
  "ooosat \<sigma> v i \<alpha> \<Longrightarrow> (m, i) \<in> S \<alpha> \<Longrightarrow> rembed \<pi> \<sigma> \<Longrightarrow> coherent_rt \<pi> S \<Longrightarrow>
   env_agree (FV_tra \<alpha>) m v \<Longrightarrow> ooomon_rt S \<pi> m i \<alpha>"
  using ooomon_rt_sound_complete by blast

section \<open>Verdicts are stable under enlarging the notion\<close>

text \<open>Reading the hierarchy as a scale of how MUCH is decided presupposes that moving up it never
  changes how something already decided came out.  That is not structural monotonicity, and it
  cannot be.  The family occurs positively in the guard of the @{const AntiJoin} clause and
  negatively inside the negated child of the same clause, and again in both negated window
  clauses, so @{const ooomon_rt} is neither monotone nor antitone in its first argument.

  What holds instead is agreement at settled pairs, and it holds for the reason the two legs
  above hold.  Both families answer the completion there, so they answer each other.  The
  hypothesis @{term "(m, i) \<in> S \<alpha>"} is exactly the one completeness already needs, and the
  embedding is the one soundness already needs.\<close>

theorem rt_verdict_stable:
  assumes emb: "rembed \<pi> \<sigma>"
      and cS: "coherent_rt \<pi> S" and cS': "coherent_rt \<pi> S'"
      and le: "\<And>\<psi>. S \<psi> \<subseteq> S' \<psi>"
      and ag: "env_agree (FV_tra \<alpha>) m v"
      and st: "(m, i) \<in> S \<alpha>"
    shows "ooomon_rt S \<pi> m i \<alpha> \<longleftrightarrow> ooomon_rt S' \<pi> m i \<alpha>"
proof -
  have st': "(m, i) \<in> S' \<alpha>" using st le by blast
  show ?thesis
  proof
    assume "ooomon_rt S \<pi> m i \<alpha>"
    hence "ooosat \<sigma> v i \<alpha>" using emb cS ag by (rule ooomon_rt_sound)
    thus "ooomon_rt S' \<pi> m i \<alpha>" using st' emb cS' ag by (rule ooomon_rt_complete)
  next
    assume "ooomon_rt S' \<pi> m i \<alpha>"
    hence "ooosat \<sigma> v i \<alpha>" using emb cS' ag by (rule ooomon_rt_sound)
    thus "ooomon_rt S \<pi> m i \<alpha>" using st emb cS ag by (rule ooomon_rt_complete)
  qed
qed

section \<open>The finest coherent family\<close>

text \<open>Every condition of @{const coherent_rt} is an upper bound on @{term "S \<phi>"} whose right-hand
  side mentions @{term S} only at proper subformulas, and only positively.  Coherence is therefore
  a licence and not an obligation: a family may always claim less than the trace would allow, and
  the empty family satisfies every condition while deciding nothing.  Reading each inclusion as an
  equation gives the family that exhausts the licence, defined by structural recursion on the
  formula.\<close>

primrec finest_rt :: "(Formula.name \<times> event_data list) rtrace \<Rightarrow> event_data settled" where
  "finest_rt \<pi> (Pred r ts) = {(v, i). ((r, map (eval_trm v) ts), i) \<in> rsettled \<pi> \<or>
                                       (r, map (eval_trm v) ts) \<in> r\<Gamma> \<pi> i}"
| "finest_rt \<pi> (ExtendEq \<alpha> x t) = finest_rt \<pi> \<alpha>"
| "finest_rt \<pi> (FilterEq \<alpha> n t1 t2) = finest_rt \<pi> \<alpha>"
| "finest_rt \<pi> (Equality t1 t2) = {(v, i). r\<tau> \<pi> i \<noteq> None}"
| "finest_rt \<pi> (tra.Union \<alpha> \<beta>) =
     (finest_rt \<pi> \<alpha> \<inter> finest_rt \<pi> \<beta>) \<union> {(v, i). rdec \<pi> v i (tra.Union \<alpha> \<beta>)}"
| "finest_rt \<pi> (Join \<alpha> \<beta>) = finest_rt \<pi> \<alpha> \<inter> finest_rt \<pi> \<beta>"
| "finest_rt \<pi> (AntiJoin \<alpha> \<beta>) =
     (finest_rt \<pi> \<alpha> \<inter> finest_rt \<pi> \<beta>) \<union> {(v, i). rdec \<pi> v i \<beta>}"
| "finest_rt \<pi> (Exists \<alpha>) =
     {(v, i). \<forall>z. (case_nat (Some z) v, i) \<in> finest_rt \<pi> \<alpha>} \<union>
     {(v, i). rdec \<pi> v i (Exists \<alpha>)}"
| "finest_rt \<pi> (Next I \<beta>) =
     {(v, i). r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> (Suc i) \<noteq> None \<and> (v, Suc i) \<in> finest_rt \<pi> \<beta>} \<union>
     {(v, i). rdec \<pi> v i (Next I \<beta>)}"
| "finest_rt \<pi> (Prev I \<beta>) =
     {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
              (\<forall>j. i = Suc j \<longrightarrow> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> finest_rt \<pi> \<beta>)} \<union>
     {(v, i). rdec \<pi> v i (Prev I \<beta>)}"
| "finest_rt \<pi> (Since \<alpha> I \<beta>) =
     {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
              (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> finest_rt \<pi> \<beta> \<and>
                 (\<forall>k \<in> {j <.. i}. (v, k) \<in> finest_rt \<pi> \<alpha>))} \<union>
     {(v, i). rdec \<pi> v i (Since \<alpha> I \<beta>)}"
| "finest_rt \<pi> (Until \<alpha> I \<beta>) =
     {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
              (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> finest_rt \<pi> \<beta> \<and>
                 (\<forall>k \<in> {i ..< j}. (v, k) \<in> finest_rt \<pi> \<alpha>))} \<union>
     {(v, i). rdec \<pi> v i (Until \<alpha> I \<beta>)}"
| "finest_rt \<pi> (NegSince \<alpha> I \<beta>) =
     {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
              (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> finest_rt \<pi> \<beta> \<and>
                 (\<forall>k \<in> {j <.. i}. (v, k) \<in> finest_rt \<pi> \<alpha>))} \<union>
     {(v, i). killed_past \<pi> v i \<alpha> I} \<union> {(v, i). rdec \<pi> v i (NegSince \<alpha> I \<beta>)}"
| "finest_rt \<pi> (NegUntil \<alpha> I \<beta>) =
     {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
              (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> finest_rt \<pi> \<beta> \<and>
                 (\<forall>k \<in> {i ..< j}. (v, k) \<in> finest_rt \<pi> \<alpha>))} \<union>
     {(v, i). killed_fut \<pi> v i \<alpha> I} \<union> {(v, i). rdec \<pi> v i (NegUntil \<alpha> I \<beta>)}"

text \<open>It satisfies every condition, each of which has become an identity.\<close>

theorem coherent_rt_finest: "coherent_rt \<pi> (finest_rt \<pi>)"
  unfolding coherent_rt_def by auto

text \<open>The empty family satisfies every condition and decides nothing, so it sits at the bottom
  of the licence while @{const finest_rt} sits at the top.\<close>

corollary coherent_rt_bot: "coherent_rt \<pi> (\<lambda>_. {})"
  unfolding coherent_rt_def by simp

text \<open>And @{const finest_rt} is the greatest coherent family: every family a source may legally
  supply is contained in it.  The induction is on the formula, and each case reads the relevant
  inclusion off @{const coherent_rt} at the case's own arguments and composes it with the induction
  hypotheses.  Coherence is therefore an interval, with @{term "\<lambda>_. {}"} at the bottom and
  @{const finest_rt} at the top, and every notion of the hierarchy is a point inside it.\<close>

theorem coherent_rt_le_finest:
  assumes c: "coherent_rt \<pi> S"
  shows "S \<phi> \<subseteq> finest_rt \<pi> \<phi>"
proof (induction \<phi>)
  case (Pred r ts)
  have "S (Pred r ts) \<subseteq> {(v, i). ((r, map (eval_trm v) ts), i) \<in> rsettled \<pi> \<or>
                                  (r, map (eval_trm v) ts) \<in> r\<Gamma> \<pi> i}"
    using c unfolding coherent_rt_def by auto
  thus ?case by simp
next
  case (ExtendEq \<alpha> x t)
  have "S (ExtendEq \<alpha> x t) \<subseteq> S \<alpha>" using c unfolding coherent_rt_def by auto
  with ExtendEq.IH show ?case by simp
next
  case (FilterEq \<alpha> n t1 t2)
  have "S (FilterEq \<alpha> n t1 t2) \<subseteq> S \<alpha>" using c unfolding coherent_rt_def by auto
  with FilterEq.IH show ?case by simp
next
  case (Equality t1 t2)
  have "S (Equality t1 t2) \<subseteq> {(v, i). r\<tau> \<pi> i \<noteq> None}"
    using c unfolding coherent_rt_def by auto
  thus ?case by simp
next
  case (Union \<alpha> \<beta>)
  have "S (tra.Union \<alpha> \<beta>) \<subseteq> (S \<alpha> \<inter> S \<beta>) \<union> {(v, i). rdec \<pi> v i (tra.Union \<alpha> \<beta>)}"
    using c unfolding coherent_rt_def by auto
  with Union.IH show ?case by auto
next
  case (Join \<alpha> \<beta>)
  have "S (Join \<alpha> \<beta>) \<subseteq> S \<alpha> \<inter> S \<beta>" using c unfolding coherent_rt_def by auto
  with Join.IH show ?case by auto
next
  case (AntiJoin \<alpha> \<beta>)
  have "S (AntiJoin \<alpha> \<beta>) \<subseteq> (S \<alpha> \<inter> S \<beta>) \<union> {(v, i). rdec \<pi> v i \<beta>}" using c unfolding coherent_rt_def by auto
  with AntiJoin.IH show ?case by auto
next
  case (Exists \<alpha>)
  have "S (Exists \<alpha>) \<subseteq> {(v, i). \<forall>z. (case_nat (Some z) v, i) \<in> S \<alpha>} \<union> {(v, i). rdec \<pi> v i (Exists \<alpha>)}"
    using c unfolding coherent_rt_def by auto
  with Exists.IH show ?case by auto
next
  case (Next I \<beta>)
  have "S (Next I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> (Suc i) \<noteq> None \<and> (v, Suc i) \<in> S \<beta>} \<union> {(v, i). rdec \<pi> v i (Next I \<beta>)}"
    using c unfolding coherent_rt_def by auto
  with Next.IH show ?case by auto
next
  case (Prev I \<beta>)
  have "S (Prev I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                 (\<forall>j. i = Suc j \<longrightarrow> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta>)} \<union> {(v, i). rdec \<pi> v i (Prev I \<beta>)}"
    using c unfolding coherent_rt_def by auto
  with Prev.IH show ?case by auto
next
  case (Since \<alpha> I \<beta>)
  have "S (Since \<alpha> I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                 (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                    (\<forall>k \<in> {j <.. i}. (v, k) \<in> S \<alpha>))} \<union> {(v, i). rdec \<pi> v i (Since \<alpha> I \<beta>)}"
    using c unfolding coherent_rt_def by auto
  with Since.IH show ?case by (auto simp: subset_eq)
next
  case (Until \<alpha> I \<beta>)
  have "S (Until \<alpha> I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                 (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                    (\<forall>k \<in> {i ..< j}. (v, k) \<in> S \<alpha>))} \<union> {(v, i). rdec \<pi> v i (Until \<alpha> I \<beta>)}"
    using c unfolding coherent_rt_def by auto
  with Until.IH show ?case by (auto simp: subset_eq)
next
  case (NegSince \<alpha> I \<beta>)
  have "S (NegSince \<alpha> I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                 (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                    (\<forall>k \<in> {j <.. i}. (v, k) \<in> S \<alpha>))} \<union> {(v, i). killed_past \<pi> v i \<alpha> I} \<union> {(v, i). rdec \<pi> v i (NegSince \<alpha> I \<beta>)}"
    using c unfolding coherent_rt_def by auto
  with NegSince.IH show ?case by (auto simp: subset_eq)
next
  case (NegUntil \<alpha> I \<beta>)
  have "S (NegUntil \<alpha> I \<beta>) \<subseteq>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                 (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S \<beta> \<and>
                    (\<forall>k \<in> {i ..< j}. (v, k) \<in> S \<alpha>))} \<union> {(v, i). killed_fut \<pi> v i \<alpha> I} \<union> {(v, i). rdec \<pi> v i (NegUntil \<alpha> I \<beta>)}"
    using c unfolding coherent_rt_def by auto
  with NegUntil.IH show ?case by (auto simp: subset_eq)
qed

text \<open>With the positive channel open at every constructor where it is not absorbed, the record
  fragment sits inside the top in full: everything presence and timestamps decide is claimable.
  This is what makes @{const finest_rt} the top of the record-inclusive licence rather than of
  an arbitrary one.\<close>

lemma rdec_le_finest: "rdec \<pi> v i \<phi> \<Longrightarrow> (v, i) \<in> finest_rt \<pi> \<phi>"
proof (induction \<phi> arbitrary: v i)
  case (ExtendEq \<alpha> x t)
  thus ?case by (simp add: rdec_def)
next
  case (FilterEq \<alpha> n t1 t2)
  thus ?case by (simp add: rdec_def)
next
  case (Join \<alpha> \<beta>)
  thus ?case by (simp add: rdec_def)
qed (auto simp: rdec_def)

corollary finest_rt_rextends:
  assumes e: "rextends \<pi>' \<pi>"
  shows "finest_rt \<pi> \<phi> \<subseteq> finest_rt \<pi>' \<phi>"
  using coherent_rt_le_finest[OF coherent_rt_rextends[OF e coherent_rt_finest]] .

corollary ooomon_rt_sound_finest:
  "ooomon_rt (finest_rt \<pi>) \<pi> m i \<alpha> \<Longrightarrow> rembed \<pi> \<sigma> \<Longrightarrow>
   env_agree (FV_tra \<alpha>) m v \<Longrightarrow> ooosat \<sigma> v i \<alpha>"
  using ooomon_rt_sound coherent_rt_finest by blast

corollary ooomon_rt_complete_finest:
  "ooosat \<sigma> v i \<alpha> \<Longrightarrow> (m, i) \<in> finest_rt \<pi> \<alpha> \<Longrightarrow> rembed \<pi> \<sigma> \<Longrightarrow>
   env_agree (FV_tra \<alpha>) m v \<Longrightarrow> ooomon_rt (finest_rt \<pi>) \<pi> m i \<alpha>"
  using ooomon_rt_complete coherent_rt_finest by blast

text \<open>One corner of the licence is empty, and it is empty for every family at once.  A
  right-unbounded future operator reaches every later time-point, while a trace dates only
  finitely many, so the condition for @{const Until} cannot be met at any pair whatsoever.  The
  rungs of the hierarchy therefore differ only about the bounded operators.  At an unbounded
  eventuality no notion decides anything beyond what the record decides positively, which is
  the formal counterpart of the observation that such a formula has finite witnesses but no
  finite refutation.

  The negated dual is now weaker, and instructively so.  Derived claims give the one way an
  unbounded negated eventuality CAN be decided: not by waiting, which never terminates, but by
  the record already refuting every candidate window.  So the claims available there are exactly
  the derived ones.\<close>

lemma coherent_rt_Until_unbounded:
  assumes c: "coherent_rt \<pi> S" and I: "right I = \<infinity>"
  shows "S (Until \<alpha> I \<beta>) \<subseteq> {(v, i). rdec \<pi> v i (Until \<alpha> I \<beta>)}"
proof (rule subsetI)
  fix p assume p: "p \<in> S (Until \<alpha> I \<beta>)"
  obtain m i where vi: "p = (m, i)" by (cases p) auto
  show "p \<in> {(v, i). rdec \<pi> v i (Until \<alpha> I \<beta>)}"
  proof (cases "rdec \<pi> m i (Until \<alpha> I \<beta>)")
    case True thus ?thesis unfolding vi by simp
  next
    case False
    have jn: "Suc (max i (rlength \<pi>)) \<in> nreach \<pi> I i"
      by (rule nreach_unbounded[OF I]) simp_all
    have "r\<tau> \<pi> (Suc (max i (rlength \<pi>))) \<noteq> None"
      using coh_Until_absent[OF c p[unfolded vi] jn False] by blast
    hence "Suc (max i (rlength \<pi>)) < rlength \<pi>" by (rule r\<tau>_rlength)
    thus ?thesis by simp
  qed
qed

lemma coherent_rt_NegUntil_unbounded:
  assumes c: "coherent_rt \<pi> S" and I: "right I = \<infinity>"
  shows "S (NegUntil \<alpha> I \<beta>) \<subseteq> {(v, i). killed_fut \<pi> v i \<alpha> I} \<union>
         {(v, i). rdec \<pi> v i (NegUntil \<alpha> I \<beta>)}"
proof (rule subsetI)
  fix p assume p: "p \<in> S (NegUntil \<alpha> I \<beta>)"
  obtain m i where vi: "p = (m, i)" by (cases p) auto
  show "p \<in> {(v, i). killed_fut \<pi> v i \<alpha> I} \<union> {(v, i). rdec \<pi> v i (NegUntil \<alpha> I \<beta>)}"
  proof (cases "rdec \<pi> m i (NegUntil \<alpha> I \<beta>)")
    case True thus ?thesis unfolding vi by simp
  next
    case rd: False
    show ?thesis
    proof (cases "killed_fut \<pi> m i \<alpha> I")
      case True thus ?thesis unfolding vi by simp
    next
      case False
      have jn: "Suc (max i (rlength \<pi>)) \<in> nreach \<pi> I i"
        by (rule nreach_unbounded[OF I]) simp_all
      have "r\<tau> \<pi> (Suc (max i (rlength \<pi>))) \<noteq> None"
        using coh_NegUntil_absent[OF c p[unfolded vi] jn False rd] by blast
      hence "Suc (max i (rlength \<pi>)) < rlength \<pi>" by (rule r\<tau>_rlength)
      thus ?thesis by simp
    qed
  qed
qed

corollary finest_rt_Until_unbounded:
  "right I = \<infinity> \<Longrightarrow>
     finest_rt \<pi> (Until \<alpha> I \<beta>) \<subseteq> {(v, i). rdec \<pi> v i (Until \<alpha> I \<beta>)}"
  using coherent_rt_Until_unbounded[OF coherent_rt_finest] .

corollary finest_rt_NegUntil_unbounded:
  "right I = \<infinity> \<Longrightarrow>
     finest_rt \<pi> (NegUntil \<alpha> I \<beta>) \<subseteq>
       {(v, i). killed_fut \<pi> v i \<alpha> I} \<union> {(v, i). rdec \<pi> v i (NegUntil \<alpha> I \<beta>)}"
  using coherent_rt_NegUntil_unbounded[OF coherent_rt_finest] .

text \<open>Every right-hand side is monotone in the family, so two coherent families may be
  combined.  Claims from independent sources, the observed system and an operator among them, can
  therefore be taken together without leaving the licence.\<close>

lemma coherent_rt_sup:
  assumes c1: "coherent_rt \<pi> S1" and c2: "coherent_rt \<pi> S2"
  shows "coherent_rt \<pi> (\<lambda>\<phi>. S1 \<phi> \<union> S2 \<phi>)"
  unfolding coherent_rt_def
proof (intro conjI allI, goal_cases)
  case (1 r ts)
  have a: "S1 (Pred r ts) \<subseteq> {(v, i). ((r, map (eval_trm v) ts), i) \<in> rsettled \<pi> \<or>
              (r, map (eval_trm v) ts) \<in> r\<Gamma> \<pi> i}"
    using c1 unfolding coherent_rt_def by auto
  have b: "S2 (Pred r ts) \<subseteq> {(v, i). ((r, map (eval_trm v) ts), i) \<in> rsettled \<pi> \<or>
              (r, map (eval_trm v) ts) \<in> r\<Gamma> \<pi> i}"
    using c2 unfolding coherent_rt_def by auto
  from a b show ?case by (auto simp: subset_eq)
next
  case (2 t1 t2)
  have a: "S1 (Equality t1 t2) \<subseteq> {(v, i). r\<tau> \<pi> i \<noteq> None}"
    using c1 unfolding coherent_rt_def by auto
  have b: "S2 (Equality t1 t2) \<subseteq> {(v, i). r\<tau> \<pi> i \<noteq> None}"
    using c2 unfolding coherent_rt_def by auto
  from a b show ?case by (auto simp: subset_eq)
next
  case (3 \<alpha> x t)
  have a: "S1 (ExtendEq \<alpha> x t) \<subseteq> S1 \<alpha>"
    using c1 unfolding coherent_rt_def by auto
  have b: "S2 (ExtendEq \<alpha> x t) \<subseteq> S2 \<alpha>"
    using c2 unfolding coherent_rt_def by auto
  from a b show ?case by (auto simp: subset_eq)
next
  case (4 \<alpha> n t1 t2)
  have a: "S1 (FilterEq \<alpha> n t1 t2) \<subseteq> S1 \<alpha>"
    using c1 unfolding coherent_rt_def by auto
  have b: "S2 (FilterEq \<alpha> n t1 t2) \<subseteq> S2 \<alpha>"
    using c2 unfolding coherent_rt_def by auto
  from a b show ?case by (auto simp: subset_eq)
next
  case (5 \<alpha> \<beta>)
  have a: "S1 (tra.Union \<alpha> \<beta>) \<subseteq> (S1 \<alpha> \<inter> S1 \<beta>) \<union> {(v, i). rdec \<pi> v i (tra.Union \<alpha> \<beta>)}"
    using c1 unfolding coherent_rt_def by auto
  have b: "S2 (tra.Union \<alpha> \<beta>) \<subseteq> (S2 \<alpha> \<inter> S2 \<beta>) \<union> {(v, i). rdec \<pi> v i (tra.Union \<alpha> \<beta>)}"
    using c2 unfolding coherent_rt_def by auto
  from a b show ?case by (auto simp: subset_eq)
next
  case (6 \<alpha> \<beta>)
  have a: "S1 (Join \<alpha> \<beta>) \<subseteq> S1 \<alpha> \<inter> S1 \<beta>"
    using c1 unfolding coherent_rt_def by auto
  have b: "S2 (Join \<alpha> \<beta>) \<subseteq> S2 \<alpha> \<inter> S2 \<beta>"
    using c2 unfolding coherent_rt_def by auto
  from a b show ?case by (auto simp: subset_eq)
next
  case (7 \<alpha> \<beta>)
  have a: "S1 (AntiJoin \<alpha> \<beta>) \<subseteq> (S1 \<alpha> \<inter> S1 \<beta>) \<union> {(v, i). rdec \<pi> v i \<beta>}"
    using c1 unfolding coherent_rt_def by auto
  have b: "S2 (AntiJoin \<alpha> \<beta>) \<subseteq> (S2 \<alpha> \<inter> S2 \<beta>) \<union> {(v, i). rdec \<pi> v i \<beta>}"
    using c2 unfolding coherent_rt_def by auto
  from a b show ?case by (auto simp: subset_eq)
next
  case (8 \<alpha>)
  have a: "S1 (Exists \<alpha>) \<subseteq> {(v, i). \<forall>z. (case_nat (Some z) v, i) \<in> S1 \<alpha>} \<union> {(v, i). rdec \<pi> v i (Exists \<alpha>)}"
    using c1 unfolding coherent_rt_def by auto
  have b: "S2 (Exists \<alpha>) \<subseteq> {(v, i). \<forall>z. (case_nat (Some z) v, i) \<in> S2 \<alpha>} \<union> {(v, i). rdec \<pi> v i (Exists \<alpha>)}"
    using c2 unfolding coherent_rt_def by auto
  from a b show ?case by (auto simp: subset_eq)
next
  case (9 I \<beta>)
  have a: "S1 (Prev I \<beta>) \<subseteq> {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
              (\<forall>j. i = Suc j \<longrightarrow> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S1 \<beta>)} \<union> {(v, i). rdec \<pi> v i (Prev I \<beta>)}"
    using c1 unfolding coherent_rt_def by auto
  have b: "S2 (Prev I \<beta>) \<subseteq> {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
              (\<forall>j. i = Suc j \<longrightarrow> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S2 \<beta>)} \<union> {(v, i). rdec \<pi> v i (Prev I \<beta>)}"
    using c2 unfolding coherent_rt_def by auto
  from a b show ?case by (auto simp: subset_eq)
next
  case (10 I \<beta>)
  have a: "S1 (Next I \<beta>) \<subseteq> {(v, i). r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> (Suc i) \<noteq> None \<and> (v, Suc i) \<in> S1 \<beta>} \<union> {(v, i). rdec \<pi> v i (Next I \<beta>)}"
    using c1 unfolding coherent_rt_def by auto
  have b: "S2 (Next I \<beta>) \<subseteq> {(v, i). r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> (Suc i) \<noteq> None \<and> (v, Suc i) \<in> S2 \<beta>} \<union> {(v, i). rdec \<pi> v i (Next I \<beta>)}"
    using c2 unfolding coherent_rt_def by auto
  from a b show ?case by (auto simp: subset_eq)
next
  case (11 \<alpha> I \<beta>)
  have a: "S1 (Since \<alpha> I \<beta>) \<subseteq> {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
              (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S1 \<beta> \<and>
                 (\<forall>k \<in> {j <.. i}. (v, k) \<in> S1 \<alpha>))} \<union> {(v, i). rdec \<pi> v i (Since \<alpha> I \<beta>)}"
    using c1 unfolding coherent_rt_def by auto
  have b: "S2 (Since \<alpha> I \<beta>) \<subseteq> {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
              (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S2 \<beta> \<and>
                 (\<forall>k \<in> {j <.. i}. (v, k) \<in> S2 \<alpha>))} \<union> {(v, i). rdec \<pi> v i (Since \<alpha> I \<beta>)}"
    using c2 unfolding coherent_rt_def by auto
  from a b show ?case by (auto simp: subset_eq)
next
  case (12 \<alpha> I \<beta>)
  have a: "S1 (NegSince \<alpha> I \<beta>) \<subseteq> {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
              (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S1 \<beta> \<and>
                 (\<forall>k \<in> {j <.. i}. (v, k) \<in> S1 \<alpha>))} \<union> {(v, i). killed_past \<pi> v i \<alpha> I} \<union> {(v, i). rdec \<pi> v i (NegSince \<alpha> I \<beta>)}"
    using c1 unfolding coherent_rt_def by auto
  have b: "S2 (NegSince \<alpha> I \<beta>) \<subseteq> {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
              (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S2 \<beta> \<and>
                 (\<forall>k \<in> {j <.. i}. (v, k) \<in> S2 \<alpha>))} \<union> {(v, i). killed_past \<pi> v i \<alpha> I} \<union> {(v, i). rdec \<pi> v i (NegSince \<alpha> I \<beta>)}"
    using c2 unfolding coherent_rt_def by auto
  from a b show ?case by (auto simp: subset_eq)
next
  case (13 \<alpha> I \<beta>)
  have a: "S1 (Until \<alpha> I \<beta>) \<subseteq> {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
              (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S1 \<beta> \<and>
                 (\<forall>k \<in> {i ..< j}. (v, k) \<in> S1 \<alpha>))} \<union> {(v, i). rdec \<pi> v i (Until \<alpha> I \<beta>)}"
    using c1 unfolding coherent_rt_def by auto
  have b: "S2 (Until \<alpha> I \<beta>) \<subseteq> {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
              (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S2 \<beta> \<and>
                 (\<forall>k \<in> {i ..< j}. (v, k) \<in> S2 \<alpha>))} \<union> {(v, i). rdec \<pi> v i (Until \<alpha> I \<beta>)}"
    using c2 unfolding coherent_rt_def by auto
  from a b show ?case by (auto simp: subset_eq)
next
  case (14 \<alpha> I \<beta>)
  have a: "S1 (NegUntil \<alpha> I \<beta>) \<subseteq> {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
              (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S1 \<beta> \<and>
                 (\<forall>k \<in> {i ..< j}. (v, k) \<in> S1 \<alpha>))} \<union> {(v, i). killed_fut \<pi> v i \<alpha> I} \<union> {(v, i). rdec \<pi> v i (NegUntil \<alpha> I \<beta>)}"
    using c1 unfolding coherent_rt_def by auto
  have b: "S2 (NegUntil \<alpha> I \<beta>) \<subseteq> {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
              (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S2 \<beta> \<and>
                 (\<forall>k \<in> {i ..< j}. (v, k) \<in> S2 \<alpha>))} \<union> {(v, i). killed_fut \<pi> v i \<alpha> I} \<union> {(v, i). rdec \<pi> v i (NegUntil \<alpha> I \<beta>)}"
    using c2 unfolding coherent_rt_def by auto
  from a b show ?case by (auto simp: subset_eq)
qed

text \<open>The same argument at arbitrary arity.  Any collection of coherent families may be taken
  together, so a monitor may accumulate claims from as many sources as it has.\<close>

lemma coherent_rt_SUP:
  assumes "\<And>q. q \<in> K \<Longrightarrow> coherent_rt \<pi> (S q)"
  shows "coherent_rt \<pi> (\<lambda>\<phi>. \<Union>q\<in>K. S q \<phi>)"
  unfolding coherent_rt_def
proof (intro conjI allI, goal_cases)
  case (1 r ts)
  show ?case
  proof (rule UN_least)
    fix q assume q: "q \<in> K"
    have h: "S q (Pred r ts) \<subseteq> {(v, i). ((r, map (eval_trm v) ts), i) \<in> rsettled \<pi> \<or>
              (r, map (eval_trm v) ts) \<in> r\<Gamma> \<pi> i}"
      using assms[OF q] unfolding coherent_rt_def by auto
    show "S q (Pred r ts) \<subseteq> {(v, i). ((r, map (eval_trm v) ts), i) \<in> rsettled \<pi> \<or>
              (r, map (eval_trm v) ts) \<in> r\<Gamma> \<pi> i}"
      using h q by (fastforce simp: subset_eq)
  qed
next
  case (2 t1 t2)
  show ?case
  proof (rule UN_least)
    fix q assume q: "q \<in> K"
    have h: "S q (Equality t1 t2) \<subseteq> {(v, i). r\<tau> \<pi> i \<noteq> None}"
      using assms[OF q] unfolding coherent_rt_def by auto
    show "S q (Equality t1 t2) \<subseteq> {(v, i). r\<tau> \<pi> i \<noteq> None}"
      using h q by (fastforce simp: subset_eq)
  qed
next
  case (3 \<alpha> x t)
  show ?case
  proof (rule UN_least)
    fix q assume q: "q \<in> K"
    have h: "S q (ExtendEq \<alpha> x t) \<subseteq> S q \<alpha>"
      using assms[OF q] unfolding coherent_rt_def by auto
    show "S q (ExtendEq \<alpha> x t) \<subseteq> (\<Union>q\<in>K. S q \<alpha>)"
      using h q by (fastforce simp: subset_eq)
  qed
next
  case (4 \<alpha> n t1 t2)
  show ?case
  proof (rule UN_least)
    fix q assume q: "q \<in> K"
    have h: "S q (FilterEq \<alpha> n t1 t2) \<subseteq> S q \<alpha>"
      using assms[OF q] unfolding coherent_rt_def by auto
    show "S q (FilterEq \<alpha> n t1 t2) \<subseteq> (\<Union>q\<in>K. S q \<alpha>)"
      using h q by (fastforce simp: subset_eq)
  qed
next
  case (5 \<alpha> \<beta>)
  show ?case
  proof (rule UN_least)
    fix q assume q: "q \<in> K"
    have h: "S q (tra.Union \<alpha> \<beta>) \<subseteq> (S q \<alpha> \<inter> S q \<beta>) \<union> {(v, i). rdec \<pi> v i (tra.Union \<alpha> \<beta>)}"
      using assms[OF q] unfolding coherent_rt_def by auto
    show "S q (tra.Union \<alpha> \<beta>) \<subseteq>
            ((\<Union>q\<in>K. S q \<alpha>) \<inter> (\<Union>q\<in>K. S q \<beta>)) \<union> {(v, i). rdec \<pi> v i (tra.Union \<alpha> \<beta>)}"
      using h q by (fastforce simp: subset_eq)
  qed
next
  case (6 \<alpha> \<beta>)
  show ?case
  proof (rule UN_least)
    fix q assume q: "q \<in> K"
    have h: "S q (Join \<alpha> \<beta>) \<subseteq> S q \<alpha> \<inter> S q \<beta>"
      using assms[OF q] unfolding coherent_rt_def by auto
    show "S q (Join \<alpha> \<beta>) \<subseteq> (\<Union>q\<in>K. S q \<alpha>) \<inter> (\<Union>q\<in>K. S q \<beta>)"
      using h q by (fastforce simp: subset_eq)
  qed
next
  case (7 \<alpha> \<beta>)
  show ?case
  proof (rule UN_least)
    fix q assume q: "q \<in> K"
    have h: "S q (AntiJoin \<alpha> \<beta>) \<subseteq> (S q \<alpha> \<inter> S q \<beta>) \<union> {(v, i). rdec \<pi> v i \<beta>}"
      using assms[OF q] unfolding coherent_rt_def by auto
    show "S q (AntiJoin \<alpha> \<beta>) \<subseteq>
            ((\<Union>q\<in>K. S q \<alpha>) \<inter> (\<Union>q\<in>K. S q \<beta>)) \<union> {(v, i). rdec \<pi> v i \<beta>}"
      using h q by (fastforce simp: subset_eq)
  qed
next
  case (8 \<alpha>)
  show ?case
  proof (rule UN_least)
    fix q assume q: "q \<in> K"
    have h: "S q (Exists \<alpha>) \<subseteq> {(v, i). \<forall>z. (case_nat (Some z) v, i) \<in> S q \<alpha>} \<union> {(v, i). rdec \<pi> v i (Exists \<alpha>)}"
      using assms[OF q] unfolding coherent_rt_def by auto
    show "S q (Exists \<alpha>) \<subseteq>
            {(v, i). \<forall>z. (case_nat (Some z) v, i) \<in> (\<Union>q\<in>K. S q \<alpha>)} \<union> {(v, i). rdec \<pi> v i (Exists \<alpha>)}"
      using h q by (fastforce simp: subset_eq)
  qed
next
  case (9 I \<beta>)
  show ?case
  proof (rule UN_least)
    fix q assume q: "q \<in> K"
    have h: "S q (Prev I \<beta>) \<subseteq> {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
              (\<forall>j. i = Suc j \<longrightarrow> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S q \<beta>)} \<union> {(v, i). rdec \<pi> v i (Prev I \<beta>)}"
      using assms[OF q] unfolding coherent_rt_def by auto
    show "S q (Prev I \<beta>) \<subseteq> {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
              (\<forall>j. i = Suc j \<longrightarrow> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> (\<Union>q\<in>K. S q \<beta>))} \<union> {(v, i). rdec \<pi> v i (Prev I \<beta>)}"
      using h q by (fastforce simp: subset_eq)
  qed
next
  case (10 I \<beta>)
  show ?case
  proof (rule UN_least)
    fix q assume q: "q \<in> K"
    have h: "S q (Next I \<beta>) \<subseteq> {(v, i). r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> (Suc i) \<noteq> None \<and>
              (v, Suc i) \<in> S q \<beta>} \<union> {(v, i). rdec \<pi> v i (Next I \<beta>)}"
      using assms[OF q] unfolding coherent_rt_def by auto
    show "S q (Next I \<beta>) \<subseteq> {(v, i). r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> (Suc i) \<noteq> None \<and>
              (v, Suc i) \<in> (\<Union>q\<in>K. S q \<beta>)} \<union> {(v, i). rdec \<pi> v i (Next I \<beta>)}"
      using h q by (fastforce simp: subset_eq)
  qed
next
  case (11 \<alpha> I \<beta>)
  show ?case
  proof (rule UN_least)
    fix q assume q: "q \<in> K"
    have h: "S q (Since \<alpha> I \<beta>) \<subseteq> {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
              (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S q \<beta> \<and>
                 (\<forall>k \<in> {j <.. i}. (v, k) \<in> S q \<alpha>))} \<union> {(v, i). rdec \<pi> v i (Since \<alpha> I \<beta>)}"
      using assms[OF q] unfolding coherent_rt_def by auto
    show "S q (Since \<alpha> I \<beta>) \<subseteq> {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
              (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> (\<Union>q\<in>K. S q \<beta>) \<and>
                 (\<forall>k \<in> {j <.. i}. (v, k) \<in> (\<Union>q\<in>K. S q \<alpha>)))} \<union> {(v, i). rdec \<pi> v i (Since \<alpha> I \<beta>)}"
      using h q by (fastforce simp: subset_eq)
  qed
next
  case (12 \<alpha> I \<beta>)
  show ?case
  proof (rule UN_least)
    fix q assume q: "q \<in> K"
    have h: "S q (NegSince \<alpha> I \<beta>) \<subseteq> {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
              (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S q \<beta> \<and>
                 (\<forall>k \<in> {j <.. i}. (v, k) \<in> S q \<alpha>))} \<union> {(v, i). killed_past \<pi> v i \<alpha> I} \<union> {(v, i). rdec \<pi> v i (NegSince \<alpha> I \<beta>)}"
      using assms[OF q] unfolding coherent_rt_def by auto
    show "S q (NegSince \<alpha> I \<beta>) \<subseteq> {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
              (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> (\<Union>q\<in>K. S q \<beta>) \<and>
                 (\<forall>k \<in> {j <.. i}. (v, k) \<in> (\<Union>q\<in>K. S q \<alpha>)))} \<union>
            {(v, i). killed_past \<pi> v i \<alpha> I} \<union> {(v, i). rdec \<pi> v i (NegSince \<alpha> I \<beta>)}"
      using h q by (fastforce simp: subset_eq)
  qed
next
  case (13 \<alpha> I \<beta>)
  show ?case
  proof (rule UN_least)
    fix q assume q: "q \<in> K"
    have h: "S q (Until \<alpha> I \<beta>) \<subseteq> {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
              (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S q \<beta> \<and>
                 (\<forall>k \<in> {i ..< j}. (v, k) \<in> S q \<alpha>))} \<union> {(v, i). rdec \<pi> v i (Until \<alpha> I \<beta>)}"
      using assms[OF q] unfolding coherent_rt_def by auto
    show "S q (Until \<alpha> I \<beta>) \<subseteq> {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
              (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> (\<Union>q\<in>K. S q \<beta>) \<and>
                 (\<forall>k \<in> {i ..< j}. (v, k) \<in> (\<Union>q\<in>K. S q \<alpha>)))} \<union> {(v, i). rdec \<pi> v i (Until \<alpha> I \<beta>)}"
      using h q by (fastforce simp: subset_eq)
  qed
next
  case (14 \<alpha> I \<beta>)
  show ?case
  proof (rule UN_least)
    fix q assume q: "q \<in> K"
    have h: "S q (NegUntil \<alpha> I \<beta>) \<subseteq> {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
              (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S q \<beta> \<and>
                 (\<forall>k \<in> {i ..< j}. (v, k) \<in> S q \<alpha>))} \<union> {(v, i). killed_fut \<pi> v i \<alpha> I} \<union> {(v, i). rdec \<pi> v i (NegUntil \<alpha> I \<beta>)}"
      using assms[OF q] unfolding coherent_rt_def by auto
    show "S q (NegUntil \<alpha> I \<beta>) \<subseteq> {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
              (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> (\<Union>q\<in>K. S q \<beta>) \<and>
                 (\<forall>k \<in> {i ..< j}. (v, k) \<in> (\<Union>q\<in>K. S q \<alpha>)))} \<union>
            {(v, i). killed_fut \<pi> v i \<alpha> I} \<union> {(v, i). rdec \<pi> v i (NegUntil \<alpha> I \<beta>)}"
      using h q by (fastforce simp: subset_eq)
  qed
qed

text \<open>The dual closure.  A right-hand side monotone in the family is preserved by pointwise
  intersection as well, so any non-empty collection of coherent families has a coherent meet.
  Together with @{thm [source] coherent_rt_SUP} and @{thm [source] coherent_rt_bot} this makes
  the coherent families a complete lattice under pointwise inclusion, with @{term "\<lambda>_. {}"} at
  the bottom and @{const finest_rt} at the top, and it identifies the meet concretely.  The
  reading is that a monitor may also take only what all of its sources agree on, which is what a
  conservative combination of independent instrumentation does.  Non-emptiness is needed because
  the conditions that mention the trace alone, and not the family, must be witnessed by some
  member.\<close>

lemma coherent_rt_INF:
  assumes ne: "K \<noteq> {}" and h: "\<And>q. q \<in> K \<Longrightarrow> coherent_rt \<pi> (S q)"
  shows "coherent_rt \<pi> (\<lambda>\<phi>. \<Inter>q\<in>K. S q \<phi>)"
proof -
  from ne obtain q0 where q0: "q0 \<in> K" by blast
  show ?thesis
    unfolding coherent_rt_def
  proof (intro conjI allI, goal_cases)
    case (1 r ts)
    have a: "\<And>q. q \<in> K \<Longrightarrow> S q (Pred r ts) \<subseteq>
          {(v, i). ((r, map (eval_trm v) ts), i) \<in> rsettled \<pi> \<or>
              (r, map (eval_trm v) ts) \<in> r\<Gamma> \<pi> i}"
      using h unfolding coherent_rt_def by auto
    show ?case using a q0 by blast
  next
    case (2 t1 t2)
    have a: "\<And>q. q \<in> K \<Longrightarrow> S q (Equality t1 t2) \<subseteq>
          {(v, i). r\<tau> \<pi> i \<noteq> None}"
      using h unfolding coherent_rt_def by auto
    show ?case using a q0 by blast
  next
    case (3 \<alpha> x t)
    have a: "\<And>q. q \<in> K \<Longrightarrow> S q (ExtendEq \<alpha> x t) \<subseteq>
          S q \<alpha>"
      using h unfolding coherent_rt_def by auto
    show ?case using a by blast
  next
    case (4 \<alpha> n t1 t2)
    have a: "\<And>q. q \<in> K \<Longrightarrow> S q (FilterEq \<alpha> n t1 t2) \<subseteq>
          S q \<alpha>"
      using h unfolding coherent_rt_def by auto
    show ?case using a by blast
  next
    case (5 \<alpha> \<beta>)
    have a: "\<And>q. q \<in> K \<Longrightarrow> S q (tra.Union \<alpha> \<beta>) \<subseteq>
          (S q \<alpha> \<inter> S q \<beta>) \<union> {(v, i). rdec \<pi> v i (tra.Union \<alpha> \<beta>)}"
      using h unfolding coherent_rt_def by auto
    show ?case
    proof (rule subsetI)
      fix x assume x: "x \<in> (\<Inter>q\<in>K. S q (tra.Union \<alpha> \<beta>))"
      obtain v i where vi: "x = (v, i)" by (cases x)
      show "x \<in> ((\<Inter>q\<in>K. S q \<alpha>) \<inter> (\<Inter>q\<in>K. S q \<beta>)) \<union>
              {(v, i). rdec \<pi> v i (tra.Union \<alpha> \<beta>)}"
      proof (cases "rdec \<pi> v i (tra.Union \<alpha> \<beta>)")
        case True thus ?thesis unfolding vi by simp
      next
        case False
        have "\<And>q. q \<in> K \<Longrightarrow> (v, i) \<in> S q \<alpha> \<and> (v, i) \<in> S q \<beta>"
          using a x False unfolding vi by blast
        thus ?thesis unfolding vi by auto
      qed
    qed
  next
    case (6 \<alpha> \<beta>)
    have a: "\<And>q. q \<in> K \<Longrightarrow> S q (Join \<alpha> \<beta>) \<subseteq>
          S q \<alpha> \<inter> S q \<beta>"
      using h unfolding coherent_rt_def by auto
    show ?case using a by blast
  next
    case (7 \<alpha> \<beta>)
    have a: "\<And>q. q \<in> K \<Longrightarrow> S q (AntiJoin \<alpha> \<beta>) \<subseteq>
          (S q \<alpha> \<inter> S q \<beta>) \<union> {(v, i). rdec \<pi> v i \<beta>}"
      using h unfolding coherent_rt_def by auto
    show ?case using a q0 by blast
  next
    case (8 \<alpha>)
    have a: "\<And>q. q \<in> K \<Longrightarrow> S q (Exists \<alpha>) \<subseteq>
          {(v, i). \<forall>z. (case_nat (Some z) v, i) \<in> S q \<alpha>} \<union>
          {(v, i). rdec \<pi> v i (Exists \<alpha>)}"
      using h unfolding coherent_rt_def by auto
    show ?case
    proof (rule subsetI)
      fix x assume x: "x \<in> (\<Inter>q\<in>K. S q (Exists \<alpha>))"
      obtain v i where vi: "x = (v, i)" by (cases x)
      show "x \<in> {(v, i). \<forall>z. (case_nat (Some z) v, i) \<in> (\<Inter>q\<in>K. S q \<alpha>)} \<union>
              {(v, i). rdec \<pi> v i (Exists \<alpha>)}"
      proof (cases "rdec \<pi> v i (Exists \<alpha>)")
        case True thus ?thesis unfolding vi by simp
      next
        case False
        have "\<And>q z. q \<in> K \<Longrightarrow> (case_nat (Some z) v, i) \<in> S q \<alpha>"
          using a x False unfolding vi by blast
        thus ?thesis unfolding vi by blast
      qed
    qed
  next
    case (9 I \<beta>)
    have pw: "\<And>v i. (v, i) \<in> (\<Inter>q\<in>K. S q (Prev I \<beta>)) \<Longrightarrow>
                (r\<tau> \<pi> i \<noteq> None \<and>
                 (\<forall>j. i = Suc j \<longrightarrow> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> (\<Inter>q\<in>K. S q \<beta>))) \<or>
                rdec \<pi> v i (Prev I \<beta>)"
    proof -
      fix v i assume m: "(v, i) \<in> (\<Inter>q\<in>K. S q (Prev I \<beta>))"
      show "(r\<tau> \<pi> i \<noteq> None \<and>
             (\<forall>j. i = Suc j \<longrightarrow> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> (\<Inter>q\<in>K. S q \<beta>))) \<or>
            rdec \<pi> v i (Prev I \<beta>)"
      proof (cases "rdec \<pi> v i (Prev I \<beta>)")
        case True thus ?thesis by blast
      next
        case False
        have d: "\<And>q. q \<in> K \<Longrightarrow> r\<tau> \<pi> i \<noteq> None \<and>
                   (\<forall>j. i = Suc j \<longrightarrow> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S q \<beta>)"
        proof -
          fix q assume q: "q \<in> K"
          have mq: "(v, i) \<in> S q (Prev I \<beta>)" using m q by blast
          show "r\<tau> \<pi> i \<noteq> None \<and>
                   (\<forall>j. i = Suc j \<longrightarrow> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S q \<beta>)"
            by (rule coh_Prev_absent[OF h[OF q] mq False])
        qed
        show ?thesis using d q0 by blast
      qed
    qed
    show ?case
    proof (rule subsetI)
      fix x assume x: "x \<in> (\<Inter>q\<in>K. S q (Prev I \<beta>))"
      obtain v i where vi: "x = (v, i)" by (cases x)
      show "x \<in> {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                (\<forall>j. i = Suc j \<longrightarrow> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> (\<Inter>q\<in>K. S q \<beta>))} \<union>
              {(v, i). rdec \<pi> v i (Prev I \<beta>)}"
        unfolding vi using pw[OF x[unfolded vi]] by auto
    qed
  next
    case (10 I \<beta>)
    have pw: "\<And>v i. (v, i) \<in> (\<Inter>q\<in>K. S q (Next I \<beta>)) \<Longrightarrow>
                (r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> (Suc i) \<noteq> None \<and>
                 (v, Suc i) \<in> (\<Inter>q\<in>K. S q \<beta>)) \<or> rdec \<pi> v i (Next I \<beta>)"
    proof -
      fix v i assume m: "(v, i) \<in> (\<Inter>q\<in>K. S q (Next I \<beta>))"
      show "(r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> (Suc i) \<noteq> None \<and>
             (v, Suc i) \<in> (\<Inter>q\<in>K. S q \<beta>)) \<or> rdec \<pi> v i (Next I \<beta>)"
      proof (cases "rdec \<pi> v i (Next I \<beta>)")
        case True thus ?thesis by blast
      next
        case False
        have d: "\<And>q. q \<in> K \<Longrightarrow> r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> (Suc i) \<noteq> None \<and> (v, Suc i) \<in> S q \<beta>"
        proof -
          fix q assume q: "q \<in> K"
          have mq: "(v, i) \<in> S q (Next I \<beta>)" using m q by blast
          show "r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> (Suc i) \<noteq> None \<and> (v, Suc i) \<in> S q \<beta>"
            by (rule coh_Next_absent[OF h[OF q] mq False])
        qed
        show ?thesis using d q0 by blast
      qed
    qed
    show ?case
    proof (rule subsetI)
      fix x assume x: "x \<in> (\<Inter>q\<in>K. S q (Next I \<beta>))"
      obtain v i where vi: "x = (v, i)" by (cases x)
      show "x \<in> {(v, i). r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> (Suc i) \<noteq> None \<and>
                (v, Suc i) \<in> (\<Inter>q\<in>K. S q \<beta>)} \<union>
              {(v, i). rdec \<pi> v i (Next I \<beta>)}"
        unfolding vi using pw[OF x[unfolded vi]] by auto
    qed
  next
    case (11 \<alpha> I \<beta>)
    have pw: "\<And>v i. (v, i) \<in> (\<Inter>q\<in>K. S q (Since \<alpha> I \<beta>)) \<Longrightarrow>
                (r\<tau> \<pi> i \<noteq> None \<and>
                (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> (\<Inter>q\<in>K. S q \<beta>) \<and>
                   (\<forall>k \<in> {j <.. i}. (v, k) \<in> (\<Inter>q\<in>K. S q \<alpha>)))) \<or>
                rdec \<pi> v i (Since \<alpha> I \<beta>)"
    proof -
      fix v i assume m: "(v, i) \<in> (\<Inter>q\<in>K. S q (Since \<alpha> I \<beta>))"
      have mq: "\<And>q. q \<in> K \<Longrightarrow> (v, i) \<in> S q (Since \<alpha> I \<beta>)" using m by blast
      show "(r\<tau> \<pi> i \<noteq> None \<and>
                (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> (\<Inter>q\<in>K. S q \<beta>) \<and>
                   (\<forall>k \<in> {j <.. i}. (v, k) \<in> (\<Inter>q\<in>K. S q \<alpha>)))) \<or>
            rdec \<pi> v i (Since \<alpha> I \<beta>)"
      proof (cases "rdec \<pi> v i (Since \<alpha> I \<beta>)")
        case True thus ?thesis by blast
      next
        case False
      have t: "r\<tau> \<pi> i \<noteq> None" by (rule coh_Since_\<tau>[OF h[OF q0] mq[OF q0] False])
      have w: "\<And>j q. j \<in> nreach_past \<pi> I i \<Longrightarrow> q \<in> K \<Longrightarrow> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S q \<beta> \<and>
                    (\<forall>k \<in> {j <.. i}. (v, k) \<in> S q \<alpha>)"
      proof -
        fix j q assume j: "j \<in> nreach_past \<pi> I i" and q: "q \<in> K"
        have "r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S q \<beta> \<and>
                    (\<forall>k \<in> {j <.. i}. (v, k) \<in> S q \<alpha>)"
          by (rule coh_Since_absent[OF h[OF q] mq[OF q] j False])
        thus "r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S q \<beta> \<and>
                    (\<forall>k \<in> {j <.. i}. (v, k) \<in> S q \<alpha>)" by blast
      qed
        show ?thesis using t w q0 by blast
      qed
    qed
    show ?case
    proof (rule subsetI)
      fix x assume x: "x \<in> (\<Inter>q\<in>K. S q (Since \<alpha> I \<beta>))"
      obtain v i where vi: "x = (v, i)" by (cases x)
      show "x \<in> {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> (\<Inter>q\<in>K. S q \<beta>) \<and>
                   (\<forall>k \<in> {j <.. i}. (v, k) \<in> (\<Inter>q\<in>K. S q \<alpha>)))} \<union>
              {(v, i). rdec \<pi> v i (Since \<alpha> I \<beta>)}"
        unfolding vi using pw[OF x[unfolded vi]] by auto
    qed
  next
    case (12 \<alpha> I \<beta>)
    have pw: "\<And>v i. (v, i) \<in> (\<Inter>q\<in>K. S q (NegSince \<alpha> I \<beta>)) \<Longrightarrow>
                (r\<tau> \<pi> i \<noteq> None \<and>
                (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> (\<Inter>q\<in>K. S q \<beta>) \<and>
                   (\<forall>k \<in> {j <.. i}. (v, k) \<in> (\<Inter>q\<in>K. S q \<alpha>)))) \<or> killed_past \<pi> v i \<alpha> I \<or>
                rdec \<pi> v i (NegSince \<alpha> I \<beta>)"
    proof -
      fix v i assume m: "(v, i) \<in> (\<Inter>q\<in>K. S q (NegSince \<alpha> I \<beta>))"
      have mq: "\<And>q. q \<in> K \<Longrightarrow> (v, i) \<in> S q (NegSince \<alpha> I \<beta>)" using m by blast
      show "(r\<tau> \<pi> i \<noteq> None \<and>
                (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> (\<Inter>q\<in>K. S q \<beta>) \<and>
                   (\<forall>k \<in> {j <.. i}. (v, k) \<in> (\<Inter>q\<in>K. S q \<alpha>)))) \<or> killed_past \<pi> v i \<alpha> I \<or>
                rdec \<pi> v i (NegSince \<alpha> I \<beta>)"
      proof (cases "rdec \<pi> v i (NegSince \<alpha> I \<beta>)")
        case True thus ?thesis by blast
      next
        case rd: False
        show ?thesis
        proof (cases "killed_past \<pi> v i \<alpha> I")
          case True thus ?thesis by blast
        next
          case False
        have t: "r\<tau> \<pi> i \<noteq> None" by (rule coh_NegSince_\<tau>[OF h[OF q0] mq[OF q0] False rd])
        have w: "\<And>j q. j \<in> nreach_past \<pi> I i \<Longrightarrow> q \<in> K \<Longrightarrow> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S q \<beta> \<and>
                    (\<forall>k \<in> {j <.. i}. (v, k) \<in> S q \<alpha>)"
        proof -
          fix j q assume j: "j \<in> nreach_past \<pi> I i" and q: "q \<in> K"
          have "r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S q \<beta> \<and>
                    (\<forall>k \<in> {j <.. i}. (v, k) \<in> S q \<alpha>)"
            by (rule coh_NegSince_absent[OF h[OF q] mq[OF q] j False rd])
          thus "r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S q \<beta> \<and>
                    (\<forall>k \<in> {j <.. i}. (v, k) \<in> S q \<alpha>)" by blast
        qed
        show ?thesis using t w q0 by blast
        qed
      qed
    qed
    show ?case
    proof (rule subsetI)
      fix x assume x: "x \<in> (\<Inter>q\<in>K. S q (NegSince \<alpha> I \<beta>))"
      obtain v i where vi: "x = (v, i)" by (cases x)
      show "x \<in> {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> (\<Inter>q\<in>K. S q \<beta>) \<and>
                   (\<forall>k \<in> {j <.. i}. (v, k) \<in> (\<Inter>q\<in>K. S q \<alpha>)))} \<union>
              {(v, i). killed_past \<pi> v i \<alpha> I} \<union> {(v, i). rdec \<pi> v i (NegSince \<alpha> I \<beta>)}"
        unfolding vi using pw[OF x[unfolded vi]] by auto
    qed
  next
    case (13 \<alpha> I \<beta>)
    have pw: "\<And>v i. (v, i) \<in> (\<Inter>q\<in>K. S q (Until \<alpha> I \<beta>)) \<Longrightarrow>
                (r\<tau> \<pi> i \<noteq> None \<and>
                (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> (\<Inter>q\<in>K. S q \<beta>) \<and>
                   (\<forall>k \<in> {i ..< j}. (v, k) \<in> (\<Inter>q\<in>K. S q \<alpha>)))) \<or>
                rdec \<pi> v i (Until \<alpha> I \<beta>)"
    proof -
      fix v i assume m: "(v, i) \<in> (\<Inter>q\<in>K. S q (Until \<alpha> I \<beta>))"
      have mq: "\<And>q. q \<in> K \<Longrightarrow> (v, i) \<in> S q (Until \<alpha> I \<beta>)" using m by blast
      show "(r\<tau> \<pi> i \<noteq> None \<and>
                (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> (\<Inter>q\<in>K. S q \<beta>) \<and>
                   (\<forall>k \<in> {i ..< j}. (v, k) \<in> (\<Inter>q\<in>K. S q \<alpha>)))) \<or>
            rdec \<pi> v i (Until \<alpha> I \<beta>)"
      proof (cases "rdec \<pi> v i (Until \<alpha> I \<beta>)")
        case True thus ?thesis by blast
      next
        case False
      have t: "r\<tau> \<pi> i \<noteq> None" by (rule coh_Until_\<tau>[OF h[OF q0] mq[OF q0] False])
      have w: "\<And>j q. j \<in> nreach \<pi> I i \<Longrightarrow> q \<in> K \<Longrightarrow> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S q \<beta> \<and>
                    (\<forall>k \<in> {i ..< j}. (v, k) \<in> S q \<alpha>)"
      proof -
        fix j q assume j: "j \<in> nreach \<pi> I i" and q: "q \<in> K"
        have "r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S q \<beta> \<and>
                    (\<forall>k \<in> {i ..< j}. (v, k) \<in> S q \<alpha>)"
          by (rule coh_Until_absent[OF h[OF q] mq[OF q] j False])
        thus "r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S q \<beta> \<and>
                    (\<forall>k \<in> {i ..< j}. (v, k) \<in> S q \<alpha>)" by blast
      qed
        show ?thesis using t w q0 by blast
      qed
    qed
    show ?case
    proof (rule subsetI)
      fix x assume x: "x \<in> (\<Inter>q\<in>K. S q (Until \<alpha> I \<beta>))"
      obtain v i where vi: "x = (v, i)" by (cases x)
      show "x \<in> {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> (\<Inter>q\<in>K. S q \<beta>) \<and>
                   (\<forall>k \<in> {i ..< j}. (v, k) \<in> (\<Inter>q\<in>K. S q \<alpha>)))} \<union>
              {(v, i). rdec \<pi> v i (Until \<alpha> I \<beta>)}"
        unfolding vi using pw[OF x[unfolded vi]] by auto
    qed
  next
    case (14 \<alpha> I \<beta>)
    have pw: "\<And>v i. (v, i) \<in> (\<Inter>q\<in>K. S q (NegUntil \<alpha> I \<beta>)) \<Longrightarrow>
                (r\<tau> \<pi> i \<noteq> None \<and>
                (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> (\<Inter>q\<in>K. S q \<beta>) \<and>
                   (\<forall>k \<in> {i ..< j}. (v, k) \<in> (\<Inter>q\<in>K. S q \<alpha>)))) \<or> killed_fut \<pi> v i \<alpha> I \<or>
                rdec \<pi> v i (NegUntil \<alpha> I \<beta>)"
    proof -
      fix v i assume m: "(v, i) \<in> (\<Inter>q\<in>K. S q (NegUntil \<alpha> I \<beta>))"
      have mq: "\<And>q. q \<in> K \<Longrightarrow> (v, i) \<in> S q (NegUntil \<alpha> I \<beta>)" using m by blast
      show "(r\<tau> \<pi> i \<noteq> None \<and>
                (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> (\<Inter>q\<in>K. S q \<beta>) \<and>
                   (\<forall>k \<in> {i ..< j}. (v, k) \<in> (\<Inter>q\<in>K. S q \<alpha>)))) \<or> killed_fut \<pi> v i \<alpha> I \<or>
                rdec \<pi> v i (NegUntil \<alpha> I \<beta>)"
      proof (cases "rdec \<pi> v i (NegUntil \<alpha> I \<beta>)")
        case True thus ?thesis by blast
      next
        case rd: False
        show ?thesis
        proof (cases "killed_fut \<pi> v i \<alpha> I")
          case True thus ?thesis by blast
        next
          case False
        have t: "r\<tau> \<pi> i \<noteq> None" by (rule coh_NegUntil_\<tau>[OF h[OF q0] mq[OF q0] False rd])
        have w: "\<And>j q. j \<in> nreach \<pi> I i \<Longrightarrow> q \<in> K \<Longrightarrow> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S q \<beta> \<and>
                    (\<forall>k \<in> {i ..< j}. (v, k) \<in> S q \<alpha>)"
        proof -
          fix j q assume j: "j \<in> nreach \<pi> I i" and q: "q \<in> K"
          have "r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S q \<beta> \<and>
                    (\<forall>k \<in> {i ..< j}. (v, k) \<in> S q \<alpha>)"
            by (rule coh_NegUntil_absent[OF h[OF q] mq[OF q] j False rd])
          thus "r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> S q \<beta> \<and>
                    (\<forall>k \<in> {i ..< j}. (v, k) \<in> S q \<alpha>)" by blast
        qed
        show ?thesis using t w q0 by blast
        qed
      qed
    qed
    show ?case
    proof (rule subsetI)
      fix x assume x: "x \<in> (\<Inter>q\<in>K. S q (NegUntil \<alpha> I \<beta>))"
      obtain v i where vi: "x = (v, i)" by (cases x)
      show "x \<in> {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> (\<Inter>q\<in>K. S q \<beta>) \<and>
                   (\<forall>k \<in> {i ..< j}. (v, k) \<in> (\<Inter>q\<in>K. S q \<alpha>)))} \<union>
              {(v, i). killed_fut \<pi> v i \<alpha> I} \<union> {(v, i). rdec \<pi> v i (NegUntil \<alpha> I \<beta>)}"
        unfolding vi using pw[OF x[unfolded vi]] by auto
    qed
  qed
qed

text \<open>Consequently the top of the licence is exactly the union of everything inside it: the finest
  family is what a monitor obtains by accumulating every claim it is entitled to.\<close>

corollary finest_rt_eq_SUP:
  "finest_rt \<pi> \<phi> = (\<Union>T \<in> {T. coherent_rt \<pi> T}. T \<phi>)"
proof
  show "finest_rt \<pi> \<phi> \<subseteq> (\<Union>T \<in> {T. coherent_rt \<pi> T}. T \<phi>)"
    using coherent_rt_finest by blast
next
  show "(\<Union>T \<in> {T. coherent_rt \<pi> T}. T \<phi>) \<subseteq> finest_rt \<pi> \<phi>"
    using coherent_rt_le_finest by blast
qed

section \<open>Reading a coherent family off a time-point settledness map\<close>

text \<open>A time-point settledness map induces a coherent family.  This lives here rather than with
  the examples because the Chapter 2 bridge is its only other consumer, and routing that bridge
  through the whole example development just to reach one structural lemma made the probe depend
  on four theories it uses nothing else from.\<close>

theorem tp_coherent_coherent_rt:
  assumes c: "tp_coherent \<pi> D"
  shows "coherent_rt \<pi> (tp_settled D)"
proof -
  note c' = c[unfolded tp_coherent_def tp_complete_def]
  note P   = c'[THEN conjunct1, rule_format]
  note EQ  = c'[THEN conjunct2, THEN conjunct1, rule_format]
  note XE  = c'[THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]
  note FE  = c'[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]
  note UN  = c'[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]
  note JO  = c'[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]
  note AJ  = c'[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]
  note EXI = c'[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]
  note PV  = c'[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]
  note NX  = c'[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]
  note SI  = c'[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]
  note NS  = c'[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]
  note UT  = c'[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]
  note NU  = c'[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, rule_format]
  show ?thesis
    unfolding coherent_rt_def tp_settled_def
  proof (intro conjI allI subsetI, goal_cases)
    case (1 r ts y)
    obtain vv i where y: "y = (vv, i)" by (cases y)
    with 1 have mem: "i \<in> D (Pred r ts)" by simp
    show ?case unfolding y using P[OF mem] by simp
  next
    case (2 t1 t2 y)
    obtain vv i where y: "y = (vv, i)" by (cases y)
    with 2 have mem: "i \<in> D (Equality t1 t2)" by simp
    show ?case unfolding y using EQ[OF mem] by simp
  next
    case (3 a xv t y)
    obtain vv i where y: "y = (vv, i)" by (cases y)
    with 3 have mem: "i \<in> D (ExtendEq a xv t)" by simp
    show ?case unfolding y using XE[OF mem] by simp
  next
    case (4 a n t1 t2 y)
    obtain vv i where y: "y = (vv, i)" by (cases y)
    with 4 have mem: "i \<in> D (FilterEq a n t1 t2)" by simp
    show ?case unfolding y using FE[OF mem] by simp
  next
    case (5 a b y)
    obtain vv i where y: "y = (vv, i)" by (cases y)
    with 5 have mem: "i \<in> D (tra.Union a b)" by simp
    show ?case unfolding y using UN[OF mem] by simp
  next
    case (6 a b y)
    obtain vv i where y: "y = (vv, i)" by (cases y)
    with 6 have mem: "i \<in> D (Join a b)" by simp
    show ?case unfolding y using JO[OF mem] by simp
  next
    case (7 a b y)
    obtain vv i where y: "y = (vv, i)" by (cases y)
    with 7 have mem: "i \<in> D (AntiJoin a b)" by simp
    show ?case unfolding y using AJ[OF mem] by simp
  next
    case (8 a y)
    obtain vv i where y: "y = (vv, i)" by (cases y)
    with 8 have mem: "i \<in> D (Exists a)" by simp
    show ?case unfolding y using EXI[OF mem] by simp
  next
    case (9 Iv b y)
    obtain vv i where y: "y = (vv, i)" by (cases y)
    with 9 have mem: "i \<in> D (Prev Iv b)" by simp
    show ?case unfolding y using PV[OF mem] by simp
  next
    case (10 Iv b y)
    obtain vv i where y: "y = (vv, i)" by (cases y)
    with 10 have mem: "i \<in> D (Next Iv b)" by simp
    show ?case unfolding y using NX[OF mem] by simp
  next
    case (11 a Iv b y)
    obtain vv i where y: "y = (vv, i)" by (cases y)
    with 11 have mem: "i \<in> D (Since a Iv b)" by simp
    show ?case unfolding y using SI[OF mem] by simp
  next
    case (12 a Iv b y)
    obtain vv i where y: "y = (vv, i)" by (cases y)
    with 12 have mem: "i \<in> D (NegSince a Iv b)" by simp
    show ?case unfolding y using NS[OF mem] by simp
  next
    case (13 a Iv b y)
    obtain vv i where y: "y = (vv, i)" by (cases y)
    with 13 have mem: "i \<in> D (Until a Iv b)" by simp
    show ?case unfolding y using UT[OF mem] by simp
  next
    case (14 a Iv b y)
    obtain vv i where y: "y = (vv, i)" by (cases y)
    with 14 have mem: "i \<in> D (NegUntil a Iv b)" by simp
    show ?case unfolding y using NU[OF mem] by simp
  qed
qed

section \<open>The semantic frontier\<close>

text \<open>The licence is bounded above by a semantic object that none of its conditions may
  mention: the set of pairs on which every completion of the trace agrees.  Settledness means
  finality, finality means that no consistent future can flip the verdict, and the completions
  are the consistent futures.  The definition quantifies over completions and is therefore
  stated in exactly the vocabulary the coherence conditions were designed to avoid; it is the
  yardstick, not the rulebook.\<close>

definition frontier_rt ::
  "(Formula.name \<times> event_data list) rtrace \<Rightarrow> event_data settled" where
  "frontier_rt \<pi> \<alpha> =
     {(m, i). \<forall>\<sigma> \<sigma>' v v'. rembed \<pi> \<sigma> \<longrightarrow> rembed \<pi> \<sigma>' \<longrightarrow>
        env_agree (FV_tra \<alpha>) m v \<longrightarrow> env_agree (FV_tra \<alpha>) m v' \<longrightarrow>
        (ooosat \<sigma> v i \<alpha> \<longleftrightarrow> ooosat \<sigma>' v' i \<alpha>)}"

text \<open>Every coherent family lies inside the frontier, and the proof is the correctness theorem
  applied twice.  If any completion satisfies the claimed pair, completeness turns the
  satisfaction into a monitor verdict, and soundness pushes the verdict into every other
  completion; claimed therefore means completion-invariant.  The completion quantifier is thus
  discharged once, here, and no admission proof ever meets it again.\<close>

theorem coherent_rt_le_frontier:
  assumes coh: "coherent_rt \<pi> S"
  shows "S \<alpha> \<subseteq> frontier_rt \<pi> \<alpha>"
proof (rule subsetI)
  fix p assume p: "p \<in> S \<alpha>"
  obtain m i where mi: "p = (m, i)" by (cases p) auto
  have agree: "ooosat \<sigma> v i \<alpha> \<longleftrightarrow> ooosat \<sigma>' v' i \<alpha>"
    if e: "rembed \<pi> \<sigma>" and e': "rembed \<pi> \<sigma>'"
      and a: "env_agree (FV_tra \<alpha>) m v" and a': "env_agree (FV_tra \<alpha>) m v'"
    for \<sigma> \<sigma>' v v'
  proof
    assume "ooosat \<sigma> v i \<alpha>"
    hence "ooomon_rt S \<pi> m i \<alpha>"
      using p[unfolded mi] e coh a by (rule ooomon_rt_complete)
    thus "ooosat \<sigma>' v' i \<alpha>" using e' coh a' by (rule ooomon_rt_sound)
  next
    assume "ooosat \<sigma>' v' i \<alpha>"
    hence "ooomon_rt S \<pi> m i \<alpha>"
      using p[unfolded mi] e' coh a' by (rule ooomon_rt_complete)
    thus "ooosat \<sigma> v i \<alpha>" using e coh a by (rule ooomon_rt_sound)
  qed
  show "p \<in> frontier_rt \<pi> \<alpha>" unfolding mi frontier_rt_def using agree by blast
qed

corollary finest_rt_le_frontier: "finest_rt \<pi> \<alpha> \<subseteq> frontier_rt \<pi> \<alpha>"
  by (rule coherent_rt_le_frontier[OF coherent_rt_finest])

text \<open>The containment is strict, and the separation is finality by logic rather than by the
  trace.  A reflexive equality is satisfied at every time-point of every completion, dated or
  not, heard of or not, so the frontier contains its pairs everywhere; the licence demands a
  time-stamp.  The three tops of the development line up with three costs: the frontier is
  where soundness ends, @{const finest_rt} is where the trace vocabulary ends, and the family a
  network achieves is bounded further by what its tokens can say.\<close>

theorem frontier_beyond_finest:
  assumes undated: "r\<tau> \<pi> i = None"
  shows "(m, i) \<in> frontier_rt \<pi> (Equality t t)"
    and "(m, i) \<notin> finest_rt \<pi> (Equality t t)"
proof -
  show "(m, i) \<in> frontier_rt \<pi> (Equality t t)"
    unfolding frontier_rt_def by (simp add: ooosat_def)
  show "(m, i) \<notin> finest_rt \<pi> (Equality t t)" using undated by simp
qed

end
