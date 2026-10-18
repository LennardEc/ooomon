theory AdequacyRefined
  imports CorrectRefined
begin

section \<open>Semantic adequacy of the rebuilt spatial layer\<close>

text \<open>The rebuilt monitor announces a settled set @{term SS} and a verdict set @{term VV} at
  every node, both threaded through @{const wf_rstate}.  This theory closes the loop to the
  declarative semantics @{const ooomon_rt}: the announced verdicts are exactly the per-key
  verdict set of @{const ooomon_rt} at the rebuild's own per-key settled family, and the
  announced settled set is exactly the tuple image of that family.

  The settledness the rebuild threads is per-key: @{const SSA} at an anti-join keeps a pair
  once BOTH inputs have settled at that very valuation, never asking for a full time-point.
  That is strictly below any notion that settles whole time-points.\<close>

subsection \<open>The per-key settled family threaded by the rebuild\<close>

text \<open>@{term "RSS \<pi> \<alpha>"} is the valuation-level reading of the tuple set @{term SS} the
  operators announce: a Pred is settled where its fact is settled in the trace, a conjunctive
  node where both children are, an anti-join likewise (absence needs the negated side
  settled), an existential at a witness-uniform pre-image, and the two timestamp leaves where
  the time-point is known.  A temporal node is settled where every time-point of the relevant
  stretch is dated and both children are settled across it.\<close>

primrec RSS ::
  "(Formula.name \<times> event_data list) rtrace \<Rightarrow> event_data settled" where
  "RSS \<pi> (Pred r ts) = {(v, i). ((r, map (Formula.eval_trm v) ts), i) \<in> rsettled \<pi> \<or>
                                   (r, map (Formula.eval_trm v) ts) \<in> r\<Gamma> \<pi> i}"
| "RSS \<pi> (ExtendEq \<alpha> x t) = RSS \<pi> \<alpha>"
| "RSS \<pi> (FilterEq \<alpha> n t1 t2) = RSS \<pi> \<alpha>"
| "RSS \<pi> (Equality t1 t2) = {(v, i). known \<pi> i}"
| "RSS \<pi> (Union \<alpha> \<beta>) = RSS \<pi> \<alpha> \<inter> RSS \<pi> \<beta>"
| "RSS \<pi> (Join \<alpha> \<beta>) = RSS \<pi> \<alpha> \<inter> RSS \<pi> \<beta>"
| "RSS \<pi> (AntiJoin \<alpha> \<beta>) = (RSS \<pi> \<alpha> \<inter> RSS \<pi> \<beta>) \<union>
     (case \<beta> of Pred r ts \<Rightarrow> {(v, i). (r, map (Formula.eval_trm v) ts) \<in> r\<Gamma> \<pi> i} | _ \<Rightarrow> {})"
| "RSS \<pi> (Exists \<alpha>) = {(v, i). \<forall>z. (z # v, i) \<in> RSS \<pi> \<alpha>}"
| "RSS \<pi> (Since \<alpha> I \<beta>) = {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
     (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> RSS \<pi> \<beta> \<and>
        (\<forall>k \<in> {j <.. i}. (v, k) \<in> RSS \<pi> \<alpha>))}"
| "RSS \<pi> (Until \<alpha> I \<beta>) = {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
     (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> RSS \<pi> \<beta> \<and>
        (\<forall>k \<in> {i ..< j}. (v, k) \<in> RSS \<pi> \<alpha>))}"
| "RSS \<pi> (NegSince \<alpha> I \<beta>) = {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
     (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> RSS \<pi> \<beta> \<and>
        (\<forall>k \<in> {j <.. i}. (v, k) \<in> RSS \<pi> \<alpha>))} \<union>
     (case \<alpha> of Pred r ts \<Rightarrow>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
           (\<forall>j \<in> nreach_past \<pi> I i. \<exists>k \<in> {j<..i}. (r, map (Formula.eval_trm v) ts) \<in> r\<Gamma> \<pi> k)}
      | _ \<Rightarrow> {})"
| "RSS \<pi> (NegUntil \<alpha> I \<beta>) = {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
     (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> RSS \<pi> \<beta> \<and>
        (\<forall>k \<in> {i ..< j}. (v, k) \<in> RSS \<pi> \<alpha>))} \<union>
     (case \<alpha> of Pred r ts \<Rightarrow>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
           (\<forall>j \<in> nreach \<pi> I i. \<exists>k \<in> {i..<j}. (r, map (Formula.eval_trm v) ts) \<in> r\<Gamma> \<pi> k)}
      | _ \<Rightarrow> {})"
| "RSS \<pi> (Prev I \<beta>) = {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
     (\<forall>j. i = Suc j \<longrightarrow> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> RSS \<pi> \<beta>)}"
| "RSS \<pi> (Next I \<beta>) = {(v, i). r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> (Suc i) \<noteq> None \<and> (v, Suc i) \<in> RSS \<pi> \<beta>}"

subsection \<open>Verdict set and settled set at the per-key family\<close>

definition rverdicts ::
  "event_data settled \<Rightarrow> (Formula.name \<times> event_data list) rtrace \<Rightarrow> tra \<Rightarrow> (event_data list \<times> nat) set" where
  "rverdicts S \<pi> \<alpha> = {(map ((!) v) (fv_tra \<alpha>), i) | v i. ooomon_rt S \<pi> v i \<alpha>}"

definition rsettled_tuples ::
  "event_data settled \<Rightarrow> tra \<Rightarrow> (event_data list \<times> nat) set" where
  "rsettled_tuples S \<alpha> = {(map ((!) v) (fv_tra \<alpha>), i) | v i. (v, i) \<in> S \<alpha>}"

lemma mem_rverdicts:
  "(u, i) \<in> rverdicts S \<pi> \<alpha> \<longleftrightarrow> (\<exists>v. map ((!) v) (fv_tra \<alpha>) = u \<and> ooomon_rt S \<pi> v i \<alpha>)"
  unfolding rverdicts_def by blast

lemma mem_rsettled_tuples:
  "(u, i) \<in> rsettled_tuples S \<alpha> \<longleftrightarrow> (\<exists>v. map ((!) v) (fv_tra \<alpha>) = u \<and> (v, i) \<in> S \<alpha>)"
  unfolding rsettled_tuples_def by blast

subsection \<open>The family is free-variable saturated\<close>

text \<open>Membership in @{const RSS} at a node depends only on the valuation's free variables, so
  the semantics @{const ooomon_rt} at this family is a congruence for free-variable
  agreement.\<close>

definition fv_settled :: "event_data settled \<Rightarrow> bool" where
  "fv_settled S \<longleftrightarrow> (\<forall>\<alpha> v v' i. (\<forall>x \<in> FV_tra \<alpha>. v ! x = v' ! x) \<longrightarrow> (v, i) \<in> S \<alpha> \<longrightarrow> (v', i) \<in> S \<alpha>)"

lemma RSS_mono:
  "(\<forall>x \<in> FV_tra \<alpha>. v ! x = v' ! x) \<Longrightarrow> (v, i) \<in> RSS \<pi> \<alpha> \<Longrightarrow> (v', i) \<in> RSS \<pi> \<alpha>"
proof (induct \<alpha> arbitrary: v v' i)
  case (Pred r ts)
  have eq: "map (Formula.eval_trm v') ts = map (Formula.eval_trm v) ts"
  proof (intro map_cong refl)
    fix t assume t: "t \<in> set ts"
    have "\<forall>x \<in> fv_trm t. v' ! x = v ! x" using Pred.prems(1) t by fastforce
    thus "Formula.eval_trm v' t = Formula.eval_trm v t" by (rule Formula.eval_trm_fv_cong)
  qed
  show ?case using Pred.prems(2) by (simp add: eq)
next
  case (ExtendEq \<alpha> x t)
  have a: "\<forall>y \<in> FV_tra \<alpha>. v ! y = v' ! y" using ExtendEq.prems(1) by auto
  from ExtendEq.prems(2) have "(v, i) \<in> RSS \<pi> \<alpha>" by simp
  then show ?case using ExtendEq.hyps(1)[OF a] by simp
next
  case (FilterEq \<alpha> n t1 t2)
  have a: "\<forall>y \<in> FV_tra \<alpha>. v ! y = v' ! y" using FilterEq.prems(1) by auto
  from FilterEq.prems(2) have "(v, i) \<in> RSS \<pi> \<alpha>" by simp
  then show ?case using FilterEq.hyps(1)[OF a] by simp
next
  case (Union \<alpha> \<beta>)
  have a: "\<forall>y \<in> FV_tra \<alpha>. v ! y = v' ! y" and b: "\<forall>y \<in> FV_tra \<beta>. v ! y = v' ! y" using Union.prems(1) by auto
  from Union.prems(2) have "(v, i) \<in> RSS \<pi> \<alpha>" "(v, i) \<in> RSS \<pi> \<beta>" by auto
  then show ?case using Union.hyps(1)[OF a] Union.hyps(2)[OF b] by simp
next
  case (Join \<alpha> \<beta>)
  have a: "\<forall>y \<in> FV_tra \<alpha>. v ! y = v' ! y" and b: "\<forall>y \<in> FV_tra \<beta>. v ! y = v' ! y" using Join.prems(1) by auto
  from Join.prems(2) have "(v, i) \<in> RSS \<pi> \<alpha>" "(v, i) \<in> RSS \<pi> \<beta>" by auto
  then show ?case using Join.hyps(1)[OF a] Join.hyps(2)[OF b] by simp
next
  case (AntiJoin \<alpha> \<beta>)
  have a: "\<forall>y \<in> FV_tra \<alpha>. v ! y = v' ! y" and b: "\<forall>y \<in> FV_tra \<beta>. v ! y = v' ! y" using AntiJoin.prems(1) by auto
  show ?case
  proof (cases \<beta>)
    case (Pred r ts)
    have eq: "map (Formula.eval_trm v') ts = map (Formula.eval_trm v) ts"
    proof (intro map_cong refl)
      fix t assume t: "t \<in> set ts"
      have "\<forall>x \<in> fv_trm t. v ! x = v' ! x" using b t Pred by fastforce
      then show "Formula.eval_trm v' t = Formula.eval_trm v t" by (metis Formula.eval_trm_fv_cong)
    qed
    from AntiJoin.prems(2) consider "(v, i) \<in> RSS \<pi> \<alpha> \<and> (v, i) \<in> RSS \<pi> \<beta>"
      | "(r, map (Formula.eval_trm v) ts) \<in> r\<Gamma> \<pi> i" unfolding Pred by auto
    then show ?thesis
    proof cases
      case 1
      then show ?thesis using AntiJoin.hyps(1)[OF a] AntiJoin.hyps(2)[OF b] unfolding Pred by auto
    next
      case 2
      then show ?thesis unfolding Pred by (simp add: eq)
    qed
  qed (use AntiJoin.prems(2) AntiJoin.hyps(1)[OF a] AntiJoin.hyps(2)[OF b] in auto)
next
  case (Exists \<alpha>)
  have "(z # v', i) \<in> RSS \<pi> \<alpha>" for z
  proof -
    have ag: "\<forall>y \<in> FV_tra \<alpha>. (z # v) ! y = (z # v') ! y"
      using Exists.prems(1) by (auto simp: Ball_def fvi_Suc nth_Cons split: nat.splits)
    from Exists.prems(2) have "(z # v, i) \<in> RSS \<pi> \<alpha>" by simp
    then show ?thesis using Exists.hyps(1)[OF ag] by simp
  qed
  then show ?case by simp
next
  case (Prev I \<beta>)
  have b: "\<forall>y \<in> FV_tra \<beta>. v ! y = v' ! y" using Prev.prems(1) by auto
  show ?case using Prev.prems(2) Prev.hyps(1)[OF b] by auto
next
  case (Next I \<beta>)
  have b: "\<forall>y \<in> FV_tra \<beta>. v ! y = v' ! y" using Next.prems(1) by auto
  show ?case using Next.prems(2) Next.hyps(1)[OF b] by auto
next
  case (Since \<alpha> I \<beta>)
  have a: "\<forall>y \<in> FV_tra \<alpha>. v ! y = v' ! y" and b: "\<forall>y \<in> FV_tra \<beta>. v ! y = v' ! y"
    using Since.prems(1) by auto
  show ?case using Since.prems(2) Since.hyps(1)[OF a] Since.hyps(2)[OF b] by fastforce
next
  case (Until \<alpha> I \<beta>)
  have a: "\<forall>y \<in> FV_tra \<alpha>. v ! y = v' ! y" and b: "\<forall>y \<in> FV_tra \<beta>. v ! y = v' ! y"
    using Until.prems(1) by auto
  show ?case using Until.prems(2) Until.hyps(1)[OF a] Until.hyps(2)[OF b] by fastforce
next
  case (NegSince \<alpha> I \<beta>)
  have a: "\<forall>y \<in> FV_tra \<alpha>. v ! y = v' ! y" and b: "\<forall>y \<in> FV_tra \<beta>. v ! y = v' ! y"
    using NegSince.prems(1) by auto
  from NegSince.prems(2) consider
    (win) "r\<tau> \<pi> i \<noteq> None \<and> (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> RSS \<pi> \<beta> \<and>
             (\<forall>k \<in> {j<..i}. (v, k) \<in> RSS \<pi> \<alpha>))"
    | (kill) "(v, i) \<in> (case \<alpha> of Pred r ts \<Rightarrow>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
           (\<forall>j \<in> nreach_past \<pi> I i. \<exists>k \<in> {j<..i}. (r, map (Formula.eval_trm v) ts) \<in> r\<Gamma> \<pi> k)}
      | _ \<Rightarrow> {})"
    by auto
  then show ?case
  proof cases
    case win
    then show ?thesis using NegSince.hyps(1)[OF a] NegSince.hyps(2)[OF b] by fastforce
  next
    case kill
    then obtain r ts where \<alpha>eq: "\<alpha> = Pred r ts" and ti: "r\<tau> \<pi> i \<noteq> None"
      and K: "\<forall>j \<in> nreach_past \<pi> I i. \<exists>k \<in> {j<..i}. (r, map (Formula.eval_trm v) ts) \<in> r\<Gamma> \<pi> k"
      by (cases \<alpha>) auto
    have eq: "map (Formula.eval_trm v') ts = map (Formula.eval_trm v) ts"
    proof (intro map_cong refl)
      fix t assume t: "t \<in> set ts"
      have "\<forall>x \<in> fv_trm t. v ! x = v' ! x" using a t \<alpha>eq by fastforce
      then show "Formula.eval_trm v' t = Formula.eval_trm v t" by (metis Formula.eval_trm_fv_cong)
    qed
    show ?thesis using K ti unfolding \<alpha>eq by (simp add: eq)
  qed
next
  case (NegUntil \<alpha> I \<beta>)
  have a: "\<forall>y \<in> FV_tra \<alpha>. v ! y = v' ! y" and b: "\<forall>y \<in> FV_tra \<beta>. v ! y = v' ! y"
    using NegUntil.prems(1) by auto
  from NegUntil.prems(2) consider
    (win) "r\<tau> \<pi> i \<noteq> None \<and> (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> RSS \<pi> \<beta> \<and>
             (\<forall>k \<in> {i..<j}. (v, k) \<in> RSS \<pi> \<alpha>))"
    | (kill) "(v, i) \<in> (case \<alpha> of Pred r ts \<Rightarrow>
        {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
           (\<forall>j \<in> nreach \<pi> I i. \<exists>k \<in> {i..<j}. (r, map (Formula.eval_trm v) ts) \<in> r\<Gamma> \<pi> k)}
      | _ \<Rightarrow> {})"
    by auto
  then show ?case
  proof cases
    case win
    then show ?thesis using NegUntil.hyps(1)[OF a] NegUntil.hyps(2)[OF b] by fastforce
  next
    case kill
    then obtain r ts where \<alpha>eq: "\<alpha> = Pred r ts" and ti: "r\<tau> \<pi> i \<noteq> None"
      and K: "\<forall>j \<in> nreach \<pi> I i. \<exists>k \<in> {i..<j}. (r, map (Formula.eval_trm v) ts) \<in> r\<Gamma> \<pi> k"
      by (cases \<alpha>) auto
    have eq: "map (Formula.eval_trm v') ts = map (Formula.eval_trm v) ts"
    proof (intro map_cong refl)
      fix t assume t: "t \<in> set ts"
      have "\<forall>x \<in> fv_trm t. v ! x = v' ! x" using a t \<alpha>eq by fastforce
      then show "Formula.eval_trm v' t = Formula.eval_trm v t" by (metis Formula.eval_trm_fv_cong)
    qed
    show ?thesis using K ti unfolding \<alpha>eq by (simp add: eq)
  qed
qed simp_all

lemma RSS_cong:
  "(\<forall>x \<in> FV_tra \<alpha>. v ! x = v' ! x) \<Longrightarrow> ((v, i) \<in> RSS \<pi> \<alpha>) = ((v', i) \<in> RSS \<pi> \<alpha>)"
  by (metis RSS_mono)

lemma RSS_fv_settled: "fv_settled (RSS \<pi>)"
  unfolding fv_settled_def using RSS_mono by blast

lemma ooomon_rt_cong:
  assumes "fv_settled S"
  shows "(\<forall>x \<in> FV_tra \<alpha>. v ! x = v' ! x) \<Longrightarrow> ooomon_rt S \<pi> v i \<alpha> = ooomon_rt S \<pi> v' i \<alpha>"
proof (induct \<alpha> arbitrary: v v' i)
  case (Pred r ts)
  have "map (Formula.eval_trm v) ts = map (Formula.eval_trm v') ts"
    using Pred by (intro list.map_cong0 Formula.eval_trm_fv_cong) auto
  then show ?case by (simp del: map_eq_conv)
next
  case (Equality t1 t2)
  have "Formula.eval_trm v t1 = Formula.eval_trm v' t1" "Formula.eval_trm v t2 = Formula.eval_trm v' t2"
    using Equality by (auto intro!: Formula.eval_trm_fv_cong)
  then show ?case by simp
next
  case (ExtendEq \<alpha> x t)
  have "Formula.eval_trm v t = Formula.eval_trm v' t" "v ! x = v' ! x"
    using ExtendEq.prems by (auto intro!: Formula.eval_trm_fv_cong)
  moreover have "ooomon_rt S \<pi> v i \<alpha> = ooomon_rt S \<pi> v' i \<alpha>"
    using ExtendEq.prems by (intro ExtendEq.hyps) auto
  ultimately show ?case by simp
next
  case (FilterEq \<alpha> n t1 t2)
  have "Formula.eval_trm v t1 = Formula.eval_trm v' t1" "Formula.eval_trm v t2 = Formula.eval_trm v' t2"
    using FilterEq.prems by (auto intro!: Formula.eval_trm_fv_cong)
  moreover have "ooomon_rt S \<pi> v i \<alpha> = ooomon_rt S \<pi> v' i \<alpha>"
    using FilterEq.prems by (intro FilterEq.hyps) auto
  ultimately show ?case by simp
next
  case (AntiJoin \<alpha> \<beta>)
  have a: "\<forall>y \<in> FV_tra \<alpha>. v ! y = v' ! y" and b: "\<forall>y \<in> FV_tra \<beta>. v ! y = v' ! y" using AntiJoin.prems by auto
  have b': "\<forall>y \<in> FV_tra \<beta>. v' ! y = v ! y" using b by auto
  have s\<beta>: "((v, i) \<in> S \<beta>) = ((v', i) \<in> S \<beta>)"
    using assms b b' unfolding fv_settled_def by blast
  show ?case using AntiJoin.hyps(1)[OF a] AntiJoin.hyps(2)[OF b] s\<beta> by simp
next
  case (NegSince \<alpha> I \<beta>)
  have a: "\<forall>y \<in> FV_tra \<alpha>. v ! y = v' ! y" and b: "\<forall>y \<in> FV_tra \<beta>. v ! y = v' ! y" using NegSince.prems by auto
  have a': "\<forall>y \<in> FV_tra \<alpha>. v' ! y = v ! y" using a by auto
  have s\<alpha>: "((v, k) \<in> S \<alpha>) = ((v', k) \<in> S \<alpha>)" for k
    using assms a a' unfolding fv_settled_def by blast
  show ?case using NegSince.hyps(1)[OF a] NegSince.hyps(2)[OF b] s\<alpha> by simp
next
  case (NegUntil \<alpha> I \<beta>)
  have a: "\<forall>y \<in> FV_tra \<alpha>. v ! y = v' ! y" and b: "\<forall>y \<in> FV_tra \<beta>. v ! y = v' ! y" using NegUntil.prems by auto
  have a': "\<forall>y \<in> FV_tra \<alpha>. v' ! y = v ! y" using a by auto
  have s\<alpha>: "((v, k) \<in> S \<alpha>) = ((v', k) \<in> S \<alpha>)" for k
    using assms a a' unfolding fv_settled_def by blast
  show ?case using NegUntil.hyps(1)[OF a] NegUntil.hyps(2)[OF b] s\<alpha> by simp
next
  case (Exists \<alpha>)
  have "ooomon_rt S \<pi> (z # v) j \<alpha> = ooomon_rt S \<pi> (z # v') j \<alpha>" for z j
    using Exists.prems by (intro Exists.hyps) (auto simp: Ball_def fvi_Suc nth_Cons split: nat.splits)
  then show ?case by simp
qed (auto 19 0 split: nat.splits)

text \<open>Transferring a monitor judgement along an agreement on the free variables.  These
  retire the four solver calls at the Join sites below; the shape is the one already proven in
  the OOOMonitor session's Join.\<close>

lemma upds_restrict_agree:
  assumes P:  "[fv_tra \<alpha> [\<mapsto>] map ((!) v') (fv_tra \<alpha>)] = W |` set (fv_tra \<alpha>)"
  shows "\<forall>x \<in> FV_tra \<alpha>. W x = Some (v' ! x)"
proof
  fix x assume x: "x \<in> FV_tra \<alpha>"
  have "(W |` set (fv_tra \<alpha>)) x = ((Some \<circ> ((!) v')) |` set (fv_tra \<alpha>)) x"
    using P unfolding map_upds_map_conv by simp
  then show "W x = Some (v' ! x)" using x by simp
qed

lemma ooomon_rt_agree_transfer:
  "ooomon_rt (RSS \<pi>) \<pi> v' i \<alpha> \<Longrightarrow> \<forall>x \<in> FV_tra \<alpha>. w ! x = v' ! x \<Longrightarrow>
   ooomon_rt (RSS \<pi>) \<pi> w i \<alpha>"
  using ooomon_rt_cong[OF RSS_fv_settled] by blast

lemma RSS_agree_transfer:
  "(v', i) \<in> RSS \<pi> \<alpha> \<Longrightarrow> \<forall>x \<in> FV_tra \<alpha>. w ! x = v' ! x \<Longrightarrow> (w, i) \<in> RSS \<pi> \<alpha>"
  using RSS_cong by blast


subsection \<open>The valuation-to-tuple bridge\<close>

text \<open>A tuple in the announced set comes from a valuation, and any valuation of the right free
  variables realises exactly one tuple.  Free-variable saturation makes the two readings agree,
  so tuple membership in @{const rsettled_tuples} and valuation membership in @{const RSS}
  coincide.\<close>

lemma agree_of_map_nth:
  assumes "map ((!) v) xs = map ((!) w) xs"
  shows "\<forall>x \<in> set xs. v ! x = w ! x"
  using assms by (simp add: map_eq_conv)

lemma realize_tuple:
  assumes "length u = length (fv_tra \<alpha>)"
  shows "\<exists>v. map ((!) v) (fv_tra \<alpha>) = u"
  using tuple_lval[OF distinct_fv_tra assms[symmetric]] by blast

lemma rsettled_tuples_RSS_iff:
  "((map ((!) v) (fv_tra \<alpha>), i) \<in> rsettled_tuples (RSS \<pi>) \<alpha>) = ((v, i) \<in> RSS \<pi> \<alpha>)"
proof
  assume "(map ((!) v) (fv_tra \<alpha>), i) \<in> rsettled_tuples (RSS \<pi>) \<alpha>"
  then obtain w where w: "map ((!) v) (fv_tra \<alpha>) = map ((!) w) (fv_tra \<alpha>)"
    "(w, i) \<in> RSS \<pi> \<alpha>"
    unfolding rsettled_tuples_def by (auto simp del: set_fv_tra)
  have "\<forall>x \<in> FV_tra \<alpha>. w ! x = v ! x"
    using agree_of_map_nth[OF w(1)[symmetric]] by blast
  then show "(v, i) \<in> RSS \<pi> \<alpha>" using w(2) RSS_mono by blast
next
  assume "(v, i) \<in> RSS \<pi> \<alpha>"
  then show "(map ((!) v) (fv_tra \<alpha>), i) \<in> rsettled_tuples (RSS \<pi>) \<alpha>"
    unfolding rsettled_tuples_def by blast
qed

lemma rverdicts_RSS_iff:
  "((map ((!) v) (fv_tra \<alpha>), i) \<in> rverdicts (RSS \<pi>) \<pi> \<alpha>) = ooomon_rt (RSS \<pi>) \<pi> v i \<alpha>"
proof
  assume "(map ((!) v) (fv_tra \<alpha>), i) \<in> rverdicts (RSS \<pi>) \<pi> \<alpha>"
  then obtain w where w: "map ((!) v) (fv_tra \<alpha>) = map ((!) w) (fv_tra \<alpha>)"
    "ooomon_rt (RSS \<pi>) \<pi> w i \<alpha>"
    unfolding rverdicts_def by (auto simp del: set_fv_tra)
  have "\<forall>x \<in> FV_tra \<alpha>. w ! x = v ! x"
    using agree_of_map_nth[OF w(1)[symmetric]] by blast
  then show "ooomon_rt (RSS \<pi>) \<pi> v i \<alpha>"
    using w(2) ooomon_rt_cong[OF RSS_fv_settled] by (metis (mono_tags))
next
  assume "ooomon_rt (RSS \<pi>) \<pi> v i \<alpha>"
  then show "(map ((!) v) (fv_tra \<alpha>), i) \<in> rverdicts (RSS \<pi>) \<pi> \<alpha>"
    unfolding rverdicts_def by blast
qed

text \<open>The two readings coincide at every valuation of the free variables; the compositional
  adequacy induction over @{const wf_rstate} consumes them at each node.\<close>

subsection \<open>Per-operator compositionality of the verdict and settled sets\<close>

lemma rverdicts_Pred: "rverdicts (RSS \<pi>) \<pi> (Pred p ts) = pred_verdicts p ts \<pi>"
  unfolding rverdicts_def pred_verdicts_ooomon_rt[where S = "RSS \<pi>"] ..

lemma rverdicts_Equality: "rverdicts (RSS \<pi>) \<pi> (Equality t1 t2) = equality_verdicts t1 t2 \<pi>"
proof (intro set_eqI iffI)
  fix p assume "p \<in> rverdicts (RSS \<pi>) \<pi> (Equality t1 t2)"
  then obtain v i where p: "p = (map ((!) v) (fv_tra (Equality t1 t2)), i)"
    and k: "known \<pi> i" and e: "Formula.eval_trm v t1 = Formula.eval_trm v t2"
    unfolding rverdicts_def by auto
  have d: "FV_tra (Equality t1 t2) \<subseteq> dom (Some \<circ> (!) v)" by (auto simp: dom_def)
  have "(map (the \<circ> (Some \<circ> (!) v)) (fv_tra (Equality t1 t2)), i) \<in> equality_verdicts t1 t2 \<pi>"
    unfolding equality_verdicts_def
    by (rule CollectI, rule exI[of _ "Some \<circ> (!) v"], rule exI[of _ i]) (use k e d in simp)
  thus "p \<in> equality_verdicts t1 t2 \<pi>" unfolding p by (simp add: comp_def)
next
  fix p assume "p \<in> equality_verdicts t1 t2 \<pi>"
  then obtain f i where p: "p = (map (the \<circ> f) (fv_tra (Equality t1 t2)), i)"
    and k: "known \<pi> i" and e: "eval_trm f t1 = eval_trm f t2"
    unfolding equality_verdicts_def by auto
  define v where "v = lval f (fv_tra (Equality t1 t2))"
  have "Formula.eval_trm v t1 = eval_trm f t1" "Formula.eval_trm v t2 = eval_trm f t2"
    unfolding v_def by (auto intro!: eval_trm_nth)
  hence "ooomon_rt (RSS \<pi>) \<pi> v i (Equality t1 t2)" using k e by simp
  hence "(map ((!) v) (fv_tra (Equality t1 t2)), i) \<in> rverdicts (RSS \<pi>) \<pi> (Equality t1 t2)"
    unfolding rverdicts_def by blast
  moreover have "map ((!) v) (fv_tra (Equality t1 t2)) = map (the \<circ> f) (fv_tra (Equality t1 t2))"
    unfolding v_def by simp
  ultimately show "p \<in> rverdicts (RSS \<pi>) \<pi> (Equality t1 t2)" unfolding p by simp
qed

lemma rsettled_tuples_Equality:
  "rsettled_tuples (RSS \<pi>) (Equality t1 t2) = equality_settled t1 t2 \<pi>"
proof (intro set_eqI iffI)
  fix p :: "event_data list \<times> nat"
  assume "p \<in> rsettled_tuples (RSS \<pi>) (Equality t1 t2)"
  then show "p \<in> equality_settled t1 t2 \<pi>"
    unfolding rsettled_tuples_def equality_settled_def by auto
next
  fix p :: "event_data list \<times> nat"
  assume "p \<in> equality_settled t1 t2 \<pi>"
  then obtain u i where p: "p = (u, i)" and ts: "known \<pi> i"
    and len: "length u = length (fv_tra (Equality t1 t2))"
    unfolding equality_settled_def by auto
  obtain v where "map ((!) v) (fv_tra (Equality t1 t2)) = u"
    using realize_tuple[OF len] by blast
  then show "p \<in> rsettled_tuples (RSS \<pi>) (Equality t1 t2)"
    using ts p unfolding rsettled_tuples_def by auto
qed

lemma rsettled_tuples_FilterEq:
  assumes "Formula.fv_trm t1 \<subseteq> FV_tra \<alpha>" "Formula.fv_trm t2 \<subseteq> FV_tra \<alpha>"
  shows "rsettled_tuples (RSS \<pi>) (FilterEq \<alpha> neg t1 t2) = rsettled_tuples (RSS \<pi>) \<alpha>"
  unfolding rsettled_tuples_def
  using fv_tra_FilterEq[OF assms] FV_tra_FilterEq[OF assms] by simp

lemma rverdicts_FilterEq:
  assumes t1: "Formula.fv_trm t1 \<subseteq> FV_tra \<alpha>" and t2: "Formula.fv_trm t2 \<subseteq> FV_tra \<alpha>"
  shows "rverdicts (RSS \<pi>) \<pi> (FilterEq \<alpha> neg t1 t2) = FILTER neg t1 t2 (fv_tra \<alpha>) (rverdicts (RSS \<pi>) \<pi> \<alpha>)"
proof (intro set_eqI iffI)
  fix x assume "x \<in> rverdicts (RSS \<pi>) \<pi> (FilterEq \<alpha> neg t1 t2)"
  then obtain v i where x: "x = (map ((!) v) (fv_tra \<alpha>), i)"
    and mon: "ooomon_rt (RSS \<pi>) \<pi> v i \<alpha>"
    and pred: "(if neg then Not else id) (Formula.eval_trm v t1 = Formula.eval_trm v t2)"
    unfolding rverdicts_def using fv_tra_FilterEq[OF t1 t2] by auto
  have "(map ((!) v) (fv_tra \<alpha>), i) \<in> rverdicts (RSS \<pi>) \<pi> \<alpha>"
    unfolding rverdicts_def using mon by blast
  moreover have "(if neg then Not else id)
      (eval_trm (Map.empty(fv_tra \<alpha> [\<mapsto>] map ((!) v) (fv_tra \<alpha>))) t1
       = eval_trm (Map.empty(fv_tra \<alpha> [\<mapsto>] map ((!) v) (fv_tra \<alpha>))) t2)"
    using pred t1 t2 by (simp add: eval_trm_tuple_nth)
  ultimately show "x \<in> FILTER neg t1 t2 (fv_tra \<alpha>) (rverdicts (RSS \<pi>) \<pi> \<alpha>)"
    unfolding FILTER_def cond_eq_def x by simp
next
  fix x assume "x \<in> FILTER neg t1 t2 (fv_tra \<alpha>) (rverdicts (RSS \<pi>) \<pi> \<alpha>)"
  then obtain u i where x: "x = (u, i)" and mem: "(u, i) \<in> rverdicts (RSS \<pi>) \<pi> \<alpha>"
    and pred: "(if neg then Not else id)
       (eval_trm (Map.empty(fv_tra \<alpha> [\<mapsto>] u)) t1 = eval_trm (Map.empty(fv_tra \<alpha> [\<mapsto>] u)) t2)"
    unfolding FILTER_def cond_eq_def by auto
  from mem obtain v where u: "u = map ((!) v) (fv_tra \<alpha>)" and mon: "ooomon_rt (RSS \<pi>) \<pi> v i \<alpha>"
    unfolding rverdicts_def by auto
  have "(if neg then Not else id) (Formula.eval_trm v t1 = Formula.eval_trm v t2)"
    using pred t1 t2 unfolding u by (simp add: eval_trm_tuple_nth)
  with mon show "x \<in> rverdicts (RSS \<pi>) \<pi> (FilterEq \<alpha> neg t1 t2)"
    unfolding rverdicts_def x u using fv_tra_FilterEq[OF t1 t2] by auto
qed

lemma rverdicts_Join:
  assumes a1: "attrs (1::2) = fv_tra \<alpha>" and a2: "attrs (2::2) = fv_tra \<beta>"
  shows "rverdicts (RSS \<pi>) \<pi> (Join \<alpha> \<beta>) = JOIN attrs (rverdicts (RSS \<pi>) \<pi> \<alpha>) (rverdicts (RSS \<pi>) \<pi> \<beta>)"
proof -
  have att: "attrs = (\<lambda>k. if k = (1::2) then fv_tra \<alpha> else fv_tra \<beta>)"
    by (rule ext) (metis a1 a2 not1_2_eq_2)
  show ?thesis unfolding att
  proof (rule set_eqI, rule iffI)
    fix p assume "p \<in> rverdicts (RSS \<pi>) \<pi> (Join \<alpha> \<beta>)"
    then show "p \<in> JOIN (\<lambda>k. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>) (rverdicts (RSS \<pi>) \<pi> \<alpha>) (rverdicts (RSS \<pi>) \<pi> \<beta>)"
      unfolding rverdicts_def JOIN_def by (auto 0 3 simp: map_upds_map_conv)
  next
    fix p assume "p \<in> JOIN (\<lambda>k. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>) (rverdicts (RSS \<pi>) \<pi> \<alpha>) (rverdicts (RSS \<pi>) \<pi> \<beta>)"
    then obtain u i va wb where p: "p = (u, i)"
      and len: "length u = length (fv_tra (Join \<alpha> \<beta>))"
      and va: "(va, i) \<in> rverdicts (RSS \<pi>) \<pi> \<alpha>" and wb: "(wb, i) \<in> rverdicts (RSS \<pi>) \<pi> \<beta>"
      and Pa: "[fv_tra \<alpha> [\<mapsto>] va] = [fv_tra (Join \<alpha> \<beta>) [\<mapsto>] u] |` set (fv_tra \<alpha>)"
      and Pb: "[fv_tra \<beta> [\<mapsto>] wb] = [fv_tra (Join \<alpha> \<beta>) [\<mapsto>] u] |` set (fv_tra \<beta>)"
      unfolding JOIN_def by auto
    from va obtain va' where va_eq: "va = map ((!) va') (fv_tra \<alpha>)"
      and mona': "ooomon_rt (RSS \<pi>) \<pi> va' i \<alpha>"
      unfolding mem_rverdicts by blast
    from wb obtain wb' where wb_eq: "wb = map ((!) wb') (fv_tra \<beta>)"
      and monb': "ooomon_rt (RSS \<pi>) \<pi> wb' i \<beta>"
      unfolding mem_rverdicts by blast
    let ?v = "[fv_tra (Join \<alpha> \<beta>) [\<mapsto>] u]"
    define v where "v = lval ?v (fv_tra (Join \<alpha> \<beta>))"
    have u_eq: "map ((!) v) (fv_tra (Join \<alpha> \<beta>)) = u"
      using len by (simp add: v_def map_upds_map_same)
    have mona: "ooomon_rt (RSS \<pi>) \<pi> v i \<alpha>"
      using upds_restrict_agree[OF Pa[unfolded va_eq]]
      by (intro ooomon_rt_agree_transfer[OF mona']) (auto simp: v_def)
    have monb: "ooomon_rt (RSS \<pi>) \<pi> v i \<beta>"
      using upds_restrict_agree[OF Pb[unfolded wb_eq]]
      by (intro ooomon_rt_agree_transfer[OF monb']) (auto simp: v_def)
    show "p \<in> rverdicts (RSS \<pi>) \<pi> (Join \<alpha> \<beta>)"
      unfolding p mem_rverdicts using u_eq mona monb by auto
  qed
qed

lemma rsettled_tuples_Join:
  assumes a1: "attrs (1::2) = fv_tra \<alpha>" and a2: "attrs (2::2) = fv_tra \<beta>"
  shows "rsettled_tuples (RSS \<pi>) (Join \<alpha> \<beta>) = JOIN attrs (rsettled_tuples (RSS \<pi>) \<alpha>) (rsettled_tuples (RSS \<pi>) \<beta>)"
proof -
  have att: "attrs = (\<lambda>k. if k = (1::2) then fv_tra \<alpha> else fv_tra \<beta>)"
    by (rule ext) (metis a1 a2 not1_2_eq_2)
  show ?thesis unfolding att
  proof (rule set_eqI, rule iffI)
    fix p assume "p \<in> rsettled_tuples (RSS \<pi>) (Join \<alpha> \<beta>)"
    then show "p \<in> JOIN (\<lambda>k. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>) (rsettled_tuples (RSS \<pi>) \<alpha>) (rsettled_tuples (RSS \<pi>) \<beta>)"
      unfolding rsettled_tuples_def JOIN_def by (auto 0 3 simp: map_upds_map_conv)
  next
    fix p assume "p \<in> JOIN (\<lambda>k. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>) (rsettled_tuples (RSS \<pi>) \<alpha>) (rsettled_tuples (RSS \<pi>) \<beta>)"
    then obtain u i va wb where p: "p = (u, i)"
      and len: "length u = length (fv_tra (Join \<alpha> \<beta>))"
      and va: "(va, i) \<in> rsettled_tuples (RSS \<pi>) \<alpha>" and wb: "(wb, i) \<in> rsettled_tuples (RSS \<pi>) \<beta>"
      and Pa: "[fv_tra \<alpha> [\<mapsto>] va] = [fv_tra (Join \<alpha> \<beta>) [\<mapsto>] u] |` set (fv_tra \<alpha>)"
      and Pb: "[fv_tra \<beta> [\<mapsto>] wb] = [fv_tra (Join \<alpha> \<beta>) [\<mapsto>] u] |` set (fv_tra \<beta>)"
      unfolding JOIN_def by auto
    from va obtain va' where va_eq: "va = map ((!) va') (fv_tra \<alpha>)"
      and mona': "(va', i) \<in> RSS \<pi> \<alpha>"
      unfolding mem_rsettled_tuples by blast
    from wb obtain wb' where wb_eq: "wb = map ((!) wb') (fv_tra \<beta>)"
      and monb': "(wb', i) \<in> RSS \<pi> \<beta>"
      unfolding mem_rsettled_tuples by blast
    let ?v = "[fv_tra (Join \<alpha> \<beta>) [\<mapsto>] u]"
    define v where "v = lval ?v (fv_tra (Join \<alpha> \<beta>))"
    have u_eq: "map ((!) v) (fv_tra (Join \<alpha> \<beta>)) = u"
      using len by (simp add: v_def map_upds_map_same)
    have mona: "(v, i) \<in> RSS \<pi> \<alpha>"
      using upds_restrict_agree[OF Pa[unfolded va_eq]]
      by (intro RSS_agree_transfer[OF mona']) (auto simp: v_def)
    have monb: "(v, i) \<in> RSS \<pi> \<beta>"
      using upds_restrict_agree[OF Pb[unfolded wb_eq]]
      by (intro RSS_agree_transfer[OF monb']) (auto simp: v_def)
    show "p \<in> rsettled_tuples (RSS \<pi>) (Join \<alpha> \<beta>)"
      unfolding p mem_rsettled_tuples using u_eq mona monb by auto
  qed
qed

lemma rverdicts_AntiJoin:
  assumes fv: "FV_tra \<beta> \<subseteq> FV_tra \<alpha>" and proj: "proj = perm_tuple (fv_tra \<alpha>) (fv_tra \<beta>)"
  shows "rverdicts (RSS \<pi>) \<pi> (AntiJoin \<alpha> \<beta>) =
    VVA (rverdicts (RSS \<pi>) \<pi> \<alpha>) (rverdicts (RSS \<pi>) \<pi> \<beta>) (rsettled_tuples (RSS \<pi>) \<beta>) proj"
proof -
  have fva: "fv_tra (AntiJoin \<alpha> \<beta>) = fv_tra \<alpha>"
    using sane_union_absorb[OF fv distinct_fv_tra] by simp
  have fvsub: "set (fv_tra \<beta>) \<subseteq> set (fv_tra \<alpha>)" using fv by simp
  show ?thesis
  proof (intro set_eqI iffI)
    fix p assume "p \<in> rverdicts (RSS \<pi>) \<pi> (AntiJoin \<alpha> \<beta>)"
    then obtain v i where p: "p = (map ((!) v) (fv_tra \<alpha>), i)"
      and mon\<alpha>: "ooomon_rt (RSS \<pi>) \<pi> v i \<alpha>" and nmon\<beta>: "\<not> ooomon_rt (RSS \<pi>) \<pi> v i \<beta>"
      and s\<beta>: "(v, i) \<in> RSS \<pi> \<beta>"
      unfolding rverdicts_def using fva by (auto simp del: set_fv_tra)
    have projeq: "proj (map ((!) v) (fv_tra \<alpha>)) = map ((!) v) (fv_tra \<beta>)"
      unfolding proj by (rule perm_tuple_restrict[OF fvsub])
    have m\<alpha>: "(map ((!) v) (fv_tra \<alpha>), i) \<in> rverdicts (RSS \<pi>) \<pi> \<alpha>"
      using mon\<alpha> by (simp add: rverdicts_RSS_iff)
    have m\<beta>: "(map ((!) v) (fv_tra \<beta>), i) \<notin> rverdicts (RSS \<pi>) \<pi> \<beta>"
      using nmon\<beta> by (simp add: rverdicts_RSS_iff)
    have s\<beta>': "(map ((!) v) (fv_tra \<beta>), i) \<in> rsettled_tuples (RSS \<pi>) \<beta>"
      using s\<beta> by (simp add: rsettled_tuples_RSS_iff)
    show "p \<in> VVA (rverdicts (RSS \<pi>) \<pi> \<alpha>) (rverdicts (RSS \<pi>) \<pi> \<beta>) (rsettled_tuples (RSS \<pi>) \<beta>) proj"
      unfolding VVA_def ANTIJOIN_alt p using m\<alpha> m\<beta> s\<beta>' projeq by auto
  next
    fix p assume "p \<in> VVA (rverdicts (RSS \<pi>) \<pi> \<alpha>) (rverdicts (RSS \<pi>) \<pi> \<beta>) (rsettled_tuples (RSS \<pi>) \<beta>) proj"
    then obtain t i where p: "p = (t, i)" and t\<alpha>: "(t, i) \<in> rverdicts (RSS \<pi>) \<pi> \<alpha>"
      and t\<beta>: "(proj t, i) \<notin> rverdicts (RSS \<pi>) \<pi> \<beta>"
      and ts\<beta>: "(proj t, i) \<in> rsettled_tuples (RSS \<pi>) \<beta>"
      unfolding VVA_def ANTIJOIN_alt by auto
    from t\<alpha> obtain v where tv: "t = map ((!) v) (fv_tra \<alpha>)"
      and mon\<alpha>: "ooomon_rt (RSS \<pi>) \<pi> v i \<alpha>"
      unfolding rverdicts_def by auto
    have projeq: "proj t = map ((!) v) (fv_tra \<beta>)"
      unfolding proj tv by (rule perm_tuple_restrict[OF fvsub])
    have nmon\<beta>: "\<not> ooomon_rt (RSS \<pi>) \<pi> v i \<beta>"
      using t\<beta> projeq by (simp add: rverdicts_RSS_iff)
    have s\<beta>: "(v, i) \<in> RSS \<pi> \<beta>"
      using ts\<beta> projeq by (simp add: rsettled_tuples_RSS_iff)
    show "p \<in> rverdicts (RSS \<pi>) \<pi> (AntiJoin \<alpha> \<beta>)"
      unfolding rverdicts_def p tv using fva mon\<alpha> nmon\<beta> s\<beta> by (auto simp del: set_fv_tra)
  qed
qed

lemma rsettled_tuples_AntiJoin_core:
  assumes fv: "FV_tra \<beta> \<subseteq> FV_tra \<alpha>" and proj: "proj = perm_tuple (fv_tra \<alpha>) (fv_tra \<beta>)"
  shows "{(map ((!) v) (fv_tra \<alpha>), i) | v i. (v, i) \<in> RSS \<pi> \<alpha> \<and> (v, i) \<in> RSS \<pi> \<beta>}
       = SSA (rsettled_tuples (RSS \<pi>) \<alpha>) (rsettled_tuples (RSS \<pi>) \<beta>) proj"
proof -
  have fvsub: "set (fv_tra \<beta>) \<subseteq> set (fv_tra \<alpha>)" using fv by simp
  show ?thesis
  proof (intro set_eqI iffI)
    fix p assume "p \<in> {(map ((!) v) (fv_tra \<alpha>), i) | v i. (v, i) \<in> RSS \<pi> \<alpha> \<and> (v, i) \<in> RSS \<pi> \<beta>}"
    then obtain v i where p: "p = (map ((!) v) (fv_tra \<alpha>), i)"
      and s\<alpha>: "(v, i) \<in> RSS \<pi> \<alpha>" and s\<beta>: "(v, i) \<in> RSS \<pi> \<beta>"
      by blast
    have projeq: "proj (map ((!) v) (fv_tra \<alpha>)) = map ((!) v) (fv_tra \<beta>)"
      unfolding proj by (rule perm_tuple_restrict[OF fvsub])
    have m\<alpha>: "(map ((!) v) (fv_tra \<alpha>), i) \<in> rsettled_tuples (RSS \<pi>) \<alpha>"
      using s\<alpha> by (simp add: rsettled_tuples_RSS_iff)
    have m\<beta>: "(map ((!) v) (fv_tra \<beta>), i) \<in> rsettled_tuples (RSS \<pi>) \<beta>"
      using s\<beta> by (simp add: rsettled_tuples_RSS_iff)
    show "p \<in> SSA (rsettled_tuples (RSS \<pi>) \<alpha>) (rsettled_tuples (RSS \<pi>) \<beta>) proj"
      unfolding SSA_def p using m\<alpha> m\<beta> projeq by auto
  next
    fix p assume "p \<in> SSA (rsettled_tuples (RSS \<pi>) \<alpha>) (rsettled_tuples (RSS \<pi>) \<beta>) proj"
    then obtain t i where p: "p = (t, i)" and t\<alpha>: "(t, i) \<in> rsettled_tuples (RSS \<pi>) \<alpha>"
      and ts\<beta>: "(proj t, i) \<in> rsettled_tuples (RSS \<pi>) \<beta>"
      unfolding SSA_def by auto
    from t\<alpha> obtain v where tv: "t = map ((!) v) (fv_tra \<alpha>)" and s\<alpha>: "(v, i) \<in> RSS \<pi> \<alpha>"
      unfolding rsettled_tuples_def by auto
    have projeq: "proj t = map ((!) v) (fv_tra \<beta>)"
      unfolding proj tv by (rule perm_tuple_restrict[OF fvsub])
    have s\<beta>: "(v, i) \<in> RSS \<pi> \<beta>"
      using ts\<beta> projeq by (simp add: rsettled_tuples_RSS_iff)
    show "p \<in> {(map ((!) v) (fv_tra \<alpha>), i) | v i. (v, i) \<in> RSS \<pi> \<alpha> \<and> (v, i) \<in> RSS \<pi> \<beta>}"
      unfolding p tv using s\<alpha> s\<beta> by blast
  qed
qed

lemma rsettled_tuples_AntiJoin:
  assumes fv: "FV_tra \<beta> \<subseteq> FV_tra \<alpha>" and proj: "proj = perm_tuple (fv_tra \<alpha>) (fv_tra \<beta>)"
      and na: "\<not> atomic_tra \<beta>"
  shows "rsettled_tuples (RSS \<pi>) (AntiJoin \<alpha> \<beta>) =
    SSA (rsettled_tuples (RSS \<pi>) \<alpha>) (rsettled_tuples (RSS \<pi>) \<beta>) proj"
proof -
  have fva: "fv_tra (AntiJoin \<alpha> \<beta>) = fv_tra \<alpha>"
    using sane_union_absorb[OF fv distinct_fv_tra] by simp
  have RSSeq: "RSS \<pi> (AntiJoin \<alpha> \<beta>) = RSS \<pi> \<alpha> \<inter> RSS \<pi> \<beta>" using na by (cases \<beta>) auto
  have "rsettled_tuples (RSS \<pi>) (AntiJoin \<alpha> \<beta>)
      = {(map ((!) v) (fv_tra \<alpha>), i) | v i. (v, i) \<in> RSS \<pi> \<alpha> \<and> (v, i) \<in> RSS \<pi> \<beta>}"
    unfolding rsettled_tuples_def RSSeq fva by auto
  then show ?thesis using rsettled_tuples_AntiJoin_core[OF fv proj] by simp
qed

lemma rsettled_tuples_AntiJoinAtom:
  assumes fv: "FV_tra (Pred r ts) \<subseteq> FV_tra \<alpha>"
      and proj: "proj = perm_tuple (fv_tra \<alpha>) (fv_tra (Pred r ts))"
      and n: "n = length (fv_tra \<alpha>)"
  shows "rsettled_tuples (RSS \<pi>) (AntiJoin \<alpha> (Pred r ts)) =
    SSAE (rsettled_tuples (RSS \<pi>) \<alpha>) (rsettled_tuples (RSS \<pi>) (Pred r ts)) (pred_verdicts r ts \<pi>) proj n"
proof -
  have fva: "fv_tra (AntiJoin \<alpha> (Pred r ts)) = fv_tra \<alpha>"
    using sane_union_absorb[OF fv distinct_fv_tra] by simp
  have fvsub: "set (fv_tra (Pred r ts)) \<subseteq> set (fv_tra \<alpha>)" using fv by simp
  have split: "rsettled_tuples (RSS \<pi>) (AntiJoin \<alpha> (Pred r ts))
      = {(map ((!) v) (fv_tra \<alpha>), i) | v i. (v, i) \<in> RSS \<pi> \<alpha> \<and> (v, i) \<in> RSS \<pi> (Pred r ts)}
      \<union> {(map ((!) v) (fv_tra \<alpha>), i) | v i. (r, map (Formula.eval_trm v) ts) \<in> r\<Gamma> \<pi> i}"
    unfolding rsettled_tuples_def fva by auto
  have esc: "{(map ((!) v) (fv_tra \<alpha>), i) | v i. (r, map (Formula.eval_trm v) ts) \<in> r\<Gamma> \<pi> i}
      = ESCA (pred_verdicts r ts \<pi>) proj n"
  proof (intro set_eqI iffI)
    fix p assume "p \<in> {(map ((!) v) (fv_tra \<alpha>), i) | v i. (r, map (Formula.eval_trm v) ts) \<in> r\<Gamma> \<pi> i}"
    then obtain v i where p: "p = (map ((!) v) (fv_tra \<alpha>), i)"
      and pres: "(r, map (Formula.eval_trm v) ts) \<in> r\<Gamma> \<pi> i" by blast
    have projeq: "proj (map ((!) v) (fv_tra \<alpha>)) = map ((!) v) (fv_tra (Pred r ts))"
      unfolding proj by (rule perm_tuple_restrict[OF fvsub])
    have pv: "(map ((!) v) (fv_tra (Pred r ts)), i) \<in> pred_verdicts r ts \<pi>"
      unfolding pred_verdicts_ooomon_rt[where S = "RSS \<pi>"] using pres by auto
    show "p \<in> ESCA (pred_verdicts r ts \<pi>) proj n"
      unfolding p ESCA_def using pv projeq n by auto
  next
    fix p assume "p \<in> ESCA (pred_verdicts r ts \<pi>) proj n"
    then obtain t i where p: "p = (t, i)" and lt: "length t = n"
      and pv: "(proj t, i) \<in> pred_verdicts r ts \<pi>"
      by (cases p) (auto simp: ESCA_def)
    from pv obtain u where tu: "proj t = map ((!) u) (fv_tra (Pred r ts))"
      and pres: "(r, map (Formula.eval_trm u) ts) \<in> r\<Gamma> \<pi> i"
      unfolding pred_verdicts_ooomon_rt[where S = "RSS \<pi>"] by auto
    have lt': "length t = length (fv_tra \<alpha>)" using lt n by simp
    obtain v where w: "map ((!) v) (fv_tra \<alpha>) = t"
      using realize_tuple[OF lt'] by blast
    have projeq: "proj t = map ((!) v) (fv_tra (Pred r ts))"
      unfolding w[symmetric] proj by (rule perm_tuple_restrict[OF fvsub])
    have ueq': "map ((!) u) (fv_tra (Pred r ts)) = map ((!) v) (fv_tra (Pred r ts))"
      using tu projeq by simp
    have ag: "\<forall>x \<in> FV_tra (Pred r ts). u ! x = v ! x"
      using agree_of_map_nth[OF ueq'] by blast
    have ev: "map (Formula.eval_trm v) ts = map (Formula.eval_trm u) ts"
    proof (intro map_cong refl)
      fix t' assume t': "t' \<in> set ts"
      have "\<forall>x \<in> fv_trm t'. v ! x = u ! x" using ag t' by fastforce
      then show "Formula.eval_trm v t' = Formula.eval_trm u t'" by (rule Formula.eval_trm_fv_cong)
    qed
    have pres': "(r, map (Formula.eval_trm v) ts) \<in> r\<Gamma> \<pi> i" unfolding ev by (rule pres)
    show "p \<in> {(map ((!) v) (fv_tra \<alpha>), i) | v i. (r, map (Formula.eval_trm v) ts) \<in> r\<Gamma> \<pi> i}"
      unfolding p w[symmetric] using pres' by blast
  qed
  show ?thesis
    unfolding split esc rsettled_tuples_AntiJoin_core[OF fv proj] SSAE_def ..
qed

lemma rverdicts_Union:
  assumes fveq: "FV_tra \<alpha> = FV_tra \<beta>"
    and a1: "attrs (1::2) = fv_tra \<alpha>" and a2: "attrs (2::2) = fv_tra \<beta>"
  shows "rverdicts (RSS \<pi>) \<pi> (Union \<alpha> \<beta>) = UNION attrs (rverdicts (RSS \<pi>) \<pi> \<alpha>) (rverdicts (RSS \<pi>) \<pi> \<beta>)"
proof -
  have att: "attrs = (\<lambda>k. if k = (1::2) then fv_tra \<alpha> else fv_tra \<beta>)"
    by (rule ext) (metis a1 a2 not1_2_eq_2)
  have fvU: "fv_tra (Union \<alpha> \<beta>) = fv_tra \<alpha>"
    using fveq by (simp add: sane_union_absorb)
  show ?thesis unfolding att rverdicts_def UNION_def fvU
    using fveq by (auto simp: map_prod_def split_beta image_iff perm_tuple_map) (metis fveq perm_tuple_map)
qed

lemma rsettled_tuples_Union:
  assumes fveq: "FV_tra \<alpha> = FV_tra \<beta>"
    and a1: "attrs (1::2) = fv_tra \<alpha>" and a2: "attrs (2::2) = fv_tra \<beta>"
  shows "rsettled_tuples (RSS \<pi>) (Union \<alpha> \<beta>) =
    SSU (rsettled_tuples (RSS \<pi>) \<alpha>) (rsettled_tuples (RSS \<pi>) \<beta>) attrs"
proof -
  have fvU: "fv_tra (Union \<alpha> \<beta>) = fv_tra \<alpha>"
    using fveq by (simp add: sane_union_absorb)
  have fvsub: "set (fv_tra \<beta>) \<subseteq> set (fv_tra \<alpha>)" using fveq by simp
  have projeq: "\<And>v. perm_tuple (attrs 1) (attrs 2) (map ((!) v) (fv_tra \<alpha>)) = map ((!) v) (fv_tra \<beta>)"
    unfolding a1 a2 by (rule perm_tuple_restrict[OF fvsub])
  show ?thesis
  proof (intro set_eqI iffI)
    fix p assume "p \<in> rsettled_tuples (RSS \<pi>) (Union \<alpha> \<beta>)"
    then obtain v i where p: "p = (map ((!) v) (fv_tra \<alpha>), i)"
      and s\<alpha>: "(v, i) \<in> RSS \<pi> \<alpha>" and s\<beta>: "(v, i) \<in> RSS \<pi> \<beta>"
      unfolding rsettled_tuples_def using fvU by (auto simp del: set_fv_tra)
    have m\<alpha>: "(map ((!) v) (fv_tra \<alpha>), i) \<in> rsettled_tuples (RSS \<pi>) \<alpha>"
      using s\<alpha> by (simp add: rsettled_tuples_RSS_iff)
    have m\<beta>: "(map ((!) v) (fv_tra \<beta>), i) \<in> rsettled_tuples (RSS \<pi>) \<beta>"
      using s\<beta> by (simp add: rsettled_tuples_RSS_iff)
    show "p \<in> SSU (rsettled_tuples (RSS \<pi>) \<alpha>) (rsettled_tuples (RSS \<pi>) \<beta>) attrs"
      unfolding SSU_def p using m\<alpha> m\<beta> projeq[of v] by auto
  next
    fix p assume "p \<in> SSU (rsettled_tuples (RSS \<pi>) \<alpha>) (rsettled_tuples (RSS \<pi>) \<beta>) attrs"
    then obtain t i where p: "p = (t, i)" and t\<alpha>: "(t, i) \<in> rsettled_tuples (RSS \<pi>) \<alpha>"
      and ts\<beta>: "(perm_tuple (attrs 1) (attrs 2) t, i) \<in> rsettled_tuples (RSS \<pi>) \<beta>"
      unfolding SSU_def by auto
    from t\<alpha> obtain v where tv: "t = map ((!) v) (fv_tra \<alpha>)" and s\<alpha>: "(v, i) \<in> RSS \<pi> \<alpha>"
      unfolding rsettled_tuples_def by auto
    have s\<beta>: "(v, i) \<in> RSS \<pi> \<beta>"
      using ts\<beta> projeq[of v] tv by (simp add: rsettled_tuples_RSS_iff)
    show "p \<in> rsettled_tuples (RSS \<pi>) (Union \<alpha> \<beta>)"
      unfolding rsettled_tuples_def p tv using fvU s\<alpha> s\<beta> by (auto simp del: set_fv_tra)
  qed
qed

lemma rverdicts_ExtendEq:
  assumes fvt: "Formula.fv_trm t \<subseteq> FV_tra \<alpha>"
  shows "rverdicts (RSS \<pi>) \<pi> (ExtendEq \<alpha> x t)
       = EXTEND (fv_tra (ExtendEq \<alpha> x t)) (fv_tra \<alpha>) x t (rverdicts (RSS \<pi>) \<pi> \<alpha>)"
proof -
  have OA: "set (fv_tra (ExtendEq \<alpha> x t)) = insert x (FV_tra \<alpha>)"
    by (rule fv_tra_ExtendEq_set[OF fvt])
  show ?thesis
  proof (intro set_eqI iffI)
    fix p assume "p \<in> rverdicts (RSS \<pi>) \<pi> (ExtendEq \<alpha> x t)"
    then obtain v i where p: "p = (map (nth v) (fv_tra (ExtendEq \<alpha> x t)), i)"
      and mon: "ooomon_rt (RSS \<pi>) \<pi> v i \<alpha>" and ext: "v ! x = Formula.eval_trm v t"
      unfolding rverdicts_def by auto
    define w where "w = map (nth v) (fv_tra \<alpha>)"
    have wmem: "(w, i) \<in> rverdicts (RSS \<pi>) \<pi> \<alpha>" unfolding mem_rverdicts w_def using mon by blast
    have recon: "(Map.empty(fv_tra \<alpha> [\<mapsto>] w)) a = Some (v ! a)" if "a \<in> FV_tra \<alpha>" for a
      unfolding w_def using that by (rule recon_nth)
    have evalm: "eval_trm (Map.empty(fv_tra \<alpha> [\<mapsto>] w)) t = Formula.eval_trm v t"
      unfolding w_def by (rule eval_trm_tuple_nth[OF fvt])
    have ok: "ext_ok (fv_tra \<alpha>) x t w"
      using recon ext evalm unfolding ext_ok_def by simp
    have m'v: "((Map.empty(fv_tra \<alpha> [\<mapsto>] w))(x \<mapsto> eval_trm (Map.empty(fv_tra \<alpha> [\<mapsto>] w)) t)) a = Some (v ! a)"
      if a: "a \<in> insert x (FV_tra \<alpha>)" for a
      using a recon evalm ext by (cases "a = x") auto
    have tupF: "ext_tuple (fv_tra \<alpha>) (fv_tra (ExtendEq \<alpha> x t)) x t w = map (nth v) (fv_tra (ExtendEq \<alpha> x t))"
      unfolding ext_tuple_def
    proof (intro list.map_cong0)
      fix a assume "a \<in> set (fv_tra (ExtendEq \<alpha> x t))"
      then have "a \<in> insert x (FV_tra \<alpha>)" using OA by auto
      then show "(the \<circ> ((Map.empty(fv_tra \<alpha> [\<mapsto>] w))(x \<mapsto> eval_trm (Map.empty(fv_tra \<alpha> [\<mapsto>] w)) t))) a = (nth v) a"
        using m'v by (simp add: comp_def)
    qed
    have pe: "p = (ext_tuple (fv_tra \<alpha>) (fv_tra (ExtendEq \<alpha> x t)) x t w, i)" using p tupF by simp
    show "p \<in> EXTEND (fv_tra (ExtendEq \<alpha> x t)) (fv_tra \<alpha>) x t (rverdicts (RSS \<pi>) \<pi> \<alpha>)"
      unfolding EXTEND_def using wmem ok pe by auto
  next
    fix p assume "p \<in> EXTEND (fv_tra (ExtendEq \<alpha> x t)) (fv_tra \<alpha>) x t (rverdicts (RSS \<pi>) \<pi> \<alpha>)"
    then obtain w i where p: "p = (ext_tuple (fv_tra \<alpha>) (fv_tra (ExtendEq \<alpha> x t)) x t w, i)"
      and wmem: "(w, i) \<in> rverdicts (RSS \<pi>) \<pi> \<alpha>" and ok: "ext_ok (fv_tra \<alpha>) x t w"
      unfolding EXTEND_def by auto
    from wmem obtain v' where wv: "w = map (nth v') (fv_tra \<alpha>)" and mon: "ooomon_rt (RSS \<pi>) \<pi> v' i \<alpha>"
      unfolding mem_rverdicts by blast
    define m where "m = Map.empty(fv_tra \<alpha> [\<mapsto>] w)"
    define m' where "m' = m(x \<mapsto> eval_trm m t)"
    define v where "v = lval m' (x # fv_tra \<alpha>)"
    have recon: "m a = Some (v' ! a)" if "a \<in> FV_tra \<alpha>" for a
      unfolding m_def wv using that by (rule recon_nth)
    have evalm: "eval_trm m t = Formula.eval_trm v' t"
      unfolding m_def wv by (rule eval_trm_tuple_nth[OF fvt])
    have vv': "v ! a = v' ! a" if a: "a \<in> FV_tra \<alpha>" for a
    proof (cases "a = x")
      case True
      have "m x = Some (eval_trm m t)" using ok a True unfolding ext_ok_def m_def by auto
      then show ?thesis using recon[OF a] a True by (simp add: v_def m'_def)
    next
      case False then show ?thesis using recon[OF a] a by (simp add: v_def m'_def)
    qed
    have monv: "ooomon_rt (RSS \<pi>) \<pi> v i \<alpha>"
      using mon ooomon_rt_cong[OF RSS_fv_settled, of \<alpha> v v'] vv' by simp
    have evalv: "Formula.eval_trm v t = Formula.eval_trm v' t"
      using vv' fvt by (intro Formula.eval_trm_fv_cong) auto
    have extv: "v ! x = Formula.eval_trm v t"
      using evalv evalm by (simp add: v_def m'_def)
    have tuple: "map (nth v) (fv_tra (ExtendEq \<alpha> x t)) = ext_tuple (fv_tra \<alpha>) (fv_tra (ExtendEq \<alpha> x t)) x t w"
      using OA by (simp add: v_def ext_tuple_def m'_def m_def)
    have "(ext_tuple (fv_tra \<alpha>) (fv_tra (ExtendEq \<alpha> x t)) x t w, i) \<in> rverdicts (RSS \<pi>) \<pi> (ExtendEq \<alpha> x t)"
      unfolding mem_rverdicts tuple[symmetric] using monv extv by auto
    then show "p \<in> rverdicts (RSS \<pi>) \<pi> (ExtendEq \<alpha> x t)" using p by simp
  qed
qed

lemma rsettled_tuples_ExtendEq:
  assumes fvt: "Formula.fv_trm t \<subseteq> FV_tra \<alpha>"
  shows "rsettled_tuples (RSS \<pi>) (ExtendEq \<alpha> x t)
       = CYL (fv_tra (ExtendEq \<alpha> x t)) (fv_tra \<alpha>) (rsettled_tuples (RSS \<pi>) \<alpha>)"
proof -
  let ?out = "fv_tra (ExtendEq \<alpha> x t)" and ?attrs = "fv_tra \<alpha>"
  have OA: "set ?out = insert x (FV_tra \<alpha>)" by (rule fv_tra_ExtendEq_set[OF fvt])
  have sub: "set ?attrs \<subseteq> set ?out" using OA by auto
  show ?thesis
  proof (intro set_eqI iffI)
    fix p assume "p \<in> rsettled_tuples (RSS \<pi>) (ExtendEq \<alpha> x t)"
    then obtain v i where p: "p = (map ((!) v) ?out, i)"
      and mon: "(v, i) \<in> RSS \<pi> \<alpha>"
      unfolding rsettled_tuples_def by auto
    have perm: "perm_tuple ?out ?attrs (map ((!) v) ?out) = map ((!) v) ?attrs"
      by (rule perm_tuple_restrict[OF sub])
    have "(map ((!) v) ?attrs, i) \<in> rsettled_tuples (RSS \<pi>) \<alpha>"
      unfolding rsettled_tuples_def using mon by auto
    then show "p \<in> CYL ?out ?attrs (rsettled_tuples (RSS \<pi>) \<alpha>)"
      unfolding p by (simp add: CYL_def perm)
  next
    fix p assume "p \<in> CYL ?out ?attrs (rsettled_tuples (RSS \<pi>) \<alpha>)"
    then obtain u i where p: "p = (u, i)" and lu: "length u = length ?out"
      and mem: "(perm_tuple ?out ?attrs u, i) \<in> rsettled_tuples (RSS \<pi>) \<alpha>"
      unfolding CYL_def by (cases p) auto
    define f where "f = (\<lambda>a. u ! index ?out a)"
    have ueq: "u = map f ?out"
      unfolding f_def
      by (rule nth_equalityI) (auto simp: lu index_nth_id[OF distinct_fv_tra])
    define Vu where "Vu = lval (Some \<circ> f) ?out"
    have Vu_nth: "\<And>a. a \<in> set ?out \<Longrightarrow> Vu ! a = f a"
      unfolding Vu_def by simp
    have uVu: "map ((!) Vu) ?out = u"
      using ueq by (simp add: Vu_def comp_def)
    have permu: "perm_tuple ?out ?attrs u = map f ?attrs"
      using perm_tuple_restrict[OF sub, of f] ueq by simp
    from mem obtain v' where w_eq: "perm_tuple ?out ?attrs u = map ((!) v') ?attrs"
      and mon': "(v', i) \<in> RSS \<pi> \<alpha>"
      unfolding rsettled_tuples_def by auto
    have ptw: "\<And>a. a \<in> FV_tra \<alpha> \<Longrightarrow> f a = v' ! a"
      using permu w_eq by (fastforce simp: map_eq_conv)
    have agree: "\<forall>a \<in> FV_tra \<alpha>. v' ! a = Vu ! a"
    proof
      fix a assume a: "a \<in> FV_tra \<alpha>"
      have ao: "a \<in> set ?out" using a OA by auto
      show "v' ! a = Vu ! a" using Vu_nth[OF ao] ptw[OF a] by simp
    qed
    have monVu: "(Vu, i) \<in> RSS \<pi> \<alpha>" by (rule RSS_mono[OF agree mon'])
    show "p \<in> rsettled_tuples (RSS \<pi>) (ExtendEq \<alpha> x t)"
      unfolding p rsettled_tuples_def
      by (intro CollectI exI[of _ Vu] exI[of _ i] conjI)
         (use monVu uVu in \<open>simp_all\<close>)
  qed
qed
lemma exists_tuple_nth:
  "perm_tuple (fv_tra \<alpha>) (filter (\<lambda>x. 0 < x) (fv_tra \<alpha>)) (map (nth w) (fv_tra \<alpha>))
   = map (\<lambda>n. w ! Suc n) (fv_tra (Exists \<alpha>))"
  using exists_tuple[of \<alpha> "Some \<circ> (!) w"] by (simp add: comp_def)

lemma rverdicts_Exists:
  "rverdicts (RSS \<pi>) \<pi> (Exists \<alpha>) = EXISTS (fv_tra \<alpha>) (rverdicts (RSS \<pi>) \<pi> \<alpha>)"
proof (rule set_eqI, rule iffI)
  fix p
  assume "p \<in> rverdicts (RSS \<pi>) \<pi> (Exists \<alpha>)"
  then obtain v i where p: "p = (map (nth v) (fv_tra (Exists \<alpha>)), i)"
    and mon0: "ooomon_rt (RSS \<pi>) \<pi> v i (Exists \<alpha>)"
    unfolding rverdicts_def by auto
  from mon0 obtain z where mon: "ooomon_rt (RSS \<pi>) \<pi> (z # v) i \<alpha>" by auto
  have pre: "(map (nth (z # v)) (fv_tra \<alpha>), i) \<in> rverdicts (RSS \<pi>) \<pi> \<alpha>"
    unfolding mem_rverdicts using mon by blast
  have tuple: "perm_tuple (fv_tra \<alpha>) (filter (\<lambda>x. x \<noteq> 0) (fv_tra \<alpha>)) (map (nth (z # v)) (fv_tra \<alpha>))
             = map (nth v) (fv_tra (Exists \<alpha>))"
    using exists_tuple_nth[of \<alpha> "z # v"] by (simp add: comp_def)
  show "p \<in> EXISTS (fv_tra \<alpha>) (rverdicts (RSS \<pi>) \<pi> \<alpha>)" unfolding EXISTS_def
  proof (rule image_eqI[OF _ pre])
    show "p = map_prod (perm_tuple (fv_tra \<alpha>) (filter (\<lambda>x. x \<noteq> 0) (fv_tra \<alpha>))) id (map (nth (z # v)) (fv_tra \<alpha>), i)"
      using p tuple by auto
  qed
next
  fix p
  assume "p \<in> EXISTS (fv_tra \<alpha>) (rverdicts (RSS \<pi>) \<pi> \<alpha>)"
  then obtain q where q: "q \<in> rverdicts (RSS \<pi>) \<pi> \<alpha>"
    and pq: "p = map_prod (perm_tuple (fv_tra \<alpha>) (filter (\<lambda>x. x \<noteq> 0) (fv_tra \<alpha>))) id q"
    unfolding EXISTS_def by auto
  from q obtain v i where q_eq: "q = (map (nth v) (fv_tra \<alpha>), i)"
    and mon: "ooomon_rt (RSS \<pi>) \<pi> v i \<alpha>"
    unfolding rverdicts_def by auto
  define v' where "v' = lval (\<lambda>n. Some (v ! Suc n)) (fv_tra (Exists \<alpha>))"
  have tuple: "perm_tuple (fv_tra \<alpha>) (filter (\<lambda>x. x \<noteq> 0) (fv_tra \<alpha>)) (map (nth v) (fv_tra \<alpha>))
             = map (nth v') (fv_tra (Exists \<alpha>))"
    using exists_tuple_nth[of \<alpha> v] by (simp add: comp_def v'_def)
  have p: "p = (map (nth v') (fv_tra (Exists \<alpha>)), i)"
    using pq q_eq by (metis q_eq pq tuple map_prod_simp id_def)
  have "\<forall>x \<in> FV_tra \<alpha>. (v ! 0 # v') ! x = v ! x"
    by (auto simp: v'_def fvi_Suc nth_Cons split: nat.splits)
  then have mon': "ooomon_rt (RSS \<pi>) \<pi> (v ! 0 # v') i \<alpha>"
    using ooomon_rt_cong[OF RSS_fv_settled] mon by metis
  have monE: "ooomon_rt (RSS \<pi>) \<pi> v' i (Exists \<alpha>)"
    using mon' by auto
  show "p \<in> rverdicts (RSS \<pi>) \<pi> (Exists \<alpha>)"
    unfolding p mem_rverdicts using monE by blast
qed

lemma rsettled_tuples_Pred:
  assumes vc: "\<forall>t \<in> set ts. Formula.is_Const t \<or> Formula.is_Var t"
  shows "rsettled_tuples (RSS \<pi>) (Pred p ts) = pred_settled p ts \<pi>"
proof (intro set_eqI iffI)
  have vc': "\<forall>t \<in> set ts. trm.is_Var t \<or> trm.is_Const t" using vc by blast
  have fvname: "FV_tra (Pred STR '''' ts) = FV_tra (Pred p ts)" by simp
  fix q assume "q \<in> rsettled_tuples (RSS \<pi>) (Pred p ts)"
  then obtain v i where q: "q = (map ((!) v) (fv_tra (Pred p ts)), i)"
    and mem: "((p, map (Formula.eval_trm v) ts), i) \<in> rsettled \<pi> \<or> (p, map (Formula.eval_trm v) ts) \<in> r\<Gamma> \<pi> i"
    unfolding rsettled_tuples_def by auto
  have "Monitor.match ts (map (Formula.eval_trm v) ts) \<noteq> None"
  proof
    assume n: "Monitor.match ts (map (Formula.eval_trm v) ts) = None"
    have "\<forall>f. FV_tra (Pred STR '''' ts) \<subseteq> dom f \<longrightarrow> map (eval_trm f) ts \<noteq> map (Formula.eval_trm v) ts"
      using match_NoneD[OF n vc'] by simp
    moreover have "FV_tra (Pred STR '''' ts) \<subseteq> dom (Some \<circ> (!) v)" by (auto simp: dom_def)
    ultimately show False by (metis eval_trm_Some_nth)
  qed
  then obtain f where mf: "Monitor.match ts (map (Formula.eval_trm v) ts) = Some f" by auto
  have sd: "dom f = FV_tra (Pred p ts)" "map (eval_trm f) ts = map (Formula.eval_trm v) ts"
    using match_SomeD[OF mf vc'] fvname by auto
  have tvar: "trm.Var x \<in> set ts" if "x \<in> FV_tra (Pred p ts)" for x
  proof -
    from that obtain t where "t \<in> set ts" "x \<in> fv_trm t" by (auto simp: fv_tra_def)
    with vc' show ?thesis by (cases t) auto
  qed
  have fvfeq: "map (the \<circ> f) (fv_tra (Pred p ts)) = map ((!) v) (fv_tra (Pred p ts))"
  proof (intro map_cong refl)
    fix x assume "x \<in> set (fv_tra (Pred p ts))"
    then have xf: "x \<in> FV_tra (Pred p ts)" by simp
    have "trm.Var x \<in> set ts" by (rule tvar[OF xf])
    then have "eval_trm f (trm.Var x) = Formula.eval_trm v (trm.Var x)"
      using sd(2) by (fastforce simp: map_eq_conv)
    then show "(the \<circ> f) x = (!) v x" by simp
  qed
  show "q \<in> pred_settled p ts \<pi>"
    unfolding q pred_settled_def using mem mf fvfeq by fastforce
next
  have vc': "\<forall>t \<in> set ts. trm.is_Var t \<or> trm.is_Const t" using vc by blast
  have fvname: "FV_tra (Pred STR '''' ts) = FV_tra (Pred p ts)" by simp
  fix q assume "q \<in> pred_settled p ts \<pi>"
  then obtain u w f i where q: "q = (u, i)"
    and dsj: "((p, w), i) \<in> rsettled \<pi> \<or> (p, w) \<in> r\<Gamma> \<pi> i"
    and mf: "Monitor.match ts w = Some f"
    and uf: "u = map (the \<circ> f) (fv_tra (Pred p ts))"
    unfolding pred_settled_def by auto
  have sd: "dom f = FV_tra (Pred p ts)" "map (eval_trm f) ts = w"
    using match_SomeD[OF mf vc'] fvname by auto
  define v where "v = lval f (fv_tra (Pred p ts))"
  have fv: "Formula.fv_trm t \<subseteq> set (fv_tra (Pred p ts))" if "t \<in> set ts" for t
    using that by (auto simp: List.maps_eq)
  have ev: "map (Formula.eval_trm v) ts = w"
    unfolding sd(2)[symmetric]
  proof (rule map_cong[OF refl])
    fix t assume "t \<in> set ts"
    hence "\<forall>x \<in> Formula.fv_trm t. v ! x = the (f x)"
      using fv unfolding v_def by (blast intro: nth_lval)
    thus "Formula.eval_trm v t = eval_trm f t" by (rule eval_trm_nth)
  qed
  have uv: "map ((!) v) (fv_tra (Pred p ts)) = u"
    unfolding uf v_def by (rule map_nth_lval) simp
  have "(v, i) \<in> RSS \<pi> (Pred p ts)" using dsj ev by simp
  then show "q \<in> rsettled_tuples (RSS \<pi>) (Pred p ts)"
    unfolding q mem_rsettled_tuples using uv by blast
qed
lemma rsettled_tuples_Exists:
  "rsettled_tuples (RSS \<pi>) (Exists \<alpha>) = SSE (fv_tra \<alpha>) (rsettled_tuples (RSS \<pi>) \<alpha>)"
proof -
  have feq: "filter (\<lambda>x. x \<noteq> 0) (fv_tra \<alpha>) = filter (\<lambda>x. 0 < x) (fv_tra \<alpha>)"
    by (rule filter_cong) auto
  have FEeq: "fv_tra (Exists \<alpha>) = map (\<lambda>x. x - 1) (filter (\<lambda>x. x \<noteq> 0) (fv_tra \<alpha>))"
    unfolding feq by (rule fv_tra_Exists_shift)
  have lenFE: "length (fv_tra (Exists \<alpha>)) = length (filter (\<lambda>x. x \<noteq> 0) (fv_tra \<alpha>))"
    by (simp add: FEeq)
  have etuple: "\<And>ww. perm_tuple (fv_tra \<alpha>) (filter (\<lambda>x. x \<noteq> 0) (fv_tra \<alpha>)) (map ((!) ww) (fv_tra \<alpha>))
             = map (\<lambda>n. ww ! Suc n) (fv_tra (Exists \<alpha>))"
    unfolding feq by (rule exists_tuple_nth)
  show ?thesis
  proof (intro set_eqI iffI)
    fix q assume "q \<in> rsettled_tuples (RSS \<pi>) (Exists \<alpha>)"
    then obtain w i where q: "q = (map ((!) w) (fv_tra (Exists \<alpha>)), i)"
      and mem: "(w, i) \<in> RSS \<pi> (Exists \<alpha>)"
      unfolding rsettled_tuples_def by auto
    have allz: "\<And>z. (z # w, i) \<in> RSS \<pi> \<alpha>" using mem by simp
    have lenu: "length (map ((!) w) (fv_tra (Exists \<alpha>))) = length (filter (\<lambda>x. x \<noteq> 0) (fv_tra \<alpha>))"
      by (simp add: lenFE del: length_fv_tra)
    have allvcond: "\<forall>v'. length v' = length (fv_tra \<alpha>) \<and>
        perm_tuple (fv_tra \<alpha>) (filter (\<lambda>x. x \<noteq> 0) (fv_tra \<alpha>)) v' = map ((!) w) (fv_tra (Exists \<alpha>))
        \<longrightarrow> (v', i) \<in> rsettled_tuples (RSS \<pi>) \<alpha>"
    proof (intro allI impI, elim conjE)
      fix v' assume lv': "length v' = length (fv_tra \<alpha>)"
        and pv': "perm_tuple (fv_tra \<alpha>) (filter (\<lambda>x. x \<noteq> 0) (fv_tra \<alpha>)) v' = map ((!) w) (fv_tra (Exists \<alpha>))"
      define z0 where "z0 = v' ! index (fv_tra \<alpha>) 0"
      have pweq: "map (\<lambda>y. v' ! index (fv_tra \<alpha>) y) (filter (\<lambda>x. x \<noteq> 0) (fv_tra \<alpha>))
                = map (\<lambda>y. w ! (y - 1)) (filter (\<lambda>x. x \<noteq> 0) (fv_tra \<alpha>))"
      proof -
        have "perm_tuple (fv_tra \<alpha>) (filter (\<lambda>x. x \<noteq> 0) (fv_tra \<alpha>)) v'
            = map (\<lambda>y. v' ! index (fv_tra \<alpha>) y) (filter (\<lambda>x. x \<noteq> 0) (fv_tra \<alpha>))"
          by (simp add: perm_tuple_def)
        moreover have "map ((!) w) (fv_tra (Exists \<alpha>)) = map (\<lambda>y. w ! (y - 1)) (filter (\<lambda>x. x \<noteq> 0) (fv_tra \<alpha>))"
          unfolding FEeq by (simp add: comp_def)
        ultimately show ?thesis using pv' by simp
      qed
      have pw: "\<forall>y \<in> set (filter (\<lambda>x. x \<noteq> 0) (fv_tra \<alpha>)). v' ! index (fv_tra \<alpha>) y = w ! (y - 1)"
        using pweq[unfolded map_eq_conv] by simp
      have mapW: "map ((!) (z0 # w)) (fv_tra \<alpha>) = v'"
      proof (rule nth_equalityI)
        show "length (map ((!) (z0 # w)) (fv_tra \<alpha>)) = length v'" using lv' by simp
        fix k assume k: "k < length (map ((!) (z0 # w)) (fv_tra \<alpha>))"
        then have kF\<alpha>: "k < length (fv_tra \<alpha>)" by simp
        show "map ((!) (z0 # w)) (fv_tra \<alpha>) ! k = v' ! k"
        proof (cases "fv_tra \<alpha> ! k")
          case 0
          have idx0: "index (fv_tra \<alpha>) 0 = k" using 0 kF\<alpha> by (metis distinct_fv_tra index_nth_id)
          show ?thesis using kF\<alpha> 0 by (simp add: z0_def idx0)
        next
          case (Suc n)
          have yin: "fv_tra \<alpha> ! k \<in> set (filter (\<lambda>x. x \<noteq> 0) (fv_tra \<alpha>))"
            using nth_mem[OF kF\<alpha>] Suc by simp
          have idxk: "index (fv_tra \<alpha>) (fv_tra \<alpha> ! k) = k" using kF\<alpha> by (metis distinct_fv_tra index_nth_id)
          have "map ((!) (z0 # w)) (fv_tra \<alpha>) ! k = w ! n"
            using kF\<alpha> Suc by simp
          also have "\<dots> = v' ! index (fv_tra \<alpha>) (fv_tra \<alpha> ! k)" using pw yin Suc by simp
          also have "\<dots> = v' ! k" using idxk by simp
          finally show ?thesis .
        qed
      qed
      have "(z0 # w, i) \<in> RSS \<pi> \<alpha>" by (rule allz)
      then show "(v', i) \<in> rsettled_tuples (RSS \<pi>) \<alpha>"
        unfolding mem_rsettled_tuples using mapW by blast
    qed
    show "q \<in> SSE (fv_tra \<alpha>) (rsettled_tuples (RSS \<pi>) \<alpha>)"
      unfolding SSE_def q using lenu allvcond by simp
  next
    fix q assume "q \<in> SSE (fv_tra \<alpha>) (rsettled_tuples (RSS \<pi>) \<alpha>)"
    then obtain u i where q: "q = (u, i)"
      and lenu: "length u = length (filter (\<lambda>x. x \<noteq> 0) (fv_tra \<alpha>))"
      and allv: "\<forall>v'. length v' = length (fv_tra \<alpha>) \<and>
          perm_tuple (fv_tra \<alpha>) (filter (\<lambda>x. x \<noteq> 0) (fv_tra \<alpha>)) v' = u \<longrightarrow> (v', i) \<in> rsettled_tuples (RSS \<pi>) \<alpha>"
      unfolding SSE_def by auto
    define w where "w = lval (Map.empty(fv_tra (Exists \<alpha>) [\<mapsto>] u)) (fv_tra (Exists \<alpha>))"
    have lw: "length (fv_tra (Exists \<alpha>)) = length u" using lenu lenFE by simp
    have mapw: "map ((!) w) (fv_tra (Exists \<alpha>)) = u"
      unfolding w_def by (rule tuple_lval[OF distinct_fv_tra lw])
    have allz: "\<And>z. (z # w, i) \<in> RSS \<pi> \<alpha>"
    proof -
      fix z
      have lenv: "length (map ((!) (z # w)) (fv_tra \<alpha>)) = length (fv_tra \<alpha>)" by simp
      have pv: "perm_tuple (fv_tra \<alpha>) (filter (\<lambda>x. x \<noteq> 0) (fv_tra \<alpha>)) (map ((!) (z # w)) (fv_tra \<alpha>)) = u"
      proof -
        have "perm_tuple (fv_tra \<alpha>) (filter (\<lambda>x. x \<noteq> 0) (fv_tra \<alpha>)) (map ((!) (z # w)) (fv_tra \<alpha>))
            = map (\<lambda>n. (z # w) ! Suc n) (fv_tra (Exists \<alpha>))" by (rule etuple)
        also have "\<dots> = map ((!) w) (fv_tra (Exists \<alpha>))" by simp
        also have "\<dots> = u" by (rule mapw)
        finally show ?thesis .
      qed
      have "(map ((!) (z # w)) (fv_tra \<alpha>), i) \<in> rsettled_tuples (RSS \<pi>) \<alpha>"
        using allv lenv pv by blast
      then show "(z # w, i) \<in> RSS \<pi> \<alpha>" by (simp add: rsettled_tuples_RSS_iff)
    qed
    have allzf: "(w, i) \<in> RSS \<pi> (Exists \<alpha>)" using allz by simp
    show "q \<in> rsettled_tuples (RSS \<pi>) (Exists \<alpha>)"
      unfolding q mem_rsettled_tuples using mapw allzf by blast
  qed
qed

subsection \<open>The capstone: the announced sets are the per-key semantic sets\<close>

text \<open>By induction over @{const wf_rstate}, at every node the announced verdict set @{term VV}
  equals the per-key @{const ooomon_rt}-verdict set and the announced settled set @{term SS}
  equals the per-key settled set.  Each case rewrites @{term VV}/@{term SS} through the
  operator's combinator and closes by the matching compositionality lemma and the children's
  induction hypotheses.\<close>

subsection \<open>Compositionality at the two temporal special operators\<close>

lemma fv_tra_Prev[simp]: "fv_tra (Prev I \<beta>) = fv_tra \<beta>"
  by (simp add: fv_tra_def)

lemma fv_tra_Next[simp]: "fv_tra (Next I \<beta>) = fv_tra \<beta>"
  by (simp add: fv_tra_def)

lemma rverdicts_Prev:
  "rverdicts S \<pi> (Prev I \<beta>) = prev_emitted I (r\<tau> \<pi>) (rverdicts S \<pi> \<beta>)"
proof (intro set_eqI iffI)
  fix p :: "event_data list \<times> nat"
  assume "p \<in> rverdicts S \<pi> (Prev I \<beta>)"
  then obtain v i where p: "p = (map ((!) v) (fv_tra (Prev I \<beta>)), i)"
    and sem: "ooomon_rt S \<pi> v i (Prev I \<beta>)"
    unfolding rverdicts_def by blast
  obtain j where ij: "i = Suc j" using sem by (cases i) auto
  have q: "prev_qual I (r\<tau> \<pi>) (Suc j)" and cb: "ooomon_rt S \<pi> v j \<beta>"
    using sem unfolding ij ooomon_rt_Prev_qual by auto
  have "(map ((!) v) (fv_tra \<beta>), j) \<in> rverdicts S \<pi> \<beta>"
    using cb unfolding rverdicts_def by auto
  then show "p \<in> prev_emitted I (r\<tau> \<pi>) (rverdicts S \<pi> \<beta>)"
    unfolding prev_emitted_def using ij q p by auto
next
  fix p :: "event_data list \<times> nat"
  assume "p \<in> prev_emitted I (r\<tau> \<pi>) (rverdicts S \<pi> \<beta>)"
  then obtain w j where p: "p = (w, Suc j)" and wj: "(w, j) \<in> rverdicts S \<pi> \<beta>"
    and q: "prev_qual I (r\<tau> \<pi>) (Suc j)" unfolding prev_emitted_def by blast
  from wj obtain v where w: "w = map ((!) v) (fv_tra \<beta>)" and cb: "ooomon_rt S \<pi> v j \<beta>"
    unfolding rverdicts_def by blast
  have sem: "ooomon_rt S \<pi> v (Suc j) (Prev I \<beta>)" unfolding ooomon_rt_Prev_qual using q cb by simp
  show "p \<in> rverdicts S \<pi> (Prev I \<beta>)"
    unfolding rverdicts_def using p w sem by fastforce
qed

lemma rsettled_tuples_Prev:
  "rsettled_tuples (RSS \<pi>) (Prev I \<beta>)
   = prev_settled (r\<tau> \<pi>) (card (FV_tra \<beta>)) (rsettled_tuples (RSS \<pi>) \<beta>)"
proof (intro set_eqI iffI)
  fix p :: "event_data list \<times> nat"
  assume "p \<in> rsettled_tuples (RSS \<pi>) (Prev I \<beta>)"
  then obtain v i where p: "p = (map ((!) v) (fv_tra (Prev I \<beta>)), i)"
    and mem: "(v, i) \<in> RSS \<pi> (Prev I \<beta>)"
    unfolding rsettled_tuples_def by blast
  have cardl: "card (FV_tra \<beta>) = length (fv_tra \<beta>)"
    by (metis distinct_card distinct_fv_tra)
  have kn: "r\<tau> \<pi> i \<noteq> None" using mem by simp
  have ch: "r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> RSS \<pi> \<beta>" if "i = Suc j" for j using mem that by simp
  have tup: "(map ((!) v) (fv_tra \<beta>), j) \<in> rsettled_tuples (RSS \<pi>) \<beta>" if "i = Suc j" for j
    using ch[OF that] unfolding rsettled_tuples_def by auto
  show "p \<in> prev_settled (r\<tau> \<pi>) (card (FV_tra \<beta>)) (rsettled_tuples (RSS \<pi>) \<beta>)"
    unfolding prev_settled_def using p kn ch tup cardl by auto
next
  fix p :: "event_data list \<times> nat"
  assume A: "p \<in> prev_settled (r\<tau> \<pi>) (card (FV_tra \<beta>)) (rsettled_tuples (RSS \<pi>) \<beta>)"
  obtain w i where p: "p = (w, i)" by fastforce
  have len: "length w = card (FV_tra \<beta>)" and kn: "r\<tau> \<pi> i \<noteq> None"
    and ch: "\<forall>j. i = Suc j \<longrightarrow> r\<tau> \<pi> j \<noteq> None \<and> (w, j) \<in> rsettled_tuples (RSS \<pi>) \<beta>"
    using A unfolding p prev_settled_def by auto
  show "p \<in> rsettled_tuples (RSS \<pi>) (Prev I \<beta>)"
  proof (cases i)
    case 0
    have lenl: "length w = length (fv_tra (Prev I \<beta>))"
      using len distinct_card[OF distinct_fv_tra, of \<beta>] by simp
    obtain v where wv: "map ((!) v) (fv_tra (Prev I \<beta>)) = w"
      using realize_tuple[OF lenl] by blast
    have "(v, i) \<in> RSS \<pi> (Prev I \<beta>)" using kn 0 by simp
    then show ?thesis unfolding rsettled_tuples_def p using wv by force
  next
    case (Suc j)
    have knj: "r\<tau> \<pi> j \<noteq> None" and tupj: "(w, j) \<in> rsettled_tuples (RSS \<pi>) \<beta>"
      using ch Suc by auto
    from tupj obtain v where wv: "w = map ((!) v) (fv_tra \<beta>)"
      and memj: "(v, j) \<in> RSS \<pi> \<beta>"
      unfolding rsettled_tuples_def by blast
    have "(v, i) \<in> RSS \<pi> (Prev I \<beta>)" using kn knj memj Suc by simp
    then show ?thesis unfolding rsettled_tuples_def p using wv by auto
  qed
qed

lemma rverdicts_Next:
  "rverdicts S \<pi> (Next I \<beta>) = next_emitted I (r\<tau> \<pi>) (rverdicts S \<pi> \<beta>)"
proof (intro set_eqI iffI)
  fix p :: "event_data list \<times> nat"
  assume "p \<in> rverdicts S \<pi> (Next I \<beta>)"
  then obtain v i where p: "p = (map ((!) v) (fv_tra (Next I \<beta>)), i)"
    and sem: "ooomon_rt S \<pi> v i (Next I \<beta>)"
    unfolding rverdicts_def by blast
  have q: "next_qual I (r\<tau> \<pi>) i" and cb: "ooomon_rt S \<pi> v (Suc i) \<beta>"
    using sem unfolding ooomon_rt_Next_qual by auto
  have "(map ((!) v) (fv_tra \<beta>), Suc i) \<in> rverdicts S \<pi> \<beta>"
    using cb unfolding rverdicts_def by auto
  then show "p \<in> next_emitted I (r\<tau> \<pi>) (rverdicts S \<pi> \<beta>)"
    unfolding next_emitted_def using p q by auto
next
  fix p :: "event_data list \<times> nat"
  assume "p \<in> next_emitted I (r\<tau> \<pi>) (rverdicts S \<pi> \<beta>)"
  then obtain w i where p: "p = (w, i)" and wj: "(w, Suc i) \<in> rverdicts S \<pi> \<beta>"
    and q: "next_qual I (r\<tau> \<pi>) i" unfolding next_emitted_def by blast
  from wj obtain v where w: "w = map ((!) v) (fv_tra \<beta>)" and cb: "ooomon_rt S \<pi> v (Suc i) \<beta>"
    unfolding rverdicts_def by blast
  have sem: "ooomon_rt S \<pi> v i (Next I \<beta>)" unfolding ooomon_rt_Next_qual using q cb by simp
  show "p \<in> rverdicts S \<pi> (Next I \<beta>)"
    unfolding rverdicts_def using p w sem by fastforce
qed

lemma rsettled_tuples_Next:
  "rsettled_tuples (RSS \<pi>) (Next I \<beta>)
   = next_settled (r\<tau> \<pi>) (card (FV_tra \<beta>)) (rsettled_tuples (RSS \<pi>) \<beta>)"
proof (intro set_eqI iffI)
  fix p :: "event_data list \<times> nat"
  assume "p \<in> rsettled_tuples (RSS \<pi>) (Next I \<beta>)"
  then obtain v i where p: "p = (map ((!) v) (fv_tra (Next I \<beta>)), i)"
    and mem: "(v, i) \<in> RSS \<pi> (Next I \<beta>)"
    unfolding rsettled_tuples_def by blast
  have cardl: "card (FV_tra \<beta>) = length (fv_tra \<beta>)"
    by (metis distinct_card distinct_fv_tra)
  have kn: "r\<tau> \<pi> i \<noteq> None" and kns: "r\<tau> \<pi> (Suc i) \<noteq> None" and memS: "(v, Suc i) \<in> RSS \<pi> \<beta>"
    using mem by simp_all
  have tup: "(map ((!) v) (fv_tra \<beta>), Suc i) \<in> rsettled_tuples (RSS \<pi>) \<beta>"
    using memS unfolding rsettled_tuples_def by auto
  show "p \<in> next_settled (r\<tau> \<pi>) (card (FV_tra \<beta>)) (rsettled_tuples (RSS \<pi>) \<beta>)"
    unfolding next_settled_def using p kn kns tup cardl by auto
next
  fix p :: "event_data list \<times> nat"
  assume A: "p \<in> next_settled (r\<tau> \<pi>) (card (FV_tra \<beta>)) (rsettled_tuples (RSS \<pi>) \<beta>)"
  obtain w i where p: "p = (w, i)" by fastforce
  have len: "length w = card (FV_tra \<beta>)" and kn: "r\<tau> \<pi> i \<noteq> None" and kns: "r\<tau> \<pi> (Suc i) \<noteq> None"
    and tupS: "(w, Suc i) \<in> rsettled_tuples (RSS \<pi>) \<beta>"
    using A unfolding p next_settled_def by auto
  from tupS obtain v where wv: "w = map ((!) v) (fv_tra \<beta>)"
    and memS: "(v, Suc i) \<in> RSS \<pi> \<beta>"
    unfolding rsettled_tuples_def by blast
  have "(v, i) \<in> RSS \<pi> (Next I \<beta>)" using kn kns memS by simp
  then show "p \<in> rsettled_tuples (RSS \<pi>) (Next I \<beta>)"
    unfolding rsettled_tuples_def p using wv by force
qed

subsection \<open>Compositionality at the Since node\<close>

lemma rverdicts_Since:
  assumes fvs: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>" and fvS: "fv_settled S"
  shows "rverdicts S \<pi> (Since \<alpha> I \<beta>)
   = apfst (perm_tuple (fv_tra \<beta>) (fv_tra (Since \<alpha> I \<beta>))) `
       since_emitted (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (r\<tau> \<pi>)
         (rverdicts S \<pi> \<alpha>) (rverdicts S \<pi> \<beta>)"
proof (intro set_eqI iffI)
  fix p :: "event_data list \<times> nat"
  assume "p \<in> rverdicts S \<pi> (Since \<alpha> I \<beta>)"
  then obtain v i where p: "p = (map ((!) v) (fv_tra (Since \<alpha> I \<beta>)), i)"
    and sem: "ooomon_rt S \<pi> v i (Since \<alpha> I \<beta>)"
    unfolding rverdicts_def by blast
  from sem obtain j where ji: "j \<le> i" and q: "since_qual I (r\<tau> \<pi>) j i"
    and cb: "ooomon_rt S \<pi> v j \<beta>" and ch: "\<And>k. k \<in> {j<..i} \<Longrightarrow> ooomon_rt S \<pi> v k \<alpha>"
    unfolding ooomon_rt_Since_qual by blast
  have p\<beta>: "perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) (map ((!) v) (fv_tra \<beta>)) = map ((!) v) (fv_tra \<alpha>)"
    by (rule perm_tuple_restrict) (use fvs in simp)
  have pS: "perm_tuple (fv_tra \<beta>) (fv_tra (Since \<alpha> I \<beta>)) (map ((!) v) (fv_tra \<beta>))
          = map ((!) v) (fv_tra (Since \<alpha> I \<beta>))"
    by (rule perm_tuple_restrict) (use fvs in auto)
  have wit: "(map ((!) v) (fv_tra \<beta>), j) \<in> rverdicts S \<pi> \<beta>"
    unfolding rverdicts_def using cb by blast
  have cha: "(perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) (map ((!) v) (fv_tra \<beta>)), k) \<in> rverdicts S \<pi> \<alpha>"
    if k: "k \<in> {j<..i}" for k
    unfolding p\<beta> rverdicts_def using ch[OF k] by blast
  have mem: "(map ((!) v) (fv_tra \<beta>), i)
      \<in> since_emitted (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (r\<tau> \<pi>)
          (rverdicts S \<pi> \<alpha>) (rverdicts S \<pi> \<beta>)"
    unfolding since_emitted_def using ji q wit cha by blast
  show "p \<in> apfst (perm_tuple (fv_tra \<beta>) (fv_tra (Since \<alpha> I \<beta>))) `
       since_emitted (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (r\<tau> \<pi>)
         (rverdicts S \<pi> \<alpha>) (rverdicts S \<pi> \<beta>)"
    using mem unfolding p pS[symmetric] by force
next
  fix p :: "event_data list \<times> nat"
  assume "p \<in> apfst (perm_tuple (fv_tra \<beta>) (fv_tra (Since \<alpha> I \<beta>))) `
       since_emitted (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (r\<tau> \<pi>)
         (rverdicts S \<pi> \<alpha>) (rverdicts S \<pi> \<beta>)"
  then obtain w i where p: "p = (perm_tuple (fv_tra \<beta>) (fv_tra (Since \<alpha> I \<beta>)) w, i)"
    and mem: "(w, i) \<in> since_emitted (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (r\<tau> \<pi>)
        (rverdicts S \<pi> \<alpha>) (rverdicts S \<pi> \<beta>)" by auto
  from mem obtain j where ji: "j \<le> i" and q: "since_qual I (r\<tau> \<pi>) j i"
    and wit: "(w, j) \<in> rverdicts S \<pi> \<beta>"
    and ch: "\<And>k. k \<in> {j<..i} \<Longrightarrow> (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) w, k) \<in> rverdicts S \<pi> \<alpha>"
    unfolding since_emitted_def by blast
  from wit obtain v where w: "w = map ((!) v) (fv_tra \<beta>)"
    and cb: "ooomon_rt S \<pi> v j \<beta>"
    unfolding rverdicts_def by blast
  have p\<beta>: "perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) w = map ((!) v) (fv_tra \<alpha>)"
    unfolding w by (rule perm_tuple_restrict) (use fvs in simp)
  have cha: "ooomon_rt S \<pi> v k \<alpha>" if k: "k \<in> {j<..i}" for k
  proof -
    from ch[OF k] obtain u where ueq: "map ((!) u) (fv_tra \<alpha>) = map ((!) v) (fv_tra \<alpha>)"
      and semu: "ooomon_rt S \<pi> u k \<alpha>"
      unfolding p\<beta> rverdicts_def by force
    have ag: "\<forall>x \<in> FV_tra \<alpha>. u ! x = v ! x"
      using agree_of_map_nth[OF ueq] by blast
    show ?thesis using ooomon_rt_cong[OF fvS ag] semu by blast
  qed
  have sem: "ooomon_rt S \<pi> v i (Since \<alpha> I \<beta>)"
    unfolding ooomon_rt_Since_qual using ji q cb cha by blast
  have pS: "perm_tuple (fv_tra \<beta>) (fv_tra (Since \<alpha> I \<beta>)) w
          = map ((!) v) (fv_tra (Since \<alpha> I \<beta>))"
    unfolding w by (rule perm_tuple_restrict) (use fvs in auto)
  show "p \<in> rverdicts S \<pi> (Since \<alpha> I \<beta>)"
    unfolding rverdicts_def p pS using sem by blast
qed

lemma rsettled_tuples_Since:
  assumes fvs: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>"
  shows "rsettled_tuples (RSS \<pi>) (Since \<alpha> I \<beta>)
   = apfst (perm_tuple (fv_tra \<beta>) (fv_tra (Since \<alpha> I \<beta>))) `
       since_settled (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (r\<tau> \<pi>) (card (FV_tra \<beta>))
         (rsettled_tuples (RSS \<pi>) \<alpha>) (rsettled_tuples (RSS \<pi>) \<beta>)"
proof (intro set_eqI iffI)
  fix p :: "event_data list \<times> nat"
  assume "p \<in> rsettled_tuples (RSS \<pi>) (Since \<alpha> I \<beta>)"
  then obtain v i where p: "p = (map ((!) v) (fv_tra (Since \<alpha> I \<beta>)), i)"
    and mem: "(v, i) \<in> RSS \<pi> (Since \<alpha> I \<beta>)"
    unfolding rsettled_tuples_def by blast
  have ti: "r\<tau> \<pi> i \<noteq> None"
    and W: "\<And>j. j \<in> nreach_past \<pi> I i \<Longrightarrow>
        r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> RSS \<pi> \<beta> \<and> (\<forall>k \<in> {j<..i}. (v, k) \<in> RSS \<pi> \<alpha>)"
    using mem by auto
  have p\<beta>: "perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) (map ((!) v) (fv_tra \<beta>)) = map ((!) v) (fv_tra \<alpha>)"
    by (rule perm_tuple_restrict) (use fvs in simp)
  have pS: "perm_tuple (fv_tra \<beta>) (fv_tra (Since \<alpha> I \<beta>)) (map ((!) v) (fv_tra \<beta>))
          = map ((!) v) (fv_tra (Since \<alpha> I \<beta>))"
    by (rule perm_tuple_restrict) (use fvs in auto)
  have lw: "length (map ((!) v) (fv_tra \<beta>)) = card (FV_tra \<beta>)"
    by (metis distinct_card distinct_fv_tra length_map)
  have Wcand: "r\<tau> \<pi> j \<noteq> None \<and> (map ((!) v) (fv_tra \<beta>), j) \<in> rsettled_tuples (RSS \<pi>) \<beta> \<and>
        (\<forall>k \<in> {j<..i}. (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) (map ((!) v) (fv_tra \<beta>)), k)
           \<in> rsettled_tuples (RSS \<pi>) \<alpha>)"
    if jle: "j \<le> i" and nf: "\<not> tfail I (r\<tau> \<pi>) i j" for j
  proof -
    have jc: "j \<in> nreach_past \<pi> I i" using jle nf by (simp add: nreach_past_tfail)
    from W[OF jc] have tj: "r\<tau> \<pi> j \<noteq> None" and mb: "(v, j) \<in> RSS \<pi> \<beta>"
      and ma: "\<And>k. k \<in> {j<..i} \<Longrightarrow> (v, k) \<in> RSS \<pi> \<alpha>" by auto
    have b: "(map ((!) v) (fv_tra \<beta>), j) \<in> rsettled_tuples (RSS \<pi>) \<beta>"
      unfolding rsettled_tuples_def using mb by blast
    have a: "(perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) (map ((!) v) (fv_tra \<beta>)), k)
           \<in> rsettled_tuples (RSS \<pi>) \<alpha>" if "k \<in> {j<..i}" for k
      unfolding p\<beta> rsettled_tuples_def using ma[OF that] by blast
    show ?thesis using tj b a by blast
  qed
  have mem': "(map ((!) v) (fv_tra \<beta>), i)
      \<in> since_settled (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (r\<tau> \<pi>) (card (FV_tra \<beta>))
          (rsettled_tuples (RSS \<pi>) \<alpha>) (rsettled_tuples (RSS \<pi>) \<beta>)"
    unfolding since_settled_def using lw ti Wcand by auto
  show "p \<in> apfst (perm_tuple (fv_tra \<beta>) (fv_tra (Since \<alpha> I \<beta>))) `
       since_settled (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (r\<tau> \<pi>) (card (FV_tra \<beta>))
         (rsettled_tuples (RSS \<pi>) \<alpha>) (rsettled_tuples (RSS \<pi>) \<beta>)"
    using mem' unfolding p pS[symmetric] by force
next
  fix p :: "event_data list \<times> nat"
  assume "p \<in> apfst (perm_tuple (fv_tra \<beta>) (fv_tra (Since \<alpha> I \<beta>))) `
       since_settled (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (r\<tau> \<pi>) (card (FV_tra \<beta>))
         (rsettled_tuples (RSS \<pi>) \<alpha>) (rsettled_tuples (RSS \<pi>) \<beta>)"
  then obtain w i where p: "p = (perm_tuple (fv_tra \<beta>) (fv_tra (Since \<alpha> I \<beta>)) w, i)"
    and mem: "(w, i) \<in> since_settled (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (r\<tau> \<pi>) (card (FV_tra \<beta>))
        (rsettled_tuples (RSS \<pi>) \<alpha>) (rsettled_tuples (RSS \<pi>) \<beta>)" by auto
  have lw: "length w = card (FV_tra \<beta>)"
    and ti: "r\<tau> \<pi> i \<noteq> None"
    and W: "\<And>j. j \<le> i \<Longrightarrow> \<not> tfail I (r\<tau> \<pi>) i j \<Longrightarrow>
        r\<tau> \<pi> j \<noteq> None \<and> (w, j) \<in> rsettled_tuples (RSS \<pi>) \<beta> \<and>
        (\<forall>k \<in> {j<..i}. (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) w, k) \<in> rsettled_tuples (RSS \<pi>) \<alpha>)"
    using mem unfolding since_settled_def by auto
  have lwl: "length w = length (fv_tra \<beta>)"
    using lw by (metis distinct_card distinct_fv_tra)
  obtain v where w: "map ((!) v) (fv_tra \<beta>) = w"
    using realize_tuple[OF lwl] by blast
  have p\<beta>: "perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) w = map ((!) v) (fv_tra \<alpha>)"
    unfolding w[symmetric] by (rule perm_tuple_restrict) (use fvs in simp)
  have ch\<beta>: "(v, j) \<in> RSS \<pi> \<beta>" if jc: "j \<in> nreach_past \<pi> I i" for j
  proof -
    have jle: "j \<le> i" and nf: "\<not> tfail I (r\<tau> \<pi>) i j"
      using jc by (auto simp: nreach_past_tfail)
    from W[OF jle nf] have "(w, j) \<in> rsettled_tuples (RSS \<pi>) \<beta>" by blast
    then have "(map ((!) v) (fv_tra \<beta>), j) \<in> rsettled_tuples (RSS \<pi>) \<beta>" using w by simp
    then show ?thesis by (simp add: rsettled_tuples_RSS_iff)
  qed
  have ch\<alpha>: "(v, k) \<in> RSS \<pi> \<alpha>" if jc: "j \<in> nreach_past \<pi> I i" and kk: "k \<in> {j<..i}" for j k
  proof -
    have jle: "j \<le> i" and nf: "\<not> tfail I (r\<tau> \<pi>) i j"
      using jc by (auto simp: nreach_past_tfail)
    from W[OF jle nf] have "(perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) w, k) \<in> rsettled_tuples (RSS \<pi>) \<alpha>"
      using kk by blast
    then have "(map ((!) v) (fv_tra \<alpha>), k) \<in> rsettled_tuples (RSS \<pi>) \<alpha>" using p\<beta> by simp
    then show ?thesis by (simp add: rsettled_tuples_RSS_iff)
  qed
  have tj: "r\<tau> \<pi> j \<noteq> None" if jc: "j \<in> nreach_past \<pi> I i" for j
    using W jc by (auto simp: nreach_past_tfail)
  have memS: "(v, i) \<in> RSS \<pi> (Since \<alpha> I \<beta>)" using ti tj ch\<beta> ch\<alpha> by auto
  have pS: "perm_tuple (fv_tra \<beta>) (fv_tra (Since \<alpha> I \<beta>)) w
          = map ((!) v) (fv_tra (Since \<alpha> I \<beta>))"
    unfolding w[symmetric] by (rule perm_tuple_restrict) (use fvs in auto)
  show "p \<in> rsettled_tuples (RSS \<pi>) (Since \<alpha> I \<beta>)"
    unfolding rsettled_tuples_def p pS using memS by blast
qed
lemma rverdicts_Until:
  assumes fvs: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>" and fvS: "fv_settled S"
  shows "rverdicts S \<pi> (Until \<alpha> I \<beta>)
   = apfst (perm_tuple (fv_tra \<beta>) (fv_tra (Until \<alpha> I \<beta>))) `
       until_emitted (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (r\<tau> \<pi>)
         (rverdicts S \<pi> \<alpha>) (rverdicts S \<pi> \<beta>)"
proof (intro set_eqI iffI)
  fix p :: "event_data list \<times> nat"
  assume "p \<in> rverdicts S \<pi> (Until \<alpha> I \<beta>)"
  then obtain v i where p: "p = (map ((!) v) (fv_tra (Until \<alpha> I \<beta>)), i)"
    and sem: "ooomon_rt S \<pi> v i (Until \<alpha> I \<beta>)"
    unfolding rverdicts_def by blast
  from sem obtain j where ji: "i \<le> j" and q: "since_qual I (r\<tau> \<pi>) i j"
    and cb: "ooomon_rt S \<pi> v j \<beta>" and ch: "\<And>k. k \<in> {i..<j} \<Longrightarrow> ooomon_rt S \<pi> v k \<alpha>"
    unfolding ooomon_rt_Until_qual by blast
  have p\<beta>: "perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) (map ((!) v) (fv_tra \<beta>)) = map ((!) v) (fv_tra \<alpha>)"
    by (rule perm_tuple_restrict) (use fvs in simp)
  have pS: "perm_tuple (fv_tra \<beta>) (fv_tra (Until \<alpha> I \<beta>)) (map ((!) v) (fv_tra \<beta>))
          = map ((!) v) (fv_tra (Until \<alpha> I \<beta>))"
    by (rule perm_tuple_restrict) (use fvs in auto)
  have wit: "(map ((!) v) (fv_tra \<beta>), j) \<in> rverdicts S \<pi> \<beta>"
    unfolding rverdicts_def using cb by blast
  have cha: "(perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) (map ((!) v) (fv_tra \<beta>)), k) \<in> rverdicts S \<pi> \<alpha>"
    if k: "k \<in> {i..<j}" for k
    unfolding p\<beta> rverdicts_def using ch[OF k] by blast
  have mem: "(map ((!) v) (fv_tra \<beta>), i)
      \<in> until_emitted (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (r\<tau> \<pi>)
          (rverdicts S \<pi> \<alpha>) (rverdicts S \<pi> \<beta>)"
    unfolding until_emitted_def using ji q wit cha by blast
  show "p \<in> apfst (perm_tuple (fv_tra \<beta>) (fv_tra (Until \<alpha> I \<beta>))) `
       until_emitted (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (r\<tau> \<pi>)
         (rverdicts S \<pi> \<alpha>) (rverdicts S \<pi> \<beta>)"
    using mem unfolding p pS[symmetric] by force
next
  fix p :: "event_data list \<times> nat"
  assume "p \<in> apfst (perm_tuple (fv_tra \<beta>) (fv_tra (Until \<alpha> I \<beta>))) `
       until_emitted (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (r\<tau> \<pi>)
         (rverdicts S \<pi> \<alpha>) (rverdicts S \<pi> \<beta>)"
  then obtain w i where p: "p = (perm_tuple (fv_tra \<beta>) (fv_tra (Until \<alpha> I \<beta>)) w, i)"
    and mem: "(w, i) \<in> until_emitted (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (r\<tau> \<pi>)
        (rverdicts S \<pi> \<alpha>) (rverdicts S \<pi> \<beta>)" by auto
  from mem obtain j where ji: "i \<le> j" and q: "since_qual I (r\<tau> \<pi>) i j"
    and wit: "(w, j) \<in> rverdicts S \<pi> \<beta>"
    and ch: "\<And>k. k \<in> {i..<j} \<Longrightarrow> (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) w, k) \<in> rverdicts S \<pi> \<alpha>"
    unfolding until_emitted_def by blast
  from wit obtain v where w: "w = map ((!) v) (fv_tra \<beta>)"
    and cb: "ooomon_rt S \<pi> v j \<beta>"
    unfolding rverdicts_def by blast
  have p\<beta>: "perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) w = map ((!) v) (fv_tra \<alpha>)"
    unfolding w by (rule perm_tuple_restrict) (use fvs in simp)
  have cha: "ooomon_rt S \<pi> v k \<alpha>" if k: "k \<in> {i..<j}" for k
  proof -
    from ch[OF k] obtain u where ueq: "map ((!) u) (fv_tra \<alpha>) = map ((!) v) (fv_tra \<alpha>)"
      and semu: "ooomon_rt S \<pi> u k \<alpha>"
      unfolding p\<beta> rverdicts_def by force
    have ag: "\<forall>x \<in> FV_tra \<alpha>. u ! x = v ! x"
      using agree_of_map_nth[OF ueq] by blast
    show ?thesis using ooomon_rt_cong[OF fvS ag] semu by blast
  qed
  have sem: "ooomon_rt S \<pi> v i (Until \<alpha> I \<beta>)"
    unfolding ooomon_rt_Until_qual using ji q cb cha by blast
  have pS: "perm_tuple (fv_tra \<beta>) (fv_tra (Until \<alpha> I \<beta>)) w
          = map ((!) v) (fv_tra (Until \<alpha> I \<beta>))"
    unfolding w by (rule perm_tuple_restrict) (use fvs in auto)
  show "p \<in> rverdicts S \<pi> (Until \<alpha> I \<beta>)"
    unfolding rverdicts_def p pS using sem by blast
qed

lemma rsettled_tuples_Until:
  assumes fvs: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>"
  shows "rsettled_tuples (RSS \<pi>) (Until \<alpha> I \<beta>)
   = apfst (perm_tuple (fv_tra \<beta>) (fv_tra (Until \<alpha> I \<beta>))) `
       until_settled (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (r\<tau> \<pi>) (card (FV_tra \<beta>))
         (rsettled_tuples (RSS \<pi>) \<alpha>) (rsettled_tuples (RSS \<pi>) \<beta>)"
proof (intro set_eqI iffI)
  fix p :: "event_data list \<times> nat"
  assume "p \<in> rsettled_tuples (RSS \<pi>) (Until \<alpha> I \<beta>)"
  then obtain v i where p: "p = (map ((!) v) (fv_tra (Until \<alpha> I \<beta>)), i)"
    and mem: "(v, i) \<in> RSS \<pi> (Until \<alpha> I \<beta>)"
    unfolding rsettled_tuples_def by blast
  have ti: "r\<tau> \<pi> i \<noteq> None"
    and W: "\<And>j. j \<in> nreach \<pi> I i \<Longrightarrow>
        r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> RSS \<pi> \<beta> \<and> (\<forall>k \<in> {i..<j}. (v, k) \<in> RSS \<pi> \<alpha>)"
    using mem by auto
  have p\<beta>: "perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) (map ((!) v) (fv_tra \<beta>)) = map ((!) v) (fv_tra \<alpha>)"
    by (rule perm_tuple_restrict) (use fvs in simp)
  have pS: "perm_tuple (fv_tra \<beta>) (fv_tra (Until \<alpha> I \<beta>)) (map ((!) v) (fv_tra \<beta>))
          = map ((!) v) (fv_tra (Until \<alpha> I \<beta>))"
    by (rule perm_tuple_restrict) (use fvs in auto)
  have lw: "length (map ((!) v) (fv_tra \<beta>)) = card (FV_tra \<beta>)"
    by (metis distinct_card distinct_fv_tra length_map)
  have Wcand: "r\<tau> \<pi> j \<noteq> None \<and> (map ((!) v) (fv_tra \<beta>), j) \<in> rsettled_tuples (RSS \<pi>) \<beta> \<and>
        (\<forall>k \<in> {i..<j}. (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) (map ((!) v) (fv_tra \<beta>)), k)
           \<in> rsettled_tuples (RSS \<pi>) \<alpha>)"
    if jle: "i \<le> j" and nf: "\<not> tfail I (r\<tau> \<pi>) j i" for j
  proof -
    have jc: "j \<in> nreach \<pi> I i" using jle nf by (simp add: nreach_tfail)
    from W[OF jc] have tj: "r\<tau> \<pi> j \<noteq> None" and mb: "(v, j) \<in> RSS \<pi> \<beta>"
      and ma: "\<And>k. k \<in> {i..<j} \<Longrightarrow> (v, k) \<in> RSS \<pi> \<alpha>" by auto
    have b: "(map ((!) v) (fv_tra \<beta>), j) \<in> rsettled_tuples (RSS \<pi>) \<beta>"
      unfolding rsettled_tuples_def using mb by blast
    have a: "(perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) (map ((!) v) (fv_tra \<beta>)), k)
           \<in> rsettled_tuples (RSS \<pi>) \<alpha>" if "k \<in> {i..<j}" for k
      unfolding p\<beta> rsettled_tuples_def using ma[OF that] by blast
    show ?thesis using tj b a by blast
  qed
  have mem': "(map ((!) v) (fv_tra \<beta>), i)
      \<in> until_settled (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (r\<tau> \<pi>) (card (FV_tra \<beta>))
          (rsettled_tuples (RSS \<pi>) \<alpha>) (rsettled_tuples (RSS \<pi>) \<beta>)"
    unfolding until_settled_def using lw ti Wcand by auto
  show "p \<in> apfst (perm_tuple (fv_tra \<beta>) (fv_tra (Until \<alpha> I \<beta>))) `
       until_settled (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (r\<tau> \<pi>) (card (FV_tra \<beta>))
         (rsettled_tuples (RSS \<pi>) \<alpha>) (rsettled_tuples (RSS \<pi>) \<beta>)"
    using mem' unfolding p pS[symmetric] by force
next
  fix p :: "event_data list \<times> nat"
  assume "p \<in> apfst (perm_tuple (fv_tra \<beta>) (fv_tra (Until \<alpha> I \<beta>))) `
       until_settled (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (r\<tau> \<pi>) (card (FV_tra \<beta>))
         (rsettled_tuples (RSS \<pi>) \<alpha>) (rsettled_tuples (RSS \<pi>) \<beta>)"
  then obtain w i where p: "p = (perm_tuple (fv_tra \<beta>) (fv_tra (Until \<alpha> I \<beta>)) w, i)"
    and mem: "(w, i) \<in> until_settled (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (r\<tau> \<pi>) (card (FV_tra \<beta>))
        (rsettled_tuples (RSS \<pi>) \<alpha>) (rsettled_tuples (RSS \<pi>) \<beta>)" by auto
  have lw: "length w = card (FV_tra \<beta>)"
    and ti: "r\<tau> \<pi> i \<noteq> None"
    and W: "\<And>j. i \<le> j \<Longrightarrow> \<not> tfail I (r\<tau> \<pi>) j i \<Longrightarrow>
        r\<tau> \<pi> j \<noteq> None \<and> (w, j) \<in> rsettled_tuples (RSS \<pi>) \<beta> \<and>
        (\<forall>k \<in> {i..<j}. (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) w, k) \<in> rsettled_tuples (RSS \<pi>) \<alpha>)"
    using mem unfolding until_settled_def by auto
  have lwl: "length w = length (fv_tra \<beta>)"
    using lw by (metis distinct_card distinct_fv_tra)
  obtain v where w: "map ((!) v) (fv_tra \<beta>) = w"
    using realize_tuple[OF lwl] by blast
  have p\<beta>: "perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) w = map ((!) v) (fv_tra \<alpha>)"
    unfolding w[symmetric] by (rule perm_tuple_restrict) (use fvs in simp)
  have ch\<beta>: "(v, j) \<in> RSS \<pi> \<beta>" if jc: "j \<in> nreach \<pi> I i" for j
  proof -
    have jle: "i \<le> j" and nf: "\<not> tfail I (r\<tau> \<pi>) j i"
      using jc by (auto simp: nreach_tfail)
    from W[OF jle nf] have "(w, j) \<in> rsettled_tuples (RSS \<pi>) \<beta>" by blast
    then have "(map ((!) v) (fv_tra \<beta>), j) \<in> rsettled_tuples (RSS \<pi>) \<beta>" using w by simp
    then show ?thesis by (simp add: rsettled_tuples_RSS_iff)
  qed
  have ch\<alpha>: "(v, k) \<in> RSS \<pi> \<alpha>" if jc: "j \<in> nreach \<pi> I i" and kk: "k \<in> {i..<j}" for j k
  proof -
    have jle: "i \<le> j" and nf: "\<not> tfail I (r\<tau> \<pi>) j i"
      using jc by (auto simp: nreach_tfail)
    from W[OF jle nf] have "(perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) w, k) \<in> rsettled_tuples (RSS \<pi>) \<alpha>"
      using kk by blast
    then have "(map ((!) v) (fv_tra \<alpha>), k) \<in> rsettled_tuples (RSS \<pi>) \<alpha>" using p\<beta> by simp
    then show ?thesis by (simp add: rsettled_tuples_RSS_iff)
  qed
  have tj: "r\<tau> \<pi> j \<noteq> None" if jc: "j \<in> nreach \<pi> I i" for j
    using W jc by (auto simp: nreach_tfail)
  have memS: "(v, i) \<in> RSS \<pi> (Until \<alpha> I \<beta>)" using ti tj ch\<beta> ch\<alpha> by auto
  have pS: "perm_tuple (fv_tra \<beta>) (fv_tra (Until \<alpha> I \<beta>)) w
          = map ((!) v) (fv_tra (Until \<alpha> I \<beta>))"
    unfolding w[symmetric] by (rule perm_tuple_restrict) (use fvs in auto)
  show "p \<in> rsettled_tuples (RSS \<pi>) (Until \<alpha> I \<beta>)"
    unfolding rsettled_tuples_def p pS using memS by blast
qed

subsection \<open>Compositionality at the NegSince node\<close>

lemma rverdicts_NegSince:
  assumes fvs: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>"
  shows "rverdicts (RSS \<pi>) \<pi> (NegSince \<alpha> I \<beta>)
   = apfst (perm_tuple (fv_tra \<beta>) (fv_tra (NegSince \<alpha> I \<beta>))) `
       negsince_emitted (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (r\<tau> \<pi>)
         (rsettled_tuples (RSS \<pi>) \<alpha>) (rverdicts (RSS \<pi>) \<pi> \<alpha>) (rverdicts (RSS \<pi>) \<pi> \<beta>)"
proof (intro set_eqI iffI)
  fix p :: "event_data list \<times> nat"
  assume "p \<in> rverdicts (RSS \<pi>) \<pi> (NegSince \<alpha> I \<beta>)"
  then obtain v i where p: "p = (map ((!) v) (fv_tra (NegSince \<alpha> I \<beta>)), i)"
    and sem: "ooomon_rt (RSS \<pi>) \<pi> v i (NegSince \<alpha> I \<beta>)"
    unfolding rverdicts_def by blast
  from sem obtain j where ji: "j \<le> i" and q: "since_qual I (r\<tau> \<pi>) j i"
    and cb: "ooomon_rt (RSS \<pi>) \<pi> v j \<beta>"
    and ch: "\<And>k. k \<in> {j<..i} \<Longrightarrow> (v, k) \<in> RSS \<pi> \<alpha> \<and> \<not> ooomon_rt (RSS \<pi>) \<pi> v k \<alpha>"
    unfolding ooomon_rt_NegSince_qual by blast
  have p\<beta>: "perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) (map ((!) v) (fv_tra \<beta>)) = map ((!) v) (fv_tra \<alpha>)"
    by (rule perm_tuple_restrict) (use fvs in simp)
  have pS: "perm_tuple (fv_tra \<beta>) (fv_tra (NegSince \<alpha> I \<beta>)) (map ((!) v) (fv_tra \<beta>))
          = map ((!) v) (fv_tra (NegSince \<alpha> I \<beta>))"
    by (rule perm_tuple_restrict) (use fvs in auto)
  have wit: "(map ((!) v) (fv_tra \<beta>), j) \<in> rverdicts (RSS \<pi>) \<pi> \<beta>"
    unfolding rverdicts_def using cb by blast
  have chd: "(perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) (map ((!) v) (fv_tra \<beta>)), k)
               \<in> rsettled_tuples (RSS \<pi>) \<alpha>
             \<and> (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) (map ((!) v) (fv_tra \<beta>)), k)
               \<notin> rverdicts (RSS \<pi>) \<pi> \<alpha>"
    if k: "k \<in> {j<..i}" for k
    using ch[OF k] rsettled_tuples_RSS_iff[where v = v and \<alpha> = \<alpha>, folded p\<beta>]
      rverdicts_RSS_iff[where v = v and \<alpha> = \<alpha>, folded p\<beta>] by blast
  have mem: "(map ((!) v) (fv_tra \<beta>), i)
      \<in> negsince_emitted (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (r\<tau> \<pi>)
          (rsettled_tuples (RSS \<pi>) \<alpha>) (rverdicts (RSS \<pi>) \<pi> \<alpha>) (rverdicts (RSS \<pi>) \<pi> \<beta>)"
    unfolding negsince_emitted_def using ji q wit chd by blast
  show "p \<in> apfst (perm_tuple (fv_tra \<beta>) (fv_tra (NegSince \<alpha> I \<beta>))) `
       negsince_emitted (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (r\<tau> \<pi>)
         (rsettled_tuples (RSS \<pi>) \<alpha>) (rverdicts (RSS \<pi>) \<pi> \<alpha>) (rverdicts (RSS \<pi>) \<pi> \<beta>)"
    using mem unfolding p pS[symmetric] by force
next
  fix p :: "event_data list \<times> nat"
  assume "p \<in> apfst (perm_tuple (fv_tra \<beta>) (fv_tra (NegSince \<alpha> I \<beta>))) `
       negsince_emitted (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (r\<tau> \<pi>)
         (rsettled_tuples (RSS \<pi>) \<alpha>) (rverdicts (RSS \<pi>) \<pi> \<alpha>) (rverdicts (RSS \<pi>) \<pi> \<beta>)"
  then obtain w i where p: "p = (perm_tuple (fv_tra \<beta>) (fv_tra (NegSince \<alpha> I \<beta>)) w, i)"
    and mem: "(w, i) \<in> negsince_emitted (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (r\<tau> \<pi>)
        (rsettled_tuples (RSS \<pi>) \<alpha>) (rverdicts (RSS \<pi>) \<pi> \<alpha>) (rverdicts (RSS \<pi>) \<pi> \<beta>)" by auto
  from mem obtain j where ji: "j \<le> i" and q: "since_qual I (r\<tau> \<pi>) j i"
    and wit: "(w, j) \<in> rverdicts (RSS \<pi>) \<pi> \<beta>"
    and ch: "\<And>k. k \<in> {j<..i} \<Longrightarrow> (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) w, k) \<in> rsettled_tuples (RSS \<pi>) \<alpha>
             \<and> (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) w, k) \<notin> rverdicts (RSS \<pi>) \<pi> \<alpha>"
    unfolding negsince_emitted_def by blast
  from wit obtain v where w: "w = map ((!) v) (fv_tra \<beta>)"
    and cb: "ooomon_rt (RSS \<pi>) \<pi> v j \<beta>"
    unfolding rverdicts_def by blast
  have p\<beta>: "perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) w = map ((!) v) (fv_tra \<alpha>)"
    unfolding w by (rule perm_tuple_restrict) (use fvs in simp)
  have chd: "(v, k) \<in> RSS \<pi> \<alpha> \<and> \<not> ooomon_rt (RSS \<pi>) \<pi> v k \<alpha>" if k: "k \<in> {j<..i}" for k
    using ch[OF k] rsettled_tuples_RSS_iff[where v = v and \<alpha> = \<alpha>, folded p\<beta>]
      rverdicts_RSS_iff[where v = v and \<alpha> = \<alpha>, folded p\<beta>] by blast
  have sem: "ooomon_rt (RSS \<pi>) \<pi> v i (NegSince \<alpha> I \<beta>)"
    unfolding ooomon_rt_NegSince_qual using ji q cb chd by blast
  have pS: "perm_tuple (fv_tra \<beta>) (fv_tra (NegSince \<alpha> I \<beta>)) w
          = map ((!) v) (fv_tra (NegSince \<alpha> I \<beta>))"
    unfolding w by (rule perm_tuple_restrict) (use fvs in auto)
  show "p \<in> rverdicts (RSS \<pi>) \<pi> (NegSince \<alpha> I \<beta>)"
    unfolding rverdicts_def p pS using sem by blast
qed

lemma rsettled_tuples_NegSince:
  assumes fvs: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>" and na: "\<not> atomic_tra \<alpha>"
  shows "rsettled_tuples (RSS \<pi>) (NegSince \<alpha> I \<beta>)
   = apfst (perm_tuple (fv_tra \<beta>) (fv_tra (NegSince \<alpha> I \<beta>))) `
       since_settled (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (r\<tau> \<pi>) (card (FV_tra \<beta>))
         (rsettled_tuples (RSS \<pi>) \<alpha>) (rsettled_tuples (RSS \<pi>) \<beta>)"
proof (intro set_eqI iffI)
  fix p :: "event_data list \<times> nat"
  assume "p \<in> rsettled_tuples (RSS \<pi>) (NegSince \<alpha> I \<beta>)"
  then obtain v i where p: "p = (map ((!) v) (fv_tra (NegSince \<alpha> I \<beta>)), i)"
    and mem: "(v, i) \<in> RSS \<pi> (NegSince \<alpha> I \<beta>)"
    unfolding rsettled_tuples_def by blast
  have RSSeq: "RSS \<pi> (NegSince \<alpha> I \<beta>) = {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
     (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> RSS \<pi> \<beta> \<and>
        (\<forall>k \<in> {j <.. i}. (v, k) \<in> RSS \<pi> \<alpha>))}"
    using na by (cases \<alpha>) auto
  have ti: "r\<tau> \<pi> i \<noteq> None"
    and W: "\<And>j. j \<in> nreach_past \<pi> I i \<Longrightarrow>
        r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> RSS \<pi> \<beta> \<and> (\<forall>k \<in> {j<..i}. (v, k) \<in> RSS \<pi> \<alpha>)"
    using mem unfolding RSSeq by auto
  have p\<beta>: "perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) (map ((!) v) (fv_tra \<beta>)) = map ((!) v) (fv_tra \<alpha>)"
    by (rule perm_tuple_restrict) (use fvs in simp)
  have pS: "perm_tuple (fv_tra \<beta>) (fv_tra (NegSince \<alpha> I \<beta>)) (map ((!) v) (fv_tra \<beta>))
          = map ((!) v) (fv_tra (NegSince \<alpha> I \<beta>))"
    by (rule perm_tuple_restrict) (use fvs in auto)
  have lw: "length (map ((!) v) (fv_tra \<beta>)) = card (FV_tra \<beta>)"
    by (metis distinct_card distinct_fv_tra length_map)
  have Wcand: "r\<tau> \<pi> j \<noteq> None \<and> (map ((!) v) (fv_tra \<beta>), j) \<in> rsettled_tuples (RSS \<pi>) \<beta> \<and>
        (\<forall>k \<in> {j<..i}. (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) (map ((!) v) (fv_tra \<beta>)), k)
           \<in> rsettled_tuples (RSS \<pi>) \<alpha>)"
    if jle: "j \<le> i" and nf: "\<not> tfail I (r\<tau> \<pi>) i j" for j
  proof -
    have jc: "j \<in> nreach_past \<pi> I i" using jle nf by (simp add: nreach_past_tfail)
    from W[OF jc] have tj: "r\<tau> \<pi> j \<noteq> None" and mb: "(v, j) \<in> RSS \<pi> \<beta>"
      and ma: "\<And>k. k \<in> {j<..i} \<Longrightarrow> (v, k) \<in> RSS \<pi> \<alpha>" by auto
    have b: "(map ((!) v) (fv_tra \<beta>), j) \<in> rsettled_tuples (RSS \<pi>) \<beta>"
      unfolding rsettled_tuples_def using mb by blast
    have a: "(perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) (map ((!) v) (fv_tra \<beta>)), k)
           \<in> rsettled_tuples (RSS \<pi>) \<alpha>" if "k \<in> {j<..i}" for k
      unfolding p\<beta> rsettled_tuples_def using ma[OF that] by blast
    show ?thesis using tj b a by blast
  qed
  have mem': "(map ((!) v) (fv_tra \<beta>), i)
      \<in> since_settled (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (r\<tau> \<pi>) (card (FV_tra \<beta>))
          (rsettled_tuples (RSS \<pi>) \<alpha>) (rsettled_tuples (RSS \<pi>) \<beta>)"
    unfolding since_settled_def using lw ti Wcand by auto
  show "p \<in> apfst (perm_tuple (fv_tra \<beta>) (fv_tra (NegSince \<alpha> I \<beta>))) `
       since_settled (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (r\<tau> \<pi>) (card (FV_tra \<beta>))
         (rsettled_tuples (RSS \<pi>) \<alpha>) (rsettled_tuples (RSS \<pi>) \<beta>)"
    using mem' unfolding p pS[symmetric] by force
next
  fix p :: "event_data list \<times> nat"
  assume "p \<in> apfst (perm_tuple (fv_tra \<beta>) (fv_tra (NegSince \<alpha> I \<beta>))) `
       since_settled (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (r\<tau> \<pi>) (card (FV_tra \<beta>))
         (rsettled_tuples (RSS \<pi>) \<alpha>) (rsettled_tuples (RSS \<pi>) \<beta>)"
  then obtain w i where p: "p = (perm_tuple (fv_tra \<beta>) (fv_tra (NegSince \<alpha> I \<beta>)) w, i)"
    and mem: "(w, i) \<in> since_settled (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (r\<tau> \<pi>) (card (FV_tra \<beta>))
        (rsettled_tuples (RSS \<pi>) \<alpha>) (rsettled_tuples (RSS \<pi>) \<beta>)" by auto
  have lw: "length w = card (FV_tra \<beta>)"
    and ti: "r\<tau> \<pi> i \<noteq> None"
    and W: "\<And>j. j \<le> i \<Longrightarrow> \<not> tfail I (r\<tau> \<pi>) i j \<Longrightarrow>
        r\<tau> \<pi> j \<noteq> None \<and> (w, j) \<in> rsettled_tuples (RSS \<pi>) \<beta> \<and>
        (\<forall>k \<in> {j<..i}. (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) w, k) \<in> rsettled_tuples (RSS \<pi>) \<alpha>)"
    using mem unfolding since_settled_def by auto
  have lwl: "length w = length (fv_tra \<beta>)"
    using lw by (metis distinct_card distinct_fv_tra)
  obtain v where w: "map ((!) v) (fv_tra \<beta>) = w"
    using realize_tuple[OF lwl] by blast
  have p\<beta>: "perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) w = map ((!) v) (fv_tra \<alpha>)"
    unfolding w[symmetric] by (rule perm_tuple_restrict) (use fvs in simp)
  have ch\<beta>: "(v, j) \<in> RSS \<pi> \<beta>" if jc: "j \<in> nreach_past \<pi> I i" for j
  proof -
    have jle: "j \<le> i" and nf: "\<not> tfail I (r\<tau> \<pi>) i j"
      using jc by (auto simp: nreach_past_tfail)
    from W[OF jle nf] have "(w, j) \<in> rsettled_tuples (RSS \<pi>) \<beta>" by blast
    then have "(map ((!) v) (fv_tra \<beta>), j) \<in> rsettled_tuples (RSS \<pi>) \<beta>" using w by simp
    then show ?thesis by (simp add: rsettled_tuples_RSS_iff)
  qed
  have ch\<alpha>: "(v, k) \<in> RSS \<pi> \<alpha>" if jc: "j \<in> nreach_past \<pi> I i" and kk: "k \<in> {j<..i}" for j k
  proof -
    have jle: "j \<le> i" and nf: "\<not> tfail I (r\<tau> \<pi>) i j"
      using jc by (auto simp: nreach_past_tfail)
    from W[OF jle nf] have "(perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) w, k) \<in> rsettled_tuples (RSS \<pi>) \<alpha>"
      using kk by blast
    then have "(map ((!) v) (fv_tra \<alpha>), k) \<in> rsettled_tuples (RSS \<pi>) \<alpha>" using p\<beta> by simp
    then show ?thesis by (simp add: rsettled_tuples_RSS_iff)
  qed
  have tj: "r\<tau> \<pi> j \<noteq> None" if jc: "j \<in> nreach_past \<pi> I i" for j
    using W jc by (auto simp: nreach_past_tfail)
  have RSSeq: "RSS \<pi> (NegSince \<alpha> I \<beta>) = {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
     (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> RSS \<pi> \<beta> \<and>
        (\<forall>k \<in> {j <.. i}. (v, k) \<in> RSS \<pi> \<alpha>))}"
    using na by (cases \<alpha>) auto
  have memS: "(v, i) \<in> RSS \<pi> (NegSince \<alpha> I \<beta>)"
    unfolding RSSeq using ti tj ch\<beta> ch\<alpha> by auto
  have pS: "perm_tuple (fv_tra \<beta>) (fv_tra (NegSince \<alpha> I \<beta>)) w
          = map ((!) v) (fv_tra (NegSince \<alpha> I \<beta>))"
    unfolding w[symmetric] by (rule perm_tuple_restrict) (use fvs in auto)
  show "p \<in> rsettled_tuples (RSS \<pi>) (NegSince \<alpha> I \<beta>)"
    unfolding rsettled_tuples_def p pS using memS by blast
qed
lemma rverdicts_NegUntil:
  assumes fvs: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>"
  shows "rverdicts (RSS \<pi>) \<pi> (NegUntil \<alpha> I \<beta>)
   = apfst (perm_tuple (fv_tra \<beta>) (fv_tra (NegUntil \<alpha> I \<beta>))) `
       neguntil_emitted (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (r\<tau> \<pi>)
         (rsettled_tuples (RSS \<pi>) \<alpha>) (rverdicts (RSS \<pi>) \<pi> \<alpha>) (rverdicts (RSS \<pi>) \<pi> \<beta>)"
proof (intro set_eqI iffI)
  fix p :: "event_data list \<times> nat"
  assume "p \<in> rverdicts (RSS \<pi>) \<pi> (NegUntil \<alpha> I \<beta>)"
  then obtain v i where p: "p = (map ((!) v) (fv_tra (NegUntil \<alpha> I \<beta>)), i)"
    and sem: "ooomon_rt (RSS \<pi>) \<pi> v i (NegUntil \<alpha> I \<beta>)"
    unfolding rverdicts_def by blast
  from sem obtain j where ji: "i \<le> j" and q: "since_qual I (r\<tau> \<pi>) i j"
    and cb: "ooomon_rt (RSS \<pi>) \<pi> v j \<beta>"
    and ch: "\<And>k. k \<in> {i..<j} \<Longrightarrow> (v, k) \<in> RSS \<pi> \<alpha> \<and> \<not> ooomon_rt (RSS \<pi>) \<pi> v k \<alpha>"
    unfolding ooomon_rt_NegUntil_qual by blast
  have p\<beta>: "perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) (map ((!) v) (fv_tra \<beta>)) = map ((!) v) (fv_tra \<alpha>)"
    by (rule perm_tuple_restrict) (use fvs in simp)
  have pS: "perm_tuple (fv_tra \<beta>) (fv_tra (NegUntil \<alpha> I \<beta>)) (map ((!) v) (fv_tra \<beta>))
          = map ((!) v) (fv_tra (NegUntil \<alpha> I \<beta>))"
    by (rule perm_tuple_restrict) (use fvs in auto)
  have wit: "(map ((!) v) (fv_tra \<beta>), j) \<in> rverdicts (RSS \<pi>) \<pi> \<beta>"
    unfolding rverdicts_def using cb by blast
  have chd: "(perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) (map ((!) v) (fv_tra \<beta>)), k)
               \<in> rsettled_tuples (RSS \<pi>) \<alpha>
             \<and> (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) (map ((!) v) (fv_tra \<beta>)), k)
               \<notin> rverdicts (RSS \<pi>) \<pi> \<alpha>"
    if k: "k \<in> {i..<j}" for k
    using ch[OF k] rsettled_tuples_RSS_iff[where v = v and \<alpha> = \<alpha>, folded p\<beta>]
      rverdicts_RSS_iff[where v = v and \<alpha> = \<alpha>, folded p\<beta>] by blast
  have mem: "(map ((!) v) (fv_tra \<beta>), i)
      \<in> neguntil_emitted (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (r\<tau> \<pi>)
          (rsettled_tuples (RSS \<pi>) \<alpha>) (rverdicts (RSS \<pi>) \<pi> \<alpha>) (rverdicts (RSS \<pi>) \<pi> \<beta>)"
    unfolding neguntil_emitted_def using ji q wit chd by blast
  show "p \<in> apfst (perm_tuple (fv_tra \<beta>) (fv_tra (NegUntil \<alpha> I \<beta>))) `
       neguntil_emitted (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (r\<tau> \<pi>)
         (rsettled_tuples (RSS \<pi>) \<alpha>) (rverdicts (RSS \<pi>) \<pi> \<alpha>) (rverdicts (RSS \<pi>) \<pi> \<beta>)"
    using mem unfolding p pS[symmetric] by force
next
  fix p :: "event_data list \<times> nat"
  assume "p \<in> apfst (perm_tuple (fv_tra \<beta>) (fv_tra (NegUntil \<alpha> I \<beta>))) `
       neguntil_emitted (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (r\<tau> \<pi>)
         (rsettled_tuples (RSS \<pi>) \<alpha>) (rverdicts (RSS \<pi>) \<pi> \<alpha>) (rverdicts (RSS \<pi>) \<pi> \<beta>)"
  then obtain w i where p: "p = (perm_tuple (fv_tra \<beta>) (fv_tra (NegUntil \<alpha> I \<beta>)) w, i)"
    and mem: "(w, i) \<in> neguntil_emitted (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (r\<tau> \<pi>)
        (rsettled_tuples (RSS \<pi>) \<alpha>) (rverdicts (RSS \<pi>) \<pi> \<alpha>) (rverdicts (RSS \<pi>) \<pi> \<beta>)" by auto
  from mem obtain j where ji: "i \<le> j" and q: "since_qual I (r\<tau> \<pi>) i j"
    and wit: "(w, j) \<in> rverdicts (RSS \<pi>) \<pi> \<beta>"
    and ch: "\<And>k. k \<in> {i..<j} \<Longrightarrow> (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) w, k) \<in> rsettled_tuples (RSS \<pi>) \<alpha>
             \<and> (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) w, k) \<notin> rverdicts (RSS \<pi>) \<pi> \<alpha>"
    unfolding neguntil_emitted_def by blast
  from wit obtain v where w: "w = map ((!) v) (fv_tra \<beta>)"
    and cb: "ooomon_rt (RSS \<pi>) \<pi> v j \<beta>"
    unfolding rverdicts_def by blast
  have p\<beta>: "perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) w = map ((!) v) (fv_tra \<alpha>)"
    unfolding w by (rule perm_tuple_restrict) (use fvs in simp)
  have chd: "(v, k) \<in> RSS \<pi> \<alpha> \<and> \<not> ooomon_rt (RSS \<pi>) \<pi> v k \<alpha>" if k: "k \<in> {i..<j}" for k
    using ch[OF k] rsettled_tuples_RSS_iff[where v = v and \<alpha> = \<alpha>, folded p\<beta>]
      rverdicts_RSS_iff[where v = v and \<alpha> = \<alpha>, folded p\<beta>] by blast
  have sem: "ooomon_rt (RSS \<pi>) \<pi> v i (NegUntil \<alpha> I \<beta>)"
    unfolding ooomon_rt_NegUntil_qual using ji q cb chd by blast
  have pS: "perm_tuple (fv_tra \<beta>) (fv_tra (NegUntil \<alpha> I \<beta>)) w
          = map ((!) v) (fv_tra (NegUntil \<alpha> I \<beta>))"
    unfolding w by (rule perm_tuple_restrict) (use fvs in auto)
  show "p \<in> rverdicts (RSS \<pi>) \<pi> (NegUntil \<alpha> I \<beta>)"
    unfolding rverdicts_def p pS using sem by blast
qed

lemma rsettled_tuples_NegUntil:
  assumes fvs: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>" and na: "\<not> atomic_tra \<alpha>"
  shows "rsettled_tuples (RSS \<pi>) (NegUntil \<alpha> I \<beta>)
   = apfst (perm_tuple (fv_tra \<beta>) (fv_tra (NegUntil \<alpha> I \<beta>))) `
       until_settled (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (r\<tau> \<pi>) (card (FV_tra \<beta>))
         (rsettled_tuples (RSS \<pi>) \<alpha>) (rsettled_tuples (RSS \<pi>) \<beta>)"
proof (intro set_eqI iffI)
  fix p :: "event_data list \<times> nat"
  assume "p \<in> rsettled_tuples (RSS \<pi>) (NegUntil \<alpha> I \<beta>)"
  then obtain v i where p: "p = (map ((!) v) (fv_tra (NegUntil \<alpha> I \<beta>)), i)"
    and mem: "(v, i) \<in> RSS \<pi> (NegUntil \<alpha> I \<beta>)"
    unfolding rsettled_tuples_def by blast
  have RSSeq: "RSS \<pi> (NegUntil \<alpha> I \<beta>) = {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
     (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> RSS \<pi> \<beta> \<and>
        (\<forall>k \<in> {i ..< j}. (v, k) \<in> RSS \<pi> \<alpha>))}"
    using na by (cases \<alpha>) auto
  have ti: "r\<tau> \<pi> i \<noteq> None"
    and W: "\<And>j. j \<in> nreach \<pi> I i \<Longrightarrow>
        r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> RSS \<pi> \<beta> \<and> (\<forall>k \<in> {i..<j}. (v, k) \<in> RSS \<pi> \<alpha>)"
    using mem unfolding RSSeq by auto
  have p\<beta>: "perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) (map ((!) v) (fv_tra \<beta>)) = map ((!) v) (fv_tra \<alpha>)"
    by (rule perm_tuple_restrict) (use fvs in simp)
  have pS: "perm_tuple (fv_tra \<beta>) (fv_tra (NegUntil \<alpha> I \<beta>)) (map ((!) v) (fv_tra \<beta>))
          = map ((!) v) (fv_tra (NegUntil \<alpha> I \<beta>))"
    by (rule perm_tuple_restrict) (use fvs in auto)
  have lw: "length (map ((!) v) (fv_tra \<beta>)) = card (FV_tra \<beta>)"
    by (metis distinct_card distinct_fv_tra length_map)
  have Wcand: "r\<tau> \<pi> j \<noteq> None \<and> (map ((!) v) (fv_tra \<beta>), j) \<in> rsettled_tuples (RSS \<pi>) \<beta> \<and>
        (\<forall>k \<in> {i..<j}. (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) (map ((!) v) (fv_tra \<beta>)), k)
           \<in> rsettled_tuples (RSS \<pi>) \<alpha>)"
    if jle: "i \<le> j" and nf: "\<not> tfail I (r\<tau> \<pi>) j i" for j
  proof -
    have jc: "j \<in> nreach \<pi> I i" using jle nf by (simp add: nreach_tfail)
    from W[OF jc] have tj: "r\<tau> \<pi> j \<noteq> None" and mb: "(v, j) \<in> RSS \<pi> \<beta>"
      and ma: "\<And>k. k \<in> {i..<j} \<Longrightarrow> (v, k) \<in> RSS \<pi> \<alpha>" by auto
    have b: "(map ((!) v) (fv_tra \<beta>), j) \<in> rsettled_tuples (RSS \<pi>) \<beta>"
      unfolding rsettled_tuples_def using mb by blast
    have a: "(perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) (map ((!) v) (fv_tra \<beta>)), k)
           \<in> rsettled_tuples (RSS \<pi>) \<alpha>" if "k \<in> {i..<j}" for k
      unfolding p\<beta> rsettled_tuples_def using ma[OF that] by blast
    show ?thesis using tj b a by blast
  qed
  have mem': "(map ((!) v) (fv_tra \<beta>), i)
      \<in> until_settled (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (r\<tau> \<pi>) (card (FV_tra \<beta>))
          (rsettled_tuples (RSS \<pi>) \<alpha>) (rsettled_tuples (RSS \<pi>) \<beta>)"
    unfolding until_settled_def using lw ti Wcand by auto
  show "p \<in> apfst (perm_tuple (fv_tra \<beta>) (fv_tra (NegUntil \<alpha> I \<beta>))) `
       until_settled (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (r\<tau> \<pi>) (card (FV_tra \<beta>))
         (rsettled_tuples (RSS \<pi>) \<alpha>) (rsettled_tuples (RSS \<pi>) \<beta>)"
    using mem' unfolding p pS[symmetric] by force
next
  fix p :: "event_data list \<times> nat"
  assume "p \<in> apfst (perm_tuple (fv_tra \<beta>) (fv_tra (NegUntil \<alpha> I \<beta>))) `
       until_settled (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (r\<tau> \<pi>) (card (FV_tra \<beta>))
         (rsettled_tuples (RSS \<pi>) \<alpha>) (rsettled_tuples (RSS \<pi>) \<beta>)"
  then obtain w i where p: "p = (perm_tuple (fv_tra \<beta>) (fv_tra (NegUntil \<alpha> I \<beta>)) w, i)"
    and mem: "(w, i) \<in> until_settled (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (r\<tau> \<pi>) (card (FV_tra \<beta>))
        (rsettled_tuples (RSS \<pi>) \<alpha>) (rsettled_tuples (RSS \<pi>) \<beta>)" by auto
  have lw: "length w = card (FV_tra \<beta>)"
    and ti: "r\<tau> \<pi> i \<noteq> None"
    and W: "\<And>j. i \<le> j \<Longrightarrow> \<not> tfail I (r\<tau> \<pi>) j i \<Longrightarrow>
        r\<tau> \<pi> j \<noteq> None \<and> (w, j) \<in> rsettled_tuples (RSS \<pi>) \<beta> \<and>
        (\<forall>k \<in> {i..<j}. (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) w, k) \<in> rsettled_tuples (RSS \<pi>) \<alpha>)"
    using mem unfolding until_settled_def by auto
  have lwl: "length w = length (fv_tra \<beta>)"
    using lw by (metis distinct_card distinct_fv_tra)
  obtain v where w: "map ((!) v) (fv_tra \<beta>) = w"
    using realize_tuple[OF lwl] by blast
  have p\<beta>: "perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) w = map ((!) v) (fv_tra \<alpha>)"
    unfolding w[symmetric] by (rule perm_tuple_restrict) (use fvs in simp)
  have ch\<beta>: "(v, j) \<in> RSS \<pi> \<beta>" if jc: "j \<in> nreach \<pi> I i" for j
  proof -
    have jle: "i \<le> j" and nf: "\<not> tfail I (r\<tau> \<pi>) j i"
      using jc by (auto simp: nreach_tfail)
    from W[OF jle nf] have "(w, j) \<in> rsettled_tuples (RSS \<pi>) \<beta>" by blast
    then have "(map ((!) v) (fv_tra \<beta>), j) \<in> rsettled_tuples (RSS \<pi>) \<beta>" using w by simp
    then show ?thesis by (simp add: rsettled_tuples_RSS_iff)
  qed
  have ch\<alpha>: "(v, k) \<in> RSS \<pi> \<alpha>" if jc: "j \<in> nreach \<pi> I i" and kk: "k \<in> {i..<j}" for j k
  proof -
    have jle: "i \<le> j" and nf: "\<not> tfail I (r\<tau> \<pi>) j i"
      using jc by (auto simp: nreach_tfail)
    from W[OF jle nf] have "(perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) w, k) \<in> rsettled_tuples (RSS \<pi>) \<alpha>"
      using kk by blast
    then have "(map ((!) v) (fv_tra \<alpha>), k) \<in> rsettled_tuples (RSS \<pi>) \<alpha>" using p\<beta> by simp
    then show ?thesis by (simp add: rsettled_tuples_RSS_iff)
  qed
  have tj: "r\<tau> \<pi> j \<noteq> None" if jc: "j \<in> nreach \<pi> I i" for j
    using W jc by (auto simp: nreach_tfail)
  have RSSeq: "RSS \<pi> (NegUntil \<alpha> I \<beta>) = {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
     (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> RSS \<pi> \<beta> \<and>
        (\<forall>k \<in> {i ..< j}. (v, k) \<in> RSS \<pi> \<alpha>))}"
    using na by (cases \<alpha>) auto
  have memS: "(v, i) \<in> RSS \<pi> (NegUntil \<alpha> I \<beta>)"
    unfolding RSSeq using ti tj ch\<beta> ch\<alpha> by auto
  have pS: "perm_tuple (fv_tra \<beta>) (fv_tra (NegUntil \<alpha> I \<beta>)) w
          = map ((!) v) (fv_tra (NegUntil \<alpha> I \<beta>))"
    unfolding w[symmetric] by (rule perm_tuple_restrict) (use fvs in auto)
  show "p \<in> rsettled_tuples (RSS \<pi>) (NegUntil \<alpha> I \<beta>)"
    unfolding rsettled_tuples_def p pS using memS by blast
qed

lemma rsettled_tuples_NegSinceAtom:
  assumes fvs: "FV_tra (Pred r ts) \<subseteq> FV_tra \<beta>"
  shows "rsettled_tuples (RSS \<pi>) (NegSince (Pred r ts) I \<beta>)
   = apfst (perm_tuple (fv_tra \<beta>) (fv_tra (NegSince (Pred r ts) I \<beta>))) `
       nssn (perm_tuple (fv_tra \<beta>) (fv_tra (Pred r ts))) I (r\<tau> \<pi>) (card (FV_tra \<beta>))
         (rsettled_tuples (RSS \<pi>) (Pred r ts)) (rsettled_tuples (RSS \<pi>) \<beta>)
         (pred_verdicts r ts \<pi>)"
proof (intro set_eqI iffI)
  fix p :: "event_data list \<times> nat"
  assume "p \<in> rsettled_tuples (RSS \<pi>) (NegSince (Pred r ts) I \<beta>)"
  then obtain v i where p: "p = (map ((!) v) (fv_tra (NegSince (Pred r ts) I \<beta>)), i)"
    and mem: "(v, i) \<in> RSS \<pi> (NegSince (Pred r ts) I \<beta>)"
    unfolding rsettled_tuples_def by blast
  have p\<beta>: "perm_tuple (fv_tra \<beta>) (fv_tra (Pred r ts)) (map ((!) v) (fv_tra \<beta>))
          = map ((!) v) (fv_tra (Pred r ts))"
    by (rule perm_tuple_restrict) (use fvs in simp)
  have pS: "perm_tuple (fv_tra \<beta>) (fv_tra (NegSince (Pred r ts) I \<beta>)) (map ((!) v) (fv_tra \<beta>))
          = map ((!) v) (fv_tra (NegSince (Pred r ts) I \<beta>))"
    by (rule perm_tuple_restrict) (use fvs in auto)
  have lw: "length (map ((!) v) (fv_tra \<beta>)) = card (FV_tra \<beta>)"
    by (metis distinct_card distinct_fv_tra length_map)
  from mem consider
    (win) "r\<tau> \<pi> i \<noteq> None"
      "\<And>j. j \<in> nreach_past \<pi> I i \<Longrightarrow>
          r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> RSS \<pi> \<beta> \<and> (\<forall>k \<in> {j<..i}. (v, k) \<in> RSS \<pi> (Pred r ts))"
    | (kill) "r\<tau> \<pi> i \<noteq> None"
        "\<forall>j \<in> nreach_past \<pi> I i. \<exists>k \<in> {j<..i}. (r, map (Formula.eval_trm v) ts) \<in> r\<Gamma> \<pi> k"
    by auto
  then have mem': "(map ((!) v) (fv_tra \<beta>), i)
      \<in> nssn (perm_tuple (fv_tra \<beta>) (fv_tra (Pred r ts))) I (r\<tau> \<pi>) (card (FV_tra \<beta>))
          (rsettled_tuples (RSS \<pi>) (Pred r ts)) (rsettled_tuples (RSS \<pi>) \<beta>)
          (pred_verdicts r ts \<pi>)"
  proof cases
    case win
    have Wcand: "r\<tau> \<pi> j \<noteq> None \<and> (map ((!) v) (fv_tra \<beta>), j) \<in> rsettled_tuples (RSS \<pi>) \<beta> \<and>
          (\<forall>k \<in> {j<..i}. (perm_tuple (fv_tra \<beta>) (fv_tra (Pred r ts)) (map ((!) v) (fv_tra \<beta>)), k)
             \<in> rsettled_tuples (RSS \<pi>) (Pred r ts))"
      if jle: "j \<le> i" and nf: "\<not> tfail I (r\<tau> \<pi>) i j" for j
    proof -
      have jc: "j \<in> nreach_past \<pi> I i" using jle nf by (simp add: nreach_past_tfail)
      from win(2)[OF jc] have tj: "r\<tau> \<pi> j \<noteq> None" and mb: "(v, j) \<in> RSS \<pi> \<beta>"
        and ma: "\<And>k. k \<in> {j<..i} \<Longrightarrow> (v, k) \<in> RSS \<pi> (Pred r ts)" by auto
      have b: "(map ((!) v) (fv_tra \<beta>), j) \<in> rsettled_tuples (RSS \<pi>) \<beta>"
        unfolding rsettled_tuples_def using mb by blast
      have a: "(perm_tuple (fv_tra \<beta>) (fv_tra (Pred r ts)) (map ((!) v) (fv_tra \<beta>)), k)
             \<in> rsettled_tuples (RSS \<pi>) (Pred r ts)" if "k \<in> {j<..i}" for k
        unfolding p\<beta> rsettled_tuples_def using ma[OF that] by blast
      show ?thesis using tj b a by blast
    qed
    have "(map ((!) v) (fv_tra \<beta>), i)
        \<in> since_settled (perm_tuple (fv_tra \<beta>) (fv_tra (Pred r ts))) I (r\<tau> \<pi>) (card (FV_tra \<beta>))
            (rsettled_tuples (RSS \<pi>) (Pred r ts)) (rsettled_tuples (RSS \<pi>) \<beta>)"
      unfolding since_settled_def using lw win(1) Wcand by auto
    then show ?thesis unfolding nssn_def by blast
  next
    case kill
    have K: "\<exists>k \<in> {j<..i}.
        (perm_tuple (fv_tra \<beta>) (fv_tra (Pred r ts)) (map ((!) v) (fv_tra \<beta>)), k)
          \<in> pred_verdicts r ts \<pi>"
      if jle: "j \<le> i" and nf: "\<not> tfail I (r\<tau> \<pi>) i j" for j
    proof -
      have jc: "j \<in> nreach_past \<pi> I i" using jle nf by (simp add: nreach_past_tfail)
      from kill jc obtain k where k: "k \<in> {j<..i}"
        and pres: "(r, map (Formula.eval_trm v) ts) \<in> r\<Gamma> \<pi> k"
        by blast
      have "(map ((!) v) (fv_tra (Pred r ts)), k) \<in> pred_verdicts r ts \<pi>"
        unfolding pred_verdicts_ooomon_rt[where S = "RSS \<pi>"] using pres by auto
      then show ?thesis unfolding p\<beta> using k by blast
    qed
    have "(map ((!) v) (fv_tra \<beta>), i)
        \<in> nkill_past (perm_tuple (fv_tra \<beta>) (fv_tra (Pred r ts))) I (r\<tau> \<pi>) (card (FV_tra \<beta>))
            (pred_verdicts r ts \<pi>)"
      unfolding nkill_past_def using lw kill(1) K by auto
    then show ?thesis unfolding nssn_def by blast
  qed
  show "p \<in> apfst (perm_tuple (fv_tra \<beta>) (fv_tra (NegSince (Pred r ts) I \<beta>))) `
       nssn (perm_tuple (fv_tra \<beta>) (fv_tra (Pred r ts))) I (r\<tau> \<pi>) (card (FV_tra \<beta>))
         (rsettled_tuples (RSS \<pi>) (Pred r ts)) (rsettled_tuples (RSS \<pi>) \<beta>)
         (pred_verdicts r ts \<pi>)"
    using mem' unfolding p pS[symmetric] by force
next
  fix p :: "event_data list \<times> nat"
  assume "p \<in> apfst (perm_tuple (fv_tra \<beta>) (fv_tra (NegSince (Pred r ts) I \<beta>))) `
       nssn (perm_tuple (fv_tra \<beta>) (fv_tra (Pred r ts))) I (r\<tau> \<pi>) (card (FV_tra \<beta>))
         (rsettled_tuples (RSS \<pi>) (Pred r ts)) (rsettled_tuples (RSS \<pi>) \<beta>)
         (pred_verdicts r ts \<pi>)"
  then obtain w i where p: "p = (perm_tuple (fv_tra \<beta>) (fv_tra (NegSince (Pred r ts) I \<beta>)) w, i)"
    and mem: "(w, i) \<in> nssn (perm_tuple (fv_tra \<beta>) (fv_tra (Pred r ts))) I (r\<tau> \<pi>) (card (FV_tra \<beta>))
        (rsettled_tuples (RSS \<pi>) (Pred r ts)) (rsettled_tuples (RSS \<pi>) \<beta>)
        (pred_verdicts r ts \<pi>)" by auto
  have lw: "length w = card (FV_tra \<beta>)" using mem by (rule nssn_arity)
  have lwl: "length w = length (fv_tra \<beta>)"
    using lw by (metis distinct_card distinct_fv_tra)
  obtain v where w: "map ((!) v) (fv_tra \<beta>) = w"
    using realize_tuple[OF lwl] by blast
  have p\<beta>: "perm_tuple (fv_tra \<beta>) (fv_tra (Pred r ts)) w = map ((!) v) (fv_tra (Pred r ts))"
    unfolding w[symmetric] by (rule perm_tuple_restrict) (use fvs in simp)
  from mem consider
    (win) "(w, i) \<in> since_settled (perm_tuple (fv_tra \<beta>) (fv_tra (Pred r ts))) I (r\<tau> \<pi>)
             (card (FV_tra \<beta>)) (rsettled_tuples (RSS \<pi>) (Pred r ts)) (rsettled_tuples (RSS \<pi>) \<beta>)"
    | (kill) "(w, i) \<in> nkill_past (perm_tuple (fv_tra \<beta>) (fv_tra (Pred r ts))) I (r\<tau> \<pi>)
             (card (FV_tra \<beta>)) (pred_verdicts r ts \<pi>)"
    unfolding nssn_def by blast
  then have memS: "(v, i) \<in> RSS \<pi> (NegSince (Pred r ts) I \<beta>)"
  proof cases
    case win
    have ti: "r\<tau> \<pi> i \<noteq> None"
      and W: "\<And>j. j \<le> i \<Longrightarrow> \<not> tfail I (r\<tau> \<pi>) i j \<Longrightarrow>
          r\<tau> \<pi> j \<noteq> None \<and> (w, j) \<in> rsettled_tuples (RSS \<pi>) \<beta> \<and>
          (\<forall>k \<in> {j<..i}. (perm_tuple (fv_tra \<beta>) (fv_tra (Pred r ts)) w, k)
             \<in> rsettled_tuples (RSS \<pi>) (Pred r ts))"
      using win unfolding since_settled_def by auto
    have ch\<beta>: "(v, j) \<in> RSS \<pi> \<beta>" if jc: "j \<in> nreach_past \<pi> I i" for j
    proof -
      have jle: "j \<le> i" and nf: "\<not> tfail I (r\<tau> \<pi>) i j"
        using jc by (auto simp: nreach_past_tfail)
      from W[OF jle nf] have "(w, j) \<in> rsettled_tuples (RSS \<pi>) \<beta>" by blast
      then have "(map ((!) v) (fv_tra \<beta>), j) \<in> rsettled_tuples (RSS \<pi>) \<beta>" using w by simp
      then show ?thesis by (simp add: rsettled_tuples_RSS_iff)
    qed
    have ch\<alpha>: "(v, k) \<in> RSS \<pi> (Pred r ts)" if jc: "j \<in> nreach_past \<pi> I i" and kk: "k \<in> {j<..i}" for j k
    proof -
      have jle: "j \<le> i" and nf: "\<not> tfail I (r\<tau> \<pi>) i j"
        using jc by (auto simp: nreach_past_tfail)
      from W[OF jle nf] have "(perm_tuple (fv_tra \<beta>) (fv_tra (Pred r ts)) w, k)
          \<in> rsettled_tuples (RSS \<pi>) (Pred r ts)"
        using kk by blast
      then have "(map ((!) v) (fv_tra (Pred r ts)), k) \<in> rsettled_tuples (RSS \<pi>) (Pred r ts)"
        using p\<beta> by simp
      then show ?thesis by (simp only: rsettled_tuples_RSS_iff)
    qed
    have tj: "r\<tau> \<pi> j \<noteq> None" if jc: "j \<in> nreach_past \<pi> I i" for j
      using W jc by (auto simp: nreach_past_tfail)
    show ?thesis using ti tj ch\<beta> ch\<alpha> by auto
  next
    case kill
    have ti: "r\<tau> \<pi> i \<noteq> None"
      and K: "\<And>j. j \<le> i \<Longrightarrow> \<not> tfail I (r\<tau> \<pi>) i j \<Longrightarrow>
        \<exists>k \<in> {j<..i}. (perm_tuple (fv_tra \<beta>) (fv_tra (Pred r ts)) w, k) \<in> pred_verdicts r ts \<pi>"
      using kill unfolding nkill_past_def by auto
    have KP: "\<exists>k \<in> {j<..i}. (r, map (Formula.eval_trm v) ts) \<in> r\<Gamma> \<pi> k"
      if jc: "j \<in> nreach_past \<pi> I i" for j
    proof -
      have jle: "j \<le> i" and nf: "\<not> tfail I (r\<tau> \<pi>) i j"
        using jc by (auto simp: nreach_past_tfail)
      from K[OF jle nf] obtain k where k: "k \<in> {j<..i}"
        and pv: "(perm_tuple (fv_tra \<beta>) (fv_tra (Pred r ts)) w, k) \<in> pred_verdicts r ts \<pi>" by blast
      from pv obtain u where ueq: "perm_tuple (fv_tra \<beta>) (fv_tra (Pred r ts)) w
            = map ((!) u) (fv_tra (Pred r ts))"
        and pres: "(r, map (Formula.eval_trm u) ts) \<in> r\<Gamma> \<pi> k"
        unfolding pred_verdicts_ooomon_rt[where S = "RSS \<pi>"] by auto
      have ueq': "map ((!) u) (fv_tra (Pred r ts)) = map ((!) v) (fv_tra (Pred r ts))"
        using ueq p\<beta> by simp
      have ag: "\<forall>x \<in> FV_tra (Pred r ts). u ! x = v ! x"
        using agree_of_map_nth[OF ueq'] by blast
      have ev: "map (Formula.eval_trm v) ts = map (Formula.eval_trm u) ts"
      proof (intro map_cong refl)
        fix t' assume t': "t' \<in> set ts"
        have "\<forall>x \<in> fv_trm t'. v ! x = u ! x" using ag t' by fastforce
        then show "Formula.eval_trm v t' = Formula.eval_trm u t'" by (rule Formula.eval_trm_fv_cong)
      qed
      show ?thesis using pres k unfolding ev by blast
    qed
    show ?thesis using ti KP by auto
  qed
  have pS: "perm_tuple (fv_tra \<beta>) (fv_tra (NegSince (Pred r ts) I \<beta>)) w
          = map ((!) v) (fv_tra (NegSince (Pred r ts) I \<beta>))"
    unfolding w[symmetric] by (rule perm_tuple_restrict) (use fvs in auto)
  show "p \<in> rsettled_tuples (RSS \<pi>) (NegSince (Pred r ts) I \<beta>)"
    unfolding rsettled_tuples_def p pS using memS by blast
qed

lemma rsettled_tuples_NegUntilAtom:
  assumes fvs: "FV_tra (Pred r ts) \<subseteq> FV_tra \<beta>"
  shows "rsettled_tuples (RSS \<pi>) (NegUntil (Pred r ts) I \<beta>)
   = apfst (perm_tuple (fv_tra \<beta>) (fv_tra (NegUntil (Pred r ts) I \<beta>))) `
       nusn (perm_tuple (fv_tra \<beta>) (fv_tra (Pred r ts))) I (r\<tau> \<pi>) (card (FV_tra \<beta>))
         (rsettled_tuples (RSS \<pi>) (Pred r ts)) (rsettled_tuples (RSS \<pi>) \<beta>)
         (pred_verdicts r ts \<pi>)"
proof (intro set_eqI iffI)
  fix p :: "event_data list \<times> nat"
  assume "p \<in> rsettled_tuples (RSS \<pi>) (NegUntil (Pred r ts) I \<beta>)"
  then obtain v i where p: "p = (map ((!) v) (fv_tra (NegUntil (Pred r ts) I \<beta>)), i)"
    and mem: "(v, i) \<in> RSS \<pi> (NegUntil (Pred r ts) I \<beta>)"
    unfolding rsettled_tuples_def by blast
  have p\<beta>: "perm_tuple (fv_tra \<beta>) (fv_tra (Pred r ts)) (map ((!) v) (fv_tra \<beta>))
          = map ((!) v) (fv_tra (Pred r ts))"
    by (rule perm_tuple_restrict) (use fvs in simp)
  have pS: "perm_tuple (fv_tra \<beta>) (fv_tra (NegUntil (Pred r ts) I \<beta>)) (map ((!) v) (fv_tra \<beta>))
          = map ((!) v) (fv_tra (NegUntil (Pred r ts) I \<beta>))"
    by (rule perm_tuple_restrict) (use fvs in auto)
  have lw: "length (map ((!) v) (fv_tra \<beta>)) = card (FV_tra \<beta>)"
    by (metis distinct_card distinct_fv_tra length_map)
  from mem consider
    (win) "r\<tau> \<pi> i \<noteq> None"
      "\<And>j. j \<in> nreach \<pi> I i \<Longrightarrow>
          r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> RSS \<pi> \<beta> \<and> (\<forall>k \<in> {i..<j}. (v, k) \<in> RSS \<pi> (Pred r ts))"
    | (kill) "r\<tau> \<pi> i \<noteq> None"
        "\<forall>j \<in> nreach \<pi> I i. \<exists>k \<in> {i..<j}. (r, map (Formula.eval_trm v) ts) \<in> r\<Gamma> \<pi> k"
    by auto
  then have mem': "(map ((!) v) (fv_tra \<beta>), i)
      \<in> nusn (perm_tuple (fv_tra \<beta>) (fv_tra (Pred r ts))) I (r\<tau> \<pi>) (card (FV_tra \<beta>))
          (rsettled_tuples (RSS \<pi>) (Pred r ts)) (rsettled_tuples (RSS \<pi>) \<beta>)
          (pred_verdicts r ts \<pi>)"
  proof cases
    case win
    have Wcand: "r\<tau> \<pi> j \<noteq> None \<and> (map ((!) v) (fv_tra \<beta>), j) \<in> rsettled_tuples (RSS \<pi>) \<beta> \<and>
          (\<forall>k \<in> {i..<j}. (perm_tuple (fv_tra \<beta>) (fv_tra (Pred r ts)) (map ((!) v) (fv_tra \<beta>)), k)
             \<in> rsettled_tuples (RSS \<pi>) (Pred r ts))"
      if jle: "i \<le> j" and nf: "\<not> tfail I (r\<tau> \<pi>) j i" for j
    proof -
      have jc: "j \<in> nreach \<pi> I i" using jle nf by (simp add: nreach_tfail)
      from win(2)[OF jc] have tj: "r\<tau> \<pi> j \<noteq> None" and mb: "(v, j) \<in> RSS \<pi> \<beta>"
        and ma: "\<And>k. k \<in> {i..<j} \<Longrightarrow> (v, k) \<in> RSS \<pi> (Pred r ts)" by auto
      have b: "(map ((!) v) (fv_tra \<beta>), j) \<in> rsettled_tuples (RSS \<pi>) \<beta>"
        unfolding rsettled_tuples_def using mb by blast
      have a: "(perm_tuple (fv_tra \<beta>) (fv_tra (Pred r ts)) (map ((!) v) (fv_tra \<beta>)), k)
             \<in> rsettled_tuples (RSS \<pi>) (Pred r ts)" if "k \<in> {i..<j}" for k
        unfolding p\<beta> rsettled_tuples_def using ma[OF that] by blast
      show ?thesis using tj b a by blast
    qed
    have "(map ((!) v) (fv_tra \<beta>), i)
        \<in> until_settled (perm_tuple (fv_tra \<beta>) (fv_tra (Pred r ts))) I (r\<tau> \<pi>) (card (FV_tra \<beta>))
            (rsettled_tuples (RSS \<pi>) (Pred r ts)) (rsettled_tuples (RSS \<pi>) \<beta>)"
      unfolding until_settled_def using lw win(1) Wcand by auto
    then show ?thesis unfolding nusn_def by blast
  next
    case kill
    have K: "\<exists>k \<in> {i..<j}.
        (perm_tuple (fv_tra \<beta>) (fv_tra (Pred r ts)) (map ((!) v) (fv_tra \<beta>)), k)
          \<in> pred_verdicts r ts \<pi>"
      if jle: "i \<le> j" and nf: "\<not> tfail I (r\<tau> \<pi>) j i" for j
    proof -
      have jc: "j \<in> nreach \<pi> I i" using jle nf by (simp add: nreach_tfail)
      from kill jc obtain k where k: "k \<in> {i..<j}"
        and pres: "(r, map (Formula.eval_trm v) ts) \<in> r\<Gamma> \<pi> k"
        by blast
      have "(map ((!) v) (fv_tra (Pred r ts)), k) \<in> pred_verdicts r ts \<pi>"
        unfolding pred_verdicts_ooomon_rt[where S = "RSS \<pi>"] using pres by auto
      then show ?thesis unfolding p\<beta> using k by blast
    qed
    have "(map ((!) v) (fv_tra \<beta>), i)
        \<in> nkill_fut (perm_tuple (fv_tra \<beta>) (fv_tra (Pred r ts))) I (r\<tau> \<pi>) (card (FV_tra \<beta>))
            (pred_verdicts r ts \<pi>)"
      unfolding nkill_fut_def using lw kill(1) K by auto
    then show ?thesis unfolding nusn_def by blast
  qed
  show "p \<in> apfst (perm_tuple (fv_tra \<beta>) (fv_tra (NegUntil (Pred r ts) I \<beta>))) `
       nusn (perm_tuple (fv_tra \<beta>) (fv_tra (Pred r ts))) I (r\<tau> \<pi>) (card (FV_tra \<beta>))
         (rsettled_tuples (RSS \<pi>) (Pred r ts)) (rsettled_tuples (RSS \<pi>) \<beta>)
         (pred_verdicts r ts \<pi>)"
    using mem' unfolding p pS[symmetric] by force
next
  fix p :: "event_data list \<times> nat"
  assume "p \<in> apfst (perm_tuple (fv_tra \<beta>) (fv_tra (NegUntil (Pred r ts) I \<beta>))) `
       nusn (perm_tuple (fv_tra \<beta>) (fv_tra (Pred r ts))) I (r\<tau> \<pi>) (card (FV_tra \<beta>))
         (rsettled_tuples (RSS \<pi>) (Pred r ts)) (rsettled_tuples (RSS \<pi>) \<beta>)
         (pred_verdicts r ts \<pi>)"
  then obtain w i where p: "p = (perm_tuple (fv_tra \<beta>) (fv_tra (NegUntil (Pred r ts) I \<beta>)) w, i)"
    and mem: "(w, i) \<in> nusn (perm_tuple (fv_tra \<beta>) (fv_tra (Pred r ts))) I (r\<tau> \<pi>) (card (FV_tra \<beta>))
        (rsettled_tuples (RSS \<pi>) (Pred r ts)) (rsettled_tuples (RSS \<pi>) \<beta>)
        (pred_verdicts r ts \<pi>)" by auto
  have lw: "length w = card (FV_tra \<beta>)" using mem by (rule nusn_arity)
  have lwl: "length w = length (fv_tra \<beta>)"
    using lw by (metis distinct_card distinct_fv_tra)
  obtain v where w: "map ((!) v) (fv_tra \<beta>) = w"
    using realize_tuple[OF lwl] by blast
  have p\<beta>: "perm_tuple (fv_tra \<beta>) (fv_tra (Pred r ts)) w = map ((!) v) (fv_tra (Pred r ts))"
    unfolding w[symmetric] by (rule perm_tuple_restrict) (use fvs in simp)
  from mem consider
    (win) "(w, i) \<in> until_settled (perm_tuple (fv_tra \<beta>) (fv_tra (Pred r ts))) I (r\<tau> \<pi>)
             (card (FV_tra \<beta>)) (rsettled_tuples (RSS \<pi>) (Pred r ts)) (rsettled_tuples (RSS \<pi>) \<beta>)"
    | (kill) "(w, i) \<in> nkill_fut (perm_tuple (fv_tra \<beta>) (fv_tra (Pred r ts))) I (r\<tau> \<pi>)
             (card (FV_tra \<beta>)) (pred_verdicts r ts \<pi>)"
    unfolding nusn_def by blast
  then have memS: "(v, i) \<in> RSS \<pi> (NegUntil (Pred r ts) I \<beta>)"
  proof cases
    case win
    have ti: "r\<tau> \<pi> i \<noteq> None"
      and W: "\<And>j. i \<le> j \<Longrightarrow> \<not> tfail I (r\<tau> \<pi>) j i \<Longrightarrow>
          r\<tau> \<pi> j \<noteq> None \<and> (w, j) \<in> rsettled_tuples (RSS \<pi>) \<beta> \<and>
          (\<forall>k \<in> {i..<j}. (perm_tuple (fv_tra \<beta>) (fv_tra (Pred r ts)) w, k)
             \<in> rsettled_tuples (RSS \<pi>) (Pred r ts))"
      using win unfolding until_settled_def by auto
    have ch\<beta>: "(v, j) \<in> RSS \<pi> \<beta>" if jc: "j \<in> nreach \<pi> I i" for j
    proof -
      have jle: "i \<le> j" and nf: "\<not> tfail I (r\<tau> \<pi>) j i"
        using jc by (auto simp: nreach_tfail)
      from W[OF jle nf] have "(w, j) \<in> rsettled_tuples (RSS \<pi>) \<beta>" by blast
      then have "(map ((!) v) (fv_tra \<beta>), j) \<in> rsettled_tuples (RSS \<pi>) \<beta>" using w by simp
      then show ?thesis by (simp add: rsettled_tuples_RSS_iff)
    qed
    have ch\<alpha>: "(v, k) \<in> RSS \<pi> (Pred r ts)" if jc: "j \<in> nreach \<pi> I i" and kk: "k \<in> {i..<j}" for j k
    proof -
      have jle: "i \<le> j" and nf: "\<not> tfail I (r\<tau> \<pi>) j i"
        using jc by (auto simp: nreach_tfail)
      from W[OF jle nf] have "(perm_tuple (fv_tra \<beta>) (fv_tra (Pred r ts)) w, k)
          \<in> rsettled_tuples (RSS \<pi>) (Pred r ts)"
        using kk by blast
      then have "(map ((!) v) (fv_tra (Pred r ts)), k) \<in> rsettled_tuples (RSS \<pi>) (Pred r ts)"
        using p\<beta> by simp
      then show ?thesis by (simp only: rsettled_tuples_RSS_iff)
    qed
    have tj: "r\<tau> \<pi> j \<noteq> None" if jc: "j \<in> nreach \<pi> I i" for j
      using W jc by (auto simp: nreach_tfail)
    show ?thesis using ti tj ch\<beta> ch\<alpha> by auto
  next
    case kill
    have ti: "r\<tau> \<pi> i \<noteq> None"
      and K: "\<And>j. i \<le> j \<Longrightarrow> \<not> tfail I (r\<tau> \<pi>) j i \<Longrightarrow>
        \<exists>k \<in> {i..<j}. (perm_tuple (fv_tra \<beta>) (fv_tra (Pred r ts)) w, k) \<in> pred_verdicts r ts \<pi>"
      using kill unfolding nkill_fut_def by auto
    have KP: "\<exists>k \<in> {i..<j}. (r, map (Formula.eval_trm v) ts) \<in> r\<Gamma> \<pi> k"
      if jc: "j \<in> nreach \<pi> I i" for j
    proof -
      have jle: "i \<le> j" and nf: "\<not> tfail I (r\<tau> \<pi>) j i"
        using jc by (auto simp: nreach_tfail)
      from K[OF jle nf] obtain k where k: "k \<in> {i..<j}"
        and pv: "(perm_tuple (fv_tra \<beta>) (fv_tra (Pred r ts)) w, k) \<in> pred_verdicts r ts \<pi>" by blast
      from pv obtain u where ueq: "perm_tuple (fv_tra \<beta>) (fv_tra (Pred r ts)) w
            = map ((!) u) (fv_tra (Pred r ts))"
        and pres: "(r, map (Formula.eval_trm u) ts) \<in> r\<Gamma> \<pi> k"
        unfolding pred_verdicts_ooomon_rt[where S = "RSS \<pi>"] by auto
      have ueq': "map ((!) u) (fv_tra (Pred r ts)) = map ((!) v) (fv_tra (Pred r ts))"
        using ueq p\<beta> by simp
      have ag: "\<forall>x \<in> FV_tra (Pred r ts). u ! x = v ! x"
        using agree_of_map_nth[OF ueq'] by blast
      have ev: "map (Formula.eval_trm v) ts = map (Formula.eval_trm u) ts"
      proof (intro map_cong refl)
        fix t' assume t': "t' \<in> set ts"
        have "\<forall>x \<in> fv_trm t'. v ! x = u ! x" using ag t' by fastforce
        then show "Formula.eval_trm v t' = Formula.eval_trm u t'" by (rule Formula.eval_trm_fv_cong)
      qed
      show ?thesis using pres k unfolding ev by blast
    qed
    show ?thesis using ti KP by auto
  qed
  have pS: "perm_tuple (fv_tra \<beta>) (fv_tra (NegUntil (Pred r ts) I \<beta>)) w
          = map ((!) v) (fv_tra (NegUntil (Pred r ts) I \<beta>))"
    unfolding w[symmetric] by (rule perm_tuple_restrict) (use fvs in auto)
  show "p \<in> rsettled_tuples (RSS \<pi>) (NegUntil (Pred r ts) I \<beta>)"
    unfolding rsettled_tuples_def p pS using memS by blast
qed

theorem rstate_adequate:
  "wf_rstate \<pi> M \<phi> SS VV \<Longrightarrow> VV = rverdicts (RSS \<pi>) \<pi> \<phi> \<and> SS = rsettled_tuples (RSS \<pi>) \<phi>"
proof (induct rule: wf_rstate.induct)
  case wf_Pred
  then show ?case using rverdicts_Pred rsettled_tuples_Pred by simp
next
  case wf_AntiJoin
  then show ?case
    using rverdicts_AntiJoin rsettled_tuples_AntiJoin by (auto simp: wf_antijoini_r_def)
next
  case (wf_AntiJoinAtom M M_\<alpha> M_\<beta> n dn proj v\<beta>s bufs \<pi> \<alpha> dn\<alpha> ooov\<alpha> r ts dn\<beta> ooov\<beta> attrs)
  have fv: "FV_tra (Pred r ts) \<subseteq> FV_tra \<alpha>"
    and proj: "proj = perm_tuple (fv_tra \<alpha>) (fv_tra (Pred r ts))"
    and neq: "n = length (attrs (1::2))" and at1: "attrs (1::2) = fv_tra \<alpha>"
    using wf_AntiJoinAtom.hyps(6) unfolding wf_antijoin_atomi_r_def by simp_all
  have n': "n = length (fv_tra \<alpha>)" using neq at1 by simp
  have dnaeq: "dn\<alpha> = rsettled_tuples (RSS \<pi>) \<alpha>" and ooaeq: "ooov\<alpha> = rverdicts (RSS \<pi>) \<pi> \<alpha>"
    using wf_AntiJoinAtom.hyps(3) by auto
  have dnbeq: "dn\<beta> = rsettled_tuples (RSS \<pi>) (Pred r ts)"
    and oobeq: "ooov\<beta> = rverdicts (RSS \<pi>) \<pi> (Pred r ts)"
    using wf_AntiJoinAtom.hyps(5) by auto
  have oobeq': "ooov\<beta> = pred_verdicts r ts \<pi>" unfolding oobeq by (rule rverdicts_Pred)
  show ?case
  proof (intro conjI)
    show "VVA ooov\<alpha> ooov\<beta> dn\<beta> proj = rverdicts (RSS \<pi>) \<pi> (AntiJoin \<alpha> (Pred r ts))"
      unfolding dnaeq ooaeq dnbeq oobeq rverdicts_AntiJoin[OF fv proj] ..
    show "SSAE dn\<alpha> dn\<beta> ooov\<beta> proj n = rsettled_tuples (RSS \<pi>) (AntiJoin \<alpha> (Pred r ts))"
      unfolding dnaeq dnbeq oobeq' rsettled_tuples_AntiJoinAtom[OF fv proj n'] ..
  qed
next
  case wf_Union
  then show ?case
    using rverdicts_Union rsettled_tuples_Union by (auto simp: wf_unioni_r_def)
next
  case wf_Join
  then show ?case
    using rverdicts_Join rsettled_tuples_Join by (auto simp: wf_joini_r_def SSJ_def)
next
  case wf_FilterEq
  then show ?case using rverdicts_FilterEq rsettled_tuples_FilterEq by auto
next
  case wf_ExtendEq
  then show ?case using rverdicts_ExtendEq rsettled_tuples_ExtendEq by auto
next
  case wf_Equality
  then show ?case using rverdicts_Equality rsettled_tuples_Equality by simp
next
  case wf_Exists
  then show ?case using rverdicts_Exists rsettled_tuples_Exists by (auto simp: wf_existsi_r_def)
next
  case wf_Prev
  then show ?case using rverdicts_Prev rsettled_tuples_Prev by simp
next
  case wf_Next
  then show ?case using rverdicts_Next rsettled_tuples_Next by simp
next
  case (wf_Since M M_\<alpha> M_\<beta> outp proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta> \<pi> \<alpha> ooov\<alpha> \<beta> ooov\<beta>)
  then show ?case
    using rverdicts_Since[OF wf_Since.hyps(11) RSS_fv_settled]
      rsettled_tuples_Since[OF wf_Since.hyps(11)]
    by simp
next
  case (wf_Until M M_\<alpha> M_\<beta> outp proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta> \<pi> \<alpha> ooov\<alpha> \<beta> ooov\<beta>)
  then show ?case
    using rverdicts_Until[OF wf_Until.hyps(11) RSS_fv_settled]
      rsettled_tuples_Until[OF wf_Until.hyps(11)]
    by simp
next
  case (wf_NegSince M M_\<alpha> M_\<beta> outp proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta> \<pi> \<alpha> ooov\<alpha> \<beta> ooov\<beta>)
  then show ?case
    using rverdicts_NegSince[OF wf_NegSince.hyps(11)]
      rsettled_tuples_NegSince[OF wf_NegSince.hyps(11) wf_NegSince.hyps(12)]
    by simp
next
  case (wf_NegSinceAtom M M_\<alpha> M_\<beta> outp proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta> \<pi> r ts ooov\<alpha> \<beta> ooov\<beta>)
  have ooaeq: "ooov\<alpha> = pred_verdicts r ts \<pi>"
    using wf_NegSinceAtom.hyps(3) rverdicts_Pred by auto
  show ?case
    using wf_NegSinceAtom.hyps(3,5,8,9,10) ooaeq
      rverdicts_NegSince[OF wf_NegSinceAtom.hyps(11)]
      rsettled_tuples_NegSinceAtom[OF wf_NegSinceAtom.hyps(11)]
    by simp
next
  case (wf_NegUntil M M_\<alpha> M_\<beta> outp proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta> \<pi> \<alpha> ooov\<alpha> \<beta> ooov\<beta>)
  then show ?case
    using rverdicts_NegUntil[OF wf_NegUntil.hyps(11)]
      rsettled_tuples_NegUntil[OF wf_NegUntil.hyps(11) wf_NegUntil.hyps(12)]
    by simp
next
  case (wf_NegUntilAtom M M_\<alpha> M_\<beta> outp proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta> \<pi> r ts ooov\<alpha> \<beta> ooov\<beta>)
  have ooaeq: "ooov\<alpha> = pred_verdicts r ts \<pi>"
    using wf_NegUntilAtom.hyps(3) rverdicts_Pred by auto
  show ?case
    using wf_NegUntilAtom.hyps(3,5,8,9,10) ooaeq
      rverdicts_NegUntil[OF wf_NegUntilAtom.hyps(11)]
      rsettled_tuples_NegUntilAtom[OF wf_NegUntilAtom.hyps(11)]
    by simp
qed

end
