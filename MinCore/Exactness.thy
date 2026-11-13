theory Exactness
  imports Evaluator
begin

text \<open>Where no case split is needed, the evaluator decides exactly the pairs on which all
  completions agree.  A case split is needed where a predicate occurs both positively and
  negatively, where a window falls both ways, and where an equality is read at a time-point that
  is not heard of.\<close>

section \<open>The reference semantics, operator by operator\<close>

lemma ooosat_simps:
  "ooosat \<sigma> v i (Pred r ts) \<longleftrightarrow> (r, map (Formula.eval_trm v) ts) \<in> \<Gamma> \<sigma> i"
  "ooosat \<sigma> v i (ExtendEq \<alpha> x t) \<longleftrightarrow> ooosat \<sigma> v i \<alpha> \<and> v ! x = Formula.eval_trm v t"
  "ooosat \<sigma> v i (FilterEq \<alpha> n t1 t2) \<longleftrightarrow>
     ooosat \<sigma> v i \<alpha> \<and> (if n then Not else id) (Formula.eval_trm v t1 = Formula.eval_trm v t2)"
  "ooosat \<sigma> v i (Equality t1 t2) \<longleftrightarrow> Formula.eval_trm v t1 = Formula.eval_trm v t2"
  "ooosat \<sigma> v i (tra.Union \<alpha> \<beta>) \<longleftrightarrow> ooosat \<sigma> v i \<alpha> \<or> ooosat \<sigma> v i \<beta>"
  "ooosat \<sigma> v i (Join \<alpha> \<beta>) \<longleftrightarrow> ooosat \<sigma> v i \<alpha> \<and> ooosat \<sigma> v i \<beta>"
  "ooosat \<sigma> v i (AntiJoin \<alpha> \<beta>) \<longleftrightarrow> ooosat \<sigma> v i \<alpha> \<and> \<not> ooosat \<sigma> v i \<beta>"
  "ooosat \<sigma> v i (Exists \<alpha>) \<longleftrightarrow> (\<exists>z. ooosat \<sigma> (z # v) i \<alpha>)"
  "ooosat \<sigma> v i (Next I \<beta>) \<longleftrightarrow> mem (\<tau> \<sigma> (Suc i) - \<tau> \<sigma> i) I \<and> ooosat \<sigma> v (Suc i) \<beta>"
  "ooosat \<sigma> v (Suc j) (Prev I \<beta>) \<longleftrightarrow> mem (\<tau> \<sigma> (Suc j) - \<tau> \<sigma> j) I \<and> ooosat \<sigma> v j \<beta>"
  "\<not> ooosat \<sigma> v 0 (Prev I \<beta>)"
  "ooosat \<sigma> v i (Since \<alpha> I \<beta>) \<longleftrightarrow>
     (\<exists>j\<le>i. mem (\<tau> \<sigma> i - \<tau> \<sigma> j) I \<and> ooosat \<sigma> v j \<beta> \<and> (\<forall>k \<in> {j<..i}. ooosat \<sigma> v k \<alpha>))"
  "ooosat \<sigma> v i (Until \<alpha> I \<beta>) \<longleftrightarrow>
     (\<exists>j\<ge>i. mem (\<tau> \<sigma> j - \<tau> \<sigma> i) I \<and> ooosat \<sigma> v j \<beta> \<and> (\<forall>k \<in> {i..<j}. ooosat \<sigma> v k \<alpha>))"
  "ooosat \<sigma> v i (NegSince \<alpha> I \<beta>) \<longleftrightarrow>
     (\<exists>j\<le>i. mem (\<tau> \<sigma> i - \<tau> \<sigma> j) I \<and> ooosat \<sigma> v j \<beta> \<and> (\<forall>k \<in> {j<..i}. \<not> ooosat \<sigma> v k \<alpha>))"
  "ooosat \<sigma> v i (NegUntil \<alpha> I \<beta>) \<longleftrightarrow>
     (\<exists>j\<ge>i. mem (\<tau> \<sigma> j - \<tau> \<sigma> i) I \<and> ooosat \<sigma> v j \<beta> \<and> (\<forall>k \<in> {i..<j}. \<not> ooosat \<sigma> v k \<alpha>))"
  by (simp_all add: ooosat_def)

section \<open>Polarity\<close>

text \<open>The function @{term occ} collects the predicates of a formula with the polarity of each
  occurrence.  The negated argument of an anti-join and of a negated window flips the
  polarity.\<close>

definition flip :: "(Formula.name \<times> bool) set \<Rightarrow> (Formula.name \<times> bool) set" where
  "flip X = {(r, \<not> p) | r p. (r, p) \<in> X}"

lemma flip_iff [simp]: "(r, p) \<in> flip X \<longleftrightarrow> (r, \<not> p) \<in> X"
proof
  assume "(r, p) \<in> flip X"
  then obtain r' p' where e: "(r, p) = (r', \<not> p')" and x: "(r', p') \<in> X"
    unfolding flip_def by blast
  have "r' = r" and "p' = (\<not> p)" using e by auto
  thus "(r, \<not> p) \<in> X" using x by simp
next
  assume "(r, \<not> p) \<in> X"
  hence "(r, \<not> \<not> p) \<in> flip X" unfolding flip_def by blast
  thus "(r, p) \<in> flip X" by simp
qed

primrec occ :: "tra \<Rightarrow> (Formula.name \<times> bool) set" where
  "occ (Pred r ts) = {(r, True)}"
| "occ (ExtendEq \<alpha> x t) = occ \<alpha>"
| "occ (FilterEq \<alpha> n t1 t2) = occ \<alpha>"
| "occ (Equality t1 t2) = {}"
| "occ (tra.Union \<alpha> \<beta>) = occ \<alpha> \<union> occ \<beta>"
| "occ (Join \<alpha> \<beta>) = occ \<alpha> \<union> occ \<beta>"
| "occ (AntiJoin \<alpha> \<beta>) = occ \<alpha> \<union> flip (occ \<beta>)"
| "occ (Exists \<alpha>) = occ \<alpha>"
| "occ (Next I \<beta>) = occ \<beta>"
| "occ (Prev I \<beta>) = occ \<beta>"
| "occ (Since \<alpha> I \<beta>) = occ \<alpha> \<union> occ \<beta>"
| "occ (Until \<alpha> I \<beta>) = occ \<alpha> \<union> occ \<beta>"
| "occ (NegSince \<alpha> I \<beta>) = flip (occ \<alpha>) \<union> occ \<beta>"
| "occ (NegUntil \<alpha> I \<beta>) = flip (occ \<alpha>) \<union> occ \<beta>"

text \<open>A formula is unate when no predicate occurs with both polarities.\<close>

definition unate :: "tra \<Rightarrow> bool" where
  "unate \<alpha> \<longleftrightarrow> (\<forall>r. \<not> ((r, True) \<in> occ \<alpha> \<and> (r, False) \<in> occ \<alpha>))"

text \<open>The condition @{term "pol P N s \<alpha>"} says that the predicates occurring in @{term \<alpha>} with
  polarity @{term s} lie in @{term P} and those occurring with the opposite polarity lie in
  @{term N}.\<close>

definition pol :: "Formula.name set \<Rightarrow> Formula.name set \<Rightarrow> bool \<Rightarrow> tra \<Rightarrow> bool" where
  "pol P N s \<alpha> \<longleftrightarrow> (\<forall>r. ((r, s) \<in> occ \<alpha> \<longrightarrow> r \<in> P) \<and> ((r, \<not> s) \<in> occ \<alpha> \<longrightarrow> r \<in> N))"

lemma pol_simps:
  "pol P N s (Pred r ts) \<longleftrightarrow> (if s then r \<in> P else r \<in> N)"
  "pol P N s (ExtendEq \<alpha> x t) \<longleftrightarrow> pol P N s \<alpha>"
  "pol P N s (FilterEq \<alpha> n t1 t2) \<longleftrightarrow> pol P N s \<alpha>"
  "pol P N s (tra.Union \<alpha> \<beta>) \<longleftrightarrow> pol P N s \<alpha> \<and> pol P N s \<beta>"
  "pol P N s (Join \<alpha> \<beta>) \<longleftrightarrow> pol P N s \<alpha> \<and> pol P N s \<beta>"
  "pol P N s (AntiJoin \<alpha> \<beta>) \<longleftrightarrow> pol P N s \<alpha> \<and> pol P N (\<not> s) \<beta>"
  "pol P N s (Exists \<alpha>) \<longleftrightarrow> pol P N s \<alpha>"
  "pol P N s (Next I \<beta>) \<longleftrightarrow> pol P N s \<beta>"
  "pol P N s (Prev I \<beta>) \<longleftrightarrow> pol P N s \<beta>"
  "pol P N s (Since \<alpha> I \<beta>) \<longleftrightarrow> pol P N s \<alpha> \<and> pol P N s \<beta>"
  "pol P N s (Until \<alpha> I \<beta>) \<longleftrightarrow> pol P N s \<alpha> \<and> pol P N s \<beta>"
  "pol P N s (NegSince \<alpha> I \<beta>) \<longleftrightarrow> pol P N (\<not> s) \<alpha> \<and> pol P N s \<beta>"
  "pol P N s (NegUntil \<alpha> I \<beta>) \<longleftrightarrow> pol P N (\<not> s) \<alpha> \<and> pol P N s \<beta>"
  by (auto simp: pol_def)

section \<open>Windows that fall one way\<close>

text \<open>The condition @{term "nosplit \<pi> \<alpha> i"} says that the evaluation of @{term \<alpha>} at
  @{term i} consults no window that falls both ways and no equality at a time-point that is not
  heard of.\<close>

primrec nosplit :: "(Formula.name \<times> event_data list) rtrace \<Rightarrow> tra \<Rightarrow> nat \<Rightarrow> bool" where
  "nosplit \<pi> (Pred r ts) i = True"
| "nosplit \<pi> (ExtendEq \<alpha> x t) i = nosplit \<pi> \<alpha> i"
| "nosplit \<pi> (FilterEq \<alpha> n t1 t2) i = nosplit \<pi> \<alpha> i"
| "nosplit \<pi> (Equality t1 t2) i = known \<pi> i"
| "nosplit \<pi> (tra.Union \<alpha> \<beta>) i = (nosplit \<pi> \<alpha> i \<and> nosplit \<pi> \<beta> i)"
| "nosplit \<pi> (Join \<alpha> \<beta>) i = (nosplit \<pi> \<alpha> i \<and> nosplit \<pi> \<beta> i)"
| "nosplit \<pi> (AntiJoin \<alpha> \<beta>) i = (nosplit \<pi> \<alpha> i \<and> nosplit \<pi> \<beta> i)"
| "nosplit \<pi> (Exists \<alpha>) i = nosplit \<pi> \<alpha> i"
| "nosplit \<pi> (Next I \<beta>) i =
     ((fbox \<pi> I i (Suc i) \<or> Suc i \<notin> nreach \<pi> I i) \<and> nosplit \<pi> \<beta> (Suc i))"
| "nosplit \<pi> (Prev I \<beta>) i = (case i of 0 \<Rightarrow> True | Suc j \<Rightarrow>
     (pbox \<pi> I i j \<or> j \<notin> nreach_past \<pi> I i) \<and> nosplit \<pi> \<beta> j)"
| "nosplit \<pi> (Since \<alpha> I \<beta>) i =
     (\<forall>j\<le>i. (pbox \<pi> I i j \<or> j \<notin> nreach_past \<pi> I i) \<and> nosplit \<pi> \<alpha> j \<and> nosplit \<pi> \<beta> j)"
| "nosplit \<pi> (Until \<alpha> I \<beta>) i =
     (\<forall>j\<ge>i. (fbox \<pi> I i j \<or> j \<notin> nreach \<pi> I i) \<and> nosplit \<pi> \<alpha> j \<and> nosplit \<pi> \<beta> j)"
| "nosplit \<pi> (NegSince \<alpha> I \<beta>) i =
     (\<forall>j\<le>i. (pbox \<pi> I i j \<or> j \<notin> nreach_past \<pi> I i) \<and> nosplit \<pi> \<alpha> j \<and> nosplit \<pi> \<beta> j)"
| "nosplit \<pi> (NegUntil \<alpha> I \<beta>) i =
     (\<forall>j\<ge>i. (fbox \<pi> I i j \<or> j \<notin> nreach \<pi> I i) \<and> nosplit \<pi> \<alpha> j \<and> nosplit \<pi> \<beta> j)"

section \<open>The extreme completions\<close>

text \<open>The completion @{term "fill \<pi> R"} adds every unsettled fact of the predicates in
  @{term R} and nothing else.\<close>

definition fill :: "(Formula.name \<times> event_data list) rtrace \<Rightarrow> Formula.name set \<Rightarrow>
    (Formula.name \<times> event_data list) trace" where
  "fill \<pi> R = rwit \<pi> (\<lambda>k. {x. fst x \<in> R \<and> (x, k) \<notin> rsettled \<pi>})"

lemma rembed_fill: "rembed \<pi> (fill \<pi> R)"
  unfolding fill_def by (rule rembed_rwit) simp

lemma \<Gamma>_fill: "x \<in> \<Gamma> (fill \<pi> R) k \<longleftrightarrow> x \<in> r\<Gamma> \<pi> k \<or> (fst x \<in> R \<and> (x, k) \<notin> rsettled \<pi>)"
  by (simp add: fill_def)

text \<open>Where some completion falsifies a formula, soundness rules out a confirmed value.\<close>

lemma not_confirmed:
  assumes "\<not> ooosat (fill \<pi> R) v i \<alpha>"
  shows "eval_rt \<pi> v i \<alpha> \<noteq> Confirmed"
proof
  assume "eval_rt \<pi> v i \<alpha> = Confirmed"
  hence "ooosat (fill \<pi> R) v i \<alpha>" using eval_rt_sound[OF rembed_fill] by blast
  thus False using assms by blast
qed

section \<open>Exactness\<close>

text \<open>At polarity @{term s} the completion that fills the predicates of the other polarity is the
  least favourable one and the completion that fills the predicates of polarity @{term s} is the
  most favourable one.  The evaluator confirms what holds in the least favourable completion and
  refutes what fails in the most favourable one.\<close>

lemma exact_aux:
  assumes PN: "P \<inter> N = {}"
  shows "pol P N s \<phi> \<Longrightarrow> nosplit \<pi> \<phi> i \<Longrightarrow>
    (ooosat (fill \<pi> (if s then N else P)) v i \<phi> \<longrightarrow> eval_rt \<pi> v i \<phi> = Confirmed) \<and>
    (\<not> ooosat (fill \<pi> (if s then P else N)) v i \<phi> \<longrightarrow> eval_rt \<pi> v i \<phi> = Refuted)"
proof (induction \<phi> arbitrary: v i s)
  case (Pred r ts)
  let ?x = "(r, map (Formula.eval_trm v) ts)"
  have r: "r \<in> (if s then P else N)" and nr: "r \<notin> (if s then N else P)"
    using Pred.prems(1) PN by (auto simp: pol_simps split: if_splits)
  show ?case
  proof (intro conjI impI)
    assume "ooosat (fill \<pi> (if s then N else P)) v i (Pred r ts)"
    hence "?x \<in> r\<Gamma> \<pi> i" using nr by (simp add: ooosat_simps \<Gamma>_fill)
    thus "eval_rt \<pi> v i (Pred r ts) = Confirmed" by simp
  next
    assume "\<not> ooosat (fill \<pi> (if s then P else N)) v i (Pred r ts)"
    hence "?x \<notin> r\<Gamma> \<pi> i" and "(?x, i) \<in> rsettled \<pi>" using r by (simp_all add: ooosat_simps \<Gamma>_fill)
    thus "eval_rt \<pi> v i (Pred r ts) = Refuted" by simp
  qed
next
  case (ExtendEq \<alpha> x t)
  have IH: "(ooosat (fill \<pi> (if s then N else P)) v i \<alpha> \<longrightarrow> eval_rt \<pi> v i \<alpha> = Confirmed) \<and>
            (\<not> ooosat (fill \<pi> (if s then P else N)) v i \<alpha> \<longrightarrow> eval_rt \<pi> v i \<alpha> = Refuted)"
    using ExtendEq.IH ExtendEq.prems by (simp add: pol_simps)
  show ?case using IH by (auto simp: ooosat_simps)
next
  case (FilterEq \<alpha> n t1 t2)
  have IH: "(ooosat (fill \<pi> (if s then N else P)) v i \<alpha> \<longrightarrow> eval_rt \<pi> v i \<alpha> = Confirmed) \<and>
            (\<not> ooosat (fill \<pi> (if s then P else N)) v i \<alpha> \<longrightarrow> eval_rt \<pi> v i \<alpha> = Refuted)"
    using FilterEq.IH FilterEq.prems by (simp add: pol_simps)
  show ?case using IH by (auto simp: ooosat_simps)
next
  case (Equality t1 t2)
  have "known \<pi> i" using Equality.prems(2) by simp
  thus ?case by (auto simp: ooosat_simps)
next
  case (Union \<alpha> \<beta>)
  have pa: "pol P N s \<alpha>" and pb: "pol P N s \<beta>" using Union.prems(1) by (simp_all add: pol_simps)
  have na: "nosplit \<pi> \<alpha> i" and nb: "nosplit \<pi> \<beta> i" using Union.prems(2) by simp_all
  note A = Union.IH(1)[OF pa na] and B = Union.IH(2)[OF pb nb]
  show ?case using A[of v] B[of v] by (auto simp: ooosat_simps)
next
  case (Join \<alpha> \<beta>)
  have pa: "pol P N s \<alpha>" and pb: "pol P N s \<beta>" using Join.prems(1) by (simp_all add: pol_simps)
  have na: "nosplit \<pi> \<alpha> i" and nb: "nosplit \<pi> \<beta> i" using Join.prems(2) by simp_all
  note A = Join.IH(1)[OF pa na] and B = Join.IH(2)[OF pb nb]
  show ?case using A[of v] B[of v] by (auto simp: ooosat_simps)
next
  case (AntiJoin \<alpha> \<beta>)
  have pa: "pol P N s \<alpha>" and pb: "pol P N (\<not> s) \<beta>" using AntiJoin.prems(1) by (simp_all add: pol_simps)
  have na: "nosplit \<pi> \<alpha> i" and nb: "nosplit \<pi> \<beta> i" using AntiJoin.prems(2) by simp_all
  note A = AntiJoin.IH(1)[OF pa na] and B = AntiJoin.IH(2)[OF pb nb]
  show ?case using A[of v] B[of v] by (auto simp: ooosat_simps)
next
  case (Exists \<alpha>)
  have IH: "(ooosat (fill \<pi> (if s then N else P)) (z # v) i \<alpha> \<longrightarrow> eval_rt \<pi> (z # v) i \<alpha> = Confirmed) \<and>
            (\<not> ooosat (fill \<pi> (if s then P else N)) (z # v) i \<alpha> \<longrightarrow> eval_rt \<pi> (z # v) i \<alpha> = Refuted)"
    for z
    using Exists.IH Exists.prems by (simp add: pol_simps)
  show ?case
  proof (intro conjI impI)
    assume "ooosat (fill \<pi> (if s then N else P)) v i (Exists \<alpha>)"
    then obtain z where "ooosat (fill \<pi> (if s then N else P)) (z # v) i \<alpha>" by (auto simp: ooosat_simps)
    hence "eval_rt \<pi> (z # v) i \<alpha> = Confirmed" using IH by blast
    thus "eval_rt \<pi> v i (Exists \<alpha>) = Confirmed" by auto
  next
    assume "\<not> ooosat (fill \<pi> (if s then P else N)) v i (Exists \<alpha>)"
    hence "\<forall>z. eval_rt \<pi> (z # v) i \<alpha> = Refuted" using IH by (auto simp: ooosat_simps)
    thus "eval_rt \<pi> v i (Exists \<alpha>) = Refuted" by simp
  qed
next
  case (Next I \<beta>)
  have w: "fbox \<pi> I i (Suc i) \<or> Suc i \<notin> nreach \<pi> I i" using Next.prems(2) by simp
  have IH: "(ooosat (fill \<pi> (if s then N else P)) v (Suc i) \<beta> \<longrightarrow> eval_rt \<pi> v (Suc i) \<beta> = Confirmed) \<and>
            (\<not> ooosat (fill \<pi> (if s then P else N)) v (Suc i) \<beta> \<longrightarrow> eval_rt \<pi> v (Suc i) \<beta> = Refuted)"
    using Next.IH Next.prems by (simp add: pol_simps)
  show ?case
  proof (intro conjI impI)
    assume a: "ooosat (fill \<pi> (if s then N else P)) v i (Next I \<beta>)"
    hence m: "mem (\<tau> (fill \<pi> (if s then N else P)) (Suc i) - \<tau> (fill \<pi> (if s then N else P)) i) I"
      by (simp add: ooosat_simps)
    have "Suc i \<in> nreach \<pi> I i" by (rule nreach_witness[OF rembed_fill _ m]) simp
    hence "fbox \<pi> I i (Suc i)" using w by blast
    moreover have "eval_rt \<pi> v (Suc i) \<beta> = Confirmed" using a IH by (simp add: ooosat_simps)
    ultimately show "eval_rt \<pi> v i (Next I \<beta>) = Confirmed" by simp
  next
    assume a: "\<not> ooosat (fill \<pi> (if s then P else N)) v i (Next I \<beta>)"
    have nc: "eval_rt \<pi> v i (Next I \<beta>) \<noteq> Confirmed" by (rule not_confirmed[OF a])
    have "eval_rt \<pi> v (Suc i) \<beta> = Refuted \<or> Suc i \<notin> nreach \<pi> I i"
    proof (cases "Suc i \<in> nreach \<pi> I i")
      case True
      hence "fbox \<pi> I i (Suc i)" using w by blast
      hence "mem (\<tau> (fill \<pi> (if s then P else N)) (Suc i) - \<tau> (fill \<pi> (if s then P else N)) i) I"
        by (rule fbox_rembed[OF _ rembed_fill])
      hence "\<not> ooosat (fill \<pi> (if s then P else N)) v (Suc i) \<beta>" using a by (simp add: ooosat_simps)
      thus ?thesis using IH by blast
    qed simp
    thus "eval_rt \<pi> v i (Next I \<beta>) = Refuted" using nc by (simp only: eval_rt.simps if3_simps) simp
  qed
next
  case (Prev I \<beta>)
  show ?case
  proof (cases i)
    case 0
    thus ?thesis by (simp add: ooosat_simps)
  next
    case (Suc j)
    have w: "pbox \<pi> I i j \<or> j \<notin> nreach_past \<pi> I i" using Prev.prems(2) Suc by simp
    have IH: "(ooosat (fill \<pi> (if s then N else P)) v j \<beta> \<longrightarrow> eval_rt \<pi> v j \<beta> = Confirmed) \<and>
              (\<not> ooosat (fill \<pi> (if s then P else N)) v j \<beta> \<longrightarrow> eval_rt \<pi> v j \<beta> = Refuted)"
      using Prev.IH Prev.prems Suc by (simp add: pol_simps)
    show ?thesis
    proof (intro conjI impI)
      assume a: "ooosat (fill \<pi> (if s then N else P)) v i (Prev I \<beta>)"
      hence m: "mem (\<tau> (fill \<pi> (if s then N else P)) i - \<tau> (fill \<pi> (if s then N else P)) j) I"
        using Suc by (simp add: ooosat_simps)
      have "j \<in> nreach_past \<pi> I i" by (rule nreach_past_witness[OF rembed_fill _ m]) (simp add: Suc)
      hence "pbox \<pi> I i j" using w by blast
      moreover have "eval_rt \<pi> v j \<beta> = Confirmed" using a IH Suc by (simp add: ooosat_simps)
      ultimately show "eval_rt \<pi> v i (Prev I \<beta>) = Confirmed" using Suc by simp
    next
      assume a: "\<not> ooosat (fill \<pi> (if s then P else N)) v i (Prev I \<beta>)"
      have nc: "eval_rt \<pi> v i (Prev I \<beta>) \<noteq> Confirmed" by (rule not_confirmed[OF a])
      have "eval_rt \<pi> v j \<beta> = Refuted \<or> j \<notin> nreach_past \<pi> I i"
      proof (cases "j \<in> nreach_past \<pi> I i")
        case True
        hence "pbox \<pi> I i j" using w by blast
        hence "mem (\<tau> (fill \<pi> (if s then P else N)) i - \<tau> (fill \<pi> (if s then P else N)) j) I"
          by (rule pbox_rembed[OF _ rembed_fill])
        hence "\<not> ooosat (fill \<pi> (if s then P else N)) v j \<beta>" using a Suc by (simp add: ooosat_simps)
        thus ?thesis using IH by blast
      qed simp
      thus "eval_rt \<pi> v i (Prev I \<beta>) = Refuted" using nc Suc by simp
    qed
  qed
next
  case (Since \<alpha> I \<beta>)
  have w: "\<And>j. j \<le> i \<Longrightarrow> pbox \<pi> I i j \<or> j \<notin> nreach_past \<pi> I i" using Since.prems(2) by simp
  have A: "(ooosat (fill \<pi> (if s then N else P)) v k \<alpha> \<longrightarrow> eval_rt \<pi> v k \<alpha> = Confirmed) \<and>
           (\<not> ooosat (fill \<pi> (if s then P else N)) v k \<alpha> \<longrightarrow> eval_rt \<pi> v k \<alpha> = Refuted)"
    if "k \<le> i" for k
    using Since.IH(1)[of s k v] Since.prems that by (simp add: pol_simps)
  have B: "(ooosat (fill \<pi> (if s then N else P)) v j \<beta> \<longrightarrow> eval_rt \<pi> v j \<beta> = Confirmed) \<and>
           (\<not> ooosat (fill \<pi> (if s then P else N)) v j \<beta> \<longrightarrow> eval_rt \<pi> v j \<beta> = Refuted)"
    if "j \<le> i" for j
    using Since.IH(2)[of s j v] Since.prems that by (simp add: pol_simps)
  show ?case
  proof (intro conjI impI)
    assume "ooosat (fill \<pi> (if s then N else P)) v i (Since \<alpha> I \<beta>)"
    then obtain j where ji: "j \<le> i"
      and m: "mem (\<tau> (fill \<pi> (if s then N else P)) i - \<tau> (fill \<pi> (if s then N else P)) j) I"
      and b: "ooosat (fill \<pi> (if s then N else P)) v j \<beta>"
      and a: "\<forall>k \<in> {j<..i}. ooosat (fill \<pi> (if s then N else P)) v k \<alpha>"
      by (auto simp: ooosat_simps)
    have "j \<in> nreach_past \<pi> I i" by (rule nreach_past_witness[OF rembed_fill ji m])
    hence "pbox \<pi> I i j" using w[OF ji] by blast
    moreover have "eval_rt \<pi> v j \<beta> = Confirmed" using B[OF ji] b by blast
    moreover have "\<forall>k \<in> {j<..i}. eval_rt \<pi> v k \<alpha> = Confirmed" using A a by auto
    ultimately show "eval_rt \<pi> v i (Since \<alpha> I \<beta>) = Confirmed" using ji by auto
  next
    assume a: "\<not> ooosat (fill \<pi> (if s then P else N)) v i (Since \<alpha> I \<beta>)"
    have nc: "eval_rt \<pi> v i (Since \<alpha> I \<beta>) \<noteq> Confirmed" by (rule not_confirmed[OF a])
    have r: "\<forall>j \<in> nreach_past \<pi> I i. eval_rt \<pi> v j \<beta> = Refuted \<or>
               (\<exists>k \<in> {j<..i}. eval_rt \<pi> v k \<alpha> = Refuted)"
    proof
      fix j assume j: "j \<in> nreach_past \<pi> I i"
      hence ji: "j \<le> i" by (simp add: nreach_past_def)
      hence "pbox \<pi> I i j" using w j by blast
      hence m: "mem (\<tau> (fill \<pi> (if s then P else N)) i - \<tau> (fill \<pi> (if s then P else N)) j) I"
        by (rule pbox_rembed[OF _ rembed_fill])
      have "\<not> ooosat (fill \<pi> (if s then P else N)) v j \<beta> \<or>
            (\<exists>k \<in> {j<..i}. \<not> ooosat (fill \<pi> (if s then P else N)) v k \<alpha>)"
        using a ji m by (auto simp: ooosat_simps)
      thus "eval_rt \<pi> v j \<beta> = Refuted \<or> (\<exists>k \<in> {j<..i}. eval_rt \<pi> v k \<alpha> = Refuted)"
        using A B[OF ji] by fastforce
    qed
    show "eval_rt \<pi> v i (Since \<alpha> I \<beta>) = Refuted"
      using nc r by (simp only: eval_rt.simps if3_simps) simp
  qed
next
  case (Until \<alpha> I \<beta>)
  have w: "\<And>j. i \<le> j \<Longrightarrow> fbox \<pi> I i j \<or> j \<notin> nreach \<pi> I i" using Until.prems(2) by simp
  have A: "(ooosat (fill \<pi> (if s then N else P)) v k \<alpha> \<longrightarrow> eval_rt \<pi> v k \<alpha> = Confirmed) \<and>
           (\<not> ooosat (fill \<pi> (if s then P else N)) v k \<alpha> \<longrightarrow> eval_rt \<pi> v k \<alpha> = Refuted)"
    if "i \<le> k" for k
    using Until.IH(1)[of s k v] Until.prems that by (simp add: pol_simps)
  have B: "(ooosat (fill \<pi> (if s then N else P)) v j \<beta> \<longrightarrow> eval_rt \<pi> v j \<beta> = Confirmed) \<and>
           (\<not> ooosat (fill \<pi> (if s then P else N)) v j \<beta> \<longrightarrow> eval_rt \<pi> v j \<beta> = Refuted)"
    if "i \<le> j" for j
    using Until.IH(2)[of s j v] Until.prems that by (simp add: pol_simps)
  show ?case
  proof (intro conjI impI)
    assume "ooosat (fill \<pi> (if s then N else P)) v i (Until \<alpha> I \<beta>)"
    then obtain j where ij: "i \<le> j"
      and m: "mem (\<tau> (fill \<pi> (if s then N else P)) j - \<tau> (fill \<pi> (if s then N else P)) i) I"
      and b: "ooosat (fill \<pi> (if s then N else P)) v j \<beta>"
      and a: "\<forall>k \<in> {i..<j}. ooosat (fill \<pi> (if s then N else P)) v k \<alpha>"
      by (auto simp: ooosat_simps)
    have "j \<in> nreach \<pi> I i" by (rule nreach_witness[OF rembed_fill ij m])
    hence "fbox \<pi> I i j" using w[OF ij] by blast
    moreover have "eval_rt \<pi> v j \<beta> = Confirmed" using B[OF ij] b by blast
    moreover have "\<forall>k \<in> {i..<j}. eval_rt \<pi> v k \<alpha> = Confirmed" using A a by auto
    ultimately show "eval_rt \<pi> v i (Until \<alpha> I \<beta>) = Confirmed" using ij by auto
  next
    assume a: "\<not> ooosat (fill \<pi> (if s then P else N)) v i (Until \<alpha> I \<beta>)"
    have nc: "eval_rt \<pi> v i (Until \<alpha> I \<beta>) \<noteq> Confirmed" by (rule not_confirmed[OF a])
    have r: "\<forall>j \<in> nreach \<pi> I i. eval_rt \<pi> v j \<beta> = Refuted \<or>
               (\<exists>k \<in> {i..<j}. eval_rt \<pi> v k \<alpha> = Refuted)"
    proof
      fix j assume j: "j \<in> nreach \<pi> I i"
      hence ij: "i \<le> j" by (simp add: nreach_def)
      hence "fbox \<pi> I i j" using w j by blast
      hence m: "mem (\<tau> (fill \<pi> (if s then P else N)) j - \<tau> (fill \<pi> (if s then P else N)) i) I"
        by (rule fbox_rembed[OF _ rembed_fill])
      have "\<not> ooosat (fill \<pi> (if s then P else N)) v j \<beta> \<or>
            (\<exists>k \<in> {i..<j}. \<not> ooosat (fill \<pi> (if s then P else N)) v k \<alpha>)"
        using a ij m by (auto simp: ooosat_simps)
      thus "eval_rt \<pi> v j \<beta> = Refuted \<or> (\<exists>k \<in> {i..<j}. eval_rt \<pi> v k \<alpha> = Refuted)"
        using A B[OF ij] by fastforce
    qed
    show "eval_rt \<pi> v i (Until \<alpha> I \<beta>) = Refuted"
      using nc r by (simp only: eval_rt.simps if3_simps) simp
  qed
next
  case (NegSince \<alpha> I \<beta>)
  have w: "\<And>j. j \<le> i \<Longrightarrow> pbox \<pi> I i j \<or> j \<notin> nreach_past \<pi> I i" using NegSince.prems(2) by simp
  have A: "(ooosat (fill \<pi> (if s then P else N)) v k \<alpha> \<longrightarrow> eval_rt \<pi> v k \<alpha> = Confirmed) \<and>
           (\<not> ooosat (fill \<pi> (if s then N else P)) v k \<alpha> \<longrightarrow> eval_rt \<pi> v k \<alpha> = Refuted)"
    if "k \<le> i" for k
    using NegSince.IH(1)[of "\<not> s" k v] NegSince.prems that by (simp add: pol_simps)
  have B: "(ooosat (fill \<pi> (if s then N else P)) v j \<beta> \<longrightarrow> eval_rt \<pi> v j \<beta> = Confirmed) \<and>
           (\<not> ooosat (fill \<pi> (if s then P else N)) v j \<beta> \<longrightarrow> eval_rt \<pi> v j \<beta> = Refuted)"
    if "j \<le> i" for j
    using NegSince.IH(2)[of s j v] NegSince.prems that by (simp add: pol_simps)
  show ?case
  proof (intro conjI impI)
    assume "ooosat (fill \<pi> (if s then N else P)) v i (NegSince \<alpha> I \<beta>)"
    then obtain j where ji: "j \<le> i"
      and m: "mem (\<tau> (fill \<pi> (if s then N else P)) i - \<tau> (fill \<pi> (if s then N else P)) j) I"
      and b: "ooosat (fill \<pi> (if s then N else P)) v j \<beta>"
      and a: "\<forall>k \<in> {j<..i}. \<not> ooosat (fill \<pi> (if s then N else P)) v k \<alpha>"
      by (auto simp: ooosat_simps)
    have "j \<in> nreach_past \<pi> I i" by (rule nreach_past_witness[OF rembed_fill ji m])
    hence "pbox \<pi> I i j" using w[OF ji] by blast
    moreover have "eval_rt \<pi> v j \<beta> = Confirmed" using B[OF ji] b by blast
    moreover have "\<forall>k \<in> {j<..i}. eval_rt \<pi> v k \<alpha> = Refuted" using A a by auto
    ultimately show "eval_rt \<pi> v i (NegSince \<alpha> I \<beta>) = Confirmed" using ji by auto
  next
    assume a: "\<not> ooosat (fill \<pi> (if s then P else N)) v i (NegSince \<alpha> I \<beta>)"
    have nc: "eval_rt \<pi> v i (NegSince \<alpha> I \<beta>) \<noteq> Confirmed" by (rule not_confirmed[OF a])
    have r: "\<forall>j \<in> nreach_past \<pi> I i. eval_rt \<pi> v j \<beta> = Refuted \<or>
               (\<exists>k \<in> {j<..i}. eval_rt \<pi> v k \<alpha> = Confirmed)"
    proof
      fix j assume j: "j \<in> nreach_past \<pi> I i"
      hence ji: "j \<le> i" by (simp add: nreach_past_def)
      hence "pbox \<pi> I i j" using w j by blast
      hence m: "mem (\<tau> (fill \<pi> (if s then P else N)) i - \<tau> (fill \<pi> (if s then P else N)) j) I"
        by (rule pbox_rembed[OF _ rembed_fill])
      have "\<not> ooosat (fill \<pi> (if s then P else N)) v j \<beta> \<or>
            (\<exists>k \<in> {j<..i}. ooosat (fill \<pi> (if s then P else N)) v k \<alpha>)"
        using a ji m by (auto simp: ooosat_simps)
      thus "eval_rt \<pi> v j \<beta> = Refuted \<or> (\<exists>k \<in> {j<..i}. eval_rt \<pi> v k \<alpha> = Confirmed)"
        using A B[OF ji] by fastforce
    qed
    show "eval_rt \<pi> v i (NegSince \<alpha> I \<beta>) = Refuted"
      using nc r by (simp only: eval_rt.simps if3_simps) simp
  qed
next
  case (NegUntil \<alpha> I \<beta>)
  have w: "\<And>j. i \<le> j \<Longrightarrow> fbox \<pi> I i j \<or> j \<notin> nreach \<pi> I i" using NegUntil.prems(2) by simp
  have A: "(ooosat (fill \<pi> (if s then P else N)) v k \<alpha> \<longrightarrow> eval_rt \<pi> v k \<alpha> = Confirmed) \<and>
           (\<not> ooosat (fill \<pi> (if s then N else P)) v k \<alpha> \<longrightarrow> eval_rt \<pi> v k \<alpha> = Refuted)"
    if "i \<le> k" for k
    using NegUntil.IH(1)[of "\<not> s" k v] NegUntil.prems that by (simp add: pol_simps)
  have B: "(ooosat (fill \<pi> (if s then N else P)) v j \<beta> \<longrightarrow> eval_rt \<pi> v j \<beta> = Confirmed) \<and>
           (\<not> ooosat (fill \<pi> (if s then P else N)) v j \<beta> \<longrightarrow> eval_rt \<pi> v j \<beta> = Refuted)"
    if "i \<le> j" for j
    using NegUntil.IH(2)[of s j v] NegUntil.prems that by (simp add: pol_simps)
  show ?case
  proof (intro conjI impI)
    assume "ooosat (fill \<pi> (if s then N else P)) v i (NegUntil \<alpha> I \<beta>)"
    then obtain j where ij: "i \<le> j"
      and m: "mem (\<tau> (fill \<pi> (if s then N else P)) j - \<tau> (fill \<pi> (if s then N else P)) i) I"
      and b: "ooosat (fill \<pi> (if s then N else P)) v j \<beta>"
      and a: "\<forall>k \<in> {i..<j}. \<not> ooosat (fill \<pi> (if s then N else P)) v k \<alpha>"
      by (auto simp: ooosat_simps)
    have "j \<in> nreach \<pi> I i" by (rule nreach_witness[OF rembed_fill ij m])
    hence "fbox \<pi> I i j" using w[OF ij] by blast
    moreover have "eval_rt \<pi> v j \<beta> = Confirmed" using B[OF ij] b by blast
    moreover have "\<forall>k \<in> {i..<j}. eval_rt \<pi> v k \<alpha> = Refuted" using A a by auto
    ultimately show "eval_rt \<pi> v i (NegUntil \<alpha> I \<beta>) = Confirmed" using ij by auto
  next
    assume a: "\<not> ooosat (fill \<pi> (if s then P else N)) v i (NegUntil \<alpha> I \<beta>)"
    have nc: "eval_rt \<pi> v i (NegUntil \<alpha> I \<beta>) \<noteq> Confirmed" by (rule not_confirmed[OF a])
    have r: "\<forall>j \<in> nreach \<pi> I i. eval_rt \<pi> v j \<beta> = Refuted \<or>
               (\<exists>k \<in> {i..<j}. eval_rt \<pi> v k \<alpha> = Confirmed)"
    proof
      fix j assume j: "j \<in> nreach \<pi> I i"
      hence ij: "i \<le> j" by (simp add: nreach_def)
      hence "fbox \<pi> I i j" using w j by blast
      hence m: "mem (\<tau> (fill \<pi> (if s then P else N)) j - \<tau> (fill \<pi> (if s then P else N)) i) I"
        by (rule fbox_rembed[OF _ rembed_fill])
      have "\<not> ooosat (fill \<pi> (if s then P else N)) v j \<beta> \<or>
            (\<exists>k \<in> {i..<j}. ooosat (fill \<pi> (if s then P else N)) v k \<alpha>)"
        using a ij m by (auto simp: ooosat_simps)
      thus "eval_rt \<pi> v j \<beta> = Refuted \<or> (\<exists>k \<in> {i..<j}. eval_rt \<pi> v k \<alpha> = Confirmed)"
        using A B[OF ij] by fastforce
    qed
    show "eval_rt \<pi> v i (NegUntil \<alpha> I \<beta>) = Refuted"
      using nc r by (simp only: eval_rt.simps if3_simps) simp
  qed
qed

text \<open>On unate formulas whose evaluation needs no case split, the evaluator confirms exactly the
  pairs every completion satisfies and refutes exactly the pairs no completion satisfies.\<close>

theorem eval_rt_exact:
  assumes u: "unate \<alpha>" and ns: "nosplit \<pi> \<alpha> i"
  shows "(eval_rt \<pi> v i \<alpha> = Confirmed \<longleftrightarrow> (\<forall>\<sigma>. rembed \<pi> \<sigma> \<longrightarrow> ooosat \<sigma> v i \<alpha>)) \<and>
         (eval_rt \<pi> v i \<alpha> = Refuted \<longleftrightarrow> (\<forall>\<sigma>. rembed \<pi> \<sigma> \<longrightarrow> \<not> ooosat \<sigma> v i \<alpha>))"
proof -
  define P where "P = {r. (r, True) \<in> occ \<alpha>}"
  define N where "N = {r. (r, False) \<in> occ \<alpha>}"
  have PN: "P \<inter> N = {}" using u by (auto simp: unate_def P_def N_def)
  have p: "pol P N True \<alpha>" by (simp add: pol_def P_def N_def)
  have ex: "(ooosat (fill \<pi> N) v i \<alpha> \<longrightarrow> eval_rt \<pi> v i \<alpha> = Confirmed) \<and>
            (\<not> ooosat (fill \<pi> P) v i \<alpha> \<longrightarrow> eval_rt \<pi> v i \<alpha> = Refuted)"
    using exact_aux[OF PN p ns] by simp
  show ?thesis
  proof (intro conjI iffI allI impI)
    fix \<sigma> assume "eval_rt \<pi> v i \<alpha> = Confirmed" and "rembed \<pi> \<sigma>"
    thus "ooosat \<sigma> v i \<alpha>" using eval_rt_sound by blast
  next
    assume "\<forall>\<sigma>. rembed \<pi> \<sigma> \<longrightarrow> ooosat \<sigma> v i \<alpha>"
    hence "ooosat (fill \<pi> N) v i \<alpha>" using rembed_fill by blast
    thus "eval_rt \<pi> v i \<alpha> = Confirmed" using ex by blast
  next
    fix \<sigma> assume "eval_rt \<pi> v i \<alpha> = Refuted" and "rembed \<pi> \<sigma>"
    thus "\<not> ooosat \<sigma> v i \<alpha>" using eval_rt_sound by blast
  next
    assume "\<forall>\<sigma>. rembed \<pi> \<sigma> \<longrightarrow> \<not> ooosat \<sigma> v i \<alpha>"
    hence "\<not> ooosat (fill \<pi> P) v i \<alpha>" using rembed_fill by blast
    thus "eval_rt \<pi> v i \<alpha> = Refuted" using ex by blast
  qed
qed

text \<open>There the notion S_ev settles exactly the pairs on which all completions agree.\<close>

corollary S_ev_exact:
  assumes "unate \<alpha>" and "nosplit \<pi> \<alpha> i"
  shows "(v, i) \<in> S_ev \<pi> \<alpha> \<longleftrightarrow>
           (\<forall>\<sigma> \<sigma>'. rembed \<pi> \<sigma> \<longrightarrow> rembed \<pi> \<sigma>' \<longrightarrow> (ooosat \<sigma> v i \<alpha> \<longleftrightarrow> ooosat \<sigma>' v i \<alpha>))"
proof
  assume "(v, i) \<in> S_ev \<pi> \<alpha>"
  hence "eval_rt \<pi> v i \<alpha> = Confirmed \<or> eval_rt \<pi> v i \<alpha> = Refuted"
    by (cases "eval_rt \<pi> v i \<alpha>") simp_all
  thus "\<forall>\<sigma> \<sigma>'. rembed \<pi> \<sigma> \<longrightarrow> rembed \<pi> \<sigma>' \<longrightarrow> (ooosat \<sigma> v i \<alpha> \<longleftrightarrow> ooosat \<sigma>' v i \<alpha>)"
    using eval_rt_exact[OF assms] by blast
next
  assume agree: "\<forall>\<sigma> \<sigma>'. rembed \<pi> \<sigma> \<longrightarrow> rembed \<pi> \<sigma>' \<longrightarrow> (ooosat \<sigma> v i \<alpha> \<longleftrightarrow> ooosat \<sigma>' v i \<alpha>)"
  obtain \<sigma>0 where e0: "rembed \<pi> \<sigma>0" using rembed_exists by blast
  show "(v, i) \<in> S_ev \<pi> \<alpha>"
  proof (cases "ooosat \<sigma>0 v i \<alpha>")
    case True
    hence "\<forall>\<sigma>. rembed \<pi> \<sigma> \<longrightarrow> ooosat \<sigma> v i \<alpha>" using agree e0 by blast
    hence "eval_rt \<pi> v i \<alpha> = Confirmed" using eval_rt_exact[OF assms] by blast
    thus ?thesis by simp
  next
    case False
    hence "\<forall>\<sigma>. rembed \<pi> \<sigma> \<longrightarrow> \<not> ooosat \<sigma> v i \<alpha>" using agree e0 by blast
    hence "eval_rt \<pi> v i \<alpha> = Refuted" using eval_rt_exact[OF assms] by blast
    thus ?thesis by simp
  qed
qed

text \<open>There an open pair is one on which the completions disagree.  The extreme completions
  witness both sides, the one that adds every unsettled fact of the predicates occurring
  positively and the one that adds every unsettled fact of those occurring negatively.\<close>

corollary eval_rt_open_disagree:
  assumes u: "unate \<alpha>" and ns: "nosplit \<pi> \<alpha> i" and o: "eval_rt \<pi> v i \<alpha> = Open"
  shows "(\<exists>\<sigma>. rembed \<pi> \<sigma> \<and> ooosat \<sigma> v i \<alpha>) \<and>
         (\<exists>\<sigma>. rembed \<pi> \<sigma> \<and> \<not> ooosat \<sigma> v i \<alpha>)"
proof -
  have e: "(eval_rt \<pi> v i \<alpha> = Confirmed \<longleftrightarrow> (\<forall>\<sigma>. rembed \<pi> \<sigma> \<longrightarrow> ooosat \<sigma> v i \<alpha>)) \<and>
           (eval_rt \<pi> v i \<alpha> = Refuted \<longleftrightarrow> (\<forall>\<sigma>. rembed \<pi> \<sigma> \<longrightarrow> \<not> ooosat \<sigma> v i \<alpha>))"
    by (rule eval_rt_exact[OF u ns])
  have nc: "eval_rt \<pi> v i \<alpha> \<noteq> Confirmed" and nr: "eval_rt \<pi> v i \<alpha> \<noteq> Refuted"
    using o by simp_all
  show ?thesis using e nc nr by blast
qed

end
