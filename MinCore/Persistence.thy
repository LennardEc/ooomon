theory Persistence
  imports Evaluator
begin

text \<open>A prefix extends another when it lists at least as many time-points, keeps every fact, every
  settled pair and every known time-stamp, and adds no fact that the shorter prefix settled as
  absent.  Every completion of the longer prefix is then a completion of the shorter one.  Along
  an extension every answer the evaluator decides keeps its value, so S_ev only grows and every
  verdict under S_ev persists.\<close>

section \<open>Extension of prefixes\<close>

definition extends :: "'a rtrace \<Rightarrow> 'a rtrace \<Rightarrow> bool" where
  "extends \<pi> \<pi>' \<longleftrightarrow> rlength \<pi> \<le> rlength \<pi>' \<and>
     (\<forall>i. r\<Gamma> \<pi> i \<subseteq> r\<Gamma> \<pi>' i) \<and>
     rsettled \<pi> \<subseteq> rsettled \<pi>' \<and>
     (\<forall>x i. (x, i) \<in> rsettled \<pi> \<longrightarrow> x \<notin> r\<Gamma> \<pi> i \<longrightarrow> x \<notin> r\<Gamma> \<pi>' i) \<and>
     (\<forall>i t. r\<tau> \<pi> i = Some t \<longrightarrow> r\<tau> \<pi>' i = Some t)"

lemma extends_refl: "extends \<pi> \<pi>"
  unfolding extends_def by blast

lemma extends_trans: "extends \<pi> \<pi>' \<Longrightarrow> extends \<pi>' \<pi>'' \<Longrightarrow> extends \<pi> \<pi>''"
  unfolding extends_def by (blast intro: le_trans)

lemma extends_rembed:
  assumes x: "extends \<pi> \<pi>'" and e: "rembed \<pi>' \<sigma>"
  shows "rembed \<pi> \<sigma>"
  unfolding rembed_def
proof (rule allI, intro conjI)
  fix i
  show "case r\<tau> \<pi> i of None \<Rightarrow> True | Some t \<Rightarrow> t = \<tau> \<sigma> i"
  proof (cases "r\<tau> \<pi> i")
    case None thus ?thesis by simp
  next
    case (Some t)
    hence "r\<tau> \<pi>' i = Some t" using x unfolding extends_def by blast
    hence "\<tau> \<sigma> i = t" using e by (rule r\<tau>_rembed)
    thus ?thesis using Some by simp
  qed
  show "r\<Gamma> \<pi> i \<subseteq> \<Gamma> \<sigma> i" using x r\<Gamma>_rembed[OF _ e] unfolding extends_def by blast
  show "\<forall>y. (y, i) \<in> rsettled \<pi> \<longrightarrow> y \<in> \<Gamma> \<sigma> i \<longrightarrow> y \<in> r\<Gamma> \<pi> i"
  proof (intro allI impI)
    fix y assume s: "(y, i) \<in> rsettled \<pi>" and g: "y \<in> \<Gamma> \<sigma> i"
    have "(y, i) \<in> rsettled \<pi>'" using x s unfolding extends_def by blast
    hence "y \<in> r\<Gamma> \<pi>' i" using g e by (rule rsettled_rembed)
    thus "y \<in> r\<Gamma> \<pi> i" using x s unfolding extends_def by blast
  qed
qed

section \<open>Windows only narrow\<close>

lemma extends_r\<tau>: "extends \<pi> \<pi>' \<Longrightarrow> r\<tau> \<pi> k = Some t \<Longrightarrow> r\<tau> \<pi>' k = Some t"
  unfolding extends_def by blast

lemma extends_rlength: "extends \<pi> \<pi>' \<Longrightarrow> rlength \<pi> \<le> rlength \<pi>'"
  unfolding extends_def by blast

lemma rlower_extends:
  assumes x: "extends \<pi> \<pi>'"
  shows "rlower \<pi> i \<le> rlower \<pi>' i"
proof -
  have "Option.these (r\<tau> \<pi> ` {k. k \<le> i}) \<subseteq> Option.these (r\<tau> \<pi>' ` {k. k \<le> i})"
  proof
    fix t assume "t \<in> Option.these (r\<tau> \<pi> ` {k. k \<le> i})"
    then obtain k where k: "k \<le> i" and kt: "r\<tau> \<pi> k = Some t" by (auto simp: in_these_eq)
    have "r\<tau> \<pi>' k = Some t" by (rule extends_r\<tau>[OF x kt])
    hence "Some t \<in> r\<tau> \<pi>' ` {k. k \<le> i}" using k by force
    thus "t \<in> Option.these (r\<tau> \<pi>' ` {k. k \<le> i})" by (simp add: in_these_eq)
  qed
  hence "insert 0 (Option.these (r\<tau> \<pi> ` {k. k \<le> i}))
        \<subseteq> insert 0 (Option.these (r\<tau> \<pi>' ` {k. k \<le> i}))" by blast
  moreover have "finite (insert 0 (Option.these (r\<tau> \<pi>' ` {k. k \<le> i})))"
    by (simp add: Option.these_def)
  ultimately show ?thesis unfolding rlower_def by (intro Max_mono) auto
qed

lemma rupper_extends:
  assumes x: "extends \<pi> \<pi>'"
  shows "rupper \<pi>' i \<le> rupper \<pi> i"
proof -
  have "Option.these (r\<tau> \<pi> ` {k. k \<ge> i \<and> k < rlength \<pi>})
        \<subseteq> Option.these (r\<tau> \<pi>' ` {k. k \<ge> i \<and> k < rlength \<pi>'})"
  proof
    fix t assume "t \<in> Option.these (r\<tau> \<pi> ` {k. k \<ge> i \<and> k < rlength \<pi>})"
    then obtain k where k: "k \<ge> i" "k < rlength \<pi>" and kt: "r\<tau> \<pi> k = Some t"
      by (auto simp: in_these_eq)
    have "r\<tau> \<pi>' k = Some t" by (rule extends_r\<tau>[OF x kt])
    moreover have "k < rlength \<pi>'" using k(2) extends_rlength[OF x] by (rule less_le_trans)
    ultimately have "Some t \<in> r\<tau> \<pi>' ` {k. k \<ge> i \<and> k < rlength \<pi>'}" using k(1) by force
    thus "t \<in> Option.these (r\<tau> \<pi>' ` {k. k \<ge> i \<and> k < rlength \<pi>'})" by (simp add: in_these_eq)
  qed
  hence sub: "insert \<infinity> (enat ` Option.these (r\<tau> \<pi> ` {k. k \<ge> i \<and> k < rlength \<pi>}))
        \<subseteq> insert \<infinity> (enat ` Option.these (r\<tau> \<pi>' ` {k. k \<ge> i \<and> k < rlength \<pi>'}))"
    by blast
  have "{k. i \<le> k \<and> k < rlength \<pi>'} = {i ..< rlength \<pi>'}" by auto
  hence fin: "finite (insert \<infinity> (enat ` Option.these (r\<tau> \<pi>' ` {k. k \<ge> i \<and> k < rlength \<pi>'})))"
    by (simp add: Option.these_def)
  show ?thesis unfolding rupper_def by (rule Min_antimono[OF sub _ fin]) simp
qed

lemma admissible_extends:
  assumes x: "extends \<pi> \<pi>'" and l: "rlower \<pi>' i \<le> t" and u: "enat t \<le> rupper \<pi>' i"
  shows "rlower \<pi> i \<le> t" and "enat t \<le> rupper \<pi> i"
proof -
  show "rlower \<pi> i \<le> t" using rlower_extends[OF x, of i] l by (rule order_trans)
  show "enat t \<le> rupper \<pi> i" using u rupper_extends[OF x, of i] by (rule order_trans)
qed

lemma pbox_extends:
  assumes x: "extends \<pi> \<pi>'" and b: "pbox \<pi> I i j"
  shows "pbox \<pi>' I i j"
proof (cases "i = j \<and> mem 0 I")
  case True thus ?thesis unfolding pbox_def by blast
next
  case False
  hence bb: "\<forall>t t'. rlower \<pi> i \<le> t \<longrightarrow> enat t \<le> rupper \<pi> i \<longrightarrow>
               rlower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> rupper \<pi> j \<longrightarrow> mem (t - t') I"
    using b unfolding pbox_def by blast
  have "\<forall>t t'. rlower \<pi>' i \<le> t \<longrightarrow> enat t \<le> rupper \<pi>' i \<longrightarrow>
          rlower \<pi>' j \<le> t' \<longrightarrow> enat t' \<le> rupper \<pi>' j \<longrightarrow> mem (t - t') I"
  proof (intro allI impI)
    fix t t'
    assume "rlower \<pi>' i \<le> t" "enat t \<le> rupper \<pi>' i" "rlower \<pi>' j \<le> t'" "enat t' \<le> rupper \<pi>' j"
    hence "rlower \<pi> i \<le> t" "enat t \<le> rupper \<pi> i" "rlower \<pi> j \<le> t'" "enat t' \<le> rupper \<pi> j"
      using admissible_extends[OF x] by blast+
    thus "mem (t - t') I" using bb by blast
  qed
  thus ?thesis unfolding pbox_def by blast
qed

lemma fbox_extends:
  assumes x: "extends \<pi> \<pi>'" and b: "fbox \<pi> I i j"
  shows "fbox \<pi>' I i j"
proof (cases "i = j \<and> mem 0 I")
  case True thus ?thesis unfolding fbox_def by blast
next
  case False
  hence bb: "\<forall>t t'. rlower \<pi> i \<le> t \<longrightarrow> enat t \<le> rupper \<pi> i \<longrightarrow>
               rlower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> rupper \<pi> j \<longrightarrow> mem (t' - t) I"
    using b unfolding fbox_def by blast
  have "\<forall>t t'. rlower \<pi>' i \<le> t \<longrightarrow> enat t \<le> rupper \<pi>' i \<longrightarrow>
          rlower \<pi>' j \<le> t' \<longrightarrow> enat t' \<le> rupper \<pi>' j \<longrightarrow> mem (t' - t) I"
  proof (intro allI impI)
    fix t t'
    assume "rlower \<pi>' i \<le> t" "enat t \<le> rupper \<pi>' i" "rlower \<pi>' j \<le> t'" "enat t' \<le> rupper \<pi>' j"
    hence "rlower \<pi> i \<le> t" "enat t \<le> rupper \<pi> i" "rlower \<pi> j \<le> t'" "enat t' \<le> rupper \<pi> j"
      using admissible_extends[OF x] by blast+
    thus "mem (t' - t) I" using bb by blast
  qed
  thus ?thesis unfolding fbox_def by blast
qed

lemma all_gaps_extends:
  assumes x: "extends \<pi> \<pi>'" and g: "all_gaps \<pi> i j P"
  shows "all_gaps \<pi>' i j P"
proof (cases "i = j \<and> P 0")
  case True thus ?thesis unfolding all_gaps_def by blast
next
  case False
  hence h: "\<forall>t t'. rlower \<pi> i \<le> t \<longrightarrow> enat t \<le> rupper \<pi> i \<longrightarrow>
                rlower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> rupper \<pi> j \<longrightarrow> P (t - t')"
    using g unfolding all_gaps_def by blast
  have "\<forall>t t'. rlower \<pi>' i \<le> t \<longrightarrow> enat t \<le> rupper \<pi>' i \<longrightarrow>
          rlower \<pi>' j \<le> t' \<longrightarrow> enat t' \<le> rupper \<pi>' j \<longrightarrow> P (t - t')"
  proof (intro allI impI)
    fix t t'
    assume "rlower \<pi>' i \<le> t" "enat t \<le> rupper \<pi>' i" "rlower \<pi>' j \<le> t'" "enat t' \<le> rupper \<pi>' j"
    hence "rlower \<pi> i \<le> t" "enat t \<le> rupper \<pi> i" "rlower \<pi> j \<le> t'" "enat t' \<le> rupper \<pi> j"
      using admissible_extends[OF x] by blast+
    thus "P (t - t')" using h by blast
  qed
  thus ?thesis unfolding all_gaps_def by blast
qed

lemma nreach_past_extends:
  assumes x: "extends \<pi> \<pi>'"
  shows "nreach_past \<pi>' I i \<subseteq> nreach_past \<pi> I i"
  unfolding nreach_past_def using all_gaps_extends[OF x] by blast

lemma nreach_extends:
  assumes x: "extends \<pi> \<pi>'"
  shows "nreach \<pi>' I i \<subseteq> nreach \<pi> I i"
  unfolding nreach_def using all_gaps_extends[OF x] by blast

lemma known_extends:
  assumes x: "extends \<pi> \<pi>'" and k: "known \<pi> i"
  shows "known \<pi>' i"
proof -
  obtain j where ji: "j \<ge> i" and h: "r\<Gamma> \<pi> j \<noteq> {} \<or> r\<tau> \<pi> j \<noteq> None"
    using k unfolding known_def by blast
  have "r\<Gamma> \<pi>' j \<noteq> {} \<or> r\<tau> \<pi>' j \<noteq> None"
  proof (cases "r\<Gamma> \<pi> j = {}")
    case False thus ?thesis using x unfolding extends_def by blast
  next
    case True
    then obtain t where "r\<tau> \<pi> j = Some t" using h by auto
    hence "r\<tau> \<pi>' j = Some t" using x unfolding extends_def by blast
    thus ?thesis by simp
  qed
  thus ?thesis unfolding known_def using ji by blast
qed

section \<open>Decisions persist\<close>

theorem eval_rt_extends:
  assumes x: "extends \<pi> \<pi>'"
  shows "(eval_rt \<pi> v i \<alpha> = Confirmed \<longrightarrow> eval_rt \<pi>' v i \<alpha> = Confirmed) \<and>
         (eval_rt \<pi> v i \<alpha> = Refuted \<longrightarrow> eval_rt \<pi>' v i \<alpha> = Refuted)"
proof (induction \<alpha> arbitrary: v i)
  case (Pred r ts)
  have g: "r\<Gamma> \<pi> i \<subseteq> r\<Gamma> \<pi>' i" and s: "rsettled \<pi> \<subseteq> rsettled \<pi>'"
    and a: "\<And>y. (y, i) \<in> rsettled \<pi> \<Longrightarrow> y \<notin> r\<Gamma> \<pi> i \<Longrightarrow> y \<notin> r\<Gamma> \<pi>' i"
    using x unfolding extends_def by blast+
  show ?case using g s a by auto
next
  case (ExtendEq \<alpha> x t)
  show ?case using ExtendEq.IH[of v i] by (auto split: if_splits)
next
  case (FilterEq \<alpha> n t1 t2)
  show ?case using FilterEq.IH[of v i] by (auto split: if_splits)
next
  case (Equality t1 t2)
  show ?case using known_extends[OF x, of i] by auto
next
  case (Union \<alpha> \<beta>)
  show ?case using Union.IH(1)[of v i] Union.IH(2)[of v i] by auto
next
  case (Join \<alpha> \<beta>)
  show ?case using Join.IH(1)[of v i] Join.IH(2)[of v i] by auto
next
  case (AntiJoin \<alpha> \<beta>)
  show ?case using AntiJoin.IH(1)[of v i] AntiJoin.IH(2)[of v i] by auto
next
  case (Exists \<alpha>)
  have C: "\<And>z. eval_rt \<pi> (z # v) i \<alpha> = Confirmed \<Longrightarrow> eval_rt \<pi>' (z # v) i \<alpha> = Confirmed"
    using Exists.IH by blast
  have R: "\<And>z. eval_rt \<pi> (z # v) i \<alpha> = Refuted \<Longrightarrow> eval_rt \<pi>' (z # v) i \<alpha> = Refuted"
    using Exists.IH by blast
  show ?case using C R by auto
next
  case (Next I \<beta>)
  have C: "\<And>v i. eval_rt \<pi> v i \<beta> = Confirmed \<Longrightarrow> eval_rt \<pi>' v i \<beta> = Confirmed"
    using Next.IH by blast
  have R: "\<And>v i. eval_rt \<pi> v i \<beta> = Refuted \<Longrightarrow> eval_rt \<pi>' v i \<beta> = Refuted"
    using Next.IH by blast
  show ?case
  proof (intro conjI impI)
    assume "eval_rt \<pi> v i (Next I \<beta>) = Confirmed"
    thus "eval_rt \<pi>' v i (Next I \<beta>) = Confirmed"
      unfolding eval_rt_Next_C using fbox_extends[OF x] C by blast
  next
    assume "eval_rt \<pi> v i (Next I \<beta>) = Refuted"
    thus "eval_rt \<pi>' v i (Next I \<beta>) = Refuted"
      unfolding eval_rt_Next_R using nreach_extends[OF x, of I i] R by blast
  qed
next
  case (Prev I \<beta>)
  have C: "\<And>v i. eval_rt \<pi> v i \<beta> = Confirmed \<Longrightarrow> eval_rt \<pi>' v i \<beta> = Confirmed"
    using Prev.IH by blast
  have R: "\<And>v i. eval_rt \<pi> v i \<beta> = Refuted \<Longrightarrow> eval_rt \<pi>' v i \<beta> = Refuted"
    using Prev.IH by blast
  show ?case
  proof (intro conjI impI)
    assume "eval_rt \<pi> v i (Prev I \<beta>) = Confirmed"
    thus "eval_rt \<pi>' v i (Prev I \<beta>) = Confirmed"
      unfolding eval_rt_Prev_C using pbox_extends[OF x] C by blast
  next
    assume r: "eval_rt \<pi> v i (Prev I \<beta>) = Refuted"
    show "eval_rt \<pi>' v i (Prev I \<beta>) = Refuted"
    proof (cases i)
      case 0 thus ?thesis by simp
    next
      case (Suc j)
      have "eval_rt \<pi> v j \<beta> = Refuted \<or> j \<notin> nreach_past \<pi> I i"
        using r Suc unfolding eval_rt_Prev_R by simp
      hence "eval_rt \<pi>' v j \<beta> = Refuted \<or> j \<notin> nreach_past \<pi>' I i"
        using R nreach_past_extends[OF x, of I i] by blast
      thus ?thesis unfolding eval_rt_Prev_R using Suc by simp
    qed
  qed
next
  case (Since \<alpha> I \<beta>)
  have Ca: "\<And>v i. eval_rt \<pi> v i \<alpha> = Confirmed \<Longrightarrow> eval_rt \<pi>' v i \<alpha> = Confirmed"
    using Since.IH(1) by blast
  have Ra: "\<And>v i. eval_rt \<pi> v i \<alpha> = Refuted \<Longrightarrow> eval_rt \<pi>' v i \<alpha> = Refuted"
    using Since.IH(1) by blast
  have Cb: "\<And>v i. eval_rt \<pi> v i \<beta> = Confirmed \<Longrightarrow> eval_rt \<pi>' v i \<beta> = Confirmed"
    using Since.IH(2) by blast
  have Rb: "\<And>v i. eval_rt \<pi> v i \<beta> = Refuted \<Longrightarrow> eval_rt \<pi>' v i \<beta> = Refuted"
    using Since.IH(2) by blast
  show ?case
  proof (intro conjI impI)
    assume "eval_rt \<pi> v i (Since \<alpha> I \<beta>) = Confirmed"
    then obtain j where ji: "j \<le> i" and pb: "pbox \<pi> I i j"
      and bj: "eval_rt \<pi> v j \<beta> = Confirmed"
      and ak: "\<forall>k \<in> {j<..i}. eval_rt \<pi> v k \<alpha> = Confirmed"
      unfolding eval_rt_Since_C by blast
    show "eval_rt \<pi>' v i (Since \<alpha> I \<beta>) = Confirmed"
      unfolding eval_rt_Since_C using ji pbox_extends[OF x pb] Cb[OF bj] ak Ca by blast
  next
    assume "eval_rt \<pi> v i (Since \<alpha> I \<beta>) = Refuted"
    hence r: "\<forall>j \<in> nreach_past \<pi> I i. eval_rt \<pi> v j \<beta> = Refuted \<or>
                (\<exists>k \<in> {j<..i}. eval_rt \<pi> v k \<alpha> = Refuted)"
      unfolding eval_rt_Since_R .
    show "eval_rt \<pi>' v i (Since \<alpha> I \<beta>) = Refuted"
      unfolding eval_rt_Since_R
    proof
      fix j assume "j \<in> nreach_past \<pi>' I i"
      hence "j \<in> nreach_past \<pi> I i" using nreach_past_extends[OF x, of I i] by blast
      hence "eval_rt \<pi> v j \<beta> = Refuted \<or> (\<exists>k \<in> {j<..i}. eval_rt \<pi> v k \<alpha> = Refuted)"
        using r by blast
      thus "eval_rt \<pi>' v j \<beta> = Refuted \<or> (\<exists>k \<in> {j<..i}. eval_rt \<pi>' v k \<alpha> = Refuted)"
        using Rb Ra by blast
    qed
  qed
next
  case (Until \<alpha> I \<beta>)
  have Ca: "\<And>v i. eval_rt \<pi> v i \<alpha> = Confirmed \<Longrightarrow> eval_rt \<pi>' v i \<alpha> = Confirmed"
    using Until.IH(1) by blast
  have Ra: "\<And>v i. eval_rt \<pi> v i \<alpha> = Refuted \<Longrightarrow> eval_rt \<pi>' v i \<alpha> = Refuted"
    using Until.IH(1) by blast
  have Cb: "\<And>v i. eval_rt \<pi> v i \<beta> = Confirmed \<Longrightarrow> eval_rt \<pi>' v i \<beta> = Confirmed"
    using Until.IH(2) by blast
  have Rb: "\<And>v i. eval_rt \<pi> v i \<beta> = Refuted \<Longrightarrow> eval_rt \<pi>' v i \<beta> = Refuted"
    using Until.IH(2) by blast
  show ?case
  proof (intro conjI impI)
    assume "eval_rt \<pi> v i (Until \<alpha> I \<beta>) = Confirmed"
    then obtain j where ij: "i \<le> j" and fb: "fbox \<pi> I i j"
      and bj: "eval_rt \<pi> v j \<beta> = Confirmed"
      and ak: "\<forall>k \<in> {i..<j}. eval_rt \<pi> v k \<alpha> = Confirmed"
      unfolding eval_rt_Until_C by blast
    show "eval_rt \<pi>' v i (Until \<alpha> I \<beta>) = Confirmed"
      unfolding eval_rt_Until_C using ij fbox_extends[OF x fb] Cb[OF bj] ak Ca by blast
  next
    assume "eval_rt \<pi> v i (Until \<alpha> I \<beta>) = Refuted"
    hence r: "\<forall>j \<in> nreach \<pi> I i. eval_rt \<pi> v j \<beta> = Refuted \<or>
                (\<exists>k \<in> {i..<j}. eval_rt \<pi> v k \<alpha> = Refuted)"
      unfolding eval_rt_Until_R .
    show "eval_rt \<pi>' v i (Until \<alpha> I \<beta>) = Refuted"
      unfolding eval_rt_Until_R
    proof
      fix j assume "j \<in> nreach \<pi>' I i"
      hence "j \<in> nreach \<pi> I i" using nreach_extends[OF x, of I i] by blast
      hence "eval_rt \<pi> v j \<beta> = Refuted \<or> (\<exists>k \<in> {i..<j}. eval_rt \<pi> v k \<alpha> = Refuted)"
        using r by blast
      thus "eval_rt \<pi>' v j \<beta> = Refuted \<or> (\<exists>k \<in> {i..<j}. eval_rt \<pi>' v k \<alpha> = Refuted)"
        using Rb Ra by blast
    qed
  qed
next
  case (NegSince \<alpha> I \<beta>)
  have Ca: "\<And>v i. eval_rt \<pi> v i \<alpha> = Confirmed \<Longrightarrow> eval_rt \<pi>' v i \<alpha> = Confirmed"
    using NegSince.IH(1) by blast
  have Ra: "\<And>v i. eval_rt \<pi> v i \<alpha> = Refuted \<Longrightarrow> eval_rt \<pi>' v i \<alpha> = Refuted"
    using NegSince.IH(1) by blast
  have Cb: "\<And>v i. eval_rt \<pi> v i \<beta> = Confirmed \<Longrightarrow> eval_rt \<pi>' v i \<beta> = Confirmed"
    using NegSince.IH(2) by blast
  have Rb: "\<And>v i. eval_rt \<pi> v i \<beta> = Refuted \<Longrightarrow> eval_rt \<pi>' v i \<beta> = Refuted"
    using NegSince.IH(2) by blast
  show ?case
  proof (intro conjI impI)
    assume "eval_rt \<pi> v i (NegSince \<alpha> I \<beta>) = Confirmed"
    then obtain j where ji: "j \<le> i" and pb: "pbox \<pi> I i j"
      and bj: "eval_rt \<pi> v j \<beta> = Confirmed"
      and ak: "\<forall>k \<in> {j<..i}. eval_rt \<pi> v k \<alpha> = Refuted"
      unfolding eval_rt_NegSince_C by blast
    show "eval_rt \<pi>' v i (NegSince \<alpha> I \<beta>) = Confirmed"
      unfolding eval_rt_NegSince_C using ji pbox_extends[OF x pb] Cb[OF bj] ak Ra by blast
  next
    assume "eval_rt \<pi> v i (NegSince \<alpha> I \<beta>) = Refuted"
    hence r: "\<forall>j \<in> nreach_past \<pi> I i. eval_rt \<pi> v j \<beta> = Refuted \<or>
                (\<exists>k \<in> {j<..i}. eval_rt \<pi> v k \<alpha> = Confirmed)"
      unfolding eval_rt_NegSince_R .
    show "eval_rt \<pi>' v i (NegSince \<alpha> I \<beta>) = Refuted"
      unfolding eval_rt_NegSince_R
    proof
      fix j assume "j \<in> nreach_past \<pi>' I i"
      hence "j \<in> nreach_past \<pi> I i" using nreach_past_extends[OF x, of I i] by blast
      hence "eval_rt \<pi> v j \<beta> = Refuted \<or> (\<exists>k \<in> {j<..i}. eval_rt \<pi> v k \<alpha> = Confirmed)"
        using r by blast
      thus "eval_rt \<pi>' v j \<beta> = Refuted \<or> (\<exists>k \<in> {j<..i}. eval_rt \<pi>' v k \<alpha> = Confirmed)"
        using Rb Ca by blast
    qed
  qed
next
  case (NegUntil \<alpha> I \<beta>)
  have Ca: "\<And>v i. eval_rt \<pi> v i \<alpha> = Confirmed \<Longrightarrow> eval_rt \<pi>' v i \<alpha> = Confirmed"
    using NegUntil.IH(1) by blast
  have Ra: "\<And>v i. eval_rt \<pi> v i \<alpha> = Refuted \<Longrightarrow> eval_rt \<pi>' v i \<alpha> = Refuted"
    using NegUntil.IH(1) by blast
  have Cb: "\<And>v i. eval_rt \<pi> v i \<beta> = Confirmed \<Longrightarrow> eval_rt \<pi>' v i \<beta> = Confirmed"
    using NegUntil.IH(2) by blast
  have Rb: "\<And>v i. eval_rt \<pi> v i \<beta> = Refuted \<Longrightarrow> eval_rt \<pi>' v i \<beta> = Refuted"
    using NegUntil.IH(2) by blast
  show ?case
  proof (intro conjI impI)
    assume "eval_rt \<pi> v i (NegUntil \<alpha> I \<beta>) = Confirmed"
    then obtain j where ij: "i \<le> j" and fb: "fbox \<pi> I i j"
      and bj: "eval_rt \<pi> v j \<beta> = Confirmed"
      and ak: "\<forall>k \<in> {i..<j}. eval_rt \<pi> v k \<alpha> = Refuted"
      unfolding eval_rt_NegUntil_C by blast
    show "eval_rt \<pi>' v i (NegUntil \<alpha> I \<beta>) = Confirmed"
      unfolding eval_rt_NegUntil_C using ij fbox_extends[OF x fb] Cb[OF bj] ak Ra by blast
  next
    assume "eval_rt \<pi> v i (NegUntil \<alpha> I \<beta>) = Refuted"
    hence r: "\<forall>j \<in> nreach \<pi> I i. eval_rt \<pi> v j \<beta> = Refuted \<or>
                (\<exists>k \<in> {i..<j}. eval_rt \<pi> v k \<alpha> = Confirmed)"
      unfolding eval_rt_NegUntil_R .
    show "eval_rt \<pi>' v i (NegUntil \<alpha> I \<beta>) = Refuted"
      unfolding eval_rt_NegUntil_R
    proof
      fix j assume "j \<in> nreach \<pi>' I i"
      hence "j \<in> nreach \<pi> I i" using nreach_extends[OF x, of I i] by blast
      hence "eval_rt \<pi> v j \<beta> = Refuted \<or> (\<exists>k \<in> {i..<j}. eval_rt \<pi> v k \<alpha> = Confirmed)"
        using r by blast
      thus "eval_rt \<pi>' v j \<beta> = Refuted \<or> (\<exists>k \<in> {i..<j}. eval_rt \<pi>' v k \<alpha> = Confirmed)"
        using Rb Ca by blast
    qed
  qed
qed

corollary eval_rt_extends_decided:
  assumes x: "extends \<pi> \<pi>'" and d: "eval_rt \<pi> v i \<alpha> \<noteq> Open"
  shows "eval_rt \<pi>' v i \<alpha> = eval_rt \<pi> v i \<alpha>"
  using eval_rt_extends[OF x, of v i \<alpha>] d by (cases "eval_rt \<pi> v i \<alpha>") auto

section \<open>S_ev only grows and its verdicts persist\<close>

corollary S_ev_grows:
  assumes x: "extends \<pi> \<pi>'"
  shows "S_ev \<pi> \<alpha> \<subseteq> S_ev \<pi>' \<alpha>"
proof
  fix p assume p: "p \<in> S_ev \<pi> \<alpha>"
  obtain v i where vi: "p = (v, i)" by (cases p)
  have d: "eval_rt \<pi> v i \<alpha> \<noteq> Open" using p vi by simp
  have "eval_rt \<pi>' v i \<alpha> = eval_rt \<pi> v i \<alpha>" by (rule eval_rt_extends_decided[OF x d])
  thus "p \<in> S_ev \<pi>' \<alpha>" using d vi by simp
qed

corollary S_ev_verdicts_persist:
  assumes x: "extends \<pi> \<pi>'" and m: "ooomon_rt (S_ev \<pi>) \<pi> v i \<alpha>"
  shows "ooomon_rt (S_ev \<pi>') \<pi>' v i \<alpha>"
proof -
  have "eval_rt \<pi> v i \<alpha> = Confirmed" using m by (simp add: S_ev_adequate)
  hence "eval_rt \<pi>' v i \<alpha> = Confirmed" using eval_rt_extends[OF x, of v i \<alpha>] by blast
  thus ?thesis by (simp add: S_ev_adequate)
qed

end
