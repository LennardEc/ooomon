theory PMeta
  imports PSpec
begin

section \<open>The licence's top, for every formula\<close>

text \<open>These results are structural: they read the licence clause by clause and never the
  semantics, so they hold for the whole language at once.\<close>

lemma pcand_since_mono:
  "pcand_since \<pi> A B v i j I \<alpha> \<beta> \<Longrightarrow> A \<subseteq> A' \<Longrightarrow> B \<subseteq> B' \<Longrightarrow> pcand_since \<pi> A' B' v i j I \<alpha> \<beta>"
  unfolding pcand_since_def by blast

lemma pcand_until_mono:
  "pcand_until \<pi> A B v i j I \<alpha> \<beta> \<Longrightarrow> A \<subseteq> A' \<Longrightarrow> B \<subseteq> B' \<Longrightarrow> pcand_until \<pi> A' B' v i j I \<alpha> \<beta>"
  unfolding pcand_until_def by blast

lemma pcand_negsince_mono:
  "pcand_negsince \<pi> A B v i j I \<alpha> \<beta> \<Longrightarrow> A \<subseteq> A' \<Longrightarrow> B \<subseteq> B' \<Longrightarrow> pcand_negsince \<pi> A' B' v i j I \<alpha> \<beta>"
  unfolding pcand_negsince_def by blast

lemma pcand_neguntil_mono:
  "pcand_neguntil \<pi> A B v i j I \<alpha> \<beta> \<Longrightarrow> A \<subseteq> A' \<Longrightarrow> B \<subseteq> B' \<Longrightarrow> pcand_neguntil \<pi> A' B' v i j I \<alpha> \<beta>"
  unfolding pcand_neguntil_def by blast

lemma pcand_once_mono:
  "pcand_once \<pi> B v i j I \<beta> \<Longrightarrow> B \<subseteq> B' \<Longrightarrow> pcand_once \<pi> B' v i j I \<beta>"
  unfolding pcand_once_def by blast

lemma pcand_eventually_mono:
  "pcand_eventually \<pi> B v i j I \<beta> \<Longrightarrow> B \<subseteq> B' \<Longrightarrow> pcand_eventually \<pi> B' v i j I \<beta>"
  unfolding pcand_eventually_def by blast

theorem pcoherent_pfinest: "pcoherent \<pi> (pfinest \<pi>)"
  unfolding pcoherent_def pcoh_defs by simp

theorem pfinest_top:
  assumes coh: "pcoherent \<pi> S"
  shows "S \<phi> \<subseteq> pfinest \<pi> \<phi>"
proof (induct \<phi>)
  case (PPred r ts)
  have h: "pcoh_Pred \<pi> S" using coh by (simp add: pcoherent_def)
  show ?case using h[unfolded pcoh_Pred_def, rule_format, of r ts] by fastforce
next
  case (PEquality t1 t2)
  have h: "pcoh_Equality \<pi> S" using coh by (simp add: pcoherent_def)
  show ?case using h[unfolded pcoh_Equality_def, rule_format, of t1 t2] by fastforce
next
  case (PExtendEq \<alpha> x t)
  have h: "pcoh_ExtendEq \<pi> S" using coh by (simp add: pcoherent_def)
  show ?case using h[unfolded pcoh_ExtendEq_def, rule_format, of \<alpha> x t] PExtendEq.hyps by fastforce
next
  case (PFilterEq \<alpha> n t1 t2)
  have h: "pcoh_FilterEq \<pi> S" using coh by (simp add: pcoherent_def)
  show ?case using h[unfolded pcoh_FilterEq_def, rule_format, of \<alpha> n t1 t2] PFilterEq.hyps by fastforce
next
  case (PUnion \<alpha> \<beta>)
  have h: "pcoh_Union \<pi> S" using coh by (simp add: pcoherent_def)
  show ?case using h[unfolded pcoh_Union_def, rule_format, of \<alpha> \<beta>] PUnion.hyps by fastforce
next
  case (PJoin \<alpha> \<beta>)
  have h: "pcoh_Join \<pi> S" using coh by (simp add: pcoherent_def)
  show ?case using h[unfolded pcoh_Join_def, rule_format, of \<alpha> \<beta>] PJoin.hyps by fastforce
next
  case (PAntiJoin \<alpha> \<beta>)
  have h: "pcoh_AntiJoin \<pi> S" using coh by (simp add: pcoherent_def)
  show ?case using h[unfolded pcoh_AntiJoin_def, rule_format, of \<alpha> \<beta>] PAntiJoin.hyps by fastforce
next
  case (PExists \<alpha>)
  have h: "pcoh_Exists \<pi> S" using coh by (simp add: pcoherent_def)
  show ?case using h[unfolded pcoh_Exists_def, rule_format, of \<alpha>] PExists.hyps by fastforce
next
  case (PPrev I \<beta>)
  have h: "pcoh_Prev \<pi> S" using coh by (simp add: pcoherent_def)
  show ?case using h[unfolded pcoh_Prev_def, rule_format, of I \<beta>] PPrev.hyps by fastforce
next
  case (PNext I \<beta>)
  have h: "pcoh_Next \<pi> S" using coh by (simp add: pcoherent_def)
  show ?case using h[unfolded pcoh_Next_def, rule_format, of I \<beta>] PNext.hyps by fastforce
next
  case (PSince \<alpha> I \<beta>)
  have h: "pcoh_Since \<pi> S" using coh by (simp add: pcoherent_def)
  show ?case
  proof (rule subrelI)
    fix v i assume m: "(v, i) \<in> S (PSince \<alpha> I \<beta>)"
    have "(\<forall>j \<in> pnreach_past \<pi> I i. pcand_since \<pi> (S \<alpha>) (S \<beta>) v i j I \<alpha> \<beta>) \<or> pdec \<pi> v i (PSince \<alpha> I \<beta>)"
      using h m unfolding pcoh_Since_def by blast
    then show "(v, i) \<in> pfinest \<pi> (PSince \<alpha> I \<beta>)"
      using PSince.hyps pcand_since_mono by fastforce
  qed
next
  case (PUntil \<alpha> I \<beta>)
  have h: "pcoh_Until \<pi> S" using coh by (simp add: pcoherent_def)
  show ?case
  proof (rule subrelI)
    fix v i assume m: "(v, i) \<in> S (PUntil \<alpha> I \<beta>)"
    have "(\<forall>j \<in> pnreach \<pi> I i. pcand_until \<pi> (S \<alpha>) (S \<beta>) v i j I \<alpha> \<beta>) \<or> pdec \<pi> v i (PUntil \<alpha> I \<beta>)"
      using h m unfolding pcoh_Until_def by blast
    then show "(v, i) \<in> pfinest \<pi> (PUntil \<alpha> I \<beta>)"
      using PUntil.hyps pcand_until_mono by fastforce
  qed
next
  case (PNegSince \<alpha> I \<beta>)
  have h: "pcoh_NegSince \<pi> S" using coh by (simp add: pcoherent_def)
  show ?case
  proof (rule subrelI)
    fix v i assume m: "(v, i) \<in> S (PNegSince \<alpha> I \<beta>)"
    have "(\<forall>j \<in> pnreach_past \<pi> I i. pcand_negsince \<pi> (S \<alpha>) (S \<beta>) v i j I \<alpha> \<beta>) \<or> pdec \<pi> v i (PNegSince \<alpha> I \<beta>)"
      using h m unfolding pcoh_NegSince_def by blast
    then show "(v, i) \<in> pfinest \<pi> (PNegSince \<alpha> I \<beta>)"
      using PNegSince.hyps pcand_negsince_mono by fastforce
  qed
next
  case (PNegUntil \<alpha> I \<beta>)
  have h: "pcoh_NegUntil \<pi> S" using coh by (simp add: pcoherent_def)
  show ?case
  proof (rule subrelI)
    fix v i assume m: "(v, i) \<in> S (PNegUntil \<alpha> I \<beta>)"
    have "(\<forall>j \<in> pnreach \<pi> I i. pcand_neguntil \<pi> (S \<alpha>) (S \<beta>) v i j I \<alpha> \<beta>) \<or> pdec \<pi> v i (PNegUntil \<alpha> I \<beta>)"
      using h m unfolding pcoh_NegUntil_def by blast
    then show "(v, i) \<in> pfinest \<pi> (PNegUntil \<alpha> I \<beta>)"
      using PNegUntil.hyps pcand_neguntil_mono by fastforce
  qed
next
  case (POnce I \<beta>)
  have h: "pcoh_Once \<pi> S" using coh by (simp add: pcoherent_def)
  show ?case
  proof (rule subrelI)
    fix v i assume m: "(v, i) \<in> S (POnce I \<beta>)"
    have "(\<forall>j \<in> pnreach_past \<pi> I i. pcand_once \<pi> (S \<beta>) v i j I \<beta>) \<or> pdec \<pi> v i (POnce I \<beta>)"
      using h m unfolding pcoh_Once_def by blast
    then show "(v, i) \<in> pfinest \<pi> (POnce I \<beta>)"
      using POnce.hyps pcand_once_mono by fastforce
  qed
next
  case (PEventually I \<beta>)
  have h: "pcoh_Eventually \<pi> S" using coh by (simp add: pcoherent_def)
  show ?case
  proof (rule subrelI)
    fix v i assume m: "(v, i) \<in> S (PEventually I \<beta>)"
    have "(\<forall>j \<in> pnreach \<pi> I i. pcand_eventually \<pi> (S \<beta>) v i j I \<beta>) \<or> pdec \<pi> v i (PEventually I \<beta>)"
      using h m unfolding pcoh_Eventually_def by blast
    then show "(v, i) \<in> pfinest \<pi> (PEventually I \<beta>)"
      using PEventually.hyps pcand_eventually_mono by fastforce
  qed
qed

section \<open>The empty family, for every formula\<close>

text \<open>The data-decided escape @{const pdec} is the semantics under the empty family, and it
  implies the semantics under every family.  The semantics is not monotone in the family in
  general, because the family also occurs under the negation of @{const PAntiJoin} and of the
  negated windows; but the empty family closes every gate that reads it, so only positive
  occurrences remain.  Every completeness case with a @{const pdec} escape closes through this
  lemma.\<close>

lemma pdec_pmon: "pdec \<pi> v i \<alpha> \<Longrightarrow> pmon S \<pi> v i \<alpha>"
  unfolding pdec_def
proof (induct \<alpha> arbitrary: v i)
  case (PSince a I b)
  from PSince.prems obtain j where j: "j \<le> i" "pitest \<pi> i j I"
    and ob: "pmon (\<lambda>_. {}) \<pi> v j b" and oa: "\<forall>k \<in> {j <.. i}. pmon (\<lambda>_. {}) \<pi> v k a"
    by auto
  have "pmon S \<pi> v j b" by (rule PSince.hyps(2)[OF ob])
  moreover have "\<forall>k \<in> {j <.. i}. pmon S \<pi> v k a" using oa PSince.hyps(1) by blast
  ultimately show ?case using j by auto
next
  case (PUntil a I b)
  from PUntil.prems obtain j where j: "i \<le> j" "putest \<pi> i j I"
    and ob: "pmon (\<lambda>_. {}) \<pi> v j b" and oa: "\<forall>k \<in> {i ..< j}. pmon (\<lambda>_. {}) \<pi> v k a"
    by auto
  have "pmon S \<pi> v j b" by (rule PUntil.hyps(2)[OF ob])
  moreover have "\<forall>k \<in> {i ..< j}. pmon S \<pi> v k a" using oa PUntil.hyps(1) by blast
  ultimately show ?case using j by auto
next
  case (PNegSince a I b)
  from PNegSince.prems obtain j where j: "j \<le> i" "pitest \<pi> i j I"
    and ob: "pmon (\<lambda>_. {}) \<pi> v j b" and emp: "\<forall>k \<in> {j <.. i}. False"
    by auto
  have hb: "pmon S \<pi> v j b" by (rule PNegSince.hyps(2)[OF ob])
  have w: "\<forall>k \<in> {j <.. i}. (v, k) \<in> S a \<and> \<not> pmon S \<pi> v k a" using emp by blast
  show ?case unfolding pmon.simps using j hb w by blast
next
  case (PNegUntil a I b)
  from PNegUntil.prems obtain j where j: "i \<le> j" "putest \<pi> i j I"
    and ob: "pmon (\<lambda>_. {}) \<pi> v j b" and emp: "\<forall>k \<in> {i ..< j}. False"
    by auto
  have hb: "pmon S \<pi> v j b" by (rule PNegUntil.hyps(2)[OF ob])
  have w: "\<forall>k \<in> {i ..< j}. (v, k) \<in> S a \<and> \<not> pmon S \<pi> v k a" using emp by blast
  show ?case unfolding pmon.simps using j hb w by blast
next
  case (POnce I b)
  from POnce.prems obtain j where j: "j \<le> i" "pitest \<pi> i j I" and ob: "pmon (\<lambda>_. {}) \<pi> v j b"
    by auto
  have "pmon S \<pi> v j b" by (rule POnce.hyps[OF ob])
  thus ?case using j by auto
next
  case (PEventually I b)
  from PEventually.prems obtain j where j: "i \<le> j" "putest \<pi> i j I" and ob: "pmon (\<lambda>_. {}) \<pi> v j b"
    by auto
  have "pmon S \<pi> v j b" by (rule PEventually.hyps[OF ob])
  thus ?case using j by auto
qed (auto split: nat.splits)

section \<open>The predicate case (wave W1)\<close>

text \<open>Terms evaluate alike under a partial environment and a list environment that agree on
  their free variables.\<close>

lemma peval_trm_agree:
  "penv_agree (Formula.fv_trm t) m v \<Longrightarrow> eval_trm m t = Formula.eval_trm v t"
  by (induct t) (auto simp: penv_agree_def)

lemma penv_agree_PPred:
  assumes "penv_agree (FV_ptra (PPred r ts)) m v"
  shows "map (eval_trm m) ts = map (Formula.eval_trm v) ts"
proof (rule map_cong[OF refl])
  fix t assume t: "t \<in> set ts"
  have "Formula.fv_trm t \<subseteq> FV_ptra (PPred r ts)"
    using t by (auto simp del: fv_ptra_simps)
  thus "eval_trm m t = Formula.eval_trm v t"
    using assms by (intro peval_trm_agree) (auto simp: penv_agree_def)
qed

lemma psat_PPred: "psat \<sigma> v i (PPred r ts) \<longleftrightarrow> (r, map (Formula.eval_trm v) ts) \<in> \<Gamma> \<sigma> i"
  by (simp add: psat_def)

text \<open>Soundness: a fact present in the trace is present in every completion.  Completeness: at
  a settled pair the fact is either present, or settled, and then a completion has it only if
  the trace has it.\<close>

lemma psound_complete_PPred:
  assumes coh: "pcoherent \<pi> S" and emb: "pembed \<pi> \<sigma>"
  shows "(pmon S \<pi> m i (PPred r ts) \<longrightarrow> penv_agree (FV_ptra (PPred r ts)) m v \<longrightarrow> psat \<sigma> v i (PPred r ts)) \<and>
         ((m, i) \<in> S (PPred r ts) \<longrightarrow> penv_agree (FV_ptra (PPred r ts)) m v \<longrightarrow> psat \<sigma> v i (PPred r ts) \<longrightarrow>
            pmon S \<pi> m i (PPred r ts))"
proof (intro conjI impI)
  assume mon: "pmon S \<pi> m i (PPred r ts)" and ag: "penv_agree (FV_ptra (PPred r ts)) m v"
  have "(r, map (eval_trm m) ts) \<in> \<Gamma> \<sigma> i" using mon emb by (auto intro: p\<Gamma>_pembed)
  thus "psat \<sigma> v i (PPred r ts)" by (simp add: psat_PPred penv_agree_PPred[OF ag])
next
  assume s: "(m, i) \<in> S (PPred r ts)" and ag: "penv_agree (FV_ptra (PPred r ts)) m v"
    and sat: "psat \<sigma> v i (PPred r ts)"
  have g: "(r, map (eval_trm m) ts) \<in> \<Gamma> \<sigma> i"
    using sat by (simp add: psat_PPred penv_agree_PPred[OF ag])
  have "((r, map (eval_trm m) ts), i) \<in> psettled \<pi> \<or> (r, map (eval_trm m) ts) \<in> p\<Gamma> \<pi> i"
    using coh s unfolding pcoherent_def pcoh_Pred_def by blast
  thus "pmon S \<pi> m i (PPred r ts)"
    using psettled_pembed[OF _ g emb] by auto
qed

section \<open>The semantic theorems, stated on the growing fragment\<close>

text \<open>Soundness of every reported verdict and completeness at every settled pair, for every
  coherent family.  Stated for the fragment @{term "pfrag pdone"}, by induction on the formula:
  each wave adds its constructor to @{const pdone} and its case below; the cases of constructors
  outside @{const pdone} are closed by the fragment hypothesis.\<close>

theorem psound_complete:
  assumes coh: "pcoherent \<pi> S" and emb: "pembed \<pi> \<sigma>" and fr: "pfrag pdone \<alpha>"
  shows "(pmon S \<pi> m i \<alpha> \<longrightarrow> penv_agree (FV_ptra \<alpha>) m v \<longrightarrow> psat \<sigma> v i \<alpha>) \<and>
         ((m, i) \<in> S \<alpha> \<longrightarrow> penv_agree (FV_ptra \<alpha>) m v \<longrightarrow> psat \<sigma> v i \<alpha> \<longrightarrow> pmon S \<pi> m i \<alpha>)"
  using fr
proof (induct \<alpha> arbitrary: m i v)
  case (PPred r ts)
  show ?case by (rule psound_complete_PPred[OF coh emb])
qed (simp_all add: pdone_def)

text \<open>Verdict stability follows from soundness and completeness with no further case analysis,
  because a completion and an agreeing environment always exist.  It therefore extends to every
  fragment for which the theorem above is discharged.\<close>

lemma penv_agree_exists: "\<exists>v. penv_agree (set xs) m v"
proof -
  let ?n = "Suc (Max (insert 0 (set xs)))"
  have "\<forall>x \<in> set xs. x < ?n" by (simp add: le_imp_less_Suc)
  hence "penv_agree (set xs) m (map (\<lambda>x. the (m x)) [0 ..< ?n])"
    unfolding penv_agree_def by (simp del: upt_Suc)
  thus ?thesis by blast
qed

theorem pverdict_stable:
  assumes c1: "pcoherent \<pi> S" and c2: "pcoherent \<pi> S'"
    and s1: "(m, i) \<in> S \<alpha>" and s2: "(m, i) \<in> S' \<alpha>" and fr: "pfrag pdone \<alpha>"
  shows "pmon S \<pi> m i \<alpha> \<longleftrightarrow> pmon S' \<pi> m i \<alpha>"
proof -
  obtain \<sigma> where emb: "pembed \<pi> \<sigma>" using pembed_exists by blast
  obtain v where ag: "penv_agree (FV_ptra \<alpha>) m v" using penv_agree_exists by blast
  note a = psound_complete[OF c1 emb fr, of m i v] and b = psound_complete[OF c2 emb fr, of m i v]
  show ?thesis using a b s1 s2 ag by blast
qed

end
