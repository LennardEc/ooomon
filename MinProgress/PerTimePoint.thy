theory PerTimePoint
  imports Correctness
begin

section \<open>Families induced by time-points\<close>

text \<open>A map from formulas to sets of time-points induces a family that does not distinguish
  valuations.  The conditions below on the map mention time-points only, and they make the
  induced family coherent.\<close>

definition tp_settled :: "(tra \<Rightarrow> nat set) \<Rightarrow> event_data settled" where
  "tp_settled D \<alpha> = {(v, i). i \<in> D \<alpha>}"

definition tp_coherent ::
  "(Formula.name \<times> event_data list) rtrace \<Rightarrow> (tra \<Rightarrow> nat set) \<Rightarrow> bool" where
  "tp_coherent \<pi> D \<longleftrightarrow>
     (\<forall>r ts i. i \<in> D (Pred r ts) \<longrightarrow> tp_complete \<pi> i) \<and>
     (\<forall>t1 t2 i. i \<in> D (Equality t1 t2) \<longrightarrow> known \<pi> i) \<and>
     (\<forall>\<alpha> x t i. i \<in> D (ExtendEq \<alpha> x t) \<longrightarrow> i \<in> D \<alpha>) \<and>
     (\<forall>\<alpha> n a b i. i \<in> D (FilterEq \<alpha> n a b) \<longrightarrow> i \<in> D \<alpha>) \<and>
     (\<forall>\<alpha> \<beta> i. i \<in> D (tra.Union \<alpha> \<beta>) \<longrightarrow> i \<in> D \<alpha> \<and> i \<in> D \<beta>) \<and>
     (\<forall>\<alpha> \<beta> i. i \<in> D (Join \<alpha> \<beta>) \<longrightarrow> i \<in> D \<alpha> \<and> i \<in> D \<beta>) \<and>
     (\<forall>\<alpha> \<beta> i. i \<in> D (AntiJoin \<alpha> \<beta>) \<longrightarrow> i \<in> D \<alpha> \<and> i \<in> D \<beta>) \<and>
     (\<forall>\<alpha> i. i \<in> D (Exists \<alpha>) \<longrightarrow> i \<in> D \<alpha>) \<and>
     (\<forall>I \<beta> i. i \<in> D (Prev I \<beta>) \<longrightarrow>
        r\<tau> \<pi> i \<noteq> None \<and> (\<forall>j. i = Suc j \<longrightarrow> r\<tau> \<pi> j \<noteq> None \<and> j \<in> D \<beta>)) \<and>
     (\<forall>I \<beta> i. i \<in> D (Next I \<beta>) \<longrightarrow>
        r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> (Suc i) \<noteq> None \<and> Suc i \<in> D \<beta>) \<and>
     (\<forall>\<alpha> I \<beta> i. i \<in> D (Since \<alpha> I \<beta>) \<longrightarrow> r\<tau> \<pi> i \<noteq> None \<and>
        (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> j \<in> D \<beta> \<and>
           (\<forall>k \<in> {j <.. i}. k \<in> D \<alpha>))) \<and>
     (\<forall>\<alpha> I \<beta> i. i \<in> D (NegSince \<alpha> I \<beta>) \<longrightarrow> r\<tau> \<pi> i \<noteq> None \<and>
        (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> j \<in> D \<beta> \<and>
           (\<forall>k \<in> {j <.. i}. k \<in> D \<alpha>))) \<and>
     (\<forall>\<alpha> I \<beta> i. i \<in> D (Until \<alpha> I \<beta>) \<longrightarrow> r\<tau> \<pi> i \<noteq> None \<and>
        (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> j \<in> D \<beta> \<and>
           (\<forall>k \<in> {i ..< j}. k \<in> D \<alpha>))) \<and>
     (\<forall>\<alpha> I \<beta> i. i \<in> D (NegUntil \<alpha> I \<beta>) \<longrightarrow> r\<tau> \<pi> i \<noteq> None \<and>
        (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> j \<in> D \<beta> \<and>
           (\<forall>k \<in> {i ..< j}. k \<in> D \<alpha>)))"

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

section \<open>The decided set\<close>

text \<open>The decided set of a per-time-point trace is built from its decided time-points by recursion
  on the formula.  It meets the conditions above for the refined trace the per-time-point
  trace denotes, so the correctness theorem applies to the family it induces.\<close>

primrec compl_set ::
  "(Formula.name \<times> event_data list) ctrace \<Rightarrow> tra \<Rightarrow> nat set" where
  "compl_set \<pi> (Pred _ _) = cdset \<pi>"
| "compl_set \<pi> (Equality _ _) = cdset \<pi>"
| "compl_set \<pi> (ExtendEq \<alpha> _ _) = compl_set \<pi> \<alpha>"
| "compl_set \<pi> (FilterEq \<alpha> _ _ _) = compl_set \<pi> \<alpha>"
| "compl_set \<pi> (tra.Union \<alpha> \<beta>) = compl_set \<pi> \<alpha> \<inter> compl_set \<pi> \<beta>"
| "compl_set \<pi> (Join \<alpha> \<beta>) = compl_set \<pi> \<alpha> \<inter> compl_set \<pi> \<beta>"
| "compl_set \<pi> (AntiJoin \<alpha> \<beta>) = compl_set \<pi> \<alpha> \<inter> compl_set \<pi> \<beta>"
| "compl_set \<pi> (Exists \<alpha>) = compl_set \<pi> \<alpha>"
| "compl_set \<pi> (Prev _ \<beta>) =
     {i \<in> compl_set \<pi> \<beta>. i = 0 \<or> (i - 1) \<in> compl_set \<pi> \<beta>}"
| "compl_set \<pi> (Next _ \<beta>) =
     {i \<in> compl_set \<pi> \<beta>. Suc i \<in> compl_set \<pi> \<beta>}"
| "compl_set \<pi> (Since \<alpha> I \<beta>) =
     {i. i \<in> compl_set \<pi> \<alpha> \<union> compl_set \<pi> \<beta> \<and>
         (\<forall>j\<le>i. \<not> all_gaps (rt_of_ctrace \<pi>) i j (\<lambda>d. \<not> mem d I) \<longrightarrow>
            j \<in> compl_set \<pi> \<beta> \<and> (\<forall>k \<in> {j <.. i}. k \<in> compl_set \<pi> \<alpha>))}"
| "compl_set \<pi> (Until \<alpha> I \<beta>) =
     {i. i \<in> compl_set \<pi> \<alpha> \<union> compl_set \<pi> \<beta> \<and>
         (\<forall>j\<ge>i. \<not> all_gaps (rt_of_ctrace \<pi>) j i (\<lambda>d. \<not> mem d I) \<longrightarrow>
            j \<in> compl_set \<pi> \<beta> \<and> (\<forall>k \<in> {i ..< j}. k \<in> compl_set \<pi> \<alpha>))}"
| "compl_set \<pi> (NegSince \<alpha> I \<beta>) =
     {i. i \<in> compl_set \<pi> \<alpha> \<union> compl_set \<pi> \<beta> \<and>
         (\<forall>j\<le>i. \<not> all_gaps (rt_of_ctrace \<pi>) i j (\<lambda>d. \<not> mem d I) \<longrightarrow>
            j \<in> compl_set \<pi> \<beta> \<and> (\<forall>k \<in> {j <.. i}. k \<in> compl_set \<pi> \<alpha>))}"
| "compl_set \<pi> (NegUntil \<alpha> I \<beta>) =
     {i. i \<in> compl_set \<pi> \<alpha> \<union> compl_set \<pi> \<beta> \<and>
         (\<forall>j\<ge>i. \<not> all_gaps (rt_of_ctrace \<pi>) j i (\<lambda>d. \<not> mem d I) \<longrightarrow>
            j \<in> compl_set \<pi> \<beta> \<and> (\<forall>k \<in> {i ..< j}. k \<in> compl_set \<pi> \<alpha>))}"

lemma compl_set_cdset: "compl_set \<pi> \<phi> \<subseteq> cdset \<pi>"
  by (induction \<phi>) auto

lemma cdset_r\<tau>: "i \<in> cdset \<pi> \<Longrightarrow> r\<tau> (rt_of_ctrace \<pi>) i \<noteq> None"
  by (simp add: r\<tau>_rt_of_ctrace cdset_c\<tau>)

lemma cdset_known: "i \<in> cdset \<pi> \<Longrightarrow> known (rt_of_ctrace \<pi>) i"
  by (rule dated_known[OF cdset_r\<tau>])

lemma compl_set_c\<tau>:
  assumes "i \<in> compl_set \<pi> \<phi>"
  shows "r\<tau> (rt_of_ctrace \<pi>) i \<noteq> None"
proof -
  have "i \<in> cdset \<pi>" using assms compl_set_cdset by blast
  thus ?thesis by (simp add: r\<tau>_rt_of_ctrace cdset_c\<tau>)
qed

theorem compl_set_tp_coherent: "tp_coherent (rt_of_ctrace \<pi>) (compl_set \<pi>)"
  unfolding tp_coherent_def
proof (intro conjI allI impI)
  fix r ts i assume "i \<in> compl_set \<pi> (Pred r ts)"
  thus "tp_complete (rt_of_ctrace \<pi>) i" by (simp add: tp_complete_rt_of_ctrace)
qed (auto simp: nreach_past_def nreach_def
          dest: cdset_known compl_set_c\<tau> compl_set_cdset[THEN subsetD])

corollary compl_set_coherent_rt: "coherent_rt (rt_of_ctrace \<pi>) (tp_settled (compl_set \<pi>))"
  by (rule tp_coherent_coherent_rt[OF compl_set_tp_coherent])

corollary compl_set_sound:
  assumes "rembed (rt_of_ctrace \<pi>) \<sigma>"
      and "ooomon_rt (tp_settled (compl_set \<pi>)) (rt_of_ctrace \<pi>) v i \<alpha>"
    shows "ooosat \<sigma> v i \<alpha>"
  using assms(2) assms(1) compl_set_coherent_rt by (rule ooomon_rt_sound)

corollary compl_set_complete:
  assumes emb: "rembed (rt_of_ctrace \<pi>) \<sigma>" and d: "i \<in> compl_set \<pi> \<alpha>"
      and sat: "ooosat \<sigma> v i \<alpha>"
    shows "ooomon_rt (tp_settled (compl_set \<pi>)) (rt_of_ctrace \<pi>) v i \<alpha>"
proof -
  have s: "(v, i) \<in> tp_settled (compl_set \<pi>) \<alpha>" using d by (simp add: tp_settled_def)
  show ?thesis by (rule ooomon_rt_complete[OF sat s emb compl_set_coherent_rt])
qed

end
