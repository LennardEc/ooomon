theory Members
  imports Evaluator Watermark
begin

text \<open>The decided set of a per-time-point trace and the progress of VeriMon are existing members.
  Both meet the conditions on time-points, and every notion that meets them is grounded.  It is
  therefore valid, it settles only pairs S_ev settles, and every verdict under it is a verdict
  under S_ev.\<close>

section \<open>Notions induced by time-points\<close>

text \<open>A notion that meets the conditions on time-points reports only confirmed pairs, settles only
  pairs the evaluator decides, and reports every confirmed pair it settles.  The three statements
  are proved together, because the negated arguments of the semantics need the second and the
  third at the arguments.\<close>

theorem tp_coherent_eval_rt:
  assumes c: "tp_coherent \<pi> D"
  shows "(ooomon_rt (tp_settled D) \<pi> v i \<alpha> \<longrightarrow> eval_rt \<pi> v i \<alpha> = Confirmed) \<and>
         (i \<in> D \<alpha> \<longrightarrow> eval_rt \<pi> v i \<alpha> \<noteq> Open) \<and>
         (i \<in> D \<alpha> \<longrightarrow> eval_rt \<pi> v i \<alpha> = Confirmed \<longrightarrow> ooomon_rt (tp_settled D) \<pi> v i \<alpha>)"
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
  proof (induction \<alpha> arbitrary: v i)
    case (Pred r ts)
    show ?case
    proof (intro conjI impI)
      assume d: "i \<in> D (Pred r ts)"
      have "((r, map (Formula.eval_trm v) ts), i) \<in> rsettled \<pi>" using P[OF d] by blast
      thus "eval_rt \<pi> v i (Pred r ts) \<noteq> Open" by auto
    qed auto
  next
    case (Equality t1 t2)
    show ?case
    proof (intro conjI impI)
      assume d: "i \<in> D (Equality t1 t2)"
      have "known \<pi> i" using EQ[OF d] by blast
      thus "eval_rt \<pi> v i (Equality t1 t2) \<noteq> Open" by auto
    qed auto
  next
    case (ExtendEq \<alpha> x t)
    have Ma: "ooomon_rt (tp_settled D) \<pi> v i \<alpha> \<Longrightarrow> eval_rt \<pi> v i \<alpha> = Confirmed"
      using ExtendEq.IH by blast
    have Da: "i \<in> D \<alpha> \<Longrightarrow> eval_rt \<pi> v i \<alpha> \<noteq> Open" using ExtendEq.IH by blast
    have La: "i \<in> D \<alpha> \<Longrightarrow> eval_rt \<pi> v i \<alpha> = Confirmed \<Longrightarrow> ooomon_rt (tp_settled D) \<pi> v i \<alpha>"
      using ExtendEq.IH by blast
    show ?case
    proof (intro conjI impI)
      assume "ooomon_rt (tp_settled D) \<pi> v i (ExtendEq \<alpha> x t)"
      thus "eval_rt \<pi> v i (ExtendEq \<alpha> x t) = Confirmed" using Ma by simp
    next
      assume d: "i \<in> D (ExtendEq \<alpha> x t)"
      have "eval_rt \<pi> v i \<alpha> \<noteq> Open" using Da XE[OF d] by blast
      thus "eval_rt \<pi> v i (ExtendEq \<alpha> x t) \<noteq> Open" by auto
    next
      assume d: "i \<in> D (ExtendEq \<alpha> x t)" and k: "eval_rt \<pi> v i (ExtendEq \<alpha> x t) = Confirmed"
      have da: "i \<in> D \<alpha>" using XE[OF d] by blast
      show "ooomon_rt (tp_settled D) \<pi> v i (ExtendEq \<alpha> x t)"
        using k La[OF da] by (auto split: if_splits)
    qed
  next
    case (FilterEq \<alpha> n t1 t2)
    have Ma: "ooomon_rt (tp_settled D) \<pi> v i \<alpha> \<Longrightarrow> eval_rt \<pi> v i \<alpha> = Confirmed"
      using FilterEq.IH by blast
    have Da: "i \<in> D \<alpha> \<Longrightarrow> eval_rt \<pi> v i \<alpha> \<noteq> Open" using FilterEq.IH by blast
    have La: "i \<in> D \<alpha> \<Longrightarrow> eval_rt \<pi> v i \<alpha> = Confirmed \<Longrightarrow> ooomon_rt (tp_settled D) \<pi> v i \<alpha>"
      using FilterEq.IH by blast
    show ?case
    proof (intro conjI impI)
      assume "ooomon_rt (tp_settled D) \<pi> v i (FilterEq \<alpha> n t1 t2)"
      thus "eval_rt \<pi> v i (FilterEq \<alpha> n t1 t2) = Confirmed" using Ma by simp
    next
      assume d: "i \<in> D (FilterEq \<alpha> n t1 t2)"
      have "eval_rt \<pi> v i \<alpha> \<noteq> Open" using Da FE[OF d] by blast
      thus "eval_rt \<pi> v i (FilterEq \<alpha> n t1 t2) \<noteq> Open" by auto
    next
      assume d: "i \<in> D (FilterEq \<alpha> n t1 t2)"
        and k: "eval_rt \<pi> v i (FilterEq \<alpha> n t1 t2) = Confirmed"
      have da: "i \<in> D \<alpha>" using FE[OF d] by blast
      show "ooomon_rt (tp_settled D) \<pi> v i (FilterEq \<alpha> n t1 t2)"
        using k La[OF da] by (auto split: if_splits)
    qed
  next
    case (Union \<alpha> \<beta>)
    have Ma: "ooomon_rt (tp_settled D) \<pi> v i \<alpha> \<Longrightarrow> eval_rt \<pi> v i \<alpha> = Confirmed"
      using Union.IH(1) by blast
    have Da: "i \<in> D \<alpha> \<Longrightarrow> eval_rt \<pi> v i \<alpha> \<noteq> Open" using Union.IH(1) by blast
    have La: "i \<in> D \<alpha> \<Longrightarrow> eval_rt \<pi> v i \<alpha> = Confirmed \<Longrightarrow> ooomon_rt (tp_settled D) \<pi> v i \<alpha>"
      using Union.IH(1) by blast
    have Mb: "ooomon_rt (tp_settled D) \<pi> v i \<beta> \<Longrightarrow> eval_rt \<pi> v i \<beta> = Confirmed"
      using Union.IH(2) by blast
    have Db: "i \<in> D \<beta> \<Longrightarrow> eval_rt \<pi> v i \<beta> \<noteq> Open" using Union.IH(2) by blast
    have Lb: "i \<in> D \<beta> \<Longrightarrow> eval_rt \<pi> v i \<beta> = Confirmed \<Longrightarrow> ooomon_rt (tp_settled D) \<pi> v i \<beta>"
      using Union.IH(2) by blast
    show ?case
    proof (intro conjI impI)
      assume "ooomon_rt (tp_settled D) \<pi> v i (tra.Union \<alpha> \<beta>)"
      thus "eval_rt \<pi> v i (tra.Union \<alpha> \<beta>) = Confirmed" using Ma Mb by auto
    next
      assume d: "i \<in> D (tra.Union \<alpha> \<beta>)"
      have "eval_rt \<pi> v i \<alpha> \<noteq> Open" and "eval_rt \<pi> v i \<beta> \<noteq> Open" using UN[OF d] Da Db by blast+
      thus "eval_rt \<pi> v i (tra.Union \<alpha> \<beta>) \<noteq> Open" by (auto simp: value3_not_Open)
    next
      assume d: "i \<in> D (tra.Union \<alpha> \<beta>)" and k: "eval_rt \<pi> v i (tra.Union \<alpha> \<beta>) = Confirmed"
      have "eval_rt \<pi> v i \<alpha> = Confirmed \<or> eval_rt \<pi> v i \<beta> = Confirmed" using k by simp
      thus "ooomon_rt (tp_settled D) \<pi> v i (tra.Union \<alpha> \<beta>)" using UN[OF d] La Lb by auto
    qed
  next
    case (Join \<alpha> \<beta>)
    have Ma: "ooomon_rt (tp_settled D) \<pi> v i \<alpha> \<Longrightarrow> eval_rt \<pi> v i \<alpha> = Confirmed"
      using Join.IH(1) by blast
    have Da: "i \<in> D \<alpha> \<Longrightarrow> eval_rt \<pi> v i \<alpha> \<noteq> Open" using Join.IH(1) by blast
    have La: "i \<in> D \<alpha> \<Longrightarrow> eval_rt \<pi> v i \<alpha> = Confirmed \<Longrightarrow> ooomon_rt (tp_settled D) \<pi> v i \<alpha>"
      using Join.IH(1) by blast
    have Mb: "ooomon_rt (tp_settled D) \<pi> v i \<beta> \<Longrightarrow> eval_rt \<pi> v i \<beta> = Confirmed"
      using Join.IH(2) by blast
    have Db: "i \<in> D \<beta> \<Longrightarrow> eval_rt \<pi> v i \<beta> \<noteq> Open" using Join.IH(2) by blast
    have Lb: "i \<in> D \<beta> \<Longrightarrow> eval_rt \<pi> v i \<beta> = Confirmed \<Longrightarrow> ooomon_rt (tp_settled D) \<pi> v i \<beta>"
      using Join.IH(2) by blast
    show ?case
    proof (intro conjI impI)
      assume "ooomon_rt (tp_settled D) \<pi> v i (Join \<alpha> \<beta>)"
      thus "eval_rt \<pi> v i (Join \<alpha> \<beta>) = Confirmed" using Ma Mb by simp
    next
      assume d: "i \<in> D (Join \<alpha> \<beta>)"
      have "eval_rt \<pi> v i \<alpha> \<noteq> Open" and "eval_rt \<pi> v i \<beta> \<noteq> Open" using JO[OF d] Da Db by blast+
      thus "eval_rt \<pi> v i (Join \<alpha> \<beta>) \<noteq> Open" by (auto simp: value3_not_Open)
    next
      assume d: "i \<in> D (Join \<alpha> \<beta>)" and k: "eval_rt \<pi> v i (Join \<alpha> \<beta>) = Confirmed"
      have "eval_rt \<pi> v i \<alpha> = Confirmed" and "eval_rt \<pi> v i \<beta> = Confirmed" using k by simp_all
      thus "ooomon_rt (tp_settled D) \<pi> v i (Join \<alpha> \<beta>)" using JO[OF d] La Lb by auto
    qed
  next
    case (AntiJoin \<alpha> \<beta>)
    have Ma: "ooomon_rt (tp_settled D) \<pi> v i \<alpha> \<Longrightarrow> eval_rt \<pi> v i \<alpha> = Confirmed"
      using AntiJoin.IH(1) by blast
    have Da: "i \<in> D \<alpha> \<Longrightarrow> eval_rt \<pi> v i \<alpha> \<noteq> Open" using AntiJoin.IH(1) by blast
    have La: "i \<in> D \<alpha> \<Longrightarrow> eval_rt \<pi> v i \<alpha> = Confirmed \<Longrightarrow> ooomon_rt (tp_settled D) \<pi> v i \<alpha>"
      using AntiJoin.IH(1) by blast
    have Mb: "ooomon_rt (tp_settled D) \<pi> v i \<beta> \<Longrightarrow> eval_rt \<pi> v i \<beta> = Confirmed"
      using AntiJoin.IH(2) by blast
    have Db: "i \<in> D \<beta> \<Longrightarrow> eval_rt \<pi> v i \<beta> \<noteq> Open" using AntiJoin.IH(2) by blast
    have Lb: "i \<in> D \<beta> \<Longrightarrow> eval_rt \<pi> v i \<beta> = Confirmed \<Longrightarrow> ooomon_rt (tp_settled D) \<pi> v i \<beta>"
      using AntiJoin.IH(2) by blast
    show ?case
    proof (intro conjI impI)
      assume "ooomon_rt (tp_settled D) \<pi> v i (AntiJoin \<alpha> \<beta>)"
      hence ma: "ooomon_rt (tp_settled D) \<pi> v i \<alpha>" and nm: "\<not> ooomon_rt (tp_settled D) \<pi> v i \<beta>"
        and sb: "i \<in> D \<beta>" by simp_all
      have "eval_rt \<pi> v i \<alpha> = Confirmed" by (rule Ma[OF ma])
      moreover have "eval_rt \<pi> v i \<beta> = Refuted"
      proof (rule value3_Refuted)
        show "eval_rt \<pi> v i \<beta> \<noteq> Open" by (rule Db[OF sb])
        show "eval_rt \<pi> v i \<beta> \<noteq> Confirmed" using Lb[OF sb] nm by blast
      qed
      ultimately show "eval_rt \<pi> v i (AntiJoin \<alpha> \<beta>) = Confirmed" by simp
    next
      assume d: "i \<in> D (AntiJoin \<alpha> \<beta>)"
      have "eval_rt \<pi> v i \<alpha> \<noteq> Open" and "eval_rt \<pi> v i \<beta> \<noteq> Open" using AJ[OF d] Da Db by blast+
      thus "eval_rt \<pi> v i (AntiJoin \<alpha> \<beta>) \<noteq> Open" by (auto simp: value3_not_Open)
    next
      assume d: "i \<in> D (AntiJoin \<alpha> \<beta>)" and k: "eval_rt \<pi> v i (AntiJoin \<alpha> \<beta>) = Confirmed"
      have ka: "eval_rt \<pi> v i \<alpha> = Confirmed" and kb: "eval_rt \<pi> v i \<beta> = Refuted" using k by simp_all
      have da: "i \<in> D \<alpha>" and db: "i \<in> D \<beta>" using AJ[OF d] by blast+
      have "ooomon_rt (tp_settled D) \<pi> v i \<alpha>" by (rule La[OF da ka])
      moreover have "\<not> ooomon_rt (tp_settled D) \<pi> v i \<beta>"
      proof
        assume "ooomon_rt (tp_settled D) \<pi> v i \<beta>"
        hence "eval_rt \<pi> v i \<beta> = Confirmed" by (rule Mb)
        thus False using kb by simp
      qed
      ultimately show "ooomon_rt (tp_settled D) \<pi> v i (AntiJoin \<alpha> \<beta>)" using db by simp
    qed
  next
    case (Exists \<alpha>)
    have M: "\<And>z. ooomon_rt (tp_settled D) \<pi> (z # v) i \<alpha> \<Longrightarrow> eval_rt \<pi> (z # v) i \<alpha> = Confirmed"
      using Exists.IH by blast
    have Dz: "\<And>z. i \<in> D \<alpha> \<Longrightarrow> eval_rt \<pi> (z # v) i \<alpha> \<noteq> Open" using Exists.IH by blast
    have L: "\<And>z. i \<in> D \<alpha> \<Longrightarrow> eval_rt \<pi> (z # v) i \<alpha> = Confirmed \<Longrightarrow>
               ooomon_rt (tp_settled D) \<pi> (z # v) i \<alpha>"
      using Exists.IH by blast
    show ?case
    proof (intro conjI impI)
      assume "ooomon_rt (tp_settled D) \<pi> v i (Exists \<alpha>)"
      thus "eval_rt \<pi> v i (Exists \<alpha>) = Confirmed" using M by auto
    next
      assume d: "i \<in> D (Exists \<alpha>)"
      have da: "i \<in> D \<alpha>" using EXI[OF d] by blast
      show "eval_rt \<pi> v i (Exists \<alpha>) \<noteq> Open"
      proof (cases "\<exists>z. eval_rt \<pi> (z # v) i \<alpha> = Confirmed")
        case True thus ?thesis by simp
      next
        case False
        have "\<forall>z. eval_rt \<pi> (z # v) i \<alpha> = Refuted"
        proof
          fix z
          show "eval_rt \<pi> (z # v) i \<alpha> = Refuted"
          proof (rule value3_Refuted)
            show "eval_rt \<pi> (z # v) i \<alpha> \<noteq> Open" by (rule Dz[OF da])
            show "eval_rt \<pi> (z # v) i \<alpha> \<noteq> Confirmed" using False by blast
          qed
        qed
        thus ?thesis by simp
      qed
    next
      assume d: "i \<in> D (Exists \<alpha>)" and k: "eval_rt \<pi> v i (Exists \<alpha>) = Confirmed"
      have da: "i \<in> D \<alpha>" using EXI[OF d] by blast
      from k obtain z where "eval_rt \<pi> (z # v) i \<alpha> = Confirmed" by auto
      hence "ooomon_rt (tp_settled D) \<pi> (z # v) i \<alpha>" by (rule L[OF da])
      thus "ooomon_rt (tp_settled D) \<pi> v i (Exists \<alpha>)" by auto
    qed
  next
    case (Next I \<beta>)
    have Mb: "\<And>v i. ooomon_rt (tp_settled D) \<pi> v i \<beta> \<Longrightarrow> eval_rt \<pi> v i \<beta> = Confirmed"
      using Next.IH by blast
    have Db: "\<And>v i. i \<in> D \<beta> \<Longrightarrow> eval_rt \<pi> v i \<beta> \<noteq> Open" using Next.IH by blast
    have Lb: "\<And>v i. i \<in> D \<beta> \<Longrightarrow> eval_rt \<pi> v i \<beta> = Confirmed \<Longrightarrow>
                ooomon_rt (tp_settled D) \<pi> v i \<beta>"
      using Next.IH by blast
    show ?case
    proof (intro conjI impI)
      assume "ooomon_rt (tp_settled D) \<pi> v i (Next I \<beta>)"
      hence fb: "fbox \<pi> I i (Suc i)" and mb: "ooomon_rt (tp_settled D) \<pi> v (Suc i) \<beta>"
        unfolding ooomon_rt_Next_box by blast+
      show "eval_rt \<pi> v i (Next I \<beta>) = Confirmed" unfolding eval_rt_Next_C using fb Mb[OF mb] by blast
    next
      assume d: "i \<in> D (Next I \<beta>)"
      have fwd: "r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> (Suc i) \<noteq> None \<and> Suc i \<in> D \<beta>" using NX[OF d] by blast
      obtain a where a: "r\<tau> \<pi> i = Some a" using fwd by auto
      obtain b where b: "r\<tau> \<pi> (Suc i) = Some b" using fwd by auto
      have fb: "fbox \<pi> I i (Suc i) \<longleftrightarrow> mem (b - a) I" by (rule fbox_dated[OF a b])
      have nr: "Suc i \<in> nreach \<pi> I i \<longleftrightarrow> mem (b - a) I" by (rule nreach_dated[OF a b]) simp
      have "eval_rt \<pi> v (Suc i) \<beta> \<noteq> Open" using Db fwd by blast
      thus "eval_rt \<pi> v i (Next I \<beta>) \<noteq> Open" using fb nr by (auto simp: value3_not_Open)
    next
      assume d: "i \<in> D (Next I \<beta>)" and k: "eval_rt \<pi> v i (Next I \<beta>) = Confirmed"
      from k[unfolded eval_rt_Next_C] have fb: "fbox \<pi> I i (Suc i)"
        and kb: "eval_rt \<pi> v (Suc i) \<beta> = Confirmed" by blast+
      have "Suc i \<in> D \<beta>" using NX[OF d] by blast
      hence "ooomon_rt (tp_settled D) \<pi> v (Suc i) \<beta>" using Lb kb by blast
      thus "ooomon_rt (tp_settled D) \<pi> v i (Next I \<beta>)" unfolding ooomon_rt_Next_box using fb by blast
    qed
  next
    case (Prev I \<beta>)
    have Mb: "\<And>v i. ooomon_rt (tp_settled D) \<pi> v i \<beta> \<Longrightarrow> eval_rt \<pi> v i \<beta> = Confirmed"
      using Prev.IH by blast
    have Db: "\<And>v i. i \<in> D \<beta> \<Longrightarrow> eval_rt \<pi> v i \<beta> \<noteq> Open" using Prev.IH by blast
    have Lb: "\<And>v i. i \<in> D \<beta> \<Longrightarrow> eval_rt \<pi> v i \<beta> = Confirmed \<Longrightarrow>
                ooomon_rt (tp_settled D) \<pi> v i \<beta>"
      using Prev.IH by blast
    show ?case
    proof (intro conjI impI)
      assume "ooomon_rt (tp_settled D) \<pi> v i (Prev I \<beta>)"
      then obtain j where ij: "i = Suc j" and pb: "pbox \<pi> I i j"
        and mb: "ooomon_rt (tp_settled D) \<pi> v j \<beta>" unfolding ooomon_rt_Prev_box by blast
      show "eval_rt \<pi> v i (Prev I \<beta>) = Confirmed" unfolding eval_rt_Prev_C using ij pb Mb[OF mb] by blast
    next
      assume d: "i \<in> D (Prev I \<beta>)"
      have fwd: "r\<tau> \<pi> i \<noteq> None \<and> (\<forall>j. i = Suc j \<longrightarrow> r\<tau> \<pi> j \<noteq> None \<and> j \<in> D \<beta>)"
        using PV[OF d] by blast
      show "eval_rt \<pi> v i (Prev I \<beta>) \<noteq> Open"
      proof (cases i)
        case 0 thus ?thesis by simp
      next
        case (Suc j)
        obtain a where a: "r\<tau> \<pi> i = Some a" using fwd by auto
        obtain b where b: "r\<tau> \<pi> j = Some b" using fwd Suc by auto
        have pb: "pbox \<pi> I i j \<longleftrightarrow> mem (a - b) I" by (rule pbox_dated[OF a b])
        have nr: "j \<in> nreach_past \<pi> I i \<longleftrightarrow> mem (a - b) I"
          by (rule nreach_past_dated[OF a b]) (simp add: Suc)
        have "eval_rt \<pi> v j \<beta> \<noteq> Open" using Db fwd Suc by blast
        thus ?thesis using pb nr Suc by (auto simp: value3_not_Open)
      qed
    next
      assume d: "i \<in> D (Prev I \<beta>)" and k: "eval_rt \<pi> v i (Prev I \<beta>) = Confirmed"
      from k[unfolded eval_rt_Prev_C] obtain j where ij: "i = Suc j" and pb: "pbox \<pi> I i j"
        and kb: "eval_rt \<pi> v j \<beta> = Confirmed" by blast
      have "j \<in> D \<beta>" using PV[OF d] ij by blast
      hence "ooomon_rt (tp_settled D) \<pi> v j \<beta>" using Lb kb by blast
      thus "ooomon_rt (tp_settled D) \<pi> v i (Prev I \<beta>)" unfolding ooomon_rt_Prev_box using ij pb by blast
    qed
  next
    case (Since \<alpha> I \<beta>)
    have Ma: "\<And>v i. ooomon_rt (tp_settled D) \<pi> v i \<alpha> \<Longrightarrow> eval_rt \<pi> v i \<alpha> = Confirmed"
      using Since.IH(1) by blast
    have Da: "\<And>v i. i \<in> D \<alpha> \<Longrightarrow> eval_rt \<pi> v i \<alpha> \<noteq> Open" using Since.IH(1) by blast
    have La: "\<And>v i. i \<in> D \<alpha> \<Longrightarrow> eval_rt \<pi> v i \<alpha> = Confirmed \<Longrightarrow>
                ooomon_rt (tp_settled D) \<pi> v i \<alpha>"
      using Since.IH(1) by blast
    have Mb: "\<And>v i. ooomon_rt (tp_settled D) \<pi> v i \<beta> \<Longrightarrow> eval_rt \<pi> v i \<beta> = Confirmed"
      using Since.IH(2) by blast
    have Db: "\<And>v i. i \<in> D \<beta> \<Longrightarrow> eval_rt \<pi> v i \<beta> \<noteq> Open" using Since.IH(2) by blast
    have Lb: "\<And>v i. i \<in> D \<beta> \<Longrightarrow> eval_rt \<pi> v i \<beta> = Confirmed \<Longrightarrow>
                ooomon_rt (tp_settled D) \<pi> v i \<beta>"
      using Since.IH(2) by blast
    show ?case
    proof (intro conjI impI)
      assume "ooomon_rt (tp_settled D) \<pi> v i (Since \<alpha> I \<beta>)"
      then obtain j where ji: "j \<le> i" and pb: "pbox \<pi> I i j"
        and mb: "ooomon_rt (tp_settled D) \<pi> v j \<beta>"
        and ma: "\<forall>k \<in> {j<..i}. ooomon_rt (tp_settled D) \<pi> v k \<alpha>"
        unfolding ooomon_rt_Since_box by blast
      show "eval_rt \<pi> v i (Since \<alpha> I \<beta>) = Confirmed"
        unfolding eval_rt_Since_C using ji pb Mb[OF mb] ma Ma by blast
    next
      assume d: "i \<in> D (Since \<alpha> I \<beta>)"
      have fwd: "r\<tau> \<pi> i \<noteq> None \<and> (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> j \<in> D \<beta> \<and>
                   (\<forall>k \<in> {j<..i}. k \<in> D \<alpha>))"
        using SI[OF d] by blast
      obtain a where a: "r\<tau> \<pi> i = Some a" using fwd by auto
      show "eval_rt \<pi> v i (Since \<alpha> I \<beta>) \<noteq> Open"
      proof (cases "\<exists>j\<le>i. pbox \<pi> I i j \<and> eval_rt \<pi> v j \<beta> = Confirmed \<and>
                      (\<forall>k \<in> {j<..i}. eval_rt \<pi> v k \<alpha> = Confirmed)")
        case True thus ?thesis unfolding eval_rt_Since_decided by blast
      next
        case nc: False
        have "\<forall>j \<in> nreach_past \<pi> I i. eval_rt \<pi> v j \<beta> = Refuted \<or>
                (\<exists>k \<in> {j<..i}. eval_rt \<pi> v k \<alpha> = Refuted)"
        proof
          fix j assume jr: "j \<in> nreach_past \<pi> I i"
          have ji: "j \<le> i" using jr by (simp add: nreach_past_def)
          obtain b where b: "r\<tau> \<pi> j = Some b" using fwd jr by auto
          have pb: "pbox \<pi> I i j"
            using jr unfolding nreach_past_dated[OF a b ji] pbox_dated[OF a b] .
          have sb: "j \<in> D \<beta>" and sa: "\<forall>k \<in> {j<..i}. k \<in> D \<alpha>" using fwd jr by auto
          show "eval_rt \<pi> v j \<beta> = Refuted \<or> (\<exists>k \<in> {j<..i}. eval_rt \<pi> v k \<alpha> = Refuted)"
          proof (rule ccontr)
            assume "\<not> (eval_rt \<pi> v j \<beta> = Refuted \<or> (\<exists>k \<in> {j<..i}. eval_rt \<pi> v k \<alpha> = Refuted))"
            hence nb: "eval_rt \<pi> v j \<beta> \<noteq> Refuted"
              and na: "\<forall>k \<in> {j<..i}. eval_rt \<pi> v k \<alpha> \<noteq> Refuted" by auto
            have "eval_rt \<pi> v j \<beta> = Confirmed" by (rule value3_Confirmed[OF Db[OF sb] nb])
            moreover have "\<forall>k \<in> {j<..i}. eval_rt \<pi> v k \<alpha> = Confirmed"
            proof
              fix k assume kk: "k \<in> {j<..i}"
              have "eval_rt \<pi> v k \<alpha> \<noteq> Open" using Da sa kk by blast
              moreover have "eval_rt \<pi> v k \<alpha> \<noteq> Refuted" using na kk by blast
              ultimately show "eval_rt \<pi> v k \<alpha> = Confirmed" by (rule value3_Confirmed)
            qed
            ultimately show False using nc ji pb by blast
          qed
        qed
        thus ?thesis unfolding eval_rt_Since_decided by blast
      qed
    next
      assume d: "i \<in> D (Since \<alpha> I \<beta>)" and k: "eval_rt \<pi> v i (Since \<alpha> I \<beta>) = Confirmed"
      from k[unfolded eval_rt_Since_C] obtain j where ji: "j \<le> i" and pb: "pbox \<pi> I i j"
        and kb: "eval_rt \<pi> v j \<beta> = Confirmed" and ka: "\<forall>k \<in> {j<..i}. eval_rt \<pi> v k \<alpha> = Confirmed"
        by blast
      have fwd: "\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> j \<in> D \<beta> \<and> (\<forall>k \<in> {j<..i}. k \<in> D \<alpha>)"
        using SI[OF d] by blast
      have jr: "j \<in> nreach_past \<pi> I i" by (rule pbox_nreach_past[OF pb ji])
      have "ooomon_rt (tp_settled D) \<pi> v j \<beta>" using Lb fwd jr kb by blast
      moreover have "\<forall>k \<in> {j<..i}. ooomon_rt (tp_settled D) \<pi> v k \<alpha>" using La fwd jr ka by blast
      ultimately show "ooomon_rt (tp_settled D) \<pi> v i (Since \<alpha> I \<beta>)"
        unfolding ooomon_rt_Since_box using ji pb by blast
    qed
  next
    case (Until \<alpha> I \<beta>)
    have Ma: "\<And>v i. ooomon_rt (tp_settled D) \<pi> v i \<alpha> \<Longrightarrow> eval_rt \<pi> v i \<alpha> = Confirmed"
      using Until.IH(1) by blast
    have Da: "\<And>v i. i \<in> D \<alpha> \<Longrightarrow> eval_rt \<pi> v i \<alpha> \<noteq> Open" using Until.IH(1) by blast
    have La: "\<And>v i. i \<in> D \<alpha> \<Longrightarrow> eval_rt \<pi> v i \<alpha> = Confirmed \<Longrightarrow>
                ooomon_rt (tp_settled D) \<pi> v i \<alpha>"
      using Until.IH(1) by blast
    have Mb: "\<And>v i. ooomon_rt (tp_settled D) \<pi> v i \<beta> \<Longrightarrow> eval_rt \<pi> v i \<beta> = Confirmed"
      using Until.IH(2) by blast
    have Db: "\<And>v i. i \<in> D \<beta> \<Longrightarrow> eval_rt \<pi> v i \<beta> \<noteq> Open" using Until.IH(2) by blast
    have Lb: "\<And>v i. i \<in> D \<beta> \<Longrightarrow> eval_rt \<pi> v i \<beta> = Confirmed \<Longrightarrow>
                ooomon_rt (tp_settled D) \<pi> v i \<beta>"
      using Until.IH(2) by blast
    show ?case
    proof (intro conjI impI)
      assume "ooomon_rt (tp_settled D) \<pi> v i (Until \<alpha> I \<beta>)"
      then obtain j where ij: "i \<le> j" and fb: "fbox \<pi> I i j"
        and mb: "ooomon_rt (tp_settled D) \<pi> v j \<beta>"
        and ma: "\<forall>k \<in> {i..<j}. ooomon_rt (tp_settled D) \<pi> v k \<alpha>"
        unfolding ooomon_rt_Until_box by blast
      show "eval_rt \<pi> v i (Until \<alpha> I \<beta>) = Confirmed"
        unfolding eval_rt_Until_C using ij fb Mb[OF mb] ma Ma by blast
    next
      assume d: "i \<in> D (Until \<alpha> I \<beta>)"
      have fwd: "r\<tau> \<pi> i \<noteq> None \<and> (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> j \<in> D \<beta> \<and>
                   (\<forall>k \<in> {i..<j}. k \<in> D \<alpha>))"
        using UT[OF d] by blast
      obtain a where a: "r\<tau> \<pi> i = Some a" using fwd by auto
      show "eval_rt \<pi> v i (Until \<alpha> I \<beta>) \<noteq> Open"
      proof (cases "\<exists>j\<ge>i. fbox \<pi> I i j \<and> eval_rt \<pi> v j \<beta> = Confirmed \<and>
                      (\<forall>k \<in> {i..<j}. eval_rt \<pi> v k \<alpha> = Confirmed)")
        case True thus ?thesis unfolding eval_rt_Until_decided by blast
      next
        case nc: False
        have "\<forall>j \<in> nreach \<pi> I i. eval_rt \<pi> v j \<beta> = Refuted \<or>
                (\<exists>k \<in> {i..<j}. eval_rt \<pi> v k \<alpha> = Refuted)"
        proof
          fix j assume jr: "j \<in> nreach \<pi> I i"
          have ij: "i \<le> j" using jr by (simp add: nreach_def)
          obtain b where b: "r\<tau> \<pi> j = Some b" using fwd jr by auto
          have fb: "fbox \<pi> I i j"
            using jr unfolding nreach_dated[OF a b ij] fbox_dated[OF a b] .
          have sb: "j \<in> D \<beta>" and sa: "\<forall>k \<in> {i..<j}. k \<in> D \<alpha>" using fwd jr by auto
          show "eval_rt \<pi> v j \<beta> = Refuted \<or> (\<exists>k \<in> {i..<j}. eval_rt \<pi> v k \<alpha> = Refuted)"
          proof (rule ccontr)
            assume "\<not> (eval_rt \<pi> v j \<beta> = Refuted \<or> (\<exists>k \<in> {i..<j}. eval_rt \<pi> v k \<alpha> = Refuted))"
            hence nb: "eval_rt \<pi> v j \<beta> \<noteq> Refuted"
              and na: "\<forall>k \<in> {i..<j}. eval_rt \<pi> v k \<alpha> \<noteq> Refuted" by auto
            have "eval_rt \<pi> v j \<beta> = Confirmed" by (rule value3_Confirmed[OF Db[OF sb] nb])
            moreover have "\<forall>k \<in> {i..<j}. eval_rt \<pi> v k \<alpha> = Confirmed"
            proof
              fix k assume kk: "k \<in> {i..<j}"
              have "eval_rt \<pi> v k \<alpha> \<noteq> Open" using Da sa kk by blast
              moreover have "eval_rt \<pi> v k \<alpha> \<noteq> Refuted" using na kk by blast
              ultimately show "eval_rt \<pi> v k \<alpha> = Confirmed" by (rule value3_Confirmed)
            qed
            ultimately show False using nc ij fb by blast
          qed
        qed
        thus ?thesis unfolding eval_rt_Until_decided by blast
      qed
    next
      assume d: "i \<in> D (Until \<alpha> I \<beta>)" and k: "eval_rt \<pi> v i (Until \<alpha> I \<beta>) = Confirmed"
      from k[unfolded eval_rt_Until_C] obtain j where ij: "i \<le> j" and fb: "fbox \<pi> I i j"
        and kb: "eval_rt \<pi> v j \<beta> = Confirmed" and ka: "\<forall>k \<in> {i..<j}. eval_rt \<pi> v k \<alpha> = Confirmed"
        by blast
      have fwd: "\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> j \<in> D \<beta> \<and> (\<forall>k \<in> {i..<j}. k \<in> D \<alpha>)"
        using UT[OF d] by blast
      have jr: "j \<in> nreach \<pi> I i" by (rule fbox_nreach[OF fb ij])
      have "ooomon_rt (tp_settled D) \<pi> v j \<beta>" using Lb fwd jr kb by blast
      moreover have "\<forall>k \<in> {i..<j}. ooomon_rt (tp_settled D) \<pi> v k \<alpha>" using La fwd jr ka by blast
      ultimately show "ooomon_rt (tp_settled D) \<pi> v i (Until \<alpha> I \<beta>)"
        unfolding ooomon_rt_Until_box using ij fb by blast
    qed
  next
    case (NegSince \<alpha> I \<beta>)
    have Ma: "\<And>v i. ooomon_rt (tp_settled D) \<pi> v i \<alpha> \<Longrightarrow> eval_rt \<pi> v i \<alpha> = Confirmed"
      using NegSince.IH(1) by blast
    have Da: "\<And>v i. i \<in> D \<alpha> \<Longrightarrow> eval_rt \<pi> v i \<alpha> \<noteq> Open" using NegSince.IH(1) by blast
    have La: "\<And>v i. i \<in> D \<alpha> \<Longrightarrow> eval_rt \<pi> v i \<alpha> = Confirmed \<Longrightarrow>
                ooomon_rt (tp_settled D) \<pi> v i \<alpha>"
      using NegSince.IH(1) by blast
    have Mb: "\<And>v i. ooomon_rt (tp_settled D) \<pi> v i \<beta> \<Longrightarrow> eval_rt \<pi> v i \<beta> = Confirmed"
      using NegSince.IH(2) by blast
    have Db: "\<And>v i. i \<in> D \<beta> \<Longrightarrow> eval_rt \<pi> v i \<beta> \<noteq> Open" using NegSince.IH(2) by blast
    have Lb: "\<And>v i. i \<in> D \<beta> \<Longrightarrow> eval_rt \<pi> v i \<beta> = Confirmed \<Longrightarrow>
                ooomon_rt (tp_settled D) \<pi> v i \<beta>"
      using NegSince.IH(2) by blast
    have ra: "eval_rt \<pi> v k \<alpha> = Refuted"
      if sa: "k \<in> D \<alpha>" and nm: "\<not> ooomon_rt (tp_settled D) \<pi> v k \<alpha>" for k
    proof (rule value3_Refuted)
      show "eval_rt \<pi> v k \<alpha> \<noteq> Open" by (rule Da[OF sa])
      show "eval_rt \<pi> v k \<alpha> \<noteq> Confirmed" using La[OF sa] nm by blast
    qed
    have na: "\<not> ooomon_rt (tp_settled D) \<pi> v k \<alpha>" if "eval_rt \<pi> v k \<alpha> = Refuted" for k
    proof
      assume "ooomon_rt (tp_settled D) \<pi> v k \<alpha>"
      hence "eval_rt \<pi> v k \<alpha> = Confirmed" by (rule Ma)
      thus False using that by simp
    qed
    show ?case
    proof (intro conjI impI)
      assume "ooomon_rt (tp_settled D) \<pi> v i (NegSince \<alpha> I \<beta>)"
      then obtain j where ji: "j \<le> i" and pb: "pbox \<pi> I i j"
        and mb: "ooomon_rt (tp_settled D) \<pi> v j \<beta>"
        and ma: "\<forall>k \<in> {j<..i}. (v, k) \<in> tp_settled D \<alpha> \<and> \<not> ooomon_rt (tp_settled D) \<pi> v k \<alpha>"
        unfolding ooomon_rt_NegSince_box by blast
      have "\<forall>k \<in> {j<..i}. eval_rt \<pi> v k \<alpha> = Refuted"
      proof
        fix k assume kk: "k \<in> {j<..i}"
        have sa: "k \<in> D \<alpha>" and nm: "\<not> ooomon_rt (tp_settled D) \<pi> v k \<alpha>" using ma kk by auto
        show "eval_rt \<pi> v k \<alpha> = Refuted" by (rule ra[OF sa nm])
      qed
      thus "eval_rt \<pi> v i (NegSince \<alpha> I \<beta>) = Confirmed"
        unfolding eval_rt_NegSince_C using ji pb Mb[OF mb] by blast
    next
      assume d: "i \<in> D (NegSince \<alpha> I \<beta>)"
      have fwd: "r\<tau> \<pi> i \<noteq> None \<and> (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> j \<in> D \<beta> \<and>
                   (\<forall>k \<in> {j<..i}. k \<in> D \<alpha>))"
        using NS[OF d] by blast
      obtain a where a: "r\<tau> \<pi> i = Some a" using fwd by auto
      show "eval_rt \<pi> v i (NegSince \<alpha> I \<beta>) \<noteq> Open"
      proof (cases "\<exists>j\<le>i. pbox \<pi> I i j \<and> eval_rt \<pi> v j \<beta> = Confirmed \<and>
                      (\<forall>k \<in> {j<..i}. eval_rt \<pi> v k \<alpha> = Refuted)")
        case True thus ?thesis unfolding eval_rt_NegSince_decided by blast
      next
        case nc: False
        have "\<forall>j \<in> nreach_past \<pi> I i. eval_rt \<pi> v j \<beta> = Refuted \<or>
                (\<exists>k \<in> {j<..i}. eval_rt \<pi> v k \<alpha> = Confirmed)"
        proof
          fix j assume jr: "j \<in> nreach_past \<pi> I i"
          have ji: "j \<le> i" using jr by (simp add: nreach_past_def)
          obtain b where b: "r\<tau> \<pi> j = Some b" using fwd jr by auto
          have pb: "pbox \<pi> I i j"
            using jr unfolding nreach_past_dated[OF a b ji] pbox_dated[OF a b] .
          have sb: "j \<in> D \<beta>" and sa: "\<forall>k \<in> {j<..i}. k \<in> D \<alpha>" using fwd jr by auto
          show "eval_rt \<pi> v j \<beta> = Refuted \<or> (\<exists>k \<in> {j<..i}. eval_rt \<pi> v k \<alpha> = Confirmed)"
          proof (rule ccontr)
            assume "\<not> (eval_rt \<pi> v j \<beta> = Refuted \<or> (\<exists>k \<in> {j<..i}. eval_rt \<pi> v k \<alpha> = Confirmed))"
            hence nb: "eval_rt \<pi> v j \<beta> \<noteq> Refuted"
              and nc': "\<forall>k \<in> {j<..i}. eval_rt \<pi> v k \<alpha> \<noteq> Confirmed" by auto
            have "eval_rt \<pi> v j \<beta> = Confirmed" by (rule value3_Confirmed[OF Db[OF sb] nb])
            moreover have "\<forall>k \<in> {j<..i}. eval_rt \<pi> v k \<alpha> = Refuted"
            proof
              fix k assume kk: "k \<in> {j<..i}"
              have "eval_rt \<pi> v k \<alpha> \<noteq> Open" using Da sa kk by blast
              moreover have "eval_rt \<pi> v k \<alpha> \<noteq> Confirmed" using nc' kk by blast
              ultimately show "eval_rt \<pi> v k \<alpha> = Refuted" by (rule value3_Refuted)
            qed
            ultimately show False using nc ji pb by blast
          qed
        qed
        thus ?thesis unfolding eval_rt_NegSince_decided by blast
      qed
    next
      assume d: "i \<in> D (NegSince \<alpha> I \<beta>)"
        and k: "eval_rt \<pi> v i (NegSince \<alpha> I \<beta>) = Confirmed"
      from k[unfolded eval_rt_NegSince_C] obtain j where ji: "j \<le> i" and pb: "pbox \<pi> I i j"
        and kb: "eval_rt \<pi> v j \<beta> = Confirmed" and ka: "\<forall>k \<in> {j<..i}. eval_rt \<pi> v k \<alpha> = Refuted"
        by blast
      have fwd: "\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> j \<in> D \<beta> \<and> (\<forall>k \<in> {j<..i}. k \<in> D \<alpha>)"
        using NS[OF d] by blast
      have jr: "j \<in> nreach_past \<pi> I i" by (rule pbox_nreach_past[OF pb ji])
      have "ooomon_rt (tp_settled D) \<pi> v j \<beta>" using Lb fwd jr kb by blast
      moreover have "\<forall>k \<in> {j<..i}. (v, k) \<in> tp_settled D \<alpha> \<and> \<not> ooomon_rt (tp_settled D) \<pi> v k \<alpha>"
      proof
        fix k assume kk: "k \<in> {j<..i}"
        have "k \<in> D \<alpha>" using fwd jr kk by blast
        moreover have "eval_rt \<pi> v k \<alpha> = Refuted" using ka kk by blast
        ultimately show "(v, k) \<in> tp_settled D \<alpha> \<and> \<not> ooomon_rt (tp_settled D) \<pi> v k \<alpha>"
          using na by auto
      qed
      ultimately show "ooomon_rt (tp_settled D) \<pi> v i (NegSince \<alpha> I \<beta>)"
        unfolding ooomon_rt_NegSince_box using ji pb by blast
    qed
  next
    case (NegUntil \<alpha> I \<beta>)
    have Ma: "\<And>v i. ooomon_rt (tp_settled D) \<pi> v i \<alpha> \<Longrightarrow> eval_rt \<pi> v i \<alpha> = Confirmed"
      using NegUntil.IH(1) by blast
    have Da: "\<And>v i. i \<in> D \<alpha> \<Longrightarrow> eval_rt \<pi> v i \<alpha> \<noteq> Open" using NegUntil.IH(1) by blast
    have La: "\<And>v i. i \<in> D \<alpha> \<Longrightarrow> eval_rt \<pi> v i \<alpha> = Confirmed \<Longrightarrow>
                ooomon_rt (tp_settled D) \<pi> v i \<alpha>"
      using NegUntil.IH(1) by blast
    have Mb: "\<And>v i. ooomon_rt (tp_settled D) \<pi> v i \<beta> \<Longrightarrow> eval_rt \<pi> v i \<beta> = Confirmed"
      using NegUntil.IH(2) by blast
    have Db: "\<And>v i. i \<in> D \<beta> \<Longrightarrow> eval_rt \<pi> v i \<beta> \<noteq> Open" using NegUntil.IH(2) by blast
    have Lb: "\<And>v i. i \<in> D \<beta> \<Longrightarrow> eval_rt \<pi> v i \<beta> = Confirmed \<Longrightarrow>
                ooomon_rt (tp_settled D) \<pi> v i \<beta>"
      using NegUntil.IH(2) by blast
    have ra: "eval_rt \<pi> v k \<alpha> = Refuted"
      if sa: "k \<in> D \<alpha>" and nm: "\<not> ooomon_rt (tp_settled D) \<pi> v k \<alpha>" for k
    proof (rule value3_Refuted)
      show "eval_rt \<pi> v k \<alpha> \<noteq> Open" by (rule Da[OF sa])
      show "eval_rt \<pi> v k \<alpha> \<noteq> Confirmed" using La[OF sa] nm by blast
    qed
    have na: "\<not> ooomon_rt (tp_settled D) \<pi> v k \<alpha>" if "eval_rt \<pi> v k \<alpha> = Refuted" for k
    proof
      assume "ooomon_rt (tp_settled D) \<pi> v k \<alpha>"
      hence "eval_rt \<pi> v k \<alpha> = Confirmed" by (rule Ma)
      thus False using that by simp
    qed
    show ?case
    proof (intro conjI impI)
      assume "ooomon_rt (tp_settled D) \<pi> v i (NegUntil \<alpha> I \<beta>)"
      then obtain j where ij: "i \<le> j" and fb: "fbox \<pi> I i j"
        and mb: "ooomon_rt (tp_settled D) \<pi> v j \<beta>"
        and ma: "\<forall>k \<in> {i..<j}. (v, k) \<in> tp_settled D \<alpha> \<and> \<not> ooomon_rt (tp_settled D) \<pi> v k \<alpha>"
        unfolding ooomon_rt_NegUntil_box by blast
      have "\<forall>k \<in> {i..<j}. eval_rt \<pi> v k \<alpha> = Refuted"
      proof
        fix k assume kk: "k \<in> {i..<j}"
        have sa: "k \<in> D \<alpha>" and nm: "\<not> ooomon_rt (tp_settled D) \<pi> v k \<alpha>" using ma kk by auto
        show "eval_rt \<pi> v k \<alpha> = Refuted" by (rule ra[OF sa nm])
      qed
      thus "eval_rt \<pi> v i (NegUntil \<alpha> I \<beta>) = Confirmed"
        unfolding eval_rt_NegUntil_C using ij fb Mb[OF mb] by blast
    next
      assume d: "i \<in> D (NegUntil \<alpha> I \<beta>)"
      have fwd: "r\<tau> \<pi> i \<noteq> None \<and> (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> j \<in> D \<beta> \<and>
                   (\<forall>k \<in> {i..<j}. k \<in> D \<alpha>))"
        using NU[OF d] by blast
      obtain a where a: "r\<tau> \<pi> i = Some a" using fwd by auto
      show "eval_rt \<pi> v i (NegUntil \<alpha> I \<beta>) \<noteq> Open"
      proof (cases "\<exists>j\<ge>i. fbox \<pi> I i j \<and> eval_rt \<pi> v j \<beta> = Confirmed \<and>
                      (\<forall>k \<in> {i..<j}. eval_rt \<pi> v k \<alpha> = Refuted)")
        case True thus ?thesis unfolding eval_rt_NegUntil_decided by blast
      next
        case nc: False
        have "\<forall>j \<in> nreach \<pi> I i. eval_rt \<pi> v j \<beta> = Refuted \<or>
                (\<exists>k \<in> {i..<j}. eval_rt \<pi> v k \<alpha> = Confirmed)"
        proof
          fix j assume jr: "j \<in> nreach \<pi> I i"
          have ij: "i \<le> j" using jr by (simp add: nreach_def)
          obtain b where b: "r\<tau> \<pi> j = Some b" using fwd jr by auto
          have fb: "fbox \<pi> I i j"
            using jr unfolding nreach_dated[OF a b ij] fbox_dated[OF a b] .
          have sb: "j \<in> D \<beta>" and sa: "\<forall>k \<in> {i..<j}. k \<in> D \<alpha>" using fwd jr by auto
          show "eval_rt \<pi> v j \<beta> = Refuted \<or> (\<exists>k \<in> {i..<j}. eval_rt \<pi> v k \<alpha> = Confirmed)"
          proof (rule ccontr)
            assume "\<not> (eval_rt \<pi> v j \<beta> = Refuted \<or> (\<exists>k \<in> {i..<j}. eval_rt \<pi> v k \<alpha> = Confirmed))"
            hence nb: "eval_rt \<pi> v j \<beta> \<noteq> Refuted"
              and nc': "\<forall>k \<in> {i..<j}. eval_rt \<pi> v k \<alpha> \<noteq> Confirmed" by auto
            have "eval_rt \<pi> v j \<beta> = Confirmed" by (rule value3_Confirmed[OF Db[OF sb] nb])
            moreover have "\<forall>k \<in> {i..<j}. eval_rt \<pi> v k \<alpha> = Refuted"
            proof
              fix k assume kk: "k \<in> {i..<j}"
              have "eval_rt \<pi> v k \<alpha> \<noteq> Open" using Da sa kk by blast
              moreover have "eval_rt \<pi> v k \<alpha> \<noteq> Confirmed" using nc' kk by blast
              ultimately show "eval_rt \<pi> v k \<alpha> = Refuted" by (rule value3_Refuted)
            qed
            ultimately show False using nc ij fb by blast
          qed
        qed
        thus ?thesis unfolding eval_rt_NegUntil_decided by blast
      qed
    next
      assume d: "i \<in> D (NegUntil \<alpha> I \<beta>)"
        and k: "eval_rt \<pi> v i (NegUntil \<alpha> I \<beta>) = Confirmed"
      from k[unfolded eval_rt_NegUntil_C] obtain j where ij: "i \<le> j" and fb: "fbox \<pi> I i j"
        and kb: "eval_rt \<pi> v j \<beta> = Confirmed" and ka: "\<forall>k \<in> {i..<j}. eval_rt \<pi> v k \<alpha> = Refuted"
        by blast
      have fwd: "\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> j \<in> D \<beta> \<and> (\<forall>k \<in> {i..<j}. k \<in> D \<alpha>)"
        using NU[OF d] by blast
      have jr: "j \<in> nreach \<pi> I i" by (rule fbox_nreach[OF fb ij])
      have "ooomon_rt (tp_settled D) \<pi> v j \<beta>" using Lb fwd jr kb by blast
      moreover have "\<forall>k \<in> {i..<j}. (v, k) \<in> tp_settled D \<alpha> \<and> \<not> ooomon_rt (tp_settled D) \<pi> v k \<alpha>"
      proof
        fix k assume kk: "k \<in> {i..<j}"
        have "k \<in> D \<alpha>" using fwd jr kk by blast
        moreover have "eval_rt \<pi> v k \<alpha> = Refuted" using ka kk by blast
        ultimately show "(v, k) \<in> tp_settled D \<alpha> \<and> \<not> ooomon_rt (tp_settled D) \<pi> v k \<alpha>"
          using na by auto
      qed
      ultimately show "ooomon_rt (tp_settled D) \<pi> v i (NegUntil \<alpha> I \<beta>)"
        unfolding ooomon_rt_NegUntil_box using ij fb by blast
    qed
  qed
qed

corollary tp_coherent_grounded:
  assumes c: "tp_coherent \<pi> D"
  shows "grounded \<pi> (tp_settled D)"
  unfolding grounded_def
proof (intro conjI allI impI)
  fix \<alpha> show "tp_settled D \<alpha> \<subseteq> S_ev \<pi> \<alpha>"
  proof
    fix p assume p: "p \<in> tp_settled D \<alpha>"
    obtain v i where vi: "p = (v, i)" by (cases p)
    have "i \<in> D \<alpha>" using p vi by simp
    hence "eval_rt \<pi> v i \<alpha> \<noteq> Open" using tp_coherent_eval_rt[OF c, of v i \<alpha>] by blast
    thus "p \<in> S_ev \<pi> \<alpha>" using vi by simp
  qed
next
  fix \<alpha> v i assume s: "(v, i) \<in> tp_settled D \<alpha>" and k: "eval_rt \<pi> v i \<alpha> = Confirmed"
  have "i \<in> D \<alpha>" using s by simp
  thus "ooomon_rt (tp_settled D) \<pi> v i \<alpha>" using tp_coherent_eval_rt[OF c, of v i \<alpha>] k by blast
qed

section \<open>The decided set and the watermark\<close>

abbreviation S_tp :: "(Formula.name \<times> event_data list) ctrace \<Rightarrow> event_data settled" where
  "S_tp \<pi> \<equiv> tp_settled (compl_set \<pi>)"

abbreviation S_pg :: "Formula.trace \<Rightarrow> nat \<Rightarrow> event_data settled" where
  "S_pg \<sigma> j \<equiv> tp_settled (progress_set \<sigma> j)"

text \<open>Both existing notions are members.  By @{thm [source] grounded_member} each is
  valid, settles only pairs S_ev settles, and reports only verdicts S_ev reports.\<close>

corollary compl_set_member: "grounded (rt_of_ctrace \<pi>) (S_tp \<pi>)"
  by (rule tp_coherent_grounded[OF compl_set_tp_coherent])

corollary progress_member:
  assumes "cdset \<pi> = {..<j}" and "rembed (rt_of_ctrace \<pi>) \<sigma>"
  shows "grounded (rt_of_ctrace \<pi>) (S_pg \<sigma> j)"
  by (rule tp_coherent_grounded[OF progress_tp_coherent[OF assms]])

section \<open>Agreement at settled pairs\<close>

text \<open>A grounded notion and S_ev report the same verdicts at every pair the notion settles.  S_ev
  reports only confirmed pairs, and a grounded notion reports every confirmed pair it settles.\<close>

lemma grounded_agree:
  assumes kc: "grounded \<pi> T" and s: "(v, i) \<in> T \<alpha>"
  shows "ooomon_rt T \<pi> v i \<alpha> \<longleftrightarrow> ooomon_rt (S_ev \<pi>) \<pi> v i \<alpha>"
proof
  assume "ooomon_rt T \<pi> v i \<alpha>"
  thus "ooomon_rt (S_ev \<pi>) \<pi> v i \<alpha>" using grounded_member[OF kc] by blast
next
  assume "ooomon_rt (S_ev \<pi>) \<pi> v i \<alpha>"
  hence "eval_rt \<pi> v i \<alpha> = Confirmed" by (simp add: S_ev_adequate)
  thus "ooomon_rt T \<pi> v i \<alpha>" using kc s unfolding grounded_def by blast
qed

text \<open>At the time-points the decided set settles, its notion reports exactly the verdicts S_ev
  reports.\<close>

corollary compl_set_agree:
  assumes "i \<in> compl_set \<pi> \<alpha>"
  shows "ooomon_rt (S_tp \<pi>) (rt_of_ctrace \<pi>) v i \<alpha> \<longleftrightarrow>
         ooomon_rt (S_ev (rt_of_ctrace \<pi>)) (rt_of_ctrace \<pi>) v i \<alpha>"
  using grounded_agree[OF compl_set_member] assms by simp

end
