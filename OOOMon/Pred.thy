theory Pred
  imports OpsCommon
begin

text \<open>The predicate leaf.  Its completed set IS the trace's, so it must relay a claim verbatim;
  swallowing one would leave every ancestor unable to decide anything.  It is stateless, so there
  is no buffer and no GC question.  The operator itself is defined below, where it is
  used to state the obligations.\<close>

section \<open>The leaf, forced by the obligations\<close>

text \<open>For a predicate the completed set IS the trace's completed set (Spec.compl_set),
  so the completion obligation reads: announce exactly what the trace just completed.  There
  is no freedom here.  A Val changes no completions and adds the matching tuples at its own
  time-point; a TS changes neither; a Cmp must relay its range verbatim.  In particular the
  leaf may NOT swallow a completion, which is what a conservative handler would do.\<close>

primcorec pred_op :: "Formula.name \<Rightarrow> Formula.trm list \<Rightarrow> event_data poperator" where
  "pred_op p ts = Op (\<lambda>ev. case ev of
       pVal q i v \<Rightarrow> (if p = q then map (oVal i) (match ts v) else [], pred_op p ts)
     | pTS i t \<Rightarrow> ([], pred_op p ts)
     | pCmp lo hi \<Rightarrow> ([oCmp lo hi], pred_op p ts))"

lemma pred_op_Cmp:
  "step (pred_op p ts) (pCmp lo hi) = ([oCmp lo hi], pred_op p ts)"
  by simp

lemma pred_op_TS: "step (pred_op p ts) (pTS i t) = ([], pred_op p ts)"
  by simp

text \<open>The completion half of the leaf's obligation, which is the interesting one.\<close>

lemma announced_pred_op_Cmp: "announced [oCmp lo hi] = {lo ..< hi}"
  by simp

lemma pred_op_Cmp_delta:
  assumes "extends (pCmp lo hi) \<pi> \<pi>'"
  shows "announced [oCmp lo hi] = compl_set \<pi>' (Pred p ts) - compl_set \<pi> (Pred p ts)"
proof -
  from assms have d: "dset \<pi>' = dset \<pi> \<union> {lo ..< hi}"
    and fresh: "{lo ..< hi} \<inter> dset \<pi> = {}"
    unfolding extends_def by auto
  show ?thesis using d fresh by auto
qed

section \<open>Completion\<close>

lemma pred_op_completion:
  assumes "extends (pCmp lo hi) \<pi> \<pi>'"
  shows "completion_ok \<pi> \<pi>' (fst (step (pred_op p ts) (pCmp lo hi))) (Pred p ts)"
proof -
  from assms have d: "dset \<pi>' = dset \<pi> \<union> {lo ..< hi}"
    and fresh: "{lo ..< hi} \<inter> dset \<pi> = {}" unfolding extends_def by auto
  show ?thesis unfolding completion_ok_def using d fresh by auto
qed

lemma pred_op_completion_Val:
  assumes "extends (pVal q i v) \<pi> \<pi>'"
  shows "completion_ok \<pi> \<pi>' (fst (step (pred_op p ts) (pVal q i v))) (Pred p ts)"
proof -
  from assms have "dset \<pi>' = dset \<pi>" unfolding extends_def by simp
  thus ?thesis unfolding completion_ok_def by (cases "p = q") simp_all
qed

lemma pred_op_completion_TS:
  assumes "extends (pTS i t) \<pi> \<pi>'"
  shows "completion_ok \<pi> \<pi>' (fst (step (pred_op p ts) (pTS i t))) (Pred p ts)"
proof -
  from assms have "dset \<pi>' = dset \<pi>" unfolding extends_def by simp
  thus ?thesis unfolding completion_ok_def by simp
qed

section \<open>Verdicts\<close>

lemma oooverdicts_Pred_cong:
  assumes "\<forall>j. r\<Gamma> \<pi>' j = r\<Gamma> \<pi> j"
  shows "oooverdicts \<pi>' (Pred p ts) = oooverdicts \<pi> (Pred p ts)"
  unfolding oooverdicts_def using assms by simp

lemma pred_op_verdicts_Cmp:
  assumes "extends (pCmp lo hi) \<pi> \<pi>'"
  shows "{(w, j). oVal j w \<in> set (fst (step (pred_op p ts) (pCmp lo hi)))}
       = oooverdicts \<pi>' (Pred p ts) - oooverdicts \<pi> (Pred p ts)"
proof -
  from assms have "\<forall>j. r\<Gamma> \<pi>' j = r\<Gamma> \<pi> j" unfolding extends_def by simp
  from oooverdicts_Pred_cong[OF this] show ?thesis by simp
qed

lemma pred_op_verdicts_TS:
  assumes "extends (pTS i t) \<pi> \<pi>'"
  shows "{(w, j). oVal j w \<in> set (fst (step (pred_op p ts) (pTS i t)))}
       = oooverdicts \<pi>' (Pred p ts) - oooverdicts \<pi> (Pred p ts)"
proof -
  from assms have "\<forall>j. r\<Gamma> \<pi>' j = r\<Gamma> \<pi> j" unfolding extends_def by simp
  from oooverdicts_Pred_cong[OF this] show ?thesis by simp
qed

lemma pred_op_verdicts_Val:
  assumes ext: "extends (pVal q i v) \<pi> \<pi>'"
      and vars: "\<forall>t \<in> set ts. Formula.is_Var t \<or> Formula.is_Const t"
  shows "{(w, j). oVal j w \<in> set (fst (step (pred_op p ts) (pVal q i v)))}
       = oooverdicts \<pi>' (Pred p ts) - oooverdicts \<pi> (Pred p ts)"
proof -
  have out: "fst (step (pred_op p ts) (pVal q i v))
           = (if p = q then map (oVal i) (match ts v) else [])" by simp
  from ext have gam: "r\<Gamma> \<pi>' j = (if j = i then insert (q, v) (r\<Gamma> \<pi> j) else r\<Gamma> \<pi> j)" for j
    unfolding extends_def by simp
  from ext have gnew: "(q, v) \<notin> r\<Gamma> \<pi> i" unfolding extends_def by simp
  have fvname: "fv_tra (Pred STR '''' ts) = fv_tra (Pred p ts)" by simp
  show ?thesis
  proof (cases "p = q")
    case False
    then have o: "fst (step (pred_op p ts) (pVal q i v)) = []" unfolding out by simp
    moreover have "oooverdicts \<pi>' (Pred p ts) = oooverdicts \<pi> (Pred p ts)"
      using False by (auto simp: oooverdicts_def gam)
    ultimately show ?thesis by simp
  next
    case True
    show ?thesis
    proof (cases "Monitor.match ts v")
      case None
      have o: "fst (step (pred_op p ts) (pVal q i v)) = []" unfolding out using True None by simp
      have nomatch: "map (eval_trm u) ts \<noteq> v" if "FV_tra (Pred p ts) \<subseteq> dom u" for u
        using match_NoneD[OF None vars] that
        by (auto simp: fvname[symmetric] dest: map_eq_imp_length_eq)
      have "oooverdicts \<pi>' (Pred p ts) = oooverdicts \<pi> (Pred p ts)"
        using gam gnew True nomatch by (auto simp: oooverdicts_def)
      then show ?thesis unfolding o by simp
    next
      case (Some f)
      have sd: "dom f = FV_tra (Pred p ts)" "map (eval_trm f) ts = v"
        using match_SomeD[OF Some vars] by (auto simp: fvname[symmetric])
      have o: "fst (step (pred_op p ts) (pVal q i v))
             = [oVal i (map (the o f) (fv_tra (Pred p ts)))]"
        unfolding out using True Some by (simp add: fvname)
      have tvar: "trm.Var x \<in> set ts" if "x \<in> FV_tra (Pred p ts)" for x
      proof -
        from that obtain t where "t \<in> set ts" "x \<in> fv_trm t" by (auto simp: fv_tra_def)
        with vars show ?thesis by (cases t) auto
      qed
      have vw: "map (the o u) (fv_tra (Pred p ts)) = map (the o f) (fv_tra (Pred p ts))"
        if "map (eval_trm u) ts = v" for u
        by (smt (verit, del_insts) RangeBase.eval_trm.simps(1) comp_def map_eq_conv sd(2) that tvar)
      have veval: "map (eval_trm u) ts = v"
        if uv: "map (the o u) (fv_tra (Pred p ts)) = map (the o f) (fv_tra (Pred p ts))"
        and du: "FV_tra (Pred p ts) \<subseteq> dom u" for u
      proof -
        have uf: "u x = f x" if xf: "x \<in> FV_tra (Pred p ts)" for x
        proof -
          have "\<forall>t\<in>set (fv_tra (Pred p ts)). (the o u) t = (the o f) t" using uv by simp
          then have "the (u x) = the (f x)" using xf by (auto simp: comp_def)
          moreover have "u x \<noteq> None" "f x \<noteq> None" using du sd(1) xf by (auto simp: domIff)
          ultimately show ?thesis by (cases "u x"; cases "f x") auto
        qed
        have "map (eval_trm u) ts = map (eval_trm f) ts"
          by (intro map_cong refl eval_trm_cong ballI uf) (auto simp: fv_tra_def)
        then show ?thesis using sd(2) by simp
      qed
      have diff: "oooverdicts \<pi>' (Pred p ts) - oooverdicts \<pi> (Pred p ts)
          = {(map (the o f) (fv_tra (Pred p ts)), i)}"
      proof (intro equalityI subsetI)
        fix x assume "x \<in> oooverdicts \<pi>' (Pred p ts) - oooverdicts \<pi> (Pred p ts)"
        then obtain u j where u: "x = (map (the o u) (fv_tra (Pred p ts)), j)"
            "(p, map (eval_trm u) ts) \<in> r\<Gamma> \<pi>' j" "FV_tra (Pred p ts) \<subseteq> dom u"
            and ni: "(map (the o u) (fv_tra (Pred p ts)), j) \<notin> oooverdicts \<pi> (Pred p ts)"
          by (auto simp: oooverdicts_def) metis
        have "(p, map (eval_trm u) ts) \<notin> r\<Gamma> \<pi> j"
          using u(3) ni by (auto simp: oooverdicts_def)
        with u(2) gam True have "j = i" "map (eval_trm u) ts = v" by (auto split: if_splits)
        then show "x \<in> {(map (the o f) (fv_tra (Pred p ts)), i)}" using u(1) vw by simp
      next
        fix x assume "x \<in> {(map (the o f) (fv_tra (Pred p ts)), i)}"
        then have x: "x = (map (the o f) (fv_tra (Pred p ts)), i)" by simp
        have in': "x \<in> oooverdicts \<pi>' (Pred p ts)"
          unfolding x using sd gam True by (auto simp: oooverdicts_def) blast
        have "x \<notin> oooverdicts \<pi> (Pred p ts)"
        proof
          assume "x \<in> oooverdicts \<pi> (Pred p ts)"
          then obtain u where "map (the o u) (fv_tra (Pred p ts)) = map (the o f) (fv_tra (Pred p ts))"
              "(p, map (eval_trm u) ts) \<in> r\<Gamma> \<pi> i" "FV_tra (Pred p ts) \<subseteq> dom u"
            unfolding x by (auto simp: oooverdicts_def) blast
          then have "(q, v) \<in> r\<Gamma> \<pi> i" using veval True by simp
          with gnew show False by simp
        qed
        with in' show "x \<in> oooverdicts \<pi>' (Pred p ts) - oooverdicts \<pi> (Pred p ts)" by simp
      qed
      show ?thesis unfolding o using diff by auto
    qed
  qed
qed

section \<open>Legality, and step_ok in full\<close>

lemma pred_op_legal_Cmp:
  assumes "extends (pCmp lo hi) \<pi> \<pi>'"
  shows "valid_outputs (compl_set \<pi> (Pred p ts)) (length (fv_tra (Pred p ts)))
           (fst (step (pred_op p ts) (pCmp lo hi)))"
proof -
  from assms have "lo \<le> hi" and "{lo ..< hi} \<inter> dset \<pi> = {}"
    unfolding extends_def by auto
  thus ?thesis by simp
qed

text \<open>Legality now has a freshness half, and the leaf discharges it from the input contract:
  a fact may only arrive at a time-point the trace has not completed, and that is precisely the
  time-point the emitted verdicts carry.\<close>

lemma pred_op_legal_Val:
  assumes ext: "extends (pVal q i v) \<pi> \<pi>'"
  shows "valid_outputs (compl_set \<pi> (Pred p ts)) (length (fv_tra (Pred p ts)))
           (fst (step (pred_op p ts) (pVal q i v)))"
proof -
  from ext have fresh: "i \<notin> dset \<pi>" unfolding extends_def by simp
  show ?thesis
  proof (cases "p = q")
    case True
    show ?thesis
    proof (cases "Monitor.match ts v")
      case None thus ?thesis using True by simp
    next
      case (Some f) thus ?thesis using True fresh by simp
    qed
  next
    case False thus ?thesis by simp
  qed
qed

lemma pred_op_legal_TS:
  "valid_outputs (compl_set \<pi> (Pred p ts)) (length (fv_tra (Pred p ts)))
     (fst (step (pred_op p ts) (pTS i t)))"
  by simp

theorem pred_op_step_ok:
  assumes ext: "extends ev \<pi> \<pi>'"
      and vars: "\<forall>t \<in> set ts. Formula.is_Var t \<or> Formula.is_Const t"
  shows "step_ok \<pi> \<pi>' (fst (step (pred_op p ts) ev)) (Pred p ts)"
proof (cases ev)
  case (pVal q i v)
  show ?thesis unfolding step_ok_def pVal
    using pred_op_verdicts_Val[OF ext[unfolded pVal] vars]
          pred_op_completion_Val[OF ext[unfolded pVal], unfolded completion_ok_def]
          pred_op_legal_Val[OF ext[unfolded pVal]] by blast
next
  case (pTS i t)
  show ?thesis unfolding step_ok_def pTS
    using pred_op_verdicts_TS[OF ext[unfolded pTS]]
          pred_op_completion_TS[OF ext[unfolded pTS], unfolded completion_ok_def]
          pred_op_legal_TS by blast
next
  case (pCmp lo hi)
  show ?thesis unfolding step_ok_def pCmp
    using pred_op_verdicts_Cmp[OF ext[unfolded pCmp]]
          pred_op_completion[OF ext[unfolded pCmp], unfolded completion_ok_def]
          pred_op_legal_Cmp[OF ext[unfolded pCmp]] by blast
qed

end
