theory FilterEq
  imports OpsCommon
begin

section \<open>The abstract FILTER set\<close>

text \<open>Selection by an equality test, with the union and difference laws.  Both are immediate
  because selection commutes with every Boolean set operation.\<close>

definition "FILTER neg t1 t2 attrs A =
  {(v, i) \<in> A. (if neg then Not else id)
     (eval_trm (Map.empty(attrs [\<mapsto>] v)) t1 = eval_trm (Map.empty(attrs [\<mapsto>] v)) t2)}"


lemma FILTER_Diff: "FILTER neg t1 t2 attrs (A - B) = FILTER neg t1 t2 attrs A - FILTER neg t1 t2 attrs B"
  unfolding FILTER_def by auto


section \<open>The operator\<close>

text \<open>A pure relay: it filters each child verdict by an equality test and passes every
  completion claim through unchanged, because \<^const>\<open>compl_set\<close> at FilterEq IS the child's
  set.  Stateless, so no buffer and no GC.\<close>

primcorec filtereq_op ::
  "nat list \<Rightarrow> bool \<Rightarrow> Formula.trm \<Rightarrow> Formula.trm \<Rightarrow> event_data unary_op" where
  "filtereq_op attrs neg t1 t2 = Op (\<lambda>ev. case ev of
       Val k i v \<Rightarrow>
         ((if (if neg then Not else id)
              (eval_trm (Map.empty(attrs [\<mapsto>] v)) t1 = eval_trm (Map.empty(attrs [\<mapsto>] v)) t2)
           then [oVal i v] else []), filtereq_op attrs neg t1 t2)
     | TS i t \<Rightarrow> ([], filtereq_op attrs neg t1 t2)
     | Cmp k lo hi \<Rightarrow> ([oCmp lo hi], filtereq_op attrs neg t1 t2))"

lemma filtereq_op_Cmp:
  "step (filtereq_op attrs neg t1 t2) (Cmp k lo hi) = ([oCmp lo hi], filtereq_op attrs neg t1 t2)"
  by simp

section \<open>Completion: the child's delta is the composite's delta\<close>

lemma filtereq_op_completion:
  assumes "{lo ..< hi} = compl_set \<pi>' \<alpha> - compl_set \<pi> \<alpha>"
  shows "completion_ok \<pi> \<pi>' (fst (step (filtereq_op attrs neg t1 t2) (Cmp k lo hi)))
           (FilterEq \<alpha> neg t1 t2)"
  unfolding completion_ok_def using assms by simp

section \<open>The per-token verdict transform\<close>

lemma filtereq_op_verdict_step:
  "{(w, j). oVal j w \<in> set (fst (step (filtereq_op attrs neg t1 t2) (Val k i v)))}
   = FILTER neg t1 t2 attrs {(v, i)}"
  by (auto simp: FILTER_def)

lemma filtereq_op_announces_Val:
  "announced (fst (step (filtereq_op attrs neg t1 t2) (Val k i v))) = {}"
  by simp

section \<open>The batch verdict\<close>

lemma filtereq_op_steps:
  "valid_outputs D (length attrs) outs \<Longrightarrow>
   steps (filtereq_op attrs neg t1 t2) (map (oi k\<^sub>0) outs) = (out, M) \<Longrightarrow>
   valid_outputs D (length attrs) out \<and>
   M = filtereq_op attrs neg t1 t2 \<and>
   {(v, i). oVal i v \<in> set out} = FILTER neg t1 t2 attrs {(v, i). oVal i v \<in> set outs} \<and>
   announced out = announced outs"
proof (induct outs arbitrary: D out M)
  case Nil
  thus ?case by (auto simp: FILTER_def)
next
  case (Cons x outs)
  obtain o1 M1 where s1: "step (filtereq_op attrs neg t1 t2) (oi k\<^sub>0 x) = (o1, M1)" by fastforce
  obtain o2 M2 where s2: "steps M1 (map (oi k\<^sub>0) outs) = (o2, M2)" by fastforce
  from Cons.prems(2) s1 s2 have outM: "out = o1 @ o2" "M = M2" by (simp_all add: steps_Cons)
  have M1: "M1 = filtereq_op attrs neg t1 t2" using s1 by (cases x) (auto simp: Let_def split: if_splits)
  show ?case
  proof (cases x)
    case (oVal j w)
    let ?p = "(if neg then Not else id)
                (eval_trm (Map.empty(attrs [\<mapsto>] w)) t1 = eval_trm (Map.empty(attrs [\<mapsto>] w)) t2)"
    from Cons.prems(1) oVal have lw: "length w = length attrs"
      and vo: "valid_outputs D (length attrs) outs" and fr: "j \<notin> D" by simp_all
    have o1: "o1 = (if ?p then [oVal j w] else [])"
      using s1 oVal by (auto simp: Let_def split: if_splits)
    from Cons.hyps[OF vo s2[unfolded M1]] obtain
        vo2: "valid_outputs D (length attrs) o2"
      and M2: "M2 = filtereq_op attrs neg t1 t2"
      and val2: "{(v, i). oVal i v \<in> set o2} = FILTER neg t1 t2 attrs {(v, i). oVal i v \<in> set outs}"
      and ann2: "announced o2 = announced outs" by blast
    have FL: "FILTER neg t1 t2 attrs {(v, i). oVal i v \<in> set (x # outs)}
            = (if ?p then insert (w, j) else id) (FILTER neg t1 t2 attrs {(v, i). oVal i v \<in> set outs})"
      by (auto simp: oVal FILTER_def)
    show ?thesis unfolding outM FL
      using vo2 lw fr M2 val2 ann2 by (auto simp: o1 oVal)
  next
    case (oCmp lo hi)
    from Cons.prems(1) oCmp have le: "lo \<le> hi" and dj: "{lo ..< hi} \<inter> D = {}"
      and vo: "valid_outputs (D \<union> {lo ..< hi}) (length attrs) outs" by simp_all
    have o1: "o1 = [oCmp lo hi]" using s1 oCmp by simp
    from Cons.hyps[OF vo s2[unfolded M1]] obtain
        vo2: "valid_outputs (D \<union> {lo ..< hi}) (length attrs) o2"
      and M2: "M2 = filtereq_op attrs neg t1 t2"
      and val2: "{(v, i). oVal i v \<in> set o2} = FILTER neg t1 t2 attrs {(v, i). oVal i v \<in> set outs}"
      and ann2: "announced o2 = announced outs" by blast
    have FL: "FILTER neg t1 t2 attrs {(v, i). oVal i v \<in> set (x # outs)}
            = FILTER neg t1 t2 attrs {(v, i). oVal i v \<in> set outs}" by (auto simp: oCmp FILTER_def)
    show ?thesis unfolding outM FL
      using vo2 le dj M2 val2 ann2 by (auto simp: o1 oCmp)
  qed
qed

section \<open>Spec-level verdict law\<close>

lemma oooverdicts_FilterEq:
  assumes t1: "Formula.fv_trm t1 \<subseteq> FV_tra \<alpha>" and t2: "Formula.fv_trm t2 \<subseteq> FV_tra \<alpha>"
  shows "oooverdicts \<pi> (FilterEq \<alpha> neg t1 t2) = FILTER neg t1 t2 (fv_tra \<alpha>) (oooverdicts \<pi> \<alpha>)"
proof (intro set_eqI iffI)
  fix x assume "x \<in> oooverdicts \<pi> (FilterEq \<alpha> neg t1 t2)"
  then obtain v i where x: "x = (map (the \<circ> v) (fv_tra \<alpha>), i)"
    and ooomon: "ooomon \<pi> v i \<alpha>" and pred: "(if neg then Not else id) (eval_trm v t1 = eval_trm v t2)"
    and dom: "FV_tra \<alpha> \<subseteq> dom v"
    unfolding oooverdicts_def using fv_tra_FilterEq[OF t1 t2] FV_tra_FilterEq[OF t1 t2] by auto
  have "(map (the \<circ> v) (fv_tra \<alpha>), i) \<in> oooverdicts \<pi> \<alpha>"
    unfolding oooverdicts_def using ooomon dom by blast
  moreover have "(if neg then Not else id)
      (eval_trm (Map.empty(fv_tra \<alpha> [\<mapsto>] map (the \<circ> v) (fv_tra \<alpha>))) t1
       = eval_trm (Map.empty(fv_tra \<alpha> [\<mapsto>] map (the \<circ> v) (fv_tra \<alpha>))) t2)"
    using pred dom t1 t2 by (simp add: eval_trm_tuple)
  ultimately show "x \<in> FILTER neg t1 t2 (fv_tra \<alpha>) (oooverdicts \<pi> \<alpha>)"
    unfolding FILTER_def x by simp
next
  fix x assume "x \<in> FILTER neg t1 t2 (fv_tra \<alpha>) (oooverdicts \<pi> \<alpha>)"
  then obtain u i where x: "x = (u, i)" and mem: "(u, i) \<in> oooverdicts \<pi> \<alpha>"
    and pred: "(if neg then Not else id)
       (eval_trm (Map.empty(fv_tra \<alpha> [\<mapsto>] u)) t1 = eval_trm (Map.empty(fv_tra \<alpha> [\<mapsto>] u)) t2)"
    unfolding FILTER_def by auto
  from mem obtain v where u: "u = map (the \<circ> v) (fv_tra \<alpha>)" and ooomon: "ooomon \<pi> v i \<alpha>"
    and dom: "FV_tra \<alpha> \<subseteq> dom v" unfolding oooverdicts_def by auto
  have "(if neg then Not else id) (eval_trm v t1 = eval_trm v t2)"
    using pred dom t1 t2 unfolding u by (simp add: eval_trm_tuple)
  with ooomon dom show "x \<in> oooverdicts \<pi> (FilterEq \<alpha> neg t1 t2)"
    unfolding oooverdicts_def x u using fv_tra_FilterEq[OF t1 t2] FV_tra_FilterEq[OF t1 t2] by auto
qed

section \<open>Assembly: the composite obligation from the child's\<close>

text \<open>This is the compositional statement the whole development is for: if the child's output
  batch discharges \<^const>\<open>step_ok\<close> for \<open>\<alpha>\<close>, then feeding that batch through the
  operator discharges \<^const>\<open>step_ok\<close> for \<open>FilterEq \<alpha> neg t1 t2\<close>.  Each of
  the three conjuncts comes from one fact and nothing else:

    \<^item> verdicts:   the batch lemma gives \<open>FILTER\<close> of the child's delta, and
                    \<open>FILTER_Diff\<close> turns a filtered difference into a difference of filters,
                    which the spec law \<open>oooverdicts_FilterEq\<close> identifies with the composite's;
    \<^item> completion: the batch relays \<^const>\<open>announced\<close> unchanged, and
                    \<^const>\<open>compl_set\<close> at FilterEq IS the child's set;
    \<^item> legality:   the batch preserves \<^const>\<open>valid_outputs\<close>, and the tuple width is
                    unchanged because FilterEq has the same free variables as its child.

  Note that no property of \<open>\<pi>\<close>, \<open>\<pi>'\<close> or the trace appears: a relay is
  correct for reasons entirely internal to the operator.\<close>

theorem filtereq_op_step_ok:
  assumes child: "step_ok \<pi> \<pi>' outs \<alpha>"
      and attrs: "attrs = fv_tra \<alpha>"
      and t1: "Formula.fv_trm t1 \<subseteq> FV_tra \<alpha>" and t2: "Formula.fv_trm t2 \<subseteq> FV_tra \<alpha>"
      and steps: "steps (filtereq_op attrs neg t1 t2) (map (oi k\<^sub>0) outs) = (out, M)"
  shows "step_ok \<pi> \<pi>' out (FilterEq \<alpha> neg t1 t2)"
proof -
  from child have cv: "{(v, i). oVal i v \<in> set outs} = oooverdicts \<pi>' \<alpha> - oooverdicts \<pi> \<alpha>"
    and cc: "announced outs = compl_set \<pi>' \<alpha> - compl_set \<pi> \<alpha>"
    and cl: "valid_outputs (compl_set \<pi> \<alpha>) (length (fv_tra \<alpha>)) outs"
    unfolding step_ok_def by auto
  have fv: "fv_tra (FilterEq \<alpha> neg t1 t2) = fv_tra \<alpha>" by (rule fv_tra_FilterEq[OF t1 t2])
  have cl': "valid_outputs (compl_set \<pi> \<alpha>) (length attrs) outs" using cl attrs by simp
  note FS = filtereq_op_steps[OF cl' steps]
  have out_legal: "valid_outputs (compl_set \<pi> \<alpha>) (length attrs) out" using FS by blast
  have out_val: "{(v, i). oVal i v \<in> set out}
               = FILTER neg t1 t2 attrs {(v, i). oVal i v \<in> set outs}" using FS by blast
  have out_ann: "announced out = announced outs" using FS by blast
  show ?thesis unfolding step_ok_def
  proof (intro conjI)
    show "{(v, i). oVal i v \<in> set out}
        = oooverdicts \<pi>' (FilterEq \<alpha> neg t1 t2) - oooverdicts \<pi> (FilterEq \<alpha> neg t1 t2)"
      unfolding out_val cv attrs oooverdicts_FilterEq[OF t1 t2] by (rule FILTER_Diff)
    show "announced out
        = compl_set \<pi>' (FilterEq \<alpha> neg t1 t2) - compl_set \<pi> (FilterEq \<alpha> neg t1 t2)"
      unfolding out_ann cc by simp
    show "valid_outputs (compl_set \<pi> (FilterEq \<alpha> neg t1 t2))
            (length (fv_tra (FilterEq \<alpha> neg t1 t2))) out"
      using out_legal unfolding fv attrs by simp
  qed
qed

end
