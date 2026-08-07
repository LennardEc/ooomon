theory FilterEqRefined
  imports BaseRefined
begin

section \<open>The equality filter on per-valuation progress\<close>

text \<open>\<open>FilterEq \<alpha> neg t1 t2\<close> sub-selects the child's verdicts by the (possibly negated) test
  \<open>t1 = t2\<close>, evaluated on the tuple.  It is a STATELESS unary operator: it never buffers and
  never alters progress, so a child settledness claim \<open>Adv A\<close> passes straight through unchanged
  (the FilterEq tuples are the child's tuples verbatim).  The node therefore inherits the child's
  settled set \<open>dn\<alpha>\<close> and keeps only the filtered slice of the child verdicts.\<close>

definition "cond_eq neg t1 t2 attrs v \<longleftrightarrow>
  (if neg then Not else id) (eval_trm (Map.empty(attrs [\<mapsto>] v)) t1 = eval_trm (Map.empty(attrs [\<mapsto>] v)) t2)"

definition "FILTER neg t1 t2 attrs A = {(v, i) \<in> A. cond_eq neg t1 t2 attrs v}"

lemma FILTER_mono: "A \<subseteq> B \<Longrightarrow> FILTER neg t1 t2 attrs A \<subseteq> FILTER neg t1 t2 attrs B"
  by (auto simp: FILTER_def)

lemma FILTER_Diff: "FILTER neg t1 t2 attrs (A - B) = FILTER neg t1 t2 attrs A - FILTER neg t1 t2 attrs B"
  by (auto simp: FILTER_def)

primcorec filtereq_op_r ::
  "nat list \<Rightarrow> bool \<Rightarrow> Formula.trm \<Rightarrow> Formula.trm \<Rightarrow> event_data runary_operator" where
  "filtereq_op_r attrs neg t1 t2 = Op (\<lambda>x. case x of
     rinput.Val k i v \<Rightarrow>
       (if cond_eq neg t1 t2 attrs v then [routput.Val i v] else [], filtereq_op_r attrs neg t1 t2)
   | rinput.Adv k A \<Rightarrow> ([routput.Adv A], filtereq_op_r attrs neg t1 t2)
   | rinput.TS i t \<Rightarrow> ([], filtereq_op_r attrs neg t1 t2))"

text \<open>The completion capstone: run the filter over a channel-\<open>0\<close>-tagged child output stream.  The
  operator is unchanged, the outputs stay valid at the same settled set, the emitted verdicts are
  the \<open>FILTER\<close> of the child's, and the claims pass through verbatim.\<close>

lemma filtereq_op_r_steps:
  "rvalid_outputs D n o\<alpha> \<Longrightarrow>
   steps (filtereq_op_r attrs neg t1 t2) (map (roi (0::1)) o\<alpha>) = (out, M) \<Longrightarrow>
   M = filtereq_op_r attrs neg t1 t2 \<and>
   rvalid_outputs D n out \<and>
   {(v, i). routput.Val i v \<in> set out} = FILTER neg t1 t2 attrs {(v, i). routput.Val i v \<in> set o\<alpha>} \<and>
   claims_of out = claims_of o\<alpha>"
proof (induct o\<alpha> arbitrary: D out M)
  case Nil then show ?case by (simp add: FILTER_def)
next
  case (Cons z os)
  obtain o1 M1 where s1: "step (filtereq_op_r attrs neg t1 t2) (roi (0::1) z) = (o1, M1)" by (metis surj_pair)
  obtain o2 M2 where s2: "steps M1 (map (roi (0::1)) os) = (o2, M2)" by (metis surj_pair)
  have decomp: "steps (filtereq_op_r attrs neg t1 t2) (map (roi (0::1)) (z # os)) = (o1 @ o2, M2)"
    by (simp only: list.map steps_Cons Let_def prod.case s1 s2)
  have OUT: "out = o1 @ o2" and MM: "M = M2" using Cons.prems(2) decomp by simp_all
  show ?case
  proof (cases z)
    case (Val i v)
    have hv: "(v, i) \<notin> D" and lv: "length v = n" and vo': "rvalid_outputs D n os"
      using Cons.prems(1) unfolding Val by auto
    have s1': "step (filtereq_op_r attrs neg t1 t2) (roi (0::1) z) =
                 (if cond_eq neg t1 t2 attrs v then [routput.Val i v] else [], filtereq_op_r attrs neg t1 t2)"
      unfolding Val roi.simps filtereq_op_r.simps rinput.case by simp
    have o1eq: "o1 = (if cond_eq neg t1 t2 attrs v then [routput.Val i v] else [])"
      and M1eq: "M1 = filtereq_op_r attrs neg t1 t2" using s1 s1' by auto
    from Cons.hyps[OF vo' s2[unfolded M1eq]] have
      IHM: "M2 = filtereq_op_r attrs neg t1 t2" and
      IHvo: "rvalid_outputs D n o2" and
      IHval: "{(w, j). routput.Val j w \<in> set o2} = FILTER neg t1 t2 attrs {(w, j). routput.Val j w \<in> set os}" and
      IHcl: "claims_of o2 = claims_of os" by auto
    have vo_o1: "rvalid_outputs D n o1" unfolding o1eq using hv lv by (auto split: if_splits)
    have rd: "rout_D D o1 = D" unfolding o1eq by (simp split: if_splits)
    show ?thesis
    proof (intro conjI)
      show "M = filtereq_op_r attrs neg t1 t2" using MM IHM by simp
      show "rvalid_outputs D n out"
        unfolding OUT rvalid_outputs_append_iff rd using vo_o1 IHvo by simp
      have setout: "{(w, j). routput.Val j w \<in> set out}
          = {(w, j). routput.Val j w \<in> set o1} \<union> {(w, j). routput.Val j w \<in> set o2}"
        unfolding OUT by auto
      show "{(w, j). routput.Val j w \<in> set out}
          = FILTER neg t1 t2 attrs {(w, j). routput.Val j w \<in> set (z # os)}"
        unfolding setout IHval o1eq Val by (auto simp: FILTER_def cond_eq_def split: if_splits)
      show "claims_of out = claims_of (z # os)"
        unfolding OUT Val o1eq using IHcl by (auto simp: claims_of_append split: if_splits)
    qed
  next
    case (Adv A)
    have hA: "A \<inter> D = {}" and vo': "rvalid_outputs (D \<union> A) n os"
      using Cons.prems(1) unfolding Adv by auto
    have s1': "step (filtereq_op_r attrs neg t1 t2) (roi (0::1) z) = ([routput.Adv A], filtereq_op_r attrs neg t1 t2)"
      unfolding Adv roi.simps filtereq_op_r.simps rinput.case by simp
    have o1eq: "o1 = [routput.Adv A]" and M1eq: "M1 = filtereq_op_r attrs neg t1 t2" using s1 s1' by auto
    from Cons.hyps[OF vo' s2[unfolded M1eq]] have
      IHM: "M2 = filtereq_op_r attrs neg t1 t2" and
      IHvo: "rvalid_outputs (D \<union> A) n o2" and
      IHval: "{(w, j). routput.Val j w \<in> set o2} = FILTER neg t1 t2 attrs {(w, j). routput.Val j w \<in> set os}" and
      IHcl: "claims_of o2 = claims_of os" by auto
    show ?thesis
    proof (intro conjI)
      show "M = filtereq_op_r attrs neg t1 t2" using MM IHM by simp
      show "rvalid_outputs D n out"
        unfolding OUT o1eq rvalid_outputs_append_iff using hA IHvo by simp
      show "{(w, j). routput.Val j w \<in> set out}
          = FILTER neg t1 t2 attrs {(w, j). routput.Val j w \<in> set (z # os)}"
        unfolding OUT Adv o1eq using IHval by (auto simp: FILTER_def)
      show "claims_of out = claims_of (z # os)"
        unfolding OUT Adv o1eq using IHcl by (simp add: claims_of_append)
    qed
  qed
qed

text \<open>The \<open>TS\<close> pass-through prefix produced by @{const rii} contributes nothing to a stateless
  filter, so it can be dropped when running the operator over a unary node's tagged input.\<close>

lemma filtereq_op_r_rii:
  "steps (filtereq_op_r attrs neg t1 t2) (rii x @ ys) = steps (filtereq_op_r attrs neg t1 t2) ys"
proof (cases x)
  case (TS i t)
  have "step (filtereq_op_r attrs neg t1 t2) (rinput.TS i t) = ([], filtereq_op_r attrs neg t1 t2)"
    unfolding filtereq_op_r.simps rinput.case by simp
  then show ?thesis unfolding TS by (simp add: steps_Cons)
qed simp_all

end
