theory FilterEq
  imports
    Base
begin
primcorec filtereq_op :: "nat list \<Rightarrow> bool \<Rightarrow> Formula.trm \<Rightarrow> Formula.trm \<Rightarrow> event_data unary_operator" where
  "filtereq_op attrs neg t1 t2 = Op (\<lambda>i. case i of
      input.Val k i v \<Rightarrow>
        (if (if neg then Not else id)
              (eval_trm (Map.empty(attrs [\<mapsto>] v)) t1 = eval_trm (Map.empty(attrs [\<mapsto>] v)) t2)
         then ([output.Val i v], filtereq_op attrs neg t1 t2)
         else ([], filtereq_op attrs neg t1 t2))
    | input.Adv k i \<Rightarrow> ([output.Adv i], filtereq_op attrs neg t1 t2)
    | input.TS i t \<Rightarrow> ([], filtereq_op attrs neg t1 t2))"


definition "FILTER neg t1 t2 attrs A =
  {(v, i) \<in> A. (if neg then Not else id)
     (eval_trm (Map.empty(attrs [\<mapsto>] v)) t1 = eval_trm (Map.empty(attrs [\<mapsto>] v)) t2)}"

lemma FILTER_Un: "FILTER neg t1 t2 attrs (A \<union> B) = FILTER neg t1 t2 attrs A \<union> FILTER neg t1 t2 attrs B"
  unfolding FILTER_def by auto

lemma FILTER_Diff: "FILTER neg t1 t2 attrs (A - B) = FILTER neg t1 t2 attrs A - FILTER neg t1 t2 attrs B"
  unfolding FILTER_def by auto

lemma filtereq_op_steps:
  "valid_outputs wmi (length attrs) outs \<Longrightarrow>
   steps (filtereq_op attrs neg t1 t2) (map (oi k\<^sub>0) outs) = (out, M) \<Longrightarrow>
   valid_outputs wmi (length attrs) out \<and>
   M = filtereq_op attrs neg t1 t2 \<and>
   {(v, i). output.Val i v \<in> set out} = FILTER neg t1 t2 attrs {(v, i). output.Val i v \<in> set outs} \<and>
   valid_Adv {i. output.Adv i \<in> set out} wmi (Max (insert wmi {i. output.Adv i \<in> set outs}))"
proof (induct outs arbitrary: wmi out M)
  case Nil
  then show ?case by (auto simp: FILTER_def)
next
  case (Cons x outs)
  have fin: "finite {i. output.Adv i \<in> set outs}"
    by (rule finite_subset[of _ "tp_of ` set outs"]) (force simp: image_iff)+
  show ?case
  proof (cases x)
    case (Val j w)
    let ?p = "(if neg then Not else id) (eval_trm (Map.empty(attrs [\<mapsto>] w)) t1 = eval_trm (Map.empty(attrs [\<mapsto>] w)) t2)"
    from Cons.prems(1) Val have wmj: "wmi \<le> j" and lw: "length w = length attrs"
      and vo: "valid_outputs wmi (length attrs) outs" by auto
    obtain o1 M1 where s1: "step (filtereq_op attrs neg t1 t2) (input.Val k\<^sub>0 j w) = (o1, M1)" by fastforce
    obtain o2 M2 where s2: "steps M1 (map (oi k\<^sub>0) outs) = (o2, M2)" by fastforce
    from Cons.prems(2) Val s1 s2 have outM: "out = o1 @ o2" "M = M2" by (simp_all add: steps_Cons)
    have o1: "o1 = (if ?p then [output.Val j w] else [])" and M1: "M1 = filtereq_op attrs neg t1 t2"
      using s1 by (auto simp: filtereq_op.simps Let_def split: if_splits)
    from Cons.hyps[OF vo s2[unfolded M1]] obtain
      vo2: "valid_outputs wmi (length attrs) o2"
      and M2: "M2 = filtereq_op attrs neg t1 t2"
      and val2: "{(v, i). output.Val i v \<in> set o2} = FILTER neg t1 t2 attrs {(v, i). output.Val i v \<in> set outs}"
      and adv2: "valid_Adv {i. output.Adv i \<in> set o2} wmi (Max (insert wmi {i. output.Adv i \<in> set outs}))"
      by blast
    have FL: "FILTER neg t1 t2 attrs {(v, i). output.Val i v \<in> set (x # outs)}
            = (if ?p then insert (w, j) else id) (FILTER neg t1 t2 attrs {(v, i). output.Val i v \<in> set outs})"
      by (auto simp: Val FILTER_def)
    have AD: "{i. output.Adv i \<in> set (x # outs)} = {i. output.Adv i \<in> set outs}" by (auto simp: Val)
    show ?thesis unfolding outM FL AD
      by (intro conjI)
         (use vo2 wmj lw M2 val2 adv2 in \<open>auto simp: o1\<close>)
  next
    case (Adv j)
    from Cons.prems(1) Adv have wmj: "wmi < j" and vo: "valid_outputs j (length attrs) outs" by auto
    obtain o1 M1 where s1: "step (filtereq_op attrs neg t1 t2) (input.Adv k\<^sub>0 j) = (o1, M1)" by fastforce
    obtain o2 M2 where s2: "steps M1 (map (oi k\<^sub>0) outs) = (o2, M2)" by fastforce
    from Cons.prems(2) Adv s1 s2 have outM: "out = o1 @ o2" "M = M2"
       apply (metis (no_types, lifting) fst_conv list.simps(9) oi.simps(2) snd_conv split_beta steps_Cons)
      by (metis (no_types, lifting) Adv Cons.prems(2) list.simps(9) oi.simps(2) s1 s2 snd_conv split_beta steps_Cons)
    have o1: "o1 = [output.Adv j]" and M1: "M1 = filtereq_op attrs neg t1 t2" using s1 by simp_all
    from Cons.hyps[OF vo s2[unfolded M1]] obtain
      vo2: "valid_outputs j (length attrs) o2"
      and M2: "M2 = filtereq_op attrs neg t1 t2"
      and val2: "{(v, i). output.Val i v \<in> set o2} = FILTER neg t1 t2 attrs {(v, i). output.Val i v \<in> set outs}"
      and adv2: "valid_Adv {i. output.Adv i \<in> set o2} j (Max (insert j {i. output.Adv i \<in> set outs}))"
      by blast
    have FL: "FILTER neg t1 t2 attrs {(v, i). output.Val i v \<in> set (x # outs)}
            = FILTER neg t1 t2 attrs {(v, i). output.Val i v \<in> set outs}" by (auto simp: Adv FILTER_def)
    have AD: "{i. output.Adv i \<in> set (x # outs)} = insert j {i. output.Adv i \<in> set outs}" by (auto simp: Adv)
    have MX: "Max (insert wmi (insert j {i. output.Adv i \<in> set outs})) = Max (insert j {i. output.Adv i \<in> set outs})"
      using wmj fin by (subst Max.insert) (auto simp: max_def, meson Max_ge finite_insert insertCI less_imp_le_nat order_trans)
    show ?thesis unfolding outM FL AD MX
      by (intro conjI)
         (use vo2 wmj M2 val2 adv2 fin in \<open>auto simp: o1 valid_Adv_def\<close>)
  qed
qed

lemma oooverdicts_FilterEq:
  assumes t1: "Formula.fv_trm t1 \<subseteq> FV_tra \<alpha>" and t2: "Formula.fv_trm t2 \<subseteq> FV_tra \<alpha>"
  shows "oooverdicts \<pi> (FilterEq \<alpha> neg t1 t2) = FILTER neg t1 t2 (fv_tra \<alpha>) (oooverdicts \<pi> \<alpha>)"
proof (intro set_eqI iffI)
  fix x assume "x \<in> oooverdicts \<pi> (FilterEq \<alpha> neg t1 t2)"
  then obtain v i where x: "x = (map (the \<circ> v) (fv_tra \<alpha>), i)"
    and mon: "ooomon \<pi> v i \<alpha>" and pred: "(if neg then Not else id) (eval_trm v t1 = eval_trm v t2)"
    and dom: "FV_tra \<alpha> \<subseteq> dom v"
    unfolding oooverdicts_def using fv_tra_FilterEq[OF t1 t2] FV_tra_FilterEq[OF t1 t2] by auto
  have "(map (the \<circ> v) (fv_tra \<alpha>), i) \<in> oooverdicts \<pi> \<alpha>"
    unfolding oooverdicts_def using mon dom by blast
  moreover have "(if neg then Not else id)
      (eval_trm (Map.empty(fv_tra \<alpha> [\<mapsto>] map (the \<circ> v) (fv_tra \<alpha>))) t1
       = eval_trm (Map.empty(fv_tra \<alpha> [\<mapsto>] map (the \<circ> v) (fv_tra \<alpha>))) t2)"
    using pred dom t1 t2 by (simp add: eval_trm_tuple set_fv_tra)
  ultimately show "x \<in> FILTER neg t1 t2 (fv_tra \<alpha>) (oooverdicts \<pi> \<alpha>)"
    unfolding FILTER_def x by simp
next
  fix x assume "x \<in> FILTER neg t1 t2 (fv_tra \<alpha>) (oooverdicts \<pi> \<alpha>)"
  then obtain u i where x: "x = (u, i)" and mem: "(u, i) \<in> oooverdicts \<pi> \<alpha>"
    and pred: "(if neg then Not else id)
       (eval_trm (Map.empty(fv_tra \<alpha> [\<mapsto>] u)) t1 = eval_trm (Map.empty(fv_tra \<alpha> [\<mapsto>] u)) t2)"
    unfolding FILTER_def by auto
  from mem obtain v where u: "u = map (the \<circ> v) (fv_tra \<alpha>)" and mon: "ooomon \<pi> v i \<alpha>"
    and dom: "FV_tra \<alpha> \<subseteq> dom v" unfolding oooverdicts_def by auto
  have "(if neg then Not else id) (eval_trm v t1 = eval_trm v t2)"
    using pred dom t1 t2 unfolding u by (simp add: eval_trm_tuple set_fv_tra)
  with mon dom show "x \<in> oooverdicts \<pi> (FilterEq \<alpha> neg t1 t2)"
    unfolding oooverdicts_def x u using fv_tra_FilterEq[OF t1 t2] FV_tra_FilterEq[OF t1 t2] by auto
qed


lemma step_comp_op_1_filtereq:
  "step (comp_op (\<lambda>k::1. N) (filtereq_op attrs neg t1 t2)) input =
   (fst (steps (filtereq_op attrs neg t1 t2) (map (oi 0) (fst (step N input)))),
    comp_op (\<lambda>k. snd (step N input))
            (snd (steps (filtereq_op attrs neg t1 t2) (map (oi 0) (fst (step N input))))))"
  by (cases input) (simp_all add: fun_upd_1 enum_1 steps_Cons Let_def split_beta)

end
