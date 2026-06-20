theory Exists
  imports
    Base
begin
primcorec exists_op :: "nat list \<Rightarrow> (tp \<rightharpoonup> 'a list set) \<Rightarrow> 'a unary_operator" where
  "exists_op attrs bufs = Op (\<lambda>i. case i of
      input.Val k i v \<Rightarrow> (let v' = perm_tuple attrs (filter (\<lambda>x. x \<noteq> 0) attrs) v
      in (if v' \<in> (case bufs i of Some x \<Rightarrow> x | None \<Rightarrow> {})
          then ([], exists_op attrs bufs)
          else ([output.Val i v'], exists_op attrs (bufs(i \<mapsto> (case bufs i of Some x \<Rightarrow> Set.insert v' x | None \<Rightarrow> {v'}))))))
    | input.Adv k i \<Rightarrow> ([output.Adv i], exists_op attrs (clean_up_buffer bufs i))
    | input.TS i t \<Rightarrow> ([], exists_op attrs bufs)
)"


definition "EXISTS attrs A = map_prod (perm_tuple attrs (filter (\<lambda>x. x \<noteq> 0) attrs)) id ` A"

definition "wf_existsi wmi ooov \<alpha> attrs bufs \<longleftrightarrow>
  attrs = fv_tra \<alpha> \<and>
  {(v, tp). v \<in> case_option {} id (bufs tp)} = {(v, tp) \<in> ooov. tp \<ge> wmi}"

definition "wf_exists \<pi> \<alpha> attrs bufs \<longleftrightarrow>
  attrs = fv_tra \<alpha> \<and>
  {(v, tp). v \<in> case_option {} id (bufs tp)} =
    {(v, tp) \<in> EXISTS attrs (oooverdicts \<pi> \<alpha>). tp \<ge> wm \<pi> \<alpha>}"



lemma exists_op_step_Adv:
  assumes wf: "wf_existsi wmi ooov \<alpha> attrs bufs" and lt: "wmi < i"
    and step: "step (exists_op attrs bufs) (input.Adv k i) = (out, M)"
  shows "\<exists>bufs'. M = exists_op attrs bufs' \<and>
     wf_existsi i ooov \<alpha> attrs bufs' \<and>
     bufs' = clean_up_buffer bufs i \<and>
     out = [output.Adv i]"
proof -
  from step have eqs: "out = [output.Adv i]" "M = exists_op attrs (clean_up_buffer bufs i)"
    by simp_all
  have "wf_existsi i ooov \<alpha> attrs (clean_up_buffer bufs i)"
    using wf[unfolded wf_existsi_def] lt
    unfolding wf_existsi_def
    by (auto split: option.splits simp: set_eq_iff) fastforce
  with eqs show ?thesis by blast
qed

lemma exists_op_step_Val:
  assumes wf: "wf_existsi wmi ooov \<alpha> attrs bufs" and le: "wmi \<le> i"
    and len: "length v = length attrs"
    and v': "v' = perm_tuple attrs (filter (\<lambda>x. x \<noteq> 0) attrs) v"
    and step: "step (exists_op attrs bufs) (input.Val k i v) = (out, M)"
  shows "\<exists>bufs'. M = exists_op attrs bufs' \<and>
     wf_existsi wmi (insert (v', i) ooov) \<alpha> attrs bufs' \<and>
     set out = (if (v', i) \<in> ooov then {} else {output.Val i v'})"
proof -
  have attrs: "attrs = fv_tra \<alpha>"
    using wf by (simp add: wf_existsi_def)
  have mem: "(v' \<in> (case bufs i of Some x \<Rightarrow> x | None \<Rightarrow> {})) = ((v', i) \<in> ooov)"
    using wf[unfolded wf_existsi_def] le 
    by (auto simp: set_eq_iff split: option.splits) force
  let ?bufs' = "bufs(i \<mapsto> (case bufs i of Some x \<Rightarrow> Set.insert v' x | None \<Rightarrow> {v'}))"
  have step': "(out, M) =
      (if (v', i) \<in> ooov then ([], exists_op attrs bufs)
       else ([output.Val i v'], exists_op attrs ?bufs'))"
    using step 
    apply (simp add: Let_def v'[symmetric] mem)
    using mem v' by fastforce
  show ?thesis
  proof (cases "(v', i) \<in> ooov")
    case True
    with step' have o: "out = []" and m: "M = exists_op attrs bufs" by simp_all
    show ?thesis using True wf o m by (auto simp: insert_absorb)
  next
    case False
    with step' have o: "out = [output.Val i v']" and m: "M = exists_op attrs ?bufs'" by simp_all
    have wfb: "wf_existsi wmi (insert (v', i) ooov) \<alpha> attrs ?bufs'"
      unfolding wf_existsi_def
      using attrs wf[unfolded wf_existsi_def] le
      by (auto simp: set_eq_iff split: option.splits if_splits) fastforce
      show ?thesis using o m wfb False by auto
  qed
qed

lemma exists_op_steps:
  "wf_existsi wmi ooov \<alpha> attrs bufs \<Longrightarrow>
   valid_outputs wmi (length attrs) outs \<Longrightarrow>
   steps (exists_op attrs bufs) (map (oi k\<^sub>0) outs) = (out, M) \<Longrightarrow>
   valid_outputs wmi (length (filter (\<lambda>x. x \<noteq> 0) attrs)) out \<and>
   (\<exists>bufs'. M = exists_op attrs bufs' \<and>
      wf_existsi (Max (insert wmi {i. output.Adv i \<in> set outs}))
        (ooov \<union> EXISTS attrs {(v, i). output.Val i v \<in> set outs}) \<alpha> attrs bufs') \<and>
   {(v, i). output.Val i v \<in> set out} = EXISTS attrs {(v, i). output.Val i v \<in> set outs} - ooov \<and>
   valid_Adv {i. output.Adv i \<in> set out} wmi (Max (insert wmi {i. output.Adv i \<in> set outs}))"
proof (induct outs arbitrary: wmi ooov bufs out M)
  case Nil
  then show ?case by (auto simp: EXISTS_def)
next
  case (Cons x outs)
  have fin: "finite {i. output.Adv i \<in> set outs}"
    by (rule finite_subset[of _ "tp_of ` set outs"]) (force simp: image_iff)+
  show ?case
  proof (cases x)
    case (Val j w)
    define w' where "w' = perm_tuple attrs (filter (\<lambda>x. x \<noteq> 0) attrs) w"
    from Cons.prems(2) Val have wmj: "wmi \<le> j" and lw: "length w = length attrs"
      and vo: "valid_outputs wmi (length attrs) outs" by auto
    obtain o1 M1 where s1: "step (exists_op attrs bufs) (input.Val k\<^sub>0 j w) = (o1, M1)" by fastforce
    obtain o2 M2 where s2: "steps M1 (map (oi k\<^sub>0) outs) = (o2, M2)" by fastforce
    from Cons.prems(3) Val s1 s2 have outM: "out = o1 @ o2" "M = M2" by (simp_all add: steps_Cons)
    from exists_op_step_Val[OF Cons.prems(1) wmj lw w'_def s1] obtain bufs1 where
      M1: "M1 = exists_op attrs bufs1"
      and wf1: "wf_existsi wmi (insert (w', j) ooov) \<alpha> attrs bufs1"
      and o1: "o1 = (if (w', j) \<in> ooov then [] else [output.Val j w'])"
      by (smt (verit) exists_op.sel fst_conv input.case(1) insert_absorb
          list.inject list.set_cases list.simps(15) s1 set_empty2
          set_inc)
    from Cons.hyps[OF wf1 vo s2[unfolded M1]] obtain bufs2 where
      vo2: "valid_outputs wmi (length (filter (\<lambda>x. x \<noteq> 0) attrs)) o2"
      and M2: "M2 = exists_op attrs bufs2"
      and wf2: "wf_existsi (Max (insert wmi {i. output.Adv i \<in> set outs}))
              (insert (w', j) ooov \<union> EXISTS attrs {(v, i). output.Val i v \<in> set outs}) \<alpha> attrs bufs2"
      and val2: "{(v, i). output.Val i v \<in> set o2}
              = EXISTS attrs {(v, i). output.Val i v \<in> set outs} - insert (w', j) ooov"
      and adv2: "valid_Adv {i. output.Adv i \<in> set o2} wmi (Max (insert wmi {i. output.Adv i \<in> set outs}))"
      by blast
    have lw': "length w' = length (filter (\<lambda>x. x \<noteq> 0) attrs)" by (simp add: w'_def perm_tuple_def)
    have EX: "EXISTS attrs {(v, i). output.Val i v \<in> set (x # outs)}
            = insert (w', j) (EXISTS attrs {(v, i). output.Val i v \<in> set outs})"
      by (auto simp: Val EXISTS_def w'_def map_prod_def image_iff)
    have AD: "{i. output.Adv i \<in> set (x # outs)} = {i. output.Adv i \<in> set outs}" by (auto simp: Val)
    show ?thesis unfolding outM EX AD
      apply (intro conjI)
      subgoal using vo2 wmj lw' by (auto simp: o1)
      subgoal using M2 wf2 by (auto simp: Un_insert_left Un_insert_right)
      subgoal using val2 o1 by (cases "(w', j) \<in> ooov") auto
      subgoal using adv2 by (auto simp: o1)
      done
  next
    case (Adv j)
    from Cons.prems(2) Adv have wmj: "wmi < j" and vo: "valid_outputs j (length attrs) outs" by auto
    obtain o1 M1 where s1: "step (exists_op attrs bufs) (input.Adv k\<^sub>0 j) = (o1, M1)" by fastforce
    obtain o2 M2 where s2: "steps M1 (map (oi k\<^sub>0) outs) = (o2, M2)" by fastforce
    from Cons.prems(3) Adv s1 s2 have outM: "out = o1 @ o2" "M = M2"
      apply (metis (no_types, lifting) fst_conv list.simps(9) oi.simps(2)
          snd_conv split_beta steps_Cons)
      by (metis (no_types, lifting) Adv Cons.prems(3) list.simps(9) oi.simps(2)
          s1 s2 snd_conv split_beta steps_Cons)
    from exists_op_step_Adv[OF Cons.prems(1) wmj s1] obtain bufs1 where
      M1: "M1 = exists_op attrs bufs1"
      and wf1: "wf_existsi j ooov \<alpha> attrs bufs1"
      and o1: "o1 = [output.Adv j]" by blast
    from Cons.hyps[OF wf1 vo s2[unfolded M1]] obtain bufs2 where
      vo2: "valid_outputs j (length (filter (\<lambda>x. x \<noteq> 0) attrs)) o2"
      and M2: "M2 = exists_op attrs bufs2"
      and wf2: "wf_existsi (Max (insert j {i. output.Adv i \<in> set outs}))
              (ooov \<union> EXISTS attrs {(v, i). output.Val i v \<in> set outs}) \<alpha> attrs bufs2"
      and val2: "{(v, i). output.Val i v \<in> set o2}
              = EXISTS attrs {(v, i). output.Val i v \<in> set outs} - ooov"
      and adv2: "valid_Adv {i. output.Adv i \<in> set o2} j (Max (insert j {i. output.Adv i \<in> set outs}))"
      by blast
    have EX: "EXISTS attrs {(v, i). output.Val i v \<in> set (x # outs)}
            = EXISTS attrs {(v, i). output.Val i v \<in> set outs}" by (auto simp: Adv)
    have AD: "{i. output.Adv i \<in> set (x # outs)} = insert j {i. output.Adv i \<in> set outs}" by (auto simp: Adv)
    have MX: "Max (insert wmi (insert j {i. output.Adv i \<in> set outs}))
            = Max (insert j {i. output.Adv i \<in> set outs})"
      using wmj fin 
      apply (subst Max.insert) 
        apply (auto simp: max_def)
      by (meson Max_ge finite_insert insertCI less_imp_le_nat
          order_trans)
    show ?thesis unfolding outM EX AD MX
      apply (intro conjI)
      subgoal using vo2 wmj by (auto simp: o1)
      subgoal using M2 wf2 by auto
      subgoal using val2 o1 by auto
      subgoal using adv2 wmj fin
        by (auto simp: o1 valid_Adv_def)
      done
  qed
qed



lemma EXISTS_Un: "EXISTS attrs (A \<union> B) = EXISTS attrs A \<union> EXISTS attrs B"
  by (auto simp: EXISTS_def)

lemma step_comp_op_1:
  "step (comp_op (\<lambda>k::1. N) (exists_op attrs bufs)) input =
   (fst (steps (exists_op attrs bufs) (map (oi 0) (fst (step N input)))),
    comp_op (\<lambda>k. snd (step N input))
            (snd (steps (exists_op attrs bufs) (map (oi 0) (fst (step N input))))))"
  by (cases input) (simp_all add: fun_upd_1 enum_1  steps_Cons Let_def split_beta)

end
