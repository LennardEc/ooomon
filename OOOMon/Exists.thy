theory Exists
  imports Base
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
  have step': "(out, M) = (if (v', i) \<in> ooov then ([], exists_op attrs bufs)
       else ([output.Val i v'], exists_op attrs ?bufs'))"
    using assms(5) mem v' local.step
    by (auto simp add: step mem v'[symmetric]  split: if_split) (metis v')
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
      using vo2 wmj lw' M2 wf2 val2 o1 adv2
      by (intro conjI) auto
  next
    case (Adv j)
    from Cons.prems(2) Adv have wmj: "wmi < j" and vo: "valid_outputs j (length attrs) outs" by auto
    obtain o1 M1 where s1: "step (exists_op attrs bufs) (input.Adv k\<^sub>0 j) = (o1, M1)" by fastforce
    obtain o2 M2 where s2: "steps M1 (map (oi k\<^sub>0) outs) = (o2, M2)" by fastforce
    from Cons.prems(3) Adv s1 s2 have outM: "out = o1 @ o2" "M = M2"
      by (metis (no_types, lifting) fst_conv list.simps(9) oi.simps(2) snd_conv split_beta steps_Cons)
         (metis (no_types, lifting) Adv Cons.prems(3) list.simps(9) oi.simps(2) s1 s2 snd_conv split_beta steps_Cons)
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
            = Max (insert j {i. output.Adv i \<in> set outs})" using wmj fin 
      by (auto simp: max_def) (meson Max_ge finite_insert insertCI less_imp_le_nat order_trans)
    show ?thesis unfolding outM EX AD MX
      using vo2 wmj M2 wf2 val2 o1 adv2 wmj fin
      by (intro conjI) (auto simp: o1 valid_Adv_def subset_iff)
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

definition shift_fvs :: "nat list \<Rightarrow> nat list" where
  "shift_fvs xs = map (\<lambda>x. x - 1) (filter (\<lambda>x. 0 < x) xs)"

lemma shift_fvs_Nil[simp]: "shift_fvs [] = []"
  by (simp add: shift_fvs_def)
lemma shift_fvs_single[simp]: "shift_fvs [x] = (if 0 < x then [x - 1] else [])"
  by (simp add: shift_fvs_def)
lemma shift_fvs_append[simp]: "shift_fvs (xs @ ys) = shift_fvs xs @ shift_fvs ys"
  by (simp add: shift_fvs_def)
lemma shift_fvs_rev[simp]: "shift_fvs (rev xs) = rev (shift_fvs xs)"
  by (simp add: shift_fvs_def rev_map rev_filter)
lemma shift_fvs_concat: "shift_fvs (concat xss) = concat (map shift_fvs xss)"
  by (simp add: shift_fvs_def filter_concat map_concat o_def) (metis One_nat_def shift_fvs_def)
lemma in_set_shift_fvs_pos: "0 < x \<Longrightarrow> ((x - 1) \<in> set (shift_fvs xs)) = (x \<in> set xs)"
  by (auto simp: shift_fvs_def image_iff) (metis Suc_pred)

lemma shift_fvs_insert: "shift_fvs (List.insert x xs) = (if 0 < x then List.insert (x - 1) (shift_fvs xs) else shift_fvs xs)"
proof (cases "0 < x")
  case True show ?thesis
  proof (cases "x \<in> set xs")
    case True
    with \<open>0 < x\<close> have "(x - 1) \<in> set (shift_fvs xs)" using in_set_shift_fvs_pos by blast
    with \<open>x \<in> set xs\<close> \<open>0 < x\<close> show ?thesis by (simp add: List.insert_def)
  next
    case False
    with \<open>0 < x\<close> have "(x - 1) \<notin> set (shift_fvs xs)" using in_set_shift_fvs_pos by blast
    with \<open>x \<notin> set xs\<close> \<open>0 < x\<close> show ?thesis by (simp add: List.insert_def shift_fvs_def)
  qed
next
  case False then show ?thesis by (auto simp: List.insert_def shift_fvs_def)
qed

lemma shift_fvs_union[simp]:
  "shift_fvs (List.union xs ys) = List.union (shift_fvs xs) (shift_fvs ys)"
proof (induct xs arbitrary: ys)
  case Nil
  show ?case by (simp add: List.union_def)
next
  case (Cons a xs)
  have "shift_fvs (List.union (a # xs) ys) = shift_fvs (List.union xs (List.insert a ys))"
    by (simp add: List.union_def)
  also have "\<dots> = List.union (shift_fvs xs) (shift_fvs (List.insert a ys))"
    by (rule Cons.hyps)
  also have "\<dots> = List.union (shift_fvs xs)
                     (if 0 < a then List.insert (a - 1) (shift_fvs ys) else shift_fvs ys)"
    by (simp add: shift_fvs_insert)
  also have "\<dots> = List.union (shift_fvs (a # xs)) (shift_fvs ys)"
    by (cases "0 < a") (simp_all add: List.union_def shift_fvs_def)
  finally show ?case .
qed

lemma shift_fvs_sane_union[simp]:
  "shift_fvs (sane_union xs ys) = sane_union (shift_fvs xs) (shift_fvs ys)"
  by (simp add: sane_union_def)

lemma shift_fvs_remdups: "shift_fvs (remdups xs) = remdups (shift_fvs xs)"
  unfolding shift_fvs_def
  by (auto simp: remdups_filter[symmetric] map_remdups_inj inj_on_def)
     (smt (verit) Suc_pred inj_on_def map_remdups_inj mem_Collect_eq set_filter)

lemma shift_fvs_sane_remdups[simp]:
  "shift_fvs (sane_remdups xs) = sane_remdups (shift_fvs xs)"
  by (simp add: sane_remdups_def shift_fvs_remdups)

lemma fvi_trm_Suc: "fvi_trm (Suc b) t = shift_fvs (fvi_trm b t)"
  by (induct t) (auto simp: Suc_le_eq)

lemma fvi_tra_Suc: "fvi_tra (Suc b) \<alpha> = shift_fvs (fvi_tra b \<alpha>)"
  by (induct \<alpha> arbitrary: b)
     (auto simp: fvi_trm_Suc shift_fvs_concat o_def cong: map_cong)

lemma fv_tra_Exists_shift:
  "fv_tra (Exists \<alpha>) = map (\<lambda>x. x - 1) (filter (\<lambda>x. 0 < x) (fv_tra \<alpha>))"
  using fvi_tra_Suc[of 0 \<alpha>] by (simp add: fv_tra_def shift_fvs_def)
  
lemma exists_tuple:
  "perm_tuple (fv_tra \<alpha>) (filter (\<lambda>x. 0 < x) (fv_tra \<alpha>)) (map (the \<circ> w) (fv_tra \<alpha>))
   = map (the \<circ> (\<lambda>n. w (Suc n))) (fv_tra (Exists \<alpha>))"
proof -
  have "perm_tuple (fv_tra \<alpha>) (filter (\<lambda>x. 0 < x) (fv_tra \<alpha>)) (map (the \<circ> w) (fv_tra \<alpha>))
      = map (the \<circ> w) (filter (\<lambda>x. 0 < x) (fv_tra \<alpha>))"
      by (simp add: perm_tuple_def comp_def)
  also have "\<dots> = map (the \<circ> (\<lambda>n. w (Suc n))) (fv_tra (Exists \<alpha>))"
    unfolding fv_tra_Exists_shift map_map
    by (intro map_cong[OF refl]) (auto simp: comp_def)
  finally show ?thesis .
qed

lemma card_FV_tra_Exists: "card (FV_tra (Exists \<alpha>)) = length (filter (\<lambda>x. x \<noteq> 0) (fv_tra \<alpha>))"
  using distinct_card[OF distinct_fv_tra, of "Exists \<alpha>"] by (simp add: fv_tra_Exists_shift)

lemma oooverdicts_Exists:
  "oooverdicts \<pi> (Exists \<alpha>) = EXISTS (fv_tra \<alpha>) (oooverdicts \<pi> \<alpha>)"
proof (rule set_eqI, rule iffI)
  fix p
  assume "p \<in> oooverdicts \<pi> (Exists \<alpha>)"
  then obtain v i where p: "p = (map (the \<circ> v) (fv_tra (Exists \<alpha>)), i)"
    and mon0: "ooomon \<pi> v i (Exists \<alpha>)"
    and dom: "FV_tra (Exists \<alpha>) \<subseteq> dom v"
    unfolding oooverdicts_def by auto
  from mon0 obtain z where mon: "ooomon \<pi> (case_nat (Some z) v) i \<alpha>" by auto
  let ?w = "case_nat (Some z) v"
  have dom_w: "FV_tra \<alpha> \<subseteq> dom ?w"
    using dom by (auto simp: fvi_Suc subset_eq domIff split: nat.splits)
  have pre: "(map (the \<circ> ?w) (fv_tra \<alpha>), i) \<in> oooverdicts \<pi> \<alpha>"
    unfolding oooverdicts_def using mon dom_w by blast
  have tuple: "perm_tuple (fv_tra \<alpha>) (filter (\<lambda>x. x \<noteq> 0) (fv_tra \<alpha>)) (map (the \<circ> ?w) (fv_tra \<alpha>))
             = map (the \<circ> v) (fv_tra (Exists \<alpha>))"
    using exists_tuple[of \<alpha> ?w] by (simp add: comp_def)
  show "p \<in> EXISTS (fv_tra \<alpha>) (oooverdicts \<pi> \<alpha>)" unfolding EXISTS_def
  proof (rule image_eqI[OF _ pre])
    show "p = map_prod (perm_tuple (fv_tra \<alpha>) (filter (\<lambda>x. x \<noteq> 0) (fv_tra \<alpha>))) id (map (the \<circ> ?w) (fv_tra \<alpha>), i)"
      using p tuple by auto
  qed
next
  fix p
  assume "p \<in> EXISTS (fv_tra \<alpha>) (oooverdicts \<pi> \<alpha>)"
  then obtain q where q: "q \<in> oooverdicts \<pi> \<alpha>"
    and pq: "p = map_prod (perm_tuple (fv_tra \<alpha>) (filter (\<lambda>x. x \<noteq> 0) (fv_tra \<alpha>))) id q"
    unfolding EXISTS_def by auto
  from q obtain v i where q_eq: "q = (map (the \<circ> v) (fv_tra \<alpha>), i)"
    and mon: "ooomon \<pi> v i \<alpha>" and dom: "FV_tra \<alpha> \<subseteq> dom v"
    unfolding oooverdicts_def by auto
  let ?v' = "\<lambda>n. v (Suc n)"
  have tuple: "perm_tuple (fv_tra \<alpha>) (filter (\<lambda>x. x \<noteq> 0) (fv_tra \<alpha>)) (map (the \<circ> v) (fv_tra \<alpha>))
             = map (the \<circ> ?v') (fv_tra (Exists \<alpha>))"
    using exists_tuple[of \<alpha> v] by (simp add: comp_def)
  have p: "p = (map (the \<circ> ?v') (fv_tra (Exists \<alpha>)), i)"
    using pq q_eq by (metis q_eq pq tuple map_prod_simp id_def)
  have dom': "FV_tra (Exists \<alpha>) \<subseteq> dom ?v'"
    using dom by (auto simp: fvi_Suc subset_eq domIff)
  have mon': "ooomon \<pi> (case_nat (Some (the (v 0))) ?v') i \<alpha>"
    using mon dom by (smt (verit) domIff nat.case_eq_if nat.collapse ooomon_cong
        option.collapse set_fv_tra subset_eq)
  have monE: "ooomon \<pi> ?v' i (Exists \<alpha>)"
    using mon' by auto
  show "p \<in> oooverdicts \<pi> (Exists \<alpha>)"
    unfolding oooverdicts_def
    using monE dom' p by blast
qed

lemma wf_exists_existsi:
  "wf_exists \<pi> \<alpha> attrs bufs \<longleftrightarrow> wf_existsi (wm \<pi> \<alpha>) (oooverdicts \<pi> (Exists \<alpha>)) \<alpha> attrs bufs"
  by (auto simp: wf_exists_def wf_existsi_def oooverdicts_Exists)

end
