theory Union
  imports
    Base
begin
primcorec union_op :: "(2 \<Rightarrow> tp) \<Rightarrow> (2 \<Rightarrow> nat list) \<Rightarrow> (tp \<rightharpoonup> 'a list set) \<Rightarrow> 'a binary_operator" where
  "union_op f attrs X = Op (\<lambda>i. case i of
     input.Val k i v \<Rightarrow>
      let v' = if k = 1 then v else perm_tuple (attrs 2) (attrs 1) v in
      (if v' \<in> (case X i of Some X \<Rightarrow> X | None \<Rightarrow> {})
       then [] else [output.Val i v'],
       union_op f attrs (X(i \<mapsto> (case X i of Some X \<Rightarrow> Set.insert v' X | None \<Rightarrow> {v'}))))
   | input.Adv k i \<Rightarrow> let f' = f(k := i); m = min (f' 1) (f' 2)
       in (if min (f 1) (f 2) < m then [output.Adv m] else [], union_op f' attrs (clean_up_buffer X m))
   | input.TS i t \<Rightarrow> ([], union_op f attrs X))"

definition "wf_unioni wm_\<alpha> wm_\<beta> ooov \<alpha> \<beta> f attrs X \<longleftrightarrow>
  f (1 :: 2) = wm_\<alpha> \<and>
  f (2 :: 2) = wm_\<beta> \<and>
  attrs (1 :: 2) = fv_tra \<alpha> \<and>
  attrs (2 :: 2) = fv_tra \<beta> \<and>
  FV_tra \<alpha> = FV_tra \<beta> \<and>
  length (attrs 1) = length (attrs 2) \<and>
  distinct (attrs 1) \<and> distinct (attrs 2) \<and>
  (\<forall>v u. (v,u) \<in> ooov \<longrightarrow> length v = length (attrs 1)) \<and>
  {(v, tp). v \<in> case_option {} id (X tp)} = {(v, tp) \<in> ooov. tp \<ge> min wm_\<alpha> wm_\<beta>}"

lemma wf_unioni_clean:
   "wf_unioni wm_\<alpha> wm_\<beta> ooov \<alpha> \<beta> f attrs bufs \<Longrightarrow>
    wm_\<alpha>' = wm_\<alpha> \<Longrightarrow>
    wm_\<beta>' = wm_\<beta> \<Longrightarrow>
    (length o fst) ` ooov' \<subseteq> {length (fv_tra \<alpha>)} \<Longrightarrow>
    \<forall>tp. tp \<ge> min wm_\<alpha> wm_\<beta> \<longrightarrow> (\<forall>v. (v, tp) \<in> ooov \<longleftrightarrow> (v, tp) \<in> ooov') \<Longrightarrow>
   wf_unioni wm_\<alpha>' wm_\<beta>' ooov' \<alpha> \<beta> f attrs bufs"
  by (auto simp add: wf_unioni_def)

definition "UNION attrs A B = A \<union> map_prod (perm_tuple (attrs 2) (attrs 1)) id ` B"

definition "wf_union \<pi> \<alpha> \<beta> f attrs X \<longleftrightarrow>
  f (1 :: 2) = wm \<pi> \<alpha> \<and>
  f (2 :: 2) = wm \<pi> \<beta> \<and>
  attrs (1 :: 2) = fv_tra \<alpha> \<and>
  attrs (2 :: 2) = fv_tra \<beta> \<and>
  FV_tra \<alpha> = FV_tra \<beta> \<and>
  length (attrs 1) = length (attrs 2) \<and> 
  distinct (attrs 1) \<and> distinct (attrs 2) \<and>
  {(v, tp). v \<in> case_option {} id (X tp)} = 
    {(v, tp) \<in> UNION attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>). 
    tp \<ge> min (wm \<pi> \<alpha>) (wm \<pi> \<beta>)}"


lemma wf_unioni_init: "wf_union \<pi> \<alpha> \<beta> f attrs X \<Longrightarrow>
  wf_unioni (wm \<pi> \<alpha>) (wm \<pi> \<beta>) (UNION attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)) \<alpha> \<beta> f attrs X"
  unfolding wf_unioni_def wf_union_def oooverdicts_def UNION_def perm_tuple_def
  by auto
      
lemma union_op_step_Val:
  "wf_unioni wm_\<alpha> wm_\<beta> ooov \<alpha> \<beta> f attrs X \<Longrightarrow> if k = 1 then wm_\<alpha> \<le> i else wm_\<beta> \<le> i \<Longrightarrow>
   length v = length (fv_tra \<alpha>) \<Longrightarrow>
   v' = (if k = 1 then v else perm_tuple (attrs 2) (attrs 1) v) \<Longrightarrow>
   step (union_op f attrs X) (input.Val k i v) = (out, M) \<Longrightarrow>
   \<exists>X'. M = union_op f attrs X' \<and>
     wf_unioni wm_\<alpha> wm_\<beta> (insert (v', i) ooov) \<alpha> \<beta> f attrs X' \<and>
     set out = (if (v', i) \<in> ooov then {} else {output.Val i v'})"
  unfolding union_op.simps input.case if_True simp_thms prod.inject
  apply (erule conjE)
  apply hypsubst_thin
  apply (rule exI conjI refl)+
  apply (unfold wf_unioni_def)
  apply (erule conjE)+
   apply (intro conjI)
          apply simp
         apply blast
    apply blast
   apply (clarsimp split: if_splits option.splits;
     intro impI conjI set_eqI iffI allI; (elim CollectE case_prodE conjE)?; hypsubst_thin)
  subgoal by fastforce
  subgoal by fastforce
  subgoal 
    by (auto simp: set_eq_iff)
  subgoal
    by simp
  subgoal
    by auto
  subgoal
    apply (auto simp: set_eq_iff min_le_iff_disj split: option.splits)
    subgoal by fastforce
    subgoal by fastforce
    done
  subgoal
    apply (auto simp: min_le_iff_disj split: option.splits)
    subgoal
      by (smt (verit, best) Collect_mono_iff not_None_eq prod.case)
    subgoal
      by (smt (verit, best) Collect_mono_iff not_None_eq prod.case)
    subgoal
      by (smt (verit, best) Collect_mono_iff not_None_eq prod.case)
    subgoal
      by (smt (verit, best) Collect_mono_iff not_None_eq prod.case)
    done
  done

lemma UNION_insert_left[simp]: "UNION attrs (insert x A) B = insert x (UNION attrs A B)"
  by (auto simp: UNION_def)
lemma UNION_insert_right[simp]: "UNION attrs A (insert x B) = insert (map_prod (perm_tuple (attrs 2) (attrs 1)) id x) (UNION attrs A B)"
  by (auto simp: UNION_def)

lemma union_op_step_Adv:
  "wf_unioni wm_\<alpha> wm_\<beta> ooov \<alpha> \<beta> f attrs X \<Longrightarrow> if k = 1 then wm_\<alpha> < i else wm_\<beta> < i \<Longrightarrow>
   step (union_op f attrs X) (input.Adv k i) = (out, M) \<Longrightarrow>
   \<exists>f' X'.      
     M = union_op f' attrs X' \<and>
     (let wm_\<alpha>' = (if k = 1 then i else wm_\<alpha>); wm_\<beta>' = (if k = 2 then i else wm_\<beta>) in
     wf_unioni wm_\<alpha>' wm_\<beta>' {(v,j) \<in> ooov. j \<ge> min (f' 1) (f' 2)} \<alpha> \<beta> f' attrs X' \<and>
     out = (if min wm_\<alpha>' wm_\<beta>' > min wm_\<alpha> wm_\<beta> then [output.Adv (min wm_\<alpha>' wm_\<beta>')] else [])) \<and>
     f' = f(k:=i)  \<and> X' = clean_up_buffer X (min (f' 1) (f' 2))"
  unfolding union_op.simps input.case simp_thms prod.inject Let_def
  apply (erule conjE)
  apply hypsubst_thin
  apply (rule exI conjI refl)+
   apply (unfold wf_unioni_def)
   apply (erule conjE)+
   apply (intro conjI)
             apply (auto split: option.splits dest!: not1_2_eq_2 not2_2_eq_1)
     apply (smt (verit) order.trans mem_Collect_eq min_le_iff_disj prod.case order_less_imp_le)
    apply (smt (verit) order.trans mem_Collect_eq min_le_iff_disj prod.case order_less_imp_le)     apply (smt (verit) order.trans mem_Collect_eq min_le_iff_disj prod.case order_less_imp_le)
  apply (smt (verit) order.trans mem_Collect_eq min_le_iff_disj prod.case order_less_imp_le)
  done

lemma union_op_step_TS:
  "wf_unioni wm_\<alpha> wm_\<beta> ooov \<alpha> \<beta> f attrs X \<Longrightarrow>
   step (union_op f attrs X) (input.TS i ts) = (out, M) \<Longrightarrow>
   M = union_op f attrs X \<and> wf_unioni wm_\<alpha> wm_\<beta> ooov \<alpha> \<beta> f attrs X \<and> out = []"
  unfolding union_op.simps input.case by blast

lemma UNION_empty[simp]: "UNION attrs A {} = A" "UNION attrs {} B = map_prod (perm_tuple (attrs 2) (attrs 1)) id ` B"
  by (auto simp: UNION_def)
lemma UNION_union[simp]:
  "UNION attrs (A \<union> B) C = UNION attrs A C \<union> UNION attrs B C"
  "UNION attrs A (B \<union> C) = UNION attrs A B \<union> UNION attrs A C"
  by (auto simp: UNION_def)

lemma union_op_steps:
  "wf_unioni wm_\<alpha> wm_\<beta> ooov \<alpha> \<beta> f attrs X \<Longrightarrow> valid_inputs f attrs is \<Longrightarrow>
   steps (union_op f attrs X) is = (out, M) \<Longrightarrow>
   valid_outputs (min wm_\<alpha> wm_\<beta>) (length (attrs 1)) out \<and>
   (\<exists>f' X'. M = union_op f' attrs X' \<and>
     wf_unioni
     (Max (insert wm_\<alpha> {i. input.Adv 1 i \<in> set is}))
     (Max (insert wm_\<beta> {i. input.Adv 2 i \<in> set is})) 
     (ooov \<union> (UNION attrs {(v, i). input.Val 1 i v \<in> set is} {(v, i). input.Val 2 i v \<in> set is})) \<alpha> \<beta> f' attrs X') \<and>
   {(v, i). output.Val i v \<in> set out} = UNION attrs {(v,i). input.Val 1 i v \<in> set is} {(v,i). input.Val 2 i v \<in> set is} - ooov \<and>
   valid_Adv {i. output.Adv i \<in> set out} (min wm_\<alpha> wm_\<beta>)
     (min (Max (insert wm_\<alpha> {i. input.Adv 1 i \<in> set is})) (Max (insert wm_\<beta> {i. input.Adv 2 i \<in> set is})) )"
proof (induct f attrs "is" arbitrary: X out M wm_\<alpha> wm_\<beta> ooov rule: valid_inputs.induct)
  case (1 f attrs)
  then show ?case 
    unfolding UNION_def by auto
next
  case (2 f attrs k i v "is" X out M wm_\<alpha> wm_\<beta> ooov)
  let ?v = "if k = 1 then v else perm_tuple (attrs 2) (attrs 1) v"
  from 2 have wm_alt: "wm_\<alpha> = f 1" "wm_\<beta> = f 2"
    by (metis wf_unioni_def)+
  moreover have wm_lt: "if k = 1 then wm_\<alpha> \<le> i else wm_\<beta> \<le> i"
    using "2.prems"(2) exhaust_2' wm_alt(1,2) by auto
  moreover have lengths:"length v = length (fv_tra \<alpha>)"
    by (smt (verit) "2.prems"(1,2) exhaust_2' valid_inputs.simps(2) wf_unioni_def)
  then obtain out' M' where out'_M': "step (union_op f attrs X) (input.Val k i v) = (out', M')"
    by fastforce
  then obtain X' where step1: "M' = union_op f attrs X'"
     "wf_unioni wm_\<alpha> wm_\<beta> (insert (?v, i) ooov) \<alpha> \<beta> f attrs X'"
     "set out' = (if (?v, i) \<in> ooov then {} else {output.Val i ?v})"
    using wm_lt lengths 2(3) union_op_step_Val[where k=k and i=i and v=v and out=out' and M=M', OF 2(2)]
    by (auto simp: wm_alt dest!: not1_2_eq_2 split: if_splits)
  from 2(3) 2(1)[OF step1(2) _ prod.collapse[symmetric]] obtain f'' X'' where steps:
    "valid_outputs (min wm_\<alpha> wm_\<beta>) (length (attrs 1)) (fst (steps (union_op f attrs X') is))"
    "snd (steps (union_op f attrs X') is) = union_op f'' attrs X''"
    "wf_unioni (Max (insert wm_\<alpha> {i. input.Adv 1 i \<in> set is})) (Max (insert wm_\<beta> {i. input.Adv 2 i \<in> set is}))
       ((insert (?v, i) ooov) \<union>
        UNION attrs {(v, i). input.Val 1 i v \<in> set is} {(v, i). input.Val 2 i v \<in> set is})
       \<alpha> \<beta> f'' attrs X''"
    "{(v, i). output.Val i v \<in> set (fst (steps (union_op f attrs X') is))} =
      UNION attrs {(v, i). input.Val 1 i v \<in> set is} {(v, i). input.Val 2 i v \<in> set is} -
      insert (?v, i) ooov"
    "valid_Adv
     {i. output.Adv i \<in> set (fst (steps (union_op f attrs X') is))}
     (min wm_\<alpha> wm_\<beta>)
     (min (Max (insert wm_\<alpha> {i. input.Adv 1 i \<in> set is}))
       (Max (insert wm_\<beta> {i. input.Adv 2 i \<in> set is})))"
    by auto
  have *: "ooov \<union> {(v, i). input.Val k i v \<in> set is} =
    ooov \<union> {(v, i). input.Val k i v \<in> set is}" for ooov k
    by auto
  have **: "{(v',i'). input.Val k' i' v' \<in> set (input.Val k i v # is)} = 
    (if k = k' then insert (v, i) {(v, i). input.Val k' i v \<in> set is} else {(v, i). input.Val k' i v \<in> set is})" for k' :: 2
    by auto
  from 2(3,4) out'_M' step1(1,3) steps show ?case
    unfolding **
    by (cases "k = 1")
      (auto simp: * steps_Cons wm_alt set_eq_iff image_iff split_beta
          if_distrib[where f = "\<lambda>X. output.Val _ _ \<in> X"] verit_ite_simplify(11)
        dest!: not1_2_eq_2 intro!: valid_outputs_Vals exI[where x=f''] exI[where x=X'']
        simp del: fv_tra_simps cong: if_cong)
next
  case (3 f attrs k i "is" X out M wm_\<alpha> wm_\<beta> ooov)
  let ?wm_\<alpha> = "if k = 1 then i else wm_\<alpha>"
  let ?wm_\<beta> = "if k = 2 then i else wm_\<beta>"
  let ?m = "min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>)"
  from 3 have wm_alt: "wm_\<alpha> = f 1" "wm_\<beta> = f 2"
    by (metis wf_unioni_def)+
  then obtain out' M' where out'_M': 
    "step (union_op f attrs X) (input.Adv k i) = (out', M')"
    by simp
  then obtain f' X' where step1:
    "M' = union_op f' attrs X'"
    "wf_unioni ?wm_\<alpha> ?wm_\<beta> {(v,j) \<in> ooov. min (f' 1) (f' 2) \<le> j} \<alpha> \<beta> f' attrs X'"
    "out' = (if ?m > min wm_\<alpha> wm_\<beta> then [output.Adv ?m] else [])"
    and f'_f: "f' = f(k := i)"
    and X'_buf: "X' = clean_up_buffer X (min (f' 1) (f' 2))"
    using 3(3) union_op_step_Adv[OF 3(2) _ out'_M']
    by (auto simp: wm_alt clean_up_buffer2_def Let_def dest!: not1_2_eq_2 split: if_splits)
  have set_out: "set out = (if ?m > min wm_\<alpha> wm_\<beta> then {output.Adv ?m} else {}) \<union> set (fst (steps (union_op f' attrs X') is))"
    using 3(4) out'_M' step1(3)
    unfolding steps_Cons
    by (auto simp add: Let_def split_beta f'_f X'_buf)
  from 3(3) 3(1)[OF step1(2)[unfolded f'_f] _ prod.collapse[symmetric]] obtain f'' X'' where steps:
     "valid_outputs ?m (length (attrs 1)) (fst (steps (union_op f' attrs X') is))"
     "snd (steps (union_op f' attrs X') is) = union_op f'' attrs X''"
     "wf_unioni
            (Max (insert ?wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)}))
            (Max (insert ?wm_\<beta> {ia.  input.Adv 2 ia \<in> set (input.Adv k i # is)}))
            ({(v,j) \<in> ooov. min (f' 1) (f' 2) \<le> j} \<union> UNION attrs {(v, i). input.Val 1 i v \<in> set is} {(v, i). input.Val 2 i v \<in> set is})
            \<alpha> \<beta> f'' attrs X''"
    "{(v, i). output.Val i v \<in> set (fst (steps (union_op f' attrs X') is))} =
        UNION attrs {(v, i). input.Val 1 i v \<in> set is} {(v, i). input.Val 2 i v \<in> set is} -
      {(v, j). (v, j) \<in> ooov \<and> min (f' 1) (f' 2) \<le> j}"
    "valid_Adv {ia. output.Adv ia \<in> set (fst (steps (union_op f' attrs X') is))}
     (min ?wm_\<alpha> ?wm_\<beta>)
     (min (Max (insert ?wm_\<alpha> {i. input.Adv 1 i \<in> set is})) (Max (insert ?wm_\<beta> {i. input.Adv 2 i \<in> set is})))"
    by (auto simp del: fun_upd_apply simp add: f'_f Collect_disj_eq split: if_splits)

    moreover have "valid_outputs (min wm_\<alpha> wm_\<beta>) (length (attrs 1)) out"
    using
      steps(1) step1(3) 3(3)
      3(4)[symmetric, THEN arg_cong[where f=fst]]
      out'_M'[symmetric, THEN arg_cong[where f=fst]]
    by (auto simp: steps_Cons split_beta f'_f X'_buf wm_alt split: if_splits)
  ultimately show ?case
    using step1(1,3) 3(3)
      3(4)[symmetric, THEN arg_cong[where f=fst]]
      3(4)[symmetric, THEN arg_cong[where f=snd]]
      out'_M'[symmetric, THEN arg_cong[where f=fst]]
      out'_M'[symmetric, THEN arg_cong[where f=snd]]
    using [[simproc add: finite_Collect]]
    apply (intro conjI)
    subgoal
      by auto
    subgoal premises prems
      using prems(1-4,6-)
      apply (auto simp add: steps_Cons Let_def Collect_disj_eq wm_alt
          split: if_splits prod.splits
          intro!: exI[where x = f''] exI[where x = X''])
          apply (erule wf_unioni_clean; auto?)
               apply (subst Max_insert_insert; auto simp: finite_vimageI inj_on_def)
               apply (smt (verit, best) 3(2) length_fv_tra prod.simps(2) wf_unioni_def)
      subgoal
        apply (auto simp: UNION_def dest: valid_inputs_Val_length)
         apply (drule (1) valid_inputs_Val_length; metis 3(2) length_fv_tra wf_unioni_def)
        apply (drule (1) valid_inputs_Val_length; metis 3(2) length_fv_tra wf_unioni_def)
        done
      subgoal
        by (auto simp: f'_f finite_adv Max_ge_iff elim!: order_trans[rotated])
         apply (erule wf_unioni_clean; auto?)
              apply (subst Max_insert_insert; auto simp: finite_vimageI inj_on_def)
           apply (smt (verit, best) 3(2) length_fv_tra prod.simps(2) wf_unioni_def)
      subgoal
        apply (auto simp: UNION_def dest: valid_inputs_Val_length)
         apply (drule (1) valid_inputs_Val_length; metis 3(2) length_fv_tra wf_unioni_def)
        apply (drule (1) valid_inputs_Val_length; metis 3(2) length_fv_tra wf_unioni_def)
        done
      subgoal
        by (auto simp: f'_f finite_adv Max_ge_iff elim!: order_trans[rotated])
         apply (erule wf_unioni_clean; auto?)
              apply (subst Max_insert_insert; auto simp: finite_vimageI inj_on_def)
           apply (smt (verit, best) 3(2) length_fv_tra prod.simps(2) wf_unioni_def)
      subgoal
        apply (auto simp: UNION_def dest: valid_inputs_Val_length)
         apply (drule (1) valid_inputs_Val_length; metis 3(2) length_fv_tra wf_unioni_def)
        apply (drule (1) valid_inputs_Val_length; metis 3(2) length_fv_tra wf_unioni_def)
        done
      subgoal
        by (auto simp: f'_f finite_adv Max_ge_iff elim!: order_trans[rotated])
        apply (erule wf_unioni_clean; auto?)
              apply (subst Max_insert_insert; auto simp: finite_vimageI inj_on_def)
           apply (smt (verit, best) 3(2) length_fv_tra prod.simps(2) wf_unioni_def)
      subgoal
        apply (auto simp: UNION_def dest: valid_inputs_Val_length)
         apply (drule (1) valid_inputs_Val_length; metis 3(2) length_fv_tra wf_unioni_def)
        apply (drule (1) valid_inputs_Val_length; metis 3(2) length_fv_tra wf_unioni_def)
        done
      subgoal
        by (auto simp: f'_f finite_adv Max_ge_iff elim!: order_trans[rotated])
         apply (erule wf_unioni_clean; auto?)
           apply (smt (verit, best) 3(2) length_fv_tra prod.simps(2) wf_unioni_def)
      subgoal
        apply (auto simp: UNION_def dest: valid_inputs_Val_length)
         apply (drule (1) valid_inputs_Val_length; metis 3(2) length_fv_tra wf_unioni_def)
        apply (drule (1) valid_inputs_Val_length; metis 3(2) length_fv_tra wf_unioni_def)
        done
      subgoal
        by (auto simp: f'_f finite_adv Max_ge_iff elim!: order_trans[rotated])
      done
    subgoal premises prems
      using prems(4) unfolding set_out
      apply (elim box_equals)
       apply simp
      subgoal
        using 3(3) valid_inputs_Val_above[of f' attrs "is"]
        by (fastforce simp: UNION_def f'_f)
      done
    subgoal premises prems
      using prems(5) unfolding set_out f'_f
      apply (split if_splits)
      apply (intro conjI impI)
      apply (elim valid_Adv_mono)
                apply (rule refl)
               apply (rule refl)
              apply (simp add: finite_vimageI inj_on_def)
              apply (simp add: finite_vimageI inj_on_def)
             apply (simp add: finite_vimageI inj_on_def)
            apply assumption
           apply fastforce
          apply fastforce
         apply fast
        apply (rule refl)
       apply (cases "k = 1"; auto simp: insert_Collect_compr)
      using prems(9)
      apply (cases "k = 1"; auto simp: insert_Collect_compr min_less_iff_disj wm_alt not_less split: if_splits)
       apply (subst Max_insert_insert)
        apply (simp add: finite_vimageI inj_on_def)
       apply simp
      apply (subst Max_insert_insert)
       apply (simp add: finite_vimageI inj_on_def)
      apply simp
      done
    done
next 
  case (4 f attrs tp ts "is")
  obtain o1 M1 where s1: "step (union_op f attrs X) (input.TS tp ts) = (o1, M1)" by fastforce
  from union_op_step_TS[OF "4.prems"(1) s1] have e: "M1 = union_op f attrs X" "o1 = []" by auto
  from e s1 "4.prems"(3) have sis: "steps (union_op f attrs X) is = (out, M)" by (auto simp: steps_Cons)
  have vis: "valid_inputs f attrs is" using "4.prems"(2) by simp
  from 4(1)[OF "4.prems"(1) vis sis] show ?case by simp
qed


lemma oooverdicts_Union:
  "FV_tra \<alpha> = FV_tra \<beta> \<Longrightarrow>
  oooverdicts \<pi> (Union \<alpha> \<beta>) = UNION (\<lambda>k. if k = (1 :: 2) then fv_tra \<alpha> else fv_tra \<beta>) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)"
  unfolding oooverdicts_def UNION_def
  apply (auto simp: map_prod_def split_beta image_iff sane_union_idle perm_tuple_map)
  subgoal for v i
    apply (drule spec, erule disjE, drule spec, drule mp, assumption, drule mp, rule refl, blast)
    apply (erule notE)
    apply (auto simp: perm_tuple_map)
    done
  done

end
