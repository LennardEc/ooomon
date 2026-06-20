theory Join
  imports
    Base
begin
fun join_keys where "join_keys kvs (x, c) s = (case_option None (\<lambda>v.
            case kvs x of None \<Rightarrow> Some (c # v) | Some d \<Rightarrow> if c = d then Some v else None) s)"

definition join_tuple :: "nat list \<Rightarrow> 'a list \<Rightarrow> nat list \<Rightarrow> 'a list \<Rightarrow> 'a list option" where
  "join_tuple a1 v1 a2 v2 =
     (let kvs = map_of (filter (\<lambda>(x, v). x \<in> set a2) (zip a1 v1));
          rhs = fold (join_keys kvs) (zip a2 v2) (Some [])
     in map_option (\<lambda>v. v1 @ rev v) rhs)"
  

definition join_with_buffer_lhs :: "nat list \<Rightarrow> 'a list list \<Rightarrow> nat list \<Rightarrow> 'a list \<Rightarrow> 'a list list" where 
  "join_with_buffer_lhs a1 vs a2 v2 = these (map (\<lambda>v1. join_tuple a1 v1 a2 v2) vs)"

definition join_with_buffer_rhs :: "nat list \<Rightarrow> 'a list \<Rightarrow> nat list \<Rightarrow> 'a list list \<Rightarrow> 'a list list" where 
  "join_with_buffer_rhs a1 v1 a2 vs = these (map (\<lambda>v2. join_tuple a1 v1 a2 v2) vs)"

primcorec join_op :: "(2 \<Rightarrow> tp) \<Rightarrow> (2 \<Rightarrow> nat list) \<Rightarrow> (2 \<Rightarrow> (tp \<rightharpoonup> 'a list list)) \<Rightarrow> 'a binary_operator" where
  "join_op f attrs bufs = Op (\<lambda>i. case i of 
    input.Val k i v \<Rightarrow> (
     let k' = (if k = 1 then 2 else 1);
         join_res = if k=1
           then join_with_buffer_rhs (attrs k) v (attrs k') (get_buf_epoch k' i bufs)
           else join_with_buffer_lhs (attrs k') (get_buf_epoch k' i bufs) (attrs k) v;
         bufs' = (if i \<ge> f k' then add_to_buf k i v bufs else bufs)
     in
      ((map (\<lambda>val. output.Val i val) join_res), join_op f attrs bufs'))
   | input.Adv k i \<Rightarrow> let f' = f(k := i); m = min (f' 1) (f' 2)
       in (if min (f 1) (f 2) < m then [output.Adv m] else [], join_op f' attrs (clean_up_buffer2 bufs (\<lambda>k'. if k = k' then 0 else i)))
   | input.TS i t \<Rightarrow> ([], join_op f attrs bufs))"

definition "wf_joini wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f attrs bufs \<longleftrightarrow>
  f (1 :: 2) = wm_\<alpha> \<and>
  f (2 :: 2) = wm_\<beta> \<and>
  attrs (1 :: 2) = fv_tra \<alpha> \<and>
  attrs (2 :: 2) = fv_tra \<beta> \<and>
  (\<forall>(v,_) \<in> ooov\<alpha>. length v = length (attrs 1)) \<and>
  (\<forall>(v,_) \<in> ooov\<beta>. length v = length (attrs 2)) \<and>
  {(v, tp). v \<in> case_option {} set (bufs (1 :: 2) tp)} = {(v, tp) \<in> ooov\<alpha>. tp \<ge> wm_\<beta>} \<and>
  {(v, tp). v \<in> case_option {} set (bufs (2 :: 2) tp)} = {(v, tp) \<in> ooov\<beta>. tp \<ge> wm_\<alpha>}"

lemma wf_joini_clean:
   "wf_joini wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f attrs bufs \<Longrightarrow>
    wm_\<alpha>' = wm_\<alpha> \<Longrightarrow>
    wm_\<beta>' = wm_\<beta> \<Longrightarrow>
    (length o fst) ` ooov\<alpha>' \<subseteq> {length (fv_tra \<alpha>)} \<Longrightarrow>
    (length o fst) ` ooov\<beta>' \<subseteq> {length (fv_tra \<beta>)} \<Longrightarrow>
    \<forall>tp. tp \<ge> wm_\<alpha> \<longrightarrow> (\<forall>v. (v, tp) \<in> ooov\<beta> \<longleftrightarrow> (v, tp) \<in> ooov\<beta>') \<Longrightarrow>
    \<forall>tp. tp \<ge> wm_\<beta> \<longrightarrow> (\<forall>v. (v, tp) \<in> ooov\<alpha> \<longleftrightarrow> (v, tp) \<in> ooov\<alpha>') \<Longrightarrow>
   wf_joini wm_\<alpha>' wm_\<beta>' ooov\<alpha>' ooov\<beta>' \<alpha> \<beta> f attrs bufs"
  by (auto simp add: wf_joini_def)

definition "wf_join \<pi> \<alpha> \<beta> f attrs bufs \<longleftrightarrow>
  f (1 :: 2) = wm \<pi> \<alpha> \<and>
  f (2 :: 2) = wm \<pi> \<beta> \<and>
  attrs (1 :: 2) = fv_tra \<alpha> \<and>
  attrs (2 :: 2) = fv_tra \<beta> \<and>
  {(v, tp). v \<in> case_option {} set (bufs (1 :: 2) tp)} = {(v, tp) \<in> oooverdicts \<pi> \<alpha>. tp \<ge> wm \<pi> \<beta>} \<and>
  {(v, tp). v \<in> case_option {} set (bufs (2 :: 2) tp)} = {(v, tp) \<in> oooverdicts \<pi> \<beta>. tp \<ge> wm \<pi> \<alpha>}"

definition JOIN :: "(2 \<Rightarrow> nat list) \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set" where
  "JOIN attrs A B = {(u, i). length u = length (sane_union (attrs 1) (attrs 2)) \<and>
    (\<exists>v w. (v, i) \<in> A \<and> (w, i) \<in> B \<and>
    Map.empty(attrs 1 [\<mapsto>] v) = (Map.empty(sane_union (attrs 1) (attrs 2) [\<mapsto>] u) |` set (attrs 1)) \<and>
    Map.empty(attrs 2 [\<mapsto>] w) = (Map.empty(sane_union (attrs 1) (attrs 2) [\<mapsto>] u) |` set (attrs 2)))}"



lemma wf_joini_init: "wf_join \<pi> \<alpha> \<beta> f attrs bufs \<Longrightarrow>
  wf_joini (wm \<pi> \<alpha>) (wm \<pi> \<beta>) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>) \<alpha> \<beta> f attrs bufs"
  unfolding wf_joini_def wf_join_def by (auto simp: oooverdicts_def)

lemma join_with_buffer_Nil[simp]:
  "join_with_buffer_rhs a v b [] = []" "join_with_buffer_lhs a [] b v = []"
  by (auto simp: join_with_buffer_rhs_def join_with_buffer_lhs_def)

lemma join_tuple_id: "length a = length b \<Longrightarrow> distinct a \<Longrightarrow> 
  join_tuple a b [] [] = Some b" 
  by (induction a b rule: list_induct2) (auto simp: join_tuple_def)

lemma join_keys_None[simp]:  "fold (join_keys kvs) xys None = None"
  by (induct xys) auto

lemma fold_join_keys_cong: "xys = xys' \<Longrightarrow> acc = acc' \<Longrightarrow> \<forall>x \<in> fst ` set xys. m x = m' x \<Longrightarrow>
 fold (join_keys m) xys acc = fold (join_keys m') xys' acc'"
  by (induction xys arbitrary: xys' acc acc') (auto split: option.splits)

lemma with_some_acc: "distinct a \<Longrightarrow>  x \<notin> set xs \<Longrightarrow> distinct xs \<Longrightarrow> x \<notin> set a \<Longrightarrow>
fold (join_keys (map_of (filter (\<lambda>(xa, v). xa = x \<or> xa \<in> set xs) (zip a v)))) (zip xs ys) (Some [y])
= fold (join_keys (map_of (filter (\<lambda>(xa, v). xa \<in> set xs) (zip a v)))) (zip xs ys) (Some [y])"
  by (smt (verit, ccfv_threshold) filter_cong in_set_zip nth_mem split_beta)

lemma without_some_acc:  "distinct a \<Longrightarrow>  x \<notin> set xs \<Longrightarrow> distinct xs \<Longrightarrow> x \<notin> set a \<Longrightarrow>
fold (join_keys (map_of (filter (\<lambda>(xa, v). xa = x \<or> xa \<in> set xs) (zip a v)))) (zip xs ys) (Some [])
= fold (join_keys (map_of (filter (\<lambda>(xa, v). xa \<in> set xs) (zip a v)))) (zip xs ys) (Some [])"
  by (smt (verit, ccfv_threshold) filter_cong in_set_zip nth_mem split_beta)

lemma fold_dangling_same_acc:  "distinct a \<Longrightarrow> x \<notin> set xs \<Longrightarrow> distinct xs \<Longrightarrow> x \<notin> set a \<Longrightarrow>
fold (join_keys (map_of (filter (\<lambda>(xa, v). xa = x \<or> xa \<in> set xs) (zip a v)))) (zip xs ys) acc
= fold (join_keys (map_of (filter (\<lambda>(xa, v). xa \<in> set xs) (zip a v)))) (zip xs ys) acc"
  by (smt (verit, best) filter_cong in_set_zip nth_mem split_beta)

lemma fold_join_keys_some_acc: "fold (join_keys m) xys (Some (zs @ zs')) = Some z \<Longrightarrow> 
  \<exists>z'. fold (join_keys m) xys (Some zs) = Some z' \<and> z = z' @ zs'"
  by (induction xys arbitrary: zs z) (auto split: option.splits)

lemma fold_join_keys_some_acc_rev: "fold (join_keys m) xys (Some zs) = Some z \<Longrightarrow> 
  \<exists>z'. fold (join_keys m) xys (Some (zs @ zs')) = Some z' \<and> z @ zs' = z'" 
  apply (induction xys arbitrary: zs z) 
   apply (auto split: option.splits)
  by fastforce

lemma join_tuple_Cons: "length a = length v \<Longrightarrow> length xs = length ys \<Longrightarrow>
  distinct a \<Longrightarrow> distinct (x # xs) \<Longrightarrow>
  join_tuple a v (x # xs) (y # ys) = Some u \<longleftrightarrow>
  (x \<in> set a \<longrightarrow> [a [\<mapsto>] v] x = Some y) \<and>
  join_tuple (if x \<in> set a then a else a @ [x]) (if x \<in> set a then v else v @ [y]) xs ys = Some u"
  apply auto
  subgoal
    apply (auto simp: join_tuple_def map_of_eq_None_iff Let_def image_iff distinct_map_filter
     map_upds_def distinct_map_of_rev
    elim: in_set_impl_in_set_zip1[of a v x]
    split: option.splits if_splits prod.splits)
  done
  subgoal
    apply (auto 0 3 simp: join_tuple_def Let_def map_of_eq_None_iff image_iff
    elim!: trans[rotated]
    elim: in_set_impl_in_set_zip1[of a v x]
    dest: set_zip_leftD
    intro!: fold_join_keys_cong map_of_cong distinct_map_filter
    split: option.splits if_splits prod.splits)
    done
  subgoal 
    apply (auto simp: join_tuple_def Let_def map_of_filter map_upds_def
    elim!: trans[rotated]
    dest: set_zip_leftD
    intro!: fold_join_keys_cong map_of_cong distinct_map_filter
    split: option.splits if_splits prod.splits)
    apply (metis (mono_tags, lifting) map_of_filter_in map_of_zip_is_Some option.distinct(1))
    apply (meson in_set_zipE)
    apply (meson set_zip_leftD)
    apply (smt (verit, best) map_fst_zip map_of_SomeD map_of_eq_Some_iff map_of_filter_in option.sel set_rev)
    done
  subgoal 
    apply (auto simp: join_tuple_def Let_def map_of_filter map_upds_def fold_Cons_rev
    dest: set_zip_leftD
    intro!: fold_join_keys_cong map_of_cong distinct_map_filter
    split: option.splits if_splits prod.splits)
    subgoal for z
      apply (auto 0 3 simp: Cons_eq_rev_iff
            elim!: trans[rotated]
            dest!: fold_join_keys_some_acc[where zs="[]" and zs'="[y]" and z="z", simplified]
            intro!: fold_join_keys_cong map_of_cong distinct_map_filter
            dest: set_zip_leftD)
      done
    subgoal   
      apply (metis (mono_tags, lifting) not_in_map_of)+
      done
    done
  subgoal 
    apply (auto simp: join_tuple_def Let_def map_of_filter map_upds_def fold_Cons_rev
    dest: set_zip_leftD
    elim!: trans[rotated]
    intro!: fold_join_keys_cong map_of_cong distinct_map_filter
    split: option.splits if_splits prod.splits)
    apply (metis (mono_tags, lifting) fold_dangling_same_acc
          fold_join_keys_some_acc_rev self_append_conv2)
     apply (metis (mono_tags, lifting) not_in_map_of)
    apply (metis (mono_tags, lifting) not_in_map_of)
    done
  done

lemma join_tuple_Some: "length a = length v
   \<Longrightarrow> length b = length w
   \<Longrightarrow> distinct a \<Longrightarrow> distinct b \<Longrightarrow>
  join_tuple a v b w = Some u \<longleftrightarrow>
  length u = length (sane_union a b) \<and>
  Map.empty(a [\<mapsto>] v) = (Map.empty(sane_union a b [\<mapsto>] u) |` set a) \<and>
  Map.empty(b [\<mapsto>] w) = (Map.empty(sane_union a b [\<mapsto>] u) |` set b)"
  apply (rotate_tac 1)
  apply (induction b w arbitrary: a v u rule: list_induct2)
   apply (simp_all add: join_tuple_id sane_union_Cons)
  subgoal
    by (auto simp: map_upds_eqD)
  subgoal premises prems for x xs y ys a v u
    using prems(1,3-)
      prems(2)[of "if x \<in> set a then a else a @ [x]" "if x \<in> set a then v else v @ [y]" u]
    apply (auto simp: join_tuple_Cons restrict_map_insert)
    apply (metis fun_upd_same)
    apply (metis fun_upd_same)
    subgoal 
      by (metis fun_upd_triv fun_upd_upd map_upds_apply_nontin restrict_out)
    subgoal
      by (metis fun_upd_triv fun_upd_upd map_upds_apply_nontin restrict_out)
    subgoal 
      by (metis fun_upd_eqD)
    subgoal
      by (metis fun_upd_eqD)
    subgoal
      by (metis fun_upd_triv fun_upd_upd map_upds_apply_nontin restrict_out)
    subgoal
      by (metis fun_upd_triv fun_upd_upd map_upds_apply_nontin restrict_out)
    subgoal
      by (metis (lifting) ext
          fun_upd_other[of _ x "[sane_union (a @ [x]) xs [\<mapsto>] u] |` set xs"
            "[sane_union (a @ [x]) xs [\<mapsto>] u] x"]
          fun_upd_other[of _ x "[xs [\<mapsto>] ys]" "Some y"]
          map_upds_apply_nontin[of _ xs "\<lambda>uu. None" ys]
          restrict_out[of _ "set xs" "[sane_union (a @ [x]) xs [\<mapsto>] u]"])
    done
  done

lemma join_op_step_Val:
  "wf_joini wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f attrs bufs \<Longrightarrow> if k = 1 then wm_\<alpha> \<le> i else wm_\<beta> \<le> i \<Longrightarrow> length v = length (attrs k) \<Longrightarrow>
   step (join_op f attrs bufs) (input.Val k i v) = (out, M) \<Longrightarrow>
   \<exists>bufs'. M = join_op f attrs bufs' \<and>
     wf_joini wm_\<alpha> wm_\<beta> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
       (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<alpha> \<beta> f attrs bufs' \<and>
     set out = (\<lambda>(v, i). output.Val i v) ` (if k = 1 then JOIN attrs {(v, i)} ooov\<beta> else JOIN attrs ooov\<alpha> {(v, i)})"
  unfolding join_op.simps input.case if_True simp_thms prod.inject
  apply (erule conjE)
  apply hypsubst_thin
  apply (rule exI conjI refl)+
  apply (unfold wf_joini_def)
  apply (erule conjE)+
   apply (intro conjI)
          apply simp
         apply blast
        apply blast
       apply blast
      apply simp
     apply simp
  subgoal
    by (metis exhaust_2' length_fv_tra)
  subgoal premises prems
    using prems(1,2,4,8,9)
    unfolding add_to_buf_alt
    apply simp
    apply (intro conjI impI)
    apply (rule set_eqI)
    subgoal for vi
      apply (cases vi; cases "snd vi = i")
       apply (auto simp: set_eq_iff)
         apply (metis (lifting) option.simps(5))
      apply (metis (lifting) empty_iff option.collapse option.split_sels(1))
      done
    apply force
    done
  subgoal premises prems
    using prems(1,2,3,9,10)
    unfolding add_to_buf_alt
    apply simp
    apply (intro conjI impI)
    apply (rule set_eqI)
    subgoal for vi
      apply (cases vi; cases "snd vi = i")
       apply (auto simp: set_eq_iff intro: exhaust_2'[THEN disjE, of k])
       apply (metis (lifting) option.simps(5))
      apply (metis (lifting) empty_iff option.collapse option.split_sels(1))
      done
    apply force
    done
  subgoal premises prems
    using prems(1,2,3) unfolding JOIN_def
    apply (auto simp: join_with_buffer_rhs_def join_with_buffer_lhs_def get_buf_epoch_def add_to_buf_def Option.these_def split_beta
        dest!: not1_2_eq_2 not2_2_eq_1 join_tuple_Some[THEN iffD1, rotated -1])
         apply (metis (mono_tags, lifting) mem_Collect_eq option.simps(5) prod.case_eq_if prod.sel(1,2))
    subgoal for w u ws
      apply (rule image_eqI)
      apply (rule arg_cong[OF fst_conv[symmetric]])
      apply (rule CollectI)
      apply simp
      apply (intro conjI)
        apply (smt (verit, ccfv_threshold) distinct_fv_tra join_tuple_Some mem_Collect_eq prod.case option.sel option.simps(5) prems(1,3) set_fv_tra)
       apply (rule refl)
      apply (smt (verit, ccfv_threshold) distinct_fv_tra join_tuple_Some mem_Collect_eq prod.case option.sel option.simps(5) prems(1,3) set_fv_tra)
      done
    subgoal for u w
      apply (rule imageI)
      apply (rule image_eqI[of _ _ "Some u"]; simp)
      apply (rule image_eqI[of _ _ "w"])
       apply (rule join_tuple_Some[THEN iffD2, symmetric]; simp)
        apply fastforce
      apply (smt (verit, best) empty_iff mem_Collect_eq not_None_eq prod.case option.simps(4,5))
      done
        apply (metis (mono_tags, lifting) mem_Collect_eq option.simps(5) prod.case_eq_if prod.sel(1,2))
    subgoal for w u ws
      apply (rule image_eqI)
      apply (rule arg_cong2[OF snd_conv[symmetric] fst_conv[symmetric]])
      apply (rule CollectI)
      apply simp
      apply (intro conjI)
        apply (smt (verit, ccfv_threshold) distinct_fv_tra join_tuple_Some mem_Collect_eq prod.case option.sel option.simps(5) prems(1,3) set_fv_tra)
       apply (smt (verit, ccfv_threshold) distinct_fv_tra join_tuple_Some mem_Collect_eq prod.case option.sel option.simps(5) prems(1,3) set_fv_tra)
      done
    subgoal for u w
      apply (rule imageI)
      apply (rule image_eqI[of _ _ "Some u"]; simp)
      apply (rule image_eqI[of _ _ "w"])
       apply (rule join_tuple_Some[THEN iffD2, symmetric]; simp)
        apply fastforce
      apply (smt (verit, best) empty_iff mem_Collect_eq not_None_eq prod.case option.simps(4,5))
     done
    done
  done

lemma join_op_step_TS:
  "wf_joini wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f attrs bufs \<Longrightarrow>
   step (join_op f attrs bufs) (input.TS i ts) = (out, M) \<Longrightarrow>
   M = join_op f attrs bufs \<and> wf_joini wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f attrs bufs \<and> out = []"
  unfolding join_op.simps input.case by blast

lemma join_op_step_Adv:
  "wf_joini wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f attrs bufs \<Longrightarrow> if k = 1 then wm_\<alpha> < i else wm_\<beta> < i \<Longrightarrow>
   step (join_op f attrs bufs) (input.Adv k i) = (out, M) \<Longrightarrow>
   \<exists>f' bufs'. M = join_op f' attrs bufs' \<and>
     (let wm_\<alpha>' = (if k = 1 then i else wm_\<alpha>); wm_\<beta>' = (if k = 2 then i else wm_\<beta>) in
     wf_joini wm_\<alpha>' wm_\<beta>' {(v,j) \<in> ooov\<alpha>. k = 2 \<longrightarrow> j \<ge> i}
       {(v,j) \<in> ooov\<beta>. k = 1 \<longrightarrow> j \<ge> i} \<alpha> \<beta> f' attrs bufs' \<and>
     out = (if min wm_\<alpha>' wm_\<beta>' > min wm_\<alpha> wm_\<beta> then [output.Adv (min wm_\<alpha>' wm_\<beta>')] else [])) \<and>
     f' = f(k := i) \<and>
     bufs' = clean_up_buffer2 bufs (\<lambda>k'. if k = k' then 0 else i)"
  unfolding join_op.simps input.case simp_thms prod.inject Let_def
  apply (erule conjE)
  apply hypsubst_thin
  apply (rule exI conjI refl)+
   apply (unfold wf_joini_def)
   apply (erule conjE)+
   apply (intro conjI)
          apply (auto split: option.splits dest!: not1_2_eq_2 not2_2_eq_1)
     apply (smt (verit, best) case_prodD case_prodI le_trans less_or_eq_imp_le mem_Collect_eq)
    apply (smt (verit, best) case_prodD case_prodI le_trans less_or_eq_imp_le mem_Collect_eq)
   apply (smt (verit, best) case_prodD case_prodI le_trans less_or_eq_imp_le mem_Collect_eq)
  apply (smt (verit, best) case_prodD case_prodI le_trans less_or_eq_imp_le mem_Collect_eq)
  done

lemma JOIN_empty[simp]: "JOIN attrs A {} = {}" "JOIN attrs {} B = {}"
  by (auto simp: JOIN_def)

lemma JOIN_insert[simp]:
  "NO_MATCH {} A \<Longrightarrow> JOIN attrs (insert x A) B = JOIN attrs {x} B \<union> JOIN attrs A B"
  "NO_MATCH {} B \<Longrightarrow> JOIN attrs A (insert x B) = JOIN attrs A {x} \<union> JOIN attrs A B"
  by (auto simp: JOIN_def)

lemma JOIN_union[simp]:
  "JOIN attrs (A \<union> B) C = JOIN attrs A C \<union> JOIN attrs B C"
  "JOIN attrs A (B \<union> C) = JOIN attrs A B \<union> JOIN attrs A C"
  by (auto simp: JOIN_def)   

lemma join_op_steps:
  "wf_joini wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f attrs bufs \<Longrightarrow> valid_inputs f attrs is \<Longrightarrow>
   steps (join_op f attrs bufs) is = (out, M) \<Longrightarrow>
   valid_outputs (min wm_\<alpha> wm_\<beta>) (length (sane_union (attrs 1) (attrs 2))) out \<and>
   (\<exists>f' bufs'. M = join_op f' attrs bufs' \<and>
     wf_joini
     (Max (insert wm_\<alpha> {i. input.Adv 1 i \<in> set is}))
     (Max (insert wm_\<beta> {i. input.Adv 2 i \<in> set is})) 
     (ooov\<alpha> \<union> {(v, i). input.Val 1 i v \<in> set is})
     (ooov\<beta> \<union> {(v, i). input.Val 2 i v \<in> set is}) \<alpha> \<beta> f' attrs bufs') \<and>
   {(v, i). output.Val i v \<in> set out} = JOIN attrs {(v,i). input.Val 1 i v \<in> set is} ooov\<beta> \<union>
      JOIN attrs ooov\<alpha> {(v,i). input.Val 2 i v \<in> set is} \<union>
      JOIN attrs {(v,i). input.Val 1 i v \<in> set is} {(v,i). input.Val 2 i v \<in> set is} \<and>
   valid_Adv {i. output.Adv i \<in> set out} (min wm_\<alpha> wm_\<beta>)
     (min (Max (insert wm_\<alpha> {i. input.Adv 1 i \<in> set is})) (Max (insert wm_\<beta> {i. input.Adv 2 i \<in> set is})) )"
proof (induct f attrs "is" arbitrary: bufs out M wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> rule: valid_inputs.induct)
  case (2 f attrs k i v "is")
  then have wm_alt: "wm_\<alpha> = f 1" "wm_\<beta> = f 2"
    by (metis wf_joini_def)+
  then obtain out' M' where out'_M': "step (join_op f attrs bufs) (input.Val k i v) = (out', M')"
    by fastforce
  then obtain bufs' where step1: "M' = join_op f attrs bufs'"
     "wf_joini wm_\<alpha> wm_\<beta> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<alpha> \<beta> f attrs bufs'"
     "set out' = (\<lambda>(v,i). output.Val i v) ` (if k = 1 then JOIN attrs {(v, i)} ooov\<beta> else JOIN attrs ooov\<alpha> {(v, i)})"
    using 2(3) join_op_step_Val[where k=k and i=i and v=v and out=out' and M=M', OF 2(2)]
    by (auto simp: wm_alt dest!: not1_2_eq_2 split: if_splits)
  then have len_out': "Val i u \<in> set out' \<Longrightarrow> length u = length (sane_union (attrs 1) (attrs 2))" for i u unfolding JOIN_def
    by (auto split: if_splits)
  from 2(3) 2(1)[OF step1(2) _ prod.collapse[symmetric]] obtain f'' bufs'' where steps:
    "valid_outputs (min wm_\<alpha> wm_\<beta>) (length (sane_union (attrs 1) (attrs 2))) (fst (steps (join_op f attrs bufs') is))"
    "snd (steps (join_op f attrs bufs') is) = join_op f'' attrs bufs''"
    "wf_joini (Max (insert wm_\<alpha> {i. input.Adv 1 i \<in> set is})) (Max (insert wm_\<beta> {i. input.Adv 2 i \<in> set is}))
       ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(v, i). input.Val 1 i v \<in> set is})
       ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(v, i). input.Val 2 i v \<in> set is})
       \<alpha> \<beta> f'' attrs bufs''"
    "{(v, i). output.Val i v \<in> set (fst (steps (join_op f attrs bufs') is))} =
        JOIN attrs {(v, i). input.Val 1 i v \<in> set is} (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union>
        JOIN attrs (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) {(v, i). input.Val 2 i v \<in> set is} \<union>
        JOIN attrs {(v,i). input.Val 1 i v \<in> set is} {(v,i). input.Val 2 i v \<in> set is}"
    "valid_Adv
     {i. output.Adv i \<in> set (fst (steps (join_op f attrs bufs') is))}
     (min wm_\<alpha> wm_\<beta>)
     (min (Max (insert wm_\<alpha> {i. input.Adv 1 i \<in> set is}))
       (Max (insert wm_\<beta> {i. input.Adv 2 i \<in> set is})))"
    by auto
  have *: "ooov \<union> {(v, i). input.Val k i v \<in> set is} =
    ooov \<union> {a. input.Val k (snd a) (fst a) \<in> set is}" for ooov k 
    by auto
  have **: "{(v',i'). input.Val k' i' v' \<in> set (input.Val k i v # is)} = 
    (if k = k' then insert (v, i) {a. input.Val k' (snd a) (fst a) \<in> set is} else {a. input.Val k' (snd a) (fst a) \<in> set is})" for k' :: 2
    by auto
  from 2(3,4) out'_M' step1(1,3) steps show ?case
    unfolding **
    apply (cases "k = 1")
     apply (auto 0 0 simp: * steps_Cons wm_alt set_eq_iff image_iff split_beta len_out' dest!: not1_2_eq_2 intro!: valid_outputs_Vals exI[where x=f''] exI[where x=bufs'']
        simp del: fv_tra_simps)
                        apply (simp_all add: JOIN_def)
               apply (metis (lifting) output.inject(1))
              apply (metis (lifting))
             apply (metis (lifting))
            apply (metis (lifting))
           apply (metis (lifting) output.inject(1))
          apply (metis (lifting))
         apply (metis (lifting) output.inject(1))
        apply (metis (lifting))
       apply (metis (lifting))
      apply (metis (lifting))
     apply (metis (lifting))
    apply (metis (lifting) output.inject(1))
    done
next
  case (3 f attrs k i "is")
  let ?wm_\<alpha> = "if k = 1 then i else wm_\<alpha>"
  let ?wm_\<beta> = "if k = 2 then i else wm_\<beta>"
  let ?m = "min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>)"
  from 3 have wm_alt: "wm_\<alpha> = f 1" "wm_\<beta> = f 2"
    by (metis wf_joini_def)+
  then obtain out' M' where out'_M': 
    "step (join_op f attrs bufs) (input.Adv k i) = (out', M')"
    by simp
  then obtain f' bufs' where step1:
    "M' = join_op f' attrs bufs'"
    "wf_joini ?wm_\<alpha> ?wm_\<beta> {(v,j) \<in> ooov\<alpha>. k = 2 \<longrightarrow> i \<le> j} {(v,j) \<in> ooov\<beta>. k = 1 \<longrightarrow> i \<le> j} \<alpha> \<beta> f' attrs bufs'"
    "out' = (if ?m > min wm_\<alpha> wm_\<beta> then [output.Adv ?m] else [])"
    and f'_f: "f' = f(k := i)"
    and bufs'_buf: "bufs' = clean_up_buffer2 bufs (\<lambda>k'. if k = k' then 0 else i)"
    using 3(3) join_op_step_Adv[OF 3(2) _ out'_M']
    by (auto simp: wm_alt clean_up_buffer2_def Let_def dest!: not1_2_eq_2 split: if_splits)
  have set_out: "set out = (if ?m > min wm_\<alpha> wm_\<beta> then {output.Adv ?m} else {}) \<union> set (fst (steps (join_op f' attrs bufs') is))"
    using 3(4) out'_M' step1(3)
    unfolding steps_Cons
    by (auto simp add: Let_def split_beta f'_f bufs'_buf)
  from 3(3) 3(1)[OF step1(2)[unfolded f'_f] _ prod.collapse[symmetric]] obtain f'' bufs'' where steps:
     "valid_outputs ?m (length (sane_union (attrs 1) (attrs 2))) (fst (steps (join_op f' attrs bufs') is))"
     "snd (steps (join_op f' attrs bufs') is) = join_op f'' attrs bufs''"
     "wf_joini
            (Max (insert (if k = 1 then i else wm_\<alpha>) {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)}))
            (Max (insert (if k = 2 then i else wm_\<beta>) {ia.  input.Adv 2 ia \<in> set (input.Adv k i # is)}))
            ({(v,j) \<in> ooov\<alpha>. k = 2 \<longrightarrow> i \<le> j} \<union> {(v, ia). input.Val 1 ia v \<in> set (input.Adv k i # is)})
            ({(v,j) \<in> ooov\<beta>. k = 1 \<longrightarrow> i \<le> j} \<union> {(v, ia).  input.Val 2 ia v  \<in> set (input.Adv k i # is)})
            \<alpha> \<beta> f'' attrs bufs''"
    "{(v, i). output.Val i v \<in> set (fst (steps (join_op f' attrs bufs') is))} =
        JOIN attrs {(v, i). input.Val 1 i v \<in> set is} {(v,j) \<in> ooov\<beta>. k = 1 \<longrightarrow> i \<le> j} \<union>
        JOIN attrs {(v,j) \<in> ooov\<alpha>. k = 2 \<longrightarrow> i \<le> j} {(v, i). input.Val 2 i v \<in> set is} \<union>
        JOIN attrs {(v, i). input.Val 1 i v \<in> set is} {(v, i). input.Val 2 i v \<in> set is}"
    "valid_Adv {ia. output.Adv ia \<in> set (fst (steps (join_op f' attrs bufs') is))}
     (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>))
     (min (Max (insert (if k = 1 then i else wm_\<alpha>) {i. input.Adv 1 i \<in> set is}))
       (Max (insert (if k = 2 then i else wm_\<beta>) {i. input.Adv 2 i \<in> set is})))"
    by (auto simp del: fun_upd_apply simp add: f'_f Collect_disj_eq split: if_splits)
  moreover have "valid_outputs (min wm_\<alpha> wm_\<beta>) (length (sane_union (attrs 1) (attrs 2))) out"
    using
      steps(1) step1(3) 3(3)
      3(4)[symmetric, THEN arg_cong[where f=fst]]
      out'_M'[symmetric, THEN arg_cong[where f=fst]]
    by (auto simp: steps_Cons split_beta f'_f bufs'_buf wm_alt split: if_splits)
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
      apply (auto simp add: steps_Cons Let_def split_beta Collect_disj_eq wm_alt
          split: if_splits
          intro!: exI[where x = f''] exI[where x = bufs''])
          apply (erule wf_joini_clean; auto?)
               apply (subst Max_insert_insert; auto simp: finite_vimageI inj_on_def)
              apply (smt (verit, best) 3(2) length_fv_tra prod.simps(2) wf_joini_def)
             apply (drule (1) valid_inputs_Val_length; metis 3(2) length_fv_tra wf_joini_def)
            apply (smt (verit, best) 3(2) length_fv_tra prod.simps(2) wf_joini_def)
           apply (drule (1) valid_inputs_Val_length; metis 3(2) length_fv_tra wf_joini_def)
          apply (subst (asm) Max_le_iff; auto simp: finite_vimageI inj_on_def)
         apply (erule wf_joini_clean; auto?)
              apply (subst Max_insert_insert; auto simp: finite_vimageI inj_on_def)
             apply (smt (verit, best) 3(2) length_fv_tra prod.simps(2) wf_joini_def)
            apply (drule (1) valid_inputs_Val_length; metis 3(2) length_fv_tra wf_joini_def)
           apply (smt (verit, best) 3(2) length_fv_tra prod.simps(2) wf_joini_def)
          apply (drule (1) valid_inputs_Val_length; metis 3(2) length_fv_tra wf_joini_def)
         apply (subst (asm) Max_le_iff; auto simp: finite_vimageI inj_on_def)
        apply (erule wf_joini_clean; auto?)
             apply (subst Max_insert_insert; auto simp: finite_vimageI inj_on_def)
            apply (smt (verit, best) 3(2) length_fv_tra prod.simps(2) wf_joini_def)
           apply (drule (1) valid_inputs_Val_length; metis 3(2) length_fv_tra wf_joini_def)
          apply (smt (verit, best) 3(2) length_fv_tra prod.simps(2) wf_joini_def)
         apply (drule (1) valid_inputs_Val_length; metis 3(2) length_fv_tra wf_joini_def)
        apply (subst (asm) Max_le_iff; auto simp: finite_vimageI inj_on_def)
       apply (erule wf_joini_clean; auto?)
            apply (subst Max_insert_insert; auto simp: finite_vimageI inj_on_def)
           apply (smt (verit, best) 3(2) length_fv_tra prod.simps(2) wf_joini_def)
          apply (drule (1) valid_inputs_Val_length; metis 3(2) length_fv_tra wf_joini_def)
         apply (smt (verit, best) 3(2) length_fv_tra prod.simps(2) wf_joini_def)
        apply (drule (1) valid_inputs_Val_length; metis 3(2) length_fv_tra wf_joini_def)
       apply (subst (asm) Max_le_iff; auto simp: finite_vimageI inj_on_def)
      apply (erule wf_joini_clean; auto?)
         apply (smt (verit, best) 3(2) length_fv_tra prod.simps(2) wf_joini_def)
        apply (drule (1) valid_inputs_Val_length; metis 3(2) length_fv_tra wf_joini_def)
       apply (smt (verit, best) 3(2) length_fv_tra prod.simps(2) wf_joini_def)
      apply (drule (1) valid_inputs_Val_length; metis 3(2) length_fv_tra wf_joini_def)
      done
    subgoal premises prems
      using prems(4) unfolding set_out
      apply (elim box_equals)
       apply simp
      apply (rule arg_cong2[where f="(\<union>)"])+
      subgoal
        using 3(3) valid_inputs_Val_above[of "f(k := i)" attrs "is" k]
        by (cases "k = 1") (auto simp: JOIN_def)
      subgoal
        using 3(3) valid_inputs_Val_above[of "f(k := i)" attrs "is" k]
        by (cases "k = 1") (auto simp: JOIN_def)
      subgoal
        by auto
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
  obtain o1 M1 where s1: "step (join_op f attrs bufs) (input.TS tp ts) = (o1, M1)" by fastforce
  from join_op_step_TS[OF "4.prems"(1) s1] have e: "M1 = join_op f attrs bufs" "o1 = []" by auto
  from e s1 "4.prems"(3) have sis: "steps (join_op f attrs bufs) is = (out, M)" by (auto simp: steps_Cons)
  have vis: "valid_inputs f attrs is" using "4.prems"(2) by simp
  from 4(1)[OF "4.prems"(1) vis sis] show ?case by simp
qed auto

lemma wf_joinI: "wf_joini (wm \<pi> \<alpha>) (wm \<pi> \<beta>) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>) \<alpha> \<beta> f attrs bufs \<Longrightarrow>
  wf_join \<pi> \<alpha> \<beta> f attrs bufs"
  by (auto simp: wf_joini_def wf_join_def)

lemma oooverdicts_Join:
  "oooverdicts \<pi> (Join \<alpha> \<beta>) = JOIN (\<lambda>k. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)"
  unfolding oooverdicts_def JOIN_def
  apply (auto 0 3 simp: map_upds_map_conv)
  subgoal for u i v w
    apply (rule exI[of _ "[sane_union (fv_tra \<alpha>) (fv_tra \<beta>) [\<mapsto>] u]"])
    apply (auto simp: map_upds_map_conv map_upds_map_same)
    apply (smt (verit, ccfv_SIG) comp_apply domD ooomon_cong option.sel restrict_in set_fv_tra subsetD)
    apply (smt (verit, ccfv_SIG) comp_apply domD ooomon_cong option.sel restrict_in set_fv_tra subsetD)
    done
  done

lemma JOIN_DiffL:
  "(\<forall>(v,i) \<in> A. length v = length (attrs 1)) \<Longrightarrow>
   (\<forall>(v,i) \<in> B. length v = length (attrs 1)) \<Longrightarrow>
  distinct (attrs 1) \<Longrightarrow>
  JOIN attrs (A - B) C = JOIN attrs A C - JOIN attrs B C"
  apply (auto simp: JOIN_def)
  subgoal for u i v w v' w'
    using map_upds_eqD[of "attrs 1" v v']
    apply fastforce
    done
  done

lemma JOIN_DiffR:
  "(\<forall>(v,i) \<in> A. length v = length (attrs 2)) \<Longrightarrow>
   (\<forall>(v,i) \<in> B. length v = length (attrs 2)) \<Longrightarrow>
  distinct (attrs 2) \<Longrightarrow>
  JOIN attrs C (A - B) = JOIN attrs C A - JOIN attrs C B"
  apply (auto 0 4 simp: JOIN_def)
  subgoal for u i v w v' w'
    using map_upds_eqD[of "attrs 2" w w']
    apply fastforce
    done
  done

end
