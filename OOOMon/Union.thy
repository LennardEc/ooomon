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
  assumes wf: "wf_unioni wm_\<alpha> wm_\<beta> ooov \<alpha> \<beta> f attrs X"
    and le: "if k = 1 then wm_\<alpha> \<le> i else wm_\<beta> \<le> i"
    and len: "length v = length (fv_tra \<alpha>)"
    and v': "v' = (if k = 1 then v else perm_tuple (attrs 2) (attrs 1) v)"
    and step: "step (union_op f attrs X) (input.Val k i v) = (out, M)"
  shows "\<exists>X'. M = union_op f attrs X' \<and>
     wf_unioni wm_\<alpha> wm_\<beta> (insert (v', i) ooov) \<alpha> \<beta> f attrs X' \<and>
     set out = (if (v', i) \<in> ooov then {} else {output.Val i v'})"
proof -
  let ?S = "case X i of Some x \<Rightarrow> x | None \<Rightarrow> {}"
  let ?X' = "X(i \<mapsto> (case X i of Some x \<Rightarrow> Set.insert v' x | None \<Rightarrow> {v'}))"
  have eq: "(out, M) = (if v' \<in> ?S then [] else [output.Val i v'], union_op f attrs ?X')"
  proof -
    have "(out, M) = step (union_op f attrs X) (input.Val k i v)" using step by (rule sym)
    also have "\<dots> = (if v' \<in> ?S then [] else [output.Val i v'], union_op f attrs ?X')"
      by (simp only: union_op.simps input.case Let_def v'[symmetric])
    finally show ?thesis .
  qed
  from eq have out: "out = (if v' \<in> ?S then [] else [output.Val i v'])" and M: "M = union_op f attrs ?X'" by simp_all
  from wf[unfolded wf_unioni_def]
  have base: "f 1 = wm_\<alpha>" "f 2 = wm_\<beta>" "attrs 1 = fv_tra \<alpha>" "attrs 2 = fv_tra \<beta>"
      "FV_tra \<alpha> = FV_tra \<beta>" "length (attrs 1) = length (attrs 2)"
      "distinct (attrs 1)" "distinct (attrs 2)"
    and ooov_len: "\<forall>u w. (u, w) \<in> ooov \<longrightarrow> length u = length (attrs 1)"
    and buf: "{(u, tp). u \<in> case_option {} id (X tp)} = {(u, tp) \<in> ooov. min wm_\<alpha> wm_\<beta> \<le> tp}"
    by simp_all
  have imin: "min wm_\<alpha> wm_\<beta> \<le> i" using le by (auto simp: min_le_iff_disj split: if_splits)
  have lenv': "length v' = length (attrs 1)"
  proof (cases "k = 1") case True with v' len base(3) show ?thesis by simp
  next case False with v' show ?thesis by simp
  qed
  have mem: "(v' \<in> ?S) = ((v', i) \<in> ooov)"
  proof -
    have "(v' \<in> ?S) = ((v', i) \<in> {(u, tp). u \<in> case_option {} id (X tp)})" by (simp split: option.splits)
    also have "\<dots> = ((v', i) \<in> {(u, tp) \<in> ooov. min wm_\<alpha> wm_\<beta> \<le> tp})" unfolding buf ..
    also have "\<dots> = ((v', i) \<in> ooov)" using imin by simp
    finally show ?thesis .
  qed
  have wf': "wf_unioni wm_\<alpha> wm_\<beta> (insert (v', i) ooov) \<alpha> \<beta> f attrs ?X'"
    unfolding wf_unioni_def
  proof (intro conjI)
    show "f 1 = wm_\<alpha>" by (fact base)
    show "f 2 = wm_\<beta>" by (fact base)
    show "attrs 1 = fv_tra \<alpha>" by (fact base)
    show "attrs 2 = fv_tra \<beta>" by (fact base)
    show "FV_tra \<alpha> = FV_tra \<beta>" by (fact base)
    show "length (attrs 1) = length (attrs 2)" by (fact base)
    show "distinct (attrs 1)" by (fact base)
    show "distinct (attrs 2)" by (fact base)
    show "\<forall>u w. (u, w) \<in> insert (v', i) ooov \<longrightarrow> length u = length (attrs 1)" using ooov_len lenv' by auto
    show "{(u, tp). u \<in> case_option {} id (?X' tp)}
        = {(u, tp) \<in> insert (v', i) ooov. min wm_\<alpha> wm_\<beta> \<le> tp}"
    proof -
      have "{(u, tp). u \<in> case_option {} id (?X' tp)} = insert (v', i) {(u, tp). u \<in> case_option {} id (X tp)}"
        by (auto split: if_splits option.splits)
      then show ?thesis unfolding buf using imin by auto
    qed
  qed
  have out_eq: "set out = (if (v', i) \<in> ooov then {} else {output.Val i v'})" using out mem by simp
  show ?thesis
  proof (intro exI conjI)
    show "M = union_op f attrs ?X'" by (rule M)
    show "wf_unioni wm_\<alpha> wm_\<beta> (insert (v', i) ooov) \<alpha> \<beta> f attrs ?X'" by (rule wf')
    show "set out = (if (v', i) \<in> ooov then {} else {output.Val i v'})" by (rule out_eq)
  qed
qed

lemma UNION_insert_left[simp]: "UNION attrs (insert x A) B = insert x (UNION attrs A B)"
  by (auto simp: UNION_def)
lemma UNION_insert_right[simp]: "UNION attrs A (insert x B) = insert (map_prod (perm_tuple (attrs 2) (attrs 1)) id x) (UNION attrs A B)"
  by (auto simp: UNION_def)

lemma union_op_step_Adv:
  assumes wf: "wf_unioni wm_\<alpha> wm_\<beta> ooov \<alpha> \<beta> f attrs X"
    and le: "if k = 1 then wm_\<alpha> < i else wm_\<beta> < i"
    and step: "step (union_op f attrs X) (input.Adv k i) = (out, M)"
  shows "\<exists>f' X'.
     M = union_op f' attrs X' \<and>
     (let wm_\<alpha>' = (if k = 1 then i else wm_\<alpha>); wm_\<beta>' = (if k = 2 then i else wm_\<beta>) in
     wf_unioni wm_\<alpha>' wm_\<beta>' {(v, j) \<in> ooov. j \<ge> min (f' 1) (f' 2)} \<alpha> \<beta> f' attrs X' \<and>
     out = (if min wm_\<alpha>' wm_\<beta>' > min wm_\<alpha> wm_\<beta> then [output.Adv (min wm_\<alpha>' wm_\<beta>')] else [])) \<and>
     f' = f(k := i) \<and> X' = clean_up_buffer X (min (f' 1) (f' 2))"
proof -
  let ?f' = "f(k := i)"
  let ?m = "min (?f' 1) (?f' 2)"
  let ?X' = "clean_up_buffer X ?m"
  let ?wa = "if k = 1 then i else wm_\<alpha>"
  let ?wb = "if k = 2 then i else wm_\<beta>"
  have eq: "(out, M) = (if min (f 1) (f 2) < ?m then [output.Adv ?m] else [], union_op ?f' attrs ?X')"
  proof -
    have "(out, M) = step (union_op f attrs X) (input.Adv k i)" using step by (rule sym)
    also have "\<dots> = (if min (f 1) (f 2) < ?m then [output.Adv ?m] else [], union_op ?f' attrs ?X')"
      by (simp only: union_op.simps input.case Let_def)
    finally show ?thesis .
  qed
  from eq have out: "out = (if min (f 1) (f 2) < ?m then [output.Adv ?m] else [])" and M: "M = union_op ?f' attrs ?X'" by simp_all
  from wf[unfolded wf_unioni_def]
  have base: "f 1 = wm_\<alpha>" "f 2 = wm_\<beta>" "attrs 1 = fv_tra \<alpha>" "attrs 2 = fv_tra \<beta>"
      "FV_tra \<alpha> = FV_tra \<beta>" "length (attrs 1) = length (attrs 2)"
      "distinct (attrs 1)" "distinct (attrs 2)"
    and ooov_len: "\<forall>u w. (u, w) \<in> ooov \<longrightarrow> length u = length (attrs 1)"
    and buf: "{(u, tp). u \<in> case_option {} id (X tp)} = {(u, tp) \<in> ooov. min wm_\<alpha> wm_\<beta> \<le> tp}" by simp_all
  have bufp: "\<And>u tp. (u \<in> case_option {} id (X tp)) = ((u, tp) \<in> ooov \<and> min wm_\<alpha> wm_\<beta> \<le> tp)"
  proof -
    fix u tp
    have "((u, tp) \<in> {(u, tp). u \<in> case_option {} id (X tp)}) = ((u, tp) \<in> {(u, tp) \<in> ooov. min wm_\<alpha> wm_\<beta> \<le> tp})" unfolding buf ..
    then show "(u \<in> case_option {} id (X tp)) = ((u, tp) \<in> ooov \<and> min wm_\<alpha> wm_\<beta> \<le> tp)" by simp
  qed
  have fa: "?f' 1 = ?wa" using base(1) by (cases "k = 1") auto
  have fb: "?f' 2 = ?wb" using base(2) by (cases "k = 2") auto
  have mmeq: "min ?wa ?wb = ?m" by (simp only: fa fb)
  have mle: "min wm_\<alpha> wm_\<beta> \<le> ?m" unfolding mmeq[symmetric] using le by (cases "k = 1") (auto simp: min_def dest!: not1_2_eq_2)
  have mtrans: "\<And>tp. ?m \<le> tp \<Longrightarrow> min wm_\<alpha> wm_\<beta> \<le> tp" by (meson mle order_trans)
  have clv: "\<And>tp. ?X' tp = (if ?m \<le> tp then X tp else None)"
  proof -
    fix tp show "?X' tp = (if ?m \<le> tp then X tp else None)"
    proof (cases "?m \<le> tp")
      case True then show ?thesis by (cases "X tp") (simp_all)
    next
      case False then have "tp < ?m" by (simp add: not_le) then show ?thesis by auto
    qed
  qed
  show ?thesis
  proof (intro exI[of _ ?f'] exI[of _ ?X'] conjI)
    show "M = union_op ?f' attrs ?X'" by (rule M)
    show "let wm_\<alpha>' = ?wa; wm_\<beta>' = ?wb in
          wf_unioni wm_\<alpha>' wm_\<beta>' {(v, j) \<in> ooov. j \<ge> min (?f' 1) (?f' 2)} \<alpha> \<beta> ?f' attrs ?X' \<and>
          out = (if min wm_\<alpha>' wm_\<beta>' > min wm_\<alpha> wm_\<beta> then [output.Adv (min wm_\<alpha>' wm_\<beta>')] else [])" unfolding Let_def
    proof (intro conjI)
      show "wf_unioni ?wa ?wb {(v, j) \<in> ooov. j \<ge> min (?f' 1) (?f' 2)} \<alpha> \<beta> ?f' attrs ?X'"
        unfolding wf_unioni_def
      proof (intro conjI)
        show "?f' 1 = ?wa" by (rule fa)
        show "?f' 2 = ?wb" by (rule fb)
        show "attrs 1 = fv_tra \<alpha>" by (fact base)
        show "attrs 2 = fv_tra \<beta>" by (fact base)
        show "FV_tra \<alpha> = FV_tra \<beta>" by (fact base)
        show "length (attrs 1) = length (attrs 2)" by (fact base)
        show "distinct (attrs 1)" by (fact base)
        show "distinct (attrs 2)" by (fact base)
        show "\<forall>u w. (u, w) \<in> {(v, j) \<in> ooov. j \<ge> min (?f' 1) (?f' 2)} \<longrightarrow> length u = length (attrs 1)"
          using ooov_len by auto
        show "{(u, tp). u \<in> case_option {} id (?X' tp)}
            = {(u, tp) \<in> {(v, j) \<in> ooov. j \<ge> min (?f' 1) (?f' 2)}. min ?wa ?wb \<le> tp}"
        proof -
          have "{(u, tp). u \<in> case_option {} id (?X' tp)} = {(u, tp). min (?f' 1) (?f' 2) \<le> tp \<and> (u, tp) \<in> ooov}"
            using bufp mtrans by (auto simp: clv split: if_splits simp del: fun_upd_apply)
          also have "\<dots> = {(u, tp) \<in> {(v, j) \<in> ooov. j \<ge> min (?f' 1) (?f' 2)}. min ?wa ?wb \<le> tp}" by (auto simp: mmeq)
          finally show ?thesis .
        qed
      qed
      show "out = (if min ?wa ?wb > min wm_\<alpha> wm_\<beta> then [output.Adv (min ?wa ?wb)] else [])" using out base(1) base(2) mmeq[symmetric] by simp
    qed
    show "?f' = f(k := i)" by (rule refl)
    show "?X' = clean_up_buffer X (min (?f' 1) (?f' 2))" by (rule refl)
  qed
qed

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
  have vout: "valid_outputs (min wm_\<alpha> wm_\<beta>) (length (attrs 1)) out"
    using steps(1) step1(3) 3(3)
      3(4)[symmetric, THEN arg_cong[where f=fst]]
      out'_M'[symmetric, THEN arg_cong[where f=fst]]
    by (auto simp: steps_Cons split_beta f'_f X'_buf wm_alt split: if_splits)
  have Meq: "M = union_op f'' attrs X''"
    using 3(4) out'_M' step1(1) steps(2) by (simp add: steps_Cons split_beta)
  have finS1: "finite {ia. input.Adv 1 ia \<in> set is}"
    and finS2: "finite {ia. input.Adv 2 ia \<in> set is}"
    by (rule finite_adv)+
  have finA: "finite {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)}"
    and finB: "finite {ia. input.Adv 2 ia \<in> set (input.Adv k i # is)}"
    by (rule finite_adv)+
  have attrs1: "attrs 1 = fv_tra \<alpha>" and attrs_len: "length (attrs 1) = length (attrs 2)"
    and ooov_len: "\<And>w u. (w, u) \<in> ooov \<Longrightarrow> length w = length (attrs 1)"
    using 3(2) by (auto simp: wf_unioni_def)
  have f'1: "f' 1 = ?wm_\<alpha>" and f'2: "f' 2 = ?wm_\<beta>"
    using wm_alt by (auto simp: f'_f)
  have wle_a: "wm_\<alpha> \<le> ?wm_\<alpha>" using 3(3) wm_alt(1) by (cases "k = 1") auto
  have wle_b: "wm_\<beta> \<le> ?wm_\<beta>" using 3(3) wm_alt(2) by (cases "k = 2") auto
  have MaxA: "Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)})
            = Max (insert ?wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)})"
  proof (cases "k = 1")
    case True
    then have se: "{ia. input.Adv 1 ia \<in> set (input.Adv k i # is)} = insert i {ia. input.Adv 1 ia \<in> set is}"
      by auto
    have "wm_\<alpha> < i" using True 3(3) wm_alt(1) by simp
    hence le: "wm_\<alpha> \<le> Max (insert i {ia. input.Adv 1 ia \<in> set is})"
      using finS1 by (meson Max_ge finite.insertI insertI1 order_less_imp_le order_trans)
    show ?thesis unfolding se using True le finS1 by simp
  next
    case False then show ?thesis by (auto dest!: not1_2_eq_2)
  qed
  have MaxB: "Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Adv k i # is)})
            = Max (insert ?wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Adv k i # is)})"
  proof (cases "k = 2")
    case True
    then have se: "{ia. input.Adv 2 ia \<in> set (input.Adv k i # is)} = insert i {ia. input.Adv 2 ia \<in> set is}"
      by auto
    have "wm_\<beta> < i" using True 3(3) wm_alt(2) by simp
    hence le: "wm_\<beta> \<le> Max (insert i {ia. input.Adv 2 ia \<in> set is})"
      using finS2 by (meson Max_ge finite.insertI insertI1 order_less_imp_le order_trans)
    show ?thesis unfolding se using True le finS2 by simp
  next
    case False then show ?thesis by (auto dest!: not2_2_eq_1)
  qed
  have ml: "min (f' 1) (f' 2)
          \<le> min (Max (insert ?wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)}))
                 (Max (insert ?wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Adv k i # is)}))"
    unfolding f'1 f'2 using finA finB by (meson Max_ge finite_insert insertCI min.mono)
  show ?case
  proof (intro conjI)
    show "valid_outputs (min wm_\<alpha> wm_\<beta>) (length (attrs 1)) out" by (rule vout)
  next
    show "\<exists>f' X'. M = union_op f' attrs X' \<and>
      wf_unioni (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)}))
                (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Adv k i # is)}))
                (ooov \<union> (UNION attrs {(v, ia). input.Val 1 ia v \<in> set (input.Adv k i # is)}
                                    {(v, ia). input.Val 2 ia v \<in> set (input.Adv k i # is)})) \<alpha> \<beta> f' attrs X'"
    proof (intro exI[where x = f''] exI[where x = X''] conjI)
      show "M = union_op f'' attrs X''" by (rule Meq)
    next
      show "wf_unioni (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)}))
                      (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Adv k i # is)}))
                      (ooov \<union> (UNION attrs {(v, ia). input.Val 1 ia v \<in> set (input.Adv k i # is)}
                                          {(v, ia). input.Val 2 ia v \<in> set (input.Adv k i # is)})) \<alpha> \<beta> f'' attrs X''"
      proof (rule wf_unioni_clean[OF steps(3)])
        show "Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)})
            = Max (insert ?wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)})" by (rule MaxA)
      next
        show "Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Adv k i # is)})
            = Max (insert ?wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Adv k i # is)})" by (rule MaxB)
      next
        show "(length \<circ> fst) `
               (ooov \<union> (UNION attrs {(v, ia). input.Val 1 ia v \<in> set (input.Adv k i # is)}
                                    {(v, ia). input.Val 2 ia v \<in> set (input.Adv k i # is)}))
              \<subseteq> {length (fv_tra \<alpha>)}"
          using ooov_len attrs1 attrs_len valid_inputs_Val_length[OF 3(3)]
          by (auto simp: UNION_def)
      next
        show "\<forall>tp. min (Max (insert ?wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)}))
                       (Max (insert ?wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Adv k i # is)})) \<le> tp \<longrightarrow>
              (\<forall>v. ((v, tp) \<in> ({(v, j) \<in> ooov. min (f' 1) (f' 2) \<le> j}
                       \<union> UNION attrs {(v, i). input.Val 1 i v \<in> set is} {(v, i). input.Val 2 i v \<in> set is}))
                 = ((v, tp) \<in> (ooov \<union> (UNION attrs {(v, ia). input.Val 1 ia v \<in> set (input.Adv k i # is)}
                                                   {(v, ia). input.Val 2 ia v \<in> set (input.Adv k i # is)}))))"
        proof (intro allI impI)
          fix tp v
          assume a: "min (Max (insert ?wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)}))
                      (Max (insert ?wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Adv k i # is)})) \<le> tp"
          have "min (f' 1) (f' 2) \<le> tp" by (rule order_trans[OF ml a])
          then show "((v, tp) \<in> ({(v, j) \<in> ooov. min (f' 1) (f' 2) \<le> j}
                       \<union> UNION attrs {(v, i). input.Val 1 i v \<in> set is} {(v, i). input.Val 2 i v \<in> set is}))
                 = ((v, tp) \<in> (ooov \<union> (UNION attrs {(v, ia). input.Val 1 ia v \<in> set (input.Adv k i # is)}
                                                   {(v, ia). input.Val 2 ia v \<in> set (input.Adv k i # is)})))"
            by (auto simp: UNION_def)
        qed
      qed
    qed
  next
    show "{(v, i). output.Val i v \<in> set out} =
          UNION attrs {(v, ia). input.Val 1 ia v \<in> set (input.Adv k i # is)}
                      {(v, ia). input.Val 2 ia v \<in> set (input.Adv k i # is)} - ooov"
    proof -
      have A: "{(v, i). output.Val i v \<in> set out}
             = UNION attrs {(v, i). input.Val 1 i v \<in> set is} {(v, i). input.Val 2 i v \<in> set is}
               - {(v, j). (v, j) \<in> ooov \<and> min (f' 1) (f' 2) \<le> j}"
        using steps(4) unfolding set_out by (auto simp: f'_f)
      have above: "\<And>w j. (w, j) \<in> UNION attrs {(v, i). input.Val 1 i v \<in> set is} {(v, i). input.Val 2 i v \<in> set is} \<Longrightarrow> min (f' 1) (f' 2) \<le> j"
        using 3(3) valid_inputs_Val_above[of f' attrs "is"]
        by (fastforce simp: UNION_def f'_f)
      show ?thesis unfolding A using above by (auto simp: UNION_def)
    qed
  next
    show "valid_Adv {i. output.Adv i \<in> set out} (min wm_\<alpha> wm_\<beta>)
          (min (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)}))
               (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Adv k i # is)})))"
    proof (cases "?m > min wm_\<alpha> wm_\<beta>")
      case True
      then have out_set: "{i. output.Adv i \<in> set out} = insert ?m {i. output.Adv i \<in> set (fst (steps (union_op f' attrs X') is))}"
        unfolding set_out by auto
      have n'A: "Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)})
               = Max (insert wm_\<alpha> (insert ?wm_\<alpha> {ia. input.Adv 1 ia \<in> set is}))"
        by (cases "k = 1") (auto simp: insert_Collect_compr dest!: not1_2_eq_2)
      have n'B: "Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Adv k i # is)})
               = Max (insert wm_\<beta> (insert ?wm_\<beta> {ia. input.Adv 2 ia \<in> set is}))"
        by (cases "k = 2") (auto simp: insert_Collect_compr dest!: not2_2_eq_1)
      show ?thesis
        unfolding out_set n'A n'B
      proof (rule valid_Adv_mono[OF steps(5)[unfolded f'1 f'2]])
        show "min ?wm_\<alpha> ?wm_\<beta> = min ?wm_\<alpha> ?wm_\<beta>" ..
        show "min (Max (insert ?wm_\<alpha> {ia. input.Adv 1 ia \<in> set is}))
                  (Max (insert ?wm_\<beta> {ia. input.Adv 2 ia \<in> set is}))
            = min (Max (insert ?wm_\<alpha> {ia. input.Adv 1 ia \<in> set is}))
                  (Max (insert ?wm_\<beta> {ia. input.Adv 2 ia \<in> set is}))" ..
        show "finite {i. output.Adv i \<in> set (fst (steps (union_op f' attrs X') is))}"
        proof -
          have "inj output.Adv" by (simp add: inj_def)
          from finite_vimageI[OF finite_set this] show ?thesis by (simp add: vimage_def)
        qed
        show "finite {ia. input.Adv 1 ia \<in> set is}" by (rule finS1)
        show "finite {ia. input.Adv 2 ia \<in> set is}" by (rule finS2)
        show "min wm_\<alpha> wm_\<beta> < min ?wm_\<alpha> ?wm_\<beta>" using True f'1 f'2 by simp
        show "wm_\<alpha> \<le> ?wm_\<alpha>" by (rule wle_a)
        show "wm_\<beta> \<le> ?wm_\<beta>" by (rule wle_b)
        show "insert ?m {i. output.Adv i \<in> set (fst (steps (union_op f' attrs X') is))}
            = insert (min ?wm_\<alpha> ?wm_\<beta>) {i. output.Adv i \<in> set (fst (steps (union_op f' attrs X') is))}"
          using f'1 f'2 by simp
        show "min wm_\<alpha> wm_\<beta> = min wm_\<alpha> wm_\<beta>" ..
        show "min (Max (insert wm_\<alpha> (insert ?wm_\<alpha> {ia. input.Adv 1 ia \<in> set is})))
                  (Max (insert wm_\<beta> (insert ?wm_\<beta> {ia. input.Adv 2 ia \<in> set is})))
            = min (Max (insert wm_\<alpha> (insert ?wm_\<alpha> {ia. input.Adv 1 ia \<in> set is})))
                  (Max (insert wm_\<beta> (insert ?wm_\<beta> {ia. input.Adv 2 ia \<in> set is})))" ..
      qed
    next
      case False
      then have out_set: "{i. output.Adv i \<in> set out} = {i. output.Adv i \<in> set (fst (steps (union_op f' attrs X') is))}"
        unfolding set_out by auto
      have eqw: "min ?wm_\<alpha> ?wm_\<beta> = min wm_\<alpha> wm_\<beta>"
      proof -
        have "min ?wm_\<alpha> ?wm_\<beta> \<le> min wm_\<alpha> wm_\<beta>" using False f'1 f'2 by auto
        moreover have "min wm_\<alpha> wm_\<beta> \<le> min ?wm_\<alpha> ?wm_\<beta>" by (rule min.mono[OF wle_a wle_b])
        ultimately show ?thesis by auto
      qed
      have mAx: "Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)})
               = Max (insert ?wm_\<alpha> {ia. input.Adv 1 ia \<in> set is})"
      proof (cases "k = 1")
        case True
        then have se: "{ia. input.Adv 1 ia \<in> set (input.Adv k i # is)} = insert i {ia. input.Adv 1 ia \<in> set is}"
          by auto
        have "wm_\<alpha> < i" using True 3(3) wm_alt(1) by simp
        hence le: "wm_\<alpha> \<le> Max (insert i {ia. input.Adv 1 ia \<in> set is})"
          using finS1 by (meson Max_ge finite.insertI insertI1 order_less_imp_le order_trans)
        show ?thesis unfolding se using True le finS1 by simp
      next
        case False then show ?thesis by (auto dest!: not1_2_eq_2)
      qed
      have mBx: "Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Adv k i # is)}) = Max (insert ?wm_\<beta> {ia. input.Adv 2 ia \<in> set is})"
      proof (cases "k = 2")
        case True
        then have se: "{ia. input.Adv 2 ia \<in> set (input.Adv k i # is)} = insert i {ia. input.Adv 2 ia \<in> set is}" by auto
        have "wm_\<beta> < i" using True 3(3) wm_alt(2) by simp
        hence le: "wm_\<beta> \<le> Max (insert i {ia. input.Adv 2 ia \<in> set is})"
          using finS2 by (meson Max_ge finite.insertI insertI1 order_less_imp_le order_trans)
        show ?thesis unfolding se using True le finS2 by simp
      next
        case False then show ?thesis by (auto dest!: not2_2_eq_1)
      qed
      show ?thesis unfolding out_set mAx mBx using steps(5)[unfolded f'1 f'2] eqw by simp
    qed
  qed
next 
  case (4 f attrs tp ts "is")
  obtain o1 M1 where s1: "step (union_op f attrs X) (input.TS tp ts) = (o1, M1)" by fastforce
  from union_op_step_TS[OF "4.prems"(1) s1] have e: "M1 = union_op f attrs X" "o1 = []" by auto
  from e s1 "4.prems"(3) have sis: "steps (union_op f attrs X) is = (out, M)" by (auto simp: steps_Cons)
  have vis: "valid_inputs f attrs is" using "4.prems"(2) by simp
  from 4(1)[OF "4.prems"(1) vis sis] show ?case by simp
qed

lemma oooverdicts_Union:
  assumes "FV_tra \<alpha> = FV_tra \<beta>"
  shows "oooverdicts \<pi> (Union \<alpha> \<beta>)
       = UNION (\<lambda>k. if k = (1 :: 2) then fv_tra \<alpha> else fv_tra \<beta>) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)"
proof -
  have fvU: "fv_tra (Union \<alpha> \<beta>) = fv_tra \<alpha>"
    using assms by (simp add: sane_union_idle)
  show ?thesis
    unfolding oooverdicts_def UNION_def fvU
    using assms by (auto simp: map_prod_def split_beta image_iff perm_tuple_map) (metis assms perm_tuple_map)
qed

end
