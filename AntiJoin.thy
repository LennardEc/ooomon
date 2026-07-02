theory AntiJoin
  imports
    Base
begin

primcorec antijoin_op :: "(2 \<Rightarrow> tp) \<Rightarrow> ('a list \<Rightarrow> 'a list) \<Rightarrow> (2 \<Rightarrow> (tp \<rightharpoonup> 'a list list)) \<Rightarrow> 'a binary_operator" where
  "antijoin_op f proj bufs = Op (\<lambda>i. case i of 
    input.Val k i v \<Rightarrow> (if k = 1 \<and> i < f 2
      then if proj v \<in> set (get_buf_epoch 2 i bufs)
        then ([], antijoin_op f proj bufs)
        else ([output.Val i v], antijoin_op f proj bufs)
      else ([], antijoin_op f proj
        (if k = 1 then if proj v \<in> set (get_buf_epoch 2 i bufs) then bufs else add_to_buf k i v bufs
        else (add_to_buf k i v bufs)(1 := (bufs 1)(i \<mapsto> [v' \<leftarrow> get_buf_epoch 1 i bufs. proj v' \<noteq> v])))))
   | input.Adv k i \<Rightarrow> let f' = f(k := i); m = min (f' 1) (f' 2);
       out = if f 2 < f' 2 then concat (map (\<lambda>i. map (output.Val i) (get_buf_epoch 1 i bufs)) [f 2 ..< f' 2]) else [];
       adv = if min (f 1) (f 2) < m then [output.Adv m] else []
       in (out @ adv, antijoin_op f' proj (clean_up_buffer2 bufs (\<lambda>k. if k = 1 then f' 2 else m)))
   | input.TS i t \<Rightarrow> ([], antijoin_op f proj bufs))"

definition "ANTIJOIN proj A B = {(v,i). (v,i) \<in> A \<and> (\<forall>w. (w,i) \<in> B \<longrightarrow> w \<noteq> proj v)}"

definition "wf_antijoini (wm_\<alpha> :: 'a :: preorder) (wm_\<beta> :: 'a) ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj attrs bufs \<longleftrightarrow>
  f (1 :: 2) = wm_\<alpha> \<and>
  f (2 :: 2) = wm_\<beta> \<and>
  proj = perm_tuple (fv_tra \<alpha>)  (fv_tra \<beta>) \<and>
  attrs (1 :: 2) = fv_tra \<alpha> \<and>
  attrs (2 :: 2) = fv_tra \<beta> \<and>
  FV_tra \<beta> \<subseteq> FV_tra \<alpha> \<and>
  (\<forall>(v,_) \<in> ooov\<alpha>. length v = length (attrs 1)) \<and>
  (\<forall>(v,_) \<in> ooov\<beta>. length v = length (attrs 2)) \<and>
  {(v, tp). v \<in> case_option {} set (bufs (1 :: 2) tp)} = {(v, tp) \<in> ooov\<alpha>. tp \<ge> wm_\<beta> \<and> (proj v, tp) \<notin> ooov\<beta>} \<and>
  {(v, tp). v \<in> case_option {} set (bufs (2 :: 2) tp)} = {(v, tp) \<in> ooov\<beta>. tp \<ge> min wm_\<alpha> wm_\<beta>}"

lemma wf_antijoini_cong_ooov\<alpha>:
  assumes "wf_antijoini wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj attrs bufs"
  assumes "{(v, tp) \<in> ooov\<alpha>'. tp \<ge> wm_\<beta>  \<and> (proj v, tp) \<notin> ooov\<beta>} = {(v, tp) \<in> ooov\<alpha>. tp \<ge> wm_\<beta>  \<and> (proj v, tp) \<notin> ooov\<beta>}"
  assumes "\<forall>(v,_) \<in> ooov\<alpha>'. length v = length (attrs 1)"
  shows "wf_antijoini wm_\<alpha> wm_\<beta> ooov\<alpha>' ooov\<beta> \<alpha> \<beta> f proj attrs bufs"
  using assms unfolding wf_antijoini_def by auto

lemma wf_antijoini_cong_ooov\<beta>:
  assumes "wf_antijoini wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj attrs bufs"
  assumes "{(v, tp) \<in> ooov\<beta>'. tp \<ge> min wm_\<alpha> wm_\<beta>} = {(v, tp) \<in> ooov\<beta>. tp \<ge> min wm_\<alpha> wm_\<beta>}"
  assumes "\<forall>(v,_) \<in> ooov\<beta>'. length v = length (attrs 2)"
  shows "wf_antijoini wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta>' \<alpha> \<beta> f proj attrs bufs"
proof -
  have H: "wf_antijoini wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj attrs bufs" using assms(1) .
  have H_conjs: "f 1 = wm_\<alpha>" "f 2 = wm_\<beta>" "proj = perm_tuple (fv_tra \<alpha>) (fv_tra \<beta>)"
    "attrs 1 = fv_tra \<alpha>" "attrs 2 = fv_tra \<beta>" "FV_tra \<beta> \<subseteq> FV_tra \<alpha>"
    "\<forall>(v,_)\<in>ooov\<alpha>. length v = length (attrs 1)"
    using H unfolding wf_antijoini_def by auto
  have buf1: "{(v, tp). v \<in> case_option {} set (bufs (1 :: 2) tp)} =
    {(v, tp) \<in> ooov\<alpha>. tp \<ge> wm_\<beta> \<and> (proj v, tp) \<notin> ooov\<beta>}"
    using H unfolding wf_antijoini_def by auto
  have buf2: "{(v, tp). v \<in> case_option {} set (bufs (2 :: 2) tp)} =
    {(v, tp) \<in> ooov\<beta>. tp \<ge> min wm_\<alpha> wm_\<beta>}"
    using H unfolding wf_antijoini_def by auto
  have \<beta>cong: "\<And>v tp. tp \<ge> min wm_\<alpha> wm_\<beta> \<Longrightarrow> (v, tp) \<in> ooov\<beta>' \<longleftrightarrow> (v, tp) \<in> ooov\<beta>"
    using assms(2) by (auto simp: set_eq_iff)
  have aux: "\<And>v tp. wm_\<beta> \<le> tp \<Longrightarrow> (proj v, tp) \<notin> ooov\<beta>' \<longleftrightarrow> (proj v, tp) \<notin> ooov\<beta>"
    by (metis \<beta>cong dual_order.trans min_def)
  show ?thesis
    unfolding wf_antijoini_def
  proof (intro conjI)
    show "f 1 = wm_\<alpha>" "f 2 = wm_\<beta>" "proj = perm_tuple (fv_tra \<alpha>) (fv_tra \<beta>)"
      "attrs 1 = fv_tra \<alpha>" "attrs 2 = fv_tra \<beta>" "FV_tra \<beta> \<subseteq> FV_tra \<alpha>"
      "\<forall>(v,_)\<in>ooov\<alpha>. length v = length (attrs 1)"
      using H_conjs by auto
    show "\<forall>(v,_)\<in>ooov\<beta>'. length v = length (attrs 2)"
      using assms(3) .
    show "{(v, tp). v \<in> case_option {} set (bufs (1 :: 2) tp)} =
      {(v, tp) \<in> ooov\<alpha>. tp \<ge> wm_\<beta> \<and> (proj v, tp) \<notin> ooov\<beta>'}"
      using buf1 aux by (simp add: set_eq_iff, auto)
    show "{(v, tp). v \<in> case_option {} set (bufs (2 :: 2) tp)} =
      {(v, tp) \<in> ooov\<beta>'. tp \<ge> min wm_\<alpha> wm_\<beta>}"
      using buf2 assms(2) by auto
  qed
qed

definition "wf_antijoin \<pi> \<alpha> \<beta> f proj attrs bufs \<longleftrightarrow>
  f (1 :: 2) = wm \<pi> \<alpha> \<and>
  f (2 :: 2) = wm \<pi> \<beta> \<and>
  proj = perm_tuple (fv_tra \<alpha>) (fv_tra \<beta>) \<and>
  attrs (1 :: 2) = fv_tra \<alpha> \<and>
  attrs (2 :: 2) = fv_tra \<beta> \<and>
  FV_tra \<beta> \<subseteq> FV_tra \<alpha> \<and>
  {(v, tp). v \<in> case_option {} set (bufs (1 :: 2) tp)} = {(v, tp) \<in> ANTIJOIN proj (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>). tp \<ge> wm \<pi> \<beta>} \<and>
  {(v, tp). v \<in> case_option {} set (bufs (2 :: 2) tp)} = {(v, tp) \<in> oooverdicts \<pi> \<beta>. tp \<ge> min (wm \<pi> \<alpha>) (wm \<pi> \<beta>)}"

lemma wf_antijoin_init: "wf_antijoin \<pi> \<alpha> \<beta> f proj attrs bufs \<Longrightarrow>
  wf_antijoini (wm \<pi> \<alpha>) (wm \<pi> \<beta>) {(v, tp) \<in> ANTIJOIN proj (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>). tp \<ge> wm \<pi> \<beta>} (oooverdicts \<pi> \<beta>) \<alpha> \<beta> f proj attrs bufs"
  unfolding wf_antijoini_def wf_antijoin_def ANTIJOIN_def
  by (auto simp: oooverdicts_def)

lemmas wf_antijoini_init = wf_antijoin_init


lemma antijoin_op_step_Val:
  assumes wfi: "wf_antijoini wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj attrs bufs"
  assumes wm_ge: "if k = 1 then wm_\<alpha> \<le> i else wm_\<beta> \<le> i"
  assumes len_v: "length v = length (attrs k)"
  assumes step: "step (antijoin_op f proj bufs) (input.Val k i v) = (out, M)"
  shows "\<exists>bufs'. M = antijoin_op f proj bufs' \<and>
     wf_antijoini wm_\<alpha> wm_\<beta>
       (if k = 1 then
          if i \<ge> wm_\<beta> \<and> (v, i) \<in> ANTIJOIN proj {(v, i)} ooov\<beta>
          then insert (v, i) ooov\<alpha>
          else ooov\<alpha>
        else ANTIJOIN proj ooov\<alpha> {(v, i)})
       (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<alpha> \<beta> f proj attrs bufs' \<and>
     set out = (\<lambda>(v, i). output.Val i v) ` (if k = 1 \<and> i < wm_\<beta> then ANTIJOIN proj {(v, i)} ooov\<beta> else {})"
proof -
  have wf: "f 1 = wm_\<alpha>" "f 2 = wm_\<beta>"
    "proj = perm_tuple (fv_tra \<alpha>) (fv_tra \<beta>)"
    "attrs 1 = fv_tra \<alpha>" "attrs 2 = fv_tra \<beta>"
    "(\<forall>(v,_) \<in> ooov\<alpha>. length v = length (attrs 1))"
    "(\<forall>(v,_) \<in> ooov\<beta>. length v = length (attrs 2))"
    "{(v, tp). v \<in> case_option {} set (bufs 1 tp)} = {(v, tp) \<in> ooov\<alpha>. tp \<ge> wm_\<beta> \<and> (proj v, tp) \<notin>  {(v, tp) \<in> ooov\<beta>. tp \<ge> min wm_\<alpha> wm_\<beta>}}"
    "{(v, tp). v \<in> case_option {} set (bufs 2 tp)} = {(v, tp) \<in> ooov\<beta>. tp \<ge> min wm_\<alpha> wm_\<beta>}"
    using wfi unfolding wf_antijoini_def by auto
  have wf_FV: "FV_tra \<beta> \<subseteq> FV_tra \<alpha>"
    using wfi unfolding wf_antijoini_def by auto
  have buf2_iff: "\<And>w. w \<in> set (get_buf_epoch 2 i bufs) \<longleftrightarrow> (w, i) \<in> ooov\<beta> \<and> i \<ge> min wm_\<alpha> wm_\<beta>"
    using wf(9) unfolding get_buf_epoch_def
    apply (auto split: option.splits)
    by (smt (verit) case_prod_conv mem_Collect_eq)
  have buf1_iff: "\<And>w. w \<in> set (get_buf_epoch 1 i bufs) \<longleftrightarrow> (w, i) \<in> ooov\<alpha> \<and> i \<ge> wm_\<beta> \<and> (proj w, i) \<notin> ooov\<beta>"
    using wf(8) unfolding get_buf_epoch_def
    apply (auto split: option.splits)
    by (smt (verit, best) mem_Collect_eq old.prod.case)
  have step_unfolded: "(if k = 1 \<and> i < f 2
       then if proj v \<in> set (get_buf_epoch 2 i bufs)
         then ([], antijoin_op f proj bufs)
         else ([output.Val i v], antijoin_op f proj bufs)
       else ([], antijoin_op f proj
         (if k = 1 then if proj v \<in> set (get_buf_epoch 2 i bufs) then bufs else add_to_buf k i v bufs
         else (add_to_buf k i v bufs)(1 := (bufs 1)(i \<mapsto> [v' \<leftarrow> get_buf_epoch 1 i bufs. proj v' \<noteq> v]))))) = (out, M)"
    using step by simp
  show ?thesis
  proof (cases "k = 1")
    case k1: True
    show ?thesis
    proof (cases "i < f 2")
      case ile: True
      show ?thesis
      proof (cases "proj v \<in> set (get_buf_epoch 2 i bufs)")
        case proj_in: True
        from step_unfolded k1 ile proj_in wf(2)
        have outs: "out = []" "M = antijoin_op f proj bufs" by auto
        have antijoin_false: "(v, i) \<notin> ANTIJOIN proj {(v, i)} ooov\<beta>"
          using proj_in buf2_iff ile wf(2) wm_ge k1
          unfolding ANTIJOIN_def 
          by (auto simp: not_le)
        show ?thesis
          apply (rule exI[of _ bufs])
          apply (intro conjI)
            apply (simp add: outs)
           apply (unfold wf_antijoini_def; intro conjI)
                    apply (simp add: wf)+
               apply (simp only: set_fv_tra[symmetric]; rule wf_FV)
          subgoal
            using antijoin_false k1 local.wf(3,4,6) by auto
           apply (simp add: wf(9))
          using outs k1 ile wf(2) antijoin_false
          using local.wf(7) apply blast
          using antijoin_false k1 local.wf(8) apply auto[1]
          apply (simp add: wf(9))
          using antijoin_false k1 local.wf(8) apply presburger
          by (smt (verit, best) ANTIJOIN_def Collect_empty_eq antijoin_false fst_conv
              image_is_empty list.set(1) local.wf(1,3) mem_Collect_eq outs(1) singletonD snd_conv
              split_beta)
       next
         case proj_out: False
         from step_unfolded k1 ile proj_out wf(2)
         have outs: "out = [output.Val i v]" "M = antijoin_op f proj bufs" by auto
         have antijoin_true: "(v, i) \<in> ANTIJOIN proj {(v, i)} ooov\<beta>"
           using proj_out buf2_iff ile wf(2) wm_ge k1
           unfolding ANTIJOIN_def
           by (auto simp: not_le)
         show ?thesis
           apply (rule exI[of _ bufs])
           apply (intro conjI)
             apply (simp add: outs)
            apply (unfold wf_antijoini_def; intro conjI)
                     apply (simp add: wf)+
           apply (metis set_fv_tra wfi wf_antijoini_def)
           using ile k1 local.wf(2,4,6) apply force
              apply (metis k1 local.wf(7))
           using ile k1 local.wf(2,8) apply auto[1]
           using k1 local.wf(9) apply presburger
           using ile k1 local.wf(2,8) apply auto[1]
           using antijoin_true outs(1) apply auto[1]
           by (smt (verit, ccfv_SIG) ANTIJOIN_def Collect_cong antijoin_true case_prodE empty_set
               fst_conv ile image_insert image_is_empty k1 list.simps(15) local.wf(2)
               mem_Collect_eq outs(1) singleton_conv2 snd_conv split_beta)
      qed
    next
      case igt: False
      show ?thesis
      proof (cases "proj v \<in> set (get_buf_epoch 2 i bufs)")
        case proj_in: True
        from step_unfolded k1 igt proj_in wf(2)
        have outs: "out = []" "M = antijoin_op f proj bufs" by auto
        have antijoin_false: "\<not> (i \<ge> wm_\<beta> \<and> (v, i) \<in> ANTIJOIN proj {(v, i)} ooov\<beta>)"
          using proj_in buf2_iff igt wf(1,2) wm_ge k1
          unfolding ANTIJOIN_def 
          by (auto simp: not_less)
        show ?thesis
          apply (rule exI[of _ bufs])
          apply (intro conjI)
            apply (simp add: outs)
           apply (unfold wf_antijoini_def; intro conjI)
                    apply (simp add: wf)+
          apply (simp only: set_fv_tra[symmetric]; rule wf_FV)
          using antijoin_false k1 local.wf(3,4,6) apply force
             apply (metis k1 local.wf(7))
            apply (simp add: antijoin_false k1 local.wf(8))
          using k1 local.wf(9) igt local.wf(2) outs(1) by auto
      next
        case proj_out: False
        from step_unfolded k1 igt proj_out wf(2)
        have outs: "out = []" "M = antijoin_op f proj (add_to_buf 1 i v bufs)" by (auto simp: k1)
        have antijoin_true: "i \<ge> wm_\<beta> \<and> (v, i) \<in> ANTIJOIN proj {(v, i)} ooov\<beta>"
          using proj_out buf2_iff igt wf(1,2) wm_ge k1
          unfolding ANTIJOIN_def 
          by (auto simp: not_less)
        show ?thesis
          apply (rule exI[of _ "add_to_buf 1 i v bufs"])
          apply (intro conjI)
            apply (simp add: outs)
           apply (unfold wf_antijoini_def; intro conjI)
                   apply (simp add: wf)+
          subgoal
             by (metis set_fv_tra wf_antijoini_def wfi)
           apply (simp add: k1 len_v local.wf(6)) 
           subgoal using wf(7) by (metis local.wf(7) k1)
          subgoal
            using wf(8) igt wf(2) antijoin_true
            unfolding add_to_buf_alt get_buf_epoch_def ANTIJOIN_def
            apply (auto split: option.splits simp: not_less List.insert_def)
            apply auto[10]
            apply (metis (lifting) buf1_iff emptyE empty_set get_buf_epoch_def option.simps(4))
            apply (smt (verit, best) case_prod_conv mem_Collect_eq option.distinct(1))
            apply auto
            apply (metis k1)+
            done
          subgoal using wf(9) unfolding add_to_buf_alt
            apply (auto split: option.splits)
            by (metis k1)
          using outs k1 igt wf(2) antijoin_true
          by (auto simp: not_less)
      qed
    qed
  next
    case k2: False \<comment> \<open>k = 2\<close>
    have k_eq: "k = 2" using k2 not1_2_eq_2 by blast
    let ?bufs' = "(add_to_buf k i v bufs)(1 := (bufs 1)(i \<mapsto> [v' \<leftarrow> get_buf_epoch 1 i bufs. proj v' \<noteq> v]))"
    from step_unfolded k2 have outs: "out = []" "M = antijoin_op f proj ?bufs'" by (auto simp: k_eq)
    show ?thesis
      apply (rule exI[of _ ?bufs'])
      apply (intro conjI)
        apply (simp add: outs)
       apply (unfold wf_antijoini_def; intro conjI)
                apply (simp add: wf)+
      apply (simp only: set_fv_tra[symmetric]; rule wf_FV)
      using ANTIJOIN_def k2 local.wf(4,6) apply fastforce
      subgoal
        using wf(5,7) len_v k_eq
        by (auto simp: add_to_buf_alt split: option.splits)
      subgoal
        using wf(8) buf1_iff k_eq
        unfolding ANTIJOIN_def add_to_buf_alt get_buf_epoch_def
        apply (auto split: option.splits simp: List.insert_def)
             apply fastforce
        apply fastforce
        apply (smt (verit, del_insts) case_prodD case_prodI mem_Collect_eq
            option.distinct(1))
apply (smt (verit, del_insts) case_prodD case_prodI mem_Collect_eq
            option.distinct(1))
        apply (smt (verit, ccfv_threshold) case_prod_conv mem_Collect_eq
            not_None_eq)
        by (smt (verit, best) case_prod_conv mem_Collect_eq option.distinct(1))
      subgoal
        using wf(9) k_eq
        unfolding add_to_buf_alt get_buf_epoch_def
        apply (auto split: option.splits simp: List.insert_def)
        using wm_ge apply auto
         apply (metis (mono_tags, lifting) case_prod_conv empty_iff local.wf(9) mem_Collect_eq
            option.simps(4))
        by (metis (mono_tags, lifting) case_prod_conv empty_iff local.wf(9) mem_Collect_eq
            option.simps(4))
      using outs k2 k_eq
      by auto
  qed
qed



lemma antijoin_op_step_TS:
  "wf_antijoini wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj attrs bufs \<Longrightarrow>
   step (antijoin_op f proj bufs) (input.TS i ts) = (out, M) \<Longrightarrow>
   M = antijoin_op f proj bufs \<and> wf_antijoini wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj attrs bufs \<and> out = []"
  unfolding antijoin_op.simps input.case by blast



lemma length_zero_one: "ANTIJOIN proj {(v,i)} ooov\<beta> = out \<Longrightarrow> card out = 0 \<or> card out = 1"
  unfolding ANTIJOIN_def
  by (smt (verit, best) Collect_cong Collect_conv_if2 card.empty
      card_eq_1_iff case_prodE insertE mem_Collect_eq)

lemma ANTIJOIN_Un1[simp]: "ANTIJOIN proj (A \<union> B) C = ANTIJOIN proj A C \<union> ANTIJOIN proj B C"
  unfolding ANTIJOIN_def by auto
lemma ANTIJOIN_Un2[simp]: "ANTIJOIN proj A (B \<union> C) = ANTIJOIN proj A B - {a. (proj (fst a), snd a) \<in> C}"
  unfolding ANTIJOIN_def by auto
lemma ANTIJOIN_compr: "ANTIJOIN proj (ANTIJOIN proj A B) C = ANTIJOIN proj A (B \<union> C)"
  unfolding ANTIJOIN_def by auto


lemma ANTIJOIN_alt: "ANTIJOIN proj A B = {(v,i). (v,i) \<in> A \<and> (proj v, i) \<notin> B}"
  unfolding ANTIJOIN_def by auto

lemma adv_k2:
  fixes proj :: "'a list \<Rightarrow> 'a list" and ooov\<alpha> ooov\<beta> S1 S2 :: "('a list \<times> nat) set"
    and wm_\<alpha> wm_\<beta> i Madv :: nat
  assumes "wm_\<beta> < i" and "i \<le> Madv"
    and S1v: "\<And>x j. (x,j) \<in> S1 \<Longrightarrow> wm_\<alpha> \<le> j"   and S2v: "\<And>x j. (x,j) \<in> S2 \<Longrightarrow> i \<le> j"
  defines "a\<alpha> \<equiv> {(v,j). (v,j) \<in> ooov\<alpha> \<and> i \<le> j \<and> (proj v,j) \<notin> ooov\<beta>}"
      and "a\<beta> \<equiv> {(v,j). (v,j) \<in> ooov\<beta> \<and> min wm_\<alpha> i \<le> j}"
  shows
   "ANTIJOIN proj {(v,j). (v,j) \<in> (ooov\<alpha> \<union> S1) \<and> j < Madv} (ooov\<beta> \<union> S2)
      - ANTIJOIN proj {(v,j). (v,j) \<in> ooov\<alpha> - S1 \<and> j < wm_\<beta>} ooov\<beta>
    = ANTIJOIN proj {(v,j). (v,j) \<in> ooov\<alpha> \<and> wm_\<beta> \<le> j \<and> j < i} ooov\<beta>
      \<union> (ANTIJOIN proj {(v,j). (v,j) \<in> (a\<alpha> \<union> S1) \<and> j < Madv} (a\<beta> \<union> S2)
         - ANTIJOIN proj {(v,j). (v,j) \<in> a\<alpha> - S1 \<and> j < i} a\<beta>)"
proof (rule set_eqI)
  fix x :: "'a list \<times> nat"
  obtain a b where x: "x = (a, b)" by (cases x)
  consider "b < wm_\<beta>" | "wm_\<beta> \<le> b \<and> b < i" | "i \<le> b" using assms by linarith
  then show
    "(x \<in> ANTIJOIN proj {(v,j). (v,j) \<in> (ooov\<alpha> \<union> S1) \<and> j < Madv} (ooov\<beta> \<union> S2)
            - ANTIJOIN proj {(v,j). (v,j) \<in> ooov\<alpha> - S1 \<and> j < wm_\<beta>} ooov\<beta>)
       = (x \<in> ANTIJOIN proj {(v,j). (v,j) \<in> ooov\<alpha> \<and> wm_\<beta> \<le> j \<and> j < i} ooov\<beta>
            \<union> (ANTIJOIN proj {(v,j). (v,j) \<in> (a\<alpha> \<union> S1) \<and> j < Madv} (a\<beta> \<union> S2)
               - ANTIJOIN proj {(v,j). (v,j) \<in> a\<alpha> - S1 \<and> j < i} a\<beta>))"
    unfolding ANTIJOIN_def a\<alpha>_def a\<beta>_def
    apply cases
      apply (use assms in \<open>auto simp: x dest: S1v S2v\<close>)
    using min_le_iff_disj apply blast
    by fastforce
qed


lemma adv_k1:
  fixes proj :: "'a list \<Rightarrow> 'a list" and ooov\<alpha> ooov\<beta> S1 S2 :: "('a list \<times> nat) set"
  assumes "wm_\<alpha> < i" and "wm_\<beta> \<le> Mb"
    and S1v: "\<And>x j. (x,j) \<in> S1 \<Longrightarrow> i \<le> j"   and S2v: "\<And>x j. (x,j) \<in> S2 \<Longrightarrow> wm_\<beta> \<le> j"
  defines "a\<alpha> \<equiv> {(v,j). (v,j) \<in> ooov\<alpha> \<and> wm_\<beta> \<le> j \<and> (proj v,j) \<notin> ooov\<beta>}"
      and "a\<beta> \<equiv> {(v,j). (v,j) \<in> ooov\<beta> \<and> min i wm_\<beta> \<le> j}"
  shows
   "ANTIJOIN proj {(v,j). (v,j) \<in> (ooov\<alpha> \<union> S1) \<and> j < Mb} (ooov\<beta> \<union> S2)
      - ANTIJOIN proj {(v,j). (v,j) \<in> ooov\<alpha> - S1 \<and> j < wm_\<beta>} ooov\<beta>
    = ANTIJOIN proj {(v,j). (v,j) \<in> (a\<alpha> \<union> S1) \<and> j < Mb} (a\<beta> \<union> S2)
      - ANTIJOIN proj {(v,j). (v,j) \<in> a\<alpha> - S1 \<and> j < wm_\<beta>} a\<beta>"
proof (rule set_eqI)
  fix x :: "'a list \<times> nat"
  obtain a b where x: "x = (a, b)" by (cases x)
  consider "b < wm_\<beta>" | "wm_\<beta> \<le> b \<and> b < i" | "i \<le> b" using assms by linarith
  then show
    "(x \<in> ANTIJOIN proj {(v,j). (v,j) \<in> (ooov\<alpha> \<union> S1) \<and> j < Mb} (ooov\<beta> \<union> S2)
            - ANTIJOIN proj {(v,j). (v,j) \<in> ooov\<alpha> - S1 \<and> j < wm_\<beta>} ooov\<beta>)
       = (x \<in> ANTIJOIN proj {(v,j). (v,j) \<in> (a\<alpha> \<union> S1) \<and> j < Mb} (a\<beta> \<union> S2)
            - ANTIJOIN proj {(v,j). (v,j) \<in> a\<alpha> - S1 \<and> j < wm_\<beta>} a\<beta>)"
    by cases (use assms in \<open>auto simp: x ANTIJOIN_alt a\<alpha>_def a\<beta>_def dest: S1v S2v\<close>)
qed

lemma oooverdicts_AntiJoin:
  assumes "FV_tra \<beta> \<subseteq> FV_tra \<alpha>"
  shows "oooverdicts \<pi> (AntiJoin \<alpha> \<beta>) =
    {(v,i) \<in> ANTIJOIN (perm_tuple (fv_tra \<alpha>) (fv_tra \<beta>)) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>). i < wm \<pi> \<beta>}"
  unfolding oooverdicts_def ANTIJOIN_def
  using assms
  apply (auto simp: sane_union_absorb perm_tuple_map perm_tuple_restrict map_upds_map_conv)
   apply (smt (verit, ccfv_SIG) comp_apply domD ooomon_cong option.sel restrict_in set_fv_tra subsetD)
  by blast

end
