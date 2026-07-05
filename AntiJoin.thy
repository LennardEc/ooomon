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

text \<open>Adding a tuple to a buffer inserts exactly that tuple into the buffer's contents set.\<close>
lemma add_to_buf_set:
  "{(w, tp). w \<in> case_option {} set (add_to_buf k i v bufs k tp)} =
   insert (v, i) {(w, tp). w \<in> case_option {} set (bufs k tp)}"
  by (auto simp: add_to_buf_alt split: option.splits)

lemma add_to_buf_set_other:
  assumes "k \<noteq> k'"
  shows "{(w, tp). w \<in> case_option {} set (add_to_buf k i v bufs k' tp)} =
         {(w, tp). w \<in> case_option {} set (bufs k' tp)}"
  using assms by (auto simp: add_to_buf_alt)

text \<open>Feeding a tuple that survives the antijoin into buffer 1 preserves the invariant,
      adding the tuple to the \<alpha>-verdicts.\<close>
lemma wf_antijoini_add_buf1:
  assumes wf: "wf_antijoini wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj attrs bufs"
  assumes ige: "wm_\<beta> \<le> i" and pv: "(proj v, i) \<notin> ooov\<beta>" and lv: "length v = length (attrs 1)"
  shows "wf_antijoini wm_\<alpha> wm_\<beta> (insert (v, i) ooov\<alpha>) ooov\<beta> \<alpha> \<beta> f proj attrs (add_to_buf 1 i v bufs)"
  unfolding wf_antijoini_def
proof (intro conjI)
  show "f 1 = wm_\<alpha>" "f 2 = wm_\<beta>" "proj = perm_tuple (fv_tra \<alpha>) (fv_tra \<beta>)"
    "attrs 1 = fv_tra \<alpha>" "attrs 2 = fv_tra \<beta>" "FV_tra \<beta> \<subseteq> FV_tra \<alpha>"
    using wf unfolding wf_antijoini_def by auto
  show "\<forall>(v,_)\<in>insert (v, i) ooov\<alpha>. length v = length (attrs 1)"
    using wf lv unfolding wf_antijoini_def by auto
  show "\<forall>(v,_)\<in>ooov\<beta>. length v = length (attrs 2)"
    using wf unfolding wf_antijoini_def by auto
  show "{(w, tp). w \<in> case_option {} set (add_to_buf 1 i v bufs 1 tp)} =
        {(w, tp) \<in> insert (v, i) ooov\<alpha>. tp \<ge> wm_\<beta> \<and> (proj w, tp) \<notin> ooov\<beta>}"
  proof -
    have b1: "{(w, tp). w \<in> case_option {} set (bufs 1 tp)} =
          {(w, tp) \<in> ooov\<alpha>. tp \<ge> wm_\<beta> \<and> (proj w, tp) \<notin> ooov\<beta>}"
      using wf unfolding wf_antijoini_def by simp
    show ?thesis
      unfolding add_to_buf_set b1 using ige pv by auto
  qed
  show "{(w, tp). w \<in> case_option {} set (add_to_buf 1 i v bufs 2 tp)} =
        {(w, tp) \<in> ooov\<beta>. tp \<ge> min wm_\<alpha> wm_\<beta>}"
  proof -
    have neq: "(1 :: 2) \<noteq> 2" by simp
    have b2: "{(w, tp). w \<in> case_option {} set (bufs 2 tp)} =
          {(w, tp) \<in> ooov\<beta>. tp \<ge> min wm_\<alpha> wm_\<beta>}"
      using wf unfolding wf_antijoini_def by simp
    show ?thesis
      unfolding add_to_buf_set_other[OF neq] b2 by (rule refl)
  qed
qed

lemma wf_antijoini_add_buf2_filter1:
  assumes wf: "wf_antijoini wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj attrs bufs"
  assumes ige: "min wm_\<alpha> wm_\<beta> \<le> i" and lv: "length v = length (attrs 2)"
  shows "wf_antijoini wm_\<alpha> wm_\<beta> (ANTIJOIN proj ooov\<alpha> {(v, i)}) (insert (v, i) ooov\<beta>) \<alpha> \<beta> f proj attrs
           ((add_to_buf 2 i v bufs)(1 := (bufs 1)(i \<mapsto> [v' \<leftarrow> get_buf_epoch 1 i bufs. proj v' \<noteq> v])))"
  unfolding wf_antijoini_def
proof (intro conjI)
  show "f 1 = wm_\<alpha>" "f 2 = wm_\<beta>" "proj = perm_tuple (fv_tra \<alpha>) (fv_tra \<beta>)"
    "attrs 1 = fv_tra \<alpha>" "attrs 2 = fv_tra \<beta>" "FV_tra \<beta> \<subseteq> FV_tra \<alpha>"
    using wf unfolding wf_antijoini_def by auto
  show "\<forall>(w,_)\<in>ANTIJOIN proj ooov\<alpha> {(v, i)}. length w = length (attrs 1)"
    using wf unfolding wf_antijoini_def ANTIJOIN_def by auto
  show "\<forall>(w,_)\<in>insert (v, i) ooov\<beta>. length w = length (attrs 2)"
    using wf lv unfolding wf_antijoini_def by auto
  show "{(w, tp). w \<in> case_option {} set (((add_to_buf 2 i v bufs)(1 := (bufs 1)(i \<mapsto> [v' \<leftarrow> get_buf_epoch 1 i bufs. proj v' \<noteq> v]))) 1 tp)} =
        {(w, tp) \<in> ANTIJOIN proj ooov\<alpha> {(v, i)}. tp \<ge> wm_\<beta> \<and> (proj w, tp) \<notin> insert (v, i) ooov\<beta>}"
  proof -
    have B1: "\<And>w tp. w \<in> case_option {} set (bufs 1 tp) \<longleftrightarrow> (w, tp) \<in> ooov\<alpha> \<and> tp \<ge> wm_\<beta> \<and> (proj w, tp) \<notin> ooov\<beta>"
      using wf unfolding wf_antijoini_def by (auto simp: set_eq_iff)
    have contents: "case_option {} set (((add_to_buf 2 i v bufs)(1 := (bufs 1)(i \<mapsto> [v' \<leftarrow> get_buf_epoch 1 i bufs. proj v' \<noteq> v]))) 1 tp) =
                    (if tp = i then {w \<in> case_option {} set (bufs 1 i). proj w \<noteq> v} else case_option {} set (bufs 1 tp))" for tp
      by (auto simp: get_buf_epoch_def split: option.splits)
    show ?thesis
      unfolding ANTIJOIN_def
      using B1 contents by auto
  qed
  show "{(w, tp). w \<in> case_option {} set (((add_to_buf 2 i v bufs)(1 := (bufs 1)(i \<mapsto> [v' \<leftarrow> get_buf_epoch 1 i bufs. proj v' \<noteq> v]))) 2 tp)} =
        {(w, tp) \<in> insert (v, i) ooov\<beta>. tp \<ge> min wm_\<alpha> wm_\<beta>}"
  proof -
    have B2: "{(w, tp). w \<in> case_option {} set (bufs 2 tp)} = {(w, tp) \<in> ooov\<beta>. tp \<ge> min wm_\<alpha> wm_\<beta>}"
      using wf unfolding wf_antijoini_def by simp
    have upd2: "((add_to_buf 2 i v bufs)(1 := (bufs 1)(i \<mapsto> [v' \<leftarrow> get_buf_epoch 1 i bufs. proj v' \<noteq> v]))) 2 = add_to_buf 2 i v bufs 2"
      by simp
    have "{(w, tp). w \<in> case_option {} set (((add_to_buf 2 i v bufs)(1 := (bufs 1)(i \<mapsto> [v' \<leftarrow> get_buf_epoch 1 i bufs. proj v' \<noteq> v]))) 2 tp)} =
          insert (v, i) {(w, tp) \<in> ooov\<beta>. tp \<ge> min wm_\<alpha> wm_\<beta>}"
      unfolding upd2 add_to_buf_set B2 by (rule refl)
    also have "... = {(w, tp) \<in> insert (v, i) ooov\<beta>. tp \<ge> min wm_\<alpha> wm_\<beta>}"
      using ige by auto
    finally show ?thesis .
  qed
qed

lemma ANTIJOIN_singleton:
  "ANTIJOIN proj {(v, i)} ooov\<beta> = (if (proj v, i) \<notin> ooov\<beta> then {(v, i)} else {})"
  unfolding ANTIJOIN_def by auto

lemma antijoin_op_step_Val:
  assumes wfi: "wf_antijoini wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj attrs bufs"
  assumes wm_ge: "if k = 1 then wm_\<alpha> \<le> i else wm_\<beta> \<le> i"
  assumes len_v: "length v = length (attrs k)"
  assumes step: "step (antijoin_op f proj bufs) (input.Val k i v) = (out, M)"
  shows "\<exists>bufs'. M = antijoin_op f proj bufs' \<and>
     wf_antijoini wm_\<alpha> wm_\<beta>
       (if k = 1 then if i \<ge> wm_\<beta> \<and> (v, i) \<in> ANTIJOIN proj {(v, i)} ooov\<beta> then insert (v, i) ooov\<alpha> else ooov\<alpha>
        else ANTIJOIN proj ooov\<alpha> {(v, i)})
       (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<alpha> \<beta> f proj attrs bufs' \<and>
     set out = (\<lambda>(v, i). output.Val i v) ` (if k = 1 \<and> i < wm_\<beta> then ANTIJOIN proj {(v, i)} ooov\<beta> else {})"
proof -
  have f2: "f 2 = wm_\<beta>" using wfi unfolding wf_antijoini_def by simp
  have buf2_iff: "w \<in> set (get_buf_epoch 2 i bufs) \<longleftrightarrow> (w, i) \<in> ooov\<beta> \<and> min wm_\<alpha> wm_\<beta> \<le> i" for w
  proof -
    have eq: "{(w, tp). w \<in> case_option {} set (bufs 2 tp)} = {(w, tp) \<in> ooov\<beta>. tp \<ge> min wm_\<alpha> wm_\<beta>}"
      using wfi unfolding wf_antijoini_def by simp
    have "w \<in> case_option {} set (bufs 2 i) \<longleftrightarrow> (w, i) \<in> ooov\<beta> \<and> min wm_\<alpha> wm_\<beta> \<le> i"
      using eq by (auto simp: set_eq_iff)
    then show ?thesis
      unfolding get_buf_epoch_def by (auto split: option.splits)
  qed
  have step': "(if k = 1 \<and> i < f 2
       then if proj v \<in> set (get_buf_epoch 2 i bufs)
            then ([], antijoin_op f proj bufs)
            else ([output.Val i v], antijoin_op f proj bufs)
       else ([], antijoin_op f proj
         (if k = 1 then if proj v \<in> set (get_buf_epoch 2 i bufs) then bufs else add_to_buf k i v bufs
          else (add_to_buf k i v bufs)(1 := (bufs 1)(i \<mapsto> [v' \<leftarrow> get_buf_epoch 1 i bufs. proj v' \<noteq> v]))))) = (out, M)"
    using step by simp
  consider (early) "k = 1" "i < wm_\<beta>"
    | (blocked) "k = 1" "\<not> i < wm_\<beta>" "proj v \<in> set (get_buf_epoch 2 i bufs)"
    | (buffer1) "k = 1" "\<not> i < wm_\<beta>" "proj v \<notin> set (get_buf_epoch 2 i bufs)"
    | (buffer2) "k \<noteq> 1"
    by blast
  then show ?thesis
  proof cases
    case early
    have "wm_\<alpha> \<le> i" using wm_ge early by simp
    then have le: "min wm_\<alpha> wm_\<beta> \<le> i" by (rule min.coboundedI1)
    have b2: "proj v \<in> set (get_buf_epoch 2 i bufs) \<longleftrightarrow> (proj v, i) \<in> ooov\<beta>"
      using buf2_iff le by blast
    have M_eq: "M = antijoin_op f proj bufs"
      using step' early f2 by (simp split: if_splits)
    have out_eq: "out = (if proj v \<in> set (get_buf_epoch 2 i bufs) then [] else [output.Val i v])"
      using step' early f2 by (simp split: if_splits)
    show ?thesis
    proof (rule exI[of _ bufs], intro conjI, goal_cases)
      case 1 show ?case by (rule M_eq)
    next
      case 2 show ?case using wfi early by simp
    next
      case 3 show ?case using out_eq b2 early by (auto simp: ANTIJOIN_singleton)
    qed
  next
    case blocked
    have "wm_\<alpha> \<le> i" using wm_ge blocked by simp
    then have le: "min wm_\<alpha> wm_\<beta> \<le> i" by (rule min.coboundedI1)
    have in\<beta>: "(proj v, i) \<in> ooov\<beta>" using blocked buf2_iff le by blast
    have notin: "(v, i) \<notin> ANTIJOIN proj {(v, i)} ooov\<beta>" using in\<beta> by (simp add: ANTIJOIN_singleton)
    have M_eq: "M = antijoin_op f proj bufs" using step' blocked f2 by simp
    have out_eq: "out = []" using step' blocked f2 by simp
    show ?thesis
    proof (rule exI[of _ bufs], intro conjI, goal_cases)
      case 1 show ?case by (rule M_eq)
    next
      case 2 show ?case using wfi notin blocked by simp
    next
      case 3 show ?case using out_eq blocked by simp
    qed
  next
    case buffer1
    have "wm_\<alpha> \<le> i" using wm_ge buffer1 by simp
    then have le: "min wm_\<alpha> wm_\<beta> \<le> i" by (rule min.coboundedI1)
    have ge: "wm_\<beta> \<le> i" using buffer1 by simp
    have notin\<beta>: "(proj v, i) \<notin> ooov\<beta>" using buffer1 buf2_iff le by blast
    have len1: "length v = length (attrs 1)" using len_v buffer1 by simp
    have av: "(v, i) \<in> ANTIJOIN proj {(v, i)} ooov\<beta>" using notin\<beta> by (simp add: ANTIJOIN_singleton)
    have M_eq: "M = antijoin_op f proj (add_to_buf 1 i v bufs)" using step' buffer1 f2 by simp
    have out_eq: "out = []" using step' buffer1 f2 by simp
    show ?thesis
    proof (rule exI[of _ "add_to_buf 1 i v bufs"], intro conjI, goal_cases)
      case 1 show ?case by (rule M_eq)
    next
      case 2
      have "wf_antijoini wm_\<alpha> wm_\<beta> (insert (v, i) ooov\<alpha>) ooov\<beta> \<alpha> \<beta> f proj attrs (add_to_buf 1 i v bufs)"
        by (rule wf_antijoini_add_buf1[OF wfi ge notin\<beta> len1])
      then show ?case using av ge buffer1 by simp
    next
      case 3 show ?case using out_eq buffer1 by simp
    qed
  next
    case buffer2
    have k2: "k = 2" using buffer2 not1_2_eq_2 by blast
    have "wm_\<beta> \<le> i" using wm_ge k2 by simp
    then have le: "min wm_\<alpha> wm_\<beta> \<le> i" by (rule min.coboundedI2)
    have len2: "length v = length (attrs 2)" using len_v k2 by simp
    have M_eq: "M = antijoin_op f proj ((add_to_buf k i v bufs)(1 := (bufs 1)(i \<mapsto> [v' \<leftarrow> get_buf_epoch 1 i bufs. proj v' \<noteq> v])))"
      using step' buffer2 by simp
    have out_eq: "out = []" using step' buffer2 by simp
    show ?thesis
    proof (rule exI[of _ "(add_to_buf k i v bufs)(1 := (bufs 1)(i \<mapsto> [v' \<leftarrow> get_buf_epoch 1 i bufs. proj v' \<noteq> v]))"], intro conjI, goal_cases)
      case 1 show ?case by (rule M_eq)
    next
      case 2
      have "wf_antijoini wm_\<alpha> wm_\<beta> (ANTIJOIN proj ooov\<alpha> {(v, i)}) (insert (v, i) ooov\<beta>) \<alpha> \<beta> f proj attrs
              ((add_to_buf 2 i v bufs)(1 := (bufs 1)(i \<mapsto> [v' \<leftarrow> get_buf_epoch 1 i bufs. proj v' \<noteq> v])))"
        by (rule wf_antijoini_add_buf2_filter1[OF wfi le len2])
      then show ?case using k2 by simp
    next
      case 3 show ?case using out_eq buffer2 by simp
    qed
  qed
qed

lemma antijoin_op_step_TS:
  "wf_antijoini wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj attrs bufs \<Longrightarrow>
   step (antijoin_op f proj bufs) (input.TS i ts) = (out, M) \<Longrightarrow>
   M = antijoin_op f proj bufs \<and> wf_antijoini wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj attrs bufs \<and> out = []"
  unfolding antijoin_op.simps input.case by blast

lemma length_zero_one: "ANTIJOIN proj {(v,i)} ooov\<beta> = out \<Longrightarrow> card out = 0 \<or> card out = 1"
proof -
  assume "ANTIJOIN proj {(v,i)} ooov\<beta> = out"
  then have sub: "out \<subseteq> {(v,i)}"
    unfolding ANTIJOIN_def by auto
  have "card out \<le> card {(v,i)}"
    by (rule card_mono[OF _ sub]) simp
  also have "card {(v,i)} = 1"
    by simp
  finally have "card out \<le> 1" .
  then show "card out = 0 \<or> card out = 1"
    by linarith
qed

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
  proof cases
    case 1
    then show ?thesis unfolding ANTIJOIN_def a\<alpha>_def a\<beta>_def using assms by (auto simp: x dest: S1v S2v) fastforce
  next
    case 2
    then show ?thesis unfolding ANTIJOIN_def a\<alpha>_def a\<beta>_def using assms min_le_iff_disj by (auto simp: x dest: S1v S2v) fast
  next
    case 3
    then show ?thesis unfolding ANTIJOIN_def a\<alpha>_def a\<beta>_def using assms by (auto simp: x dest: S1v S2v)
  qed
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


lemma antijoin_op_step_Adv:
  assumes wfi: "wf_antijoini wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj attrs bufs"
  assumes wm_gt: "if k = 1 then wm_\<alpha> < i else wm_\<beta> < i"
  assumes step: "step (antijoin_op f proj bufs) (input.Adv k i) = (out, M)"
  shows "\<exists>f' bufs'. M = antijoin_op f' proj bufs' \<and>
     f' = f(k := i) \<and>
     bufs' = clean_up_buffer2 bufs (\<lambda>k'. if k' = 1 then f' 2 else min (f' 1) (f' 2)) \<and>
     (let wm_\<alpha>' = f' 1; wm_\<beta>' = f' 2; m = min (f' 1) (f' 2) in
      wf_antijoini wm_\<alpha>' wm_\<beta>'
        {(v, j) \<in> ooov\<alpha>. j \<ge> wm_\<beta>' \<and> (proj v, j) \<notin> ooov\<beta>}
        {(v, j) \<in> ooov\<beta>. j \<ge> m}
        \<alpha> \<beta> f' proj attrs bufs' \<and>
      out = (if f 2 < f' 2
               then concat (map (\<lambda>j. map (output.Val j) (get_buf_epoch 1 j bufs)) [f 2 ..< f' 2])
               else []) @ (if min (f 1) (f 2) < m then [output.Adv m] else []))"
proof -
  have wf: "f 1 = wm_\<alpha>" "f 2 = wm_\<beta>"
    "proj = perm_tuple (fv_tra \<alpha>) (fv_tra \<beta>) "
    "attrs 1 = fv_tra \<alpha>" "attrs 2 = fv_tra \<beta>"
    "(\<forall>(v,_) \<in> ooov\<alpha>. length v = length (attrs 1))"
    "(\<forall>(v,_) \<in> ooov\<beta>. length v = length (attrs 2))"
    "{(v, tp). v \<in> case_option {} set (bufs 1 tp)} = {(v, tp) \<in> ooov\<alpha>. tp \<ge> wm_\<beta> \<and> (proj v, tp) \<notin> {(v, tp) \<in> ooov\<beta>. tp \<ge> min wm_\<alpha> wm_\<beta>}}"
    "{(v, tp). v \<in> case_option {} set (bufs 2 tp)} = {(v, tp) \<in> ooov\<beta>. tp \<ge> min wm_\<alpha> wm_\<beta>}"
    using wfi unfolding wf_antijoini_def by auto
  define f' where "f' \<equiv> f(k := i)"
  define m where "m \<equiv> min (f' 1) (f' 2)"
  define bufs' where "bufs' \<equiv> clean_up_buffer2 bufs (\<lambda>k'. if k' = 1 then f' 2 else m)"
  have f'1: "f' 1 = (if k = 1 then i else wm_\<alpha>)" by (simp add: f'_def wf(1))
  have f'2: "f' 2 = (if k = 2 then i else wm_\<beta>)" by (simp add: f'_def wf(2))
  have m_ge: "m \<ge> min wm_\<alpha> wm_\<beta>"
    using wm_gt
    unfolding m_def f'1 f'2 by (auto dest!: not1_2_eq_2 not2_2_eq_1)
  have step_eq: "out = (if f 2 < f' 2 then concat (map (\<lambda>j. map (output.Val j) (get_buf_epoch 1 j bufs)) [f 2..<f' 2]) else []) @
                       (if min (f 1) (f 2) < m then [output.Adv m] else [])"
       "M = antijoin_op f' proj bufs'"
    using step
    unfolding antijoin_op.simps input.case Let_def f'_def m_def bufs'_def
    by (auto simp: clean_up_buffer2_def)
  have new_wf: "wf_antijoini (f' 1) (f' 2) {(v, j) \<in> ooov\<alpha>. j \<ge> f' 2 \<and> (proj v, j) \<notin> ooov\<beta>} {(v, j) \<in> ooov\<beta>. j \<ge> m}  \<alpha> \<beta> f' proj attrs bufs'"
    unfolding wf_antijoini_def
  proof (intro conjI)
    show "f' 1 = f' 1" by simp
    show "f' 2 = f' 2" by simp
    show "proj = perm_tuple (fv_tra \<alpha>) (fv_tra \<beta>)" by (simp add: wf(3))
    show "attrs 1 = fv_tra \<alpha>" by (simp add: wf(4))
    show "attrs 2 = fv_tra \<beta>" by (simp add: wf(5))
    show "FV_tra \<beta> \<subseteq> FV_tra \<alpha>"
      using wfi unfolding wf_antijoini_def by auto
    show "\<forall>(v,_) \<in> {(v,j) \<in> ooov\<alpha>. j \<ge> f' 2 \<and>
        (proj v, j) \<notin> ooov\<beta>}. length v = length (attrs 1)"
      using wf(6) by auto
    show "\<forall>(v,_) \<in> {(v,j) \<in> ooov\<beta>. j \<ge> m}. length v = length (attrs 2)"
      using wf(7) by auto
    show "{(v, tp). v \<in> (case bufs' 1 tp of None \<Rightarrow> {} | Some x \<Rightarrow> set x)} =
    {(v, tp). (v, tp) \<in> {(v, j). (v, j) \<in> ooov\<alpha> \<and> f' 2 \<le> j \<and> (proj v, j) \<notin> ooov\<beta>} \<and> f' 2 \<le> tp \<and>
     (proj v, tp) \<notin> {(v, j). (v, j) \<in> ooov\<beta> \<and> m \<le> j}}"
    proof -
      have f'2_ge: "f' 2 \<ge> wm_\<beta>"
        using wm_gt unfolding f'2 by (auto dest!: not1_2_eq_2 not2_2_eq_1)
      have buf1_cleanup: "bufs' 1 = clean_up_buffer (bufs 1) (f' 2)"
        unfolding bufs'_def clean_up_buffer2_def by simp
      hence "case_option {} set (bufs' 1 tp) =
             (if tp \<ge> f' 2 then case_option {} set (bufs 1 tp) else {})" for tp
        by (simp split: option.splits)
      thus ?thesis using wf(8) f'2_ge by force
    qed
    show "{(v, tp). v \<in> case_option {} set (bufs' 2 tp)} =
          {(v, tp) \<in> {(v, j) \<in> ooov\<beta>. j \<ge> m}. tp \<ge> min (f' 1) (f' 2)}"
    proof -
      have buf2_cleanup: "bufs' 2 = clean_up_buffer (bufs 2) m"
        unfolding bufs'_def clean_up_buffer2_def m_def by simp
      hence "case_option {} set (bufs' 2 tp) =
             (if tp \<ge> m then case_option {} set (bufs 2 tp) else {})" for tp
        by (simp split: option.splits)
      thus ?thesis using wf(9) m_ge by (force simp: m_def)  
    qed
  qed
  show ?thesis
  proof (rule exI[of _ f'], rule exI[of _ bufs'], intro conjI)
    show "M = antijoin_op f' proj bufs'" by (simp add: step_eq(2))
    show "f' = f(k := i)" by (simp add: f'_def)
    show "bufs' = clean_up_buffer2 bufs (\<lambda>k'. if k' = 1 then f' 2 else min (f' 1) (f' 2))"
      unfolding bufs'_def m_def by (rule refl)
    show "let wm_\<alpha>' = f' 1; wm_\<beta>' = f' 2; m = min (f' 1) (f' 2) in
      wf_antijoini wm_\<alpha>' wm_\<beta>'
        {(v, j) \<in> ooov\<alpha>. j \<ge> wm_\<beta>' \<and> (proj v, j) \<notin> ooov\<beta>}
        {(v, j) \<in> ooov\<beta>. j \<ge> m}
        \<alpha> \<beta> f' proj attrs bufs' \<and>
      out = (if f 2 < f' 2
               then concat (map (\<lambda>j. map (output.Val j) (get_buf_epoch 1 j bufs)) [f 2 ..< f' 2])
               else []) @ (if min (f 1) (f 2) < m then [output.Adv m] else [])"
    proof (unfold Let_def, intro conjI)
      show "wf_antijoini (f' 1) (f' 2)
              {(v, j) \<in> ooov\<alpha>. j \<ge> f' 2 \<and> (proj v, j) \<notin> ooov\<beta>}
              {(v, j) \<in> ooov\<beta>. j \<ge> min (f' 1) (f' 2)}
              \<alpha> \<beta> f' proj attrs bufs'"
        using new_wf[unfolded m_def] .
      show "out = (if f 2 < f' 2
                     then concat (map (\<lambda>j. map (output.Val j) (get_buf_epoch 1 j bufs)) [f 2 ..< f' 2])
                     else []) @ (if min (f 1) (f 2) < min (f' 1) (f' 2) then [output.Adv (min (f' 1) (f' 2))] else [])"
        using step_eq(1)[unfolded m_def] .
    qed
  qed
qed

lemma oooverdicts_AntiJoin:
  assumes "FV_tra \<beta> \<subseteq> FV_tra \<alpha>"
  shows "oooverdicts \<pi> (AntiJoin \<alpha> \<beta>) =
    {(v,i) \<in> ANTIJOIN (perm_tuple (fv_tra \<alpha>) (fv_tra \<beta>)) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>). i < wm \<pi> \<beta>}"
  unfolding oooverdicts_def ANTIJOIN_def
  using assms
proof (auto simp: sane_union_absorb perm_tuple_map perm_tuple_restrict map_upds_map_conv, goal_cases)
  case (1 v i va)
  have "ooomon \<pi> va i \<beta> = ooomon \<pi> v i \<beta>"
  proof (rule ooomon_cong)
    show "\<forall>x \<in> FV_tra \<beta>. va x = v x" using 1 by fastforce
  qed
  then show ?case using 1 by simp
next
  case (2 b v)
  have dom_v: "fv (mfotl_of_tra \<beta>) \<subseteq> dom v" using 2 by simp
  have "\<not> ooomon \<pi> v b \<beta>"
  proof
    assume "ooomon \<pi> v b \<beta>"
    with dom_v 2 have "map (the \<circ> v) (fv_tra \<beta>) \<noteq> map (the \<circ> v) (fv_tra \<beta>)" by blast
    then show False by simp
  qed
  with 2 show ?case by blast
qed

lemma antijoin_op_steps: "wf_antijoini wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj attrs bufs \<Longrightarrow> valid_inputs f attrs is \<Longrightarrow>
   steps (antijoin_op f proj bufs) is = (out, M) \<Longrightarrow>
   valid_outputs (min wm_\<alpha> wm_\<beta>) (length (attrs 1)) out \<and>
    (\<exists>f' bufs'. M = antijoin_op f' proj bufs' \<and>
      wf_antijoini
        (Max (insert wm_\<alpha> {i. input.Adv 1 i \<in> set is}))
        (Max (insert wm_\<beta> {i. input.Adv 2 i \<in> set is})) 
        (ANTIJOIN proj (ooov\<alpha> \<union> {(v, i). input.Val 1 i v \<in> set is \<and> i \<ge> (Max (insert wm_\<beta> {i. input.Adv 2 i \<in> set is}))}) (ooov\<beta> \<union> {(v', i). input.Val 2 i v' \<in> set is}))
        (ooov\<beta> \<union> {(v, i). input.Val 2 i v \<in> set is}) \<alpha> \<beta> f' proj attrs bufs') \<and>
   {(v, i). output.Val i v \<in> set out} = 
    (ANTIJOIN proj 
      {(v,i). (v,i) \<in> (ooov\<alpha> \<union> {(v, i). input.Val 1 i v \<in> set is}) \<and> i < (Max (insert wm_\<beta> {i. input.Adv 2 i \<in> set is}))}
      (ooov\<beta> \<union> {(v, i). input.Val 2 i v \<in> set is})) - 
    (ANTIJOIN proj {(v,i). (v,i) \<in> ooov\<alpha> - {(x,j). input.Val 1 j x \<in> set is} \<and> i < wm_\<beta>} ooov\<beta>)
   \<and> valid_Adv {i. output.Adv i \<in> set out} (min wm_\<alpha> wm_\<beta>)
     (min (Max (insert wm_\<alpha> {i. input.Adv 1 i \<in> set is})) (Max (insert wm_\<beta> {i. input.Adv 2 i \<in> set is})))"
proof (induct f attrs "is" arbitrary: proj bufs out M wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> rule: valid_inputs.induct)
  case (1 f attrs)
  then have wf: "wf_antijoini wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj attrs bufs"
    and M: "M = antijoin_op f proj bufs" and out: "out = []" by auto
  have wfA: "wf_antijoini wm_\<alpha> wm_\<beta> (ANTIJOIN proj ooov\<alpha> ooov\<beta>) ooov\<beta> \<alpha> \<beta> f proj attrs bufs"
    using wf unfolding wf_antijoini_def ANTIJOIN_def by auto
  show ?case unfolding M out
    using wfA by (auto simp: ANTIJOIN_def intro!: exI[of _ f] exI[of _ bufs])
next
  case (2 f attrs k i v "is")
  then have wm_alt: "wm_\<alpha> = f 1" "wm_\<beta> = f 2" by (simp_all add: wf_antijoini_def)
  then obtain out_val' M_val' where out'_M': "step (antijoin_op f proj bufs) (input.Val k i v) = (out_val', M_val')" by fastforce
  have v_len: "length v = length (attrs k)" and v_ge: "f k \<le> i" using 2 by auto
  have step_pre: "if k = 1 then wm_\<alpha> \<le> i else wm_\<beta> \<le> i" using v_ge wm_alt exhaust_2'[of k] by auto
  from antijoin_op_step_Val[OF 2(2) step_pre v_len out'_M'] obtain bufs' where step1: "M_val' = antijoin_op f proj bufs'"
     "wf_antijoini wm_\<alpha> wm_\<beta> 
        (if k = 1 then
          if i \<ge> wm_\<beta> \<and> (v, i) \<in> ANTIJOIN proj {(v, i)} ooov\<beta>
          then insert (v, i) ooov\<alpha> else ooov\<alpha>
          else ANTIJOIN proj ooov\<alpha> {(v, i)}) 
        (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) 
        \<alpha> \<beta> f proj attrs bufs'"
     "set out_val' = (\<lambda>(v,i). output.Val i v) ` (if k = 1 \<and> i < wm_\<beta> then ANTIJOIN proj {(v,i)} ooov\<beta> else {})" by auto
  have len_out': "length u = length (attrs 1)" if uj: "output.Val j u \<in> set out_val'" for j u
  proof -
    from uj step1(3) have "(u, j) \<in> (if k = 1 \<and> i < wm_\<beta> then ANTIJOIN proj {(v, i)} ooov\<beta> else {})" by (force simp: image_iff)
    then have "u = v" "k = 1" by (auto simp: ANTIJOIN_def split: if_splits)
    then show ?thesis using v_len by simp
  qed
  let ?ooov\<alpha>' = "if k = 1 then
          if i \<ge> wm_\<beta> \<and> (v, i) \<in> ANTIJOIN proj {(v, i)} ooov\<beta>
          then insert (v, i) ooov\<alpha> else ooov\<alpha>
          else ANTIJOIN proj ooov\<alpha> {(v, i)}"
  let ?ooov\<beta>' = "if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>"
  from 2(3) 2(1)[OF step1(2) _ prod.collapse[symmetric]] obtain f'' bufs'' where steps:
    "valid_outputs (min wm_\<alpha> wm_\<beta>) (length (attrs 1)) (fst (steps (antijoin_op f proj bufs') is))"
    "snd (steps (antijoin_op f proj bufs') is) = antijoin_op f'' proj bufs''"
    "wf_antijoini
        (Max (insert wm_\<alpha> {i. input.Adv 1 i \<in> set is}))
        (Max (insert wm_\<beta> {i. input.Adv 2 i \<in> set is})) 
        (ANTIJOIN proj (?ooov\<alpha>' \<union> {(v, i). input.Val 1 i v \<in> set is \<and> i \<ge> (Max (insert wm_\<beta> {i. input.Adv 2 i \<in> set is}))}) (?ooov\<beta>' \<union> {(v', i). input.Val 2 i v' \<in> set is}))
        (?ooov\<beta>' \<union> {(v, i). input.Val 2 i v \<in> set is}) \<alpha> \<beta> f'' proj attrs bufs''"
    "{(v, i). output.Val i v \<in> set (fst (steps (antijoin_op f proj bufs') is))} = 
    (ANTIJOIN proj 
      {(v,i). (v,i) \<in> (?ooov\<alpha>' \<union> {(v, i). input.Val 1 i v \<in> set is}) \<and> i < (Max (insert wm_\<beta> {i. input.Adv 2 i \<in> set is}))}
      (?ooov\<beta>' \<union> {(v, i). input.Val 2 i v \<in> set is})) - 
    (ANTIJOIN proj {(v,i). (v,i) \<in>  ?ooov\<alpha>' - {(x,j). input.Val 1 j x \<in> set is} \<and> i < wm_\<beta>} ?ooov\<beta>')"
    "valid_Adv {i. output.Adv i \<in> set (fst (steps (antijoin_op f proj bufs') is))} (min wm_\<alpha> wm_\<beta>)
     (min (Max (insert wm_\<alpha> {i. input.Adv 1 i \<in> set is})) (Max (insert wm_\<beta> {i. input.Adv 2 i \<in> set is})))" by auto
  have out_val: "{(v',i'). input.Val k' i' v' \<in> set (input.Val k i v # is)} = 
    (if k = k' then insert (v, i) {a. input.Val k' (snd a) (fst a) \<in> set is} else {a. input.Val k' (snd a) (fst a) \<in> set is})" for k' :: 2
    by auto
  have *: "ooov \<union> {(v, i). input.Val k' i v \<in> set is} =
    ooov \<union> {a. input.Val k' (snd a) (fst a) \<in> set is}" for ooov :: "('a list \<times> nat) set" and k' by auto
  have len_cond_\<alpha>': "\<forall>(v,_) \<in> ?ooov\<alpha>'. length v = length (attrs 1)" using step1(2) unfolding wf_antijoini_def by blast
  have wf_antijoini_orig: "wf_antijoini wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj attrs bufs" using 2(2) by blast
  show ?case
  proof (intro conjI)
    have out_val'_set: "set out_val' \<subseteq> {output.Val i v}" using step1(3)
      by (simp add: ANTIJOIN_def image_subset_iff)
    have out_eq: "out = out_val' @ fst (steps (antijoin_op f proj bufs') is)"
      using 2(4) out'_M' step1(1) unfolding steps_Cons Let_def split_beta by auto
    have M_eq: "M = snd (steps (antijoin_op f proj bufs') is)"
      using 2(4) out'_M' step1(1) unfolding steps_Cons Let_def split_beta by auto
    have m_alt: "min wm_\<alpha> wm_\<beta> = min (f 1) (f 2)" using wm_alt by simp
    show "valid_outputs (min wm_\<alpha> wm_\<beta>) (length (attrs 1)) out"
    proof (cases "out_val' = []")
      case True then show ?thesis using out_eq steps(1) m_alt by simp
    next
      case False have "k = 1"
      proof (rule ccontr)
        assume "k \<noteq> 1"
        then have "k = (2 :: 2)" using not1_2_eq_2 by blast
        then have "out_val' = []" using out'_M' by auto
        with False show False by simp
      qed
      then have "out_val' = [output.Val i v]" using out'_M' False by (auto split: if_splits)
      then have "out = output.Val i v # fst (steps (antijoin_op f proj bufs') is)" using out_eq by simp
      moreover have "f 1 \<le> i" using v_ge \<open>k = 1\<close> by auto
      moreover have "length v = length (attrs 1)" using v_len 2(3) wm_alt 
        by (simp add: \<open>out_val' = [output.Val i v]\<close> len_out')
      ultimately show ?thesis using wm_alt steps(1) by force
    qed
    have ext_Adv_sets:
      "{i. input.Adv 1 i \<in> set (input.Val k i v # is)} = {i. input.Adv 1 i \<in> set is}"
      "{i. input.Adv 2 i \<in> set (input.Val k i v # is)} = {i. input.Adv 2 i \<in> set is}"by auto
    have ext_Val_sets:
      "{(a,b). input.Val 1 b a \<in> set (input.Val k i v # is)} = (if k = 1 then {(v,i)} else {}) \<union> {(a,b). input.Val 1 b a \<in> set is}"
      "{(a,b). input.Val 2 b a \<in> set (input.Val k i v # is)} = (if k = 2 then {(v,i)} else {}) \<union> {(a,b). input.Val 2 b a \<in> set is}"
      by (cases "k = 1") auto
    have out_val'_set_eq: "{(v,i). output.Val i v \<in> set out_val'} = (if k = 1 \<and> i < wm_\<beta> then ANTIJOIN proj {(v,i)} ooov\<beta> else {})"
      using step1(3) by auto
    have adv_out_set: "{i. output.Adv i \<in> set out} = {i. output.Adv i \<in> set (fst (steps (antijoin_op f proj bufs') is))}"
      using out_eq step1(3) by (auto simp: ANTIJOIN_def)
    have finMB: "wm_\<beta> \<le> Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set is})"
      by (rule Max_ge) (auto simp: finite_adv_pre)
    show "\<exists>f' bufs'. M = antijoin_op f' proj bufs' \<and>
      wf_antijoini
        (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Val k i v # is)}))
        (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Val k i v # is)}))
        (ANTIJOIN proj
          (ooov\<alpha> \<union> {a. case a of (va, ia) \<Rightarrow> input.Val 1 ia va \<in> set (input.Val k i v # is) \<and>
             Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Val k i v # is)}) \<le> ia})
          (ooov\<beta> \<union> {a. case a of (v', ia) \<Rightarrow> input.Val 2 ia v' \<in> set (input.Val k i v # is)}))
        (ooov\<beta> \<union> {a. case a of (va, ia) \<Rightarrow> input.Val 2 ia va \<in> set (input.Val k i v # is)})
        \<alpha> \<beta> f' proj attrs bufs'"
    proof (intro exI[of _ f''] exI[of _ bufs''] conjI)
      show "M = antijoin_op f'' proj bufs''" using M_eq steps(2) by simp
    next
      show "wf_antijoini
        (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Val k i v # is)}))
        (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Val k i v # is)}))
        (ANTIJOIN proj
          (ooov\<alpha> \<union> {a. case a of (va, ia) \<Rightarrow> input.Val 1 ia va \<in> set (input.Val k i v # is) \<and>
             Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Val k i v # is)}) \<le> ia})
          (ooov\<beta> \<union> {a. case a of (v', ia) \<Rightarrow> input.Val 2 ia v' \<in> set (input.Val k i v # is)}))
        (ooov\<beta> \<union> {a. case a of (va, ia) \<Rightarrow> input.Val 2 ia va \<in> set (input.Val k i v # is)})
        \<alpha> \<beta> f'' proj attrs bufs''"
      proof -
        have advset: "{ia. input.Adv 1 ia \<in> set (input.Val k i v # is)} = {ia. input.Adv 1 ia \<in> set is}"
                     "{ia. input.Adv 2 ia \<in> set (input.Val k i v # is)} = {ia. input.Adv 2 ia \<in> set is}" by auto
        have \<beta>eq: "ooov\<beta> \<union> {a. case a of (v', ia) \<Rightarrow> input.Val 2 ia v' \<in> set (input.Val k i v # is)}
                 = ?ooov\<beta>' \<union> {(v', ia). input.Val 2 ia v' \<in> set is}"
          by (auto simp: ext_Val_sets dest: not1_2_eq_2)
        show ?thesis unfolding advset \<beta>eq
        proof (rule wf_antijoini_cong_ooov\<alpha>[OF steps(3)[unfolded advset \<beta>eq]], goal_cases set_eq len)
          case set_eq then show ?case
            using finMB by (auto simp: ext_Val_sets ANTIJOIN_alt Let_def dest: valid_inputs_Val_above[OF 2(3)] not1_2_eq_2)
        next
          case len
          have l\<alpha>: "\<And>w tp. (w, tp) \<in> ooov\<alpha> \<Longrightarrow> length w = length (attrs 1)"
            using wf_antijoini_orig by (auto simp: wf_antijoini_def)
          have lV: "\<And>w tp. input.Val 1 tp w \<in> set is \<Longrightarrow> length w = length (attrs 1)"
            using valid_inputs_Val_length[OF 2(3)] by fastforce
          show ?case
            using v_len by (auto simp: ANTIJOIN_def ext_Val_sets dest: l\<alpha> lV)
        qed
      qed
    qed
    show "{a. case a of (v, i) \<Rightarrow> output.Val i v \<in> set out} =
       ANTIJOIN proj
        {a. case a of (va, ia) \<Rightarrow> (va, ia) \<in> (ooov\<alpha> \<union> {a. case a of (va, ia) \<Rightarrow> input.Val 1 ia va \<in> set (input.Val k i v # is)}) \<and> ia < Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Val k i v # is)})}
        (ooov\<beta> \<union> {a. case a of (va, ia) \<Rightarrow> input.Val 2 ia va \<in> set (input.Val k i v # is)}) -
       ANTIJOIN proj
        {a. case a of (va, ia) \<Rightarrow> (va, ia) \<in> ooov\<alpha> - {(x,j). input.Val 1 j x \<in> set (input.Val k i v # is)} \<and> ia < wm_\<beta>}
        ooov\<beta>"    
    proof (cases "k = 1")
      case True
      then have k1: "k = 1" by simp
      have \<beta>'_k1: "?ooov\<beta>' = ooov\<beta>" using k1 by simp
      have out_val'_mem: "output.Val j x \<in> set out_val' \<longleftrightarrow> k = 1 \<and> i < wm_\<beta> \<and> x = v \<and> j = i \<and> (proj v, i) \<notin> ooov\<beta>"
        for j x using step1(3) by (auto simp: ANTIJOIN_def image_iff split: if_splits)
      show ?thesis
      proof (cases "i < wm_\<beta>")
        case i_lt: True
        have \<alpha>'_k1: "?ooov\<alpha>' = ooov\<alpha>" using k1 i_lt by (auto simp: Let_def)
        have cont: "{(v,i). output.Val i v \<in> set (fst (steps (antijoin_op f proj bufs') is))} =
          ANTIJOIN proj {(x,j). (x,j) \<in> (ooov\<alpha> \<union> {(x,j). input.Val 1 j x \<in> set is}) \<and> j < Max (insert wm_\<beta> {i. input.Adv 2 i \<in> set is})} (ooov\<beta> \<union> {(x,j). input.Val 2 j x \<in> set is}) -
          ANTIJOIN proj {(x,j). (x,j) \<in> ooov\<alpha> - {(v,i). input.Val 1 i v \<in> set is} \<and> j < wm_\<beta>} ooov\<beta>"
          using steps(4) \<alpha>'_k1 \<beta>'_k1 by simp
        have finB: "finite {ia. input.Adv 2 ia \<in> set is}" by (rule finite_adv_pre)
        have i_lt_Max: "i < Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set is})"
        proof -
          have "wm_\<beta> \<le> Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set is})" by (rule Max_ge) (auto simp: finB)
          then show ?thesis using i_lt by simp
        qed
        have S2v: "\<And>x j. input.Val 2 j x \<in> set is \<Longrightarrow> f 2 \<le> j"
          using 2(3) valid_inputs_Val_above by fastforce
        show ?thesis using out_eq cont out_val'_set_eq k1 i_lt i_lt_Max
          by (auto simp: ext_Val_sets ext_Adv_sets Un_assoc set_eq_iff ANTIJOIN_def wm_alt split: if_splits prod.splits dest: S2v)
      next
        case i_ge: False
        have \<alpha>'_k1: "?ooov\<alpha>' = (if (v,i) \<in> ANTIJOIN proj {(v,i)} ooov\<beta> then insert (v,i) ooov\<alpha> else ooov\<alpha>)" using k1 i_ge by (auto simp: Let_def)
        have split_set: "{(a,b). output.Val b a \<in> set (xs @ ys)} = {(a,b). output.Val b a \<in> set xs} \<union> {(a,b). output.Val b a \<in> set ys}" for xs ys :: "'a output list" by auto
        have LHS: "{a. case a of (v,i) \<Rightarrow> output.Val i v \<in> set out} =
          ANTIJOIN proj
            {(x,j). (x,j) \<in> (ooov\<alpha> \<union> {(v,i)} \<union> {(x,j). input.Val 1 j x \<in> set is}) \<and> j < Max (insert wm_\<beta> {i. input.Adv 2 i \<in> set is})}
            (ooov\<beta> \<union> {(x,j). input.Val 2 j x \<in> set is}) -
          ANTIJOIN proj {(x,j). (x,j) \<in> (if (v,i) \<in> ANTIJOIN proj {(v,i)} ooov\<beta> then insert (v,i) ooov\<alpha> else ooov\<alpha>) - {(y,z). input.Val 1 z y \<in> set is} \<and> j < wm_\<beta>} ooov\<beta>"
          using out_eq out_val'_set_eq steps(4) \<alpha>'_k1 \<beta>'_k1 ext_Adv_sets i_ge k1
          by (auto simp: ext_Val_sets split_set ANTIJOIN_def set_eq_iff wm_alt split: if_splits prod.splits)
        show ?thesis using LHS ext_Val_sets ext_Adv_sets k1 i_ge
          by (simp add: ext_Val_sets ext_Adv_sets) (simp add: set_eq_iff ANTIJOIN_def split: prod.splits)
      qed
        next
      case False
      then have k2: "k = 2" using not1_2_eq_2 by blast
      have \<alpha>'_k2: "?ooov\<alpha>' = ANTIJOIN proj ooov\<alpha> {(v,i)}" using False by simp
      have \<beta>'_k2: "?ooov\<beta>' = insert (v,i) ooov\<beta>" using False by simp
      have i_ge_wm\<beta>: "i \<ge> wm_\<beta>" using v_ge wm_alt k2 by simp
      have split_set: "{(a,b). output.Val b a \<in> set (xs @ ys)} = {(a,b). output.Val b a \<in> set xs} \<union> {(a,b). output.Val b a \<in> set ys}" for xs ys :: "'a output list" by auto
      have novals: "{(va,ia). output.Val ia va \<in> set out_val'} = {}" using out_val'_set_eq False by simp
      have out_set: "{(va,ia). output.Val ia va \<in> set out} = {(va,ia). output.Val ia va \<in> set (fst (steps (antijoin_op f proj bufs') is))}"
        using out_eq novals by (simp add: split_set)
      have cont: "{(va,ia). output.Val ia va \<in> set (fst (steps (antijoin_op f proj bufs') is))} =
          ANTIJOIN proj {(va,ia). (va,ia) \<in> (ANTIJOIN proj ooov\<alpha> {(v,i)} \<union> {(va,ia). input.Val 1 ia va \<in> set is}) \<and> ia < Max (insert wm_\<beta> {i. input.Adv 2 i \<in> set is})}
                        (insert (v,i) ooov\<beta> \<union> {(va,ia). input.Val 2 ia va \<in> set is}) -
          ANTIJOIN proj {(va,ia). (va,ia) \<in> ANTIJOIN proj ooov\<alpha> {(v,i)} - {(x,j). input.Val 1 j x \<in> set is} \<and> ia < wm_\<beta>} (insert (v,i) ooov\<beta>)"
        using steps(4) \<alpha>'_k2 \<beta>'_k2 by simp
      show ?thesis unfolding out_set cont using i_ge_wm\<beta> False k2 by (auto simp: ext_Val_sets ext_Adv_sets ANTIJOIN_def)
    qed
   show "valid_Adv {i. output.Adv i \<in> set out} (min wm_\<alpha> wm_\<beta>)
      (min (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Val k i v # is)})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Val k i v # is)})))"
      using steps(5) adv_out_set ext_Adv_sets by auto
  qed
next
  case (3 f attrs k i "is")
  then have wm_alt: "wm_\<alpha> = f 1" "wm_\<beta> = f 2" by (simp_all add: wf_antijoini_def)
  have wf_orig: "wf_antijoini wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj attrs bufs" using 3 by blast
  have valid_tail: "valid_inputs (f(k := i)) attrs is" and wm_gt0: "f k < i" using 3 by auto
  have wm_gt: "if k = 1 then wm_\<alpha> < i else wm_\<beta> < i"
    using wm_gt0 wm_alt by (cases "k = 1") (auto dest: not1_2_eq_2)
  have f'1: "(f(k:=i)) 1 = (if k = 1 then i else wm_\<alpha>)" using wm_alt by auto
  have f'2: "(f(k:=i)) 2 = (if k = 2 then i else wm_\<beta>)" using wm_alt by (auto dest: not1_2_eq_2)
  have finA: "finite {ia. input.Adv 1 ia \<in> set is}" "finite {ia. input.Adv 2 ia \<in> set is}"
    by (rule finite_adv_pre)+
  have ext_Adv: "{ia. input.Adv 1 ia \<in> set (input.Adv k i # is)} = (if k=1 then insert i else id) {ia. input.Adv 1 ia \<in> set is}"
                "{ia. input.Adv 2 ia \<in> set (input.Adv k i # is)} = (if k=2 then insert i else id) {ia. input.Adv 2 ia \<in> set is}"
    by (cases "k=1"; cases "k=2"; auto)+
  have maxA1: "Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)})
             = Max (insert ((f(k:=i)) 1) {ia. input.Adv 1 ia \<in> set is})"
  proof (cases "k = 1")
    case True
    hence sr: "{ia. input.Adv 1 ia \<in> set (input.Adv k i # is)} = insert i {ia. input.Adv 1 ia \<in> set is}" by auto
    have f1: "(f(k:=i)) 1 = i" using True by simp
    show ?thesis unfolding sr f1 by (rule Max_insert_low[OF finA(1)]) (use wm_gt0 wm_alt True in simp)
  next
    case False
    hence ne: "(1::2) \<noteq> k" by auto
    have "{ia. input.Adv 1 ia \<in> set (input.Adv k i # is)} = {ia. input.Adv 1 ia \<in> set is}" using ne by auto
    moreover have "(f(k:=i)) 1 = wm_\<alpha>" using ne wm_alt by (simp add: fun_upd_other)
    ultimately show ?thesis by simp
  qed
  have maxA2: "Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Adv k i # is)})
             = Max (insert ((f(k:=i)) 2) {ia. input.Adv 2 ia \<in> set is})"
  proof (cases "k = 2")
    case True
    hence sr: "{ia. input.Adv 2 ia \<in> set (input.Adv k i # is)} = insert i {ia. input.Adv 2 ia \<in> set is}" by auto
    have f2: "(f(k:=i)) 2 = i" using True by simp
    show ?thesis unfolding sr f2 by (rule Max_insert_low[OF finA(2)]) (use wm_gt0 wm_alt True in simp)
  next
    case False
    hence ne: "(2::2) \<noteq> k" by auto
    have "{ia. input.Adv 2 ia \<in> set (input.Adv k i # is)} = {ia. input.Adv 2 ia \<in> set is}" using ne by auto
    moreover have "(f(k:=i)) 2 = wm_\<beta>" using ne wm_alt by (simp add: fun_upd_other)
    ultimately show ?thesis by simp
  qed
  have minmono: "min wm_\<alpha> wm_\<beta> \<le> min ((f(k:=i)) 1) ((f(k:=i)) 2)"
    using wm_gt0 wm_alt by (cases "k=1") (auto simp: f'1 f'2 dest: not1_2_eq_2)
  obtain out_adv M_adv where out'_M': "step (antijoin_op f proj bufs) (input.Adv k i) = (out_adv, M_adv)" by fastforce
  from antijoin_op_step_Adv[OF wf_orig wm_gt out'_M'] obtain bufs' where step1:
    "M_adv = antijoin_op (f(k := i)) proj bufs'"
    "wf_antijoini ((f(k:=i)) 1) ((f(k:=i)) 2)
        {(v,j) \<in> ooov\<alpha>. j \<ge> (f(k:=i)) 2 \<and> (proj v,j) \<notin> ooov\<beta>} {(v,j) \<in> ooov\<beta>. j \<ge> min ((f(k:=i)) 1) ((f(k:=i)) 2)}
        \<alpha> \<beta> (f(k:=i)) proj attrs bufs'"
    "out_adv = (if f 2 < (f(k:=i)) 2 then concat (map (\<lambda>j. map (output.Val j) (get_buf_epoch 1 j bufs)) [f 2..<(f(k:=i)) 2]) else [])
              @ (if min (f 1) (f 2) < min ((f(k:=i)) 1) ((f(k:=i)) 2) then [output.Adv (min ((f(k:=i)) 1) ((f(k:=i)) 2))] else [])"
    by (auto simp: Let_def)
  let ?oa = "{(v,j). (v,j) \<in> ooov\<alpha> \<and> j \<ge> (f(k:=i)) 2 \<and> (proj v,j) \<notin> ooov\<beta>}"
  let ?ob = "{(v,j). (v,j) \<in> ooov\<beta> \<and> j \<ge> min ((f(k:=i)) 1) ((f(k:=i)) 2)}"
    from valid_tail 3(1)[OF step1(2) _ prod.collapse[symmetric]] obtain f'' bufs'' where steps:
    "valid_outputs (min ((f(k:=i)) 1) ((f(k:=i)) 2)) (length (attrs 1)) (fst (steps (antijoin_op (f(k:=i)) proj bufs') is))"
    "snd (steps (antijoin_op (f(k:=i)) proj bufs') is) = antijoin_op f'' proj bufs''"
    "wf_antijoini (Max (insert ((f(k:=i)) 1) {i. input.Adv 1 i \<in> set is})) (Max (insert ((f(k:=i)) 2) {i. input.Adv 2 i \<in> set is}))
        (ANTIJOIN proj (?oa \<union> {(v,ia). input.Val 1 ia v \<in> set is \<and> ia \<ge> Max (insert ((f(k:=i)) 2) {i. input.Adv 2 i \<in> set is})})
                       (?ob \<union> {(v,ia). input.Val 2 ia v \<in> set is}))
        (?ob \<union> {(v,ia). input.Val 2 ia v \<in> set is}) \<alpha> \<beta> f'' proj attrs bufs''"
    "{(v,ia). output.Val ia v \<in> set (fst (steps (antijoin_op (f(k:=i)) proj bufs') is))} =
        ANTIJOIN proj {(v,ia). (v,ia) \<in> (?oa \<union> {(v,ia). input.Val 1 ia v \<in> set is}) \<and> ia < Max (insert ((f(k:=i)) 2) {i. input.Adv 2 i \<in> set is})}
                      (?ob \<union> {(v,ia). input.Val 2 ia v \<in> set is})
      - ANTIJOIN proj {(v,ia). (v,ia) \<in> ?oa - {(x,j). input.Val 1 j x \<in> set is} \<and> ia < (f(k:=i)) 2} ?ob"
    "valid_Adv {ia. output.Adv ia \<in> set (fst (steps (antijoin_op (f(k:=i)) proj bufs') is))}
        (min ((f(k:=i)) 1) ((f(k:=i)) 2))
        (min (Max (insert ((f(k:=i)) 1) {i. input.Adv 1 i \<in> set is}))
             (Max (insert ((f(k:=i)) 2) {i. input.Adv 2 i \<in> set is})))"
    by (auto simp: fun_upd_def)
  have out_eq: "out = out_adv @ fst (steps (antijoin_op (f(k:=i)) proj bufs') is)"
    and M_eq:  "M = snd (steps (antijoin_op (f(k:=i)) proj bufs') is)"
    using 3(4) out'_M' step1(1) unfolding steps_Cons Let_def split_beta by auto
  have bufeq: "{(v, tp). v \<in> case_option {} set (bufs (1::2) tp)} = {(v, tp) \<in> ooov\<alpha>. wm_\<beta> \<le> tp \<and> (proj v, tp) \<notin> ooov\<beta>}"
    using wf_orig unfolding wf_antijoini_def by blast
  have buf1: "w \<in> set (get_buf_epoch 1 j bufs) \<longleftrightarrow> (w,j) \<in> ooov\<alpha> \<and> wm_\<beta> \<le> j \<and> (proj w,j) \<notin> ooov\<beta>" for w j
    using bufeq[unfolded set_eq_iff, rule_format, of "(w,j)"]
    by (simp add: get_buf_epoch_def split: option.splits)
  have buf1_len: "\<And>w j. w \<in> set (get_buf_epoch 1 j bufs) \<Longrightarrow> length w = length (attrs 1)"
    using wf_orig unfolding wf_antijoini_def by (force simp: buf1)
  show ?case
  proof (intro conjI)
    show "valid_outputs (min wm_\<alpha> wm_\<beta>) (length (attrs 1)) out"
    proof -
      have rest: "valid_outputs (min wm_\<alpha> wm_\<beta>) (length (attrs 1)) (fst (steps (antijoin_op (f(k:=i)) proj bufs') is))"
        using valid_outputs_antimono[OF steps(1) minmono] .
      have mn_eq: "min wm_\<alpha> wm_\<beta> = min (f 1) (f 2)" by (simp add: wm_alt)
      have adv_tail: "valid_outputs (min wm_\<alpha> wm_\<beta>) (length (attrs 1))
          ((if min (f 1) (f 2) < min ((f(k:=i)) 1) ((f(k:=i)) 2)
              then [output.Adv (min ((f(k:=i)) 1) ((f(k:=i)) 2))] else [])
           @ fst (steps (antijoin_op (f(k:=i)) proj bufs') is))"
      proof (cases "min (f 1) (f 2) < min ((f(k:=i)) 1) ((f(k:=i)) 2)")
        case True then have "min wm_\<alpha> wm_\<beta> < min ((f(k:=i)) 1) ((f(k:=i)) 2)" using mn_eq by simp
        with steps(1) True show ?thesis by simp
      next
        case False
        show ?thesis unfolding if_not_P[OF False] using rest by simp
      qed
      show ?thesis
      proof (cases "f 2 < (f(k:=i)) 2")
        case True
        have fl: "valid_outputs (min wm_\<alpha> wm_\<beta>) (length (attrs 1)) (concat (map (\<lambda>j. map (output.Val j) (get_buf_epoch 1 j bufs)) [f 2..<(f(k:=i)) 2]))"
          by (rule valid_outputs_flush) (use buf1_len wm_alt in auto)
        have flush_Vals: "\<forall>x \<in> set (concat (map (\<lambda>j. map (output.Val j) (get_buf_epoch 1 j bufs)) [f 2..<(f(k:=i)) 2])). \<exists>va e. x = output.Val e va" by auto
        show ?thesis using out_eq step1(3) True valid_outputs_append[OF fl adv_tail flush_Vals]
          by (simp del: fun_upd_apply)
      next
        case False
        show ?thesis using out_eq step1(3) False adv_tail by (simp del: fun_upd_apply)
      qed
    qed
   show "\<exists>f' bufs'. M = antijoin_op f' proj bufs' \<and>
            wf_antijoini (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)}))
                         (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Adv k i # is)}))
              (ANTIJOIN proj (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.Adv k i # is) \<and> Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Adv k i # is)}) \<le> ia})
                             (ooov\<beta> \<union> {(v', ia). input.Val 2 ia v' \<in> set (input.Adv k i # is)}))
              (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set (input.Adv k i # is)}) \<alpha> \<beta> f' proj attrs bufs'"
      proof (intro exI[of _ f''] exI[of _ bufs''] conjI)
      show "M = antijoin_op f'' proj bufs''" using M_eq steps(2) by simp
    next
      show "wf_antijoini (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)}))
                         (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Adv k i # is)}))
              (ANTIJOIN proj (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.Adv k i # is) \<and> Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Adv k i # is)}) \<le> ia})
                             (ooov\<beta> \<union> {(v', ia). input.Val 2 ia v' \<in> set (input.Adv k i # is)}))
              (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set (input.Adv k i # is)}) \<alpha> \<beta> f'' proj attrs bufs''"
      proof -
        have wmA_ge: "(f(k:=i)) 1 \<le> Max (insert ((f(k:=i)) 1) {ia. input.Adv 1 ia \<in> set is})" using finA(1) by simp
        have wmB_ge: "(f(k:=i)) 2 \<le> Max (insert ((f(k:=i)) 2) {ia. input.Adv 2 ia \<in> set is})" using finA(2) by simp
        have baseM_le: "min ((f(k:=i)) 1) ((f(k:=i)) 2) \<le> min (Max (insert ((f(k:=i)) 1) {ia. input.Adv 1 ia \<in> set is}))
                             (Max (insert ((f(k:=i)) 2) {ia. input.Adv 2 ia \<in> set is}))"
          using wmA_ge wmB_ge by (rule min.mono)
        show ?thesis
          unfolding maxA1 maxA2
          by (rule wf_antijoini_cong_ooov\<alpha>[OF wf_antijoini_cong_ooov\<beta>[OF steps(3)]];
              (use baseM_le wmB_ge wf_orig[unfolded wf_antijoini_def]
                   valid_inputs_Val_length[OF valid_tail] in \<open>auto simp: ANTIJOIN_alt ANTIJOIN_def\<close>))
      qed  
    qed
    show "{a. case a of (v, i) \<Rightarrow> output.Val i v \<in> set out} =
       ANTIJOIN proj {a. case a of (va, ia) \<Rightarrow> (va, ia) \<in> (ooov\<alpha> \<union> {a. case a of (va, ia) \<Rightarrow> input.Val 1 ia va \<in> set (input.Adv k i # is)}) \<and> ia < Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Adv k i # is)})}
                     (ooov\<beta> \<union> {a. case a of (va, ia) \<Rightarrow> input.Val 2 ia va \<in> set (input.Adv k i # is)})
     - ANTIJOIN proj {a. case a of (va, ia) \<Rightarrow> (va, ia) \<in> ooov\<alpha> - {(x,j). input.Val 1 j x \<in> set (input.Adv k i # is)} \<and> ia < wm_\<beta>} ooov\<beta>"
    proof -
      have eqV: "\<And>P. {a. case a of (va,ia) \<Rightarrow> input.Val (P::2) ia va \<in> set (input.Adv k i # is)} = {a. case a of (va,ia) \<Rightarrow> input.Val P ia va \<in> set is}" by auto
      have advVals: "{(v,j). output.Val j v \<in> set out_adv}
           = (if f 2 < (f(k:=i)) 2 then ANTIJOIN proj {(v,j). (v,j) \<in> ooov\<alpha> \<and> wm_\<beta> \<le> j \<and> j < (f(k:=i)) 2} ooov\<beta> else {})"
      proof (cases "f 2 < (f(k:=i)) 2")
        case True
        have "{(v,j). output.Val j v \<in> set out_adv} = {(v,j). output.Val j v \<in> set (concat (map (\<lambda>j. map (output.Val j) (get_buf_epoch 1 j bufs)) [f 2..<(f(k:=i)) 2]))}"
          using step1(3) True by auto
        also have "\<dots> = {(v,j). (v,j) \<in> ooov\<alpha> \<and> wm_\<beta> \<le> j \<and> j < (f(k:=i)) 2 \<and> (proj v,j) \<notin> ooov\<beta>}"
          by (simp only: flush_Val_set buf1 wm_alt) auto
        also have "\<dots> = ANTIJOIN proj {(v,j). (v,j) \<in> ooov\<alpha> \<and> wm_\<beta> \<le> j \<and> j < (f(k:=i)) 2} ooov\<beta>"
          by (auto simp: ANTIJOIN_alt)
        finally show ?thesis using True by simp
      next
        case False
        then show ?thesis using step1(3) by auto
      qed
      have split: "{(v,j). output.Val j v \<in> set out} = {(v,j). output.Val j v \<in> set out_adv} \<union> {(v,j). output.Val j v \<in> set (fst (steps (antijoin_op (f(k:=i)) proj bufs') is))}"
        using out_eq by auto
      show ?thesis
      proof (cases "k = 1")
        case True   \<comment> \<open>no flush; the output-Val set equals the tail's, closed by adv_k1\<close>
        then have no_flush: "\<not> f 2 < (f(k:=i)) 2" by (simp add: f'2)
        have novals: "{(v,j). output.Val j v \<in> set out_adv} = {}"
          using advVals no_flush by simp
        have LHS: "{(v,j). output.Val j v \<in> set out}
                 = {(v,j). output.Val j v \<in> set (fst (steps (antijoin_op (f(k:=i)) proj bufs') is))}"
          using split novals by simp
        have wmA_lt_i: "wm_\<alpha> < i" using wm_gt0 wm_alt True by simp
        have wmB_le_Mb: "wm_\<beta> \<le> Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set is})"
          using finA(2) by simp
        have S1v: "\<And>x j. (x,j) \<in> {(x,j). input.Val 1 j x \<in> set is} \<Longrightarrow> i \<le> j"
          using valid_inputs_Val_above[OF valid_tail] True f'1 by fastforce
        have S2v: "\<And>x j. (x,j) \<in> {(x,j). input.Val 2 j x \<in> set is} \<Longrightarrow> wm_\<beta> \<le> j"
          using valid_inputs_Val_above[OF valid_tail] True f'2 by fastforce
        show ?thesis
          unfolding LHS steps(4)
          using S1v S2v valid_inputs_Val_above[OF valid_tail]
          by (auto simp: adv_k1[OF wmA_lt_i wmB_le_Mb S1v S2v]
                   eqV f'1 f'2 maxA2 True wm_alt set_eq_iff ANTIJOIN_def min_le_iff_disj not_le)
      next
        case False
        then have k2: "k = 2" by (simp add: not1_2_eq_2)
        have wmb_lt_i: "wm_\<beta> < i" using wm_gt0 wm_alt k2 by simp
        have flush_active: "f 2 < (f(k:=i)) 2" using wm_gt0 k2 by (simp add: f'2)
        have i_le_Madv: "i \<le> Max (insert i {ia. input.Adv 2 ia \<in> set is})"
          using finA(2) by simp
        have S1v: "\<And>x j. (x,j) \<in> {(x,j). input.Val 1 j x \<in> set is} \<Longrightarrow> wm_\<alpha> \<le> j"
          using valid_inputs_Val_above[OF valid_tail] False f'1 by fastforce
        have S2v: "\<And>x j. (x,j) \<in> {(x,j). input.Val 2 j x \<in> set is} \<Longrightarrow> i \<le> j"
          using valid_inputs_Val_above[OF valid_tail] k2 by fastforce
        have "{(v,ia). output.Val ia v \<in> set out}
            = {(v,ia). output.Val ia v \<in> set out_adv}
            \<union> {(v,ia). output.Val ia v \<in> set (fst (steps (antijoin_op (f(k:=i)) proj bufs') is))}"
          using out_eq by auto
                also have "\<dots> =
            ANTIJOIN proj {(va,ia). (va,ia) \<in> (ooov\<alpha> \<union> {(va,ia). input.Val 1 ia va \<in> set (input.Adv k i # is)}) \<and> ia < Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Adv k i # is)})}
                          (ooov\<beta> \<union> {(va,ia). input.Val 2 ia va \<in> set (input.Adv k i # is)})
          - ANTIJOIN proj {(va,ia). (va,ia) \<in> ooov\<alpha> - {(x,j). input.Val 1 j x \<in> set (input.Adv k i # is)} \<and> ia < wm_\<beta>} ooov\<beta>"
        proof -
          have maxeq: "Max (insert wm_\<beta> {ia. ia = i \<or> input.Adv 2 ia \<in> set is}) = Max (insert i {ia. input.Adv 2 ia \<in> set is})"
          proof -
            have "insert wm_\<beta> {ia. ia = i \<or> input.Adv 2 ia \<in> set is}
                = insert wm_\<beta> (insert i {ia. input.Adv 2 ia \<in> set is})" by auto
            thus ?thesis using Max_insert_low[OF finA(2) wmb_lt_i] by simp
          qed
          show ?thesis
          proof -
            have F: "{(v,ia). output.Val ia v \<in> set out_adv} = ANTIJOIN proj {(v,j). (v,j) \<in> ooov\<alpha> \<and> wm_\<beta> \<le> j \<and> j < i} ooov\<beta>"
              by (simp add: advVals flush_active k2 f'2 ANTIJOIN_def) (metis wm_alt(2) wmb_lt_i)
            have tgt: "ANTIJOIN proj {(va,ia). (va,ia) \<in> (ooov\<alpha> \<union> {(va,ia). input.Val 1 ia va \<in> set (input.Adv k i # is)}) \<and> ia < Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Adv k i # is)})}
                                  (ooov\<beta> \<union> {(va,ia). input.Val 2 ia va \<in> set (input.Adv k i # is)})
                     - ANTIJOIN proj {(va,ia). (va,ia) \<in> ooov\<alpha> - {(x,j). input.Val 1 j x \<in> set (input.Adv k i # is)} \<and> ia < wm_\<beta>} ooov\<beta>
                   = ANTIJOIN proj {(v,j). (v,j) \<in> (ooov\<alpha> \<union> {(x,j). input.Val 1 j x \<in> set is}) \<and> j < Max (insert i {ia. input.Adv 2 ia \<in> set is})}
                                   (ooov\<beta> \<union> {(x,j). input.Val 2 j x \<in> set is})
                     - ANTIJOIN proj {(v,j). (v,j) \<in> ooov\<alpha> - {(x,j). input.Val 1 j x \<in> set is} \<and> j < wm_\<beta>} ooov\<beta>"
              by (simp add: eqV k2 maxeq)
            show ?thesis unfolding tgt F steps(4)
              by (subst adv_k2[OF wmb_lt_i i_le_Madv S1v S2v]) (auto simp: f'1 f'2 k2 wm_alt dest!: not1_2_eq_2)
          qed
        qed
        finally show ?thesis .
      qed
    qed
    show "valid_Adv {ia. output.Adv ia \<in> set out} (min wm_\<alpha> wm_\<beta>)
            (min (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)}))
                 (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Adv k i # is)})))"
        proof -
      have advAdv: "{ia. output.Adv ia \<in> set out}
          = (if min (f 1) (f 2) < min ((f(k:=i)) 1) ((f(k:=i)) 2)
             then insert (min ((f(k:=i)) 1) ((f(k:=i)) 2)) else id)
              {ia. output.Adv ia \<in> set (fst (steps (antijoin_op (f(k:=i)) proj bufs') is))}"
        using out_eq step1(3) by (auto split: if_splits)
      have finO: "finite {ia. output.Adv ia \<in> set (fst (steps (antijoin_op (f(k:=i)) proj bufs') is))}"
      proof -
        have "output.Adv ` {ia. output.Adv ia \<in> set (fst (steps (antijoin_op (f(k:=i)) proj bufs') is))}
              \<subseteq> set (fst (steps (antijoin_op (f(k:=i)) proj bufs') is))" by blast
        from rev_finite_subset[OF finite_set this] show ?thesis by (rule finite_imageD) (auto simp: inj_on_def)
      qed
      show ?thesis
      proof (cases "min (f 1) (f 2) < min ((f(k:=i)) 1) ((f(k:=i)) 2)")
        case False
        have wm_eq: "min wm_\<alpha> wm_\<beta> = min ((f(k:=i)) 1) ((f(k:=i)) 2)" using False minmono wm_alt by linarith
        have set_eq: "{ia. output.Adv ia \<in> set out} = {ia. output.Adv ia \<in> set (fst (steps (antijoin_op (f(k:=i)) proj bufs') is))}"
          by (simp only: advAdv if_not_P[OF False] id_apply)
        show ?thesis
          unfolding set_eq wm_eq maxA1 maxA2 by (rule steps(5))
      next
        case True
        have advout: "{ia. output.Adv ia \<in> set out} = insert (min ((f(k:=i)) 1) ((f(k:=i)) 2)) {ia. output.Adv ia \<in> set (fst (steps (antijoin_op (f(k:=i)) proj bufs') is))}"
                  using advAdv True by simp
        have n'eq: "min (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)}))
                (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Adv k i # is)}))
         = min (Max (insert wm_\<alpha> (insert ((f(k:=i)) 1) {ia. input.Adv 1 ia \<in> set is})))
               (Max (insert wm_\<beta> (insert ((f(k:=i)) 2) {ia. input.Adv 2 ia \<in> set is})))"
          using wm_gt wm_alt ext_Adv(1,2) by fastforce
        show ?thesis unfolding advout n'eq
          by (rule valid_Adv_mono[OF steps(5) refl refl finO finA(1) finA(2)]) (use True wm_gt wm_alt minmono in \<open>auto simp: f'1 f'2 dest: not1_2_eq_2\<close>)
      qed
    qed
  qed
next
  case (4 f attrs tp ts "is")
  obtain o1 M1 where s1: "step (antijoin_op f proj bufs) (input.TS tp ts) = (o1, M1)" by fastforce
  from antijoin_op_step_TS[OF "4.prems"(1) s1] have e: "M1 = antijoin_op f proj bufs" "o1 = []" by auto
  from e s1 "4.prems"(3) have sis: "steps (antijoin_op f proj bufs) is = (out, M)" by (auto simp: steps_Cons)
  have vis: "valid_inputs f attrs is" using "4.prems"(2) by simp
  from 4(1)[OF "4.prems"(1) vis sis] show ?case by simp
qed

end