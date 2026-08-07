theory AntiJoinRefined
  imports BaseRefined
begin

section \<open>The antijoin operator on per-valuation progress\<close>

text \<open>The first rebuilt operator, at the granularity of the semantics: settledness is carried
  per (tuple, time-point) pair.  An \<open>\<alpha>\<close>-tuple is decided the moment ITS projection is settled
  on the \<open>\<beta>\<close>-side, whether or not any other tuple at the same time-point is; the per-time-point
  behaviour of the tool is the instance where claims happen to be whole-time-point sets.  Every
  frontier comparison of the original becomes a pair-membership test, a claim carries the set
  of newly settled pairs, and the flush of an incoming claim filters the candidate buffers by
  that set.  Executability is no constraint here: this layer is the correctness blueprint, and
  the Rust tool implements its per-time-point instance.\<close>

definition "ANTIJOIN proj A B = {(v, i). (v, i) \<in> A \<and> (\<forall>w. (w, i) \<in> B \<longrightarrow> w \<noteq> proj v)}"

lemma ANTIJOIN_alt: "ANTIJOIN proj A B = {(v, i). (v, i) \<in> A \<and> (proj v, i) \<notin> B}"
  unfolding ANTIJOIN_def by auto

lemma ANTIJOIN_singleton: "ANTIJOIN proj {(v, i)} B = (if (proj v, i) \<in> B then {} else {(v, i)})"
  unfolding ANTIJOIN_alt by auto

primcorec antijoin_op_r ::
  "(2 \<Rightarrow> ('a list \<times> nat) set) \<Rightarrow> ('a list \<Rightarrow> 'a list) \<Rightarrow> (2 \<Rightarrow> (tp \<rightharpoonup> 'a list list)) \<Rightarrow> 'a rbinary_operator" where
  "antijoin_op_r dn proj bufs = Op (\<lambda>x. case x of
    rinput.Val k i v \<Rightarrow> (if k = 1 \<and> (proj v, i) \<in> dn 2
      then if proj v \<in> set (get_buf_epoch 2 i bufs)
        then ([], antijoin_op_r dn proj bufs)
        else ([routput.Val i v], antijoin_op_r dn proj bufs)
      else ([], antijoin_op_r dn proj
        (if k = 1 then if proj v \<in> set (get_buf_epoch 2 i bufs) then bufs else add_to_buf k i v bufs
         else (if (\<forall>w. (w, i) \<in> dn 1) then bufs else add_to_buf k i v bufs)
                (1 := (bufs 1)(i \<mapsto> [v' \<leftarrow> get_buf_epoch 1 i bufs. proj v' \<noteq> v])))))
   | rinput.Adv k A \<Rightarrow> (if k = 2
       then (concat (map (\<lambda>tp. map (routput.Val tp) [v' \<leftarrow> get_buf_epoch 1 tp bufs. (proj v', tp) \<in> A])
                         (sorted_list_of_set (dom (bufs 1))))
             @ [routput.Adv {(v, tp). (v, tp) \<in> dn 1 \<and> (proj v, tp) \<in> A}],
             antijoin_op_r (dn(k := dn k \<union> A)) proj
               (bufs(1 := (\<lambda>tp. map_option (filter (\<lambda>v'. (proj v', tp) \<notin> A)) (bufs 1 tp)))))
       else ([routput.Adv {(v, tp). (v, tp) \<in> A \<and> (proj v, tp) \<in> dn 2}],
             antijoin_op_r (dn(k := dn k \<union> A)) proj
               (bufs(2 := (\<lambda>tp. if \<forall>w. (w, tp) \<in> dn 1 \<union> A then None else bufs 2 tp)))))
   | rinput.TS i t \<Rightarrow> ([], antijoin_op_r dn proj bufs))"

section \<open>The invariant\<close>

text \<open>Buffer 1 holds exactly the \<open>\<alpha>\<close>-verdicts whose projection is not yet \<open>\<beta>\<close>-settled and not
  yet refuted; buffer 2 holds exactly the \<open>\<beta>\<close>-verdicts at time-points where some \<open>\<alpha>\<close>-pair is
  still open.  The candidate buffer must have finitely many occupied cells for the flush of a
  claim to be a list; that is the only finiteness the blueprint needs.\<close>

definition "wf_antijoini_r dn\<alpha> dn\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> dn proj attrs bufs \<longleftrightarrow>
  dn (1 :: 2) = dn\<alpha> \<and>
  dn (2 :: 2) = dn\<beta> \<and>
  proj = perm_tuple (fv_tra \<alpha>) (fv_tra \<beta>) \<and>
  attrs (1 :: 2) = fv_tra \<alpha> \<and>
  attrs (2 :: 2) = fv_tra \<beta> \<and>
  FV_tra \<beta> \<subseteq> FV_tra \<alpha> \<and>
  (\<forall>(v,_) \<in> ooov\<alpha>. length v = length (attrs 1)) \<and>
  (\<forall>(v,_) \<in> ooov\<beta>. length v = length (attrs 2)) \<and>
  finite (dom (bufs (1 :: 2))) \<and>
  {(v, tp). v \<in> case_option {} set (bufs (1 :: 2) tp)} =
    {(v, tp) \<in> ooov\<alpha>. (proj v, tp) \<notin> dn\<beta> \<and> (proj v, tp) \<notin> ooov\<beta>} \<and>
  {(v, tp). v \<in> case_option {} set (bufs (2 :: 2) tp)} =
    {(v, tp) \<in> ooov\<beta>. \<not> (\<forall>w. (w, tp) \<in> dn\<alpha>)}"

lemma wf_antijoini_r_cong_ooov\<alpha>:
  assumes "wf_antijoini_r dn\<alpha> dn\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> dn proj attrs bufs"
  assumes "{(v, tp) \<in> ooov\<alpha>'. (proj v, tp) \<notin> dn\<beta> \<and> (proj v, tp) \<notin> ooov\<beta>} =
           {(v, tp) \<in> ooov\<alpha>. (proj v, tp) \<notin> dn\<beta> \<and> (proj v, tp) \<notin> ooov\<beta>}"
  assumes "\<forall>(v,_) \<in> ooov\<alpha>'. length v = length (attrs 1)"
  shows "wf_antijoini_r dn\<alpha> dn\<beta> ooov\<alpha>' ooov\<beta> \<alpha> \<beta> dn proj attrs bufs"
  using assms unfolding wf_antijoini_r_def by auto

section \<open>The timestamp step\<close>

lemma antijoin_op_r_step_TS:
  "wf_antijoini_r dn\<alpha> dn\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> dn proj attrs bufs \<Longrightarrow>
   step (antijoin_op_r dn proj bufs) (rinput.TS i ts) = (out, M) \<Longrightarrow>
   M = antijoin_op_r dn proj bufs \<and> wf_antijoini_r dn\<alpha> dn\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> dn proj attrs bufs \<and> out = []"
  unfolding antijoin_op_r.simps rinput.case by blast

section \<open>Announced set and verdict set\<close>

definition "SSA dn\<alpha> dn\<beta> proj = {(v, i). (v, i) \<in> dn\<alpha> \<and> (proj v, i) \<in> dn\<beta>}"

definition "VVA ooov\<alpha> ooov\<beta> dn\<beta> proj = {(v, i) \<in> ANTIJOIN proj ooov\<alpha> ooov\<beta>. (proj v, i) \<in> dn\<beta>}"

section \<open>Buffer insertion\<close>

lemma add_to_buf_set_r:
  "{(w, tp). w \<in> case_option {} set (add_to_buf k i v bufs k tp)} =
   insert (v, i) {(w, tp). w \<in> case_option {} set (bufs k tp)}"
  by (auto simp: add_to_buf_alt split: option.splits)

lemma add_to_buf_dom: "finite (dom (bufs k)) \<Longrightarrow> finite (dom (add_to_buf k i v bufs k))"
  by (rule finite_subset[of _ "insert i (dom (bufs k))"]) (auto simp: add_to_buf_def dom_def split: option.splits)

lemma wf_antijoini_r_add_buf1:
  assumes wf: "wf_antijoini_r dn\<alpha> dn\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> dn proj attrs bufs"
  assumes nb: "(proj v, i) \<notin> dn\<beta>" and pv: "(proj v, i) \<notin> ooov\<beta>" and lv: "length v = length (attrs 1)"
  shows "wf_antijoini_r dn\<alpha> dn\<beta> (insert (v, i) ooov\<alpha>) ooov\<beta> \<alpha> \<beta> dn proj attrs (add_to_buf 1 i v bufs)"
  unfolding wf_antijoini_r_def
proof (intro conjI)
  show "dn (1::2) = dn\<alpha>" "dn (2::2) = dn\<beta>" "proj = perm_tuple (fv_tra \<alpha>) (fv_tra \<beta>)"
    "attrs 1 = fv_tra \<alpha>" "attrs 2 = fv_tra \<beta>" "FV_tra \<beta> \<subseteq> FV_tra \<alpha>"
    using wf unfolding wf_antijoini_r_def by auto
  show "\<forall>(w,_)\<in>insert (v, i) ooov\<alpha>. length w = length (attrs 1)"
    using wf lv unfolding wf_antijoini_r_def by auto
  show "\<forall>(w,_)\<in>ooov\<beta>. length w = length (attrs 2)" using wf unfolding wf_antijoini_r_def by auto
  show "finite (dom (add_to_buf 1 i v bufs 1))"
    using wf unfolding wf_antijoini_r_def by (auto intro: add_to_buf_dom)
  show "{(w, tp). w \<in> case_option {} set (add_to_buf 1 i v bufs 1 tp)} =
        {(w, tp) \<in> insert (v, i) ooov\<alpha>. (proj w, tp) \<notin> dn\<beta> \<and> (proj w, tp) \<notin> ooov\<beta>}"
  proof -
    have b1: "{(w, tp). w \<in> case_option {} set (bufs 1 tp)} =
          {(w, tp) \<in> ooov\<alpha>. (proj w, tp) \<notin> dn\<beta> \<and> (proj w, tp) \<notin> ooov\<beta>}"
      using wf unfolding wf_antijoini_r_def by simp
    show ?thesis unfolding add_to_buf_set_r b1 using nb pv by auto
  qed
  show "{(w, tp). w \<in> case_option {} set (add_to_buf 1 i v bufs 2 tp)} =
        {(w, tp) \<in> ooov\<beta>. \<not> (\<forall>u. (u, tp) \<in> dn\<alpha>)}"
  proof -
    have neq: "(1::2) \<noteq> 2" by simp
    have b2: "{(w, tp). w \<in> case_option {} set (bufs 2 tp)} = {(w, tp) \<in> ooov\<beta>. \<not> (\<forall>u. (u, tp) \<in> dn\<alpha>)}"
      using wf unfolding wf_antijoini_r_def by simp
    show ?thesis unfolding add_to_buf_set_other_r[OF neq] b2 by (rule refl)
  qed
qed

lemma wf_antijoini_r_add_buf2:
  assumes wf: "wf_antijoini_r dn\<alpha> dn\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> dn proj attrs bufs"
  assumes lv: "length v = length (attrs 2)"
  shows "wf_antijoini_r dn\<alpha> dn\<beta> ooov\<alpha> (insert (v, i) ooov\<beta>) \<alpha> \<beta> dn proj attrs
           ((if \<forall>w. (w, i) \<in> dn\<alpha> then bufs else add_to_buf 2 i v bufs)
              (1 := (bufs 1)(i \<mapsto> [v' \<leftarrow> get_buf_epoch 1 i bufs. proj v' \<noteq> v])))"
  (is "wf_antijoini_r _ _ _ _ _ _ _ _ _ ?bufs'")
  unfolding wf_antijoini_r_def
proof (intro conjI)
  show "dn (1::2) = dn\<alpha>" "dn (2::2) = dn\<beta>" "proj = perm_tuple (fv_tra \<alpha>) (fv_tra \<beta>)"
    "attrs 1 = fv_tra \<alpha>" "attrs 2 = fv_tra \<beta>" "FV_tra \<beta> \<subseteq> FV_tra \<alpha>"
    using wf unfolding wf_antijoini_r_def by auto
  show "\<forall>(w,_)\<in>ooov\<alpha>. length w = length (attrs 1)" using wf unfolding wf_antijoini_r_def by auto
  show "\<forall>(w,_)\<in>insert (v, i) ooov\<beta>. length w = length (attrs 2)"
    using wf lv unfolding wf_antijoini_r_def by auto
  have b1: "\<And>w tp. w \<in> case_option {} set (bufs 1 tp) \<longleftrightarrow> (w, tp) \<in> ooov\<alpha> \<and> (proj w, tp) \<notin> dn\<beta> \<and> (proj w, tp) \<notin> ooov\<beta>"
    using wf unfolding wf_antijoini_r_def by (auto simp: set_eq_iff)
  have b2: "{(w, tp). w \<in> case_option {} set (bufs 2 tp)} = {(w, tp) \<in> ooov\<beta>. \<not> (\<forall>u. (u, tp) \<in> dn\<alpha>)}"
    using wf unfolding wf_antijoini_r_def by simp
  have dom1: "finite (dom (bufs 1))" using wf unfolding wf_antijoini_r_def by simp
  show "finite (dom (?bufs' 1))"
    by (rule finite_subset[of _ "insert i (dom (bufs 1))"]) (use dom1 in \<open>auto simp: dom_def\<close>)
  show "{(w, tp). w \<in> case_option {} set (?bufs' 1 tp)} =
        {(w, tp) \<in> ooov\<alpha>. (proj w, tp) \<notin> dn\<beta> \<and> (proj w, tp) \<notin> insert (v, i) ooov\<beta>}"
  proof -
    have contents: "case_option {} set (?bufs' 1 tp) =
        (if tp = i then {w \<in> case_option {} set (bufs 1 i). proj w \<noteq> v} else case_option {} set (bufs 1 tp))" for tp
      by (auto simp: get_buf_epoch_def split: option.splits)
    show ?thesis using b1 contents by auto
  qed
  show "{(w, tp). w \<in> case_option {} set (?bufs' 2 tp)} =
        {(w, tp) \<in> insert (v, i) ooov\<beta>. \<not> (\<forall>u. (u, tp) \<in> dn\<alpha>)}"
  proof (cases "\<forall>w. (w, i) \<in> dn\<alpha>")
    case True
    have "?bufs' 2 = bufs 2" using True by simp
    then show ?thesis using b2 True by auto
  next
    case False
    have ifeq: "(if \<forall>w. (w, i) \<in> dn\<alpha> then bufs else add_to_buf 2 i v bufs) = add_to_buf 2 i v bufs"
      by (rule if_not_P[OF False])
    have "?bufs' 2 = add_to_buf 2 i v bufs 2" by (subst ifeq[symmetric]) simp
    then have "{(w, tp). w \<in> case_option {} set (?bufs' 2 tp)} = insert (v, i) {(w, tp) \<in> ooov\<beta>. \<not> (\<forall>u. (u, tp) \<in> dn\<alpha>)}"
      using add_to_buf_set_r[of 2 i v bufs] b2 by simp
    also have "\<dots> = {(w, tp) \<in> insert (v, i) ooov\<beta>. \<not> (\<forall>u. (u, tp) \<in> dn\<alpha>)}"
      using False by auto
    finally show ?thesis .
  qed
qed

section \<open>Completion steps\<close>

lemma wf_antijoini_r_adv1:
  assumes wf: "wf_antijoini_r dn\<alpha> dn\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> dn proj attrs bufs"
  shows "wf_antijoini_r (dn\<alpha> \<union> A) dn\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> (dn(1 := dn 1 \<union> A)) proj attrs
           (bufs(2 := (\<lambda>tp. if \<forall>w. (w, tp) \<in> dn 1 \<union> A then None else bufs 2 tp)))"
  (is "wf_antijoini_r _ _ _ _ _ _ ?dn' _ _ ?bufs'")
  unfolding wf_antijoini_r_def
proof (intro conjI)
  have dn1: "dn 1 = dn\<alpha>" using wf unfolding wf_antijoini_r_def by simp
  show "?dn' (1::2) = dn\<alpha> \<union> A" "?dn' (2::2) = dn\<beta>" using wf dn1 unfolding wf_antijoini_r_def by auto
  show "proj = perm_tuple (fv_tra \<alpha>) (fv_tra \<beta>)" "attrs 1 = fv_tra \<alpha>" "attrs 2 = fv_tra \<beta>" "FV_tra \<beta> \<subseteq> FV_tra \<alpha>"
    "\<forall>(w,_)\<in>ooov\<alpha>. length w = length (attrs 1)" "\<forall>(w,_)\<in>ooov\<beta>. length w = length (attrs 2)"
    using wf unfolding wf_antijoini_r_def by auto
  show "finite (dom (?bufs' 1))" using wf unfolding wf_antijoini_r_def by simp
  show "{(w, tp). w \<in> case_option {} set (?bufs' 1 tp)} =
        {(w, tp) \<in> ooov\<alpha>. (proj w, tp) \<notin> dn\<beta> \<and> (proj w, tp) \<notin> ooov\<beta>}"
    using wf unfolding wf_antijoini_r_def by simp
  show "{(w, tp). w \<in> case_option {} set (?bufs' 2 tp)} =
        {(w, tp) \<in> ooov\<beta>. \<not> (\<forall>u. (u, tp) \<in> dn\<alpha> \<union> A)}"
  proof -
    have b2: "{(w, tp). w \<in> case_option {} set (bufs 2 tp)} = {(w, tp) \<in> ooov\<beta>. \<not> (\<forall>u. (u, tp) \<in> dn\<alpha>)}"
      using wf unfolding wf_antijoini_r_def by simp
    show ?thesis using b2 dn1 by (auto split: if_splits)
  qed
qed

lemma wf_antijoini_r_adv2:
  assumes wf: "wf_antijoini_r dn\<alpha> dn\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> dn proj attrs bufs"
  shows "wf_antijoini_r dn\<alpha> (dn\<beta> \<union> A) ooov\<alpha> ooov\<beta> \<alpha> \<beta> (dn(2 := dn 2 \<union> A)) proj attrs
           (bufs(1 := (\<lambda>tp. map_option (filter (\<lambda>v'. (proj v', tp) \<notin> A)) (bufs 1 tp))))"
  (is "wf_antijoini_r _ _ _ _ _ _ ?dn' _ _ ?bufs'")
  unfolding wf_antijoini_r_def
proof (intro conjI)
  have dn2: "dn 2 = dn\<beta>" using wf unfolding wf_antijoini_r_def by simp
  show "?dn' (1::2) = dn\<alpha>" "?dn' (2::2) = dn\<beta> \<union> A" using wf dn2 unfolding wf_antijoini_r_def by auto
  show "proj = perm_tuple (fv_tra \<alpha>) (fv_tra \<beta>)" "attrs 1 = fv_tra \<alpha>" "attrs 2 = fv_tra \<beta>" "FV_tra \<beta> \<subseteq> FV_tra \<alpha>"
    "\<forall>(w,_)\<in>ooov\<alpha>. length w = length (attrs 1)" "\<forall>(w,_)\<in>ooov\<beta>. length w = length (attrs 2)"
    using wf unfolding wf_antijoini_r_def by auto
  show "finite (dom (?bufs' 1))"
  proof -
    have "dom (?bufs' 1) \<subseteq> dom (bufs 1)" by (auto simp: dom_def)
    thus ?thesis using wf unfolding wf_antijoini_r_def by (auto elim: finite_subset)
  qed
  show "{(w, tp). w \<in> case_option {} set (?bufs' 1 tp)} =
        {(w, tp) \<in> ooov\<alpha>. (proj w, tp) \<notin> dn\<beta> \<union> A \<and> (proj w, tp) \<notin> ooov\<beta>}"
  proof -
    have b1: "\<And>w tp. w \<in> case_option {} set (bufs 1 tp) \<longleftrightarrow> (w, tp) \<in> ooov\<alpha> \<and> (proj w, tp) \<notin> dn\<beta> \<and> (proj w, tp) \<notin> ooov\<beta>"
      using wf unfolding wf_antijoini_r_def by (auto simp: set_eq_iff)
    have contents: "\<And>w tp. w \<in> case_option {} set (?bufs' 1 tp) \<longleftrightarrow> w \<in> case_option {} set (bufs 1 tp) \<and> (proj w, tp) \<notin> A"
      by (auto split: option.splits)
    show ?thesis using b1 contents by auto
  qed
  show "{(w, tp). w \<in> case_option {} set (?bufs' 2 tp)} = {(w, tp) \<in> ooov\<beta>. \<not> (\<forall>u. (u, tp) \<in> dn\<alpha>)}"
    using wf unfolding wf_antijoini_r_def by simp
qed

section \<open>The verdict step\<close>

lemma antijoin_op_r_step_Val:
  assumes wfi: "wf_antijoini_r dn\<alpha> dn\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> dn proj attrs bufs"
  assumes notin: "(v, i) \<notin> dn k"
  assumes len_v: "length v = length (attrs k)"
  assumes step: "step (antijoin_op_r dn proj bufs) (rinput.Val k i v) = (out, M)"
  shows "\<exists>bufs'. M = antijoin_op_r dn proj bufs' \<and>
     wf_antijoini_r dn\<alpha> dn\<beta> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
       (if k = 2 then insert (v, i) ooov\<beta> else ooov\<beta>) \<alpha> \<beta> dn proj attrs bufs' \<and>
     rvalid_outputs (SSA dn\<alpha> dn\<beta> proj) (length (attrs 1)) out \<and>
     out = (if k = 1 \<and> (proj v, i) \<in> dn 2 \<and> (proj v, i) \<notin> ooov\<beta> then [routput.Val i v] else []) \<and>
     claims_of out = {}"
proof -
  have dn1: "dn 1 = dn\<alpha>" and dn2: "dn 2 = dn\<beta>" using wfi unfolding wf_antijoini_r_def by simp_all
  have len\<alpha>: "\<forall>(w,_) \<in> ooov\<alpha>. length w = length (attrs 1)" using wfi unfolding wf_antijoini_r_def by auto
  have step': "(if k = 1 \<and> (proj v, i) \<in> dn 2
      then if proj v \<in> set (get_buf_epoch 2 i bufs)
        then ([], antijoin_op_r dn proj bufs)
        else ([routput.Val i v], antijoin_op_r dn proj bufs)
      else ([], antijoin_op_r dn proj
        (if k = 1 then if proj v \<in> set (get_buf_epoch 2 i bufs) then bufs else add_to_buf k i v bufs
         else (if (\<forall>w. (w, i) \<in> dn 1) then bufs else add_to_buf k i v bufs)
                (1 := (bufs 1)(i \<mapsto> [v' \<leftarrow> get_buf_epoch 1 i bufs. proj v' \<noteq> v]))))) = (out, M)"
    using step unfolding antijoin_op_r.simps rinput.case by simp
  have b2iff: "proj v \<in> set (get_buf_epoch 2 i bufs) \<longleftrightarrow> (proj v, i) \<in> ooov\<beta>" if k1: "k = 1"
  proof -
    have na: "(v, i) \<notin> dn\<alpha>" using notin dn1 k1 by simp
    hence nall: "\<not> (\<forall>u. (u, i) \<in> dn\<alpha>)" by blast
    have b2: "{(w, tp). w \<in> case_option {} set (bufs 2 tp)} = {(w, tp) \<in> ooov\<beta>. \<not> (\<forall>u. (u, tp) \<in> dn\<alpha>)}"
      using wfi unfolding wf_antijoini_r_def by simp
    have "proj v \<in> case_option {} set (bufs 2 i) \<longleftrightarrow> (proj v, i) \<in> ooov\<beta>"
      using b2 nall by (auto simp: set_eq_iff)
    then show ?thesis unfolding get_buf_epoch_def by (auto split: option.splits)
  qed
  \<comment> \<open>assemble the four conclusions from: the new state, the wf invariant, the output list.\<close>
  have main: "M = antijoin_op_r dn proj bufs' \<Longrightarrow>
      wf_antijoini_r dn\<alpha> dn\<beta> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
        (if k = 2 then insert (v, i) ooov\<beta> else ooov\<beta>) \<alpha> \<beta> dn proj attrs bufs' \<Longrightarrow>
      out = (if k = 1 \<and> (proj v, i) \<in> dn 2 \<and> (proj v, i) \<notin> ooov\<beta> then [routput.Val i v] else []) \<Longrightarrow>
      ?thesis" for bufs'
  proof -
    assume Me: "M = antijoin_op_r dn proj bufs'"
      and wf': "wf_antijoini_r dn\<alpha> dn\<beta> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
        (if k = 2 then insert (v, i) ooov\<beta> else ooov\<beta>) \<alpha> \<beta> dn proj attrs bufs'"
      and oe: "out = (if k = 1 \<and> (proj v, i) \<in> dn 2 \<and> (proj v, i) \<notin> ooov\<beta> then [routput.Val i v] else [])"
    have vo: "rvalid_outputs (SSA dn\<alpha> dn\<beta> proj) (length (attrs 1)) out"
    proof (cases "k = 1 \<and> (proj v, i) \<in> dn 2 \<and> (proj v, i) \<notin> ooov\<beta>")
      case True
      have "(v, i) \<notin> dn\<alpha>" using notin dn1 True by simp
      then have "(v, i) \<notin> SSA dn\<alpha> dn\<beta> proj" by (auto simp: SSA_def)
      then show ?thesis unfolding oe using True len_v by auto
    next
      case False then show ?thesis unfolding oe using False by auto
    qed
    have cl: "claims_of out = {}" unfolding oe by (simp split: if_splits)
    show ?thesis using Me wf' vo oe cl by blast
  qed
  consider (early) "k = 1" "(proj v, i) \<in> dn 2"
    | (bmatch) "k = 1" "(proj v, i) \<notin> dn 2" "(proj v, i) \<in> ooov\<beta>"
    | (badd) "k = 1" "(proj v, i) \<notin> dn 2" "(proj v, i) \<notin> ooov\<beta>"
    | (buf\<beta>) "k \<noteq> 1"
    by blast
  then show ?thesis
  proof cases
    case early
    have k1: "k = 1" using early by simp
    have b2: "proj v \<in> set (get_buf_epoch 2 i bufs) \<longleftrightarrow> (proj v, i) \<in> ooov\<beta>" using b2iff k1 by simp
    have M_eq: "M = antijoin_op_r dn proj bufs" using step' early by (simp split: if_splits)
    have out_eq: "out = (if (proj v, i) \<in> ooov\<beta> then [] else [routput.Val i v])"
      using step' early b2 by (simp split: if_splits)
    have wf': "wf_antijoini_r dn\<alpha> dn\<beta> (insert (v, i) ooov\<alpha>) ooov\<beta> \<alpha> \<beta> dn proj attrs bufs"
    proof (rule wf_antijoini_r_cong_ooov\<alpha>[OF wfi])
      show "{(w, tp) \<in> insert (v, i) ooov\<alpha>. (proj w, tp) \<notin> dn\<beta> \<and> (proj w, tp) \<notin> ooov\<beta>} =
            {(w, tp) \<in> ooov\<alpha>. (proj w, tp) \<notin> dn\<beta> \<and> (proj w, tp) \<notin> ooov\<beta>}"
        using early dn2 by auto
      show "\<forall>(w,_) \<in> insert (v, i) ooov\<alpha>. length w = length (attrs 1)" using len\<alpha> len_v k1 by auto
    qed
    show ?thesis
    proof (rule main[of bufs])
      show "M = antijoin_op_r dn proj bufs" by (rule M_eq)
      show "wf_antijoini_r dn\<alpha> dn\<beta> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
              (if k = 2 then insert (v, i) ooov\<beta> else ooov\<beta>) \<alpha> \<beta> dn proj attrs bufs"
        using wf' k1 by simp
      show "out = (if k = 1 \<and> (proj v, i) \<in> dn 2 \<and> (proj v, i) \<notin> ooov\<beta> then [routput.Val i v] else [])"
        unfolding out_eq using k1 early by auto
    qed
  next
    case bmatch
    have k1: "k = 1" using bmatch by simp
    have b2: "proj v \<in> set (get_buf_epoch 2 i bufs)" using b2iff k1 bmatch by simp
    have M_eq: "M = antijoin_op_r dn proj bufs" using step' bmatch k1 b2 by (simp split: if_splits)
    have out_eq: "out = []" using step' bmatch k1 by (simp split: if_splits)
    have wf': "wf_antijoini_r dn\<alpha> dn\<beta> (insert (v, i) ooov\<alpha>) ooov\<beta> \<alpha> \<beta> dn proj attrs bufs"
    proof (rule wf_antijoini_r_cong_ooov\<alpha>[OF wfi])
      show "{(w, tp) \<in> insert (v, i) ooov\<alpha>. (proj w, tp) \<notin> dn\<beta> \<and> (proj w, tp) \<notin> ooov\<beta>} =
            {(w, tp) \<in> ooov\<alpha>. (proj w, tp) \<notin> dn\<beta> \<and> (proj w, tp) \<notin> ooov\<beta>}" using bmatch by auto
      show "\<forall>(w,_) \<in> insert (v, i) ooov\<alpha>. length w = length (attrs 1)" using len\<alpha> len_v k1 by auto
    qed
    show ?thesis
    proof (rule main[of bufs])
      show "M = antijoin_op_r dn proj bufs" by (rule M_eq)
      show "wf_antijoini_r dn\<alpha> dn\<beta> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
              (if k = 2 then insert (v, i) ooov\<beta> else ooov\<beta>) \<alpha> \<beta> dn proj attrs bufs"
        using wf' k1 by simp
      show "out = (if k = 1 \<and> (proj v, i) \<in> dn 2 \<and> (proj v, i) \<notin> ooov\<beta> then [routput.Val i v] else [])"
        unfolding out_eq using k1 bmatch by simp
    qed
  next
    case badd
    have k1: "k = 1" using badd by simp
    have nb2: "proj v \<notin> set (get_buf_epoch 2 i bufs)" using b2iff k1 badd by simp
    have len1: "length v = length (attrs 1)" using len_v k1 by simp
    have M_eq: "M = antijoin_op_r dn proj (add_to_buf 1 i v bufs)"
      using step' badd k1 nb2 by (simp split: if_splits)
    have out_eq: "out = []" using step' badd k1 by (simp split: if_splits)
    have nb: "(proj v, i) \<notin> dn\<beta>" using badd dn2 by simp
    have wf': "wf_antijoini_r dn\<alpha> dn\<beta> (insert (v, i) ooov\<alpha>) ooov\<beta> \<alpha> \<beta> dn proj attrs (add_to_buf 1 i v bufs)"
      by (rule wf_antijoini_r_add_buf1[OF wfi nb badd(3) len1])
    show ?thesis
    proof (rule main[of "add_to_buf 1 i v bufs"])
      show "M = antijoin_op_r dn proj (add_to_buf 1 i v bufs)" by (rule M_eq)
      show "wf_antijoini_r dn\<alpha> dn\<beta> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
              (if k = 2 then insert (v, i) ooov\<beta> else ooov\<beta>) \<alpha> \<beta> dn proj attrs (add_to_buf 1 i v bufs)"
        using wf' k1 by simp
      show "out = (if k = 1 \<and> (proj v, i) \<in> dn 2 \<and> (proj v, i) \<notin> ooov\<beta> then [routput.Val i v] else [])"
        unfolding out_eq using k1 badd by simp
    qed
  next
    case buf\<beta>
    have k2: "k = 2" using buf\<beta> not1_2_eq_2 by blast
    have len2: "length v = length (attrs 2)" using len_v k2 by simp
    define bf where "bf = (if \<forall>w. (w, i) \<in> dn 1 then bufs else add_to_buf 2 i v bufs)
                            (1 := (bufs 1)(i \<mapsto> [v' \<leftarrow> get_buf_epoch 1 i bufs. proj v' \<noteq> v]))"
    from step' buf\<beta> have red: "([], antijoin_op_r dn proj bf) = (out, M)"
      unfolding bf_def by auto (metis k2)
    have M_eq: "M = antijoin_op_r dn proj bf" using red by simp
    have out_eq: "out = []" using red by simp
    have wf': "wf_antijoini_r dn\<alpha> dn\<beta> ooov\<alpha> (insert (v, i) ooov\<beta>) \<alpha> \<beta> dn proj attrs bf"
      unfolding bf_def dn1 by (rule wf_antijoini_r_add_buf2[OF wfi len2])
    show ?thesis
    proof (rule main[of bf])
      show "M = antijoin_op_r dn proj bf" by (rule M_eq)
      show "wf_antijoini_r dn\<alpha> dn\<beta> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
              (if k = 2 then insert (v, i) ooov\<beta> else ooov\<beta>) \<alpha> \<beta> dn proj attrs bf"
        using wf' k2 buf\<beta> by simp
      show "out = (if k = 1 \<and> (proj v, i) \<in> dn 2 \<and> (proj v, i) \<notin> ooov\<beta> then [routput.Val i v] else [])"
        unfolding out_eq using buf\<beta> by simp
    qed
  qed
qed

section \<open>The completion step\<close>

lemma get_buf_epoch_set: "set (get_buf_epoch k i bufs) = case_option {} set (bufs k i)"
  by (simp add: get_buf_epoch_def split: option.splits)

lemma Val_in_concat_map:
  "routput.Val j w \<in> set (concat (map (\<lambda>tp. map (routput.Val tp) (h tp)) L)) \<longleftrightarrow> (j \<in> set L \<and> w \<in> set (h j))"
  by (induct L) auto

lemma flush_set:
  assumes fin: "finite (dom (bufs 1))"
  shows "{(w, j). routput.Val j w \<in> set (concat (map (\<lambda>tp. map (routput.Val tp)
             [v' \<leftarrow> get_buf_epoch 1 tp bufs. (proj v', tp) \<in> A]) (sorted_list_of_set (dom (bufs 1)))))}
       = {(w, tp). w \<in> set (get_buf_epoch 1 tp bufs) \<and> (proj w, tp) \<in> A}"
proof -
  have s: "set (sorted_list_of_set (dom (bufs 1))) = dom (bufs 1)" using fin by simp
  have "{(w, j). routput.Val j w \<in> set (concat (map (\<lambda>tp. map (routput.Val tp)
             [v' \<leftarrow> get_buf_epoch 1 tp bufs. (proj v', tp) \<in> A]) (sorted_list_of_set (dom (bufs 1)))))}
       = {(w, j). j \<in> dom (bufs 1) \<and> w \<in> set [v' \<leftarrow> get_buf_epoch 1 j bufs. (proj v', j) \<in> A]}"
    by (simp only: Val_in_concat_map s)
  also have "\<dots> = {(w, tp). w \<in> set (get_buf_epoch 1 tp bufs) \<and> (proj w, tp) \<in> A}"
    by (auto simp: get_buf_epoch_set dom_def split: option.splits)
  finally show ?thesis .
qed

lemma antijoin_op_r_step_Adv:
  assumes wfi: "wf_antijoini_r dn\<alpha> dn\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> dn proj attrs bufs"
  assumes Afresh: "A \<inter> dn k = {}"
  assumes step: "step (antijoin_op_r dn proj bufs) (rinput.Adv k A) = (out, M)"
  shows "\<exists>bufs'. M = antijoin_op_r (dn(k := dn k \<union> A)) proj bufs' \<and>
     wf_antijoini_r (if k = 1 then dn\<alpha> \<union> A else dn\<alpha>) (if k = 2 then dn\<beta> \<union> A else dn\<beta>)
       ooov\<alpha> ooov\<beta> \<alpha> \<beta> (dn(k := dn k \<union> A)) proj attrs bufs' \<and>
     rvalid_outputs (SSA dn\<alpha> dn\<beta> proj) (length (attrs 1)) out \<and>
     {(w, j). routput.Val j w \<in> set out} =
        (if k = 2 then {(w, tp) \<in> ooov\<alpha>. (proj w, tp) \<notin> dn\<beta> \<and> (proj w, tp) \<notin> ooov\<beta> \<and> (proj w, tp) \<in> A} else {}) \<and>
     claims_of out =
        (if k = 2 then {(w, tp). (w, tp) \<in> dn\<alpha> \<and> (proj w, tp) \<in> A} else {(w, tp). (w, tp) \<in> A \<and> (proj w, tp) \<in> dn\<beta>})"
proof -
  have dn1: "dn 1 = dn\<alpha>" and dn2: "dn 2 = dn\<beta>" using wfi unfolding wf_antijoini_r_def by simp_all
  have b1: "\<And>w tp. w \<in> case_option {} set (bufs 1 tp) \<longleftrightarrow> (w, tp) \<in> ooov\<alpha> \<and> (proj w, tp) \<notin> dn\<beta> \<and> (proj w, tp) \<notin> ooov\<beta>"
    using wfi unfolding wf_antijoini_r_def by (auto simp: set_eq_iff)
  have len\<alpha>: "\<And>w j. (w, j) \<in> ooov\<alpha> \<Longrightarrow> length w = length (attrs 1)"
    using wfi unfolding wf_antijoini_r_def by auto
  have fin1: "finite (dom (bufs 1))" using wfi unfolding wf_antijoini_r_def by simp
  have step': "(if k = 2
       then (concat (map (\<lambda>tp. map (routput.Val tp) [v' \<leftarrow> get_buf_epoch 1 tp bufs. (proj v', tp) \<in> A])
                         (sorted_list_of_set (dom (bufs 1))))
             @ [routput.Adv {(v, tp). (v, tp) \<in> dn 1 \<and> (proj v, tp) \<in> A}],
             antijoin_op_r (dn(k := dn k \<union> A)) proj
               (bufs(1 := (\<lambda>tp. map_option (filter (\<lambda>v'. (proj v', tp) \<notin> A)) (bufs 1 tp)))))
       else ([routput.Adv {(v, tp). (v, tp) \<in> A \<and> (proj v, tp) \<in> dn 2}],
             antijoin_op_r (dn(k := dn k \<union> A)) proj
               (bufs(2 := (\<lambda>tp. if \<forall>w. (w, tp) \<in> dn 1 \<union> A then None else bufs 2 tp))))) = (out, M)"
    using step unfolding antijoin_op_r.simps rinput.case by simp
  show ?thesis
  proof (cases "k = 2")
    case True
    define bf where "bf = bufs(1 := (\<lambda>tp. map_option (filter (\<lambda>v'. (proj v', tp) \<notin> A)) (bufs 1 tp)))"
    define fl where "fl = concat (map (\<lambda>tp. map (routput.Val tp) [v' \<leftarrow> get_buf_epoch 1 tp bufs. (proj v', tp) \<in> A])
                         (sorted_list_of_set (dom (bufs 1))))"
    define Bc where "Bc = {(v, tp). (v, tp) \<in> dn 1 \<and> (proj v, tp) \<in> A}"
    from step' True have red: "(fl @ [routput.Adv Bc], antijoin_op_r (dn(k := dn k \<union> A)) proj bf) = (out, M)"
      unfolding fl_def bf_def Bc_def by simp
    have out_eq: "out = fl @ [routput.Adv Bc]" using red by simp
    have M_eq: "M = antijoin_op_r (dn(k := dn k \<union> A)) proj bf" using red by simp
    have wf': "wf_antijoini_r dn\<alpha> (dn\<beta> \<union> A) ooov\<alpha> ooov\<beta> \<alpha> \<beta> (dn(2 := dn 2 \<union> A)) proj attrs bf"
      unfolding bf_def by (rule wf_antijoini_r_adv2[OF wfi])
    have flset: "{(w, j). routput.Val j w \<in> set fl} =
          {(w, tp) \<in> ooov\<alpha>. (proj w, tp) \<notin> dn\<beta> \<and> (proj w, tp) \<notin> ooov\<beta> \<and> (proj w, tp) \<in> A}"
    proof -
      have "{(w, j). routput.Val j w \<in> set fl} = {(w, tp). w \<in> set (get_buf_epoch 1 tp bufs) \<and> (proj w, tp) \<in> A}"
        unfolding fl_def by (rule flush_set[where bufs=bufs and proj=proj and A=A, OF fin1])
      also have "\<dots> = {(w, tp) \<in> ooov\<alpha>. (proj w, tp) \<notin> dn\<beta> \<and> (proj w, tp) \<notin> ooov\<beta> \<and> (proj w, tp) \<in> A}"
        using b1 by (auto simp: get_buf_epoch_set)
      finally show ?thesis .
    qed
    have flallval: "\<And>x. x \<in> set fl \<Longrightarrow> \<exists>j w. x = routput.Val j w"
      unfolding fl_def by auto
    have flnoclaim: "claims_of fl = {}" using flallval by (rule claims_of_all_Val_list)
    have flval: "\<forall>x \<in> set fl. \<exists>j w. x = routput.Val j w \<and> (w, j) \<notin> SSA dn\<alpha> dn\<beta> proj \<and> length w = length (attrs 1)"
    proof
      fix x assume xin: "x \<in> set fl"
      then obtain j w where xj: "x = routput.Val j w" using flallval by blast
      then have "(w, j) \<in> {(w, j). routput.Val j w \<in> set fl}" using xin by simp
      then have wj: "(w, j) \<in> ooov\<alpha>" "(proj w, j) \<notin> dn\<beta>" using flset by auto
      have "(w, j) \<notin> SSA dn\<alpha> dn\<beta> proj" using wj(2) by (auto simp: SSA_def)
      then show "\<exists>j w. x = routput.Val j w \<and> (w, j) \<notin> SSA dn\<alpha> dn\<beta> proj \<and> length w = length (attrs 1)"
        using xj wj(1) len\<alpha> by blast
    qed
    have advfresh: "Bc \<inter> SSA dn\<alpha> dn\<beta> proj = {}"
      using Afresh True dn2 unfolding Bc_def SSA_def by auto
    have vo: "rvalid_outputs (SSA dn\<alpha> dn\<beta> proj) (length (attrs 1)) out"
      unfolding out_eq rvalid_outputs_append_iff
    proof (intro conjI)
      show "rvalid_outputs (SSA dn\<alpha> dn\<beta> proj) (length (attrs 1)) fl"
        by (rule rvalid_outputs_all_Val_gen[OF flval])
      have rD: "rout_D (SSA dn\<alpha> dn\<beta> proj) fl = SSA dn\<alpha> dn\<beta> proj" using flnoclaim by (simp add: rout_D_conv)
      show "rvalid_outputs (rout_D (SSA dn\<alpha> dn\<beta> proj) fl) (length (attrs 1)) [routput.Adv Bc]"
        unfolding rD using advfresh by simp
    qed
    show ?thesis
    proof (intro exI[of _ bf] conjI)
      show "M = antijoin_op_r (dn(k := dn k \<union> A)) proj bf" by (rule M_eq)
      show "wf_antijoini_r (if k = 1 then dn\<alpha> \<union> A else dn\<alpha>) (if k = 2 then dn\<beta> \<union> A else dn\<beta>) ooov\<alpha> ooov\<beta> \<alpha> \<beta> (dn(k := dn k \<union> A)) proj attrs bf"
        using wf' True by simp
      show "rvalid_outputs (SSA dn\<alpha> dn\<beta> proj) (length (attrs 1)) out" by (rule vo)
      show "{(w, j). routput.Val j w \<in> set out} = (if k = 2 then {(w, tp) \<in> ooov\<alpha>. (proj w, tp) \<notin> dn\<beta> \<and> (proj w, tp) \<notin> ooov\<beta> \<and> (proj w, tp) \<in> A} else {})"
        unfolding out_eq using flset flnoclaim True by (simp add: claims_of_append)
      show "claims_of out = (if k = 2 then {(w, tp). (w, tp) \<in> dn\<alpha> \<and> (proj w, tp) \<in> A} else {(w, tp). (w, tp) \<in> A \<and> (proj w, tp) \<in> dn\<beta>})"
        unfolding out_eq claims_of_append flnoclaim using True dn1 by (simp add: Bc_def)
    qed
  next
    case False
    have k1: "k = 1" using False not1_2_eq_2 by blast
    define Bc where "Bc = {(v, tp). (v, tp) \<in> A \<and> (proj v, tp) \<in> dn 2}"
    define bf where "bf = bufs(2 := (\<lambda>tp. if \<forall>w. (w, tp) \<in> dn 1 \<union> A then None else bufs 2 tp))"
    from step' False have red: "([routput.Adv Bc], antijoin_op_r (dn(k := dn k \<union> A)) proj bf) = (out, M)"
      unfolding Bc_def bf_def by simp
    have out_eq: "out = [routput.Adv Bc]" using red by simp
    have M_eq: "M = antijoin_op_r (dn(k := dn k \<union> A)) proj bf" using red by simp
    have wf': "wf_antijoini_r (dn\<alpha> \<union> A) dn\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> (dn(1 := dn 1 \<union> A)) proj attrs bf"
      unfolding bf_def by (rule wf_antijoini_r_adv1[OF wfi])
    have advfresh: "Bc \<inter> SSA dn\<alpha> dn\<beta> proj = {}"
      using Afresh False k1 dn1 unfolding Bc_def SSA_def by auto
    have vo: "rvalid_outputs (SSA dn\<alpha> dn\<beta> proj) (length (attrs 1)) out"
      unfolding out_eq using advfresh by simp
    show ?thesis
    proof (intro exI[of _ bf] conjI)
      show "M = antijoin_op_r (dn(k := dn k \<union> A)) proj bf" by (rule M_eq)
      show "wf_antijoini_r (if k = 1 then dn\<alpha> \<union> A else dn\<alpha>) (if k = 2 then dn\<beta> \<union> A else dn\<beta>) ooov\<alpha> ooov\<beta> \<alpha> \<beta> (dn(k := dn k \<union> A)) proj attrs bf"
        using wf' k1 by simp
      show "rvalid_outputs (SSA dn\<alpha> dn\<beta> proj) (length (attrs 1)) out" by (rule vo)
      show "{(w, j). routput.Val j w \<in> set out} = (if k = 2 then {(w, tp) \<in> ooov\<alpha>. (proj w, tp) \<notin> dn\<beta> \<and> (proj w, tp) \<notin> ooov\<beta> \<and> (proj w, tp) \<in> A} else {})"
        unfolding out_eq using False by simp
      show "claims_of out = (if k = 2 then {(w, tp). (w, tp) \<in> dn\<alpha> \<and> (proj w, tp) \<in> A} else {(w, tp). (w, tp) \<in> A \<and> (proj w, tp) \<in> dn\<beta>})"
        unfolding out_eq using False dn2 by (simp add: Bc_def)
    qed
  qed
qed

section \<open>Accumulated inputs over a batch\<close>

section \<open>The completion capstone: state evolution\<close>

lemma antijoin_op_r_steps_state:
  "wf_antijoini_r dn\<alpha> dn\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> dn proj attrs bufs \<Longrightarrow>
   rvalid_inputs dn attrs is \<Longrightarrow> steps (antijoin_op_r dn proj bufs) is = (out, M) \<Longrightarrow>
   \<exists>dn' bufs'. M = antijoin_op_r dn' proj bufs' \<and>
      wf_antijoini_r (dn\<alpha> \<union> InA 1 is) (dn\<beta> \<union> InA 2 is) (ooov\<alpha> \<union> InV 1 is) (ooov\<beta> \<union> InV 2 is)
        \<alpha> \<beta> dn' proj attrs bufs'"
proof (induct "is" arbitrary: dn\<alpha> dn\<beta> ooov\<alpha> ooov\<beta> dn bufs out M)
  case Nil
  then have "M = antijoin_op_r dn proj bufs" by simp
  then show ?case using Nil.prems(1) by (intro exI[of _ dn] exI[of _ bufs]) simp
next
  case (Cons x xs)
  obtain o1 M1 where s1: "step (antijoin_op_r dn proj bufs) x = (o1, M1)"
    by (cases "step (antijoin_op_r dn proj bufs) x") auto
  obtain o2 M2 where s2: "steps M1 xs = (o2, M2)" by (cases "steps M1 xs") auto
  have decomp: "steps (antijoin_op_r dn proj bufs) (x # xs) = (o1 @ o2, M2)"
    by (simp only: steps_Cons Let_def prod.case s1 s2)
  have MM: "M = M2" using Cons.prems(3) decomp by simp
  show ?case
  proof (cases x)
    case (Val k i v)
    have notin: "(v, i) \<notin> dn k" and lenv: "length v = length (attrs k)"
      and vit: "rvalid_inputs dn attrs xs" using Cons.prems(2) unfolding Val by auto
    from antijoin_op_r_step_Val[OF Cons.prems(1) notin lenv s1[unfolded Val]] obtain bufs1 where
      M1: "M1 = antijoin_op_r dn proj bufs1" and
      wf1: "wf_antijoini_r dn\<alpha> dn\<beta> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
              (if k = 2 then insert (v, i) ooov\<beta> else ooov\<beta>) \<alpha> \<beta> dn proj attrs bufs1" by auto
    from Cons.hyps[OF wf1 vit s2[unfolded M1]] obtain dn' bufs' where
      IH: "M2 = antijoin_op_r dn' proj bufs'"
      "wf_antijoini_r (dn\<alpha> \<union> InA 1 xs) (dn\<beta> \<union> InA 2 xs)
         ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> InV 1 xs)
         ((if k = 2 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> InV 2 xs) \<alpha> \<beta> dn' proj attrs bufs'" by auto
    have sets: "(if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> InV 1 xs = ooov\<alpha> \<union> InV 1 (x # xs)"
      "(if k = 2 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> InV 2 xs = ooov\<beta> \<union> InV 2 (x # xs)"
      "dn\<alpha> \<union> InA 1 xs = dn\<alpha> \<union> InA 1 (x # xs)" "dn\<beta> \<union> InA 2 xs = dn\<beta> \<union> InA 2 (x # xs)"
      unfolding Val by (auto simp: InV_Cons_Val)
    show ?thesis using IH unfolding MM sets by (intro exI[of _ dn'] exI[of _ bufs']) simp
  next
    case (Adv k A)
    have fresh: "A \<inter> dn k = {}" and vit: "rvalid_inputs (dn(k := dn k \<union> A)) attrs xs"
      using Cons.prems(2) unfolding Adv by auto
    from antijoin_op_r_step_Adv[OF Cons.prems(1) fresh s1[unfolded Adv]] obtain bufs1 where
      M1: "M1 = antijoin_op_r (dn(k := dn k \<union> A)) proj bufs1" and
      wf1: "wf_antijoini_r (if k = 1 then dn\<alpha> \<union> A else dn\<alpha>) (if k = 2 then dn\<beta> \<union> A else dn\<beta>)
              ooov\<alpha> ooov\<beta> \<alpha> \<beta> (dn(k := dn k \<union> A)) proj attrs bufs1" by auto
    from Cons.hyps[OF wf1 vit s2[unfolded M1]] obtain dn' bufs' where
      IH: "M2 = antijoin_op_r dn' proj bufs'"
      "wf_antijoini_r ((if k = 1 then dn\<alpha> \<union> A else dn\<alpha>) \<union> InA 1 xs)
         ((if k = 2 then dn\<beta> \<union> A else dn\<beta>) \<union> InA 2 xs) (ooov\<alpha> \<union> InV 1 xs) (ooov\<beta> \<union> InV 2 xs)
         \<alpha> \<beta> dn' proj attrs bufs'" by auto
    have sets: "(if k = 1 then dn\<alpha> \<union> A else dn\<alpha>) \<union> InA 1 xs = dn\<alpha> \<union> InA 1 (x # xs)"
      "(if k = 2 then dn\<beta> \<union> A else dn\<beta>) \<union> InA 2 xs = dn\<beta> \<union> InA 2 (x # xs)"
      "ooov\<alpha> \<union> InV 1 xs = ooov\<alpha> \<union> InV 1 (x # xs)" "ooov\<beta> \<union> InV 2 xs = ooov\<beta> \<union> InV 2 (x # xs)"
      unfolding Adv by (auto simp: InA_Cons_Adv)
    show ?thesis using IH unfolding MM sets by (intro exI[of _ dn'] exI[of _ bufs']) simp
  next
    case (TS i t)
    have vit: "rvalid_inputs dn attrs xs" using Cons.prems(2) unfolding TS by auto
    from antijoin_op_r_step_TS[OF Cons.prems(1) s1[unfolded TS]] have
      M1: "M1 = antijoin_op_r dn proj bufs" and
      wf1: "wf_antijoini_r dn\<alpha> dn\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> dn proj attrs bufs" by auto
    from Cons.hyps[OF wf1 vit s2[unfolded M1]] obtain dn' bufs' where
      IH: "M2 = antijoin_op_r dn' proj bufs'"
      "wf_antijoini_r (dn\<alpha> \<union> InA 1 xs) (dn\<beta> \<union> InA 2 xs) (ooov\<alpha> \<union> InV 1 xs) (ooov\<beta> \<union> InV 2 xs)
         \<alpha> \<beta> dn' proj attrs bufs'" by auto
    show ?thesis using IH unfolding MM TS by (intro exI[of _ dn'] exI[of _ bufs']) simp
  qed
qed

section \<open>The completion capstone: claim delta\<close>

lemma antijoin_op_r_steps_claims:
  "wf_antijoini_r dn\<alpha> dn\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> dn proj attrs bufs \<Longrightarrow>
   rvalid_inputs dn attrs is \<Longrightarrow> steps (antijoin_op_r dn proj bufs) is = (out, M) \<Longrightarrow>
   rvalid_claims (claims_of out) (SSA dn\<alpha> dn\<beta> proj) (SSA (dn\<alpha> \<union> InA 1 is) (dn\<beta> \<union> InA 2 is) proj)"
proof (induct "is" arbitrary: dn\<alpha> dn\<beta> ooov\<alpha> ooov\<beta> dn bufs out M)
  case Nil
  then have "out = []" by simp
  then show ?case by (simp add: rvalid_claims_empty)
next
  case (Cons x xs)
  obtain o1 M1 where s1: "step (antijoin_op_r dn proj bufs) x = (o1, M1)"
    by (cases "step (antijoin_op_r dn proj bufs) x") auto
  obtain o2 M2 where s2: "steps M1 xs = (o2, M2)" by (cases "steps M1 xs") auto
  have decomp: "steps (antijoin_op_r dn proj bufs) (x # xs) = (o1 @ o2, M2)"
    by (simp only: steps_Cons Let_def prod.case s1 s2)
  have OUT: "out = o1 @ o2" using Cons.prems(3) decomp by simp
  have dn1: "dn 1 = dn\<alpha>" and dn2: "dn 2 = dn\<beta>" using Cons.prems(1) unfolding wf_antijoini_r_def by simp_all
  show ?case
  proof (cases x)
    case (Val k i v)
    have notin: "(v, i) \<notin> dn k" and lenv: "length v = length (attrs k)"
      and vit: "rvalid_inputs dn attrs xs" using Cons.prems(2) unfolding Val by auto
    from antijoin_op_r_step_Val[OF Cons.prems(1) notin lenv s1[unfolded Val]] obtain bufs1 where
      M1: "M1 = antijoin_op_r dn proj bufs1" and
      wf1: "wf_antijoini_r dn\<alpha> dn\<beta> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
              (if k = 2 then insert (v, i) ooov\<beta> else ooov\<beta>) \<alpha> \<beta> dn proj attrs bufs1" and
      cl1: "claims_of o1 = {}" by auto
    from Cons.hyps[OF wf1 vit s2[unfolded M1]]
    have IH: "rvalid_claims (claims_of o2) (SSA dn\<alpha> dn\<beta> proj)
                (SSA (dn\<alpha> \<union> InA 1 xs) (dn\<beta> \<union> InA 2 xs) proj)" .
    have step_claim: "rvalid_claims (claims_of (o1 @ o2)) (SSA dn\<alpha> dn\<beta> proj)
            (SSA (dn\<alpha> \<union> InA 1 xs) (dn\<beta> \<union> InA 2 xs) proj)"
      unfolding claims_of_append cl1 using IH by simp
    show ?thesis unfolding OUT Val using step_claim by simp
  next
    case (Adv k A)
    have fresh: "A \<inter> dn k = {}" and vit: "rvalid_inputs (dn(k := dn k \<union> A)) attrs xs"
      using Cons.prems(2) unfolding Adv by auto
    from antijoin_op_r_step_Adv[OF Cons.prems(1) fresh s1[unfolded Adv]] obtain bufs1 where
      M1: "M1 = antijoin_op_r (dn(k := dn k \<union> A)) proj bufs1" and
      wf1: "wf_antijoini_r (if k = 1 then dn\<alpha> \<union> A else dn\<alpha>) (if k = 2 then dn\<beta> \<union> A else dn\<beta>)
              ooov\<alpha> ooov\<beta> \<alpha> \<beta> (dn(k := dn k \<union> A)) proj attrs bufs1" and
      cl1: "claims_of o1 = (if k = 2 then {(w, tp). (w, tp) \<in> dn\<alpha> \<and> (proj w, tp) \<in> A}
                             else {(w, tp). (w, tp) \<in> A \<and> (proj w, tp) \<in> dn\<beta>})" by auto
    have psc: "rvalid_claims (claims_of o1) (SSA dn\<alpha> dn\<beta> proj)
                 (SSA (if k = 1 then dn\<alpha> \<union> A else dn\<alpha>) (if k = 2 then dn\<beta> \<union> A else dn\<beta>) proj)"
    proof (cases "k = 1")
      case True
      then have "A \<inter> dn\<alpha> = {}" using fresh dn1 by simp
      then show ?thesis using True unfolding cl1 rvalid_claims_def SSA_def by auto
    next
      case False
      then have k2: "k = 2" using not1_2_eq_2 by blast
      then have "A \<inter> dn\<beta> = {}" using fresh dn2 by simp
      then show ?thesis using False k2 unfolding cl1 rvalid_claims_def SSA_def by auto
    qed
    from Cons.hyps[OF wf1 vit s2[unfolded M1]]
    have IH: "rvalid_claims (claims_of o2)
                (SSA (if k = 1 then dn\<alpha> \<union> A else dn\<alpha>) (if k = 2 then dn\<beta> \<union> A else dn\<beta>) proj)
                (SSA ((if k = 1 then dn\<alpha> \<union> A else dn\<alpha>) \<union> InA 1 xs)
                     ((if k = 2 then dn\<beta> \<union> A else dn\<beta>) \<union> InA 2 xs) proj)" .
    have trans: "rvalid_claims (claims_of o1 \<union> claims_of o2) (SSA dn\<alpha> dn\<beta> proj)
                (SSA ((if k = 1 then dn\<alpha> \<union> A else dn\<alpha>) \<union> InA 1 xs)
                     ((if k = 2 then dn\<beta> \<union> A else dn\<beta>) \<union> InA 2 xs) proj)"
      by (rule rvalid_claims_trans[OF psc IH])
    have sets: "(if k = 1 then dn\<alpha> \<union> A else dn\<alpha>) \<union> InA 1 xs = dn\<alpha> \<union> InA 1 (x # xs)"
      "(if k = 2 then dn\<beta> \<union> A else dn\<beta>) \<union> InA 2 xs = dn\<beta> \<union> InA 2 (x # xs)"
      unfolding Adv by (auto simp: InA_Cons_Adv)
    show ?thesis unfolding OUT claims_of_append sets[symmetric] by (rule trans)
  next
    case (TS i t)
    have vit: "rvalid_inputs dn attrs xs" using Cons.prems(2) unfolding TS by auto
    from antijoin_op_r_step_TS[OF Cons.prems(1) s1[unfolded TS]] have
      M1: "M1 = antijoin_op_r dn proj bufs" and o1e: "o1 = []" by auto
    from Cons.hyps[OF Cons.prems(1) vit s2[unfolded M1]]
    have IH: "rvalid_claims (claims_of o2) (SSA dn\<alpha> dn\<beta> proj)
                (SSA (dn\<alpha> \<union> InA 1 xs) (dn\<beta> \<union> InA 2 xs) proj)" .
    show ?thesis unfolding OUT TS o1e using IH by (simp add: claims_of_append)
  qed
qed

section \<open>The completion capstone: output validity\<close>

lemma antijoin_op_r_steps_vo:
  "wf_antijoini_r dn\<alpha> dn\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> dn proj attrs bufs \<Longrightarrow>
   rvalid_inputs dn attrs is \<Longrightarrow> steps (antijoin_op_r dn proj bufs) is = (out, M) \<Longrightarrow>
   rvalid_outputs (SSA dn\<alpha> dn\<beta> proj) (length (attrs 1)) out"
proof (induct "is" arbitrary: dn\<alpha> dn\<beta> ooov\<alpha> ooov\<beta> dn bufs out M)
  case Nil
  then have "out = []" by simp
  then show ?case by simp
next
  case (Cons x xs)
  obtain o1 M1 where s1: "step (antijoin_op_r dn proj bufs) x = (o1, M1)"
    by (cases "step (antijoin_op_r dn proj bufs) x") auto
  obtain o2 M2 where s2: "steps M1 xs = (o2, M2)" by (cases "steps M1 xs") auto
  have decomp: "steps (antijoin_op_r dn proj bufs) (x # xs) = (o1 @ o2, M2)"
    by (simp only: steps_Cons Let_def prod.case s1 s2)
  have OUT: "out = o1 @ o2" using Cons.prems(3) decomp by simp
  have dn1: "dn 1 = dn\<alpha>" and dn2: "dn 2 = dn\<beta>" using Cons.prems(1) unfolding wf_antijoini_r_def by simp_all
  show ?case
  proof (cases x)
    case (Val k i v)
    have notin: "(v, i) \<notin> dn k" and lenv: "length v = length (attrs k)"
      and vit: "rvalid_inputs dn attrs xs" using Cons.prems(2) unfolding Val by auto
    from antijoin_op_r_step_Val[OF Cons.prems(1) notin lenv s1[unfolded Val]] obtain bufs1 where
      M1: "M1 = antijoin_op_r dn proj bufs1" and
      wf1: "wf_antijoini_r dn\<alpha> dn\<beta> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
              (if k = 2 then insert (v, i) ooov\<beta> else ooov\<beta>) \<alpha> \<beta> dn proj attrs bufs1" and
      vo1: "rvalid_outputs (SSA dn\<alpha> dn\<beta> proj) (length (attrs 1)) o1" and
      cl1: "claims_of o1 = {}" by auto
    from Cons.hyps[OF wf1 vit s2[unfolded M1]]
    have vo2: "rvalid_outputs (SSA dn\<alpha> dn\<beta> proj) (length (attrs 1)) o2" .
    show ?thesis unfolding OUT rvalid_outputs_append_iff
      using vo1 vo2 cl1 by (simp add: rout_D_conv)
  next
    case (Adv k A)
    have fresh: "A \<inter> dn k = {}" and vit: "rvalid_inputs (dn(k := dn k \<union> A)) attrs xs"
      using Cons.prems(2) unfolding Adv by auto
    from antijoin_op_r_step_Adv[OF Cons.prems(1) fresh s1[unfolded Adv]] obtain bufs1 where
      M1: "M1 = antijoin_op_r (dn(k := dn k \<union> A)) proj bufs1" and
      wf1: "wf_antijoini_r (if k = 1 then dn\<alpha> \<union> A else dn\<alpha>) (if k = 2 then dn\<beta> \<union> A else dn\<beta>)
              ooov\<alpha> ooov\<beta> \<alpha> \<beta> (dn(k := dn k \<union> A)) proj attrs bufs1" and
      vo1: "rvalid_outputs (SSA dn\<alpha> dn\<beta> proj) (length (attrs 1)) o1" and
      cl1: "claims_of o1 = (if k = 2 then {(w, tp). (w, tp) \<in> dn\<alpha> \<and> (proj w, tp) \<in> A}
                             else {(w, tp). (w, tp) \<in> A \<and> (proj w, tp) \<in> dn\<beta>})" by auto
    have psc: "rvalid_claims (claims_of o1) (SSA dn\<alpha> dn\<beta> proj)
                 (SSA (if k = 1 then dn\<alpha> \<union> A else dn\<alpha>) (if k = 2 then dn\<beta> \<union> A else dn\<beta>) proj)"
    proof (cases "k = 1")
      case True
      then have "A \<inter> dn\<alpha> = {}" using fresh dn1 by simp
      then show ?thesis using True unfolding cl1 rvalid_claims_def SSA_def by auto
    next
      case False
      then have k2: "k = 2" using not1_2_eq_2 by blast
      then have "A \<inter> dn\<beta> = {}" using fresh dn2 by simp
      then show ?thesis using False k2 unfolding cl1 rvalid_claims_def SSA_def by auto
    qed
    from Cons.hyps[OF wf1 vit s2[unfolded M1]]
    have vo2: "rvalid_outputs (SSA (if k = 1 then dn\<alpha> \<union> A else dn\<alpha>)
                 (if k = 2 then dn\<beta> \<union> A else dn\<beta>) proj) (length (attrs 1)) o2" .
    show ?thesis unfolding OUT rvalid_outputs_append_iff rout_D_rvalid_claims[OF psc]
      using vo1 vo2 by blast
  next
    case (TS i t)
    have vit: "rvalid_inputs dn attrs xs" using Cons.prems(2) unfolding TS by auto
    from antijoin_op_r_step_TS[OF Cons.prems(1) s1[unfolded TS]] have
      M1: "M1 = antijoin_op_r dn proj bufs" and o1e: "o1 = []" by auto
    from Cons.hyps[OF Cons.prems(1) vit s2[unfolded M1]]
    have vo2: "rvalid_outputs (SSA dn\<alpha> dn\<beta> proj) (length (attrs 1)) o2" .
    show ?thesis unfolding OUT TS o1e using vo2 by simp
  qed
qed

section \<open>Input Val-pairs never hit an already-settled point\<close>

lemma rvalid_inputs_InV_disjoint:
  "rvalid_inputs D attrs is \<Longrightarrow> InV k is \<inter> D k = {}"
proof (induct "is" arbitrary: D)
  case Nil then show ?case by simp
next
  case (Cons x xs)
  show ?case
  proof (cases x)
    case (Val k' i v)
    then show ?thesis using Cons by (cases "k = k'") (auto simp: InV_Cons_Val)
  next
    case (Adv k' A)
    then have "rvalid_inputs (D(k' := D k' \<union> A)) attrs xs" using Cons.prems by auto
    then have IH: "InV k xs \<inter> (D(k' := D k' \<union> A)) k = {}" using Cons.hyps by blast
    then show ?thesis unfolding Adv by (cases "k = k'") auto
  next
    case (TS i t)
    then show ?thesis using Cons by auto
  qed
qed

section \<open>The completion capstone: verdict delta\<close>

lemma antijoin_op_r_steps_vd:
  "wf_antijoini_r dn\<alpha> dn\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> dn proj attrs bufs \<Longrightarrow>
   rvalid_inputs dn attrs is \<Longrightarrow> steps (antijoin_op_r dn proj bufs) is = (out, M) \<Longrightarrow>
   {(w, j). routput.Val j w \<in> set out} =
      VVA (ooov\<alpha> \<union> InV 1 is) (ooov\<beta> \<union> InV 2 is) (dn\<beta> \<union> InA 2 is) proj
      - VVA (ooov\<alpha> - InV 1 is) ooov\<beta> dn\<beta> proj"
proof (induct "is" arbitrary: dn\<alpha> dn\<beta> ooov\<alpha> ooov\<beta> dn bufs out M)
  case Nil
  then have "out = []" by simp
  then show ?case by (simp add: VVA_def)
next
  case (Cons x xs)
  obtain o1 M1 where s1: "step (antijoin_op_r dn proj bufs) x = (o1, M1)"
    by (cases "step (antijoin_op_r dn proj bufs) x") auto
  obtain o2 M2 where s2: "steps M1 xs = (o2, M2)" by (cases "steps M1 xs") auto
  have decomp: "steps (antijoin_op_r dn proj bufs) (x # xs) = (o1 @ o2, M2)"
    by (simp only: steps_Cons Let_def prod.case s1 s2)
  have OUT: "out = o1 @ o2" using Cons.prems(3) decomp by simp
  have setout: "{(w, j). routput.Val j w \<in> set out}
      = {(w, j). routput.Val j w \<in> set o1} \<union> {(w, j). routput.Val j w \<in> set o2}"
    unfolding OUT by auto
  have dn1: "dn 1 = dn\<alpha>" and dn2: "dn 2 = dn\<beta>" using Cons.prems(1) unfolding wf_antijoini_r_def by simp_all
  show ?case
  proof (cases x)
    case (Val k i v)
    have notin: "(v, i) \<notin> dn k" and lenv: "length v = length (attrs k)"
      and vit: "rvalid_inputs dn attrs xs" using Cons.prems(2) unfolding Val by auto
    from antijoin_op_r_step_Val[OF Cons.prems(1) notin lenv s1[unfolded Val]] obtain bufs1 where
      M1: "M1 = antijoin_op_r dn proj bufs1" and
      wf1: "wf_antijoini_r dn\<alpha> dn\<beta> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
              (if k = 2 then insert (v, i) ooov\<beta> else ooov\<beta>) \<alpha> \<beta> dn proj attrs bufs1" and
      oute: "o1 = (if k = 1 \<and> (proj v, i) \<in> dn 2 \<and> (proj v, i) \<notin> ooov\<beta> then [routput.Val i v] else [])" by auto
    have v1: "{(w, j). routput.Val j w \<in> set o1}
        = (if k = 1 \<and> (proj v, i) \<in> dn\<beta> \<and> (proj v, i) \<notin> ooov\<beta> then {(v, i)} else {})"
      unfolding oute dn2 by (auto split: if_splits)
    note ih = Cons.hyps[OF wf1 vit s2[unfolded M1]]
    have dj2: "InV 2 xs \<inter> dn\<beta> = {}" using rvalid_inputs_InV_disjoint[OF vit, of 2] dn2 by simp
    show ?thesis
    proof (cases "k = 1")
      case True
      show ?thesis using v1 ih True dj2
        unfolding setout Val VVA_def ANTIJOIN_alt
        by (auto simp: set_eq_iff InV_Cons_Val)
    next
      case False
      then have k2: "k = 2" using not1_2_eq_2 by blast
      then have nv\<beta>: "(v, i) \<notin> dn\<beta>" using notin dn2 by simp
      show ?thesis using v1 ih False k2 nv\<beta>
        unfolding setout Val VVA_def ANTIJOIN_alt
        by (auto simp: set_eq_iff InV_Cons_Val)
    qed
  next
    case (Adv k A)
    have fresh: "A \<inter> dn k = {}" and vit: "rvalid_inputs (dn(k := dn k \<union> A)) attrs xs"
      using Cons.prems(2) unfolding Adv by auto
    from antijoin_op_r_step_Adv[OF Cons.prems(1) fresh s1[unfolded Adv]] obtain bufs1 where
      M1: "M1 = antijoin_op_r (dn(k := dn k \<union> A)) proj bufs1" and
      wf1: "wf_antijoini_r (if k = 1 then dn\<alpha> \<union> A else dn\<alpha>) (if k = 2 then dn\<beta> \<union> A else dn\<beta>)
              ooov\<alpha> ooov\<beta> \<alpha> \<beta> (dn(k := dn k \<union> A)) proj attrs bufs1" and
      v1: "{(w, j). routput.Val j w \<in> set o1} =
             (if k = 2 then {(w, tp) \<in> ooov\<alpha>. (proj w, tp) \<notin> dn\<beta> \<and> (proj w, tp) \<notin> ooov\<beta> \<and> (proj w, tp) \<in> A} else {})" by auto
    note ih = Cons.hyps[OF wf1 vit s2[unfolded M1]]
    show ?thesis
    proof (cases "k = 1")
      case True
      show ?thesis using v1 ih True
        unfolding setout Adv VVA_def ANTIJOIN_alt
        by (auto simp: set_eq_iff InV_Cons_Adv InA_Cons_Adv)
    next
      case False
      then have k2: "k = 2" using not1_2_eq_2 by blast
      then have dj2A: "InV 2 xs \<inter> (dn\<beta> \<union> A) = {}"
        using rvalid_inputs_InV_disjoint[OF vit, of 2] dn2 by simp
      have Adn\<beta>: "A \<inter> dn\<beta> = {}" using fresh dn2 k2 by simp
      show ?thesis using v1 ih k2 dj2A Adn\<beta>
        unfolding setout Adv VVA_def ANTIJOIN_alt
        by (auto simp: set_eq_iff InV_Cons_Adv InA_Cons_Adv)
    qed
  next
    case (TS i t)
    have vit: "rvalid_inputs dn attrs xs" using Cons.prems(2) unfolding TS by auto
    from antijoin_op_r_step_TS[OF Cons.prems(1) s1[unfolded TS]] have
      M1: "M1 = antijoin_op_r dn proj bufs" and o1e: "o1 = []" by auto
    note ih = Cons.hyps[OF Cons.prems(1) vit s2[unfolded M1]]
    show ?thesis using ih unfolding setout TS o1e by simp
  qed
qed

section \<open>The completion capstone\<close>

text \<open>The four conclusions of the batch step, assembled: outputs are valid against the announced
  set, the state evolves to the accumulated done/verdict sets, the emitted verdicts are the exact
  (re-arrival robust) delta of the announced AntiJoin verdict set, and the emitted claims are the
  exact delta of the settled set.\<close>

lemma antijoin_op_r_steps:
  assumes wfi: "wf_antijoini_r dn\<alpha> dn\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> dn proj attrs bufs"
  assumes vi: "rvalid_inputs dn attrs is"
  assumes step: "steps (antijoin_op_r dn proj bufs) is = (out, M)"
  shows "rvalid_outputs (SSA dn\<alpha> dn\<beta> proj) (length (attrs 1)) out \<and>
    (\<exists>dn' bufs'. M = antijoin_op_r dn' proj bufs' \<and>
      wf_antijoini_r (dn\<alpha> \<union> InA 1 is) (dn\<beta> \<union> InA 2 is) (ooov\<alpha> \<union> InV 1 is) (ooov\<beta> \<union> InV 2 is)
        \<alpha> \<beta> dn' proj attrs bufs') \<and>
    {(w, j). routput.Val j w \<in> set out} =
      VVA (ooov\<alpha> \<union> InV 1 is) (ooov\<beta> \<union> InV 2 is) (dn\<beta> \<union> InA 2 is) proj
      - VVA (ooov\<alpha> - InV 1 is) ooov\<beta> dn\<beta> proj \<and>
    rvalid_claims (claims_of out) (SSA dn\<alpha> dn\<beta> proj) (SSA (dn\<alpha> \<union> InA 1 is) (dn\<beta> \<union> InA 2 is) proj)"
  using antijoin_op_r_steps_vo[OF wfi vi step] antijoin_op_r_steps_state[OF wfi vi step]
        antijoin_op_r_steps_vd[OF wfi vi step] antijoin_op_r_steps_claims[OF wfi vi step]
  by blast

end
