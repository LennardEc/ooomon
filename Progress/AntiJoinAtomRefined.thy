theory AntiJoinAtomRefined
  imports AntiJoinRefined
begin

section \<open>The antijoin operator over an atomic guard\<close>

text \<open>The licence at an anti-join admits the derived channel of the negated child: a pair whose
  guard the record already satisfies is settled, whatever the status of the positive side.  In
  general the network cannot take that channel, because a verdict token carries no provenance
  and a compound child's verdict need not be record-backed.  At an ATOMIC guard the ceiling
  lifts: the leaf's verdicts are exactly the record's facts, so every \<open>\<beta>\<close>-verdict that arrives
  IS a record decision, and the operator may claim the full cylinder over the remaining columns
  at that time-point.  This theory is the atomic-guard variant of the anti-join: same verdict
  behaviour, one more claim channel.  The choice between the two operators is a compile-time
  dispatch on the shape of the guard, made in @{text build_r}.\<close>

fun atomic_tra :: "tra \<Rightarrow> bool" where
  "atomic_tra (Pred r ts) = True"
| "atomic_tra _ = False"

section \<open>The escape set\<close>

text \<open>The claims the derived channel licenses: every tuple of the node's arity whose projection
  is a received guard verdict.  One \<open>\<beta>\<close>-verdict contributes a whole slice.\<close>

definition "ESCA v\<beta>s proj n = {(v, i). length (v :: 'a list) = n \<and> (proj v, i) \<in> v\<beta>s}"

lemma ESCA_empty [simp]: "ESCA {} proj n = {}"
  unfolding ESCA_def by simp

lemma ESCA_insert: "ESCA (insert p V) proj n = ESCA V proj n \<union> ESCA {p} proj n"
  unfolding ESCA_def by auto

lemma ESCA_Un: "ESCA (V \<union> W) proj n = ESCA V proj n \<union> ESCA W proj n"
  unfolding ESCA_def by auto

lemma ESCA_mono: "V \<subseteq> W \<Longrightarrow> ESCA V proj n \<subseteq> ESCA W proj n"
  unfolding ESCA_def by auto

lemma ESCA_singleton: "ESCA {(v, i)} proj n = {(u, j). j = i \<and> length u = n \<and> proj u = v}"
  unfolding ESCA_def by auto

lemma ESCA_member: "(u, j) \<in> ESCA V proj n \<longleftrightarrow> length u = n \<and> (proj u, j) \<in> V"
  unfolding ESCA_def by auto

section \<open>The announced set\<close>

text \<open>The plain intersection of the classical anti-join plus the escape cylinder over the guard
  verdicts received so far.\<close>

definition "SSAE dn\<alpha> dn\<beta> v\<beta>s proj n = SSA dn\<alpha> dn\<beta> proj \<union> ESCA v\<beta>s proj n"

lemma SSAE_mono:
  "dn\<alpha> \<subseteq> dn\<alpha>' \<Longrightarrow> dn\<beta> \<subseteq> dn\<beta>' \<Longrightarrow> v\<beta>s \<subseteq> v\<beta>s' \<Longrightarrow>
   SSAE dn\<alpha> dn\<beta> v\<beta>s proj n \<subseteq> SSAE dn\<alpha>' dn\<beta>' v\<beta>s' proj n"
  unfolding SSAE_def SSA_def ESCA_def by auto

section \<open>The operator\<close>

primcorec antijoin_atom_op_r ::
  "nat \<Rightarrow> (2 \<Rightarrow> ('a list \<times> nat) set) \<Rightarrow> ('a list \<Rightarrow> 'a list) \<Rightarrow> ('a list \<times> nat) set
   \<Rightarrow> (2 \<Rightarrow> (tp \<rightharpoonup> 'a list list)) \<Rightarrow> 'a rbinary_operator" where
  "antijoin_atom_op_r n dn proj v\<beta>s bufs = Op (\<lambda>x. case x of
    rinput.Val k i v \<Rightarrow> (if k = 1
      then (if (proj v, i) \<in> v\<beta>s
        then ([], antijoin_atom_op_r n dn proj v\<beta>s bufs)
        else if (proj v, i) \<in> dn 2
          then ([routput.Val i v], antijoin_atom_op_r n dn proj v\<beta>s bufs)
          else ([], antijoin_atom_op_r n dn proj v\<beta>s (add_to_buf 1 i v bufs)))
      else ((if (v, i) \<in> v\<beta>s then [] else [routput.Adv {(u, j). j = i \<and> length u = n \<and> proj u = v}]),
            antijoin_atom_op_r n dn proj (insert (v, i) v\<beta>s)
              (bufs(1 := (bufs 1)(i \<mapsto> [v' \<leftarrow> get_buf_epoch 1 i bufs. proj v' \<noteq> v])))))
   | rinput.Adv k A \<Rightarrow> (if k = 2
       then (concat (map (\<lambda>tp. map (routput.Val tp) [v' \<leftarrow> get_buf_epoch 1 tp bufs. (proj v', tp) \<in> A])
                         (sorted_list_of_set (dom (bufs 1))))
             @ [routput.Adv ({(v, tp). (v, tp) \<in> dn 1 \<and> (proj v, tp) \<in> A} - ESCA v\<beta>s proj n)],
             antijoin_atom_op_r n (dn(k := dn k \<union> A)) proj v\<beta>s
               (bufs(1 := (\<lambda>tp. map_option (filter (\<lambda>v'. (proj v', tp) \<notin> A)) (bufs 1 tp)))))
       else ([routput.Adv ({(v, tp). (v, tp) \<in> A \<and> (proj v, tp) \<in> dn 2} - ESCA v\<beta>s proj n)],
             antijoin_atom_op_r n (dn(k := dn k \<union> A)) proj v\<beta>s bufs))
   | rinput.TS i t \<Rightarrow> ([], antijoin_atom_op_r n dn proj v\<beta>s bufs))"

section \<open>The invariant\<close>

text \<open>As for the general anti-join, minus the second buffer: the guard-verdict log \<open>v\<beta>s\<close> replaces
  it wholesale, since the escape needs the full log and the log answers the refutation test.\<close>

definition "wf_antijoin_atomi_r dn\<alpha> dn\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> n dn proj attrs v\<beta>s bufs \<longleftrightarrow>
  dn (1 :: 2) = dn\<alpha> \<and>
  dn (2 :: 2) = dn\<beta> \<and>
  proj = perm_tuple (fv_tra \<alpha>) (fv_tra \<beta>) \<and>
  attrs (1 :: 2) = fv_tra \<alpha> \<and>
  attrs (2 :: 2) = fv_tra \<beta> \<and>
  FV_tra \<beta> \<subseteq> FV_tra \<alpha> \<and>
  n = length (attrs (1 :: 2)) \<and>
  v\<beta>s = ooov\<beta> \<and>
  (\<forall>(v,_) \<in> ooov\<alpha>. length v = length (attrs 1)) \<and>
  (\<forall>(v,_) \<in> ooov\<beta>. length v = length (attrs 2)) \<and>
  finite (dom (bufs (1 :: 2))) \<and>
  {(v, tp). v \<in> case_option {} set (bufs (1 :: 2) tp)} =
    {(v, tp) \<in> ooov\<alpha>. (proj v, tp) \<notin> dn\<beta> \<and> (proj v, tp) \<notin> ooov\<beta>}"

lemma wf_antijoin_atomi_r_cong_ooov\<alpha>:
  assumes "wf_antijoin_atomi_r dn\<alpha> dn\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> n dn proj attrs v\<beta>s bufs"
  assumes "{(v, tp) \<in> ooov\<alpha>'. (proj v, tp) \<notin> dn\<beta> \<and> (proj v, tp) \<notin> ooov\<beta>} =
           {(v, tp) \<in> ooov\<alpha>. (proj v, tp) \<notin> dn\<beta> \<and> (proj v, tp) \<notin> ooov\<beta>}"
  assumes "\<forall>(v,_) \<in> ooov\<alpha>'. length v = length (attrs 1)"
  shows "wf_antijoin_atomi_r dn\<alpha> dn\<beta> ooov\<alpha>' ooov\<beta> \<alpha> \<beta> n dn proj attrs v\<beta>s bufs"
  using assms unfolding wf_antijoin_atomi_r_def by auto

section \<open>The timestamp step\<close>

lemma antijoin_atom_op_r_step_TS:
  "wf_antijoin_atomi_r dn\<alpha> dn\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> n dn proj attrs v\<beta>s bufs \<Longrightarrow>
   step (antijoin_atom_op_r n dn proj v\<beta>s bufs) (rinput.TS i ts) = (out, M) \<Longrightarrow>
   M = antijoin_atom_op_r n dn proj v\<beta>s bufs \<and>
   wf_antijoin_atomi_r dn\<alpha> dn\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> n dn proj attrs v\<beta>s bufs \<and> out = []"
  unfolding antijoin_atom_op_r.simps rinput.case by blast

section \<open>Invariant preservation\<close>

lemma wf_antijoin_atomi_r_add_buf1:
  assumes wf: "wf_antijoin_atomi_r dn\<alpha> dn\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> n dn proj attrs v\<beta>s bufs"
  assumes nb: "(proj v, i) \<notin> dn\<beta>" and pv: "(proj v, i) \<notin> ooov\<beta>" and lv: "length v = length (attrs 1)"
  shows "wf_antijoin_atomi_r dn\<alpha> dn\<beta> (insert (v, i) ooov\<alpha>) ooov\<beta> \<alpha> \<beta> n dn proj attrs v\<beta>s
           (add_to_buf 1 i v bufs)"
  unfolding wf_antijoin_atomi_r_def
proof (intro conjI)
  show "dn (1::2) = dn\<alpha>" "dn (2::2) = dn\<beta>" "proj = perm_tuple (fv_tra \<alpha>) (fv_tra \<beta>)"
    "attrs 1 = fv_tra \<alpha>" "attrs 2 = fv_tra \<beta>" "FV_tra \<beta> \<subseteq> FV_tra \<alpha>"
    "n = length (attrs (1::2))" "v\<beta>s = ooov\<beta>"
    using wf unfolding wf_antijoin_atomi_r_def by auto
  show "\<forall>(w,_)\<in>insert (v, i) ooov\<alpha>. length w = length (attrs 1)"
    using wf lv unfolding wf_antijoin_atomi_r_def by auto
  show "\<forall>(w,_)\<in>ooov\<beta>. length w = length (attrs 2)" using wf unfolding wf_antijoin_atomi_r_def by auto
  show "finite (dom (add_to_buf 1 i v bufs 1))"
    using wf unfolding wf_antijoin_atomi_r_def by (auto intro: add_to_buf_dom)
  show "{(w, tp). w \<in> case_option {} set (add_to_buf 1 i v bufs 1 tp)} =
        {(w, tp) \<in> insert (v, i) ooov\<alpha>. (proj w, tp) \<notin> dn\<beta> \<and> (proj w, tp) \<notin> ooov\<beta>}"
  proof -
    have b1: "{(w, tp). w \<in> case_option {} set (bufs 1 tp)} =
          {(w, tp) \<in> ooov\<alpha>. (proj w, tp) \<notin> dn\<beta> \<and> (proj w, tp) \<notin> ooov\<beta>}"
      using wf unfolding wf_antijoin_atomi_r_def by simp
    show ?thesis unfolding add_to_buf_set_r b1 using nb pv by auto
  qed
qed

lemma wf_antijoin_atomi_r_val2:
  assumes wf: "wf_antijoin_atomi_r dn\<alpha> dn\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> n dn proj attrs v\<beta>s bufs"
  assumes lv: "length v = length (attrs 2)"
  shows "wf_antijoin_atomi_r dn\<alpha> dn\<beta> ooov\<alpha> (insert (v, i) ooov\<beta>) \<alpha> \<beta> n dn proj attrs
           (insert (v, i) v\<beta>s)
           (bufs(1 := (bufs 1)(i \<mapsto> [v' \<leftarrow> get_buf_epoch 1 i bufs. proj v' \<noteq> v])))"
  (is "wf_antijoin_atomi_r _ _ _ _ _ _ _ _ _ _ _ ?bufs'")
  unfolding wf_antijoin_atomi_r_def
proof (intro conjI)
  show "dn (1::2) = dn\<alpha>" "dn (2::2) = dn\<beta>" "proj = perm_tuple (fv_tra \<alpha>) (fv_tra \<beta>)"
    "attrs 1 = fv_tra \<alpha>" "attrs 2 = fv_tra \<beta>" "FV_tra \<beta> \<subseteq> FV_tra \<alpha>" "n = length (attrs (1::2))"
    using wf unfolding wf_antijoin_atomi_r_def by auto
  show "insert (v, i) v\<beta>s = insert (v, i) ooov\<beta>"
    using wf unfolding wf_antijoin_atomi_r_def by simp
  show "\<forall>(w,_)\<in>ooov\<alpha>. length w = length (attrs 1)" using wf unfolding wf_antijoin_atomi_r_def by auto
  show "\<forall>(w,_)\<in>insert (v, i) ooov\<beta>. length w = length (attrs 2)"
    using wf lv unfolding wf_antijoin_atomi_r_def by auto
  have b1: "\<And>w tp. w \<in> case_option {} set (bufs 1 tp) \<longleftrightarrow>
      (w, tp) \<in> ooov\<alpha> \<and> (proj w, tp) \<notin> dn\<beta> \<and> (proj w, tp) \<notin> ooov\<beta>"
    using wf unfolding wf_antijoin_atomi_r_def by (auto simp: set_eq_iff)
  have dom1: "finite (dom (bufs 1))" using wf unfolding wf_antijoin_atomi_r_def by simp
  show "finite (dom (?bufs' 1))"
    by (rule finite_subset[of _ "insert i (dom (bufs 1))"]) (use dom1 in \<open>auto simp: dom_def\<close>)
  show "{(w, tp). w \<in> case_option {} set (?bufs' 1 tp)} =
        {(w, tp) \<in> ooov\<alpha>. (proj w, tp) \<notin> dn\<beta> \<and> (proj w, tp) \<notin> insert (v, i) ooov\<beta>}"
  proof -
    have contents: "case_option {} set (?bufs' 1 tp) =
        (if tp = i then {w \<in> case_option {} set (bufs 1 i). proj w \<noteq> v}
         else case_option {} set (bufs 1 tp))" for tp
      by (auto simp: get_buf_epoch_def split: option.splits)
    show ?thesis using b1 contents by auto
  qed
qed

lemma wf_antijoin_atomi_r_adv1:
  assumes wf: "wf_antijoin_atomi_r dn\<alpha> dn\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> n dn proj attrs v\<beta>s bufs"
  shows "wf_antijoin_atomi_r (dn\<alpha> \<union> A) dn\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> n (dn(1 := dn 1 \<union> A)) proj attrs v\<beta>s bufs"
  using wf unfolding wf_antijoin_atomi_r_def by auto

lemma wf_antijoin_atomi_r_adv2:
  assumes wf: "wf_antijoin_atomi_r dn\<alpha> dn\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> n dn proj attrs v\<beta>s bufs"
  shows "wf_antijoin_atomi_r dn\<alpha> (dn\<beta> \<union> A) ooov\<alpha> ooov\<beta> \<alpha> \<beta> n (dn(2 := dn 2 \<union> A)) proj attrs v\<beta>s
           (bufs(1 := (\<lambda>tp. map_option (filter (\<lambda>v'. (proj v', tp) \<notin> A)) (bufs 1 tp))))"
  (is "wf_antijoin_atomi_r _ _ _ _ _ _ _ ?dn' _ _ _ ?bufs'")
  unfolding wf_antijoin_atomi_r_def
proof (intro conjI)
  have dn2: "dn 2 = dn\<beta>" using wf unfolding wf_antijoin_atomi_r_def by simp
  show "?dn' (1::2) = dn\<alpha>" "?dn' (2::2) = dn\<beta> \<union> A" using wf dn2 unfolding wf_antijoin_atomi_r_def by auto
  show "proj = perm_tuple (fv_tra \<alpha>) (fv_tra \<beta>)" "attrs 1 = fv_tra \<alpha>" "attrs 2 = fv_tra \<beta>"
    "FV_tra \<beta> \<subseteq> FV_tra \<alpha>" "n = length (attrs (1::2))" "v\<beta>s = ooov\<beta>"
    "\<forall>(w,_)\<in>ooov\<alpha>. length w = length (attrs 1)" "\<forall>(w,_)\<in>ooov\<beta>. length w = length (attrs 2)"
    using wf unfolding wf_antijoin_atomi_r_def by auto
  show "finite (dom (?bufs' 1))"
  proof -
    have "dom (?bufs' 1) \<subseteq> dom (bufs 1)" by (auto simp: dom_def)
    thus ?thesis using wf unfolding wf_antijoin_atomi_r_def by (auto elim: finite_subset)
  qed
  show "{(w, tp). w \<in> case_option {} set (?bufs' 1 tp)} =
        {(w, tp) \<in> ooov\<alpha>. (proj w, tp) \<notin> dn\<beta> \<union> A \<and> (proj w, tp) \<notin> ooov\<beta>}"
  proof -
    have b1: "\<And>w tp. w \<in> case_option {} set (bufs 1 tp) \<longleftrightarrow>
        (w, tp) \<in> ooov\<alpha> \<and> (proj w, tp) \<notin> dn\<beta> \<and> (proj w, tp) \<notin> ooov\<beta>"
      using wf unfolding wf_antijoin_atomi_r_def by (auto simp: set_eq_iff)
    have contents: "\<And>w tp. w \<in> case_option {} set (?bufs' 1 tp) \<longleftrightarrow>
        w \<in> case_option {} set (bufs 1 tp) \<and> (proj w, tp) \<notin> A"
      by (auto split: option.splits)
    show ?thesis using b1 contents by auto
  qed
qed

section \<open>The verdict step\<close>

lemma antijoin_atom_op_r_step_Val:
  assumes wfi: "wf_antijoin_atomi_r dn\<alpha> dn\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> n dn proj attrs v\<beta>s bufs"
  assumes notin: "(v, i) \<notin> dn k"
  assumes len_v: "length v = length (attrs k)"
  assumes step: "step (antijoin_atom_op_r n dn proj v\<beta>s bufs) (rinput.Val k i v) = (out, M)"
  shows "\<exists>bufs'. M = antijoin_atom_op_r n dn proj (if k = 2 then insert (v, i) ooov\<beta> else ooov\<beta>) bufs' \<and>
     wf_antijoin_atomi_r dn\<alpha> dn\<beta> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
       (if k = 2 then insert (v, i) ooov\<beta> else ooov\<beta>) \<alpha> \<beta> n dn proj attrs
       (if k = 2 then insert (v, i) ooov\<beta> else ooov\<beta>) bufs' \<and>
     rvalid_outputs (SSAE dn\<alpha> dn\<beta> ooov\<beta> proj n) (length (attrs 1)) out \<and>
     {(w, j). routput.Val j w \<in> set out} =
       (if k = 1 \<and> (proj v, i) \<in> dn\<beta> \<and> (proj v, i) \<notin> ooov\<beta> then {(v, i)} else {}) \<and>
     claims_of out = (if k = 2 \<and> (v, i) \<notin> ooov\<beta> then ESCA {(v, i)} proj n else {})"
proof -
  have dn1: "dn 1 = dn\<alpha>" and dn2: "dn 2 = dn\<beta>" and vb: "v\<beta>s = ooov\<beta>"
    using wfi unfolding wf_antijoin_atomi_r_def by simp_all
  have len\<alpha>: "\<forall>(w,_) \<in> ooov\<alpha>. length w = length (attrs 1)"
    using wfi unfolding wf_antijoin_atomi_r_def by auto
  have step': "(if k = 1
      then (if (proj v, i) \<in> v\<beta>s
        then ([], antijoin_atom_op_r n dn proj v\<beta>s bufs)
        else if (proj v, i) \<in> dn 2
          then ([routput.Val i v], antijoin_atom_op_r n dn proj v\<beta>s bufs)
          else ([], antijoin_atom_op_r n dn proj v\<beta>s (add_to_buf 1 i v bufs)))
      else ((if (v, i) \<in> v\<beta>s then [] else [routput.Adv {(u, j). j = i \<and> length u = n \<and> proj u = v}]),
            antijoin_atom_op_r n dn proj (insert (v, i) v\<beta>s)
              (bufs(1 := (bufs 1)(i \<mapsto> [v' \<leftarrow> get_buf_epoch 1 i bufs. proj v' \<noteq> v]))))) = (out, M)"
    using step unfolding antijoin_atom_op_r.simps rinput.case by simp
  show ?thesis
  proof (cases "k = 1")
    case k1: True
    have na: "(v, i) \<notin> dn\<alpha>" using notin dn1 k1 by simp
    consider (refuted) "(proj v, i) \<in> ooov\<beta>"
      | (verdict) "(proj v, i) \<notin> ooov\<beta>" "(proj v, i) \<in> dn\<beta>"
      | (buffer) "(proj v, i) \<notin> ooov\<beta>" "(proj v, i) \<notin> dn\<beta>"
      by blast
    then show ?thesis
    proof cases
      case refuted
      have M_eq: "M = antijoin_atom_op_r n dn proj v\<beta>s bufs" and out_eq: "out = []"
        using step' k1 refuted vb by (auto split: if_splits)
      have wf': "wf_antijoin_atomi_r dn\<alpha> dn\<beta> (insert (v, i) ooov\<alpha>) ooov\<beta> \<alpha> \<beta> n dn proj attrs v\<beta>s bufs"
      proof (rule wf_antijoin_atomi_r_cong_ooov\<alpha>[OF wfi])
        show "{(w, tp) \<in> insert (v, i) ooov\<alpha>. (proj w, tp) \<notin> dn\<beta> \<and> (proj w, tp) \<notin> ooov\<beta>} =
              {(w, tp) \<in> ooov\<alpha>. (proj w, tp) \<notin> dn\<beta> \<and> (proj w, tp) \<notin> ooov\<beta>}"
          using refuted by auto
        show "\<forall>(w,_) \<in> insert (v, i) ooov\<alpha>. length w = length (attrs 1)" using len\<alpha> len_v k1 by auto
      qed
      show ?thesis
        by (intro exI[of _ bufs] conjI)
           (use M_eq vb wf' k1 out_eq refuted in auto)
    next
      case verdict
      have M_eq: "M = antijoin_atom_op_r n dn proj v\<beta>s bufs" and out_eq: "out = [routput.Val i v]"
        using step' k1 verdict vb dn2 by (auto split: if_splits)
      have wf': "wf_antijoin_atomi_r dn\<alpha> dn\<beta> (insert (v, i) ooov\<alpha>) ooov\<beta> \<alpha> \<beta> n dn proj attrs v\<beta>s bufs"
      proof (rule wf_antijoin_atomi_r_cong_ooov\<alpha>[OF wfi])
        show "{(w, tp) \<in> insert (v, i) ooov\<alpha>. (proj w, tp) \<notin> dn\<beta> \<and> (proj w, tp) \<notin> ooov\<beta>} =
              {(w, tp) \<in> ooov\<alpha>. (proj w, tp) \<notin> dn\<beta> \<and> (proj w, tp) \<notin> ooov\<beta>}"
          using verdict by auto
        show "\<forall>(w,_) \<in> insert (v, i) ooov\<alpha>. length w = length (attrs 1)" using len\<alpha> len_v k1 by auto
      qed
      have fresh: "(v, i) \<notin> SSAE dn\<alpha> dn\<beta> ooov\<beta> proj n"
        using na verdict unfolding SSAE_def SSA_def ESCA_def by auto
      have vo: "rvalid_outputs (SSAE dn\<alpha> dn\<beta> ooov\<beta> proj n) (length (attrs 1)) out"
        unfolding out_eq using fresh len_v k1 by simp
      show ?thesis
        by (intro exI[of _ bufs] conjI)
           (use M_eq vb wf' k1 out_eq vo verdict in auto)
    next
      case buffer
      have M_eq: "M = antijoin_atom_op_r n dn proj v\<beta>s (add_to_buf 1 i v bufs)"
        and out_eq: "out = []"
        using step' k1 buffer vb dn2 by (auto split: if_splits)
      have wf': "wf_antijoin_atomi_r dn\<alpha> dn\<beta> (insert (v, i) ooov\<alpha>) ooov\<beta> \<alpha> \<beta> n dn proj attrs v\<beta>s
                   (add_to_buf 1 i v bufs)"
        by (rule wf_antijoin_atomi_r_add_buf1[OF wfi buffer(2) buffer(1)]) (use len_v k1 in simp)
      show ?thesis
        by (intro exI[of _ "add_to_buf 1 i v bufs"] conjI)
           (use M_eq vb wf' k1 out_eq buffer in auto)
    qed
  next
    case False
    have k2: "k = 2" using False not1_2_eq_2 by blast
    have nb: "(v, i) \<notin> dn\<beta>" using notin dn2 k2 by simp
    have len2: "length v = length (attrs 2)" using len_v k2 by simp
    define bf where "bf = bufs(1 := (bufs 1)(i \<mapsto> [v' \<leftarrow> get_buf_epoch 1 i bufs. proj v' \<noteq> v]))"
    have M_eq: "M = antijoin_atom_op_r n dn proj (insert (v, i) v\<beta>s) bf"
      and out_eq: "out = (if (v, i) \<in> ooov\<beta> then []
                          else [routput.Adv {(u, j). j = i \<and> length u = n \<and> proj u = v}])"
      using step' False vb unfolding bf_def by (auto split: if_splits)
    have wf': "wf_antijoin_atomi_r dn\<alpha> dn\<beta> ooov\<alpha> (insert (v, i) ooov\<beta>) \<alpha> \<beta> n dn proj attrs
                 (insert (v, i) v\<beta>s) bf"
      unfolding bf_def using wf_antijoin_atomi_r_val2[OF wfi len2] vb by simp
    have Meq': "M = antijoin_atom_op_r n dn proj (insert (v, i) ooov\<beta>) bf"
      using M_eq vb by simp
    show ?thesis
    proof (cases "(v, i) \<in> ooov\<beta>")
      case True
      have out_eq': "out = []" using out_eq True by simp
      show ?thesis
        by (intro exI[of _ bf] conjI)
           (use Meq' wf' vb k2 out_eq' True in auto)
    next
      case fresh_v: False
      have out_eq': "out = [routput.Adv {(u, j). j = i \<and> length u = n \<and> proj u = v}]"
        using out_eq fresh_v by simp
      have cyl: "{(u, j). j = i \<and> length u = n \<and> proj u = v} = ESCA {(v, i)} proj n"
        by (simp add: ESCA_singleton)
      have disj: "ESCA {(v, i)} proj n \<inter> SSAE dn\<alpha> dn\<beta> ooov\<beta> proj n = {}"
        using nb fresh_v unfolding ESCA_def SSAE_def SSA_def by auto
      have vo: "rvalid_outputs (SSAE dn\<alpha> dn\<beta> ooov\<beta> proj n) (length (attrs 1)) out"
        unfolding out_eq' cyl using disj by simp
      have cl: "claims_of out = ESCA {(v, i)} proj n"
        unfolding out_eq' cyl by simp
      show ?thesis
        by (intro exI[of _ bf] conjI)
           (use Meq' wf' vb k2 out_eq' cyl cl vo fresh_v in auto)
    qed
  qed
qed

section \<open>The completion step\<close>

lemma antijoin_atom_op_r_step_Adv:
  assumes wfi: "wf_antijoin_atomi_r dn\<alpha> dn\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> n dn proj attrs v\<beta>s bufs"
  assumes Afresh: "A \<inter> dn k = {}"
  assumes step: "step (antijoin_atom_op_r n dn proj v\<beta>s bufs) (rinput.Adv k A) = (out, M)"
  shows "\<exists>bufs'. M = antijoin_atom_op_r n (dn(k := dn k \<union> A)) proj v\<beta>s bufs' \<and>
     wf_antijoin_atomi_r (if k = 1 then dn\<alpha> \<union> A else dn\<alpha>) (if k = 2 then dn\<beta> \<union> A else dn\<beta>)
       ooov\<alpha> ooov\<beta> \<alpha> \<beta> n (dn(k := dn k \<union> A)) proj attrs v\<beta>s bufs' \<and>
     rvalid_outputs (SSAE dn\<alpha> dn\<beta> ooov\<beta> proj n) (length (attrs 1)) out \<and>
     {(w, j). routput.Val j w \<in> set out} =
        (if k = 2 then {(w, tp) \<in> ooov\<alpha>. (proj w, tp) \<notin> dn\<beta> \<and> (proj w, tp) \<notin> ooov\<beta> \<and> (proj w, tp) \<in> A} else {}) \<and>
     claims_of out =
        (if k = 2 then {(w, tp). (w, tp) \<in> dn\<alpha> \<and> (proj w, tp) \<in> A} - ESCA ooov\<beta> proj n
         else {(w, tp). (w, tp) \<in> A \<and> (proj w, tp) \<in> dn\<beta>} - ESCA ooov\<beta> proj n)"
proof -
  have dn1: "dn 1 = dn\<alpha>" and dn2: "dn 2 = dn\<beta>" and vb: "v\<beta>s = ooov\<beta>"
    using wfi unfolding wf_antijoin_atomi_r_def by simp_all
  have b1: "\<And>w tp. w \<in> case_option {} set (bufs 1 tp) \<longleftrightarrow>
      (w, tp) \<in> ooov\<alpha> \<and> (proj w, tp) \<notin> dn\<beta> \<and> (proj w, tp) \<notin> ooov\<beta>"
    using wfi unfolding wf_antijoin_atomi_r_def by (auto simp: set_eq_iff)
  have len\<alpha>: "\<And>w j. (w, j) \<in> ooov\<alpha> \<Longrightarrow> length w = length (attrs 1)"
    using wfi unfolding wf_antijoin_atomi_r_def by auto
  have fin1: "finite (dom (bufs 1))" using wfi unfolding wf_antijoin_atomi_r_def by simp
  have step': "(if k = 2
       then (concat (map (\<lambda>tp. map (routput.Val tp) [v' \<leftarrow> get_buf_epoch 1 tp bufs. (proj v', tp) \<in> A])
                         (sorted_list_of_set (dom (bufs 1))))
             @ [routput.Adv ({(v, tp). (v, tp) \<in> dn 1 \<and> (proj v, tp) \<in> A} - ESCA v\<beta>s proj n)],
             antijoin_atom_op_r n (dn(k := dn k \<union> A)) proj v\<beta>s
               (bufs(1 := (\<lambda>tp. map_option (filter (\<lambda>v'. (proj v', tp) \<notin> A)) (bufs 1 tp)))))
       else ([routput.Adv ({(v, tp). (v, tp) \<in> A \<and> (proj v, tp) \<in> dn 2} - ESCA v\<beta>s proj n)],
             antijoin_atom_op_r n (dn(k := dn k \<union> A)) proj v\<beta>s bufs)) = (out, M)"
    using step unfolding antijoin_atom_op_r.simps rinput.case by simp
  show ?thesis
  proof (cases "k = 2")
    case True
    define bf where "bf = bufs(1 := (\<lambda>tp. map_option (filter (\<lambda>v'. (proj v', tp) \<notin> A)) (bufs 1 tp)))"
    define fl where "fl = concat (map (\<lambda>tp. map (routput.Val tp) [v' \<leftarrow> get_buf_epoch 1 tp bufs. (proj v', tp) \<in> A])
                         (sorted_list_of_set (dom (bufs 1))))"
    define Bc where "Bc = {(v, tp). (v, tp) \<in> dn 1 \<and> (proj v, tp) \<in> A} - ESCA v\<beta>s proj n"
    from step' True have red: "(fl @ [routput.Adv Bc], antijoin_atom_op_r n (dn(k := dn k \<union> A)) proj v\<beta>s bf) = (out, M)"
      unfolding fl_def bf_def Bc_def by simp
    have out_eq: "out = fl @ [routput.Adv Bc]" using red by simp
    have M_eq: "M = antijoin_atom_op_r n (dn(k := dn k \<union> A)) proj v\<beta>s bf" using red by simp
    have wf': "wf_antijoin_atomi_r dn\<alpha> (dn\<beta> \<union> A) ooov\<alpha> ooov\<beta> \<alpha> \<beta> n (dn(2 := dn 2 \<union> A)) proj attrs v\<beta>s bf"
      unfolding bf_def by (rule wf_antijoin_atomi_r_adv2[OF wfi])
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
    have flval: "\<forall>x \<in> set fl. \<exists>j w. x = routput.Val j w \<and>
        (w, j) \<notin> SSAE dn\<alpha> dn\<beta> ooov\<beta> proj n \<and> length w = length (attrs 1)"
    proof
      fix x assume xin: "x \<in> set fl"
      then obtain j w where xj: "x = routput.Val j w" using flallval by blast
      then have "(w, j) \<in> {(w, j). routput.Val j w \<in> set fl}" using xin by simp
      then have wj: "(w, j) \<in> ooov\<alpha>" "(proj w, j) \<notin> dn\<beta>" "(proj w, j) \<notin> ooov\<beta>" using flset by auto
      have "(w, j) \<notin> SSAE dn\<alpha> dn\<beta> ooov\<beta> proj n"
        using wj(2,3) by (auto simp: SSAE_def SSA_def ESCA_def)
      then show "\<exists>j w. x = routput.Val j w \<and> (w, j) \<notin> SSAE dn\<alpha> dn\<beta> ooov\<beta> proj n \<and> length w = length (attrs 1)"
        using xj wj(1) len\<alpha> by blast
    qed
    have advfresh: "Bc \<inter> SSAE dn\<alpha> dn\<beta> ooov\<beta> proj n = {}"
      using Afresh True dn2 vb unfolding Bc_def SSAE_def SSA_def ESCA_def by auto
    have vo: "rvalid_outputs (SSAE dn\<alpha> dn\<beta> ooov\<beta> proj n) (length (attrs 1)) out"
      unfolding out_eq rvalid_outputs_append_iff
    proof (intro conjI)
      show "rvalid_outputs (SSAE dn\<alpha> dn\<beta> ooov\<beta> proj n) (length (attrs 1)) fl"
        by (rule rvalid_outputs_all_Val_gen[OF flval])
      have rD: "rout_D (SSAE dn\<alpha> dn\<beta> ooov\<beta> proj n) fl = SSAE dn\<alpha> dn\<beta> ooov\<beta> proj n"
        using flnoclaim by (simp add: rout_D_conv)
      show "rvalid_outputs (rout_D (SSAE dn\<alpha> dn\<beta> ooov\<beta> proj n) fl) (length (attrs 1)) [routput.Adv Bc]"
        unfolding rD using advfresh by simp
    qed
    show ?thesis
    proof (intro exI[of _ bf] conjI)
      show "M = antijoin_atom_op_r n (dn(k := dn k \<union> A)) proj v\<beta>s bf" by (rule M_eq)
      show "wf_antijoin_atomi_r (if k = 1 then dn\<alpha> \<union> A else dn\<alpha>) (if k = 2 then dn\<beta> \<union> A else dn\<beta>)
              ooov\<alpha> ooov\<beta> \<alpha> \<beta> n (dn(k := dn k \<union> A)) proj attrs v\<beta>s bf"
        using wf' True by simp
      show "rvalid_outputs (SSAE dn\<alpha> dn\<beta> ooov\<beta> proj n) (length (attrs 1)) out" by (rule vo)
      show "{(w, j). routput.Val j w \<in> set out} =
          (if k = 2 then {(w, tp) \<in> ooov\<alpha>. (proj w, tp) \<notin> dn\<beta> \<and> (proj w, tp) \<notin> ooov\<beta> \<and> (proj w, tp) \<in> A} else {})"
        unfolding out_eq using flset True by auto
      show "claims_of out =
          (if k = 2 then {(w, tp). (w, tp) \<in> dn\<alpha> \<and> (proj w, tp) \<in> A} - ESCA ooov\<beta> proj n
           else {(w, tp). (w, tp) \<in> A \<and> (proj w, tp) \<in> dn\<beta>} - ESCA ooov\<beta> proj n)"
        unfolding out_eq claims_of_append flnoclaim using True dn1 vb by (simp add: Bc_def)
    qed
  next
    case False
    have k1: "k = 1" using False not1_2_eq_2 by blast
    define Bc where "Bc = {(v, tp). (v, tp) \<in> A \<and> (proj v, tp) \<in> dn 2} - ESCA v\<beta>s proj n"
    from step' False have red: "([routput.Adv Bc], antijoin_atom_op_r n (dn(k := dn k \<union> A)) proj v\<beta>s bufs) = (out, M)"
      unfolding Bc_def by simp
    have out_eq: "out = [routput.Adv Bc]" using red by simp
    have M_eq: "M = antijoin_atom_op_r n (dn(k := dn k \<union> A)) proj v\<beta>s bufs" using red by simp
    have wf': "wf_antijoin_atomi_r (dn\<alpha> \<union> A) dn\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> n (dn(1 := dn 1 \<union> A)) proj attrs v\<beta>s bufs"
      by (rule wf_antijoin_atomi_r_adv1[OF wfi])
    have advfresh: "Bc \<inter> SSAE dn\<alpha> dn\<beta> ooov\<beta> proj n = {}"
      using Afresh k1 dn1 vb unfolding Bc_def SSAE_def SSA_def ESCA_def by auto
    have vo: "rvalid_outputs (SSAE dn\<alpha> dn\<beta> ooov\<beta> proj n) (length (attrs 1)) out"
      unfolding out_eq using advfresh by simp
    show ?thesis
    proof (intro exI[of _ bufs] conjI)
      show "M = antijoin_atom_op_r n (dn(k := dn k \<union> A)) proj v\<beta>s bufs" by (rule M_eq)
      show "wf_antijoin_atomi_r (if k = 1 then dn\<alpha> \<union> A else dn\<alpha>) (if k = 2 then dn\<beta> \<union> A else dn\<beta>)
              ooov\<alpha> ooov\<beta> \<alpha> \<beta> n (dn(k := dn k \<union> A)) proj attrs v\<beta>s bufs"
        using wf' k1 by simp
      show "rvalid_outputs (SSAE dn\<alpha> dn\<beta> ooov\<beta> proj n) (length (attrs 1)) out" by (rule vo)
      show "{(w, j). routput.Val j w \<in> set out} =
          (if k = 2 then {(w, tp) \<in> ooov\<alpha>. (proj w, tp) \<notin> dn\<beta> \<and> (proj w, tp) \<notin> ooov\<beta> \<and> (proj w, tp) \<in> A} else {})"
        unfolding out_eq using False by simp
      show "claims_of out =
          (if k = 2 then {(w, tp). (w, tp) \<in> dn\<alpha> \<and> (proj w, tp) \<in> A} - ESCA ooov\<beta> proj n
           else {(w, tp). (w, tp) \<in> A \<and> (proj w, tp) \<in> dn\<beta>} - ESCA ooov\<beta> proj n)"
        unfolding out_eq using False dn2 vb by (simp add: Bc_def)
    qed
  qed
qed

section \<open>The completion capstone: state evolution\<close>

lemma antijoin_atom_op_r_steps_state:
  "wf_antijoin_atomi_r dn\<alpha> dn\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> n dn proj attrs v\<beta>s bufs \<Longrightarrow>
   rvalid_inputs dn attrs is \<Longrightarrow> steps (antijoin_atom_op_r n dn proj v\<beta>s bufs) is = (out, M) \<Longrightarrow>
   \<exists>dn' v\<beta>s' bufs'. M = antijoin_atom_op_r n dn' proj v\<beta>s' bufs' \<and>
      wf_antijoin_atomi_r (dn\<alpha> \<union> InA 1 is) (dn\<beta> \<union> InA 2 is) (ooov\<alpha> \<union> InV 1 is) (ooov\<beta> \<union> InV 2 is)
        \<alpha> \<beta> n dn' proj attrs v\<beta>s' bufs'"
proof (induct "is" arbitrary: dn\<alpha> dn\<beta> ooov\<alpha> ooov\<beta> dn v\<beta>s bufs out M)
  case Nil
  then have "M = antijoin_atom_op_r n dn proj v\<beta>s bufs" by simp
  then show ?case using Nil.prems(1) by (intro exI[of _ dn] exI[of _ v\<beta>s] exI[of _ bufs]) simp
next
  case (Cons x xs)
  obtain o1 M1 where s1: "step (antijoin_atom_op_r n dn proj v\<beta>s bufs) x = (o1, M1)"
    by (cases "step (antijoin_atom_op_r n dn proj v\<beta>s bufs) x") auto
  obtain o2 M2 where s2: "steps M1 xs = (o2, M2)" by (cases "steps M1 xs") auto
  have decomp: "steps (antijoin_atom_op_r n dn proj v\<beta>s bufs) (x # xs) = (o1 @ o2, M2)"
    by (simp only: steps_Cons Let_def prod.case s1 s2)
  have MM: "M = M2" using Cons.prems(3) decomp by simp
  show ?case
  proof (cases x)
    case (Val k i v)
    have notin: "(v, i) \<notin> dn k" and lenv: "length v = length (attrs k)"
      and vit: "rvalid_inputs dn attrs xs" using Cons.prems(2) unfolding Val by auto
    from antijoin_atom_op_r_step_Val[OF Cons.prems(1) notin lenv s1[unfolded Val]] obtain bufs1 where
      M1: "M1 = antijoin_atom_op_r n dn proj (if k = 2 then insert (v, i) ooov\<beta> else ooov\<beta>) bufs1" and
      wf1: "wf_antijoin_atomi_r dn\<alpha> dn\<beta> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
              (if k = 2 then insert (v, i) ooov\<beta> else ooov\<beta>) \<alpha> \<beta> n dn proj attrs
              (if k = 2 then insert (v, i) ooov\<beta> else ooov\<beta>) bufs1" by auto
    from Cons.hyps[OF wf1 vit s2[unfolded M1]] obtain dn' v\<beta>s' bufs' where
      IH: "M2 = antijoin_atom_op_r n dn' proj v\<beta>s' bufs'"
      "wf_antijoin_atomi_r (dn\<alpha> \<union> InA 1 xs) (dn\<beta> \<union> InA 2 xs)
         ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> InV 1 xs)
         ((if k = 2 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> InV 2 xs) \<alpha> \<beta> n dn' proj attrs v\<beta>s' bufs'" by auto
    have sets: "(if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> InV 1 xs = ooov\<alpha> \<union> InV 1 (x # xs)"
      "(if k = 2 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> InV 2 xs = ooov\<beta> \<union> InV 2 (x # xs)"
      "dn\<alpha> \<union> InA 1 xs = dn\<alpha> \<union> InA 1 (x # xs)" "dn\<beta> \<union> InA 2 xs = dn\<beta> \<union> InA 2 (x # xs)"
      unfolding Val by (auto simp: InV_Cons_Val)
    show ?thesis using IH unfolding MM sets
      by (intro exI[of _ dn'] exI[of _ v\<beta>s'] exI[of _ bufs']) simp
  next
    case (Adv k A)
    have fresh: "A \<inter> dn k = {}" and vit: "rvalid_inputs (dn(k := dn k \<union> A)) attrs xs"
      using Cons.prems(2) unfolding Adv by auto
    from antijoin_atom_op_r_step_Adv[OF Cons.prems(1) fresh s1[unfolded Adv]] obtain bufs1 where
      M1: "M1 = antijoin_atom_op_r n (dn(k := dn k \<union> A)) proj v\<beta>s bufs1" and
      wf1: "wf_antijoin_atomi_r (if k = 1 then dn\<alpha> \<union> A else dn\<alpha>) (if k = 2 then dn\<beta> \<union> A else dn\<beta>)
              ooov\<alpha> ooov\<beta> \<alpha> \<beta> n (dn(k := dn k \<union> A)) proj attrs v\<beta>s bufs1" by auto
    from Cons.hyps[OF wf1 vit s2[unfolded M1]] obtain dn' v\<beta>s' bufs' where
      IH: "M2 = antijoin_atom_op_r n dn' proj v\<beta>s' bufs'"
      "wf_antijoin_atomi_r ((if k = 1 then dn\<alpha> \<union> A else dn\<alpha>) \<union> InA 1 xs)
         ((if k = 2 then dn\<beta> \<union> A else dn\<beta>) \<union> InA 2 xs) (ooov\<alpha> \<union> InV 1 xs) (ooov\<beta> \<union> InV 2 xs)
         \<alpha> \<beta> n dn' proj attrs v\<beta>s' bufs'" by auto
    have sets: "(if k = 1 then dn\<alpha> \<union> A else dn\<alpha>) \<union> InA 1 xs = dn\<alpha> \<union> InA 1 (x # xs)"
      "(if k = 2 then dn\<beta> \<union> A else dn\<beta>) \<union> InA 2 xs = dn\<beta> \<union> InA 2 (x # xs)"
      "ooov\<alpha> \<union> InV 1 xs = ooov\<alpha> \<union> InV 1 (x # xs)" "ooov\<beta> \<union> InV 2 xs = ooov\<beta> \<union> InV 2 (x # xs)"
      unfolding Adv by (auto simp: InA_Cons_Adv)
    show ?thesis using IH unfolding MM sets
      by (intro exI[of _ dn'] exI[of _ v\<beta>s'] exI[of _ bufs']) simp
  next
    case (TS i t)
    have vit: "rvalid_inputs dn attrs xs" using Cons.prems(2) unfolding TS by auto
    from antijoin_atom_op_r_step_TS[OF Cons.prems(1) s1[unfolded TS]] have
      M1: "M1 = antijoin_atom_op_r n dn proj v\<beta>s bufs" by auto
    from Cons.hyps[OF Cons.prems(1) vit s2[unfolded M1]] obtain dn' v\<beta>s' bufs' where
      IH: "M2 = antijoin_atom_op_r n dn' proj v\<beta>s' bufs'"
      "wf_antijoin_atomi_r (dn\<alpha> \<union> InA 1 xs) (dn\<beta> \<union> InA 2 xs) (ooov\<alpha> \<union> InV 1 xs) (ooov\<beta> \<union> InV 2 xs)
         \<alpha> \<beta> n dn' proj attrs v\<beta>s' bufs'" by auto
    show ?thesis using IH unfolding MM TS
      by (intro exI[of _ dn'] exI[of _ v\<beta>s'] exI[of _ bufs']) simp
  qed
qed

section \<open>The completion capstone: claim delta\<close>

lemma antijoin_atom_op_r_steps_claims:
  "wf_antijoin_atomi_r dn\<alpha> dn\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> n dn proj attrs v\<beta>s bufs \<Longrightarrow>
   rvalid_inputs dn attrs is \<Longrightarrow> steps (antijoin_atom_op_r n dn proj v\<beta>s bufs) is = (out, M) \<Longrightarrow>
   rvalid_claims (claims_of out) (SSAE dn\<alpha> dn\<beta> ooov\<beta> proj n)
     (SSAE (dn\<alpha> \<union> InA 1 is) (dn\<beta> \<union> InA 2 is) (ooov\<beta> \<union> InV 2 is) proj n)"
proof (induct "is" arbitrary: dn\<alpha> dn\<beta> ooov\<alpha> ooov\<beta> dn v\<beta>s bufs out M)
  case Nil
  then have "out = []" by simp
  then show ?case by (simp add: rvalid_claims_empty)
next
  case (Cons x xs)
  obtain o1 M1 where s1: "step (antijoin_atom_op_r n dn proj v\<beta>s bufs) x = (o1, M1)"
    by (cases "step (antijoin_atom_op_r n dn proj v\<beta>s bufs) x") auto
  obtain o2 M2 where s2: "steps M1 xs = (o2, M2)" by (cases "steps M1 xs") auto
  have decomp: "steps (antijoin_atom_op_r n dn proj v\<beta>s bufs) (x # xs) = (o1 @ o2, M2)"
    by (simp only: steps_Cons Let_def prod.case s1 s2)
  have OUT: "out = o1 @ o2" using Cons.prems(3) decomp by simp
  have dn1: "dn 1 = dn\<alpha>" and dn2: "dn 2 = dn\<beta>"
    using Cons.prems(1) unfolding wf_antijoin_atomi_r_def by simp_all
  show ?case
  proof (cases x)
    case (Val k i v)
    have notin: "(v, i) \<notin> dn k" and lenv: "length v = length (attrs k)"
      and vit: "rvalid_inputs dn attrs xs" using Cons.prems(2) unfolding Val by auto
    from antijoin_atom_op_r_step_Val[OF Cons.prems(1) notin lenv s1[unfolded Val]] obtain bufs1 where
      M1: "M1 = antijoin_atom_op_r n dn proj (if k = 2 then insert (v, i) ooov\<beta> else ooov\<beta>) bufs1" and
      wf1: "wf_antijoin_atomi_r dn\<alpha> dn\<beta> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
              (if k = 2 then insert (v, i) ooov\<beta> else ooov\<beta>) \<alpha> \<beta> n dn proj attrs
              (if k = 2 then insert (v, i) ooov\<beta> else ooov\<beta>) bufs1" and
      cl1: "claims_of o1 = (if k = 2 \<and> (v, i) \<notin> ooov\<beta> then ESCA {(v, i)} proj n else {})" by auto
    have psc: "rvalid_claims (claims_of o1) (SSAE dn\<alpha> dn\<beta> ooov\<beta> proj n)
                 (SSAE dn\<alpha> dn\<beta> (if k = 2 then insert (v, i) ooov\<beta> else ooov\<beta>) proj n)"
    proof (cases "k = 2 \<and> (v, i) \<notin> ooov\<beta>")
      case True
      have nb: "(v, i) \<notin> dn\<beta>" using notin dn2 True by simp
      have "SSAE dn\<alpha> dn\<beta> (insert (v, i) ooov\<beta>) proj n
          = SSAE dn\<alpha> dn\<beta> ooov\<beta> proj n \<union> ESCA {(v, i)} proj n"
        unfolding SSAE_def ESCA_def by auto
      moreover have "ESCA {(v, i)} proj n \<inter> SSAE dn\<alpha> dn\<beta> ooov\<beta> proj n = {}"
        using nb True unfolding ESCA_def SSAE_def SSA_def by auto
      ultimately show ?thesis using True unfolding cl1 rvalid_claims_def by auto
    next
      case False
      then have "(if k = 2 then insert (v, i) ooov\<beta> else ooov\<beta>) = ooov\<beta>"
        by (cases "k = 2") (auto simp: insert_absorb)
      then show ?thesis using False unfolding cl1 rvalid_claims_def by auto
    qed
    from Cons.hyps[OF wf1 vit s2[unfolded M1]]
    have IH: "rvalid_claims (claims_of o2)
                (SSAE dn\<alpha> dn\<beta> (if k = 2 then insert (v, i) ooov\<beta> else ooov\<beta>) proj n)
                (SSAE (dn\<alpha> \<union> InA 1 xs) (dn\<beta> \<union> InA 2 xs)
                      ((if k = 2 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> InV 2 xs) proj n)" .
    have trans: "rvalid_claims (claims_of o1 \<union> claims_of o2) (SSAE dn\<alpha> dn\<beta> ooov\<beta> proj n)
                (SSAE (dn\<alpha> \<union> InA 1 xs) (dn\<beta> \<union> InA 2 xs)
                      ((if k = 2 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> InV 2 xs) proj n)"
      by (rule rvalid_claims_trans[OF psc IH])
    have sets: "(if k = 2 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> InV 2 xs = ooov\<beta> \<union> InV 2 (x # xs)"
      "dn\<alpha> \<union> InA 1 xs = dn\<alpha> \<union> InA 1 (x # xs)" "dn\<beta> \<union> InA 2 xs = dn\<beta> \<union> InA 2 (x # xs)"
      unfolding Val by (auto simp: InV_Cons_Val)
    show ?thesis unfolding OUT claims_of_append sets[symmetric] by (rule trans)
  next
    case (Adv k A)
    have fresh: "A \<inter> dn k = {}" and vit: "rvalid_inputs (dn(k := dn k \<union> A)) attrs xs"
      using Cons.prems(2) unfolding Adv by auto
    from antijoin_atom_op_r_step_Adv[OF Cons.prems(1) fresh s1[unfolded Adv]] obtain bufs1 where
      M1: "M1 = antijoin_atom_op_r n (dn(k := dn k \<union> A)) proj v\<beta>s bufs1" and
      wf1: "wf_antijoin_atomi_r (if k = 1 then dn\<alpha> \<union> A else dn\<alpha>) (if k = 2 then dn\<beta> \<union> A else dn\<beta>)
              ooov\<alpha> ooov\<beta> \<alpha> \<beta> n (dn(k := dn k \<union> A)) proj attrs v\<beta>s bufs1" and
      cl1: "claims_of o1 = (if k = 2 then {(w, tp). (w, tp) \<in> dn\<alpha> \<and> (proj w, tp) \<in> A} - ESCA ooov\<beta> proj n
                            else {(w, tp). (w, tp) \<in> A \<and> (proj w, tp) \<in> dn\<beta>} - ESCA ooov\<beta> proj n)" by auto
    have psc: "rvalid_claims (claims_of o1) (SSAE dn\<alpha> dn\<beta> ooov\<beta> proj n)
                 (SSAE (if k = 1 then dn\<alpha> \<union> A else dn\<alpha>) (if k = 2 then dn\<beta> \<union> A else dn\<beta>) ooov\<beta> proj n)"
    proof (cases "k = 1")
      case True
      then have "A \<inter> dn\<alpha> = {}" using fresh dn1 by simp
      then show ?thesis using True unfolding cl1 rvalid_claims_def SSAE_def SSA_def by auto
    next
      case False
      then have k2: "k = 2" using not1_2_eq_2 by blast
      then have "A \<inter> dn\<beta> = {}" using fresh dn2 by simp
      then show ?thesis using False k2 unfolding cl1 rvalid_claims_def SSAE_def SSA_def by auto
    qed
    from Cons.hyps[OF wf1 vit s2[unfolded M1]]
    have IH: "rvalid_claims (claims_of o2)
                (SSAE (if k = 1 then dn\<alpha> \<union> A else dn\<alpha>) (if k = 2 then dn\<beta> \<union> A else dn\<beta>) ooov\<beta> proj n)
                (SSAE ((if k = 1 then dn\<alpha> \<union> A else dn\<alpha>) \<union> InA 1 xs)
                      ((if k = 2 then dn\<beta> \<union> A else dn\<beta>) \<union> InA 2 xs) (ooov\<beta> \<union> InV 2 xs) proj n)" .
    have trans: "rvalid_claims (claims_of o1 \<union> claims_of o2) (SSAE dn\<alpha> dn\<beta> ooov\<beta> proj n)
                (SSAE ((if k = 1 then dn\<alpha> \<union> A else dn\<alpha>) \<union> InA 1 xs)
                      ((if k = 2 then dn\<beta> \<union> A else dn\<beta>) \<union> InA 2 xs) (ooov\<beta> \<union> InV 2 xs) proj n)"
      by (rule rvalid_claims_trans[OF psc IH])
    have sets: "(if k = 1 then dn\<alpha> \<union> A else dn\<alpha>) \<union> InA 1 xs = dn\<alpha> \<union> InA 1 (x # xs)"
      "(if k = 2 then dn\<beta> \<union> A else dn\<beta>) \<union> InA 2 xs = dn\<beta> \<union> InA 2 (x # xs)"
      "ooov\<beta> \<union> InV 2 xs = ooov\<beta> \<union> InV 2 (x # xs)"
      unfolding Adv by (auto simp: InA_Cons_Adv)
    show ?thesis unfolding OUT claims_of_append sets[symmetric] by (rule trans)
  next
    case (TS i t)
    have vit: "rvalid_inputs dn attrs xs" using Cons.prems(2) unfolding TS by auto
    from antijoin_atom_op_r_step_TS[OF Cons.prems(1) s1[unfolded TS]] have
      M1: "M1 = antijoin_atom_op_r n dn proj v\<beta>s bufs" and o1e: "o1 = []" by auto
    from Cons.hyps[OF Cons.prems(1) vit s2[unfolded M1]]
    have IH: "rvalid_claims (claims_of o2) (SSAE dn\<alpha> dn\<beta> ooov\<beta> proj n)
                (SSAE (dn\<alpha> \<union> InA 1 xs) (dn\<beta> \<union> InA 2 xs) (ooov\<beta> \<union> InV 2 xs) proj n)" .
    show ?thesis unfolding OUT TS o1e using IH by (simp add: claims_of_append)
  qed
qed

section \<open>The completion capstone: output validity\<close>

lemma antijoin_atom_op_r_steps_vo:
  "wf_antijoin_atomi_r dn\<alpha> dn\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> n dn proj attrs v\<beta>s bufs \<Longrightarrow>
   rvalid_inputs dn attrs is \<Longrightarrow> steps (antijoin_atom_op_r n dn proj v\<beta>s bufs) is = (out, M) \<Longrightarrow>
   rvalid_outputs (SSAE dn\<alpha> dn\<beta> ooov\<beta> proj n) (length (attrs 1)) out"
proof (induct "is" arbitrary: dn\<alpha> dn\<beta> ooov\<alpha> ooov\<beta> dn v\<beta>s bufs out M)
  case Nil
  then have "out = []" by simp
  then show ?case by simp
next
  case (Cons x xs)
  obtain o1 M1 where s1: "step (antijoin_atom_op_r n dn proj v\<beta>s bufs) x = (o1, M1)"
    by (cases "step (antijoin_atom_op_r n dn proj v\<beta>s bufs) x") auto
  obtain o2 M2 where s2: "steps M1 xs = (o2, M2)" by (cases "steps M1 xs") auto
  have decomp: "steps (antijoin_atom_op_r n dn proj v\<beta>s bufs) (x # xs) = (o1 @ o2, M2)"
    by (simp only: steps_Cons Let_def prod.case s1 s2)
  have OUT: "out = o1 @ o2" using Cons.prems(3) decomp by simp
  have dn1: "dn 1 = dn\<alpha>" and dn2: "dn 2 = dn\<beta>"
    using Cons.prems(1) unfolding wf_antijoin_atomi_r_def by simp_all
  show ?case
  proof (cases x)
    case (Val k i v)
    have notin: "(v, i) \<notin> dn k" and lenv: "length v = length (attrs k)"
      and vit: "rvalid_inputs dn attrs xs" using Cons.prems(2) unfolding Val by auto
    from antijoin_atom_op_r_step_Val[OF Cons.prems(1) notin lenv s1[unfolded Val]] obtain bufs1 where
      M1: "M1 = antijoin_atom_op_r n dn proj (if k = 2 then insert (v, i) ooov\<beta> else ooov\<beta>) bufs1" and
      wf1: "wf_antijoin_atomi_r dn\<alpha> dn\<beta> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
              (if k = 2 then insert (v, i) ooov\<beta> else ooov\<beta>) \<alpha> \<beta> n dn proj attrs
              (if k = 2 then insert (v, i) ooov\<beta> else ooov\<beta>) bufs1" and
      vo1: "rvalid_outputs (SSAE dn\<alpha> dn\<beta> ooov\<beta> proj n) (length (attrs 1)) o1" and
      cl1: "claims_of o1 = (if k = 2 \<and> (v, i) \<notin> ooov\<beta> then ESCA {(v, i)} proj n else {})" by auto
    from Cons.hyps[OF wf1 vit s2[unfolded M1]]
    have vo2: "rvalid_outputs (SSAE dn\<alpha> dn\<beta> (if k = 2 then insert (v, i) ooov\<beta> else ooov\<beta>) proj n)
                 (length (attrs 1)) o2" .
    have rD: "rout_D (SSAE dn\<alpha> dn\<beta> ooov\<beta> proj n) o1
            = SSAE dn\<alpha> dn\<beta> (if k = 2 then insert (v, i) ooov\<beta> else ooov\<beta>) proj n"
    proof (cases "k = 2 \<and> (v, i) \<notin> ooov\<beta>")
      case True
      have ins: "SSAE dn\<alpha> dn\<beta> (insert (v, i) ooov\<beta>) proj n
          = SSAE dn\<alpha> dn\<beta> ooov\<beta> proj n \<union> ESCA {(v, i)} proj n"
        unfolding SSAE_def ESCA_def by auto
      show ?thesis unfolding rout_D_conv cl1 using True ins by simp
    next
      case False
      then have "(if k = 2 then insert (v, i) ooov\<beta> else ooov\<beta>) = ooov\<beta>"
        by (cases "k = 2") (auto simp: insert_absorb)
      then show ?thesis unfolding rout_D_conv cl1 using False by auto
    qed
    show ?thesis unfolding OUT rvalid_outputs_append_iff rD using vo1 vo2 by blast
  next
    case (Adv k A)
    have fresh: "A \<inter> dn k = {}" and vit: "rvalid_inputs (dn(k := dn k \<union> A)) attrs xs"
      using Cons.prems(2) unfolding Adv by auto
    from antijoin_atom_op_r_step_Adv[OF Cons.prems(1) fresh s1[unfolded Adv]] obtain bufs1 where
      M1: "M1 = antijoin_atom_op_r n (dn(k := dn k \<union> A)) proj v\<beta>s bufs1" and
      wf1: "wf_antijoin_atomi_r (if k = 1 then dn\<alpha> \<union> A else dn\<alpha>) (if k = 2 then dn\<beta> \<union> A else dn\<beta>)
              ooov\<alpha> ooov\<beta> \<alpha> \<beta> n (dn(k := dn k \<union> A)) proj attrs v\<beta>s bufs1" and
      vo1: "rvalid_outputs (SSAE dn\<alpha> dn\<beta> ooov\<beta> proj n) (length (attrs 1)) o1" and
      cl1: "claims_of o1 = (if k = 2 then {(w, tp). (w, tp) \<in> dn\<alpha> \<and> (proj w, tp) \<in> A} - ESCA ooov\<beta> proj n
                            else {(w, tp). (w, tp) \<in> A \<and> (proj w, tp) \<in> dn\<beta>} - ESCA ooov\<beta> proj n)" by auto
    have psc: "rvalid_claims (claims_of o1) (SSAE dn\<alpha> dn\<beta> ooov\<beta> proj n)
                 (SSAE (if k = 1 then dn\<alpha> \<union> A else dn\<alpha>) (if k = 2 then dn\<beta> \<union> A else dn\<beta>) ooov\<beta> proj n)"
    proof (cases "k = 1")
      case True
      then have "A \<inter> dn\<alpha> = {}" using fresh dn1 by simp
      then show ?thesis using True unfolding cl1 rvalid_claims_def SSAE_def SSA_def by auto
    next
      case False
      then have k2: "k = 2" using not1_2_eq_2 by blast
      then have "A \<inter> dn\<beta> = {}" using fresh dn2 by simp
      then show ?thesis using False k2 unfolding cl1 rvalid_claims_def SSAE_def SSA_def by auto
    qed
    from Cons.hyps[OF wf1 vit s2[unfolded M1]]
    have vo2: "rvalid_outputs (SSAE (if k = 1 then dn\<alpha> \<union> A else dn\<alpha>)
                 (if k = 2 then dn\<beta> \<union> A else dn\<beta>) ooov\<beta> proj n) (length (attrs 1)) o2" .
    show ?thesis unfolding OUT rvalid_outputs_append_iff rout_D_rvalid_claims[OF psc]
      using vo1 vo2 by blast
  next
    case (TS i t)
    have vit: "rvalid_inputs dn attrs xs" using Cons.prems(2) unfolding TS by auto
    from antijoin_atom_op_r_step_TS[OF Cons.prems(1) s1[unfolded TS]] have
      M1: "M1 = antijoin_atom_op_r n dn proj v\<beta>s bufs" and o1e: "o1 = []" by auto
    from Cons.hyps[OF Cons.prems(1) vit s2[unfolded M1]]
    have vo2: "rvalid_outputs (SSAE dn\<alpha> dn\<beta> ooov\<beta> proj n) (length (attrs 1)) o2" .
    show ?thesis unfolding OUT TS o1e using vo2 by simp
  qed
qed

section \<open>The completion capstone: verdict delta\<close>

lemma antijoin_atom_op_r_steps_vd:
  "wf_antijoin_atomi_r dn\<alpha> dn\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> n dn proj attrs v\<beta>s bufs \<Longrightarrow>
   rvalid_inputs dn attrs is \<Longrightarrow> steps (antijoin_atom_op_r n dn proj v\<beta>s bufs) is = (out, M) \<Longrightarrow>
   {(w, j). routput.Val j w \<in> set out} =
      VVA (ooov\<alpha> \<union> InV 1 is) (ooov\<beta> \<union> InV 2 is) (dn\<beta> \<union> InA 2 is) proj
      - VVA (ooov\<alpha> - InV 1 is) ooov\<beta> dn\<beta> proj"
proof (induct "is" arbitrary: dn\<alpha> dn\<beta> ooov\<alpha> ooov\<beta> dn v\<beta>s bufs out M)
  case Nil
  then have "out = []" by simp
  then show ?case by (simp add: VVA_def)
next
  case (Cons x xs)
  obtain o1 M1 where s1: "step (antijoin_atom_op_r n dn proj v\<beta>s bufs) x = (o1, M1)"
    by (cases "step (antijoin_atom_op_r n dn proj v\<beta>s bufs) x") auto
  obtain o2 M2 where s2: "steps M1 xs = (o2, M2)" by (cases "steps M1 xs") auto
  have decomp: "steps (antijoin_atom_op_r n dn proj v\<beta>s bufs) (x # xs) = (o1 @ o2, M2)"
    by (simp only: steps_Cons Let_def prod.case s1 s2)
  have OUT: "out = o1 @ o2" using Cons.prems(3) decomp by simp
  have setout: "{(w, j). routput.Val j w \<in> set out}
      = {(w, j). routput.Val j w \<in> set o1} \<union> {(w, j). routput.Val j w \<in> set o2}"
    unfolding OUT by auto
  have dn1: "dn 1 = dn\<alpha>" and dn2: "dn 2 = dn\<beta>"
    using Cons.prems(1) unfolding wf_antijoin_atomi_r_def by simp_all
  show ?case
  proof (cases x)
    case (Val k i v)
    have notin: "(v, i) \<notin> dn k" and lenv: "length v = length (attrs k)"
      and vit: "rvalid_inputs dn attrs xs" using Cons.prems(2) unfolding Val by auto
    from antijoin_atom_op_r_step_Val[OF Cons.prems(1) notin lenv s1[unfolded Val]] obtain bufs1 where
      M1: "M1 = antijoin_atom_op_r n dn proj (if k = 2 then insert (v, i) ooov\<beta> else ooov\<beta>) bufs1" and
      wf1: "wf_antijoin_atomi_r dn\<alpha> dn\<beta> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
              (if k = 2 then insert (v, i) ooov\<beta> else ooov\<beta>) \<alpha> \<beta> n dn proj attrs
              (if k = 2 then insert (v, i) ooov\<beta> else ooov\<beta>) bufs1" and
      v1: "{(w, j). routput.Val j w \<in> set o1}
        = (if k = 1 \<and> (proj v, i) \<in> dn\<beta> \<and> (proj v, i) \<notin> ooov\<beta> then {(v, i)} else {})" by auto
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
    from antijoin_atom_op_r_step_Adv[OF Cons.prems(1) fresh s1[unfolded Adv]] obtain bufs1 where
      M1: "M1 = antijoin_atom_op_r n (dn(k := dn k \<union> A)) proj v\<beta>s bufs1" and
      wf1: "wf_antijoin_atomi_r (if k = 1 then dn\<alpha> \<union> A else dn\<alpha>) (if k = 2 then dn\<beta> \<union> A else dn\<beta>)
              ooov\<alpha> ooov\<beta> \<alpha> \<beta> n (dn(k := dn k \<union> A)) proj attrs v\<beta>s bufs1" and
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
    from antijoin_atom_op_r_step_TS[OF Cons.prems(1) s1[unfolded TS]] have
      M1: "M1 = antijoin_atom_op_r n dn proj v\<beta>s bufs" and o1e: "o1 = []" by auto
    note ih = Cons.hyps[OF Cons.prems(1) vit s2[unfolded M1]]
    show ?thesis using ih unfolding setout TS o1e by simp
  qed
qed

section \<open>The completion capstone\<close>

lemma antijoin_atom_op_r_steps:
  assumes wfi: "wf_antijoin_atomi_r dn\<alpha> dn\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> n dn proj attrs v\<beta>s bufs"
  assumes vi: "rvalid_inputs dn attrs is"
  assumes step: "steps (antijoin_atom_op_r n dn proj v\<beta>s bufs) is = (out, M)"
  shows "rvalid_outputs (SSAE dn\<alpha> dn\<beta> ooov\<beta> proj n) (length (attrs 1)) out \<and>
    (\<exists>dn' v\<beta>s' bufs'. M = antijoin_atom_op_r n dn' proj v\<beta>s' bufs' \<and>
      wf_antijoin_atomi_r (dn\<alpha> \<union> InA 1 is) (dn\<beta> \<union> InA 2 is) (ooov\<alpha> \<union> InV 1 is) (ooov\<beta> \<union> InV 2 is)
        \<alpha> \<beta> n dn' proj attrs v\<beta>s' bufs') \<and>
    {(w, j). routput.Val j w \<in> set out} =
      VVA (ooov\<alpha> \<union> InV 1 is) (ooov\<beta> \<union> InV 2 is) (dn\<beta> \<union> InA 2 is) proj
      - VVA (ooov\<alpha> - InV 1 is) ooov\<beta> dn\<beta> proj \<and>
    rvalid_claims (claims_of out) (SSAE dn\<alpha> dn\<beta> ooov\<beta> proj n)
      (SSAE (dn\<alpha> \<union> InA 1 is) (dn\<beta> \<union> InA 2 is) (ooov\<beta> \<union> InV 2 is) proj n)"
  using antijoin_atom_op_r_steps_vo[OF wfi vi step] antijoin_atom_op_r_steps_state[OF wfi vi step]
        antijoin_atom_op_r_steps_vd[OF wfi vi step] antijoin_atom_op_r_steps_claims[OF wfi vi step]
  by blast

end
