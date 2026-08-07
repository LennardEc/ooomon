theory EqualityRefined
  imports BaseRefined
begin

section \<open>The equality leaf on per-valuation progress\<close>

text \<open>\<open>Equality t1 t2\<close> is a LEAF like \<open>Pred\<close>, but timestamp-driven: its verdicts and its
  settledness at a point \<open>i\<close> depend only on the timestamp of \<open>i\<close> being known (\<open>r\<tau> \<pi> i \<noteq> None\<close>),
  never on trace facts.  Well-formedness admits only \<open>(Const, Const)\<close> and one-\<open>Var\<close>-one-\<open>Const\<close>
  shapes, so at every known-timestamp point the verdict set is a fixed witness list: empty or the
  empty tuple for constants, the singleton \<open>[get_val t1 t2]\<close> for the variable case.  On a \<open>TS i t\<close>
  token the operator emits exactly those witnesses plus the co-finite claim that EVERY tuple of
  the node's arity is now settled at \<open>i\<close> — which is what lets a parent settle non-witness pairs
  (an anti-join, say, needs \<open>(proj v, i)\<close> settled to conclude absence).\<close>

subsection \<open>Pure witness combinatorics (decoupled copy from the frozen Equality theory)\<close>

definition "eq_ok t1 t2 = (case t1 of (Formula.Const x) \<Rightarrow>
    (case t2 of (Formula.Const y) \<Rightarrow> x = y | _ \<Rightarrow> False) | _ \<Rightarrow> False)"

definition get_val :: "Formula.trm \<Rightarrow> Formula.trm \<Rightarrow> event_data" where
  "get_val t1 t2 = (case t1 of Formula.Const x \<Rightarrow> x | _ \<Rightarrow> (case t2 of Formula.Const y \<Rightarrow> y | _ \<Rightarrow> undefined))"

lemma eq_ok_eval:
  "Formula.is_Const t1 \<Longrightarrow> Formula.is_Const t2 \<Longrightarrow>
   eq_ok t1 t2 = (eval_trm v t1 = eval_trm v t2)"
  by (cases t1; cases t2) (auto simp: eq_ok_def)

lemma fv_tra_Equality[simp]:
  "Formula.is_Const t1 \<Longrightarrow> Formula.is_Const t2 \<Longrightarrow> fv_tra (Equality t1 t2) = []"
  by (cases t1; cases t2) (auto simp: List.union_def fv_tra_def sane_union_def)

lemma fv_len_Equality_vc:
  "wf_tra (Equality t1 t2) \<Longrightarrow> \<not> (Formula.is_Const t1 \<and> Formula.is_Const t2) \<Longrightarrow>
   length (fv_tra (Equality t1 t2)) = Suc 0"
  by (cases t1; cases t2) (auto simp: fv_tra_def)

lemma map_eval_Equality_vc:
  "wf_tra (Equality t1 t2) \<Longrightarrow> \<not> (Formula.is_Const t1 \<and> Formula.is_Const t2) \<Longrightarrow>
   eval_trm v t1 = eval_trm v t2 \<Longrightarrow>
   map (the \<circ> v) (fv_tra (Equality t1 t2)) = [get_val t1 t2]"
  by (cases t1; cases t2) (auto simp: fv_tra_def get_val_def)

subsection \<open>The witness tuples\<close>

definition "eq_witness t1 t2 = (if Formula.is_Const t1 \<and> Formula.is_Const t2
    then (if eq_ok t1 t2 then [[]] else [])
    else [[get_val t1 t2]])"

lemma eq_witness_length:
  assumes wf: "wf_tra (Equality t1 t2)" and w: "w \<in> set (eq_witness t1 t2)"
  shows "length w = length (fv_tra (Equality t1 t2))"
proof (cases "Formula.is_Const t1 \<and> Formula.is_Const t2")
  case True
  then have "w = []" using w by (auto simp: eq_witness_def split: if_splits)
  then show ?thesis using True by (simp del: length_fv_tra)
next
  case False
  then have "w = [get_val t1 t2]" using w by (auto simp: eq_witness_def)
  then show ?thesis using fv_len_Equality_vc[OF wf False] by (simp del: length_fv_tra)
qed

subsection \<open>The operator\<close>

primcorec equality_op_r :: "Formula.trm \<Rightarrow> Formula.trm \<Rightarrow> event_data rpoperator" where
  "equality_op_r t1 t2 = Op (\<lambda>x. case x of
     rpin.Val q i v \<Rightarrow> ([], equality_op_r t1 t2)
   | rpin.Adv A \<Rightarrow> ([], equality_op_r t1 t2)
   | rpin.TS i t \<Rightarrow>
       (map (routput.Val i) (eq_witness t1 t2) @
        [routput.Adv {(v, j). j = i \<and> length v = length (fv_tra (Equality t1 t2))}],
        equality_op_r t1 t2))"

subsection \<open>The announced sets\<close>

text \<open>Settled: every tuple of the node's arity at a known-timestamp point.  Verdicts: the
  valuation-level reading, with the witness characterisation below.\<close>

definition "equality_settled t1 t2 \<pi> =
  {(v, i). r\<tau> \<pi> i \<noteq> None \<and> length v = length (fv_tra (Equality t1 t2))}"

definition "equality_verdicts t1 t2 \<pi> =
  {(map (the \<circ> v) (fv_tra (Equality t1 t2)), i) | v i.
     r\<tau> \<pi> i \<noteq> None \<and> eval_trm v t1 = eval_trm v t2 \<and> FV_tra (Equality t1 t2) \<subseteq> dom v}"

lemma equality_verdicts_char:
  assumes wf: "wf_tra (Equality t1 t2)"
  shows "equality_verdicts t1 t2 \<pi> = {(w, i) | w i. r\<tau> \<pi> i \<noteq> None \<and> w \<in> set (eq_witness t1 t2)}"
proof (cases "Formula.is_Const t1 \<and> Formula.is_Const t2")
  case cc: True
  show ?thesis
  proof (cases "eq_ok t1 t2")
    case True
    have ev: "\<And>v. eval_trm v t1 = eval_trm v t2" using eq_ok_eval cc True by blast
    have fv: "fv_tra (Equality t1 t2) = []" using cc by simp
    show ?thesis
      unfolding equality_verdicts_def eq_witness_def using cc True ev fv
      by (auto intro: exI[of _ Map.empty])
  next
    case False
    have nev: "\<And>v. eval_trm v t1 \<noteq> eval_trm v t2" using eq_ok_eval cc False by blast
    show ?thesis unfolding equality_verdicts_def eq_witness_def using cc False nev by auto
  qed
next
  case vc: False
  have gv: "eval_trm (\<lambda>_. Some (get_val t1 t2)) t1 = eval_trm (\<lambda>_. Some (get_val t1 t2)) t2"
    using wf vc by (cases t1; cases t2) (auto simp: get_val_def)
  have m: "\<And>w. eval_trm w t1 = eval_trm w t2 \<Longrightarrow>
      map (the \<circ> w) (fv_tra (Equality t1 t2)) = [get_val t1 t2]"
    using map_eval_Equality_vc[OF wf] vc by blast
  show ?thesis
  proof (intro equalityI subsetI)
    fix y assume "y \<in> equality_verdicts t1 t2 \<pi>"
    then obtain v j where y: "y = (map (the \<circ> v) (fv_tra (Equality t1 t2)), j)"
      and ts: "r\<tau> \<pi> j \<noteq> None" and ev: "eval_trm v t1 = eval_trm v t2"
      unfolding equality_verdicts_def by blast
    have "map (the \<circ> v) (fv_tra (Equality t1 t2)) = [get_val t1 t2]" by (rule m[OF ev])
    then show "y \<in> {(w, i) | w i. r\<tau> \<pi> i \<noteq> None \<and> w \<in> set (eq_witness t1 t2)}"
      using y ts vc by (auto simp: eq_witness_def)
  next
    fix y assume "y \<in> {(w, i) | w i. r\<tau> \<pi> i \<noteq> None \<and> w \<in> set (eq_witness t1 t2)}"
    then obtain j where y: "y = ([get_val t1 t2], j)" and ts: "r\<tau> \<pi> j \<noteq> None"
      using vc by (auto simp: eq_witness_def)
    have mp: "map (the \<circ> (\<lambda>_. Some (get_val t1 t2))) (fv_tra (Equality t1 t2)) = [get_val t1 t2]"
      by (rule m[OF gv])
    have dm: "FV_tra (Equality t1 t2) \<subseteq> dom (\<lambda>_. Some (get_val t1 t2))" by auto
    have pe: "([get_val t1 t2], j) = (map (the \<circ> (\<lambda>_. Some (get_val t1 t2))) (fv_tra (Equality t1 t2)), j)"
      using mp by simp
    have "\<exists>v i'. ([get_val t1 t2], j) = (map (the \<circ> v) (fv_tra (Equality t1 t2)), i') \<and>
           r\<tau> \<pi> i' \<noteq> None \<and> eval_trm v t1 = eval_trm v t2 \<and> FV_tra (Equality t1 t2) \<subseteq> dom v"
      by (rule exI[of _ "\<lambda>_. Some (get_val t1 t2)"], rule exI[of _ j], intro conjI)
         (rule pe, rule ts, rule gv, rule dm)
    then show "y \<in> equality_verdicts t1 t2 \<pi>"
      unfolding equality_verdicts_def y by blast
  qed
qed

subsection \<open>How the sets move under the protocol\<close>

lemma equality_settled_cong:
  "r\<tau> \<pi>' = r\<tau> \<pi> \<Longrightarrow> equality_settled t1 t2 \<pi>' = equality_settled t1 t2 \<pi>"
  by (simp add: equality_settled_def)

lemma equality_verdicts_cong:
  "r\<tau> \<pi>' = r\<tau> \<pi> \<Longrightarrow> equality_verdicts t1 t2 \<pi>' = equality_verdicts t1 t2 \<pi>"
  by (simp add: equality_verdicts_def)

lemma equality_settled_TS:
  assumes ext: "extend_rt (rpin.TS i t) \<pi> = Some \<pi>'"
  shows "equality_settled t1 t2 \<pi>' = equality_settled t1 t2 \<pi> \<union>
           {(v, j). j = i \<and> length v = length (fv_tra (Equality t1 t2))}"
  using extend_rt_TS_facts(1)[OF ext] by (auto simp: equality_settled_def)

lemma equality_verdicts_TS:
  assumes wf: "wf_tra (Equality t1 t2)"
  assumes ext: "extend_rt (rpin.TS i t) \<pi> = Some \<pi>'"
  shows "equality_verdicts t1 t2 \<pi>' = equality_verdicts t1 t2 \<pi> \<union>
           {(w, j) | w j. j = i \<and> w \<in> set (eq_witness t1 t2)}"
  unfolding equality_verdicts_char[OF wf] using extend_rt_TS_facts(1)[OF ext] by auto

end
