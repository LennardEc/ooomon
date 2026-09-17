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

text \<open>The batch the operator owes when its heard-of horizon moves from @{term n} to @{term m}:
  the witness tuples at every newly heard-of time-point, and one claim covering the whole stretch.\<close>

definition eq_batch_r ::
  "Formula.trm \<Rightarrow> Formula.trm \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> event_data routput list" where
  "eq_batch_r t1 t2 n m =
     concat (map (\<lambda>j. map (routput.Val j) (eq_witness t1 t2)) [n ..< m])
     @ [routput.Adv {(v, j). j \<in> {n ..< m} \<and> length v = length (fv_tra (Equality t1 t2))}]"

lemma eq_batch_r_Val_set:
  "{(w, j). routput.Val j w \<in> set (eq_batch_r t1 t2 n m)}
     = {(w, j). j \<in> {n ..< m} \<and> w \<in> set (eq_witness t1 t2)}"
  unfolding eq_batch_r_def by auto

lemma eq_batch_r_Vals_only:
  "x \<in> set (concat (map (\<lambda>j. map (routput.Val j) (eq_witness t1 t2)) [n ..< m]))
     \<Longrightarrow> \<exists>j w. x = routput.Val j w \<and> j \<in> {n ..< m} \<and> w \<in> set (eq_witness t1 t2)"
  by auto

lemma claims_of_eq_batch_r:
  "claims_of (eq_batch_r t1 t2 n m)
     = {(v, j). j \<in> {n ..< m} \<and> length v = length (fv_tra (Equality t1 t2))}"
  unfolding eq_batch_r_def claims_of_append
  using claims_of_all_Val_list[of "concat (map (\<lambda>j. map (routput.Val j) (eq_witness t1 t2)) [n ..< m])"]
  by auto

text \<open>The operator therefore carries its horizon.  A settledness claim moves nothing, since being
  heard of reads only data and timestamps; a fact or a timestamp at @{term i} moves the horizon to
  @{term "max n (Suc i)"} and owes the batch in between.\<close>

primcorec equality_op_r :: "Formula.trm \<Rightarrow> Formula.trm \<Rightarrow> nat \<Rightarrow> event_data rpoperator" where
  "equality_op_r t1 t2 n = Op (\<lambda>x. case x of
     rpin.Val q i v \<Rightarrow> (eq_batch_r t1 t2 n (max n (Suc i)), equality_op_r t1 t2 (max n (Suc i)))
   | rpin.Adv A \<Rightarrow> ([], equality_op_r t1 t2 n)
   | rpin.TS i t \<Rightarrow> (eq_batch_r t1 t2 n (max n (Suc i)), equality_op_r t1 t2 (max n (Suc i))))"

subsection \<open>The announced sets\<close>

text \<open>Settled: every tuple of the node's arity at a known-timestamp point.  Verdicts: the
  valuation-level reading, with the witness characterisation below.\<close>

definition "equality_settled t1 t2 \<pi> =
  {(v, i). known \<pi> i \<and> length v = length (fv_tra (Equality t1 t2))}"

definition "equality_verdicts t1 t2 \<pi> =
  {(map (the \<circ> v) (fv_tra (Equality t1 t2)), i) | v i.
     known \<pi> i \<and> eval_trm v t1 = eval_trm v t2 \<and> FV_tra (Equality t1 t2) \<subseteq> dom v}"

lemma equality_verdicts_char:
  assumes wf: "wf_tra (Equality t1 t2)"
  shows "equality_verdicts t1 t2 \<pi> = {(w, i) | w i. known \<pi> i \<and> w \<in> set (eq_witness t1 t2)}"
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
      and ts: "known \<pi> j" and ev: "eval_trm v t1 = eval_trm v t2"
      unfolding equality_verdicts_def by blast
    have "map (the \<circ> v) (fv_tra (Equality t1 t2)) = [get_val t1 t2]" by (rule m[OF ev])
    then show "y \<in> {(w, i) | w i. known \<pi> i \<and> w \<in> set (eq_witness t1 t2)}"
      using y ts vc by (auto simp: eq_witness_def)
  next
    fix y assume "y \<in> {(w, i) | w i. known \<pi> i \<and> w \<in> set (eq_witness t1 t2)}"
    then obtain j where y: "y = ([get_val t1 t2], j)" and ts: "known \<pi> j"
      using vc by (auto simp: eq_witness_def)
    have mp: "map (the \<circ> (\<lambda>_. Some (get_val t1 t2))) (fv_tra (Equality t1 t2)) = [get_val t1 t2]"
      by (rule m[OF gv])
    have dm: "FV_tra (Equality t1 t2) \<subseteq> dom (\<lambda>_. Some (get_val t1 t2))" by auto
    have pe: "([get_val t1 t2], j) = (map (the \<circ> (\<lambda>_. Some (get_val t1 t2))) (fv_tra (Equality t1 t2)), j)"
      using mp by simp
    have "\<exists>v i'. ([get_val t1 t2], j) = (map (the \<circ> v) (fv_tra (Equality t1 t2)), i') \<and>
           known \<pi> i' \<and> eval_trm v t1 = eval_trm v t2 \<and> FV_tra (Equality t1 t2) \<subseteq> dom v"
      by (rule exI[of _ "\<lambda>_. Some (get_val t1 t2)"], rule exI[of _ j], intro conjI)
         (rule pe, rule ts, rule gv, rule dm)
    then show "y \<in> equality_verdicts t1 t2 \<pi>"
      unfolding equality_verdicts_def y by blast
  qed
qed

subsection \<open>How the sets move under the protocol\<close>

lemma equality_settled_cong:
  "known \<pi>' = known \<pi> \<Longrightarrow> equality_settled t1 t2 \<pi>' = equality_settled t1 t2 \<pi>"
  by (simp add: equality_settled_def)

lemma equality_verdicts_cong:
  "known \<pi>' = known \<pi> \<Longrightarrow> equality_verdicts t1 t2 \<pi>' = equality_verdicts t1 t2 \<pi>"
  by (simp add: equality_verdicts_def)

text \<open>Both announced sets move by the same stretch, stated against the horizon invariant so that
  the fact case and the timestamp case share one argument.\<close>

lemma equality_settled_arrival:
  assumes inv: "\<forall>j. known \<pi> j = (j < n)"
      and inv': "\<forall>j. known \<pi>' j = (j < max n (Suc i))"
  shows "equality_settled t1 t2 \<pi>' = equality_settled t1 t2 \<pi> \<union>
           {(v, j). j \<in> {n ..< max n (Suc i)} \<and> length v = length (fv_tra (Equality t1 t2))}"
  using inv inv' unfolding equality_settled_def by auto

lemma equality_verdicts_arrival:
  assumes wf: "wf_tra (Equality t1 t2)"
      and inv: "\<forall>j. known \<pi> j = (j < n)"
      and inv': "\<forall>j. known \<pi>' j = (j < max n (Suc i))"
  shows "equality_verdicts t1 t2 \<pi>' = equality_verdicts t1 t2 \<pi> \<union>
           {(w, j) | w j. j \<in> {n ..< max n (Suc i)} \<and> w \<in> set (eq_witness t1 t2)}"
  unfolding equality_verdicts_char[OF wf] using inv inv' by auto

subsection \<open>What one arrival owes, proved once for both arrival tokens\<close>

lemma equality_arrival_obligations:
  assumes wf: "wf_tra (Equality t1 t2)"
      and inv: "\<forall>j. known \<pi> j = (j < n)"
      and inv': "\<forall>j. known \<pi>' j = (j < max n (Suc i))"
  defines "out \<equiv> eq_batch_r t1 t2 n (max n (Suc i))"
  shows "rvalid_outputs (equality_settled t1 t2 \<pi>) (card (FV_tra (Equality t1 t2))) out"
    and "equality_verdicts t1 t2 \<pi> \<subseteq> equality_verdicts t1 t2 \<pi>'"
    and "{(v, j). routput.Val j v \<in> set out}
           = equality_verdicts t1 t2 \<pi>' - equality_verdicts t1 t2 \<pi>"
    and "rvalid_claims (claims_of out) (equality_settled t1 t2 \<pi>) (equality_settled t1 t2 \<pi>')"
proof -
  define m where "m = max n (Suc i)"
  define W :: "(event_data list \<times> nat) set" where
    "W = {(v, j). j \<in> {n ..< m} \<and> length v = length (fv_tra (Equality t1 t2))}"
  define VS :: "event_data routput list" where
    "VS = concat (map (\<lambda>j. map (routput.Val j) (eq_witness t1 t2)) [n ..< m])"
  have outeq: "out = VS @ [routput.Adv W]"
    unfolding out_def eq_batch_r_def VS_def W_def m_def by simp
  have cardEq: "card (FV_tra (Equality t1 t2)) = length (fv_tra (Equality t1 t2))"
    using distinct_card[OF distinct_fv_tra, of "Equality t1 t2"] by (simp del: set_fv_tra)
  have fresh: "j \<in> {n ..< m} \<Longrightarrow> \<not> known \<pi> j" for j using inv by simp
  have SS': "equality_settled t1 t2 \<pi>' = equality_settled t1 t2 \<pi> \<union> W"
    unfolding W_def m_def by (rule equality_settled_arrival[OF inv inv'])
  have freshSS: "W \<inter> equality_settled t1 t2 \<pi> = {}"
    unfolding W_def equality_settled_def using fresh by auto
  have VV': "equality_verdicts t1 t2 \<pi>' = equality_verdicts t1 t2 \<pi> \<union>
      {(w, j) | w j. j \<in> {n ..< m} \<and> w \<in> set (eq_witness t1 t2)}"
    unfolding m_def by (rule equality_verdicts_arrival[OF wf inv inv'])
  have freshVV: "{(w, j) | w j. j \<in> {n ..< m} \<and> w \<in> set (eq_witness t1 t2)}
                   \<inter> equality_verdicts t1 t2 \<pi> = {}"
    unfolding equality_verdicts_char[OF wf] using fresh by auto
  have voVS: "rvalid_outputs (equality_settled t1 t2 \<pi>) (card (FV_tra (Equality t1 t2))) VS"
  proof (rule rvalid_outputs_all_Val_gen, intro ballI)
    fix z assume "z \<in> set VS"
    then obtain j w where zw: "z = routput.Val j w" and jr: "j \<in> {n ..< m}"
      and w: "w \<in> set (eq_witness t1 t2)" unfolding VS_def by auto
    have "(w, j) \<notin> equality_settled t1 t2 \<pi>"
      unfolding equality_settled_def using fresh[OF jr] by auto
    moreover have "length w = card (FV_tra (Equality t1 t2))"
      using eq_witness_length[OF wf w] cardEq by simp
    ultimately show "\<exists>j w. z = routput.Val j w \<and> (w, j) \<notin> equality_settled t1 t2 \<pi> \<and>
        length w = card (FV_tra (Equality t1 t2))" using zw by blast
  qed
  have clVS: "claims_of VS = {}"
    unfolding VS_def by (rule claims_of_all_Val_list) auto
  have rdVS: "rout_D (equality_settled t1 t2 \<pi>) VS = equality_settled t1 t2 \<pi>"
    by (simp add: rout_D_conv clVS)
  show "rvalid_outputs (equality_settled t1 t2 \<pi>) (card (FV_tra (Equality t1 t2))) out"
    unfolding outeq rvalid_outputs_append_iff rdVS using voVS freshSS by simp
  show "equality_verdicts t1 t2 \<pi> \<subseteq> equality_verdicts t1 t2 \<pi>'" unfolding VV' by auto
  show "{(v, j). routput.Val j v \<in> set out}
          = equality_verdicts t1 t2 \<pi>' - equality_verdicts t1 t2 \<pi>"
  proof -
    have so: "{(v, j). routput.Val j v \<in> set out}
                = {(w, j) | w j. j \<in> {n ..< m} \<and> w \<in> set (eq_witness t1 t2)}"
      unfolding out_def m_def using eq_batch_r_Val_set by auto
    show ?thesis unfolding so VV' using freshVV by auto
  qed
  show "rvalid_claims (claims_of out) (equality_settled t1 t2 \<pi>) (equality_settled t1 t2 \<pi>')"
  proof -
    have "claims_of out = W" unfolding out_def m_def W_def by (rule claims_of_eq_batch_r)
    thus ?thesis unfolding SS' rvalid_claims_def using freshSS by auto
  qed
qed

end
