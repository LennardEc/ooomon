theory Equality
  imports OpsCommon
begin

section \<open>The constant-equality test\<close>

text \<open>The two-constant test the operator branches on, the witness it emits in the
  one-free-variable case, and the free-variable arithmetic for both cases.\<close>

definition "eq_ok t1 t2 = (case t1 of (Formula.Const x) \<Rightarrow> (case t2 of (Formula.Const y) \<Rightarrow> x = y | _ \<Rightarrow> False ) | _ \<Rightarrow> False)"

definition get_val :: "Formula.trm \<Rightarrow> Formula.trm \<Rightarrow> event_data" where
  "get_val t1 t2 = (case t1 of Formula.Const x \<Rightarrow> x | _ \<Rightarrow> (case t2 of Formula.Const y \<Rightarrow> y | _ \<Rightarrow> undefined))"

lemma eq_ok_eval:
  "Formula.is_Const t1 \<Longrightarrow> Formula.is_Const t2 \<Longrightarrow>
   eq_ok t1 t2 = (eval_trm v t1 = eval_trm v t2)"
  by (cases t1; cases t2) (auto simp: eq_ok_def)

lemma eq_ok_eval_list:
  "Formula.is_Const t1 \<Longrightarrow> Formula.is_Const t2 \<Longrightarrow>
   eq_ok t1 t2 = (Formula.eval_trm v t1 = Formula.eval_trm v t2)"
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
   Formula.eval_trm v t1 = Formula.eval_trm v t2 \<Longrightarrow>
   map (nth v) (fv_tra (Equality t1 t2)) = [get_val t1 t2]"
  by (cases t1; cases t2) (auto simp: fv_tra_def get_val_def)


section \<open>The operator\<close>

text \<open>A leaf driven by heard-of time-points rather than by timestamps: its verdicts depend only
  on which time-points the trace has content at or above, so the operator keeps a single
  high-water mark and any token bearing a time-point releases every verdict up to it.  The
  timestamp value itself is never read.  One \<open>nat\<close> of state, no GC.\<close>

definition eq_batch :: "Formula.trm \<Rightarrow> Formula.trm \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> event_data output list" where
  "eq_batch t1 t2 n m = (if Formula.is_Const t1 \<and> Formula.is_Const t2
     then (if eq_ok t1 t2 then map (\<lambda>j. oVal j []) [n ..< m] else [])
     else map (\<lambda>j. oVal j [get_val t1 t2]) [n ..< m])"

primcorec equality_op :: "Formula.trm \<Rightarrow> Formula.trm \<Rightarrow> nat \<Rightarrow> event_data poperator" where
  "equality_op t1 t2 n = Op (\<lambda>ev. case ev of
       pVal q i v \<Rightarrow> (eq_batch t1 t2 n (Suc i), equality_op t1 t2 (max n (Suc i)))
     | pTS i t \<Rightarrow> (eq_batch t1 t2 n (Suc i), equality_op t1 t2 (max n (Suc i)))
     | pStl c \<Rightarrow> ([oStl c], equality_op t1 t2 n))"

lemma equality_op_Stl:
  "step (equality_op t1 t2 n) (pStl c) = ([oStl c], equality_op t1 t2 n)"
  by simp

lemma set_eq_batch:
  "{(w, j). oVal j w \<in> set (eq_batch t1 t2 n m)} =
   (if Formula.is_Const t1 \<and> Formula.is_Const t2
    then (if eq_ok t1 t2 then {([], j) | j. n \<le> j \<and> j < m} else {})
    else {([get_val t1 t2], j) | j. n \<le> j \<and> j < m})"
  unfolding eq_batch_def by (auto split: if_splits)

lemma announced_map_oVal [simp]: "announced (map (\<lambda>j. oVal j w) xs) = {}"
  by (induction xs) auto

lemma announced_eq_batch [simp]: "announced (eq_batch t1 t2 n m) = {}"
  unfolding eq_batch_def by auto

lemma valid_outputs_map_oVal:
  "\<forall>j \<in> set xs. j \<notin> D \<Longrightarrow> length w = k \<Longrightarrow> valid_outputs D k (map (\<lambda>j. oVal j w) xs)"
  by (induction xs) auto

section \<open>Completion\<close>

lemma equality_op_completion:
  assumes "extends (pStl c) \<pi> \<pi>'"
  shows "completion_ok \<pi> \<pi>' (fst (step (equality_op t1 t2 n) (pStl c))) (Equality t1 t2)"
proof -
  from assms have d: "dset \<pi>' = dset \<pi> \<union> {c}"
    and fresh: "{c} \<inter> dset \<pi> = {}" unfolding extends_def by auto
  show ?thesis unfolding completion_ok_def using d fresh by auto
qed

section \<open>Verdicts and step_ok in full\<close>

lemma oooverdicts_Equality_cong:
  assumes "\<forall>j. known \<pi>' j = known \<pi> j"
  shows "oooverdicts \<pi>' (Equality t1 t2) = oooverdicts \<pi> (Equality t1 t2)"
  unfolding oooverdicts_def using assms by simp

lemma oooverdicts_Equality_cc:
  assumes cc: "Formula.is_Const t1" "Formula.is_Const t2"
  shows "oooverdicts \<pi> (Equality t1 t2) =
         (if eq_ok t1 t2 then {([] :: event_data list, j) | j. known \<pi> j} else {})"
proof (cases "eq_ok t1 t2")
  case True
  have fv: "fv_tra (Equality t1 t2) = []" using cc by simp
  have ev: "Formula.eval_trm w t1 = Formula.eval_trm w t2" for w
    using eq_ok_eval_list[OF cc] True by simp
  have "oooverdicts \<pi> (Equality t1 t2) = {([] :: event_data list, j) | j. known \<pi> j}"
  proof (intro equalityI subsetI)
    fix x assume "x \<in> oooverdicts \<pi> (Equality t1 t2)"
    thus "x \<in> {([] :: event_data list, j) | j. known \<pi> j}"
      unfolding oooverdicts_def using fv by auto
  next
    fix x assume "x \<in> {([] :: event_data list, j) | j. known \<pi> j}"
    then obtain j where x: "x = ([], j)" and t: "known \<pi> j" by auto
    have "ooomon \<pi> [] j (Equality t1 t2)" using t ev by simp
    then show "x \<in> oooverdicts \<pi> (Equality t1 t2)"
      unfolding oooverdicts_def x using fv by force
  qed
  thus ?thesis using True by simp
next
  case False
  have ne: "Formula.eval_trm w t1 \<noteq> Formula.eval_trm w t2" for w
    using eq_ok_eval_list[OF cc] False by simp
  have "oooverdicts \<pi> (Equality t1 t2) = {}"
    unfolding oooverdicts_def using ne by auto
  thus ?thesis using False by simp
qed

lemma oooverdicts_Equality_vc:
  assumes wf: "wf_tra (Equality t1 t2)" and nc: "\<not> (Formula.is_Const t1 \<and> Formula.is_Const t2)"
  shows "oooverdicts \<pi> (Equality t1 t2) = {([get_val t1 t2], j) | j. known \<pi> j}"
proof -
  define w where "w = lval (\<lambda>_. Some (get_val t1 t2)) (fv_tra (Equality t1 t2))"
  have ev: "Formula.eval_trm w t1 = Formula.eval_trm w t2"
    using wf nc by (cases t1; cases t2) (auto simp: get_val_def w_def fv_tra_def)
  have m: "\<And>w. Formula.eval_trm w t1 = Formula.eval_trm w t2 \<Longrightarrow>
                map (nth w) (fv_tra (Equality t1 t2)) = [get_val t1 t2]"
    using map_eval_Equality_vc[OF wf nc] by blast
  show ?thesis
  proof (intro set_eqI iffI)
    fix x assume "x \<in> oooverdicts \<pi> (Equality t1 t2)"
    then show "x \<in> {([get_val t1 t2], j) | j. known \<pi> j}"
      unfolding oooverdicts_def using m by auto
  next
    fix x assume "x \<in> {([get_val t1 t2], j) | j. known \<pi> j}"
    then obtain j where x: "x = ([get_val t1 t2], j)" and k: "known \<pi> j" by blast
    have "ooomon \<pi> w j (Equality t1 t2)" using k ev by simp
    then show "x \<in> oooverdicts \<pi> (Equality t1 t2)"
      unfolding x mem_oooverdicts using m[OF ev] by (intro exI[of _ w]) simp
  qed
qed

text \<open>The shared argument for the two token kinds that move the high-water mark.  The invariant
  couples the mark to the heard-of predicate, so the batch is exactly the verdict delta, its
  time-points are all fresh against the announced-complete set, and the announced set of the
  batch is empty.\<close>

lemma equality_op_step_ok_tp:
  assumes wf: "wf_tra (Equality t1 t2)"
      and inv: "\<forall>j. known \<pi> j = (j < n)"
      and kd: "\<forall>j. known \<pi>' j = (known \<pi> j \<or> j \<le> i)"
      and ds: "dset \<pi>' = dset \<pi>"
  shows "step_ok \<pi> \<pi>' (eq_batch t1 t2 n (Suc i)) (Equality t1 t2)"
proof -
  have nd: "\<And>j. n \<le> j \<Longrightarrow> j \<notin> dset \<pi>"
  proof -
    fix j assume "n \<le> j"
    hence "\<not> known \<pi> j" using inv by simp
    thus "j \<notin> dset \<pi>" using dated_known[OF dset_complete_has_ts] by blast
  qed
  have kd': "\<And>j. known \<pi>' j = (known \<pi> j \<or> j \<le> i)" using kd by blast
  have inv': "\<And>j. known \<pi> j = (j < n)" using inv by blast
  have delta: "\<And>j. (known \<pi>' j \<and> \<not> known \<pi> j) = (n \<le> j \<and> j < Suc i)"
    by (auto simp: kd' inv' less_Suc_eq_le)
  have vd: "{(w, j). oVal j w \<in> set (eq_batch t1 t2 n (Suc i))}
          = oooverdicts \<pi>' (Equality t1 t2) - oooverdicts \<pi> (Equality t1 t2)"
  proof (cases "Formula.is_Const t1 \<and> Formula.is_Const t2")
    case True
    note cc = oooverdicts_Equality_cc[OF True[THEN conjunct1] True[THEN conjunct2]]
    show ?thesis
    proof (cases "eq_ok t1 t2")
      case eq: True
      have "oooverdicts \<pi>' (Equality t1 t2) - oooverdicts \<pi> (Equality t1 t2)
          = {([] :: event_data list, j) | j. n \<le> j \<and> j < Suc i}"
        unfolding cc by (force simp: kd' inv' less_Suc_eq_le eq)
      thus ?thesis using True eq by (simp add: set_eq_batch)
    next
      case eq: False
      show ?thesis using True eq by (simp add: set_eq_batch cc)
    qed
  next
    case False
    note vc = oooverdicts_Equality_vc[OF wf False]
    have "oooverdicts \<pi>' (Equality t1 t2) - oooverdicts \<pi> (Equality t1 t2)
        = {([get_val t1 t2], j) | j. n \<le> j \<and> j < Suc i}"
      unfolding vc by (force simp: kd' inv' less_Suc_eq_le)
    thus ?thesis using False by (auto simp add: set_eq_batch)
  qed
  have cp: "announced (eq_batch t1 t2 n (Suc i))
          = compl_set \<pi>' (Equality t1 t2) - compl_set \<pi> (Equality t1 t2)"
    using ds by simp
  have lg: "valid_outputs (compl_set \<pi> (Equality t1 t2)) (length (fv_tra (Equality t1 t2)))
              (eq_batch t1 t2 n (Suc i))"
  proof (cases "Formula.is_Const t1 \<and> Formula.is_Const t2")
    case True
    thus ?thesis using nd unfolding eq_batch_def
      by (auto simp del: upt_Suc intro!: valid_outputs_map_oVal)
  next
    case False
    have "length (fv_tra (Equality t1 t2)) = Suc 0" by (rule fv_len_Equality_vc[OF wf False])
    thus ?thesis using nd False unfolding eq_batch_def
      by (auto simp del: upt_Suc intro!: valid_outputs_map_oVal)
  qed
  show ?thesis unfolding step_ok_def using vd cp lg by blast
qed

theorem equality_op_step_ok:
  assumes ext: "extends ev \<pi> \<pi>'" and wf: "wf_tra (Equality t1 t2)"
      and inv: "\<forall>j. known \<pi> j = (j < n)"
  shows "step_ok \<pi> \<pi>' (fst (step (equality_op t1 t2 n) ev)) (Equality t1 t2)"
proof (cases ev)
  case (pVal q i v)
  have ds: "dset \<pi>' = dset \<pi>" using ext unfolding pVal extends_def by auto
  have kd: "\<forall>j. known \<pi>' j = (known \<pi> j \<or> j \<le> i)"
    using known_pVal[OF ext[unfolded pVal]] by blast
  show ?thesis unfolding pVal
    using equality_op_step_ok_tp[OF wf inv kd ds] by simp
next
  case (pTS i t)
  have ds: "dset \<pi>' = dset \<pi>" using ext unfolding pTS extends_def by auto
  have kd: "\<forall>j. known \<pi>' j = (known \<pi> j \<or> j \<le> i)"
    using known_pTS[OF ext[unfolded pTS]] by blast
  show ?thesis unfolding pTS
    using equality_op_step_ok_tp[OF wf inv kd ds] by simp
next
  case (pStl c)
  have kk: "\<forall>j. known \<pi>' j = known \<pi> j"
    using known_pStl[OF ext[unfolded pStl]] by blast
  from ext have d: "dset \<pi>' = dset \<pi> \<union> {c}" and fresh: "{c} \<inter> dset \<pi> = {}"
    unfolding pStl extends_def by auto
  show ?thesis unfolding pStl step_ok_def
    using oooverdicts_Equality_cong[OF kk] d fresh by auto
qed

end
