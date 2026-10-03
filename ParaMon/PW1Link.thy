theory PW1Link
  imports PMonW1 PTranslation
begin

text \<open>The W1 monitor against the specification (wave W1, step 7).  The monitor reports tuples
  in free-variable order; the specification speaks of partial environments and of a settled
  family.  This theory connects the two: the tuple of an environment; the family the node
  announces (coherent, and for the presence kernel the top of the licence at its node); legal
  growth of the trace, under which completions only shrink; runs from the initial state (the
  admitted trace is determined by the stream, the outputs of a prefix are a prefix of the
  outputs, and the emitted verdicts and claims are exactly the node's present and settled pairs);
  exactly-once emission over the output list; and the specification's soundness and
  completeness theorem instantiated at the node, also in tuple form and on the MFODL policy.\<close>

section \<open>Tuples and environments\<close>

definition ptup :: "Formula.name \<Rightarrow> Formula.trm list \<Rightarrow> (nat \<rightharpoonup> event_data) \<Rightarrow> event_data list" where
  "ptup p ts m = map (the \<circ> m) (fv_ptra (PPred p ts))"

definition ptuple_agree :: "nat list \<Rightarrow> event_data list \<Rightarrow> event_data list \<Rightarrow> bool" where
  "ptuple_agree xs u v \<longleftrightarrow> (\<forall>j < length xs. v ! (xs ! j) = u ! j)"

lemma FV_PPred_Var:
  assumes x: "x \<in> FV_ptra (PPred p ts)" and vc: "\<forall>t\<in>set ts. trm.is_Var t \<or> trm.is_Const t"
  shows "Formula.Var x \<in> set ts"
proof -
  from x obtain t where t: "t \<in> set ts" "x \<in> Formula.fv_trm t" by (auto simp del: fv_ptra_simps)
  with vc show ?thesis by (cases t) auto
qed

lemma Var_FV_PPred:
  assumes "Formula.Var x \<in> set ts"
  shows "x \<in> FV_ptra (PPred p ts)"
proof -
  have "x \<in> (\<Union>t\<in>set ts. Formula.fv_trm t)" by (rule UN_I[OF assms]) simp
  thus ?thesis by (simp del: fv_ptra_simps)
qed

text \<open>The core of the link: under the Var/Const restriction, a fact matching the pattern with
  the tuple of an environment is exactly the fact the environment instantiates the pattern to.\<close>

lemma ptup_match_iff:
  assumes vc: "\<forall>t\<in>set ts. trm.is_Var t \<or> trm.is_Const t"
  shows "(\<exists>w f. Q w \<and> Monitor.match ts w = Some f \<and> ptup p ts m = map (the \<circ> f) (fv_ptra (PPred p ts))) \<longleftrightarrow>
         Q (map (eval_trm m) ts)"
proof
  assume "\<exists>w f. Q w \<and> Monitor.match ts w = Some f \<and> ptup p ts m = map (the \<circ> f) (fv_ptra (PPred p ts))"
  then obtain w f where q: "Q w" and mf: "Monitor.match ts w = Some f"
    and eq: "ptup p ts m = map (the \<circ> f) (fv_ptra (PPred p ts))" by blast
  have w: "map (eval_trm f) ts = w" using match_SomeD[OF mf vc] by blast
  have the_eq: "the (f x) = the (m x)" if "x \<in> FV_ptra (PPred p ts)" for x
    using eq that unfolding ptup_def by (auto simp del: fv_ptra_simps)
  have "map (eval_trm m) ts = map (eval_trm f) ts"
  proof (rule map_cong[OF refl])
    fix t assume t: "t \<in> set ts"
    show "eval_trm m t = eval_trm f t"
    proof (cases t)
      case (Var x)
      have "x \<in> FV_ptra (PPred p ts)" using t Var by (intro Var_FV_PPred) simp
      thus ?thesis using Var the_eq by simp
    qed (use vc t in auto)
  qed
  thus "Q (map (eval_trm m) ts)" using q w by simp
next
  assume q: "Q (map (eval_trm m) ts)"
  let ?w = "map (eval_trm m) ts"
  let ?g = "\<lambda>x. if x \<in> FV_ptra (PPred p ts) then Some (the (m x)) else None"
  have g_eval: "eval_trm ?g t = eval_trm m t" if t: "t \<in> set ts" for t
  proof (cases t)
    case (Var x)
    have "x \<in> FV_ptra (PPred p ts)" using t Var by (intro Var_FV_PPred) simp
    thus ?thesis using Var by simp
  qed (use vc t in auto)
  have gw: "map (eval_trm ?g) ts = ?w" using g_eval by (auto intro: map_cong)
  have dg: "FV_tra (Pred STR '''' ts) \<subseteq> dom ?g"
    by (auto simp: fv_ptra_PPred_tra[symmetric] simp del: fv_ptra_simps split: if_splits)
  obtain f where mf: "Monitor.match ts ?w = Some f"
  proof (cases "Monitor.match ts ?w")
    case None
    from match_NoneD[OF None vc] dg gw show ?thesis by auto
  next
    case (Some f) thus ?thesis by (rule that)
  qed
  have fw: "map (eval_trm f) ts = ?w" using match_SomeD[OF mf vc] by blast
  have "ptup p ts m = map (the \<circ> f) (fv_ptra (PPred p ts))"
    unfolding ptup_def
  proof (rule map_cong[OF refl])
    fix x assume x: "x \<in> set (fv_ptra (PPred p ts))"
    have vx: "Formula.Var x \<in> set ts" by (rule FV_PPred_Var[OF x vc])
    have "eval_trm f (Formula.Var x) = eval_trm m (Formula.Var x)"
      using fw vx by auto
    thus "(the \<circ> m) x = (the \<circ> f) x" by simp
  qed
  thus "\<exists>w f. Q w \<and> Monitor.match ts w = Some f \<and> ptup p ts m = map (the \<circ> f) (fv_ptra (PPred p ts))"
    using q mf by blast
qed

lemma pred_present_ptup:
  assumes vc: "\<forall>t\<in>set ts. trm.is_Var t \<or> trm.is_Const t"
  shows "(ptup p ts m, i) \<in> pred_present p ts \<pi> \<longleftrightarrow> (p, map (eval_trm m) ts) \<in> p\<Gamma> \<pi> i"
  unfolding pred_present_def using ptup_match_iff[OF vc, where Q = "\<lambda>w. (p, w) \<in> p\<Gamma> \<pi> i"] by auto

lemma pred_cl_ptup:
  assumes vc: "\<forall>t\<in>set ts. trm.is_Var t \<or> trm.is_Const t"
  shows "(ptup p ts m, i) \<in> pred_cl p ts \<pi> \<longleftrightarrow> ((p, map (eval_trm m) ts), i) \<in> psettled \<pi>"
  unfolding pred_cl_def ppre_def using ptup_match_iff[OF vc, where Q = "\<lambda>w. ((p, w), i) \<in> psettled \<pi>"] by auto

text \<open>Every tuple the node reports or announces is the tuple of an environment.\<close>

lemma w1_settled_ptup_ex: "(u, i) \<in> w1_settled k p ts \<pi> \<Longrightarrow> \<exists>m. u = ptup p ts m"
  by (cases k) (auto simp: w1_settled_def pred_cl_def ppre_def pred_present_def ptup_def)

lemma pred_present_ptup_ex: "(u, i) \<in> pred_present p ts \<pi> \<Longrightarrow> \<exists>m. u = ptup p ts m"
  by (auto simp: pred_present_def ptup_def)

lemma ptuple_agree_penv_agree:
  assumes ag: "ptuple_agree (fv_ptra (PPred p ts)) (ptup p ts m) v"
  shows "penv_agree (FV_ptra (PPred p ts)) m v"
  unfolding penv_agree_def
proof
  fix x assume x: "x \<in> FV_ptra (PPred p ts)"
  obtain j where j: "j < length (fv_ptra (PPred p ts))" "fv_ptra (PPred p ts) ! j = x"
    using x by (meson in_set_conv_nth)
  have "v ! (fv_ptra (PPred p ts) ! j) = ptup p ts m ! j" using ag j(1) unfolding ptuple_agree_def by blast
  thus "v ! x = the (m x)" using j unfolding ptup_def by (simp del: fv_ptra_simps)
qed

text \<open>A list environment as a partial one.\<close>

lemma ptup_list: "ptup p ts (\<lambda>x. Some (v ! x)) = map ((!) v) (fv_ptra (PPred p ts))"
  by (simp add: ptup_def comp_def del: fv_ptra_simps)

lemma eval_trm_list: "map (eval_trm (\<lambda>x. Some (v ! x))) ts = map (Formula.eval_trm v) ts"
  by (intro map_cong refl peval_trm_agree) (simp add: penv_agree_def)

section \<open>The family the node announces\<close>

definition w1_family :: "pkernel \<Rightarrow> Formula.name \<Rightarrow> Formula.trm list \<Rightarrow>
    (Formula.name \<times> event_data list) ptrace \<Rightarrow> event_data pfamily" where
  "w1_family k p ts \<pi> \<alpha> = (if \<alpha> = PPred p ts then {(m, i). (ptup p ts m, i) \<in> w1_settled k p ts \<pi>} else {})"

theorem w1_family_coherent:
  assumes vc: "\<forall>t\<in>set ts. trm.is_Var t \<or> trm.is_Const t"
  shows "pcoherent \<pi> (w1_family k p ts \<pi>)"
proof -
  have pred: "pcoh_Pred \<pi> (w1_family k p ts \<pi>)"
    unfolding pcoh_Pred_def
  proof (intro allI subrelI)
    fix r ts' m i assume mi: "(m, i) \<in> w1_family k p ts \<pi> (PPred r ts')"
    then have rt: "r = p" "ts' = ts" and s: "(ptup p ts m, i) \<in> w1_settled k p ts \<pi>"
      by (auto simp: w1_family_def split: if_splits)
    show "(m, i) \<in> {(v, i). ((r, map (eval_trm v) ts'), i) \<in> psettled \<pi> \<or> (r, map (eval_trm v) ts') \<in> p\<Gamma> \<pi> i}"
      using s by (cases k) (auto simp: rt w1_settled_def pred_cl_ptup[OF vc] pred_present_ptup[OF vc])
  qed
  show ?thesis unfolding pcoherent_def
    by (intro conjI pred) (simp_all add: pcoh_defs w1_family_def)
qed

text \<open>The presence kernel announces the top of the licence at its node.\<close>

theorem w1_family_presence_top:
  assumes vc: "\<forall>t\<in>set ts. trm.is_Var t \<or> trm.is_Const t"
  shows "w1_family KPresence p ts \<pi> (PPred p ts) = pfinest \<pi> (PPred p ts)"
  by (auto simp: w1_family_def w1_settled_def pred_cl_ptup[OF vc] pred_present_ptup[OF vc])

section \<open>Legal growth\<close>

text \<open>Growth that never puts a fact on a pair already settled.  Admission grows the trace only
  this way, and under it the completions only shrink.  Plain @{const pextends} also allows a fact
  on a settled pair; under that, neither the licence nor the verdict sets of gated formulas are
  monotone.\<close>

definition pgrows :: "'a ptrace \<Rightarrow> 'a ptrace \<Rightarrow> bool" where
  "pgrows \<pi>' \<pi> \<longleftrightarrow> pextends \<pi>' \<pi> \<and> (\<forall>x i. (x, i) \<in> psettled \<pi> \<longrightarrow> x \<in> p\<Gamma> \<pi>' i \<longrightarrow> x \<in> p\<Gamma> \<pi> i)"

lemma pgrows_refl: "pgrows \<pi> \<pi>"
  by (simp add: pgrows_def pextends_refl)

lemma pgrows_trans:
  assumes a: "pgrows \<pi>'' \<pi>'" and b: "pgrows \<pi>' \<pi>"
  shows "pgrows \<pi>'' \<pi>"
  unfolding pgrows_def
proof (intro conjI allI impI)
  show "pextends \<pi>'' \<pi>" using a b unfolding pgrows_def by (blast intro: pextends_trans)
next
  fix x i assume s: "(x, i) \<in> psettled \<pi>" and g: "x \<in> p\<Gamma> \<pi>'' i"
  have s': "(x, i) \<in> psettled \<pi>'" using s b unfolding pgrows_def pextends_def by blast
  have "x \<in> p\<Gamma> \<pi>' i" using s' g a unfolding pgrows_def by blast
  thus "x \<in> p\<Gamma> \<pi> i" using s b unfolding pgrows_def by blast
qed

lemma pembed_pgrows:
  assumes g: "pgrows \<pi>' \<pi>" and emb: "pembed \<pi>' \<sigma>"
  shows "pembed \<pi> \<sigma>"
proof (rule pembed_pextends[OF _ _ emb])
  show "pextends \<pi>' \<pi>" using g by (simp add: pgrows_def)
next
  fix x i assume "(x, i) \<in> psettled \<pi>" "x \<in> p\<Gamma> \<pi>' i"
  thus "x \<in> p\<Gamma> \<pi> i" using g by (simp add: pgrows_def)
qed

lemma pext_pgrows:
  assumes ext: "pext x \<pi> = Some \<pi>'"
  shows "pgrows \<pi>' \<pi>"
proof -
  have e: "pextends \<pi>' \<pi>" by (rule pext_pextends[OF ext])
  have r: "y \<in> p\<Gamma> \<pi> j" if s: "(y, j) \<in> psettled \<pi>" and g: "y \<in> p\<Gamma> \<pi>' j" for y j
  proof (cases x)
    case (PVal q i w)
    have ext': "pext (PVal q i w) \<pi> = Some \<pi>'" using ext PVal by simp
    have val: "((q, w), i) \<notin> psettled \<pi>" using pext_Some_valid[OF ext'] by simp
    show ?thesis using g s val pext_Val_facts(1)[OF ext', of j] by (auto split: if_splits)
  next
    case (PAdv A)
    have ext': "pext (PAdv A) \<pi> = Some \<pi>'" using ext PAdv by simp
    show ?thesis using g pext_Adv_facts(1)[OF ext'] by simp
  next
    case (PTS i t)
    have ext': "pext (PTS i t) \<pi> = Some \<pi>'" using ext PTS by simp
    show ?thesis using g pext_TS_facts(2)[OF ext'] by simp
  qed
  show ?thesis unfolding pgrows_def using e r by blast
qed

lemma adm_effect_pgrows:
  assumes e: "adm_effect x \<pi> \<pi>'"
  shows "pgrows \<pi>' \<pi>"
proof (cases "claim_of (plength \<pi>) x")
  case (Some F) thus ?thesis using e unfolding adm_effect_def pgrows_def pextends_def by auto
next
  case None
  hence "pext (rin (plength \<pi>) x) \<pi> = Some \<pi>' \<or> \<pi>' = \<pi>" using e unfolding adm_effect_def by auto
  thus ?thesis by (auto intro: pext_pgrows pgrows_refl)
qed

section \<open>Runs\<close>

lemma adm_effect_pextends:
  assumes e: "adm_effect x \<pi> \<pi>'"
  shows "pextends \<pi>' \<pi>"
proof (cases "claim_of (plength \<pi>) x")
  case (Some F) thus ?thesis using e unfolding adm_effect_def pextends_def by auto
next
  case None
  hence "pext (rin (plength \<pi>) x) \<pi> = Some \<pi>' \<or> \<pi>' = \<pi>" using e unfolding adm_effect_def by auto
  thus ?thesis by (auto intro: pext_pextends pextends_refl)
qed

lemma pred_present_mono: "pextends \<pi>' \<pi> \<Longrightarrow> pred_present p ts \<pi> \<subseteq> pred_present p ts \<pi>'"
  unfolding pextends_def pred_present_def by blast

lemma pred_cl_mono: "pextends \<pi>' \<pi> \<Longrightarrow> pred_cl p ts \<pi> \<subseteq> pred_cl p ts \<pi>'"
  unfolding pextends_def pred_cl_def ppre_def by blast

lemma w1_settled_mono: "pextends \<pi>' \<pi> \<Longrightarrow> w1_settled k p ts \<pi> \<subseteq> w1_settled k p ts \<pi>'"
  by (cases k) (auto simp: w1_settled_def dest: pred_present_mono pred_cl_mono)

lemma w1_settled_pempty [simp]: "w1_settled k p ts pempty = {}"
  by (cases k) (simp_all add: w1_settled_def)

fun adm_effects :: "rawtok list \<Rightarrow> (Formula.name \<times> event_data list) ptrace \<Rightarrow>
    (Formula.name \<times> event_data list) ptrace \<Rightarrow> bool" where
  "adm_effects [] \<pi> \<pi>' \<longleftrightarrow> \<pi>' = \<pi>"
| "adm_effects (x # xs) \<pi> \<pi>' \<longleftrightarrow> (\<exists>\<pi>1. adm_effect x \<pi> \<pi>1 \<and> adm_effects xs \<pi>1 \<pi>')"

lemma adm_effects_append:
  "adm_effects (xs @ ys) \<pi> \<pi>'' \<longleftrightarrow> (\<exists>\<pi>'. adm_effects xs \<pi> \<pi>' \<and> adm_effects ys \<pi>' \<pi>'')"
  by (induct xs arbitrary: \<pi>) auto

lemma adm_effects_pgrows: "adm_effects xs \<pi> \<pi>' \<Longrightarrow> pgrows \<pi>' \<pi>"
proof (induct xs arbitrary: \<pi>)
  case Nil thus ?case by (simp add: pgrows_refl)
next
  case (Cons x xs)
  then obtain \<pi>1 where e1: "adm_effect x \<pi> \<pi>1" and e2: "adm_effects xs \<pi>1 \<pi>'" by auto
  show ?case by (rule pgrows_trans[OF Cons.hyps[OF e2] adm_effect_pgrows[OF e1]])
qed

text \<open>The admitted trace is determined by the raw stream.\<close>

lemma ptrace_eqI:
  assumes l: "plength \<pi>1 = plength \<pi>2" and g: "\<And>i. p\<Gamma> \<pi>1 i = p\<Gamma> \<pi>2 i"
    and t: "\<And>i. p\<tau> \<pi>1 i = p\<tau> \<pi>2 i" and s: "psettled \<pi>1 = psettled \<pi>2"
  shows "\<pi>1 = \<pi>2"
proof -
  obtain tps1 st1 where r1: "Rep_ptrace \<pi>1 = (tps1, st1)" by fastforce
  obtain tps2 st2 where r2: "Rep_ptrace \<pi>2 = (tps2, st2)" by fastforce
  have len: "length tps1 = length tps2" using l r1 r2 by (simp add: plength.rep_eq)
  have nth: "tps1 ! i = tps2 ! i" if i: "i < length tps1" for i
  proof -
    have "fst (tps1 ! i) = fst (tps2 ! i)" using g[of i] r1 r2 i len by (simp add: p\<Gamma>.rep_eq)
    moreover have "snd (tps1 ! i) = snd (tps2 ! i)" using t[of i] r1 r2 i len by (simp add: p\<tau>.rep_eq)
    ultimately show ?thesis by (simp add: prod_eq_iff)
  qed
  have "tps1 = tps2" using len nth by (simp add: nth_equalityI)
  moreover have "st1 = st2" using s r1 r2 by (simp add: psettled.rep_eq)
  ultimately have "Rep_ptrace \<pi>1 = Rep_ptrace \<pi>2" using r1 r2 by simp
  thus ?thesis by (simp add: Rep_ptrace_inject)
qed

lemma adm_effect_det:
  assumes e1: "adm_effect x \<pi> \<pi>1" and e2: "adm_effect x \<pi> \<pi>2"
  shows "\<pi>1 = \<pi>2"
proof (cases "claim_of (plength \<pi>) x")
  case (Some F)
  have h1: "psettled \<pi>1 = psettled \<pi> \<union> fsem F" "p\<Gamma> \<pi>1 = p\<Gamma> \<pi>" "p\<tau> \<pi>1 = p\<tau> \<pi>" "plength \<pi>1 = plength \<pi>"
    using e1 Some unfolding adm_effect_def by simp_all
  have h2: "psettled \<pi>2 = psettled \<pi> \<union> fsem F" "p\<Gamma> \<pi>2 = p\<Gamma> \<pi>" "p\<tau> \<pi>2 = p\<tau> \<pi>" "plength \<pi>2 = plength \<pi>"
    using e2 Some unfolding adm_effect_def by simp_all
  show ?thesis by (rule ptrace_eqI) (simp_all add: h1 h2)
next
  case None
  have d1: "pext (rin (plength \<pi>) x) \<pi> = Some \<pi>1 \<or> (\<pi>1 = \<pi> \<and> \<not> pvalid_pin (rin (plength \<pi>) x) \<pi>)"
    using e1 None unfolding adm_effect_def by simp
  have d2: "pext (rin (plength \<pi>) x) \<pi> = Some \<pi>2 \<or> (\<pi>2 = \<pi> \<and> \<not> pvalid_pin (rin (plength \<pi>) x) \<pi>)"
    using e2 None unfolding adm_effect_def by simp
  show ?thesis using d1 d2 by (auto dest: pext_Some_valid)
qed

lemma adm_effects_det: "adm_effects xs \<pi> \<pi>1 \<Longrightarrow> adm_effects xs \<pi> \<pi>2 \<Longrightarrow> \<pi>1 = \<pi>2"
proof (induct xs arbitrary: \<pi>)
  case Nil thus ?case by simp
next
  case (Cons x xs)
  from Cons.prems(1) obtain a where a1: "adm_effect x \<pi> a" and a2: "adm_effects xs a \<pi>1" by auto
  from Cons.prems(2) obtain b where b1: "adm_effect x \<pi> b" and b2: "adm_effects xs b \<pi>2" by auto
  have "a = b" by (rule adm_effect_det[OF a1 b1])
  thus ?case using Cons.hyps a2 b2 by blast
qed

fun w1_run :: "pkernel \<Rightarrow> Formula.name \<Rightarrow> Formula.trm list \<Rightarrow> w1state \<Rightarrow> rawtok list \<Rightarrow>
    pout list \<times> areport list \<times> w1state" where
  "w1_run k p ts s [] = ([], [], s)"
| "w1_run k p ts s (x # xs) = (case w1_step k p ts s x of (o1, r1, s1) \<Rightarrow>
     (case w1_run k p ts s1 xs of (os, rs, s2) \<Rightarrow> (o1 @ os, r1 # rs, s2)))"

lemma w1_run_append:
  "w1_run k p ts s (xs @ ys) = (case w1_run k p ts s xs of (o1, r1, s1) \<Rightarrow>
     (case w1_run k p ts s1 ys of (o2, r2, s2) \<Rightarrow> (o1 @ o2, r1 @ r2, s2)))"
  by (induct xs arbitrary: s) (auto split: prod.splits)

text \<open>The outputs of a prefix of the stream are a prefix of the outputs.\<close>

corollary w1_run_prefix:
  assumes "w1_run k p ts s (xs @ ys) = (outs, reps, s')"
  shows "\<exists>o1 r1 s1 o2 r2. w1_run k p ts s xs = (o1, r1, s1) \<and> w1_run k p ts s1 ys = (o2, r2, s') \<and>
    outs = o1 @ o2 \<and> reps = r1 @ r2"
  using assms by (auto simp: w1_run_append split: prod.splits)

theorem w1_run_ok:
  assumes vc: "\<forall>t\<in>set ts. trm.is_Var t \<or> trm.is_Const t"
  shows "w1_inv k p ts \<pi> s \<Longrightarrow> w1_run k p ts s xs = (outs, reps, s') \<Longrightarrow>
    \<exists>\<pi>'. adm_effects xs \<pi> \<pi>' \<and> w1_inv k p ts \<pi>' s' \<and>
      pvalid_outputs (w1_settled k p ts \<pi>) (length (fv_ptra (PPred p ts))) outs \<and>
      pverds outs = pred_present p ts \<pi>' - pred_present p ts \<pi> \<and>
      pclaims outs = w1_settled k p ts \<pi>' - w1_settled k p ts \<pi> \<and>
      pgrows \<pi>' \<pi>"
proof (induct xs arbitrary: \<pi> s outs reps s')
  case Nil thus ?case by (auto simp: pgrows_refl)
next
  case (Cons x xs)
  obtain o1 r1 s1 where st: "w1_step k p ts s x = (o1, r1, s1)" by (cases "w1_step k p ts s x") auto
  obtain os rs s2 where rn: "w1_run k p ts s1 xs = (os, rs, s2)" by (cases "w1_run k p ts s1 xs") auto
  have eq: "outs = o1 @ os" "s' = s2" using Cons.prems(2) st rn by auto
  obtain \<pi>1 where e1: "adm_effect x \<pi> \<pi>1" and i1: "w1_inv k p ts \<pi>1 s1"
    and v1: "pvalid_outputs (w1_settled k p ts \<pi>) (length (fv_ptra (PPred p ts))) o1"
    and d1: "pverds o1 = pred_present p ts \<pi>1 - pred_present p ts \<pi>"
    and c1: "pclaims o1 = w1_settled k p ts \<pi>1 - w1_settled k p ts \<pi>"
    using w1_step_ok[OF vc Cons.prems(1) st] by blast
  obtain \<pi>2 where e2: "adm_effects xs \<pi>1 \<pi>2" and i2: "w1_inv k p ts \<pi>2 s2"
    and v2: "pvalid_outputs (w1_settled k p ts \<pi>1) (length (fv_ptra (PPred p ts))) os"
    and d2: "pverds os = pred_present p ts \<pi>2 - pred_present p ts \<pi>1"
    and c2: "pclaims os = w1_settled k p ts \<pi>2 - w1_settled k p ts \<pi>1"
    and g2: "pgrows \<pi>2 \<pi>1"
    using Cons.hyps[OF i1 rn] by blast
  have g1: "pgrows \<pi>1 \<pi>" by (rule adm_effect_pgrows[OF e1])
  have x1: "pextends \<pi>1 \<pi>" using g1 by (simp add: pgrows_def)
  have x2: "pextends \<pi>2 \<pi>1" using g2 by (simp add: pgrows_def)
  have mp1: "pred_present p ts \<pi> \<subseteq> pred_present p ts \<pi>1" by (rule pred_present_mono[OF x1])
  have mp2: "pred_present p ts \<pi>1 \<subseteq> pred_present p ts \<pi>2" by (rule pred_present_mono[OF x2])
  have ms1: "w1_settled k p ts \<pi> \<subseteq> w1_settled k p ts \<pi>1" by (rule w1_settled_mono[OF x1])
  have ms2: "w1_settled k p ts \<pi>1 \<subseteq> w1_settled k p ts \<pi>2" by (rule w1_settled_mono[OF x2])
  have u1: "w1_settled k p ts \<pi> \<union> pclaims o1 = w1_settled k p ts \<pi>1" using c1 ms1 by blast
  have v: "pvalid_outputs (w1_settled k p ts \<pi>) (length (fv_ptra (PPred p ts))) (o1 @ os)"
    using v1 v2 u1 by (simp add: pvalid_outputs_append_iff)
  have "adm_effects (x # xs) \<pi> \<pi>2" using e1 e2 by auto
  moreover have "pverds (o1 @ os) = pred_present p ts \<pi>2 - pred_present p ts \<pi>" using d1 d2 mp1 mp2 by auto
  moreover have "pclaims (o1 @ os) = w1_settled k p ts \<pi>2 - w1_settled k p ts \<pi>" using c1 c2 ms1 ms2 by auto
  moreover have "pgrows \<pi>2 \<pi>" by (rule pgrows_trans[OF g2 g1])
  ultimately show ?case using i2 v eq by blast
qed

corollary w1_run_init:
  assumes vc: "\<forall>t\<in>set ts. trm.is_Var t \<or> trm.is_Const t"
    and run: "w1_run k p ts w1_init xs = (outs, reps, s)"
  shows "\<exists>\<pi>. adm_effects xs pempty \<pi> \<and> w1_inv k p ts \<pi> s \<and>
    pvalid_outputs {} (length (fv_ptra (PPred p ts))) outs \<and>
    pverds outs = pred_present p ts \<pi> \<and> pclaims outs = w1_settled k p ts \<pi>"
  using w1_run_ok[OF vc w1_inv_init run] by auto

section \<open>Exactly once\<close>

text \<open>The theorems above speak of verdicts and claims as sets.  Over the output list: every
  verdict pair is covered by exactly one verdict token, and every settled pair by exactly one
  claim token.\<close>

fun pvcount :: "pout list \<Rightarrow> event_data list \<Rightarrow> nat \<Rightarrow> nat" where
  "pvcount [] u j = 0"
| "pvcount (OV lo hi t # os) u j = (if t = u \<and> lo \<le> j \<and> j < hi then 1 else 0) + pvcount os u j"
| "pvcount (OC C # os) u j = pvcount os u j"

fun pccount :: "pout list \<Rightarrow> event_data list \<Rightarrow> nat \<Rightarrow> nat" where
  "pccount [] u j = 0"
| "pccount (OV lo hi t # os) u j = pccount os u j"
| "pccount (OC C # os) u j = (if (u, j) \<in> pcset C then 1 else 0) + pccount os u j"

lemma pvcount_append [simp]: "pvcount (xs @ ys) u j = pvcount xs u j + pvcount ys u j"
  by (induct xs u j rule: pvcount.induct) auto

lemma pvcount_pos: "0 < pvcount os u j \<longleftrightarrow> (u, j) \<in> pverds os"
  by (induct os u j rule: pvcount.induct) auto

lemma pccount_pos: "0 < pccount os u j \<longleftrightarrow> (u, j) \<in> pclaims os"
  by (induct os u j rule: pccount.induct) auto

text \<open>Claims: legality alone makes every pair claimed at most once.\<close>

lemma pccount_valid:
  "pvalid_outputs D n os \<Longrightarrow> pccount os u j \<le> 1 \<and> ((u, j) \<in> D \<longrightarrow> pccount os u j = 0)"
  by (induct D n os rule: pvalid_outputs.induct) auto

text \<open>Verdicts: a step emits at most one verdict token, and the steps' verdict sets are
  disjoint by the exact deltas.\<close>

lemma pmatch_length: "length (pmatch p ts w) \<le> 1"
  by (simp add: pmatch_def split: option.splits)

lemma pvcount_map_OV: "pvcount (map (OV i (Suc i)) xs) u j \<le> length xs"
  by (induct xs) auto

lemma pvcount_pred_step_c: "pvcount (fst (pred_step_c p ts s y)) u j \<le> 1"
proof (cases y)
  case (PVal q i w)
  have "pvcount (map (OV i (Suc i)) (pmatch p ts w)) u j \<le> 1"
    using pvcount_map_OV[of i "pmatch p ts w" u j] pmatch_length[of p ts w] by linarith
  thus ?thesis using PVal by (cases "p = q") (simp_all add: pred_step_c_def)
qed (simp_all add: pred_step_c_def)

lemma pvcount_pred_step_p: "pvcount (fst (pred_step_p p ts P y)) u j \<le> 1"
proof (cases y)
  case (PVal q i w)
  have "pvcount (map (OV i (Suc i)) (pmatch p ts w)) u j \<le> 1"
    using pvcount_map_OV[of i "pmatch p ts w" u j] pmatch_length[of p ts w] by linarith
  thus ?thesis using PVal by (cases "p = q") (simp_all add: pred_step_p_def)
qed (simp_all add: pred_step_p_def)

lemma adm_step_length: "length (fst (adm_step s x)) \<le> 1"
proof -
  obtain S P R n where s: "s = (S, P, R, n)" by (cases s) auto
  show ?thesis unfolding s by (cases x) (auto simp: adm_step_def adm_claim_def Let_def)
qed

lemma pvcount_fold_step:
  assumes l: "length ins \<le> 1" and b: "\<And>s y. pvcount (fst (stp s y)) u j \<le> 1"
  shows "pvcount (fst (fold_step stp s ins)) u j \<le> 1"
proof (cases ins)
  case Nil thus ?thesis by simp
next
  case (Cons y ys)
  with l have ys: "ys = []" by simp
  obtain o1 s1 where st: "stp s y = (o1, s1)" by (cases "stp s y")
  have "fst (fold_step stp s ins) = o1" using Cons ys st by simp
  thus ?thesis using b[of s y] st by simp
qed

lemma pvcount_w1_step: "pvcount (fst (w1_step k p ts s x)) u j \<le> 1"
proof -
  obtain sa P where s: "s = (sa, P)" by (cases s)
  obtain ins rep sa' where ad: "adm_step sa x = (ins, rep, sa')" by (cases "adm_step sa x") auto
  have l: "length ins \<le> 1" using adm_step_length[of sa x] ad by simp
  show ?thesis
  proof (cases k)
    case KClaims
    obtain os u0 where fs: "fold_step (pred_step_c p ts) () ins = (os, u0)"
      by (cases "fold_step (pred_step_c p ts) () ins")
    have "pvcount (fst (fold_step (pred_step_c p ts) () ins)) u j \<le> 1"
      using l by (rule pvcount_fold_step) (rule pvcount_pred_step_c)
    hence "pvcount os u j \<le> 1" using fs by simp
    thus ?thesis using s ad KClaims fs by (simp add: w1_step_def)
  next
    case KPresence
    obtain os P' where fs: "fold_step (pred_step_p p ts) P ins = (os, P')"
      by (cases "fold_step (pred_step_p p ts) P ins")
    have "pvcount (fst (fold_step (pred_step_p p ts) P ins)) u j \<le> 1"
      using l by (rule pvcount_fold_step) (rule pvcount_pred_step_p)
    hence "pvcount os u j \<le> 1" using fs by simp
    thus ?thesis using s ad KPresence fs by (simp add: w1_step_def)
  qed
qed

lemma w1_run_vcount:
  assumes vc: "\<forall>t\<in>set ts. trm.is_Var t \<or> trm.is_Const t"
  shows "w1_inv k p ts \<pi> s \<Longrightarrow> w1_run k p ts s xs = (outs, reps, s') \<Longrightarrow>
    pvcount outs u j = (if (u, j) \<in> pverds outs then 1 else 0)"
proof (induct xs arbitrary: \<pi> s outs reps s')
  case Nil thus ?case by simp
next
  case (Cons x xs)
  obtain o1 r1 s1 where st: "w1_step k p ts s x = (o1, r1, s1)" by (cases "w1_step k p ts s x") auto
  obtain os rs s2 where rn: "w1_run k p ts s1 xs = (os, rs, s2)" by (cases "w1_run k p ts s1 xs") auto
  have eq: "outs = o1 @ os" using Cons.prems(2) st rn by auto
  obtain \<pi>1 where i1: "w1_inv k p ts \<pi>1 s1"
    and d1: "pverds o1 = pred_present p ts \<pi>1 - pred_present p ts \<pi>"
    using w1_step_ok[OF vc Cons.prems(1) st] by blast
  obtain \<pi>2 where d2: "pverds os = pred_present p ts \<pi>2 - pred_present p ts \<pi>1"
    using w1_run_ok[OF vc i1 rn] by blast
  have ih: "pvcount os u j = (if (u, j) \<in> pverds os then 1 else 0)" by (rule Cons.hyps[OF i1 rn])
  have b1: "pvcount o1 u j \<le> 1" using pvcount_w1_step[of k p ts s x u j] st by simp
  have c1: "pvcount o1 u j = (if (u, j) \<in> pverds o1 then 1 else 0)"
    using b1 pvcount_pos[of o1 u j] by (cases "pvcount o1 u j") auto
  have disj: "(u, j) \<in> pverds o1 \<Longrightarrow> (u, j) \<notin> pverds os" using d1 d2 by blast
  show ?case using eq c1 ih disj by auto
qed

theorem w1_exactly_once:
  assumes wf: "wf_ptra (PPred p ts)" and run: "w1_run k p ts w1_init xs = (outs, reps, s)"
  shows "\<exists>\<pi>. adm_effects xs pempty \<pi> \<and>
    (\<forall>u j. pvcount outs u j = (if (u, j) \<in> pred_present p ts \<pi> then 1 else 0)) \<and>
    (\<forall>u j. pccount outs u j = (if (u, j) \<in> w1_settled k p ts \<pi> then 1 else 0))"
proof -
  have vc: "\<forall>t\<in>set ts. trm.is_Var t \<or> trm.is_Const t" using wf by auto
  obtain \<pi> where e: "adm_effects xs pempty \<pi>"
    and v: "pvalid_outputs {} (length (fv_ptra (PPred p ts))) outs"
    and pv: "pverds outs = pred_present p ts \<pi>" and pc: "pclaims outs = w1_settled k p ts \<pi>"
    using w1_run_init[OF vc run] by blast
  have vcnt: "pvcount outs u j = (if (u, j) \<in> pred_present p ts \<pi> then 1 else 0)" for u j
    using w1_run_vcount[OF vc w1_inv_init run] pv by simp
  have ccnt: "pccount outs u j = (if (u, j) \<in> w1_settled k p ts \<pi> then 1 else 0)" for u j
  proof -
    have "pccount outs u j \<le> 1" using pccount_valid[OF v] by blast
    thus ?thesis using pccount_pos[of outs u j] pc by (cases "pccount outs u j") auto
  qed
  show ?thesis using e vcnt ccnt by blast
qed

section \<open>The W1 monitor against the specification\<close>

theorem w1_sound_complete:
  assumes wf: "wf_ptra (PPred p ts)" and run: "w1_run k p ts w1_init xs = (outs, reps, s)"
  shows "\<exists>\<pi>. adm_effects xs pempty \<pi> \<and> w1_inv k p ts \<pi> s \<and>
    pvalid_outputs {} (length (fv_ptra (PPred p ts))) outs \<and>
    pverds outs = pred_present p ts \<pi> \<and> pclaims outs = w1_settled k p ts \<pi> \<and>
    pcoherent \<pi> (w1_family k p ts \<pi>) \<and>
    (\<forall>\<sigma> m v i. pembed \<pi> \<sigma> \<longrightarrow> penv_agree (FV_ptra (PPred p ts)) m v \<longrightarrow>
       ((ptup p ts m, i) \<in> pverds outs \<longrightarrow> psat \<sigma> v i (PPred p ts)) \<and>
       ((ptup p ts m, i) \<in> pclaims outs \<longrightarrow> psat \<sigma> v i (PPred p ts) \<longrightarrow> (ptup p ts m, i) \<in> pverds outs))"
proof -
  have vc: "\<forall>t\<in>set ts. trm.is_Var t \<or> trm.is_Const t" using wf by auto
  obtain \<pi> where e: "adm_effects xs pempty \<pi>" and inv: "w1_inv k p ts \<pi> s"
    and v: "pvalid_outputs {} (length (fv_ptra (PPred p ts))) outs"
    and pv: "pverds outs = pred_present p ts \<pi>" and pc: "pclaims outs = w1_settled k p ts \<pi>"
    using w1_run_init[OF vc run] by blast
  have coh: "pcoherent \<pi> (w1_family k p ts \<pi>)" by (rule w1_family_coherent[OF vc])
  have fr: "pfrag pdone (PPred p ts)" by (simp add: pdone_def)
  have main: "((ptup p ts m, i) \<in> pverds outs \<longrightarrow> psat \<sigma> v i (PPred p ts)) \<and>
       ((ptup p ts m, i) \<in> pclaims outs \<longrightarrow> psat \<sigma> v i (PPred p ts) \<longrightarrow> (ptup p ts m, i) \<in> pverds outs)"
    if emb: "pembed \<pi> \<sigma>" and ag: "penv_agree (FV_ptra (PPred p ts)) m v" for \<sigma> m v i
  proof (intro conjI impI)
    note sc = psound_complete[OF coh emb fr, of m i v]
    assume "(ptup p ts m, i) \<in> pverds outs"
    hence "pmon (w1_family k p ts \<pi>) \<pi> m i (PPred p ts)" using pv pred_present_ptup[OF vc] by simp
    thus "psat \<sigma> v i (PPred p ts)" using sc ag by blast
  next
    note sc = psound_complete[OF coh emb fr, of m i v]
    assume c: "(ptup p ts m, i) \<in> pclaims outs" and sat: "psat \<sigma> v i (PPred p ts)"
    have "(m, i) \<in> w1_family k p ts \<pi> (PPred p ts)" using c pc by (simp add: w1_family_def)
    hence "pmon (w1_family k p ts \<pi>) \<pi> m i (PPred p ts)" using sc ag sat by blast
    thus "(ptup p ts m, i) \<in> pverds outs" using pv pred_present_ptup[OF vc] by simp
  qed
  show ?thesis using e inv v pv pc coh main by blast
qed

corollary w1_sound_complete_tuples:
  assumes wf: "wf_ptra (PPred p ts)" and run: "w1_run k p ts w1_init xs = (outs, reps, s)"
  shows "\<exists>\<pi>. adm_effects xs pempty \<pi> \<and>
    pvalid_outputs {} (length (fv_ptra (PPred p ts))) outs \<and>
    pverds outs = pred_present p ts \<pi> \<and> pclaims outs = w1_settled k p ts \<pi> \<and>
    (\<forall>\<sigma>. pembed \<pi> \<sigma> \<longrightarrow>
    (\<forall>u i v. (u, i) \<in> pverds outs \<longrightarrow> ptuple_agree (fv_ptra (PPred p ts)) u v \<longrightarrow>
       psat \<sigma> v i (PPred p ts)) \<and>
    (\<forall>u i v. (u, i) \<in> pclaims outs \<longrightarrow> ptuple_agree (fv_ptra (PPred p ts)) u v \<longrightarrow>
       psat \<sigma> v i (PPred p ts) \<longrightarrow> (u, i) \<in> pverds outs))"
proof -
  obtain \<pi> where e: "adm_effects xs pempty \<pi>"
    and v: "pvalid_outputs {} (length (fv_ptra (PPred p ts))) outs"
    and pv: "pverds outs = pred_present p ts \<pi>" and pc: "pclaims outs = w1_settled k p ts \<pi>"
    and main: "\<forall>\<sigma> m v i. pembed \<pi> \<sigma> \<longrightarrow> penv_agree (FV_ptra (PPred p ts)) m v \<longrightarrow>
       ((ptup p ts m, i) \<in> pverds outs \<longrightarrow> psat \<sigma> v i (PPred p ts)) \<and>
       ((ptup p ts m, i) \<in> pclaims outs \<longrightarrow> psat \<sigma> v i (PPred p ts) \<longrightarrow> (ptup p ts m, i) \<in> pverds outs)"
    using w1_sound_complete[OF wf run] by blast
  have "\<forall>\<sigma>. pembed \<pi> \<sigma> \<longrightarrow>
    (\<forall>u i v. (u, i) \<in> pverds outs \<longrightarrow> ptuple_agree (fv_ptra (PPred p ts)) u v \<longrightarrow>
       psat \<sigma> v i (PPred p ts)) \<and>
    (\<forall>u i v. (u, i) \<in> pclaims outs \<longrightarrow> ptuple_agree (fv_ptra (PPred p ts)) u v \<longrightarrow>
       psat \<sigma> v i (PPred p ts) \<longrightarrow> (u, i) \<in> pverds outs)"
  proof (intro allI impI conjI)
    fix \<sigma> u i v assume emb: "pembed \<pi> \<sigma>" and q: "(u, i) \<in> pverds outs"
      and ag: "ptuple_agree (fv_ptra (PPred p ts)) u v"
    obtain m where u: "u = ptup p ts m" using q pv pred_present_ptup_ex by blast
    have "penv_agree (FV_ptra (PPred p ts)) m v" using ag unfolding u by (rule ptuple_agree_penv_agree)
    thus "psat \<sigma> v i (PPred p ts)" using main emb q u by blast
  next
    fix \<sigma> u i v assume emb: "pembed \<pi> \<sigma>" and q: "(u, i) \<in> pclaims outs"
      and ag: "ptuple_agree (fv_ptra (PPred p ts)) u v" and sat: "psat \<sigma> v i (PPred p ts)"
    obtain m where u: "u = ptup p ts m" using q pc w1_settled_ptup_ex by blast
    have "penv_agree (FV_ptra (PPred p ts)) m v" using ag unfolding u by (rule ptuple_agree_penv_agree)
    thus "(u, i) \<in> pverds outs" using main emb q u sat by blast
  qed
  thus ?thesis using e v pv pc by blast
qed

text \<open>Stated on the MFODL policy.\<close>

corollary w1_sound_complete_mfodl:
  assumes tr: "ptra_of \<psi> = Some (PPred p ts)" and safe: "safe_formula \<psi>"
    and run: "w1_run k p ts w1_init xs = (outs, reps, s)"
  shows "\<exists>\<pi>. adm_effects xs pempty \<pi> \<and>
    pvalid_outputs {} (length (fv_ptra (PPred p ts))) outs \<and>
    (\<forall>v i. (map ((!) v) (fv_ptra (PPred p ts)), i) \<in> pverds outs \<longleftrightarrow>
       (p, map (Formula.eval_trm v) ts) \<in> p\<Gamma> \<pi> i) \<and>
    (\<forall>v i. (map ((!) v) (fv_ptra (PPred p ts)), i) \<in> pclaims outs \<longleftrightarrow>
       ((p, map (Formula.eval_trm v) ts), i) \<in> psettled \<pi> \<or>
       (k = KPresence \<and> (p, map (Formula.eval_trm v) ts) \<in> p\<Gamma> \<pi> i)) \<and>
    (\<forall>\<sigma>. pembed \<pi> \<sigma> \<longrightarrow>
      (\<forall>u i v. (u, i) \<in> pverds outs \<longrightarrow> ptuple_agree (fv_ptra (PPred p ts)) u v \<longrightarrow>
         Formula.sat \<sigma> Map.empty v i \<psi>) \<and>
      (\<forall>u i v. (u, i) \<in> pclaims outs \<longrightarrow> ptuple_agree (fv_ptra (PPred p ts)) u v \<longrightarrow>
         Formula.sat \<sigma> Map.empty v i \<psi> \<longrightarrow> (u, i) \<in> pverds outs))"
proof -
  have wf: "wf_ptra (PPred p ts)" by (rule ptra_of_wf_PPred[OF tr safe])
  have vc: "\<forall>t\<in>set ts. trm.is_Var t \<or> trm.is_Const t" using wf by auto
  have sat: "psat \<sigma> v i (PPred p ts) \<longleftrightarrow> Formula.sat \<sigma> Map.empty v i \<psi>" for \<sigma> v i
    by (rule ptra_of_sat_PPred[OF tr])
  obtain \<pi> where e: "adm_effects xs pempty \<pi>"
    and v: "pvalid_outputs {} (length (fv_ptra (PPred p ts))) outs"
    and pv: "pverds outs = pred_present p ts \<pi>" and pc: "pclaims outs = w1_settled k p ts \<pi>"
    and main: "\<forall>\<sigma>. pembed \<pi> \<sigma> \<longrightarrow>
      (\<forall>u i v. (u, i) \<in> pverds outs \<longrightarrow> ptuple_agree (fv_ptra (PPred p ts)) u v \<longrightarrow>
         psat \<sigma> v i (PPred p ts)) \<and>
      (\<forall>u i v. (u, i) \<in> pclaims outs \<longrightarrow> ptuple_agree (fv_ptra (PPred p ts)) u v \<longrightarrow>
         psat \<sigma> v i (PPred p ts) \<longrightarrow> (u, i) \<in> pverds outs)"
    using w1_sound_complete_tuples[OF wf run] by blast
  have vl: "(map ((!) v) (fv_ptra (PPred p ts)), i) \<in> pverds outs \<longleftrightarrow>
      (p, map (Formula.eval_trm v) ts) \<in> p\<Gamma> \<pi> i" for v i
    using pred_present_ptup[OF vc, where m = "\<lambda>x. Some (v ! x)"] pv
    by (simp add: ptup_list eval_trm_list)
  have cl: "(map ((!) v) (fv_ptra (PPred p ts)), i) \<in> pclaims outs \<longleftrightarrow>
      ((p, map (Formula.eval_trm v) ts), i) \<in> psettled \<pi> \<or>
      (k = KPresence \<and> (p, map (Formula.eval_trm v) ts) \<in> p\<Gamma> \<pi> i)" for v i
    using pred_cl_ptup[OF vc, where m = "\<lambda>x. Some (v ! x)"]
      pred_present_ptup[OF vc, where m = "\<lambda>x. Some (v ! x)"] pc
    by (cases k) (simp_all add: w1_settled_def ptup_list eval_trm_list)
  show ?thesis using e v vl cl main unfolding sat by blast
qed

end
