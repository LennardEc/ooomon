theory PPred
  imports PWire
begin

section \<open>The predicate leaf (wave W1, steps 1 and 2)\<close>

text \<open>The tuple a fact contributes to the node @{term "PPred p ts"}: the values of the
  pattern's variables, in free-variable order, when the fact's arguments match the pattern.\<close>

definition pmatch :: "Formula.name \<Rightarrow> Formula.trm list \<Rightarrow> event_data list \<Rightarrow> event_data list list" where
  "pmatch p ts w = (case Monitor.match ts w of None \<Rightarrow> [] | Some f \<Rightarrow> [map (the \<circ> f) (fv_ptra (PPred p ts))])"

definition pred_new :: "Formula.name \<Rightarrow> Formula.trm list \<Rightarrow> event_data list \<Rightarrow> nat \<Rightarrow> (event_data list \<times> nat) set" where
  "pred_new p ts w i = {(u, i) | u. u \<in> set (pmatch p ts w)}"

text \<open>Pull-back of a set of settled facts: the node pairs whose fact is settled.\<close>

definition ppre :: "Formula.name \<Rightarrow> Formula.trm list \<Rightarrow> ((Formula.name \<times> event_data list) \<times> nat) set \<Rightarrow>
    (event_data list \<times> nat) set" where
  "ppre p ts A = {(u, i). \<exists>w f. ((p, w), i) \<in> A \<and> Monitor.match ts w = Some f \<and>
      u = map (the \<circ> f) (fv_ptra (PPred p ts))}"

definition pred_cl :: "Formula.name \<Rightarrow> Formula.trm list \<Rightarrow> (Formula.name \<times> event_data list) ptrace \<Rightarrow>
    (event_data list \<times> nat) set" where
  "pred_cl p ts \<pi> = ppre p ts (psettled \<pi>)"

definition pred_present :: "Formula.name \<Rightarrow> Formula.trm list \<Rightarrow> (Formula.name \<times> event_data list) ptrace \<Rightarrow>
    (event_data list \<times> nat) set" where
  "pred_present p ts \<pi> = {(u, i). \<exists>w f. (p, w) \<in> p\<Gamma> \<pi> i \<and> Monitor.match ts w = Some f \<and>
      u = map (the \<circ> f) (fv_ptra (PPred p ts))}"

text \<open>The two leaf operations on the abstract carriers (decision D17).\<close>

lift_definition pc_pre :: "Formula.name \<Rightarrow> Formula.trm list \<Rightarrow> event_data fclaim \<Rightarrow> pclaim"
  is ppre .

lift_definition pc_new :: "Formula.name \<Rightarrow> Formula.trm list \<Rightarrow> event_data list \<Rightarrow> nat \<Rightarrow> pclaim"
  is pred_new .

lemmas pc_leaf_rep [simp] = pc_pre.rep_eq pc_new.rep_eq

lemma pred_new_mem:
  "(u, j) \<in> pred_new p ts w i \<longleftrightarrow>
     j = i \<and> (\<exists>f. Monitor.match ts w = Some f \<and> u = map (the \<circ> f) (fv_ptra (PPred p ts)))"
  by (cases "Monitor.match ts w") (auto simp: pred_new_def pmatch_def simp del: fv_ptra_simps)

subsection \<open>The two stations\<close>

text \<open>Claims-only kernel (decision D07, the SS default): stateless.  A fact yields its verdict;
  a claim yields its pull-back, which is already an exact delta because the input claim is
  fresh.\<close>

definition pred_step_c :: "Formula.name \<Rightarrow> Formula.trm list \<Rightarrow> unit \<Rightarrow> event_data ppin \<Rightarrow> pout list \<times> unit" where
  "pred_step_c p ts s x = (case x of
      PVal q i w \<Rightarrow> (if p = q then map (OV i (Suc i)) (pmatch p ts w) else [], ())
    | PAdv A \<Rightarrow> ([OC (pc_pre p ts A)], ())
    | PTS i t \<Rightarrow> ([], ()))"

text \<open>Presence kernel (RSS opt-in): a present fact also settles its own pair.  The store
  @{term P} holds exactly the present pairs not yet settled by a claim (decision L4): a claim
  subtracts them from its pull-back and then drops them.\<close>

definition pred_step_p :: "Formula.name \<Rightarrow> Formula.trm list \<Rightarrow> pclaim \<Rightarrow>
    event_data ppin \<Rightarrow> pout list \<times> pclaim" where
  "pred_step_p p ts P x = (case x of
      PVal q i w \<Rightarrow> (if p = q then (map (OV i (Suc i)) (pmatch p ts w) @ [OC (pc_new p ts w i)],
                                    pc_union P (pc_new p ts w i))
                    else ([], P))
    | PAdv A \<Rightarrow> ([OC (pc_minus (pc_pre p ts A) P)], pc_minus P (pc_pre p ts A))
    | PTS i t \<Rightarrow> ([], P))"

subsection \<open>Matching is injective on Var/Const patterns\<close>

lemma fv_ptra_PPred_tra: "fv_ptra (PPred p ts) = fv_tra (Pred STR '''' ts)"
  by simp

lemma pmatch_args_eq:
  assumes vc: "\<forall>t\<in>set ts. trm.is_Var t \<or> trm.is_Const t"
      and m: "Monitor.match ts w = Some f"
      and m': "Monitor.match ts w' = Some f'"
      and eq: "map (the \<circ> f) (fv_ptra (PPred p ts)) = map (the \<circ> f') (fv_ptra (PPred p ts))"
  shows "w = w'"
proof -
  have sd: "dom f = FV_tra (Pred STR '''' ts)" "map (eval_trm f) ts = w"
    using match_SomeD[OF m vc] by auto
  have sd': "dom f' = FV_tra (Pred STR '''' ts)" "map (eval_trm f') ts = w'"
    using match_SomeD[OF m' vc] by auto
  have ff': "f x = f' x" if xf: "x \<in> FV_tra (Pred STR '''' ts)" for x
  proof -
    have "\<forall>t\<in>set (fv_tra (Pred STR '''' ts)). (the \<circ> f) t = (the \<circ> f') t"
      using eq by (simp only: fv_ptra_PPred_tra map_eq_conv)
    then have "the (f x) = the (f' x)" using xf by (auto simp: comp_def)
    moreover have "f x \<noteq> None" "f' x \<noteq> None" using sd(1) sd'(1) xf by (auto simp: domIff)
    ultimately show ?thesis by (cases "f x"; cases "f' x") auto
  qed
  have "map (eval_trm f) ts = map (eval_trm f') ts"
    by (intro map_cong refl eval_trm_cong ballI ff') (auto simp: fv_tra_def)
  then show ?thesis using sd(2) sd'(2) by simp
qed

subsection \<open>How each token moves the three sets\<close>

lemma pred_present_Val:
  assumes ext: "pext (PVal q i w) \<pi> = Some \<pi>'"
  shows "pred_present p ts \<pi>' = pred_present p ts \<pi> \<union> (if p = q then pred_new p ts w i else {})"
proof (intro set_eqI iffI)
  have gam: "p\<Gamma> \<pi>' j = (if j = i then insert (q, w) (p\<Gamma> \<pi> j) else p\<Gamma> \<pi> j)" for j
    by (rule pext_Val_facts(1)[OF ext])
  fix y assume "y \<in> pred_present p ts \<pi>'"
  then obtain u j w' f where y: "y = (u, j)" and g: "(p, w') \<in> p\<Gamma> \<pi>' j"
    and mf: "Monitor.match ts w' = Some f" and uf: "u = map (the \<circ> f) (fv_ptra (PPred p ts))"
    unfolding pred_present_def by auto
  show "y \<in> pred_present p ts \<pi> \<union> (if p = q then pred_new p ts w i else {})"
  proof (cases "(p, w') \<in> p\<Gamma> \<pi> j")
    case True thus ?thesis unfolding y pred_present_def using mf uf by auto
  next
    case False
    with g gam have ji: "j = i" and pq: "p = q" and wv: "w' = w" by (auto split: if_splits)
    show ?thesis unfolding y ji using mf uf pq wv by (auto simp: pred_new_def pmatch_def)
  qed
next
  have gam: "p\<Gamma> \<pi>' j = (if j = i then insert (q, w) (p\<Gamma> \<pi> j) else p\<Gamma> \<pi> j)" for j
    by (rule pext_Val_facts(1)[OF ext])
  fix y assume "y \<in> pred_present p ts \<pi> \<union> (if p = q then pred_new p ts w i else {})"
  then consider "y \<in> pred_present p ts \<pi>" | "p = q" "y \<in> pred_new p ts w i"
    by (auto split: if_splits)
  then show "y \<in> pred_present p ts \<pi>'"
  proof cases
    case 1
    then obtain u j w' f where y: "y = (u, j)" and g: "(p, w') \<in> p\<Gamma> \<pi> j"
      and mf: "Monitor.match ts w' = Some f" and uf: "u = map (the \<circ> f) (fv_ptra (PPred p ts))"
      unfolding pred_present_def by auto
    have "(p, w') \<in> p\<Gamma> \<pi>' j" using g gam by auto
    then show ?thesis unfolding y pred_present_def using mf uf by auto
  next
    case 2
    obtain u j where yu: "y = (u, j)" by (cases y)
    obtain f where mf: "Monitor.match ts w = Some f"
      and y: "y = (map (the \<circ> f) (fv_ptra (PPred p ts)), i)"
      using 2(2) pred_new_mem[of u j p ts w i] yu by blast
    have "(p, w) \<in> p\<Gamma> \<pi>' i" using gam 2(1) by simp
    then show ?thesis unfolding y pred_present_def using mf by auto
  qed
qed

lemma pred_present_Adv:
  assumes "pext (PAdv A) \<pi> = Some \<pi>'" shows "pred_present p ts \<pi>' = pred_present p ts \<pi>"
  using pext_Adv_facts(1)[OF assms] by (simp add: pred_present_def)

lemma pred_present_TS:
  assumes "pext (PTS i t) \<pi> = Some \<pi>'" shows "pred_present p ts \<pi>' = pred_present p ts \<pi>"
  using pext_TS_facts(2)[OF assms] by (simp add: pred_present_def)

lemma pred_cl_Val: "pext (PVal q i w) \<pi> = Some \<pi>' \<Longrightarrow> pred_cl p ts \<pi>' = pred_cl p ts \<pi>"
  unfolding pred_cl_def using pext_Val_facts(3) by metis

lemma pred_cl_TS: "pext (PTS i t) \<pi> = Some \<pi>' \<Longrightarrow> pred_cl p ts \<pi>' = pred_cl p ts \<pi>"
  unfolding pred_cl_def using pext_TS_facts(3) by metis

lemma ppre_Un: "ppre p ts (A \<union> B) = ppre p ts A \<union> ppre p ts B"
  unfolding ppre_def by blast

lemma pred_cl_Adv: "pext (PAdv A) \<pi> = Some \<pi>' \<Longrightarrow> pred_cl p ts \<pi>' = pred_cl p ts \<pi> \<union> ppre p ts (fcset A)"
  unfolding pred_cl_def using pext_Adv_facts(4) ppre_Un by metis

subsection \<open>Disjointness, from injectivity\<close>

lemma ppre_disj:
  assumes vc: "\<forall>t\<in>set ts. trm.is_Var t \<or> trm.is_Const t" and d: "A \<inter> B = {}"
  shows "ppre p ts A \<inter> ppre p ts B = {}"
proof (rule equals0I)
  fix y assume "y \<in> ppre p ts A \<inter> ppre p ts B"
  then obtain u i w f w' f' where y: "y = (u, i)"
    and a: "((p, w), i) \<in> A" and m: "Monitor.match ts w = Some f" and uf: "u = map (the \<circ> f) (fv_ptra (PPred p ts))"
    and b: "((p, w'), i) \<in> B" and m': "Monitor.match ts w' = Some f'" and uf': "u = map (the \<circ> f') (fv_ptra (PPred p ts))"
    unfolding ppre_def by blast
  have "w = w'" by (rule pmatch_args_eq[OF vc m m']) (use uf uf' in simp)
  thus False using a b d by blast
qed

lemma pred_new_present_disj:
  assumes vc: "\<forall>t\<in>set ts. trm.is_Var t \<or> trm.is_Const t" and nw: "(p, w) \<notin> p\<Gamma> \<pi> i"
  shows "pred_new p ts w i \<inter> pred_present p ts \<pi> = {}"
proof (rule equals0I)
  fix y assume yy: "y \<in> pred_new p ts w i \<inter> pred_present p ts \<pi>"
  obtain u j where yu: "y = (u, j)" by (cases y)
  obtain f where ji: "j = i" and m: "Monitor.match ts w = Some f"
    and uf: "u = map (the \<circ> f) (fv_ptra (PPred p ts))"
    using yy yu pred_new_mem[of u j p ts w i] by blast
  obtain w' f' where g: "(p, w') \<in> p\<Gamma> \<pi> i" and m': "Monitor.match ts w' = Some f'"
    and uf': "u = map (the \<circ> f') (fv_ptra (PPred p ts))"
    using yy yu ji unfolding pred_present_def by blast
  have "w = w'" by (rule pmatch_args_eq[OF vc m m']) (use uf uf' in simp)
  thus False using g nw by simp
qed

lemma pred_new_cl_disj:
  assumes vc: "\<forall>t\<in>set ts. trm.is_Var t \<or> trm.is_Const t" and ns: "((p, w), i) \<notin> psettled \<pi>"
  shows "pred_new p ts w i \<inter> pred_cl p ts \<pi> = {}"
proof (rule equals0I)
  fix y assume yy: "y \<in> pred_new p ts w i \<inter> pred_cl p ts \<pi>"
  obtain u j where yu: "y = (u, j)" by (cases y)
  obtain f where ji: "j = i" and m: "Monitor.match ts w = Some f"
    and uf: "u = map (the \<circ> f) (fv_ptra (PPred p ts))"
    using yy yu pred_new_mem[of u j p ts w i] by blast
  obtain w' f' where s: "((p, w'), i) \<in> psettled \<pi>" and m': "Monitor.match ts w' = Some f'"
    and uf': "u = map (the \<circ> f') (fv_ptra (PPred p ts))"
    using yy yu ji unfolding pred_cl_def ppre_def by blast
  have "w = w'" by (rule pmatch_args_eq[OF vc m m']) (use uf uf' in simp)
  thus False using s ns by simp
qed

subsection \<open>Point verdict tokens\<close>

lemma pverds_points: "pverds (map (OV i (Suc i)) us) = {(u, i) | u. u \<in> set us}"
  by (induct us) auto

lemma pclaims_points [simp]: "pclaims (map (OV i (Suc i)) us) = {}"
  by (induct us) auto

lemma pvalid_points:
  "pvalid_outputs D n (map (OV i (Suc i)) us) \<longleftrightarrow> (\<forall>u \<in> set us. length u = n \<and> (u, i) \<notin> D)"
  by (induct us) (auto simp: less_Suc_eq_le dest: le_antisym)

lemma pverds_pmatch: "pverds (map (OV i (Suc i)) (pmatch p ts w)) = pred_new p ts w i"
  unfolding pverds_points pred_new_def by simp

lemma pmatch_length: "u \<in> set (pmatch p ts w) \<Longrightarrow> length u = length (fv_ptra (PPred p ts))"
  by (auto simp: pmatch_def split: option.splits)

lemma pred_new_length: "(u, j) \<in> pred_new p ts w i \<Longrightarrow> length u = length (fv_ptra (PPred p ts))"
  by (auto simp: pred_new_def pmatch_length)

lemma ppre_length: "(u, j) \<in> ppre p ts A \<Longrightarrow> length u = length (fv_ptra (PPred p ts))"
  by (auto simp: ppre_def)

subsection \<open>Correctness of the two kernels against the contract (decision L1)\<close>

theorem pred_c_ok:
  assumes vc: "\<forall>t\<in>set ts. trm.is_Var t \<or> trm.is_Const t"
  shows "pleaf_ok (\<lambda>_ _. True) (pred_cl p ts) (pred_present p ts) (length (fv_ptra (PPred p ts)))
           (pred_step_c p ts)"
proof (rule pleaf_okI)
  fix \<pi> \<pi>' x s out s'
  assume ext: "pext x \<pi> = Some \<pi>'" and st: "pred_step_c p ts s x = (out, s')"
  let ?n = "length (fv_ptra (PPred p ts))"
  show "True \<and> pvalid_outputs (pred_cl p ts \<pi>) ?n out \<and>
        pverds out = pred_present p ts \<pi>' - pred_present p ts \<pi> \<and>
        pclaims out = pred_cl p ts \<pi>' - pred_cl p ts \<pi> \<and>
        pred_present p ts \<pi> \<subseteq> pred_present p ts \<pi>' \<and> pred_cl p ts \<pi> \<subseteq> pred_cl p ts \<pi>'"
  proof (cases x)
    case (PVal q i w)
    have ext': "pext (PVal q i w) \<pi> = Some \<pi>'" using ext PVal by simp
    have vl: "(q, w) \<notin> p\<Gamma> \<pi> i" "((q, w), i) \<notin> psettled \<pi>"
      using pext_Some_valid[OF ext'] by simp_all
    have out: "out = (if p = q then map (OV i (Suc i)) (pmatch p ts w) else [])"
      using st PVal by (simp add: pred_step_c_def)
    have pres: "pred_present p ts \<pi>' = pred_present p ts \<pi> \<union> (if p = q then pred_new p ts w i else {})"
      by (rule pred_present_Val[OF ext'])
    have cl: "pred_cl p ts \<pi>' = pred_cl p ts \<pi>" by (rule pred_cl_Val[OF ext'])
    show ?thesis
    proof (cases "p = q")
      case False thus ?thesis using out pres cl by simp
    next
      case True
      have d1: "pred_new p ts w i \<inter> pred_present p ts \<pi> = {}"
        using pred_new_present_disj[OF vc] vl(1) True by simp
      have d2: "pred_new p ts w i \<inter> pred_cl p ts \<pi> = {}"
        using pred_new_cl_disj[OF vc] vl(2) True by simp
      have vo: "pvalid_outputs (pred_cl p ts \<pi>) ?n out"
        unfolding out using True d2 pmatch_length
        by (auto simp: pvalid_points pred_new_def)
      show ?thesis using True out pres cl d1 vo by (auto simp: pverds_pmatch)
    qed
  next
    case (PAdv A)
    have ext': "pext (PAdv A) \<pi> = Some \<pi>'" using ext PAdv by simp
    have fr: "fcset A \<inter> psettled \<pi> = {}" using pext_Some_valid[OF ext'] by simp
    have out: "out = [OC (pc_pre p ts A)]" using st PAdv by (simp add: pred_step_c_def)
    have pres: "pred_present p ts \<pi>' = pred_present p ts \<pi>" by (rule pred_present_Adv[OF ext'])
    have cl: "pred_cl p ts \<pi>' = pred_cl p ts \<pi> \<union> ppre p ts (fcset A)" by (rule pred_cl_Adv[OF ext'])
    have d: "ppre p ts (fcset A) \<inter> pred_cl p ts \<pi> = {}"
      unfolding pred_cl_def by (rule ppre_disj[OF vc fr])
    show ?thesis using out pres cl d by (auto dest: ppre_length)
  next
    case (PTS i t)
    have ext': "pext (PTS i t) \<pi> = Some \<pi>'" using ext PTS by simp
    have out: "out = []" using st PTS by (simp add: pred_step_c_def)
    show ?thesis using out pred_present_TS[OF ext'] pred_cl_TS[OF ext'] by simp
  qed
qed

theorem pred_p_ok:
  assumes vc: "\<forall>t\<in>set ts. trm.is_Var t \<or> trm.is_Const t"
  shows "pleaf_ok (\<lambda>\<pi> P. pcset P = pred_present p ts \<pi> - pred_cl p ts \<pi>)
           (\<lambda>\<pi>. pred_cl p ts \<pi> \<union> pred_present p ts \<pi>) (pred_present p ts)
           (length (fv_ptra (PPred p ts))) (pred_step_p p ts)"
proof (rule pleaf_okI)
  fix \<pi> \<pi>' x P out P'
  assume inv: "pcset P = pred_present p ts \<pi> - pred_cl p ts \<pi>"
    and ext: "pext x \<pi> = Some \<pi>'" and st: "pred_step_p p ts P x = (out, P')"
  let ?n = "length (fv_ptra (PPred p ts))"
  let ?S = "\<lambda>\<rho>. pred_cl p ts \<rho> \<union> pred_present p ts \<rho>"
  show "pcset P' = pred_present p ts \<pi>' - pred_cl p ts \<pi>' \<and> pvalid_outputs (?S \<pi>) ?n out \<and>
        pverds out = pred_present p ts \<pi>' - pred_present p ts \<pi> \<and>
        pclaims out = ?S \<pi>' - ?S \<pi> \<and>
        pred_present p ts \<pi> \<subseteq> pred_present p ts \<pi>' \<and> ?S \<pi> \<subseteq> ?S \<pi>'"
  proof (cases x)
    case (PVal q i w)
    have ext': "pext (PVal q i w) \<pi> = Some \<pi>'" using ext PVal by simp
    have vl: "(q, w) \<notin> p\<Gamma> \<pi> i" "((q, w), i) \<notin> psettled \<pi>"
      using pext_Some_valid[OF ext'] by simp_all
    have pres: "pred_present p ts \<pi>' = pred_present p ts \<pi> \<union> (if p = q then pred_new p ts w i else {})"
      by (rule pred_present_Val[OF ext'])
    have cl: "pred_cl p ts \<pi>' = pred_cl p ts \<pi>" by (rule pred_cl_Val[OF ext'])
    show ?thesis
    proof (cases "p = q")
      case False
      have "out = []" "P' = P" using st PVal False by (simp_all add: pred_step_p_def)
      thus ?thesis using False pres cl inv by simp
    next
      case True
      have out: "out = map (OV i (Suc i)) (pmatch p ts w) @ [OC (pc_new p ts w i)]"
        and P': "P' = pc_union P (pc_new p ts w i)"
        using st PVal True by (simp_all add: pred_step_p_def)
      have d1: "pred_new p ts w i \<inter> pred_present p ts \<pi> = {}"
        using pred_new_present_disj[OF vc] vl(1) True by simp
      have d2: "pred_new p ts w i \<inter> pred_cl p ts \<pi> = {}"
        using pred_new_cl_disj[OF vc] vl(2) True by simp
      have vo: "pvalid_outputs (?S \<pi>) ?n out"
        unfolding out pvalid_outputs_append_iff using d1 d2 pmatch_length
        by (auto simp: pvalid_points pred_new_def)
      show ?thesis using True out P' pres cl d1 d2 vo inv by (auto simp: pverds_pmatch)
    qed
  next
    case (PAdv A)
    have ext': "pext (PAdv A) \<pi> = Some \<pi>'" using ext PAdv by simp
    have fr: "fcset A \<inter> psettled \<pi> = {}" using pext_Some_valid[OF ext'] by simp
    have out: "out = [OC (pc_minus (pc_pre p ts A) P)]" and P': "P' = pc_minus P (pc_pre p ts A)"
      using st PAdv by (simp_all add: pred_step_p_def)
    have pres: "pred_present p ts \<pi>' = pred_present p ts \<pi>" by (rule pred_present_Adv[OF ext'])
    have cl: "pred_cl p ts \<pi>' = pred_cl p ts \<pi> \<union> ppre p ts (fcset A)" by (rule pred_cl_Adv[OF ext'])
    have d: "ppre p ts (fcset A) \<inter> pred_cl p ts \<pi> = {}"
      unfolding pred_cl_def by (rule ppre_disj[OF vc fr])
    show ?thesis using out P' pres cl d inv by (auto dest: ppre_length)
  next
    case (PTS i t)
    have ext': "pext (PTS i t) \<pi> = Some \<pi>'" using ext PTS by simp
    have "out = []" "P' = P" using st PTS by (simp_all add: pred_step_p_def)
    thus ?thesis using pred_present_TS[OF ext'] pred_cl_TS[OF ext'] inv by simp
  qed
qed

text \<open>Both kernels start from the empty trace with their initial states.\<close>

lemma pred_present_pempty [simp]: "pred_present p ts pempty = {}"
  by (simp add: pred_present_def p\<Gamma>.rep_eq pempty.rep_eq)

lemma pred_cl_pempty [simp]: "pred_cl p ts pempty = {}"
  by (simp add: pred_cl_def ppre_def psettled.rep_eq pempty.rep_eq)

end
