theory PProtocol
  imports PClaim
begin

text \<open>The input protocol on the open-tail trace.  Transcribed from Progress's
  @{text BaseRefined} (protocol section) with the "p" prefix and the constructors renamed
  @{text PVal}/@{text PAdv}/@{text PTS}, and with ONE edit (decision D03a, open tails): a claim is
  legal iff it is fresh, with no bound by the recorded length.  The extension proof therefore no
  longer has to keep settled pairs below the length.\<close>

datatype 'a ppin = PVal Formula.name (ptp_of: tp) "'a list" | PAdv "'a fclaim" | is_PTS: PTS (ptp_of: tp) ts

lemma plower_ge_le_r: "k \<le> i \<Longrightarrow> p\<tau> \<pi> k = Some s \<Longrightarrow> s \<le> plower \<pi> i"
  unfolding plower_def by (subst Max_ge_iff) (fastforce simp: Option.these_def)+

lemma pupper_le_ge_r:
  assumes a: "i \<le> k" and b: "k < plength \<pi>" and c: "p\<tau> \<pi> k = Some s"
  shows "pupper \<pi> i \<le> enat s"
proof -
  have fin: "finite {x. i \<le> x \<and> x < plength \<pi>}"
    by (rule finite_subset[of _ "{..< plength \<pi>}"]) auto
  have mem: "enat s \<in> insert \<infinity> (enat ` Option.these (p\<tau> \<pi> ` {x. i \<le> x \<and> x < plength \<pi>}))"
    using a b c by (fastforce simp: Option.these_def image_iff)
  show ?thesis
    unfolding pupper_def
    by (intro Min_le) (use fin mem in \<open>auto simp: Option.these_def\<close>)
qed

fun pvalid_pin :: "'a ppin \<Rightarrow> (Formula.name \<times> 'a list) ptrace \<Rightarrow> bool" where
  "pvalid_pin (ppin.PVal p i v) \<pi> = ((p, v) \<notin> p\<Gamma> \<pi> i \<and> ((p, v), i) \<notin> psettled \<pi>)"
| "pvalid_pin (ppin.PAdv A) \<pi> = (fcset A \<inter> psettled \<pi> = {})"
| "pvalid_pin (ppin.PTS i t) \<pi> = (p\<tau> \<pi> i = None \<and> plower \<pi> i \<le> t \<and> enat t \<le> pupper \<pi> i)"

lift_definition pext ::
  "'a ppin \<Rightarrow> (Formula.name \<times> 'a list) ptrace \<Rightarrow> (Formula.name \<times> 'a list) ptrace option" is
  "\<lambda>x (tps, st). if pvalid_pin x (Abs_ptrace (tps, st))
     then Some (case x of
       ppin.PVal p i v \<Rightarrow> (safe_list_update tps i (map_prod (insert (p, v)) id), st)
     | ppin.PAdv A \<Rightarrow> (tps, st \<union> fcset A)
     | ppin.PTS i t \<Rightarrow> (safe_list_update tps i (map_prod id (case_option (Some t) Some)), st))
     else None"
proof (goal_cases)
  case (1 x prod)
  obtain tps st where prod: "prod = (tps, st)" by fastforce
  let ?\<pi> = "Abs_ptrace (tps, st)"
  from 1 prod have srt: "sorted (map (the \<circ> snd) (filter (\<lambda>y. snd y \<noteq> None) tps))" by auto
  have rt: "\<And>j. p\<tau> ?\<pi> j = (if j < length tps then snd (tps ! j) else None)"
    using 1 prod by (simp add: p\<tau>.abs_eq eq_onp_def)
  have rl: "plength ?\<pi> = length tps"
    using 1 prod by (simp add: plength.abs_eq eq_onp_def)
  show ?case
  proof (cases "pvalid_pin x ?\<pi>")
    case False
    with prod show ?thesis by simp
  next
    case valid: True
    show ?thesis
    proof (cases x)
      case (PAdv A)
      show ?thesis using prod valid PAdv srt by fastforce
    next
      case (PVal p i v)
      let ?u = "safe_list_update tps i (map_prod (insert (p, v)) id)"
      have filteq: "map (the \<circ> snd) (filter (\<lambda>y. \<exists>z. snd y = Some z) ?u)
                  = map (the \<circ> snd) (filter (\<lambda>y. \<exists>z. snd y = Some z) tps)"
      proof (cases "i < length tps")
        case True
        then have "?u = tps[i := map_prod (insert (p, v)) id (tps ! i)]"
          by (simp add: safe_list_update_def)
        then show ?thesis using True by (simp add: map_filter_list_update)
      next
        case False
        then have "?u = (tps @ replicate (i - length tps) ({}, None)) @ [({(p, v)}, None)]"
          by (simp add: safe_list_update_def map_prod_def)
        then show ?thesis by simp
      qed
      have g2: "sorted (map (the \<circ> snd) (filter (\<lambda>y. \<exists>z. snd y = Some z) ?u))"
        using srt filteq by simp
      show ?thesis using prod valid PVal g2 by auto
    next
      case (PTS i t)
      let ?u = "safe_list_update tps i (map_prod id (case_option (Some t) Some))"
      from valid PTS have tnone: "p\<tau> ?\<pi> i = None"
        and lo: "plower ?\<pi> i \<le> t" and hi: "enat t \<le> pupper ?\<pi> i" by simp_all
      have bound_le: "\<And>k s. k \<le> i \<Longrightarrow> p\<tau> ?\<pi> k = Some s \<Longrightarrow> s \<le> t"
      proof -
        fix k s assume a: "k \<le> i" and c: "p\<tau> ?\<pi> k = Some s"
        have "s \<le> plower ?\<pi> i" using a c by (meson plower_ge_le_r)
        from order_trans[OF this lo] show "s \<le> t" .
      qed
      have bound_ge: "\<And>k s. i \<le> k \<Longrightarrow> k < length tps \<Longrightarrow> p\<tau> ?\<pi> k = Some s \<Longrightarrow> t \<le> s"
      proof -
        fix k s assume a: "i \<le> k" and b: "k < length tps" and c: "p\<tau> ?\<pi> k = Some s"
        have "k < plength ?\<pi>" using b rl by simp
        hence "pupper ?\<pi> i \<le> enat s" using a c by (meson pupper_le_ge_r)
        from order_trans[OF hi this] show "t \<le> s" by simp
      qed
      show ?thesis
      proof (cases "i < length tps")
        case True
        have si: "snd (tps ! i) = None" using tnone True unfolding rt by (simp split: if_splits)
        have u_eq: "?u = take i tps @ (fst (tps ! i), Some t) # drop (Suc i) tps"
          using True si
          by (simp add: safe_list_update_def upd_conv_take_nth_drop map_prod_def prod.case_eq_if)
        have dropi: "drop i tps = tps ! i # drop (Suc i) tps"
          using True by (simp add: Cons_nth_drop_Suc)
        have kn_split: "map (the \<circ> snd) (filter (\<lambda>y. snd y \<noteq> None) tps)
             = map (the \<circ> snd) (filter (\<lambda>y. snd y \<noteq> None) (take i tps))
             @ map (the \<circ> snd) (filter (\<lambda>y. snd y \<noteq> None) (drop (Suc i) tps))"
        proof -
          have "filter (\<lambda>y. snd y \<noteq> None) tps
              = filter (\<lambda>y. snd y \<noteq> None) (take i tps) @ filter (\<lambda>y. snd y \<noteq> None) (drop i tps)"
            by (metis append_take_drop_id filter_append)
          thus ?thesis using dropi si by simp
        qed
        have kn_u: "map (the \<circ> snd) (filter (\<lambda>y. snd y \<noteq> None) ?u)
             = map (the \<circ> snd) (filter (\<lambda>y. snd y \<noteq> None) (take i tps))
             @ t # map (the \<circ> snd) (filter (\<lambda>y. snd y \<noteq> None) (drop (Suc i) tps))"
          by (simp add: u_eq o_def)
        have before_le: "\<forall>y \<in> set (map (the \<circ> snd) (filter (\<lambda>y. snd y \<noteq> None) (take i tps))). y \<le> t"
        proof (intro ballI)
          fix y assume "y \<in> set (map (the \<circ> snd) (filter (\<lambda>y. snd y \<noteq> None) (take i tps)))"
          then obtain m where m: "m < i" "m < length tps" "snd (tps ! m) = Some y"
            using kn_set_take by fast
          have "m \<le> i" using m(1) by simp
          moreover have "p\<tau> ?\<pi> m = Some y" using m by (simp add: rt)
          ultimately show "y \<le> t" by (rule bound_le)
        qed
        have after_ge: "\<forall>y \<in> set (map (the \<circ> snd) (filter (\<lambda>y. snd y \<noteq> None) (drop (Suc i) tps))). t \<le> y"
        proof (intro ballI)
          fix y assume "y \<in> set (map (the \<circ> snd) (filter (\<lambda>y. snd y \<noteq> None) (drop (Suc i) tps)))"
          then obtain m where m: "Suc i \<le> m" "m < length tps" "snd (tps ! m) = Some y"
            using kn_set_drop by fast
          have "i \<le> m" using m(1) by simp
          moreover have "m < length tps" using m(2) .
          moreover have "p\<tau> ?\<pi> m = Some y" using m by (simp add: rt)
          ultimately show "t \<le> y" by (rule bound_ge)
        qed
        have g2: "sorted (map (the \<circ> snd) (filter (\<lambda>y. snd y \<noteq> None) ?u))"
          unfolding kn_u
          by (rule sorted_insert_mid) (use srt[unfolded kn_split] before_le after_ge in simp_all)
        show ?thesis using prod valid PTS g2 by auto
      next
        case False
        have u_eq2: "?u = (tps @ replicate (i - length tps) ({}, None)) @ [({}, Some t)]"
          using False by (simp add: safe_list_update_def map_prod_def)
        have kn_u2: "map (the \<circ> snd) (filter (\<lambda>y. snd y \<noteq> None) ?u)
                   = map (the \<circ> snd) (filter (\<lambda>y. snd y \<noteq> None) tps) @ [t]"
          by (simp add: u_eq2 o_def filter_empty_conv)
        have allkn_le: "\<forall>y \<in> set (map (the \<circ> snd) (filter (\<lambda>y. snd y \<noteq> None) tps)). y \<le> t"
        proof (intro ballI)
          fix y assume "y \<in> set (map (the \<circ> snd) (filter (\<lambda>y. snd y \<noteq> None) tps))"
          then obtain m where m: "m < length tps" "snd (tps ! m) = Some y"
            using kn_set_nth by fast
          have "m \<le> i" using m(1) False by simp
          moreover have "p\<tau> ?\<pi> m = Some y" using m by (simp add: rt)
          ultimately show "y \<le> t" by (rule bound_le)
        qed
        have g2: "sorted (map (the \<circ> snd) (filter (\<lambda>y. snd y \<noteq> None) ?u))"
          unfolding kn_u2
          by (rule sorted_insert_mid[where b="[]"]) (use srt allkn_le in simp_all)
        show ?thesis using prod valid PTS g2 by auto
      qed
    qed
  qed
qed

fun pexts :: "'a ppin list \<Rightarrow> (Formula.name \<times> 'a list) ptrace \<Rightarrow> (Formula.name \<times> 'a list) ptrace option" where
  "pexts [] \<pi> = Some \<pi>"
| "pexts (x # xs) \<pi> = (case pext x \<pi> of None \<Rightarrow> None | Some \<pi>1 \<Rightarrow> pexts xs \<pi>1)"

lemma pext_Some_valid:
  assumes ext: "pext x \<pi> = Some \<pi>'"
  shows "pvalid_pin x \<pi>"
proof (rule ccontr)
  assume nv: "\<not> pvalid_pin x \<pi>"
  obtain tps st where rep: "Rep_ptrace \<pi> = (tps, st)" by fastforce
  have abs: "Abs_ptrace (tps, st) = \<pi>" using rep by (metis Rep_ptrace_inverse)
  have "map_option Rep_ptrace (pext x \<pi>) = None"
    unfolding pext.rep_eq rep using nv by (simp add: abs)
  thus False using ext by simp
qed

lemma pext_valid_Some:
  assumes v: "pvalid_pin x \<pi>"
  shows "\<exists>\<pi>'. pext x \<pi> = Some \<pi>'"
proof -
  obtain tps st where rep: "Rep_ptrace \<pi> = (tps, st)" by fastforce
  have abs: "Abs_ptrace (tps, st) = \<pi>" using rep by (metis Rep_ptrace_inverse)
  have "map_option Rep_ptrace (pext x \<pi>) \<noteq> None"
    unfolding pext.rep_eq rep using v by (simp add: abs)
  thus ?thesis by auto
qed

lemma pext_Adv_rep:
  assumes ext: "pext (ppin.PAdv A) \<pi> = Some \<pi>'"
    and rep: "Rep_ptrace \<pi> = (tps, st)"
  shows "Rep_ptrace \<pi>' = (tps, st \<union> fcset A)"
proof -
  have abs: "Abs_ptrace (tps, st) = \<pi>" using rep by (metis Rep_ptrace_inverse)
  have vl: "pvalid_pin (ppin.PAdv A) \<pi>" by (rule pext_Some_valid[OF ext])
  have "map_option Rep_ptrace (pext (ppin.PAdv A) \<pi>) = Some (tps, st \<union> fcset A)"
    unfolding pext.rep_eq rep using vl by (simp add: abs)
  thus ?thesis using ext by simp
qed

lemma pext_Val_rep:
  assumes ext: "pext (ppin.PVal p i v) \<pi> = Some \<pi>'"
    and rep: "Rep_ptrace \<pi> = (tps, st)"
  shows "Rep_ptrace \<pi>' = (safe_list_update tps i (map_prod (insert (p, v)) id), st)"
proof -
  have abs: "Abs_ptrace (tps, st) = \<pi>" using rep by (metis Rep_ptrace_inverse)
  have vl: "pvalid_pin (ppin.PVal p i v) \<pi>" by (rule pext_Some_valid[OF ext])
  have "map_option Rep_ptrace (pext (ppin.PVal p i v) \<pi>)
      = Some (safe_list_update tps i (map_prod (insert (p, v)) id), st)"
    unfolding pext.rep_eq rep using vl by (simp add: abs)
  thus ?thesis using ext by simp
qed

lemma pext_TS_rep:
  assumes ext: "pext (ppin.PTS i t) \<pi> = Some \<pi>'"
    and rep: "Rep_ptrace \<pi> = (tps, st)"
  shows "Rep_ptrace \<pi>' = (safe_list_update tps i (map_prod id (case_option (Some t) Some)), st)"
proof -
  have abs: "Abs_ptrace (tps, st) = \<pi>" using rep by (metis Rep_ptrace_inverse)
  have vl: "pvalid_pin (ppin.PTS i t) \<pi>" by (rule pext_Some_valid[OF ext])
  have "map_option Rep_ptrace (pext (ppin.PTS i t) \<pi>)
      = Some (safe_list_update tps i (map_prod id (case_option (Some t) Some)), st)"
    unfolding pext.rep_eq rep using vl by (simp add: abs)
  thus ?thesis using ext by simp
qed

lemma pext_Adv_facts:
  assumes ext: "pext (ppin.PAdv A) \<pi> = Some \<pi>'"
  shows "p\<Gamma> \<pi>' = p\<Gamma> \<pi>" "p\<tau> \<pi>' = p\<tau> \<pi>" "plength \<pi>' = plength \<pi>"
        "psettled \<pi>' = psettled \<pi> \<union> fcset A"
proof -
  obtain tps st where rep: "Rep_ptrace \<pi> = (tps, st)" by fastforce
  have rep': "Rep_ptrace \<pi>' = (tps, st \<union> fcset A)" by (rule pext_Adv_rep[OF ext rep])
  show "p\<Gamma> \<pi>' = p\<Gamma> \<pi>" "p\<tau> \<pi>' = p\<tau> \<pi>" "plength \<pi>' = plength \<pi>" "psettled \<pi>' = psettled \<pi> \<union> fcset A"
    by (auto simp: p\<Gamma>.rep_eq p\<tau>.rep_eq plength.rep_eq psettled.rep_eq rep rep' fun_eq_iff)
qed

lemma pext_Val_facts:
  assumes ext: "pext (ppin.PVal p i v) \<pi> = Some \<pi>'"
  shows "p\<Gamma> \<pi>' j = (if j = i then insert (p, v) (p\<Gamma> \<pi> j) else p\<Gamma> \<pi> j)"
    and "p\<tau> \<pi>' = p\<tau> \<pi>" and "psettled \<pi>' = psettled \<pi>"
proof -
  obtain tps st where rep: "Rep_ptrace \<pi> = (tps, st)" by fastforce
  let ?u = "safe_list_update tps i (map_prod (insert (p, v)) id)"
  have rep': "Rep_ptrace \<pi>' = (?u, st)" by (rule pext_Val_rep[OF ext rep])
  show "p\<Gamma> \<pi>' j = (if j = i then insert (p, v) (p\<Gamma> \<pi> j) else p\<Gamma> \<pi> j)"
  proof (cases "i < length tps")
    case True
    have u_upd: "?u = tps[i := (insert (p, v) (fst (tps ! i)), snd (tps ! i))]"
      using True by (simp add: safe_list_update_def map_prod_def prod.case_eq_if)
    show ?thesis using True
      by (auto simp: p\<Gamma>.rep_eq rep rep' u_upd nth_list_update_alt)
  next
    case False
    have u_app: "?u = (tps @ replicate (i - length tps) ({}, None)) @ [({(p, v)}, None)]"
      using False by (simp add: safe_list_update_def map_prod_def)
    have lenA: "length (tps @ replicate (i - length tps) ({}, None)) = i"
    proof -
      have "length (tps @ replicate (i - length tps) ({}, None)) = length tps + (i - length tps)"
        by simp
      also have "\<dots> = i" using False by presburger
      finally show ?thesis .
    qed
    show ?thesis using False
      by (auto simp: p\<Gamma>.rep_eq rep rep' u_app nth_append lenA)
  qed
  show "p\<tau> \<pi>' = p\<tau> \<pi>"
  proof (rule HOL.ext)
    fix k
    show "p\<tau> \<pi>' k = p\<tau> \<pi> k"
    proof (cases "i < length tps")
      case True
      have u_upd: "?u = tps[i := (insert (p, v) (fst (tps ! i)), snd (tps ! i))]"
        using True by (simp add: safe_list_update_def map_prod_def prod.case_eq_if)
      show ?thesis by (auto simp: p\<tau>.rep_eq rep rep' u_upd nth_list_update_alt)
    next
      case False
      have u_app: "?u = (tps @ replicate (i - length tps) ({}, None)) @ [({(p, v)}, None)]"
        using False by (simp add: safe_list_update_def map_prod_def)
      have lenA: "length (tps @ replicate (i - length tps) ({}, None)) = i"
      proof -
        have "length (tps @ replicate (i - length tps) ({}, None)) = length tps + (i - length tps)"
          by simp
        also have "\<dots> = i" using False by presburger
        finally show ?thesis .
      qed
      show ?thesis using False
        by (auto simp: p\<tau>.rep_eq rep rep' u_app nth_append lenA)
    qed
  qed
  show "psettled \<pi>' = psettled \<pi>"
    by (simp add: psettled.rep_eq rep rep')
qed

lemma pext_TS_facts:
  assumes ext: "pext (ppin.PTS i t) \<pi> = Some \<pi>'"
  shows "p\<tau> \<pi>' k = (if k = i then Some t else p\<tau> \<pi> k)"
    and "p\<Gamma> \<pi>' = p\<Gamma> \<pi>" and "psettled \<pi>' = psettled \<pi>"
proof -
  obtain tps st where rep: "Rep_ptrace \<pi> = (tps, st)" by fastforce
  let ?u = "safe_list_update tps i (map_prod id (case_option (Some t) Some))"
  have rep': "Rep_ptrace \<pi>' = (?u, st)" by (rule pext_TS_rep[OF ext rep])
  have tn: "p\<tau> \<pi> i = None" using pext_Some_valid[OF ext] by simp
  show "p\<tau> \<pi>' k = (if k = i then Some t else p\<tau> \<pi> k)"
  proof (cases "i < length tps")
    case True
    have si: "snd (tps ! i) = None" using tn True by (simp add: p\<tau>.rep_eq rep)
    have u_upd: "?u = tps[i := (fst (tps ! i), Some t)]"
      using True si by (simp add: safe_list_update_def map_prod_def prod.case_eq_if)
    show ?thesis using True by (auto simp: p\<tau>.rep_eq rep rep' u_upd nth_list_update_alt)
  next
    case False
    have u_app: "?u = (tps @ replicate (i - length tps) ({}, None)) @ [({}, Some t)]"
      using False by (simp add: safe_list_update_def map_prod_def)
    have lenA: "length (tps @ replicate (i - length tps) ({}, None)) = i"
    proof -
      have "length (tps @ replicate (i - length tps) ({}, None)) = length tps + (i - length tps)"
        by simp
      also have "\<dots> = i" using False by presburger
      finally show ?thesis .
    qed
    show ?thesis using False
      by (auto simp: p\<tau>.rep_eq rep rep' u_app nth_append lenA)
  qed
  show "p\<Gamma> \<pi>' = p\<Gamma> \<pi>"
  proof (rule HOL.ext)
    fix k
    show "p\<Gamma> \<pi>' k = p\<Gamma> \<pi> k"
    proof (cases "i < length tps")
      case True
      have u_upd: "?u = tps[i := (fst (tps ! i), case_option (Some t) Some (snd (tps ! i)))]"
        using True by (simp add: safe_list_update_def map_prod_def prod.case_eq_if)
      show ?thesis by (auto simp: p\<Gamma>.rep_eq rep rep' u_upd nth_list_update_alt)
    next
      case False
      have u_app: "?u = (tps @ replicate (i - length tps) ({}, None)) @ [({}, Some t)]"
        using False by (simp add: safe_list_update_def map_prod_def)
      have lenA: "length (tps @ replicate (i - length tps) ({}, None)) = i"
      proof -
        have "length (tps @ replicate (i - length tps) ({}, None)) = length tps + (i - length tps)"
          by simp
        also have "\<dots> = i" using False by presburger
        finally show ?thesis .
      qed
      show ?thesis using False
        by (auto simp: p\<Gamma>.rep_eq rep rep' u_app nth_append lenA)
    qed
  qed
  show "psettled \<pi>' = psettled \<pi>"
    by (simp add: psettled.rep_eq rep rep')
qed

section \<open>Every legal token step is honest growth\<close>

lemma plength_mono_pext:
  assumes ext: "pext x \<pi> = Some \<pi>'"
  shows "plength \<pi> \<le> plength \<pi>'"
proof -
  obtain tps st where rep: "Rep_ptrace \<pi> = (tps, st)" by fastforce
  show ?thesis
  proof (cases x)
    case (PVal p i v)
    have rep': "Rep_ptrace \<pi>' = (safe_list_update tps i (map_prod (insert (p, v)) id), st)"
      by (rule pext_Val_rep[OF ext[unfolded PVal] rep])
    have "length tps \<le> length (safe_list_update tps i (map_prod (insert (p, v)) id))"
      by (auto simp: safe_list_update_def)
    thus ?thesis by (simp add: plength.rep_eq rep rep')
  next
    case (PAdv A)
    show ?thesis using pext_Adv_facts(3)[OF ext[unfolded PAdv]] by simp
  next
    case (PTS i t)
    have rep': "Rep_ptrace \<pi>' =
                  (safe_list_update tps i (map_prod id (case_option (Some t) Some)), st)"
      by (rule pext_TS_rep[OF ext[unfolded PTS] rep])
    have "length tps \<le> length (safe_list_update tps i (map_prod id (case_option (Some t) Some)))"
      by (auto simp: safe_list_update_def)
    thus ?thesis by (simp add: plength.rep_eq rep rep')
  qed
qed

lemma pext_pextends:
  assumes ext: "pext x \<pi> = Some \<pi>'"
  shows "pextends \<pi>' \<pi>"
  unfolding pextends_def
proof (intro conjI allI impI)
  show "plength \<pi> \<le> plength \<pi>'" by (rule plength_mono_pext[OF ext])
next
  fix i
  show "p\<Gamma> \<pi> i \<subseteq> p\<Gamma> \<pi>' i"
  proof (cases x)
    case (PVal p j v)
    show ?thesis using pext_Val_facts(1)[OF ext[unfolded PVal], of i] by auto
  next
    case (PAdv A)
    show ?thesis using pext_Adv_facts(1)[OF ext[unfolded PAdv]] by simp
  next
    case (PTS j t)
    show ?thesis using pext_TS_facts(2)[OF ext[unfolded PTS]] by simp
  qed
next
  show "psettled \<pi> \<subseteq> psettled \<pi>'"
  proof (cases x)
    case (PVal p j v)
    show ?thesis using pext_Val_facts(3)[OF ext[unfolded PVal]] by simp
  next
    case (PAdv A)
    show ?thesis using pext_Adv_facts(4)[OF ext[unfolded PAdv]] by auto
  next
    case (PTS j t)
    show ?thesis using pext_TS_facts(3)[OF ext[unfolded PTS]] by simp
  qed
next
  fix i t assume ti: "p\<tau> \<pi> i = Some t"
  show "p\<tau> \<pi>' i = Some t"
  proof (cases x)
    case (PVal p j v)
    show ?thesis using pext_Val_facts(2)[OF ext[unfolded PVal]] ti by simp
  next
    case (PAdv A)
    show ?thesis using pext_Adv_facts(2)[OF ext[unfolded PAdv]] ti by simp
  next
    case (PTS j s)
    have tn: "p\<tau> \<pi> j = None" using pext_Some_valid[OF ext] PTS by simp
    have "p\<tau> \<pi>' i = (if i = j then Some s else p\<tau> \<pi> i)"
      by (rule pext_TS_facts(1)[OF ext[unfolded PTS]])
    thus ?thesis using ti tn by auto
  qed
qed

lemma pexts_pextends:
  assumes "pexts xs \<pi> = Some \<pi>'"
  shows "pextends \<pi>' \<pi>"
  using assms
proof (induction xs arbitrary: \<pi>)
  case Nil
  thus ?case by (simp add: pextends_refl)
next
  case (Cons x xs)
  from Cons.prems obtain \<pi>1 where
    e1: "pext x \<pi> = Some \<pi>1" and e2: "pexts xs \<pi>1 = Some \<pi>'"
    by (auto split: option.splits)
  have s1: "pextends \<pi>1 \<pi>" by (rule pext_pextends[OF e1])
  have s2: "pextends \<pi>' \<pi>1" by (rule Cons.IH[OF e2])
  show ?case by (rule pextends_trans[OF s2 s1])
qed

end
