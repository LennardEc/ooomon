theory BaseRefined
  imports Base
begin

section \<open>A clean token vocabulary for the refined pipeline\<close>

text \<open>The rebuilt pipeline speaks exactly three tokens, as the original did \<comment> \<open>a fact, a
  progress claim, and a timestamp\<close> but the progress claim is per-time-point: \<open>Adv i\<close> settles
  the single time-point \<open>i\<close>, and the settled set of a run is the union of its claims.  The
  scalar watermark of the original model is the contiguous prefix of that set, and a batch of
  claims may be gapped, which is the freedom the original token could not express.  The old
  pipeline is frozen; this family is built beside it, operator by operator.\<close>

datatype 'a rpin = Val Formula.name (tp_of: tp) "'a list" | Adv "((Formula.name \<times> 'a list) \<times> nat) set" | is_TS: TS (tp_of: tp) ts

text \<open>The protocol acts on the refined trace itself: a fact lands in its time-point, a
  timestamp lands in its slot, and a claim settles a set of (fact, time-point) pairs at
  recorded time-points: settled-absent for facts never delivered, settled-present otherwise.
  The per-time-point claim of the tool is the co-finite instance \<open>{(f, j). j = i}\<close>.\<close>

lemma rlower_ge_le_r: "k \<le> i \<Longrightarrow> r\<tau> \<pi> k = Some s \<Longrightarrow> s \<le> rlower \<pi> i"
  unfolding rlower_def by (subst Max_ge_iff) (fastforce simp: Option.these_def)+

lemma rupper_le_ge_r:
  assumes a: "i \<le> k" and b: "k < rlength \<pi>" and c: "r\<tau> \<pi> k = Some s"
  shows "rupper \<pi> i \<le> enat s"
proof -
  have fin: "finite {x. i \<le> x \<and> x < rlength \<pi>}"
    by (rule finite_subset[of _ "{..< rlength \<pi>}"]) auto
  have mem: "enat s \<in> insert \<infinity> (enat ` Option.these (r\<tau> \<pi> ` {x. i \<le> x \<and> x < rlength \<pi>}))"
    using a b c by (fastforce simp: Option.these_def image_iff)
  show ?thesis
    unfolding rupper_def
    by (intro Min_le) (use fin mem in \<open>auto simp: Option.these_def\<close>)
qed

fun rvalid_pin :: "'a rpin \<Rightarrow> (Formula.name \<times> 'a list) rtrace \<Rightarrow> bool" where
  "rvalid_pin (rpin.Val p i v) \<pi> = ((p, v) \<notin> r\<Gamma> \<pi> i \<and> ((p, v), i) \<notin> rsettled \<pi>)"
| "rvalid_pin (rpin.Adv A) \<pi> = (A \<inter> rsettled \<pi> = {} \<and> (\<forall>(f, i) \<in> A. i < rlength \<pi>))"
| "rvalid_pin (rpin.TS i t) \<pi> = (r\<tau> \<pi> i = None \<and> rlower \<pi> i \<le> t \<and> enat t \<le> rupper \<pi> i)"

lift_definition extend_rt ::
  "'a rpin \<Rightarrow> (Formula.name \<times> 'a list) rtrace \<Rightarrow> (Formula.name \<times> 'a list) rtrace option" is
  "\<lambda>x (tps, st). if rvalid_pin x (Abs_rtrace (tps, st))
     then Some (case x of
       rpin.Val p i v \<Rightarrow> (safe_list_update tps i (map_prod (insert (p, v)) id), st)
     | rpin.Adv A \<Rightarrow> (tps, st \<union> A)
     | rpin.TS i t \<Rightarrow> (safe_list_update tps i (map_prod id (case_option (Some t) Some)), st))
     else None"
proof (goal_cases)
  case (1 x prod)
  obtain tps st where prod: "prod = (tps, st)" by fastforce
  let ?\<pi> = "Abs_rtrace (tps, st)"
  from 1 prod have srt: "sorted (map (the \<circ> snd) (filter (\<lambda>y. snd y \<noteq> None) tps))"
    and stinv: "\<forall>i f. length tps \<le> i \<longrightarrow> (f, i) \<notin> st" by auto
  have rt: "\<And>j. r\<tau> ?\<pi> j = (if j < length tps then snd (tps ! j) else None)"
    using 1 prod by (simp add: r\<tau>.abs_eq eq_onp_def)
  have rl: "rlength ?\<pi> = length tps"
    using 1 prod by (simp add: rlength.abs_eq eq_onp_def)
  show ?case
  proof (cases "rvalid_pin x ?\<pi>")
    case False
    with prod show ?thesis by simp
  next
    case valid: True
    show ?thesis
    proof (cases x)
      case (Adv A)
      have inl: "\<forall>(f, i) \<in> A. i < length tps" using valid Adv rl by simp
      show ?thesis using prod valid Adv srt stinv inl by fastforce
    next
      case (Val p i v)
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
      have g1: "\<forall>j f. length ?u \<le> j \<longrightarrow> (f, j) \<notin> st"
      proof -
        have "length tps \<le> length ?u" by (simp add: safe_list_update_def)
        thus ?thesis using stinv by (meson order_trans)
      qed
      show ?thesis using prod valid Val g1 g2 by auto
    next
      case (TS i t)
      let ?u = "safe_list_update tps i (map_prod id (case_option (Some t) Some))"
      from valid TS have tnone: "r\<tau> ?\<pi> i = None"
        and lo: "rlower ?\<pi> i \<le> t" and hi: "enat t \<le> rupper ?\<pi> i" by simp_all
      have bound_le: "\<And>k s. k \<le> i \<Longrightarrow> r\<tau> ?\<pi> k = Some s \<Longrightarrow> s \<le> t"
      proof -
        fix k s assume a: "k \<le> i" and c: "r\<tau> ?\<pi> k = Some s"
        have "s \<le> rlower ?\<pi> i" using a c by (meson rlower_ge_le_r)
        from order_trans[OF this lo] show "s \<le> t" .
      qed
      have bound_ge: "\<And>k s. i \<le> k \<Longrightarrow> k < length tps \<Longrightarrow> r\<tau> ?\<pi> k = Some s \<Longrightarrow> t \<le> s"
      proof -
        fix k s assume a: "i \<le> k" and b: "k < length tps" and c: "r\<tau> ?\<pi> k = Some s"
        have "k < rlength ?\<pi>" using b rl by simp
        hence "rupper ?\<pi> i \<le> enat s" using a c by (meson rupper_le_ge_r)
        from order_trans[OF hi this] show "t \<le> s" by simp
      qed
      have g1: "\<forall>j f. length ?u \<le> j \<longrightarrow> (f, j) \<notin> st"
      proof -
        have "length tps \<le> length ?u" by (simp add: safe_list_update_def)
        thus ?thesis using stinv by (meson order_trans)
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
          moreover have "r\<tau> ?\<pi> m = Some y" using m by (simp add: rt)
          ultimately show "y \<le> t" by (rule bound_le)
        qed
        have after_ge: "\<forall>y \<in> set (map (the \<circ> snd) (filter (\<lambda>y. snd y \<noteq> None) (drop (Suc i) tps))). t \<le> y"
        proof (intro ballI)
          fix y assume "y \<in> set (map (the \<circ> snd) (filter (\<lambda>y. snd y \<noteq> None) (drop (Suc i) tps)))"
          then obtain m where m: "Suc i \<le> m" "m < length tps" "snd (tps ! m) = Some y"
            using kn_set_drop by fast
          have "i \<le> m" using m(1) by simp
          moreover have "m < length tps" using m(2) .
          moreover have "r\<tau> ?\<pi> m = Some y" using m by (simp add: rt)
          ultimately show "t \<le> y" by (rule bound_ge)
        qed
        have g2: "sorted (map (the \<circ> snd) (filter (\<lambda>y. snd y \<noteq> None) ?u))"
          unfolding kn_u
          by (rule sorted_insert_mid) (use srt[unfolded kn_split] before_le after_ge in simp_all)
        show ?thesis using prod valid TS g1 g2 by auto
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
          moreover have "r\<tau> ?\<pi> m = Some y" using m by (simp add: rt)
          ultimately show "y \<le> t" by (rule bound_le)
        qed
        have g2: "sorted (map (the \<circ> snd) (filter (\<lambda>y. snd y \<noteq> None) ?u))"
          unfolding kn_u2
          by (rule sorted_insert_mid[where b="[]"]) (use srt allkn_le in simp_all)
        show ?thesis using prod valid TS g1 g2 by auto
      qed
    qed
  qed
qed

fun extend_rts :: "'a rpin list \<Rightarrow> (Formula.name \<times> 'a list) rtrace \<Rightarrow> (Formula.name \<times> 'a list) rtrace option" where
  "extend_rts [] \<pi> = Some \<pi>"
| "extend_rts (x # xs) \<pi> = (case extend_rt x \<pi> of None \<Rightarrow> None | Some \<pi>1 \<Rightarrow> extend_rts xs \<pi>1)"

lemma extend_rt_Some_valid:
  assumes ext: "extend_rt x \<pi> = Some \<pi>'"
  shows "rvalid_pin x \<pi>"
proof (rule ccontr)
  assume nv: "\<not> rvalid_pin x \<pi>"
  obtain tps st where rep: "Rep_rtrace \<pi> = (tps, st)" by fastforce
  have abs: "Abs_rtrace (tps, st) = \<pi>" using rep by (metis Rep_rtrace_inverse)
  have "map_option Rep_rtrace (extend_rt x \<pi>) = None"
    unfolding extend_rt.rep_eq rep using nv by (simp add: abs)
  thus False using ext by simp
qed

lemma extend_rt_valid_Some:
  assumes v: "rvalid_pin x \<pi>"
  shows "\<exists>\<pi>'. extend_rt x \<pi> = Some \<pi>'"
proof -
  obtain tps st where rep: "Rep_rtrace \<pi> = (tps, st)" by fastforce
  have abs: "Abs_rtrace (tps, st) = \<pi>" using rep by (metis Rep_rtrace_inverse)
  have "map_option Rep_rtrace (extend_rt x \<pi>) \<noteq> None"
    unfolding extend_rt.rep_eq rep using v by (simp add: abs)
  thus ?thesis by auto
qed

lemma extend_rt_Adv_rep:
  assumes ext: "extend_rt (rpin.Adv A) \<pi> = Some \<pi>'"
    and rep: "Rep_rtrace \<pi> = (tps, st)"
  shows "Rep_rtrace \<pi>' = (tps, st \<union> A)"
proof -
  have abs: "Abs_rtrace (tps, st) = \<pi>" using rep by (metis Rep_rtrace_inverse)
  have vl: "rvalid_pin (rpin.Adv A) \<pi>" by (rule extend_rt_Some_valid[OF ext])
  have "map_option Rep_rtrace (extend_rt (rpin.Adv A) \<pi>) = Some (tps, st \<union> A)"
    unfolding extend_rt.rep_eq rep using vl by (simp add: abs)
  thus ?thesis using ext by simp
qed

lemma extend_rt_Val_rep:
  assumes ext: "extend_rt (rpin.Val p i v) \<pi> = Some \<pi>'"
    and rep: "Rep_rtrace \<pi> = (tps, st)"
  shows "Rep_rtrace \<pi>' = (safe_list_update tps i (map_prod (insert (p, v)) id), st)"
proof -
  have abs: "Abs_rtrace (tps, st) = \<pi>" using rep by (metis Rep_rtrace_inverse)
  have vl: "rvalid_pin (rpin.Val p i v) \<pi>" by (rule extend_rt_Some_valid[OF ext])
  have "map_option Rep_rtrace (extend_rt (rpin.Val p i v) \<pi>)
      = Some (safe_list_update tps i (map_prod (insert (p, v)) id), st)"
    unfolding extend_rt.rep_eq rep using vl by (simp add: abs)
  thus ?thesis using ext by simp
qed

lemma extend_rt_TS_rep:
  assumes ext: "extend_rt (rpin.TS i t) \<pi> = Some \<pi>'"
    and rep: "Rep_rtrace \<pi> = (tps, st)"
  shows "Rep_rtrace \<pi>' = (safe_list_update tps i (map_prod id (case_option (Some t) Some)), st)"
proof -
  have abs: "Abs_rtrace (tps, st) = \<pi>" using rep by (metis Rep_rtrace_inverse)
  have vl: "rvalid_pin (rpin.TS i t) \<pi>" by (rule extend_rt_Some_valid[OF ext])
  have "map_option Rep_rtrace (extend_rt (rpin.TS i t) \<pi>)
      = Some (safe_list_update tps i (map_prod id (case_option (Some t) Some)), st)"
    unfolding extend_rt.rep_eq rep using vl by (simp add: abs)
  thus ?thesis using ext by simp
qed

lemma extend_rt_Adv_facts:
  assumes ext: "extend_rt (rpin.Adv A) \<pi> = Some \<pi>'"
  shows "r\<Gamma> \<pi>' = r\<Gamma> \<pi>" "r\<tau> \<pi>' = r\<tau> \<pi>" "rlength \<pi>' = rlength \<pi>"
        "rsettled \<pi>' = rsettled \<pi> \<union> A"
proof -
  obtain tps st where rep: "Rep_rtrace \<pi> = (tps, st)" by fastforce
  have rep': "Rep_rtrace \<pi>' = (tps, st \<union> A)" by (rule extend_rt_Adv_rep[OF ext rep])
  show "r\<Gamma> \<pi>' = r\<Gamma> \<pi>" "r\<tau> \<pi>' = r\<tau> \<pi>" "rlength \<pi>' = rlength \<pi>" "rsettled \<pi>' = rsettled \<pi> \<union> A"
    by (auto simp: r\<Gamma>.rep_eq r\<tau>.rep_eq rlength.rep_eq rsettled.rep_eq rep rep' fun_eq_iff)
qed

lemma extend_rt_Val_facts:
  assumes ext: "extend_rt (rpin.Val p i v) \<pi> = Some \<pi>'"
  shows "r\<Gamma> \<pi>' j = (if j = i then insert (p, v) (r\<Gamma> \<pi> j) else r\<Gamma> \<pi> j)"
    and "r\<tau> \<pi>' = r\<tau> \<pi>" and "rsettled \<pi>' = rsettled \<pi>"
proof -
  obtain tps st where rep: "Rep_rtrace \<pi> = (tps, st)" by fastforce
  let ?u = "safe_list_update tps i (map_prod (insert (p, v)) id)"
  have rep': "Rep_rtrace \<pi>' = (?u, st)" by (rule extend_rt_Val_rep[OF ext rep])
  show "r\<Gamma> \<pi>' j = (if j = i then insert (p, v) (r\<Gamma> \<pi> j) else r\<Gamma> \<pi> j)"
  proof (cases "i < length tps")
    case True
    have u_upd: "?u = tps[i := (insert (p, v) (fst (tps ! i)), snd (tps ! i))]"
      using True by (simp add: safe_list_update_def map_prod_def prod.case_eq_if)
    show ?thesis using True
      by (auto simp: r\<Gamma>.rep_eq rep rep' u_upd nth_list_update_alt)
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
      by (auto simp: r\<Gamma>.rep_eq rep rep' u_app nth_append lenA nth_replicate)
  qed
  show "r\<tau> \<pi>' = r\<tau> \<pi>"
  proof (rule HOL.ext)
    fix k
    show "r\<tau> \<pi>' k = r\<tau> \<pi> k"
    proof (cases "i < length tps")
      case True
      have u_upd: "?u = tps[i := (insert (p, v) (fst (tps ! i)), snd (tps ! i))]"
        using True by (simp add: safe_list_update_def map_prod_def prod.case_eq_if)
      show ?thesis by (auto simp: r\<tau>.rep_eq rep rep' u_upd nth_list_update_alt)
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
        by (auto simp: r\<tau>.rep_eq rep rep' u_app nth_append lenA nth_replicate)
    qed
  qed
  show "rsettled \<pi>' = rsettled \<pi>"
    by (simp add: rsettled.rep_eq rep rep')
qed

lemma extend_rt_TS_facts:
  assumes ext: "extend_rt (rpin.TS i t) \<pi> = Some \<pi>'"
  shows "r\<tau> \<pi>' k = (if k = i then Some t else r\<tau> \<pi> k)"
    and "r\<Gamma> \<pi>' = r\<Gamma> \<pi>" and "rsettled \<pi>' = rsettled \<pi>"
proof -
  obtain tps st where rep: "Rep_rtrace \<pi> = (tps, st)" by fastforce
  let ?u = "safe_list_update tps i (map_prod id (case_option (Some t) Some))"
  have rep': "Rep_rtrace \<pi>' = (?u, st)" by (rule extend_rt_TS_rep[OF ext rep])
  have tn: "r\<tau> \<pi> i = None" using extend_rt_Some_valid[OF ext] by simp
  show "r\<tau> \<pi>' k = (if k = i then Some t else r\<tau> \<pi> k)"
  proof (cases "i < length tps")
    case True
    have si: "snd (tps ! i) = None" using tn True by (simp add: r\<tau>.rep_eq rep)
    have u_upd: "?u = tps[i := (fst (tps ! i), Some t)]"
      using True si by (simp add: safe_list_update_def map_prod_def prod.case_eq_if)
    show ?thesis using True by (auto simp: r\<tau>.rep_eq rep rep' u_upd nth_list_update_alt)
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
      by (auto simp: r\<tau>.rep_eq rep rep' u_app nth_append lenA nth_replicate)
  qed
  show "r\<Gamma> \<pi>' = r\<Gamma> \<pi>"
  proof (rule HOL.ext)
    fix k
    show "r\<Gamma> \<pi>' k = r\<Gamma> \<pi> k"
    proof (cases "i < length tps")
      case True
      have u_upd: "?u = tps[i := (fst (tps ! i), case_option (Some t) Some (snd (tps ! i)))]"
        using True by (simp add: safe_list_update_def map_prod_def prod.case_eq_if)
      show ?thesis by (auto simp: r\<Gamma>.rep_eq rep rep' u_upd nth_list_update_alt)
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
        by (auto simp: r\<Gamma>.rep_eq rep rep' u_app nth_append lenA nth_replicate)
    qed
  qed
  show "rsettled \<pi>' = rsettled \<pi>"
    by (simp add: rsettled.rep_eq rep rep')
qed

section \<open>Every legal token step is honest growth\<close>

text \<open>The token vocabulary and the extension relation of the trace layer are two descriptions of
  the same discipline, and this is the bridge between them.  A fact lands where none was
  recorded, a timestamp lands in a slot that held none, and a claim only adds to the settled
  set, so each of the four conjuncts of @{const rextends} follows from the corresponding
  accessor lemma above.  With it, everything proven about growth applies to a run of the
  protocol.  Coherence survives it, the embedding is antitone along it, and a claim once
  admissible stays admissible.\<close>

lemma rlength_mono_extend_rt:
  assumes ext: "extend_rt x \<pi> = Some \<pi>'"
  shows "rlength \<pi> \<le> rlength \<pi>'"
proof -
  obtain tps st where rep: "Rep_rtrace \<pi> = (tps, st)" by fastforce
  show ?thesis
  proof (cases x)
    case (Val p i v)
    have rep': "Rep_rtrace \<pi>' = (safe_list_update tps i (map_prod (insert (p, v)) id), st)"
      by (rule extend_rt_Val_rep[OF ext[unfolded Val] rep])
    have "length tps \<le> length (safe_list_update tps i (map_prod (insert (p, v)) id))"
      by (auto simp: safe_list_update_def)
    thus ?thesis by (simp add: rlength.rep_eq rep rep')
  next
    case (Adv A)
    show ?thesis using extend_rt_Adv_facts(3)[OF ext[unfolded Adv]] by simp
  next
    case (TS i t)
    have rep': "Rep_rtrace \<pi>' =
                  (safe_list_update tps i (map_prod id (case_option (Some t) Some)), st)"
      by (rule extend_rt_TS_rep[OF ext[unfolded TS] rep])
    have "length tps \<le> length (safe_list_update tps i (map_prod id (case_option (Some t) Some)))"
      by (auto simp: safe_list_update_def)
    thus ?thesis by (simp add: rlength.rep_eq rep rep')
  qed
qed

lemma extend_rt_rextends:
  assumes ext: "extend_rt x \<pi> = Some \<pi>'"
  shows "rextends \<pi>' \<pi>"
  unfolding rextends_def
proof (intro conjI allI impI)
  show "rlength \<pi> \<le> rlength \<pi>'" by (rule rlength_mono_extend_rt[OF ext])
next
  fix i
  show "r\<Gamma> \<pi> i \<subseteq> r\<Gamma> \<pi>' i"
  proof (cases x)
    case (Val p j v)
    show ?thesis using extend_rt_Val_facts(1)[OF ext[unfolded Val], of i] by auto
  next
    case (Adv A)
    show ?thesis using extend_rt_Adv_facts(1)[OF ext[unfolded Adv]] by simp
  next
    case (TS j t)
    show ?thesis using extend_rt_TS_facts(2)[OF ext[unfolded TS]] by simp
  qed
next
  show "rsettled \<pi> \<subseteq> rsettled \<pi>'"
  proof (cases x)
    case (Val p j v)
    show ?thesis using extend_rt_Val_facts(3)[OF ext[unfolded Val]] by simp
  next
    case (Adv A)
    show ?thesis using extend_rt_Adv_facts(4)[OF ext[unfolded Adv]] by auto
  next
    case (TS j t)
    show ?thesis using extend_rt_TS_facts(3)[OF ext[unfolded TS]] by simp
  qed
next
  fix i t assume ti: "r\<tau> \<pi> i = Some t"
  show "r\<tau> \<pi>' i = Some t"
  proof (cases x)
    case (Val p j v)
    show ?thesis using extend_rt_Val_facts(2)[OF ext[unfolded Val]] ti by simp
  next
    case (Adv A)
    show ?thesis using extend_rt_Adv_facts(2)[OF ext[unfolded Adv]] ti by simp
  next
    case (TS j s)
    have tn: "r\<tau> \<pi> j = None" using extend_rt_Some_valid[OF ext] TS by simp
    have "r\<tau> \<pi>' i = (if i = j then Some s else r\<tau> \<pi> i)"
      by (rule extend_rt_TS_facts(1)[OF ext[unfolded TS]])
    thus ?thesis using ti tn by auto
  qed
qed

lemma extend_rts_rextends:
  assumes "extend_rts xs \<pi> = Some \<pi>'"
  shows "rextends \<pi>' \<pi>"
  using assms
proof (induction xs arbitrary: \<pi>)
  case Nil
  thus ?case by (simp add: rextends_refl)
next
  case (Cons x xs)
  from Cons.prems obtain \<pi>1 where
    e1: "extend_rt x \<pi> = Some \<pi>1" and e2: "extend_rts xs \<pi>1 = Some \<pi>'"
    by (auto split: option.splits)
  have s1: "rextends \<pi>1 \<pi>" by (rule extend_rt_rextends[OF e1])
  have s2: "rextends \<pi>' \<pi>1" by (rule Cons.IH[OF e2])
  show ?case by (rule rextends_trans[OF s2 s1])
qed

section \<open>Operator-level tokens\<close>

datatype ('k, 'a) rinput = Val (inp: 'k) (tp_of: tp) "'a list" | Adv (inp: 'k) "('a list \<times> nat) set" | is_TS: TS (tp_of: tp) ts
datatype 'a routput = Val (tp_of: tp) "'a list" | Adv "('a list \<times> nat) set"

type_synonym 'a rpoperator = "('a rpin, 'a routput) op"
type_synonym ('k, 'a) roperator = "(('k, 'a) rinput, 'a routput) op"
type_synonym 'a runary_operator = "((1, 'a) rinput, 'a routput) op"
type_synonym 'a rbinary_operator = "((2, 'a) rinput, 'a routput) op"

fun roi where
  "roi k (routput.Val i v) = rinput.Val k i v"
| "roi k (routput.Adv A) = rinput.Adv k A"

fun rii where
  "rii (rpin.TS i t) = [rinput.TS i t]"
| "rii _ = []"

primcorec comp_op_r :: "('k :: enum \<Rightarrow> 'a rpoperator) \<Rightarrow> ('k, 'a) roperator \<Rightarrow> 'a rpoperator" where
  "comp_op_r ops op = Op (\<lambda>x. let (vsi, opi) = steps op (rii x);
     (vs, ops', op') = fold (\<lambda>k (vs, ops, op).
     let (vsk, opk) = step (ops k) x;
         (vs', op') = steps op (map (roi k) vsk)
     in (vs @ vs', ops(k := opk), op')) Enum.enum (vsi, ops, opi)
     in (vs, comp_op_r ops' op'))"

section \<open>Validity: the settled set replaces the frontier\<close>

text \<open>A verdict is legal at any not-yet-settled point; a claim settles a fresh point.  The
  set a batch leaves behind is literally the union with its claims, so batch composition is
  exact by construction \<comment> \<open>the analogue of \<open>out_wm\<close> needs no Max algebra.\<close>\<close>

fun claims_of :: "'a routput list \<Rightarrow> ('a list \<times> nat) set" where
  "claims_of [] = {}"
| "claims_of (routput.Val i v # os) = claims_of os"
| "claims_of (routput.Adv A # os) = A \<union> claims_of os"

lemma claims_of_append: "claims_of (xs @ ys) = claims_of xs \<union> claims_of ys"
  by (induct xs rule: claims_of.induct) auto

fun rvalid_outputs :: "('a list \<times> nat) set \<Rightarrow> nat \<Rightarrow> 'a routput list \<Rightarrow> bool" where
  "rvalid_outputs D n [] = True"
| "rvalid_outputs D n (routput.Val i v # os) = ((v, i) \<notin> D \<and> length v = n \<and> rvalid_outputs D n os)"
| "rvalid_outputs D n (routput.Adv A # os) = (A \<inter> D = {} \<and> rvalid_outputs (D \<union> A) n os)"

fun rvalid_inputs :: "('k \<Rightarrow> ('a list \<times> nat) set) \<Rightarrow> ('k \<Rightarrow> nat list) \<Rightarrow> ('k, 'a) rinput list \<Rightarrow> bool" where
  "rvalid_inputs D attrs [] = True"
| "rvalid_inputs D attrs (rinput.Val k i v # is) = ((v, i) \<notin> D k \<and> length v = length (attrs k) \<and> rvalid_inputs D attrs is)"
| "rvalid_inputs D attrs (rinput.Adv k A # is) = (A \<inter> D k = {} \<and> rvalid_inputs (D(k := D k \<union> A)) attrs is)"
| "rvalid_inputs D attrs (rinput.TS tp ts # is) = rvalid_inputs D attrs is"

fun rout_D :: "('a list \<times> nat) set \<Rightarrow> 'a routput list \<Rightarrow> ('a list \<times> nat) set" where
  "rout_D D [] = D"
| "rout_D D (routput.Val i v # os) = rout_D D os"
| "rout_D D (routput.Adv A # os) = rout_D (D \<union> A) os"

lemma rout_D_conv: "rout_D D os = D \<union> claims_of os"
  by (induct D os rule: rout_D.induct) auto

lemma rvalid_outputs_append_iff:
  "rvalid_outputs D n (xs @ ys) \<longleftrightarrow> rvalid_outputs D n xs \<and> rvalid_outputs (rout_D D xs) n ys"
  by (induct D n xs rule: rvalid_outputs.induct) auto

definition rvalid_claims :: "'x set \<Rightarrow> 'x set \<Rightarrow> 'x set \<Rightarrow> bool" where
  "rvalid_claims A D D' \<longleftrightarrow> D \<subseteq> D' \<and> A = D'- D"

lemma rvalid_claims_empty: "rvalid_claims {} D D"
  by (simp add: rvalid_claims_def)

lemma rvalid_claims_trans:
  "rvalid_claims A D D' \<Longrightarrow> rvalid_claims B D' D'' \<Longrightarrow> rvalid_claims (A \<union> B) D D''"
  unfolding rvalid_claims_def by auto

lemma rout_D_rvalid_claims:
  "rvalid_claims (claims_of os) D D' \<Longrightarrow> rout_D D os = D'"
  unfolding rvalid_claims_def rout_D_conv by auto

lemma rvalid_outputs_all_Val:
  "\<forall>w \<in> set ws. length w = n \<Longrightarrow> \<forall>w \<in> set ws. (w, i) \<notin> D \<Longrightarrow> rvalid_outputs D n (map (routput.Val i) ws)"
  by (induct ws) auto

lemma rvalid_outputs_antimono:
  "rvalid_outputs D n os \<Longrightarrow> D' \<subseteq> D \<Longrightarrow> rvalid_outputs D' n os"
proof (induct os arbitrary: D D')
  case (Cons x os)
  show ?case
  proof (cases x)
    case (Val i v) thus ?thesis using Cons by auto
  next
    case (Adv A)
    have "rvalid_outputs (D' \<union> A) n os"
      using Cons Adv
      by (metis (no_types, lifting) Un_assoc Un_upper2 rvalid_outputs.simps(3) subset_Un_eq)
    thus ?thesis using Cons Adv by auto
  qed
qed simp

lemma rvalid_outputs_rvalid_inputs:
  "rvalid_outputs Dv n os \<Longrightarrow> Dv = D k \<Longrightarrow> n = length (attrs k) \<Longrightarrow>
   rvalid_inputs D attrs (map (roi k) os)"
  by (induct Dv n os arbitrary: D rule: rvalid_outputs.induct) auto

section \<open>The leaf operator\<close>

text \<open>The predicate operator of the rebuilt pipeline.  Two channels feed its claims.  A claim
  token settles the matching verdicts outright, and, since presence cannot be withdrawn, so does
  the arrival of the fact itself: each \<open>Val\<close> is followed by the claim it constitutes.  The
  operator therefore carries one piece of state, the presence claims already announced, so that
  a later claim token can be relayed without repeating them, which the output freshness
  discipline forbids.\<close>

primcorec pred_op_r where
  "pred_op_r p ts P = Op (\<lambda>x. case x of
     rpin.Val q i v \<Rightarrow> (if p = q
       then (map (routput.Val i) (match ts v) @ [routput.Adv {(u, i) | u. u \<in> set (match ts v)}],
             pred_op_r p ts (P \<union> {(u, i) | u. u \<in> set (match ts v)}))
       else ([], pred_op_r p ts P))
   | rpin.Adv A \<Rightarrow> ([routput.Adv ({(u, i). \<exists>w f. ((p, w), i) \<in> A \<and> Monitor.match ts w = Some f \<and>
                                  u = map (the \<circ> f) (fv_tra (Pred p ts))} - P)], pred_op_r p ts P)
   | rpin.TS i t \<Rightarrow> ([], pred_op_r p ts P))"

text \<open>The verdict/claim sets a batch leaves behind are the initial sets unioned with the input
  \<open>Val\<close>-pairs (\<open>InV\<close>) and the input \<open>Adv\<close>-claim unions (\<open>InA\<close>) it carries.  Shared by every node.\<close>

definition "InV k xs = {(v, i). rinput.Val k i v \<in> set xs}"
definition "InA k xs = \<Union> {A. rinput.Adv k A \<in> set xs}"

lemma InV_Nil[simp]: "InV k [] = {}" by (simp add: InV_def)
lemma InA_Nil[simp]: "InA k [] = {}" by (simp add: InA_def)

lemma InV_Cons_Val: "InV k (rinput.Val k' i v # xs) = (if k = k' then insert (v, i) (InV k xs) else InV k xs)"
  by (auto simp: InV_def)
lemma InV_Cons_Adv[simp]: "InV k (rinput.Adv k' A # xs) = InV k xs" by (auto simp: InV_def)
lemma InV_Cons_TS[simp]: "InV k (rinput.TS i t # xs) = InV k xs" by (auto simp: InV_def)

lemma InA_Cons_Adv: "InA k (rinput.Adv k' A # xs) = (if k = k' then A \<union> InA k xs else InA k xs)"
  by (auto simp: InA_def)
lemma InA_Cons_Val[simp]: "InA k (rinput.Val k' i v # xs) = InA k xs" by (auto simp: InA_def)
lemma InA_Cons_TS[simp]: "InA k (rinput.TS i t # xs) = InA k xs" by (auto simp: InA_def)

text \<open>Generic output/buffer helpers shared by the operator nodes.\<close>

lemma rvalid_outputs_all_Val_gen:
  "(\<forall>x \<in> set os. \<exists>j w. x = routput.Val j w \<and> (w, j) \<notin> D \<and> length w = n) \<Longrightarrow> rvalid_outputs D n os"
  by (induct os) auto

lemma add_to_buf_set_other_r:
  "k \<noteq> k' \<Longrightarrow> {(w, tp). w \<in> case_option {} set (add_to_buf k i v bufs k' tp)} =
             {(w, tp). w \<in> case_option {} set (bufs k' tp)}"
  by (auto simp: add_to_buf_alt)

lemma claims_of_all_Val_list: "(\<And>x. x \<in> set xs \<Longrightarrow> \<exists>j w. x = routput.Val j w) \<Longrightarrow> claims_of xs = {}"
proof (induct xs)
  case (Cons a xs)
  have "a \<in> set (a # xs)" by simp
  then obtain j w where a: "a = routput.Val j w" using Cons.prems by blast
  have "claims_of xs = {}" using Cons.hyps Cons.prems by auto
  then show ?case using a by simp
qed simp

subsection \<open>How being heard of moves under the protocol\<close>

text \<open>A settledness claim changes no data and no timestamp, so it cannot make anything heard of.
  A fact or a timestamp at @{term i} makes every time-point at or below @{term i} heard of, and
  nothing else, so the horizon moves to @{term "max n (Suc i)"}.\<close>

lemma known_Adv:
  assumes ext: "extend_rt (rpin.Adv A) \<pi> = Some \<pi>'"
  shows "known \<pi>' = known \<pi>"
  unfolding known_def fun_eq_iff
  using extend_rt_Adv_facts(1)[OF ext] extend_rt_Adv_facts(2)[OF ext] by simp

lemma known_Val:
  assumes ext: "extend_rt (rpin.Val p i v) \<pi> = Some \<pi>'"
  shows "known \<pi>' j \<longleftrightarrow> (j \<le> i \<or> known \<pi> j)"
proof
  assume "known \<pi>' j"
  then obtain k where kj: "j \<le> k" and d: "r\<Gamma> \<pi>' k \<noteq> {} \<or> r\<tau> \<pi>' k \<noteq> None"
    unfolding known_def by blast
  show "j \<le> i \<or> known \<pi> j"
  proof (cases "k = i")
    case True thus ?thesis using kj by simp
  next
    case False
    hence "r\<Gamma> \<pi>' k = r\<Gamma> \<pi> k" using extend_rt_Val_facts(1)[OF ext] by simp
    moreover have "r\<tau> \<pi>' = r\<tau> \<pi>" by (rule extend_rt_Val_facts(2)[OF ext])
    ultimately show ?thesis using kj d unfolding known_def by auto
  qed
next
  assume "j \<le> i \<or> known \<pi> j"
  thus "known \<pi>' j"
  proof
    assume ji: "j \<le> i"
    have "r\<Gamma> \<pi>' i = insert (p, v) (r\<Gamma> \<pi> i)" using extend_rt_Val_facts(1)[OF ext] by simp
    thus ?thesis using ji unfolding known_def by blast
  next
    assume "known \<pi> j"
    then obtain k where kj: "j \<le> k" and d: "r\<Gamma> \<pi> k \<noteq> {} \<or> r\<tau> \<pi> k \<noteq> None"
      unfolding known_def by blast
    have g: "r\<Gamma> \<pi> k \<subseteq> r\<Gamma> \<pi>' k" using extend_rt_Val_facts(1)[OF ext] by auto
    have t: "r\<tau> \<pi>' = r\<tau> \<pi>" by (rule extend_rt_Val_facts(2)[OF ext])
    show ?thesis using kj d g t unfolding known_def by auto
  qed
qed

lemma known_TS:
  assumes ext: "extend_rt (rpin.TS i t) \<pi> = Some \<pi>'"
  shows "known \<pi>' j \<longleftrightarrow> (j \<le> i \<or> known \<pi> j)"
proof
  assume "known \<pi>' j"
  then obtain k where kj: "j \<le> k" and d: "r\<Gamma> \<pi>' k \<noteq> {} \<or> r\<tau> \<pi>' k \<noteq> None"
    unfolding known_def by blast
  show "j \<le> i \<or> known \<pi> j"
  proof (cases "k = i")
    case True thus ?thesis using kj by simp
  next
    case False
    hence "r\<tau> \<pi>' k = r\<tau> \<pi> k" using extend_rt_TS_facts(1)[OF ext] by simp
    moreover have "r\<Gamma> \<pi>' = r\<Gamma> \<pi>" by (rule extend_rt_TS_facts(2)[OF ext])
    ultimately show ?thesis using kj d unfolding known_def by auto
  qed
next
  assume "j \<le> i \<or> known \<pi> j"
  thus "known \<pi>' j"
  proof
    assume ji: "j \<le> i"
    have "r\<tau> \<pi>' i = Some t" using extend_rt_TS_facts(1)[OF ext] by simp
    thus ?thesis using ji unfolding known_def by blast
  next
    assume "known \<pi> j"
    then obtain k where kj: "j \<le> k" and d: "r\<Gamma> \<pi> k \<noteq> {} \<or> r\<tau> \<pi> k \<noteq> None"
      unfolding known_def by blast
    have t: "r\<tau> \<pi>' k = (if k = i then Some t else r\<tau> \<pi> k)" using extend_rt_TS_facts(1)[OF ext] by simp
    have g: "r\<Gamma> \<pi>' = r\<Gamma> \<pi>" by (rule extend_rt_TS_facts(2)[OF ext])
    show ?thesis using kj d t g unfolding known_def by (auto split: if_splits)
  qed
qed

text \<open>And the horizon arithmetic the operator invariant needs.\<close>

lemma known_horizon:
  assumes inv: "\<forall>j. known \<pi> j = (j < n)"
      and delta: "\<And>j. known \<pi>' j \<longleftrightarrow> (j \<le> i \<or> known \<pi> j)"
  shows "\<forall>j. known \<pi>' j = (j < max n (Suc i))"
  using inv delta by auto

end
