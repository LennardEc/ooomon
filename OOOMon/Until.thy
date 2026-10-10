(*  Until on the range wire.

    The Temporal.Future twin of Since, and deliberately written as a twin: the STEP LOGIC is
    the prefix track's Until state machine unchanged, absorbed into PART I of this theory when the
    prefix wire was deleted (until_op itself, and everything that spoke the prefix wire's
    Adv/point/wm, is gone).  It
    carries over because insert_alpha / insert_beta / insert_time and the collector
    clean_up_temporal_fut_pos are frontier-parametric -- they take a bare frontier time-point and
    read time only through approximate_ts on the observation sequence, never a watermark and never
    an Adv event.  Temporal.thy is in this session, so none of THAT machinery is restated; it is
    used as it stands.

    Three things differ from the prefix operator, and only three.

    1. THE CHANNEL CARRIER IS A COMPLETED SET, NOT A WATERMARK.  `f :: 2 => tp` becomes
       `dn :: 2 => tpset`, and the argument the output floor is computed from becomes the PREFIX
       FLOOR of those sets, `min (hull_of (dn' 1)) (hull_of (dn' 2))`.  The trigger moves from Adv
       to Stl, since Stl is what advances `dn`.

    2. THE FRONTIER IS DERIVED, NOT THE FLOOR ITSELF.  This is the one genuine difference to
       Since.  A Past verdict at i rests on time-points at or below i, so the joint floor is
       already the frontier; a Future verdict at i rests on time-points ABOVE i, and a time-point
       is only finished once the interval has been left behind, which is what `wm_until_op`
       computes.  So the collector runs at `wm_until_op I obs (min (hull_of (dn' 1))
       (hull_of (dn' 2))) - 1`, an Inf over the obs_seq, and it depends on `obs` as well as on the
       sets.  That dependence is why the timestamp case of the batch theorem has to show the
       derived frontier is STABLE under an insert below the floor (`stab` below) before it can
       hand the invariant to the induction hypothesis.

    3. THE COMPLETION CHANNEL IS WINDOW-QUANTIFIED, AND ITS FLOOR TIER IS THE HORIZON.  `compl_set`
       for Until is the honest window-quantified set (Spec), so the operator announces a real delta
       on BOTH the Stl branch and the TS branch, exactly as Since does.  What differs is which
       time-points that delta contains for free: Since's candidates lie below its anchor, so the
       joint prefix floor finishes them; Until's lie above it, so the free tier is everything below
       `wm_until_op` of the joint floor -- the tau-adjusted horizon, past which every remaining
       candidate is determined to fail.  That is the SAME frontier the collector already runs at,
       so the tier costs nothing new (`until_ok_below_horizon`).  The claim branch still COLLECTS.

    Everything else is shared with Since and is IMPORTED from it rather than restated:
    `valid_ts` (whose TS clause reads the same joint floor on both wires), `obs_after`, the two
    oVal output-algebra lemmas, `settle` with its legality lemmas, the `tp_fails` toolkit and
    the whole `pinned_ins` layer (all stated on two arbitrary time-points, hence read here at the
    SWAPPED positions), and `inj_on_perm_pair`.
*)

theory Until
  imports TemporalCommon
begin

section \<open>PART I: the Until state machine\<close>

text \<open>The Future twin of \<open>Since\<close>'s PART I, verbatim from the prefix-track
  development that this theory absorbed.  Frontier-parametric throughout; the range operator
  below calls it.\<close>

definition wm_until_op :: "Interval.\<I> \<Rightarrow> obs_seq \<Rightarrow> tp \<Rightarrow> tp" where
  "wm_until_op I obs m_in = Inf {i. \<forall>l < m_in. enat (fst (approximate_ts l obs)) \<le> snd (approximate_ts i obs) + right I}"

definition UNTIL :: "Interval.\<I> \<Rightarrow> obs_seq \<Rightarrow> (2 \<Rightarrow> nat list) \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set" where
"UNTIL I obs attrs A B =
  {(v, i).
    \<exists>j \<ge> i. (v, j) \<in> B \<and>
    (\<forall>k \<in> {i ..< j}. (perm_tuple (attrs 2) (attrs 1) v, k) \<in> A) \<and>
    tp_qualifies I obs i j}"

lemma until_seq:
  "((v, m) \<in> UNTIL I obs attrs A B)
   = (\<exists>j. (v, m, j) \<in> SEQ_fut (perm_tuple (attrs 2) (attrs 1)) A B \<and> tp_qualifies I obs m j)"
  by (auto simp: UNTIL_def SEQ_fut_def)

lemma qual_band_fut_run_mono:
  assumes q: "qual_band_fut I obs j (Ranges.Range a x) = Ranges.Range l u"
      and a'a: "a' \<le> a" and xx': "x \<le> x'"
  shows "\<exists>l' u'. qual_band_fut I obs j (Ranges.Range a' x') = Ranges.Range l' u' \<and> l' \<le> l \<and> u \<le> u'"
proof -
  let ?Q = "{i \<in> {a..min x j}. tp_qualifies I obs i j}"
  let ?Q' = "{i \<in> {a'..min x' j}. tp_qualifies I obs i j}"
  have fin: "finite ?Q" and fin': "finite ?Q'" by auto
  have ne: "?Q \<noteq> {}" using q by (auto simp: qual_band_fut_def Let_def split: if_splits)
  have lu: "l = Min ?Q" "u = Max ?Q" using q ne by (auto simp: qual_band_fut_def Let_def split: if_splits)
  have sub: "?Q \<subseteq> ?Q'" using a'a xx' by auto
  have ne': "?Q' \<noteq> {}" using ne sub by auto
  have qb': "qual_band_fut I obs j (Ranges.Range a' x') = Ranges.Range (Min ?Q') (Max ?Q')"
    using ne' by (simp add: qual_band_fut_def Let_def)
  have "Min ?Q' \<le> l" unfolding lu(1) using Min_le[OF fin'] Min_in[OF fin ne] sub by blast
  moreover have "u \<le> Max ?Q'" unfolding lu(2) using Max_ge[OF fin'] Max_in[OF fin ne] sub by blast
  ultimately show ?thesis using qb' by blast
qed

lemma qual_band_fut_min_anchor_mono:
  assumes wfobs: "wf_obs_seq obs"
      and jj': "j \<le> j'"
      and qb:  "qual_band_fut I obs j  r = Ranges.Range l u"
      and qb': "qual_band_fut I obs j' r = Ranges.Range l' u'"
  shows "l \<le> l'"
proof (rule ccontr)
  assume "\<not> l \<le> l'"
  hence ll': "l' < l" by simp
  note mwf = approximate_ts_mono_wf[OF wfobs]
  have lmem: "in_range l (qual_band_fut I obs j r)" using qb qual_band_fut_le[OF qb] by (simp add: in_range_def)
  have l'mem: "in_range l' (qual_band_fut I obs j' r)" using qb' qual_band_fut_le[OF qb'] by (simp add: in_range_def)
  have lq: "tp_qualifies I obs l j" and lj: "l \<le> j"
    using qual_band_fut_in_range[OF wfobs] lmem by auto
  have l'q: "tp_qualifies I obs l' j'" and l'j': "l' \<le> j'" and l'r: "in_range l' r"
    using qual_band_fut_in_range[OF wfobs] l'mem by auto
  have l'j: "l' \<le> j" using ll' lj by simp
  have l'nej': "j' \<noteq> l'" using ll' lj jj' by linarith
  have low: "left I = 0 \<or> snd (approximate_ts l' obs) + enat (left I) \<le> enat (fst (approximate_ts j obs))"
  proof (cases "left I = 0")
    case True thus ?thesis by simp
  next
    case False
    have "snd (approximate_ts l obs) + enat (left I) \<le> enat (fst (approximate_ts j obs))"
      using lq False unfolding tp_qualifies_def by auto
    moreover have "snd (approximate_ts l' obs) \<le> snd (approximate_ts l obs)"
      using mwf[of l' l] ll' by auto
    ultimately show ?thesis by (meson add_right_mono order_trans)
  qed
  have up: "snd (approximate_ts j obs) \<le> enat (fst (approximate_ts l' obs)) + right I"
  proof -
    have "snd (approximate_ts j obs) \<le> snd (approximate_ts j' obs)"
      using mwf[OF jj'] by auto
    moreover have "snd (approximate_ts j' obs) \<le> enat (fst (approximate_ts l' obs)) + right I"
      using l'q l'nej' unfolding tp_qualifies_def by auto
    ultimately show ?thesis by (meson order_trans)
  qed
  have l'qj: "tp_qualifies I obs l' j" unfolding tp_qualifies_def using low up by simp
  have "in_range l' (qual_band_fut I obs j r)"
    using qual_band_fut_in_range[OF wfobs] l'qj l'j l'r by auto
  hence "l \<le> l'" using qb by (simp add: in_range_def)
  with ll' show False by simp
qed

lemma qual_band_fut_max_anchor_mono:
  assumes wfobs: "wf_obs_seq obs"
      and jj': "j \<le> j'"
      and qb:  "qual_band_fut I obs j  r = Ranges.Range l u"
      and qb': "qual_band_fut I obs j' r = Ranges.Range l' u'"
  shows "u \<le> u'"
proof (rule ccontr)
  assume "\<not> u \<le> u'"
  hence uu': "u' < u" by simp
  note mwf = approximate_ts_mono_wf[OF wfobs]
  have umem: "in_range u (qual_band_fut I obs j r)" using qb qual_band_fut_le[OF qb] by (simp add: in_range_def)
  have l'mem: "in_range l' (qual_band_fut I obs j' r)" using qb' qual_band_fut_le[OF qb'] by (simp add: in_range_def)
  have uq: "tp_qualifies I obs u j" and uj: "u \<le> j" and ur: "in_range u r"
    using qual_band_fut_in_range[OF wfobs] umem by auto
  have l'q: "tp_qualifies I obs l' j'" and l'j': "l' \<le> j'"
    using qual_band_fut_in_range[OF wfobs] l'mem by auto
  have l'u: "l' \<le> u" using qual_band_fut_le[OF qb'] uu' by simp
  have uj': "u \<le> j'" using uj jj' by simp
  have l'nej': "j' \<noteq> l'" using qual_band_fut_le[OF qb'] uu' uj jj' by linarith
  have low: "left I = 0 \<or> snd (approximate_ts u obs) + enat (left I) \<le> enat (fst (approximate_ts j' obs))"
  proof (cases "left I = 0")
    case True thus ?thesis by simp
  next
    case False
    have "snd (approximate_ts u obs) + enat (left I) \<le> enat (fst (approximate_ts j obs))"
      using uq False unfolding tp_qualifies_def by auto
    moreover have "enat (fst (approximate_ts j obs)) \<le> enat (fst (approximate_ts j' obs))"
      using mwf[OF jj'] by auto
    ultimately show ?thesis by (meson order_trans)
  qed
  have up: "snd (approximate_ts j' obs) \<le> enat (fst (approximate_ts u obs)) + right I"
  proof -
    have "snd (approximate_ts j' obs) \<le> enat (fst (approximate_ts l' obs)) + right I"
      using l'q l'nej' unfolding tp_qualifies_def by auto
    moreover have "enat (fst (approximate_ts l' obs)) \<le> enat (fst (approximate_ts u obs))"
      using mwf[of l' u] l'u by auto
    ultimately show ?thesis by (meson add_right_mono order_trans)
  qed
  have uqj': "tp_qualifies I obs u j'" unfolding tp_qualifies_def using low up by simp
  have "in_range u (qual_band_fut I obs j' r)"
    using qual_band_fut_in_range[OF wfobs] uqj' uj' ur by auto
  hence "u \<le> u'" using qb' by (simp add: in_range_def)
  with uu' show False by simp
qed

lemma wm_until_op_set_nonempty:
  assumes wf: "wf_obs_seq obs"
  shows "{i. \<forall>l < m. enat (fst (approximate_ts l obs)) \<le> snd (approximate_ts i obs) + right I} \<noteq> {}"
proof (cases "m = 0")
  case True thus ?thesis by auto
next
  case False
  have "m - 1 \<in> {i. \<forall>l < m. enat (fst (approximate_ts l obs)) \<le> snd (approximate_ts i obs) + right I}"
  proof (intro CollectI allI impI)
    fix l assume "l < m"
    hence lj: "l \<le> m - 1" using False by simp
    have "enat (fst (approximate_ts l obs)) \<le> enat (fst (approximate_ts (m - 1) obs))"
      using conjunct1[OF approximate_ts_mono_wf[OF wf lj]] by simp
    also have "\<dots> \<le> snd (approximate_ts (m - 1) obs)" by (rule approximate_ts_lo_le_hi[OF wf])
    also have "\<dots> \<le> snd (approximate_ts (m - 1) obs) + right I" by (simp add: add_increasing2)
    finally show "enat (fst (approximate_ts l obs)) \<le> snd (approximate_ts (m - 1) obs) + right I" .
  qed
  thus ?thesis by blast
qed

lemma wm_until_op_mono:
  assumes wf: "wf_obs_seq obs" and le: "m1 \<le> m2"
  shows "wm_until_op I obs m1 \<le> wm_until_op I obs m2"
proof -
  let ?S1 = "{i. \<forall>l < m1. enat (fst (approximate_ts l obs)) \<le> snd (approximate_ts i obs) + right I}"
  let ?S2 = "{i. \<forall>l < m2. enat (fst (approximate_ts l obs)) \<le> snd (approximate_ts i obs) + right I}"
  have sub: "?S2 \<subseteq> ?S1" using le by (blast intro: order_less_le_trans)
  have ne2: "?S2 \<noteq> {}" by (rule wm_until_op_set_nonempty[OF wf])
  have "Inf ?S2 \<in> ?S2" by (rule Inf_nat_def1[OF ne2])
  hence "Inf ?S2 \<in> ?S1" using sub by blast
  hence "Inf ?S1 \<le> Inf ?S2" by (simp add: wellorder_Inf_le1)
  thus ?thesis unfolding wm_until_op_def by simp
qed



definition active_seq_maximal_fut :: "('a list \<Rightarrow> 'a list) \<Rightarrow> ('a list \<times> tp) set \<Rightarrow> 'a list \<Rightarrow> Sats \<Rightarrow> bool" where
  "active_seq_maximal_fut proj ooov\<alpha> v sats \<longleftrightarrow> (\<forall>s \<in> set (active sats). seq s = 0 \<or> (proj v, seq s - 1) \<notin> ooov\<alpha>)"

definition parked_seq_maximal_fut :: "('a list \<Rightarrow> 'a list) \<Rightarrow> ('a list \<times> tp) set \<Rightarrow> 'a list \<Rightarrow> Sats \<Rightarrow> bool" where
  "parked_seq_maximal_fut proj ooov\<alpha> v sats \<longleftrightarrow> (\<forall>s \<in> set (parked sats). sequence s \<le> beta_tp s \<and> (sequence s = 0 \<or> (proj v, sequence s - 1) \<notin> ooov\<alpha>))"

definition sats_maximal_fut :: "('a list \<Rightarrow> 'a list) \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<Rightarrow> ((('a list) \<Rightarrow> Sats option) \<times> nat list) option) \<Rightarrow> bool" where
  "sats_maximal_fut proj ooov\<alpha> sats_seqs \<longleftrightarrow>
    (\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow>
        active_seq_maximal_fut proj ooov\<alpha> \<beta>_key sats \<and> parked_seq_maximal_fut proj ooov\<alpha> \<beta>_key sats)"

lemma cs_Cons_fut:
  "collect_seq Temporal.Future tp (x # xs) (\<lambda>i y. i - 1 = y) []
   = (if tp - 1 = x then x # collect_seq Temporal.Future (tp - 1) xs (\<lambda>i y. i - 1 = y) [] else [])"
proof (cases "tp - 1 = x")
  case True
  have "collect_seq Temporal.Future tp (x # xs) (\<lambda>i y. i - 1 = y) []
      = collect_seq Temporal.Future (tp - 1) xs (\<lambda>i y. i - 1 = y) [x]" using True by simp
  also have "\<dots> = [x] @ collect_seq Temporal.Future (tp - 1) xs (\<lambda>i y. i - 1 = y) []"
    by (rule collect_seq_acc)
  finally show ?thesis using True by simp
next
  case False then show ?thesis by simp
qed

lemma cs_index_mem_fut:
  "j < tp \<Longrightarrow> tp - length (collect_seq Temporal.Future tp xs (\<lambda>i y. i - 1 = y) []) \<le> j \<Longrightarrow> j \<in> set xs"
proof (induct xs arbitrary: tp j)
  case Nil then show ?case by simp
next
  case (Cons x xs)
  show ?case
  proof (cases "tp - 1 = x")
    case False
    with Cons.prems show ?thesis by (simp add: cs_Cons_fut)
  next
    case True
    have cc: "collect_seq Temporal.Future tp (x # xs) (\<lambda>i y. i - 1 = y) []
            = x # collect_seq Temporal.Future (tp - 1) xs (\<lambda>i y. i - 1 = y) []"
    proof -
      have "collect_seq Temporal.Future tp (x # xs) (\<lambda>i y. i - 1 = y) []
          = collect_seq Temporal.Future (tp - 1) xs (\<lambda>i y. i - 1 = y) [x]"
        using True by simp
      also have "\<dots> = [x] @ collect_seq Temporal.Future (tp - 1) xs (\<lambda>i y. i - 1 = y) []"
        by (rule collect_seq_acc)
      finally show ?thesis by simp
    qed
    from Cons.prems(2) have len: "(tp - 1) - length (collect_seq Temporal.Future (tp - 1) xs (\<lambda>i y. i - 1 = y) []) \<le> j"
      unfolding cc by simp
    show ?thesis
    proof (cases "j = tp - 1")
      case True with \<open>tp - 1 = x\<close> show ?thesis by simp
    next
      case False
      with \<open>j < tp\<close> have "j < tp - 1" by linarith
      from Cons.hyps[OF this len] show ?thesis by simp
    qed
  qed
qed

lemma cs_run_complete_fut:
  "sorted (rev xs) \<Longrightarrow> distinct xs \<Longrightarrow> (\<forall>x\<in>set xs. x < tp) \<Longrightarrow> (\<forall>k. j \<le> k \<and> k < tp \<longrightarrow> k \<in> set xs) \<Longrightarrow>
   tp - length (collect_seq Temporal.Future tp xs (\<lambda>i y. i - 1 = y) []) \<le> j"
proof (induct xs arbitrary: tp j)
  case Nil
  thus ?case by auto
next
  case (Cons x xs)
  show ?case
  proof (cases "j < tp")
    case False thus ?thesis by simp
  next
    case True
    have mem: "tp - 1 \<in> set (x # xs)" using Cons.prems(4) True by auto
    have xmax: "\<And>y. y \<in> set (x # xs) \<Longrightarrow> y \<le> x" using Cons.prems(1) by (auto simp: sorted_append)
    have xeq: "x = tp - 1"
    proof -
      have "tp - 1 \<le> x" using xmax[OF mem] .
      moreover have "x < tp" using Cons.prems(3) by simp
      ultimately show ?thesis by simp
    qed
    have sx: "sorted (rev xs)" using Cons.prems(1) by (simp add: sorted_append)
    have dx: "distinct xs" using Cons.prems(2) by simp
    have gx: "\<forall>y\<in>set xs. y < tp - 1"
    proof
      fix y assume y: "y \<in> set xs"
      have "y \<le> tp - 1" using xmax y xeq by auto
      moreover have "y \<noteq> tp - 1" using Cons.prems(2) xeq y by auto
      ultimately show "y < tp - 1" by simp
    qed
    have runx: "\<forall>k. j \<le> k \<and> k < tp - 1 \<longrightarrow> k \<in> set xs"
    proof (intro allI impI)
      fix k assume k: "j \<le> k \<and> k < tp - 1"
      hence "j \<le> k" "k < tp" using True by auto
      with Cons.prems(4) have "k \<in> set (x # xs)" by auto
      with k xeq show "k \<in> set xs" by auto
    qed
    from Cons.hyps[OF sx dx gx runx]
    have IH: "(tp - 1) - length (collect_seq Temporal.Future (tp - 1) xs (\<lambda>i y. i - 1 = y) []) \<le> j" .
    have cc: "collect_seq Temporal.Future tp (x # xs) (\<lambda>i y. i - 1 = y) []
            = x # collect_seq Temporal.Future (tp - 1) xs (\<lambda>i y. i - 1 = y) []"
    proof -
      have "collect_seq Temporal.Future tp (x # xs) (\<lambda>i y. i - 1 = y) []
          = collect_seq Temporal.Future (tp - 1) xs (\<lambda>i y. i - 1 = y) [x]"
        using xeq by simp
      also have "\<dots> = [x] @ collect_seq Temporal.Future (tp - 1) xs (\<lambda>i y. i - 1 = y) []"
        by (rule collect_seq_acc)
      finally show ?thesis by simp
    qed
    show ?thesis unfolding cc using IH by simp
  qed
qed

lemma get_pseq_run_mem_fut:
  assumes "j < tp" and "low (get_pseq Temporal.Future tp pseq) \<le> j"
  shows "j \<in> set pseq"
proof -
  have "tp - length (collect_seq Temporal.Future tp (filter (\<lambda>i. i < tp) (rev (sort pseq))) (\<lambda>i y. i - 1 = y) []) \<le> j"
    using assms(2) by (simp add: get_pseq_def)
  from cs_index_mem_fut[OF assms(1) this] have "j \<in> set (filter (\<lambda>i. i < tp) (rev (sort pseq)))" .
  then show ?thesis by auto
qed

lemma get_pseq_run_alpha_fut:
  assumes "set pseq = {j. (proj v, j) \<in> ooov\<alpha> \<and> LA j}"
      and "j < tp" and "low (get_pseq Temporal.Future tp pseq) \<le> j"
  shows "(proj v, j) \<in> ooov\<alpha>"
  using get_pseq_run_mem_fut[OF assms(2,3)] assms(1) by auto

lemma get_pseq_run_complete_fut:
  assumes inv: "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> LA k}"
      and dist: "distinct pseq"
      and run: "\<forall>k. j \<le> k \<and> k < tp \<longrightarrow> (proj v, k) \<in> ooov\<alpha>"
      and lv: "\<forall>k. j \<le> k \<and> k < tp \<longrightarrow> LA k"
  shows "low (get_pseq Temporal.Future tp pseq) \<le> j"
proof -
  let ?xs = "filter (\<lambda>i. i < tp) (rev (sort pseq))"
  have srt: "sorted (rev ?xs)" by (simp add: rev_filter sorted_filter)
  have dst: "distinct ?xs" using dist by simp
  have lt: "\<forall>x\<in>set ?xs. x < tp" by auto
  have cov: "\<forall>k. j \<le> k \<and> k < tp \<longrightarrow> k \<in> set ?xs"
    using run lv inv by auto
  from cs_run_complete_fut[OF srt dst lt cov]
  have "tp - length (collect_seq Temporal.Future tp ?xs (\<lambda>i y. i - 1 = y) []) \<le> j" .
  thus ?thesis by (simp add: get_pseq_def)
qed

lemma low_get_pseq_Future_le: "low (get_pseq Temporal.Future tp pseq) \<le> tp"
  by (simp add: get_pseq_def)

lemma wf_Sat_pre_Future_unfold:
  "wf_Sat_pre Temporal.Future proj ooov\<alpha> ooov\<beta> v s \<longleftrightarrow>
   lowest_tp s \<le> highest_tp s \<and> lowest_out s \<le> highest_out s \<and>
   seq s \<le> highest_tp s \<and> lowest_out s \<le> lowest_tp s \<and>
   highest_out s \<le> highest_tp s \<and> seq s \<le> lowest_out s \<and>
   (v, lowest_tp s) \<in> ooov\<beta> \<and> (v, highest_tp s) \<in> ooov\<beta> \<and>
   (\<forall>i\<in>{seq s ..< lowest_tp s}. (proj v, i) \<in> ooov\<alpha>)"
  by (auto simp: wf_Sat_pre_def)

lemma wf_Sat_pre_imp_wf_fut:
  assumes "wf_Sat_pre Temporal.Future proj ooov\<alpha> ooov\<beta> v s"
      and "{lowest_out s .. highest_out s} =
            {i. \<exists>j. (v, i, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s
                    \<and> tp_qualifies I obs i j}"
      and "region_subsumes_fut proj I obs ooov\<alpha> v s"
    shows "wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v s"
  using assms by (simp add: wf_Sat_Future_def)

lemma compute_sat_Inr_wf_Sat_core_fut:
  assumes cs:   "compute_sat Temporal.Future i I obs pseq = (Inr lone, ov)"
      and wfobs: "wf_obs_seq obs"
      and alpha: "\<And>k. k < i \<Longrightarrow> low (get_pseq Temporal.Future i pseq) \<le> k \<Longrightarrow> (proj v, k) \<in> ooov\<alpha>"
      and complete: "\<And>q. q \<le> i \<Longrightarrow> tp_qualifies I obs q i \<Longrightarrow> (\<forall>k\<in>{q..<i}. (proj v, k) \<in> ooov\<alpha>) \<Longrightarrow>
                         low (get_pseq Temporal.Future i pseq) \<le> q"
  shows "wf_Sat Temporal.Future proj I obs ooov\<alpha> (insert (v,i) ooov\<beta>) v lone"
proof -
  let ?S  = "low (get_pseq Temporal.Future i pseq)"
  from compute_sat_Inr_shape_fut[OF cs]
  have lone_eq: "lone = Sat i i ?S (low ov) (up ov)"
   and ov_eq:   "ov = qual_band_fut I obs i (get_pseq Temporal.Future i pseq)"
   and lohi:    "low ov \<le> up ov" by auto
  have Si: "?S \<le> i" by (rule low_get_pseq_Future_le)
  have gp: "get_pseq Temporal.Future i pseq = Range ?S i" by (simp add: get_pseq_def)
  have ne: "ov \<noteq> Empty" using cs by (auto simp: compute_sat_def Let_def split: if_splits)
  obtain lo hi where ov_R: "ov = Range lo hi" using ne by (cases ov) auto
  have low_ov: "low ov = lo" and up_ov: "up ov = hi" using ov_R by simp_all
  have memiff: "\<And>q. in_range q ov \<longleftrightarrow> (?S \<le> q \<and> q \<le> i \<and> tp_qualifies I obs q i)"
  proof -
    fix q
    obtain s0 where gp0: "get_pseq Temporal.Future i pseq = Range s0 i" using gp by blast
    have inr: "in_range q (get_pseq Temporal.Future i pseq) = (?S \<le> q \<and> q \<le> i)"
      using gp0 by (simp add: in_range_def)
    have "in_range q ov \<longleftrightarrow> in_range q (get_pseq Temporal.Future i pseq) \<and> q \<le> i \<and> tp_qualifies I obs q i"
      unfolding ov_eq by (rule qual_band_fut_in_range[OF wfobs])
    also have "\<dots> \<longleftrightarrow> (?S \<le> q \<and> q \<le> i \<and> tp_qualifies I obs q i)" using inr by blast
    finally show "in_range q ov \<longleftrightarrow> (?S \<le> q \<and> q \<le> i \<and> tp_qualifies I obs q i)" .
  qed
  have lo_mem: "in_range lo ov" and hi_mem: "in_range hi ov"
    using ov_R lohi low_ov up_ov by (simp_all add: in_range_def)
  have Slo: "?S \<le> low ov" and loi: "low ov \<le> i" using memiff[of lo] lo_mem low_ov by simp_all
  have Shi: "?S \<le> up ov" and hii: "up ov \<le> i" using memiff[of hi] hi_mem up_ov by simp_all
  have ext: "\<forall>k\<in>{?S..<i}. (proj v, k) \<in> ooov\<alpha>" using alpha by auto
  have pre: "wf_Sat_pre Temporal.Future proj ooov\<alpha> (insert (v,i) ooov\<beta>) v lone"
    unfolding lone_eq wf_Sat_pre_Future_unfold Sat.sel
    using Si lohi Slo loi Shi hii ext by auto
  have out: "{lowest_out lone .. highest_out lone} =
      {q. \<exists>j. (v,q,j) \<in> SEQ_fut proj ooov\<alpha> (insert (v,i) ooov\<beta>) \<and> lowest_tp lone \<le> j \<and> j \<le> highest_tp lone
              \<and> tp_qualifies I obs q j}"
  proof (rule set_eqI)
    fix q
    have sl: "lowest_out lone = low ov" "highest_out lone = up ov"
             "lowest_tp lone = i" "highest_tp lone = i" by (simp_all add: lone_eq)
    show "(q \<in> {lowest_out lone .. highest_out lone})
        = (q \<in> {q. \<exists>j. (v,q,j) \<in> SEQ_fut proj ooov\<alpha> (insert (v,i) ooov\<beta>) \<and> lowest_tp lone \<le> j \<and> j \<le> highest_tp lone
                       \<and> tp_qualifies I obs q j})"
    proof
      assume "q \<in> {lowest_out lone .. highest_out lone}"
      hence "in_range q ov" using sl low_ov up_ov ov_R by (simp add: in_range_def)
      hence Sq: "?S \<le> q" and qi: "q \<le> i" and tq: "tp_qualifies I obs q i" using memiff by auto
      have "(v,q,i) \<in> SEQ_fut proj ooov\<alpha> (insert (v,i) ooov\<beta>)"
        using qi Sq alpha by (auto simp: SEQ_fut_def)
      thus "q \<in> {q. \<exists>j. (v,q,j) \<in> SEQ_fut proj ooov\<alpha> (insert (v,i) ooov\<beta>) \<and> lowest_tp lone \<le> j \<and> j \<le> highest_tp lone
                       \<and> tp_qualifies I obs q j}" using sl tq by auto
    next
      assume "q \<in> {q. \<exists>j. (v,q,j) \<in> SEQ_fut proj ooov\<alpha> (insert (v,i) ooov\<beta>) \<and> lowest_tp lone \<le> j \<and> j \<le> highest_tp lone
                       \<and> tp_qualifies I obs q j}"
      then obtain j where seq: "(v,q,j) \<in> SEQ_fut proj ooov\<alpha> (insert (v,i) ooov\<beta>)"
        and ji: "j = i" and tq: "tp_qualifies I obs q i" using sl by auto
      from seq ji have qi: "q \<le> i" and run: "\<forall>k\<in>{q..<i}. (proj v, k) \<in> ooov\<alpha>"
        by (auto simp: SEQ_fut_def)
      have Sq: "?S \<le> q" by (rule complete[OF qi tq run])
      have "in_range q ov" using memiff Sq qi tq by auto
      thus "q \<in> {lowest_out lone .. highest_out lone}" using sl ov_R low_ov up_ov by (simp add: in_range_def)
    qed
  qed
  have rs: "region_subsumes_fut proj I obs ooov\<alpha> v lone"
    unfolding region_subsumes_fut_def lone_eq Sat.sel
  proof (intro allI impI, elim conjE)
    fix tp q
    assume tlo: "i \<le> tp" and thi: "tp \<le> i" and tq: "q \<le> tp"
       and ir: "tp_qualifies I obs q tp"
       and run: "\<forall>k\<in>{q..<tp}. (proj v, k) \<in> ooov\<alpha>"
    have tpi: "tp = i" using tlo thi by simp
    have qi: "q \<le> i" using tq tpi by simp
    have run': "\<forall>k\<in>{q..<i}. (proj v, k) \<in> ooov\<alpha>" using run tpi by auto
    have ir': "tp_qualifies I obs q i" using ir tpi by simp
    have Sq: "?S \<le> q" by (rule complete[OF qi ir' run'])
    have "in_range q ov" using memiff Sq qi ir tpi by auto
    thus "low ov \<le> q \<and> q \<le> up ov" using ov_R low_ov up_ov by (simp add: in_range_def)
  qed
  show ?thesis using pre out rs by (rule wf_Sat_pre_imp_wf_fut)
qed

text \<open>A fresh witness \<open>i\<close> can only start chains through itself, so every qualifying alpha run
  towards it is live (\<open>reach\<close>), hence stored, and the stored run is complete for it.\<close>

lemma compute_sat_Inr_wf_Sat_Future:
  assumes cs:   "compute_sat Temporal.Future i I obs pseq = (Inr lone, ov)"
      and wfobs: "wf_obs_seq obs"
      and inv:  "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> LA k}"
      and dist: "distinct pseq"
      and reach: "\<And>q. q \<le> i \<Longrightarrow> tp_qualifies I obs q i \<Longrightarrow> \<forall>k. q \<le> k \<and> k < i \<longrightarrow> (proj v, k) \<in> ooov\<alpha> \<Longrightarrow>
                     \<forall>k. q \<le> k \<and> k < i \<longrightarrow> LA k"
  shows "wf_Sat Temporal.Future proj I obs ooov\<alpha> (insert (v,i) ooov\<beta>) v lone"
proof (rule compute_sat_Inr_wf_Sat_core_fut[OF cs wfobs])
  show "\<And>k. k < i \<Longrightarrow> low (get_pseq Temporal.Future i pseq) \<le> k \<Longrightarrow> (proj v, k) \<in> ooov\<alpha>"
    using inv by (rule get_pseq_run_alpha_fut)
  fix q assume qi: "q \<le> i" and tq: "tp_qualifies I obs q i" and run: "\<forall>k\<in>{q..<i}. (proj v, k) \<in> ooov\<alpha>"
  have run': "\<forall>k. q \<le> k \<and> k < i \<longrightarrow> (proj v, k) \<in> ooov\<alpha>" using run by auto
  show "low (get_pseq Temporal.Future i pseq) \<le> q"
    by (rule get_pseq_run_complete_fut[where proj=proj and v=v, OF inv dist run' reach[OF qi tq run']])
qed

lemma compute_sat_Inr_wf_Sat_mem_fut:
  assumes cs:   "compute_sat Temporal.Future i I obs pseq = (Inr lone, ov)"
      and wfobs: "wf_obs_seq obs"
      and inv:  "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> LA k}"
      and dist: "distinct pseq"
      and reach: "\<And>q. q \<le> i \<Longrightarrow> tp_qualifies I obs q i \<Longrightarrow> \<forall>k. q \<le> k \<and> k < i \<longrightarrow> (proj v, k) \<in> ooov\<alpha> \<Longrightarrow>
                     \<forall>k. q \<le> k \<and> k < i \<longrightarrow> LA k"
      and mem:  "(v, i) \<in> ooov\<beta>"
  shows "wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v lone"
proof -
  have e: "insert (v, i) ooov\<beta> = ooov\<beta>" using mem by blast
  have "wf_Sat Temporal.Future proj I obs ooov\<alpha> (insert (v, i) ooov\<beta>) v lone"
    by (rule compute_sat_Inr_wf_Sat_Future[where proj=proj and v=v and LA=LA, OF cs wfobs inv dist reach])
  thus ?thesis using e by simp
qed

lemma is_connected_mono_fut:
  assumes c:  "is_connected Temporal.Future x y"
      and x1: "seq x \<le> highest_tp x" and x2: "lowest_out x \<le> highest_out x"
      and b1: "seq big \<le> seq x" and b2: "highest_tp x \<le> highest_tp big"
      and b3: "lowest_out big \<le> lowest_out x" and b4: "highest_out x \<le> highest_out big"
  shows "is_connected Temporal.Future big y"
proof -
  from c have
        c1: "min (seq x) (highest_tp x + 1) \<le> max (seq y) (highest_tp y)"
    and c2: "min (seq y) (highest_tp y) \<le> max (seq x) (highest_tp x + 1)"
    and c3: "min (lowest_out x) (highest_out x + 1) \<le> max (lowest_out y) (highest_out y)"
    and c4: "min (lowest_out y) (highest_out y) \<le> max (lowest_out x) (highest_out x + 1)"
    by (auto simp: is_connected_def future_overlap_pair_def wf_overlapping_def)
  show ?thesis
    unfolding is_connected_def future_overlap_pair_def wf_overlapping_def
    using c1 c2 c3 c4 x1 x2 b1 b2 b3 b4 by (auto simp: min_def max_def)
qed

lemma is_connected_mono_snd_fut:
  assumes c:  "is_connected Temporal.Future x y"
      and y1: "seq y \<le> highest_tp y" and y2: "lowest_out y \<le> highest_out y"
      and b1: "seq big \<le> seq y" and b2: "highest_tp y \<le> highest_tp big"
      and b3: "lowest_out big \<le> lowest_out y" and b4: "highest_out y \<le> highest_out big"
  shows "is_connected Temporal.Future x big"
proof -
  from c have
        c1: "min (seq x) (highest_tp x + 1) \<le> max (seq y) (highest_tp y)"
    and c2: "min (seq y) (highest_tp y) \<le> max (seq x) (highest_tp x + 1)"
    and c3: "min (lowest_out x) (highest_out x + 1) \<le> max (lowest_out y) (highest_out y)"
    and c4: "min (lowest_out y) (highest_out y) \<le> max (lowest_out x) (highest_out x + 1)"
    by (auto simp: is_connected_def future_overlap_pair_def wf_overlapping_def)
  show ?thesis
    unfolding is_connected_def future_overlap_pair_def wf_overlapping_def
    using c1 c2 c3 c4 y1 y2 b1 b2 b3 b4 by (auto simp: min_def max_def)
qed

lemma is_connected_FutureD':
  assumes "seq a \<le> highest_tp a" "lowest_out a \<le> highest_out a"
      and "seq b \<le> highest_tp b" "lowest_out b \<le> highest_out b"
      and "is_connected Temporal.Future a b"
  shows "seq a \<le> highest_tp b \<and> seq b \<le> highest_tp a + 1 \<and>
         lowest_out a \<le> highest_out b \<and> lowest_out b \<le> highest_out a + 1"
  using assms by (auto simp: is_connected_def future_overlap_pair_def wf_overlapping_def min_def max_def)

definition "active_beta_fut proj ooov\<alpha> ooov\<beta> I obs v i \<longleftrightarrow>
  (\<exists>i'. (v, i', i) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs i' i)"

lemma gap_subsume_dir_fut:
  assumes wfx:  "wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v x"
      and wfy:  "wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v y"
      and wfobs: "wf_obs_seq obs"
      and ordx: "highest_tp x < tp" and ordy: "tp < lowest_tp y"
      and reach: "seq y \<le> tp"
      and seam:  "lowest_out y \<le> highest_out x + 1"
      and ti: "i \<le> tp" and ir: "tp_qualifies I obs i tp"
      and al: "\<forall>k\<in>{i..<tp}. (proj v, k) \<in> ooov\<alpha>"
  shows "(lowest_out x \<le> i \<and> i \<le> highest_out x) \<or> (lowest_out y \<le> i \<and> i \<le> highest_out y)"
proof -
  note mwf = approximate_ts_mono_wf[OF wfobs]
  from wfy have ybeta: "(v, lowest_tp y) \<in> ooov\<beta>"
    and yreach: "\<forall>k\<in>{seq y..<lowest_tp y}. (proj v, k) \<in> ooov\<alpha>"
    and ylohi: "lowest_out y \<le> highest_out y" and ytp: "lowest_tp y \<le> highest_tp y"
    by (auto simp: wf_Sat_Future_def wf_Sat_pre_def)
  from wfy have y_out: "{lowest_out y .. highest_out y} =
      {i. \<exists>j. (v,i,j)\<in>SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> lowest_tp y \<le> j \<and> j \<le> highest_tp y \<and> tp_qualifies I obs i j}"
    by (simp add: wf_Sat_Future_def)
  from wfx have xbeta: "(v, highest_tp x) \<in> ooov\<beta>" and xlohi: "lowest_out x \<le> highest_out x"
    and xtp: "lowest_tp x \<le> highest_tp x" and xouthi: "highest_out x \<le> highest_tp x"
    by (auto simp: wf_Sat_Future_def wf_Sat_pre_def)
  from wfx have x_out: "{lowest_out x .. highest_out x} =
      {i. \<exists>j. (v,i,j)\<in>SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> lowest_tp x \<le> j \<and> j \<le> highest_tp x \<and> tp_qualifies I obs i j}"
    by (simp add: wf_Sat_Future_def)
  have "lowest_out y \<in> {lowest_out y .. highest_out y}" using ylohi by simp
  with y_out obtain jy where jy: "(v, lowest_out y, jy) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta>"
      "lowest_tp y \<le> jy" "jy \<le> highest_tp y" "tp_qualifies I obs (lowest_out y) jy" by auto
  have "highest_out x \<in> {lowest_out x .. highest_out x}" using xlohi by simp
  with x_out obtain jx where jx: "(v, highest_out x, jx) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta>"
      "lowest_tp x \<le> jx" "jx \<le> highest_tp x" "tp_qualifies I obs (highest_out x) jx" by auto
  show ?thesis
  proof (cases "lowest_out y \<le> i")
    case True
    have L: "left I = 0 \<or> snd (approximate_ts i obs) + enat (left I) \<le> enat (fst (approximate_ts (lowest_tp y) obs))"
    proof (cases "left I = 0")
      case True thus ?thesis by simp
    next
      case False
      hence irL: "snd (approximate_ts i obs) + enat (left I) \<le> enat (fst (approximate_ts tp obs))"
        using ir unfolding tp_qualifies_def by auto
      have "enat (fst (approximate_ts tp obs)) \<le> enat (fst (approximate_ts (lowest_tp y) obs))"
        using mwf[of tp "lowest_tp y"] ordy by auto
      thus ?thesis using irL by (meson order_trans)
    qed
    have R: "snd (approximate_ts (lowest_tp y) obs) \<le> enat (fst (approximate_ts i obs)) + right I"
    proof -
      have "snd (approximate_ts (lowest_tp y) obs) \<le> snd (approximate_ts jy obs)"
        using mwf[of "lowest_tp y" jy] jy(2) by auto
      moreover have jyne: "jy \<noteq> lowest_out y" using jy(2) True ti ordy by linarith
      moreover have "snd (approximate_ts jy obs) \<le> enat (fst (approximate_ts (lowest_out y) obs)) + right I"
        using jy(4) jyne unfolding tp_qualifies_def by auto
      moreover have "enat (fst (approximate_ts (lowest_out y) obs)) + right I \<le> enat (fst (approximate_ts i obs)) + right I"
        using mwf[of "lowest_out y" i] True by (auto simp: add_right_mono)
      ultimately show ?thesis by (meson order_trans)
    qed
    have tqy: "tp_qualifies I obs i (lowest_tp y)" unfolding tp_qualifies_def using L R by simp
    have areach: "\<forall>k\<in>{i..<lowest_tp y}. (proj v,k)\<in>ooov\<alpha>"
    proof
      fix k assume "k \<in> {i..<lowest_tp y}"
      hence k: "i \<le> k" "k < lowest_tp y" by auto
      show "(proj v,k)\<in>ooov\<alpha>"
        using k al yreach reach by (cases "k < tp") auto
    qed
    have ti': "i \<le> lowest_tp y" using ti ordy by simp
    have "(v,i,lowest_tp y) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta>"
      using ti' ybeta areach by (auto simp: SEQ_fut_def)
    hence "i \<in> {lowest_out y .. highest_out y}" using y_out ytp tqy by auto
    thus ?thesis by auto
  next
    case False
    hence loyi: "i < lowest_out y" by simp
    have hoxi: "i \<le> highest_out x" using seam loyi by simp
    have ixtp: "i \<le> highest_tp x" using hoxi xouthi by simp
    have L: "left I = 0 \<or> snd (approximate_ts i obs) + enat (left I) \<le> enat (fst (approximate_ts (highest_tp x) obs))"
    proof (cases "left I = 0")
      case True thus ?thesis by simp
    next
      case False
      hence jxL: "snd (approximate_ts (highest_out x) obs) + enat (left I) \<le> enat (fst (approximate_ts jx obs))"
        using jx(4) unfolding tp_qualifies_def by auto
      have a: "snd (approximate_ts i obs) \<le> snd (approximate_ts (highest_out x) obs)"
        using mwf[of i "highest_out x"] hoxi by auto
      hence "snd (approximate_ts i obs) + enat (left I) \<le> snd (approximate_ts (highest_out x) obs) + enat (left I)"
        by (simp add: add_right_mono)
      moreover have "enat (fst (approximate_ts jx obs)) \<le> enat (fst (approximate_ts (highest_tp x) obs))"
        using mwf[of jx "highest_tp x"] jx(3) by auto
      ultimately show ?thesis using jxL by (meson order_trans)
    qed
    have R: "snd (approximate_ts (highest_tp x) obs) \<le> enat (fst (approximate_ts i obs)) + right I"
    proof -
      have "snd (approximate_ts (highest_tp x) obs) \<le> snd (approximate_ts tp obs)"
        using mwf[of "highest_tp x" tp] ordx by auto
      moreover have irne: "tp \<noteq> i" using ixtp ordx by linarith
      moreover have "snd (approximate_ts tp obs) \<le> enat (fst (approximate_ts i obs)) + right I"
        using ir irne unfolding tp_qualifies_def by auto
      ultimately show ?thesis by (meson order_trans)
    qed
    have tqx: "tp_qualifies I obs i (highest_tp x)" unfolding tp_qualifies_def using L R by simp
    have areach: "\<forall>k\<in>{i..<highest_tp x}. (proj v,k)\<in>ooov\<alpha>"
    proof
      fix k assume "k \<in> {i..<highest_tp x}"
      hence "i \<le> k" "k < highest_tp x" by auto
      hence "k < tp" using ordx by simp
      thus "(proj v,k)\<in>ooov\<alpha>" using al \<open>i \<le> k\<close> by auto
    qed
    have "(v,i,highest_tp x) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta>"
      using ixtp xbeta areach by (auto simp: SEQ_fut_def)
    hence "i \<in> {lowest_out x .. highest_out x}" using x_out xtp tqx by auto
    thus ?thesis by auto
  qed
qed

lemma chain_merge_contains_fut:
  assumes ein: "y \<in> insert sat (set xs)"
  shows "lowest_tp (fst (chain_merge Temporal.Future sat xs acc)) \<le> lowest_tp y \<and>
         seq (fst (chain_merge Temporal.Future sat xs acc)) \<le> seq y \<and>
         lowest_out (fst (chain_merge Temporal.Future sat xs acc)) \<le> lowest_out y \<and>
         highest_out y \<le> highest_out (fst (chain_merge Temporal.Future sat xs acc))"
proof (intro conjI)
  show "lowest_tp (fst (chain_merge Temporal.Future sat xs acc)) \<le> lowest_tp y"
    unfolding chain_merge_lowest_tp
    using ein fold_min_le_base[of "map lowest_tp xs" "lowest_tp sat"]
              fold_min_le_elem[of y xs lowest_tp "lowest_tp sat"] by auto
next
  show "seq (fst (chain_merge Temporal.Future sat xs acc)) \<le> seq y"
    unfolding chain_merge_seq_fut
    using ein fold_min_le_base[of "map seq xs" "seq sat"]
              fold_min_le_elem[of y xs seq "seq sat"] by auto
next
  show "lowest_out (fst (chain_merge Temporal.Future sat xs acc)) \<le> lowest_out y"
    unfolding chain_merge_lowest_out
    using ein fold_min_le_base[of "map lowest_out xs" "lowest_out sat"]
              fold_min_le_elem[of y xs lowest_out "lowest_out sat"] by auto
next
  show "highest_out y \<le> highest_out (fst (chain_merge Temporal.Future sat xs acc))"
    unfolding chain_merge_highest_out
    using ein fold_max_ge_base[of "highest_out sat" "map highest_out xs"]
              fold_max_ge_elem[of y xs highest_out "highest_out sat"] by auto
qed

lemma wf_Sat_imp_LO_fut:
  assumes wfobs: "wf_obs_seq obs"
      and wf:   "wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v s"
      and apl:  "qual_band_fut I obs (lowest_tp s) (Ranges.Range (seq s) (highest_tp s)) = Ranges.Range a1 b1"
      and b1lo: "lowest_out s \<le> b1"
  shows "lowest_out s = max a1 (seq s)"
proof -
  let ?lt = "lowest_tp s" and ?ht = "highest_tp s" and ?lo = "lowest_out s" and ?ho = "highest_out s"
  have pre: "wf_Sat_pre Temporal.Future proj ooov\<alpha> ooov\<beta> v s" using wf by (simp add: wf_Sat_Future_def)
  from pre have P: "?lt \<le> ?ht" "?lo \<le> ?ho" "seq s \<le> ?ht" "?lo \<le> ?lt" "(v, ?lt) \<in> ooov\<beta>"
      "\<forall>i\<in>{seq s..<?lt}. (proj v, i) \<in> ooov\<alpha>" "seq s \<le> ?lo"
    by (auto simp: wf_Sat_pre_Future_unfold)
  have outeq: "{?lo .. ?ho} =
      {i. \<exists>j. (v,i,j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> ?lt \<le> j \<and> j \<le> ?ht
              \<and> tp_qualifies I obs i j}"
    using wf by (simp add: wf_Sat_Future_def)
  have ab1: "a1 \<le> b1" using qual_band_fut_le[OF apl] .
  have a1mem: "in_range a1 (qual_band_fut I obs ?lt (Ranges.Range (seq s) (highest_tp s)))"
    using apl ab1 by (simp add: in_range_def)
  have a1q: "tp_qualifies I obs a1 ?lt" and a1r: "seq s \<le> a1" "a1 \<le> ?ht"
    using qual_band_fut_in_range[OF wfobs] a1mem by (auto simp: in_range_def)
  have b1mem: "in_range b1 (qual_band_fut I obs ?lt (Ranges.Range (seq s) (highest_tp s)))"
    using apl ab1 by (simp add: in_range_def)
  have b1q: "tp_qualifies I obs b1 ?lt"
    using qual_band_fut_in_range[OF wfobs] b1mem by auto
  have "?lo \<in> {?lo..?ho}" using P(2) by simp
  then obtain j where jh: "?lt \<le> j" "j \<le> ?ht" and tqj: "tp_qualifies I obs ?lo j" using outeq by fast
  have tqlt: "tp_qualifies I obs ?lo ?lt"
  proof (cases "j = ?lo")
    case True
    hence "?lt = ?lo" using jh(1) P(4) by simp
    thus ?thesis using tqj True by simp
  next
    case njlo: False
  have low: "left I = 0 \<or> snd (approximate_ts ?lo obs) + enat (left I) \<le> enat (fst (approximate_ts ?lt obs))"
  proof (cases "left I = 0")
    case True thus ?thesis by simp
  next
    case False
    have "snd (approximate_ts b1 obs) + enat (left I) \<le> enat (fst (approximate_ts ?lt obs))"
      using b1q False unfolding tp_qualifies_def by auto
    moreover have "snd (approximate_ts ?lo obs) \<le> snd (approximate_ts b1 obs)"
      using approximate_ts_mono_wf[OF wfobs, of ?lo b1] b1lo by auto
    ultimately show ?thesis by (meson add_right_mono order_trans)
  qed
  have up: "snd (approximate_ts ?lt obs) \<le> enat (fst (approximate_ts ?lo obs)) + right I"
  proof -
    have "snd (approximate_ts ?lt obs) \<le> snd (approximate_ts j obs)"
      using approximate_ts_mono_wf[OF wfobs, of ?lt j] jh(1) by auto
    moreover have "snd (approximate_ts j obs) \<le> enat (fst (approximate_ts ?lo obs)) + right I"
      using tqj njlo unfolding tp_qualifies_def by auto
    ultimately show ?thesis by (meson order_trans)
  qed
  show ?thesis unfolding tp_qualifies_def using low up by simp
  qed
  have lolt: "?lo \<le> ?lt" using P(4) .
  have "in_range ?lo (qual_band_fut I obs ?lt (Ranges.Range (seq s) (highest_tp s)))"
    using qual_band_fut_in_range[OF wfobs] tqlt P(7) lolt P(1) by (auto simp: in_range_def)
  hence a1lo: "a1 \<le> ?lo" using apl by (simp add: in_range_def)
  have a1lt: "a1 \<le> ?lt" using a1lo lolt by simp
  have areach: "\<forall>k\<in>{a1..<?lt}. (proj v,k) \<in> ooov\<alpha>" using P(6) a1r(1) by auto
  have seqa1: "(v,a1,?lt) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta>"
    unfolding SEQ_fut_def using a1lt P(5) areach by auto
  have "a1 \<in> {?lo..?ho}" using outeq seqa1 P(1) a1q by auto
  hence loa1: "?lo \<le> a1" by simp
  show ?thesis using a1lo loa1 a1r(1) by simp
qed

lemma chain_merge_endpoints_fut:
  assumes wfobs:   "wf_obs_seq obs"
      and cc_wf:   "wf_Sat Temporal.Future proj I obs ooov\<alpha> B v (fst (chain_merge Temporal.Future sat xs acc))"
      and eok:     "\<forall>e\<in>insert sat (set xs). sat_endpoints_ok Temporal.Future I obs e"
  shows "sat_endpoints_ok Temporal.Future I obs (fst (chain_merge Temporal.Future sat xs acc))"
proof -
  let ?cc = "fst (chain_merge Temporal.Future sat xs acc)"
  have fL: "lowest_tp ?cc = fold min (map lowest_tp xs) (lowest_tp sat)" by (rule chain_merge_lowest_tp)
  have fH: "highest_tp ?cc = fold max (map highest_tp xs) (highest_tp sat)" by (rule chain_merge_highest_tp)
  have fLO: "lowest_out ?cc = fold min (map lowest_out xs) (lowest_out sat)" by (rule chain_merge_lowest_out)
  have fHO: "highest_out ?cc = fold max (map highest_out xs) (highest_out sat)" by (rule chain_merge_highest_out)
  have "\<exists>e0\<in>insert sat (set xs). lowest_tp e0 = lowest_tp ?cc"
    unfolding fL using fold_min_in[of lowest_tp xs "lowest_tp sat"] by (auto simp: image_iff)
  then obtain e0 where e0in: "e0 \<in> insert sat (set xs)" and e0L: "lowest_tp e0 = lowest_tp ?cc" by blast
  have "\<exists>e1\<in>insert sat (set xs). highest_tp e1 = highest_tp ?cc"
    unfolding fH using fold_max_in[of highest_tp xs "highest_tp sat"] by (auto simp: image_iff)
  then obtain e1 where e1in: "e1 \<in> insert sat (set xs)" and e1H: "highest_tp e1 = highest_tp ?cc" by blast
  have e1max: "\<And>x. x \<in> insert sat (set xs) \<Longrightarrow> highest_tp x \<le> highest_tp e1"
  proof -
    fix x assume "x \<in> insert sat (set xs)"
    thus "highest_tp x \<le> highest_tp e1" unfolding e1H fH
      using fold_max_ge_base[of "highest_tp sat" "map highest_tp xs"]
            fold_max_ge_elem[of x xs highest_tp "highest_tp sat"] by auto
  qed
  have eoke0: "sat_endpoints_ok Temporal.Future I obs e0" using eok e0in by blast
  have eoke1: "sat_endpoints_ok Temporal.Future I obs e1" using eok e1in by blast
  have ho_e1: "highest_out ?cc = highest_out e1"
  proof (rule le_antisym)
    have "\<exists>e'\<in>insert sat (set xs). highest_out e' = highest_out ?cc"
      unfolding fHO using fold_max_in[of highest_out xs "highest_out sat"] by (auto simp: image_iff)
    then obtain e' where e'in: "e' \<in> insert sat (set xs)" and e'HO: "highest_out e' = highest_out ?cc" by blast
    have "highest_out e' \<le> highest_out e1"
      using eok_highest_out_mono_fut[OF wfobs eok[rule_format, OF e'in] eoke1 e1max[OF e'in]] .
    thus "highest_out ?cc \<le> highest_out e1" using e'HO by simp
  next
    show "highest_out e1 \<le> highest_out ?cc"
    proof (cases "e1 = sat")
      case True thus ?thesis using fHO fold_max_ge_base[of "highest_out sat" "map highest_out xs"] by simp
    next
      case False hence "e1 \<in> set xs" using e1in by simp
      thus ?thesis using fHO fold_max_ge_elem[of e1 xs highest_out "highest_out sat"] by simp
    qed
  qed
  from eoke0 obtain a1 b1 a2x b2x :: nat where
      e0a: "qual_band_fut I obs (lowest_tp e0) (Ranges.Range (seq e0) (highest_tp e0)) = Ranges.Range a1 b1"
    and e0pl: "lowest_out e0 = a1" unfolding sat_endpoints_ok_Future_def by blast
  have e0lo: "lowest_out e0 = max a1 (seq e0)"
    using qual_band_fut_bounds(1)[OF e0a] e0pl by (simp add: max.absorb1)
  from eoke1 obtain a1y b1y a2 b2 :: nat where
      e1a: "qual_band_fut I obs (highest_tp e1) (Ranges.Range (seq e1) (highest_tp e1)) = Ranges.Range a2 b2"
    and e1pl: "highest_out e1 = b2"
    unfolding sat_endpoints_ok_Future_def by blast
  have e1ho: "highest_out e1 = min b2 (highest_tp e1)"
    using qual_band_fut_bounds(2)[OF e1a] e1pl by (simp add: min.absorb1)
  have e1a2: "a2 \<le> highest_out e1" using qual_band_fut_le[OF e1a] e1pl by simp
  have a2b2: "a2 \<le> b2" using qual_band_fut_le[OF e1a] .
  have a1b1: "a1 \<le> b1" using qual_band_fut_le[OF e0a] .
  have seqe0: "seq ?cc \<le> seq e0" using chain_merge_contains_fut[OF e0in] by blast
  have seqe1: "seq ?cc \<le> seq e1" using chain_merge_contains_fut[OF e1in] by blast
  have hte0: "highest_tp e0 \<le> highest_tp ?cc" using e1max[OF e0in] e1H by simp
  have hte1le: "highest_tp e1 \<le> highest_tp ?cc" using e1H by simp
  have e0a': "qual_band_fut I obs (lowest_tp ?cc) (Ranges.Range (seq e0) (highest_tp e0)) = Ranges.Range a1 b1"
    using e0a e0L by simp
  from qual_band_fut_run_mono[OF e0a' seqe0 hte0] obtain a1cc b1cc where
    aplcc: "qual_band_fut I obs (lowest_tp ?cc) (Ranges.Range (seq ?cc) (highest_tp ?cc)) = Ranges.Range a1cc b1cc"
    and a1cc_le: "a1cc \<le> a1" and b1_le: "b1 \<le> b1cc" by blast
  have e1a': "qual_band_fut I obs (highest_tp ?cc) (Ranges.Range (seq e1) (highest_tp e1)) = Ranges.Range a2 b2"
    using e1a e1H by simp
  from qual_band_fut_run_mono[OF e1a' seqe1 hte1le] obtain a2cc b2cc where
    aphcc: "qual_band_fut I obs (highest_tp ?cc) (Ranges.Range (seq ?cc) (highest_tp ?cc)) = Ranges.Range a2cc b2cc"
    and a2cc_le: "a2cc \<le> a2" and b2_le: "b2 \<le> b2cc" by blast
  have a2mem: "in_range a2 (qual_band_fut I obs (highest_tp e1) (Ranges.Range (seq e1) (highest_tp e1)))"
    using e1a a2b2 by (simp add: in_range_def)
  have a2ge: "seq e1 \<le> a2"
    using qual_band_fut_in_range[OF wfobs] a2mem by (auto simp: in_range_def)
  have b2cc_mem: "in_range b2cc (qual_band_fut I obs (highest_tp ?cc) (Ranges.Range (seq ?cc) (highest_tp ?cc)))"
    using aphcc a2cc_le b2_le a2b2 by (simp add: in_range_def)
  have b2ccq: "tp_qualifies I obs b2cc (highest_tp ?cc)" and b2cc_r: "seq ?cc \<le> b2cc" "b2cc \<le> highest_tp ?cc"
    using qual_band_fut_in_range[OF wfobs] b2cc_mem by (auto simp: in_range_def)
  have b2cc_le: "b2cc \<le> b2"
  proof (cases "seq e1 \<le> b2cc")
    case True
    have "in_range b2cc (qual_band_fut I obs (highest_tp e1) (Ranges.Range (seq e1) (highest_tp e1)))"
      using qual_band_fut_in_range[OF wfobs] b2ccq True b2cc_r(2) e1H by (auto simp: in_range_def)
    thus ?thesis using e1a by (simp add: in_range_def)
  next
    case False
    hence "b2cc < seq e1" by simp
    thus ?thesis using a2ge a2b2 by linarith
  qed
  have b2cceq: "b2cc = b2" using b2cc_le b2_le by simp
  have ho_cc: "highest_out ?cc = min b2cc (highest_tp ?cc)"
    using ho_e1 e1ho e1H b2cceq by simp
  have a2_cc: "a2cc \<le> highest_out ?cc" using a2cc_le e1a2 ho_e1 by linarith
  have lo_e0: "lowest_out ?cc \<le> lowest_out e0" using chain_merge_contains_fut[OF e0in] by blast
  have a1mem: "in_range a1 (qual_band_fut I obs (lowest_tp e0) (Ranges.Range (seq e0) (highest_tp e0)))"
    using e0a a1b1 by (simp add: in_range_def)
  have a1ge: "seq e0 \<le> a1"
    using qual_band_fut_in_range[OF wfobs] a1mem by (auto simp: in_range_def)
  have lo_e0_eq: "lowest_out e0 = a1" using e0lo a1ge by simp
  have lo_b1cc: "lowest_out ?cc \<le> b1cc" using lo_e0 lo_e0_eq a1b1 b1_le by linarith
  have lo_cc': "lowest_out ?cc = max a1cc (seq ?cc)"
    by (rule wf_Sat_imp_LO_fut[OF wfobs cc_wf aplcc lo_b1cc])
  have lo_cc: "lowest_out ?cc = a1cc"
    using lo_cc' qual_band_fut_bounds(1)[OF aplcc] by (simp add: max.absorb1)
  have ho_cc2: "highest_out ?cc = b2cc"
    using ho_cc qual_band_fut_bounds(2)[OF aphcc] by (simp add: min.absorb1)
  show ?thesis unfolding sat_endpoints_ok_Future_def
    using aplcc aphcc lo_cc ho_cc2 by blast
qed

lemma merge_sat_run_covered_fut:
  assumes a: "\<forall>k\<in>{highest_out a..<highest_tp a}. (proj v, k) \<in> ooov\<alpha>"
      and b: "\<forall>k\<in>{highest_out b..<highest_tp b}. (proj v, k) \<in> ooov\<alpha>"
  shows "\<forall>k\<in>{highest_out (fst (merge_sat mode a b))..<highest_tp (fst (merge_sat mode a b))}. (proj v, k) \<in> ooov\<alpha>"
proof -
  have m1: "highest_out (fst (merge_sat mode a b)) = max (highest_out a) (highest_out b)"
   and m2: "highest_tp (fst (merge_sat mode a b)) = max (highest_tp a) (highest_tp b)"
    by (simp_all add: merge_sat_def Let_def)
  show ?thesis
  proof (intro ballI)
    fix k assume "k \<in> {highest_out (fst (merge_sat mode a b))..<highest_tp (fst (merge_sat mode a b))}"
    hence k1: "max (highest_out a) (highest_out b) \<le> k" and k2: "k < max (highest_tp a) (highest_tp b)"
      by (simp_all add: m1 m2)
    from k1 have k1a: "highest_out a \<le> k" and k1b: "highest_out b \<le> k" by simp_all
    show "(proj v, k) \<in> ooov\<alpha>"
    proof (cases "k < highest_tp a")
      case True with k1a a show ?thesis by auto
    next
      case False with k2 have "k < highest_tp b" by (simp add: less_max_iff_disj)
      with k1b b show ?thesis by auto
    qed
  qed
qed

lemma chain_merge_run_covered_fut:
  assumes "\<forall>k\<in>{highest_out sat..<highest_tp sat}. (proj v, k) \<in> ooov\<alpha>"
      and "\<forall>s\<in>set xs. \<forall>k\<in>{highest_out s..<highest_tp s}. (proj v, k) \<in> ooov\<alpha>"
  shows "\<forall>k\<in>{highest_out (fst (chain_merge mode sat xs acc))..<highest_tp (fst (chain_merge mode sat xs acc))}. (proj v, k) \<in> ooov\<alpha>"
  using assms
proof (induct xs arbitrary: sat acc)
  case Nil thus ?case by simp
next
  case (Cons x xs)
  let ?sat' = "fst (merge_sat mode sat x)"
  have xcov: "\<forall>k\<in>{highest_out x..<highest_tp x}. (proj v, k) \<in> ooov\<alpha>" using Cons.prems(2) by simp
  have cov': "\<forall>k\<in>{highest_out ?sat'..<highest_tp ?sat'}. (proj v, k) \<in> ooov\<alpha>"
    by (rule merge_sat_run_covered_fut[where proj=proj and v=v, OF Cons.prems(1) xcov])
  have eq: "fst (chain_merge mode sat (x # xs) acc) = fst (chain_merge mode ?sat' xs (List.union (snd (merge_sat mode sat x)) acc))"
    by (simp add: case_prod_beta)
  have xscov: "\<forall>s\<in>set xs. \<forall>k\<in>{highest_out s..<highest_tp s}. (proj v, k) \<in> ooov\<alpha>" using Cons.prems(2) by simp
  show ?case unfolding eq by (rule Cons.hyps[OF cov' xscov])
qed

lemma wf_Sat_insert_beta_off_region_fut:
  assumes wf:  "wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v s"
      and off: "tp < lowest_tp s \<or> highest_tp s < tp"
  shows "wf_Sat Temporal.Future proj I obs ooov\<alpha> (insert (v, tp) ooov\<beta>) v s"
proof -
  have pre: "wf_Sat_pre Temporal.Future proj ooov\<alpha> ooov\<beta> v s" using wf by (rule wf_Sat_imp_pre)
  have pre': "wf_Sat_pre Temporal.Future proj ooov\<alpha> (insert (v, tp) ooov\<beta>) v s"
    using pre by (auto simp: wf_Sat_pre_def)
  have seq_eq: "\<And>i j. lowest_tp s \<le> j \<Longrightarrow> j \<le> highest_tp s \<Longrightarrow>
      ((v,i,j) \<in> SEQ_fut proj ooov\<alpha> (insert (v,tp) ooov\<beta>)) = ((v,i,j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta>)"
    using off by (auto simp: SEQ_fut_def)
  have out: "{lowest_out s .. highest_out s} =
      {i. \<exists>j. (v,i,j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s \<and> tp_qualifies I obs i j}"
    using wf by (simp add: wf_Sat_Future_def)
  have out': "{lowest_out s .. highest_out s} =
      {i. \<exists>j. (v,i,j) \<in> SEQ_fut proj ooov\<alpha> (insert (v,tp) ooov\<beta>) \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s \<and> tp_qualifies I obs i j}"
  proof -
    have "{i. \<exists>j. (v,i,j) \<in> SEQ_fut proj ooov\<alpha> (insert (v,tp) ooov\<beta>) \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s \<and> tp_qualifies I obs i j}
        = {i. \<exists>j. (v,i,j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s \<and> tp_qualifies I obs i j}"
      using seq_eq by blast
    with out show ?thesis by simp
  qed
  have rs: "region_subsumes_fut proj I obs ooov\<alpha> v s" using wf by (simp add: wf_Sat_Future_def)
  show ?thesis using pre' out' rs by (simp add: wf_Sat_Future_def)
qed

lemma wf_Sat_insert_beta_in_region_fut:
  assumes wf:  "wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v s"
      and reg1: "lowest_tp s \<le> tp" and reg2: "tp \<le> highest_tp s"
  shows "wf_Sat Temporal.Future proj I obs ooov\<alpha> (insert (v, tp) ooov\<beta>) v s"
proof -
  let ?\<beta>' = "insert (v, tp) ooov\<beta>"
  let ?R = "\<lambda>\<beta>. {i. \<exists>j. (v,i,j) \<in> SEQ_fut proj ooov\<alpha> \<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s \<and> tp_qualifies I obs i j}"
  from wf have pre: "wf_Sat_pre Temporal.Future proj ooov\<alpha> ooov\<beta> v s" by (rule wf_Sat_imp_pre)
  from wf have sub: "region_subsumes_fut proj I obs ooov\<alpha> v s" by (simp add: wf_Sat_Future_def)
  have pre': "wf_Sat_pre Temporal.Future proj ooov\<alpha> ?\<beta>' v s"
    using pre by (auto simp: wf_Sat_pre_Future_unfold)
  from wf have out: "{lowest_out s..highest_out s} = ?R ooov\<beta>" by (simp add: wf_Sat_Future_def)
  have RR: "?R ?\<beta>' = ?R ooov\<beta>"
  proof
    show "?R ?\<beta>' \<subseteq> ?R ooov\<beta>"
    proof
      fix i assume "i \<in> ?R ?\<beta>'"
      then obtain j where j: "(v,i,j) \<in> SEQ_fut proj ooov\<alpha> ?\<beta>'" "lowest_tp s \<le> j" "j \<le> highest_tp s" "tp_qualifies I obs i j" by blast
      from j(1) have ij: "i \<le> j" and jb: "(v,j) \<in> ?\<beta>'" and ja: "\<forall>k\<in>{i..<j}. (proj v,k) \<in> ooov\<alpha>"
        by (auto simp: SEQ_fut_def)
      from jb consider "(v,j) \<in> ooov\<beta>" | "j = tp" by auto
      thus "i \<in> ?R ooov\<beta>"
      proof cases
        case 1 with ij ja j(2,3,4) show ?thesis by (auto simp: SEQ_fut_def)
      next
        case 2
        with j(2,3,4) ij ja sub have "lowest_out s \<le> i \<and> i \<le> highest_out s"
          by (auto simp: region_subsumes_fut_def)
        with out show ?thesis by auto
      qed
    qed
  next
    show "?R ooov\<beta> \<subseteq> ?R ?\<beta>'" by (auto simp: SEQ_fut_def)
  qed
  have out': "{lowest_out s..highest_out s} = ?R ?\<beta>'" using out RR by simp
  from pre' out' show ?thesis by (simp add: wf_Sat_Future_def sub)
qed

lemma wf_Sat_insert_beta_any_fut:
  assumes wf: "wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v s"
  shows "wf_Sat Temporal.Future proj I obs ooov\<alpha> (insert (v, tp) ooov\<beta>) v s"
proof (cases "tp < lowest_tp s \<or> highest_tp s < tp")
  case True
  show ?thesis by (rule wf_Sat_insert_beta_off_region_fut[OF wf True])
next
  case False
  hence le1: "lowest_tp s \<le> tp" and le2: "tp \<le> highest_tp s" by auto
  show ?thesis by (rule wf_Sat_insert_beta_in_region_fut[OF wf le1 le2])
qed

lemma compute_sat_Inl_no_out_fut:
  assumes cs:   "compute_sat Temporal.Future i I obs pseq = (Inl sq, ov)"
      and wfobs: "wf_obs_seq obs"
      and inv:  "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> LA k}"
      and dist: "distinct pseq"
      and reach: "\<And>q. q \<le> i \<Longrightarrow> tp_qualifies I obs q i \<Longrightarrow> \<forall>k. q \<le> k \<and> k < i \<longrightarrow> (proj v, k) \<in> ooov\<alpha> \<Longrightarrow>
                     \<forall>k. q \<le> k \<and> k < i \<longrightarrow> LA k"
  shows "\<not> (\<exists>k. (v,k,i) \<in> SEQ_fut proj ooov\<alpha> (insert (v,i) ooov\<beta>) \<and> tp_qualifies I obs k i)"
proof
  let ?S = "low (get_pseq Temporal.Future i pseq)"
  assume "\<exists>k. (v,k,i) \<in> SEQ_fut proj ooov\<alpha> (insert (v,i) ooov\<beta>) \<and> tp_qualifies I obs k i"
  then obtain k where seqk: "(v,k,i) \<in> SEQ_fut proj ooov\<alpha> (insert (v,i) ooov\<beta>)"
    and tqk: "tp_qualifies I obs k i" by blast
  from seqk have ik: "k \<le> i" and run: "\<forall>m\<in>{k..<i}. (proj v,m) \<in> ooov\<alpha>"
    by (auto simp: SEQ_fut_def)
  have Sk: "?S \<le> k"
  proof -
    have r: "\<forall>m. k \<le> m \<and> m < i \<longrightarrow> (proj v,m) \<in> ooov\<alpha>" using run by auto
    show "?S \<le> k" by (rule get_pseq_run_complete_fut[where proj=proj and v=v, OF inv dist r reach[OF ik tqk r]])
  qed
  have gp: "get_pseq Temporal.Future i pseq = Range ?S i" by (simp add: get_pseq_def)
  have ov_emp: "qual_band_fut I obs i (get_pseq Temporal.Future i pseq) = Empty"
    using cs by (auto simp: compute_sat_def Let_def split: if_splits)
  have "in_range k (qual_band_fut I obs i (get_pseq Temporal.Future i pseq))"
    using qual_band_fut_in_range[OF wfobs] ik Sk tqk
    by (auto simp: in_range_def) (metis gp Ranges.simps(5))
  thus False using ov_emp by (simp add: in_range_def)
qed

lemma compute_sat_Inr_endpoints_fut:
  assumes cs: "compute_sat Temporal.Future i I obs pseq = (Inr lone, ov)"
  shows "sat_endpoints_ok Temporal.Future I obs lone"
proof -
  let ?S = "low (get_pseq Temporal.Future i pseq)"
  from compute_sat_Inr_shape_fut[OF cs]
  have lone_eq: "lone = Sat i i ?S (low ov) (up ov)"
   and ov_eq:   "ov = qual_band_fut I obs i (get_pseq Temporal.Future i pseq)"
   and lohi:    "low ov \<le> up ov" by auto
  have gp: "get_pseq Temporal.Future i pseq = Range ?S i" by (simp add: get_pseq_def)
  have ne: "ov \<noteq> Empty" using cs by (auto simp: compute_sat_def Let_def split: if_splits)
  obtain lo hi where ov_R: "ov = Range lo hi" using ne by (cases ov) auto
  have qb: "qual_band_fut I obs i (Ranges.Range ?S i) = Ranges.Range lo hi" using ov_eq gp ov_R by simp
  let ?Q = "{k \<in> {?S..i}. tp_qualifies I obs k i}"
  have fin: "finite ?Q" by auto
  have Qne: "?Q \<noteq> {}" and lo_eq2: "lo = Min ?Q" and hi_eq2: "hi = Max ?Q"
    using qb by (auto simp: qual_band_fut_def Let_def split: if_splits)
  have loQ: "lo \<in> ?Q" using lo_eq2 Min_in[OF fin Qne] by simp
  have hiQ: "hi \<in> ?Q" using hi_eq2 Max_in[OF fin Qne] by simp
  have Slo: "?S \<le> lo" and hii: "hi \<le> i" using loQ hiQ by auto
  show ?thesis
    unfolding sat_endpoints_ok_Future_def lone_eq Sat.sel
    using qb ov_R Slo hii lohi by auto
qed

lemma chain_merge_wf_fut:
  assumes wf_sat:  "wf_Sat Temporal.Future proj I obs ooov\<alpha> B v sat"
      and wf_xs:   "\<forall>x\<in>set xs. wf_Sat Temporal.Future proj I obs ooov\<alpha> B v x"
      and conn:    "\<forall>x\<in>set xs. is_connected Temporal.Future sat x \<or> is_connected Temporal.Future x sat"
      and wfobs:   "wf_obs_seq obs"
  shows "wf_Sat Temporal.Future proj I obs ooov\<alpha> B v (fst (chain_merge Temporal.Future sat xs acc))"
proof -
  let ?cc = "fst (chain_merge Temporal.Future sat xs acc)"
  let ?L = "fold min (map lowest_tp xs) (lowest_tp sat)"
  let ?H = "fold max (map highest_tp xs) (highest_tp sat)"
  let ?S = "fold min (map seq xs) (seq sat)"
  let ?LO = "fold min (map lowest_out xs) (lowest_out sat)"
  let ?HO = "fold max (map highest_out xs) (highest_out sat)"
  have fL: "lowest_tp ?cc = ?L" by (rule chain_merge_lowest_tp)
  have fH: "highest_tp ?cc = ?H" by (rule chain_merge_highest_tp)
  have fS: "seq ?cc = ?S" by (rule chain_merge_seq_fut)
  have fLO: "lowest_out ?cc = ?LO" by (rule chain_merge_lowest_out)
  have fHO: "highest_out ?cc = ?HO" by (rule chain_merge_highest_out)
  have wfp: "\<And>e. e \<in> insert sat (set xs) \<Longrightarrow> wf_Sat_pre Temporal.Future proj ooov\<alpha> B v e"
    using wf_sat wf_xs wf_Sat_imp_pre by blast
  have eb: "\<And>e. e \<in> insert sat (set xs) \<Longrightarrow>
       lowest_tp e \<le> highest_tp e \<and> lowest_out e \<le> highest_out e \<and>
       seq e \<le> highest_tp e \<and> lowest_out e \<le> lowest_tp e \<and>
       highest_out e \<le> highest_tp e \<and> seq e \<le> lowest_out e \<and>
       (v, lowest_tp e) \<in> B \<and> (v, highest_tp e) \<in> B \<and>
       (\<forall>m\<in>{seq e..<lowest_tp e}. (proj v,m)\<in>ooov\<alpha>)"
    using wfp by (simp add: wf_Sat_pre_Future_unfold)
  have cb: "\<And>x. x \<in> set xs \<Longrightarrow>
       seq x \<le> highest_tp sat + 1 \<and> seq sat \<le> highest_tp x + 1
       \<and> lowest_out x \<le> highest_out sat + 1 \<and> lowest_out sat \<le> highest_out x + 1"
  proof -
    fix x assume xin: "x \<in> set xs"
    have ex: "seq x \<le> highest_tp x" "lowest_out x \<le> highest_out x" using eb[OF insertI2[OF xin]] by blast+
    have es: "seq sat \<le> highest_tp sat" "lowest_out sat \<le> highest_out sat" using eb[OF insertI1] by blast+
    from conn xin have "is_connected Temporal.Future sat x \<or> is_connected Temporal.Future x sat" by blast
    thus "seq x \<le> highest_tp sat + 1 \<and> seq sat \<le> highest_tp x + 1
          \<and> lowest_out x \<le> highest_out sat + 1 \<and> lowest_out sat \<le> highest_out x + 1"
    proof
      assume "is_connected Temporal.Future sat x"
      from is_connected_FutureD'[OF es(1) es(2) ex(1) ex(2) this] show ?thesis by auto
    next
      assume "is_connected Temporal.Future x sat"
      from is_connected_FutureD'[OF ex(1) ex(2) es(1) es(2) this] show ?thesis by auto
    qed
  qed
  have pre: "wf_Sat_pre Temporal.Future proj ooov\<alpha> B v ?cc"
    unfolding wf_Sat_pre_Future_unfold fL fH fS fLO fHO
  proof (intro conjI)
    show "?L \<le> ?H"
      using fold_min_le_base[of "map lowest_tp xs" "lowest_tp sat"]
            fold_max_ge_base[of "highest_tp sat" "map highest_tp xs"] eb[OF insertI1] by linarith
    show "?LO \<le> ?HO"
      using fold_min_le_base[of "map lowest_out xs" "lowest_out sat"]
            fold_max_ge_base[of "highest_out sat" "map highest_out xs"] eb[OF insertI1] by linarith
    show "?S \<le> ?H"
      using fold_min_le_base[of "map seq xs" "seq sat"]
            fold_max_ge_base[of "highest_tp sat" "map highest_tp xs"] eb[OF insertI1] by linarith
    show "?LO \<le> ?L"
      unfolding le_fold_min_iff
    proof (intro conjI ballI)
      show "?LO \<le> lowest_tp sat"
        using fold_min_le_base[of "map lowest_out xs" "lowest_out sat"] eb[OF insertI1] by linarith
    next
      fix y assume "y \<in> set (map lowest_tp xs)"
      then obtain x where xin: "x\<in>set xs" and yx: "y = lowest_tp x" by auto
      thus "?LO \<le> y" using fold_min_le_elem[OF xin, of lowest_out "lowest_out sat"] eb[OF insertI2[OF xin]] by linarith
    qed
    show "?HO \<le> ?H"
      unfolding fold_max_le_iff
    proof (intro conjI ballI)
      show "highest_out sat \<le> ?H"
        using fold_max_ge_base[of "highest_tp sat" "map highest_tp xs"] eb[OF insertI1] by linarith
    next
      fix y assume "y \<in> set (map highest_out xs)"
      then obtain x where xin: "x\<in>set xs" and yx: "y = highest_out x" by auto
      thus "y \<le> ?H" using fold_max_ge_elem[OF xin, of highest_tp "highest_tp sat"] eb[OF insertI2[OF xin]] by linarith
    qed
    show "?S \<le> ?LO"
      unfolding le_fold_min_iff
    proof (intro conjI ballI)
      show "?S \<le> lowest_out sat"
        using fold_min_le_base[of "map seq xs" "seq sat"] eb[OF insertI1] by linarith
    next
      fix y assume "y \<in> set (map lowest_out xs)"
      then obtain x where xin: "x\<in>set xs" and yx: "y = lowest_out x" by auto
      thus "?S \<le> y" using fold_min_le_elem[OF xin, of seq "seq sat"] eb[OF insertI2[OF xin]] by linarith
    qed
    show "(v, ?L) \<in> B"
    proof -
      have "\<exists>e0\<in>insert sat (set xs). lowest_tp e0 = ?L"
        using fold_min_in[of lowest_tp xs "lowest_tp sat"] by auto
      then obtain e0 where e0in: "e0\<in>insert sat (set xs)" and e0L: "lowest_tp e0 = ?L" by blast
      from eb[OF e0in] have "(v, lowest_tp e0) \<in> B" by blast
      thus ?thesis using e0L by simp
    qed
    show "(v, ?H) \<in> B"
    proof -
      have "\<exists>e1\<in>insert sat (set xs). highest_tp e1 = ?H"
        using fold_max_in[of highest_tp xs "highest_tp sat"] by auto
      then obtain e1 where e1in: "e1\<in>insert sat (set xs)" and e1H: "highest_tp e1 = ?H" by blast
      from eb[OF e1in] have "(v, highest_tp e1) \<in> B" by blast
      thus ?thesis using e1H by simp
    qed
    show "\<forall>k\<in>{?S..<?L}. (proj v,k) \<in> ooov\<alpha>"
    proof
      fix k assume kin: "k \<in> {?S..<?L}"
      hence kS: "?S \<le> k" and kL: "k < ?L" by auto
      have "\<exists>es\<in>insert sat (set xs). seq es = ?S" using fold_min_in[of seq xs "seq sat"] by auto
      then obtain es where esin: "es\<in>insert sat (set xs)" and esS: "seq es = ?S" by blast
      have "?L \<le> lowest_tp es"
        using fold_min_le_base[of "map lowest_tp xs" "lowest_tp sat"]
              fold_min_le_elem[of es xs lowest_tp "lowest_tp sat"] esin by (cases "es = sat") auto
      hence "k < lowest_tp es" using kL by linarith
      moreover have "seq es \<le> k" using kS esS by simp
      ultimately have "k \<in> {seq es..<lowest_tp es}" by simp
      with eb[OF esin] show "(proj v,k)\<in>ooov\<alpha>" by blast
    qed
  qed
  have fmin_le: "\<And>(f::Sat\<Rightarrow>nat) e. e\<in>insert sat (set xs) \<Longrightarrow> fold min (map f xs) (f sat) \<le> f e"
  proof -
    fix f :: "Sat\<Rightarrow>nat" and e assume ein: "e\<in>insert sat (set xs)"
    show "fold min (map f xs) (f sat) \<le> f e"
      using fold_min_le_base[of "map f xs" "f sat"] fold_min_le_elem[of e xs f "f sat"] ein by auto
  qed
  have fmax_ge: "\<And>(f::Sat\<Rightarrow>nat) e. e\<in>insert sat (set xs) \<Longrightarrow> f e \<le> fold max (map f xs) (f sat)"
  proof -
    fix f :: "Sat\<Rightarrow>nat" and e assume ein: "e\<in>insert sat (set xs)"
    show "f e \<le> fold max (map f xs) (f sat)"
      using fold_max_ge_base[of "f sat" "map f xs"] fold_max_ge_elem[of e xs f "f sat"] ein by auto
  qed
  have eout: "\<And>e. e\<in>insert sat (set xs) \<Longrightarrow>
       {lowest_out e..highest_out e} =
       {q. \<exists>j. (v,q,j)\<in>SEQ_fut proj ooov\<alpha> B \<and> lowest_tp e\<le>j \<and> j\<le>highest_tp e \<and> tp_qualifies I obs q j}"
  proof -
    fix e assume "e\<in>insert sat (set xs)"
    hence "wf_Sat Temporal.Future proj I obs ooov\<alpha> B v e" using wf_sat wf_xs by auto
    thus "{lowest_out e..highest_out e} =
          {q. \<exists>j. (v,q,j)\<in>SEQ_fut proj ooov\<alpha> B \<and> lowest_tp e\<le>j \<and> j\<le>highest_tp e \<and> tp_qualifies I obs q j}"
      by (simp add: wf_Sat_Future_def)
  qed
  have contig: "{?LO..?HO} \<subseteq> (\<Union>e\<in>insert sat (set xs). {lowest_out e..highest_out e})"
  proof
    fix q assume "q \<in> {?LO..?HO}"
    hence qlo: "?LO \<le> q" and qho: "q \<le> ?HO" by auto
    show "q \<in> (\<Union>e\<in>insert sat (set xs). {lowest_out e..highest_out e})"
    proof (cases "q < lowest_out sat")
      case True
      from fold_min_map_le_cases[OF qlo] have "lowest_out sat \<le> q \<or> (\<exists>x\<in>set xs. lowest_out x \<le> q)" .
      with True obtain x where xin: "x\<in>set xs" and lx: "lowest_out x \<le> q" by auto
      have "lowest_out sat \<le> highest_out x + 1" using cb[OF xin] by blast
      hence "q \<le> highest_out x" using True by linarith
      with lx have "q \<in> {lowest_out x..highest_out x}" by simp
      with xin show ?thesis by blast
    next
      case False
      show ?thesis
      proof (cases "q \<le> highest_out sat")
        case True hence "q \<in> {lowest_out sat..highest_out sat}" using False by simp
        thus ?thesis by blast
      next
        case False
        from le_fold_max_map_cases[OF qho] have "q \<le> highest_out sat \<or> (\<exists>x\<in>set xs. q \<le> highest_out x)" .
        with False obtain x where xin: "x\<in>set xs" and hx: "q \<le> highest_out x" by auto
        have "lowest_out x \<le> highest_out sat + 1" using cb[OF xin] by blast
        hence "lowest_out x \<le> q" using False by linarith
        with hx have "q \<in> {lowest_out x..highest_out x}" by simp
        with xin show ?thesis by blast
      qed
    qed
  qed
  have rs: "region_subsumes_fut proj I obs ooov\<alpha> v ?cc"
    unfolding region_subsumes_fut_def fL fH fLO fHO
  proof (intro allI impI, elim conjE)
    fix tp q
    assume tlo: "?L \<le> tp" and thi: "tp \<le> ?H" and tq: "q \<le> tp"
       and ir: "tp_qualifies I obs q tp"
       and al: "\<forall>k\<in>{q..<tp}. (proj v,k)\<in>ooov\<alpha>"
    show "?LO \<le> q \<and> q \<le> ?HO"
    proof (cases "\<exists>e\<in>insert sat (set xs). lowest_tp e \<le> tp \<and> tp \<le> highest_tp e")
      case True
      then obtain e where ein: "e\<in>insert sat (set xs)" and et1: "lowest_tp e\<le>tp" and et2: "tp\<le>highest_tp e" by auto
      have ers: "region_subsumes_fut proj I obs ooov\<alpha> v e" using wf_sat wf_xs ein by (auto simp: wf_Sat_Future_def)
      have "lowest_out e \<le> q \<and> q \<le> highest_out e"
        using ers et1 et2 tq ir al by (auto simp: region_subsumes_fut_def)
      moreover have "?LO \<le> lowest_out e" using fmin_le[where f=lowest_out, OF ein] by simp
      moreover have "highest_out e \<le> ?HO" using fmax_ge[where f=highest_out, OF ein] by simp
      ultimately show ?thesis by simp
    next
      case False
      hence nogap: "\<forall>e\<in>insert sat (set xs). \<not>(lowest_tp e\<le>tp \<and> tp\<le>highest_tp e)" by blast
      show ?thesis
      proof (cases "tp < lowest_tp sat")
        case True
        have "\<exists>e0\<in>insert sat (set xs). lowest_tp e0 = ?L" using fold_min_in[of lowest_tp xs "lowest_tp sat"] by auto
        then obtain e0 where e0in: "e0\<in>insert sat (set xs)" and e0L: "lowest_tp e0 = ?L" by blast
        have e0xs: "e0 \<in> set xs"
        proof (cases "e0 = sat")
          case True hence "lowest_tp sat = ?L" using e0L by simp
          with tlo \<open>tp < lowest_tp sat\<close> have False by linarith
          thus ?thesis ..
        next case False thus ?thesis using e0in by simp qed
        have e0_below: "highest_tp e0 < tp" using nogap e0in e0L tlo by force
        have wfe0: "wf_Sat Temporal.Future proj I obs ooov\<alpha> B v e0" using wf_xs e0xs by blast
        have rch: "seq sat \<le> tp"
        proof - have "seq sat \<le> highest_tp e0 + 1" using cb[OF e0xs] by blast
          thus ?thesis using e0_below by linarith qed
        have seam: "lowest_out sat \<le> highest_out e0 + 1" using cb[OF e0xs] by blast
        have "(lowest_out e0 \<le> q \<and> q \<le> highest_out e0) \<or> (lowest_out sat \<le> q \<and> q \<le> highest_out sat)"
          using gap_subsume_dir_fut[OF wfe0 wf_sat wfobs e0_below \<open>tp < lowest_tp sat\<close> rch seam tq ir al] by blast
        then show ?thesis
        proof
          assume "lowest_out e0 \<le> q \<and> q \<le> highest_out e0"
          thus ?thesis using fmin_le[where f=lowest_out, OF e0in] fmax_ge[where f=highest_out, OF e0in] by simp
        next
          assume "lowest_out sat \<le> q \<and> q \<le> highest_out sat"
          thus ?thesis using fmin_le[where f=lowest_out, OF insertI1] fmax_ge[where f=highest_out, OF insertI1] by simp
        qed
      next
        case False
        have ti': "highest_tp sat < tp"
        proof - have "lowest_tp sat \<le> tp" using False by simp
          moreover have "\<not>(lowest_tp sat\<le>tp \<and> tp\<le>highest_tp sat)" using nogap by blast
          ultimately show ?thesis by auto qed
        have "\<exists>e1\<in>insert sat (set xs). highest_tp e1 = ?H" using fold_max_in[of highest_tp xs "highest_tp sat"] by auto
        then obtain e1 where e1in: "e1\<in>insert sat (set xs)" and e1H: "highest_tp e1 = ?H" by blast
        have e1xs: "e1 \<in> set xs"
        proof (cases "e1 = sat")
          case True hence "highest_tp sat = ?H" using e1H by simp
          with thi ti' have False by linarith
          thus ?thesis ..
        next case False thus ?thesis using e1in by simp qed
        have e1_above: "tp < lowest_tp e1" using nogap e1in e1H thi by force
        have wfe1: "wf_Sat Temporal.Future proj I obs ooov\<alpha> B v e1" using wf_xs e1xs by blast
        have rch: "seq e1 \<le> tp"
        proof - have "seq e1 \<le> highest_tp sat + 1" using cb[OF e1xs] by blast
          thus ?thesis using ti' by linarith qed
        have seam: "lowest_out e1 \<le> highest_out sat + 1" using cb[OF e1xs] by blast
        have "(lowest_out sat \<le> q \<and> q \<le> highest_out sat) \<or> (lowest_out e1 \<le> q \<and> q \<le> highest_out e1)"
          using gap_subsume_dir_fut[OF wf_sat wfe1 wfobs ti' e1_above rch seam tq ir al] by blast
        then show ?thesis
        proof
          assume "lowest_out sat \<le> q \<and> q \<le> highest_out sat"
          thus ?thesis using fmin_le[where f=lowest_out, OF insertI1] fmax_ge[where f=highest_out, OF insertI1] by simp
        next
          assume "lowest_out e1 \<le> q \<and> q \<le> highest_out e1"
          thus ?thesis using fmin_le[where f=lowest_out, OF e1in] fmax_ge[where f=highest_out, OF e1in] by simp
        qed
      qed
    qed
  qed
  have out: "{lowest_out ?cc .. highest_out ?cc} =
      {q. \<exists>j. (v,q,j) \<in> SEQ_fut proj ooov\<alpha> B \<and> lowest_tp ?cc \<le> j \<and> j \<le> highest_tp ?cc \<and> tp_qualifies I obs q j}"
    unfolding fLO fHO fL fH
  proof (rule set_eqI, rule iffI)
    fix q assume "q \<in> {?LO..?HO}"
    with contig obtain e where ein: "e\<in>insert sat (set xs)" and qe: "q\<in>{lowest_out e..highest_out e}" by blast
    from qe eout[OF ein] obtain j where j1: "(v,q,j)\<in>SEQ_fut proj ooov\<alpha> B" and j2: "lowest_tp e\<le>j"
       and j3: "j\<le>highest_tp e" and j4: "tp_qualifies I obs q j" by auto
    have "?L \<le> j" using fmin_le[where f=lowest_tp, OF ein] j2 by linarith
    moreover have "j \<le> ?H" using fmax_ge[where f=highest_tp, OF ein] j3 by linarith
    ultimately show "q \<in> {q. \<exists>j. (v,q,j)\<in>SEQ_fut proj ooov\<alpha> B \<and> ?L\<le>j \<and> j\<le>?H \<and> tp_qualifies I obs q j}"
      using j1 j4 by blast
  next
    fix q assume "q \<in> {q. \<exists>j. (v,q,j)\<in>SEQ_fut proj ooov\<alpha> B \<and> ?L\<le>j \<and> j\<le>?H \<and> tp_qualifies I obs q j}"
    then obtain j where j1: "(v,q,j)\<in>SEQ_fut proj ooov\<alpha> B" and jL: "?L\<le>j" and jH: "j\<le>?H"
       and j4: "tp_qualifies I obs q j" by blast
    from j1 have qj: "q \<le> j" and run: "\<forall>k\<in>{q..<j}. (proj v,k)\<in>ooov\<alpha>" by (auto simp: SEQ_fut_def)
    show "q \<in> {?LO..?HO}"
      using rs jL jH qj j4 run unfolding region_subsumes_fut_def fL fH fLO fHO by auto
  qed
  show ?thesis using pre out rs by (rule wf_Sat_pre_imp_wf_fut)
qed

text \<open>The hypothesis \<open>cover\<close> of the old statement is not needed: a SEQ entry carries its alpha
  run, so the merged region bound alone puts its verdict into the merged range.\<close>

lemma chain_merge_wf_cov_fut:
  assumes wf_sat:  "wf_Sat Temporal.Future proj I obs ooov\<alpha> B v sat"
      and wf_xs:   "\<forall>x\<in>set xs. wf_Sat Temporal.Future proj I obs ooov\<alpha> B v x"
      and conn:    "\<forall>x\<in>set xs. is_connected Temporal.Future sat x \<or> is_connected Temporal.Future x sat"
      and cover:   "\<forall>j q. fold min (map lowest_tp xs) (lowest_tp sat) \<le> j
                          \<and> j \<le> fold max (map highest_tp xs) (highest_tp sat)
                          \<and> (v,q,j) \<in> SEQ_fut proj ooov\<alpha> B \<and> tp_qualifies I obs q j
                        \<longrightarrow> (\<exists>e\<in>insert sat (set xs). lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
      and wfobs:   "wf_obs_seq obs"
  shows "wf_Sat Temporal.Future proj I obs ooov\<alpha> B v (fst (chain_merge Temporal.Future sat xs acc))"
  by (rule chain_merge_wf_fut[OF wf_sat wf_xs conn wfobs])


lemma qual_band_fut_extend_down:
  assumes q: "qual_band_fut I obs j (Ranges.Range a x) = Ranges.Range l u"
      and a'a: "a' \<le> a"
  shows "\<exists>l'. qual_band_fut I obs j (Ranges.Range a' x) = Ranges.Range l' u \<and> l' \<le> l"
proof -
  let ?Q = "{i \<in> {a..min x j}. tp_qualifies I obs i j}"
  let ?Q' = "{i \<in> {a'..min x j}. tp_qualifies I obs i j}"
  have fin: "finite ?Q" and fin': "finite ?Q'" by auto
  have ne: "?Q \<noteq> {}" using q by (auto simp: qual_band_fut_def Let_def split: if_splits)
  have lu: "l = Min ?Q" "u = Max ?Q" using q ne by (auto simp: qual_band_fut_def Let_def split: if_splits)
  have sub: "?Q \<subseteq> ?Q'" using a'a by auto
  have ne': "?Q' \<noteq> {}" using ne sub by auto
  have qb': "qual_band_fut I obs j (Ranges.Range a' x) = Ranges.Range (Min ?Q') (Max ?Q')"
    using ne' by (simp add: qual_band_fut_def Let_def)
  have ux: "a \<le> u" using Max_in[OF fin ne] lu(2) by auto
  have umax: "Max ?Q' = u"
  proof (rule le_antisym)
    show "Max ?Q' \<le> u"
    proof (rule Max.boundedI[OF fin' ne'])
      fix q' assume "q' \<in> ?Q'"
      then consider "q' \<in> ?Q" | "q' < a" by force
      thus "q' \<le> u"
      proof cases
        case 1 thus ?thesis unfolding lu(2) using Max_ge[OF fin] by simp
      next
        case 2 thus ?thesis using ux by simp
      qed
    qed
    show "u \<le> Max ?Q'" unfolding lu(2) using Max_ge[OF fin'] Max_in[OF fin ne] sub by blast
  qed
  have "Min ?Q' \<le> l" unfolding lu(1) using Min_le[OF fin'] Min_in[OF fin ne] sub by blast
  thus ?thesis using qb' umax by auto
qed


lemma SEQ_fut_mono_alpha: "A \<subseteq> A' \<Longrightarrow> SEQ_fut proj A B \<subseteq> SEQ_fut proj A' B"
  by (auto simp: SEQ_fut_def)

lemma update_sat_alpha_wf_fut:
  assumes wfobs: "wf_obs_seq obs"
      and old:  "wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v sat"
      and eok:  "sat_endpoints_ok Temporal.Future I obs sat"
      and inv': "set pseq' = {j. (proj v, j) \<in> ooov\<alpha>' \<and> LA j}"
      and newlive: "\<And>q tp. q \<le> tp \<Longrightarrow> \<not> tp_fails I obs q tp \<Longrightarrow>
                       (\<forall>k\<in>{q..<tp}. (proj v,k) \<in> ooov\<alpha>') \<Longrightarrow> \<not> (\<forall>k\<in>{q..<tp}. (proj v,k) \<in> ooov\<alpha>) \<Longrightarrow>
                       \<forall>k. q \<le> k \<and> k < tp \<longrightarrow> LA k"
      and dist': "distinct pseq'"
      and sub:  "ooov\<alpha> \<subseteq> ooov\<alpha>'"
  shows "wf_Sat Temporal.Future proj I obs ooov\<alpha>' ooov\<beta> v
           (fst (update_sat Temporal.Future (pseq_fn_sat Temporal.Future sat pseq')
                   (qual_band_fut I obs (lowest_tp sat)
                      (Ranges.Range (seq (pseq_fn_sat Temporal.Future sat pseq')) (highest_tp sat)))
                   (qual_band_fut I obs (highest_tp sat)
                      (Ranges.Range (seq (pseq_fn_sat Temporal.Future sat pseq')) (highest_tp sat)))))"
proof -
  let ?lt = "lowest_tp sat" let ?ht = "highest_tp sat"
  from eok obtain a1 b1 a2 b2 where
       apl: "qual_band_fut I obs ?lt (Ranges.Range (seq sat) ?ht) = Ranges.Range a1 b1"
   and aph: "qual_band_fut I obs ?ht (Ranges.Range (seq sat) ?ht) = Ranges.Range a2 b2"
   and lo_pl: "lowest_out sat = a1"
   and ho_pl: "highest_out sat = b2"
    by (auto simp: sat_endpoints_ok_Future_def)
  have lo_eq: "lowest_out sat = max a1 (seq sat)"
    using qual_band_fut_bounds(1)[OF apl] lo_pl by simp
  have ho_eq: "highest_out sat = min b2 ?ht"
    using qual_band_fut_bounds(2)[OF aph] ho_pl by simp
  have a2ho: "a2 \<le> highest_out sat"
    using qual_band_fut_le[OF aph] ho_pl by simp
  define R0 where "R0 \<equiv> low (get_pseq Temporal.Future ?lt pseq')"
  define R where "R \<equiv> min (seq sat) R0"
  have a1lo: "a1 \<le> lowest_out sat" using lo_eq by simp
  have preo: "wf_Sat_pre Temporal.Future proj ooov\<alpha> ooov\<beta> v sat" using old by (rule wf_Sat_imp_pre)
  from preo have P:
      "?lt \<le> ?ht" "lowest_out sat \<le> highest_out sat"
      "seq sat \<le> ?ht" "lowest_out sat \<le> ?lt" "highest_out sat \<le> ?ht" "seq sat \<le> lowest_out sat"
      "(v, ?lt) \<in> ooov\<beta>" "(v, ?ht) \<in> ooov\<beta>"
      "\<forall>k\<in>{seq sat ..< ?lt}. (proj v, k) \<in> ooov\<alpha>"
    by (auto simp: wf_Sat_pre_Future_unfold)
  have outo: "{lowest_out sat .. highest_out sat} =
      {q. \<exists>j. (v,q,j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> ?lt \<le> j \<and> j \<le> ?ht \<and> tp_qualifies I obs q j}"
    using old by (simp add: wf_Sat_Future_def)
  have rso: "region_subsumes_fut proj I obs ooov\<alpha> v sat" using old by (simp add: wf_Sat_Future_def)
  have seqR: "R \<le> seq sat" unfolding R_def by simp
  have extR: "\<And>k. R \<le> k \<Longrightarrow> k < ?lt \<Longrightarrow> (proj v, k) \<in> ooov\<alpha>'"
  proof -
    fix k assume Rk: "R \<le> k" and kl: "k < ?lt"
    show "(proj v, k) \<in> ooov\<alpha>'"
    proof (cases "seq sat \<le> k")
      case True thus ?thesis using P(9) sub kl by auto
    next
      case False
      hence "R0 \<le> k" using Rk unfolding R_def by simp
      thus ?thesis unfolding R0_def using get_pseq_run_alpha_fut[where proj=proj and v=v, OF inv' kl] by blast
    qed
  qed
  have s'eq: "pseq_fn_sat Temporal.Future sat pseq' = Sat ?lt ?ht R (lowest_out sat) (highest_out sat)"
    by (simp add: pseq_fn_sat_def Let_def R0_def[symmetric] R_def)
  let ?prevB = "qual_band_fut I obs ?lt (Ranges.Range R ?ht)"
  let ?currB = "qual_band_fut I obs ?ht (Ranges.Range R ?ht)"
  from qual_band_fut_extend_down[OF apl seqR] obtain a1' where
    apl': "?prevB = Ranges.Range a1' b1" and a1a1': "a1' \<le> a1" by blast
  from qual_band_fut_extend_down[OF aph seqR] obtain a2' where
    aph': "?currB = Ranges.Range a2' b2" and a2a2': "a2' \<le> a2" by blast
  have a1'mem: "in_range a1' ?prevB" using apl' qual_band_fut_le[OF apl'] by (simp add: in_range_def)
  have a1'q: "tp_qualifies I obs a1' ?lt" and a1'R: "R \<le> a1'" and a1'ht: "a1' \<le> ?ht"
    using qual_band_fut_in_range[OF wfobs] a1'mem by (auto simp: in_range_def)
  have a1'lo: "a1' \<le> lowest_out sat" using a1a1' a1lo by simp
  have b1mem: "in_range b1 ?prevB" using apl' qual_band_fut_le[OF apl'] by (simp add: in_range_def)
  have b1q: "tp_qualifies I obs b1 ?lt" and b1R: "R \<le> b1" and b1ht: "b1 \<le> ?ht"
    using qual_band_fut_in_range[OF wfobs] b1mem by (auto simp: in_range_def)
  have b1mem0: "in_range b1 (qual_band_fut I obs ?lt (Ranges.Range (seq sat) ?ht))"
    using apl qual_band_fut_le[OF apl] by (simp add: in_range_def)
  have seqb1: "seq sat \<le> b1"
    using qual_band_fut_in_range[OF wfobs] b1mem0 by (auto simp: in_range_def)
  have a1b1: "a1 \<le> b1" using qual_band_fut_le[OF apl] .
  have lob1: "lowest_out sat \<le> b1" using lo_eq a1b1 seqb1 by simp
  note mwf = approximate_ts_mono_wf[OF wfobs]
  let ?res = "Sat ?lt ?ht R a1' (highest_out sat)"
  have res_eq: "fst (update_sat Temporal.Future (pseq_fn_sat Temporal.Future sat pseq') ?prevB ?currB) = ?res"
  proof -
    have e1: "max (min a1' (lowest_out sat)) R = a1'"
      using a1'lo a1'R by simp
    have hob2: "highest_out sat \<le> b2" using ho_eq by simp
    have e2: "min (max b2 (highest_out sat)) ?ht = highest_out sat"
    proof -
      have "max b2 (highest_out sat) = b2" using hob2 by simp
      thus ?thesis using ho_eq by simp
    qed
    show ?thesis by (simp add: update_sat_def Let_def s'eq apl' aph' e1 e2)
  qed
  have bound: "\<And>q tp. ?lt \<le> tp \<Longrightarrow> tp \<le> ?ht \<Longrightarrow> q \<le> tp \<Longrightarrow>
                 tp_qualifies I obs q tp \<Longrightarrow>
                 (\<forall>k\<in>{q ..< tp}. (proj v,k) \<in> ooov\<alpha>') \<Longrightarrow>
                 a1' \<le> q \<and> q \<le> highest_out sat"
  proof -
    fix q tp assume jlt: "?lt \<le> tp" and jht: "tp \<le> ?ht" and jq: "q \<le> tp"
       and irj: "tp_qualifies I obs q tp"
       and runq: "\<forall>k\<in>{q ..< tp}. (proj v,k) \<in> ooov\<alpha>'"
    have qR: "R \<le> q"
    proof (cases "?lt \<le> q")
      case True
      thus ?thesis using P(4) P(6) seqR by simp
    next
      case False
      show ?thesis
      proof (cases "\<forall>k\<in>{q..<tp}. (proj v,k) \<in> ooov\<alpha>")
        case True
        have "lowest_out sat \<le> q"
          using rso jlt jht jq irj True unfolding region_subsumes_fut_def by blast
        thus ?thesis using P(6) seqR by simp
      next
        case nold: False
        have lvq: "\<forall>k. q \<le> k \<and> k < ?lt \<longrightarrow> LA k"
          using newlive[OF jq tp_qualifies_not_fails[OF wfobs irj] runq nold] jlt by auto
        have "\<forall>k. q \<le> k \<and> k < ?lt \<longrightarrow> (proj v,k) \<in> ooov\<alpha>'" using runq jlt by auto
        hence "R0 \<le> q" unfolding R0_def by (rule get_pseq_run_complete_fut[where proj=proj and v=v, OF inv' dist' _ lvq])
        thus ?thesis unfolding R_def by simp
      qed
    qed
    have qhT: "q \<le> ?ht" using jq jht by simp
    have qmem: "in_range q (qual_band_fut I obs tp (Ranges.Range R ?ht))"
      using qual_band_fut_in_range[OF wfobs] irj jq qR qhT by (auto simp: in_range_def)
    then obtain atp btp where qtp: "qual_band_fut I obs tp (Ranges.Range R ?ht) = Ranges.Range atp btp"
      by (cases "qual_band_fut I obs tp (Ranges.Range R ?ht)") (auto simp: in_range_def)
    have qbnd: "atp \<le> q" "q \<le> btp" using qmem qtp by (auto simp: in_range_def)
    have qge: "a1' \<le> q"
    proof -
      have "a1' \<le> atp" using qual_band_fut_min_anchor_mono[OF wfobs jlt apl' qtp] .
      thus ?thesis using qbnd(1) by simp
    qed
    have qle: "q \<le> highest_out sat"
    proof -
      have "btp \<le> b2" using qual_band_fut_max_anchor_mono[OF wfobs jht qtp aph'] .
      hence "q \<le> b2" using qbnd(2) by simp
      thus ?thesis using ho_eq qhT by simp
    qed
    from qge qle show "a1' \<le> q \<and> q \<le> highest_out sat" by simp
  qed
  have outeq: "{lowest_out ?res .. highest_out ?res} =
      {q. \<exists>j. (v,q,j) \<in> SEQ_fut proj ooov\<alpha>' ooov\<beta> \<and> ?lt \<le> j \<and> j \<le> ?ht \<and> tp_qualifies I obs q j}"
      (is "?L = ?Rt")
  proof (rule set_eqI, rule iffI)
    fix q assume "q \<in> ?L"
    hence ql: "a1' \<le> q" "q \<le> highest_out sat" by simp_all
    show "q \<in> ?Rt"
    proof (cases "lowest_out sat \<le> q")
      case True
      hence "q \<in> {lowest_out sat .. highest_out sat}" using ql(2) by simp
      then obtain j where "(v,q,j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta>" "?lt \<le> j" "j \<le> ?ht"
        "tp_qualifies I obs q j" using outo by blast
      thus ?thesis using SEQ_fut_mono_alpha[OF sub] by blast
    next
      case False
      hence qlt: "q < lowest_out sat" by simp
      have qltlt: "q < ?lt" using qlt P(4) by simp
      have "(v,q,?lt) \<in> SEQ_fut proj ooov\<alpha>' ooov\<beta>"
      proof -
        have "q \<le> ?lt" using qltlt by simp
        moreover have "\<forall>k\<in>{q ..< ?lt}. (proj v,k) \<in> ooov\<alpha>'"
        proof
          fix k assume "k \<in> {q ..< ?lt}"
          hence k: "q \<le> k" "k < ?lt" by auto
          have "R \<le> k" using ql(1) a1'R k(1) by simp
          thus "(proj v,k) \<in> ooov\<alpha>'" using extR k(2) by simp
        qed
        ultimately show ?thesis using P(7) by (auto simp: SEQ_fut_def)
      qed
      moreover have "tp_qualifies I obs q ?lt"
      proof -
        have qb1: "q \<le> b1" using qlt lob1 by simp
        have a1'ne: "?lt \<noteq> a1'" using ql(1) qltlt by linarith
        have up: "snd (approximate_ts ?lt obs) \<le> enat (fst (approximate_ts q obs)) + right I"
        proof -
          have "snd (approximate_ts ?lt obs) \<le> enat (fst (approximate_ts a1' obs)) + right I"
            using a1'q a1'ne unfolding tp_qualifies_def by auto
          moreover have "enat (fst (approximate_ts a1' obs)) \<le> enat (fst (approximate_ts q obs))"
            using mwf[of a1' q] ql(1) by auto
          ultimately show ?thesis by (meson add_right_mono order_trans)
        qed
        have low: "left I = 0 \<or> snd (approximate_ts q obs) + enat (left I) \<le> enat (fst (approximate_ts ?lt obs))"
        proof (cases "left I = 0")
          case True thus ?thesis by simp
        next
          case False
          have "snd (approximate_ts b1 obs) + enat (left I) \<le> enat (fst (approximate_ts ?lt obs))"
            using b1q False unfolding tp_qualifies_def by auto
          moreover have "snd (approximate_ts q obs) \<le> snd (approximate_ts b1 obs)"
            using mwf[of q b1] qb1 by auto
          ultimately show ?thesis by (meson add_right_mono order_trans)
        qed
        show ?thesis unfolding tp_qualifies_def using low up by simp
      qed
      ultimately show ?thesis using P(1) by auto
    qed
  next
    fix q assume "q \<in> ?Rt"
    then obtain j where sq: "(v,q,j) \<in> SEQ_fut proj ooov\<alpha>' ooov\<beta>" and jl: "?lt \<le> j" and jh: "j \<le> ?ht"
       and ir: "tp_qualifies I obs q j" by blast
    have "q \<le> j" "\<forall>k\<in>{q ..< j}. (proj v,k) \<in> ooov\<alpha>'" using sq by (auto simp: SEQ_fut_def)
    thus "q \<in> ?L" using bound[OF jl jh] ir by auto
  qed
  have rs: "region_subsumes_fut proj I obs ooov\<alpha>' v ?res"
    unfolding region_subsumes_fut_def Sat.sel
  proof (intro allI impI, elim conjE)
    fix tp q assume t1: "?lt \<le> tp" and t2: "tp \<le> ?ht" and t3: "q \<le> tp"
       and ir: "tp_qualifies I obs q tp"
       and run: "\<forall>k\<in>{q ..< tp}. (proj v, k) \<in> ooov\<alpha>'"
    show "a1' \<le> q \<and> q \<le> highest_out sat"
      using bound[OF t1 t2 t3 ir run] by simp
  qed
  have pre': "wf_Sat_pre Temporal.Future proj ooov\<alpha>' ooov\<beta> v ?res"
    unfolding wf_Sat_pre_Future_unfold Sat.sel
  proof (intro conjI)
    show "?lt \<le> ?ht" by (rule P(1))
    show "a1' \<le> highest_out sat" using a1'lo P(2) by simp
    show "R \<le> ?ht" using a1'R a1'ht by simp
    show "a1' \<le> ?lt" using a1'lo P(4) by simp
    show "highest_out sat \<le> ?ht" by (rule P(5))
    show "R \<le> a1'" by (rule a1'R)
    show "(v, ?lt) \<in> ooov\<beta>" by (rule P(7))
    show "(v, ?ht) \<in> ooov\<beta>" by (rule P(8))
    show "\<forall>k\<in>{R ..< ?lt}. (proj v, k) \<in> ooov\<alpha>'" using extR by auto
  qed
  have "wf_Sat Temporal.Future proj I obs ooov\<alpha>' ooov\<beta> v ?res"
    using pre' outeq rs by (simp add: wf_Sat_Future_def)
  thus ?thesis using res_eq s'eq by simp
qed

lemma update_sat_alpha_eok_fut:
  assumes wfobs: "wf_obs_seq obs"
      and old:  "wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v sat"
      and eok:  "sat_endpoints_ok Temporal.Future I obs sat"
  shows "sat_endpoints_ok Temporal.Future I obs
           (fst (update_sat Temporal.Future (pseq_fn_sat Temporal.Future sat pseq')
                   (qual_band_fut I obs (lowest_tp sat) (Ranges.Range (seq (pseq_fn_sat Temporal.Future sat pseq')) (highest_tp sat)))
                   (qual_band_fut I obs (highest_tp sat) (Ranges.Range (seq (pseq_fn_sat Temporal.Future sat pseq')) (highest_tp sat)))))"
proof -
  let ?lt = "lowest_tp sat" let ?ht = "highest_tp sat"
  from eok obtain a1 b1 a2 b2 where
       apl: "qual_band_fut I obs ?lt (Ranges.Range (seq sat) ?ht) = Ranges.Range a1 b1"
   and aph: "qual_band_fut I obs ?ht (Ranges.Range (seq sat) ?ht) = Ranges.Range a2 b2"
   and lo_pl: "lowest_out sat = a1"
   and ho_pl: "highest_out sat = b2"
    by (auto simp: sat_endpoints_ok_Future_def)
  have lo_eq: "lowest_out sat = max a1 (seq sat)"
    using qual_band_fut_bounds(1)[OF apl] lo_pl by simp
  have ho_eq: "highest_out sat = min b2 ?ht"
    using qual_band_fut_bounds(2)[OF aph] ho_pl by simp
  have a2ho: "a2 \<le> highest_out sat"
    using qual_band_fut_le[OF aph] ho_pl by simp
  define R0 where "R0 \<equiv> low (get_pseq Temporal.Future ?lt pseq')"
  define R where "R \<equiv> min (seq sat) R0"
  have a1lo: "a1 \<le> lowest_out sat" using lo_eq by simp
  have preo: "wf_Sat_pre Temporal.Future proj ooov\<alpha> ooov\<beta> v sat" using old by (rule wf_Sat_imp_pre)
  from preo have P:
      "?lt \<le> ?ht" "lowest_out sat \<le> highest_out sat" "seq sat \<le> ?ht"
      "lowest_out sat \<le> ?lt" "highest_out sat \<le> ?ht" "seq sat \<le> lowest_out sat"
      "\<forall>k\<in>{seq sat ..< ?lt}. (proj v, k) \<in> ooov\<alpha>"
    by (auto simp: wf_Sat_pre_Future_unfold)
  have seqR: "R \<le> seq sat" unfolding R_def by simp
  have s'eq: "pseq_fn_sat Temporal.Future sat pseq' = Sat ?lt ?ht R (lowest_out sat) (highest_out sat)"
    by (simp add: pseq_fn_sat_def Let_def R0_def[symmetric] R_def)
  let ?prevB = "qual_band_fut I obs ?lt (Ranges.Range R ?ht)"
  let ?currB = "qual_band_fut I obs ?ht (Ranges.Range R ?ht)"
  from qual_band_fut_extend_down[OF apl seqR] obtain a1' where
    apl': "?prevB = Ranges.Range a1' b1" and a1a1': "a1' \<le> a1" by blast
  from qual_band_fut_extend_down[OF aph seqR] obtain a2' where
    aph': "?currB = Ranges.Range a2' b2" and a2a2': "a2' \<le> a2" by blast
  have a1'mem: "in_range a1' ?prevB" using apl' qual_band_fut_le[OF apl'] by (simp add: in_range_def)
  have a1'R: "R \<le> a1'" using qual_band_fut_in_range[OF wfobs] a1'mem by (auto simp: in_range_def)
  have a1'lo: "a1' \<le> lowest_out sat" using a1a1' a1lo by simp
  have hob2: "highest_out sat \<le> b2" using ho_eq by simp
  have res_eq: "fst (update_sat Temporal.Future (pseq_fn_sat Temporal.Future sat pseq') ?prevB ?currB)
                = Sat ?lt ?ht R a1' (highest_out sat)"
  proof -
    have e1: "max (min a1' (lowest_out sat)) R = a1'" using a1'lo a1'R by simp
    have e2: "min (max b2 (highest_out sat)) ?ht = highest_out sat"
    proof -
      have "max b2 (highest_out sat) = b2" using hob2 by simp
      thus ?thesis using ho_eq by simp
    qed
    show ?thesis by (simp add: update_sat_def Let_def s'eq apl' aph' e1 e2)
  qed
  have a2'ho: "a2' \<le> highest_out sat" using a2a2' a2ho by simp
  have maxa1'R: "max a1' R = a1'" using a1'R by simp
  have eokres: "sat_endpoints_ok Temporal.Future I obs (Sat ?lt ?ht R a1' (highest_out sat))"
    unfolding sat_endpoints_ok_Future_def Sat.sel
    using apl' aph' maxa1'R ho_pl a2'ho by auto
  thus ?thesis using res_eq s'eq by simp
qed


lemma update_sat_alpha_step_wf_fut:
  assumes wfobs: "wf_obs_seq obs"
      and old:  "wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v sat"
      and eok:  "sat_endpoints_ok Temporal.Future I obs sat"
      and inv': "set pseq' = {j. (proj v, j) \<in> ooov\<alpha>' \<and> LA j}"
      and newlive: "\<And>q tp. q \<le> tp \<Longrightarrow> \<not> tp_fails I obs q tp \<Longrightarrow>
                       (\<forall>k\<in>{q..<tp}. (proj v,k) \<in> ooov\<alpha>') \<Longrightarrow> \<not> (\<forall>k\<in>{q..<tp}. (proj v,k) \<in> ooov\<alpha>) \<Longrightarrow>
                       \<forall>k. q \<le> k \<and> k < tp \<longrightarrow> LA k"
      and dist': "distinct pseq'"
      and sub:  "ooov\<alpha> \<subseteq> ooov\<alpha>'"
  shows "wf_Sat Temporal.Future proj I obs ooov\<alpha>' ooov\<beta> v
           (let s' = pseq_fn_sat Temporal.Future sat pseq';
                prev = qual_band_fut I obs (lowest_tp s') (Ranges.Range (seq s') (highest_tp s'));
                curr = qual_band_fut I obs (highest_tp s') (Ranges.Range (seq s') (highest_tp s'))
            in if new_output_fut s' prev \<or> new_output_fut s' curr
               then fst (update_sat Temporal.Future s' prev curr) else s')"
proof -
  let ?lt = "lowest_tp sat" and ?ht = "highest_tp sat"
  let ?s' = "pseq_fn_sat Temporal.Future sat pseq'"
  from eok obtain a1 b1 a2 b2 where
       apl: "qual_band_fut I obs ?lt (Ranges.Range (seq sat) ?ht) = Ranges.Range a1 b1"
   and aph: "qual_band_fut I obs ?ht (Ranges.Range (seq sat) ?ht) = Ranges.Range a2 b2"
   and lo_pl: "lowest_out sat = a1"
   and ho_pl: "highest_out sat = b2"
    by (auto simp: sat_endpoints_ok_Future_def)
  have lo_eq: "lowest_out sat = max a1 (seq sat)"
    using qual_band_fut_bounds(1)[OF apl] lo_pl by simp
  have ho_eq: "highest_out sat = min b2 ?ht"
    using qual_band_fut_bounds(2)[OF aph] ho_pl by simp
  have a2ho: "a2 \<le> highest_out sat"
    using qual_band_fut_le[OF aph] ho_pl by simp
  define R0 where "R0 \<equiv> low (get_pseq Temporal.Future ?lt pseq')"
  define R where "R \<equiv> min (seq sat) R0"
  have a1lo: "a1 \<le> lowest_out sat" using lo_eq by simp
  have preo: "wf_Sat_pre Temporal.Future proj ooov\<alpha> ooov\<beta> v sat" using old by (rule wf_Sat_imp_pre)
  from preo have P:
      "?lt \<le> ?ht" "lowest_out sat \<le> highest_out sat" "seq sat \<le> ?ht"
      "lowest_out sat \<le> ?lt" "highest_out sat \<le> ?ht" "seq sat \<le> lowest_out sat"
      "\<forall>k\<in>{seq sat ..< ?lt}. (proj v, k) \<in> ooov\<alpha>"
    by (auto simp: wf_Sat_pre_Future_unfold)
  have seqR: "R \<le> seq sat" unfolding R_def by simp
  have s'eq: "?s' = Sat ?lt ?ht R (lowest_out sat) (highest_out sat)"
    by (simp add: pseq_fn_sat_def Let_def R0_def[symmetric] R_def)
  have sR: "seq ?s' = R" by (simp add: s'eq)
  let ?prevB = "qual_band_fut I obs ?lt (Ranges.Range R ?ht)"
  let ?currB = "qual_band_fut I obs ?ht (Ranges.Range R ?ht)"
  have key': "wf_Sat Temporal.Future proj I obs ooov\<alpha>' ooov\<beta> v (fst (update_sat Temporal.Future ?s' ?prevB ?currB))"
    by (rule update_sat_alpha_wf_fut[OF wfobs old eok inv' _ dist' sub, unfolded sR]) (fact newlive)
  from qual_band_fut_extend_down[OF apl seqR] obtain a1' where
    apl': "?prevB = Ranges.Range a1' b1" and a1a1': "a1' \<le> a1" by blast
  from qual_band_fut_extend_down[OF aph seqR] obtain a2' where
    aph': "?currB = Ranges.Range a2' b2" and a2a2': "a2' \<le> a2" by blast
  have a1'mem: "in_range a1' ?prevB" using apl' qual_band_fut_le[OF apl'] by (simp add: in_range_def)
  have a1'R: "R \<le> a1'" using qual_band_fut_in_range[OF wfobs] a1'mem by (auto simp: in_range_def)
  have a1'lo: "a1' \<le> lowest_out sat" using a1a1' a1lo by simp
  have b1mem: "in_range b1 ?prevB" using apl' qual_band_fut_le[OF apl'] by (simp add: in_range_def)
  have b1ht: "b1 \<le> ?ht" using qual_band_fut_in_range[OF wfobs] b1mem by (auto simp: in_range_def)
  have a1'b1: "a1' \<le> b1" using qual_band_fut_le[OF apl'] .
  have lets: "(let s' = ?s';
                prev = qual_band_fut I obs (lowest_tp s') (Ranges.Range (seq s') (highest_tp s'));
                curr = qual_band_fut I obs (highest_tp s') (Ranges.Range (seq s') (highest_tp s'))
            in if new_output_fut s' prev \<or> new_output_fut s' curr
               then fst (update_sat Temporal.Future s' prev curr) else s')
          = (if new_output_fut ?s' ?prevB \<or> new_output_fut ?s' ?currB
             then fst (update_sat Temporal.Future ?s' ?prevB ?currB) else ?s')"
    by (simp add: Let_def s'eq)
  show ?thesis
  proof (cases "new_output_fut ?s' ?prevB \<or> new_output_fut ?s' ?currB")
    case True
    show ?thesis unfolding lets if_P[OF True] by (rule key')
  next
    case False
    hence nprev: "\<not> new_output_fut ?s' ?prevB" by simp
    have ovp: "overlapping (Ranges.Range a1' b1) (Ranges.Range R ?ht) = Ranges.Range a1' b1"
      using a1'R b1ht a1'b1
      by (simp add: overlapping_def Let_def is_empty_def
                    Min_atLeastAtMost_nat Max_atLeastAtMost_nat)
    have a1'ge: "lowest_out sat \<le> a1'"
      using nprev by (simp add: new_output_fut_def s'eq apl' ovp)
    have a1'eq: "a1' = lowest_out sat" using a1'ge a1'lo by simp
    have hob2: "highest_out sat \<le> b2" using ho_eq by simp
    have res_eq: "fst (update_sat Temporal.Future ?s' ?prevB ?currB) = ?s'"
    proof -
      have e1: "max (min a1' (lowest_out sat)) R = lowest_out sat"
        using a1'eq a1'R by simp
      have e2: "min (max b2 (highest_out sat)) ?ht = highest_out sat"
      proof -
        have "max b2 (highest_out sat) = b2" using hob2 by simp
        thus ?thesis using ho_eq by simp
      qed
      show ?thesis by (simp add: update_sat_def Let_def s'eq apl' aph' e1 e2)
    qed
    have wfs': "wf_Sat Temporal.Future proj I obs ooov\<alpha>' ooov\<beta> v ?s'"
      using key' by (simp only: res_eq)
    show ?thesis unfolding lets using False wfs' by simp
  qed
qed

lemma update_sat_alpha_step_eok_fut:
  assumes wfobs: "wf_obs_seq obs"
      and old:  "wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v sat"
      and eok:  "sat_endpoints_ok Temporal.Future I obs sat"
  shows "sat_endpoints_ok Temporal.Future I obs
           (let s' = pseq_fn_sat Temporal.Future sat pseq';
                prev = qual_band_fut I obs (lowest_tp s') (Ranges.Range (seq s') (highest_tp s'));
                curr = qual_band_fut I obs (highest_tp s') (Ranges.Range (seq s') (highest_tp s'))
            in if new_output_fut s' prev \<or> new_output_fut s' curr
               then fst (update_sat Temporal.Future s' prev curr) else s')"
proof -
  let ?lt = "lowest_tp sat" and ?ht = "highest_tp sat"
  let ?s' = "pseq_fn_sat Temporal.Future sat pseq'"
  note keyeok = update_sat_alpha_eok_fut[OF wfobs old eok, of pseq']
  from eok obtain a1 b1 a2 b2 where
       apl: "qual_band_fut I obs ?lt (Ranges.Range (seq sat) ?ht) = Ranges.Range a1 b1"
   and aph: "qual_band_fut I obs ?ht (Ranges.Range (seq sat) ?ht) = Ranges.Range a2 b2"
   and lo_pl: "lowest_out sat = a1"
   and ho_pl: "highest_out sat = b2"
    by (auto simp: sat_endpoints_ok_Future_def)
  have lo_eq: "lowest_out sat = max a1 (seq sat)"
    using qual_band_fut_bounds(1)[OF apl] lo_pl by simp
  have ho_eq: "highest_out sat = min b2 ?ht"
    using qual_band_fut_bounds(2)[OF aph] ho_pl by simp
  have a2ho: "a2 \<le> highest_out sat"
    using qual_band_fut_le[OF aph] ho_pl by simp
  define R0 where "R0 \<equiv> low (get_pseq Temporal.Future ?lt pseq')"
  define R where "R \<equiv> min (seq sat) R0"
  have a1lo: "a1 \<le> lowest_out sat" using lo_eq by simp
  have preo: "wf_Sat_pre Temporal.Future proj ooov\<alpha> ooov\<beta> v sat" using old by (rule wf_Sat_imp_pre)
  from preo have P:
      "?lt \<le> ?ht" "lowest_out sat \<le> highest_out sat" "seq sat \<le> ?ht"
      "lowest_out sat \<le> ?lt" "highest_out sat \<le> ?ht" "seq sat \<le> lowest_out sat"
      "\<forall>k\<in>{seq sat ..< ?lt}. (proj v, k) \<in> ooov\<alpha>"
    by (auto simp: wf_Sat_pre_Future_unfold)
  have seqR: "R \<le> seq sat" unfolding R_def by simp
  have s'eq: "?s' = Sat ?lt ?ht R (lowest_out sat) (highest_out sat)"
    by (simp add: pseq_fn_sat_def Let_def R0_def[symmetric] R_def)
  let ?prevB = "qual_band_fut I obs ?lt (Ranges.Range R ?ht)"
  let ?currB = "qual_band_fut I obs ?ht (Ranges.Range R ?ht)"
  from qual_band_fut_extend_down[OF apl seqR] obtain a1' where
    apl': "?prevB = Ranges.Range a1' b1" and a1a1': "a1' \<le> a1" by blast
  from qual_band_fut_extend_down[OF aph seqR] obtain a2' where
    aph': "?currB = Ranges.Range a2' b2" and a2a2': "a2' \<le> a2" by blast
  have a1'mem: "in_range a1' ?prevB" using apl' qual_band_fut_le[OF apl'] by (simp add: in_range_def)
  have a1'R: "R \<le> a1'" using qual_band_fut_in_range[OF wfobs] a1'mem by (auto simp: in_range_def)
  have a1'lo: "a1' \<le> lowest_out sat" using a1a1' a1lo by simp
  have b1mem: "in_range b1 ?prevB" using apl' qual_band_fut_le[OF apl'] by (simp add: in_range_def)
  have b1ht: "b1 \<le> ?ht" using qual_band_fut_in_range[OF wfobs] b1mem by (auto simp: in_range_def)
  have a1'b1: "a1' \<le> b1" using qual_band_fut_le[OF apl'] .
  have a2'ho: "a2' \<le> highest_out sat" using a2a2' a2ho by simp
  have lets: "(let s' = ?s';
                prev = qual_band_fut I obs (lowest_tp s') (Ranges.Range (seq s') (highest_tp s'));
                curr = qual_band_fut I obs (highest_tp s') (Ranges.Range (seq s') (highest_tp s'))
            in if new_output_fut s' prev \<or> new_output_fut s' curr
               then fst (update_sat Temporal.Future s' prev curr) else s')
          = (if new_output_fut ?s' ?prevB \<or> new_output_fut ?s' ?currB
             then fst (update_sat Temporal.Future ?s' ?prevB ?currB) else ?s')"
    by (simp add: Let_def s'eq)
  show ?thesis
  proof (cases "new_output_fut ?s' ?prevB \<or> new_output_fut ?s' ?currB")
    case True
    show ?thesis unfolding lets using True keyeok by (simp add: s'eq)
  next
    case False
    hence nprev: "\<not> new_output_fut ?s' ?prevB" by simp
    have ovp: "overlapping (Ranges.Range a1' b1) (Ranges.Range R ?ht) = Ranges.Range a1' b1"
      using a1'R b1ht a1'b1
      by (simp add: overlapping_def Let_def is_empty_def
                    Min_atLeastAtMost_nat Max_atLeastAtMost_nat)
    have a1'ge: "lowest_out sat \<le> a1'"
      using nprev by (simp add: new_output_fut_def s'eq apl' ovp)
    have a1'eq: "a1' = lowest_out sat" using a1'ge a1'lo by simp
    have maxa1'R: "max a1' R = lowest_out sat" using a1'eq a1'R by simp
    have "sat_endpoints_ok Temporal.Future I obs ?s'"
      unfolding sat_endpoints_ok_Future_def s'eq Sat.sel
      using apl' aph' ho_pl a2'ho a1'eq by auto
    thus ?thesis unfolding lets using False by simp
  qed
qed


lemma split_active_set_fut:
  "set (fst (split_on_opt_time_active Temporal.Future xs old new acc obs I))
     \<union> set (fst (snd (split_on_opt_time_active Temporal.Future xs old new acc obs I)))
   = (\<lambda>e. if new_output_fut e (qual_band_fut I obs (lowest_tp e) (Ranges.Range (seq e) (highest_tp e)))
              \<or> new_output_fut e (qual_band_fut I obs (highest_tp e) (Ranges.Range (seq e) (highest_tp e)))
          then fst (update_sat Temporal.Future e (qual_band_fut I obs (lowest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                                              (qual_band_fut I obs (highest_tp e) (Ranges.Range (seq e) (highest_tp e))))
          else e) ` set xs \<union> set old \<union> set new"
proof (induction xs arbitrary: old new acc)
  case Nil thus ?case by simp
next
  case (Cons e es)
  show ?case
  proof (cases "new_output_fut e (qual_band_fut I obs (lowest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                  \<or> new_output_fut e (qual_band_fut I obs (highest_tp e) (Ranges.Range (seq e) (highest_tp e)))")
    case True
    have sp: "split_on_opt_time_active Temporal.Future (e#es) old new acc obs I
          = split_on_opt_time_active Temporal.Future es old
              (fst (update_sat Temporal.Future e (qual_band_fut I obs (lowest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                                              (qual_band_fut I obs (highest_tp e) (Ranges.Range (seq e) (highest_tp e)))) # new)
              (remdups (snd (update_sat Temporal.Future e (qual_band_fut I obs (lowest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                                              (qual_band_fut I obs (highest_tp e) (Ranges.Range (seq e) (highest_tp e)))) @ acc)) obs I"
      using True by (simp add: Let_def case_prod_beta)
    show ?thesis unfolding sp using Cons.IH True by auto
  next
    case False
    have sp: "split_on_opt_time_active Temporal.Future (e#es) old new acc obs I
          = split_on_opt_time_active Temporal.Future es (old @ [e]) new acc obs I"
      using False by (simp add: Let_def)
    show ?thesis unfolding sp using Cons.IH[of "old @ [e]" new acc] False by auto
  qed
qed

lemma split_active_alpha_wf_fut:
  assumes wfobs: "wf_obs_seq obs"
      and inv': "set pseq' = {j. (proj v, j) \<in> ooov\<alpha>' \<and> LA j}"
      and dist': "distinct pseq'"
      and sub: "ooov\<alpha> \<subseteq> ooov\<alpha>'"
      and newlive: "\<And>q tp. q \<le> tp \<Longrightarrow> \<not> tp_fails I obs q tp \<Longrightarrow>
                       (\<forall>k\<in>{q..<tp}. (proj v,k) \<in> ooov\<alpha>') \<Longrightarrow> \<not> (\<forall>k\<in>{q..<tp}. (proj v,k) \<in> ooov\<alpha>) \<Longrightarrow>
                       \<forall>k. q \<le> k \<and> k < tp \<longrightarrow> LA k"
      and sats0wf: "\<forall>s\<in>set sats0. wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v s \<and> sat_endpoints_ok Temporal.Future I obs s"
      and keptwf: "\<forall>s\<in>set kept. wf_Sat Temporal.Future proj I obs ooov\<alpha>' ooov\<beta> v s"
      and updwf:  "\<forall>s\<in>set upd.  wf_Sat Temporal.Future proj I obs ooov\<alpha>' ooov\<beta> v s"
  shows "\<forall>s \<in> set (fst (split_on_opt_time_active Temporal.Future
                          (map (\<lambda>s. pseq_fn_sat Temporal.Future s pseq') sats0) kept upd acc obs I))
              \<union> set (fst (snd (split_on_opt_time_active Temporal.Future
                          (map (\<lambda>s. pseq_fn_sat Temporal.Future s pseq') sats0) kept upd acc obs I))).
         wf_Sat Temporal.Future proj I obs ooov\<alpha>' ooov\<beta> v s"
proof
  fix s
  assume "s \<in> set (fst (split_on_opt_time_active Temporal.Future
                          (map (\<lambda>s. pseq_fn_sat Temporal.Future s pseq') sats0) kept upd acc obs I))
              \<union> set (fst (snd (split_on_opt_time_active Temporal.Future
                          (map (\<lambda>s. pseq_fn_sat Temporal.Future s pseq') sats0) kept upd acc obs I)))"
  hence "s \<in> (\<lambda>e. if new_output_fut e (qual_band_fut I obs (lowest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                      \<or> new_output_fut e (qual_band_fut I obs (highest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                  then fst (update_sat Temporal.Future e (qual_band_fut I obs (lowest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                                                      (qual_band_fut I obs (highest_tp e) (Ranges.Range (seq e) (highest_tp e))))
                  else e) ` set (map (\<lambda>s. pseq_fn_sat Temporal.Future s pseq') sats0) \<union> set kept \<union> set upd"
    using split_active_set_fut by blast
  thus "wf_Sat Temporal.Future proj I obs ooov\<alpha>' ooov\<beta> v s"
  proof (elim UnE)
    assume "s \<in> (\<lambda>e. if new_output_fut e (qual_band_fut I obs (lowest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                         \<or> new_output_fut e (qual_band_fut I obs (highest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                     then fst (update_sat Temporal.Future e (qual_band_fut I obs (lowest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                                                         (qual_band_fut I obs (highest_tp e) (Ranges.Range (seq e) (highest_tp e))))
                     else e) ` set (map (\<lambda>s. pseq_fn_sat Temporal.Future s pseq') sats0)"
    then obtain s0 where s0in: "s0 \<in> set sats0"
      and seq: "s = (\<lambda>e. if new_output_fut e (qual_band_fut I obs (lowest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                             \<or> new_output_fut e (qual_band_fut I obs (highest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                         then fst (update_sat Temporal.Future e (qual_band_fut I obs (lowest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                                                             (qual_band_fut I obs (highest_tp e) (Ranges.Range (seq e) (highest_tp e))))
                         else e) (pseq_fn_sat Temporal.Future s0 pseq')"
      by auto
    have sw: "wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v s0"
     and se: "sat_endpoints_ok Temporal.Future I obs s0" using sats0wf s0in by auto
    have s_eq: "s = (let s' = pseq_fn_sat Temporal.Future s0 pseq';
                         prev = qual_band_fut I obs (lowest_tp s') (Ranges.Range (seq s') (highest_tp s'));
                         curr = qual_band_fut I obs (highest_tp s') (Ranges.Range (seq s') (highest_tp s'))
                     in if new_output_fut s' prev \<or> new_output_fut s' curr
                        then fst (update_sat Temporal.Future s' prev curr) else s')"
      using seq by (simp add: Let_def)
    show "wf_Sat Temporal.Future proj I obs ooov\<alpha>' ooov\<beta> v s"
      unfolding s_eq by (rule update_sat_alpha_step_wf_fut[OF wfobs sw se inv' newlive dist' sub])
  next
    assume "s \<in> set kept" thus ?thesis using keptwf by blast
  next
    assume "s \<in> set upd" thus ?thesis using updwf by blast
  qed
qed

lemma split_active_alpha_eok_fut:
  assumes wfobs: "wf_obs_seq obs"
      and sats0wf: "\<forall>s\<in>set sats0. wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v s \<and> sat_endpoints_ok Temporal.Future I obs s"
      and kept_eok: "\<forall>s\<in>set kept. sat_endpoints_ok Temporal.Future I obs s"
      and upd_eok:  "\<forall>s\<in>set upd.  sat_endpoints_ok Temporal.Future I obs s"
  shows "\<forall>s \<in> set (fst (split_on_opt_time_active Temporal.Future
                          (map (\<lambda>s. pseq_fn_sat Temporal.Future s pseq') sats0) kept upd acc obs I))
              \<union> set (fst (snd (split_on_opt_time_active Temporal.Future
                          (map (\<lambda>s. pseq_fn_sat Temporal.Future s pseq') sats0) kept upd acc obs I))).
         sat_endpoints_ok Temporal.Future I obs s"
proof
  fix s
  assume "s \<in> set (fst (split_on_opt_time_active Temporal.Future
                          (map (\<lambda>s. pseq_fn_sat Temporal.Future s pseq') sats0) kept upd acc obs I))
              \<union> set (fst (snd (split_on_opt_time_active Temporal.Future
                          (map (\<lambda>s. pseq_fn_sat Temporal.Future s pseq') sats0) kept upd acc obs I)))"
  hence "s \<in> (\<lambda>e. if new_output_fut e (qual_band_fut I obs (lowest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                      \<or> new_output_fut e (qual_band_fut I obs (highest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                  then fst (update_sat Temporal.Future e (qual_band_fut I obs (lowest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                                                      (qual_band_fut I obs (highest_tp e) (Ranges.Range (seq e) (highest_tp e))))
                  else e) ` set (map (\<lambda>s. pseq_fn_sat Temporal.Future s pseq') sats0) \<union> set kept \<union> set upd"
    using split_active_set_fut by blast
  thus "sat_endpoints_ok Temporal.Future I obs s"
  proof (elim UnE)
    assume "s \<in> (\<lambda>e. if new_output_fut e (qual_band_fut I obs (lowest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                         \<or> new_output_fut e (qual_band_fut I obs (highest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                     then fst (update_sat Temporal.Future e (qual_band_fut I obs (lowest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                                                         (qual_band_fut I obs (highest_tp e) (Ranges.Range (seq e) (highest_tp e))))
                     else e) ` set (map (\<lambda>s. pseq_fn_sat Temporal.Future s pseq') sats0)"
    then obtain s0 where s0in: "s0 \<in> set sats0"
      and seq: "s = (\<lambda>e. if new_output_fut e (qual_band_fut I obs (lowest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                             \<or> new_output_fut e (qual_band_fut I obs (highest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                         then fst (update_sat Temporal.Future e (qual_band_fut I obs (lowest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                                                             (qual_band_fut I obs (highest_tp e) (Ranges.Range (seq e) (highest_tp e))))
                         else e) (pseq_fn_sat Temporal.Future s0 pseq')"
      by auto
    have sw: "wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v s0"
     and se: "sat_endpoints_ok Temporal.Future I obs s0" using sats0wf s0in by auto
    have s_eq: "s = (let s' = pseq_fn_sat Temporal.Future s0 pseq';
                         prev = qual_band_fut I obs (lowest_tp s') (Ranges.Range (seq s') (highest_tp s'));
                         curr = qual_band_fut I obs (highest_tp s') (Ranges.Range (seq s') (highest_tp s'))
                     in if new_output_fut s' prev \<or> new_output_fut s' curr
                        then fst (update_sat Temporal.Future s' prev curr) else s')"
      using seq by (simp add: Let_def)
    show "sat_endpoints_ok Temporal.Future I obs s"
      unfolding s_eq by (rule update_sat_alpha_step_eok_fut[OF wfobs sw se])
  next
    assume "s \<in> set kept" thus ?thesis using kept_eok by blast
  next
    assume "s \<in> set upd" thus ?thesis using upd_eok by blast
  qed
qed

lemma collect_seq_downt_fut:
  "collect_seq Temporal.Future (a + n) (rev [a ..< a + n]) (\<lambda>i x. i - 1 = x) acc
   = acc @ rev [a ..< a + n]"
proof (induction n arbitrary: acc)
  case 0 thus ?case by simp
next
  case (Suc n)
  have hd: "rev [a ..< a + Suc n] = (a + n) # rev [a ..< a + n]"
    by simp
  have "collect_seq Temporal.Future (a + Suc n) (rev [a ..< a + Suc n]) (\<lambda>i x. i - 1 = x) acc
        = collect_seq Temporal.Future (a + n) (rev [a ..< a + n]) (\<lambda>i x. i - 1 = x) (acc @ [a + n])"
    unfolding hd by simp
  also have "... = (acc @ [a + n]) @ rev [a ..< a + n]" by (rule Suc.IH)
  also have "... = acc @ rev [a ..< a + Suc n]" unfolding hd by simp
  finally show ?case .
qed

lemma get_pseq_upt_fut:
  assumes "L \<le> S"
  shows "get_pseq Temporal.Future S [L ..< Suc S] = Range L S"
proof -
  have srt: "sort [L ..< Suc S] = [L ..< Suc S]" by (rule sorted_sort_id[OF sorted_upt])
  have rv: "rev [L ..< Suc S] = S # rev [L ..< S]" using assms by simp
  have allLt: "\<forall>i\<in>set (rev [L ..< S]). i < S" by auto
  have flt: "filter (\<lambda>i. i < S) (rev [L ..< Suc S]) = rev [L ..< S]"
    using rv allLt by (simp add: filter_id_conv)
  have len: "length (collect_seq Temporal.Future S (rev [L ..< S]) (\<lambda>i x. i - 1 = x) []) = S - L"
    using collect_seq_downt_fut[where a = L and n = "S - L" and acc = "[]"] assms by simp
  have fseq: "filter (\<lambda>i. i < S) (rev (sort [L ..< Suc S])) = rev [L ..< S]"
    by (simp only: srt flt)
  have key: "get_pseq Temporal.Future S [L ..< Suc S]
             = Ranges.Range (S - length (collect_seq Temporal.Future S (rev [L ..< S]) (\<lambda>i x. i - 1 = x) [])) S"
    unfolding get_pseq_def Let_def fseq by simp
  show ?thesis using key len assms by simp
qed


lemma pseq_fn_seq_run_fut:
  assumes inv': "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>' \<and> LA k}"
      and sub: "ooov\<alpha> \<subseteq> ooov\<alpha>'"
      and s0run: "\<forall>k\<in>{sequence s0 ..< beta_tp s0}. (proj v, k) \<in> ooov\<alpha>"
  shows "\<forall>k\<in>{sequence (pseq_fn_seq Temporal.Future s0 pseq') ..< beta_tp (pseq_fn_seq Temporal.Future s0 pseq')}.
           (proj v, k) \<in> ooov\<alpha>'"
proof -
  let ?b = "beta_tp s0"
  let ?R = "low (get_pseq Temporal.Future ?b pseq')"
  have seq_eq: "pseq_fn_seq Temporal.Future s0 pseq' = Seq ?b (min (sequence s0) ?R)"
    by (simp add: pseq_fn_seq_def Let_def)
  show ?thesis
    unfolding seq_eq Seq.sel
  proof (intro ballI)
    fix k assume k: "k \<in> {min (sequence s0) ?R ..< ?b}"
    hence kmin: "min (sequence s0) ?R \<le> k" and kb: "k < ?b" by auto
    show "(proj v, k) \<in> ooov\<alpha>'"
    proof (cases "sequence s0 \<le> k")
      case True
      hence "k \<in> {sequence s0 ..< ?b}" using kb by auto
      thus ?thesis using s0run sub by blast
    next
      case False
      hence kR: "?R \<le> k" using kmin by simp
      show ?thesis by (rule get_pseq_run_alpha_fut[where proj=proj and v=v, OF inv' kb kR])
    qed
  qed
qed


lemma split_passive_old_beta_fut:
  "map beta_tp (fst (split_on_opt_time_passive Temporal.Future xs old new acc obs I))
   = map beta_tp old @ map beta_tp (filter (\<lambda>s. isl (fst (compute_sat Temporal.Future (beta_tp s) I obs
                                          [sequence s ..< Suc (beta_tp s)]))) xs)"
proof (induction xs arbitrary: old new acc)
  case Nil thus ?case by simp
next
  case (Cons s xs)
  obtain seq_sat out where cs: "compute_sat Temporal.Future (beta_tp s) I obs [sequence s ..< Suc (beta_tp s)] = (seq_sat, out)"
    by (cases "compute_sat Temporal.Future (beta_tp s) I obs [sequence s ..< Suc (beta_tp s)]") auto
  show ?case
  proof (cases seq_sat)
    case (Inl seq_val)
    have bt: "beta_tp seq_val = beta_tp s"
      using cs Inl by (auto simp: compute_sat_def Let_def split: if_splits)
    show ?thesis using Cons.IH cs Inl bt by (simp add: Let_def case_prod_beta)
  next
    case (Inr sat_val)
    show ?thesis using Cons.IH cs Inr by (simp add: Let_def case_prod_beta)
  qed
qed

lemma split_passive_old_beta\<beta>_fut:
  assumes "\<forall>s\<in>set old. (v, beta_tp s) \<in> ooov\<beta>"
      and "\<forall>s\<in>set xs. (v, beta_tp s) \<in> ooov\<beta>"
  shows "\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Future xs old new acc obs I)). (v, beta_tp s) \<in> ooov\<beta>"
proof
  fix s assume s: "s \<in> set (fst (split_on_opt_time_passive Temporal.Future xs old new acc obs I))"
  hence "beta_tp s \<in> set (map beta_tp (fst (split_on_opt_time_passive Temporal.Future xs old new acc obs I)))" by simp
  also have "set (map beta_tp (fst (split_on_opt_time_passive Temporal.Future xs old new acc obs I)))
             \<subseteq> beta_tp ` set old \<union> beta_tp ` set xs"
    unfolding split_passive_old_beta_fut by auto
  finally have "beta_tp s \<in> beta_tp ` set old \<union> beta_tp ` set xs" .
  thus "(v, beta_tp s) \<in> ooov\<beta>" using assms by auto
qed

lemma sorted_parked_still_fut:
  assumes "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) xs"
  shows "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y)
           (fst (split_on_opt_time_passive Temporal.Future xs [] new acc obs I))"
proof -
  let ?P = "\<lambda>s. isl (fst (compute_sat Temporal.Future (beta_tp s) I obs [sequence s ..< Suc (beta_tp s)]))"
  have e: "map beta_tp (fst (split_on_opt_time_passive Temporal.Future xs [] new acc obs I)) = map beta_tp (filter ?P xs)"
    using split_passive_old_beta_fut[of xs "[]" new acc obs I] by simp
  have "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) (filter ?P xs)"
    by (rule sorted_wrt_filter[OF assms])
  hence "sorted_wrt (<) (map beta_tp (filter ?P xs))" by (simp add: sorted_wrt_map)
  hence "sorted_wrt (<) (map beta_tp (fst (split_on_opt_time_passive Temporal.Future xs [] new acc obs I)))"
    using e by simp
  thus ?thesis by (simp add: sorted_wrt_map)
qed


lemma split_passive_old_run_fut:
  shows "(\<forall>s\<in>set old. \<forall>k\<in>{sequence s ..< beta_tp s}. (proj v, k) \<in> ooov\<alpha>') \<Longrightarrow>
         (\<forall>s\<in>set xs. sequence s \<le> beta_tp s \<and> (\<forall>k\<in>{sequence s ..< beta_tp s}. (proj v, k) \<in> ooov\<alpha>')) \<Longrightarrow>
         (\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Future xs old new acc obs I)).
            \<forall>k\<in>{sequence s ..< beta_tp s}. (proj v, k) \<in> ooov\<alpha>')"
proof (induction xs arbitrary: old new acc)
  case Nil thus ?case by simp
next
  case (Cons s xs)
  obtain seq_sat out where cs: "compute_sat Temporal.Future (beta_tp s) I obs [sequence s ..< Suc (beta_tp s)] = (seq_sat, out)"
    by (cases "compute_sat Temporal.Future (beta_tp s) I obs [sequence s ..< Suc (beta_tp s)]") auto
  from Cons.prems(2) have sP1: "sequence s \<le> beta_tp s"
    and sP2: "\<forall>k\<in>{sequence s ..< beta_tp s}. (proj v, k) \<in> ooov\<alpha>'" by auto
  from Cons.prems(2) have restP: "\<forall>s'\<in>set xs. sequence s' \<le> beta_tp s'
            \<and> (\<forall>k\<in>{sequence s' ..< beta_tp s'}. (proj v, k) \<in> ooov\<alpha>')" by auto
  show ?case
  proof (cases seq_sat)
    case (Inl seq_val)
    have sv_eq: "seq_val = Seq (beta_tp s) (sequence s)"
    proof -
      have a: "seq_val = Seq (beta_tp s) (low (get_pseq Temporal.Future (beta_tp s) [sequence s ..< Suc (beta_tp s)]))"
        using cs Inl by (auto simp: compute_sat_def Let_def split: if_splits)
      have b: "get_pseq Temporal.Future (beta_tp s) [sequence s ..< Suc (beta_tp s)] = Range (sequence s) (beta_tp s)"
        by (rule get_pseq_upt_fut[OF sP1])
      show ?thesis using a b by simp
    qed
    have sv_run: "\<forall>k\<in>{sequence seq_val ..< beta_tp seq_val}. (proj v, k) \<in> ooov\<alpha>'"
      using sv_eq sP2 by simp
    have old': "\<forall>s'\<in>set (old @ [seq_val]). \<forall>k\<in>{sequence s' ..< beta_tp s'}. (proj v, k) \<in> ooov\<alpha>'"
      using Cons.prems(1) sv_run by auto
    show ?thesis using Cons.IH[OF old' restP] cs Inl by (simp add: Let_def case_prod_beta)
  next
    case (Inr sat_val)
    show ?thesis using Cons.IH[OF Cons.prems(1) restP] cs Inr by (simp add: Let_def case_prod_beta)
  qed
qed

lemma split_active_filter_fut:
  "fst (split_on_opt_time_active Temporal.Future xs old new acc obs I)
     = old @ filter (\<lambda>e. \<not> (new_output_fut e (qual_band_fut I obs (lowest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                            \<or> new_output_fut e (qual_band_fut I obs (highest_tp e) (Ranges.Range (seq e) (highest_tp e))))) xs"
proof (induction xs arbitrary: old new acc)
  case Nil thus ?case by simp
next
  case (Cons e es)
  show ?case
  proof (cases "new_output_fut e (qual_band_fut I obs (lowest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                  \<or> new_output_fut e (qual_band_fut I obs (highest_tp e) (Ranges.Range (seq e) (highest_tp e)))")
    case True
    have sp: "split_on_opt_time_active Temporal.Future (e#es) old new acc obs I
          = split_on_opt_time_active Temporal.Future es old
              (fst (update_sat Temporal.Future e (qual_band_fut I obs (lowest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                                              (qual_band_fut I obs (highest_tp e) (Ranges.Range (seq e) (highest_tp e)))) # new)
              (remdups (snd (update_sat Temporal.Future e (qual_band_fut I obs (lowest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                                              (qual_band_fut I obs (highest_tp e) (Ranges.Range (seq e) (highest_tp e)))) @ acc)) obs I"
      using True by (simp add: Let_def case_prod_beta)
    show ?thesis unfolding sp using Cons.IH True by simp
  next
    case False
    have sp: "split_on_opt_time_active Temporal.Future (e#es) old new acc obs I
          = split_on_opt_time_active Temporal.Future es (old @ [e]) new acc obs I"
      using False by (simp add: Let_def)
    show ?thesis unfolding sp using Cons.IH[of "old @ [e]" new acc] False by simp
  qed
qed

lemma no_overlap_kept_active_fut:
  assumes wfa:    "\<forall>x\<in>set acts. wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v x"
      and srt:    "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) acts"
      and nov:    "\<not> overlap acts Temporal.Future"
      and wfobs:  "wf_obs_seq obs"
      and keptwf: "\<forall>x\<in>set (fst (split_on_opt_time_active Temporal.Future
                       (map (\<lambda>s. pseq_fn_sat Temporal.Future s p) acts) [] [] [] obs I)).
                   wf_Sat Temporal.Future proj I obs ooov\<alpha>' ooov\<beta> v x"
  shows "\<not> overlap (fst (split_on_opt_time_active Temporal.Future
                     (map (\<lambda>s. pseq_fn_sat Temporal.Future s p) acts) [] [] [] obs I)) Temporal.Future"
proof -
  let ?Q = "\<lambda>e. \<not> (new_output_fut e (qual_band_fut I obs (lowest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                   \<or> new_output_fut e (qual_band_fut I obs (highest_tp e) (Ranges.Range (seq e) (highest_tp e))))"
  have keq: "fst (split_on_opt_time_active Temporal.Future
               (map (\<lambda>s. pseq_fn_sat Temporal.Future s p) acts) [] [] [] obs I)
           = filter ?Q (map (\<lambda>s. pseq_fn_sat Temporal.Future s p) acts)"
    by (simp add: split_active_filter_fut)
  have ga: "sorted_wrt (\<lambda>a b. highest_out a + 1 < lowest_out b) acts"
    by (rule out_gap_sorted[OF wfa srt nov wfobs])
  have gm: "sorted_wrt (\<lambda>a b. highest_out a + 1 < lowest_out b) (map (\<lambda>s. pseq_fn_sat Temporal.Future s p) acts)"
    using ga by (simp add: sorted_wrt_map pseq_fn_sat_geom)
  have gf: "sorted_wrt (\<lambda>a b. highest_out a + 1 < lowest_out b)
              (filter ?Q (map (\<lambda>s. pseq_fn_sat Temporal.Future s p) acts))"
    by (rule sorted_wrt_filter[OF gm])
  show ?thesis unfolding keq
    by (rule out_gap_imp_no_overlap[OF keptwf[unfolded keq] gf])
qed

lemma sorted_kept_active_fut:
  assumes "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) acts"
  shows "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y)
           (fst (split_on_opt_time_active Temporal.Future (map (\<lambda>s. pseq_fn_sat Temporal.Future s p) acts) [] [] [] obs I))"
proof -
  have "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (map (\<lambda>s. pseq_fn_sat Temporal.Future s p) acts)"
    by (rule sorted_map_pseq_fn_sat[OF assms])
  hence "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y)
           (filter (\<lambda>e. \<not> (new_output_fut e (qual_band_fut I obs (lowest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                           \<or> new_output_fut e (qual_band_fut I obs (highest_tp e) (Ranges.Range (seq e) (highest_tp e)))))
            (map (\<lambda>s. pseq_fn_sat Temporal.Future s p) acts))"
    by (rule sorted_wrt_filter)
  thus ?thesis by (simp add: split_active_filter_fut)
qed

text \<open>The same for a parked witness re-checked against its stored run \<open>[S ..< Suc b]\<close>: the run
  must carry alpha verdicts and reach every qualifying time-point.\<close>

lemma compute_sat_Inr_wf_Sat_upt_fut:
  assumes cs:   "compute_sat Temporal.Future b I obs [S ..< Suc b] = (Inr lone, ov)"
      and wfobs: "wf_obs_seq obs"
      and Sb:   "S \<le> b"
      and run:  "\<forall>k\<in>{S..<b}. (proj v, k) \<in> ooov\<alpha>"
      and cmpl: "\<And>q. q \<le> b \<Longrightarrow> tp_qualifies I obs q b \<Longrightarrow> (\<forall>k\<in>{q..<b}. (proj v, k) \<in> ooov\<alpha>) \<Longrightarrow> S \<le> q"
      and mem:  "(v, b) \<in> ooov\<beta>"
  shows "wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v lone"
proof -
  have lw: "low (get_pseq Temporal.Future b [S ..< Suc b]) = S"
    by (simp add: get_pseq_upt_fut[OF Sb] del: upt_Suc)
  have "wf_Sat Temporal.Future proj I obs ooov\<alpha> (insert (v,b) ooov\<beta>) v lone"
    by (rule compute_sat_Inr_wf_Sat_core_fut[OF cs wfobs]) (use run cmpl in \<open>auto simp: lw simp del: upt_Suc\<close>)
  moreover have "insert (v, b) ooov\<beta> = ooov\<beta>" using mem by blast
  ultimately show ?thesis by simp
qed

lemma compute_sat_Inl_upt_no_out_fut:
  assumes cs:   "compute_sat Temporal.Future b I obs [S ..< Suc b] = (Inl sq, ov)"
      and wfobs: "wf_obs_seq obs"
      and Sb:   "S \<le> b"
      and cmpl: "\<And>q. q \<le> b \<Longrightarrow> tp_qualifies I obs q b \<Longrightarrow> (\<forall>k\<in>{q..<b}. (proj v, k) \<in> ooov\<alpha>) \<Longrightarrow> S \<le> q"
  shows "\<not> (\<exists>q. (v,q,b) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs q b)"
proof
  assume "\<exists>q. (v,q,b) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs q b"
  then obtain q where sq: "(v,q,b) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta>" and tq: "tp_qualifies I obs q b" by blast
  from sq have qb: "q \<le> b" and run: "\<forall>k\<in>{q..<b}. (proj v, k) \<in> ooov\<alpha>" by (auto simp: SEQ_fut_def)
  have Sq: "S \<le> q" by (rule cmpl[OF qb tq run])
  have gp: "get_pseq Temporal.Future b [S ..< Suc b] = Range S b" by (rule get_pseq_upt_fut[OF Sb])
  have ov_emp: "qual_band_fut I obs b (get_pseq Temporal.Future b [S ..< Suc b]) = Empty"
    using cs by (auto simp: compute_sat_def Let_def split: if_splits)
  have "in_range q (qual_band_fut I obs b (get_pseq Temporal.Future b [S ..< Suc b]))"
    using qual_band_fut_in_range[OF wfobs] unfolding gp using qb Sq tq by (auto simp: in_range_def)
  thus False using ov_emp by (simp add: in_range_def)
qed

text \<open>A stored run \<open>[S ..< Suc b]\<close> of a parked witness is sound and reaches every time-point the
  witness can still qualify for.\<close>

definition run_bound_fut :: "('a list \<Rightarrow> 'b list) \<Rightarrow> \<I> \<Rightarrow> obs_seq \<Rightarrow> ('b list \<times> tp) set \<Rightarrow> 'a list \<Rightarrow> tp \<Rightarrow> tp \<Rightarrow> bool" where
  "run_bound_fut proj I obs ooov\<alpha> v b S \<longleftrightarrow> S \<le> b \<and> (\<forall>k\<in>{S..<b}. (proj v, k) \<in> ooov\<alpha>) \<and>
     (\<forall>q. q \<le> b \<longrightarrow> tp_qualifies I obs q b \<longrightarrow> (\<forall>k\<in>{q..<b}. (proj v, k) \<in> ooov\<alpha>) \<longrightarrow> S \<le> q)"

lemma split_passive_new_wf_upt_fut:
  assumes wfobs: "wf_obs_seq obs"
  shows "(\<forall>s\<in>set xs. (v, beta_tp s) \<in> ooov\<beta> \<and> run_bound_fut proj I obs ooov\<alpha> v (beta_tp s) (sequence s)) \<Longrightarrow>
         (\<forall>s\<in>set new. wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v s) \<Longrightarrow>
         (\<forall>s \<in> set (fst (snd (split_on_opt_time_passive Temporal.Future xs old new acc obs I))).
            wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v s)"
proof (induction xs arbitrary: old new acc)
  case Nil thus ?case by simp
next
  case (Cons s xs)
  from Cons.prems(1) have beta\<beta>: "(v, beta_tp s) \<in> ooov\<beta>"
    and rb: "run_bound_fut proj I obs ooov\<alpha> v (beta_tp s) (sequence s)" by auto
  from Cons.prems(1) have restinv: "\<forall>s'\<in>set xs. (v, beta_tp s') \<in> ooov\<beta>
            \<and> run_bound_fut proj I obs ooov\<alpha> v (beta_tp s') (sequence s')" by auto
  from rb have Sb: "sequence s \<le> beta_tp s"
    and run: "\<forall>k\<in>{sequence s..<beta_tp s}. (proj v, k) \<in> ooov\<alpha>"
    and cmpl: "\<And>q. q \<le> beta_tp s \<Longrightarrow> tp_qualifies I obs q (beta_tp s) \<Longrightarrow>
                 (\<forall>k\<in>{q..<beta_tp s}. (proj v, k) \<in> ooov\<alpha>) \<Longrightarrow> sequence s \<le> q"
    by (auto simp: run_bound_fut_def)
  obtain seq_sat out where cs: "compute_sat Temporal.Future (beta_tp s) I obs [sequence s ..< Suc (beta_tp s)] = (seq_sat, out)"
    by (cases "compute_sat Temporal.Future (beta_tp s) I obs [sequence s ..< Suc (beta_tp s)]") auto
  show ?case
  proof (cases seq_sat)
    case (Inr sat_val)
    have wfval: "wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v sat_val"
      by (rule compute_sat_Inr_wf_Sat_upt_fut[where proj=proj and v=v, OF cs[unfolded Inr] wfobs Sb run cmpl beta\<beta>])
    have new': "\<forall>s\<in>set (sat_val # new). wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v s"
      using wfval Cons.prems(2) by auto
    show ?thesis using Cons.IH[OF restinv new'] cs Inr by (simp add: Let_def del: upt_Suc)
  next
    case (Inl seq_val)
    show ?thesis using Cons.IH[OF restinv Cons.prems(2)] cs Inl by (simp add: Let_def del: upt_Suc)
  qed
qed

lemma fires_imp_active_upt_fut:
  assumes bj:  "(v, b) \<in> ooov\<beta>"
      and Sb:  "S \<le> b"
      and run: "\<forall>k\<in>{S..<b}. (proj v, k) \<in> ooov\<alpha>"
      and cs:  "compute_sat Temporal.Future b I obs [S ..< Suc b] = (Inr sat_val, ov)"
  shows "active_beta_fut proj ooov\<alpha> ooov\<beta> I obs v b"
proof -
  have gp: "get_pseq Temporal.Future b [S ..< Suc b] = Range S b" by (rule get_pseq_upt_fut[OF Sb])
  have ne: "qual_band_fut I obs b (get_pseq Temporal.Future b [S ..< Suc b]) \<noteq> Empty"
    using cs by (auto simp: compute_sat_def Let_def split: if_splits)
  then obtain lo hi where qb: "qual_band_fut I obs b (Ranges.Range S b) = Ranges.Range lo hi"
    unfolding gp by (cases "qual_band_fut I obs b (Ranges.Range S b)") auto
  let ?Q = "{i \<in> {S..b}. tp_qualifies I obs i b}"
  have fin: "finite ?Q" by auto
  have Qne: "?Q \<noteq> {}" and lo_eq: "lo = Min ?Q"
    using qb by (auto simp: qual_band_fut_def Let_def split: if_splits)
  have loQ: "lo \<in> ?Q" using lo_eq Min_in[OF fin Qne] by simp
  hence blo: "S \<le> lo" "lo \<le> b" and tq: "tp_qualifies I obs lo b" by auto
  have "(v, lo, b) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta>"
    unfolding SEQ_fut_def using blo bj run by auto
  thus ?thesis using tq by (auto simp: active_beta_fut_def)
qed


lemma split_passive_new_eok_fut:
  shows "(\<forall>s\<in>set new. sat_endpoints_ok Temporal.Future I obs s) \<Longrightarrow>
         (\<forall>s \<in> set (fst (snd (split_on_opt_time_passive Temporal.Future xs old new acc obs I))).
            sat_endpoints_ok Temporal.Future I obs s)"
proof (induction xs arbitrary: old new acc)
  case Nil thus ?case by simp
next
  case (Cons s xs)
  obtain seq_sat out where cs: "compute_sat Temporal.Future (beta_tp s) I obs [sequence s ..< Suc (beta_tp s)] = (seq_sat, out)"
    by (cases "compute_sat Temporal.Future (beta_tp s) I obs [sequence s ..< Suc (beta_tp s)]") auto
  show ?case
  proof (cases seq_sat)
    case (Inr sat_val)
    have eokval: "sat_endpoints_ok Temporal.Future I obs sat_val"
      by (rule compute_sat_Inr_endpoints_fut[OF cs[unfolded Inr]])
    have new': "\<forall>s\<in>set (sat_val # new). sat_endpoints_ok Temporal.Future I obs s" using eokval Cons.prems by auto
    show ?thesis using Cons.IH[OF new'] cs Inr by (simp add: Let_def case_prod_beta)
  next
    case (Inl seq_val)
    show ?thesis using Cons.IH[OF Cons.prems] cs Inl by (simp add: Let_def case_prod_beta)
  qed
qed

text \<open>A parked witness whose interval is met fires, provided its stored run reaches the qualifying
  verdict.\<close>

lemma active_beta_imp_fires_live_fut:
  assumes cov: "\<And>i'. (v, i', beta_tp s) \<in> SEQ_fut proj ooov\<alpha>' ooov\<beta> \<Longrightarrow> tp_qualifies I obs i' (beta_tp s) \<Longrightarrow>
                      sequence s \<le> i'"
      and act:  "active_beta_fut proj ooov\<alpha>' ooov\<beta> I obs v (beta_tp s)"
      and wfobs: "wf_obs_seq obs"
  shows "\<exists>sat_val ov. compute_sat Temporal.Future (beta_tp s) I obs [sequence s ..< Suc (beta_tp s)] = (Inr sat_val, ov)"
proof -
  let ?b = "beta_tp s"
  from act obtain i' where seqt: "(v, i', ?b) \<in> SEQ_fut proj ooov\<alpha>' ooov\<beta>"
    and inr': "tp_qualifies I obs i' ?b" by (auto simp: active_beta_fut_def)
  from seqt have bi': "i' \<le> ?b" by (auto simp: SEQ_fut_def)
  have i'seq: "sequence s \<le> i'" by (rule cov[OF seqt inr'])
  have bseq: "sequence s \<le> ?b" using bi' i'seq by simp
  have gp: "get_pseq Temporal.Future ?b [sequence s ..< Suc ?b] = Range (sequence s) ?b" by (rule get_pseq_upt_fut[OF bseq])
  have "in_range i' (qual_band_fut I obs ?b (get_pseq Temporal.Future ?b [sequence s ..< Suc ?b]))"
    unfolding gp using qual_band_fut_in_range[OF wfobs] inr' bi' i'seq by (auto simp: in_range_def)
  hence ne: "qual_band_fut I obs ?b (get_pseq Temporal.Future ?b [sequence s ..< Suc ?b]) \<noteq> Empty"
    by (cases "qual_band_fut I obs ?b (get_pseq Temporal.Future ?b [sequence s ..< Suc ?b])") (auto simp: in_range_def)
  thus ?thesis by (auto simp: compute_sat_def Let_def)
qed



lemma split_passive_new_set_fut:
  "set (fst (snd (split_on_opt_time_passive Temporal.Future xs old new acc obs I)))
   = set new \<union> {sv. \<exists>s\<in>set xs. \<exists>ov. compute_sat Temporal.Future (beta_tp s) I obs
                                       [sequence s ..< Suc (beta_tp s)] = (Inr sv, ov)}"
proof (induction xs arbitrary: old new acc)
  case Nil thus ?case by simp
next
  case (Cons s xs)
  obtain seq_sat out where cs: "compute_sat Temporal.Future (beta_tp s) I obs [sequence s ..< Suc (beta_tp s)] = (seq_sat, out)"
    by (cases "compute_sat Temporal.Future (beta_tp s) I obs [sequence s ..< Suc (beta_tp s)]") auto
  show ?case
  proof (cases seq_sat)
    case (Inl seq_val)
    have nofire: "{sv. \<exists>s'\<in>set (s # xs). \<exists>ov. compute_sat Temporal.Future (beta_tp s') I obs [sequence s' ..< Suc (beta_tp s')] = (Inr sv, ov)}
                = {sv. \<exists>s'\<in>set xs. \<exists>ov. compute_sat Temporal.Future (beta_tp s') I obs [sequence s' ..< Suc (beta_tp s')] = (Inr sv, ov)}"
      using cs Inl by auto
    show ?thesis using Cons.IH cs Inl nofire by (simp add: Let_def case_prod_beta)
  next
    case (Inr sat_val)
    have fire: "{sv. \<exists>s'\<in>set (s # xs). \<exists>ov. compute_sat Temporal.Future (beta_tp s') I obs [sequence s' ..< Suc (beta_tp s')] = (Inr sv, ov)}
              = insert sat_val {sv. \<exists>s'\<in>set xs. \<exists>ov. compute_sat Temporal.Future (beta_tp s') I obs [sequence s' ..< Suc (beta_tp s')] = (Inr sv, ov)}"
      using cs Inr by auto
    show ?thesis using Cons.IH cs Inr fire by (simp add: Let_def case_prod_beta)
  qed
qed


lemma split_passive_new_covers_fut:
  assumes "s \<in> set xs"
      and "compute_sat Temporal.Future (beta_tp s) I obs [sequence s ..< Suc (beta_tp s)] = (Inr sat_val, ov)"
  shows "sat_val \<in> set (fst (snd (split_on_opt_time_passive Temporal.Future xs old new acc obs I)))"
  using assms unfolding split_passive_new_set_fut by blast


lemma chain_merge_assoc_fut:
  "fst (chain_merge Temporal.Future (fst (chain_merge Temporal.Future sat xs a1)) ys a2)
   = fst (chain_merge Temporal.Future sat (xs @ ys) a3)"
  by (rule Sat.expand)
     (simp_all add: chain_merge_lowest_tp chain_merge_highest_tp chain_merge_seq_fut
                    chain_merge_lowest_out chain_merge_highest_out)

lemma nested_output_dom_fut:
  assumes wfe: "wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v e"
      and wfx: "wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v x"
      and lec: "lowest_tp e \<le> lowest_tp x"
      and hec: "highest_tp x \<le> highest_tp e"
  shows "lowest_out e \<le> lowest_out x \<and> highest_out x \<le> highest_out e"
proof -
  have eset: "{lowest_out e .. highest_out e} =
        {i. \<exists>j. (v, i, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> lowest_tp e \<le> j \<and> j \<le> highest_tp e
                \<and> tp_qualifies I obs i j}"
    using wfe by (simp add: wf_Sat_Future_unfold)
  have xset: "{lowest_out x .. highest_out x} =
        {i. \<exists>j. (v, i, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> lowest_tp x \<le> j \<and> j \<le> highest_tp x
                \<and> tp_qualifies I obs i j}"
    using wfx by (simp add: wf_Sat_Future_unfold)
  have sub: "{lowest_out x .. highest_out x} \<subseteq> {lowest_out e .. highest_out e}"
    unfolding eset xset using lec hec by force
  have ne: "lowest_out x \<le> highest_out x" using wfx by (simp add: wf_Sat_Future_unfold)
  have h1: "lowest_out x \<in> {lowest_out x .. highest_out x}" using ne by simp
  have h2: "highest_out x \<in> {lowest_out x .. highest_out x}" using ne by simp
  from subsetD[OF sub h1] subsetD[OF sub h2] show ?thesis by simp
qed

lemma wf_Sat_Future_seq_bump:
  assumes wf: "wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v s"
      and ge: "s' \<le> seq s"
      and reach: "\<forall>k\<in>{s' ..< lowest_tp s}. (proj v, k) \<in> ooov\<alpha>"
  shows "wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v (Sat (lowest_tp s) (highest_tp s) s' (lowest_out s) (highest_out s))"
proof -
  have W: "lowest_tp s \<le> highest_tp s" "lowest_out s \<le> highest_out s"
          "seq s \<le> highest_tp s" "lowest_out s \<le> lowest_tp s"
          "highest_out s \<le> highest_tp s" "seq s \<le> lowest_out s"
          "(v, lowest_tp s) \<in> ooov\<beta>" "(v, highest_tp s) \<in> ooov\<beta>"
          "{lowest_out s .. highest_out s} = {i. \<exists>j. (v, i, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s \<and> tp_qualifies I obs i j}"
          "region_subsumes_fut proj I obs ooov\<alpha> v s"
    using wf by (simp_all add: wf_Sat_Future_unfold)
  have b1: "s' \<le> highest_tp s" using W(3) ge by linarith
  have b2: "s' \<le> lowest_out s" using W(6) ge by linarith
  show ?thesis
    unfolding wf_Sat_Future_unfold Sat.sel
    using W b1 b2 reach by (simp add: region_subsumes_fut_def)
qed


lemma chain_cluster_wf_fut_desc:
  assumes wfobs: "wf_obs_seq obs"
  shows "cl \<noteq> [] \<Longrightarrow>
         (\<forall>x\<in>set cl. wf_Sat Temporal.Future proj I obs ooov\<alpha> B v x) \<Longrightarrow>
         sorted_wrt (\<lambda>a b. highest_tp b < lowest_tp a) cl \<Longrightarrow>
         (\<forall>i. 0 < i \<longrightarrow> i < length cl \<longrightarrow>
            (\<exists>j. j < i \<and> (is_connected Temporal.Future (cl!i) (cl!j) \<or> is_connected Temporal.Future (cl!j) (cl!i)))) \<Longrightarrow>
         wf_Sat Temporal.Future proj I obs ooov\<alpha> B v (fst (chain_merge Temporal.Future (hd cl) (tl cl) acc))"
proof (induction cl arbitrary: acc rule: rev_induct)
  case Nil thus ?case by simp
next
  case (snoc x xs)
  show ?case
  proof (cases "xs = []")
    case True
    have "wf_Sat Temporal.Future proj I obs ooov\<alpha> B v x" using snoc.prems(2) by simp
    thus ?thesis using True by simp
  next
    case False
    let ?cc = "fst (chain_merge Temporal.Future (hd xs) (tl xs) acc)"
    have xs_cons: "xs = hd xs # tl xs" using False by simp
    have hdfull: "hd (xs@[x]) = hd xs" using False by (cases xs) auto
    have wf_all: "\<forall>y\<in>set (xs @ [x]). wf_Sat Temporal.Future proj I obs ooov\<alpha> B v y" using snoc.prems(2) .
    have wf_x: "wf_Sat Temporal.Future proj I obs ooov\<alpha> B v x" using wf_all by simp
    have wf_xs: "\<forall>y\<in>set xs. wf_Sat Temporal.Future proj I obs ooov\<alpha> B v y" using wf_all by auto
    have srt_full: "sorted_wrt (\<lambda>a b. highest_tp b < lowest_tp a) (xs @ [x])" using snoc.prems(3) .
    have srt_xs: "sorted_wrt (\<lambda>a b. highest_tp b < lowest_tp a) xs" using srt_full by (simp add: sorted_wrt_append)
    have x_before: "\<forall>y\<in>set xs. highest_tp x < lowest_tp y" using srt_full by (auto simp: sorted_wrt_append)
    have bnd: "\<forall>y\<in>set (xs @ [x]). lowest_tp y \<le> highest_tp y \<and> seq y \<le> highest_tp y \<and> lowest_out y \<le> highest_out y"
      using wf_all by (auto simp: wf_Sat_Future_def wf_Sat_pre_def)
    have hd_after: "\<forall>e\<in>set (tl xs). highest_tp e < lowest_tp (hd xs)"
      using srt_xs xs_cons by (metis sorted_wrt.simps(2))
    have hd_bnd: "lowest_tp (hd xs) \<le> highest_tp (hd xs)" using bnd xs_cons by (metis list.set_intros(1) Un_iff set_append)
    have xbnd: "lowest_tp x \<le> highest_tp x" using bnd by simp
    (* hull-field facts for the merged prefix cc *)
    have cc_lt: "lowest_tp ?cc = fold min (map lowest_tp (tl xs)) (lowest_tp (hd xs))" by (rule chain_merge_lowest_tp)
    have cc_ht: "highest_tp ?cc = fold max (map highest_tp (tl xs)) (highest_tp (hd xs))" by (rule chain_merge_highest_tp)
    have ht_cc_le_hd: "highest_tp ?cc \<le> highest_tp (hd xs)"
      unfolding cc_ht fold_max_le_iff using hd_after hd_bnd by fastforce
    have ltp_x_le_cc: "lowest_tp x \<le> lowest_tp ?cc"
    proof -
      have a: "lowest_tp x \<le> lowest_tp (hd xs)"
        using x_before xs_cons xbnd by (metis list.set_intros(1) le_trans nless_le)
      have b: "\<forall>l\<in>set (map lowest_tp (tl xs)). lowest_tp x \<le> l"
      proof
        fix l assume "l \<in> set (map lowest_tp (tl xs))"
        then obtain e where e: "e \<in> set (tl xs)" "l = lowest_tp e" by auto
        hence "e \<in> set xs" using xs_cons by (metis list.set_intros(2))
        thus "lowest_tp x \<le> l" using x_before e(2) xbnd by (metis le_trans nless_le)
      qed
      show ?thesis unfolding cc_lt le_fold_min_iff using a b by blast
    qed
    have htx_le_cc: "highest_tp x \<le> highest_tp ?cc"
    proof -
      have "highest_tp x < lowest_tp (hd xs)" using x_before xs_cons by (metis list.set_intros(1))
      hence "highest_tp x \<le> highest_tp (hd xs)" using hd_bnd by linarith
      also have "highest_tp (hd xs) \<le> highest_tp ?cc"
        unfolding cc_ht using fold_max_ge_base[of "highest_tp (hd xs)" "map highest_tp (tl xs)"] by simp
      finally show ?thesis .
    qed
    (* IH for the prefix *)
    have conn_xs: "\<forall>i. 0 < i \<longrightarrow> i < length xs \<longrightarrow>
            (\<exists>j. j < i \<and> (is_connected Temporal.Future (xs!i) (xs!j) \<or> is_connected Temporal.Future (xs!j) (xs!i)))"
    proof (intro allI impI)
      fix i assume i0: "0 < i" and il: "i < length xs"
      hence "i < length (xs @ [x])" by simp
      from snoc.prems(4) i0 this obtain j where ji: "j < i"
          and jc: "is_connected Temporal.Future ((xs@[x])!i) ((xs@[x])!j) \<or> is_connected Temporal.Future ((xs@[x])!j) ((xs@[x])!i)" by blast
      have "(xs@[x])!i = xs!i" using il by (simp add: nth_append)
      moreover have "(xs@[x])!j = xs!j" using ji il by (simp add: nth_append)
      ultimately show "\<exists>j. j < i \<and> (is_connected Temporal.Future (xs!i) (xs!j) \<or> is_connected Temporal.Future (xs!j) (xs!i))"
        using ji jc by auto
    qed
    have cc_wf: "wf_Sat Temporal.Future proj I obs ooov\<alpha> B v ?cc"
      using snoc.IH[OF False wf_xs srt_xs conn_xs] .
    (* x connects to some cluster element y, hence to cc *)
    have x_conn: "\<exists>y\<in>set xs. is_connected Temporal.Future x y \<or> is_connected Temporal.Future y x"
    proof -
      have l0: "0 < length xs" using False by auto
      have ll: "length xs < length (xs@[x])" by simp
      from snoc.prems(4) l0 ll obtain j where jl: "j < length xs"
          and jc: "is_connected Temporal.Future ((xs@[x])!length xs) ((xs@[x])!j) \<or> is_connected Temporal.Future ((xs@[x])!j) ((xs@[x])!length xs)" by blast
      have "(xs@[x])!length xs = x" by (simp add: nth_append)
      moreover have "(xs@[x])!j = xs!j" using jl by (simp add: nth_append)
      ultimately have "is_connected Temporal.Future x (xs!j) \<or> is_connected Temporal.Future (xs!j) x" using jc by auto
      moreover have "xs!j \<in> set xs" using jl by auto
      ultimately show ?thesis by auto
    qed
    then obtain y where y_in: "y \<in> set xs" and y_conn: "is_connected Temporal.Future x y \<or> is_connected Temporal.Future y x" by auto
    have y_in': "y \<in> insert (hd xs) (set (tl xs))" using y_in xs_cons by (metis list.simps(15))
    from chain_merge_contains_fut[OF y_in']
    have CCy: "seq ?cc \<le> seq y" "lowest_out ?cc \<le> lowest_out y" "highest_out y \<le> highest_out ?cc" by auto
    have CCyht: "highest_tp y \<le> highest_tp ?cc"
    proof -
      from y_in' have "y = hd xs \<or> y \<in> set (tl xs)" by auto
      thus ?thesis
      proof
        assume "y = hd xs" thus ?thesis unfolding cc_ht using fold_max_ge_base[of "highest_tp (hd xs)" "map highest_tp (tl xs)"] by simp
      next
        assume "y \<in> set (tl xs)" thus ?thesis unfolding cc_ht using fold_max_ge_elem[of y "tl xs" highest_tp "highest_tp (hd xs)"] by simp
      qed
    qed
    have y_bnd: "seq y \<le> highest_tp y" "lowest_out y \<le> highest_out y" using y_in wf_xs by (auto simp: wf_Sat_Future_def wf_Sat_pre_def)
    have cc_conn: "is_connected Temporal.Future ?cc x \<or> is_connected Temporal.Future x ?cc"
      using y_conn
    proof
      assume "is_connected Temporal.Future x y"
      from is_connected_mono_snd_fut[OF this y_bnd(1) y_bnd(2) CCy(1) CCyht CCy(2) CCy(3)] show ?thesis by simp
    next
      assume "is_connected Temporal.Future y x"
      from is_connected_mono_fut[OF this y_bnd(1) y_bnd(2) CCy(1) CCyht CCy(2) CCy(3)] show ?thesis by simp
    qed
    have wf_step: "wf_Sat Temporal.Future proj I obs ooov\<alpha> B v (fst (chain_merge Temporal.Future ?cc [x] acc))"
      by (rule chain_merge_wf_fut[OF cc_wf _ _ wfobs]) (use wf_x cc_conn in auto)
    have goal_eq: "fst (chain_merge Temporal.Future (hd (xs@[x])) (tl (xs@[x])) acc)
                 = fst (chain_merge Temporal.Future ?cc [x] acc)"
    proof -
      have "tl (xs @ [x]) = tl xs @ [x]" using False by (cases xs) auto
      hence "fst (chain_merge Temporal.Future (hd (xs@[x])) (tl (xs@[x])) acc)
           = fst (chain_merge Temporal.Future (hd xs) (tl xs @ [x]) acc)" using False by simp
      also have "... = fst (chain_merge Temporal.Future ?cc [x] acc)"
        using chain_merge_assoc_fut[of "hd xs" "tl xs" acc "[x]" acc acc] by simp
      finally show ?thesis .
    qed
    show ?thesis using wf_step goal_eq by simp
  qed
qed


lemma convex_sorted_imp_index_connected_fut:
  assumes wfobs: "wf_obs_seq obs"
      and sorted: "sorted_wrt (\<lambda>a b. highest_tp b < lowest_tp a) cl"
      and wfeok: "\<forall>x\<in>set cl. wf_Sat Temporal.Future proj I obs ooov\<alpha> B v x \<and> sat_endpoints_ok Temporal.Future I obs x"
      and conv: "output_convex (set cl)"
  shows "\<forall>i. 0 < i \<longrightarrow> i < length cl \<longrightarrow> (\<exists>j. j < i \<and> (is_connected Temporal.Future (cl!i) (cl!j) \<or> is_connected Temporal.Future (cl!j) (cl!i)))"
proof (intro allI impI)
  fix i assume i0: "0 < i" and ilen: "i < length cl"
  have ho_mono: "\<And>j k. j \<le> k \<Longrightarrow> k < length cl \<Longrightarrow> highest_out (cl!k) \<le> highest_out (cl!j)"
  proof -
    fix j k assume jk: "j \<le> k" and k: "k < length cl"
    have jl: "j < length cl" using jk k by linarith
    show "highest_out (cl!k) \<le> highest_out (cl!j)"
    proof (cases "j = k")
      case True thus ?thesis by simp
    next
      case False hence jk': "j < k" using jk by simp
      have a1: "highest_tp (cl!k) < lowest_tp (cl!j)" using sorted_wrt_nth_less[OF sorted jk' k] by simp
      have a2: "lowest_tp (cl!j) \<le> highest_tp (cl!j)" using wfeok jl by (auto simp: wf_Sat_Future_unfold)
      have htle: "highest_tp (cl!k) \<le> highest_tp (cl!j)" using a1 a2 by linarith
      have ej: "sat_endpoints_ok Temporal.Future I obs (cl!j)" using wfeok jl by simp
      have ek: "sat_endpoints_ok Temporal.Future I obs (cl!k)" using wfeok k by simp
      show ?thesis by (rule eok_highest_out_mono_fut[OF wfobs ek ej htle])
    qed
  qed
  have iin: "cl!i \<in> set cl" using ilen by simp
  have i0len: "0 < length cl" using ilen i0 by linarith
  have wii: "wf_Sat Temporal.Future proj I obs ooov\<alpha> B v (cl!i)" using wfeok iin by simp
  have loi_hoi: "lowest_out (cl!i) \<le> highest_out (cl!i)" using wii by (auto simp: wf_Sat_Future_unfold)
  have maxge: "highest_out (cl!i) \<le> Max (highest_out`set cl)" using iin by (simp)
  show "\<exists>j. j < i \<and> (is_connected Temporal.Future (cl!i) (cl!j) \<or> is_connected Temporal.Future (cl!j) (cl!i))"
  proof (cases "Max (highest_out`set cl) = highest_out (cl!i)")
    case True
    have "highest_out (cl!i) \<le> highest_out (cl!0)" using ho_mono[of 0 i] i0 ilen by simp
    moreover have "highest_out (cl!0) \<le> Max (highest_out`set cl)" using i0len by (simp)
    ultimately have ho0: "highest_out (cl!0) = highest_out (cl!i)" using True by simp
    have w0: "wf_Sat Temporal.Future proj I obs ooov\<alpha> B v (cl!0)" using wfeok i0len by simp
    have w0lh: "lowest_out (cl!0) \<le> highest_out (cl!0)" using w0 by (auto simp: wf_Sat_Future_unfold)
    have "is_connected Temporal.Future (cl!i) (cl!0) \<or> is_connected Temporal.Future (cl!0) (cl!i)"
      using is_connected_eq_output_overlap[OF wii w0] ho0 loi_hoi w0lh by simp
    thus ?thesis using i0 by blast
  next
    case False
    hence hoi_lt: "highest_out (cl!i) < Max (highest_out`set cl)" using maxge by simp
    have pge: "highest_out (cl!i) + 1 \<le> Max (highest_out`set cl)" using hoi_lt by simp
    have ple: "Min (lowest_out`set cl) \<le> highest_out (cl!i) + 1"
    proof -
      have "Min (lowest_out`set cl) \<le> lowest_out (cl!i)" using iin by (simp)
      also have "\<dots> \<le> highest_out (cl!i) + 1" using loi_hoi by simp
      finally show ?thesis .
    qed
    from conv[unfolded output_convex_def, rule_format, OF ple pge]
    obtain e where e: "e \<in> set cl" and elo: "lowest_out e \<le> highest_out (cl!i) + 1"
                and eho: "highest_out (cl!i) + 1 \<le> highest_out e" by blast
    have ehoi: "highest_out (cl!i) < highest_out e" using eho by simp
    from e obtain j where j: "j < length cl" and clj: "cl!j = e" by (metis in_set_conv_nth)
    have jlti: "j < i"
    proof (rule ccontr)
      assume "\<not> j < i" hence "i \<le> j" by simp
      hence "highest_out (cl!j) \<le> highest_out (cl!i)" using ho_mono[of i j] j by simp
      thus False using ehoi clj by simp
    qed
    have we: "wf_Sat Temporal.Future proj I obs ooov\<alpha> B v e" using wfeok e by simp
    have c_lo: "lowest_out (cl!i) \<le> highest_out e" using loi_hoi ehoi by linarith
    have c_hi: "lowest_out e \<le> highest_out (cl!i) + 1" using elo by simp
    have "is_connected Temporal.Future (cl!i) e"
      using is_connected_eq_output_overlap[OF wii we] c_lo c_hi by simp
    hence "is_connected Temporal.Future (cl!i) (cl!j)" using clj by simp
    thus ?thesis using jlti by blast
  qed
qed


lemma cl_inv_cluster_set_merge_wf_fut:
  assumes wfobs: "wf_obs_seq obs"
      and fin: "finite S" and ne: "S \<noteq> {}"
      and conv: "output_convex S"
      and wfeok: "\<forall>x\<in>S. wf_Sat Temporal.Future proj I obs ooov\<alpha> B v x \<and> sat_endpoints_ok Temporal.Future I obs x"
      and tpdisj: "\<forall>a\<in>S. \<forall>b\<in>S. a \<noteq> b \<longrightarrow> highest_tp a < lowest_tp b \<or> highest_tp b < lowest_tp a"
  shows "wf_Sat Temporal.Future proj I obs ooov\<alpha> B v (set_merge Temporal.Future S)"
proof -
  have bnd: "\<forall>a\<in>S. lowest_tp a \<le> highest_tp a" using wfeok by (auto simp: wf_Sat_Future_unfold)
  obtain cl0 where setcl: "set cl0 = S" and distcl: "distinct cl0"
    and srt: "sorted_wrt (\<lambda>a b. highest_tp a < lowest_tp b) cl0"
    using tpdisj_finite_sorted_list[OF fin tpdisj bnd] by blast
  define cl where "cl = rev cl0"
  have setcl': "set cl = S" using setcl by (simp add: cl_def)
  have clne: "cl \<noteq> []" using setcl' ne by auto
  have srt_desc: "sorted_wrt (\<lambda>a b. highest_tp b < lowest_tp a) cl"
    unfolding cl_def using srt by (simp add: sorted_wrt_rev)
  have wfeok_cl: "\<forall>x\<in>set cl. wf_Sat Temporal.Future proj I obs ooov\<alpha> B v x \<and> sat_endpoints_ok Temporal.Future I obs x"
    using wfeok setcl' by simp
  have wf_cl: "\<forall>x\<in>set cl. wf_Sat Temporal.Future proj I obs ooov\<alpha> B v x" using wfeok_cl by simp
  have conv_cl: "output_convex (set cl)" using conv setcl' by simp
  have idx: "\<forall>i. 0 < i \<longrightarrow> i < length cl \<longrightarrow> (\<exists>j. j < i \<and> (is_connected Temporal.Future (cl!i) (cl!j) \<or> is_connected Temporal.Future (cl!j) (cl!i)))"
    by (rule convex_sorted_imp_index_connected_fut[OF wfobs srt_desc wfeok_cl conv_cl])
  have hdin: "hd cl \<in> S" using clne setcl' by (metis hd_in_set)
  have lastin: "last cl \<in> S" using clne setcl' by (metis last_in_set)
  have w: "wf_Sat Temporal.Future proj I obs ooov\<alpha> B v (fst (chain_merge Temporal.Future (hd cl) (tl cl) []))"
    by (rule chain_cluster_wf_fut_desc[OF wfobs clne wf_cl srt_desc idx])
  have eq: "fst (chain_merge Temporal.Future (hd cl) (tl cl) []) = set_merge Temporal.Future S"
    using clne setcl' by (metis chain_merge_eq_set_merge list.exhaust_sel)
  show ?thesis using w eq by simp
qed


lemma set_merge_fut_wf_general:
  assumes wfobs: "wf_obs_seq obs"
  shows "finite S \<Longrightarrow> S \<noteq> {} \<Longrightarrow> output_convex S \<Longrightarrow>
         (\<forall>x\<in>S. wf_Sat Temporal.Future proj I obs ooov\<alpha> B v x \<and> sat_endpoints_ok Temporal.Future I obs x) \<Longrightarrow>
         (\<forall>a\<in>S. \<forall>b\<in>S. highest_tp a < lowest_tp b \<or> highest_tp b < lowest_tp a
              \<or> (lowest_tp a \<le> lowest_tp b \<and> highest_tp b \<le> highest_tp a)
              \<or> (lowest_tp b \<le> lowest_tp a \<and> highest_tp a \<le> highest_tp b)) \<Longrightarrow>
         wf_Sat Temporal.Future proj I obs ooov\<alpha> B v (set_merge Temporal.Future S)"
proof (induct S rule: measure_induct_rule[where f = card])
  case (less S)
  note fin = less.prems(1) and ne = less.prems(2) and conv = less.prems(3)
   and wfeok = less.prems(4) and nopart = less.prems(5)
  show ?case
  proof (cases "\<exists>x\<in>S. \<exists>e\<in>S. e \<noteq> x \<and> lowest_tp e \<le> lowest_tp x \<and> highest_tp x \<le> highest_tp e")
    case False
    have tpdisj: "\<forall>a\<in>S. \<forall>b\<in>S. a \<noteq> b \<longrightarrow> highest_tp a < lowest_tp b \<or> highest_tp b < lowest_tp a"
    proof (intro ballI impI)
      fix a b assume a: "a\<in>S" and b: "b\<in>S" and ab: "a\<noteq>b"
      have n1: "\<not>(lowest_tp a \<le> lowest_tp b \<and> highest_tp b \<le> highest_tp a)" using False a b ab by blast
      have n2: "\<not>(lowest_tp b \<le> lowest_tp a \<and> highest_tp a \<le> highest_tp b)" using False a b ab by auto
      from nopart a b have "highest_tp a < lowest_tp b \<or> highest_tp b < lowest_tp a
              \<or> (lowest_tp a \<le> lowest_tp b \<and> highest_tp b \<le> highest_tp a)
              \<or> (lowest_tp b \<le> lowest_tp a \<and> highest_tp a \<le> highest_tp b)" by blast
      thus "highest_tp a < lowest_tp b \<or> highest_tp b < lowest_tp a" using n1 n2 by blast
    qed
    show ?thesis by (rule cl_inv_cluster_set_merge_wf_fut[OF wfobs fin ne conv wfeok tpdisj])
  next
    case True
    then obtain x e where xS: "x\<in>S" and eS: "e\<in>S" and ex: "e\<noteq>x"
      and lec: "lowest_tp e \<le> lowest_tp x" and hec: "highest_tp x \<le> highest_tp e" by blast
    define S' where "S' = S - {x}"
    have eS': "e \<in> S'" using eS ex by (simp add: S'_def)
    have ne': "S' \<noteq> {}" using eS' by auto
    have fin': "finite S'" using fin by (simp add: S'_def)
    have cardlt: "card S' < card S" using card_Diff1_less[OF fin xS] by (simp add: S'_def)
    have Sins: "S = insert x S'" using xS by (auto simp: S'_def)
    have wfx: "wf_Sat Temporal.Future proj I obs ooov\<alpha> B v x" using wfeok xS by blast
    have wfe: "wf_Sat Temporal.Future proj I obs ooov\<alpha> B v e" using wfeok eS by blast
    have dom: "lowest_out e \<le> lowest_out x \<and> highest_out x \<le> highest_out e"
      by (rule nested_output_dom_fut[OF wfe wfx lec hec])
    have wfeok': "\<forall>y\<in>S'. wf_Sat Temporal.Future proj I obs ooov\<alpha> B v y \<and> sat_endpoints_ok Temporal.Future I obs y"
      using wfeok by (simp add: S'_def)
    have nopart': "\<forall>a\<in>S'. \<forall>b\<in>S'. highest_tp a < lowest_tp b \<or> highest_tp b < lowest_tp a
              \<or> (lowest_tp a \<le> lowest_tp b \<and> highest_tp b \<le> highest_tp a)
              \<or> (lowest_tp b \<le> lowest_tp a \<and> highest_tp a \<le> highest_tp b)"
      using nopart by (simp add: S'_def)
    have dlo: "lowest_out e \<le> lowest_out x" and dho: "highest_out x \<le> highest_out e" using dom by auto
    have blt: "Min (lowest_tp ` S) = Min (lowest_tp ` S')"
    proof -
      have "Min (lowest_tp ` S') \<le> lowest_tp x"
        using eS' fin' lec by (meson Min_le finite_imageI imageI le_trans)
      thus ?thesis using Sins fin' ne' by simp
    qed
    have bht: "Max (highest_tp ` S) = Max (highest_tp ` S')"
    proof -
      have "highest_tp x \<le> Max (highest_tp ` S')"
        using eS' fin' hec by (meson Max_ge finite_imageI imageI le_trans)
      thus ?thesis using Sins fin' ne' by simp
    qed
    have blo: "Min (lowest_out ` S) = Min (lowest_out ` S')"
    proof -
      have "Min (lowest_out ` S') \<le> lowest_out x"
        using eS' fin' dlo by (meson Min_le finite_imageI imageI le_trans)
      thus ?thesis using Sins fin' ne' by simp
    qed
    have bho: "Max (highest_out ` S) = Max (highest_out ` S')"
    proof -
      have "highest_out x \<le> Max (highest_out ` S')"
        using eS' fin' dho by (meson Max_ge finite_imageI imageI le_trans)
      thus ?thesis using Sins fin' ne' by simp
    qed
    have conv': "output_convex S'"
      unfolding output_convex_def
    proof (intro allI impI)
      fix p assume p1: "Min (lowest_out ` S') \<le> p" and p2: "p \<le> Max (highest_out ` S')"
      have a: "Min (lowest_out ` S) \<le> p" using p1 blo by simp
      have b: "p \<le> Max (highest_out ` S)" using p2 bho by simp
      have "\<exists>e0\<in>S. lowest_out e0 \<le> p \<and> p \<le> highest_out e0"
        using conv a b by (auto simp: output_convex_def)
      then obtain e0 where e0S: "e0\<in>S" and e0p: "lowest_out e0 \<le> p \<and> p \<le> highest_out e0" by blast
      show "\<exists>e0\<in>S'. lowest_out e0 \<le> p \<and> p \<le> highest_out e0"
      proof (cases "e0 = x")
        case True
        have "lowest_out e \<le> p \<and> p \<le> highest_out e" using e0p dlo dho True by auto
        thus ?thesis using eS' by blast
      next
        case False thus ?thesis using e0S e0p by (auto simp: S'_def)
      qed
    qed
    have IH: "wf_Sat Temporal.Future proj I obs ooov\<alpha> B v (set_merge Temporal.Future S')"
      by (rule less.hyps[OF cardlt fin' ne' conv' wfeok' nopart'])
    have ge: "Min (seq ` S) \<le> seq (set_merge Temporal.Future S')"
    proof -
      have "seq ` S = insert (seq x) (seq ` S')" using Sins by simp
      hence "Min (seq ` S) = min (seq x) (Min (seq ` S'))" using fin' ne' by simp
      thus ?thesis by (simp add: set_merge_Future_def min.coboundedI2)
    qed
    have reach: "\<forall>k\<in>{Min (seq ` S) ..< lowest_tp (set_merge Temporal.Future S')}. (proj v, k) \<in> ooov\<alpha>"
    proof
      fix k assume kin: "k \<in> {Min (seq ` S) ..< lowest_tp (set_merge Temporal.Future S')}"
      have minin: "Min (seq ` S) \<in> seq ` S" using fin ne by (intro Min_in finite_imageI) auto
      then obtain es where esS: "es \<in> S" and esseq: "seq es = Min (seq ` S)" by auto
      have wfes: "wf_Sat Temporal.Future proj I obs ooov\<alpha> B v es" using wfeok esS by blast
      have ltes: "Min (lowest_tp ` S) \<le> lowest_tp es" using esS fin by (meson Min_le finite_imageI imageI)
      have ltm: "lowest_tp (set_merge Temporal.Future S') = Min (lowest_tp ` S)" using blt by (simp add: set_merge_Future_def)
      have R: "\<forall>i\<in>{seq es ..< lowest_tp es}. (proj v, i) \<in> ooov\<alpha>" using wfes by (simp add: wf_Sat_Future_unfold)
      have "k \<in> {seq es ..< lowest_tp es}" using kin esseq ltes ltm by auto
      thus "(proj v, k) \<in> ooov\<alpha>" using R by blast
    qed
    have seqbump: "wf_Sat Temporal.Future proj I obs ooov\<alpha> B v
        (Sat (lowest_tp (set_merge Temporal.Future S')) (highest_tp (set_merge Temporal.Future S')) (Min (seq ` S))
             (lowest_out (set_merge Temporal.Future S')) (highest_out (set_merge Temporal.Future S')))"
      by (rule wf_Sat_Future_seq_bump[OF IH ge reach])
    have eqmerge: "set_merge Temporal.Future S = Sat (lowest_tp (set_merge Temporal.Future S')) (highest_tp (set_merge Temporal.Future S')) (Min (seq ` S))
             (lowest_out (set_merge Temporal.Future S')) (highest_out (set_merge Temporal.Future S'))"
      using blt bht blo bho by (simp add: set_merge_Future_def set_merge_sel)
    show ?thesis using seqbump eqmerge by simp
  qed
qed


lemma set_merge_fut_eok_general:
  assumes wfobs: "wf_obs_seq obs"
      and fin: "finite S" and ne: "S \<noteq> {}"
      and cc_wf: "wf_Sat Temporal.Future proj I obs ooov\<alpha> B v (set_merge Temporal.Future S)"
      and eok: "\<forall>x\<in>S. sat_endpoints_ok Temporal.Future I obs x"
  shows "sat_endpoints_ok Temporal.Future I obs (set_merge Temporal.Future S)"
proof -
  obtain cl where setcl: "set cl = S" and distcl: "distinct cl"
    using fin finite_distinct_list by blast
  have clne: "cl \<noteq> []" using setcl ne by auto
  have eq: "fst (chain_merge Temporal.Future (hd cl) (tl cl) []) = set_merge Temporal.Future S"
    using clne setcl by (metis chain_merge_eq_set_merge list.exhaust_sel)
  have cc_wf': "wf_Sat Temporal.Future proj I obs ooov\<alpha> B v (fst (chain_merge Temporal.Future (hd cl) (tl cl) []))"
    using cc_wf eq by simp
  have eok_cl: "\<forall>e\<in>insert (hd cl) (set (tl cl)). sat_endpoints_ok Temporal.Future I obs e"
  proof -
    have "insert (hd cl) (set (tl cl)) = set cl" using clne by (metis list.exhaust_sel list.simps(15))
    thus ?thesis using eok setcl by auto
  qed
  have "sat_endpoints_ok Temporal.Future I obs (fst (chain_merge Temporal.Future (hd cl) (tl cl) []))"
    by (rule chain_merge_endpoints_fut[OF wfobs cc_wf' eok_cl])
  thus ?thesis using eq by simp
qed


lemma cl_inv_endpoint_active_wf_gen_fut:
  assumes wfobs: "wf_obs_seq obs"
      and inv: "cl_inv Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v Css"
      and nopart_pts: "\<forall>a\<in>\<Union> (set Css). \<forall>b\<in>\<Union> (set Css). highest_tp a < lowest_tp b \<or> highest_tp b < lowest_tp a
              \<or> (lowest_tp a \<le> lowest_tp b \<and> highest_tp b \<le> highest_tp a)
              \<or> (lowest_tp b \<le> lowest_tp a \<and> highest_tp a \<le> highest_tp b)"
  shows "(\<forall>s\<in>set (map (set_merge Temporal.Future) Css). wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v s)
       \<and> sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (map (set_merge Temporal.Future) Css)
       \<and> \<not> overlap (map (set_merge Temporal.Future) Css) Temporal.Future
       \<and> (\<forall>s\<in>set (map (set_merge Temporal.Future) Css). sat_endpoints_ok Temporal.Future I obs s)"
proof -
  have CV: "\<forall>S\<in>set Css. finite S \<and> S \<noteq> {} \<and> output_convex S
              \<and> (\<forall>x\<in>S. wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v x \<and> sat_endpoints_ok Temporal.Future I obs x)"
    using inv by (simp add: cl_inv_Future_def)
  have perS: "\<And>S. S \<in> set Css \<Longrightarrow> wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v (set_merge Temporal.Future S)
                                \<and> sat_endpoints_ok Temporal.Future I obs (set_merge Temporal.Future S)"
  proof -
    fix S assume S: "S \<in> set Css"
    have fin: "finite S" and ne: "S \<noteq> {}" and conv: "output_convex S"
      and we: "\<forall>x\<in>S. wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v x \<and> sat_endpoints_ok Temporal.Future I obs x"
      using CV S by auto
    have Ssub: "S \<subseteq> \<Union> (set Css)" using S by auto
    have np: "\<forall>a\<in>S. \<forall>b\<in>S. highest_tp a < lowest_tp b \<or> highest_tp b < lowest_tp a
              \<or> (lowest_tp a \<le> lowest_tp b \<and> highest_tp b \<le> highest_tp a)
              \<or> (lowest_tp b \<le> lowest_tp a \<and> highest_tp a \<le> highest_tp b)"
      using nopart_pts Ssub by blast
    have wfm: "wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v (set_merge Temporal.Future S)"
      by (rule set_merge_fut_wf_general[OF wfobs fin ne conv we np])
    have eokS: "\<forall>x\<in>S. sat_endpoints_ok Temporal.Future I obs x" using we by simp
    have "sat_endpoints_ok Temporal.Future I obs (set_merge Temporal.Future S)"
      by (rule set_merge_fut_eok_general[OF wfobs fin ne wfm eokS])
    with wfm show "wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v (set_merge Temporal.Future S) \<and> sat_endpoints_ok Temporal.Future I obs (set_merge Temporal.Future S)" ..
  qed
  have C1: "\<forall>s\<in>set (map (set_merge Temporal.Future) Css). wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v s" using perS by auto
  have C6: "\<forall>s\<in>set (map (set_merge Temporal.Future) Css). sat_endpoints_ok Temporal.Future I obs s" using perS by auto
  have C2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (map (set_merge Temporal.Future) Css)" using cl_inv_imp_sorted[OF inv] by (simp add: sorted_wrt_map set_merge_sel set_merge_sel)
  have C4: "\<not> overlap (map (set_merge Temporal.Future) Css) Temporal.Future" by (rule cl_inv_imp_noverlap[OF inv])
  show ?thesis using C1 C2 C4 C6 by blast
qed



lemma fold_preserves_active_wf_fut:
  assumes wfobs: "wf_obs_seq obs"
      and kc1: "\<forall>a\<in>set kept. wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v a"
      and kc2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) kept"
      and kc4: "\<not> overlap kept Temporal.Future"
      and kc6: "\<forall>a\<in>set kept. sat_endpoints_ok Temporal.Future I obs a"
      and uwf: "\<forall>x\<in>set updates. wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v x \<and> sat_endpoints_ok Temporal.Future I obs x"
      and nopart: "\<forall>a\<in>set kept \<union> set updates. \<forall>b\<in>set kept \<union> set updates.
                     highest_tp a < lowest_tp b \<or> highest_tp b < lowest_tp a
                   \<or> (lowest_tp a \<le> lowest_tp b \<and> highest_tp b \<le> highest_tp a)
                   \<or> (lowest_tp b \<le> lowest_tp a \<and> highest_tp a \<le> highest_tp b)"
  shows "(\<forall>s\<in>set (fst (apply_updates_list Temporal.Future kept updates [])). wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v s)
       \<and> sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (fst (apply_updates_list Temporal.Future kept updates []))
       \<and> \<not> overlap (fst (apply_updates_list Temporal.Future kept updates [])) Temporal.Future
       \<and> (\<forall>s\<in>set (fst (apply_updates_list Temporal.Future kept updates [])). sat_endpoints_ok Temporal.Future I obs s)"
proof -
  have inv0: "cl_inv Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v (map (\<lambda>a. {a}) kept)"
    by (rule cl_inv_singletons[OF wfobs kc1 kc2 kc4 kc6])
  obtain Css' where F: "foldl (\<lambda>A x. fst (insert_into_active_inner Temporal.Future A x False)) (map (set_merge Temporal.Future) (map (\<lambda>a. {a}) kept)) updates = map (set_merge Temporal.Future) Css'"
    and inv': "cl_inv Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v Css'" and un': "\<Union> (set Css') = \<Union> (set (map (\<lambda>a. {a}) kept)) \<union> set updates"
    using cluster_fold[OF wfobs inv0 uwf] by blast
  have msingle: "map (set_merge Temporal.Future) (map (\<lambda>a. {a}) kept) = kept" by (simp add: set_merge_singleton comp_def)
  have un'': "\<Union> (set Css') = set kept \<union> set updates" using un' by auto
  have npp: "\<forall>a\<in>\<Union> (set Css'). \<forall>b\<in>\<Union> (set Css').
              highest_tp a < lowest_tp b \<or> highest_tp b < lowest_tp a
            \<or> (lowest_tp a \<le> lowest_tp b \<and> highest_tp b \<le> highest_tp a)
            \<or> (lowest_tp b \<le> lowest_tp a \<and> highest_tp a \<le> highest_tp b)"
    using nopart un'' by simp
  have endpt: "(\<forall>s\<in>set (map (set_merge Temporal.Future) Css'). wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v s)
       \<and> sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (map (set_merge Temporal.Future) Css')
       \<and> \<not> overlap (map (set_merge Temporal.Future) Css') Temporal.Future
       \<and> (\<forall>s\<in>set (map (set_merge Temporal.Future) Css'). sat_endpoints_ok Temporal.Future I obs s)"
    by (rule cl_inv_endpoint_active_wf_gen_fut[OF wfobs inv' npp])
  have bridge: "fst (apply_updates_list Temporal.Future kept updates []) = map (set_merge Temporal.Future) Css'"
    using F msingle by (simp add: apply_updates_list_fst)
  show ?thesis using endpt bridge by simp
qed

lemma split_passive_new_points_fut:
  assumes "\<forall>t\<in>set new. lowest_tp t = highest_tp t"
  shows "\<forall>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Future xs old new acc obs I))). lowest_tp s = highest_tp s"
proof
  fix s assume "s \<in> set (fst (snd (split_on_opt_time_passive Temporal.Future xs old new acc obs I)))"
  hence "s \<in> set new \<or> (\<exists>s0\<in>set xs. \<exists>ov. compute_sat Temporal.Future (beta_tp s0) I obs [sequence s0 ..< Suc (beta_tp s0)] = (Inr s, ov))"
    unfolding split_passive_new_set_fut by blast
  thus "lowest_tp s = highest_tp s"
  proof
    assume "s \<in> set new" thus ?thesis using assms by blast
  next
    assume "\<exists>s0\<in>set xs. \<exists>ov. compute_sat Temporal.Future (beta_tp s0) I obs [sequence s0 ..< Suc (beta_tp s0)] = (Inr s, ov)"
    then obtain s0 ov where cs: "compute_sat Temporal.Future (beta_tp s0) I obs [sequence s0 ..< Suc (beta_tp s0)] = (Inr s, ov)" by blast
    from compute_sat_Inr_shape_fut[OF cs] show ?thesis by simp
  qed
qed


lemma fires_imp_active_fut:
  assumes inv':  "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>' \<and> LA k}"
      and bj:    "(v, beta_tp s) \<in> ooov\<beta>"
      and seqr:  "sequence s = low (get_pseq Temporal.Future (beta_tp s) pseq')"
      and cs:    "compute_sat Temporal.Future (beta_tp s) I obs [sequence s ..< Suc (beta_tp s)] = (Inr sat_val, ov)"
  shows "active_beta_fut proj ooov\<alpha>' ooov\<beta> I obs v (beta_tp s)"
proof -
  let ?b = "beta_tp s"
  have bseq: "sequence s \<le> ?b" using seqr low_get_pseq_Future_le[of ?b pseq'] by simp
  have gp: "get_pseq Temporal.Future ?b [sequence s ..< Suc ?b] = Range (sequence s) ?b" by (rule get_pseq_upt_fut[OF bseq])
  have ne: "qual_band_fut I obs ?b (get_pseq Temporal.Future ?b [sequence s ..< Suc ?b]) \<noteq> Empty"
    using cs by (auto simp: compute_sat_def Let_def split: if_splits)
  then obtain lo hi where qb: "qual_band_fut I obs ?b (Ranges.Range (sequence s) ?b) = Ranges.Range lo hi"
    unfolding gp by (cases "qual_band_fut I obs ?b (Ranges.Range (sequence s) ?b)") auto
  let ?Q = "{i \<in> {sequence s..?b}. tp_qualifies I obs i ?b}"
  have fin: "finite ?Q" by auto
  have Qne: "?Q \<noteq> {}" and lo_eq: "lo = Min ?Q"
    using qb by (auto simp: qual_band_fut_def Let_def split: if_splits)
  have loQ: "lo \<in> ?Q" using lo_eq Min_in[OF fin Qne] by simp
  hence blo: "sequence s \<le> lo" "lo \<le> ?b" and tq: "tp_qualifies I obs lo ?b" by auto
  have run: "\<forall>m\<in>{lo..<?b}. (proj v, m) \<in> ooov\<alpha>'"
  proof
    fix m assume "m \<in> {lo..<?b}"
    hence km: "lo \<le> m" "m < ?b" by auto
    have lf: "low (get_pseq Temporal.Future ?b pseq') \<le> m" using km(1) blo(1) seqr by linarith
    show "(proj v, m) \<in> ooov\<alpha>'" by (rule get_pseq_run_alpha_fut[where proj=proj and v=v, OF inv' km(2) lf])
  qed
  have "(v, lo, ?b) \<in> SEQ_fut proj ooov\<alpha>' ooov\<beta>"
    unfolding SEQ_fut_def using blo(2) bj run by auto
  thus ?thesis using tq by (auto simp: active_beta_fut_def)
qed


lemma merge_sat_into_active_run_covered_fut:
  assumes a: "\<forall>k\<in>{highest_out sat ..< highest_tp sat}. (proj v, k) \<in> ooov\<alpha>"
      and b: "\<forall>s\<in>set sats. \<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> ooov\<alpha>"
  shows "\<forall>s\<in>set (fst (merge_sat_into_active mode sat connects sats)). \<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> ooov\<alpha>"
proof -
  let ?pre  = "map snd (takeWhile (\<lambda>(b,s). \<not>b) (zip connects sats))"
  let ?mid  = "map snd (takeWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip connects sats)))"
  let ?post = "map snd (dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip connects sats)))"
  have meq: "fst (merge_sat_into_active mode sat connects sats) = ?pre @ [fst (chain_merge mode sat ?mid [])] @ ?post"
    by (simp add: merge_sat_into_active_def Let_def split: prod.split)
  have pre_sub: "set ?pre \<subseteq> set sats"
  proof
    fix x assume "x \<in> set ?pre"
    then obtain c where "(c,x) \<in> set (takeWhile (\<lambda>(b,s). \<not>b) (zip connects sats))" by auto
    hence "(c,x) \<in> set (zip connects sats)" by (meson set_takeWhileD)
    thus "x \<in> set sats" by (rule set_zip_rightD)
  qed
  have mid_sub: "set ?mid \<subseteq> set sats"
  proof
    fix x assume "x \<in> set ?mid"
    then obtain c where "(c,x) \<in> set (takeWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip connects sats)))" by auto
    hence "(c,x) \<in> set (zip connects sats)" by (meson set_dropWhileD set_takeWhileD)
    thus "x \<in> set sats" by (rule set_zip_rightD)
  qed
  have post_sub: "set ?post \<subseteq> set sats"
  proof
    fix x assume "x \<in> set ?post"
    then obtain c where "(c,x) \<in> set (dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip connects sats)))" by auto
    hence "(c,x) \<in> set (zip connects sats)" by (meson set_dropWhileD)
    thus "x \<in> set sats" by (rule set_zip_rightD)
  qed
  have live_mid: "\<forall>s\<in>set ?mid. \<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> ooov\<alpha>" using b mid_sub by blast
  have live_cc: "\<forall>k\<in>{highest_out (fst (chain_merge mode sat ?mid [])) ..< highest_tp (fst (chain_merge mode sat ?mid []))}. (proj v, k) \<in> ooov\<alpha>"
    by (rule chain_merge_run_covered_fut[where proj=proj and v=v, OF a live_mid])
  show ?thesis unfolding meq using b live_cc pre_sub post_sub by auto
qed

lemma insert_into_active_inner_run_covered_fut:
  assumes a: "\<forall>k\<in>{highest_out sat ..< highest_tp sat}. (proj v, k) \<in> ooov\<alpha>"
      and b: "\<forall>s\<in>set A. \<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> ooov\<alpha>"
  shows "\<forall>s\<in>set (fst (insert_into_active_inner mode A sat f)). \<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> ooov\<alpha>"
proof (cases "list_all Not (map (\<lambda>sa. is_connected mode sat sa \<or> is_connected mode sa sat) A)")
  case True
  hence "fst (insert_into_active_inner mode A sat f) = sort_key highest_tp (A @ [sat])"
    by (simp add: insert_into_active_inner_def Let_def)
  thus ?thesis using a b by auto
next
  case False
  hence "fst (insert_into_active_inner mode A sat f)
       = fst (merge_sat_into_active mode sat (map (\<lambda>sa. is_connected mode sat sa \<or> is_connected mode sa sat) A) A)"
    by (simp add: insert_into_active_inner_def Let_def)
  thus ?thesis using merge_sat_into_active_run_covered_fut[where proj=proj and v=v, OF a b] by simp
qed

lemma apply_updates_list_run_covered_fut:
  assumes A: "\<forall>s\<in>set As. \<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> ooov\<alpha>"
      and U: "\<forall>x\<in>set updates. \<forall>k\<in>{highest_out x ..< highest_tp x}. (proj v, k) \<in> ooov\<alpha>"
  shows "\<forall>s\<in>set (fst (apply_updates_list mode As updates res)). \<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> ooov\<alpha>"
proof -
  have "\<forall>s\<in>set (foldl (\<lambda>A x. fst (insert_into_active_inner mode A x False)) As updates). \<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> ooov\<alpha>"
    using A U
  proof (induct updates arbitrary: As)
    case Nil thus ?case by simp
  next
    case (Cons x xs)
    have xlive: "\<forall>k\<in>{highest_out x ..< highest_tp x}. (proj v, k) \<in> ooov\<alpha>" using Cons.prems(2) by simp
    have step: "\<forall>s\<in>set (fst (insert_into_active_inner mode As x False)). \<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> ooov\<alpha>"
      by (rule insert_into_active_inner_run_covered_fut[where proj=proj and v=v, OF xlive Cons.prems(1)])
    have xslive: "\<forall>x'\<in>set xs. \<forall>k\<in>{highest_out x' ..< highest_tp x'}. (proj v, k) \<in> ooov\<alpha>" using Cons.prems(2) by simp
    have "foldl (\<lambda>A x. fst (insert_into_active_inner mode A x False)) As (x # xs)
        = foldl (\<lambda>A x. fst (insert_into_active_inner mode A x False)) (fst (insert_into_active_inner mode As x False)) xs" by simp
    thus ?case using Cons.hyps[OF step xslive] by simp
  qed
  thus ?thesis by (simp add: apply_updates_list_fst)
qed

lemma update_sat_reach_eq_fut:
  assumes "seq sat \<le> lowest_out sat" and "lowest_out sat \<le> highest_out sat" and "highest_out sat \<le> highest_tp sat"
  shows "{lowest_out (fst (update_sat Temporal.Future sat prev_r curr_r)) .. highest_out (fst (update_sat Temporal.Future sat prev_r curr_r))}
       = {lowest_out sat .. highest_out sat} \<union> set (snd (update_sat Temporal.Future sat prev_r curr_r))"
  using assms by (auto simp: update_sat_def Let_def split: Ranges.split)

lemma split_active_upd_reach_fut:
  "\<forall>s\<in>set xs. seq s \<le> lowest_out s \<and> lowest_out s \<le> highest_out s \<and> highest_out s \<le> highest_tp s \<Longrightarrow>
   (\<Union>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Future xs old new acc obs I))). {lowest_out s..highest_out s})
   \<subseteq> (\<Union>s\<in>set new. {lowest_out s..highest_out s}) \<union> (\<Union>s\<in>set xs. {lowest_out s..highest_out s})
     \<union> set (snd (snd (split_on_opt_time_active Temporal.Future xs old new acc obs I)))"
proof (induction xs arbitrary: old new acc)
  case Nil thus ?case by simp
next
  case (Cons sat xs)
  let ?pa = "qual_band_fut I obs (lowest_tp sat) (Ranges.Range (seq sat) (highest_tp sat))"
  let ?ca = "qual_band_fut I obs (highest_tp sat) (Ranges.Range (seq sat) (highest_tp sat))"
  have bnd: "seq sat \<le> lowest_out sat \<and> lowest_out sat \<le> highest_out sat \<and> highest_out sat \<le> highest_tp sat"
    using Cons.prems by simp
  have bnds_xs: "\<forall>s\<in>set xs. seq s \<le> lowest_out s \<and> lowest_out s \<le> highest_out s \<and> highest_out s \<le> highest_tp s"
    using Cons.prems by simp
  show ?case
  proof (cases "new_output_fut sat ?pa \<or> new_output_fut sat ?ca")
    case True
    obtain sat' out where us: "update_sat Temporal.Future sat ?pa ?ca = (sat', out)" by (cases "update_sat Temporal.Future sat ?pa ?ca") auto
    have rec: "split_on_opt_time_active Temporal.Future (sat#xs) old new acc obs I
        = split_on_opt_time_active Temporal.Future xs old (sat'#new) (List.remdups (out @ acc)) obs I"
      using True us by (simp add: Let_def)
    have sat'_reach: "{lowest_out sat'..highest_out sat'} = {lowest_out sat..highest_out sat} \<union> set out"
      using update_sat_reach_eq_fut[of sat ?pa ?ca] bnd us by simp
    have outsub: "set out \<subseteq> set (snd (snd (split_on_opt_time_active Temporal.Future xs old (sat'#new) (List.remdups (out @ acc)) obs I)))"
      using split_active_acc_mono[where mode = Temporal.Future, of "List.remdups (out @ acc)" xs old "sat'#new" obs I] by auto
    show ?thesis unfolding rec using Cons.IH[OF bnds_xs, of old "sat'#new" "List.remdups (out @ acc)"] sat'_reach outsub by auto
  next
    case False
    have rec: "split_on_opt_time_active Temporal.Future (sat#xs) old new acc obs I
        = split_on_opt_time_active Temporal.Future xs (old @ [sat]) new acc obs I"
      using False by (simp add: Let_def)
    show ?thesis unfolding rec using Cons.IH[OF bnds_xs, of "old @ [sat]" new acc] by auto
  qed
qed

lemma update_sats_time_out_disj_fut:
  "set (snd (update_sats_time Temporal.Future sats obs I)) \<inter> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s}) = {}"
proof -
  obtain prk unp out where sp: "split_on_opt_time_passive Temporal.Future (parked sats) [] [] [] obs I = (prk, unp, out)"
    by (cases "split_on_opt_time_passive Temporal.Future (parked sats) [] [] [] obs I") auto
  obtain kept upd out' where sa: "split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs I = (kept, upd, out')"
    by (cases "split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs I") auto
  obtain nact out'' where au: "apply_updates_list Temporal.Future kept (unp @ upd) [] = (nact, out'')"
    by (cases "apply_updates_list Temporal.Future kept (unp @ upd) []") auto
  have snd_eq: "snd (update_sats_time Temporal.Future sats obs I)
      = filter (\<lambda>m. m \<notin> set (concat (map (\<lambda>s. [lowest_out s ..< highest_out s + 1]) (active sats)))) (List.remdups (out @ out' @ out''))"
    using sp sa au by (simp add: update_sats_time_def Let_def)
  have "set (snd (update_sats_time Temporal.Future sats obs I)) \<subseteq> - (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
    unfolding snd_eq by auto
  thus ?thesis by auto
qed


lemma until_delta_via_seq:
  assumes pj: "perm_tuple (attrs 2) (attrs 1) = proj"
  shows "UNTIL I obs attrs ooov\<alpha> (insert (v, i) ooov\<beta>) - UNTIL I obs attrs ooov\<alpha> ooov\<beta>
       = (\<lambda>m. (v, m)) ` {m. (v, m, i) \<in> SEQ_fut proj ooov\<alpha> (insert (v, i) ooov\<beta>)
                  \<and> tp_qualifies I obs m i
                  \<and> (v, m) \<notin> UNTIL I obs attrs ooov\<alpha> ooov\<beta>}"
proof -
  have until_seq: "\<And>w m B. ((w, m) \<in> UNTIL I obs attrs ooov\<alpha> B)
        = (\<exists>j. (w, m, j) \<in> SEQ_fut proj ooov\<alpha> B \<and> tp_qualifies I obs m j)"
    by (auto simp: UNTIL_def SEQ_fut_def pj)
  show ?thesis
  proof (rule set_eqI, rule iffI)
    fix p assume "p \<in> UNTIL I obs attrs ooov\<alpha> (insert (v, i) ooov\<beta>) - UNTIL I obs attrs ooov\<alpha> ooov\<beta>"
    then obtain w m where pwm: "p = (w, m)"
      and pin: "(w, m) \<in> UNTIL I obs attrs ooov\<alpha> (insert (v, i) ooov\<beta>)"
      and pout: "(w, m) \<notin> UNTIL I obs attrs ooov\<alpha> ooov\<beta>" by (cases p) auto
    from pin obtain j where seq: "(w, m, j) \<in> SEQ_fut proj ooov\<alpha> (insert (v, i) ooov\<beta>)"
      and ir: "tp_qualifies I obs m j" using until_seq by blast
    have wj: "(w, j) \<in> insert (v, i) ooov\<beta>" using seq by (simp add: SEQ_fut_def)
    have "(w, j) = (v, i)"
    proof (rule ccontr)
      assume "(w, j) \<noteq> (v, i)"
      with wj have "(w, j) \<in> ooov\<beta>" by auto
      hence "(w, m, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta>" using seq by (auto simp: SEQ_fut_def)
      hence "(w, m) \<in> UNTIL I obs attrs ooov\<alpha> ooov\<beta>" using ir until_seq by blast
      with pout show False ..
    qed
    hence wv: "w = v" and ji: "j = i" by auto
    have "(v, m, i) \<in> SEQ_fut proj ooov\<alpha> (insert (v, i) ooov\<beta>)" using seq wv ji by simp
    moreover have "tp_qualifies I obs m i" using ir ji by simp
    ultimately show "p \<in> (\<lambda>m. (v, m)) ` {m. (v, m, i) \<in> SEQ_fut proj ooov\<alpha> (insert (v, i) ooov\<beta>)
                  \<and> tp_qualifies I obs m i
                  \<and> (v, m) \<notin> UNTIL I obs attrs ooov\<alpha> ooov\<beta>}"
      using pwm wv pout by (simp add: image_iff)
  next
    fix p assume "p \<in> (\<lambda>m. (v, m)) ` {m. (v, m, i) \<in> SEQ_fut proj ooov\<alpha> (insert (v, i) ooov\<beta>)
                  \<and> tp_qualifies I obs m i
                  \<and> (v, m) \<notin> UNTIL I obs attrs ooov\<alpha> ooov\<beta>}"
    then obtain m where pwm: "p = (v, m)"
      and seq: "(v, m, i) \<in> SEQ_fut proj ooov\<alpha> (insert (v, i) ooov\<beta>)"
      and ir: "tp_qualifies I obs m i"
      and notin: "(v, m) \<notin> UNTIL I obs attrs ooov\<alpha> ooov\<beta>" by auto
    have "(v, m) \<in> UNTIL I obs attrs ooov\<alpha> (insert (v, i) ooov\<beta>)" using seq ir until_seq by blast
    thus "p \<in> UNTIL I obs attrs ooov\<alpha> (insert (v, i) ooov\<beta>) - UNTIL I obs attrs ooov\<alpha> ooov\<beta>"
      using pwm notin by simp
  qed
qed


lemma lone_output_bounds_fut:
  assumes cs: "compute_sat Temporal.Future tp I obs seqs = (Inr lone, ov)"
  shows "lowest_tp lone = tp"
    and "highest_tp lone = tp"
    and "lowest_out lone \<le> highest_out lone"
proof -
  let ?sq = "get_pseq Temporal.Future tp seqs"
  let ?ov = "qual_band_fut I obs tp ?sq"
  have unf: "compute_sat Temporal.Future tp I obs seqs
        = ((if ?ov = Empty then Inl (Seq tp (low ?sq))
            else Inr (Sat tp tp (low ?sq) (low ?ov) (up ?ov))), ?ov)"
    by (simp add: compute_sat_def Let_def)
  with cs have ne: "?ov \<noteq> Empty" and le: "lone = Sat tp tp (low ?sq) (low ?ov) (up ?ov)"
    by (auto split: if_splits)
  from ne obtain l u where r: "?ov = Range l u" by (cases ?ov) auto
  have lu: "l \<le> u" using qual_band_fut_le[OF r] .
  show "lowest_tp lone = tp"  using le by simp
  show "highest_tp lone = tp" using le by simp
  show "lowest_out lone \<le> highest_out lone" using le r lu by simp
qed

lemma compute_sat_Inr_newreach_fut:
  assumes cs:   "compute_sat Temporal.Future i I obs pseq = (Inr lone, ov)"
      and wfobs: "wf_obs_seq obs"
      and inv:  "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> LA k}"
      and dist: "distinct pseq"
      and reach: "\<And>q. q \<le> i \<Longrightarrow> tp_qualifies I obs q i \<Longrightarrow> \<forall>k. q \<le> k \<and> k < i \<longrightarrow> (proj v, k) \<in> ooov\<alpha> \<Longrightarrow>
                     \<forall>k. q \<le> k \<and> k < i \<longrightarrow> LA k"
  shows "{lowest_out lone .. highest_out lone} =
         {m. (v, m, i) \<in> SEQ_fut proj ooov\<alpha> (insert (v, i) ooov\<beta>)
             \<and> tp_qualifies I obs m i}"
proof -
  have wfl: "wf_Sat Temporal.Future proj I obs ooov\<alpha> (insert (v, i) ooov\<beta>) v lone"
    by (rule compute_sat_Inr_wf_Sat_Future[where proj=proj and v=v and LA=LA, OF cs wfobs inv dist reach])
  have lt: "lowest_tp lone = i" and ht: "highest_tp lone = i"
    using lone_output_bounds_fut(1)[OF cs] lone_output_bounds_fut(2)[OF cs] by simp_all
  have "{lowest_out lone..highest_out lone} =
        {m. \<exists>j. (v, m, j) \<in> SEQ_fut proj ooov\<alpha> (insert (v, i) ooov\<beta>) \<and> lowest_tp lone \<le> j \<and> j \<le> highest_tp lone
                \<and> tp_qualifies I obs m j}"
    using wfl by (simp add: wf_Sat_Future_def)
  also have "\<dots> = {m. (v, m, i) \<in> SEQ_fut proj ooov\<alpha> (insert (v, i) ooov\<beta>)
                     \<and> tp_qualifies I obs m i}"
    using lt ht by auto
  finally show ?thesis .
qed

lemma qual_band_obs_insert_mono_fut:
  assumes wf:     "wf_obs_seq obs"
    and notlit:   "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
    and tslo:     "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
    and tshi:     "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
    and r:        "qual_band_fut I obs j (Ranges.Range lo hi) = Range a b"
    and r':       "qual_band_fut I (insert_into_obsseq tp ts obs) j (Ranges.Range lo hi) = Range a' b'"
  shows "a' \<le> a \<and> b \<le> b'"
proof -
  have wf': "wf_obs_seq (insert_into_obsseq tp ts obs)"
    by (rule wf_obs_seq_insert_into_obsseq[OF wf notlit tslo tshi])
  have am: "in_range a (qual_band_fut I obs j (Ranges.Range lo hi))"
    using r qual_band_fut_le[OF r] by (simp add: in_range_def)
  have aq: "tp_qualifies I obs a j" and ar: "in_range a (Ranges.Range lo hi)" and aj: "a \<le> j"
    using qual_band_fut_in_range[OF wf] am by auto
  have aq': "tp_qualifies I (insert_into_obsseq tp ts obs) a j"
    by (rule approximation_obs_mono[OF wf notlit tslo tshi aq])
  have "in_range a (qual_band_fut I (insert_into_obsseq tp ts obs) j (Ranges.Range lo hi))"
    using qual_band_fut_in_range[OF wf'] aq' ar aj by auto
  hence A: "a' \<le> a" using r' by (simp add: in_range_def)
  have bm: "in_range b (qual_band_fut I obs j (Ranges.Range lo hi))"
    using r qual_band_fut_le[OF r] by (simp add: in_range_def)
  have bq: "tp_qualifies I obs b j" and br: "in_range b (Ranges.Range lo hi)" and bj: "b \<le> j"
    using qual_band_fut_in_range[OF wf] bm by auto
  have bq': "tp_qualifies I (insert_into_obsseq tp ts obs) b j"
    by (rule approximation_obs_mono[OF wf notlit tslo tshi bq])
  have "in_range b (qual_band_fut I (insert_into_obsseq tp ts obs) j (Ranges.Range lo hi))"
    using qual_band_fut_in_range[OF wf'] bq' br bj by auto
  hence B: "b \<le> b'" using r' by (simp add: in_range_def)
  show ?thesis using A B by simp
qed


text \<open>\<^bold>\<open>Frozen beyond the run.\<close>  A timestamp can make a pair of a record qualify only if
  the pair could still change: beyond the record's stored run every such pair passes a dead
  time-point, so it is closed, hence decided, and qualified already.\<close>

definition ts_frozen_fut :: "('a list \<Rightarrow> 'b list) \<Rightarrow> \<I> \<Rightarrow> obs_seq \<Rightarrow> obs_seq \<Rightarrow> ('b list \<times> tp) set \<Rightarrow> 'a list \<Rightarrow> Sat \<Rightarrow> bool" where
  "ts_frozen_fut proj I obs obs' ooov\<alpha> v sat \<longleftrightarrow>
     (\<forall>j q. lowest_tp sat \<le> j \<longrightarrow> j \<le> highest_tp sat \<longrightarrow> q < seq sat \<longrightarrow> (\<forall>k\<in>{q..<j}. (proj v, k) \<in> ooov\<alpha>) \<longrightarrow>
            tp_qualifies I obs' q j \<longrightarrow> tp_qualifies I obs q j)"

lemma update_sat_time_wf_fut:
  assumes wfobs:  "wf_obs_seq obs"
      and old:    "wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v sat"
      and eok:    "sat_endpoints_ok Temporal.Future I obs sat"
      and live:   "\<forall>k\<in>{highest_out sat ..< highest_tp sat}. (proj v, k) \<in> ooov\<alpha>"
      and seqmax: "ts_frozen_fut proj I obs obs' ooov\<alpha> v sat"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
  shows "wf_Sat Temporal.Future proj I obs' ooov\<alpha> ooov\<beta> v
           (fst (update_sat Temporal.Future sat (qual_band_fut I obs' (lowest_tp sat) (Ranges.Range (seq sat) (highest_tp sat)))
                                                (qual_band_fut I obs' (highest_tp sat) (Ranges.Range (seq sat) (highest_tp sat)))))"
proof -
  let ?lt = "lowest_tp sat" let ?ht = "highest_tp sat"
  from eok obtain a1 b1 a2 b2 where
        apl: "qual_band_fut I obs ?lt (Ranges.Range (seq sat) ?ht) = Ranges.Range a1 b1"
    and aph: "qual_band_fut I obs ?ht (Ranges.Range (seq sat) ?ht) = Ranges.Range a2 b2"
    and lo_pl: "lowest_out sat = a1"
    and ho_pl: "highest_out sat = b2"
    using eok by (auto simp: sat_endpoints_ok_Future_def)
  have lo_eq: "lowest_out sat = max a1 (seq sat)"
    using qual_band_fut_bounds(1)[OF apl] lo_pl by simp
  have ho_eq: "highest_out sat = min b2 ?ht"
    using qual_band_fut_bounds(2)[OF aph] ho_pl by simp
  have a2ho: "a2 \<le> highest_out sat"
    using qual_band_fut_le[OF aph] ho_pl by simp
  have preo: "wf_Sat_pre Temporal.Future proj ooov\<alpha> ooov\<beta> v sat" using old by (rule wf_Sat_imp_pre)
  from preo have ltht: "?lt \<le> ?ht" and loho: "lowest_out sat \<le> highest_out sat"
    and seqht: "seq sat \<le> ?ht" and lolt: "lowest_out sat \<le> ?lt" and htho: "highest_out sat \<le> ?ht"
    and seqlo: "seq sat \<le> lowest_out sat" and blt\<beta>: "(v, ?lt) \<in> ooov\<beta>" and bht\<beta>: "(v, ?ht) \<in> ooov\<beta>"
    and prun: "\<forall>k\<in>{seq sat ..< ?lt}. (proj v, k) \<in> ooov\<alpha>"
    by (auto simp: wf_Sat_pre_Future_unfold)
  have outo: "{lowest_out sat..highest_out sat} =
      {q. \<exists>j. (v,q,j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> ?lt \<le> j \<and> j \<le> ?ht \<and> tp_qualifies I obs q j}"
    using old by (simp add: wf_Sat_Future_def)
  have Sobs': "wf_obs_seq obs'" unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  have ab1: "a1 \<le> b1" using qual_band_fut_le[OF apl] .
  have ab2: "a2 \<le> b2" using qual_band_fut_le[OF aph] .
  have a1m: "in_range a1 (qual_band_fut I obs ?lt (Ranges.Range (seq sat) ?ht))" using apl ab1 by (simp add: in_range_def)
  have a1q: "tp_qualifies I obs a1 ?lt" and a1r: "in_range a1 (Ranges.Range (seq sat) ?ht)" and a1j: "a1 \<le> ?lt"
    using qual_band_fut_in_range[OF wfobs] a1m by auto
  have ial: "tp_qualifies I obs' a1 ?lt" unfolding obs' by (rule approximation_obs_mono[OF wfobs notlit tslo tshi a1q])
  have a1m': "in_range a1 (qual_band_fut I obs' ?lt (Ranges.Range (seq sat) ?ht))"
    using qual_band_fut_in_range[OF Sobs'] ial a1r a1j by auto
  obtain a1' b1' where apl': "qual_band_fut I obs' ?lt (Ranges.Range (seq sat) ?ht) = Ranges.Range a1' b1'"
    using a1m' by (cases "qual_band_fut I obs' ?lt (Ranges.Range (seq sat) ?ht)") (auto simp: in_range_def)
  have a2m: "in_range a2 (qual_band_fut I obs ?ht (Ranges.Range (seq sat) ?ht))" using aph ab2 by (simp add: in_range_def)
  have a2q: "tp_qualifies I obs a2 ?ht" and a2r: "in_range a2 (Ranges.Range (seq sat) ?ht)" and a2j: "a2 \<le> ?ht"
    using qual_band_fut_in_range[OF wfobs] a2m by auto
  have iah: "tp_qualifies I obs' a2 ?ht" unfolding obs' by (rule approximation_obs_mono[OF wfobs notlit tslo tshi a2q])
  have a2m': "in_range a2 (qual_band_fut I obs' ?ht (Ranges.Range (seq sat) ?ht))"
    using qual_band_fut_in_range[OF Sobs'] iah a2r a2j by auto
  obtain a2' b2' where aph': "qual_band_fut I obs' ?ht (Ranges.Range (seq sat) ?ht) = Ranges.Range a2' b2'"
    using a2m' by (cases "qual_band_fut I obs' ?ht (Ranges.Range (seq sat) ?ht)") (auto simp: in_range_def)
  have gl: "a1' \<le> a1 \<and> b1 \<le> b1'"
    by (rule qual_band_obs_insert_mono_fut[OF wfobs notlit tslo tshi apl apl'[unfolded obs']])
  have gh: "a2' \<le> a2 \<and> b2 \<le> b2'"
    by (rule qual_band_obs_insert_mono_fut[OF wfobs notlit tslo tshi aph aph'[unfolded obs']])
  have a1'mem: "in_range a1' (qual_band_fut I obs' ?lt (Ranges.Range (seq sat) ?ht))"
    using apl' qual_band_fut_le[OF apl'] by (simp add: in_range_def)
  have a1'q: "tp_qualifies I obs' a1' ?lt" and a1'r: "in_range a1' (Ranges.Range (seq sat) ?ht)"
    using qual_band_fut_in_range[OF Sobs'] a1'mem by auto
  have seqa1': "seq sat \<le> a1'" and a1'ht: "a1' \<le> ?ht" using a1'r by (auto simp: in_range_def)
  have b2'mem: "in_range b2' (qual_band_fut I obs' ?ht (Ranges.Range (seq sat) ?ht))"
    using aph' qual_band_fut_le[OF aph'] by (simp add: in_range_def)
  have b2'q: "tp_qualifies I obs' b2' ?ht" and b2'r: "in_range b2' (Ranges.Range (seq sat) ?ht)"
    using qual_band_fut_in_range[OF Sobs'] b2'mem by auto
  have seqb2': "seq sat \<le> b2'" and b2'ht: "b2' \<le> ?ht" using b2'r by (auto simp: in_range_def)
  have b1mem0: "in_range b1 (qual_band_fut I obs ?lt (Ranges.Range (seq sat) ?ht))"
    using apl qual_band_fut_le[OF apl] by (simp add: in_range_def)
  have seqb1: "seq sat \<le> b1" using qual_band_fut_in_range[OF wfobs] b1mem0 by (auto simp: in_range_def)
  have a1lo: "a1 \<le> lowest_out sat" unfolding lo_eq by simp
  have a1'lo: "a1' \<le> lowest_out sat" using conjunct1[OF gl] a1lo by simp
  have lob1: "lowest_out sat \<le> b1" using lo_eq ab1 seqb1 by simp
  have b1b1': "b1 \<le> b1'" using gl by simp
  have b2ho: "highest_out sat \<le> b2" unfolding ho_eq by simp
  have hob2': "highest_out sat \<le> b2'" using conjunct2[OF gh] b2ho by simp
  let ?res = "Sat ?lt ?ht (seq sat) a1' b2'"
  have res_eq: "fst (update_sat Temporal.Future sat (qual_band_fut I obs' ?lt (Ranges.Range (seq sat) ?ht)) (qual_band_fut I obs' ?ht (Ranges.Range (seq sat) ?ht))) = ?res"
  proof -
    have e1: "max (min a1' (lowest_out sat)) (seq sat) = a1'"
      using a1'lo seqa1' by simp
    have e2: "min (max b2' (highest_out sat)) ?ht = b2'"
      using hob2' b2'ht by simp
    show ?thesis unfolding apl' aph' by (simp add: update_sat_def Let_def e1 e2)
  qed
  have bound: "\<And>q tp. ?lt \<le> tp \<Longrightarrow> tp \<le> ?ht \<Longrightarrow> q \<le> tp \<Longrightarrow> tp_qualifies I obs' q tp \<Longrightarrow>
                 (\<forall>k\<in>{q ..< tp}. (proj v,k) \<in> ooov\<alpha>) \<Longrightarrow> a1' \<le> q \<and> q \<le> b2'"
  proof -
    fix q tp assume jlt: "?lt \<le> tp" and jht: "tp \<le> ?ht" and jq: "q \<le> tp"
       and irj: "tp_qualifies I obs' q tp" and runq: "\<forall>k\<in>{q ..< tp}. (proj v,k) \<in> ooov\<alpha>"
    have qseq: "seq sat \<le> q"
    proof (rule ccontr)
      assume "\<not> seq sat \<le> q" hence qlt: "q < seq sat" by simp
      have irq0: "tp_qualifies I obs q tp"
        using seqmax jlt jht qlt runq irj unfolding ts_frozen_fut_def by blast
      have "lowest_out sat \<le> q"
        using old jlt jht jq irq0 runq unfolding wf_Sat_Future_def region_subsumes_fut_def by blast
      thus False using qlt seqlo by simp
    qed
    have qht: "q \<le> ?ht" using jq jht by simp
    have qmem: "in_range q (qual_band_fut I obs' tp (Ranges.Range (seq sat) ?ht))"
      using qual_band_fut_in_range[OF Sobs'] irj jq qseq qht by (auto simp: in_range_def)
    then obtain atp btp where qtp: "qual_band_fut I obs' tp (Ranges.Range (seq sat) ?ht) = Ranges.Range atp btp"
      by (cases "qual_band_fut I obs' tp (Ranges.Range (seq sat) ?ht)") (auto simp: in_range_def)
    have qbnd: "atp \<le> q" "q \<le> btp" using qmem qtp by (auto simp: in_range_def)
    have qge: "a1' \<le> q"
    proof -
      have "a1' \<le> atp" using qual_band_fut_min_anchor_mono[OF Sobs' jlt apl' qtp] .
      thus ?thesis using qbnd(1) by simp
    qed
    have qle: "q \<le> b2'"
    proof -
      have "btp \<le> b2'" using qual_band_fut_max_anchor_mono[OF Sobs' jht qtp aph'] .
      thus ?thesis using qbnd(2) by simp
    qed
    from qge qle show "a1' \<le> q \<and> q \<le> b2'" by simp
  qed
  have outeq: "{lowest_out ?res .. highest_out ?res} =
      {q. \<exists>j. (v,q,j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> ?lt \<le> j \<and> j \<le> ?ht \<and> tp_qualifies I obs' q j}"
      (is "?L = ?Rt")
  proof (rule set_eqI, rule iffI)
    fix q assume "q \<in> ?L"
    hence ql: "a1' \<le> q" "q \<le> b2'" by simp_all
    show "q \<in> ?Rt"
    proof (cases "lowest_out sat \<le> q \<and> q \<le> highest_out sat")
      case True
      hence "q \<in> {lowest_out sat .. highest_out sat}" by simp
      then obtain j where j: "(v,q,j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta>" "?lt \<le> j" "j \<le> ?ht" "tp_qualifies I obs q j" using outo by blast
      have "tp_qualifies I obs' q j" using j(4) unfolding obs' by (rule approximation_obs_mono[OF wfobs notlit tslo tshi])
      thus ?thesis using j(1,2,3) by blast
    next
      case False
      hence "q < lowest_out sat \<or> highest_out sat < q" using ql by auto
      thus ?thesis
      proof
        assume qlo: "q < lowest_out sat"
        have qltlt: "q < ?lt" using qlo lolt by simp
        have sqlt: "(v,q,?lt) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta>"
        proof -
          have "q \<le> ?lt" using qltlt by simp
          moreover have "\<forall>k\<in>{q ..< ?lt}. (proj v,k) \<in> ooov\<alpha>"
          proof
            fix k assume "k \<in> {q ..< ?lt}" hence k: "q \<le> k" "k < ?lt" by auto
            have "seq sat \<le> k" using ql(1) seqa1' k(1) by simp
            thus "(proj v,k) \<in> ooov\<alpha>" using prun k(2) by auto
          qed
          ultimately show ?thesis using blt\<beta> by (auto simp: SEQ_fut_def)
        qed
        have irlt: "tp_qualifies I obs' q ?lt"
        proof -
          have qb1': "q \<le> b1'" using qlo lob1 b1b1' by simp
          have "in_range q (qual_band_fut I obs' ?lt (Ranges.Range (seq sat) ?ht))"
            using ql(1) qb1' apl' by (simp add: in_range_def)
          thus ?thesis using qual_band_fut_in_range[OF Sobs'] by auto
        qed
        show ?thesis using sqlt irlt ltht by blast
      next
        assume qho: "highest_out sat < q"
        have qhtle: "q \<le> ?ht" using ql(2) b2'ht by simp
        have sqht: "(v,q,?ht) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta>"
        proof -
          have "q \<le> ?ht" by (rule qhtle)
          moreover have "\<forall>k\<in>{q ..< ?ht}. (proj v,k) \<in> ooov\<alpha>"
          proof
            fix k assume "k \<in> {q ..< ?ht}" hence k: "q \<le> k" "k < ?ht" by auto
            have "highest_out sat \<le> k" using qho k(1) by simp
            thus "(proj v,k) \<in> ooov\<alpha>" using live k(2) by auto
          qed
          ultimately show ?thesis using bht\<beta> by (auto simp: SEQ_fut_def)
        qed
        have irht: "tp_qualifies I obs' q ?ht"
        proof -
          have qa2': "a2' \<le> q" using conjunct1[OF gh] a2ho qho by simp
          have "in_range q (qual_band_fut I obs' ?ht (Ranges.Range (seq sat) ?ht))"
            using qa2' ql(2) aph' by (simp add: in_range_def)
          thus ?thesis using qual_band_fut_in_range[OF Sobs'] by auto
        qed
        show ?thesis using sqht irht ltht by blast
      qed
    qed
  next
    fix q assume "q \<in> ?Rt"
    then obtain j where sq: "(v,q,j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta>" and jl: "?lt \<le> j" and jh: "j \<le> ?ht"
       and ir: "tp_qualifies I obs' q j" by blast
    have "q \<le> j" "\<forall>k\<in>{q ..< j}. (proj v,k) \<in> ooov\<alpha>" using sq by (auto simp: SEQ_fut_def)
    thus "q \<in> ?L" using bound[OF jl jh] ir by auto
  qed
  have lo'ho': "a1' \<le> b2'" using a1'lo loho hob2' by simp
  have rs': "region_subsumes_fut proj I obs' ooov\<alpha> v ?res"
    unfolding region_subsumes_fut_def Sat.sel
  proof (intro allI impI, elim conjE)
    fix tp q assume t1: "?lt \<le> tp" and t2: "tp \<le> ?ht" and t3: "q \<le> tp"
       and ir: "tp_qualifies I obs' q tp" and run: "\<forall>k\<in>{q ..< tp}. (proj v, k) \<in> ooov\<alpha>"
    show "a1' \<le> q \<and> q \<le> b2'" using bound[OF t1 t2 t3 ir run] by simp
  qed
  have pre': "wf_Sat_pre Temporal.Future proj ooov\<alpha> ooov\<beta> v ?res"
    unfolding wf_Sat_pre_Future_unfold Sat.sel
  proof (intro conjI)
    show "?lt \<le> ?ht" by (rule ltht)
    show "a1' \<le> b2'" by (rule lo'ho')
    show "seq sat \<le> ?ht" by (rule seqht)
    show "a1' \<le> ?lt" using a1'lo lolt by simp
    show "b2' \<le> ?ht" by (rule b2'ht)
    show "seq sat \<le> a1'" by (rule seqa1')
    show "(v, ?lt) \<in> ooov\<beta>" by (rule blt\<beta>)
    show "(v, ?ht) \<in> ooov\<beta>" by (rule bht\<beta>)
    show "\<forall>k\<in>{seq sat ..< ?lt}. (proj v, k) \<in> ooov\<alpha>" by (rule prun)
  qed
  have "wf_Sat Temporal.Future proj I obs' ooov\<alpha> ooov\<beta> v ?res"
    using pre' outeq rs' by (simp add: wf_Sat_Future_def)
  thus ?thesis using res_eq by simp
qed

lemma update_sat_time_eok_fut:
  assumes wfobs:  "wf_obs_seq obs"
      and old:    "wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v sat"
      and eok:    "sat_endpoints_ok Temporal.Future I obs sat"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
  shows "sat_endpoints_ok Temporal.Future I obs'
           (fst (update_sat Temporal.Future sat (qual_band_fut I obs' (lowest_tp sat) (Ranges.Range (seq sat) (highest_tp sat)))
                                                (qual_band_fut I obs' (highest_tp sat) (Ranges.Range (seq sat) (highest_tp sat)))))"
proof -
  let ?lt = "lowest_tp sat" let ?ht = "highest_tp sat"
  from eok obtain a1 b1 a2 b2 where
        apl: "qual_band_fut I obs ?lt (Ranges.Range (seq sat) ?ht) = Ranges.Range a1 b1"
    and aph: "qual_band_fut I obs ?ht (Ranges.Range (seq sat) ?ht) = Ranges.Range a2 b2"
    and lo_pl: "lowest_out sat = a1"
    and ho_pl: "highest_out sat = b2"
    using eok by (auto simp: sat_endpoints_ok_Future_def)
  have lo_eq: "lowest_out sat = max a1 (seq sat)"
    using qual_band_fut_bounds(1)[OF apl] lo_pl by simp
  have ho_eq: "highest_out sat = min b2 ?ht"
    using qual_band_fut_bounds(2)[OF aph] ho_pl by simp
  have a2ho: "a2 \<le> highest_out sat"
    using qual_band_fut_le[OF aph] ho_pl by simp
  have Sobs': "wf_obs_seq obs'" unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  have ab1: "a1 \<le> b1" using qual_band_fut_le[OF apl] .
  have ab2: "a2 \<le> b2" using qual_band_fut_le[OF aph] .
  have a1m: "in_range a1 (qual_band_fut I obs ?lt (Ranges.Range (seq sat) ?ht))" using apl ab1 by (simp add: in_range_def)
  have a1q: "tp_qualifies I obs a1 ?lt" and a1r: "in_range a1 (Ranges.Range (seq sat) ?ht)" and a1j: "a1 \<le> ?lt"
    using qual_band_fut_in_range[OF wfobs] a1m by auto
  have ial: "tp_qualifies I obs' a1 ?lt" unfolding obs' by (rule approximation_obs_mono[OF wfobs notlit tslo tshi a1q])
  have a1m': "in_range a1 (qual_band_fut I obs' ?lt (Ranges.Range (seq sat) ?ht))"
    using qual_band_fut_in_range[OF Sobs'] ial a1r a1j by auto
  obtain a1' b1' where apl': "qual_band_fut I obs' ?lt (Ranges.Range (seq sat) ?ht) = Ranges.Range a1' b1'"
    using a1m' by (cases "qual_band_fut I obs' ?lt (Ranges.Range (seq sat) ?ht)") (auto simp: in_range_def)
  have a2m: "in_range a2 (qual_band_fut I obs ?ht (Ranges.Range (seq sat) ?ht))" using aph ab2 by (simp add: in_range_def)
  have a2q: "tp_qualifies I obs a2 ?ht" and a2r: "in_range a2 (Ranges.Range (seq sat) ?ht)" and a2j: "a2 \<le> ?ht"
    using qual_band_fut_in_range[OF wfobs] a2m by auto
  have iah: "tp_qualifies I obs' a2 ?ht" unfolding obs' by (rule approximation_obs_mono[OF wfobs notlit tslo tshi a2q])
  have a2m': "in_range a2 (qual_band_fut I obs' ?ht (Ranges.Range (seq sat) ?ht))"
    using qual_band_fut_in_range[OF Sobs'] iah a2r a2j by auto
  obtain a2' b2' where aph': "qual_band_fut I obs' ?ht (Ranges.Range (seq sat) ?ht) = Ranges.Range a2' b2'"
    using a2m' by (cases "qual_band_fut I obs' ?ht (Ranges.Range (seq sat) ?ht)") (auto simp: in_range_def)
  have gl: "a1' \<le> a1 \<and> b1 \<le> b1'"
    by (rule qual_band_obs_insert_mono_fut[OF wfobs notlit tslo tshi apl apl'[unfolded obs']])
  have gh: "a2' \<le> a2 \<and> b2 \<le> b2'"
    by (rule qual_band_obs_insert_mono_fut[OF wfobs notlit tslo tshi aph aph'[unfolded obs']])
  have a1'mem: "in_range a1' (qual_band_fut I obs' ?lt (Ranges.Range (seq sat) ?ht))"
    using apl' qual_band_fut_le[OF apl'] by (simp add: in_range_def)
  have a1'q: "tp_qualifies I obs' a1' ?lt" and a1'r: "in_range a1' (Ranges.Range (seq sat) ?ht)"
    using qual_band_fut_in_range[OF Sobs'] a1'mem by auto
  have seqa1': "seq sat \<le> a1'" and a1'ht: "a1' \<le> ?ht" using a1'r by (auto simp: in_range_def)
  have b2'mem: "in_range b2' (qual_band_fut I obs' ?ht (Ranges.Range (seq sat) ?ht))"
    using aph' qual_band_fut_le[OF aph'] by (simp add: in_range_def)
  have b2'q: "tp_qualifies I obs' b2' ?ht" and b2'r: "in_range b2' (Ranges.Range (seq sat) ?ht)"
    using qual_band_fut_in_range[OF Sobs'] b2'mem by auto
  have seqb2': "seq sat \<le> b2'" and b2'ht: "b2' \<le> ?ht" using b2'r by (auto simp: in_range_def)
  have a1lo0: "a1 \<le> lowest_out sat" unfolding lo_eq by simp
  have a1lo: "a1' \<le> lowest_out sat" using conjunct1[OF gl] a1lo0 by simp
  have b2ho0: "highest_out sat \<le> b2" unfolding ho_eq by simp
  have b2ho: "highest_out sat \<le> b2'" using conjunct2[OF gh] b2ho0 by simp
  have res_eq: "fst (update_sat Temporal.Future sat (qual_band_fut I obs' ?lt (Ranges.Range (seq sat) ?ht)) (qual_band_fut I obs' ?ht (Ranges.Range (seq sat) ?ht)))
              = Sat ?lt ?ht (seq sat) a1' b2'"
  proof -
    have e1: "max (min a1' (lowest_out sat)) (seq sat) = a1'" using a1lo seqa1' by simp
    have e2: "min (max b2' (highest_out sat)) ?ht = b2'" using b2ho b2'ht by simp
    show ?thesis unfolding apl' aph' by (simp add: update_sat_def Let_def e1 e2)
  qed
  have eqlo: "a1' = max a1' (seq sat)" using seqa1' by simp
  have eqho: "b2' = min b2' ?ht" using b2'ht by simp
  have a2'b2': "a2' \<le> b2'" using qual_band_fut_le[OF aph'] .
  show ?thesis unfolding res_eq sat_endpoints_ok_Future_def Sat.sel
    using apl' aph' eqlo eqho a2'b2' by auto
qed

lemma update_sat_time_step_wf_fut:
  assumes wfobs:  "wf_obs_seq obs"
      and old:    "wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v sat"
      and eok:    "sat_endpoints_ok Temporal.Future I obs sat"
      and live:   "\<forall>k\<in>{highest_out sat ..< highest_tp sat}. (proj v, k) \<in> ooov\<alpha>"
      and seqmax: "ts_frozen_fut proj I obs obs' ooov\<alpha> v sat"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
  shows "wf_Sat Temporal.Future proj I obs' ooov\<alpha> ooov\<beta> v
           (if new_output_fut sat (qual_band_fut I obs' (lowest_tp sat) (Ranges.Range (seq sat) (highest_tp sat)))
               \<or> new_output_fut sat (qual_band_fut I obs' (highest_tp sat) (Ranges.Range (seq sat) (highest_tp sat)))
            then fst (update_sat Temporal.Future sat (qual_band_fut I obs' (lowest_tp sat) (Ranges.Range (seq sat) (highest_tp sat)))
                                                     (qual_band_fut I obs' (highest_tp sat) (Ranges.Range (seq sat) (highest_tp sat))))
            else sat)"
proof (cases "new_output_fut sat (qual_band_fut I obs' (lowest_tp sat) (Ranges.Range (seq sat) (highest_tp sat)))
               \<or> new_output_fut sat (qual_band_fut I obs' (highest_tp sat) (Ranges.Range (seq sat) (highest_tp sat)))")
  case True
  thus ?thesis using update_sat_time_wf_fut[OF wfobs old eok live seqmax obs' notlit tslo tshi] by simp
next
  case False
  hence ncurr: "\<not> new_output_fut sat (qual_band_fut I obs' (highest_tp sat) (Ranges.Range (seq sat) (highest_tp sat)))" by simp
  let ?lt = "lowest_tp sat" let ?ht = "highest_tp sat"
  from eok obtain a1 b1 a2 b2 where
        apl: "qual_band_fut I obs ?lt (Ranges.Range (seq sat) ?ht) = Ranges.Range a1 b1"
    and aph: "qual_band_fut I obs ?ht (Ranges.Range (seq sat) ?ht) = Ranges.Range a2 b2"
    and lo_pl: "lowest_out sat = a1"
    and ho_pl: "highest_out sat = b2"
    using eok by (auto simp: sat_endpoints_ok_Future_def)
  have lo_eq: "lowest_out sat = max a1 (seq sat)"
    using qual_band_fut_bounds(1)[OF apl] lo_pl by simp
  have ho_eq: "highest_out sat = min b2 ?ht"
    using qual_band_fut_bounds(2)[OF aph] ho_pl by simp
  have a2ho: "a2 \<le> highest_out sat"
    using qual_band_fut_le[OF aph] ho_pl by simp
  have Sobs': "wf_obs_seq obs'" unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  have preo: "wf_Sat_pre Temporal.Future proj ooov\<alpha> ooov\<beta> v sat" using old by (rule wf_Sat_imp_pre)
  from preo have loho: "lowest_out sat \<le> highest_out sat" and seqlo: "seq sat \<le> lowest_out sat"
    and htho: "highest_out sat \<le> ?ht"
    by (auto simp: wf_Sat_pre_Future_unfold)
  have ab1: "a1 \<le> b1" using qual_band_fut_le[OF apl] .
  have ab2: "a2 \<le> b2" using qual_band_fut_le[OF aph] .
  have a1m: "in_range a1 (qual_band_fut I obs ?lt (Ranges.Range (seq sat) ?ht))" using apl ab1 by (simp add: in_range_def)
  have a1q: "tp_qualifies I obs a1 ?lt" and a1r: "in_range a1 (Ranges.Range (seq sat) ?ht)" and a1j: "a1 \<le> ?lt"
    using qual_band_fut_in_range[OF wfobs] a1m by auto
  have ial: "tp_qualifies I obs' a1 ?lt" unfolding obs' by (rule approximation_obs_mono[OF wfobs notlit tslo tshi a1q])
  have a1m': "in_range a1 (qual_band_fut I obs' ?lt (Ranges.Range (seq sat) ?ht))"
    using qual_band_fut_in_range[OF Sobs'] ial a1r a1j by auto
  obtain a1' b1' where apl': "qual_band_fut I obs' ?lt (Ranges.Range (seq sat) ?ht) = Ranges.Range a1' b1'"
    using a1m' by (cases "qual_band_fut I obs' ?lt (Ranges.Range (seq sat) ?ht)") (auto simp: in_range_def)
  have a2m: "in_range a2 (qual_band_fut I obs ?ht (Ranges.Range (seq sat) ?ht))" using aph ab2 by (simp add: in_range_def)
  have a2q: "tp_qualifies I obs a2 ?ht" and a2r: "in_range a2 (Ranges.Range (seq sat) ?ht)" and a2j: "a2 \<le> ?ht"
    using qual_band_fut_in_range[OF wfobs] a2m by auto
  have iah: "tp_qualifies I obs' a2 ?ht" unfolding obs' by (rule approximation_obs_mono[OF wfobs notlit tslo tshi a2q])
  have a2m': "in_range a2 (qual_band_fut I obs' ?ht (Ranges.Range (seq sat) ?ht))"
    using qual_band_fut_in_range[OF Sobs'] iah a2r a2j by auto
  obtain a2' b2' where aph': "qual_band_fut I obs' ?ht (Ranges.Range (seq sat) ?ht) = Ranges.Range a2' b2'"
    using a2m' by (cases "qual_band_fut I obs' ?ht (Ranges.Range (seq sat) ?ht)") (auto simp: in_range_def)
  have a2'mem: "in_range a2' (qual_band_fut I obs' ?ht (Ranges.Range (seq sat) ?ht))"
    using aph' qual_band_fut_le[OF aph'] by (simp add: in_range_def)
  have b2'mem: "in_range b2' (qual_band_fut I obs' ?ht (Ranges.Range (seq sat) ?ht))"
    using aph' qual_band_fut_le[OF aph'] by (simp add: in_range_def)
  have seqa2': "seq sat \<le> a2'" using qual_band_fut_in_range[OF Sobs'] a2'mem by (auto simp: in_range_def)
  have b2'ht: "b2' \<le> ?ht" using qual_band_fut_in_range[OF Sobs'] b2'mem by (auto simp: in_range_def)
  have ovc: "overlapping (Ranges.Range a2' b2') (Ranges.Range (seq sat) ?ht) = Ranges.Range a2' b2'"
    using seqa2' b2'ht qual_band_fut_le[OF aph']
    by (simp add: overlapping_def Let_def is_empty_def
                  Min_atLeastAtMost_nat Max_atLeastAtMost_nat)
  have nb: "b2' \<le> highest_out sat" using ncurr by (simp add: new_output_fut_def aph' ovc)
  have nprev: "\<not> new_output_fut sat (qual_band_fut I obs' ?lt (Ranges.Range (seq sat) ?ht))" using False by simp
  have a1'memP: "in_range a1' (qual_band_fut I obs' ?lt (Ranges.Range (seq sat) ?ht))"
    using apl' qual_band_fut_le[OF apl'] by (simp add: in_range_def)
  have b1'memP: "in_range b1' (qual_band_fut I obs' ?lt (Ranges.Range (seq sat) ?ht))"
    using apl' qual_band_fut_le[OF apl'] by (simp add: in_range_def)
  have seqa1': "seq sat \<le> a1'" using qual_band_fut_in_range[OF Sobs'] a1'memP by (auto simp: in_range_def)
  have b1'ht: "b1' \<le> ?ht" using qual_band_fut_in_range[OF Sobs'] b1'memP by (auto simp: in_range_def)
  have ovcP: "overlapping (Ranges.Range a1' b1') (Ranges.Range (seq sat) ?ht) = Ranges.Range a1' b1'"
    using seqa1' b1'ht qual_band_fut_le[OF apl']
    by (simp add: overlapping_def Let_def is_empty_def
                  Min_atLeastAtMost_nat Max_atLeastAtMost_nat)
  have na: "lowest_out sat \<le> a1'" using nprev by (simp add: new_output_fut_def apl' ovcP)
  have gl: "a1' \<le> a1 \<and> b1 \<le> b1'"
    by (rule qual_band_obs_insert_mono_fut[OF wfobs notlit tslo tshi apl apl'[unfolded obs']])
  have gh: "a2' \<le> a2 \<and> b2 \<le> b2'"
    by (rule qual_band_obs_insert_mono_fut[OF wfobs notlit tslo tshi aph aph'[unfolded obs']])
  have a1lo0: "a1 \<le> lowest_out sat" unfolding lo_eq by simp
  have a1lo: "a1' \<le> lowest_out sat" using conjunct1[OF gl] a1lo0 by simp
  have a1'lo_eq: "a1' = lowest_out sat" using a1lo na by simp
  have b2ho0: "highest_out sat \<le> b2" unfolding ho_eq by simp
  have hob2': "highest_out sat \<le> b2'" using conjunct2[OF gh] b2ho0 by simp
  have b2'ho_eq: "b2' = highest_out sat" using nb hob2' by simp
  have e1: "max (min a1' (lowest_out sat)) (seq sat) = lowest_out sat"
    using a1'lo_eq seqlo by simp
  have e2: "min (max b2' (highest_out sat)) ?ht = highest_out sat"
    using b2'ho_eq htho by simp
  have rid: "fst (update_sat Temporal.Future sat (qual_band_fut I obs' ?lt (Ranges.Range (seq sat) ?ht))
                                                 (qual_band_fut I obs' ?ht (Ranges.Range (seq sat) ?ht))) = sat"
    unfolding apl' aph' using e1 e2 by (cases sat) (simp add: update_sat_def Let_def)
  have "wf_Sat Temporal.Future proj I obs' ooov\<alpha> ooov\<beta> v
          (fst (update_sat Temporal.Future sat (qual_band_fut I obs' ?lt (Ranges.Range (seq sat) ?ht))
                                               (qual_band_fut I obs' ?ht (Ranges.Range (seq sat) ?ht))))"
    by (rule update_sat_time_wf_fut[OF wfobs old eok live seqmax obs' notlit tslo tshi])
  hence "wf_Sat Temporal.Future proj I obs' ooov\<alpha> ooov\<beta> v sat" using rid by simp
  thus ?thesis using False by simp
qed

lemma update_sat_time_step_eok_fut:
  assumes wfobs:  "wf_obs_seq obs"
      and old:    "wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v sat"
      and eok:    "sat_endpoints_ok Temporal.Future I obs sat"
      and live:   "\<forall>k\<in>{highest_out sat ..< highest_tp sat}. (proj v, k) \<in> ooov\<alpha>"
      and seqmax: "ts_frozen_fut proj I obs obs' ooov\<alpha> v sat"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
  shows "sat_endpoints_ok Temporal.Future I obs'
           (if new_output_fut sat (qual_band_fut I obs' (lowest_tp sat) (Ranges.Range (seq sat) (highest_tp sat)))
               \<or> new_output_fut sat (qual_band_fut I obs' (highest_tp sat) (Ranges.Range (seq sat) (highest_tp sat)))
            then fst (update_sat Temporal.Future sat (qual_band_fut I obs' (lowest_tp sat) (Ranges.Range (seq sat) (highest_tp sat)))
                                                     (qual_band_fut I obs' (highest_tp sat) (Ranges.Range (seq sat) (highest_tp sat))))
            else sat)"
proof (cases "new_output_fut sat (qual_band_fut I obs' (lowest_tp sat) (Ranges.Range (seq sat) (highest_tp sat)))
               \<or> new_output_fut sat (qual_band_fut I obs' (highest_tp sat) (Ranges.Range (seq sat) (highest_tp sat)))")
  case True
  thus ?thesis
    using update_sat_time_eok_fut[OF wfobs old eok obs' notlit tslo tshi] by simp
next
  case False
  hence ncurr: "\<not> new_output_fut sat (qual_band_fut I obs' (highest_tp sat) (Ranges.Range (seq sat) (highest_tp sat)))" by simp
  let ?lt = "lowest_tp sat" let ?ht = "highest_tp sat"
  from eok obtain a1 b1 a2 b2 where
        apl: "qual_band_fut I obs ?lt (Ranges.Range (seq sat) ?ht) = Ranges.Range a1 b1"
    and aph: "qual_band_fut I obs ?ht (Ranges.Range (seq sat) ?ht) = Ranges.Range a2 b2"
    and lo_pl: "lowest_out sat = a1"
    and ho_pl: "highest_out sat = b2"
    using eok by (auto simp: sat_endpoints_ok_Future_def)
  have lo_eq: "lowest_out sat = max a1 (seq sat)"
    using qual_band_fut_bounds(1)[OF apl] lo_pl by simp
  have ho_eq: "highest_out sat = min b2 ?ht"
    using qual_band_fut_bounds(2)[OF aph] ho_pl by simp
  have a2ho: "a2 \<le> highest_out sat"
    using qual_band_fut_le[OF aph] ho_pl by simp
  have Sobs': "wf_obs_seq obs'" unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  have ab2: "a2 \<le> b2" using qual_band_fut_le[OF aph] .
  have a2m: "in_range a2 (qual_band_fut I obs ?ht (Ranges.Range (seq sat) ?ht))" using aph ab2 by (simp add: in_range_def)
  have a2q: "tp_qualifies I obs a2 ?ht" and a2r: "in_range a2 (Ranges.Range (seq sat) ?ht)" and a2j: "a2 \<le> ?ht"
    using qual_band_fut_in_range[OF wfobs] a2m by auto
  have iah: "tp_qualifies I obs' a2 ?ht" unfolding obs' by (rule approximation_obs_mono[OF wfobs notlit tslo tshi a2q])
  have a2m': "in_range a2 (qual_band_fut I obs' ?ht (Ranges.Range (seq sat) ?ht))"
    using qual_band_fut_in_range[OF Sobs'] iah a2r a2j by auto
  obtain a2' b2' where aph': "qual_band_fut I obs' ?ht (Ranges.Range (seq sat) ?ht) = Ranges.Range a2' b2'"
    using a2m' by (cases "qual_band_fut I obs' ?ht (Ranges.Range (seq sat) ?ht)") (auto simp: in_range_def)
  have a2'mem: "in_range a2' (qual_band_fut I obs' ?ht (Ranges.Range (seq sat) ?ht))"
    using aph' qual_band_fut_le[OF aph'] by (simp add: in_range_def)
  have b2'mem: "in_range b2' (qual_band_fut I obs' ?ht (Ranges.Range (seq sat) ?ht))"
    using aph' qual_band_fut_le[OF aph'] by (simp add: in_range_def)
  have seqa2': "seq sat \<le> a2'" using qual_band_fut_in_range[OF Sobs'] a2'mem by (auto simp: in_range_def)
  have b2'ht: "b2' \<le> ?ht" using qual_band_fut_in_range[OF Sobs'] b2'mem by (auto simp: in_range_def)
  have ovc: "overlapping (Ranges.Range a2' b2') (Ranges.Range (seq sat) ?ht) = Ranges.Range a2' b2'"
    using seqa2' b2'ht qual_band_fut_le[OF aph']
    by (simp add: overlapping_def Let_def is_empty_def
                  Min_atLeastAtMost_nat Max_atLeastAtMost_nat)
  have nb: "b2' \<le> highest_out sat" using ncurr by (simp add: new_output_fut_def aph' ovc)
  have gh: "a2' \<le> a2 \<and> b2 \<le> b2'"
    by (rule qual_band_obs_insert_mono_fut[OF wfobs notlit tslo tshi aph aph'[unfolded obs']])
  have hob2': "highest_out sat \<le> b2'" using conjunct2[OF gh] ho_eq by (metis min.coboundedI1)
  have "sat_endpoints_ok Temporal.Future I obs'
          (fst (update_sat Temporal.Future sat (qual_band_fut I obs' ?lt (Ranges.Range (seq sat) ?ht))
                                               (qual_band_fut I obs' ?ht (Ranges.Range (seq sat) ?ht))))"
    by (rule update_sat_time_eok_fut[OF wfobs old eok obs' notlit tslo tshi])
  moreover have rid: "fst (update_sat Temporal.Future sat (qual_band_fut I obs' ?lt (Ranges.Range (seq sat) ?ht))
                                               (qual_band_fut I obs' ?ht (Ranges.Range (seq sat) ?ht))) = sat"
  proof -
    have preo: "wf_Sat_pre Temporal.Future proj ooov\<alpha> ooov\<beta> v sat" using old by (rule wf_Sat_imp_pre)
    from preo have loho: "lowest_out sat \<le> highest_out sat" and htho: "highest_out sat \<le> ?ht"
      and seqlo: "seq sat \<le> lowest_out sat"
      by (auto simp: wf_Sat_pre_Future_unfold)
    have a1lt: "a1 \<le> b1" using qual_band_fut_le[OF apl] .
    have a1m: "in_range a1 (qual_band_fut I obs ?lt (Ranges.Range (seq sat) ?ht))" using apl a1lt by (simp add: in_range_def)
    have a1q: "tp_qualifies I obs a1 ?lt" and a1r: "in_range a1 (Ranges.Range (seq sat) ?ht)" and a1j: "a1 \<le> ?lt"
      using qual_band_fut_in_range[OF wfobs] a1m by auto
    have ial: "tp_qualifies I obs' a1 ?lt" unfolding obs' by (rule approximation_obs_mono[OF wfobs notlit tslo tshi a1q])
    have a1m': "in_range a1 (qual_band_fut I obs' ?lt (Ranges.Range (seq sat) ?ht))"
      using qual_band_fut_in_range[OF Sobs'] ial a1r a1j by auto
    obtain a1' b1' where apl': "qual_band_fut I obs' ?lt (Ranges.Range (seq sat) ?ht) = Ranges.Range a1' b1'"
      using a1m' by (cases "qual_band_fut I obs' ?lt (Ranges.Range (seq sat) ?ht)") (auto simp: in_range_def)
    have gl: "a1' \<le> a1 \<and> b1 \<le> b1'"
      by (rule qual_band_obs_insert_mono_fut[OF wfobs notlit tslo tshi apl apl'[unfolded obs']])
    have a1lo0: "a1 \<le> lowest_out sat" unfolding lo_eq by simp
    have a1lo: "a1' \<le> lowest_out sat" using conjunct1[OF gl] a1lo0 by simp
    have nprev: "\<not> new_output_fut sat (qual_band_fut I obs' ?lt (Ranges.Range (seq sat) ?ht))" using False by simp
    have a1'memP: "in_range a1' (qual_band_fut I obs' ?lt (Ranges.Range (seq sat) ?ht))"
      using apl' qual_band_fut_le[OF apl'] by (simp add: in_range_def)
    have b1'memP: "in_range b1' (qual_band_fut I obs' ?lt (Ranges.Range (seq sat) ?ht))"
      using apl' qual_band_fut_le[OF apl'] by (simp add: in_range_def)
    have seqa1': "seq sat \<le> a1'" using qual_band_fut_in_range[OF Sobs'] a1'memP by (auto simp: in_range_def)
    have b1'ht: "b1' \<le> ?ht" using qual_band_fut_in_range[OF Sobs'] b1'memP by (auto simp: in_range_def)
    have ovcP: "overlapping (Ranges.Range a1' b1') (Ranges.Range (seq sat) ?ht) = Ranges.Range a1' b1'"
      using seqa1' b1'ht qual_band_fut_le[OF apl']
      by (simp add: overlapping_def Let_def is_empty_def
                    Min_atLeastAtMost_nat Max_atLeastAtMost_nat)
    have na: "lowest_out sat \<le> a1'" using nprev by (simp add: new_output_fut_def apl' ovcP)
    have a1'lo_eq: "a1' = lowest_out sat" using a1lo na by simp
    have b2'ho_eq: "b2' = highest_out sat" using nb hob2' by simp
    have e1: "max (min a1' (lowest_out sat)) (seq sat) = lowest_out sat"
      using a1'lo_eq seqlo by simp
    have e2: "min (max b2' (highest_out sat)) ?ht = highest_out sat"
      using b2'ho_eq htho by simp
    show ?thesis unfolding apl' aph' using e1 e2
      by (cases sat) (simp add: update_sat_def Let_def)
  qed
  ultimately have "sat_endpoints_ok Temporal.Future I obs' sat" by simp
  thus ?thesis using False by simp
qed

lemma split_active_time_wf_fut:
  assumes wfobs: "wf_obs_seq obs"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and sats0wf: "\<forall>s\<in>set sats0. wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v s \<and> sat_endpoints_ok Temporal.Future I obs s
                      \<and> (\<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> ooov\<alpha>) \<and> ts_frozen_fut proj I obs obs' ooov\<alpha> v s"
      and keptwf: "\<forall>s\<in>set kept. wf_Sat Temporal.Future proj I obs' ooov\<alpha> ooov\<beta> v s"
      and updwf:  "\<forall>s\<in>set upd.  wf_Sat Temporal.Future proj I obs' ooov\<alpha> ooov\<beta> v s"
  shows "\<forall>s \<in> set (fst (split_on_opt_time_active Temporal.Future sats0 kept upd acc obs' I))
              \<union> set (fst (snd (split_on_opt_time_active Temporal.Future sats0 kept upd acc obs' I))).
         wf_Sat Temporal.Future proj I obs' ooov\<alpha> ooov\<beta> v s"
proof
  fix s
  assume "s \<in> set (fst (split_on_opt_time_active Temporal.Future sats0 kept upd acc obs' I))
              \<union> set (fst (snd (split_on_opt_time_active Temporal.Future sats0 kept upd acc obs' I)))"
  hence "s \<in> (\<lambda>e. if new_output_fut e (qual_band_fut I obs' (lowest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                      \<or> new_output_fut e (qual_band_fut I obs' (highest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                  then fst (update_sat Temporal.Future e (qual_band_fut I obs' (lowest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                                                      (qual_band_fut I obs' (highest_tp e) (Ranges.Range (seq e) (highest_tp e))))
                  else e) ` set sats0 \<union> set kept \<union> set upd"
    using split_active_set_fut by blast
  thus "wf_Sat Temporal.Future proj I obs' ooov\<alpha> ooov\<beta> v s"
  proof (elim UnE)
    assume "s \<in> (\<lambda>e. if new_output_fut e (qual_band_fut I obs' (lowest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                         \<or> new_output_fut e (qual_band_fut I obs' (highest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                     then fst (update_sat Temporal.Future e (qual_band_fut I obs' (lowest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                                                         (qual_band_fut I obs' (highest_tp e) (Ranges.Range (seq e) (highest_tp e))))
                     else e) ` set sats0"
    then obtain s0 where s0in: "s0 \<in> set sats0"
      and seq: "s = (if new_output_fut s0 (qual_band_fut I obs' (lowest_tp s0) (Ranges.Range (seq s0) (highest_tp s0)))
                          \<or> new_output_fut s0 (qual_band_fut I obs' (highest_tp s0) (Ranges.Range (seq s0) (highest_tp s0)))
                      then fst (update_sat Temporal.Future s0 (qual_band_fut I obs' (lowest_tp s0) (Ranges.Range (seq s0) (highest_tp s0)))
                                                          (qual_band_fut I obs' (highest_tp s0) (Ranges.Range (seq s0) (highest_tp s0))))
                      else s0)" by auto
    have sw: "wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v s0"
     and se: "sat_endpoints_ok Temporal.Future I obs s0"
     and sl: "\<forall>k\<in>{highest_out s0 ..< highest_tp s0}. (proj v, k) \<in> ooov\<alpha>"
     and sm: "ts_frozen_fut proj I obs obs' ooov\<alpha> v s0" using sats0wf s0in by auto
    show "wf_Sat Temporal.Future proj I obs' ooov\<alpha> ooov\<beta> v s"
      unfolding seq by (rule update_sat_time_step_wf_fut[OF wfobs sw se sl sm obs' notlit tslo tshi])
  next
    assume "s \<in> set kept" thus ?thesis using keptwf by blast
  next
    assume "s \<in> set upd" thus ?thesis using updwf by blast
  qed
qed


lemma split_active_time_eok_fut:
  assumes wfobs: "wf_obs_seq obs"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and sats0wf: "\<forall>s\<in>set sats0. wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v s \<and> sat_endpoints_ok Temporal.Future I obs s
                      \<and> (\<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> ooov\<alpha>) \<and> ts_frozen_fut proj I obs obs' ooov\<alpha> v s"
      and kepteok: "\<forall>s\<in>set kept. sat_endpoints_ok Temporal.Future I obs' s"
      and updeok:  "\<forall>s\<in>set upd.  sat_endpoints_ok Temporal.Future I obs' s"
  shows "\<forall>s \<in> set (fst (split_on_opt_time_active Temporal.Future sats0 kept upd acc obs' I))
              \<union> set (fst (snd (split_on_opt_time_active Temporal.Future sats0 kept upd acc obs' I))).
         sat_endpoints_ok Temporal.Future I obs' s"
proof
  fix s
  assume "s \<in> set (fst (split_on_opt_time_active Temporal.Future sats0 kept upd acc obs' I))
              \<union> set (fst (snd (split_on_opt_time_active Temporal.Future sats0 kept upd acc obs' I)))"
  hence "s \<in> (\<lambda>e. if new_output_fut e (qual_band_fut I obs' (lowest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                      \<or> new_output_fut e (qual_band_fut I obs' (highest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                  then fst (update_sat Temporal.Future e (qual_band_fut I obs' (lowest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                                                      (qual_band_fut I obs' (highest_tp e) (Ranges.Range (seq e) (highest_tp e))))
                  else e) ` set sats0 \<union> set kept \<union> set upd"
    using split_active_set_fut by auto
  thus "sat_endpoints_ok Temporal.Future I obs' s"
  proof (elim UnE)
    assume "s \<in> (\<lambda>e. if new_output_fut e (qual_band_fut I obs' (lowest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                         \<or> new_output_fut e (qual_band_fut I obs' (highest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                     then fst (update_sat Temporal.Future e (qual_band_fut I obs' (lowest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                                                         (qual_band_fut I obs' (highest_tp e) (Ranges.Range (seq e) (highest_tp e))))
                     else e) ` set sats0"
    then obtain s0 where s0in: "s0 \<in> set sats0"
      and seq: "s = (if new_output_fut s0 (qual_band_fut I obs' (lowest_tp s0) (Ranges.Range (seq s0) (highest_tp s0)))
                          \<or> new_output_fut s0 (qual_band_fut I obs' (highest_tp s0) (Ranges.Range (seq s0) (highest_tp s0)))
                      then fst (update_sat Temporal.Future s0 (qual_band_fut I obs' (lowest_tp s0) (Ranges.Range (seq s0) (highest_tp s0)))
                                                          (qual_band_fut I obs' (highest_tp s0) (Ranges.Range (seq s0) (highest_tp s0))))
                      else s0)" by auto
    have sw: "wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v s0"
     and se: "sat_endpoints_ok Temporal.Future I obs s0"
     and sl: "\<forall>k\<in>{highest_out s0 ..< highest_tp s0}. (proj v, k) \<in> ooov\<alpha>"
     and sm: "ts_frozen_fut proj I obs obs' ooov\<alpha> v s0" using sats0wf s0in by auto
    show "sat_endpoints_ok Temporal.Future I obs' s"
      unfolding seq by (rule update_sat_time_step_eok_fut[OF wfobs sw se sl sm obs' notlit tslo tshi])
  next
    assume "s \<in> set kept" thus ?thesis using kepteok by blast
  next
    assume "s \<in> set upd" thus ?thesis using updeok by blast
  qed
qed


lemma compute_sat_Inl_seq_fut:
  assumes "compute_sat Temporal.Future i I obs pseq = (Inl seq_val, r)"
  shows "seq_val = Seq i (low (get_pseq Temporal.Future i pseq))"
  using assms by (auto simp: compute_sat_def Let_def split: if_splits)

text \<open>A property \<open>C (lowest_tp s) (seq s)\<close> of a record that only gets easier as the run end moves
  down is closed under merging: the merged record's lowest witness is that of one of the parts, and
  its run end is the lowest.\<close>

lemma merge_sat_seqmax_fut:
  assumes mono: "\<And>l a b. C l a \<Longrightarrow> b \<le> a \<Longrightarrow> C l b"
      and ca: "C (lowest_tp a) (seq a)" and cb: "C (lowest_tp b) (seq b)"
  shows "C (lowest_tp (fst (merge_sat Temporal.Future a b))) (seq (fst (merge_sat Temporal.Future a b)))"
proof -
  have ha: "C (lowest_tp a) (min (seq a) (seq b))" by (rule mono[OF ca]) simp
  have hb: "C (lowest_tp b) (min (seq a) (seq b))" by (rule mono[OF cb]) simp
  have "lowest_tp (fst (merge_sat Temporal.Future a b)) = lowest_tp a \<or> lowest_tp (fst (merge_sat Temporal.Future a b)) = lowest_tp b"
    by (simp add: merge_sat_def Let_def min_def)
  moreover have "seq (fst (merge_sat Temporal.Future a b)) = min (seq a) (seq b)"
    by (simp add: merge_sat_def Let_def)
  ultimately show ?thesis using ha hb by auto
qed

lemma chain_merge_seqmax_fut:
  assumes mono: "\<And>l a b. C l a \<Longrightarrow> b \<le> a \<Longrightarrow> C l b"
      and "C (lowest_tp sat) (seq sat)"
      and "\<forall>s\<in>set xs. C (lowest_tp s) (seq s)"
  shows "C (lowest_tp (fst (chain_merge Temporal.Future sat xs acc))) (seq (fst (chain_merge Temporal.Future sat xs acc)))"
  using assms(2,3)
proof (induct xs arbitrary: sat acc)
  case Nil thus ?case by simp
next
  case (Cons x xs)
  let ?sat' = "fst (merge_sat Temporal.Future sat x)"
  have xm: "C (lowest_tp x) (seq x)" using Cons.prems(2) by simp
  have cov': "C (lowest_tp ?sat') (seq ?sat')" by (rule merge_sat_seqmax_fut[OF mono Cons.prems(1) xm])
  have eq: "fst (chain_merge Temporal.Future sat (x # xs) acc) = fst (chain_merge Temporal.Future ?sat' xs (List.union (snd (merge_sat Temporal.Future sat x)) acc))"
    by (simp add: case_prod_beta)
  have xsm: "\<forall>s\<in>set xs. C (lowest_tp s) (seq s)" using Cons.prems(2) by simp
  show ?case unfolding eq by (rule Cons.hyps[OF cov' xsm])
qed

lemma merge_sat_into_active_seqmax_fut:
  assumes mono: "\<And>l a b. C l a \<Longrightarrow> b \<le> a \<Longrightarrow> C l b"
      and sats: "\<forall>s\<in>set sats. C (lowest_tp s) (seq s)"
      and sat: "C (lowest_tp sat) (seq sat)"
  shows "\<forall>s\<in>set (fst (merge_sat_into_active Temporal.Future sat connects sats)). C (lowest_tp s) (seq s)"
proof -
  have sub: "\<And>P. set (map snd (takeWhile P (zip connects sats))) \<subseteq> set sats"
    by (auto dest!: set_takeWhileD simp: set_zip)
  have subd: "\<And>P Q. set (map snd (takeWhile P (dropWhile Q (zip connects sats)))) \<subseteq> set sats"
    by (auto dest!: set_takeWhileD set_dropWhileD simp: set_zip)
  have subp: "\<And>P Q. set (map snd (dropWhile P (dropWhile Q (zip connects sats)))) \<subseteq> set sats"
    by (auto dest!: set_dropWhileD simp: set_zip)
  let ?connects' = "map snd (takeWhile fst (dropWhile (\<lambda>p. \<not> fst p) (zip connects sats)))"
  have cm: "C (lowest_tp (fst (chain_merge Temporal.Future sat ?connects' []))) (seq (fst (chain_merge Temporal.Future sat ?connects' [])))"
  proof (rule chain_merge_seqmax_fut[where C=C, OF mono sat])
    show "\<forall>s\<in>set ?connects'. C (lowest_tp s) (seq s)"
    proof
      fix s assume "s \<in> set ?connects'"
      hence "s \<in> set sats" using subd[of fst "\<lambda>p. \<not> fst p"] by blast
      thus "C (lowest_tp s) (seq s)" using sats by blast
    qed
  qed
  show ?thesis
  proof (intro ballI)
    fix s assume sin: "s \<in> set (fst (merge_sat_into_active Temporal.Future sat connects sats))"
    from sin[unfolded merge_sat_into_active_def Let_def case_prod_beta fst_conv]
    have "s \<in> set (map snd (takeWhile (\<lambda>p. \<not> fst p) (zip connects sats))) \<or> s = fst (chain_merge Temporal.Future sat ?connects' []) \<or> s \<in> set (map snd (dropWhile fst (dropWhile (\<lambda>p. \<not> fst p) (zip connects sats))))"
      by auto
    then consider "s \<in> set sats" | "s = fst (chain_merge Temporal.Future sat ?connects' [])"
      using sub[of "\<lambda>p. \<not> fst p"] subp[of "fst" "\<lambda>p. \<not> fst p"] by blast
    then show "C (lowest_tp s) (seq s)"
    proof cases
      case 1 thus ?thesis using sats by simp
    next
      case 2 thus ?thesis using cm by simp
    qed
  qed
qed

lemma insert_into_active_inner_seqmax_fut:
  assumes mono: "\<And>l a b. C l a \<Longrightarrow> b \<le> a \<Longrightarrow> C l b"
      and sats: "\<forall>s\<in>set sats. C (lowest_tp s) (seq s)"
      and sat: "C (lowest_tp sat) (seq sat)"
  shows "\<forall>s\<in>set (fst (insert_into_active_inner Temporal.Future sats sat f)). C (lowest_tp s) (seq s)"
proof (cases "list_all Not (map (\<lambda>sa. is_connected Temporal.Future sat sa \<or> is_connected Temporal.Future sa sat) sats)")
  case True
  thus ?thesis unfolding insert_into_active_inner_def Let_def using sats sat by auto
next
  case False
  thus ?thesis unfolding insert_into_active_inner_def Let_def
    using merge_sat_into_active_seqmax_fut[OF mono sats sat] by auto
qed

lemma apply_updates_list_seqmax_fut:
  assumes mono: "\<And>l a b. C l a \<Longrightarrow> b \<le> a \<Longrightarrow> C l b"
      and "\<forall>s\<in>set sats. C (lowest_tp s) (seq s)"
      and "\<forall>s\<in>set updates. C (lowest_tp s) (seq s)"
  shows "\<forall>s\<in>set (fst (apply_updates_list Temporal.Future sats updates res)). C (lowest_tp s) (seq s)"
  using assms(2,3)
proof (induct updates arbitrary: sats res)
  case Nil thus ?case by simp
next
  case (Cons x xs)
  obtain sats' res' where ii: "insert_into_active_inner Temporal.Future sats x False = (sats', res')" by fastforce
  have sx: "C (lowest_tp x) (seq x)" using Cons.prems(2) by simp
  have sats': "\<forall>s\<in>set sats'. C (lowest_tp s) (seq s)"
    using insert_into_active_inner_seqmax_fut[where f=False, OF mono Cons.prems(1) sx] ii by simp
  have xs: "\<forall>s\<in>set xs. C (lowest_tp s) (seq s)" using Cons.prems(2) by simp
  have eq: "fst (apply_updates_list Temporal.Future sats (x # xs) res) = fst (apply_updates_list Temporal.Future sats' xs (res @ res'))"
    using ii by (simp add: case_prod_beta)
  show ?case unfolding eq by (rule Cons.hyps[OF sats' xs])
qed

lemma split_active_time_seqmax_fut:
  assumes "\<forall>s\<in>set sats. C (lowest_tp s) (seq s)"
      and "\<forall>s\<in>set old. C (lowest_tp s) (seq s)"
      and "\<forall>s\<in>set new. C (lowest_tp s) (seq s)"
  shows "(\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Future sats old new acc obs' I)). C (lowest_tp s) (seq s))
       \<and> (\<forall>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Future sats old new acc obs' I))). C (lowest_tp s) (seq s))"
  using assms
proof (induct sats arbitrary: old new acc)
  case Nil thus ?case by simp
next
  case (Cons sat xs)
  let ?prev = "qual_band_fut I obs' (lowest_tp sat) (Ranges.Range (seq sat) (highest_tp sat))"
  let ?curr = "qual_band_fut I obs' (highest_tp sat) (Ranges.Range (seq sat) (highest_tp sat))"
  have p1: "\<forall>s\<in>set xs. C (lowest_tp s) (seq s)" using Cons.prems(1) by simp
  show ?case
  proof (cases "new_output_fut sat ?prev \<or> new_output_fut sat ?curr")
    case True
    obtain sat' out where us: "update_sat Temporal.Future sat ?prev ?curr = (sat', out)" by fastforce
    have ss: "seq sat' = seq sat" using us update_sat_seq[of Temporal.Future sat ?prev ?curr] by simp
    have ls: "lowest_tp sat' = lowest_tp sat" using us update_sat_geom(1)[of Temporal.Future sat ?prev ?curr] by simp
    have seq': "C (lowest_tp sat') (seq sat')" using ss ls Cons.prems(1) by simp
    have p3: "\<forall>s\<in>set (sat' # new). C (lowest_tp s) (seq s)" using Cons.prems(3) seq' by simp
    have eq: "split_on_opt_time_active Temporal.Future (sat # xs) old new acc obs' I = split_on_opt_time_active Temporal.Future xs old (sat' # new) (List.remdups (out @ acc)) obs' I"
      using True us by (simp add: Let_def case_prod_beta)
    show ?thesis unfolding eq by (rule Cons.hyps[OF p1 Cons.prems(2) p3])
  next
    case False
    have p2: "\<forall>s\<in>set (old @ [sat]). C (lowest_tp s) (seq s)" using Cons.prems(1,2) by simp
    have eq: "split_on_opt_time_active Temporal.Future (sat # xs) old new acc obs' I = split_on_opt_time_active Temporal.Future xs (old @ [sat]) new acc obs' I"
      using False by (simp add: Let_def)
    show ?thesis unfolding eq by (rule Cons.hyps[OF p1 p2 Cons.prems(3)])
  qed
qed

lemma split_passive_time_seqmax_fut:
  shows "(\<forall>s\<in>set xs. sequence s \<le> beta_tp s \<and> Q s \<and> C (beta_tp s) (sequence s)) \<Longrightarrow>
         (\<forall>s\<in>set new. C (lowest_tp s) (seq s)) \<Longrightarrow>
         (\<forall>s\<in>set old. sequence s \<le> beta_tp s \<and> Q s \<and> C (beta_tp s) (sequence s)) \<Longrightarrow>
         (\<forall>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Future xs old new acc obs I))). C (lowest_tp s) (seq s))
       \<and> (\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Future xs old new acc obs I)). sequence s \<le> beta_tp s \<and> Q s \<and> C (beta_tp s) (sequence s))"
proof (induction xs arbitrary: old new acc)
  case Nil thus ?case by simp
next
  case (Cons s xs)
  from Cons.prems(1) have Sb: "sequence s \<le> beta_tp s" and qs: "Q s" and rs: "C (beta_tp s) (sequence s)"
    and rest: "\<forall>s'\<in>set xs. sequence s' \<le> beta_tp s' \<and> Q s' \<and> C (beta_tp s') (sequence s')" by auto
  have lowS: "low (get_pseq Temporal.Future (beta_tp s) [sequence s ..< Suc (beta_tp s)]) = sequence s"
    by (simp add: get_pseq_upt_fut[OF Sb] del: upt_Suc)
  obtain seq_sat out where cs: "compute_sat Temporal.Future (beta_tp s) I obs [sequence s ..< Suc (beta_tp s)] = (seq_sat, out)"
    by (cases "compute_sat Temporal.Future (beta_tp s) I obs [sequence s ..< Suc (beta_tp s)]") auto
  show ?case
  proof (cases seq_sat)
    case (Inr sat_val)
    have sh: "sat_val = Sat (beta_tp s) (beta_tp s) (sequence s) (low out) (up out)"
      using compute_sat_Inr_shape_fut[OF cs[unfolded Inr]] lowS by simp
    have svmax: "C (lowest_tp sat_val) (seq sat_val)" using sh rs by simp
    have new': "\<forall>s\<in>set (sat_val # new). C (lowest_tp s) (seq s)" using svmax Cons.prems(2) by auto
    show ?thesis using Cons.IH[OF rest new' Cons.prems(3)] cs Inr by (simp add: Let_def del: upt_Suc)
  next
    case (Inl seq_val)
    have sv: "seq_val = s"
      using compute_sat_Inl_seq_fut[OF cs[unfolded Inl]] lowS by (cases s) simp
    have old': "\<forall>s\<in>set (old @ [seq_val]). sequence s \<le> beta_tp s \<and> Q s \<and> C (beta_tp s) (sequence s)"
      using sv Sb qs rs Cons.prems(3) by auto
    show ?thesis using Cons.IH[OF rest Cons.prems(2) old'] cs Inl by (simp add: Let_def del: upt_Suc)
  qed
qed

text \<open>\<^bold>\<open>What a parked record promises.\<close>  Its witness has no qualifying verdict along the
  alpha verdicts of its key yet (\<open>parked_nq_fut\<close>); and, at a timestamp, no verdict from it newly
  qualifies beyond its run (\<open>parked_ts_bound_fut\<close>).  The operator discharges the latter from the
  cover.\<close>

definition parked_nq_fut :: "('a list \<Rightarrow> 'b list) \<Rightarrow> ('b list \<times> tp) set \<Rightarrow> \<I> \<Rightarrow> obs_seq \<Rightarrow> 'a list \<Rightarrow> Sats \<Rightarrow> bool" where
  "parked_nq_fut proj ooov\<alpha> I obs v sats \<longleftrightarrow> (\<forall>s \<in> set (parked sats). sequence s \<le> beta_tp s \<and>
     (\<forall>q. q \<le> beta_tp s \<longrightarrow> (\<forall>k \<in> {q ..< beta_tp s}. (proj v, k) \<in> ooov\<alpha>) \<longrightarrow> \<not> tp_qualifies I obs q (beta_tp s)))"

definition parked_ts_bound_fut :: "('a list \<Rightarrow> 'b list) \<Rightarrow> ('b list \<times> tp) set \<Rightarrow> \<I> \<Rightarrow> obs_seq \<Rightarrow> 'a list \<Rightarrow> Sats \<Rightarrow> bool" where
  "parked_ts_bound_fut proj ooov\<alpha> I obs' v sats \<longleftrightarrow> (\<forall>s \<in> set (parked sats). sequence s \<le> beta_tp s \<and>
     (\<forall>q. q \<le> beta_tp s \<longrightarrow> (\<forall>k \<in> {q ..< beta_tp s}. (proj v, k) \<in> ooov\<alpha>) \<longrightarrow> tp_qualifies I obs' q (beta_tp s) \<longrightarrow>
          sequence s \<le> q))"

text \<open>\<^bold>\<open>The cover.\<close>  A record may only be asked about the time-points of its region, so every
  open pair that can still become one of its verdicts must end there.  Stated for the chains that
  pass the record's first witness, which are the ones that can leave its region; \<open>OP\<close> is the
  openness of a pair, witness first (in the operator, \<^const>\<open>pair_open\<close>).\<close>

definition covers_fut :: "('a list \<Rightarrow> 'b list) \<Rightarrow> ('b list \<times> tp) set \<Rightarrow> (tp \<Rightarrow> tp \<Rightarrow> bool) \<Rightarrow> 'a list \<Rightarrow> tp \<Rightarrow> tp \<Rightarrow> bool" where
  "covers_fut proj ooov\<alpha> OP v l sq \<longleftrightarrow>
     (\<forall>j i. l \<le> j \<longrightarrow> i \<le> l \<longrightarrow> (\<forall>k \<in> {i ..< j}. (proj v, k) \<in> ooov\<alpha>) \<longrightarrow> OP j i \<longrightarrow> sq \<le> i)"

lemma covers_fut_mono: "covers_fut proj A OP v l sq \<Longrightarrow> sq' \<le> sq \<Longrightarrow> covers_fut proj A OP v l sq'"
  unfolding covers_fut_def by (meson le_trans)

lemma covers_fut_anti: "covers_fut proj A OP v l sq \<Longrightarrow> (\<And>j i. OP' j i \<Longrightarrow> OP j i) \<Longrightarrow> covers_fut proj A OP' v l sq"
  unfolding covers_fut_def by blast

lemma covers_fut_grow:
  "covers_fut proj A OP v l sq \<Longrightarrow>
   (\<And>j i. OP j i \<Longrightarrow> (\<forall>k \<in> {i ..< j}. (proj v, k) \<in> A') \<Longrightarrow> \<forall>k \<in> {i ..< j}. (proj v, k) \<in> A) \<Longrightarrow>
   covers_fut proj A' OP v l sq"
  unfolding covers_fut_def by blast

text \<open>A run end that reaches the stored run covers: the chain of an open pair is live, hence stored.\<close>

lemma covers_fut_run:
  assumes inv: "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> LA k}"
      and dist: "distinct pseq"
      and opl: "\<And>j i. OP j i \<Longrightarrow> \<forall>k. i \<le> k \<and> k < j \<longrightarrow> LA k"
      and R: "sq \<le> low (get_pseq Temporal.Future l pseq)"
  shows "covers_fut proj ooov\<alpha> OP v l sq"
  unfolding covers_fut_def
proof (intro allI impI)
  fix j i assume lj: "l \<le> j" and il: "i \<le> l" and run: "\<forall>k \<in> {i ..< j}. (proj v, k) \<in> ooov\<alpha>"
    and op: "OP j i"
  have rn: "\<forall>k. i \<le> k \<and> k < l \<longrightarrow> (proj v, k) \<in> ooov\<alpha>" using run lj by auto
  have lv: "\<forall>k. i \<le> k \<and> k < l \<longrightarrow> LA k" using opl[OF op] lj by auto
  have "low (get_pseq Temporal.Future l pseq) \<le> i"
    by (rule get_pseq_run_complete_fut[where proj=proj and v=v, OF inv dist rn lv])
  thus "sq \<le> i" using R by simp
qed

definition sats_covered_fut :: "('a list \<Rightarrow> 'b list) \<Rightarrow> ('b list \<times> tp) set \<Rightarrow> (tp \<Rightarrow> tp \<Rightarrow> bool) \<Rightarrow> 'a list \<Rightarrow> Sats \<Rightarrow> bool" where
  "sats_covered_fut proj ooov\<alpha> OP v sats \<longleftrightarrow>
     (\<forall>s \<in> set (active sats). covers_fut proj ooov\<alpha> OP v (lowest_tp s) (seq s)) \<and>
     (\<forall>s \<in> set (parked sats). covers_fut proj ooov\<alpha> OP v (beta_tp s) (sequence s))"

definition sats_cover_fut :: "('a list \<Rightarrow> 'a list) \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> \<I> \<Rightarrow> obs_seq \<Rightarrow> ('a list \<Rightarrow> tp \<Rightarrow> tp \<Rightarrow> bool) \<Rightarrow> ('a list \<Rightarrow> ((('a list) \<Rightarrow> Sats option) \<times> nat list) option) \<Rightarrow> bool" where
  "sats_cover_fut proj ooov\<alpha> I obs OP sats_seqs \<longleftrightarrow>
    (\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow>
        sats_covered_fut proj ooov\<alpha> (OP \<alpha>_key) \<beta>_key sats \<and> parked_nq_fut proj ooov\<alpha> I obs \<beta>_key sats)"

text \<open>The cover survives the collector: it keeps a subset of the records, and openness only shrinks.\<close>

lemma sats_cover_fut_clean:
  assumes sm: "sats_cover_fut proj ooov\<alpha> I obs OP sats_seqs"
      and cu: "clean_up_temporal LB LA back_index sats_seqs = (back_index', sats_seqs')"
      and anti: "\<And>a j i. OP' a j i \<Longrightarrow> OP a j i"
  shows "sats_cover_fut proj ooov\<alpha> I obs OP' sats_seqs'"
  unfolding sats_cover_fut_def
proof (intro allI impI)
  fix \<alpha>_key inner' pseq' \<beta>_key sats'
  assume lk: "sats_seqs' \<alpha>_key = Some (inner', pseq')" and lkb: "inner' \<beta>_key = Some sats'"
  from clean_up_temporal_mapping_lookup[OF cu lk] obtain inner pseq \<beta>s' where
    mp: "sats_seqs \<alpha>_key = Some (inner, pseq)"
    and ci: "(\<beta>s', inner') = clean_up_inner_mapping (LB \<alpha>_key) (back_index_all_\<beta> \<alpha>_key back_index) inner"
    by blast
  from clean_up_inner_mapping_lookup_some[OF ci[symmetric] lkb] obtain sats where
    ib: "inner \<beta>_key = Some sats" and cs: "clean_up_sats (LB \<alpha>_key) \<beta>_key sats = Some (\<beta>_key, sats')"
    by blast
  from clean_up_sats_subset[OF cs] have Asub: "set (active sats') \<subseteq> set (active sats)"
    and Psub: "set (parked sats') \<subseteq> set (parked sats)" by blast+
  have sc: "sats_covered_fut proj ooov\<alpha> (OP \<alpha>_key) \<beta>_key sats" and pn: "parked_nq_fut proj ooov\<alpha> I obs \<beta>_key sats"
    using sm[unfolded sats_cover_fut_def, rule_format, OF mp ib] by blast+
  have sc': "sats_covered_fut proj ooov\<alpha> (OP' \<alpha>_key) \<beta>_key sats'"
    unfolding sats_covered_fut_def
  proof (intro conjI ballI)
    fix s assume "s \<in> set (active sats')"
    hence "covers_fut proj ooov\<alpha> (OP \<alpha>_key) \<beta>_key (lowest_tp s) (seq s)"
      using sc Asub unfolding sats_covered_fut_def by blast
    thus "covers_fut proj ooov\<alpha> (OP' \<alpha>_key) \<beta>_key (lowest_tp s) (seq s)" by (rule covers_fut_anti) (rule anti)
  next
    fix s assume "s \<in> set (parked sats')"
    hence "covers_fut proj ooov\<alpha> (OP \<alpha>_key) \<beta>_key (beta_tp s) (sequence s)"
      using sc Psub unfolding sats_covered_fut_def by blast
    thus "covers_fut proj ooov\<alpha> (OP' \<alpha>_key) \<beta>_key (beta_tp s) (sequence s)" by (rule covers_fut_anti) (rule anti)
  qed
  have pn': "parked_nq_fut proj ooov\<alpha> I obs \<beta>_key sats'"
    using pn Psub unfolding parked_nq_fut_def by blast
  show "sats_covered_fut proj ooov\<alpha> (OP' \<alpha>_key) \<beta>_key sats' \<and> parked_nq_fut proj ooov\<alpha> I obs \<beta>_key sats'"
    using sc' pn' by blast
qed

lemma UNTIL_mono:
  assumes "ooov\<alpha> \<subseteq> ooov\<alpha>'" and "ooov\<beta> \<subseteq> ooov\<beta>'"
  shows "UNTIL I obs attrs ooov\<alpha> ooov\<beta> \<subseteq> UNTIL I obs attrs ooov\<alpha>' ooov\<beta>'"
  using assms by (fastforce simp: UNTIL_def)

lemma UNTIL_obs_mono:
  assumes wfobs:  "wf_obs_seq obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
  shows "UNTIL I obs attrs ooov\<alpha> ooov\<beta> \<subseteq> UNTIL I (insert_into_obsseq tp ts obs) attrs ooov\<alpha> ooov\<beta>"
proof
  fix x assume "x \<in> UNTIL I obs attrs ooov\<alpha> ooov\<beta>"
  then obtain v i j where x: "x = (v, i)" and j: "i \<le> j" "(v, j) \<in> ooov\<beta>"
      "\<forall>k\<in>{i..<j}. (perm_tuple (attrs 2) (attrs 1) v, k) \<in> ooov\<alpha>"
      "tp_qualifies I obs i j"
    by (auto simp: UNTIL_def)
  have "tp_qualifies I (insert_into_obsseq tp ts obs) i j"
    using j(4) by (rule approximation_obs_mono[OF wfobs notlit tslo tshi])
  thus "x \<in> UNTIL I (insert_into_obsseq tp ts obs) attrs ooov\<alpha> ooov\<beta>"
    using x j by (auto simp: UNTIL_def)
qed

lemma UNTIL_delta_wm_core:
  assumes wf: "wf_obs_seq obs"
      and jm: "m \<le> j" and w0j: "w0 \<le> j"
      and q: "tp_qualifies I obs m j"
  shows "wm_until_op I obs w0 \<le> m"
proof -
  have mem_set: "\<forall>l < w0. enat (fst (approximate_ts l obs)) \<le> snd (approximate_ts m obs) + right I"
  proof (intro allI impI)
    fix l assume "l < w0"
    hence lj: "l \<le> j" using w0j by simp
    have "enat (fst (approximate_ts l obs)) \<le> enat (fst (approximate_ts j obs))"
      using conjunct1[OF approximate_ts_mono_wf[OF wf lj]] by simp
    also have "\<dots> \<le> snd (approximate_ts j obs)" by (rule approximate_ts_lo_le_hi[OF wf])
    also have "\<dots> \<le> snd (approximate_ts m obs) + right I"
    proof (cases "j = m \<and> mem 0 I")
      case True thus ?thesis by (simp add: add_increasing2)
    next
      case False
      with q have qr: "snd (approximate_ts j obs) \<le> enat (fst (approximate_ts m obs)) + right I"
        by (auto simp: tp_qualifies_def)
      have "enat (fst (approximate_ts m obs)) + right I \<le> snd (approximate_ts m obs) + right I"
        using approximate_ts_lo_le_hi[OF wf] by (simp add: add_right_mono)
      thus ?thesis using qr by (meson order_trans)
    qed
    finally show "enat (fst (approximate_ts l obs)) \<le> snd (approximate_ts m obs) + right I" .
  qed
  have "m \<in> {x. \<forall>l < w0. enat (fst (approximate_ts l obs)) \<le> snd (approximate_ts x obs) + right I}"
    using mem_set by simp
  thus ?thesis unfolding wm_until_op_def by (rule wellorder_Inf_le1)
qed

lemma wm_until_op_TS_stable:
  assumes wf: "wf_obs_seq obs"
      and pre: "\<And>p. p < w0 \<Longrightarrow> approximate_ts p obs' = approximate_ts p obs"
      and w0pos: "0 < w0"
  shows "wm_until_op I obs w0 = wm_until_op I obs' w0"
proof -
  let ?S = "{i. \<forall>l < w0. enat (fst (approximate_ts l obs)) \<le> snd (approximate_ts i obs) + right I}"
  let ?S' = "{i. \<forall>l < w0. enat (fst (approximate_ts l obs')) \<le> snd (approximate_ts i obs') + right I}"
  have agree: "\<And>x. x < w0 \<Longrightarrow> (x \<in> ?S) = (x \<in> ?S')"
  proof -
    fix x assume xw: "x < w0"
    have fl: "\<And>l. l < w0 \<Longrightarrow> fst (approximate_ts l obs') = fst (approximate_ts l obs)" by (metis pre)
    have sx: "snd (approximate_ts x obs') = snd (approximate_ts x obs)" by (metis pre xw)
    show "(x \<in> ?S) = (x \<in> ?S')" using fl sx by (auto simp: fl sx)
  qed
  have mem: "w0 - 1 \<in> ?S"
  proof (intro CollectI allI impI)
    fix l assume "l < w0"
    hence lj: "l \<le> w0 - 1" using w0pos by simp
    have "enat (fst (approximate_ts l obs)) \<le> enat (fst (approximate_ts (w0 - 1) obs))"
      using conjunct1[OF approximate_ts_mono_wf[OF wf lj]] by simp
    also have "\<dots> \<le> snd (approximate_ts (w0 - 1) obs)" by (rule approximate_ts_lo_le_hi[OF wf])
    also have "\<dots> \<le> snd (approximate_ts (w0 - 1) obs) + right I" by (simp add: add_increasing2)
    finally show "enat (fst (approximate_ts l obs)) \<le> snd (approximate_ts (w0 - 1) obs) + right I" .
  qed
  have w1: "w0 - 1 < w0" using w0pos by simp
  have memS': "w0 - 1 \<in> ?S'" using mem agree[OF w1] by simp
  have neS: "?S \<noteq> {}" and neS': "?S' \<noteq> {}" using mem memS' by auto
  have iS: "Inf ?S \<in> ?S" by (rule Inf_nat_def1[OF neS])
  have iS': "Inf ?S' \<in> ?S'" by (rule Inf_nat_def1[OF neS'])
  have lS: "Inf ?S \<le> w0 - 1" using mem by (simp add: wellorder_Inf_le1)
  have lS': "Inf ?S' \<le> w0 - 1" using memS' by (simp add: wellorder_Inf_le1)
  have "Inf ?S \<in> ?S'" using iS agree[OF le_less_trans[OF lS w1]] by simp
  hence le1: "Inf ?S' \<le> Inf ?S" by (simp add: wellorder_Inf_le1)
  have "Inf ?S' \<in> ?S" using iS' agree[OF le_less_trans[OF lS' w1]] by simp
  hence le2: "Inf ?S \<le> Inf ?S'" by (simp add: wellorder_Inf_le1)
  have "Inf ?S = Inf ?S'" using le1 le2 by simp
  thus ?thesis unfolding wm_until_op_def by simp
qed



lemma get_pseq_Future_shape:
  "\<exists>l. get_pseq Temporal.Future b ps = Ranges.Range l b \<and> l \<le> b"
  by (auto simp: get_pseq_def Let_def)

lemma get_pseq_Future_low_le_set:
  fixes ps :: "nat list"
  assumes dist: "distinct ps"
      and run: "\<forall>k. j \<le> k \<and> k < b \<longrightarrow> k \<in> set ps"
  shows "low (get_pseq Temporal.Future b ps) \<le> j"
proof -
  define V where "V = Pair ([] :: unit list) ` set ps"
  have inv: "set ps = {k. (id ([] :: unit list), k) \<in> V \<and> True}" by (auto simp: V_def)
  have run': "\<forall>k. j \<le> k \<and> k < b \<longrightarrow> (id ([] :: unit list), k) \<in> V" using run by (auto simp: V_def)
  have lv: "\<forall>k. j \<le> k \<and> k < b \<longrightarrow> True" by simp
  show ?thesis
    by (rule get_pseq_run_complete_fut[where proj=id and v="[] :: unit list" and ooov\<alpha>=V and LA="\<lambda>_. True", OF inv dist run' lv])
qed

lemma get_pseq_Future_low_mem_set:
  fixes ps :: "nat list"
  assumes jb: "j < b"
      and lj: "low (get_pseq Temporal.Future b ps) \<le> j"
  shows "j \<in> set ps"
proof -
  define V where "V = Pair ([] :: unit list) ` set ps"
  have inv: "set ps = {k. (id ([] :: unit list), k) \<in> V \<and> True}" by (auto simp: V_def)
  have "(id ([] :: unit list), j) \<in> V"
    by (rule get_pseq_run_alpha_fut[where proj=id and v="[] :: unit list" and LA="\<lambda>_. True", OF inv jb lj])
  thus ?thesis by (auto simp: V_def)
qed


lemma get_pseq_Future_low_ge_max:
  fixes ps :: "nat list"
  assumes sf: "(seqv :: nat) \<le> fix"
      and mx: "seqv = 0 \<or> seqv - 1 \<notin> set ps"
  shows "seqv \<le> low (get_pseq Temporal.Future fix ps)"
proof (cases "seqv = 0")
  case True thus ?thesis by simp
next
  case False
  show ?thesis
  proof (rule ccontr)
    assume "\<not> seqv \<le> low (get_pseq Temporal.Future fix ps)"
    hence lo: "low (get_pseq Temporal.Future fix ps) \<le> seqv - 1" by simp
    have "seqv - 1 < fix" using sf False by simp
    hence "seqv - 1 \<in> set ps" using get_pseq_Future_low_mem_set lo by blast
    thus False using mx False by simp
  qed
qed

lemma pseq_fn_sat_fut_fix:
  fixes ps :: "nat list"
  assumes sf: "seq sat \<le> lowest_tp sat"
      and mx: "seq sat = 0 \<or> seq sat - 1 \<notin> set ps"
  shows "pseq_fn_sat Temporal.Future sat ps
       = Sat (lowest_tp sat) (highest_tp sat) (seq sat) (lowest_out sat) (highest_out sat)"
proof -
  have "seq sat \<le> low (get_pseq Temporal.Future (lowest_tp sat) ps)"
    by (rule get_pseq_Future_low_ge_max[OF sf mx])
  hence m1: "min (seq sat) (low (get_pseq Temporal.Future (lowest_tp sat) ps)) = seq sat"
    by (simp add: min_absorb1)
  show ?thesis by (simp add: pseq_fn_sat_def Let_def m1)
qed


lemma get_pseq_set_cong:
  assumes d1: "distinct ps1" and d2: "distinct ps2" and s: "set ps1 = set ps2"
  shows "get_pseq mode b ps1 = get_pseq mode b ps2"
proof -
  have "sort ps1 = sort ps2"
    using d1 d2 s by (intro sorted_distinct_set_unique) auto
  thus ?thesis unfolding get_pseq_def Let_def by simp
qed


lemma compute_sat_fut_cong:
  assumes "get_pseq Temporal.Future tp ps1 = get_pseq Temporal.Future tp ps2"
  shows "compute_sat Temporal.Future tp I obs ps1 = compute_sat Temporal.Future tp I obs ps2"
  using assms by (simp add: compute_sat_def Let_def)

lemma insert_beta_in_sats_fut_cong:
  assumes "get_pseq Temporal.Future tp ps1 = get_pseq Temporal.Future tp ps2"
  shows "insert_beta_in_sats sats Temporal.Future tp I obs ps1
       = insert_beta_in_sats sats Temporal.Future tp I obs ps2"
  using compute_sat_fut_cong[OF assms] by (simp add: insert_beta_in_sats_def)


lemma alive_act_widen_fut:
  "alive_act L e' \<Longrightarrow> lowest_tp e \<le> lowest_tp e' \<Longrightarrow> highest_tp e' \<le> highest_tp e \<Longrightarrow> alive_act L e"
  unfolding alive_act_def by (meson atLeastAtMost_iff order_trans)

lemma wf_Sats_Future_empty:
  assumes "\<forall>j. (v, j) \<in> ooov\<beta> \<longrightarrow> \<not> L j"
  shows "wf_Sats Temporal.Future L proj I obs ooov\<alpha> ooov\<beta> v (Sats [] [])"
  unfolding wf_Sats_Future_def using assms by (auto simp: SEQ_fut_def live_verdicts_def)

lemma wf_Sats_Future_insert_beta_in_sats:
  assumes wf:       "wf_Sats Temporal.Future L proj I obs ooov\<alpha> ooov\<beta> v sats"
      and pseq_inv: "set pseq = {j. (proj v, j) \<in> ooov\<alpha> \<and> LA j}"
      and pseq_dst: "distinct pseq"
      and wfobs:    "wf_obs_seq obs"
      and aivi:     "L i"
      and reach:    "\<And>q. q \<le> i \<Longrightarrow> tp_qualifies I obs q i \<Longrightarrow> \<forall>k. q \<le> k \<and> k < i \<longrightarrow> (proj v, k) \<in> ooov\<alpha> \<Longrightarrow>
                       \<forall>k. q \<le> k \<and> k < i \<longrightarrow> LA k"
  shows "wf_Sats Temporal.Future L proj I obs ooov\<alpha> (insert (v, i) ooov\<beta>) v
           (fst (insert_beta_in_sats sats Temporal.Future i I obs pseq))"
proof -
  let ?\<beta>' = "insert (v, i) ooov\<beta>"
  let ?B = "live_verdicts L ooov\<beta>"
  let ?B' = "live_verdicts L ?\<beta>'"
  obtain res ov where cs: "compute_sat Temporal.Future i I obs pseq = (res, ov)"
    by (cases "compute_sat Temporal.Future i I obs pseq") auto
  have wf_act: "\<forall>s\<in>set (active sats). wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v s"
    using wf by (simp add: wf_Sats_Future_def)
  have sorted_tp: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (active sats)"
    using wf by (simp add: wf_Sats_Future_def)
  have nov: "\<not> overlap (active sats) Temporal.Future" using wf by (simp add: wf_Sats_Future_def)
  have park_beta\<beta>_base: "\<forall>s\<in>set (parked sats). (v, beta_tp s) \<in> ooov\<beta>" using wf by (simp add: wf_Sats_Future_def)
  have park_beta\<beta>': "\<forall>s\<in>set (parked sats). (v, beta_tp s) \<in> ?\<beta>'" using park_beta\<beta>_base by blast
  have hact: "\<forall>s\<in>set (active sats). alive_act L s" using wf by (simp add: wf_Sats_Future_def)
  have bpark: "\<forall>s\<in>set (parked sats). alive_park L s" using wf by (simp add: wf_Sats_Future_def)
  have c6_base:
    "\<forall>i' j. (v,i',j) \<in> SEQ_fut proj ooov\<alpha> ?B \<longrightarrow>
       (if \<exists>k. (v,k,j) \<in> SEQ_fut proj ooov\<alpha> ?B \<and> tp_qualifies I obs k j
        then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
        else \<exists>s\<in>set (parked sats). beta_tp s = j)"
    using wf unfolding wf_Sats_Future_def by blast
  have wf_act': "\<forall>s\<in>set (active sats). wf_Sat Temporal.Future proj I obs ooov\<alpha> ?\<beta>' v s"
    using wf_act wf_Sat_insert_beta_any_fut by blast
  have seq_eq_off: "\<And>i' j. j \<noteq> i \<Longrightarrow>
      ((v,i',j) \<in> SEQ_fut proj ooov\<alpha> ?B') = ((v,i',j) \<in> SEQ_fut proj ooov\<alpha> ?B)"
    by (auto simp: SEQ_fut_def live_verdicts_def)
  show ?thesis
  proof (cases res)
    case (Inl seq_val)
    have ov_empty: "ov = Empty" using cs Inl by (auto simp: compute_sat_def Let_def split: if_splits)
    have seq_eq: "seq_val = Seq i (low (get_pseq Temporal.Future i pseq))"
      using cs Inl by (auto simp: compute_sat_def Let_def split: if_splits)
    have beta_seq: "beta_tp seq_val = i" using seq_eq by simp
    let ?parked' = "sort_key beta_tp (parked sats @ [seq_val])"
    show ?thesis
    proof (cases "list_ex (\<lambda>s. beta_tp s = beta_tp seq_val) (parked sats)")
      case True
      then obtain s0 where s0: "s0 \<in> set (parked sats)" "beta_tp s0 = beta_tp seq_val"
        by (auto simp: list_ex_iff)
      have in\<beta>: "(v, i) \<in> ooov\<beta>" using park_beta\<beta>_base s0 beta_seq by metis
      have skip: "fst (insert_beta_in_sats sats Temporal.Future i I obs pseq) = sats"
        using cs Inl True by (simp add: insert_beta_in_sats_def insert_into_parked_def Let_def split: prod.split)
      show ?thesis unfolding skip insert_absorb[OF in\<beta>] by (rule wf)
    next
      case False
      have nd0: "\<not> list_ex (\<lambda>s. beta_tp s = beta_tp seq_val) (parked sats)"
        using False by simp
    have result_eq: "fst (insert_beta_in_sats sats Temporal.Future i I obs pseq)
                   = Sats (active sats) ?parked'"
      using cs Inl by (simp add: insert_beta_in_sats_def insert_into_parked_def nd0 Let_def split: prod.split)
    have fresh': "\<forall>s\<in>set (parked sats). beta_tp s \<noteq> beta_tp seq_val"
      using nd0 by (auto simp: list_ex_iff)
    let ?ys = "parked sats @ [seq_val]"
    have set_parked'_eq: "set ?parked' = insert seq_val (set (parked sats))" by simp
    have cs_Inl: "compute_sat Temporal.Future i I obs pseq = (Inl seq_val, ov)" using cs Inl by simp
    have no_out_i: "\<not> (\<exists>k. (v,k,i) \<in> SEQ_fut proj ooov\<alpha> ?\<beta>'
                         \<and> tp_qualifies I obs k i)"
      by (rule compute_sat_Inl_no_out_fut[where proj=proj and v=v and LA=LA, OF cs_Inl wfobs pseq_inv pseq_dst reach])
    have c6: "\<forall>i' j. (v,i',j) \<in> SEQ_fut proj ooov\<alpha> ?B' \<longrightarrow>
                (if \<exists>k. (v,k,j) \<in> SEQ_fut proj ooov\<alpha> ?B' \<and> tp_qualifies I obs k j
                 then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
                 else \<exists>s\<in>set ?parked'. beta_tp s = j)"
    proof (intro allI impI)
      fix i' j assume seqj: "(v,i',j) \<in> SEQ_fut proj ooov\<alpha> ?B'"
      show "(if \<exists>k. (v,k,j) \<in> SEQ_fut proj ooov\<alpha> ?B' \<and> tp_qualifies I obs k j
             then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
             else \<exists>s\<in>set ?parked'. beta_tp s = j)"
      proof (cases "j = i")
        case True
        have nocond: "\<not> (\<exists>k. (v,k,j) \<in> SEQ_fut proj ooov\<alpha> ?B' \<and> tp_qualifies I obs k j)"
        proof (rule notI)
          assume "\<exists>k. (v,k,j) \<in> SEQ_fut proj ooov\<alpha> ?B' \<and> tp_qualifies I obs k j"
          then obtain k where kk: "(v,k,j) \<in> SEQ_fut proj ooov\<alpha> ?B'" and qk: "tp_qualifies I obs k j" by blast
          have "(v,k,i) \<in> SEQ_fut proj ooov\<alpha> ?\<beta>'" using kk True by (auto simp: SEQ_fut_def)
          thus False using no_out_i qk True by auto
        qed
        have "seq_val \<in> set ?parked' \<and> beta_tp seq_val = j"
          using set_parked'_eq beta_seq True by simp
        hence "\<exists>s\<in>set ?parked'. beta_tp s = j" by blast
        thus ?thesis using nocond by argo
      next
        case False
        have eq_tuple: "(v,i',j) \<in> SEQ_fut proj ooov\<alpha> ?B"
          using seqj seq_eq_off[OF False] by simp
        have cond_eq: "(\<exists>k. (v,k,j) \<in> SEQ_fut proj ooov\<alpha> ?B' \<and> tp_qualifies I obs k j)
                     = (\<exists>k. (v,k,j) \<in> SEQ_fut proj ooov\<alpha> ?B \<and> tp_qualifies I obs k j)"
          using seq_eq_off[OF False] by blast
        from c6_base eq_tuple
        have base: "(if \<exists>k. (v,k,j) \<in> SEQ_fut proj ooov\<alpha> ?B \<and> tp_qualifies I obs k j
                     then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
                     else \<exists>s\<in>set (parked sats). beta_tp s = j)" by blast
        show ?thesis
        proof (cases "\<exists>k. (v,k,j) \<in> SEQ_fut proj ooov\<alpha> ?B \<and> tp_qualifies I obs k j")
          case True
          with base have "\<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}" by simp
          thus ?thesis using True cond_eq by simp
        next
          case False
          with base have "\<exists>s\<in>set (parked sats). beta_tp s = j" by simp
          hence wpark': "\<exists>s\<in>set ?parked'. beta_tp s = j" using set_parked'_eq by auto
          have ncond': "\<not> (\<exists>k. (v,k,j) \<in> SEQ_fut proj ooov\<alpha> ?B' \<and> tp_qualifies I obs k j)"
            using False cond_eq by simp
          from wpark' show ?thesis using ncond' by argo
        qed
      qed
    qed
    have eok_act': "\<forall>s\<in>set (active sats). sat_endpoints_ok Temporal.Future I obs s" using wf by (simp add: wf_Sats_Future_def)
    have run_park': "\<forall>s\<in>set (parked sats). \<forall>k\<in>{sequence s ..< beta_tp s}. (proj v, k) \<in> ooov\<alpha>"
      using wf by (simp add: wf_Sats_Future_def)
    have run_seqval: "\<forall>k\<in>{sequence seq_val ..< beta_tp seq_val}. (proj v, k) \<in> ooov\<alpha>"
    proof -
      have sq: "seq_val = Seq i (low (get_pseq Temporal.Future i pseq))"
        using cs_Inl by (auto simp: compute_sat_def Let_def split: if_splits)
      show ?thesis unfolding sq Seq.sel
      proof
        fix k assume "k \<in> {low (get_pseq Temporal.Future i pseq) ..< i}"
        hence "k < i" and "low (get_pseq Temporal.Future i pseq) \<le> k" by auto
        thus "(proj v, k) \<in> ooov\<alpha>" using get_pseq_run_alpha_fut[where proj=proj and v=v, OF pseq_inv] by blast
      qed
    qed
    have c_run: "\<forall>s\<in>set ?parked'. \<forall>k\<in>{sequence s ..< beta_tp s}. (proj v, k) \<in> ooov\<alpha>"
      using run_park' run_seqval set_parked'_eq by auto
    have c8_inl: "\<forall>s\<in>set ?parked'. (v, beta_tp s) \<in> ?\<beta>'"
      using park_beta\<beta>' set_parked'_eq beta_seq by auto
    have c9inl: "\<forall>s\<in>set (active sats). \<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> ooov\<alpha>" using wf by (simp add: wf_Sats_Future_def)
    (* c11: the fresh parked cell is the live witness i; the rest carry the assumption *)
    have c11: "\<forall>s\<in>set ?parked'. alive_park L s"
      using bpark set_parked'_eq beta_seq aivi by (auto simp: alive_park_def)
    show ?thesis
      unfolding result_eq wf_Sats_Future_def Sats.sel
      using wf_act' sorted_tp nov eok_act' c_run c8_inl c6 c9inl hact c11 by blast
    qed
  next
    case (Inr lone)
    have cs_Inr: "compute_sat Temporal.Future i I obs pseq = (Inr lone, ov)" using cs Inr by simp
    have wf_lone': "wf_Sat Temporal.Future proj I obs ooov\<alpha> ?\<beta>' v lone"
      by (rule compute_sat_Inr_wf_Sat_Future[where proj=proj and v=v and LA=LA, OF cs_Inr wfobs pseq_inv pseq_dst reach])
    from compute_sat_Inr_shape_fut[OF cs_Inr]
    have lone_shape: "lone = Sat i i (low (get_pseq Temporal.Future i pseq)) (low ov) (up ov)" by simp
    have lone_lt: "lowest_tp lone = i" and lone_ht: "highest_tp lone = i" by (simp_all add: lone_shape)
    have ah_lone: "alive_act L lone" using aivi lone_lt lone_ht by (simp add: alive_act_def)
    have single': "highest_tp lone = lowest_tp lone" using lone_lt lone_ht by simp
    have eok_lone: "sat_endpoints_ok Temporal.Future I obs lone"
      by (rule compute_sat_Inr_endpoints_fut[OF cs_Inr])
    have eok_act'': "\<forall>s\<in>set (active sats). sat_endpoints_ok Temporal.Future I obs s" using wf by (simp add: wf_Sats_Future_def)
    have run_park'': "\<forall>s\<in>set (parked sats). \<forall>k\<in>{sequence s ..< beta_tp s}. (proj v, k) \<in> ooov\<alpha>"
      using wf by (simp add: wf_Sats_Future_def)
    have live_act: "\<forall>s\<in>set (active sats). \<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> ooov\<alpha>"
      using wf by (simp add: wf_Sats_Future_def)
    have live_lone: "\<forall>k\<in>{highest_out lone ..< highest_tp lone}. (proj v, k) \<in> ooov\<alpha>"
    proof -
      have run: "\<forall>k\<in>{seq lone ..< lowest_tp lone}. (proj v, k) \<in> ooov\<alpha>"
        using wf_lone' by (auto simp: wf_Sat_Future_def wf_Sat_pre_def)
      have b1: "seq lone \<le> lowest_out lone" and b2: "lowest_out lone \<le> highest_out lone"
        using wf_lone' by (auto simp: wf_Sat_Future_def wf_Sat_pre_def)
      have slo: "seq lone \<le> highest_out lone" using b1 b2 by linarith
      show ?thesis using run slo lone_lt lone_ht by force
    qed
    (* lone produces output exactly at tp i: active_beta over ?\<beta>' holds at i *)
    have lone_out: "{lowest_out lone..highest_out lone}
          = {q. \<exists>j'. (v,q,j') \<in> SEQ_fut proj ooov\<alpha> ?\<beta>' \<and> lowest_tp lone \<le> j' \<and> j' \<le> highest_tp lone
                     \<and> tp_qualifies I obs q j'}"
      using wf_lone' by (simp add: wf_Sat_Future_def)
    have lone_lohi: "lowest_out lone \<le> highest_out lone"
      using wf_lone' by (simp add: wf_Sat_Future_def wf_Sat_pre_def)
    have cond_i: "\<exists>k. (v,k,i) \<in> SEQ_fut proj ooov\<alpha> ?\<beta>' \<and> tp_qualifies I obs k i"
    proof -
      have "lowest_out lone \<in> {lowest_out lone..highest_out lone}" using lone_lohi by simp
      with lone_out obtain j' where
        H: "(v, lowest_out lone, j') \<in> SEQ_fut proj ooov\<alpha> ?\<beta>' \<and> lowest_tp lone \<le> j' \<and> j' \<le> highest_tp lone
            \<and> tp_qualifies I obs (lowest_out lone) j'" by blast
      have "j' = i" using H lone_lt lone_ht by simp
      with H show ?thesis by auto
    qed
    have result_eq: "fst (insert_beta_in_sats sats Temporal.Future i I obs pseq)
                   = Sats (fst (insert_into_active_inner Temporal.Future (active sats) lone True)) (parked sats)"
      using cs_Inr
      by (simp add: insert_beta_in_sats_def insert_into_active_def Let_def split: prod.split)
    let ?conn = "map (\<lambda>sa. is_connected Temporal.Future lone sa \<or> is_connected Temporal.Future sa lone) (active sats)"
    show ?thesis
    proof (cases "list_all Not ?conn")
      case True
      have no_conn: "\<forall>s\<in>set (active sats). \<not> is_connected Temporal.Future lone s \<and> \<not> is_connected Temporal.Future s lone"
        using True by (auto simp: list_all_iff)
      have inner_eq: "fst (insert_into_active_inner Temporal.Future (active sats) lone True)
                    = sort_key highest_tp (active sats @ [lone])"
        using True by (simp add: insert_into_active_inner_def Let_def)
      have set_act'_eq: "set (sort_key highest_tp (active sats @ [lone])) = insert lone (set (active sats))" by simp
      have dr': "\<forall>s\<in>set (active sats). highest_tp lone < lowest_tp s \<or> highest_tp s < lowest_tp lone"
      proof
        fix s assume s_in: "s \<in> set (active sats)"
        have wfs': "wf_Sat Temporal.Future proj I obs ooov\<alpha> ?\<beta>' v s" using wf_act' s_in by blast
        have nc: "\<not> is_connected Temporal.Future lone s" using no_conn s_in by blast
        show "highest_tp lone < lowest_tp s \<or> highest_tp s < lowest_tp lone"
          by (rule no_conn_single_imp_off_region[OF wfs' wf_lone' single' nc])
      qed
      from wf_Sats_insert_into_active_no_overlap_struct[OF wf_act' sorted_tp nov wf_lone' no_conn dr']
      have c1: "\<forall>s\<in>set (sort_key highest_tp (active sats @ [lone])). wf_Sat Temporal.Future proj I obs ooov\<alpha> ?\<beta>' v s"
        and c2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (sort_key highest_tp (active sats @ [lone]))"
        and c4: "\<not> overlap (sort_key highest_tp (active sats @ [lone])) Temporal.Future" by auto
      have c6: "\<forall>i' j. (v,i',j) \<in> SEQ_fut proj ooov\<alpha> ?B' \<longrightarrow>
                  (if \<exists>k. (v,k,j) \<in> SEQ_fut proj ooov\<alpha> ?B' \<and> tp_qualifies I obs k j
                   then \<exists>s\<in>set (sort_key highest_tp (active sats @ [lone])). j \<in> {lowest_tp s..highest_tp s}
                   else \<exists>s\<in>set (parked sats). beta_tp s = j)"
      proof (intro allI impI)
        fix i' j assume seqj: "(v,i',j) \<in> SEQ_fut proj ooov\<alpha> ?B'"
        show "(if \<exists>k. (v,k,j) \<in> SEQ_fut proj ooov\<alpha> ?B' \<and> tp_qualifies I obs k j
               then \<exists>s\<in>set (sort_key highest_tp (active sats @ [lone])). j \<in> {lowest_tp s..highest_tp s}
               else \<exists>s\<in>set (parked sats). beta_tp s = j)"
        proof (cases "j = i")
          case True
          have condj: "\<exists>k. (v,k,j) \<in> SEQ_fut proj ooov\<alpha> ?B' \<and> tp_qualifies I obs k j"
          proof -
            from cond_i obtain k where H: "(v,k,i) \<in> SEQ_fut proj ooov\<alpha> ?\<beta>'" "tp_qualifies I obs k i" by blast
            have "L i" by (rule aivi)
            hence "(v,k,i) \<in> SEQ_fut proj ooov\<alpha> ?B'" using H by (auto simp: SEQ_fut_def live_verdicts_def)
            thus ?thesis using H True by auto
          qed
          have "lone \<in> set (sort_key highest_tp (active sats @ [lone])) \<and> j \<in> {lowest_tp lone..highest_tp lone}"
            using set_act'_eq lone_lt lone_ht True by simp
          hence "\<exists>s\<in>set (sort_key highest_tp (active sats @ [lone])). j \<in> {lowest_tp s..highest_tp s}" by blast
          thus ?thesis using condj by simp
        next
          case False
          have eq_tuple: "(v,i',j) \<in> SEQ_fut proj ooov\<alpha> ?B" using seqj seq_eq_off[OF False] by simp
          have cond_eq: "(\<exists>k. (v,k,j) \<in> SEQ_fut proj ooov\<alpha> ?B' \<and> tp_qualifies I obs k j)
                       = (\<exists>k. (v,k,j) \<in> SEQ_fut proj ooov\<alpha> ?B \<and> tp_qualifies I obs k j)"
            using seq_eq_off[OF False] by blast
          from c6_base eq_tuple
          have base: "(if \<exists>k. (v,k,j) \<in> SEQ_fut proj ooov\<alpha> ?B \<and> tp_qualifies I obs k j
                       then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
                       else \<exists>s\<in>set (parked sats). beta_tp s = j)" by blast
          show ?thesis
          proof (cases "\<exists>k. (v,k,j) \<in> SEQ_fut proj ooov\<alpha> ?B \<and> tp_qualifies I obs k j")
            case True
            with base have "\<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}" by simp
            hence "\<exists>s\<in>set (sort_key highest_tp (active sats @ [lone])). j \<in> {lowest_tp s..highest_tp s}"
              using set_act'_eq by auto
            thus ?thesis using True cond_eq by simp
          next
            case False
            with base have wpark: "\<exists>s\<in>set (parked sats). beta_tp s = j" by simp
            have ncond': "\<not> (\<exists>k. (v,k,j) \<in> SEQ_fut proj ooov\<alpha> ?B' \<and> tp_qualifies I obs k j)"
              using False cond_eq by simp
            from wpark show ?thesis using ncond' by auto
          qed
        qed
      qed
      have c_eok: "\<forall>s\<in>set (sort_key highest_tp (active sats @ [lone])). sat_endpoints_ok Temporal.Future I obs s"
        using eok_act'' eok_lone set_act'_eq by auto
      have c9no: "\<forall>s\<in>set (sort_key highest_tp (active sats @ [lone])). \<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> ooov\<alpha>"
        using live_act live_lone set_act'_eq by auto
      (* c10: lone is the live witness i; the rest carry the assumption *)
      have cc10: "\<forall>s\<in>set (sort_key highest_tp (active sats @ [lone])). alive_act L s"
        using hact set_act'_eq ah_lone by auto
      show ?thesis
        unfolding result_eq inner_eq wf_Sats_Future_def Sats.sel
        using c1 c2 c4 c_eok run_park'' park_beta\<beta>' c6 c9no cc10 bpark by blast
    next
      case False
      have conn_ex: "\<exists>s\<in>set (active sats). is_connected Temporal.Future lone s \<or> is_connected Temporal.Future s lone"
        using False by (auto simp: list_all_iff)
      have inner_eq: "fst (insert_into_active_inner Temporal.Future (active sats) lone True)
                    = fst (merge_sat_into_active Temporal.Future lone ?conn (active sats))"
        using False by (simp add: insert_into_active_inner_def Let_def)
      let ?mid = "map snd (takeWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats))))"
      have mid_sub: "set ?mid \<subseteq> set (active sats)"
      proof
        fix m' assume "m' \<in> set ?mid"
        then obtain b where "(b,m') \<in> set (takeWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats))))" by auto
        hence "(b,m') \<in> set (zip ?conn (active sats))"
          by (meson set_dropWhileD set_takeWhileD)
        thus "m' \<in> set (active sats)" by (rule set_zip_rightD)
      qed
      have wf_mid': "\<forall>x\<in>set ?mid. wf_Sat Temporal.Future proj I obs ooov\<alpha> ?\<beta>' v x"
        using wf_act' mid_sub by blast
      have conn_mid: "\<forall>x\<in>set ?mid. is_connected Temporal.Future lone x \<or> is_connected Temporal.Future x lone"
      proof
        fix m' assume "m' \<in> set ?mid"
        then obtain b where bm: "(b,m') \<in> set (takeWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats))))" by auto
        from set_takeWhileD[OF bm] have bt: "b" and ind: "(b,m') \<in> set (dropWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats)))" by auto
        from ind set_dropWhile_subset have "(b,m') \<in> set (zip ?conn (active sats))" by fast
        then have "b = (is_connected Temporal.Future lone m' \<or> is_connected Temporal.Future m' lone)" by (rule in_zip_map_self)
        with bt show "is_connected Temporal.Future lone m' \<or> is_connected Temporal.Future m' lone" by simp
      qed
      have single': "lowest_tp lone = highest_tp lone" using lone_lt lone_ht by simp
      have cc_wf: "wf_Sat Temporal.Future proj I obs ooov\<alpha> ?\<beta>' v (fst (chain_merge Temporal.Future lone ?mid []))"
        by (rule chain_merge_wf_fut[OF wf_lone' wf_mid' conn_mid wfobs])
      from wf_Sats_insert_into_active_merge_struct[OF wf_act' sorted_tp nov cc_wf wf_lone' wfobs conn_ex eok_lone eok_act'']
      have c1: "\<forall>s\<in>set (fst (merge_sat_into_active Temporal.Future lone ?conn (active sats))).
                  wf_Sat Temporal.Future proj I obs ooov\<alpha> ?\<beta>' v s"
        and c2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (fst (merge_sat_into_active Temporal.Future lone ?conn (active sats)))"
        and c4: "\<not> overlap (fst (merge_sat_into_active Temporal.Future lone ?conn (active sats))) Temporal.Future" by auto
      let ?res = "fst (merge_sat_into_active Temporal.Future lone ?conn (active sats))"
      let ?cc = "fst (chain_merge Temporal.Future lone ?mid [])"
      have meq: "?res = (map snd (takeWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats))))
                        @ [?cc]
                        @ (map snd (dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats)))))"
        by (simp add: merge_sat_into_active_def Let_def split: prod.split)
      have split3: "(map snd (takeWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats)))) @ ?mid
                  @ (map snd (dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats))))) = active sats"
        using active_split3[of ?conn "active sats"] by simp
      have cc_lt: "lowest_tp ?cc = fold min (map lowest_tp ?mid) (lowest_tp lone)" by (rule chain_merge_lowest_tp)
      have cc_ht: "highest_tp ?cc = fold max (map highest_tp ?mid) (highest_tp lone)" by (rule chain_merge_highest_tp)
      have cc_in: "?cc \<in> set ?res" using meq by simp
      have reg_lift: "\<And>j. (\<exists>s\<in>set (active sats). lowest_tp s \<le> j \<and> j \<le> highest_tp s) \<or> j = i
                      \<Longrightarrow> \<exists>s\<in>set ?res. j \<in> {lowest_tp s..highest_tp s}"
      proof -
        fix j assume "(\<exists>s\<in>set (active sats). lowest_tp s \<le> j \<and> j \<le> highest_tp s) \<or> j = i"
        thus "\<exists>s\<in>set ?res. j \<in> {lowest_tp s..highest_tp s}"
        proof
          assume "\<exists>s\<in>set (active sats). lowest_tp s \<le> j \<and> j \<le> highest_tp s"
          then obtain s where sin: "s\<in>set (active sats)" and sj: "lowest_tp s \<le> j" "j \<le> highest_tp s" by blast
          from sin have "s \<in> set (map snd (takeWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats))))
                       \<or> s \<in> set ?mid
                       \<or> s \<in> set (map snd (dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats)))))"
            using split3 by auto (metis (no_types, lifting) Un_iff list.set_map set_append)
          thus ?thesis
          proof (elim disjE)
            assume "s \<in> set (map snd (takeWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats))))"
            hence "s \<in> set ?res" using meq by simp
            thus ?thesis using sj by auto
          next
            assume smid: "s \<in> set ?mid"
            have "lowest_tp ?cc \<le> lowest_tp s"
              using cc_lt fold_min_le_elem[OF smid, of lowest_tp "lowest_tp lone"] by simp
            moreover have "highest_tp s \<le> highest_tp ?cc"
              using cc_ht fold_max_ge_elem[OF smid, of highest_tp "highest_tp lone"] by simp
            ultimately have "j \<in> {lowest_tp ?cc..highest_tp ?cc}" using sj by simp
            thus ?thesis using cc_in by blast
          next
            assume "s \<in> set (map snd (dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats)))))"
            hence "s \<in> set ?res" using meq by simp
            thus ?thesis using sj by auto
          qed
        next
          assume "j = i"
          have "lowest_tp ?cc \<le> i"
            using cc_lt lone_lt fold_min_le_base[of "map lowest_tp ?mid" "lowest_tp lone"] by simp
          moreover have "i \<le> highest_tp ?cc"
            using cc_ht lone_ht fold_max_ge_base[of "highest_tp lone" "map highest_tp ?mid"] by simp
          ultimately have "j \<in> {lowest_tp ?cc..highest_tp ?cc}" using \<open>j = i\<close> by simp
          thus ?thesis using cc_in by blast
        qed
      qed
      have c6: "\<forall>i' j. (v,i',j) \<in> SEQ_fut proj ooov\<alpha> ?B' \<longrightarrow>
                  (if \<exists>k. (v,k,j) \<in> SEQ_fut proj ooov\<alpha> ?B' \<and> tp_qualifies I obs k j
                   then \<exists>s\<in>set ?res. j \<in> {lowest_tp s..highest_tp s}
                   else \<exists>s\<in>set (parked sats). beta_tp s = j)"
      proof (intro allI impI)
        fix i' j assume seqj: "(v,i',j) \<in> SEQ_fut proj ooov\<alpha> ?B'"
        show "(if \<exists>k. (v,k,j) \<in> SEQ_fut proj ooov\<alpha> ?B' \<and> tp_qualifies I obs k j
               then \<exists>s\<in>set ?res. j \<in> {lowest_tp s..highest_tp s}
               else \<exists>s\<in>set (parked sats). beta_tp s = j)"
        proof (cases "j = i")
          case True
          have condj: "\<exists>k. (v,k,j) \<in> SEQ_fut proj ooov\<alpha> ?B' \<and> tp_qualifies I obs k j"
          proof -
            from cond_i obtain k where H: "(v,k,i) \<in> SEQ_fut proj ooov\<alpha> ?\<beta>'" "tp_qualifies I obs k i" by blast
            have "L i" by (rule aivi)
            hence "(v,k,i) \<in> SEQ_fut proj ooov\<alpha> ?B'" using H by (auto simp: SEQ_fut_def live_verdicts_def)
            thus ?thesis using H True by auto
          qed
          have "\<exists>s\<in>set ?res. j \<in> {lowest_tp s..highest_tp s}" using reg_lift True by blast
          thus ?thesis using condj by simp
        next
          case False
          have eq_tuple: "(v,i',j) \<in> SEQ_fut proj ooov\<alpha> ?B" using seqj seq_eq_off[OF False] by simp
          have cond_eq: "(\<exists>k. (v,k,j) \<in> SEQ_fut proj ooov\<alpha> ?B' \<and> tp_qualifies I obs k j)
                       = (\<exists>k. (v,k,j) \<in> SEQ_fut proj ooov\<alpha> ?B \<and> tp_qualifies I obs k j)"
            using seq_eq_off[OF False] by blast
          from c6_base eq_tuple
          have base: "(if \<exists>k. (v,k,j) \<in> SEQ_fut proj ooov\<alpha> ?B \<and> tp_qualifies I obs k j
                       then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
                       else \<exists>s\<in>set (parked sats). beta_tp s = j)" by blast
          show ?thesis
          proof (cases "\<exists>k. (v,k,j) \<in> SEQ_fut proj ooov\<alpha> ?B \<and> tp_qualifies I obs k j")
            case True
            with base have "\<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}" by simp
            hence "\<exists>s\<in>set ?res. j \<in> {lowest_tp s..highest_tp s}" using reg_lift by auto
            thus ?thesis using True cond_eq by simp
          next
            case False
            with base have wpark: "\<exists>s\<in>set (parked sats). beta_tp s = j" by simp
            have ncond': "\<not> (\<exists>k. (v,k,j) \<in> SEQ_fut proj ooov\<alpha> ?B' \<and> tp_qualifies I obs k j)"
              using False cond_eq by simp
            from wpark show ?thesis using ncond' by auto
          qed
        qed
      qed
      have eok_mid: "\<forall>e\<in>insert lone (set ?mid). sat_endpoints_ok Temporal.Future I obs e"
        using eok_lone eok_act'' mid_sub by auto
      have eok_cc: "sat_endpoints_ok Temporal.Future I obs ?cc"
        by (rule chain_merge_endpoints_fut[OF wfobs cc_wf eok_mid])
      have c_eok: "\<forall>s\<in>set ?res. sat_endpoints_ok Temporal.Future I obs s"
        unfolding meq using eok_act'' eok_cc
        by (auto dest!: set_zip_rightD set_takeWhileD set_dropWhile_subset[THEN subsetD])
      have c9mrg: "\<forall>s\<in>set (fst (merge_sat_into_active Temporal.Future lone ?conn (active sats))). \<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> ooov\<alpha>"
      proof -
        let ?preM = "map snd (takeWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats)))"
        let ?postM = "map snd (dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats))))"
        have meq_h: "fst (merge_sat_into_active Temporal.Future lone ?conn (active sats)) = ?preM @ [fst (chain_merge Temporal.Future lone ?mid [])] @ ?postM"
          by (simp add: merge_sat_into_active_def Let_def split: prod.split)
        have sp: "?preM @ ?mid @ ?postM = active sats" using active_split3[of ?conn "active sats"] by simp
        have pre_sub: "set ?preM \<subseteq> set (active sats)"
        proof -
          have "set ?preM \<subseteq> set (?preM @ ?mid @ ?postM)" by auto
          thus ?thesis using sp by simp
        qed
        have post_sub: "set ?postM \<subseteq> set (active sats)"
        proof -
          have "set ?postM \<subseteq> set (?preM @ ?mid @ ?postM)" by auto
          thus ?thesis using sp by simp
        qed
        have live_mid: "\<forall>s\<in>set ?mid. \<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> ooov\<alpha>" using live_act mid_sub by blast
        have live_cc: "\<forall>k\<in>{highest_out (fst (chain_merge Temporal.Future lone ?mid [])) ..< highest_tp (fst (chain_merge Temporal.Future lone ?mid []))}. (proj v, k) \<in> ooov\<alpha>"
          by (rule chain_merge_run_covered_fut[where proj=proj and v=v, OF live_lone live_mid])
        show ?thesis unfolding meq_h using live_act live_cc pre_sub post_sub by auto
      qed
      (* c10: the merged cell spans the live lone witness; pre/post carry *)
      have cc10: "\<forall>s\<in>set ?res. alive_act L s"
      proof -
        have cc_ge: "alive_act L ?cc"
        proof (rule alive_act_widen_fut[OF ah_lone])
          show "lowest_tp ?cc \<le> lowest_tp lone" using cc_lt fold_min_le_base[of "map lowest_tp ?mid" "lowest_tp lone"] by simp
          show "highest_tp lone \<le> highest_tp ?cc" using cc_ht fold_max_ge_base[of "highest_tp lone" "map highest_tp ?mid"] by simp
        qed
        show ?thesis unfolding meq using hact cc_ge
          by (auto dest!: set_zip_rightD set_takeWhileD set_dropWhile_subset[THEN subsetD])
      qed
      show ?thesis
        unfolding result_eq inner_eq wf_Sats_Future_def Sats.sel
        using c1 c2 c4 c_eok run_park'' park_beta\<beta>' c6 c9mrg cc10 bpark by blast
    qed
  qed
qed

text \<open>The guarded reading of the record invariant at \<open>Temporal.Future\<close>: filtering the
  beta-verdicts by liveness is the same as guarding the classification premise.\<close>

lemma wf_Sats_Future_iff_guarded:
  "wf_Sats Temporal.Future L proj I obs ooov\<alpha> ooov\<beta> v sats \<longleftrightarrow>
  (\<forall>s \<in> set (active sats). wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v s) \<and>
  sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (active sats) \<and>
  \<not> overlap (active sats) Temporal.Future \<and>
  (\<forall>s \<in> set (active sats). sat_endpoints_ok Temporal.Future I obs s) \<and>
  (\<forall>s \<in> set (parked sats). \<forall>k \<in> {sequence s ..< beta_tp s}. (proj v, k) \<in> ooov\<alpha>) \<and>
  (\<forall>s \<in> set (parked sats). (v, beta_tp s) \<in> ooov\<beta>) \<and>
  (\<forall>i j. (v, i, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<longrightarrow> L j \<longrightarrow>
    (if \<exists>i'. (v, i', j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs i' j
     then \<exists>s \<in> set (active sats). j \<in> {lowest_tp s..highest_tp s}
     else \<exists>s \<in> set (parked sats). beta_tp s = j)) \<and>
  (\<forall>s \<in> set (active sats). \<forall>k \<in> {highest_out s ..< highest_tp s}. (proj v, k) \<in> ooov\<alpha>) \<and>
  (\<forall>s \<in> set (active sats). alive_act L s) \<and>
  (\<forall>s \<in> set (parked sats). alive_park L s)"
proof -
  have cls: "(\<forall>i j. (v, i, j) \<in> SEQ_fut proj ooov\<alpha> (live_verdicts L ooov\<beta>) \<longrightarrow>
    (if \<exists>i'. (v, i', j) \<in> SEQ_fut proj ooov\<alpha> (live_verdicts L ooov\<beta>) \<and> tp_qualifies I obs i' j
     then \<exists>s \<in> set (active sats). j \<in> {lowest_tp s..highest_tp s}
     else \<exists>s \<in> set (parked sats). beta_tp s = j)) =
   (\<forall>i j. (v, i, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<longrightarrow> L j \<longrightarrow>
    (if \<exists>i'. (v, i', j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs i' j
     then \<exists>s \<in> set (active sats). j \<in> {lowest_tp s..highest_tp s}
     else \<exists>s \<in> set (parked sats). beta_tp s = j))" (is "?Lc = ?Gc")
  proof
    assume Lc: ?Lc
    show ?Gc
    proof (intro allI impI)
      fix i j
      assume S: "(v, i, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta>" and lv: "L j"
      have S': "(v, i, j) \<in> SEQ_fut proj ooov\<alpha> (live_verdicts L ooov\<beta>)"
        using S lv by (auto simp: SEQ_fut_def live_verdicts_def)
      have br: "(\<exists>i'. (v, i', j) \<in> SEQ_fut proj ooov\<alpha> (live_verdicts L ooov\<beta>) \<and> tp_qualifies I obs i' j)
              = (\<exists>i'. (v, i', j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs i' j)"
        using lv by (auto simp: SEQ_fut_def live_verdicts_def)
      from Lc S' show "if \<exists>i'. (v, i', j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs i' j
         then \<exists>s \<in> set (active sats). j \<in> {lowest_tp s..highest_tp s}
         else \<exists>s \<in> set (parked sats). beta_tp s = j"
        unfolding br[symmetric] by blast
    qed
  next
    assume Gc: ?Gc
    show ?Lc
    proof (intro allI impI)
      fix i j
      assume S': "(v, i, j) \<in> SEQ_fut proj ooov\<alpha> (live_verdicts L ooov\<beta>)"
      have lv: "L j" using S' by (auto simp: SEQ_fut_def live_verdicts_def)
      have S: "(v, i, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta>" using S' by (auto simp: SEQ_fut_def live_verdicts_def)
      have br: "(\<exists>i'. (v, i', j) \<in> SEQ_fut proj ooov\<alpha> (live_verdicts L ooov\<beta>) \<and> tp_qualifies I obs i' j)
              = (\<exists>i'. (v, i', j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs i' j)"
        using lv by (auto simp: SEQ_fut_def live_verdicts_def)
      from Gc S lv show "if \<exists>i'. (v, i', j) \<in> SEQ_fut proj ooov\<alpha> (live_verdicts L ooov\<beta>) \<and> tp_qualifies I obs i' j
         then \<exists>s \<in> set (active sats). j \<in> {lowest_tp s..highest_tp s}
         else \<exists>s \<in> set (parked sats). beta_tp s = j"
        unfolding br by blast
    qed
  qed
  show ?thesis unfolding wf_Sats_Future_def cls by (rule refl)
qed

text \<open>Output-sortedness of the actives is derived: the record exactness, the span order and the
  non-overlap discipline force it.\<close>

lemma wf_Sats_output_ordered_fut:
  assumes wf: "wf_Sats Temporal.Future L proj I obs ooov\<alpha> ooov\<beta> v sats"
      and wfobs: "wf_obs_seq obs"
  shows "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) (active sats)"
proof -
  note wfd = wf[unfolded wf_Sats_Future_iff_guarded]
  show ?thesis
  proof (rule sorted_wrt_output_ordered)
    show "\<forall>x\<in>set (active sats). wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v x" using wfd by blast
    show "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (active sats)" using wfd by blast
    show "\<not> overlap (active sats) Temporal.Future" using wfd by blast
    show "wf_obs_seq obs" by (rule wfobs)
  qed
qed

text \<open>\<^bold>\<open>The alpha step, record by record.\<close>  All lemmas below share the hypotheses of one
  alpha arrival: the records were well formed for the old alpha verdicts; the stored alpha
  time-points are the live ones (\<open>inv'\<close>); and every chain that the arrival creates is open, hence
  live along its stretch (\<open>newlive\<close>).\<close>

lemma update_alpha_sats_kept_wf_fut:
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats Temporal.Future L proj I obs ooov\<alpha> ooov\<beta> v sats"
      and inv':  "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>' \<and> LA k}"
      and dist': "distinct pseq'"
      and sub:   "ooov\<alpha> \<subseteq> ooov\<alpha>'"
      and newlive: "\<And>q tp. q \<le> tp \<Longrightarrow> \<not> tp_fails I obs q tp \<Longrightarrow>
                       (\<forall>k\<in>{q..<tp}. (proj v,k) \<in> ooov\<alpha>') \<Longrightarrow> \<not> (\<forall>k\<in>{q..<tp}. (proj v,k) \<in> ooov\<alpha>) \<Longrightarrow>
                       \<forall>k. q \<le> k \<and> k < tp \<longrightarrow> LA k"
  defines active'_def: "active' \<equiv> map (\<lambda>sat. pseq_fn_sat Temporal.Future sat pseq') (active sats)"
  shows "(\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Future active' [] [] [] obs I)). wf_Sat Temporal.Future proj I obs ooov\<alpha>' ooov\<beta> v s)
       \<and> sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (fst (split_on_opt_time_active Temporal.Future active' [] [] [] obs I))
       \<and> \<not> overlap (fst (split_on_opt_time_active Temporal.Future active' [] [] [] obs I)) Temporal.Future
       \<and> (\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Future active' [] [] [] obs I)). sat_endpoints_ok Temporal.Future I obs s)"
proof -
  have aC1: "\<forall>s\<in>set (active sats). wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v s" using wf by (simp add: wf_Sats_Future_iff_guarded)
  have aC2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (active sats)" using wf by (simp add: wf_Sats_Future_iff_guarded)
  have aC4: "\<not> overlap (active sats) Temporal.Future" using wf by (simp add: wf_Sats_Future_iff_guarded)
  have aC6: "\<forall>s\<in>set (active sats). sat_endpoints_ok Temporal.Future I obs s" using wf by (simp add: wf_Sats_Future_iff_guarded)
  have sats0wf: "\<forall>s\<in>set (active sats). wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v s \<and> sat_endpoints_ok Temporal.Future I obs s"
    using aC1 aC6 by blast
  have keptupd_wf: "\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Future active' [] [] [] obs I)) \<union> set (fst (snd (split_on_opt_time_active Temporal.Future active' [] [] [] obs I))). wf_Sat Temporal.Future proj I obs ooov\<alpha>' ooov\<beta> v s"
    unfolding active'_def
    by (rule split_active_alpha_wf_fut[where proj=proj and v=v, OF wfobs inv' dist' sub newlive sats0wf]) auto
  have kept_wf: "\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Future active' [] [] [] obs I)). wf_Sat Temporal.Future proj I obs ooov\<alpha>' ooov\<beta> v s"
    using keptupd_wf by blast
  have keptupd_eok: "\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Future active' [] [] [] obs I)) \<union> set (fst (snd (split_on_opt_time_active Temporal.Future active' [] [] [] obs I))). sat_endpoints_ok Temporal.Future I obs s"
    unfolding active'_def
    by (rule split_active_alpha_eok_fut[where proj=proj and v=v, OF wfobs sats0wf]) auto
  have kept_eok: "\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Future active' [] [] [] obs I)). sat_endpoints_ok Temporal.Future I obs s"
    using keptupd_eok by blast
  have kept_sorted: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (fst (split_on_opt_time_active Temporal.Future active' [] [] [] obs I))"
    unfolding active'_def by (rule sorted_kept_active_fut[OF aC2])
  have kept_nov: "\<not> overlap (fst (split_on_opt_time_active Temporal.Future active' [] [] [] obs I)) Temporal.Future"
    unfolding active'_def by (rule no_overlap_kept_active_fut[OF aC1 aC2 aC4 wfobs]) (rule kept_wf[unfolded active'_def])
  show ?thesis using kept_wf kept_sorted kept_nov kept_eok by blast
qed

text \<open>A parked record after the alpha arrival: its stored run is the longer of the old one and the
  live run now stored.  It reaches every time-point the witness qualifies for: an old chain by the
  parked maximality, a new one because it is live.\<close>

lemma update_alpha_parked'_bound_fut:
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats Temporal.Future L proj I obs ooov\<alpha> ooov\<beta> v sats"
      and pmax:  "parked_nq_fut proj ooov\<alpha> I obs v sats"
      and inv':  "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>' \<and> LA k}"
      and dist': "distinct pseq'"
      and sub:   "ooov\<alpha> \<subseteq> ooov\<alpha>'"
      and newlive: "\<And>q tp. q \<le> tp \<Longrightarrow> \<not> tp_fails I obs q tp \<Longrightarrow>
                       (\<forall>k\<in>{q..<tp}. (proj v,k) \<in> ooov\<alpha>') \<Longrightarrow> \<not> (\<forall>k\<in>{q..<tp}. (proj v,k) \<in> ooov\<alpha>) \<Longrightarrow>
                       \<forall>k. q \<le> k \<and> k < tp \<longrightarrow> LA k"
  shows "\<forall>s\<in>set (map (\<lambda>sat. pseq_fn_seq Temporal.Future sat pseq') (parked sats)).
           (v, beta_tp s) \<in> ooov\<beta> \<and> run_bound_fut proj I obs ooov\<alpha>' v (beta_tp s) (sequence s)"
proof
  fix s assume "s \<in> set (map (\<lambda>sat. pseq_fn_seq Temporal.Future sat pseq') (parked sats))"
  then obtain s0 where s0: "s0 \<in> set (parked sats)"
    and s_eq: "s = pseq_fn_seq Temporal.Future s0 pseq'" by auto
  let ?b = "beta_tp s0"
  let ?R = "low (get_pseq Temporal.Future ?b pseq')"
  have seq_eq: "s = Seq ?b (min (sequence s0) ?R)" using s_eq by (simp add: pseq_fn_seq_def Let_def)
  have mem: "(v, ?b) \<in> ooov\<beta>" using wf s0 by (simp add: wf_Sats_Future_iff_guarded)
  have run0: "\<forall>k\<in>{sequence s0 ..< ?b}. (proj v, k) \<in> ooov\<alpha>" using wf s0 by (simp add: wf_Sats_Future_iff_guarded)
  have pm: "sequence s0 \<le> ?b"
    and nq: "\<And>q. q \<le> ?b \<Longrightarrow> (\<forall>k \<in> {q ..< ?b}. (proj v, k) \<in> ooov\<alpha>) \<Longrightarrow> \<not> tp_qualifies I obs q ?b"
    using pmax s0 unfolding parked_nq_fut_def by blast+
  have run': "\<forall>k\<in>{min (sequence s0) ?R ..< ?b}. (proj v, k) \<in> ooov\<alpha>'"
    using pseq_fn_seq_run_fut[where proj=proj and v=v, OF inv' sub run0]
    by (simp add: pseq_fn_seq_def Let_def)
  have cmpl: "\<forall>q. q \<le> ?b \<longrightarrow> tp_qualifies I obs q ?b \<longrightarrow> (\<forall>k\<in>{q..<?b}. (proj v, k) \<in> ooov\<alpha>') \<longrightarrow> min (sequence s0) ?R \<le> q"
  proof (intro allI impI)
    fix q assume qb: "q \<le> ?b" and tq: "tp_qualifies I obs q ?b" and rq: "\<forall>k\<in>{q..<?b}. (proj v, k) \<in> ooov\<alpha>'"
    have nf: "\<not> tp_fails I obs q ?b" by (rule tp_qualifies_not_fails[OF wfobs tq])
    show "min (sequence s0) ?R \<le> q"
    proof (cases "\<forall>k\<in>{q..<?b}. (proj v, k) \<in> ooov\<alpha>")
      case True thus ?thesis using nq[OF qb True] tq by simp
    next
      case nold: False
      have lv: "\<forall>k. q \<le> k \<and> k < ?b \<longrightarrow> LA k" by (rule newlive[OF qb nf rq nold])
      have "\<forall>k. q \<le> k \<and> k < ?b \<longrightarrow> (proj v, k) \<in> ooov\<alpha>'" using rq by auto
      hence "?R \<le> q" by (rule get_pseq_run_complete_fut[where proj=proj and v=v, OF inv' dist' _ lv])
      thus ?thesis by simp
    qed
  qed
  have pmS: "min (sequence s0) ?R \<le> ?b" using pm by simp
  show "(v, beta_tp s) \<in> ooov\<beta> \<and> run_bound_fut proj I obs ooov\<alpha>' v (beta_tp s) (sequence s)"
    unfolding run_bound_fut_def seq_eq Seq.sel using mem pmS run' cmpl by auto
qed

lemma update_alpha_sats_parked_wf_fut:
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats Temporal.Future L proj I obs ooov\<alpha> ooov\<beta> v sats"
      and pmax:  "parked_nq_fut proj ooov\<alpha> I obs v sats"
      and inv':  "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>' \<and> LA k}"
      and dist': "distinct pseq'"
      and sub:   "ooov\<alpha> \<subseteq> ooov\<alpha>'"
      and newlive: "\<And>q tp. q \<le> tp \<Longrightarrow> \<not> tp_fails I obs q tp \<Longrightarrow>
                       (\<forall>k\<in>{q..<tp}. (proj v,k) \<in> ooov\<alpha>') \<Longrightarrow> \<not> (\<forall>k\<in>{q..<tp}. (proj v,k) \<in> ooov\<alpha>) \<Longrightarrow>
                       \<forall>k. q \<le> k \<and> k < tp \<longrightarrow> LA k"
  defines parked'_def: "parked' \<equiv> map (\<lambda>sat. pseq_fn_seq Temporal.Future sat pseq') (parked sats)"
  shows "(\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Future parked' [] [] [] obs I)). \<forall>k\<in>{sequence s ..< beta_tp s}. (proj v, k) \<in> ooov\<alpha>')
       \<and> (\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Future parked' [] [] [] obs I)). (v, beta_tp s) \<in> ooov\<beta>)"
proof -
  have bnd: "\<forall>s\<in>set parked'. (v, beta_tp s) \<in> ooov\<beta> \<and> run_bound_fut proj I obs ooov\<alpha>' v (beta_tp s) (sequence s)"
    unfolding parked'_def by (rule update_alpha_parked'_bound_fut[OF wfobs wf pmax inv' dist' sub newlive])
  have parked'_ready: "\<forall>s\<in>set parked'. sequence s \<le> beta_tp s \<and> (\<forall>k\<in>{sequence s ..< beta_tp s}. (proj v, k) \<in> ooov\<alpha>')"
    using bnd by (auto simp: run_bound_fut_def)
  have C7: "\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Future parked' [] [] [] obs I)). \<forall>k\<in>{sequence s ..< beta_tp s}. (proj v, k) \<in> ooov\<alpha>'"
    by (rule split_passive_old_run_fut) (simp_all add: parked'_ready)
  have parked'_beta: "\<forall>s\<in>set parked'. (v, beta_tp s) \<in> ooov\<beta>" using bnd by blast
  have C8: "\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Future parked' [] [] [] obs I)). (v, beta_tp s) \<in> ooov\<beta>"
    by (rule split_passive_old_beta\<beta>_fut) (simp_all add: parked'_beta)
  show ?thesis using C7 C8 by blast
qed

lemma update_alpha_sats_updates_wf_fut:
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats Temporal.Future L proj I obs ooov\<alpha> ooov\<beta> v sats"
      and pmax:  "parked_nq_fut proj ooov\<alpha> I obs v sats"
      and inv':  "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>' \<and> LA k}"
      and dist': "distinct pseq'"
      and sub:   "ooov\<alpha> \<subseteq> ooov\<alpha>'"
      and newlive: "\<And>q tp. q \<le> tp \<Longrightarrow> \<not> tp_fails I obs q tp \<Longrightarrow>
                       (\<forall>k\<in>{q..<tp}. (proj v,k) \<in> ooov\<alpha>') \<Longrightarrow> \<not> (\<forall>k\<in>{q..<tp}. (proj v,k) \<in> ooov\<alpha>) \<Longrightarrow>
                       \<forall>k. q \<le> k \<and> k < tp \<longrightarrow> LA k"
  defines active'_def: "active' \<equiv> map (\<lambda>sat. pseq_fn_sat Temporal.Future sat pseq') (active sats)"
      and parked'_def: "parked' \<equiv> map (\<lambda>sat. pseq_fn_seq Temporal.Future sat pseq') (parked sats)"
  shows "\<forall>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Future parked' [] [] [] obs I))
               @ fst (snd (split_on_opt_time_active Temporal.Future active' [] [] [] obs I))).
           wf_Sat Temporal.Future proj I obs ooov\<alpha>' ooov\<beta> v s \<and> sat_endpoints_ok Temporal.Future I obs s"
proof -
  have aC1: "\<forall>s\<in>set (active sats). wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v s" using wf by (simp add: wf_Sats_Future_iff_guarded)
  have aC6: "\<forall>s\<in>set (active sats). sat_endpoints_ok Temporal.Future I obs s" using wf by (simp add: wf_Sats_Future_iff_guarded)
  have sats0wf: "\<forall>s\<in>set (active sats). wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v s \<and> sat_endpoints_ok Temporal.Future I obs s"
    using aC1 aC6 by blast
  have updated_wf: "\<forall>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Future active' [] [] [] obs I))). wf_Sat Temporal.Future proj I obs ooov\<alpha>' ooov\<beta> v s"
  proof -
    have "\<forall>s \<in> set (fst (split_on_opt_time_active Temporal.Future active' [] [] [] obs I))
              \<union> set (fst (snd (split_on_opt_time_active Temporal.Future active' [] [] [] obs I))).
            wf_Sat Temporal.Future proj I obs ooov\<alpha>' ooov\<beta> v s"
      unfolding active'_def
      by (rule split_active_alpha_wf_fut[where proj=proj and v=v, OF wfobs inv' dist' sub newlive sats0wf]) simp_all
    thus ?thesis by blast
  qed
  have updated_eok: "\<forall>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Future active' [] [] [] obs I))). sat_endpoints_ok Temporal.Future I obs s"
    unfolding active'_def
    using split_active_alpha_eok_fut[where proj=proj and v=v and pseq'=pseq', OF wfobs sats0wf, of "[]" "[]" "[]"] by auto
  have bnd: "\<forall>s\<in>set parked'. (v, beta_tp s) \<in> ooov\<beta> \<and> run_bound_fut proj I obs ooov\<alpha>' v (beta_tp s) (sequence s)"
    unfolding parked'_def by (rule update_alpha_parked'_bound_fut[OF wfobs wf pmax inv' dist' sub newlive])
  have unparked_wf: "\<forall>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Future parked' [] [] [] obs I))). wf_Sat Temporal.Future proj I obs ooov\<alpha>' ooov\<beta> v s"
    by (rule split_passive_new_wf_upt_fut[OF wfobs bnd]) simp
  have unparked_eok: "\<forall>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Future parked' [] [] [] obs I))). sat_endpoints_ok Temporal.Future I obs s"
    by (rule split_passive_new_eok_fut) simp
  show ?thesis using updated_wf updated_eok unparked_wf unparked_eok by auto
qed

text \<open>A parked record across a timestamp: its stored run reaches every time-point it can now
  qualify for, since such a pair could already pass the interval test before.\<close>

lemma update_time_parked_bound_fut:
  assumes wf:    "wf_Sats Temporal.Future L proj I obs ooov\<alpha> ooov\<beta> v sats"
      and pmax:  "parked_ts_bound_fut proj ooov\<alpha> I obs' v sats"
  shows "\<forall>s\<in>set (parked sats). (v, beta_tp s) \<in> ooov\<beta> \<and> run_bound_fut proj I obs' ooov\<alpha> v (beta_tp s) (sequence s)"
proof
  fix s assume sin: "s \<in> set (parked sats)"
  have b: "(v, beta_tp s) \<in> ooov\<beta>" using wf sin by (simp add: wf_Sats_Future_iff_guarded)
  have run: "\<forall>k\<in>{sequence s ..< beta_tp s}. (proj v, k) \<in> ooov\<alpha>" using wf sin by (simp add: wf_Sats_Future_iff_guarded)
  have tpS: "sequence s \<le> beta_tp s"
    and cp: "\<And>q. q \<le> beta_tp s \<Longrightarrow> (\<forall>k \<in> {q ..< beta_tp s}. (proj v, k) \<in> ooov\<alpha>) \<Longrightarrow> tp_qualifies I obs' q (beta_tp s) \<Longrightarrow>
               sequence s \<le> q"
    using pmax sin unfolding parked_ts_bound_fut_def by blast+
  show "(v, beta_tp s) \<in> ooov\<beta> \<and> run_bound_fut proj I obs' ooov\<alpha> v (beta_tp s) (sequence s)"
    unfolding run_bound_fut_def using b tpS run cp by blast
qed

lemma update_alpha_union_cover_fut:
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats Temporal.Future L proj I obs ooov\<alpha> ooov\<beta> v sats"
      and pmax:  "parked_nq_fut proj ooov\<alpha> I obs v sats"
      and inv':  "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>' \<and> LA k}"
      and dist': "distinct pseq'"
      and sub:   "ooov\<alpha> \<subseteq> ooov\<alpha>'"
      and newlive: "\<And>q tp. q \<le> tp \<Longrightarrow> \<not> tp_fails I obs q tp \<Longrightarrow>
                       (\<forall>k\<in>{q..<tp}. (proj v,k) \<in> ooov\<alpha>') \<Longrightarrow> \<not> (\<forall>k\<in>{q..<tp}. (proj v,k) \<in> ooov\<alpha>) \<Longrightarrow>
                       \<forall>k. q \<le> k \<and> k < tp \<longrightarrow> LA k"
  defines active'_def: "active' \<equiv> map (\<lambda>sat. pseq_fn_sat Temporal.Future sat pseq') (active sats)"
      and parked'_def: "parked' \<equiv> map (\<lambda>sat. pseq_fn_seq Temporal.Future sat pseq') (parked sats)"
  shows "\<forall>j q. (v, q, j) \<in> SEQ_fut proj ooov\<alpha>' ooov\<beta> \<longrightarrow> L j \<longrightarrow> tp_qualifies I obs q j \<longrightarrow>
           (\<exists>e \<in> set (fst (split_on_opt_time_active Temporal.Future active' [] [] [] obs I))
                 \<union> set (fst (snd (split_on_opt_time_passive Temporal.Future parked' [] [] [] obs I)))
                 \<union> set (fst (snd (split_on_opt_time_active Temporal.Future active' [] [] [] obs I))).
                lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
proof (intro allI impI)
  fix j q assume seq: "(v, q, j) \<in> SEQ_fut proj ooov\<alpha>' ooov\<beta>"
    and aj: "L j" and ir: "tp_qualifies I obs q j"
  let ?kept = "fst (split_on_opt_time_active Temporal.Future active' [] [] [] obs I)"
  let ?updated = "fst (snd (split_on_opt_time_active Temporal.Future active' [] [] [] obs I))"
  let ?unparked = "fst (snd (split_on_opt_time_passive Temporal.Future parked' [] [] [] obs I))"
  have actj: "active_beta_fut proj ooov\<alpha>' ooov\<beta> I obs v j" using seq ir by (auto simp: active_beta_fut_def)
  have bj: "(v, j) \<in> ooov\<beta>" using seq by (auto simp: SEQ_fut_def)
  have triv: "(v, j, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta>" using bj by (auto simp: SEQ_fut_def)
  from wf[unfolded wf_Sats_Future_iff_guarded] have C5: "\<forall>i' j'. (v, i', j') \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<longrightarrow> L j' \<longrightarrow>
      (if \<exists>i''. (v, i'', j') \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs i'' j'
       then \<exists>s\<in>set (active sats). j' \<in> {lowest_tp s..highest_tp s}
       else \<exists>s\<in>set (parked sats). beta_tp s = j')" by blast
  show "\<exists>e \<in> set ?kept \<union> set ?unparked \<union> set ?updated. lowest_tp e \<le> j \<and> j \<le> highest_tp e"
  proof (cases "\<exists>i''. (v, i'', j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs i'' j")
    case True
    have "\<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}" using C5[rule_format, OF triv aj] True by simp
    then obtain s where s: "s \<in> set (active sats)" and js: "j \<in> {lowest_tp s..highest_tp s}" by blast
    let ?s' = "pseq_fn_sat Temporal.Future s pseq'"
    have s'in: "?s' \<in> set active'" using s by (simp add: active'_def)
    have reg: "lowest_tp ?s' = lowest_tp s \<and> highest_tp ?s' = highest_tp s" by (simp add: pseq_fn_sat_geom)
    let ?img = "(\<lambda>e. if new_output_fut e (qual_band_fut I obs (lowest_tp e) (Ranges.Range (seq e) (highest_tp e))) \<or> new_output_fut e (qual_band_fut I obs (highest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                     then fst (update_sat Temporal.Future e (qual_band_fut I obs (lowest_tp e) (Ranges.Range (seq e) (highest_tp e))) (qual_band_fut I obs (highest_tp e) (Ranges.Range (seq e) (highest_tp e)))) else e)"
    have imgin: "?img ?s' \<in> set ?kept \<union> set ?updated"
      using s'in split_active_set_fut[of active' "[]" "[]" "[]" obs I] by auto
    have imgreg: "lowest_tp (?img ?s') = lowest_tp s \<and> highest_tp (?img ?s') = highest_tp s"
      using reg by (auto simp: update_sat_geom)
    show ?thesis
    proof (rule bexI[where x="?img ?s'"])
      show "lowest_tp (?img ?s') \<le> j \<and> j \<le> highest_tp (?img ?s')" using imgreg js by simp
      show "?img ?s' \<in> set ?kept \<union> set ?unparked \<union> set ?updated" using imgin by blast
    qed
  next
    case False
    have "\<exists>s\<in>set (parked sats). beta_tp s = j" using C5[rule_format, OF triv aj] False by simp
    then obtain s0 where s0: "s0 \<in> set (parked sats)" and bt: "beta_tp s0 = j" by blast
    let ?s0' = "pseq_fn_seq Temporal.Future s0 pseq'"
    have s0'in: "?s0' \<in> set parked'" using s0 by (simp add: parked'_def)
    have bt': "beta_tp ?s0' = j" using bt by (simp add: pseq_fn_seq_beta_tp)
    have bnd: "run_bound_fut proj I obs ooov\<alpha>' v (beta_tp ?s0') (sequence ?s0')"
      using update_alpha_parked'_bound_fut[OF wfobs wf pmax inv' dist' sub newlive] s0'in
      unfolding parked'_def by blast
    have cov: "\<And>i'. (v, i', beta_tp ?s0') \<in> SEQ_fut proj ooov\<alpha>' ooov\<beta> \<Longrightarrow> tp_qualifies I obs i' (beta_tp ?s0') \<Longrightarrow>
                     sequence ?s0' \<le> i'"
      using bnd unfolding run_bound_fut_def SEQ_fut_def by auto
    have actj': "active_beta_fut proj ooov\<alpha>' ooov\<beta> I obs v (beta_tp ?s0')" using actj bt' by simp
    from active_beta_imp_fires_live_fut[where proj=proj and v=v, OF cov actj' wfobs] obtain sat_val ov
      where fires: "compute_sat Temporal.Future (beta_tp ?s0') I obs [sequence ?s0' ..< Suc (beta_tp ?s0')] = (Inr sat_val, ov)" by blast
    have covin: "sat_val \<in> set ?unparked" by (rule split_passive_new_covers_fut[OF s0'in fires])
    have satreg: "lowest_tp sat_val = j \<and> highest_tp sat_val = j"
      using compute_sat_Inr_shape_fut[OF fires] bt' by simp
    show ?thesis using covin satreg by auto
  qed
qed

lemma update_time_union_cover_fut:
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats Temporal.Future L proj I obs ooov\<alpha> ooov\<beta> v sats"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and pmax:  "parked_ts_bound_fut proj ooov\<alpha> I obs' v sats"
  shows "\<forall>j q. (v, q, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<longrightarrow> L j \<longrightarrow> tp_qualifies I obs' q j \<longrightarrow>
           (\<exists>e \<in> set (fst (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I))
                 \<union> set (fst (snd (split_on_opt_time_passive Temporal.Future (parked sats) [] [] [] obs' I)))
                 \<union> set (fst (snd (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I))).
                lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
proof (intro allI impI)
  fix j q assume seq: "(v, q, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta>"
    and aj: "L j" and ir: "tp_qualifies I obs' q j"
  let ?kept = "fst (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I)"
  let ?updated = "fst (snd (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I))"
  let ?unparked = "fst (snd (split_on_opt_time_passive Temporal.Future (parked sats) [] [] [] obs' I))"
  have wfobs': "wf_obs_seq obs'"
    unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  have actj: "active_beta_fut proj ooov\<alpha> ooov\<beta> I obs' v j" using seq ir by (auto simp: active_beta_fut_def)
  have bj: "(v, j) \<in> ooov\<beta>" using seq by (auto simp: SEQ_fut_def)
  have triv: "(v, j, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta>" using bj by (auto simp: SEQ_fut_def)
  from wf[unfolded wf_Sats_Future_iff_guarded] have C5: "\<forall>i' j'. (v, i', j') \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<longrightarrow> L j' \<longrightarrow>
      (if \<exists>i''. (v, i'', j') \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs i'' j'
       then \<exists>s\<in>set (active sats). j' \<in> {lowest_tp s..highest_tp s}
       else \<exists>s\<in>set (parked sats). beta_tp s = j')" by blast
  show "\<exists>e \<in> set ?kept \<union> set ?unparked \<union> set ?updated. lowest_tp e \<le> j \<and> j \<le> highest_tp e"
  proof (cases "\<exists>i''. (v, i'', j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs i'' j")
    case True
    have "\<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}" using C5[rule_format, OF triv aj] True by simp
    then obtain s where s: "s \<in> set (active sats)" and js: "j \<in> {lowest_tp s..highest_tp s}" by blast
    let ?img = "(\<lambda>e. if new_output_fut e (qual_band_fut I obs' (lowest_tp e) (Ranges.Range (seq e) (highest_tp e))) \<or> new_output_fut e (qual_band_fut I obs' (highest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                     then fst (update_sat Temporal.Future e (qual_band_fut I obs' (lowest_tp e) (Ranges.Range (seq e) (highest_tp e))) (qual_band_fut I obs' (highest_tp e) (Ranges.Range (seq e) (highest_tp e)))) else e)"
    have imgin: "?img s \<in> set ?kept \<union> set ?updated"
      using s split_active_set_fut[of "active sats" "[]" "[]" "[]" obs' I] by auto
    have imgreg: "lowest_tp (?img s) = lowest_tp s \<and> highest_tp (?img s) = highest_tp s"
      by (auto simp: update_sat_geom)
    show ?thesis
    proof (rule bexI[where x="?img s"])
      show "lowest_tp (?img s) \<le> j \<and> j \<le> highest_tp (?img s)" using imgreg js by simp
      show "?img s \<in> set ?kept \<union> set ?unparked \<union> set ?updated" using imgin by blast
    qed
  next
    case False
    have "\<exists>s\<in>set (parked sats). beta_tp s = j" using C5[rule_format, OF triv aj] False by simp
    then obtain s0 where s0: "s0 \<in> set (parked sats)" and bt: "beta_tp s0 = j" by blast
    have bnd: "run_bound_fut proj I obs' ooov\<alpha> v (beta_tp s0) (sequence s0)"
      using update_time_parked_bound_fut[OF wf pmax] s0 by blast
    have cov: "\<And>i'. (v, i', beta_tp s0) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<Longrightarrow> tp_qualifies I obs' i' (beta_tp s0) \<Longrightarrow>
                     sequence s0 \<le> i'"
      using bnd unfolding run_bound_fut_def SEQ_fut_def by auto
    have actj': "active_beta_fut proj ooov\<alpha> ooov\<beta> I obs' v (beta_tp s0)" using actj bt by simp
    from active_beta_imp_fires_live_fut[where proj=proj and v=v, OF cov actj' wfobs'] obtain sat_val ov
      where fires: "compute_sat Temporal.Future (beta_tp s0) I obs' [sequence s0 ..< Suc (beta_tp s0)] = (Inr sat_val, ov)" by blast
    have covin: "sat_val \<in> set ?unparked" by (rule split_passive_new_covers_fut[OF s0 fires])
    have satreg: "lowest_tp sat_val = j \<and> highest_tp sat_val = j"
      using compute_sat_Inr_shape_fut[OF fires] bt by simp
    show ?thesis using covin satreg by auto
  qed
qed

lemma update_time_sats_parked_wf_fut:
  assumes wf:    "wf_Sats Temporal.Future L proj I obs ooov\<alpha> ooov\<beta> v sats"
      and pmax:  "parked_ts_bound_fut proj ooov\<alpha> I obs' v sats"
  shows "(\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Future (parked sats) [] [] [] obs' I)). \<forall>k\<in>{sequence s ..< beta_tp s}. (proj v, k) \<in> ooov\<alpha>)
       \<and> (\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Future (parked sats) [] [] [] obs' I)). (v, beta_tp s) \<in> ooov\<beta>)"
proof -
  have pC8: "\<forall>s\<in>set (parked sats). (v, beta_tp s) \<in> ooov\<beta>" using wf by (simp add: wf_Sats_Future_iff_guarded)
  have ready: "\<forall>s\<in>set (parked sats). sequence s \<le> beta_tp s \<and> (\<forall>k\<in>{sequence s ..< beta_tp s}. (proj v, k) \<in> ooov\<alpha>)"
  proof
    fix s assume sin: "s \<in> set (parked sats)"
    have "\<forall>k\<in>{sequence s ..< beta_tp s}. (proj v, k) \<in> ooov\<alpha>" using wf sin by (simp add: wf_Sats_Future_iff_guarded)
    moreover have "sequence s \<le> beta_tp s" using pmax sin unfolding parked_ts_bound_fut_def by blast
    ultimately show "sequence s \<le> beta_tp s \<and> (\<forall>k\<in>{sequence s ..< beta_tp s}. (proj v, k) \<in> ooov\<alpha>)" by blast
  qed
  have C7: "\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Future (parked sats) [] [] [] obs' I)). \<forall>k\<in>{sequence s ..< beta_tp s}. (proj v, k) \<in> ooov\<alpha>"
    by (rule split_passive_old_run_fut) (simp_all add: ready)
  have C8: "\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Future (parked sats) [] [] [] obs' I)). (v, beta_tp s) \<in> ooov\<beta>"
    by (rule split_passive_old_beta\<beta>_fut) (simp_all add: pC8)
  show ?thesis using C7 C8 by blast
qed

lemma update_time_sats_kept_wf_fut:
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats Temporal.Future L proj I obs ooov\<alpha> ooov\<beta> v sats"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and afroz: "\<forall>s\<in>set (active sats). ts_frozen_fut proj I obs obs' ooov\<alpha> v s"
  shows "(\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I)). wf_Sat Temporal.Future proj I obs' ooov\<alpha> ooov\<beta> v s)
       \<and> sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (fst (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I))
       \<and> \<not> overlap (fst (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I)) Temporal.Future
       \<and> (\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I)). sat_endpoints_ok Temporal.Future I obs' s)"
proof -
  have aC1: "\<forall>s\<in>set (active sats). wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v s" using wf by (simp add: wf_Sats_Future_iff_guarded)
  have aC2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (active sats)" using wf by (simp add: wf_Sats_Future_iff_guarded)
  have aC4: "\<not> overlap (active sats) Temporal.Future" using wf by (simp add: wf_Sats_Future_iff_guarded)
  have aC6: "\<forall>s\<in>set (active sats). sat_endpoints_ok Temporal.Future I obs s" using wf by (simp add: wf_Sats_Future_iff_guarded)
  have aC9: "\<forall>s\<in>set (active sats). \<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> ooov\<alpha>" using wf by (simp add: wf_Sats_Future_iff_guarded)
  have sats0wf: "\<forall>s\<in>set (active sats). wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v s \<and> sat_endpoints_ok Temporal.Future I obs s
                  \<and> (\<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> ooov\<alpha>) \<and> ts_frozen_fut proj I obs obs' ooov\<alpha> v s"
    using aC1 aC6 aC9 afroz by blast
  have keptupd_wf: "\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I)) \<union> set (fst (snd (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I))). wf_Sat Temporal.Future proj I obs' ooov\<alpha> ooov\<beta> v s"
    by (rule split_active_time_wf_fut[where proj=proj and v=v, OF wfobs obs' notlit tslo tshi sats0wf]) auto
  have kept_wf: "\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I)). wf_Sat Temporal.Future proj I obs' ooov\<alpha> ooov\<beta> v s"
    using keptupd_wf by blast
  have keptupd_eok: "\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I)) \<union> set (fst (snd (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I))). sat_endpoints_ok Temporal.Future I obs' s"
    by (rule split_active_time_eok_fut[where proj=proj and v=v, OF wfobs obs' notlit tslo tshi sats0wf]) auto
  have kept_eok: "\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I)). sat_endpoints_ok Temporal.Future I obs' s"
    using keptupd_eok by blast
  have keq: "fst (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I)
             = filter (\<lambda>e. \<not> (new_output_fut e (qual_band_fut I obs' (lowest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                              \<or> new_output_fut e (qual_band_fut I obs' (highest_tp e) (Ranges.Range (seq e) (highest_tp e))))) (active sats)"
    by (simp add: split_active_filter_fut)
  have kept_sorted: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (fst (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I))"
    unfolding keq by (rule sorted_wrt_filter[OF aC2])
  have ga: "sorted_wrt (\<lambda>a b. highest_out a + 1 < lowest_out b) (active sats)"
    by (rule out_gap_sorted[OF aC1 aC2 aC4 wfobs])
  have gf: "sorted_wrt (\<lambda>a b. highest_out a + 1 < lowest_out b)
              (filter (\<lambda>e. \<not> (new_output_fut e (qual_band_fut I obs' (lowest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                              \<or> new_output_fut e (qual_band_fut I obs' (highest_tp e) (Ranges.Range (seq e) (highest_tp e))))) (active sats))"
    by (rule sorted_wrt_filter[OF ga])
  have kept_nov: "\<not> overlap (fst (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I)) Temporal.Future"
    unfolding keq by (rule out_gap_imp_no_overlap[OF kept_wf[unfolded keq] gf])
  show ?thesis using kept_wf kept_sorted kept_nov kept_eok by blast
qed

lemma update_time_sats_updates_wf_fut:
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats Temporal.Future L proj I obs ooov\<alpha> ooov\<beta> v sats"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and afroz: "\<forall>s\<in>set (active sats). ts_frozen_fut proj I obs obs' ooov\<alpha> v s"
      and pmax:  "parked_ts_bound_fut proj ooov\<alpha> I obs' v sats"
  shows "\<forall>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Future (parked sats) [] [] [] obs' I))
               @ fst (snd (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I))).
           wf_Sat Temporal.Future proj I obs' ooov\<alpha> ooov\<beta> v s \<and> sat_endpoints_ok Temporal.Future I obs' s"
proof -
  have aC1: "\<forall>s\<in>set (active sats). wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v s" using wf by (simp add: wf_Sats_Future_iff_guarded)
  have aC6: "\<forall>s\<in>set (active sats). sat_endpoints_ok Temporal.Future I obs s" using wf by (simp add: wf_Sats_Future_iff_guarded)
  have aC9: "\<forall>s\<in>set (active sats). \<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> ooov\<alpha>" using wf by (simp add: wf_Sats_Future_iff_guarded)
  have sats0wf: "\<forall>s\<in>set (active sats). wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v s \<and> sat_endpoints_ok Temporal.Future I obs s
                  \<and> (\<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> ooov\<alpha>) \<and> ts_frozen_fut proj I obs obs' ooov\<alpha> v s"
    using aC1 aC6 aC9 afroz by blast
  have updated_wf: "\<forall>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I))). wf_Sat Temporal.Future proj I obs' ooov\<alpha> ooov\<beta> v s"
    using split_active_time_wf_fut[where proj=proj and v=v, OF wfobs obs' notlit tslo tshi sats0wf, of "[]" "[]" "[]"] by auto
  have updated_eok: "\<forall>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I))). sat_endpoints_ok Temporal.Future I obs' s"
    using split_active_time_eok_fut[where proj=proj and v=v, OF wfobs obs' notlit tslo tshi sats0wf, of "[]" "[]" "[]"] by auto
  have Sobs': "wf_obs_seq obs'" unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  have bnd: "\<forall>s\<in>set (parked sats). (v, beta_tp s) \<in> ooov\<beta> \<and> run_bound_fut proj I obs' ooov\<alpha> v (beta_tp s) (sequence s)"
    by (rule update_time_parked_bound_fut[OF wf pmax])
  have unparked_wf: "\<forall>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Future (parked sats) [] [] [] obs' I))). wf_Sat Temporal.Future proj I obs' ooov\<alpha> ooov\<beta> v s"
    by (rule split_passive_new_wf_upt_fut[OF Sobs' bnd]) simp
  have unparked_eok: "\<forall>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Future (parked sats) [] [] [] obs' I))). sat_endpoints_ok Temporal.Future I obs' s"
    by (rule split_passive_new_eok_fut) simp
  show ?thesis using updated_wf updated_eok unparked_wf unparked_eok by auto
qed

text \<open>A record produced by inserting into the actives spans the span of one of its sources, so it
  is kept while that source would be.\<close>

lemma insert_into_active_inner_span_source_fut:
  assumes "e \<in> set (fst (insert_into_active_inner Temporal.Future A new f))"
  shows "\<exists>e'\<in>insert new (set A). lowest_tp e \<le> lowest_tp e' \<and> highest_tp e' \<le> highest_tp e"
proof -
  let ?conn = "map (\<lambda>sa. is_connected Temporal.Future new sa \<or> is_connected Temporal.Future sa new) A"
  show ?thesis
  proof (cases "list_all Not ?conn")
    case True
    hence "e \<in> insert new (set A)" using assms
      by (auto simp: insert_into_active_inner_def Let_def)
    thus ?thesis by auto
  next
    case False
    let ?pre  = "map snd (takeWhile (\<lambda>(b,s). \<not>b) (zip ?conn A))"
    let ?mid  = "map snd (takeWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip ?conn A)))"
    let ?post = "map snd (dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip ?conn A)))"
    let ?cc   = "fst (chain_merge Temporal.Future new ?mid [])"
    have meq: "fst (insert_into_active_inner Temporal.Future A new f) = ?pre @ [?cc] @ ?post"
      using False by (simp add: insert_into_active_inner_def merge_sat_into_active_def Let_def split: prod.split)
    have split3: "?pre @ ?mid @ ?post = A" using active_split3[of ?conn A] by simp
    have setA: "set ?pre \<union> set ?mid \<union> set ?post = set A" by (metis split3 set_append Un_assoc)
    from assms meq have ecase: "e \<in> set ?pre \<union> {?cc} \<union> set ?post" by auto
    have cc: "lowest_tp ?cc \<le> lowest_tp new \<and> highest_tp new \<le> highest_tp ?cc"
      using fold_min_le_base[of "map lowest_tp ?mid" "lowest_tp new"]
            fold_max_ge_base[of "highest_tp new" "map highest_tp ?mid"]
      by (simp add: chain_merge_lowest_tp chain_merge_highest_tp)
    from ecase show ?thesis
    proof (elim UnE)
      assume "e \<in> set ?pre" thus ?thesis using setA by auto
    next
      assume "e \<in> {?cc}" thus ?thesis using cc by auto
    next
      assume "e \<in> set ?post" thus ?thesis using setA by auto
    qed
  qed
qed

lemma foldl_insert_active_alive_fut:
  assumes "\<forall>s\<in>set A. alive_act L s" and "\<forall>x\<in>set xs. alive_act L x"
  shows "\<forall>s\<in>set (foldl (\<lambda>A x. fst (insert_into_active_inner Temporal.Future A x False)) A xs). alive_act L s"
  using assms
proof (induction xs arbitrary: A)
  case Nil thus ?case by simp
next
  case (Cons x xs)
  have step: "\<forall>s\<in>set (fst (insert_into_active_inner Temporal.Future A x False)). alive_act L s"
  proof
    fix s assume sin: "s \<in> set (fst (insert_into_active_inner Temporal.Future A x False))"
    then obtain e' where e': "e' \<in> insert x (set A)" and sp: "lowest_tp s \<le> lowest_tp e' \<and> highest_tp e' \<le> highest_tp s"
      using insert_into_active_inner_span_source_fut[OF sin] by blast
    from e' have "alive_act L e'" using Cons.prems by auto
    thus "alive_act L s" using sp alive_act_widen_fut by blast
  qed
  from Cons.prems(2) have "\<forall>x\<in>set xs. alive_act L x" by simp
  with Cons.IH[OF step] show ?case by simp
qed

lemma active_beta_fut_mono:
  assumes "ooov\<alpha> \<subseteq> ooov\<alpha>'"
      and "active_beta_fut proj ooov\<alpha> ooov\<beta> I obs v i"
  shows "active_beta_fut proj ooov\<alpha>' ooov\<beta> I obs v i"
proof -
  from assms(2) obtain i' where "(v, i', i) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta>"
    and "tp_qualifies I obs i' i" by (auto simp: active_beta_fut_def)
  thus ?thesis using SEQ_fut_mono_alpha[OF assms(1)] by (auto simp: active_beta_fut_def)
qed

lemma wf_Sats_Future_update_alpha_sats:
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats Temporal.Future L proj I obs ooov\<alpha> ooov\<beta> v sats"
      and pmax:  "parked_nq_fut proj ooov\<alpha> I obs v sats"
      and inv':  "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>' \<and> LA k}"
      and dist': "distinct pseq'"
      and sub:   "ooov\<alpha> \<subseteq> ooov\<alpha>'"
      and newlive: "\<And>q tp. q \<le> tp \<Longrightarrow> \<not> tp_fails I obs q tp \<Longrightarrow>
                       (\<forall>k\<in>{q..<tp}. (proj v,k) \<in> ooov\<alpha>') \<Longrightarrow> \<not> (\<forall>k\<in>{q..<tp}. (proj v,k) \<in> ooov\<alpha>) \<Longrightarrow>
                       \<forall>k. q \<le> k \<and> k < tp \<longrightarrow> LA k"
  shows "wf_Sats Temporal.Future L proj I obs ooov\<alpha>' ooov\<beta> v (fst (update_alpha_sats Temporal.Future sats pseq' obs I))"
proof -
  define active' where "active' = map (\<lambda>sat. pseq_fn_sat Temporal.Future sat pseq') (active sats)"
  define parked' where "parked' = map (\<lambda>sat. pseq_fn_seq Temporal.Future sat pseq') (parked sats)"
  let ?kept = "fst (split_on_opt_time_active Temporal.Future active' [] [] [] obs I)"
  let ?updated = "fst (snd (split_on_opt_time_active Temporal.Future active' [] [] [] obs I))"
  let ?unparked = "fst (snd (split_on_opt_time_passive Temporal.Future parked' [] [] [] obs I))"
  let ?stillparked = "fst (split_on_opt_time_passive Temporal.Future parked' [] [] [] obs I)"
  let ?new_active = "fst (apply_updates_list Temporal.Future ?kept (?unparked @ ?updated) [])"
  have result_eq: "fst (update_alpha_sats Temporal.Future sats pseq' obs I) = Sats ?new_active ?stillparked"
    by (simp add: update_alpha_sats_def update_sats_time_def active'_def parked'_def Let_def split: prod.split)
  have nae: "?new_active = foldl (\<lambda>A x. fst (insert_into_active_inner Temporal.Future A x False)) ?kept (?unparked @ ?updated)"
    by (rule apply_updates_list_fst)
  have p7: "\<forall>s\<in>set ?stillparked. \<forall>k\<in>{sequence s ..< beta_tp s}. (proj v, k) \<in> ooov\<alpha>'"
    and p8: "\<forall>s\<in>set ?stillparked. (v, beta_tp s) \<in> ooov\<beta>"
    using update_alpha_sats_parked_wf_fut[OF wfobs wf pmax inv' dist' sub newlive] unfolding parked'_def by blast+
  have kc1: "\<forall>s\<in>set ?kept. wf_Sat Temporal.Future proj I obs ooov\<alpha>' ooov\<beta> v s"
    and kc2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) ?kept"
    and kc4: "\<not> overlap ?kept Temporal.Future"
    and kc6: "\<forall>s\<in>set ?kept. sat_endpoints_ok Temporal.Future I obs s"
    using update_alpha_sats_kept_wf_fut[OF wfobs wf inv' dist' sub newlive] unfolding active'_def by blast+
  have uwf: "\<forall>s\<in>set (?unparked @ ?updated). wf_Sat Temporal.Future proj I obs ooov\<alpha>' ooov\<beta> v s \<and> sat_endpoints_ok Temporal.Future I obs s"
    using update_alpha_sats_updates_wf_fut[OF wfobs wf pmax inv' dist' sub newlive] unfolding active'_def parked'_def by blast
  have bnd: "\<forall>s\<in>set parked'. (v, beta_tp s) \<in> ooov\<beta> \<and> run_bound_fut proj I obs ooov\<alpha>' v (beta_tp s) (sequence s)"
    unfolding parked'_def by (rule update_alpha_parked'_bound_fut[OF wfobs wf pmax inv' dist' sub newlive])
  have src_sorted: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) active'"
    using wf unfolding active'_def by (simp add: sorted_map_pseq_fn_sat wf_Sats_Future_iff_guarded)
  have ku_reg: "\<forall>s\<in>set ?kept \<union> set ?updated. \<exists>a\<in>set active'. lowest_tp s = lowest_tp a \<and> highest_tp s = highest_tp a"
  proof
    fix s assume "s \<in> set ?kept \<union> set ?updated"
    then obtain a where a: "a \<in> set active'"
      and seq: "s = (if new_output_fut a (qual_band_fut I obs (lowest_tp a) (Ranges.Range (seq a) (highest_tp a))) \<or> new_output_fut a (qual_band_fut I obs (highest_tp a) (Ranges.Range (seq a) (highest_tp a)))
                     then fst (update_sat Temporal.Future a (qual_band_fut I obs (lowest_tp a) (Ranges.Range (seq a) (highest_tp a))) (qual_band_fut I obs (highest_tp a) (Ranges.Range (seq a) (highest_tp a)))) else a)"
      using split_active_set_fut[of active' "[]" "[]" "[]" obs I] by auto
    show "\<exists>a\<in>set active'. lowest_tp s = lowest_tp a \<and> highest_tp s = highest_tp a"
      using a seq by (auto simp: update_sat_geom split: if_splits)
  qed
  have unp_pts: "\<forall>s\<in>set ?unparked. lowest_tp s = highest_tp s"
    by (rule split_passive_new_points_fut) simp
  have wf_lh: "\<forall>s\<in>set ?kept \<union> set ?updated \<union> set ?unparked. lowest_tp s \<le> highest_tp s"
    using kc1 uwf by (auto simp: wf_Sat_Future_unfold)
  have nopart: "\<forall>a\<in>set ?kept \<union> set (?unparked @ ?updated). \<forall>b\<in>set ?kept \<union> set (?unparked @ ?updated).
       highest_tp a < lowest_tp b \<or> highest_tp b < lowest_tp a
     \<or> (lowest_tp a \<le> lowest_tp b \<and> highest_tp b \<le> highest_tp a)
     \<or> (lowest_tp b \<le> lowest_tp a \<and> highest_tp a \<le> highest_tp b)"
    by (rule nopart_from_pieces[OF ku_reg src_sorted unp_pts wf_lh])
  have ucov: "\<forall>j q. (v, q, j) \<in> SEQ_fut proj ooov\<alpha>' ooov\<beta> \<longrightarrow> L j \<longrightarrow> tp_qualifies I obs q j \<longrightarrow>
       (\<exists>e\<in>set ?kept \<union> set ?unparked \<union> set ?updated. lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
    using update_alpha_union_cover_fut[OF wfobs wf pmax inv' dist' sub newlive] unfolding active'_def parked'_def by blast
  have act_alive: "\<forall>s\<in>set (active sats). alive_act L s" using wf by (simp add: wf_Sats_Future_iff_guarded)
  have prk_alive: "\<forall>s\<in>set (parked sats). alive_park L s" using wf by (simp add: wf_Sats_Future_iff_guarded)
  have active'_alive: "\<forall>s\<in>set active'. alive_act L s"
  proof
    fix s assume "s \<in> set active'"
    then obtain a0 where a0: "a0 \<in> set (active sats)" and s_eq: "s = pseq_fn_sat Temporal.Future a0 pseq'"
      unfolding active'_def by auto
    have "lowest_tp s = lowest_tp a0 \<and> highest_tp s = highest_tp a0" using s_eq by (simp add: pseq_fn_sat_geom)
    thus "alive_act L s" using a0 act_alive by (simp add: alive_act_def)
  qed
  have parked'_alive: "\<forall>s\<in>set parked'. alive_park L s"
  proof
    fix s assume "s \<in> set parked'"
    then obtain p0 where p0: "p0 \<in> set (parked sats)" and s_eq: "s = pseq_fn_seq Temporal.Future p0 pseq'"
      unfolding parked'_def by auto
    have "beta_tp s = beta_tp p0" using s_eq by (simp add: pseq_fn_seq_beta_tp)
    thus "alive_park L s" using p0 prk_alive by (simp add: alive_park_def)
  qed
  have ku_alive: "\<forall>s\<in>set ?kept \<union> set (?unparked @ ?updated). alive_act L s"
  proof
    fix s assume sin: "s \<in> set ?kept \<union> set (?unparked @ ?updated)"
    show "alive_act L s"
    proof (cases "s \<in> set ?unparked")
      case True
      then obtain s0 ov where s0: "s0 \<in> set parked'"
        and cs: "compute_sat Temporal.Future (beta_tp s0) I obs [sequence s0 ..< Suc (beta_tp s0)] = (Inr s, ov)"
        using split_passive_new_set_fut[of parked' "[]" "[]" "[]"] by auto
      have sp: "lowest_tp s = beta_tp s0" "highest_tp s = beta_tp s0" using compute_sat_Inr_shape_fut[OF cs] by auto
      have "alive_park L s0" using parked'_alive s0 by simp
      thus ?thesis using sp by (simp add: alive_act_def alive_park_def)
    next
      case False
      with sin have "s \<in> set ?kept \<union> set ?updated" by auto
      then obtain a where a: "a \<in> set active'" and reg: "lowest_tp s = lowest_tp a \<and> highest_tp s = highest_tp a"
        using ku_reg by blast
      have "alive_act L a" using active'_alive a by simp
      thus ?thesis using reg by (simp add: alive_act_def)
    qed
  qed
  have a1: "\<forall>s\<in>set ?new_active. wf_Sat Temporal.Future proj I obs ooov\<alpha>' ooov\<beta> v s"
    and a2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) ?new_active"
    and a4: "\<not> overlap ?new_active Temporal.Future"
    and a6: "\<forall>s\<in>set ?new_active. sat_endpoints_ok Temporal.Future I obs s"
    using fold_preserves_active_wf_fut[where ooov\<alpha> = ooov\<alpha>', OF wfobs kc1 kc2 kc4 kc6 uwf nopart] by blast+
  have C5: "\<forall>i j. (v, i, j) \<in> SEQ_fut proj ooov\<alpha>' ooov\<beta> \<longrightarrow> L j \<longrightarrow>
      (if \<exists>i'. (v, i', j) \<in> SEQ_fut proj ooov\<alpha>' ooov\<beta> \<and> tp_qualifies I obs i' j
       then \<exists>s\<in>set ?new_active. j \<in> {lowest_tp s..highest_tp s}
       else \<exists>s\<in>set ?stillparked. beta_tp s = j)"
  proof (intro allI impI)
    fix i j assume seq: "(v, i, j) \<in> SEQ_fut proj ooov\<alpha>' ooov\<beta>" and aj: "L j"
    from wf[unfolded wf_Sats_Future_iff_guarded] have C5in: "\<forall>i j. (v, i, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<longrightarrow> L j \<longrightarrow>
        (if \<exists>i'. (v, i', j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs i' j
         then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
         else \<exists>s\<in>set (parked sats). beta_tp s = j)" by blast
    show "if \<exists>i'. (v, i', j) \<in> SEQ_fut proj ooov\<alpha>' ooov\<beta> \<and> tp_qualifies I obs i' j
          then \<exists>s\<in>set ?new_active. j \<in> {lowest_tp s..highest_tp s}
          else \<exists>s\<in>set ?stillparked. beta_tp s = j"
    proof (cases "\<exists>i'. (v, i', j) \<in> SEQ_fut proj ooov\<alpha>' ooov\<beta> \<and> tp_qualifies I obs i' j")
      case True
      then obtain i' where i': "(v, i', j) \<in> SEQ_fut proj ooov\<alpha>' ooov\<beta>" "tp_qualifies I obs i' j" by blast
      from ucov[rule_format, OF i'(1) aj i'(2)] obtain e where e: "e \<in> set ?kept \<union> set ?unparked \<union> set ?updated"
        and ej: "lowest_tp e \<le> j \<and> j \<le> highest_tp e" by blast
      have eku: "e \<in> set ?kept \<union> set (?unparked @ ?updated)" using e by auto
      have jset: "j \<in> {lowest_tp e .. highest_tp e}" using ej by simp
      from apply_updates_list_covers[OF eku jset]
      obtain e' where "e' \<in> set (foldl (\<lambda>A x. fst (insert_into_active_inner Temporal.Future A x False)) ?kept (?unparked @ ?updated))"
        and "j \<in> {lowest_tp e' .. highest_tp e'}" by blast
      hence "\<exists>s\<in>set ?new_active. j \<in> {lowest_tp s..highest_tp s}" using nae by auto
      thus ?thesis using True by simp
    next
      case False
      have bj: "(v, j) \<in> ooov\<beta>" using seq by (auto simp: SEQ_fut_def)
      have triv: "(v, j, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta>" using bj by (auto simp: SEQ_fut_def)
      have nact': "\<not> active_beta_fut proj ooov\<alpha>' ooov\<beta> I obs v j" using False by (auto simp: active_beta_fut_def)
      hence nact: "\<not> active_beta_fut proj ooov\<alpha> ooov\<beta> I obs v j" using active_beta_fut_mono[OF sub] by blast
      have noi: "\<not> (\<exists>i'. (v, i', j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs i' j)"
        using nact by (auto simp: active_beta_fut_def)
      have "\<exists>s\<in>set (parked sats). beta_tp s = j" using C5in[rule_format, OF triv aj] noi by simp
      then obtain s0 where s0: "s0 \<in> set (parked sats)" and bt: "beta_tp s0 = j" by blast
      let ?s0' = "pseq_fn_seq Temporal.Future s0 pseq'"
      have s0'in: "?s0' \<in> set parked'" using s0 by (simp add: parked'_def)
      have bt': "beta_tp ?s0' = j" using bt by (simp add: pseq_fn_seq_beta_tp)
      have rb: "(v, beta_tp ?s0') \<in> ooov\<beta> \<and> run_bound_fut proj I obs ooov\<alpha>' v (beta_tp ?s0') (sequence ?s0')"
        using bnd s0'in by blast
      have notfire: "\<not> (\<exists>sat_val ov. compute_sat Temporal.Future (beta_tp ?s0') I obs [sequence ?s0' ..< Suc (beta_tp ?s0')] = (Inr sat_val, ov))"
      proof
        assume "\<exists>sat_val ov. compute_sat Temporal.Future (beta_tp ?s0') I obs [sequence ?s0' ..< Suc (beta_tp ?s0')] = (Inr sat_val, ov)"
        then obtain sat_val ov where csInr: "compute_sat Temporal.Future (beta_tp ?s0') I obs [sequence ?s0' ..< Suc (beta_tp ?s0')] = (Inr sat_val, ov)" by blast
        have "active_beta_fut proj ooov\<alpha>' ooov\<beta> I obs v (beta_tp ?s0')"
          by (rule fires_imp_active_upt_fut[where proj = proj and v = v, OF _ _ _ csInr]) (use rb in \<open>auto simp: run_bound_fut_def\<close>)
        thus False using nact' bt' by simp
      qed
      have isl: "isl (fst (compute_sat Temporal.Future (beta_tp ?s0') I obs [sequence ?s0' ..< Suc (beta_tp ?s0')]))"
      proof (rule ccontr)
        assume "\<not> isl (fst (compute_sat Temporal.Future (beta_tp ?s0') I obs [sequence ?s0' ..< Suc (beta_tp ?s0')]))"
        then obtain b where "fst (compute_sat Temporal.Future (beta_tp ?s0') I obs [sequence ?s0' ..< Suc (beta_tp ?s0')]) = Inr b"
          by (cases "fst (compute_sat Temporal.Future (beta_tp ?s0') I obs [sequence ?s0' ..< Suc (beta_tp ?s0')])") auto
        hence "compute_sat Temporal.Future (beta_tp ?s0') I obs [sequence ?s0' ..< Suc (beta_tp ?s0')] = (Inr b, snd (compute_sat Temporal.Future (beta_tp ?s0') I obs [sequence ?s0' ..< Suc (beta_tp ?s0')]))"
          by (metis prod.collapse)
        thus False using notfire by blast
      qed
      have "j \<in> set (map beta_tp ?stillparked)"
        unfolding split_passive_old_beta_fut using s0'in isl bt' by auto
      hence "\<exists>s\<in>set ?stillparked. beta_tp s = j" by auto
      thus ?thesis by (simp only: if_not_P[OF False])
    qed
  qed
  have act_live: "\<forall>s\<in>set (active sats). \<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> ooov\<alpha>"
    using wf by (simp add: wf_Sats_Future_iff_guarded)
  have active'_wf: "\<forall>s\<in>set active'. highest_out s \<le> highest_tp s"
    using wf unfolding active'_def by (auto simp: wf_Sats_Future_iff_guarded wf_Sat_def wf_Sat_pre_def pseq_fn_sat_def)
  have active'_live: "\<forall>s\<in>set active'. \<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> ooov\<alpha>'"
  proof
    fix s assume "s \<in> set active'"
    then obtain a where a: "a \<in> set (active sats)" and s_eq: "s = pseq_fn_sat Temporal.Future a pseq'"
      unfolding active'_def by auto
    have "highest_tp s = highest_tp a \<and> highest_out s = highest_out a" using s_eq by (simp add: pseq_fn_sat_def)
    thus "\<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> ooov\<alpha>'" using a act_live sub by auto
  qed
  have ku_live: "\<forall>s\<in>set ?kept \<union> set ?updated. \<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> ooov\<alpha>'"
  proof
    fix s assume "s \<in> set ?kept \<union> set ?updated"
    then obtain a where a: "a \<in> set active'"
      and seq: "s = (if new_output_fut a (qual_band_fut I obs (lowest_tp a) (Ranges.Range (seq a) (highest_tp a))) \<or> new_output_fut a (qual_band_fut I obs (highest_tp a) (Ranges.Range (seq a) (highest_tp a)))
                     then fst (update_sat Temporal.Future a (qual_band_fut I obs (lowest_tp a) (Ranges.Range (seq a) (highest_tp a))) (qual_band_fut I obs (highest_tp a) (Ranges.Range (seq a) (highest_tp a)))) else a)"
      using split_active_set_fut[of active' "[]" "[]" "[]" obs I] by auto
    have aht: "highest_out a \<le> highest_tp a" using active'_wf a by blast
    have "highest_tp s = highest_tp a \<and> highest_out a \<le> highest_out s"
      using seq aht by (auto simp: update_sat_def Let_def split: if_splits prod.split Ranges.split)
    thus "\<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> ooov\<alpha>'" using a active'_live by force
  qed
  have unp_live: "\<forall>s\<in>set ?unparked. \<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> ooov\<alpha>'"
  proof
    fix s assume sin: "s \<in> set ?unparked"
    have wfs: "wf_Sat Temporal.Future proj I obs ooov\<alpha>' ooov\<beta> v s" using uwf sin by auto
    have pt: "lowest_tp s = highest_tp s" using unp_pts sin by auto
    have reach: "{lowest_out s..highest_out s} = {q. \<exists>j. (v,q,j) \<in> SEQ_fut proj ooov\<alpha>' ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s \<and> tp_qualifies I obs q j}"
      using wfs by (simp add: wf_Sat_def)
    have lohi: "lowest_out s \<le> highest_out s" using wfs by (simp add: wf_Sat_def wf_Sat_pre_def)
    hence "highest_out s \<in> {lowest_out s..highest_out s}" by simp
    with reach obtain j where seqj: "(v, highest_out s, j) \<in> SEQ_fut proj ooov\<alpha>' ooov\<beta>" and jb: "lowest_tp s \<le> j" "j \<le> highest_tp s" by blast
    from jb pt have "j = highest_tp s" by simp
    with seqj have "(v, highest_out s, highest_tp s) \<in> SEQ_fut proj ooov\<alpha>' ooov\<beta>" by simp
    thus "\<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> ooov\<alpha>'" by (auto simp: SEQ_fut_def)
  qed
  have kept_live: "\<forall>s\<in>set ?kept. \<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> ooov\<alpha>'" using ku_live by auto
  have upd_live: "\<forall>x\<in>set (?unparked @ ?updated). \<forall>k\<in>{highest_out x ..< highest_tp x}. (proj v, k) \<in> ooov\<alpha>'"
    using ku_live unp_live by auto
  have a9: "\<forall>s\<in>set ?new_active. \<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> ooov\<alpha>'"
    using apply_updates_list_run_covered_fut[where proj=proj and v=v and ooov\<alpha>=ooov\<alpha>', OF kept_live upd_live] by simp
  have kept_al: "\<forall>s\<in>set ?kept. alive_act L s" using ku_alive by auto
  have upd_al: "\<forall>x\<in>set (?unparked @ ?updated). alive_act L x" using ku_alive by auto
  have alive_new: "\<forall>s\<in>set ?new_active. alive_act L s"
    unfolding nae by (rule foldl_insert_active_alive_fut[OF kept_al upd_al])
  have alive_stillp: "\<forall>s\<in>set ?stillparked. alive_park L s"
  proof
    fix s assume "s \<in> set ?stillparked"
    hence "beta_tp s \<in> set (map beta_tp ?stillparked)" by simp
    also have "set (map beta_tp ?stillparked) \<subseteq> beta_tp ` set parked'"
      unfolding split_passive_old_beta_fut by auto
    finally have "beta_tp s \<in> beta_tp ` set parked'" .
    then obtain p where p: "p \<in> set parked'" and bt: "beta_tp p = beta_tp s" by auto
    have "alive_park L p" using parked'_alive p by simp
    thus "alive_park L s" using bt by (simp add: alive_park_def)
  qed
  have a1': "\<forall>s\<in>set ?new_active. wf_Sat Temporal.Future proj I obs ooov\<alpha>' ooov\<beta> v s" using a1 by blast
  show ?thesis unfolding result_eq
    by (simp only: wf_Sats_Future_iff_guarded Sats.sel)
       (intro conjI; (rule a1' | rule a2 | rule a4 | rule a6 | rule p7 | rule p8 | rule C5 | rule a9 | rule alive_new | rule alive_stillp))
qed

lemma wf_Sats_Future_update_sats_time:
  assumes wf:     "wf_Sats Temporal.Future L proj I obs ooov\<alpha> ooov\<beta> v sats"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and wfobs:  "wf_obs_seq obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and afroz:  "\<forall>s\<in>set (active sats). ts_frozen_fut proj I obs obs' ooov\<alpha> v s"
      and pseqmax: "parked_ts_bound_fut proj ooov\<alpha> I obs' v sats"
  shows "wf_Sats Temporal.Future L proj I obs' ooov\<alpha> ooov\<beta> v (fst (update_sats_time Temporal.Future sats obs' I))"
proof -
  let ?kept = "fst (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I)"
  let ?updated = "fst (snd (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I))"
  let ?unparked = "fst (snd (split_on_opt_time_passive Temporal.Future (parked sats) [] [] [] obs' I))"
  let ?stillparked = "fst (split_on_opt_time_passive Temporal.Future (parked sats) [] [] [] obs' I)"
  let ?new_active = "fst (apply_updates_list Temporal.Future ?kept (?unparked @ ?updated) [])"
  have Sobs': "wf_obs_seq obs'" unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  have act_alive: "\<forall>s\<in>set (active sats). alive_act L s" using wf by (simp add: wf_Sats_Future_iff_guarded)
  have prk_alive: "\<forall>s\<in>set (parked sats). alive_park L s" using wf by (simp add: wf_Sats_Future_iff_guarded)
  have result_eq: "fst (update_sats_time Temporal.Future sats obs' I) = Sats ?new_active ?stillparked"
    by (simp add: update_sats_time_def Let_def split: prod.split)
  have nae: "?new_active = foldl (\<lambda>A x. fst (insert_into_active_inner Temporal.Future A x False)) ?kept (?unparked @ ?updated)"
    by (rule apply_updates_list_fst)
  have p7: "\<forall>s\<in>set ?stillparked. \<forall>k\<in>{sequence s ..< beta_tp s}. (proj v, k) \<in> ooov\<alpha>"
    and p8: "\<forall>s\<in>set ?stillparked. (v, beta_tp s) \<in> ooov\<beta>"
    using update_time_sats_parked_wf_fut[OF wf pseqmax] by blast+
  have kc1: "\<forall>s\<in>set ?kept. wf_Sat Temporal.Future proj I obs' ooov\<alpha> ooov\<beta> v s"
    and kc2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) ?kept"
    and kc4: "\<not> overlap ?kept Temporal.Future"
    and kc6: "\<forall>s\<in>set ?kept. sat_endpoints_ok Temporal.Future I obs' s"
    using update_time_sats_kept_wf_fut[OF wfobs wf obs' notlit tslo tshi afroz] by blast+
  have uwf: "\<forall>s\<in>set (?unparked @ ?updated). wf_Sat Temporal.Future proj I obs' ooov\<alpha> ooov\<beta> v s \<and> sat_endpoints_ok Temporal.Future I obs' s"
    using update_time_sats_updates_wf_fut[OF wfobs wf obs' notlit tslo tshi afroz pseqmax] by blast
  have bnd: "\<forall>s\<in>set (parked sats). (v, beta_tp s) \<in> ooov\<beta> \<and> run_bound_fut proj I obs' ooov\<alpha> v (beta_tp s) (sequence s)"
    by (rule update_time_parked_bound_fut[OF wf pseqmax])
  have src_sorted: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (active sats)"
    using wf by (simp add: wf_Sats_Future_iff_guarded)
  have ku_reg: "\<forall>s\<in>set ?kept \<union> set ?updated. \<exists>a\<in>set (active sats). lowest_tp s = lowest_tp a \<and> highest_tp s = highest_tp a"
  proof
    fix s assume "s \<in> set ?kept \<union> set ?updated"
    then obtain a where a: "a \<in> set (active sats)"
      and seqe: "s = (if new_output_fut a (qual_band_fut I obs' (lowest_tp a) (Ranges.Range (seq a) (highest_tp a))) \<or> new_output_fut a (qual_band_fut I obs' (highest_tp a) (Ranges.Range (seq a) (highest_tp a)))
                     then fst (update_sat Temporal.Future a (qual_band_fut I obs' (lowest_tp a) (Ranges.Range (seq a) (highest_tp a))) (qual_band_fut I obs' (highest_tp a) (Ranges.Range (seq a) (highest_tp a)))) else a)"
      using split_active_set_fut[of "active sats" "[]" "[]" "[]" obs' I] by auto
    show "\<exists>a\<in>set (active sats). lowest_tp s = lowest_tp a \<and> highest_tp s = highest_tp a"
      using a seqe by (auto simp: update_sat_geom split: if_splits)
  qed
  have unp_pts: "\<forall>s\<in>set ?unparked. lowest_tp s = highest_tp s"
    by (rule split_passive_new_points_fut) simp
  have ku_alive: "\<forall>s\<in>set ?kept \<union> set (?unparked @ ?updated). alive_act L s"
  proof
    fix s assume sin: "s \<in> set ?kept \<union> set (?unparked @ ?updated)"
    show "alive_act L s"
    proof (cases "s \<in> set ?unparked")
      case True
      then obtain s0 ov where s0: "s0 \<in> set (parked sats)"
        and cs: "compute_sat Temporal.Future (beta_tp s0) I obs' [sequence s0 ..< Suc (beta_tp s0)] = (Inr s, ov)"
        using split_passive_new_set_fut[of "parked sats" "[]" "[]" "[]"] by auto
      have sp: "lowest_tp s = beta_tp s0" "highest_tp s = beta_tp s0" using compute_sat_Inr_shape_fut[OF cs] by auto
      have "alive_park L s0" using prk_alive s0 by simp
      thus ?thesis using sp by (simp add: alive_act_def alive_park_def)
    next
      case False
      with sin have "s \<in> set ?kept \<union> set ?updated" by auto
      then obtain a where a: "a \<in> set (active sats)" and reg: "lowest_tp s = lowest_tp a \<and> highest_tp s = highest_tp a"
        using ku_reg by blast
      have "alive_act L a" using act_alive a by simp
      thus ?thesis using reg by (simp add: alive_act_def)
    qed
  qed
  have wf_lh: "\<forall>s\<in>set ?kept \<union> set ?updated \<union> set ?unparked. lowest_tp s \<le> highest_tp s"
    using kc1 uwf by (auto simp: wf_Sat_Future_unfold)
  have nopart: "\<forall>a\<in>set ?kept \<union> set (?unparked @ ?updated). \<forall>b\<in>set ?kept \<union> set (?unparked @ ?updated).
       highest_tp a < lowest_tp b \<or> highest_tp b < lowest_tp a
     \<or> (lowest_tp a \<le> lowest_tp b \<and> highest_tp b \<le> highest_tp a)
     \<or> (lowest_tp b \<le> lowest_tp a \<and> highest_tp a \<le> highest_tp b)"
    by (rule nopart_from_pieces[OF ku_reg src_sorted unp_pts wf_lh])
  have ucov: "\<forall>j q. (v, q, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<longrightarrow> L j \<longrightarrow> tp_qualifies I obs' q j \<longrightarrow>
       (\<exists>e\<in>set ?kept \<union> set ?unparked \<union> set ?updated. lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
    using update_time_union_cover_fut[OF wfobs wf obs' notlit tslo tshi pseqmax] by blast
  have a1: "\<forall>s\<in>set ?new_active. wf_Sat Temporal.Future proj I obs' ooov\<alpha> ooov\<beta> v s"
    and a2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) ?new_active"
    and a4: "\<not> overlap ?new_active Temporal.Future"
    and a6: "\<forall>s\<in>set ?new_active. sat_endpoints_ok Temporal.Future I obs' s"
    using fold_preserves_active_wf_fut[where ooov\<alpha> = ooov\<alpha>, OF Sobs' kc1 kc2 kc4 kc6 uwf nopart] by blast+
  from wf[unfolded wf_Sats_Future_iff_guarded] have C5in: "\<forall>i j. (v, i, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<longrightarrow> L j \<longrightarrow>
      (if \<exists>i'. (v, i', j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs i' j
       then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
       else \<exists>s\<in>set (parked sats). beta_tp s = j)" by blast
  have C5: "\<forall>i j. (v, i, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<longrightarrow> L j \<longrightarrow>
      (if \<exists>i'. (v, i', j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs' i' j
       then \<exists>s\<in>set ?new_active. j \<in> {lowest_tp s..highest_tp s}
       else \<exists>s\<in>set ?stillparked. beta_tp s = j)"
  proof (intro allI impI)
    fix i j assume seqij: "(v, i, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta>" and aj: "L j"
    show "if \<exists>i'. (v, i', j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs' i' j
          then \<exists>s\<in>set ?new_active. j \<in> {lowest_tp s..highest_tp s}
          else \<exists>s\<in>set ?stillparked. beta_tp s = j"
    proof (cases "\<exists>i'. (v, i', j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs' i' j")
      case True
      then obtain i' where i': "(v, i', j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta>" "tp_qualifies I obs' i' j" by blast
      from ucov i' aj obtain e where e: "e \<in> set ?kept \<union> set ?unparked \<union> set ?updated"
        and ej: "lowest_tp e \<le> j \<and> j \<le> highest_tp e" by blast
      have eku: "e \<in> set ?kept \<union> set (?unparked @ ?updated)" using e by auto
      have jset: "j \<in> {lowest_tp e .. highest_tp e}" using ej by simp
      from apply_updates_list_covers[OF eku jset]
      obtain e' where "e' \<in> set (foldl (\<lambda>A x. fst (insert_into_active_inner Temporal.Future A x False)) ?kept (?unparked @ ?updated))"
        and "j \<in> {lowest_tp e' .. highest_tp e'}" by blast
      hence "\<exists>s\<in>set ?new_active. j \<in> {lowest_tp s..highest_tp s}" using nae by auto
      thus ?thesis using True by simp
    next
      case False
      have bj: "(v, j) \<in> ooov\<beta>" using seqij by (auto simp: SEQ_fut_def)
      have triv: "(v, j, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta>" using bj by (auto simp: SEQ_fut_def)
      have noi: "\<not> (\<exists>i'. (v, i', j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs i' j)"
      proof
        assume "\<exists>i'. (v, i', j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs i' j"
        then obtain i' where si: "(v, i', j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta>" and iri: "tp_qualifies I obs i' j" by blast
        have "tp_qualifies I obs' i' j" using iri unfolding obs' by (rule approximation_obs_mono[OF wfobs notlit tslo tshi])
        with si False show False by blast
      qed
      have "\<exists>s\<in>set (parked sats). beta_tp s = j" using C5in[rule_format, OF triv aj] noi by simp
      then obtain s0 where s0: "s0 \<in> set (parked sats)" and bt: "beta_tp s0 = j" by blast
      have rb: "(v, beta_tp s0) \<in> ooov\<beta> \<and> run_bound_fut proj I obs' ooov\<alpha> v (beta_tp s0) (sequence s0)"
        using bnd s0 by blast
      have notfire: "\<not> (\<exists>sat_val ov. compute_sat Temporal.Future (beta_tp s0) I obs' [sequence s0 ..< Suc (beta_tp s0)] = (Inr sat_val, ov))"
      proof
        assume "\<exists>sat_val ov. compute_sat Temporal.Future (beta_tp s0) I obs' [sequence s0 ..< Suc (beta_tp s0)] = (Inr sat_val, ov)"
        then obtain sat_val ov where csInr: "compute_sat Temporal.Future (beta_tp s0) I obs' [sequence s0 ..< Suc (beta_tp s0)] = (Inr sat_val, ov)" by blast
        have "active_beta_fut proj ooov\<alpha> ooov\<beta> I obs' v (beta_tp s0)"
          by (rule fires_imp_active_upt_fut[where proj = proj and v = v, OF _ _ _ csInr]) (use rb in \<open>auto simp: run_bound_fut_def\<close>)
        hence "\<exists>i'. (v, i', j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs' i' j" using bt by (auto simp: active_beta_fut_def)
        thus False using False by simp
      qed
      have isl: "isl (fst (compute_sat Temporal.Future (beta_tp s0) I obs' [sequence s0 ..< Suc (beta_tp s0)]))"
      proof (rule ccontr)
        assume "\<not> isl (fst (compute_sat Temporal.Future (beta_tp s0) I obs' [sequence s0 ..< Suc (beta_tp s0)]))"
        then obtain b where "fst (compute_sat Temporal.Future (beta_tp s0) I obs' [sequence s0 ..< Suc (beta_tp s0)]) = Inr b"
          by (cases "fst (compute_sat Temporal.Future (beta_tp s0) I obs' [sequence s0 ..< Suc (beta_tp s0)])") auto
        hence "compute_sat Temporal.Future (beta_tp s0) I obs' [sequence s0 ..< Suc (beta_tp s0)] = (Inr b, snd (compute_sat Temporal.Future (beta_tp s0) I obs' [sequence s0 ..< Suc (beta_tp s0)]))"
          by (metis prod.collapse)
        thus False using notfire by blast
      qed
      have "j \<in> set (map beta_tp ?stillparked)"
        unfolding split_passive_old_beta_fut using s0 isl bt by auto
      hence "\<exists>s\<in>set ?stillparked. beta_tp s = j" by auto
      thus ?thesis by (simp only: if_not_P[OF False])
    qed
  qed
  have act_live: "\<forall>s\<in>set (active sats). \<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> ooov\<alpha>"
    using wf by (simp add: wf_Sats_Future_iff_guarded)
  have ku_live: "\<forall>s\<in>set ?kept \<union> set ?updated. \<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> ooov\<alpha>"
  proof
    fix s assume "s \<in> set ?kept \<union> set ?updated"
    then obtain a where a: "a \<in> set (active sats)"
      and seqe: "s = (if new_output_fut a (qual_band_fut I obs' (lowest_tp a) (Ranges.Range (seq a) (highest_tp a))) \<or> new_output_fut a (qual_band_fut I obs' (highest_tp a) (Ranges.Range (seq a) (highest_tp a)))
                     then fst (update_sat Temporal.Future a (qual_band_fut I obs' (lowest_tp a) (Ranges.Range (seq a) (highest_tp a))) (qual_band_fut I obs' (highest_tp a) (Ranges.Range (seq a) (highest_tp a)))) else a)"
      using split_active_set_fut[of "active sats" "[]" "[]" "[]" obs' I] by auto
    have aht: "highest_out a \<le> highest_tp a" using a wf by (auto simp: wf_Sats_Future_iff_guarded wf_Sat_def wf_Sat_pre_def)
    have "highest_tp s = highest_tp a \<and> highest_out a \<le> highest_out s"
      using seqe aht by (auto simp: update_sat_def Let_def split: if_splits prod.split Ranges.split)
    thus "\<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> ooov\<alpha>" using a act_live by force
  qed
  have unp_live: "\<forall>s\<in>set ?unparked. \<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> ooov\<alpha>"
  proof
    fix s assume sin: "s \<in> set ?unparked"
    have wfs: "wf_Sat Temporal.Future proj I obs' ooov\<alpha> ooov\<beta> v s" using uwf sin by auto
    have pt: "lowest_tp s = highest_tp s" using unp_pts sin by auto
    have reach: "{lowest_out s..highest_out s} = {q. \<exists>j. (v,q,j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s \<and> tp_qualifies I obs' q j}"
      using wfs by (simp add: wf_Sat_def)
    have lohi: "lowest_out s \<le> highest_out s" using wfs by (simp add: wf_Sat_def wf_Sat_pre_def)
    hence "highest_out s \<in> {lowest_out s..highest_out s}" by simp
    with reach obtain j where seqj: "(v, highest_out s, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta>" and jb: "lowest_tp s \<le> j" "j \<le> highest_tp s" by blast
    from jb pt have "j = highest_tp s" by simp
    with seqj have "(v, highest_out s, highest_tp s) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta>" by simp
    thus "\<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> ooov\<alpha>" by (auto simp: SEQ_fut_def)
  qed
  have kept_live: "\<forall>s\<in>set ?kept. \<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> ooov\<alpha>" using ku_live by auto
  have upd_live: "\<forall>x\<in>set (?unparked @ ?updated). \<forall>k\<in>{highest_out x ..< highest_tp x}. (proj v, k) \<in> ooov\<alpha>"
    using ku_live unp_live by auto
  have a9: "\<forall>s\<in>set ?new_active. \<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> ooov\<alpha>"
    using apply_updates_list_run_covered_fut[where proj=proj and v=v and ooov\<alpha>=ooov\<alpha>, OF kept_live upd_live] by simp
  have kept_al: "\<forall>s\<in>set ?kept. alive_act L s" using ku_alive by auto
  have upd_al: "\<forall>x\<in>set (?unparked @ ?updated). alive_act L x" using ku_alive by auto
  have alive_new: "\<forall>s\<in>set ?new_active. alive_act L s"
    unfolding nae by (rule foldl_insert_active_alive_fut[OF kept_al upd_al])
  have alive_stillp: "\<forall>s\<in>set ?stillparked. alive_park L s"
  proof
    fix s assume "s \<in> set ?stillparked"
    hence "beta_tp s \<in> set (map beta_tp ?stillparked)" by simp
    also have "set (map beta_tp ?stillparked) \<subseteq> beta_tp ` set (parked sats)"
      unfolding split_passive_old_beta_fut by auto
    finally have "beta_tp s \<in> beta_tp ` set (parked sats)" .
    then obtain p where p: "p \<in> set (parked sats)" and bt: "beta_tp p = beta_tp s" by auto
    have "alive_park L p" using prk_alive p by simp
    thus "alive_park L s" using bt by (simp add: alive_park_def)
  qed
  have a1': "\<forall>s\<in>set ?new_active. wf_Sat Temporal.Future proj I obs' ooov\<alpha> ooov\<beta> v s" using a1 by blast
  show ?thesis unfolding result_eq
    by (simp only: wf_Sats_Future_iff_guarded Sats.sel)
       (intro conjI; (rule a1' | rule a2 | rule a4 | rule a6 | rule p7 | rule p8 | rule C5 | rule a9 | rule alive_new | rule alive_stillp))
qed

lemma back_index_add_\<alpha>_proj_u:
  assumes "\<forall>(a, bs)\<in>set back_index. \<forall>b\<in>set bs. a = proj b"
  shows "\<forall>(a, bs)\<in>set (back_index_add_\<alpha> v back_index). \<forall>b\<in>set bs. a = proj b"
  using assms by (cases "find (\<lambda>(val, _). val = v) back_index") (auto simp: back_index_add_\<alpha>_def)

lemma back_index_add_\<beta>_proj_u:
  assumes "\<forall>(a, bs)\<in>set back_index. \<forall>b\<in>set bs. a = proj b"
      and "\<alpha> = proj v"
  shows "\<forall>(a, bs)\<in>set (back_index_add_\<beta> \<alpha> v back_index). \<forall>b\<in>set bs. a = proj b"
proof (cases "find (\<lambda>(val, _). val = \<alpha>) back_index")
  case None
  have "set (back_index_add_\<beta> \<alpha> v back_index) = insert (\<alpha>,[v]) (set back_index)"
    using None by (simp add: back_index_add_\<beta>_def)
  thus ?thesis using assms by auto
next
  case (Some x)
  hence le: "back_index_add_\<beta> \<alpha> v back_index
           = map (\<lambda>(val,vals). if val=\<alpha> then (val, List.insert v vals) else (val,vals)) back_index"
    by (simp add: back_index_add_\<beta>_def)
  show ?thesis
  proof safe
    fix a bs b assume m: "(a,bs) \<in> set (back_index_add_\<beta> \<alpha> v back_index)" and bin: "b \<in> set bs"
    from m obtain val vals where vv: "(val,vals) \<in> set back_index"
      and eq: "(a,bs) = (if val=\<alpha> then (val, List.insert v vals) else (val,vals))"
      unfolding le by auto
    show "a = proj b"
    proof (cases "val = \<alpha>")
      case True
      hence ab: "a = \<alpha>" "bs = List.insert v vals" using eq by auto
      with bin have "b = v \<or> b \<in> set vals" by (auto)
      thus ?thesis using assms vv True ab by auto
    next
      case False
      hence "a = val" "bs = vals" using eq by auto
      thus ?thesis using assms vv bin by auto
    qed
  qed
qed

lemma back_index_add_\<beta>_distinct_all_\<alpha>_u:
  assumes "distinct (back_index_all_\<alpha> back_index)"
  shows "distinct (back_index_all_\<alpha> (back_index_add_\<beta> \<alpha> v back_index))"
proof (cases "find (\<lambda>(val, _). val = \<alpha>) back_index")
  case None
  hence "\<alpha> \<notin> set (back_index_all_\<alpha> back_index)"
    by (auto simp: find_None_iff case_prod_beta set_back_index_all_\<alpha> image_iff)
  thus ?thesis using None assms by (simp add: back_index_add_\<beta>_def back_index_all_\<alpha>_def)
next
  case (Some x)
  have "back_index_all_\<alpha> (back_index_add_\<beta> \<alpha> v back_index) = back_index_all_\<alpha> back_index"
    using Some by (simp add: back_index_add_\<beta>_def back_index_all_\<alpha>_def case_prod_beta cong: map_cong)
  thus ?thesis using assms by simp
qed

lemma back_index_all_\<beta>_add_\<beta>_other_u:
  assumes "\<alpha>_key \<noteq> a"
  shows "back_index_all_\<beta> \<alpha>_key (back_index_add_\<beta> a v back_index) = back_index_all_\<beta> \<alpha>_key back_index"
proof (cases "find (\<lambda>(val,_). val=a) back_index")
  case None
  thus ?thesis using assms by (auto simp: back_index_add_\<beta>_def back_index_all_\<beta>_def)
next
  case (Some x)
  let ?g = "\<lambda>(val,vals). if val=a then (val, List.insert v vals) else (val,vals)"
  have ba: "back_index_add_\<beta> a v back_index = map ?g back_index"
    using Some by (simp add: back_index_add_\<beta>_def)
  have fm: "find (\<lambda>(val,_). val=\<alpha>_key) (map ?g back_index) = find (\<lambda>(val,_). val=\<alpha>_key) back_index"
    using assms by (induct back_index) (auto split: if_splits simp: case_prod_beta)
  show ?thesis unfolding back_index_all_\<beta>_def ba using fm by simp
qed

lemma back_index_all_\<beta>_add_\<beta>_same_u:
  shows "set (back_index_all_\<beta> a (back_index_add_\<beta> a v back_index)) = insert v (set (back_index_all_\<beta> a back_index))"
proof (cases "find (\<lambda>(val,_). val=a) back_index")
  case None
  thus ?thesis by (auto simp: back_index_add_\<beta>_def back_index_all_\<beta>_def)
next
  case (Some x)
  have Px: "(\<lambda>(val,_). val = a) x" using Some by (metis find_Some_iff)
  have px: "fst x = a" using Px by (simp add: case_prod_beta)
  obtain vals0 where xeq: "x = (a, vals0)" using px by (cases x) auto
  let ?g = "\<lambda>(val,vals). if val=a then (val, List.insert v vals) else (val,vals)"
  have ba: "back_index_add_\<beta> a v back_index = map ?g back_index"
    using Some by (simp add: back_index_add_\<beta>_def)
  have fm: "find (\<lambda>(val,_). val=a) (map ?g back_index) = map_option ?g (find (\<lambda>(val,_). val=a) back_index)"
    by (induct back_index) (auto split: if_splits simp: case_prod_beta)
  have lhs: "back_index_all_\<beta> a (back_index_add_\<beta> a v back_index) = List.insert v vals0"
    unfolding back_index_all_\<beta>_def ba using fm Some xeq by simp
  have rhs: "back_index_all_\<beta> a back_index = vals0" using Some xeq by (simp add: back_index_all_\<beta>_def)
  show ?thesis using lhs rhs by (simp)
qed

lemma back_index_add_\<alpha>_distinct_all_\<alpha>_u:
  assumes "distinct (back_index_all_\<alpha> back_index)"
  shows "distinct (back_index_all_\<alpha> (back_index_add_\<alpha> v back_index))"
proof (cases "find (\<lambda>(val, _). val = v) back_index")
  case None
  hence "v \<notin> set (back_index_all_\<alpha> back_index)"
    by (auto simp: find_None_iff case_prod_beta set_back_index_all_\<alpha> image_iff)
  thus ?thesis using None assms by (simp add: back_index_add_\<alpha>_def back_index_all_\<alpha>_def)
next
  case (Some x)
  thus ?thesis using assms by (simp add: back_index_add_\<alpha>_def)
qed

lemma wf_temporal_gc_FutureI:
  "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) \<Longrightarrow>
   attrs (1 :: 2) = fv_tra \<alpha> \<Longrightarrow> attrs (2 :: 2) = fv_tra \<beta> \<Longrightarrow>
   (\<forall>(a, bs) \<in> set back_index. \<forall>b \<in> set bs. a = proj b) \<Longrightarrow>
   distinct (back_index_all_\<alpha> back_index) \<Longrightarrow>
   (\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
     Some ((inner, pseq)) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
         Some (sats) \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key
                     \<and> wf_Sats Temporal.Future (LB \<alpha>_key) proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
       | None \<Rightarrow> True)
       \<and> \<alpha>_key \<in> fst ` set back_index \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> LA \<alpha>_key i})
   | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> LA \<alpha>_key i} = {}) \<Longrightarrow>
   (\<forall>b j. (b, j) \<in> ooov\<beta> \<and> LB (proj b) j \<longrightarrow>
      (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats)) \<Longrightarrow>
   wf_temporal_gc Temporal.Future LB LA ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs back_index sats_seqs"
  by (auto simp add: wf_temporal_gc_Future_unfold)

lemma back_index_add_\<alpha>_dom_u:
  "fst ` set (back_index_add_\<alpha> v back_index) = insert v (fst ` set back_index)"
proof (cases "find (\<lambda>(val, _). val = v) back_index")
  case None thus ?thesis by (simp add: back_index_add_\<alpha>_def)
next
  case (Some x)
  obtain j where j: "j < length back_index" and pj: "(\<lambda>(val, _). val = v) (back_index ! j)"
    using Some by (auto simp: find_Some_iff)
  have "fst (back_index ! j) = v" using pj by (cases "back_index ! j") auto
  hence "v \<in> fst ` set back_index" using j by (metis (mono_tags, lifting) image_eqI nth_mem)
  thus ?thesis using Some by (auto simp: back_index_add_\<alpha>_def)
qed

lemma wf_temporal_gc_Future_insert_alpha:
  assumes wf: "wf_temporal_gc Temporal.Future LB LA ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs back_index sats_seqs"
      and aivi: "LA v i"
      and Sobs: "wf_obs_seq obs"
      and pmax: "\<And>inner pseq b sats. sats_seqs v = Some (inner, pseq) \<Longrightarrow> inner b = Some sats \<Longrightarrow>
                   parked_nq_fut proj ooov\<alpha> I obs b sats"
      and newlive: "\<And>b q tp. proj b = v \<Longrightarrow> q \<le> tp \<Longrightarrow> \<not> tp_fails I obs q tp \<Longrightarrow>
                       (\<forall>k\<in>{q..<tp}. (proj b,k) \<in> insert (v, i) ooov\<alpha>) \<Longrightarrow> \<not> (\<forall>k\<in>{q..<tp}. (proj b,k) \<in> ooov\<alpha>) \<Longrightarrow>
                       \<forall>k. q \<le> k \<and> k < tp \<longrightarrow> LA v k"
  shows "wf_temporal_gc Temporal.Future LB LA (insert (v, i) ooov\<alpha>) ooov\<beta> \<alpha> \<beta> proj I obs attrs (back_index_add_\<alpha> v back_index)
           (fst (insert_alpha Temporal.Future v i obs I (back_index_add_\<alpha> v back_index) sats_seqs))"
proof -
  let ?\<alpha>' = "insert (v, i) ooov\<alpha>"
  let ?bi' = "back_index_add_\<alpha> v back_index"
  let ?ss' = "fst (insert_alpha Temporal.Future v i obs I ?bi' sats_seqs)"
  from wf[unfolded wf_temporal_gc_Future_unfold] have S3: "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)"
    and S5: "attrs 1 = fv_tra \<alpha>" and S6: "attrs 2 = fv_tra \<beta>"
    and BI1: "\<forall>(a, bs)\<in>set back_index. \<forall>b\<in>set bs. a = proj b"
    and DBA: "distinct (back_index_all_\<alpha> back_index)" by auto+
  from wf[unfolded wf_temporal_gc_Future_unfold] have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Future (LB \<alpha>_key) proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> LA \<alpha>_key i})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> LA \<alpha>_key i} = {}" by auto
  have BI1': "\<forall>(a, bs)\<in>set ?bi'. \<forall>b\<in>set bs. a = proj b" by (rule back_index_add_\<alpha>_proj_u[OF BI1])
  have DBA': "distinct (back_index_all_\<alpha> ?bi')" by (rule back_index_add_\<alpha>_distinct_all_\<alpha>_u[OF DBA])
  have vbi': "v \<in> fst ` set ?bi'" by (simp add: back_index_add_\<alpha>_dom_u)
  have PK': "\<forall>\<alpha>_key \<beta>_key. case ?ss' \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Future (LB \<alpha>_key) proj I obs ?\<alpha>' ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set ?bi'
        \<and> set (back_index_all_\<beta> \<alpha>_key ?bi') = dom inner \<and> (set pseq = {k. (\<alpha>_key, k) \<in> ?\<alpha>' \<and> LA \<alpha>_key k})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set ?bi' \<and> {k. (\<alpha>_key, k) \<in> ?\<alpha>' \<and> LA \<alpha>_key k} = {}"
  proof (intro allI)
    fix \<alpha>_key \<beta>_key
    show "case ?ss' \<alpha>_key of
        Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
          Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Future (LB \<alpha>_key) proj I obs ?\<alpha>' ooov\<beta> \<beta>_key sats
        | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set ?bi'
          \<and> set (back_index_all_\<beta> \<alpha>_key ?bi') = dom inner \<and> (set pseq = {k. (\<alpha>_key, k) \<in> ?\<alpha>' \<and> LA \<alpha>_key k})
      | None \<Rightarrow> \<alpha>_key \<notin> fst ` set ?bi' \<and> {k. (\<alpha>_key, k) \<in> ?\<alpha>' \<and> LA \<alpha>_key k} = {}"
    proof (cases "\<alpha>_key = v")
      case False
      have ss'_eq: "?ss' \<alpha>_key = sats_seqs \<alpha>_key"
        using False by (auto simp: insert_alpha_def Let_def case_prod_beta split: option.splits)
      have bieq: "(\<alpha>_key \<in> fst ` set ?bi') = (\<alpha>_key \<in> fst ` set back_index)"
        using False by (simp add: back_index_add_\<alpha>_dom_u)
      have \<alpha>eq: "{k. (\<alpha>_key, k) \<in> ?\<alpha>' \<and> LA \<alpha>_key k} = {k. (\<alpha>_key, k) \<in> ooov\<alpha> \<and> LA \<alpha>_key k}"
        using False by auto
      show ?thesis
      proof (cases "sats_seqs \<alpha>_key")
        case None
        have pkn: "\<alpha>_key \<notin> fst ` set back_index \<and> {k. (\<alpha>_key, k) \<in> ooov\<alpha> \<and> LA \<alpha>_key k} = {}"
          using PKin[rule_format, of \<alpha>_key \<beta>_key] None by simp
        thus ?thesis using ss'_eq None bieq \<alpha>eq by simp
      next
        case (Some a)
        obtain inner pseq where sq: "sats_seqs \<alpha>_key = Some (inner, pseq)" using Some by (cases a) auto
        have key: "distinct pseq \<and> (case inner \<beta>_key of
            Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Future (LB \<alpha>_key) proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
          | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
            \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> LA \<alpha>_key i})"
          using PKin[rule_format, of \<alpha>_key \<beta>_key] sq by simp
        have ic': "case inner \<beta>_key of
            Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Future (LB \<alpha>_key) proj I obs ?\<alpha>' ooov\<beta> \<beta>_key sats
          | None \<Rightarrow> True"
        proof (cases "inner \<beta>_key")
          case None thus ?thesis by simp
        next
          case (Some sats)
          have base: "\<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Future (LB \<alpha>_key) proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats"
            using key Some by (auto split: option.splits)
          have "wf_Sats Temporal.Future (LB \<alpha>_key) proj I obs ?\<alpha>' ooov\<beta> \<beta>_key sats = wf_Sats Temporal.Future (LB \<alpha>_key) proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats"
            using base False by (intro wf_Sats_cong) auto
          thus ?thesis using base Some by auto
        qed
        show ?thesis using ss'_eq sq key ic' bieq \<alpha>eq by (simp split: option.splits)
      qed
    next
      case True
      show ?thesis
      proof (cases "sats_seqs v")
        case None
        have ss'v: "?ss' v = Some (Map.empty, [i])" using None by (simp add: insert_alpha_def Let_def)
        have vnbi: "v \<notin> fst ` set back_index" and empty\<alpha>: "{k. (v, k) \<in> ooov\<alpha> \<and> LA v k} = {}"
          using PKin[rule_format, of v \<beta>_key] None by auto
        have setpseq: "set [i] = {k. (v, k) \<in> ?\<alpha>' \<and> LA v k}"
          using empty\<alpha> aivi by auto
        have all\<beta>: "back_index_all_\<beta> v back_index = []"
        proof -
          have "find (\<lambda>(val, _). val = v) back_index = None"
            using vnbi by (auto simp: find_None_iff case_prod_beta image_iff)
          thus ?thesis by (simp add: back_index_all_\<beta>_def)
        qed
        have g1: "set (back_index_all_\<beta> v ?bi') = {}" using all\<beta> by simp
        show ?thesis using True ss'v setpseq vbi' g1 by simp
      next
        case (Some a)
        obtain inner_map pseq where sq: "sats_seqs v = Some (inner_map, pseq)" using Some by (cases a) auto
        define g where "g = (\<lambda>\<beta>. fst (update_alpha_sats Temporal.Future (case inner_map \<beta> of None \<Rightarrow> Sats [] [] | Some x \<Rightarrow> x) (List.insert i pseq) obs I))"
        have ss'v: "?ss' v = Some (map_of (map (\<lambda>\<beta>. (\<beta>, g \<beta>)) (back_index_all_\<beta> v back_index)), List.insert i pseq)"
          using sq by (simp add: insert_alpha_def Let_def case_prod_beta g_def comp_def)
        have vkey: "distinct pseq \<and> (case inner_map \<beta>_key of
            Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> v = proj \<beta>_key \<and> wf_Sats Temporal.Future (LB v) proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
          | None \<Rightarrow> True) \<and> v \<in> fst ` set back_index
            \<and> set (back_index_all_\<beta> v back_index) = dom inner_map \<and> (set pseq = {i. (v, i) \<in> ooov\<alpha> \<and> LA v i})"
          using PKin[rule_format, of v \<beta>_key] sq by simp
        have dompk: "set (back_index_all_\<beta> v back_index) = dom inner_map" using vkey by simp
        have dpseq: "distinct (List.insert i pseq)" using vkey by simp
        have setpseq: "set (List.insert i pseq) = {k. (v, k) \<in> ?\<alpha>' \<and> LA v k}"
          using vkey aivi by auto
        have inner_mem: "map_of (map (\<lambda>\<beta>. (\<beta>, g \<beta>)) (back_index_all_\<beta> v back_index)) \<beta>_key
              = (if \<beta>_key \<in> set (back_index_all_\<beta> v back_index) then Some (g \<beta>_key) else None)"
          by (rule map_of_map_self)
        have domnew: "dom (map_of (map (\<lambda>\<beta>. (\<beta>, g \<beta>)) (back_index_all_\<beta> v back_index))) = set (back_index_all_\<beta> v back_index)"
          by (simp add: dom_map_of_conv_image_fst image_image)
        have g1: "set (back_index_all_\<beta> v ?bi') = dom (map_of (map (\<lambda>\<beta>. (\<beta>, g \<beta>)) (back_index_all_\<beta> v back_index)))"
          using domnew by simp
        have innerc: "case map_of (map (\<lambda>\<beta>. (\<beta>, g \<beta>)) (back_index_all_\<beta> v back_index)) \<beta>_key of
            Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> v = proj \<beta>_key \<and> wf_Sats Temporal.Future (LB v) proj I obs ?\<alpha>' ooov\<beta> \<beta>_key sats
          | None \<Rightarrow> True"
        proof (cases "\<beta>_key \<in> set (back_index_all_\<beta> v back_index)")
          case True
          hence "\<beta>_key \<in> dom inner_map" using dompk by simp
          then obtain sats where ims: "inner_map \<beta>_key = Some sats" by auto
          have base: "\<beta>_key \<in> fst ` ooov\<beta> \<and> v = proj \<beta>_key \<and> wf_Sats Temporal.Future (LB v) proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats"
            using vkey ims by (auto split: option.splits)
          have p\<beta>: "v = proj \<beta>_key" using base by simp
          have wfs: "wf_Sats Temporal.Future (LB v) proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats" using base by blast
          have invv: "set (List.insert i pseq) = {k. (proj \<beta>_key, k) \<in> ?\<alpha>' \<and> LA v k}"
            using setpseq p\<beta> by simp
          have gval: "g \<beta>_key = fst (update_alpha_sats Temporal.Future sats (List.insert i pseq) obs I)"
            using ims by (simp add: g_def)
          have "wf_Sats Temporal.Future (LB v) proj I obs ?\<alpha>' ooov\<beta> \<beta>_key (g \<beta>_key)"
            unfolding gval by (rule wf_Sats_Future_update_alpha_sats[OF Sobs wfs pmax[OF sq ims] invv dpseq subset_insertI newlive[OF p\<beta>[symmetric]]])
          thus ?thesis using True inner_mem base by simp
        next
          case False
          thus ?thesis using inner_mem by simp
        qed
        show ?thesis using True ss'v dpseq setpseq innerc vbi' g1 by auto
      qed
    qed
  qed
  have OLDdt: "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> LB (proj b) j \<longrightarrow>
       (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats)"
    using wf[unfolded wf_temporal_gc_Future_unfold] by blast
  have NEW': "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> LB (proj b) j \<longrightarrow>
       (\<exists>inner pseq sats. ?ss' (proj b) = Some (inner, pseq) \<and> inner b = Some sats)"
  proof (intro allI impI, elim conjE)
    fix b j assume bj: "(b, j) \<in> ooov\<beta>" and aj: "LB (proj b) j"
    from OLDdt bj aj obtain inner_b pseq_b sats_b where
      sqb: "sats_seqs (proj b) = Some (inner_b, pseq_b)" and innb: "inner_b b = Some sats_b" by blast
    show "\<exists>inner pseq sats. ?ss' (proj b) = Some (inner, pseq) \<and> inner b = Some sats"
    proof (cases "proj b = v")
      case False
      have "?ss' (proj b) = sats_seqs (proj b)"
        using False by (auto simp: insert_alpha_def Let_def case_prod_beta split: option.splits)
      thus ?thesis using sqb innb by auto
    next
      case True
      have sqv: "sats_seqs v = Some (inner_b, pseq_b)" using sqb True by simp
      define g where "g = (\<lambda>\<beta>. fst (update_alpha_sats Temporal.Future (case inner_b \<beta> of None \<Rightarrow> Sats [] [] | Some x \<Rightarrow> x) (List.insert i pseq_b) obs I))"
      have ss'v: "?ss' v = Some (map_of (map (\<lambda>\<beta>. (\<beta>, g \<beta>)) (back_index_all_\<beta> v back_index)), List.insert i pseq_b)"
        using sqv by (simp add: insert_alpha_def Let_def case_prod_beta g_def comp_def)
      have dompk: "set (back_index_all_\<beta> v back_index) = dom inner_b"
        using PKin[rule_format, of v b] sqv by simp
      have "b \<in> dom inner_b" using innb by auto
      hence bin: "b \<in> set (back_index_all_\<beta> v back_index)" using dompk by simp
      have "map_of (map (\<lambda>\<beta>. (\<beta>, g \<beta>)) (back_index_all_\<beta> v back_index)) b = Some (g b)"
        using bin by (simp add: map_of_map_self)
      thus ?thesis using ss'v True by auto
    qed
  qed
  show ?thesis
    by (rule wf_temporal_gc_FutureI[OF S3 S5 S6 BI1' DBA' PK' NEW'])
qed

lemma wf_temporal_gc_Future_insert_beta:
  assumes wf: "wf_temporal_gc Temporal.Future LB LA ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs back_index sats_seqs"
      and aivi: "LB (proj v) i"
      and Sobs: "wf_obs_seq obs"
      and reach: "\<And>q. q \<le> i \<Longrightarrow> tp_qualifies I obs q i \<Longrightarrow> \<forall>k. q \<le> k \<and> k < i \<longrightarrow> (proj v, k) \<in> ooov\<alpha> \<Longrightarrow>
                    \<forall>k. q \<le> k \<and> k < i \<longrightarrow> LA (proj v) k"
  shows "wf_temporal_gc Temporal.Future LB LA ooov\<alpha> (insert (v, i) ooov\<beta>) \<alpha> \<beta> proj I obs attrs (back_index_add_\<beta> (proj v) v back_index)
           (fst (insert_beta Temporal.Future (proj v) v i I obs sats_seqs))"
proof -
  let ?\<beta>' = "insert (v, i) ooov\<beta>"
  let ?bi' = "back_index_add_\<beta> (proj v) v back_index"
  let ?ss' = "fst (insert_beta Temporal.Future (proj v) v i I obs sats_seqs)"
  from wf[unfolded wf_temporal_gc_Future_unfold] have S3: "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)"
    and S5: "attrs 1 = fv_tra \<alpha>" and S6: "attrs 2 = fv_tra \<beta>"
    and BI1: "\<forall>(a, bs)\<in>set back_index. \<forall>b\<in>set bs. a = proj b"
    and DBA: "distinct (back_index_all_\<alpha> back_index)" by auto+
  from wf[unfolded wf_temporal_gc_Future_unfold] have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Future (LB \<alpha>_key) proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> LA \<alpha>_key i})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> LA \<alpha>_key i} = {}" by auto
  have GLB: "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> LB (proj b) j \<longrightarrow>
       (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats)"
    using wf[unfolded wf_temporal_gc_Future_unfold] by blast
  have BI1': "\<forall>(a, bs)\<in>set ?bi'. \<forall>b\<in>set bs. a = proj b" by (rule back_index_add_\<beta>_proj_u[OF BI1 refl])
  have DBA': "distinct (back_index_all_\<alpha> ?bi')" by (rule back_index_add_\<beta>_distinct_all_\<alpha>_u[OF DBA])
  have vbi': "proj v \<in> fst ` set ?bi'" by (simp add: fst_set_back_index_add_\<beta>)
  have PK': "\<forall>\<alpha>_key \<beta>_key. case ?ss' \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ?\<beta>' \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Future (LB \<alpha>_key) proj I obs ooov\<alpha> ?\<beta>' \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set ?bi'
        \<and> set (back_index_all_\<beta> \<alpha>_key ?bi') = dom inner \<and> (set pseq = {k. (\<alpha>_key, k) \<in> ooov\<alpha> \<and> LA \<alpha>_key k})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set ?bi' \<and> {k. (\<alpha>_key, k) \<in> ooov\<alpha> \<and> LA \<alpha>_key k} = {}"
  proof (intro allI)
    fix \<alpha>_key \<beta>_key
    show "case ?ss' \<alpha>_key of
        Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
          Some sats \<Rightarrow> \<beta>_key \<in> fst ` ?\<beta>' \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Future (LB \<alpha>_key) proj I obs ooov\<alpha> ?\<beta>' \<beta>_key sats
        | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set ?bi'
          \<and> set (back_index_all_\<beta> \<alpha>_key ?bi') = dom inner \<and> (set pseq = {k. (\<alpha>_key, k) \<in> ooov\<alpha> \<and> LA \<alpha>_key k})
      | None \<Rightarrow> \<alpha>_key \<notin> fst ` set ?bi' \<and> {k. (\<alpha>_key, k) \<in> ooov\<alpha> \<and> LA \<alpha>_key k} = {}"
    proof (cases "\<alpha>_key = proj v")
      case False
      have ss'_eq: "?ss' \<alpha>_key = sats_seqs \<alpha>_key"
        using False by (auto simp: insert_beta_def Let_def case_prod_beta split: option.splits)
      have bieq: "(\<alpha>_key \<in> fst ` set ?bi') = (\<alpha>_key \<in> fst ` set back_index)"
        using False by (simp add: fst_set_back_index_add_\<beta>)
      have g1eq: "back_index_all_\<beta> \<alpha>_key ?bi' = back_index_all_\<beta> \<alpha>_key back_index"
        using False by (rule back_index_all_\<beta>_add_\<beta>_other_u)
      show ?thesis
      proof (cases "sats_seqs \<alpha>_key")
        case None
        have pkn: "\<alpha>_key \<notin> fst ` set back_index \<and> {k. (\<alpha>_key, k) \<in> ooov\<alpha> \<and> LA \<alpha>_key k} = {}"
          using PKin[rule_format, of \<alpha>_key \<beta>_key] None by simp
        thus ?thesis using ss'_eq None bieq by simp
      next
        case (Some a)
        obtain inner pseq where sq: "sats_seqs \<alpha>_key = Some (inner, pseq)" using Some by (cases a) auto
        have key: "distinct pseq \<and> (case inner \<beta>_key of
            Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Future (LB \<alpha>_key) proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
          | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
            \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> LA \<alpha>_key i})"
          using PKin[rule_format, of \<alpha>_key \<beta>_key] sq by simp
        have ic': "case inner \<beta>_key of
            Some sats \<Rightarrow> \<beta>_key \<in> fst ` ?\<beta>' \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Future (LB \<alpha>_key) proj I obs ooov\<alpha> ?\<beta>' \<beta>_key sats
          | None \<Rightarrow> True"
        proof (cases "inner \<beta>_key")
          case None thus ?thesis by simp
        next
          case (Some sats)
          have base: "\<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Future (LB \<alpha>_key) proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats"
            using key Some by (auto split: option.splits)
          have bne: "\<beta>_key \<noteq> v" using base False by auto
          have "wf_Sats Temporal.Future (LB \<alpha>_key) proj I obs ooov\<alpha> ?\<beta>' \<beta>_key sats = wf_Sats Temporal.Future (LB \<alpha>_key) proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats"
            using bne by (intro wf_Sats_cong) auto
          thus ?thesis using base Some by auto
        qed
        show ?thesis using ss'_eq sq key ic' bieq g1eq by (simp split: option.splits)
      qed
    next
      case True
      note \<alpha>v = True
      show ?thesis
      proof (cases "sats_seqs (proj v)")
        case None
        have nob: "\<forall>j. (v, j) \<in> ooov\<beta> \<longrightarrow> \<not> LB (proj v) j"
        proof (intro allI impI)
          fix j assume "(v, j) \<in> ooov\<beta>"
          show "\<not> LB (proj v) j"
          proof
            assume "LB (proj v) j"
            with GLB \<open>(v, j) \<in> ooov\<beta>\<close> obtain inn ps where "sats_seqs (proj v) = Some (inn, ps)" by blast
            thus False using None by simp
          qed
        qed
        have wfbase: "wf_Sats Temporal.Future (LB (proj v)) proj I obs ooov\<alpha> ooov\<beta> v (Sats [] [])"
          by (rule wf_Sats_Future_empty[OF nob])
        have empty\<alpha>: "{k. (proj v, k) \<in> ooov\<alpha> \<and> LA (proj v) k} = {}"
          using PKin[rule_format, of "proj v" v] None by auto
        have pinv: "set [] = {j. (proj v, j) \<in> ooov\<alpha> \<and> LA (proj v) j}" using empty\<alpha> by simp
        let ?sats' = "fst (insert_beta_in_sats (Sats [] []) Temporal.Future i I obs [])"
        have heart: "wf_Sats Temporal.Future (LB (proj v)) proj I obs ooov\<alpha> ?\<beta>' v ?sats'"
          by (rule wf_Sats_Future_insert_beta_in_sats[OF wfbase pinv _ Sobs aivi reach]) simp
        have ss'v: "?ss' (proj v) = Some ((Map.empty)(v \<mapsto> ?sats'), [])"
          using None by (simp add: insert_beta_def Let_def case_prod_beta)
        have vnbi: "proj v \<notin> fst ` set back_index" using PKin[rule_format, of "proj v" v] None by auto
        have all\<beta>: "back_index_all_\<beta> (proj v) back_index = []"
        proof -
          have "find (\<lambda>(val, _). val = proj v) back_index = None"
            using vnbi by (auto simp: find_None_iff case_prod_beta image_iff)
          thus ?thesis by (simp add: back_index_all_\<beta>_def)
        qed
        have g1: "set (back_index_all_\<beta> (proj v) ?bi') = dom ((Map.empty)(v \<mapsto> ?sats'))"
          using back_index_all_\<beta>_add_\<beta>_same_u[of "proj v" v back_index] all\<beta> by simp
        have setp: "set [] = {k. (proj v, k) \<in> ooov\<alpha> \<and> LA (proj v) k}" using empty\<alpha> by simp
        have innerc: "case ((Map.empty)(v \<mapsto> ?sats')) \<beta>_key of
            Some sats \<Rightarrow> \<beta>_key \<in> fst ` ?\<beta>' \<and> proj v = proj \<beta>_key \<and> wf_Sats Temporal.Future (LB (proj v)) proj I obs ooov\<alpha> ?\<beta>' \<beta>_key sats
          | None \<Rightarrow> True"
        proof (cases "\<beta>_key = v")
          case True
          have "wf_Sats Temporal.Future (LB (proj v)) proj I obs ooov\<alpha> ?\<beta>' v ?sats'" by (rule heart)
          thus ?thesis using True by simp
        next
          case False thus ?thesis by simp
        qed
        show ?thesis unfolding \<alpha>v ss'v option.case prod.case using setp innerc vbi' g1 by simp
      next
        case (Some a)
        obtain inner_map pseq where sq: "sats_seqs (proj v) = Some (inner_map, pseq)" using Some by (cases a) auto
        have vkey: "distinct pseq \<and> (case inner_map v of
            Some sats \<Rightarrow> v \<in> fst ` ooov\<beta> \<and> proj v = proj v \<and> wf_Sats Temporal.Future (LB (proj v)) proj I obs ooov\<alpha> ooov\<beta> v sats
          | None \<Rightarrow> True) \<and> proj v \<in> fst ` set back_index
            \<and> set (back_index_all_\<beta> (proj v) back_index) = dom inner_map \<and> (set pseq = {i. (proj v, i) \<in> ooov\<alpha> \<and> LA (proj v) i})"
          using PKin[rule_format, of "proj v" v] sq by simp
        have dpseq: "distinct pseq" using vkey by simp
        have dompk: "set (back_index_all_\<beta> (proj v) back_index) = dom inner_map" using vkey by simp
        have pinv: "set pseq = {j. (proj v, j) \<in> ooov\<alpha> \<and> LA (proj v) j}" using vkey by simp
        let ?base = "case inner_map v of Some s \<Rightarrow> s | None \<Rightarrow> Sats [] []"
        let ?sats' = "fst (insert_beta_in_sats ?base Temporal.Future i I obs pseq)"
        have wfbase: "wf_Sats Temporal.Future (LB (proj v)) proj I obs ooov\<alpha> ooov\<beta> v ?base"
        proof (cases "inner_map v")
          case None
          have "\<forall>j. (v, j) \<in> ooov\<beta> \<longrightarrow> \<not> LB (proj v) j"
          proof (intro allI impI)
            fix j assume "(v, j) \<in> ooov\<beta>"
            show "\<not> LB (proj v) j"
            proof
              assume "LB (proj v) j"
              with GLB \<open>(v,j)\<in>ooov\<beta>\<close> obtain inn ps st where "sats_seqs (proj v) = Some (inn, ps)" "inn v = Some st" by blast
              thus False using sq None by simp
            qed
          qed
          hence "wf_Sats Temporal.Future (LB (proj v)) proj I obs ooov\<alpha> ooov\<beta> v (Sats [] [])"
            by (rule wf_Sats_Future_empty)
          thus ?thesis using None by simp
        next
          case (Some s)
          have "wf_Sats Temporal.Future (LB (proj v)) proj I obs ooov\<alpha> ooov\<beta> v s" using vkey Some by (auto split: option.splits)
          thus ?thesis using Some by simp
        qed
        have heart: "wf_Sats Temporal.Future (LB (proj v)) proj I obs ooov\<alpha> ?\<beta>' v ?sats'"
          by (rule wf_Sats_Future_insert_beta_in_sats[OF wfbase pinv dpseq Sobs aivi reach])
        have ss'v: "?ss' (proj v) = Some (inner_map(v \<mapsto> ?sats'), pseq)"
          using sq by (simp add: insert_beta_def Let_def case_prod_beta)
        have g1: "set (back_index_all_\<beta> (proj v) ?bi') = dom (inner_map(v \<mapsto> ?sats'))"
        proof -
          have "set (back_index_all_\<beta> (proj v) ?bi') = insert v (set (back_index_all_\<beta> (proj v) back_index))"
            by (rule back_index_all_\<beta>_add_\<beta>_same_u)
          also have "\<dots> = insert v (dom inner_map)" using dompk by simp
          also have "\<dots> = dom (inner_map(v \<mapsto> ?sats'))" by simp
          finally show ?thesis .
        qed
        have innerc: "case (inner_map(v \<mapsto> ?sats')) \<beta>_key of
            Some sats \<Rightarrow> \<beta>_key \<in> fst ` ?\<beta>' \<and> proj v = proj \<beta>_key \<and> wf_Sats Temporal.Future (LB (proj v)) proj I obs ooov\<alpha> ?\<beta>' \<beta>_key sats
          | None \<Rightarrow> True"
        proof (cases "\<beta>_key = v")
          case True
          have "v \<in> fst ` ?\<beta>'" by force
          thus ?thesis using True heart by simp
        next
          case False
          show ?thesis
          proof (cases "inner_map \<beta>_key")
            case None thus ?thesis using False by simp
          next
            case (Some sats)
            have base: "\<beta>_key \<in> fst ` ooov\<beta> \<and> proj v = proj \<beta>_key \<and> wf_Sats Temporal.Future (LB (proj v)) proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats"
              using PKin[rule_format, of "proj v" \<beta>_key] sq Some by (auto split: option.splits)
            have "wf_Sats Temporal.Future (LB (proj v)) proj I obs ooov\<alpha> ?\<beta>' \<beta>_key sats = wf_Sats Temporal.Future (LB (proj v)) proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats"
              using False by (intro wf_Sats_cong) auto
            thus ?thesis using base Some False by auto
          qed
        qed
        show ?thesis unfolding \<alpha>v ss'v option.case prod.case using dpseq pinv innerc vbi' g1 by simp
      qed
    qed
  qed
  have GLB': "\<forall>b j. (b, j) \<in> ?\<beta>' \<and> LB (proj b) j \<longrightarrow>
       (\<exists>inner pseq sats. ?ss' (proj b) = Some (inner, pseq) \<and> inner b = Some sats)"
  proof (intro allI impI, elim conjE)
    fix b j assume bj: "(b, j) \<in> ?\<beta>'" and aj: "LB (proj b) j"
    show "\<exists>inner pseq sats. ?ss' (proj b) = Some (inner, pseq) \<and> inner b = Some sats"
    proof (cases "b = v")
      case True
      have "\<exists>inner pseq. ?ss' (proj v) = Some (inner, pseq) \<and> inner v \<noteq> None"
      proof (cases "sats_seqs (proj v)")
        case None
        thus ?thesis by (simp add: insert_beta_def Let_def case_prod_beta)
      next
        case (Some a)
        obtain inner_map pseq where sq: "sats_seqs (proj v) = Some (inner_map, pseq)" using Some by (cases a) auto
        thus ?thesis by (simp add: insert_beta_def Let_def case_prod_beta)
      qed
      thus ?thesis using True by auto
    next
      case False
      hence bo: "(b, j) \<in> ooov\<beta>" using bj by simp
      from GLB bo aj obtain inner_b pseq_b sats_b where
        sqb: "sats_seqs (proj b) = Some (inner_b, pseq_b)" and innb: "inner_b b = Some sats_b" by blast
      show ?thesis
      proof (cases "proj b = proj v")
        case False
        have "?ss' (proj b) = sats_seqs (proj b)"
          using False by (auto simp: insert_beta_def Let_def case_prod_beta split: option.splits)
        thus ?thesis using sqb innb by auto
      next
        case True
        obtain inner_map pseq where sqv: "sats_seqs (proj v) = Some (inner_map, pseq)"
          using sqb True by auto
        have iev: "inner_map = inner_b" using sqv sqb True by simp
        have ss'v: "?ss' (proj v) = Some (inner_map(v \<mapsto> fst (insert_beta_in_sats (case inner_map v of Some s \<Rightarrow> s | None \<Rightarrow> Sats [] []) Temporal.Future i I obs pseq)), pseq)"
          using sqv by (simp add: insert_beta_def Let_def case_prod_beta)
        have "(inner_map(v \<mapsto> fst (insert_beta_in_sats (case inner_map v of Some s \<Rightarrow> s | None \<Rightarrow> Sats [] []) Temporal.Future i I obs pseq))) b \<noteq> None"
          using innb iev by (cases "b = v") auto
        thus ?thesis using ss'v True by auto
      qed
    qed
  qed
  show ?thesis
    by (rule wf_temporal_gc_FutureI[OF S3 S5 S6 BI1' DBA' PK' GLB'])
qed

lemma wf_temporal_gc_Future_insert_time:
  assumes wf:     "wf_temporal_gc Temporal.Future LB LA ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs back_index sats_seqs"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and afroz:  "\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow>
                     (\<forall>s\<in>set (active sats). ts_frozen_fut proj I obs obs' ooov\<alpha> \<beta>_key s)"
      and pseqmax: "\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow>
                     parked_ts_bound_fut proj ooov\<alpha> I obs' \<beta>_key sats"
      and Sobs:   "wf_obs_seq obs"
  shows "wf_temporal_gc Temporal.Future LB LA ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs' attrs back_index
           (fst (insert_time Temporal.Future tp obs' I back_index sats_seqs))"
proof -
  let ?ss' = "fst (insert_time Temporal.Future tp obs' I back_index sats_seqs)"
  from wf[unfolded wf_temporal_gc_Future_unfold] have S3: "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)"
    and S5: "attrs 1 = fv_tra \<alpha>" and S6: "attrs 2 = fv_tra \<beta>"
    and BI1: "\<forall>(a, bs)\<in>set back_index. \<forall>b\<in>set bs. a = proj b"
    and DBA: "distinct (back_index_all_\<alpha> back_index)" by auto+
  from wf[unfolded wf_temporal_gc_Future_unfold] have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Future (LB \<alpha>_key) proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> LA \<alpha>_key i})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> LA \<alpha>_key i} = {}" by auto
  have PK': "\<forall>\<alpha>_key \<beta>_key. case ?ss' \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Future (LB \<alpha>_key) proj I obs' ooov\<alpha> ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> LA \<alpha>_key i})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> LA \<alpha>_key i} = {}"
  proof (intro allI)
    fix \<alpha>_key \<beta>_key
    show "case ?ss' \<alpha>_key of
        Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
          Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Future (LB \<alpha>_key) proj I obs' ooov\<alpha> ooov\<beta> \<beta>_key sats
        | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
          \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> LA \<alpha>_key i})
      | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> LA \<alpha>_key i} = {}"
    proof (cases "sats_seqs \<alpha>_key")
      case None
      have pkn: "\<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> LA \<alpha>_key i} = {}"
        using PKin[rule_format, of \<alpha>_key \<beta>_key] None by simp
      hence "?ss' \<alpha>_key = None" by (simp add: insert_time_dom)
      thus ?thesis using pkn by simp
    next
      case (Some a)
      obtain inner pseq where sq: "sats_seqs \<alpha>_key = Some (inner, pseq)" using Some by (cases a) auto
      have key: "distinct pseq \<and> (case inner \<beta>_key of
          Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Future (LB \<alpha>_key) proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
        | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
          \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> LA \<alpha>_key i})"
        using PKin[rule_format, of \<alpha>_key \<beta>_key] sq by simp
      have m\<alpha>: "\<alpha>_key \<in> fst ` set back_index" using key by simp
      have dompk: "set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner" using key by simp
      define inn where "inn = map_of (zip (back_index_all_\<beta> \<alpha>_key back_index)
              (map (\<lambda>\<beta>. fst (case inner \<beta> of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Future sats obs' I))
                   (back_index_all_\<beta> \<alpha>_key back_index)))"
      have look: "?ss' \<alpha>_key = Some (inn, pseq)"
        unfolding inn_def by (rule insert_time_lookup[where sats_seqs=sats_seqs and \<alpha>_key=\<alpha>_key, OF sq m\<alpha>])
      have domnew: "set (back_index_all_\<beta> \<alpha>_key back_index) = dom inn"
        unfolding inn_def by (simp add: dom_map_of_zip)
      have innerc: "case inn \<beta>_key of
          Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Future (LB \<alpha>_key) proj I obs' ooov\<alpha> ooov\<beta> \<beta>_key sats
        | None \<Rightarrow> True"
      proof (cases "\<beta>_key \<in> set (back_index_all_\<beta> \<alpha>_key back_index)")
        case True
        have iv: "inn \<beta>_key = Some (fst (case inner \<beta>_key of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Future sats obs' I))"
          unfolding inn_def using True by (simp add: map_of_zip_map)
        have "\<beta>_key \<in> dom inner" using True dompk by simp
        then obtain sats where ims: "inner \<beta>_key = Some sats" by auto
        have base: "\<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Future (LB \<alpha>_key) proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats"
          using key ims by (auto split: option.splits)
        have wfs: "wf_Sats Temporal.Future (LB \<alpha>_key) proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats" using base by blast
        have afz: "\<forall>s\<in>set (active sats). ts_frozen_fut proj I obs obs' ooov\<alpha> \<beta>_key s" using afroz sq ims by blast
        have pm: "parked_ts_bound_fut proj ooov\<alpha> I obs' \<beta>_key sats" by (rule pseqmax[rule_format, OF sq ims])
        have wfnew: "wf_Sats Temporal.Future (LB \<alpha>_key) proj I obs' ooov\<alpha> ooov\<beta> \<beta>_key (fst (update_sats_time Temporal.Future sats obs' I))"
          by (rule wf_Sats_Future_update_sats_time[OF wfs obs' Sobs notlit tslo tshi afz pm])
        have iv2: "inn \<beta>_key = Some (fst (update_sats_time Temporal.Future sats obs' I))" using iv ims by simp
        show ?thesis using iv2 base wfnew by simp
      next
        case False
        have "inn \<beta>_key = None" unfolding inn_def using False by (simp add: map_of_zip_map)
        thus ?thesis by simp
      qed
      have "distinct pseq \<and> (case inn \<beta>_key of
          Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Future (LB \<alpha>_key) proj I obs' ooov\<alpha> ooov\<beta> \<beta>_key sats
        | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
          \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inn \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> LA \<alpha>_key i})"
        using key innerc m\<alpha> domnew by blast
      thus ?thesis unfolding look by simp
    qed
  qed
  have OLDdt: "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> LB (proj b) j \<longrightarrow>
       (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats)"
    using wf[unfolded wf_temporal_gc_Future_unfold] by blast
  have NEW': "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> LB (proj b) j \<longrightarrow>
       (\<exists>inner pseq sats. ?ss' (proj b) = Some (inner, pseq) \<and> inner b = Some sats)"
  proof (intro allI impI, elim conjE)
    fix b j assume bj: "(b, j) \<in> ooov\<beta>" and aj: "LB (proj b) j"
    from OLDdt bj aj obtain inner_b pseq_b sats_b where
      sqb: "sats_seqs (proj b) = Some (inner_b, pseq_b)" and innb: "inner_b b = Some sats_b" by blast
    have m\<alpha>b: "proj b \<in> fst ` set back_index" using PKin[rule_format, of "proj b" b] sqb by simp
    have dompk: "set (back_index_all_\<beta> (proj b) back_index) = dom inner_b" using PKin[rule_format, of "proj b" b] sqb by simp
    define inn where "inn = map_of (zip (back_index_all_\<beta> (proj b) back_index)
            (map (\<lambda>\<beta>. fst (case inner_b \<beta> of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Future sats obs' I))
                 (back_index_all_\<beta> (proj b) back_index)))"
    have look: "?ss' (proj b) = Some (inn, pseq_b)"
      unfolding inn_def by (rule insert_time_lookup[where sats_seqs=sats_seqs and \<alpha>_key="proj b", OF sqb m\<alpha>b])
    have "b \<in> dom inner_b" using innb by auto
    hence bin: "b \<in> set (back_index_all_\<beta> (proj b) back_index)" using dompk by simp
    have "inn b = Some (fst (case inner_b b of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Future sats obs' I))"
      unfolding inn_def using bin by (simp add: map_of_zip_map)
    hence "inn b = Some (fst (update_sats_time Temporal.Future sats_b obs' I))" using innb by simp
    thus "\<exists>inner pseq sats. ?ss' (proj b) = Some (inner, pseq) \<and> inner b = Some sats" using look by auto
  qed
  show ?thesis
    by (rule wf_temporal_gc_FutureI[OF S3 S5 S6 BI1 DBA PK' NEW'])
qed

section \<open>PART 0: helpers\<close>

lemma active_out_imp_seq_gc_fut:
  assumes wf: "wf_Sats Temporal.Future L proj I obs ooov\<alpha> ooov\<beta> v sats"
      and s:  "s \<in> set (active sats)"
      and m1: "lowest_out s \<le> m" and m2: "m \<le> highest_out s"
  shows "\<exists>j. (v, m, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs m j"
proof -
  have wfs: "wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v s"
    using wf s by (simp add: wf_Sats_Future_iff_guarded)
  have "{lowest_out s..highest_out s} =
        {q. \<exists>j. (v, q, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s
                \<and> tp_qualifies I obs q j}"
    using wfs by (simp add: wf_Sat_Future_def)
  thus ?thesis using m1 m2 by auto
qed

text \<open>A verdict of a live witness is among the outputs of an active record.\<close>

lemma seq_imp_active_out_gc_fut:
  assumes wf:  "wf_Sats Temporal.Future L proj I obs ooov\<alpha> ooov\<beta> v sats"
      and seq: "(v, m, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta>"
      and ir:  "tp_qualifies I obs m j"
      and aj:  "L j"
  shows "\<exists>s\<in>set (active sats). lowest_out s \<le> m \<and> m \<le> highest_out s"
proof -
  from wf[unfolded wf_Sats_Future_iff_guarded]
  have cov: "\<forall>i j. (v, i, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<longrightarrow> L j \<longrightarrow>
      (if \<exists>i'. (v, i', j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs i' j
       then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
       else \<exists>s\<in>set (parked sats). beta_tp s = j)" by blast
  have act: "\<exists>i'. (v, i', j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs i' j" using seq ir by blast
  have "\<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}"
    using cov[rule_format, OF seq aj] act by simp
  then obtain s where s: "s \<in> set (active sats)" and jin: "j \<in> {lowest_tp s..highest_tp s}" by blast
  have wfs: "wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v s"
    using wf s by (simp add: wf_Sats_Future_iff_guarded)
  have "{lowest_out s..highest_out s} =
        {q. \<exists>j. (v, q, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s
                \<and> tp_qualifies I obs q j}"
    using wfs by (simp add: wf_Sat_Future_def)
  hence "m \<in> {lowest_out s..highest_out s}" using seq ir jin by auto
  thus ?thesis using s by auto
qed

section \<open>PART 1: \<beta>-input OUT leg\<close>

text \<open>\<^bold>\<open>No verdict twice.\<close>  A verdict the new witness produces may already be a verdict of an old
  witness; the old witness is then still live (\<open>dedup\<close>), so its record still holds the verdict
  among its outputs.\<close>

lemma insert_beta_in_sats_out_gc_fut:
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats Temporal.Future L proj I obs ooov\<alpha> ooov\<beta> v sats"
      and inv:   "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> LA k}"
      and dist:  "distinct pseq"
      and reach: "\<And>q. q \<le> i \<Longrightarrow> tp_qualifies I obs q i \<Longrightarrow> \<forall>k. q \<le> k \<and> k < i \<longrightarrow> (proj v, k) \<in> ooov\<alpha> \<Longrightarrow>
                     \<forall>k. q \<le> k \<and> k < i \<longrightarrow> LA k"
      and dedup: "\<And>j m. (v, m, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<Longrightarrow> tp_qualifies I obs m j \<Longrightarrow>
                     (v, m, i) \<in> SEQ_fut proj ooov\<alpha> (insert (v, i) ooov\<beta>) \<Longrightarrow> tp_qualifies I obs m i \<Longrightarrow> L j"
  shows "set (snd (insert_beta_in_sats sats Temporal.Future i I obs pseq))
       = {m. (v, m, i) \<in> SEQ_fut proj ooov\<alpha> (insert (v, i) ooov\<beta>)
             \<and> tp_qualifies I obs m i
             \<and> \<not> (\<exists>j. (v, m, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs m j)}"
  (is "_ = ?D")
proof -
  obtain result ov where cs: "compute_sat Temporal.Future i I obs pseq = (result, ov)" by fastforce
  show ?thesis
  proof (cases result)
    case (Inl sq)
    have csInl: "compute_sat Temporal.Future i I obs pseq = (Inl sq, ov)" using cs Inl by simp
    have noout: "\<not> (\<exists>k. (v, k, i) \<in> SEQ_fut proj ooov\<alpha> (insert (v, i) ooov\<beta>)
                       \<and> tp_qualifies I obs k i)"
      by (rule compute_sat_Inl_no_out_fut[where proj = proj and v = v, OF csInl wfobs inv dist reach])
    have out0: "snd (insert_beta_in_sats sats Temporal.Future i I obs pseq) = []"
      using csInl by (simp add: insert_beta_in_sats_def insert_into_parked_def Let_def split: prod.split)
    have "?D = {}" using noout by blast
    thus ?thesis using out0 by simp
  next
    case (Inr lone)
    have csInr: "compute_sat Temporal.Future i I obs pseq = (Inr lone, ov)" using cs Inr by simp
    have out_eq: "snd (insert_beta_in_sats sats Temporal.Future i I obs pseq)
        = snd (insert_into_active_inner Temporal.Future (active sats) lone True)"
      using csInr by (simp add: insert_beta_in_sats_def insert_into_active_def Let_def split: prod.split)
    have wfl: "wf_Sat Temporal.Future proj I obs ooov\<alpha> (insert (v, i) ooov\<beta>) v lone"
      by (rule compute_sat_Inr_wf_Sat_Future[where proj = proj and v = v, OF csInr wfobs inv dist reach])
    have lonef: "seq lone \<le> lowest_out lone \<and> lowest_out lone \<le> highest_out lone \<and> highest_out lone \<le> highest_tp lone"
      using wfl by (auto simp: wf_Sat_Future_unfold)
    from wf[unfolded wf_Sats_Future_iff_guarded]
    have wfa: "\<forall>s\<in>set (active sats). wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v s"
      and srt: "sorted_wrt (\<lambda>a b. highest_tp a < lowest_tp b) (active sats)"
      and nov: "\<not> overlap (active sats) Temporal.Future" by blast+
    have uo: "set (snd (insert_into_active_inner Temporal.Future (active sats) lone True))
        = {lowest_out lone..highest_out lone} - (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
      by (rule insert_into_active_inner_out[OF wfobs wfa srt nov lonef[folded sat_ordered_Future_def]])
    have nr: "{lowest_out lone..highest_out lone}
        = {m. (v, m, i) \<in> SEQ_fut proj ooov\<alpha> (insert (v, i) ooov\<beta>) \<and> tp_qualifies I obs m i}"
      by (rule compute_sat_Inr_newreach_fut[where proj = proj and v = v and ooov\<beta> = ooov\<beta>,
            OF csInr wfobs inv dist reach])
    have seteq: "{lowest_out lone..highest_out lone} - (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s}) = ?D"
    proof (rule set_eqI, rule iffI)
      fix m assume "m \<in> {lowest_out lone..highest_out lone} - (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
      hence mr: "m \<in> {lowest_out lone..highest_out lone}"
        and mn: "m \<notin> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})" by auto
      have mNEW: "(v, m, i) \<in> SEQ_fut proj ooov\<alpha> (insert (v, i) ooov\<beta>) \<and> tp_qualifies I obs m i"
        using mr nr by auto
      have nold: "\<not> (\<exists>j. (v, m, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs m j)"
      proof
        assume "\<exists>j. (v, m, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs m j"
        then obtain j where seqj: "(v, m, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta>"
          and tqj: "tp_qualifies I obs m j" by blast
        have aj: "L j" using dedup[OF seqj tqj] mNEW by blast
        from seq_imp_active_out_gc_fut[OF wf seqj tqj aj]
        obtain s where "s \<in> set (active sats)" and "lowest_out s \<le> m \<and> m \<le> highest_out s" by blast
        thus False using mn by auto
      qed
      show "m \<in> ?D" using mNEW nold by blast
    next
      fix m assume "m \<in> ?D"
      hence mNEW: "(v, m, i) \<in> SEQ_fut proj ooov\<alpha> (insert (v, i) ooov\<beta>)"
        and mq: "tp_qualifies I obs m i"
        and nold: "\<not> (\<exists>j. (v, m, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs m j)" by blast+
      have mr: "m \<in> {lowest_out lone..highest_out lone}" using mNEW mq nr by auto
      have mn: "m \<notin> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
      proof
        assume "m \<in> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
        then obtain s where s: "s \<in> set (active sats)"
          and m1: "lowest_out s \<le> m" and m2: "m \<le> highest_out s" by auto
        from active_out_imp_seq_gc_fut[OF wf s m1 m2] nold show False by blast
      qed
      show "m \<in> {lowest_out lone..highest_out lone} - (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
        using mr mn by blast
    qed
    show ?thesis using out_eq uo seteq by simp
  qed
qed

lemma insert_beta_out_gc_fut:
  assumes wf: "wf_temporal_gc Temporal.Future LB LA ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs back_index sats_seqs"
      and wfobs: "wf_obs_seq obs"
      and reach: "\<And>q. q \<le> i \<Longrightarrow> tp_qualifies I obs q i \<Longrightarrow> \<forall>k. q \<le> k \<and> k < i \<longrightarrow> (proj v, k) \<in> ooov\<alpha> \<Longrightarrow>
                     \<forall>k. q \<le> k \<and> k < i \<longrightarrow> LA (proj v) k"
      and dedup: "\<And>j m. (v, m, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<Longrightarrow> tp_qualifies I obs m j \<Longrightarrow>
                     (v, m, i) \<in> SEQ_fut proj ooov\<alpha> (insert (v, i) ooov\<beta>) \<Longrightarrow> tp_qualifies I obs m i \<Longrightarrow> LB (proj v) j"
  shows "set (snd (insert_beta Temporal.Future (proj v) v i I obs sats_seqs))
       = {m. (v, m, i) \<in> SEQ_fut proj ooov\<alpha> (insert (v, i) ooov\<beta>)
             \<and> tp_qualifies I obs m i
             \<and> \<not> (\<exists>j. (v, m, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs m j)}"
  (is "_ = ?D")
proof -
  from wf[unfolded wf_temporal_gc_Future_unfold] have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key
                    \<and> wf_Sats Temporal.Future (LB \<alpha>_key) proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
        \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> LA \<alpha>_key i})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> LA \<alpha>_key i} = {}"
    by auto
  from wf[unfolded wf_temporal_gc_Future_unfold] have GLB: "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> LB (proj b) j \<longrightarrow>
      (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats)" by blast
  show ?thesis
  proof (cases "sats_seqs (proj v)")
    case None
    have empt: "{k. (proj v, k) \<in> ooov\<alpha> \<and> LA (proj v) k} = {}"
      using PKin[rule_format, of "proj v" v] None by simp
    have nvb: "\<forall>j. (v, j) \<in> ooov\<beta> \<longrightarrow> \<not> LB (proj v) j"
    proof (intro allI impI notI)
      fix j assume "(v, j) \<in> ooov\<beta>" and "LB (proj v) j"
      then obtain inner pseq where "sats_seqs (proj v) = Some (inner, pseq)"
        using GLB by blast
      thus False using None by simp
    qed
    have out_eq: "snd (insert_beta Temporal.Future (proj v) v i I obs sats_seqs)
        = snd (insert_beta_in_sats (Sats [] []) Temporal.Future i I obs [])"
      using None by (simp add: insert_beta_def Let_def split: prod.split)
    have wfe: "wf_Sats Temporal.Future (LB (proj v)) proj I obs ooov\<alpha> ooov\<beta> v (Sats [] [])"
      by (rule wf_Sats_Future_empty) (use nvb in blast)
    have inv0: "set ([] :: nat list) = {k. (proj v, k) \<in> ooov\<alpha> \<and> LA (proj v) k}"
      using empt by simp
    have dist0: "distinct ([] :: nat list)" by simp
    show ?thesis
      unfolding out_eq by (rule insert_beta_in_sats_out_gc_fut[OF wfobs wfe inv0 dist0 reach dedup])
  next
    case (Some a)
    obtain inner pseq where sq: "sats_seqs (proj v) = Some (inner, pseq)" using Some by (cases a) auto
    have key: "distinct pseq \<and> (case inner v of
        Some sats \<Rightarrow> v \<in> fst ` ooov\<beta> \<and> proj v = proj v
                    \<and> wf_Sats Temporal.Future (LB (proj v)) proj I obs ooov\<alpha> ooov\<beta> v sats
      | None \<Rightarrow> True) \<and> proj v \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> (proj v) back_index) = dom inner
        \<and> (set pseq = {i. (proj v, i) \<in> ooov\<alpha> \<and> LA (proj v) i})"
      using PKin[rule_format, of "proj v" v] sq by simp
    have dpseq: "distinct pseq" using key by simp
    have invp: "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> LA (proj v) k}" using key by simp
    show ?thesis
    proof (cases "inner v")
      case None
      have nvb: "\<forall>j. (v, j) \<in> ooov\<beta> \<longrightarrow> \<not> LB (proj v) j"
      proof (intro allI impI notI)
        fix j assume "(v, j) \<in> ooov\<beta>" and "LB (proj v) j"
        then obtain inner' pseq' sats' where l1: "sats_seqs (proj v) = Some (inner', pseq')"
          and l2: "inner' v = Some sats'" using GLB by blast
        have "inner' = inner" using l1 sq by simp
        thus False using l2 None by simp
      qed
      have out_eq: "snd (insert_beta Temporal.Future (proj v) v i I obs sats_seqs)
          = snd (insert_beta_in_sats (Sats [] []) Temporal.Future i I obs pseq)"
        using sq None by (simp add: insert_beta_def Let_def split: prod.split)
      have wfe: "wf_Sats Temporal.Future (LB (proj v)) proj I obs ooov\<alpha> ooov\<beta> v (Sats [] [])"
        by (rule wf_Sats_Future_empty) (use nvb in blast)
      show ?thesis unfolding out_eq by (rule insert_beta_in_sats_out_gc_fut[OF wfobs wfe invp dpseq reach dedup])
    next
      case (Some sats0)
      have wfsats: "wf_Sats Temporal.Future (LB (proj v)) proj I obs ooov\<alpha> ooov\<beta> v sats0"
        using key Some by (auto split: option.splits)
      have out_eq: "snd (insert_beta Temporal.Future (proj v) v i I obs sats_seqs)
          = snd (insert_beta_in_sats sats0 Temporal.Future i I obs pseq)"
        using sq Some by (simp add: insert_beta_def Let_def split: prod.split)
      show ?thesis unfolding out_eq by (rule insert_beta_in_sats_out_gc_fut[OF wfobs wfsats invp dpseq reach dedup])
    qed
  qed
qed

section \<open>PART 2: \<alpha>-input OUT leg\<close>

lemma update_alpha_out_gc_fut:
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats Temporal.Future L proj I obs ooov\<alpha> ooov\<beta> v sats"
      and pmax:  "parked_nq_fut proj ooov\<alpha> I obs v sats"
      and inv':  "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>' \<and> LA k}"
      and dist': "distinct pseq'"
      and sub:   "ooov\<alpha> \<subseteq> ooov\<alpha>'"
      and newlive: "\<And>q tp. q \<le> tp \<Longrightarrow> \<not> tp_fails I obs q tp \<Longrightarrow>
                       (\<forall>k\<in>{q..<tp}. (proj v,k) \<in> ooov\<alpha>') \<Longrightarrow> \<not> (\<forall>k\<in>{q..<tp}. (proj v,k) \<in> ooov\<alpha>) \<Longrightarrow>
                       \<forall>k. q \<le> k \<and> k < tp \<longrightarrow> LA k"
      and newwit: "\<And>j m. (v, m, j) \<in> SEQ_fut proj ooov\<alpha>' ooov\<beta> \<Longrightarrow> tp_qualifies I obs m j \<Longrightarrow>
                       (v, m, j) \<notin> SEQ_fut proj ooov\<alpha> ooov\<beta> \<Longrightarrow> L j"
      and dedup: "\<And>j m a. (v, m, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<Longrightarrow> tp_qualifies I obs m j \<Longrightarrow>
                       (v, m, a) \<in> SEQ_fut proj ooov\<alpha>' ooov\<beta> \<Longrightarrow> tp_qualifies I obs m a \<Longrightarrow>
                       (v, m, a) \<notin> SEQ_fut proj ooov\<alpha> ooov\<beta> \<Longrightarrow> L j"
  shows "set (snd (update_alpha_sats Temporal.Future sats pseq' obs I))
       = {q. \<exists>j. (v, q, j) \<in> SEQ_fut proj ooov\<alpha>' ooov\<beta> \<and> tp_qualifies I obs q j}
         - {q. \<exists>j. (v, q, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs q j}"
  (is "?E = ?new - ?old")
proof -
  have wfres: "wf_Sats Temporal.Future L proj I obs ooov\<alpha>' ooov\<beta> v (fst (update_alpha_sats Temporal.Future sats pseq' obs I))"
    by (rule wf_Sats_Future_update_alpha_sats[OF wfobs wf pmax inv' dist' sub newlive])
  define active' where "active' = map (\<lambda>sat. pseq_fn_sat Temporal.Future sat pseq') (active sats)"
  define parked' where "parked' = map (\<lambda>sat. pseq_fn_seq Temporal.Future sat pseq') (parked sats)"
  let ?U = "update_alpha_sats Temporal.Future sats pseq' obs I"
  let ?Hin = "\<Union>s\<in>set (active sats). {lowest_out s..highest_out s}"
  have ua: "?U = update_sats_time Temporal.Future (Sats active' parked') obs I"
    by (simp add: update_alpha_sats_def Let_def active'_def parked'_def)
  obtain prk unp out where sp: "split_on_opt_time_passive Temporal.Future parked' [] [] [] obs I = (prk, unp, out)"
    by (cases "split_on_opt_time_passive Temporal.Future parked' [] [] [] obs I") auto
  obtain kept upd out' where sa: "split_on_opt_time_active Temporal.Future active' [] [] [] obs I = (kept, upd, out')"
    by (cases "split_on_opt_time_active Temporal.Future active' [] [] [] obs I") auto
  obtain nact out'' where au: "apply_updates_list Temporal.Future kept (unp @ upd) [] = (nact, out'')"
    by (cases "apply_updates_list Temporal.Future kept (unp @ upd) []") auto
  have snd_eq: "snd ?U = filter (\<lambda>q. q \<notin> set (concat (map (\<lambda>s. [lowest_out s ..< highest_out s + 1]) active'))) (List.remdups (out @ out' @ out''))"
    using ua sp sa au by (simp add: update_sats_time_def Let_def)
  have nact_eq: "active (fst ?U) = nact"
    using ua sp sa au by (simp add: update_sats_time_def Let_def)
  have av'_out: "(\<Union>s\<in>set active'. {lowest_out s..highest_out s}) = ?Hin"
    by (force simp: active'_def pseq_fn_sat_out)
  have filt_eq: "set (concat (map (\<lambda>s. [lowest_out s ..< highest_out s + 1]) active')) = ?Hin"
    using av'_out
    by (metis (no_types, lifting) List.bind_def SUP_cong Suc_eq_plus1 atLeastAtMost_upt set_list_bind)
  have wfa: "\<forall>s\<in>set (active sats). wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v s"
    using wf by (simp add: wf_Sats_Future_iff_guarded)
  have apark: "\<forall>s\<in>set (parked sats). alive_park L s"
    using wf by (simp add: wf_Sats_Future_iff_guarded)
  have oldsound: "?Hin \<subseteq> ?old"
  proof
    fix q assume "q \<in> ?Hin"
    then obtain s where sa0: "s \<in> set (active sats)" and qs: "lowest_out s \<le> q" "q \<le> highest_out s" by auto
    show "q \<in> ?old" using active_out_imp_seq_gc_fut[OF wf sa0 qs] by blast
  qed
  have oldcov: "\<And>q j'. (v, q, j') \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<Longrightarrow> tp_qualifies I obs q j' \<Longrightarrow> L j' \<Longrightarrow> q \<in> ?Hin"
    using seq_imp_active_out_gc_fut[OF wf] by fastforce
  have wfr: "\<forall>s\<in>set nact. wf_Sat Temporal.Future proj I obs ooov\<alpha>' ooov\<beta> v s"
    using wfres nact_eq by (auto simp: wf_Sats_Future_iff_guarded)
  have ressound: "(\<Union>s\<in>set nact. {lowest_out s..highest_out s}) \<subseteq> ?new"
  proof
    fix q assume "q \<in> (\<Union>s\<in>set nact. {lowest_out s..highest_out s})"
    then obtain s where sn: "s \<in> set nact" and qs: "q \<in> {lowest_out s..highest_out s}" by blast
    have "{lowest_out s..highest_out s} =
          {q. \<exists>j. (v, q, j) \<in> SEQ_fut proj ooov\<alpha>' ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s
                  \<and> tp_qualifies I obs q j}"
      using wfr sn by (auto simp: wf_Sat_Future_def)
    thus "q \<in> ?new" using qs by auto
  qed
  have sound: "?E \<subseteq> (\<Union>s\<in>set nact. {lowest_out s..highest_out s})"
  proof -
    have "set (snd (update_sats_time Temporal.Future (Sats active' parked') obs I))
        \<subseteq> (\<Union>s\<in>set (active (fst (update_sats_time Temporal.Future (Sats active' parked') obs I))). {lowest_out s..highest_out s})"
      by (rule update_sats_time_out_sound)
    thus ?thesis using ua nact_eq by simp
  qed
  have disj: "?E \<inter> ?Hin = {}"
    using update_sats_time_out_disj_fut[of "Sats active' parked'" obs I] ua av'_out by simp
  have kc: "(\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Future active' [] [] [] obs I)). wf_Sat Temporal.Future proj I obs ooov\<alpha>' ooov\<beta> v s)
       \<and> sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (fst (split_on_opt_time_active Temporal.Future active' [] [] [] obs I))
       \<and> \<not> overlap (fst (split_on_opt_time_active Temporal.Future active' [] [] [] obs I)) Temporal.Future
       \<and> (\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Future active' [] [] [] obs I)). sat_endpoints_ok Temporal.Future I obs s)"
    unfolding active'_def by (rule update_alpha_sats_kept_wf_fut[OF wfobs wf inv' dist' sub newlive])
  have kc1: "\<forall>a\<in>set kept. wf_Sat Temporal.Future proj I obs ooov\<alpha>' ooov\<beta> v a"
   and kc2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) kept"
   and kc4: "\<not> overlap kept Temporal.Future"
   and kc6: "\<forall>a\<in>set kept. sat_endpoints_ok Temporal.Future I obs a"
    using kc sa by simp_all
  have uwf0: "\<forall>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Future parked' [] [] [] obs I))
               @ fst (snd (split_on_opt_time_active Temporal.Future active' [] [] [] obs I))).
           wf_Sat Temporal.Future proj I obs ooov\<alpha>' ooov\<beta> v s \<and> sat_endpoints_ok Temporal.Future I obs s"
    unfolding active'_def parked'_def by (rule update_alpha_sats_updates_wf_fut[OF wfobs wf pmax inv' dist' sub newlive])
  have uwf: "\<forall>x\<in>set (unp @ upd). wf_Sat Temporal.Future proj I obs ooov\<alpha>' ooov\<beta> v x \<and> sat_endpoints_ok Temporal.Future I obs x"
    using uwf0 sp sa by simp
  have aul_sub: "(\<Union>s\<in>set nact. {lowest_out s..highest_out s})
      \<subseteq> (\<Union>s\<in>set kept. {lowest_out s..highest_out s}) \<union> (\<Union>s\<in>set (unp @ upd). {lowest_out s..highest_out s})"
    using apply_updates_list_reach_subset[OF wfobs kc1 kc2 kc4 kc6 uwf] au by simp
  have kept_sub: "set kept \<subseteq> set active'"
    using split_active_old_subset[where mode = Temporal.Future, of active' "[]" "[]" "[]" obs I] sa by simp
  have unp_out: "(\<Union>s\<in>set unp. {lowest_out s..highest_out s}) = set out"
  proof -
    have "set (snd (snd (split_on_opt_time_passive Temporal.Future parked' [] [] [] obs I)))
        = (\<Union>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Future parked' [] [] [] obs I))). {lowest_out s..highest_out s})"
      by (rule split_passive_out_unparked_gen) simp
    thus ?thesis using sp by simp
  qed
  have act'_bounds: "\<forall>s\<in>set active'. seq s \<le> lowest_out s \<and> lowest_out s \<le> highest_out s \<and> highest_out s \<le> highest_tp s"
  proof
    fix s assume "s \<in> set active'"
    then obtain s0 where s0: "s0 \<in> set (active sats)" and se: "s = pseq_fn_sat Temporal.Future s0 pseq'"
      unfolding active'_def by auto
    have "wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v s0" using s0 wfa by blast
    hence "seq s0 \<le> lowest_out s0 \<and> lowest_out s0 \<le> highest_out s0 \<and> highest_out s0 \<le> highest_tp s0"
      by (auto simp: wf_Sat_Future_unfold)
    thus "seq s \<le> lowest_out s \<and> lowest_out s \<le> highest_out s \<and> highest_out s \<le> highest_tp s"
      using se by (auto simp: pseq_fn_sat_def Let_def)
  qed
  have upd_sub: "(\<Union>s\<in>set upd. {lowest_out s..highest_out s})
      \<subseteq> (\<Union>s\<in>set active'. {lowest_out s..highest_out s}) \<union> set out'"
  proof -
    have "(\<Union>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Future active' [] [] [] obs I))). {lowest_out s..highest_out s})
        \<subseteq> (\<Union>s\<in>set ([]::Sat list). {lowest_out s..highest_out s}) \<union> (\<Union>s\<in>set active'. {lowest_out s..highest_out s})
          \<union> set (snd (snd (split_on_opt_time_active Temporal.Future active' [] [] [] obs I)))"
      by (rule split_active_upd_reach_fut[OF act'_bounds])
    thus ?thesis using sa by simp
  qed
  have claimA: "(\<Union>s\<in>set nact. {lowest_out s..highest_out s}) \<subseteq> ?Hin \<union> set out \<union> set out'"
  proof
    fix q assume "q \<in> (\<Union>s\<in>set nact. {lowest_out s..highest_out s})"
    hence "q \<in> (\<Union>s\<in>set kept. {lowest_out s..highest_out s})
        \<union> (\<Union>s\<in>set (unp @ upd). {lowest_out s..highest_out s})"
      using aul_sub by (rule rev_subsetD)
    hence "q \<in> (\<Union>s\<in>set kept. {lowest_out s..highest_out s})
        \<or> q \<in> (\<Union>s\<in>set unp. {lowest_out s..highest_out s})
        \<or> q \<in> (\<Union>s\<in>set upd. {lowest_out s..highest_out s})"
      by (simp only: set_append UN_Un Un_iff)
    thus "q \<in> ?Hin \<union> set out \<union> set out'"
    proof (elim disjE)
      assume "q \<in> (\<Union>s\<in>set kept. {lowest_out s..highest_out s})"
      hence "q \<in> (\<Union>s\<in>set active'. {lowest_out s..highest_out s})" using kept_sub by blast
      thus ?thesis using av'_out by blast
    next
      assume "q \<in> (\<Union>s\<in>set unp. {lowest_out s..highest_out s})"
      thus ?thesis using unp_out by blast
    next
      assume "q \<in> (\<Union>s\<in>set upd. {lowest_out s..highest_out s})"
      thus ?thesis using upd_sub av'_out by blast
    qed
  qed
  show ?thesis
  proof (intro equalityI subsetI)
    fix q assume qE: "q \<in> ?E"
    have qHres: "q \<in> (\<Union>s\<in>set nact. {lowest_out s..highest_out s})" using qE sound by blast
    have qnew: "q \<in> ?new" using qHres ressound by blast
    have qnotHin: "q \<notin> ?Hin" using qE disj by blast
    have qnotold: "q \<notin> ?old"
    proof
      assume "q \<in> ?old"
      then obtain j' where wj': "(v, q, j') \<in> SEQ_fut proj ooov\<alpha> ooov\<beta>" and tj': "tp_qualifies I obs q j'" by blast
      \<comment> \<open>An old pair is either live, hence covered, or another witness of the same verdict
          carries a new pair, which makes the old one live by \<open>dedup\<close>.\<close>
      have viaNew: "\<And>j''. (v, q, j'') \<in> SEQ_fut proj ooov\<alpha>' ooov\<beta> \<Longrightarrow> tp_qualifies I obs q j'' \<Longrightarrow>
          (v, q, j'') \<notin> SEQ_fut proj ooov\<alpha> ooov\<beta> \<Longrightarrow> False"
      proof -
        fix j'' assume w'': "(v, q, j'') \<in> SEQ_fut proj ooov\<alpha>' ooov\<beta>" and t'': "tp_qualifies I obs q j''"
          and nw: "(v, q, j'') \<notin> SEQ_fut proj ooov\<alpha> ooov\<beta>"
        have "L j'" by (rule dedup[OF wj' tj' w'' t'' nw])
        hence "q \<in> ?Hin" by (rule oldcov[OF wj' tj'])
        thus False using qnotHin by simp
      qed
      have "q \<in> (\<Union>s\<in>set kept. {lowest_out s..highest_out s})
          \<union> (\<Union>s\<in>set (unp @ upd). {lowest_out s..highest_out s})"
        using qHres aul_sub by (rule rev_subsetD)
      hence "q \<in> (\<Union>s\<in>set kept. {lowest_out s..highest_out s})
          \<or> q \<in> (\<Union>s\<in>set unp. {lowest_out s..highest_out s})
          \<or> q \<in> (\<Union>s\<in>set upd. {lowest_out s..highest_out s})"
        by (simp only: set_append UN_Un Un_iff)
      moreover have "q \<notin> (\<Union>s\<in>set kept. {lowest_out s..highest_out s})"
      proof
        assume "q \<in> (\<Union>s\<in>set kept. {lowest_out s..highest_out s})"
        hence "q \<in> (\<Union>s\<in>set active'. {lowest_out s..highest_out s})" using kept_sub by blast
        thus False using av'_out qnotHin by simp
      qed
      ultimately consider
          (UNP) u where "u \<in> set unp" "q \<in> {lowest_out u..highest_out u}"
        | (UPD) u where "u \<in> set upd" "q \<in> {lowest_out u..highest_out u}" by blast
      thus False
      proof cases
        case (UNP u)
        have "u \<in> set (fst (snd (split_on_opt_time_passive Temporal.Future parked' [] [] [] obs I)))"
          using UNP(1) sp by simp
        hence "u \<in> set ([] :: Sat list) \<or> (\<exists>s0\<in>set parked'. \<exists>ov. compute_sat Temporal.Future (beta_tp s0) I obs
                                     [sequence s0 ..< Suc (beta_tp s0)] = (Inr u, ov))"
          unfolding split_passive_new_set_fut by blast
        then obtain s0 ov where s0p: "s0 \<in> set parked'"
          and cs0: "compute_sat Temporal.Future (beta_tp s0) I obs [sequence s0 ..< Suc (beta_tp s0)] = (Inr u, ov)"
          by auto
        have ushape: "lowest_tp u = beta_tp s0" "highest_tp u = beta_tp s0"
          using compute_sat_Inr_shape_fut[OF cs0] by simp_all
        from s0p obtain p0 where p0: "p0 \<in> set (parked sats)"
          and s0e: "s0 = pseq_fn_seq Temporal.Future p0 pseq'" by (auto simp: parked'_def)
        have Lb: "L (beta_tp s0)" using apark p0 s0e by (simp add: alive_park_def pseq_fn_seq_beta_tp)
        have wfu: "wf_Sat Temporal.Future proj I obs ooov\<alpha>' ooov\<beta> v u" using uwf UNP(1) by auto
        have houteq: "{lowest_out u..highest_out u} =
              {q. \<exists>j. (v, q, j) \<in> SEQ_fut proj ooov\<alpha>' ooov\<beta> \<and> lowest_tp u \<le> j \<and> j \<le> highest_tp u
                      \<and> tp_qualifies I obs q j}"
          using wfu by (simp add: wf_Sat_Future_def)
        from UNP(2) houteq obtain j'' where w'': "(v, q, j'') \<in> SEQ_fut proj ooov\<alpha>' ooov\<beta>"
          and jb'': "lowest_tp u \<le> j''" "j'' \<le> highest_tp u" and t'': "tp_qualifies I obs q j''" by auto
        have Lj'': "L j''" using jb'' ushape Lb by simp
        show False
        proof (cases "(v, q, j'') \<in> SEQ_fut proj ooov\<alpha> ooov\<beta>")
          case True
          have "q \<in> ?Hin" by (rule oldcov[OF True t'' Lj''])
          thus False using qnotHin by simp
        next
          case False
          show False by (rule viaNew[OF w'' t'' False])
        qed
      next
        case (UPD u)
        have "u \<in> set kept \<union> set upd" using UPD(1) by simp
        also have "set kept \<union> set upd
            = (\<lambda>e. if new_output_fut e (qual_band_fut I obs (lowest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                     \<or> new_output_fut e (qual_band_fut I obs (highest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                   then fst (update_sat Temporal.Future e (qual_band_fut I obs (lowest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                                                          (qual_band_fut I obs (highest_tp e) (Ranges.Range (seq e) (highest_tp e))))
                   else e) ` set active' \<union> set ([] :: Sat list) \<union> set ([] :: Sat list)"
          using split_active_set_fut[of active' "[]" "[]" "[]" obs I] sa by simp
        finally obtain a where ain: "a \<in> set active'"
          and ue: "u = (if new_output_fut a (qual_band_fut I obs (lowest_tp a) (Ranges.Range (seq a) (highest_tp a)))
                          \<or> new_output_fut a (qual_band_fut I obs (highest_tp a) (Ranges.Range (seq a) (highest_tp a)))
                        then fst (update_sat Temporal.Future a (qual_band_fut I obs (lowest_tp a) (Ranges.Range (seq a) (highest_tp a)))
                                                               (qual_band_fut I obs (highest_tp a) (Ranges.Range (seq a) (highest_tp a))))
                        else a)" by auto
        have regu: "lowest_tp u = lowest_tp a \<and> highest_tp u = highest_tp a"
          using ue by (auto simp: update_sat_geom split: if_splits)
        from ain obtain a0 where a0in: "a0 \<in> set (active sats)"
          and ae: "a = pseq_fn_sat Temporal.Future a0 pseq'" by (auto simp: active'_def)
        have rega: "lowest_tp a = lowest_tp a0 \<and> highest_tp a = highest_tp a0"
          using ae by (simp add: pseq_fn_sat_def)
        have wfu: "wf_Sat Temporal.Future proj I obs ooov\<alpha>' ooov\<beta> v u" using uwf UPD(1) by auto
        have houteq: "{lowest_out u..highest_out u} =
              {q. \<exists>j. (v, q, j) \<in> SEQ_fut proj ooov\<alpha>' ooov\<beta> \<and> lowest_tp u \<le> j \<and> j \<le> highest_tp u
                      \<and> tp_qualifies I obs q j}"
          using wfu by (simp add: wf_Sat_Future_def)
        from UPD(2) houteq obtain j'' where w'': "(v, q, j'') \<in> SEQ_fut proj ooov\<alpha>' ooov\<beta>"
          and jb'': "lowest_tp u \<le> j''" "j'' \<le> highest_tp u" and t'': "tp_qualifies I obs q j''" by auto
        have jreg0: "lowest_tp a0 \<le> j''" "j'' \<le> highest_tp a0" using jb'' regu rega by simp_all
        show False
        proof (cases "(v, q, j'') \<in> SEQ_fut proj ooov\<alpha> ooov\<beta>")
          case True
          have houteq0: "{lowest_out a0..highest_out a0} =
                {q. \<exists>j. (v, q, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> lowest_tp a0 \<le> j \<and> j \<le> highest_tp a0
                        \<and> tp_qualifies I obs q j}"
            using wfa a0in by (auto simp: wf_Sat_Future_def)
          have "q \<in> {lowest_out a0..highest_out a0}" using houteq0 True t'' jreg0 by auto
          hence "q \<in> ?Hin" using a0in by auto
          thus False using qnotHin by simp
        next
          case False
          show False by (rule viaNew[OF w'' t'' False])
        qed
      qed
    qed
    show "q \<in> ?new - ?old" using qnew qnotold by blast
  next
    fix q assume "q \<in> ?new - ?old"
    hence qn: "q \<in> ?new" and qno: "q \<notin> ?old" by auto
    from qn obtain j where wj: "(v, q, j) \<in> SEQ_fut proj ooov\<alpha>' ooov\<beta>" and tj: "tp_qualifies I obs q j" by blast
    have nov: "(v, q, j) \<notin> SEQ_fut proj ooov\<alpha> ooov\<beta>" using qno tj by blast
    have Lj: "L j" by (rule newwit[OF wj tj nov])
    from seq_imp_active_out_gc_fut[OF wfres wj tj Lj]
    obtain s' where s'n: "s' \<in> set nact" and qmem: "lowest_out s' \<le> q \<and> q \<le> highest_out s'"
      unfolding nact_eq by blast
    have qHres: "q \<in> (\<Union>s\<in>set nact. {lowest_out s..highest_out s})"
      using qmem s'n by auto
    have qnotHin: "q \<notin> ?Hin" using oldsound qno by blast
    have qacc: "q \<in> set (out @ out' @ out'')" using claimA qHres qnotHin by force
    have "q \<notin> set (concat (map (\<lambda>s. [lowest_out s ..< highest_out s + 1]) active'))"
      using filt_eq qnotHin by simp
    thus "q \<in> ?E" using qacc snd_eq by force
  qed
qed

lemma insert_alpha_out_gc_fut:
  assumes wf: "wf_temporal_gc Temporal.Future LB LA ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs back_index sats_seqs"
      and aivi: "LA v i"
      and pmax: "\<And>inner pseq b sats. sats_seqs v = Some (inner, pseq) \<Longrightarrow> inner b = Some sats \<Longrightarrow>
                   parked_nq_fut proj ooov\<alpha> I obs b sats"
      and newlive: "\<And>b q tp. proj b = v \<Longrightarrow> q \<le> tp \<Longrightarrow> \<not> tp_fails I obs q tp \<Longrightarrow>
                       (\<forall>k\<in>{q..<tp}. (proj b,k) \<in> insert (v, i) ooov\<alpha>) \<Longrightarrow> \<not> (\<forall>k\<in>{q..<tp}. (proj b,k) \<in> ooov\<alpha>) \<Longrightarrow>
                       \<forall>k. q \<le> k \<and> k < tp \<longrightarrow> LA v k"
      and newwit: "\<And>b j m. proj b = v \<Longrightarrow> (b, m, j) \<in> SEQ_fut proj (insert (v, i) ooov\<alpha>) ooov\<beta> \<Longrightarrow> tp_qualifies I obs m j \<Longrightarrow>
                       (b, m, j) \<notin> SEQ_fut proj ooov\<alpha> ooov\<beta> \<Longrightarrow> LB v j"
      and dedup: "\<And>b j m a. proj b = v \<Longrightarrow> (b, m, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<Longrightarrow> tp_qualifies I obs m j \<Longrightarrow>
                       (b, m, a) \<in> SEQ_fut proj (insert (v, i) ooov\<alpha>) ooov\<beta> \<Longrightarrow> tp_qualifies I obs m a \<Longrightarrow>
                       (b, m, a) \<notin> SEQ_fut proj ooov\<alpha> ooov\<beta> \<Longrightarrow> LB v j"
      and Sobs: "wf_obs_seq obs"
  shows "{(w, m). \<exists>is. (w, is) \<in> set (snd (insert_alpha Temporal.Future v i obs I (back_index_add_\<alpha> v back_index) sats_seqs))
                       \<and> m \<in> set is}
       = UNTIL I obs attrs (insert (v, i) ooov\<alpha>) ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>"
proof -
  let ?\<alpha>' = "insert (v, i) ooov\<alpha>"
  let ?bi' = "back_index_add_\<alpha> v back_index"
  have to_maps: "{(w, m). \<exists>is. (w, is) \<in> set (snd (insert_alpha Temporal.Future v i obs I ?bi' sats_seqs))
                               \<and> m \<in> set is}
      = set (List.maps (\<lambda>(w, is). map (\<lambda>m. (w, m)) is)
              (snd (insert_alpha Temporal.Future v i obs I ?bi' sats_seqs)))"
    by (rule maps_pair_set[symmetric])
  from wf[unfolded wf_temporal_gc_Future_unfold] have S3: "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)"
    and S5: "attrs (1 :: 2) = fv_tra \<alpha>" and S6: "attrs (2 :: 2) = fv_tra \<beta>" by auto
  from wf[unfolded wf_temporal_gc_Future_unfold] have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key
                    \<and> wf_Sats Temporal.Future (LB \<alpha>_key) proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
        \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> LA \<alpha>_key i})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> LA \<alpha>_key i} = {}"
    by auto
  from wf[unfolded wf_temporal_gc_Future_unfold] have GLB: "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> LB (proj b) j \<longrightarrow>
      (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats)" by blast
  have pj: "perm_tuple (attrs 2) (attrs 1) = proj" using S3 S5 S6 by simp
  have until_seq: "\<And>w m A. ((w, m) \<in> UNTIL I obs attrs A ooov\<beta>)
        = (\<exists>j. (w, m, j) \<in> SEQ_fut proj A ooov\<beta> \<and> tp_qualifies I obs m j)"
    by (auto simp: UNTIL_def SEQ_fut_def pj)
  define D where "D = (\<lambda>w. {m. \<exists>j. (w, m, j) \<in> SEQ_fut proj ?\<alpha>' ooov\<beta> \<and> tp_qualifies I obs m j}
                          - {m. \<exists>j. (w, m, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs m j})"
  have Dchar: "\<And>w. D w = {m. (w, m) \<in> UNTIL I obs attrs ?\<alpha>' ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>}"
    unfolding D_def using until_seq by auto
  \<comment> \<open>every novel pair's \<beta>-key has a stored cell\<close>
  have novelcell: "\<And>w m. (w, m) \<in> UNTIL I obs attrs ?\<alpha>' ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>
      \<Longrightarrow> proj w = v \<and> (\<exists>inner pseq sats. sats_seqs v = Some (inner, pseq) \<and> inner w = Some sats)"
  proof -
    fix w m assume mem: "(w, m) \<in> UNTIL I obs attrs ?\<alpha>' ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>"
    have pin: "(w, m) \<in> UNTIL I obs attrs ?\<alpha>' ooov\<beta>"
      and pout: "(w, m) \<notin> UNTIL I obs attrs ooov\<alpha> ooov\<beta>" using mem by auto
    from pin obtain j where seqw: "(w, m, j) \<in> SEQ_fut proj ?\<alpha>' ooov\<beta>"
      and tq: "tp_qualifies I obs m j" using until_seq by blast
    have jm: "m \<le> j" and bj: "(w, j) \<in> ooov\<beta>"
      and chain: "\<forall>k\<in>{m..<j}. (proj w, k) \<in> ?\<alpha>'"
      using seqw by (auto simp: SEQ_fut_def)
    have "\<not> (\<forall>k\<in>{m..<j}. (proj w, k) \<in> ooov\<alpha>)"
    proof
      assume "\<forall>k\<in>{m..<j}. (proj w, k) \<in> ooov\<alpha>"
      hence "(w, m, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta>" using jm bj by (auto simp: SEQ_fut_def)
      hence "(w, m) \<in> UNTIL I obs attrs ooov\<alpha> ooov\<beta>" using tq until_seq by blast
      thus False using pout by simp
    qed
    then obtain k where kb: "k \<in> {m..<j}" and knot: "(proj w, k) \<notin> ooov\<alpha>" by blast
    have kin: "(proj w, k) \<in> ?\<alpha>'" using chain kb by blast
    have kvi: "(proj w, k) = (v, i)" using kin knot by auto
    have pwv: "proj w = v" and ki: "k = i" using kvi by auto
    have newch: "(w, m, j) \<notin> SEQ_fut proj ooov\<alpha> ooov\<beta>" using kb knot by (auto simp: SEQ_fut_def)
    have aj: "LB (proj w) j" using newwit[OF pwv seqw tq newch] pwv by simp
    from GLB bj aj obtain inner pseq sats where
      cell: "sats_seqs (proj w) = Some (inner, pseq)" and innw: "inner w = Some sats" by blast
    show "proj w = v \<and> (\<exists>inner pseq sats. sats_seqs v = Some (inner, pseq) \<and> inner w = Some sats)"
      using pwv cell innw by auto
  qed
  show ?thesis
  proof (cases "sats_seqs v")
    case None
    have lhs0: "snd (insert_alpha Temporal.Future v i obs I ?bi' sats_seqs) = []"
      using None by (simp add: insert_alpha_def)
    have delta0: "UNTIL I obs attrs ?\<alpha>' ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta> = {}"
    proof (rule ccontr)
      assume "UNTIL I obs attrs ?\<alpha>' ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta> \<noteq> {}"
      then obtain p where "p \<in> UNTIL I obs attrs ?\<alpha>' ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>" by auto
      then obtain w m where "(w, m) \<in> UNTIL I obs attrs ?\<alpha>' ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>"
        by (cases p) auto
      from novelcell[OF this] obtain inner pseq where "sats_seqs v = Some (inner, pseq)" by blast
      thus False using None by simp
    qed
    show ?thesis unfolding to_maps by (simp add: lhs0 delta0)
  next
    case (Some a)
    obtain inner_map pseq where sq: "sats_seqs v = Some (inner_map, pseq)" using Some by (cases a) auto
    have keyv: "distinct pseq \<and> v \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> v back_index) = dom inner_map
        \<and> (set pseq = {k. (v, k) \<in> ooov\<alpha> \<and> LA v k})"
      using PKin[rule_format, of v undefined] sq by (auto split: option.splits)
    have dompseq: "distinct pseq" and dom\<beta>: "set (back_index_all_\<beta> v back_index) = dom inner_map"
      and invp: "set pseq = {k. (v, k) \<in> ooov\<alpha> \<and> LA v k}"
      using keyv by blast+
    have cov: "\<And>w m. (w, m) \<in> UNTIL I obs attrs ?\<alpha>' ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>
                  \<Longrightarrow> w \<in> set (back_index_all_\<beta> v back_index)"
    proof -
      fix w m assume mem: "(w, m) \<in> UNTIL I obs attrs ?\<alpha>' ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>"
      from novelcell[OF mem] obtain inner pseq0 sats where
        c1: "sats_seqs v = Some (inner, pseq0)" and c2: "inner w = Some sats" by blast
      have "inner = inner_map" using c1 sq by simp
      hence "w \<in> dom inner_map" using c2 by auto
      thus "w \<in> set (back_index_all_\<beta> v back_index)" using dom\<beta> by simp
    qed
    have RHS_eq: "UNTIL I obs attrs ?\<alpha>' ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>
        = (\<Union>w\<in>set (back_index_all_\<beta> v back_index). (\<lambda>m. (w, m)) ` (D w))"
    proof (rule set_eqI, rule iffI)
      fix x assume pin: "x \<in> UNTIL I obs attrs ?\<alpha>' ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>"
      obtain w m where pwm: "x = (w, m)" by (cases x)
      have d: "(w, m) \<in> UNTIL I obs attrs ?\<alpha>' ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>"
        using pin pwm by simp
      have "w \<in> set (back_index_all_\<beta> v back_index)" using d cov by blast
      moreover have "m \<in> D w" using d by (simp add: Dchar)
      ultimately show "x \<in> (\<Union>w\<in>set (back_index_all_\<beta> v back_index). (\<lambda>m. (w, m)) ` (D w))"
        using pwm by auto
    next
      fix x assume "x \<in> (\<Union>w\<in>set (back_index_all_\<beta> v back_index). (\<lambda>m. (w, m)) ` (D w))"
      then obtain w where w: "w \<in> set (back_index_all_\<beta> v back_index)"
        and xw: "x \<in> (\<lambda>m. (w, m)) ` (D w)" by blast
      obtain m where mD: "m \<in> D w" and xwm: "x = (w, m)" using xw by blast
      have dm: "(w, m) \<in> UNTIL I obs attrs ?\<alpha>' ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>"
        using mD by (simp add: Dchar)
      thus "x \<in> UNTIL I obs attrs ?\<alpha>' ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>"
        using xwm by simp
    qed
    have outp_eq: "snd (insert_alpha Temporal.Future v i obs I ?bi' sats_seqs)
        = map (\<lambda>w. (w, snd (update_alpha_sats Temporal.Future
              (case inner_map w of None \<Rightarrow> Sats [] [] | Some x \<Rightarrow> x) (List.insert i pseq) obs I)))
            (back_index_all_\<beta> v back_index)"
      using sq by (simp add: insert_alpha_def Let_def case_prod_beta comp_def)
    have perw: "\<And>w. w \<in> set (back_index_all_\<beta> v back_index) \<Longrightarrow>
        set (snd (update_alpha_sats Temporal.Future
              (case inner_map w of None \<Rightarrow> Sats [] [] | Some x \<Rightarrow> x) (List.insert i pseq) obs I)) = D w"
    proof -
      fix w assume w: "w \<in> set (back_index_all_\<beta> v back_index)"
      have "w \<in> dom inner_map" using w dom\<beta> by simp
      then obtain sats0 where iw: "inner_map w = Some sats0" by auto
      have keyw: "w \<in> fst ` ooov\<beta> \<and> v = proj w
          \<and> wf_Sats Temporal.Future (LB v) proj I obs ooov\<alpha> ooov\<beta> w sats0"
        using PKin[rule_format, of v w] sq iw by (auto split: option.splits)
      have p\<beta>: "v = proj w" and wfw: "wf_Sats Temporal.Future (LB v) proj I obs ooov\<alpha> ooov\<beta> w sats0"
        using keyw by blast+
      have dpseq: "distinct (List.insert i pseq)" using dompseq by simp
      have inv'': "set (List.insert i pseq) = {k. (proj w, k) \<in> ?\<alpha>' \<and> LA v k}"
      proof -
        have "set (List.insert i pseq) = insert i (set pseq)" by auto
        also have "\<dots> = insert i {k. (v, k) \<in> ooov\<alpha> \<and> LA v k}" using invp by simp
        also have "\<dots> = {k. (v, k) \<in> ?\<alpha>' \<and> LA v k}"
          using aivi by auto
        finally show ?thesis using p\<beta> by simp
      qed
      have ce: "(case inner_map w of None \<Rightarrow> Sats [] [] | Some x \<Rightarrow> x) = sats0" using iw by simp
      show "set (snd (update_alpha_sats Temporal.Future
              (case inner_map w of None \<Rightarrow> Sats [] [] | Some x \<Rightarrow> x) (List.insert i pseq) obs I)) = D w"
        unfolding D_def ce
        by (rule update_alpha_out_gc_fut[OF Sobs wfw pmax[OF sq iw] inv'' dpseq subset_insertI
              newlive[OF p\<beta>[symmetric]] newwit[OF p\<beta>[symmetric]] dedup[OF p\<beta>[symmetric]]])
    qed
    have lhsS: "set (List.maps (\<lambda>(w, is). map (\<lambda>m. (w, m)) is)
                  (snd (insert_alpha Temporal.Future v i obs I ?bi' sats_seqs)))
        = (\<Union>w\<in>set (back_index_all_\<beta> v back_index). (\<lambda>m. (w, m)) ` set (snd (update_alpha_sats Temporal.Future
              (case inner_map w of None \<Rightarrow> Sats [] [] | Some x \<Rightarrow> x) (List.insert i pseq) obs I)))"
      unfolding outp_eq by (auto simp: case_prod_beta)
    have lhsD: "(\<Union>w\<in>set (back_index_all_\<beta> v back_index). (\<lambda>m. (w, m)) ` set (snd (update_alpha_sats Temporal.Future
              (case inner_map w of None \<Rightarrow> Sats [] [] | Some x \<Rightarrow> x) (List.insert i pseq) obs I)))
        = (\<Union>w\<in>set (back_index_all_\<beta> v back_index). (\<lambda>m. (w, m)) ` (D w))"
    proof (rule SUP_cong[OF refl])
      fix w assume w: "w \<in> set (back_index_all_\<beta> v back_index)"
      show "(\<lambda>m. (w, m)) ` set (snd (update_alpha_sats Temporal.Future
              (case inner_map w of None \<Rightarrow> Sats [] [] | Some x \<Rightarrow> x) (List.insert i pseq) obs I))
          = (\<lambda>m. (w, m)) ` (D w)"
        using perw[OF w] by simp
    qed
    show ?thesis unfolding to_maps lhsS lhsD by (rule RHS_eq[symmetric])
  qed
qed

section \<open>PART 3: TS-input OUT leg\<close>

lemma update_time_out_gc_fut:
  assumes wfobs:  "wf_obs_seq obs"
      and wf:     "wf_Sats Temporal.Future L proj I obs ooov\<alpha> ooov\<beta> v sats"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and afroz:  "\<forall>s\<in>set (active sats). ts_frozen_fut proj I obs obs' ooov\<alpha> v s"
      and pmax:   "parked_ts_bound_fut proj ooov\<alpha> I obs' v sats"
      and newts:  "\<And>j m. (v, m, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<Longrightarrow> tp_qualifies I obs' m j \<Longrightarrow>
                     \<not> tp_qualifies I obs m j \<Longrightarrow> L j"
      and dedup:  "\<And>j m a. (v, m, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<Longrightarrow> tp_qualifies I obs m j \<Longrightarrow>
                     (v, m, a) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<Longrightarrow> tp_qualifies I obs' m a \<Longrightarrow>
                     \<not> tp_qualifies I obs m a \<Longrightarrow> L j"
  shows "set (snd (update_sats_time Temporal.Future sats obs' I))
       = {mm. \<exists>j. (v, mm, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs' mm j}
         - {mm. \<exists>j. (v, mm, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs mm j}"
proof -
  have Sobs': "wf_obs_seq obs'" unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  have wf': "wf_Sats Temporal.Future L proj I obs' ooov\<alpha> ooov\<beta> v (fst (update_sats_time Temporal.Future sats obs' I))"
    by (rule wf_Sats_Future_update_sats_time[OF wf obs' wfobs notlit tslo tshi afroz pmax])
  obtain prk unp out where sp: "split_on_opt_time_passive Temporal.Future (parked sats) [] [] [] obs' I = (prk, unp, out)"
    by (cases "split_on_opt_time_passive Temporal.Future (parked sats) [] [] [] obs' I") auto
  obtain kept upd out' where sa: "split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I = (kept, upd, out')"
    by (cases "split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I") auto
  obtain nact out'' where au: "apply_updates_list Temporal.Future kept (unp @ upd) [] = (nact, out'')"
    by (cases "apply_updates_list Temporal.Future kept (unp @ upd) []") auto
  have snd_eq: "snd (update_sats_time Temporal.Future sats obs' I)
      = filter (\<lambda>m. m \<notin> set (concat (map (\<lambda>s. [lowest_out s ..< highest_out s + 1]) (active sats)))) (List.remdups (out @ out' @ out''))"
    using sp sa au by (simp add: update_sats_time_def Let_def)
  have nact_eq: "active (fst (update_sats_time Temporal.Future sats obs' I)) = nact"
    using sp sa au by (simp add: update_sats_time_def Let_def)
  have kc0: "(\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I)). wf_Sat Temporal.Future proj I obs' ooov\<alpha> ooov\<beta> v s)
       \<and> sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (fst (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I))
       \<and> \<not> overlap (fst (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I)) Temporal.Future
       \<and> (\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I)). sat_endpoints_ok Temporal.Future I obs' s)"
    by (rule update_time_sats_kept_wf_fut[OF wfobs wf obs' notlit tslo tshi afroz])
  have kc: "\<forall>a\<in>set kept. wf_Sat Temporal.Future proj I obs' ooov\<alpha> ooov\<beta> v a"
   and kc2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) kept"
   and kc4: "\<not> overlap kept Temporal.Future"
   and kc6: "\<forall>a\<in>set kept. sat_endpoints_ok Temporal.Future I obs' a"
    using kc0 sa by simp_all
  have uwf: "\<forall>x\<in>set (unp @ upd). wf_Sat Temporal.Future proj I obs' ooov\<alpha> ooov\<beta> v x \<and> sat_endpoints_ok Temporal.Future I obs' x"
    using update_time_sats_updates_wf_fut[OF wfobs wf obs' notlit tslo tshi afroz pmax] sp sa by simp
  have aul_sub: "(\<Union>s\<in>set nact. {lowest_out s..highest_out s}) \<subseteq> (\<Union>s\<in>set kept. {lowest_out s..highest_out s}) \<union> (\<Union>s\<in>set (unp @ upd). {lowest_out s..highest_out s})"
    using apply_updates_list_reach_subset[OF Sobs' kc kc2 kc4 kc6 uwf] au by simp
  have kept_sub: "set kept \<subseteq> set (active sats)" using split_active_old_subset[where mode = Temporal.Future, of "active sats" "[]" "[]" "[]" obs' I] sa by simp
  have unp_out: "(\<Union>s\<in>set unp. {lowest_out s..highest_out s}) = set out"
  proof -
    have "set (snd (snd (split_on_opt_time_passive Temporal.Future (parked sats) [] [] [] obs' I)))
        = (\<Union>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Future (parked sats) [] [] [] obs' I))). {lowest_out s..highest_out s})"
      by (rule split_passive_out_unparked_gen) simp
    thus ?thesis using sp by simp
  qed
  have act_bounds: "\<forall>s\<in>set (active sats). seq s \<le> lowest_out s \<and> lowest_out s \<le> highest_out s \<and> highest_out s \<le> highest_tp s"
  proof
    fix s assume "s \<in> set (active sats)"
    hence "wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v s" using wf by (simp add: wf_Sats_Future_iff_guarded)
    thus "seq s \<le> lowest_out s \<and> lowest_out s \<le> highest_out s \<and> highest_out s \<le> highest_tp s" by (auto simp: wf_Sat_Future_unfold)
  qed
  have upd_sub: "(\<Union>s\<in>set upd. {lowest_out s..highest_out s}) \<subseteq> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s}) \<union> set out'"
  proof -
    have "(\<Union>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I))). {lowest_out s..highest_out s})
        \<subseteq> (\<Union>s\<in>set ([]::Sat list). {lowest_out s..highest_out s}) \<union> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})
          \<union> set (snd (snd (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I)))"
      by (rule split_active_upd_reach_fut[OF act_bounds])
    thus ?thesis using sa by simp
  qed
  have claimA: "(\<Union>s\<in>set nact. {lowest_out s..highest_out s})
      \<subseteq> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s}) \<union> set (out @ out' @ out'')"
    using aul_sub kept_sub unp_out upd_sub by auto fastforce
  show ?thesis
  proof (rule equalityI)
    show "set (snd (update_sats_time Temporal.Future sats obs' I))
        \<subseteq> {mm. \<exists>j. (v, mm, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs' mm j}
          - {mm. \<exists>j. (v, mm, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs mm j}"
    proof
      fix mm assume mm: "mm \<in> set (snd (update_sats_time Temporal.Future sats obs' I))"
      have mm_notoldregion: "mm \<notin> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
      proof -
        have "mm \<notin> set (concat (map (\<lambda>s. [lowest_out s ..< highest_out s + 1]) (active sats)))"
          using mm unfolding snd_eq by auto
        thus ?thesis by fastforce
      qed
      have "mm \<in> (\<Union>s\<in>set (active (fst (update_sats_time Temporal.Future sats obs' I))). {lowest_out s..highest_out s})"
        using mm update_sats_time_out_sound[where mode = Temporal.Future, of sats obs' I] by blast
      then obtain s where s: "s \<in> set (active (fst (update_sats_time Temporal.Future sats obs' I)))" and mms: "mm \<in> {lowest_out s..highest_out s}" by blast
      have mm_newfull: "\<exists>j. (v, mm, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs' mm j"
        using active_out_imp_seq_gc_fut[OF wf' s] mms by auto
      have mm_notoldfull: "\<not> (\<exists>j. (v, mm, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs mm j)"
      proof
        assume "\<exists>j. (v, mm, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs mm j"
        then obtain j where jseq: "(v, mm, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta>" and jqual: "tp_qualifies I obs mm j" by blast
        \<comment> \<open>A live old pair is covered; a dead one is made live by \<open>dedup\<close> through the new pair
            that put the verdict into the region.\<close>
        have viaNew: "\<And>j0. (v, mm, j0) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<Longrightarrow> tp_qualifies I obs' mm j0 \<Longrightarrow>
            \<not> tp_qualifies I obs mm j0 \<Longrightarrow> mm \<in> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
        proof -
          fix j0 assume a1: "(v, mm, j0) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta>" and a2: "tp_qualifies I obs' mm j0"
            and a3: "\<not> tp_qualifies I obs mm j0"
          have "L j" by (rule dedup[OF jseq jqual a1 a2 a3])
          thus "mm \<in> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
            using seq_imp_active_out_gc_fut[OF wf jseq jqual] by auto
        qed
        have s_nact: "s \<in> set nact" using s nact_eq by simp
        have mm_nact: "mm \<in> (\<Union>s\<in>set nact. {lowest_out s..highest_out s})" using s_nact mms by blast
        have "mm \<in> (\<Union>s\<in>set kept. {lowest_out s..highest_out s}) \<union> (\<Union>s\<in>set (unp @ upd). {lowest_out s..highest_out s})"
          using mm_nact aul_sub by blast
        hence "mm \<in> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
        proof
          assume "mm \<in> (\<Union>s\<in>set kept. {lowest_out s..highest_out s})"
          then obtain sk where sk: "sk \<in> set kept" and mmk: "mm \<in> {lowest_out sk..highest_out sk}" by blast
          show ?thesis using sk kept_sub mmk by blast
        next
          assume "mm \<in> (\<Union>s\<in>set (unp @ upd). {lowest_out s..highest_out s})"
          then obtain s0 where s0: "s0 \<in> set (unp @ upd)" and mms0: "mm \<in> {lowest_out s0..highest_out s0}" by blast
          have wfs0: "wf_Sat Temporal.Future proj I obs' ooov\<alpha> ooov\<beta> v s0" using s0 uwf by simp
          have reg0: "{lowest_out s0..highest_out s0} =
              {i. \<exists>j'. (v, i, j') \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> lowest_tp s0 \<le> j' \<and> j' \<le> highest_tp s0 \<and> tp_qualifies I obs' i j'}"
            using wfs0 by (simp add: wf_Sat_Future_def)
          from mms0 reg0 obtain j0 where j0seq: "(v, mm, j0) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta>"
            and j0lo: "lowest_tp s0 \<le> j0" and j0hi: "j0 \<le> highest_tp s0" and j0q': "tp_qualifies I obs' mm j0" by auto
          show ?thesis
          proof (cases "tp_qualifies I obs mm j0")
            case False
            show ?thesis by (rule viaNew[OF j0seq j0q' False])
          next
            case j0q: True
            show ?thesis
            proof (cases "s0 \<in> set upd")
              case True
              have "s0 \<in> set (fst (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I))
                        \<union> set (fst (snd (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I)))"
                using True sa by simp
              then obtain a where a: "a \<in> set (active sats)"
                and seqa: "s0 = (if new_output_fut a (qual_band_fut I obs' (lowest_tp a) (Ranges.Range (seq a) (highest_tp a)))
                                   \<or> new_output_fut a (qual_band_fut I obs' (highest_tp a) (Ranges.Range (seq a) (highest_tp a)))
                                 then fst (update_sat Temporal.Future a (qual_band_fut I obs' (lowest_tp a) (Ranges.Range (seq a) (highest_tp a)))
                                                                        (qual_band_fut I obs' (highest_tp a) (Ranges.Range (seq a) (highest_tp a)))) else a)"
                using split_active_set_fut[of "active sats" "[]" "[]" "[]" obs' I] by auto
              have alo: "lowest_tp s0 = lowest_tp a" and ahi: "highest_tp s0 = highest_tp a"
                using seqa by (auto simp: update_sat_geom split: if_splits)
              have wfa: "wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v a" using a wf by (simp add: wf_Sats_Future_iff_guarded)
              have rega: "{lowest_out a..highest_out a} =
                  {i. \<exists>j'. (v, i, j') \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> lowest_tp a \<le> j' \<and> j' \<le> highest_tp a \<and> tp_qualifies I obs i j'}"
                using wfa by (simp add: wf_Sat_Future_def)
              have "mm \<in> {lowest_out a..highest_out a}" using j0seq j0lo j0hi j0q rega alo ahi by auto
              thus ?thesis using a by blast
            next
              case False
              hence s0unp: "s0 \<in> set unp" using s0 by simp
              have s0fs: "s0 \<in> set (fst (snd (split_on_opt_time_passive Temporal.Future (parked sats) [] [] [] obs' I)))"
                using s0unp by (simp add: sp)
              obtain source ov where source: "source \<in> set (parked sats)"
                and cs: "compute_sat Temporal.Future (beta_tp source) I obs' [sequence source ..< Suc (beta_tp source)] = (Inr s0, ov)"
                using s0fs split_passive_new_set_fut[of "parked sats" "[]" "[]" "[]" obs' I] by auto
              have htp: "highest_tp s0 = beta_tp source" and ltp: "lowest_tp s0 = beta_tp source"
                using compute_sat_Inr_shape_fut[OF cs] by simp_all
              have j0eq: "j0 = beta_tp source" using j0lo j0hi ltp htp by simp
              have Lj0: "L j0" using wf source j0eq by (simp add: wf_Sats_Future_iff_guarded alive_park_def)
              show ?thesis using seq_imp_active_out_gc_fut[OF wf j0seq j0q Lj0] by auto
            qed
          qed
        qed
        with mm_notoldregion show False by blast
      qed
      show "mm \<in> {mm. \<exists>j. (v, mm, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs' mm j}
                - {mm. \<exists>j. (v, mm, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs mm j}"
        using mm_newfull mm_notoldfull by blast
    qed
  next
    show "{mm. \<exists>j. (v, mm, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs' mm j}
          - {mm. \<exists>j. (v, mm, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs mm j}
        \<subseteq> set (snd (update_sats_time Temporal.Future sats obs' I))"
    proof
      fix mm assume "mm \<in> {mm. \<exists>j. (v, mm, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs' mm j}
                      - {mm. \<exists>j. (v, mm, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs mm j}"
      hence mmnew: "\<exists>j. (v, mm, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs' mm j"
        and mmnotold: "\<not> (\<exists>j. (v, mm, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs mm j)" by auto
      from mmnew obtain j where jseq: "(v, mm, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta>" and jqual': "tp_qualifies I obs' mm j" by blast
      have nq: "\<not> tp_qualifies I obs mm j" using jseq mmnotold by blast
      have Lj: "L j" by (rule newts[OF jseq jqual' nq])
      have mm_newregion: "mm \<in> (\<Union>s\<in>set nact. {lowest_out s..highest_out s})"
        using seq_imp_active_out_gc_fut[OF wf' jseq jqual' Lj] nact_eq by auto
      have mm_notoldregion: "mm \<notin> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
      proof
        assume "mm \<in> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
        then obtain s where s: "s \<in> set (active sats)" and mms: "mm \<in> {lowest_out s..highest_out s}" by blast
        have "\<exists>j. (v, mm, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs mm j"
          using active_out_imp_seq_gc_fut[OF wf s] mms by auto
        with mmnotold show False by blast
      qed
      have "mm \<in> set (out @ out' @ out'')" using mm_newregion claimA mm_notoldregion by blast
      moreover have "mm \<notin> set (concat (map (\<lambda>s. [lowest_out s ..< highest_out s + 1]) (active sats)))"
        using mm_notoldregion by fastforce
      ultimately show "mm \<in> set (snd (update_sats_time Temporal.Future sats obs' I))" using snd_eq by auto
    qed
  qed
qed

lemma insert_time_out_gc_fut:
  assumes wf:     "wf_temporal_gc Temporal.Future LB LA ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs back_index sats_seqs"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and afroz:  "\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow>
                     (\<forall>s\<in>set (active sats). ts_frozen_fut proj I obs obs' ooov\<alpha> \<beta>_key s)"
      and pseqmax: "\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow>
                     parked_ts_bound_fut proj ooov\<alpha> I obs' \<beta>_key sats"
      and newts:  "\<And>b j m. (b, m, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<Longrightarrow> tp_qualifies I obs' m j \<Longrightarrow>
                     \<not> tp_qualifies I obs m j \<Longrightarrow> LB (proj b) j"
      and dedup:  "\<And>b j m a. (b, m, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<Longrightarrow> tp_qualifies I obs m j \<Longrightarrow>
                     (b, m, a) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<Longrightarrow> tp_qualifies I obs' m a \<Longrightarrow>
                     \<not> tp_qualifies I obs m a \<Longrightarrow> LB (proj b) j"
      and Sobs:   "wf_obs_seq obs"
  shows "{(w, m). \<exists>is. (w, is) \<in> set (snd (insert_time Temporal.Future tp obs' I back_index sats_seqs)) \<and> m \<in> set is}
       = UNTIL I obs' attrs ooov\<alpha> ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>"
proof -
  have to_maps: "{(w, m). \<exists>is. (w, is) \<in> set (snd (insert_time Temporal.Future tp obs' I back_index sats_seqs)) \<and> m \<in> set is}
      = set (List.maps (\<lambda>(w, is). map (\<lambda>m. (w, m)) is) (snd (insert_time Temporal.Future tp obs' I back_index sats_seqs)))"
    by (rule maps_pair_set[symmetric])
  from wf[unfolded wf_temporal_gc_Future_unfold] have S3: "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)"
    and S5: "attrs (1 :: 2) = fv_tra \<alpha>" and S6: "attrs (2 :: 2) = fv_tra \<beta>" by auto
  from wf[unfolded wf_temporal_gc_Future_unfold] have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key
                    \<and> wf_Sats Temporal.Future (LB \<alpha>_key) proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
        \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> LA \<alpha>_key i})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> LA \<alpha>_key i} = {}"
    by auto
  from wf[unfolded wf_temporal_gc_Future_unfold] have GLB: "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> LB (proj b) j \<longrightarrow>
      (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats)" by blast
  have pj: "perm_tuple (attrs 2) (attrs 1) = proj" using S3 S5 S6 by simp
  have until_seq: "\<And>w m obs0. ((w, m) \<in> UNTIL I obs0 attrs ooov\<alpha> ooov\<beta>)
        = (\<exists>j. (w, m, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs0 m j)"
    by (auto simp: UNTIL_def SEQ_fut_def pj)
  define D where "D = (\<lambda>w. {m. \<exists>j. (w, m, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs' m j}
                          - {m. \<exists>j. (w, m, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs m j})"
  have Dchar: "\<And>w m. (m \<in> D w) = ((w, m) \<in> UNTIL I obs' attrs ooov\<alpha> ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>)"
    unfolding D_def using until_seq by auto
  have deltacell: "\<And>w m. (w, m) \<in> UNTIL I obs' attrs ooov\<alpha> ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>
      \<Longrightarrow> \<exists>inner pseq sats. sats_seqs (proj w) = Some (inner, pseq) \<and> inner w = Some sats"
  proof -
    fix w m assume mem: "(w, m) \<in> UNTIL I obs' attrs ooov\<alpha> ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>"
    have pin: "(w, m) \<in> UNTIL I obs' attrs ooov\<alpha> ooov\<beta>"
      and pout: "(w, m) \<notin> UNTIL I obs attrs ooov\<alpha> ooov\<beta>" using mem by auto
    from pin obtain j where seqw: "(w, m, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta>"
      and tq: "tp_qualifies I obs' m j" using until_seq by blast
    have bj: "(w, j) \<in> ooov\<beta>" using seqw by (auto simp: SEQ_fut_def)
    have nq: "\<not> tp_qualifies I obs m j" using seqw pout until_seq by blast
    have aj: "LB (proj w) j" by (rule newts[OF seqw tq nq])
    from GLB bj aj show "\<exists>inner pseq sats. sats_seqs (proj w) = Some (inner, pseq) \<and> inner w = Some sats"
      by blast
  qed
  have covb: "\<And>w m. (w, m) \<in> UNTIL I obs' attrs ooov\<alpha> ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta> \<Longrightarrow> w \<in> fst ` ooov\<beta>"
  proof -
    fix w m assume "(w, m) \<in> UNTIL I obs' attrs ooov\<alpha> ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>"
    hence "(w, m) \<in> UNTIL I obs' attrs ooov\<alpha> ooov\<beta>" by auto
    then obtain j where "(w, m, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta>" using until_seq by blast
    thus "w \<in> fst ` ooov\<beta>" by (force simp: SEQ_fut_def image_iff)
  qed
  have RHS_eq: "UNTIL I obs' attrs ooov\<alpha> ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>
      = (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>m. (w, m)) ` (D w))"
  proof (rule set_eqI, rule iffI)
    fix x assume xin: "x \<in> UNTIL I obs' attrs ooov\<alpha> ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>"
    obtain w m where xwm: "x = (w, m)" by (cases x)
    have d: "(w, m) \<in> UNTIL I obs' attrs ooov\<alpha> ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>"
      using xin xwm by simp
    have "w \<in> fst ` ooov\<beta>" using d covb by blast
    moreover have "m \<in> D w" using d by (simp add: Dchar)
    ultimately show "x \<in> (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>m. (w, m)) ` (D w))" using xwm by auto
  next
    fix x assume "x \<in> (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>m. (w, m)) ` (D w))"
    then obtain w m where mD: "m \<in> D w" and xwm: "x = (w, m)" by blast
    hence "(w, m) \<in> UNTIL I obs' attrs ooov\<alpha> ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>" by (simp add: Dchar)
    thus "x \<in> UNTIL I obs' attrs ooov\<alpha> ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>" using xwm by auto
  qed
  have nn: "\<And>\<alpha>k. \<alpha>k \<in> set (back_index_all_\<alpha> back_index) \<Longrightarrow> \<exists>inner pseq. sats_seqs \<alpha>k = Some (inner, pseq)"
  proof -
    fix \<alpha>k assume "\<alpha>k \<in> set (back_index_all_\<alpha> back_index)"
    hence "\<alpha>k \<in> fst ` set back_index" by (simp add: set_back_index_all_\<alpha>)
    hence "sats_seqs \<alpha>k \<noteq> None" using PKin[rule_format, of \<alpha>k undefined] by (cases "sats_seqs \<alpha>k") auto
    thus "\<exists>inner pseq. sats_seqs \<alpha>k = Some (inner, pseq)" by auto
  qed
  have outp_eq: "snd (insert_time Temporal.Future tp obs' I back_index sats_seqs)
      = concat (map (\<lambda>\<alpha>k. case sats_seqs \<alpha>k of None \<Rightarrow> [] | Some (inner, pseq) \<Rightarrow>
                  zip (back_index_all_\<beta> \<alpha>k back_index)
                      (map (\<lambda>\<beta>k. snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Future sats obs' I))
                           (back_index_all_\<beta> \<alpha>k back_index)))
            (back_index_all_\<alpha> back_index))"
    unfolding insert_time_def Let_def prod.sel map_map
    by (smt (verit) case_prod_conv comp_def map_eq_conv nn option.simps(5) snd_conv)
  have perw: "\<And>\<alpha>k \<beta>k inner pseq sats. sats_seqs \<alpha>k = Some (inner, pseq) \<Longrightarrow> inner \<beta>k = Some sats \<Longrightarrow>
        set (snd (update_sats_time Temporal.Future sats obs' I)) = D \<beta>k"
  proof -
    fix \<alpha>k \<beta>k inner pseq sats assume sq: "sats_seqs \<alpha>k = Some (inner, pseq)" and bs: "inner \<beta>k = Some sats"
    have vkey: "distinct pseq \<and> (case inner \<beta>k of
        Some sats \<Rightarrow> \<beta>k \<in> fst ` ooov\<beta> \<and> \<alpha>k = proj \<beta>k
                    \<and> wf_Sats Temporal.Future (LB \<alpha>k) proj I obs ooov\<alpha> ooov\<beta> \<beta>k sats
      | None \<Rightarrow> True) \<and> \<alpha>k \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>k back_index) = dom inner
        \<and> (set pseq = {i. (\<alpha>k, i) \<in> ooov\<alpha> \<and> LA \<alpha>k i})"
      using PKin[rule_format, of \<alpha>k \<beta>k] sq by simp
    have wfs: "wf_Sats Temporal.Future (LB \<alpha>k) proj I obs ooov\<alpha> ooov\<beta> \<beta>k sats"
      using vkey bs by (auto split: option.splits)
    have p\<beta>: "\<alpha>k = proj \<beta>k" using vkey bs by (auto split: option.splits)
    have afz: "\<forall>s\<in>set (active sats). ts_frozen_fut proj I obs obs' ooov\<alpha> \<beta>k s" using afroz sq bs by blast
    have pm: "parked_ts_bound_fut proj ooov\<alpha> I obs' \<beta>k sats" by (rule pseqmax[rule_format, OF sq bs])
    have nt: "\<And>j m. (\<beta>k, m, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<Longrightarrow> tp_qualifies I obs' m j \<Longrightarrow>
                     \<not> tp_qualifies I obs m j \<Longrightarrow> LB \<alpha>k j"
      using newts p\<beta> by blast
    have dd: "\<And>j m a. (\<beta>k, m, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<Longrightarrow> tp_qualifies I obs m j \<Longrightarrow>
                     (\<beta>k, m, a) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<Longrightarrow> tp_qualifies I obs' m a \<Longrightarrow>
                     \<not> tp_qualifies I obs m a \<Longrightarrow> LB \<alpha>k j"
      using dedup p\<beta> by blast
    show "set (snd (update_sats_time Temporal.Future sats obs' I)) = D \<beta>k"
      unfolding D_def
      by (rule update_time_out_gc_fut[OF Sobs wfs obs' notlit tslo tshi afz pm nt dd])
  qed
  have lhs_eq: "set (List.maps (\<lambda>(w, is). map (\<lambda>m. (w, m)) is) (snd (insert_time Temporal.Future tp obs' I back_index sats_seqs)))
      = (\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index). \<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index).
           (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>m. (\<beta>k, m)) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Future sats obs' I)) | None \<Rightarrow> {}))"
  proof -
    have "set (List.maps (\<lambda>(w, is). map (\<lambda>m. (w, m)) is) (snd (insert_time Temporal.Future tp obs' I back_index sats_seqs)))
        = (\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index). set (List.maps (\<lambda>(w, is). map (\<lambda>m. (w, m)) is) (case sats_seqs \<alpha>k of None \<Rightarrow> [] | Some (inner, pseq) \<Rightarrow> zip (back_index_all_\<beta> \<alpha>k back_index) (map (\<lambda>\<beta>k. snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Future sats obs' I)) (back_index_all_\<beta> \<alpha>k back_index)))))"
      unfolding outp_eq maps_concat by (simp add: image_image)
    also have "... = (\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index). \<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index). (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>m. (\<beta>k, m)) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Future sats obs' I)) | None \<Rightarrow> {}))"
    proof (rule SUP_cong[OF refl])
      fix \<alpha>k assume "\<alpha>k \<in> set (back_index_all_\<alpha> back_index)"
      show "set (List.maps (\<lambda>(w, is). map (\<lambda>m. (w, m)) is) (case sats_seqs \<alpha>k of None \<Rightarrow> [] | Some (inner, pseq) \<Rightarrow> zip (back_index_all_\<beta> \<alpha>k back_index) (map (\<lambda>\<beta>k. snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Future sats obs' I)) (back_index_all_\<beta> \<alpha>k back_index))))
          = (\<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index). (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>m. (\<beta>k, m)) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Future sats obs' I)) | None \<Rightarrow> {}))"
      proof (cases "sats_seqs \<alpha>k")
        case None thus ?thesis by simp
      next
        case (Some ip)
        obtain inner pseq where ip: "ip = (inner, pseq)" by fastforce
        have "set (List.maps (\<lambda>(w, is). map (\<lambda>m. (w, m)) is) (zip (back_index_all_\<beta> \<alpha>k back_index) (map (\<lambda>\<beta>k. snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Future sats obs' I)) (back_index_all_\<beta> \<alpha>k back_index))))
            = (\<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index). (\<lambda>m. (\<beta>k, m)) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Future sats obs' I)))"
          by (rule set_maps_zip_map[where g=\<open>\<lambda>w m. (w, m)\<close> and h=\<open>\<lambda>\<beta>k. snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Future sats obs' I)\<close>])
        thus ?thesis unfolding Some ip by simp
      qed
    qed
    finally show ?thesis .
  qed
  have lhsD: "(\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index). \<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index).
           (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>m. (\<beta>k, m)) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Future sats obs' I)) | None \<Rightarrow> {}))
      = (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>m. (w, m)) ` (D w))"
  proof (rule set_eqI, rule iffI)
    fix x assume "x \<in> (\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index). \<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index).
           (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>m. (\<beta>k, m)) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Future sats obs' I)) | None \<Rightarrow> {}))"
    then obtain \<alpha>k \<beta>k where ak: "\<alpha>k \<in> set (back_index_all_\<alpha> back_index)" and bk: "\<beta>k \<in> set (back_index_all_\<beta> \<alpha>k back_index)"
      and xin: "x \<in> (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>m. (\<beta>k, m)) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Future sats obs' I)) | None \<Rightarrow> {})" by blast
    then obtain inner pseq where sq: "sats_seqs \<alpha>k = Some (inner, pseq)" by (cases "sats_seqs \<alpha>k") auto
    show "x \<in> (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>m. (w, m)) ` (D w))"
    proof (cases "inner \<beta>k")
      case None thus ?thesis using xin sq by simp
    next
      case (Some sats)
      have "\<beta>k \<in> fst ` ooov\<beta>" using PKin[rule_format, of \<alpha>k \<beta>k] sq Some by (auto split: option.splits)
      moreover have "x \<in> (\<lambda>m. (\<beta>k, m)) ` (D \<beta>k)" using xin sq Some perw[OF sq Some] by simp
      ultimately show ?thesis by auto
    qed
  next
    fix x assume "x \<in> (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>m. (w, m)) ` (D w))"
    then obtain w m where mD: "m \<in> D w" and xwm: "x = (w, m)" by blast
    have dm: "(w, m) \<in> UNTIL I obs' attrs ooov\<alpha> ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>"
      using mD by (simp add: Dchar)
    from deltacell[OF dm] obtain inner pseq sats where
      sq: "sats_seqs (proj w) = Some (inner, pseq)" and bs: "inner w = Some sats" by blast
    have keyw: "proj w \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> (proj w) back_index) = dom inner"
      using PKin[rule_format, of "proj w" w] sq by (auto split: option.splits)
    have akbi: "proj w \<in> set (back_index_all_\<alpha> back_index)"
      using keyw by (simp add: set_back_index_all_\<alpha>)
    have wbk: "w \<in> set (back_index_all_\<beta> (proj w) back_index)"
      using keyw bs by (auto simp: dom_def)
    have xup: "x \<in> (\<lambda>m. (w, m)) ` set (snd (update_sats_time Temporal.Future sats obs' I))"
      using mD xwm perw[OF sq bs] by simp
    have xcase: "x \<in> (case sats_seqs (proj w) of Some (inner, pseq) \<Rightarrow> (\<lambda>m. (w, m)) ` set (snd (case inner w of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Future sats obs' I)) | None \<Rightarrow> {})"
      using xup sq bs by simp
    show "x \<in> (\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index). \<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index).
           (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>m. (\<beta>k, m)) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Future sats obs' I)) | None \<Rightarrow> {}))"
      using akbi wbk xcase by blast
  qed
  show ?thesis unfolding to_maps lhs_eq lhsD by (rule RHS_eq[symmetric])
qed

section \<open>PART 4: the cover, event by event\<close>

text \<open>The cover of a record only gets easier as its run end moves down, so it is closed under every
  reshaping of the actives; firing a parked record keeps its run end, and a record that stays parked
  is unchanged.  A record that stays parked moreover still has no qualifying verdict: it was checked
  down to its run end, and the run bound covers the rest.\<close>

lemma update_sats_time_cover_core_fut:
  assumes mono: "\<And>l a b. C l a \<Longrightarrow> b \<le> a \<Longrightarrow> C l b"
      and aM: "\<forall>s\<in>set (active sats). C (lowest_tp s) (seq s)"
      and pM: "\<forall>s\<in>set (parked sats). sequence s \<le> beta_tp s \<and> C (beta_tp s) (sequence s)"
  shows "(\<forall>s\<in>set (active (fst (update_sats_time Temporal.Future sats obs' I))). C (lowest_tp s) (seq s))
       \<and> (\<forall>s\<in>set (parked (fst (update_sats_time Temporal.Future sats obs' I))). C (beta_tp s) (sequence s))"
proof -
  have pM': "\<forall>s\<in>set (parked sats). sequence s \<le> beta_tp s \<and> True \<and> C (beta_tp s) (sequence s)" using pM by simp
  have act: "(\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I)). C (lowest_tp s) (seq s))
           \<and> (\<forall>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I))). C (lowest_tp s) (seq s))"
    by (rule split_active_time_seqmax_fut[OF aM]) auto
  have pass: "(\<forall>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Future (parked sats) [] [] [] obs' I))). C (lowest_tp s) (seq s))
            \<and> (\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Future (parked sats) [] [] [] obs' I)).
                 sequence s \<le> beta_tp s \<and> True \<and> C (beta_tp s) (sequence s))"
    by (rule split_passive_time_seqmax_fut[OF pM']) auto
  obtain parked' unparked outp where sp: "split_on_opt_time_passive Temporal.Future (parked sats) [] [] [] obs' I = (parked', unparked, outp)"
    by (cases "split_on_opt_time_passive Temporal.Future (parked sats) [] [] [] obs' I") auto
  obtain kept updated outa where sa: "split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I = (kept, updated, outa)"
    by (cases "split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I") auto
  obtain nact outaa where au: "apply_updates_list Temporal.Future kept (unparked @ updated) [] = (nact, outaa)"
    by (cases "apply_updates_list Temporal.Future kept (unparked @ updated) []") auto
  have keptM: "\<forall>s\<in>set kept. C (lowest_tp s) (seq s)" using act sa by simp
  have updsM: "\<forall>s\<in>set (unparked @ updated). C (lowest_tp s) (seq s)" using act pass sa sp by auto
  have nactM: "\<forall>s\<in>set nact. C (lowest_tp s) (seq s)"
    using apply_updates_list_seqmax_fut[where res="[]", OF mono keptM updsM] au by simp
  have parkedM: "\<forall>s\<in>set parked'. C (beta_tp s) (sequence s)" using pass sp by simp
  have res: "fst (update_sats_time Temporal.Future sats obs' I) = Sats nact parked'"
    using sp sa au by (simp add: update_sats_time_def Let_def case_prod_beta)
  show ?thesis using nactM parkedM unfolding res by simp
qed

lemma update_sats_time_parked_fut:
  "parked (fst (update_sats_time Temporal.Future sats obs' I))
     = fst (split_on_opt_time_passive Temporal.Future (parked sats) [] [] [] obs' I)"
  by (simp add: update_sats_time_def Let_def case_prod_beta)

lemma split_passive_nq_fut:
  fixes proj :: "'a list \<Rightarrow> 'a list"
  assumes wfobs: "wf_obs_seq obs"
  shows "(\<forall>s\<in>set xs. run_bound_fut proj I obs ooov\<alpha> v (beta_tp s) (sequence s)) \<Longrightarrow>
         (\<forall>s\<in>set old. sequence s \<le> beta_tp s \<and>
            (\<forall>q. q \<le> beta_tp s \<longrightarrow> (\<forall>k \<in> {q ..< beta_tp s}. (proj v, k) \<in> ooov\<alpha>) \<longrightarrow> \<not> tp_qualifies I obs q (beta_tp s))) \<Longrightarrow>
         (\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Future xs old new acc obs I)). sequence s \<le> beta_tp s \<and>
            (\<forall>q. q \<le> beta_tp s \<longrightarrow> (\<forall>k \<in> {q ..< beta_tp s}. (proj v, k) \<in> ooov\<alpha>) \<longrightarrow> \<not> tp_qualifies I obs q (beta_tp s)))"
proof (induction xs arbitrary: old new acc)
  case Nil thus ?case by simp
next
  case (Cons s xs)
  from Cons.prems(1) have rb: "run_bound_fut proj I obs ooov\<alpha> v (beta_tp s) (sequence s)"
    and rest: "\<forall>s'\<in>set xs. run_bound_fut proj I obs ooov\<alpha> v (beta_tp s') (sequence s')" by auto
  have Sb: "sequence s \<le> beta_tp s"
    and cmpl: "\<And>q. q \<le> beta_tp s \<Longrightarrow> tp_qualifies I obs q (beta_tp s) \<Longrightarrow> (\<forall>k\<in>{q..<beta_tp s}. (proj v, k) \<in> ooov\<alpha>) \<Longrightarrow> sequence s \<le> q"
    using rb unfolding run_bound_fut_def by blast+
  have lowS: "low (get_pseq Temporal.Future (beta_tp s) [sequence s ..< Suc (beta_tp s)]) = sequence s"
    by (simp add: get_pseq_upt_fut[OF Sb] del: upt_Suc)
  obtain seq_sat out where cs: "compute_sat Temporal.Future (beta_tp s) I obs [sequence s ..< Suc (beta_tp s)] = (seq_sat, out)"
    by (cases "compute_sat Temporal.Future (beta_tp s) I obs [sequence s ..< Suc (beta_tp s)]") auto
  show ?case
  proof (cases seq_sat)
    case (Inr sat_val)
    show ?thesis using Cons.IH[OF rest Cons.prems(2)] cs Inr by (simp add: Let_def del: upt_Suc)
  next
    case (Inl seq_val)
    have sv: "seq_val = s"
      using compute_sat_Inl_seq_fut[OF cs[unfolded Inl]] lowS by (cases s) simp
    have none: "\<not> (\<exists>q. (v, q, beta_tp s) \<in> SEQ_fut proj ooov\<alpha> {(v, beta_tp s)} \<and> tp_qualifies I obs q (beta_tp s))"
      by (rule compute_sat_Inl_upt_no_out_fut[OF cs[unfolded Inl] wfobs Sb cmpl])
    have nq: "\<forall>q. q \<le> beta_tp s \<longrightarrow> (\<forall>k \<in> {q ..< beta_tp s}. (proj v, k) \<in> ooov\<alpha>) \<longrightarrow> \<not> tp_qualifies I obs q (beta_tp s)"
    proof (intro allI impI notI)
      fix q assume qb: "q \<le> beta_tp s" and run: "\<forall>k \<in> {q ..< beta_tp s}. (proj v, k) \<in> ooov\<alpha>"
        and tq: "tp_qualifies I obs q (beta_tp s)"
      have "(v, q, beta_tp s) \<in> SEQ_fut proj ooov\<alpha> {(v, beta_tp s)}" using qb run by (auto simp: SEQ_fut_def)
      thus False using none tq by blast
    qed
    have old': "\<forall>s'\<in>set (old @ [seq_val]). sequence s' \<le> beta_tp s' \<and>
        (\<forall>q. q \<le> beta_tp s' \<longrightarrow> (\<forall>k \<in> {q ..< beta_tp s'}. (proj v, k) \<in> ooov\<alpha>) \<longrightarrow> \<not> tp_qualifies I obs q (beta_tp s'))"
      using sv Sb nq Cons.prems(2) by auto
    show ?thesis using Cons.IH[OF rest old'] cs Inl by (simp add: Let_def del: upt_Suc)
  qed
qed

lemma insert_beta_in_sats_cover_fut:
  fixes proj :: "'a list \<Rightarrow> 'a list"
  assumes wfobs: "wf_obs_seq obs"
      and inv: "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> LA k}"
      and dist: "distinct pseq"
      and opl: "\<And>j q. OP j q \<Longrightarrow> \<forall>k. q \<le> k \<and> k < j \<longrightarrow> LA k"
      and reach: "\<And>q. q \<le> i \<Longrightarrow> tp_qualifies I obs q i \<Longrightarrow> \<forall>k. q \<le> k \<and> k < i \<longrightarrow> (proj v, k) \<in> ooov\<alpha> \<Longrightarrow>
                     \<forall>k. q \<le> k \<and> k < i \<longrightarrow> LA k"
      and sc: "sats_covered_fut proj ooov\<alpha> OP v sats"
      and pn: "parked_nq_fut proj ooov\<alpha> I obs v sats"
  shows "sats_covered_fut proj ooov\<alpha> OP v (fst (insert_beta_in_sats sats Temporal.Future i I obs pseq))
       \<and> parked_nq_fut proj ooov\<alpha> I obs v (fst (insert_beta_in_sats sats Temporal.Future i I obs pseq))"
proof -
  let ?R = "low (get_pseq Temporal.Future i pseq)"
  have covR: "covers_fut proj ooov\<alpha> OP v i ?R"
    by (rule covers_fut_run[where OP=OP and proj=proj and v=v, OF inv dist opl order_refl])
  have aC: "\<forall>s\<in>set (active sats). covers_fut proj ooov\<alpha> OP v (lowest_tp s) (seq s)"
    and pC: "\<forall>s\<in>set (parked sats). covers_fut proj ooov\<alpha> OP v (beta_tp s) (sequence s)"
    using sc unfolding sats_covered_fut_def by blast+
  obtain res r where cs: "compute_sat Temporal.Future i I obs pseq = (res, r)" by fastforce
  show ?thesis
  proof (cases res)
    case (Inr sat_val)
    have sh: "sat_val = Sat i i ?R (low r) (up r)" using compute_sat_Inr_shape_fut[OF cs[unfolded Inr]] by simp
    have satC: "covers_fut proj ooov\<alpha> OP v (lowest_tp sat_val) (seq sat_val)" using sh covR by simp
    have eq: "insert_beta_in_sats sats Temporal.Future i I obs pseq = insert_into_active Temporal.Future sats sat_val True"
      using cs Inr by (simp add: insert_beta_in_sats_def Let_def case_prod_beta)
    have actC: "\<forall>s\<in>set (active (fst (insert_into_active Temporal.Future sats sat_val True))). covers_fut proj ooov\<alpha> OP v (lowest_tp s) (seq s)"
      using insert_into_active_inner_seqmax_fut[where C="covers_fut proj ooov\<alpha> OP v", OF covers_fut_mono aC satC]
      by (simp add: insert_into_active_def case_prod_beta)
    have parkeq: "parked (fst (insert_into_active Temporal.Future sats sat_val True)) = parked sats"
      by (simp add: insert_into_active_def case_prod_beta)
    show ?thesis using eq actC parkeq pC pn by (simp add: sats_covered_fut_def parked_nq_fut_def)
  next
    case (Inl seq_val)
    have sv: "seq_val = Seq i ?R" by (rule compute_sat_Inl_seq_fut[OF cs[unfolded Inl]])
    have b1: "?R \<le> i" by (rule low_get_pseq_Future_le)
    have none: "\<not> (\<exists>k. (v, k, i) \<in> SEQ_fut proj ooov\<alpha> (insert (v, i) {}) \<and> tp_qualifies I obs k i)"
      by (rule compute_sat_Inl_no_out_fut[where proj=proj and v=v, OF cs[unfolded Inl] wfobs inv dist reach])
    have nq: "\<forall>q. q \<le> i \<longrightarrow> (\<forall>k \<in> {q ..< i}. (proj v, k) \<in> ooov\<alpha>) \<longrightarrow> \<not> tp_qualifies I obs q i"
    proof (intro allI impI notI)
      fix q assume qi: "q \<le> i" and run: "\<forall>k \<in> {q ..< i}. (proj v, k) \<in> ooov\<alpha>" and tq: "tp_qualifies I obs q i"
      have "(v, q, i) \<in> SEQ_fut proj ooov\<alpha> (insert (v, i) {})" using qi run by (auto simp: SEQ_fut_def)
      thus False using none tq by blast
    qed
    have eq: "insert_beta_in_sats sats Temporal.Future i I obs pseq = insert_into_parked sats seq_val"
      using cs Inl by (simp add: insert_beta_in_sats_def Let_def case_prod_beta)
    have acteq: "active (fst (insert_into_parked sats seq_val)) = active sats"
      by (simp add: insert_into_parked_def Let_def split: if_splits)
    have parksub: "set (parked (fst (insert_into_parked sats seq_val))) \<subseteq> insert seq_val (set (parked sats))"
      by (auto simp: insert_into_parked_def Let_def split: if_splits)
    have newC: "covers_fut proj ooov\<alpha> OP v (beta_tp seq_val) (sequence seq_val)" using sv covR by simp
    have newN: "sequence seq_val \<le> beta_tp seq_val \<and>
        (\<forall>q. q \<le> beta_tp seq_val \<longrightarrow> (\<forall>k \<in> {q ..< beta_tp seq_val}. (proj v, k) \<in> ooov\<alpha>) \<longrightarrow> \<not> tp_qualifies I obs q (beta_tp seq_val))"
      using sv b1 nq by simp
    have pC': "\<forall>s\<in>set (parked (fst (insert_into_parked sats seq_val))). covers_fut proj ooov\<alpha> OP v (beta_tp s) (sequence s)"
      using pC newC parksub by blast
    have pN': "parked_nq_fut proj ooov\<alpha> I obs v (fst (insert_into_parked sats seq_val))"
      using pn newN parksub unfolding parked_nq_fut_def by blast
    show ?thesis using eq acteq aC pC' pN' by (simp add: sats_covered_fut_def)
  qed
qed

lemma update_alpha_sats_cover_fut:
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats Temporal.Future L proj I obs ooov\<alpha> ooov\<beta> v sats"
      and pn:    "parked_nq_fut proj ooov\<alpha> I obs v sats"
      and inv':  "set pseq' = {j. (proj v, j) \<in> ooov\<alpha>' \<and> LA j}"
      and dist': "distinct pseq'"
      and sub:   "ooov\<alpha> \<subseteq> ooov\<alpha>'"
      and newlive: "\<And>q tp. q \<le> tp \<Longrightarrow> \<not> tp_fails I obs q tp \<Longrightarrow>
                       (\<forall>k\<in>{q..<tp}. (proj v,k) \<in> ooov\<alpha>') \<Longrightarrow> \<not> (\<forall>k\<in>{q..<tp}. (proj v,k) \<in> ooov\<alpha>) \<Longrightarrow>
                       \<forall>k. q \<le> k \<and> k < tp \<longrightarrow> LA k"
      and opl: "\<And>j q. OP j q \<Longrightarrow> \<forall>k. q \<le> k \<and> k < j \<longrightarrow> LA k"
  shows "sats_covered_fut proj ooov\<alpha>' OP v (fst (update_alpha_sats Temporal.Future sats pseq' obs I))
       \<and> parked_nq_fut proj ooov\<alpha>' I obs v (fst (update_alpha_sats Temporal.Future sats pseq' obs I))"
proof -
  let ?C = "covers_fut proj ooov\<alpha>' OP v"
  define active' where "active' = map (\<lambda>sat. pseq_fn_sat Temporal.Future sat pseq') (active sats)"
  define parked' where "parked' = map (\<lambda>sat. pseq_fn_seq Temporal.Future sat pseq') (parked sats)"
  have aM': "\<forall>s\<in>set active'. ?C (lowest_tp s) (seq s)"
  proof
    fix s assume "s \<in> set active'"
    then obtain s0 where se: "s = pseq_fn_sat Temporal.Future s0 pseq'" unfolding active'_def by auto
    have r: "seq s \<le> low (get_pseq Temporal.Future (lowest_tp s) pseq')" using se by (simp add: pseq_fn_sat_def Let_def)
    show "?C (lowest_tp s) (seq s)" by (rule covers_fut_run[where OP=OP and proj=proj and v=v, OF inv' dist' opl r])
  qed
  have pM': "\<forall>s\<in>set parked'. sequence s \<le> beta_tp s \<and> ?C (beta_tp s) (sequence s)"
  proof
    fix s assume "s \<in> set parked'"
    then obtain s0 where s0: "s0 \<in> set (parked sats)" and se: "s = pseq_fn_seq Temporal.Future s0 pseq'"
      unfolding parked'_def by auto
    have b0: "sequence s0 \<le> beta_tp s0" using pn s0 unfolding parked_nq_fut_def by blast
    have r: "sequence s \<le> low (get_pseq Temporal.Future (beta_tp s) pseq')" using se by (simp add: pseq_fn_seq_def Let_def)
    have "?C (beta_tp s) (sequence s)" by (rule covers_fut_run[where OP=OP and proj=proj and v=v, OF inv' dist' opl r])
    moreover have "sequence s \<le> beta_tp s" using se b0 by (simp add: pseq_fn_seq_def Let_def)
    ultimately show "sequence s \<le> beta_tp s \<and> ?C (beta_tp s) (sequence s)" by blast
  qed
  have res: "fst (update_alpha_sats Temporal.Future sats pseq' obs I) = fst (update_sats_time Temporal.Future (Sats active' parked') obs I)"
    unfolding active'_def parked'_def by (simp add: update_alpha_sats_def Let_def)
  have core: "(\<forall>s\<in>set (active (fst (update_sats_time Temporal.Future (Sats active' parked') obs I))). ?C (lowest_tp s) (seq s))
       \<and> (\<forall>s\<in>set (parked (fst (update_sats_time Temporal.Future (Sats active' parked') obs I))). ?C (beta_tp s) (sequence s))"
    by (rule update_sats_time_cover_core_fut[OF covers_fut_mono]) (use aM' pM' in simp_all)
  have rb: "\<forall>s\<in>set parked'. (v, beta_tp s) \<in> ooov\<beta> \<and> run_bound_fut proj I obs ooov\<alpha>' v (beta_tp s) (sequence s)"
    unfolding parked'_def by (rule update_alpha_parked'_bound_fut[OF wfobs wf pn inv' dist' sub newlive])
  have nq: "\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Future parked' [] [] [] obs I)). sequence s \<le> beta_tp s \<and>
            (\<forall>q. q \<le> beta_tp s \<longrightarrow> (\<forall>k \<in> {q ..< beta_tp s}. (proj v, k) \<in> ooov\<alpha>') \<longrightarrow> \<not> tp_qualifies I obs q (beta_tp s))"
    by (rule split_passive_nq_fut[OF wfobs]) (use rb in auto)
  have pN: "parked_nq_fut proj ooov\<alpha>' I obs v (fst (update_sats_time Temporal.Future (Sats active' parked') obs I))"
    unfolding parked_nq_fut_def update_sats_time_parked_fut using nq by simp
  show ?thesis unfolding res sats_covered_fut_def using core pN by blast
qed

lemma update_sats_time_cover_fut:
  assumes wfobs:  "wf_obs_seq obs"
      and wf:     "wf_Sats Temporal.Future L proj I obs ooov\<alpha> ooov\<beta> v sats"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and sc:     "sats_covered_fut proj ooov\<alpha> OP v sats"
      and anti:   "\<And>j q. OP' j q \<Longrightarrow> OP j q"
      and pts:    "parked_ts_bound_fut proj ooov\<alpha> I obs' v sats"
  shows "sats_covered_fut proj ooov\<alpha> OP' v (fst (update_sats_time Temporal.Future sats obs' I))
       \<and> parked_nq_fut proj ooov\<alpha> I obs' v (fst (update_sats_time Temporal.Future sats obs' I))"
proof -
  let ?C = "covers_fut proj ooov\<alpha> OP' v"
  have wfobs': "wf_obs_seq obs'" unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  have ant: "covers_fut proj ooov\<alpha> OP v l sq \<Longrightarrow> ?C l sq" for l sq
    using covers_fut_anti[where OP=OP and OP'=OP'] anti by blast
  have aM: "\<forall>s\<in>set (active sats). ?C (lowest_tp s) (seq s)"
    using sc ant unfolding sats_covered_fut_def by blast
  have pM: "\<forall>s\<in>set (parked sats). sequence s \<le> beta_tp s \<and> ?C (beta_tp s) (sequence s)"
    using sc ant pts unfolding sats_covered_fut_def parked_ts_bound_fut_def by blast
  have core: "(\<forall>s\<in>set (active (fst (update_sats_time Temporal.Future sats obs' I))). ?C (lowest_tp s) (seq s))
       \<and> (\<forall>s\<in>set (parked (fst (update_sats_time Temporal.Future sats obs' I))). ?C (beta_tp s) (sequence s))"
    by (rule update_sats_time_cover_core_fut[OF covers_fut_mono aM pM])
  have rb: "\<forall>s\<in>set (parked sats). (v, beta_tp s) \<in> ooov\<beta> \<and> run_bound_fut proj I obs' ooov\<alpha> v (beta_tp s) (sequence s)"
    by (rule update_time_parked_bound_fut[OF wf pts])
  have nq: "\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Future (parked sats) [] [] [] obs' I)). sequence s \<le> beta_tp s \<and>
            (\<forall>q. q \<le> beta_tp s \<longrightarrow> (\<forall>k \<in> {q ..< beta_tp s}. (proj v, k) \<in> ooov\<alpha>) \<longrightarrow> \<not> tp_qualifies I obs' q (beta_tp s))"
    by (rule split_passive_nq_fut[OF wfobs']) (use rb in auto)
  have pN: "parked_nq_fut proj ooov\<alpha> I obs' v (fst (update_sats_time Temporal.Future sats obs' I))"
    unfolding parked_nq_fut_def update_sats_time_parked_fut using nq by simp
  show ?thesis unfolding sats_covered_fut_def using core pN by blast
qed

lemma insert_beta_cover_fut:
  fixes proj :: "'a list \<Rightarrow> 'a list"
  assumes wf: "wf_temporal_gc Temporal.Future LB LA ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs back_index sats_seqs"
      and sm: "sats_cover_fut proj ooov\<alpha> I obs OP sats_seqs"
      and wfobs: "wf_obs_seq obs"
      and opl: "\<And>j q. OP (proj v) j q \<Longrightarrow> \<forall>k. q \<le> k \<and> k < j \<longrightarrow> LA (proj v) k"
      and reach: "\<And>q. q \<le> i \<Longrightarrow> tp_qualifies I obs q i \<Longrightarrow> \<forall>k. q \<le> k \<and> k < i \<longrightarrow> (proj v, k) \<in> ooov\<alpha> \<Longrightarrow>
                     \<forall>k. q \<le> k \<and> k < i \<longrightarrow> LA (proj v) k"
  shows "sats_cover_fut proj ooov\<alpha> I obs OP (fst (insert_beta Temporal.Future (proj v) v i I obs sats_seqs))"
proof -
  from wf[unfolded wf_temporal_gc_Future_unfold] have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key
                    \<and> wf_Sats Temporal.Future (LB \<alpha>_key) proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
        \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> LA \<alpha>_key i})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> LA \<alpha>_key i} = {}"
    by auto
  define s0 where "s0 = (case sats_seqs (proj v) of None \<Rightarrow> Sats [] [] | Some (inner0, _) \<Rightarrow> (case inner0 v of None \<Rightarrow> Sats [] [] | Some s \<Rightarrow> s))"
  define pseq0 where "pseq0 = (case sats_seqs (proj v) of None \<Rightarrow> [] | Some (_, p) \<Rightarrow> p)"
  have inv: "set pseq0 = {k. (proj v, k) \<in> ooov\<alpha> \<and> LA (proj v) k}" and dist: "distinct pseq0"
    using PKin[rule_format, of "proj v" v] unfolding pseq0_def by (auto split: option.splits)
  have s0c: "sats_covered_fut proj ooov\<alpha> (OP (proj v)) v s0 \<and> parked_nq_fut proj ooov\<alpha> I obs v s0"
    using sm unfolding s0_def sats_cover_fut_def
    by (auto simp: sats_covered_fut_def parked_nq_fut_def split: option.splits)
  obtain s' outp where ibs: "insert_beta_in_sats s0 Temporal.Future i I obs pseq0 = (s', outp)" by fastforce
  have s'c: "sats_covered_fut proj ooov\<alpha> (OP (proj v)) v s' \<and> parked_nq_fut proj ooov\<alpha> I obs v s'"
  proof -
    have "sats_covered_fut proj ooov\<alpha> (OP (proj v)) v (fst (insert_beta_in_sats s0 Temporal.Future i I obs pseq0))
        \<and> parked_nq_fut proj ooov\<alpha> I obs v (fst (insert_beta_in_sats s0 Temporal.Future i I obs pseq0))"
      by (rule insert_beta_in_sats_cover_fut[where proj=proj and v=v and OP="OP (proj v)", OF wfobs inv dist opl reach])
         (use s0c in blast)+
    thus ?thesis using ibs by simp
  qed
  have res: "fst (insert_beta Temporal.Future (proj v) v i I obs sats_seqs)
      = sats_seqs(proj v \<mapsto> ((case sats_seqs (proj v) of None \<Rightarrow> Map.empty | Some (inner0, _) \<Rightarrow> inner0)(v \<mapsto> s'), pseq0))"
    using ibs unfolding s0_def pseq0_def
    by (cases "sats_seqs (proj v)") (auto simp: insert_beta_def Let_def case_prod_beta split: option.splits)
  show ?thesis unfolding res sats_cover_fut_def
  proof (intro allI impI)
    fix \<alpha>k inn pq \<beta>k sts
    assume a: "(sats_seqs(proj v \<mapsto> ((case sats_seqs (proj v) of None \<Rightarrow> Map.empty | Some (inner0, _) \<Rightarrow> inner0)(v \<mapsto> s'), pseq0))) \<alpha>k = Some (inn, pq)"
      and b: "inn \<beta>k = Some sts"
    show "sats_covered_fut proj ooov\<alpha> (OP \<alpha>k) \<beta>k sts \<and> parked_nq_fut proj ooov\<alpha> I obs \<beta>k sts"
    proof (cases "\<alpha>k = proj v")
      case True
      hence ieq: "inn = (case sats_seqs (proj v) of None \<Rightarrow> Map.empty | Some (inner0, _) \<Rightarrow> inner0)(v \<mapsto> s')"
        using a by simp
      show ?thesis
      proof (cases "\<beta>k = v")
        case True thus ?thesis using ieq b s'c \<open>\<alpha>k = proj v\<close> by simp
      next
        case False
        hence "(case sats_seqs (proj v) of None \<Rightarrow> Map.empty | Some (inner0, _) \<Rightarrow> inner0) \<beta>k = Some sts"
          using ieq b by simp
        then obtain inner0 p0 where "sats_seqs (proj v) = Some (inner0, p0)" and "inner0 \<beta>k = Some sts"
          by (auto split: option.splits)
        thus ?thesis using sm \<open>\<alpha>k = proj v\<close> unfolding sats_cover_fut_def by blast
      qed
    next
      case False
      hence "sats_seqs \<alpha>k = Some (inn, pq)" using a by simp
      thus ?thesis using sm b unfolding sats_cover_fut_def by blast
    qed
  qed
qed

lemma insert_alpha_cover_fut:
  assumes wf: "wf_temporal_gc Temporal.Future LB LA ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs back_index sats_seqs"
      and sm: "sats_cover_fut proj ooov\<alpha> I obs OP sats_seqs"
      and wfobs: "wf_obs_seq obs"
      and aivi: "LA v i"
      and newlive: "\<And>b q tp. proj b = v \<Longrightarrow> q \<le> tp \<Longrightarrow> \<not> tp_fails I obs q tp \<Longrightarrow>
                       (\<forall>k\<in>{q..<tp}. (proj b,k) \<in> insert (v, i) ooov\<alpha>) \<Longrightarrow> \<not> (\<forall>k\<in>{q..<tp}. (proj b,k) \<in> ooov\<alpha>) \<Longrightarrow>
                       \<forall>k. q \<le> k \<and> k < tp \<longrightarrow> LA v k"
      and opl: "\<And>j q. OP v j q \<Longrightarrow> \<forall>k. q \<le> k \<and> k < j \<longrightarrow> LA v k"
  shows "sats_cover_fut proj (insert (v, i) ooov\<alpha>) I obs OP (fst (insert_alpha Temporal.Future v i obs I (back_index_add_\<alpha> v back_index) sats_seqs))"
proof -
  let ?\<alpha>' = "insert (v, i) ooov\<alpha>"
  let ?bi' = "back_index_add_\<alpha> v back_index"
  let ?ss' = "fst (insert_alpha Temporal.Future v i obs I ?bi' sats_seqs)"
  from wf[unfolded wf_temporal_gc_Future_unfold] have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key
                    \<and> wf_Sats Temporal.Future (LB \<alpha>_key) proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
        \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> LA \<alpha>_key i})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> LA \<alpha>_key i} = {}"
    by auto
  show ?thesis unfolding sats_cover_fut_def
  proof (intro allI impI)
    fix \<alpha>_key inner pseq \<beta>_key sats
    assume look: "?ss' \<alpha>_key = Some (inner, pseq)" and inn: "inner \<beta>_key = Some sats"
    show "sats_covered_fut proj ?\<alpha>' (OP \<alpha>_key) \<beta>_key sats \<and> parked_nq_fut proj ?\<alpha>' I obs \<beta>_key sats"
    proof (cases "\<alpha>_key = v")
      case False
      have ss'_eq: "?ss' \<alpha>_key = sats_seqs \<alpha>_key"
        using False by (auto simp: insert_alpha_def Let_def case_prod_beta split: option.splits)
      hence sq: "sats_seqs \<alpha>_key = Some (inner, pseq)" using look by simp
      have base: "sats_covered_fut proj ooov\<alpha> (OP \<alpha>_key) \<beta>_key sats \<and> parked_nq_fut proj ooov\<alpha> I obs \<beta>_key sats"
        using sm sq inn unfolding sats_cover_fut_def by blast
      have p\<beta>: "\<alpha>_key = proj \<beta>_key" using PKin[rule_format, of \<alpha>_key \<beta>_key] sq inn by (auto split: option.splits)
      hence nv: "proj \<beta>_key \<noteq> v" using False by simp
      have runeq: "\<And>k. ((proj \<beta>_key, k) \<in> ?\<alpha>') = ((proj \<beta>_key, k) \<in> ooov\<alpha>)" using nv by auto
      show ?thesis using base unfolding sats_covered_fut_def parked_nq_fut_def covers_fut_def runeq by blast
    next
      case True
      show ?thesis
      proof (cases "sats_seqs v")
        case None
        have ss'v: "?ss' v = Some (Map.empty, [i])" using None by (simp add: insert_alpha_def Let_def)
        have "inner = Map.empty" using look True ss'v by simp
        thus ?thesis using inn by simp
      next
        case (Some a)
        obtain inner_map pseq0 where sq: "sats_seqs v = Some (inner_map, pseq0)" using Some by (cases a) auto
        define g where "g = (\<lambda>\<beta>. fst (update_alpha_sats Temporal.Future (case inner_map \<beta> of None \<Rightarrow> Sats [] [] | Some x \<Rightarrow> x) (List.insert i pseq0) obs I))"
        have ss'v: "?ss' v = Some (map_of (map (\<lambda>\<beta>. (\<beta>, g \<beta>)) (back_index_all_\<beta> v back_index)), List.insert i pseq0)"
          using sq by (simp add: insert_alpha_def Let_def case_prod_beta g_def comp_def)
        have inner_eq: "inner = map_of (map (\<lambda>\<beta>. (\<beta>, g \<beta>)) (back_index_all_\<beta> v back_index))"
          using look True ss'v by simp
        have inner_mem: "inner \<beta>_key = (if \<beta>_key \<in> set (back_index_all_\<beta> v back_index) then Some (g \<beta>_key) else None)"
          unfolding inner_eq by (rule map_of_map_self)
        have \<beta>in_all: "\<beta>_key \<in> set (back_index_all_\<beta> v back_index)" and satg: "sats = g \<beta>_key"
          using inn inner_mem by (auto split: if_splits)
        have keyv: "distinct pseq0 \<and> set (back_index_all_\<beta> v back_index) = dom inner_map
            \<and> (set pseq0 = {k. (v, k) \<in> ooov\<alpha> \<and> LA v k})"
          using PKin[rule_format, of v undefined] sq by (auto split: option.splits)
        have "\<beta>_key \<in> dom inner_map" using \<beta>in_all keyv by simp
        then obtain sats1 where iw: "inner_map \<beta>_key = Some sats1" by auto
        have keyw: "v = proj \<beta>_key \<and> wf_Sats Temporal.Future (LB v) proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats1"
          using PKin[rule_format, of v \<beta>_key] sq iw by (auto split: option.splits)
        have p\<beta>: "v = proj \<beta>_key"
          and wfw: "wf_Sats Temporal.Future (LB v) proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats1" using keyw by blast+
        have pn1: "parked_nq_fut proj ooov\<alpha> I obs \<beta>_key sats1"
          using sm sq iw unfolding sats_cover_fut_def by blast
        have dpseq: "distinct (List.insert i pseq0)" using keyv by simp
        have inv'': "set (List.insert i pseq0) = {k. (proj \<beta>_key, k) \<in> ?\<alpha>' \<and> LA v k}"
        proof -
          have "set (List.insert i pseq0) = insert i (set pseq0)" by auto
          also have "\<dots> = insert i {k. (v, k) \<in> ooov\<alpha> \<and> LA v k}" using keyv by simp
          also have "\<dots> = {k. (v, k) \<in> ?\<alpha>' \<and> LA v k}" using aivi by auto
          finally show ?thesis using p\<beta> by simp
        qed
        have ce: "(case inner_map \<beta>_key of None \<Rightarrow> Sats [] [] | Some x \<Rightarrow> x) = sats1" using iw by simp
        have "sats_covered_fut proj ?\<alpha>' (OP v) \<beta>_key (g \<beta>_key) \<and> parked_nq_fut proj ?\<alpha>' I obs \<beta>_key (g \<beta>_key)"
          unfolding g_def ce
          by (rule update_alpha_sats_cover_fut[OF wfobs wfw pn1 inv'' dpseq subset_insertI newlive[OF p\<beta>[symmetric]] opl])
        thus ?thesis using satg True by simp
      qed
    qed
  qed
qed

lemma insert_time_cover_fut:
  assumes wf:     "wf_temporal_gc Temporal.Future LB LA ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs back_index sats_seqs"
      and sm:     "sats_cover_fut proj ooov\<alpha> I obs OP sats_seqs"
      and wfobs:  "wf_obs_seq obs"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and anti:   "\<And>a j q. OP' a j q \<Longrightarrow> OP a j q"
      and pts:    "\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow>
                     parked_ts_bound_fut proj ooov\<alpha> I obs' \<beta>_key sats"
  shows "sats_cover_fut proj ooov\<alpha> I obs' OP' (fst (insert_time Temporal.Future tp obs' I back_index sats_seqs))"
proof -
  let ?ss' = "fst (insert_time Temporal.Future tp obs' I back_index sats_seqs)"
  from wf[unfolded wf_temporal_gc_Future_unfold] have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key
                    \<and> wf_Sats Temporal.Future (LB \<alpha>_key) proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
        \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> LA \<alpha>_key i})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> LA \<alpha>_key i} = {}"
    by auto
  show ?thesis unfolding sats_cover_fut_def
  proof (intro allI impI)
    fix \<alpha>_key inner pseq \<beta>_key sats
    assume look': "?ss' \<alpha>_key = Some (inner, pseq)" and inn': "inner \<beta>_key = Some sats"
    have a_some: "sats_seqs \<alpha>_key \<noteq> None"
    proof
      assume "sats_seqs \<alpha>_key = None"
      hence "\<alpha>_key \<notin> fst ` set back_index" using PKin[rule_format, of \<alpha>_key undefined] by simp
      hence "?ss' \<alpha>_key = None" by (simp add: insert_time_dom)
      thus False using look' by simp
    qed
    then obtain old_inner opseq where sq: "sats_seqs \<alpha>_key = Some (old_inner, opseq)" by auto
    have m\<alpha>: "\<alpha>_key \<in> fst ` set back_index"
      using PKin[rule_format, of \<alpha>_key undefined] sq by (auto split: option.splits)
    define inn where "inn = map_of (zip (back_index_all_\<beta> \<alpha>_key back_index)
            (map (\<lambda>\<beta>. fst (case old_inner \<beta> of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Future sats obs' I))
                 (back_index_all_\<beta> \<alpha>_key back_index)))"
    have look: "?ss' \<alpha>_key = Some (inn, opseq)"
      unfolding inn_def by (rule insert_time_lookup[where sats_seqs=sats_seqs and \<alpha>_key=\<alpha>_key, OF sq m\<alpha>])
    have inneq: "inner = inn" using look look' by simp
    have b_in: "\<beta>_key \<in> set (back_index_all_\<beta> \<alpha>_key back_index)"
    proof -
      have "inn \<beta>_key = Some sats" using inn' inneq by simp
      thus ?thesis unfolding inn_def by (metis map_of_SomeD set_zip_leftD)
    qed
    have inn_b: "inn \<beta>_key = Some (fst (case old_inner \<beta>_key of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Future sats obs' I))"
      unfolding inn_def using b_in by (simp add: map_of_zip_map)
    have sats_eq: "sats = fst (case old_inner \<beta>_key of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Future sats obs' I)"
      using inn' inneq inn_b by simp
    show "sats_covered_fut proj ooov\<alpha> (OP' \<alpha>_key) \<beta>_key sats \<and> parked_nq_fut proj ooov\<alpha> I obs' \<beta>_key sats"
    proof (cases "old_inner \<beta>_key")
      case None thus ?thesis using sats_eq by (simp add: sats_covered_fut_def parked_nq_fut_def)
    next
      case (Some os)
      have scos: "sats_covered_fut proj ooov\<alpha> (OP \<alpha>_key) \<beta>_key os"
        using sm sq Some unfolding sats_cover_fut_def by blast
      have ptos: "parked_ts_bound_fut proj ooov\<alpha> I obs' \<beta>_key os" using pts sq Some by blast
      have wfos: "wf_Sats Temporal.Future (LB \<alpha>_key) proj I obs ooov\<alpha> ooov\<beta> \<beta>_key os"
        using PKin[rule_format, of \<alpha>_key \<beta>_key] sq Some by auto
      have se: "sats = fst (update_sats_time Temporal.Future os obs' I)" using sats_eq Some by simp
      show ?thesis unfolding se
        by (rule update_sats_time_cover_fut[OF wfobs wfos obs' notlit tslo tshi scos anti ptos])
    qed
  qed
qed

section \<open>PART II: the range operator\<close>

section \<open>The completed set this operator can announce\<close>

text \<open>\<^bold>\<open>The operator-side transcription of the \<^const>\<open>Until\<close> clause of
  \<^const>\<open>compl_set\<close>\<close>, and the future twin of \<open>since_ok\<close> (Since) in every
  structural respect: the same two ingredients, both read off state this operator already carries
  -- the two channels' completed sets through \<^const>\<open>covered\<close>, and the observation
  sequence through the determined-to-FAIL interval test.

  \<^bold>\<open>The failure test is \<^const>\<open>tp_fails\<close> at SWAPPED arguments, not a new
  predicate.\<close>  \<open>tp_fails I obs i j\<close> is the Future test
  \<open>\<not> mem (\<tau> j - \<tau> i) I\<close>, so the whole toolkit on two arbitrary time-points carries
  across unchanged.\<close>

definition until_ok :: "(2 \<Rightarrow> tpset) \<Rightarrow> obs_seq \<Rightarrow> \<I> \<Rightarrow> tp \<Rightarrow> bool" where
  "until_ok dn obs I i \<longleftrightarrow>
     (covered (dn 1) i \<or> covered (dn 2) i) \<and>
     (\<forall>j\<ge>i. \<not> tp_fails I obs i j \<longrightarrow>
        covered (dn 2) j \<and> (\<forall>k \<in> {i ..< j}. covered (dn 1) k))"

definition until_set :: "(2 \<Rightarrow> tpset) \<Rightarrow> obs_seq \<Rightarrow> \<I> \<Rightarrow> nat set" where
  "until_set dn obs I = {i. until_ok dn obs I i}"

text \<open>The delta between two states of the channel map and the observation sequence.\<close>

definition newly_until ::
  "(2 \<Rightarrow> tpset) \<Rightarrow> obs_seq \<Rightarrow> (2 \<Rightarrow> tpset) \<Rightarrow> obs_seq \<Rightarrow> \<I> \<Rightarrow> nat set" where
  "newly_until dn obs dn' obs' I = until_set dn' obs' I - until_set dn obs I"

text \<open>\<^bold>\<open>The ANCHOR conjunct is what makes the announcement expressible at all.\<close>  It
  bounds the completed set by the two channels' sets, which are finite, even though the window
  quantifier ranges over an infinite set of candidates.\<close>

lemma until_set_subset: "until_set dn obs I \<subseteq> set_of (dn 1) \<union> set_of (dn 2)"
  unfolding until_set_def until_ok_def covered_def by blast

lemma until_set_finite [simp]: "finite (until_set dn obs I)"
  using until_set_subset[of dn obs I] finite_set_of finite_Un finite_subset by metis

lemma newly_until_finite [simp]: "finite (newly_until dn obs dn' obs' I)"
  unfolding newly_until_def by simp

section \<open>How the two events move the completed set\<close>

text \<open>A claim only ever ADDS to a channel's set, and a timestamp narrows the admissible boxes,
  so \<^const>\<open>tp_fails\<close> only ever becomes more true: the completed set only grows.\<close>

lemma until_ok_mono_obs:
  assumes narrow: "\<And>p. fst (approximate_ts p obs) \<le> fst (approximate_ts p obs')
                      \<and> snd (approximate_ts p obs') \<le> snd (approximate_ts p obs)"
      and ok: "until_ok dn obs I i"
  shows "until_ok dn obs' I i"
proof -
  have anchor: "covered (dn 1) i \<or> covered (dn 2) i" using ok unfolding until_ok_def by blast
  have wnd: "covered (dn 2) j \<and> (\<forall>k \<in> {i ..< j}. covered (dn 1) k)"
    if ji: "i \<le> j" and nf': "\<not> tp_fails I obs' i j" for j
  proof -
    have nf: "\<not> tp_fails I obs i j" using nf' tp_fails_mono_obs[OF narrow] by blast
    show ?thesis using ok ji nf unfolding until_ok_def by blast
  qed
  show ?thesis unfolding until_ok_def using anchor wnd by blast
qed

lemma until_set_mono_dn:
  assumes s1: "set_of (dn 1) \<subseteq> set_of (dn' 1)"
      and s2: "set_of (dn 2) \<subseteq> set_of (dn' 2)"
  shows "until_set dn obs I \<subseteq> until_set dn' obs I"
  using s1 s2 unfolding until_set_def until_ok_def covered_def by blast

lemma until_set_mono_obs:
  assumes "\<And>p. fst (approximate_ts p obs) \<le> fst (approximate_ts p obs')
              \<and> snd (approximate_ts p obs') \<le> snd (approximate_ts p obs)"
  shows "until_set dn obs I \<subseteq> until_set dn obs' I"
  unfolding until_set_def using until_ok_mono_obs[OF assms] by blast

lemma newly_until_union:
  assumes "until_set dn obs I \<subseteq> until_set dn' obs' I"
  shows "newly_until dn obs dn' obs' I \<union> until_set dn obs I = until_set dn' obs' I"
  using assms unfolding newly_until_def by blast

lemma newly_until_fresh: "newly_until dn obs dn' obs' I \<inter> until_set dn obs I = {}"
  unfolding newly_until_def by blast

section \<open>Freezing a completed time-point against the batch's verdicts\<close>

text \<open>\<^bold>\<open>The freshness leg of \<^const>\<open>valid_outputs\<close>.\<close>  At a time-point the
  operator's own completed set already contains, no new cell of the abstract \<^const>\<open>UNTIL\<close>
  set exists, whichever of the three events produced it.\<close>

lemma until_ok_frozen_alpha:
  assumes wfobs: "wf_obs_seq obs"
      and ok:    "until_ok dn obs I m"
      and nc:    "\<not> covered (dn 1) i"
      and new:   "(w, m) \<in> UNTIL I obs attrs (insert (v, i) A) B"
      and nold:  "(w, m) \<notin> UNTIL I obs attrs A B"
  shows False
proof -
  from new obtain j where jm: "m \<le> j" and jb: "(w, j) \<in> B"
    and win: "\<forall>l \<in> {m ..< j}. (perm_tuple (attrs 2) (attrs 1) w, l) \<in> insert (v, i) A"
    and q: "tp_qualifies I obs m j" unfolding UNTIL_def by auto
  have nf: "\<not> tp_fails I obs m j" by (rule tp_qualifies_not_fails[OF wfobs q])
  have covw: "\<forall>l \<in> {m ..< j}. covered (dn 1) l" using ok jm nf unfolding until_ok_def by blast
  have "\<exists>l \<in> {m ..< j}. (perm_tuple (attrs 2) (attrs 1) w, l) \<notin> A"
  proof (rule ccontr)
    assume "\<not> (\<exists>l \<in> {m ..< j}. (perm_tuple (attrs 2) (attrs 1) w, l) \<notin> A)"
    hence "\<forall>l \<in> {m ..< j}. (perm_tuple (attrs 2) (attrs 1) w, l) \<in> A" by blast
    hence "(w, m) \<in> UNTIL I obs attrs A B" unfolding UNTIL_def using jm jb q by blast
    thus False using nold by simp
  qed
  then obtain l where lr: "l \<in> {m ..< j}"
    and lnot: "(perm_tuple (attrs 2) (attrs 1) w, l) \<notin> A" by blast
  have "(perm_tuple (attrs 2) (attrs 1) w, l) = (v, i)" using win lr lnot by blast
  hence leq: "l = i" by simp
  have "covered (dn 1) i" using covw lr leq by blast
  thus False using nc by simp
qed

lemma until_ok_frozen_beta:
  assumes ok:    "until_ok dn obs I m"
      and wfobs: "wf_obs_seq obs"
      and nc:    "\<not> covered (dn 2) i"
      and new:   "(w, m) \<in> UNTIL I obs attrs A (insert (v, i) B)"
      and nold:  "(w, m) \<notin> UNTIL I obs attrs A B"
  shows False
proof -
  from new obtain j where jm: "m \<le> j" and jb: "(w, j) \<in> insert (v, i) B"
    and win: "\<forall>l \<in> {m ..< j}. (perm_tuple (attrs 2) (attrs 1) w, l) \<in> A"
    and q: "tp_qualifies I obs m j" unfolding UNTIL_def by auto
  have jnb: "(w, j) \<notin> B"
  proof
    assume "(w, j) \<in> B"
    hence "(w, m) \<in> UNTIL I obs attrs A B" unfolding UNTIL_def using jm win q by blast
    thus False using nold by simp
  qed
  have jeq: "j = i" using jb jnb by blast
  have nf: "\<not> tp_fails I obs m j" by (rule tp_qualifies_not_fails[OF wfobs q])
  have "covered (dn 2) j" using ok jm nf unfolding until_ok_def by blast
  thus False using nc jeq by simp
qed

lemma until_ok_frozen_TS:
  assumes wfobs': "wf_obs_seq obs'"
      and narrow: "\<And>p. fst (approximate_ts p obs) \<le> fst (approximate_ts p obs')
                      \<and> snd (approximate_ts p obs') \<le> snd (approximate_ts p obs)"
      and pin:    "pinned_dn dn obs"
      and ok:     "until_ok dn obs I m"
      and new:    "(w, m) \<in> UNTIL I obs' attrs A B"
      and nold:   "(w, m) \<notin> UNTIL I obs attrs A B"
  shows False
proof -
  from new obtain j where jm: "m \<le> j" and jb: "(w, j) \<in> B"
    and win: "\<forall>l \<in> {m ..< j}. (perm_tuple (attrs 2) (attrs 1) w, l) \<in> A"
    and q': "tp_qualifies I obs' m j" unfolding UNTIL_def by auto
  have nf': "\<not> tp_fails I obs' m j" by (rule tp_qualifies_not_fails[OF wfobs' q'])
  have nf: "\<not> tp_fails I obs m j" using nf' tp_fails_mono_obs[OF narrow] by blast
  have cov2: "covered (dn 2) j" using ok jm nf unfolding until_ok_def by blast
  have anch: "covered (dn 1) m \<or> covered (dn 2) m" using ok unfolding until_ok_def by blast
  have pm: "pinned obs m" using anch pin unfolding pinned_dn_def covered_def by blast
  have pj: "pinned obs j" using cov2 pin unfolding pinned_dn_def covered_def by blast
  have q: "tp_qualifies I obs m j" by (rule tp_pinned_decided[OF pm pj nf])
  have "(w, m) \<in> UNTIL I obs attrs A B" unfolding UNTIL_def using jm jb win q by blast
  thus False using nold by simp
qed

section \<open>What the operator keeps\<close>

text \<open>\<^bold>\<open>Liveness by closed pairs.\<close>  A pair is read with the completed sets of the two
  children as the settled time-points.  The breakers of an alpha key are its settled holes.  An
  alpha verdict is kept while some open pair passes through it (\<^const>\<open>live_pt\<close>), a beta verdict
  while it is the witness of an open pair or of a candidate pair ending at a verdict that is still
  open (\<^const>\<open>keep_wit\<close>).\<close>

definition until_LA :: "\<I> \<Rightarrow> (2 \<Rightarrow> tpset) \<Rightarrow> obs_seq \<Rightarrow> ('a list \<times> tp) set \<Rightarrow> 'a list \<Rightarrow> tp \<Rightarrow> bool" where
  "until_LA I dn obs A a =
     live_pt Temporal.Future I obs (set_of (dn 1)) (set_of (dn 2)) (holes (set_of (dn 1)) A a)"

definition until_LB :: "\<I> \<Rightarrow> (2 \<Rightarrow> tpset) \<Rightarrow> obs_seq \<Rightarrow> ('a list \<times> tp) set \<Rightarrow> 'a list \<Rightarrow> tp \<Rightarrow> bool" where
  "until_LB I dn obs A a =
     keep_wit Temporal.Future I obs (set_of (dn 1)) (set_of (dn 2)) (holes (set_of (dn 1)) A a)"

text \<open>The openness of a pair, read for an alpha key, and the cover of the records stated with it.\<close>

definition until_OP :: "\<I> \<Rightarrow> (2 \<Rightarrow> tpset) \<Rightarrow> obs_seq \<Rightarrow> ('a list \<times> tp) set \<Rightarrow> 'a list \<Rightarrow> tp \<Rightarrow> tp \<Rightarrow> bool" where
  "until_OP I dn obs A a =
     pair_open Temporal.Future I obs (set_of (dn 1)) (set_of (dn 2)) (holes (set_of (dn 1)) A a)"

definition until_cover :: "('a list \<Rightarrow> 'a list) \<Rightarrow> \<I> \<Rightarrow> (2 \<Rightarrow> tpset) \<Rightarrow> obs_seq \<Rightarrow> ('a list \<times> tp) set \<Rightarrow>
    ('a list \<Rightarrow> ((('a list) \<Rightarrow> Sats option) \<times> nat list) option) \<Rightarrow> bool" where
  "until_cover proj I dn obs A sats_seqs \<longleftrightarrow> sats_cover_fut proj A I obs (until_OP I dn obs A) sats_seqs"

text \<open>The operator reads the breakers of a key off its own state (\<^const>\<open>stored_alphas\<close>).\<close>

definition op_LA_fut :: "\<I> \<Rightarrow> (2 \<Rightarrow> tpset) \<Rightarrow> obs_seq \<Rightarrow> 'a \<alpha>_\<beta>_mapping \<Rightarrow> 'a list \<Rightarrow> tp \<Rightarrow> bool" where
  "op_LA_fut I dn obs sats a =
     live_pt Temporal.Future I obs (set_of (dn 1)) (set_of (dn 2)) (set_of (dn 1) - stored_alphas sats a)"

definition op_LB_fut :: "\<I> \<Rightarrow> (2 \<Rightarrow> tpset) \<Rightarrow> obs_seq \<Rightarrow> 'a \<alpha>_\<beta>_mapping \<Rightarrow> 'a list \<Rightarrow> tp \<Rightarrow> bool" where
  "op_LB_fut I dn obs sats a =
     keep_wit Temporal.Future I obs (set_of (dn 1)) (set_of (dn 2)) (set_of (dn 1) - stored_alphas sats a)"

text \<open>\<^bold>\<open>The two readings agree.\<close>  The state holds the alpha verdicts that were live, and
  liveness only shrinks, so the extra breakers the operator sees are dead and change no pair.\<close>

lemma op_live_eq_fut:
  assumes wf: "wf_temporal_gc Temporal.Future LB LA ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs0 attrs back_index sats_seqs"
      and mono: "\<And>a k. until_LA I dn obs ooov\<alpha> a k \<Longrightarrow> LA a k"
  shows "op_LA_fut I dn obs sats_seqs = until_LA I dn obs ooov\<alpha>"
    and "op_LB_fut I dn obs sats_seqs = until_LB I dn obs ooov\<alpha>"
proof -
  let ?S1 = "set_of (dn 1)" and ?S2 = "set_of (dn 2)"
  have st: "stored_alphas sats_seqs a = {k. (a, k) \<in> ooov\<alpha> \<and> LA a k}" for a
    by (rule stored_alphas_inv[OF wf])
  have sub: "holes ?S1 ooov\<alpha> a \<subseteq> ?S1 - stored_alphas sats_seqs a" for a
    using st by (auto simp: holes_def)
  have dead: "\<forall>k \<in> (?S1 - stored_alphas sats_seqs a) - holes ?S1 ooov\<alpha> a.
                \<not> live_pt Temporal.Future I obs ?S1 ?S2 (holes ?S1 ooov\<alpha> a) k" for a
    using st mono unfolding until_LA_def holes_def by auto
  show "op_LA_fut I dn obs sats_seqs = until_LA I dn obs ooov\<alpha>"
    by (intro ext) (simp add: op_LA_fut_def until_LA_def live_extra_breakers(1)[OF sub dead])
  show "op_LB_fut I dn obs sats_seqs = until_LB I dn obs ooov\<alpha>"
    by (intro ext) (simp add: op_LB_fut_def until_LB_def live_extra_breakers(3)[OF sub dead])
qed

text \<open>\<^bold>\<open>An arriving verdict changes no liveness.\<close>  It lands at an unsettled time-point,
  which is no hole.\<close>

lemma until_live_insert_alpha:
  assumes "\<not> covered (dn 1) i"
  shows "until_LA I dn obs (insert (v, i) A) = until_LA I dn obs A"
    and "until_LB I dn obs (insert (v, i) A) = until_LB I dn obs A"
  using assms unfolding until_LA_def until_LB_def covered_def
  by (simp_all add: holes_insert_unsettled)

text \<open>\<^bold>\<open>Dead stays dead.\<close>\<close>

lemma until_live_mono:
  assumes nar: "\<And>p. fst (approximate_ts p obs) \<le> fst (approximate_ts p obs')
                    \<and> snd (approximate_ts p obs') \<le> snd (approximate_ts p obs)"
      and s1: "set_of (dn 1) \<subseteq> set_of (dn' 1)" and s2: "set_of (dn 2) \<subseteq> set_of (dn' 2)"
  shows "until_LA I dn' obs' A a k \<Longrightarrow> until_LA I dn obs A a k"
    and "until_LB I dn' obs' A a k \<Longrightarrow> until_LB I dn obs A a k"
proof -
  have hs: "holes (set_of (dn 1)) A a \<subseteq> holes (set_of (dn' 1)) A a" using s1 by (auto simp: holes_def)
  show "until_LA I dn' obs' A a k \<Longrightarrow> until_LA I dn obs A a k"
    unfolding until_LA_def by (rule live_pt_mono[OF nar s1 s2 hs])
  show "until_LB I dn' obs' A a k \<Longrightarrow> until_LB I dn obs A a k"
    unfolding until_LB_def by (rule keep_wit_mono[OF nar s1 s2 hs])
qed

text \<open>\<^bold>\<open>A candidate pair along a run through a fresh time-point is open.\<close>  Its chain lies in
  the alpha verdicts of the key, so it meets no hole; the fresh time-point keeps it from being
  closed.\<close>

lemma until_pair_open:
  assumes mj: "m \<le> j" and nf: "\<not> tp_fails I obs m j"
      and run: "\<forall>k\<in>{m..<j}. (a, k) \<in> A"
      and fresh: "(\<exists>i\<in>{m..<j}. \<not> covered (dn 1) i) \<or> \<not> covered (dn 2) j \<or> \<not> pair_closed Temporal.Future (set_of (dn 1)) (set_of (dn 2)) j m"
  shows "pair_open Temporal.Future I obs (set_of (dn 1)) (set_of (dn 2)) (holes (set_of (dn 1)) A a) j m"
proof -
  have cd: "pair_cand Temporal.Future I obs j m" using mj nf unfolding pair_cand_def by simp
  have ub: "pair_chain Temporal.Future j m \<inter> holes (set_of (dn 1)) A a = {}"
    using run unfolding pair_chain_def holes_def by auto
  have ncl: "\<not> pair_closed Temporal.Future (set_of (dn 1)) (set_of (dn 2)) j m"
    using fresh unfolding pair_closed_def pair_chain_def covered_def by auto
  show ?thesis using cd ub ncl unfolding pair_open_def by blast
qed

lemma until_open_LA:
  assumes "pair_open Temporal.Future I obs (set_of (dn 1)) (set_of (dn 2)) (holes (set_of (dn 1)) A a) j m"
  shows "\<forall>k. m \<le> k \<and> k < j \<longrightarrow> until_LA I dn obs A a k"
  using pair_open_live_pt[OF assms] unfolding until_LA_def pair_chain_def by auto

lemma until_open_LB:
  assumes "pair_open Temporal.Future I obs (set_of (dn 1)) (set_of (dn 2)) (holes (set_of (dn 1)) A a) j m"
  shows "until_LB I dn obs A a j"
  using pair_open_keep_wit[OF assms] unfolding until_LB_def by simp

lemma until_dedup_LB:
  assumes op: "pair_open Temporal.Future I obs (set_of (dn 1)) (set_of (dn 2)) (holes (set_of (dn 1)) A a) j' m"
      and mj: "m \<le> j" and nf: "\<not> tp_fails I obs m j"
  shows "until_LB I dn obs A a j"
proof -
  have "pair_cand Temporal.Future I obs j m" using mj nf unfolding pair_cand_def by simp
  thus ?thesis using live_out_keep_wit pair_open_live_out[OF op] unfolding until_LB_def by blast
qed

text \<open>\<^bold>\<open>A pair a timestamp newly qualifies was open.\<close>  A closed pair involves only settled,
  hence dated, time-points, so its interval test was already decided.\<close>

lemma until_pair_open_TS:
  assumes pin: "pinned_dn dn obs"
      and wfobs': "wf_obs_seq obs'"
      and nar: "\<And>p. fst (approximate_ts p obs) \<le> fst (approximate_ts p obs')
                    \<and> snd (approximate_ts p obs') \<le> snd (approximate_ts p obs)"
      and mj: "m \<le> j" and q': "tp_qualifies I obs' m j" and nq: "\<not> tp_qualifies I obs m j"
      and run: "\<forall>k\<in>{m..<j}. (a, k) \<in> A"
  shows "pair_open Temporal.Future I obs (set_of (dn 1)) (set_of (dn 2)) (holes (set_of (dn 1)) A a) j m"
proof -
  have nf': "\<not> tp_fails I obs' m j" by (rule tp_qualifies_not_fails[OF wfobs' q'])
  have nf: "\<not> tp_fails I obs m j" using nf' tp_fails_mono_obs[OF nar] by blast
  have ncl: "\<not> pair_closed Temporal.Future (set_of (dn 1)) (set_of (dn 2)) j m"
  proof
    assume cl: "pair_closed Temporal.Future (set_of (dn 1)) (set_of (dn 2)) j m"
    have pins: "\<forall>p \<in> set_of (dn 1) \<union> set_of (dn 2). pinned obs p" using pin unfolding pinned_dn_def .
    have cd: "pair_cand Temporal.Future I obs j m" using mj nf unfolding pair_cand_def by simp
    have "tp_qualifies I obs m j" using pair_closed_decided[OF pins cl cd] by simp
    thus False using nq by simp
  qed
  show ?thesis by (rule until_pair_open[OF mj nf run]) (use ncl in blast)
qed

text \<open>\<^bold>\<open>A dead arrival changes nothing.\<close>  Verdicts that let no new pair qualify leave every
  record as it is: the records speak only about qualifying pairs and about the verdicts they hold.\<close>

lemma wf_Sats_grow_noqual_fut:
  assumes wf: "wf_Sats Temporal.Future L proj I obs A B v sats"
      and subA: "A \<subseteq> A'" and subB: "B \<subseteq> B'"
      and newB: "\<And>j. (v, j) \<in> B' \<Longrightarrow> (v, j) \<notin> B \<Longrightarrow> \<not> L j"
      and nq: "\<And>j m. m \<le> j \<Longrightarrow> \<forall>k\<in>{m..<j}. (proj v, k) \<in> A' \<Longrightarrow> tp_qualifies I obs m j \<Longrightarrow>
                 \<forall>k\<in>{m..<j}. (proj v, k) \<in> A"
      and nqB: "\<And>j m. (v, j) \<in> B' \<Longrightarrow> (v, j) \<notin> B \<Longrightarrow> m \<le> j \<Longrightarrow> \<forall>k\<in>{m..<j}. (proj v, k) \<in> A \<Longrightarrow>
                 \<not> tp_qualifies I obs m j"
  shows "wf_Sats Temporal.Future L proj I obs A' B' v sats"
proof -
  note W = wf[unfolded wf_Sats_Future_def]
  have seqq: "(v, i, j) \<in> SEQ_fut proj A B" if s: "(v, i, j) \<in> SEQ_fut proj A' B'" and q: "tp_qualifies I obs i j" for i j
  proof -
    have ij: "i \<le> j" and bj: "(v, j) \<in> B'" and run: "\<forall>k\<in>{i..<j}. (proj v, k) \<in> A'"
      using s by (auto simp: SEQ_fut_def)
    have runA: "\<forall>k\<in>{i..<j}. (proj v, k) \<in> A" by (rule nq[OF ij run q])
    have "(v, j) \<in> B" using nqB[OF bj _ ij runA] q by blast
    thus ?thesis using ij runA by (simp add: SEQ_fut_def)
  qed
  have seqm: "SEQ_fut proj A B \<subseteq> SEQ_fut proj A' B'" using subA subB by (auto simp: SEQ_fut_def)
  have wfsat: "\<forall>s\<in>set (active sats). wf_Sat Temporal.Future proj I obs A' B' v s"
  proof
    fix s assume sa: "s \<in> set (active sats)"
    have ws: "wf_Sat Temporal.Future proj I obs A B v s" using W sa by blast
    have pre: "wf_Sat_pre Temporal.Future proj A' B' v s"
      using ws subA subB unfolding wf_Sat_Future_def wf_Sat_pre_Future_unfold by auto
    have "{lowest_out s .. highest_out s} =
        {i. \<exists>j. (v, i, j) \<in> SEQ_fut proj A B \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s \<and> tp_qualifies I obs i j}"
      using ws by (simp add: wf_Sat_Future_def)
    also have "\<dots> = {i. \<exists>j. (v, i, j) \<in> SEQ_fut proj A' B' \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s \<and> tp_qualifies I obs i j}"
      using seqq seqm by blast
    finally have outeq: "{lowest_out s .. highest_out s} =
        {i. \<exists>j. (v, i, j) \<in> SEQ_fut proj A' B' \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s \<and> tp_qualifies I obs i j}" .
    have rs0: "region_subsumes_fut proj I obs A v s" using ws by (simp add: wf_Sat_Future_def)
    have rs: "region_subsumes_fut proj I obs A' v s"
      unfolding region_subsumes_fut_def
    proof (intro allI impI)
      fix tp i
      assume h: "lowest_tp s \<le> tp \<and> tp \<le> highest_tp s \<and> i \<le> tp \<and> tp_qualifies I obs i tp
                 \<and> (\<forall>k\<in>{i ..< tp}. (proj v, k) \<in> A')"
      have "\<forall>k\<in>{i ..< tp}. (proj v, k) \<in> A" using nq h by blast
      thus "lowest_out s \<le> i \<and> i \<le> highest_out s" using rs0 h unfolding region_subsumes_fut_def by blast
    qed
    show "wf_Sat Temporal.Future proj I obs A' B' v s" using pre outeq rs by (simp add: wf_Sat_Future_def)
  qed
  have lveq: "((v, j) \<in> live_verdicts L B') = ((v, j) \<in> live_verdicts L B)" for j
    using newB subB by (auto simp: live_verdicts_def)
  have cond: "(\<exists>i'. (v, i', j) \<in> SEQ_fut proj A' (live_verdicts L B') \<and> tp_qualifies I obs i' j)
            = (\<exists>i'. (v, i', j) \<in> SEQ_fut proj A (live_verdicts L B) \<and> tp_qualifies I obs i' j)" for j
  proof
    assume "\<exists>i'. (v, i', j) \<in> SEQ_fut proj A' (live_verdicts L B') \<and> tp_qualifies I obs i' j"
    then obtain i' where s: "(v, i', j) \<in> SEQ_fut proj A' (live_verdicts L B')" and q: "tp_qualifies I obs i' j" by blast
    have ij: "i' \<le> j" and lj: "(v, j) \<in> live_verdicts L B'" and run: "\<forall>k\<in>{i'..<j}. (proj v, k) \<in> A'"
      using s by (auto simp: SEQ_fut_def)
    have "\<forall>k\<in>{i'..<j}. (proj v, k) \<in> A" by (rule nq[OF ij run q])
    thus "\<exists>i'. (v, i', j) \<in> SEQ_fut proj A (live_verdicts L B) \<and> tp_qualifies I obs i' j"
      using ij lj lveq q by (auto simp: SEQ_fut_def)
  next
    assume "\<exists>i'. (v, i', j) \<in> SEQ_fut proj A (live_verdicts L B) \<and> tp_qualifies I obs i' j"
    thus "\<exists>i'. (v, i', j) \<in> SEQ_fut proj A' (live_verdicts L B') \<and> tp_qualifies I obs i' j"
      using subA lveq by (auto simp: SEQ_fut_def)
  qed
  have seqcl: "\<forall>i j. (v, i, j) \<in> SEQ_fut proj A' (live_verdicts L B') \<longrightarrow>
    (if \<exists>i'. (v, i', j) \<in> SEQ_fut proj A' (live_verdicts L B') \<and> tp_qualifies I obs i' j
     then \<exists>s \<in> set (active sats). j \<in> {lowest_tp s..highest_tp s}
     else \<exists>s \<in> set (parked sats). beta_tp s = j)"
  proof (intro allI impI)
    fix i j assume "(v, i, j) \<in> SEQ_fut proj A' (live_verdicts L B')"
    hence "(v, j) \<in> live_verdicts L B" using lveq by (auto simp: SEQ_fut_def)
    hence jj: "(v, j, j) \<in> SEQ_fut proj A (live_verdicts L B)" by (simp add: SEQ_fut_def)
    have old: "if \<exists>i'. (v, i', j) \<in> SEQ_fut proj A (live_verdicts L B) \<and> tp_qualifies I obs i' j
       then \<exists>s \<in> set (active sats). j \<in> {lowest_tp s..highest_tp s}
       else \<exists>s \<in> set (parked sats). beta_tp s = j"
      using W jj by blast
    show "if \<exists>i'. (v, i', j) \<in> SEQ_fut proj A' (live_verdicts L B') \<and> tp_qualifies I obs i' j
       then \<exists>s \<in> set (active sats). j \<in> {lowest_tp s..highest_tp s}
       else \<exists>s \<in> set (parked sats). beta_tp s = j"
      unfolding cond by (rule old)
  qed
  have pr: "\<forall>s \<in> set (parked sats). \<forall>k \<in> {sequence s ..< beta_tp s}. (proj v, k) \<in> A'"
    using W subA by blast
  have pb: "\<forall>s \<in> set (parked sats). (v, beta_tp s) \<in> B'" using W subB by blast
  have ar: "\<forall>s \<in> set (active sats). \<forall>k \<in> {highest_out s ..< highest_tp s}. (proj v, k) \<in> A'"
    using W subA by blast
  show ?thesis unfolding wf_Sats_Future_def using W wfsat seqcl pr pb ar by blast
qed

lemma wf_temporal_gc_grow_noqual_fut:
  assumes wf: "wf_temporal_gc Temporal.Future LB LA A B \<alpha> \<beta> proj I obs attrs back_index sats_seqs"
      and subA: "A \<subseteq> A'" and subB: "B \<subseteq> B'"
      and newB: "\<And>b j. (b, j) \<in> B' \<Longrightarrow> (b, j) \<notin> B \<Longrightarrow> \<not> LB (proj b) j"
      and nq: "\<And>b j m. m \<le> j \<Longrightarrow> \<forall>k\<in>{m..<j}. (proj b, k) \<in> A' \<Longrightarrow> tp_qualifies I obs m j \<Longrightarrow>
                 \<forall>k\<in>{m..<j}. (proj b, k) \<in> A"
      and nqB: "\<And>b j m. (b, j) \<in> B' \<Longrightarrow> (b, j) \<notin> B \<Longrightarrow> m \<le> j \<Longrightarrow> \<forall>k\<in>{m..<j}. (proj b, k) \<in> A \<Longrightarrow>
                 \<not> tp_qualifies I obs m j"
      and pse: "\<And>a. {k. (a, k) \<in> A' \<and> LA a k} = {k. (a, k) \<in> A \<and> LA a k}"
  shows "wf_temporal_gc Temporal.Future LB LA A' B' \<alpha> \<beta> proj I obs attrs back_index sats_seqs"
proof -
  note W = wf[unfolded wf_temporal_gc_Future_unfold]
  have C: "\<forall>a b. case sats_seqs a of
      Some ((inner, pseq)) \<Rightarrow> distinct pseq \<and> (case inner b of
          Some (sats) \<Rightarrow> b \<in> fst ` B' \<and> wf_Sats Temporal.Future (LB a) proj I obs A' B' b sats
        | None \<Rightarrow> True)
        \<and> a \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> a back_index) = dom inner
        \<and> set pseq = {i. (a, i) \<in> A' \<and> LA a i}
      | None \<Rightarrow> a \<notin> fst ` set back_index \<and> {i. (a, i) \<in> A' \<and> LA a i} = {}"
  proof (intro allI)
    fix a b
    have PK: "case sats_seqs a of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner b of
        Some sats \<Rightarrow> b \<in> fst ` B \<and> a = proj b
                    \<and> wf_Sats Temporal.Future (LB a) proj I obs A B b sats
      | None \<Rightarrow> True) \<and> a \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> a back_index) = dom inner
        \<and> (set pseq = {i. (a, i) \<in> A \<and> LA a i})
    | None \<Rightarrow> a \<notin> fst ` set back_index \<and> {i. (a, i) \<in> A \<and> LA a i} = {}"
      using W by blast
    show "case sats_seqs a of
      Some ((inner, pseq)) \<Rightarrow> distinct pseq \<and> (case inner b of
          Some (sats) \<Rightarrow> b \<in> fst ` B' \<and> wf_Sats Temporal.Future (LB a) proj I obs A' B' b sats
        | None \<Rightarrow> True)
        \<and> a \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> a back_index) = dom inner
        \<and> set pseq = {i. (a, i) \<in> A' \<and> LA a i}
      | None \<Rightarrow> a \<notin> fst ` set back_index \<and> {i. (a, i) \<in> A' \<and> LA a i} = {}"
    proof (cases "sats_seqs a")
      case None thus ?thesis using PK pse[of a] by simp
    next
      case (Some ip)
      obtain inner pseq where ip: "sats_seqs a = Some (inner, pseq)" using Some by (cases ip) auto
      have pk: "distinct pseq \<and> (case inner b of
        Some sats \<Rightarrow> b \<in> fst ` B \<and> a = proj b \<and> wf_Sats Temporal.Future (LB a) proj I obs A B b sats
      | None \<Rightarrow> True) \<and> a \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> a back_index) = dom inner
        \<and> (set pseq = {i. (a, i) \<in> A \<and> LA a i})" using PK ip by simp
      have cell: "case inner b of
          Some (sats) \<Rightarrow> b \<in> fst ` B' \<and> wf_Sats Temporal.Future (LB a) proj I obs A' B' b sats
        | None \<Rightarrow> True"
      proof (cases "inner b")
        case None thus ?thesis by simp
      next
        case (Some sats)
        have bB: "b \<in> fst ` B" and ab: "a = proj b"
          and ws: "wf_Sats Temporal.Future (LB a) proj I obs A B b sats" using pk Some by auto
        have "wf_Sats Temporal.Future (LB a) proj I obs A' B' b sats"
        proof (rule wf_Sats_grow_noqual_fut[OF ws subA subB])
          show "\<And>j. (b, j) \<in> B' \<Longrightarrow> (b, j) \<notin> B \<Longrightarrow> \<not> LB a j" using newB ab by blast
          show "\<And>j m. m \<le> j \<Longrightarrow> \<forall>k\<in>{m..<j}. (proj b, k) \<in> A' \<Longrightarrow> tp_qualifies I obs m j \<Longrightarrow>
                 \<forall>k\<in>{m..<j}. (proj b, k) \<in> A" by (rule nq)
          show "\<And>j m. (b, j) \<in> B' \<Longrightarrow> (b, j) \<notin> B \<Longrightarrow> m \<le> j \<Longrightarrow> \<forall>k\<in>{m..<j}. (proj b, k) \<in> A \<Longrightarrow>
                 \<not> tp_qualifies I obs m j" by (rule nqB)
        qed
        thus ?thesis using Some bB subB by auto
      qed
      show ?thesis using ip pk cell pse[of a] by simp
    qed
  qed
  have G: "\<forall>b j. (b, j) \<in> B' \<and> LB (proj b) j \<longrightarrow>
     (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats)"
    using W newB by blast
  show ?thesis unfolding wf_temporal_gc_def using W C G by blast
qed

lemma sats_cover_grow_alpha_fut:
  assumes sm: "sats_cover_fut proj A I obs OP ss"
      and wfobs: "wf_obs_seq obs"
      and opnf: "\<And>a j i. OP a j i \<Longrightarrow> i \<le> j \<and> \<not> tp_fails I obs i j"
      and nq: "\<And>b j m. m \<le> j \<Longrightarrow> \<not> tp_fails I obs m j \<Longrightarrow> \<forall>k\<in>{m..<j}. (proj b, k) \<in> A' \<Longrightarrow>
                 \<forall>k\<in>{m..<j}. (proj b, k) \<in> A"
  shows "sats_cover_fut proj A' I obs OP ss"
  unfolding sats_cover_fut_def
proof (intro allI impI conjI)
  fix a inner pseq b sats
  assume a: "ss a = Some (inner, pseq)" and b: "inner b = Some sats"
  have sc: "sats_covered_fut proj A (OP a) b sats" and pn: "parked_nq_fut proj A I obs b sats"
    using sm a b unfolding sats_cover_fut_def by blast+
  have bk: "\<forall>k \<in> {i ..< j}. (proj b, k) \<in> A"
    if "OP a j i" and "\<forall>k \<in> {i ..< j}. (proj b, k) \<in> A'" for j i
    using opnf[OF that(1)] nq that(2) by blast
  show "sats_covered_fut proj A' (OP a) b sats"
    using sc covers_fut_grow[where OP="OP a" and A=A and A'=A' and proj=proj and v=b] bk
    unfolding sats_covered_fut_def by blast
  show "parked_nq_fut proj A' I obs b sats"
    unfolding parked_nq_fut_def
  proof (intro ballI conjI allI impI notI)
    fix s assume s: "s \<in> set (parked sats)"
    show "sequence s \<le> beta_tp s" using pn s unfolding parked_nq_fut_def by blast
    fix q assume qb: "q \<le> beta_tp s" and run: "\<forall>k\<in>{q..<beta_tp s}. (proj b, k) \<in> A'"
      and tq: "tp_qualifies I obs q (beta_tp s)"
    have nf: "\<not> tp_fails I obs q (beta_tp s)" by (rule tp_qualifies_not_fails[OF wfobs tq])
    have "\<forall>k\<in>{q..<beta_tp s}. (proj b, k) \<in> A" using nq[OF qb nf] run by auto
    thus False using pn s qb tq unfolding parked_nq_fut_def by blast
  qed
qed

lemma until_OP_insert_alpha:
  "\<not> covered (dn 1) i \<Longrightarrow> until_OP I dn obs (insert (v, i) A) = until_OP I dn obs A"
  unfolding until_OP_def covered_def by (simp add: holes_insert_unsettled)

lemma until_OP_mono:
  assumes nar: "\<And>p. fst (approximate_ts p obs) \<le> fst (approximate_ts p obs')
                    \<and> snd (approximate_ts p obs') \<le> snd (approximate_ts p obs)"
      and s1: "set_of (dn 1) \<subseteq> set_of (dn' 1)" and s2: "set_of (dn 2) \<subseteq> set_of (dn' 2)"
      and op: "until_OP I dn' obs' A a j i"
  shows "until_OP I dn obs A a j i"
proof -
  have hs: "holes (set_of (dn 1)) A a \<subseteq> holes (set_of (dn' 1)) A a" using s1 by (auto simp: holes_def)
  show ?thesis using pair_open_mono[OF nar s1 s2 hs] op unfolding until_OP_def by blast
qed

lemma until_OP_cand: "until_OP I dn obs A a j i \<Longrightarrow> i \<le> j \<and> \<not> tp_fails I obs i j"
  unfolding until_OP_def pair_open_def pair_cand_def by simp

lemma until_OP_LA: "until_OP I dn obs A a j q \<Longrightarrow> \<forall>k. q \<le> k \<and> k < j \<longrightarrow> until_LA I dn obs A a k"
  unfolding until_OP_def by (rule until_open_LA)

lemma until_dead_alpha:
  assumes wf: "wf_temporal_gc Temporal.Future (until_LB I dn obs A) (until_LA I dn obs A) A B \<alpha> \<beta> proj I obs attrs back_index sats_seqs"
      and sm: "until_cover proj I dn obs A sats_seqs"
      and nc: "\<not> covered (dn 1) i"
      and dead: "\<not> until_LA I dn obs A v i"
      and wfobs: "wf_obs_seq obs"
  shows "wf_temporal_gc Temporal.Future (until_LB I dn obs A) (until_LA I dn obs A) (insert (v, i) A) B \<alpha> \<beta> proj I obs attrs back_index sats_seqs"
    and "until_cover proj I dn obs (insert (v, i) A) sats_seqs"
proof -
  have nqf: "\<forall>k\<in>{m..<j}. (proj b, k) \<in> A"
    if mj: "m \<le> j" and nf: "\<not> tp_fails I obs m j" and run: "\<forall>k\<in>{m..<j}. (proj b, k) \<in> insert (v, i) A" for b j m
  proof (rule ccontr)
    assume "\<not> (\<forall>k\<in>{m..<j}. (proj b, k) \<in> A)"
    then obtain k where kr: "k \<in> {m..<j}" and kn: "(proj b, k) \<notin> A" by blast
    have ki: "proj b = v \<and> k = i" using run kr kn by blast
    have op: "pair_open Temporal.Future I obs (set_of (dn 1)) (set_of (dn 2)) (holes (set_of (dn 1)) (insert (v, i) A) v) j m"
      by (rule until_pair_open[OF mj nf]) (use run ki kr nc in auto)
    have "until_LA I dn obs (insert (v, i) A) v i" using until_open_LA[OF op] ki kr by auto
    thus False using dead until_live_insert_alpha(1)[where I=I and obs=obs and v=v and A=A and dn=dn and i=i, OF nc] by simp
  qed
  show "wf_temporal_gc Temporal.Future (until_LB I dn obs A) (until_LA I dn obs A) (insert (v, i) A) B \<alpha> \<beta> proj I obs attrs back_index sats_seqs"
  proof (rule wf_temporal_gc_grow_noqual_fut[OF wf])
    show "A \<subseteq> insert (v, i) A" by blast
    show "B \<subseteq> B" by blast
    show "\<And>b j. (b, j) \<in> B \<Longrightarrow> (b, j) \<notin> B \<Longrightarrow> \<not> until_LB I dn obs A (proj b) j" by blast
    show "\<And>b j m. m \<le> j \<Longrightarrow> \<forall>k\<in>{m..<j}. (proj b, k) \<in> insert (v, i) A \<Longrightarrow> tp_qualifies I obs m j \<Longrightarrow>
                 \<forall>k\<in>{m..<j}. (proj b, k) \<in> A"
      using nqf tp_qualifies_not_fails[OF wfobs] by blast
    show "\<And>b j m. (b, j) \<in> B \<Longrightarrow> (b, j) \<notin> B \<Longrightarrow> m \<le> j \<Longrightarrow> \<forall>k\<in>{m..<j}. (proj b, k) \<in> A \<Longrightarrow>
                 \<not> tp_qualifies I obs m j" by blast
    show "\<And>a. {k. (a, k) \<in> insert (v, i) A \<and> until_LA I dn obs A a k} = {k. (a, k) \<in> A \<and> until_LA I dn obs A a k}"
      using dead by auto
  qed
  show "until_cover proj I dn obs (insert (v, i) A) sats_seqs"
    unfolding until_cover_def until_OP_insert_alpha[where dn=dn and i=i and I=I and obs=obs and v=v and A=A, OF nc]
    by (rule sats_cover_grow_alpha_fut[OF sm[unfolded until_cover_def] wfobs]) (erule until_OP_cand, rule nqf)
qed

lemma until_dead_beta:
  assumes wf: "wf_temporal_gc Temporal.Future (until_LB I dn obs A) LA A B \<alpha> \<beta> proj I obs attrs back_index sats_seqs"
      and nc: "\<not> covered (dn 2) i"
      and dead: "\<not> until_LB I dn obs A (proj v) i"
      and wfobs: "wf_obs_seq obs"
  shows "wf_temporal_gc Temporal.Future (until_LB I dn obs A) LA A (insert (v, i) B) \<alpha> \<beta> proj I obs attrs back_index sats_seqs"
proof (rule wf_temporal_gc_grow_noqual_fut[OF wf])
  show "A \<subseteq> A" by blast
  show "B \<subseteq> insert (v, i) B" by blast
  show "\<And>b j. (b, j) \<in> insert (v, i) B \<Longrightarrow> (b, j) \<notin> B \<Longrightarrow> \<not> until_LB I dn obs A (proj b) j" using dead by blast
  show "\<And>b j m. m \<le> j \<Longrightarrow> \<forall>k\<in>{m..<j}. (proj b, k) \<in> A \<Longrightarrow> tp_qualifies I obs m j \<Longrightarrow>
                 \<forall>k\<in>{m..<j}. (proj b, k) \<in> A" by blast
  show "\<not> tp_qualifies I obs m j"
    if bj: "(b, j) \<in> insert (v, i) B" and nb: "(b, j) \<notin> B" and mj: "m \<le> j"
      and run: "\<forall>k\<in>{m..<j}. (proj b, k) \<in> A" for b j m
  proof
    assume q: "tp_qualifies I obs m j"
    have bv: "b = v" and ji: "j = i" using bj nb by auto
    have op: "pair_open Temporal.Future I obs (set_of (dn 1)) (set_of (dn 2)) (holes (set_of (dn 1)) A (proj v)) j m"
      by (rule until_pair_open[OF mj tp_qualifies_not_fails[OF wfobs q]]) (use run bv ji nc in auto)
    show False using until_open_LB[OF op] dead ji by simp
  qed
  show "\<And>a. {k. (a, k) \<in> A \<and> LA a k} = {k. (a, k) \<in> A \<and> LA a k}" by simp
qed

text \<open>\<^bold>\<open>The obligations of the events, discharged.\<close>  Each says that some verdict is live, and
  each holds because a new pair passes through the event, so it is open.\<close>

lemma run_through_new_fut:
  fixes j m i :: tp
  assumes "\<forall>k\<in>{m..<j}. (a, k) \<in> insert (v, i) A" and "\<not> (\<forall>k\<in>{m..<j}. (a, k) \<in> A)"
  shows "a = v \<and> i \<in> {m..<j}"
proof -
  from assms(2) obtain k where kr: "k \<in> {m..<j}" and kn: "(a, k) \<notin> A" by blast
  have "(a, k) = (v, i)" using assms(1) kr kn by blast
  thus ?thesis using kr by auto
qed

lemma until_open_new_alpha:
  assumes nc: "\<not> covered (dn 1) i"
      and mj: "m \<le> j" and nf: "\<not> tp_fails I obs m j"
      and run': "\<forall>k\<in>{m..<j}. (a, k) \<in> insert (v, i) A" and nrun: "\<not> (\<forall>k\<in>{m..<j}. (a, k) \<in> A)"
  shows "a = v \<and> pair_open Temporal.Future I obs (set_of (dn 1)) (set_of (dn 2)) (holes (set_of (dn 1)) A v) j m"
proof -
  have av: "a = v" and ii: "i \<in> {m..<j}" using run_through_new_fut[OF run' nrun] by blast+
  have "pair_open Temporal.Future I obs (set_of (dn 1)) (set_of (dn 2)) (holes (set_of (dn 1)) (insert (v, i) A) v) j m"
    by (rule until_pair_open[OF mj nf]) (use run' av ii nc in auto)
  thus ?thesis using av nc by (simp add: holes_insert_unsettled covered_def)
qed

lemma until_alpha_newlive:
  assumes nc: "\<not> covered (dn 1) i"
  shows "\<And>b q tp. proj b = v \<Longrightarrow> q \<le> tp \<Longrightarrow> \<not> tp_fails I obs q tp \<Longrightarrow>
           (\<forall>k\<in>{q..<tp}. (proj b,k) \<in> insert (v, i) A) \<Longrightarrow> \<not> (\<forall>k\<in>{q..<tp}. (proj b,k) \<in> A) \<Longrightarrow>
           \<forall>k. q \<le> k \<and> k < tp \<longrightarrow> until_LA I dn obs A v k"
proof -
  fix b q tp assume pb: "proj b = v" and qt: "q \<le> tp" and nf: "\<not> tp_fails I obs q tp"
    and run': "\<forall>k\<in>{q..<tp}. (proj b,k) \<in> insert (v, i) A" and nrun: "\<not> (\<forall>k\<in>{q..<tp}. (proj b,k) \<in> A)"
  have "pair_open Temporal.Future I obs (set_of (dn 1)) (set_of (dn 2)) (holes (set_of (dn 1)) A v) tp q"
    using until_open_new_alpha[where dn=dn, OF nc qt nf run' nrun] by blast
  thus "\<forall>k. q \<le> k \<and> k < tp \<longrightarrow> until_LA I dn obs A v k" by (rule until_open_LA)
qed

lemma until_alpha_newwit:
  assumes nc: "\<not> covered (dn 1) i" and wfobs: "wf_obs_seq obs"
  shows "\<And>b j m. proj b = v \<Longrightarrow> (b, m, j) \<in> SEQ_fut proj (insert (v, i) A) B \<Longrightarrow> tp_qualifies I obs m j \<Longrightarrow>
           (b, m, j) \<notin> SEQ_fut proj A B \<Longrightarrow> until_LB I dn obs A v j"
proof -
  fix b j m assume pb: "proj b = v" and s': "(b, m, j) \<in> SEQ_fut proj (insert (v, i) A) B"
    and q: "tp_qualifies I obs m j" and ns: "(b, m, j) \<notin> SEQ_fut proj A B"
  have mj: "m \<le> j" and run': "\<forall>k\<in>{m..<j}. (proj b, k) \<in> insert (v, i) A" and bj: "(b, j) \<in> B"
    using s' by (auto simp: SEQ_fut_def)
  have nrun: "\<not> (\<forall>k\<in>{m..<j}. (proj b, k) \<in> A)" using ns mj bj by (auto simp: SEQ_fut_def)
  have "pair_open Temporal.Future I obs (set_of (dn 1)) (set_of (dn 2)) (holes (set_of (dn 1)) A v) j m"
    using until_open_new_alpha[where dn=dn, OF nc mj tp_qualifies_not_fails[OF wfobs q] run' nrun] by blast
  thus "until_LB I dn obs A v j" by (rule until_open_LB)
qed

lemma until_alpha_dedup:
  assumes nc: "\<not> covered (dn 1) i" and wfobs: "wf_obs_seq obs"
  shows "\<And>b j m a. proj b = v \<Longrightarrow> (b, m, j) \<in> SEQ_fut proj A B \<Longrightarrow> tp_qualifies I obs m j \<Longrightarrow>
           (b, m, a) \<in> SEQ_fut proj (insert (v, i) A) B \<Longrightarrow> tp_qualifies I obs m a \<Longrightarrow>
           (b, m, a) \<notin> SEQ_fut proj A B \<Longrightarrow> until_LB I dn obs A v j"
proof -
  fix b j m a assume pb: "proj b = v" and sj: "(b, m, j) \<in> SEQ_fut proj A B" and qj: "tp_qualifies I obs m j"
    and sa: "(b, m, a) \<in> SEQ_fut proj (insert (v, i) A) B" and qa: "tp_qualifies I obs m a"
    and ns: "(b, m, a) \<notin> SEQ_fut proj A B"
  have ma: "m \<le> a" and run': "\<forall>k\<in>{m..<a}. (proj b, k) \<in> insert (v, i) A" and ba: "(b, a) \<in> B"
    using sa by (auto simp: SEQ_fut_def)
  have nrun: "\<not> (\<forall>k\<in>{m..<a}. (proj b, k) \<in> A)" using ns ma ba by (auto simp: SEQ_fut_def)
  have op: "pair_open Temporal.Future I obs (set_of (dn 1)) (set_of (dn 2)) (holes (set_of (dn 1)) A v) a m"
    using until_open_new_alpha[where dn=dn, OF nc ma tp_qualifies_not_fails[OF wfobs qa] run' nrun] by blast
  have mj: "m \<le> j" using sj by (auto simp: SEQ_fut_def)
  show "until_LB I dn obs A v j" by (rule until_dedup_LB[OF op mj tp_qualifies_not_fails[OF wfobs qj]])
qed

lemma until_beta_open:
  assumes nc: "\<not> covered (dn 2) i"
      and qi: "q \<le> i" and nf: "\<not> tp_fails I obs q i" and run: "\<forall>k. q \<le> k \<and> k < i \<longrightarrow> (a, k) \<in> A"
  shows "pair_open Temporal.Future I obs (set_of (dn 1)) (set_of (dn 2)) (holes (set_of (dn 1)) A a) i q"
  by (rule until_pair_open[OF qi nf]) (use run nc in auto)

lemma until_beta_reachc:
  assumes nc: "\<not> covered (dn 2) i"
  shows "\<And>q. q \<le> i \<Longrightarrow> \<not> tp_fails I obs q i \<Longrightarrow> \<forall>k. q \<le> k \<and> k < i \<longrightarrow> (proj v, k) \<in> A \<Longrightarrow>
           \<forall>k. q \<le> k \<and> k < i \<longrightarrow> until_LA I dn obs A (proj v) k"
proof -
  fix q assume qi: "q \<le> i" and nf: "\<not> tp_fails I obs q i" and run: "\<forall>k. q \<le> k \<and> k < i \<longrightarrow> (proj v, k) \<in> A"
  show "\<forall>k. q \<le> k \<and> k < i \<longrightarrow> until_LA I dn obs A (proj v) k"
    by (rule until_open_LA[OF until_beta_open[where dn=dn, OF nc qi nf run]])
qed

lemma until_beta_reach:
  assumes nc: "\<not> covered (dn 2) i" and wfobs: "wf_obs_seq obs"
  shows "\<And>q. q \<le> i \<Longrightarrow> tp_qualifies I obs q i \<Longrightarrow> \<forall>k. q \<le> k \<and> k < i \<longrightarrow> (proj v, k) \<in> A \<Longrightarrow>
           \<forall>k. q \<le> k \<and> k < i \<longrightarrow> until_LA I dn obs A (proj v) k"
proof -
  fix q assume qi: "q \<le> i" and q: "tp_qualifies I obs q i" and run: "\<forall>k. q \<le> k \<and> k < i \<longrightarrow> (proj v, k) \<in> A"
  show "\<forall>k. q \<le> k \<and> k < i \<longrightarrow> until_LA I dn obs A (proj v) k"
    by (rule until_beta_reachc[where dn=dn and proj=proj and v=v, OF nc qi tp_qualifies_not_fails[OF wfobs q] run])
qed

lemma until_beta_dedup:
  assumes nc: "\<not> covered (dn 2) i" and wfobs: "wf_obs_seq obs"
  shows "\<And>j m. (v, m, j) \<in> SEQ_fut proj A B \<Longrightarrow> tp_qualifies I obs m j \<Longrightarrow>
           (v, m, i) \<in> SEQ_fut proj A (insert (v, i) B) \<Longrightarrow> tp_qualifies I obs m i \<Longrightarrow> until_LB I dn obs A (proj v) j"
proof -
  fix j m assume sj: "(v, m, j) \<in> SEQ_fut proj A B" and qj: "tp_qualifies I obs m j"
    and si: "(v, m, i) \<in> SEQ_fut proj A (insert (v, i) B)" and qi: "tp_qualifies I obs m i"
  have mi: "m \<le> i" and run: "\<forall>k. m \<le> k \<and> k < i \<longrightarrow> (proj v, k) \<in> A" using si by (auto simp: SEQ_fut_def)
  have op: "pair_open Temporal.Future I obs (set_of (dn 1)) (set_of (dn 2)) (holes (set_of (dn 1)) A (proj v)) i m"
    by (rule until_beta_open[where dn=dn, OF nc mi tp_qualifies_not_fails[OF wfobs qi] run])
  have mj: "m \<le> j" using sj by (auto simp: SEQ_fut_def)
  show "until_LB I dn obs A (proj v) j" by (rule until_dedup_LB[OF op mj tp_qualifies_not_fails[OF wfobs qj]])
qed

text \<open>\<^bold>\<open>A timestamp releases no verdict beyond a record's region.\<close>  Such a pair would be
  open, and the cover puts every open pair inside the region.\<close>

lemma until_ts_afroz:
  assumes wf: "wf_temporal_gc Temporal.Future (until_LB I dn obs A) LA A B \<alpha> \<beta> proj I obs attrs back_index sats_seqs"
      and sm: "until_cover proj I dn obs A sats_seqs"
      and pin: "pinned_dn dn obs"
      and wfobs': "wf_obs_seq obs'"
      and nar: "\<And>p. fst (approximate_ts p obs) \<le> fst (approximate_ts p obs')
                    \<and> snd (approximate_ts p obs') \<le> snd (approximate_ts p obs)"
  shows "\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow>
           (\<forall>s\<in>set (active sats). ts_frozen_fut proj I obs obs' A \<beta>_key s)"
proof (intro allI impI ballI)
  fix a inner pseq b sats s
  assume sq: "sats_seqs a = Some (inner, pseq)" and ib: "inner b = Some sats" and s: "s \<in> set (active sats)"
  from wf[unfolded wf_temporal_gc_Future_unfold] have PK: "case sats_seqs a of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner b of
        Some sats \<Rightarrow> b \<in> fst ` B \<and> a = proj b
                    \<and> wf_Sats Temporal.Future (until_LB I dn obs A a) proj I obs A B b sats
      | None \<Rightarrow> True) \<and> a \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> a back_index) = dom inner
        \<and> (set pseq = {i. (a, i) \<in> A \<and> LA a i})
    | None \<Rightarrow> a \<notin> fst ` set back_index \<and> {i. (a, i) \<in> A \<and> LA a i} = {}"
    by blast
  have ab: "a = proj b"
    and wfs: "wf_Sats Temporal.Future (until_LB I dn obs A a) proj I obs A B b sats"
    using PK sq ib by auto
  have ws: "wf_Sat Temporal.Future proj I obs A B b s" using wfs s by (simp add: wf_Sats_Future_def)
  have sl: "seq s \<le> lowest_tp s" using ws by (simp add: wf_Sat_Future_def wf_Sat_pre_Future_unfold)
  have cv: "covers_fut proj A (until_OP I dn obs A a) b (lowest_tp s) (seq s)"
    using sm sq ib s unfolding until_cover_def sats_cover_fut_def sats_covered_fut_def by blast
  show "ts_frozen_fut proj I obs obs' A b s"
    unfolding ts_frozen_fut_def
  proof (intro allI impI)
    fix j q
    assume lj: "lowest_tp s \<le> j" and jh: "j \<le> highest_tp s" and qs: "q < seq s"
      and run: "\<forall>k\<in>{q..<j}. (proj b, k) \<in> A" and q': "tp_qualifies I obs' q j"
    show "tp_qualifies I obs q j"
    proof (rule ccontr)
      assume nq: "\<not> tp_qualifies I obs q j"
      have ql: "q \<le> lowest_tp s" using qs sl by linarith
      have qj: "q \<le> j" using ql lj by linarith
      have op: "until_OP I dn obs A a j q"
        unfolding until_OP_def ab by (rule until_pair_open_TS[OF pin wfobs' nar qj q' nq run])
      have "seq s \<le> q" using cv lj ql run op unfolding covers_fut_def by blast
      thus False using qs by linarith
    qed
  qed
qed

text \<open>And a parked record has no qualifying verdict, while a verdict that a timestamp newly
  qualifies comes from an open pair, which the cover puts inside its region.\<close>

lemma until_ts_pts:
  assumes sm: "until_cover proj I dn obs A sats_seqs"
      and wf: "wf_temporal_gc Temporal.Future (until_LB I dn obs A) LA A B \<alpha> \<beta> proj I obs attrs back_index sats_seqs"
      and pin: "pinned_dn dn obs"
      and wfobs': "wf_obs_seq obs'"
      and nar: "\<And>p. fst (approximate_ts p obs) \<le> fst (approximate_ts p obs')
                    \<and> snd (approximate_ts p obs') \<le> snd (approximate_ts p obs)"
  shows "\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow>
           parked_ts_bound_fut proj A I obs' \<beta>_key sats"
proof (intro allI impI)
  fix a inner pseq b sats
  assume sq: "sats_seqs a = Some (inner, pseq)" and ib: "inner b = Some sats"
  have ab: "a = proj b"
    using wf[unfolded wf_temporal_gc_Future_unfold] sq ib by (auto dest!: spec[of _ a] spec[of _ b] split: option.splits)
  have sc: "sats_covered_fut proj A (until_OP I dn obs A a) b sats" and pn: "parked_nq_fut proj A I obs b sats"
    using sm sq ib unfolding until_cover_def sats_cover_fut_def by blast+
  show "parked_ts_bound_fut proj A I obs' b sats"
    unfolding parked_ts_bound_fut_def
  proof (intro ballI conjI allI impI)
    fix s assume s: "s \<in> set (parked sats)"
    show Sb: "sequence s \<le> beta_tp s" using pn s unfolding parked_nq_fut_def by blast
    fix q assume qb: "q \<le> beta_tp s" and run: "\<forall>k \<in> {q ..< beta_tp s}. (proj b, k) \<in> A"
      and q': "tp_qualifies I obs' q (beta_tp s)"
    have nq: "\<not> tp_qualifies I obs q (beta_tp s)" using pn s qb run unfolding parked_nq_fut_def by blast
    have op: "until_OP I dn obs A a (beta_tp s) q"
      unfolding until_OP_def ab by (rule until_pair_open_TS[OF pin wfobs' nar qb q' nq run])
    have cv: "covers_fut proj A (until_OP I dn obs A a) b (beta_tp s) (sequence s)"
      using sc s unfolding sats_covered_fut_def by blast
    show "sequence s \<le> q" using cv qb run op unfolding covers_fut_def by blast
  qed
qed

lemma until_ts_newts:
  assumes pin: "pinned_dn dn obs" and wfobs': "wf_obs_seq obs'"
      and nar: "\<And>p. fst (approximate_ts p obs) \<le> fst (approximate_ts p obs')
                    \<and> snd (approximate_ts p obs') \<le> snd (approximate_ts p obs)"
  shows "\<And>b j m. (b, m, j) \<in> SEQ_fut proj A B \<Longrightarrow> tp_qualifies I obs' m j \<Longrightarrow>
           \<not> tp_qualifies I obs m j \<Longrightarrow> until_LB I dn obs A (proj b) j"
proof -
  fix b j m assume s: "(b, m, j) \<in> SEQ_fut proj A B" and q': "tp_qualifies I obs' m j" and nq: "\<not> tp_qualifies I obs m j"
  have mj: "m \<le> j" and run: "\<forall>k\<in>{m..<j}. (proj b, k) \<in> A" using s by (auto simp: SEQ_fut_def)
  show "until_LB I dn obs A (proj b) j"
    by (rule until_open_LB[OF until_pair_open_TS[OF pin wfobs' nar mj q' nq run]])
qed

lemma until_ts_dedup:
  assumes pin: "pinned_dn dn obs" and wfobs': "wf_obs_seq obs'" and wfobs: "wf_obs_seq obs"
      and nar: "\<And>p. fst (approximate_ts p obs) \<le> fst (approximate_ts p obs')
                    \<and> snd (approximate_ts p obs') \<le> snd (approximate_ts p obs)"
  shows "\<And>b j m a. (b, m, j) \<in> SEQ_fut proj A B \<Longrightarrow> tp_qualifies I obs m j \<Longrightarrow>
           (b, m, a) \<in> SEQ_fut proj A B \<Longrightarrow> tp_qualifies I obs' m a \<Longrightarrow>
           \<not> tp_qualifies I obs m a \<Longrightarrow> until_LB I dn obs A (proj b) j"
proof -
  fix b j m a assume sj: "(b, m, j) \<in> SEQ_fut proj A B" and qj: "tp_qualifies I obs m j"
    and sa: "(b, m, a) \<in> SEQ_fut proj A B" and qa': "tp_qualifies I obs' m a" and nqa: "\<not> tp_qualifies I obs m a"
  have ma: "m \<le> a" and run: "\<forall>k\<in>{m..<a}. (proj b, k) \<in> A" using sa by (auto simp: SEQ_fut_def)
  have op: "pair_open Temporal.Future I obs (set_of (dn 1)) (set_of (dn 2)) (holes (set_of (dn 1)) A (proj b)) a m"
    by (rule until_pair_open_TS[OF pin wfobs' nar ma qa' nqa run])
  have mj: "m \<le> j" using sj by (auto simp: SEQ_fut_def)
  show "until_LB I dn obs A (proj b) j" by (rule until_dedup_LB[OF op mj tp_qualifies_not_fails[OF wfobs qj]])
qed

section \<open>The operator\<close>

text \<open>The state is the prefix operator's, with the watermark map replaced by the completed-set
  map: the projection \<open>proj\<close> from beta-tuples to alpha-keys, the interval, the observation
  sequence, the attribute lists, the back-index from alpha-keys to the beta-tuples that mention
  them, and the satisfaction mapping itself.\<close>

primcorec until_op ::
  "(2 \<Rightarrow> tpset) \<Rightarrow> ('a list \<Rightarrow> 'a list) \<Rightarrow> \<I> \<Rightarrow> obs_seq \<Rightarrow> (2 \<Rightarrow> nat list) \<Rightarrow>
   ('a list \<times> 'a list list) list \<Rightarrow> 'a \<alpha>_\<beta>_mapping \<Rightarrow> 'a binary_op" where
  "until_op dn proj I obs attrs back_index sats = Op (\<lambda>ev. case ev of
     Val k i v \<Rightarrow>
       (if k = 1
        then (if op_LA_fut I dn obs sats v i
              then (let bi = back_index_add_\<alpha> v back_index;
                        (sats', out) = insert_alpha Temporal.Future v i obs I bi sats
                    in (List.maps (\<lambda>(w, is). map (\<lambda>j. oVal j
                            (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)) is) out,
                        until_op dn proj I obs attrs bi sats'))
              else ([], until_op dn proj I obs attrs back_index sats))
        else (if op_LB_fut I dn obs sats (proj v) i
              then (let ak = proj v;
                        bi = back_index_add_\<beta> ak v back_index;
                        (sats', out) = insert_beta Temporal.Future ak v i I obs sats
                    in (map (\<lambda>j. oVal j
                            (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) out,
                        until_op dn proj I obs attrs bi sats'))
              else ([], until_op dn proj I obs attrs back_index sats)))
   | TS i t \<Rightarrow>
       (let obs' = insert_into_obsseq i t obs;
            (sats', out) = insert_time Temporal.Future i obs' I back_index sats;
            (bi', sats'') = clean_up_temporal (op_LB_fut I dn obs' sats') (op_LA_fut I dn obs' sats') back_index sats'
        in (List.maps (\<lambda>(w, is). map (\<lambda>j. oVal j
                (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)) is) out
              @ settle (newly_until dn obs dn obs' I),
            until_op dn proj I obs' attrs bi' sats''))
   | Stl k c \<Rightarrow>
       (let dn' = dn(k := tps_insert c (dn k));
            (bi', sats') = clean_up_temporal (op_LB_fut I dn' obs sats) (op_LA_fut I dn' obs sats) back_index sats
        in (settle (newly_until dn obs dn' obs I),
            until_op dn' proj I obs attrs bi' sats')))"

section \<open>Step equations\<close>

text \<open>Named so that later proofs never unfold the \<open>primcorec\<close> body.  \<^bold>\<open>Two
  branches emit a completion claim, and exactly two\<close>, the same two as for
  \<^const>\<open>Since\<close> and for the same reason.  On the timestamp the verdicts come FIRST and the
  claim last: one timestamp can both release a verdict at a time-point and complete it.

  The two branches that move \<open>dn\<close> or \<open>obs\<close> are the ones that can kill stored verdicts, and they
  collect after the step.  A \<^const>\<open>Val\<close> kills nothing; it stores the arriving verdict only if
  it is live.\<close>

lemma until_op_Stl:
  "step (until_op dn proj I obs attrs back_index sats) (Stl k c) =
     (settle (newly_until dn obs (dn(k := tps_insert c (dn k))) obs I),
      let dn' = dn(k := tps_insert c (dn k));
          (bi', sats') = clean_up_temporal (op_LB_fut I dn' obs sats) (op_LA_fut I dn' obs sats) back_index sats
      in until_op dn' proj I obs attrs bi' sats')"
  by (simp add: Let_def split_beta)

lemma until_op_TS:
  "step (until_op dn proj I obs attrs back_index sats) (TS i t) =
     (let obs' = insert_into_obsseq i t obs;
          (sats', out) = insert_time Temporal.Future i obs' I back_index sats;
          (bi', sats'') = clean_up_temporal (op_LB_fut I dn obs' sats') (op_LA_fut I dn obs' sats') back_index sats'
      in (List.maps (\<lambda>(w, is). map (\<lambda>j. oVal j
              (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)) is) out
            @ settle (newly_until dn obs dn obs' I),
          until_op dn proj I obs' attrs bi' sats''))"
  by (simp add: Let_def split_beta)

section \<open>The invariant\<close>

text \<open>\<^bold>\<open>The shared invariant at the closed-pair liveness.\<close>
  \<^const>\<open>wf_temporal_gc\<close> (TemporalCommon.thy) is parametric in the two liveness predicates and
  takes no channel map at all.  Instantiating it with \<^const>\<open>until_LB\<close> and \<^const>\<open>until_LA\<close>
  says that the state is exactly the live part of the children's verdicts, live in the sense of
  the completed sets of the two children.

  On top of it sit the range-specific conjuncts: the two channel couplings that tie the completed
  sets to the children's specifications, and the observation-sequence coupling.\<close>

definition wf_until ::
  "(Formula.name \<times> event_data list) rtrace \<Rightarrow> tra \<Rightarrow> tra \<Rightarrow> (2 \<Rightarrow> tpset) \<Rightarrow>
   (event_data list \<Rightarrow> event_data list) \<Rightarrow> \<I> \<Rightarrow> obs_seq \<Rightarrow> (2 \<Rightarrow> nat list) \<Rightarrow>
   (event_data list \<times> event_data list list) list \<Rightarrow> event_data \<alpha>_\<beta>_mapping \<Rightarrow> bool" where
  "wf_until \<pi> \<alpha> \<beta> dn proj I obs attrs back_index sats \<longleftrightarrow>
     wf_temporal_gc Temporal.Future (until_LB I dn obs (oooverdicts \<pi> \<alpha>)) (until_LA I dn obs (oooverdicts \<pi> \<alpha>))
                (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>) \<alpha> \<beta>
                proj I obs attrs back_index sats \<and>
     wf_temporal_shape \<pi> \<alpha> \<beta> dn obs \<and>
     until_cover proj I dn obs (oooverdicts \<pi> \<alpha>) sats"

lemma wf_untilD_core:
  "wf_until \<pi> \<alpha> \<beta> dn proj I obs attrs back_index sats \<Longrightarrow>
   wf_temporal_gc Temporal.Future (until_LB I dn obs (oooverdicts \<pi> \<alpha>)) (until_LA I dn obs (oooverdicts \<pi> \<alpha>))
              (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>) \<alpha> \<beta>
              proj I obs attrs back_index sats"
  unfolding wf_until_def by simp

lemma wf_untilD_shape:
  "wf_until \<pi> \<alpha> \<beta> dn proj I obs attrs back_index sats \<Longrightarrow>
     wf_temporal_shape \<pi> \<alpha> \<beta> dn obs"
  unfolding wf_until_def by blast

text \<open>\<^bold>\<open>The cover conjunct.\<close>  Every open pair from a record's witnesses ends inside the record's
  region, and a parked witness has no qualifying verdict yet.\<close>

lemma wf_untilD_sats:
  "wf_until \<pi> \<alpha> \<beta> dn proj I obs attrs back_index sats \<Longrightarrow>
     until_cover proj I dn obs (oooverdicts \<pi> \<alpha>) sats"
  unfolding wf_until_def by simp

subsection \<open>The record conditions as the paper states them\<close>

text \<open>\<^bold>\<open>A record's output ends are witnessed by its own ends.\<close>  The dual of
  \<open>wf_Sat_Past_paper_iff\<close> (Since): the first output reaches the lowest witness and the last
  output the highest one, and the outputs lie in the record's extent.  Being the first and the last
  qualifying verdict (\<^const>\<open>sat_endpoints_ok\<close>) then follows from the record covering every
  verdict that reaches its witnesses (\<^const>\<open>region_subsumes_fut\<close>).  As for the pairs, the
  witness comes first.\<close>

definition reaches_fut ::
  "('a list \<Rightarrow> 'a list) \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> \<I> \<Rightarrow> obs_seq \<Rightarrow> 'a list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "reaches_fut proj A I obs v j i \<longleftrightarrow>
     i \<le> j \<and> (\<forall>k\<in>{i ..< j}. (proj v, k) \<in> A) \<and> tp_qualifies I obs i j"

lemma wf_Sat_Future_paper_iff:
  assumes wfobs: "wf_obs_seq obs"
  shows "(wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v s \<and> sat_endpoints_ok Temporal.Future I obs s \<and>
          (\<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> ooov\<alpha>))
     \<longleftrightarrow> (lowest_tp s \<le> highest_tp s \<and> (v, lowest_tp s) \<in> ooov\<beta> \<and> (v, highest_tp s) \<in> ooov\<beta> \<and>
          (\<forall>i\<in>{seq s ..< lowest_tp s}. (proj v, i) \<in> ooov\<alpha>) \<and>
          {lowest_out s .. highest_out s} \<subseteq> {seq s .. highest_tp s} \<and>
          reaches_fut proj ooov\<alpha> I obs v (lowest_tp s) (lowest_out s) \<and>
          reaches_fut proj ooov\<alpha> I obs v (highest_tp s) (highest_out s) \<and>
          {lowest_out s .. highest_out s} =
            {i. \<exists>j. (v, i, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s \<and> tp_qualifies I obs i j} \<and>
          region_subsumes_fut proj I obs ooov\<alpha> v s)"
    (is "?L \<longleftrightarrow> ?R")
proof
  assume l: ?L
  have w: "lowest_tp s \<le> highest_tp s \<and> lowest_out s \<le> highest_out s \<and>
   seq s \<le> highest_tp s \<and> lowest_out s \<le> lowest_tp s \<and>
   highest_out s \<le> highest_tp s \<and> seq s \<le> lowest_out s \<and>
   (v, lowest_tp s) \<in> ooov\<beta> \<and> (v, highest_tp s) \<in> ooov\<beta> \<and>
   (\<forall>i\<in>{seq s ..< lowest_tp s}. (proj v, i) \<in> ooov\<alpha>) \<and>
   ({lowest_out s .. highest_out s} =
     {i. \<exists>j. (v, i, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s
             \<and> tp_qualifies I obs i j})
   \<and> region_subsumes_fut proj I obs ooov\<alpha> v s"
    using l by (simp add: wf_Sat_Future_unfold)
  have G: "\<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> ooov\<alpha>" using l by blast
  from l obtain b1 a2 where
    q1: "qual_band_fut I obs (lowest_tp s) (Ranges.Range (seq s) (highest_tp s)) = Ranges.Range (lowest_out s) b1"
    and q2: "qual_band_fut I obs (highest_tp s) (Ranges.Range (seq s) (highest_tp s)) = Ranges.Range a2 (highest_out s)"
    unfolding sat_endpoints_ok_Future_def by blast
  have "in_range (lowest_out s) (qual_band_fut I obs (lowest_tp s) (Ranges.Range (seq s) (highest_tp s)))"
    unfolding q1 using qual_band_fut_le[OF q1] by (simp add: in_range_def)
  hence t1: "tp_qualifies I obs (lowest_out s) (lowest_tp s)"
    using qual_band_fut_in_range[OF wfobs] by blast
  have "in_range (highest_out s) (qual_band_fut I obs (highest_tp s) (Ranges.Range (seq s) (highest_tp s)))"
    unfolding q2 using qual_band_fut_le[OF q2] by (simp add: in_range_def)
  hence t2: "tp_qualifies I obs (highest_out s) (highest_tp s)"
    using qual_band_fut_in_range[OF wfobs] by blast
  have so: "seq s \<le> lowest_out s" and oh: "highest_out s \<le> highest_tp s" using w by blast+
  hence sub: "{lowest_out s .. highest_out s} \<subseteq> {seq s .. highest_tp s}" by auto
  have r1: "reaches_fut proj ooov\<alpha> I obs v (lowest_tp s) (lowest_out s)"
    using w t1 by (auto simp: reaches_fut_def)
  have r2: "reaches_fut proj ooov\<alpha> I obs v (highest_tp s) (highest_out s)"
    using w G t2 by (auto simp: reaches_fut_def)
  show ?R using w sub r1 r2 by blast
next
  assume r: ?R
  have lh: "lowest_tp s \<le> highest_tp s" and bl: "(v, lowest_tp s) \<in> ooov\<beta>" and bh: "(v, highest_tp s) \<in> ooov\<beta>"
    and run: "\<forall>i\<in>{seq s ..< lowest_tp s}. (proj v, i) \<in> ooov\<alpha>"
    and sub: "{lowest_out s .. highest_out s} \<subseteq> {seq s .. highest_tp s}"
    and rl: "reaches_fut proj ooov\<alpha> I obs v (lowest_tp s) (lowest_out s)"
    and rh: "reaches_fut proj ooov\<alpha> I obs v (highest_tp s) (highest_out s)"
    and out: "{lowest_out s .. highest_out s} =
            {i. \<exists>j. (v, i, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s \<and> tp_qualifies I obs i j}"
    and reg: "region_subsumes_fut proj I obs ooov\<alpha> v s"
    using r by blast+
  have l1: "lowest_out s \<le> lowest_tp s" and runl: "\<forall>k\<in>{lowest_out s ..< lowest_tp s}. (proj v, k) \<in> ooov\<alpha>"
    and t1: "tp_qualifies I obs (lowest_out s) (lowest_tp s)"
    using rl by (auto simp: reaches_fut_def)
  have h2: "highest_out s \<le> highest_tp s" and G: "\<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> ooov\<alpha>"
    and t2: "tp_qualifies I obs (highest_out s) (highest_tp s)"
    using rh by (auto simp: reaches_fut_def)
  have "(v, lowest_out s, lowest_tp s) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta>"
    using l1 bl runl by (auto simp: SEQ_fut_def)
  hence lo_in: "lowest_out s \<in> {lowest_out s .. highest_out s}" using out t1 lh by blast
  hence lohi: "lowest_out s \<le> highest_out s" by simp
  have sl: "seq s \<le> lowest_out s" using sub lo_in by auto
  have regD: "lowest_out s \<le> i \<and> i \<le> highest_out s"
    if "lowest_tp s \<le> tp" "tp \<le> highest_tp s" "i \<le> tp" "tp_qualifies I obs i tp"
       "\<forall>k\<in>{i ..< tp}. (proj v, k) \<in> ooov\<alpha>" for tp i
    using reg that unfolding region_subsumes_fut_def by blast
  let ?Q1 = "{i \<in> {seq s..min (highest_tp s) (lowest_tp s)}. tp_qualifies I obs i (lowest_tp s)}"
  let ?Q2 = "{i \<in> {seq s..min (highest_tp s) (highest_tp s)}. tp_qualifies I obs i (highest_tp s)}"
  have f1: "finite ?Q1" and f2: "finite ?Q2" by simp_all
  have i1: "lowest_out s \<in> ?Q1" using sl l1 lh t1 by auto
  have i2: "highest_out s \<in> ?Q2" using sl lohi h2 t2 by auto
  have m1: "Min ?Q1 = lowest_out s"
  proof (rule antisym)
    show "Min ?Q1 \<le> lowest_out s" by (rule Min_le[OF f1 i1])
    have "Min ?Q1 \<in> ?Q1" using Min_in[OF f1] i1 by blast
    hence a: "seq s \<le> Min ?Q1" "Min ?Q1 \<le> lowest_tp s" "tp_qualifies I obs (Min ?Q1) (lowest_tp s)" by auto
    have "\<forall>k\<in>{Min ?Q1 ..< lowest_tp s}. (proj v, k) \<in> ooov\<alpha>"
      using run a(1) by auto
    thus "lowest_out s \<le> Min ?Q1" using regD[OF order_refl lh a(2) a(3)] by blast
  qed
  have m2: "Max ?Q2 = highest_out s"
  proof (rule antisym)
    show "highest_out s \<le> Max ?Q2" by (rule Max_ge[OF f2 i2])
    have "Max ?Q2 \<in> ?Q2" using Max_in[OF f2] i2 by blast
    hence a: "Max ?Q2 \<le> highest_tp s" "tp_qualifies I obs (Max ?Q2) (highest_tp s)" by auto
    show "Max ?Q2 \<le> highest_out s"
    proof (rule ccontr)
      assume "\<not> Max ?Q2 \<le> highest_out s"
      hence "\<forall>k\<in>{Max ?Q2 ..< highest_tp s}. (proj v, k) \<in> ooov\<alpha>" using G by auto
      hence "Max ?Q2 \<le> highest_out s" using regD[OF lh order_refl a(1) a(2)] by blast
      thus False using \<open>\<not> Max ?Q2 \<le> highest_out s\<close> by simp
    qed
  qed
  have e1: "qual_band_fut I obs (lowest_tp s) (Ranges.Range (seq s) (highest_tp s)) = Ranges.Range (Min ?Q1) (Max ?Q1)"
    using i1 by (auto simp: qual_band_fut_def Let_def)
  have e2: "qual_band_fut I obs (highest_tp s) (Ranges.Range (seq s) (highest_tp s)) = Ranges.Range (Min ?Q2) (Max ?Q2)"
    using i2 by (auto simp: qual_band_fut_def Let_def)
  have eok: "sat_endpoints_ok Temporal.Future I obs s"
    unfolding sat_endpoints_ok_Future_def e1 e2 m1 m2 by blast
  have sh: "seq s \<le> highest_tp s" using sl lohi h2 by simp
  have wfs: "wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v s"
    unfolding wf_Sat_Future_unfold using lh lohi sh l1 h2 sl bl bh run out reg by blast
  show ?L using wfs eok G by blast
qed

text \<open>\<^bold>\<open>The parked records are the kept witnesses without a verdict.\<close>\<close>

lemma parked_records_iff_fut:
  "((\<forall>s\<in>set (parked sats). (v, beta_tp s) \<in> ooov\<beta>) \<and> (\<forall>s\<in>set (parked sats). L (beta_tp s)) \<and>
    (\<forall>i j. (v, i, j) \<in> SEQ_fut proj ooov\<alpha> (live_verdicts L ooov\<beta>) \<longrightarrow>
      (if \<exists>i'. (v, i', j) \<in> SEQ_fut proj ooov\<alpha> (live_verdicts L ooov\<beta>) \<and> tp_qualifies I obs i' j
       then \<exists>s \<in> set (active sats). j \<in> {lowest_tp s..highest_tp s}
       else \<exists>s \<in> set (parked sats). beta_tp s = j)) \<and>
    parked_nq_fut proj ooov\<alpha> I obs v sats)
   \<longleftrightarrow> (beta_tp ` set (parked sats) =
        {j. (v, j) \<in> ooov\<beta> \<and> L j \<and> \<not> (\<exists>i. i \<le> j \<and> (\<forall>k\<in>{i..<j}. (proj v, k) \<in> ooov\<alpha>) \<and> tp_qualifies I obs i j)} \<and>
      {j. (v, j) \<in> ooov\<beta> \<and> L j \<and> (\<exists>i. i \<le> j \<and> (\<forall>k\<in>{i..<j}. (proj v, k) \<in> ooov\<alpha>) \<and> tp_qualifies I obs i j)}
        \<subseteq> (\<Union>s\<in>set (active sats). {lowest_tp s..highest_tp s}) \<and>
      (\<forall>s\<in>set (parked sats). sequence s \<le> beta_tp s))"
proof -
  have seq: "((v, i, j) \<in> SEQ_fut proj ooov\<alpha> (live_verdicts L ooov\<beta>)) \<longleftrightarrow>
      (i \<le> j \<and> (v, j) \<in> ooov\<beta> \<and> L j \<and> (\<forall>k\<in>{i..<j}. (proj v, k) \<in> ooov\<alpha>))" for i j
    by (auto simp: SEQ_fut_def live_verdicts_def)
  let ?R = "\<lambda>j. \<exists>i. i \<le> j \<and> (\<forall>k\<in>{i..<j}. (proj v, k) \<in> ooov\<alpha>) \<and> tp_qualifies I obs i j"
  have cond: "(\<exists>i'. (v, i', j) \<in> SEQ_fut proj ooov\<alpha> (live_verdicts L ooov\<beta>) \<and> tp_qualifies I obs i' j)
              \<longleftrightarrow> (v, j) \<in> ooov\<beta> \<and> L j \<and> ?R j" for j
    unfolding seq by blast
  have jj: "(v, j, j) \<in> SEQ_fut proj ooov\<alpha> (live_verdicts L ooov\<beta>) \<longleftrightarrow> (v, j) \<in> ooov\<beta> \<and> L j" for j
    unfolding seq by simp
  show ?thesis
  proof
    assume l: "(\<forall>s\<in>set (parked sats). (v, beta_tp s) \<in> ooov\<beta>) \<and> (\<forall>s\<in>set (parked sats). L (beta_tp s)) \<and>
      (\<forall>i j. (v, i, j) \<in> SEQ_fut proj ooov\<alpha> (live_verdicts L ooov\<beta>) \<longrightarrow>
        (if \<exists>i'. (v, i', j) \<in> SEQ_fut proj ooov\<alpha> (live_verdicts L ooov\<beta>) \<and> tp_qualifies I obs i' j
         then \<exists>s \<in> set (active sats). j \<in> {lowest_tp s..highest_tp s}
         else \<exists>s \<in> set (parked sats). beta_tp s = j)) \<and>
      parked_nq_fut proj ooov\<alpha> I obs v sats"
    hence pb: "\<forall>s\<in>set (parked sats). (v, beta_tp s) \<in> ooov\<beta>" and pl: "\<forall>s\<in>set (parked sats). L (beta_tp s)"
      and cl: "\<forall>i j. (v, i, j) \<in> SEQ_fut proj ooov\<alpha> (live_verdicts L ooov\<beta>) \<longrightarrow>
        (if \<exists>i'. (v, i', j) \<in> SEQ_fut proj ooov\<alpha> (live_verdicts L ooov\<beta>) \<and> tp_qualifies I obs i' j
         then \<exists>s \<in> set (active sats). j \<in> {lowest_tp s..highest_tp s}
         else \<exists>s \<in> set (parked sats). beta_tp s = j)"
      and pn: "parked_nq_fut proj ooov\<alpha> I obs v sats" by blast+
    have cl': "(v, j) \<in> ooov\<beta> \<Longrightarrow> L j \<Longrightarrow>
        (if (v, j) \<in> ooov\<beta> \<and> L j \<and> ?R j then \<exists>s \<in> set (active sats). j \<in> {lowest_tp s..highest_tp s}
         else \<exists>s \<in> set (parked sats). beta_tp s = j)" for j
      using cl[rule_format, of j j] jj[of j] cond[of j] by simp
    have e1: "beta_tp ` set (parked sats) = {j. (v, j) \<in> ooov\<beta> \<and> L j \<and> \<not> ?R j}"
    proof
      show "beta_tp ` set (parked sats) \<subseteq> {j. (v, j) \<in> ooov\<beta> \<and> L j \<and> \<not> ?R j}"
        using pb pl pn unfolding parked_nq_fut_def by blast
      show "{j. (v, j) \<in> ooov\<beta> \<and> L j \<and> \<not> ?R j} \<subseteq> beta_tp ` set (parked sats)"
      proof
        fix j assume "j \<in> {j. (v, j) \<in> ooov\<beta> \<and> L j \<and> \<not> ?R j}"
        hence bj: "(v, j) \<in> ooov\<beta>" and lj: "L j" and nr: "\<not> ?R j" by blast+
        have "\<exists>s \<in> set (parked sats). beta_tp s = j" using cl'[OF bj lj] nr by simp
        thus "j \<in> beta_tp ` set (parked sats)" by blast
      qed
    qed
    have e2: "{j. (v, j) \<in> ooov\<beta> \<and> L j \<and> ?R j} \<subseteq> (\<Union>s\<in>set (active sats). {lowest_tp s..highest_tp s})"
    proof
      fix j assume "j \<in> {j. (v, j) \<in> ooov\<beta> \<and> L j \<and> ?R j}"
      hence bj: "(v, j) \<in> ooov\<beta>" and lj: "L j" and r: "?R j" by blast+
      have "\<exists>s \<in> set (active sats). j \<in> {lowest_tp s..highest_tp s}" using cl'[OF bj lj] bj lj r by simp
      thus "j \<in> (\<Union>s\<in>set (active sats). {lowest_tp s..highest_tp s})" by blast
    qed
    have e3: "\<forall>s\<in>set (parked sats). sequence s \<le> beta_tp s" using pn unfolding parked_nq_fut_def by blast
    show "beta_tp ` set (parked sats) = {j. (v, j) \<in> ooov\<beta> \<and> L j \<and> \<not> ?R j} \<and>
          {j. (v, j) \<in> ooov\<beta> \<and> L j \<and> ?R j} \<subseteq> (\<Union>s\<in>set (active sats). {lowest_tp s..highest_tp s}) \<and>
          (\<forall>s\<in>set (parked sats). sequence s \<le> beta_tp s)"
      using e1 e2 e3 by blast
  next
    assume r: "beta_tp ` set (parked sats) = {j. (v, j) \<in> ooov\<beta> \<and> L j \<and> \<not> ?R j} \<and>
          {j. (v, j) \<in> ooov\<beta> \<and> L j \<and> ?R j} \<subseteq> (\<Union>s\<in>set (active sats). {lowest_tp s..highest_tp s}) \<and>
          (\<forall>s\<in>set (parked sats). sequence s \<le> beta_tp s)"
    hence e1: "beta_tp ` set (parked sats) = {j. (v, j) \<in> ooov\<beta> \<and> L j \<and> \<not> ?R j}"
      and e2: "{j. (v, j) \<in> ooov\<beta> \<and> L j \<and> ?R j} \<subseteq> (\<Union>s\<in>set (active sats). {lowest_tp s..highest_tp s})"
      and e3: "\<forall>s\<in>set (parked sats). sequence s \<le> beta_tp s" by blast+
    have pk: "s \<in> set (parked sats) \<Longrightarrow> (v, beta_tp s) \<in> ooov\<beta> \<and> L (beta_tp s) \<and> \<not> ?R (beta_tp s)" for s
      using e1 by blast
    have pn: "parked_nq_fut proj ooov\<alpha> I obs v sats"
      unfolding parked_nq_fut_def using pk e3 by blast
    have cl: "\<forall>i j. (v, i, j) \<in> SEQ_fut proj ooov\<alpha> (live_verdicts L ooov\<beta>) \<longrightarrow>
        (if \<exists>i'. (v, i', j) \<in> SEQ_fut proj ooov\<alpha> (live_verdicts L ooov\<beta>) \<and> tp_qualifies I obs i' j
         then \<exists>s \<in> set (active sats). j \<in> {lowest_tp s..highest_tp s}
         else \<exists>s \<in> set (parked sats). beta_tp s = j)"
    proof (intro allI impI)
      fix i j assume "(v, i, j) \<in> SEQ_fut proj ooov\<alpha> (live_verdicts L ooov\<beta>)"
      hence bj: "(v, j) \<in> ooov\<beta>" and lj: "L j" unfolding seq by blast+
      show "if \<exists>i'. (v, i', j) \<in> SEQ_fut proj ooov\<alpha> (live_verdicts L ooov\<beta>) \<and> tp_qualifies I obs i' j
         then \<exists>s \<in> set (active sats). j \<in> {lowest_tp s..highest_tp s}
         else \<exists>s \<in> set (parked sats). beta_tp s = j"
      proof (cases "?R j")
        case True
        have "j \<in> (\<Union>s\<in>set (active sats). {lowest_tp s..highest_tp s})" using e2 bj lj True by blast
        thus ?thesis using cond[of j] bj lj True by auto
      next
        case False
        have "j \<in> beta_tp ` set (parked sats)" using e1 bj lj False by blast
        thus ?thesis using cond[of j] False by auto
      qed
    qed
    show "(\<forall>s\<in>set (parked sats). (v, beta_tp s) \<in> ooov\<beta>) \<and> (\<forall>s\<in>set (parked sats). L (beta_tp s)) \<and>
      (\<forall>i j. (v, i, j) \<in> SEQ_fut proj ooov\<alpha> (live_verdicts L ooov\<beta>) \<longrightarrow>
        (if \<exists>i'. (v, i', j) \<in> SEQ_fut proj ooov\<alpha> (live_verdicts L ooov\<beta>) \<and> tp_qualifies I obs i' j
         then \<exists>s \<in> set (active sats). j \<in> {lowest_tp s..highest_tp s}
         else \<exists>s \<in> set (parked sats). beta_tp s = j)) \<and>
      parked_nq_fut proj ooov\<alpha> I obs v sats"
      using pk cl pn by blast
  qed
qed

section \<open>The spec bridge: the abstract UNTIL set IS the range specification\<close>

text \<open>\<^const>\<open>UNTIL\<close> (Until.thy) is the ABSTRACT set the operator's batch theorem speaks
  in: it tests the window with \<^const>\<open>tp_qualifies\<close>, i.e. on \<^const>\<open>approximate_ts\<close>
  BOUNDS.  \<^const>\<open>ooomon\<close> tests it with the \<^const>\<open>lower\<close>/\<^const>\<open>upper\<close> bounds
  of the trace.  \<open>tp_qualifies_window\<close> (PrevNext) is exactly that conversion, stated for
  arbitrary time-points, read here at the swapped argument positions.\<close>

lemma oooverdicts_Until_qualifies:
  assumes refl: "obs_reflects \<pi> obs"
      and fv: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>"
  shows "oooverdicts \<pi> (Until \<alpha> I \<beta>)
       = (\<lambda>(v, i). (perm_tuple (fv_tra \<beta>) (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) v, i)) `
         {(v, i). \<exists>j\<ge>i. (v, j) \<in> oooverdicts \<pi> \<beta>
            \<and> (\<forall>k\<in>{i ..< j}. (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<in> oooverdicts \<pi> \<alpha>)
            \<and> tp_qualifies I obs i j}"
proof -
  have setsu: "set (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) = set (fv_tra \<beta>)"
    using fv by (auto simp: sane_union_def)
  have set\<alpha>\<beta>: "set (fv_tra \<alpha>) \<subseteq> set (fv_tra \<beta>)" using fv by simp
  have subsu: "set (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) \<subseteq> set (fv_tra \<beta>)" using setsu by simp
  have fvU: "fv_tra (Until \<alpha> I \<beta>) = sane_union (fv_tra \<alpha>) (fv_tra \<beta>)" by (simp add: fv_tra_def)
  show ?thesis
  proof (intro equalityI subsetI)
    fix x assume "x \<in> oooverdicts \<pi> (Until \<alpha> I \<beta>)"
    then obtain w i where xeq: "x = (map (nth w) (fv_tra (Until \<alpha> I \<beta>)), i)"
      and ooomon: "ooomon \<pi> w i (Until \<alpha> I \<beta>)"
      unfolding oooverdicts_def by blast
    from ooomon obtain j where ij: "i \<le> j"
      and win: "all_gaps \<pi> j i (\<lambda>d. mem d I)"
      and mon\<beta>: "ooomon \<pi> w j \<beta>" and chain: "\<forall>k \<in> {i ..< j}. ooomon \<pi> w k \<alpha>"
      by auto
    define v where "v = map (nth w) (fv_tra \<beta>)"
    have v\<beta>: "(v, j) \<in> oooverdicts \<pi> \<beta>" unfolding oooverdicts_def v_def using mon\<beta> by blast
    have permv: "perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v = map (nth w) (fv_tra \<alpha>)"
      unfolding v_def by (rule perm_tuple_restrict[OF set\<alpha>\<beta>])
    have chain': "\<forall>k\<in>{i ..< j}. (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<in> oooverdicts \<pi> \<alpha>"
    proof (intro ballI)
      fix k assume "k \<in> {i ..< j}"
      hence "ooomon \<pi> w k \<alpha>" using chain by auto
      thus "(perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<in> oooverdicts \<pi> \<alpha>"
        unfolding permv oooverdicts_def by blast
    qed
    have q: "tp_qualifies I obs i j" using tp_qualifies_window[OF refl] win by blast
    have permu: "perm_tuple (fv_tra \<beta>) (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) v
               = map (nth w) (fv_tra (Until \<alpha> I \<beta>))"
      unfolding v_def fvU by (rule perm_tuple_restrict[OF subsu])
    show "x \<in> (\<lambda>(v, i). (perm_tuple (fv_tra \<beta>) (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) v, i)) `
         {(v, i). \<exists>j\<ge>i. (v, j) \<in> oooverdicts \<pi> \<beta>
            \<and> (\<forall>k\<in>{i ..< j}. (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<in> oooverdicts \<pi> \<alpha>)
            \<and> tp_qualifies I obs i j}"
      unfolding xeq using ij v\<beta> chain' q permu by (auto intro!: image_eqI[of _ _ "(v, i)"])
  next
    fix x assume "x \<in> (\<lambda>(v, i). (perm_tuple (fv_tra \<beta>) (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) v, i)) `
         {(v, i). \<exists>j\<ge>i. (v, j) \<in> oooverdicts \<pi> \<beta>
            \<and> (\<forall>k\<in>{i ..< j}. (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<in> oooverdicts \<pi> \<alpha>)
            \<and> tp_qualifies I obs i j}"
    then obtain v i j where xeq: "x = (perm_tuple (fv_tra \<beta>) (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) v, i)"
      and ij: "i \<le> j" and v\<beta>: "(v, j) \<in> oooverdicts \<pi> \<beta>"
      and chain: "\<forall>k\<in>{i ..< j}. (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<in> oooverdicts \<pi> \<alpha>"
      and q: "tp_qualifies I obs i j" by auto
    from v\<beta> obtain w' where veq: "v = map (nth w') (fv_tra \<beta>)"
      and mon\<beta>: "ooomon \<pi> w' j \<beta>"
      unfolding oooverdicts_def by blast
    have permv: "perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v = map (nth w') (fv_tra \<alpha>)"
      unfolding veq by (rule perm_tuple_restrict[OF set\<alpha>\<beta>])
    have chainw: "\<forall>k \<in> {i ..< j}. ooomon \<pi> w' k \<alpha>"
    proof (intro ballI)
      fix k assume "k \<in> {i ..< j}"
      hence "(map (nth w') (fv_tra \<alpha>), k) \<in> oooverdicts \<pi> \<alpha>" using chain permv by auto
      then obtain wk where tup: "map (nth wk) (fv_tra \<alpha>) = map (nth w') (fv_tra \<alpha>)"
        and monk: "ooomon \<pi> wk k \<alpha>"
        unfolding oooverdicts_def by force
      have agree: "\<forall>y \<in> FV_tra \<alpha>. wk ! y = w' ! y"
        using tup by simp
      show "ooomon \<pi> w' k \<alpha>" using monk ooomon_cong[OF agree] by blast
    qed
    have win: "all_gaps \<pi> j i (\<lambda>d. mem d I)" using q tp_qualifies_window[OF refl] by blast
    have ooomon: "ooomon \<pi> w' i (Until \<alpha> I \<beta>)" using ij win mon\<beta> chainw by auto
    have permu: "perm_tuple (fv_tra \<beta>) (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) v
               = map (nth w') (fv_tra (Until \<alpha> I \<beta>))"
      unfolding veq fvU by (rule perm_tuple_restrict[OF subsu])
    show "x \<in> oooverdicts \<pi> (Until \<alpha> I \<beta>)"
      unfolding xeq permu oooverdicts_def using ooomon by blast
  qed
qed

text \<open>And the same statement folded back into \<^const>\<open>UNTIL\<close>, which is the form every
  operator lemma below consumes.\<close>

lemma oooverdicts_Until_UNTIL:
  assumes refl: "obs_reflects \<pi> obs"
      and fv: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>"
      and a1: "attrs 1 = fv_tra \<alpha>" and a2: "attrs 2 = fv_tra \<beta>"
  shows "oooverdicts \<pi> (Until \<alpha> I \<beta>)
       = (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) `
         UNTIL I obs attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)"
  unfolding oooverdicts_Until_qualifies[OF refl fv] UNTIL_def a1 a2 ..

section \<open>The three per-event step lemmas\<close>

text \<open>Each is the Since lemma of the same name at the swapped time-point positions.  The state
  arguments are untouched, so every fact about \<open>insert_alpha\<close> / \<open>insert_beta\<close> /
  \<open>insert_time\<close> / \<open>clean_up_temporal\<close> is cited from PART I.\<close>

lemma until_op_step_Val:
  assumes wf:   "wf_temporal_gc Temporal.Future (until_LB I dn obs A) (until_LA I dn obs A) A B \<alpha> \<beta> proj I obs attrs back_index sats_seqs"
      and sm:   "until_cover proj I dn obs A sats_seqs"
      and nc:   "\<not> covered (dn k) i"
      and st:   "step (until_op dn proj I obs attrs back_index sats_seqs) (Val k i v) = (out, M)"
      and wfobs: "wf_obs_seq obs"
  shows "\<exists>back_index' sats_seqs'. M = until_op dn proj I obs attrs back_index' sats_seqs' \<and>
     wf_temporal_gc Temporal.Future (until_LB I dn obs (if k = 1 then insert (v, i) A else A))
       (until_LA I dn obs (if k = 1 then insert (v, i) A else A))
       (if k = 1 then insert (v, i) A else A) (if k \<noteq> 1 then insert (v, i) B else B)
       \<alpha> \<beta> proj I obs attrs back_index' sats_seqs' \<and>
     until_cover proj I dn obs (if k = 1 then insert (v, i) A else A) sats_seqs' \<and>
     set out = (\<lambda>(v, i). oVal i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) `
       (if k = 1 then UNTIL I obs attrs (insert (v, i) A) B - UNTIL I obs attrs A B
        else UNTIL I obs attrs A (insert (v, i) B) - UNTIL I obs attrs A B)"
proof -
  from wf[unfolded wf_temporal_gc_Future_unfold] have S3: "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)"
    and S5: "attrs 1 = fv_tra \<alpha>" and S6: "attrs 2 = fv_tra \<beta>" by blast+
  have pj: "perm_tuple (attrs 2) (attrs 1) = proj" using S3 S5 S6 by simp
  have until_seq: "\<And>A' B' w m. ((w, m) \<in> UNTIL I obs attrs A' B')
      = (\<exists>j. (w, m, j) \<in> SEQ_fut proj A' B' \<and> tp_qualifies I obs m j)"
    by (auto simp: UNTIL_def SEQ_fut_def pj)
  have eqLA: "op_LA_fut I dn obs sats_seqs = until_LA I dn obs A"
    by (rule op_live_eq_fut(1)[OF wf]) assumption
  have eqLB: "op_LB_fut I dn obs sats_seqs = until_LB I dn obs A"
    by (rule op_live_eq_fut(2)[OF wf]) assumption
  show ?thesis
  proof (cases "k = 1")
    case True
    have nc1: "\<not> covered (dn 1) i" using nc True by simp
    have eqA: "until_LA I dn obs (insert (v, i) A) = until_LA I dn obs A"
      by (rule until_live_insert_alpha(1)[where dn=dn, OF nc1])
    have eqB: "until_LB I dn obs (insert (v, i) A) = until_LB I dn obs A"
      by (rule until_live_insert_alpha(2)[where dn=dn, OF nc1])
    show ?thesis
    proof (cases "until_LA I dn obs A v i")
      case live: True
      obtain ss' outp where ia: "insert_alpha Temporal.Future v i obs I (back_index_add_\<alpha> v back_index) sats_seqs = (ss', outp)"
        by fastforce
      have stu: "step (until_op dn proj I obs attrs back_index sats_seqs) (Val k i v)
          = (List.maps (\<lambda>(w, is). map (\<lambda>j. oVal j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)) is) outp,
             until_op dn proj I obs attrs (back_index_add_\<alpha> v back_index) ss')"
        using True live ia eqLA by (simp add: Let_def case_prod_beta)
      have outeq: "out = List.maps (\<lambda>(w, is). map (\<lambda>j. oVal j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)) is) outp"
        and Meq: "M = until_op dn proj I obs attrs (back_index_add_\<alpha> v back_index) ss'"
        using st stu by auto
      have e: "ss' = fst (insert_alpha Temporal.Future v i obs I (back_index_add_\<alpha> v back_index) sats_seqs)" using ia by simp
      have op: "outp = snd (insert_alpha Temporal.Future v i obs I (back_index_add_\<alpha> v back_index) sats_seqs)" using ia by simp
      have pmax: "\<And>inner pseq b sats. sats_seqs v = Some (inner, pseq) \<Longrightarrow> inner b = Some sats \<Longrightarrow>
                    parked_nq_fut proj A I obs b sats"
        using sm unfolding until_cover_def sats_cover_fut_def by blast
      note newlive = until_alpha_newlive[where dn=dn and I=I and obs=obs and A=A and v=v, OF nc1]
      note newwit = until_alpha_newwit[where dn=dn and I=I and obs=obs and A=A and v=v and B=B and proj=proj, OF nc1 wfobs]
      note dedup = until_alpha_dedup[where dn=dn and I=I and obs=obs and A=A and v=v and B=B and proj=proj, OF nc1 wfobs]
      have wf0: "wf_temporal_gc Temporal.Future (until_LB I dn obs A) (until_LA I dn obs A) (insert (v, i) A) B \<alpha> \<beta>
                   proj I obs attrs (back_index_add_\<alpha> v back_index) ss'"
        unfolding e by (rule wf_temporal_gc_Future_insert_alpha[OF wf live wfobs pmax newlive])
      have max': "until_cover proj I dn obs (insert (v, i) A) ss'"
        unfolding e until_cover_def until_OP_insert_alpha[where dn=dn and i=i and I=I and obs=obs and v=v and A=A, OF nc1]
        by (rule insert_alpha_cover_fut[OF wf sm[unfolded until_cover_def] wfobs live newlive until_OP_LA])
      have PD: "{(w, m). \<exists>is. (w, is) \<in> set outp \<and> m \<in> set is}
               = UNTIL I obs attrs (insert (v, i) A) B - UNTIL I obs attrs A B"
        unfolding op by (rule insert_alpha_out_gc_fut[OF wf live pmax newlive newwit dedup wfobs])
      have outeq': "set out = (\<lambda>(v, i). oVal i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) `
          (UNTIL I obs attrs (insert (v, i) A) B - UNTIL I obs attrs A B)"
        unfolding outeq maps_oVal_set PD ..
      show ?thesis using Meq wf0 max' outeq' True eqA eqB
        by (auto intro!: exI[where x="back_index_add_\<alpha> v back_index"] exI[where x=ss'])
    next
      case dead: False
      have stu: "step (until_op dn proj I obs attrs back_index sats_seqs) (Val k i v)
          = ([], until_op dn proj I obs attrs back_index sats_seqs)"
        using True dead eqLA by simp
      have outeq: "out = []" and Meq: "M = until_op dn proj I obs attrs back_index sats_seqs"
        using st stu by auto
      have wf0: "wf_temporal_gc Temporal.Future (until_LB I dn obs A) (until_LA I dn obs A) (insert (v, i) A) B \<alpha> \<beta>
                   proj I obs attrs back_index sats_seqs"
        by (rule until_dead_alpha(1)[OF wf sm nc1 dead wfobs])
      have max': "until_cover proj I dn obs (insert (v, i) A) sats_seqs"
        by (rule until_dead_alpha(2)[OF wf sm nc1 dead wfobs])
      have empty: "UNTIL I obs attrs (insert (v, i) A) B - UNTIL I obs attrs A B = {}"
      proof (rule ccontr)
        assume "UNTIL I obs attrs (insert (v, i) A) B - UNTIL I obs attrs A B \<noteq> {}"
        then obtain w m where n1: "(w, m) \<in> UNTIL I obs attrs (insert (v, i) A) B"
          and n2: "(w, m) \<notin> UNTIL I obs attrs A B" by auto
        from n1 obtain j where s: "(w, m, j) \<in> SEQ_fut proj (insert (v, i) A) B" and q: "tp_qualifies I obs m j"
          using until_seq by blast
        have ns: "(w, m, j) \<notin> SEQ_fut proj A B" using n2 q until_seq by blast
        have mj: "m \<le> j" and run': "\<forall>k\<in>{m..<j}. (proj w, k) \<in> insert (v, i) A" and bj: "(w, j) \<in> B"
          using s by (auto simp: SEQ_fut_def)
        have nrun: "\<not> (\<forall>k\<in>{m..<j}. (proj w, k) \<in> A)" using ns mj bj by (auto simp: SEQ_fut_def)
        have ii: "proj w = v \<and> i \<in> {m..<j}" by (rule run_through_new_fut[OF run' nrun])
        have opn: "pair_open Temporal.Future I obs (set_of (dn 1)) (set_of (dn 2)) (holes (set_of (dn 1)) A v) j m"
          using until_open_new_alpha[where dn=dn, OF nc1 mj tp_qualifies_not_fails[OF wfobs q] run' nrun] by blast
        have "until_LA I dn obs A v i" using until_open_LA[OF opn] ii by auto
        thus False using dead by simp
      qed
      show ?thesis using Meq wf0 max' outeq empty True eqA eqB
        by (auto intro!: exI[where x=back_index] exI[where x=sats_seqs])
    qed
  next
    case False
    have k2: "k = 2" using False by (rule not1_2_eq_2)
    have nc2: "\<not> covered (dn 2) i" using nc k2 by simp
    show ?thesis
    proof (cases "until_LB I dn obs A (proj v) i")
      case live: True
      obtain ss' outp where ib: "insert_beta Temporal.Future (proj v) v i I obs sats_seqs = (ss', outp)"
        by fastforce
      have stu: "step (until_op dn proj I obs attrs back_index sats_seqs) (Val k i v)
                 = (map (\<lambda>i. oVal i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) outp,
                    until_op dn proj I obs attrs (back_index_add_\<beta> (proj v) v back_index) ss')"
        using False live ib eqLB by (simp add: Let_def case_prod_beta)
      have outeq: "out = map (\<lambda>i. oVal i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) outp"
        and Meq: "M = until_op dn proj I obs attrs (back_index_add_\<beta> (proj v) v back_index) ss'"
        using st stu by auto
      have e: "ss' = fst (insert_beta Temporal.Future (proj v) v i I obs sats_seqs)" using ib by simp
      have op: "outp = snd (insert_beta Temporal.Future (proj v) v i I obs sats_seqs)" using ib by simp
      note reach = until_beta_reach[where dn=dn and I=I and obs=obs and A=A and proj=proj and v=v, OF nc2 wfobs]
      note dedup = until_beta_dedup[where dn=dn and I=I and obs=obs and A=A and B=B and proj=proj and v=v, OF nc2 wfobs]
      have wf0: "wf_temporal_gc Temporal.Future (until_LB I dn obs A) (until_LA I dn obs A) A (insert (v, i) B) \<alpha> \<beta>
                   proj I obs attrs (back_index_add_\<beta> (proj v) v back_index) ss'"
        unfolding e by (rule wf_temporal_gc_Future_insert_beta[OF wf live wfobs reach])
      have max': "until_cover proj I dn obs A ss'"
        unfolding e until_cover_def
        by (rule insert_beta_cover_fut[OF wf sm[unfolded until_cover_def] wfobs until_OP_LA reach])
      have so: "set outp = {m. (v, m, i) \<in> SEQ_fut proj A (insert (v, i) B)
                  \<and> tp_qualifies I obs m i
                  \<and> \<not> (\<exists>j. (v, m, j) \<in> SEQ_fut proj A B \<and> tp_qualifies I obs m j)}"
        unfolding op by (rule insert_beta_out_gc_fut[OF wf wfobs reach dedup])
      have eqD: "{m. (v, m, i) \<in> SEQ_fut proj A (insert (v, i) B)
                  \<and> tp_qualifies I obs m i
                  \<and> \<not> (\<exists>j. (v, m, j) \<in> SEQ_fut proj A B \<and> tp_qualifies I obs m j)}
              = {m. (v, m, i) \<in> SEQ_fut proj A (insert (v, i) B)
                  \<and> tp_qualifies I obs m i
                  \<and> (v, m) \<notin> UNTIL I obs attrs A B}"
        using until_seq by auto
      have sd: "UNTIL I obs attrs A (insert (v, i) B) - UNTIL I obs attrs A B
          = (\<lambda>m. (v, m)) ` {m. (v, m, i) \<in> SEQ_fut proj A (insert (v, i) B)
                  \<and> tp_qualifies I obs m i
                  \<and> (v, m) \<notin> UNTIL I obs attrs A B}"
        by (rule until_delta_via_seq[OF pj])
      have "set out = (\<lambda>i. oVal i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) ` set outp"
        using outeq by simp
      also have "\<dots> = (\<lambda>i. oVal i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) `
                  {m. (v, m, i) \<in> SEQ_fut proj A (insert (v, i) B)
                      \<and> tp_qualifies I obs m i
                      \<and> (v, m) \<notin> UNTIL I obs attrs A B}"
        using so eqD by simp
      also have "\<dots> = (\<lambda>(v, i). oVal i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) `
                  (UNTIL I obs attrs A (insert (v, i) B) - UNTIL I obs attrs A B)"
        unfolding sd by (simp add: image_image)
      finally have outeq': "set out = (\<lambda>(v, i). oVal i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) `
                  (UNTIL I obs attrs A (insert (v, i) B) - UNTIL I obs attrs A B)" .
      show ?thesis using Meq wf0 max' outeq' False
        by (auto intro!: exI[where x="back_index_add_\<beta> (proj v) v back_index"] exI[where x=ss'])
    next
      case dead: False
      have stu: "step (until_op dn proj I obs attrs back_index sats_seqs) (Val k i v)
          = ([], until_op dn proj I obs attrs back_index sats_seqs)"
        using False dead eqLB by simp
      have outeq: "out = []" and Meq: "M = until_op dn proj I obs attrs back_index sats_seqs"
        using st stu by auto
      have wf0: "wf_temporal_gc Temporal.Future (until_LB I dn obs A) (until_LA I dn obs A) A (insert (v, i) B) \<alpha> \<beta>
                   proj I obs attrs back_index sats_seqs"
        by (rule until_dead_beta[OF wf nc2 dead wfobs])
      have empty: "UNTIL I obs attrs A (insert (v, i) B) - UNTIL I obs attrs A B = {}"
      proof (rule ccontr)
        assume "UNTIL I obs attrs A (insert (v, i) B) - UNTIL I obs attrs A B \<noteq> {}"
        then obtain w m where n1: "(w, m) \<in> UNTIL I obs attrs A (insert (v, i) B)"
          and n2: "(w, m) \<notin> UNTIL I obs attrs A B" by auto
        from n1 obtain j where s: "(w, m, j) \<in> SEQ_fut proj A (insert (v, i) B)" and q: "tp_qualifies I obs m j"
          using until_seq by blast
        have ns: "(w, m, j) \<notin> SEQ_fut proj A B" using n2 q until_seq by blast
        have mj: "m \<le> j" and run: "\<forall>k. m \<le> k \<and> k < j \<longrightarrow> (proj w, k) \<in> A" and bj: "(w, j) \<in> insert (v, i) B"
          using s by (auto simp: SEQ_fut_def)
        have wj: "w = v \<and> j = i" using ns mj run bj by (auto simp: SEQ_fut_def)
        have opn: "pair_open Temporal.Future I obs (set_of (dn 1)) (set_of (dn 2)) (holes (set_of (dn 1)) A (proj w)) j m"
          by (rule until_beta_open[where dn=dn]) (use nc2 wj mj tp_qualifies_not_fails[OF wfobs q] run in auto)
        have "until_LB I dn obs A (proj v) i" using until_open_LB[OF opn] wj by simp
        thus False using dead by simp
      qed
      show ?thesis using Meq wf0 sm outeq empty False
        by (auto intro!: exI[where x=back_index] exI[where x=sats_seqs])
    qed
  qed
qed

lemma until_op_step_TS:
  assumes wf:     "wf_temporal_gc Temporal.Future (until_LB I dn obs A) (until_LA I dn obs A) A B \<alpha> \<beta> proj I obs attrs back_index sats_seqs"
      and sm:     "until_cover proj I dn obs A sats_seqs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and pin:    "pinned_dn dn obs"
      and st:     "step (until_op dn proj I obs attrs back_index sats_seqs) (TS tp ts) = (out, M)"
      and wfobs:  "wf_obs_seq obs"
  shows "\<exists>bi' ss' vals. M = until_op dn proj I (insert_into_obsseq tp ts obs) attrs bi' ss' \<and>
     wf_temporal_gc Temporal.Future (until_LB I dn (insert_into_obsseq tp ts obs) A)
       (until_LA I dn (insert_into_obsseq tp ts obs) A) A B \<alpha> \<beta> proj I (insert_into_obsseq tp ts obs) attrs bi' ss' \<and>
     until_cover proj I dn (insert_into_obsseq tp ts obs) A ss' \<and>
     out = vals @ settle (newly_until dn obs dn (insert_into_obsseq tp ts obs) I) \<and>
     set vals = (\<lambda>(v, i). oVal i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) `
       (UNTIL I (insert_into_obsseq tp ts obs) attrs A B - UNTIL I obs attrs A B)"
proof -
  define obs' where "obs' = insert_into_obsseq tp ts obs"
  have nar: "\<And>p. fst (approximate_ts p obs) \<le> fst (approximate_ts p obs')
                  \<and> snd (approximate_ts p obs') \<le> snd (approximate_ts p obs)"
    unfolding obs'_def by (rule approximate_ts_insert_narrow[OF wfobs notlit tslo tshi])
  have wfobs': "wf_obs_seq obs'"
    unfolding obs'_def by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  have afroz: "\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow>
                 (\<forall>s\<in>set (active sats). ts_frozen_fut proj I obs obs' A \<beta>_key s)"
    by (rule until_ts_afroz[OF wf sm pin wfobs' nar])
  have pseqmax: "\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow>
                   parked_ts_bound_fut proj A I obs' \<beta>_key sats"
    by (rule until_ts_pts[OF sm wf pin wfobs' nar])
  note newts = until_ts_newts[where dn=dn and I=I and A=A and B=B and proj=proj, OF pin wfobs' nar]
  note dedup = until_ts_dedup[where dn=dn and I=I and A=A and B=B and proj=proj, OF pin wfobs' wfobs nar]
  obtain ss_t outp where it: "insert_time Temporal.Future tp obs' I back_index sats_seqs = (ss_t, outp)"
    by fastforce
  obtain bi' ss' where cu: "clean_up_temporal (op_LB_fut I dn obs' ss_t) (op_LA_fut I dn obs' ss_t) back_index ss_t = (bi', ss')"
    by fastforce
  have stu: "step (until_op dn proj I obs attrs back_index sats_seqs) (TS tp ts)
             = (List.maps (\<lambda>(v, is). map (\<lambda>i. oVal i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) outp
                  @ settle (newly_until dn obs dn obs' I),
                until_op dn proj I obs' attrs bi' ss')"
    using it cu unfolding until_op_TS obs'_def[symmetric] by (simp add: Let_def case_prod_beta)
  have outeq: "out = List.maps (\<lambda>(v, is). map (\<lambda>i. oVal i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) outp
                       @ settle (newly_until dn obs dn obs' I)"
    and Meq: "M = until_op dn proj I obs' attrs bi' ss'"
    using st stu by auto
  have e: "ss_t = fst (insert_time Temporal.Future tp obs' I back_index sats_seqs)" using it by simp
  have op: "outp = snd (insert_time Temporal.Future tp obs' I back_index sats_seqs)" using it by simp
  have wft: "wf_temporal_gc Temporal.Future (until_LB I dn obs A) (until_LA I dn obs A) A B \<alpha> \<beta> proj I obs' attrs back_index ss_t"
    unfolding e by (rule wf_temporal_gc_Future_insert_time[OF wf obs'_def notlit tslo tshi afroz pseqmax wfobs])
  have anti: "\<And>a j q. until_OP I dn obs' A a j q \<Longrightarrow> until_OP I dn obs A a j q"
    by (rule until_OP_mono[OF nar order_refl order_refl])
  have smt: "sats_cover_fut proj A I obs' (until_OP I dn obs' A) ss_t"
    unfolding e by (rule insert_time_cover_fut[OF wf sm[unfolded until_cover_def] wfobs obs'_def notlit tslo tshi anti pseqmax])
  have monoA: "\<And>a k. until_LA I dn obs' A a k \<Longrightarrow> until_LA I dn obs A a k"
    by (rule until_live_mono(1)[OF nar order_refl order_refl])
  have monoB: "\<And>a k. until_LB I dn obs' A a k \<Longrightarrow> until_LB I dn obs A a k"
    by (rule until_live_mono(2)[OF nar order_refl order_refl])
  have eqA: "op_LA_fut I dn obs' ss_t = until_LA I dn obs' A" by (rule op_live_eq_fut(1)[OF wft monoA])
  have eqB: "op_LB_fut I dn obs' ss_t = until_LB I dn obs' A" by (rule op_live_eq_fut(2)[OF wft monoA])
  have cu': "clean_up_temporal (until_LB I dn obs' A) (until_LA I dn obs' A) back_index ss_t = (bi', ss')"
    using cu unfolding eqA eqB .
  have wf': "wf_temporal_gc Temporal.Future (until_LB I dn obs' A) (until_LA I dn obs' A) A B \<alpha> \<beta> proj I obs' attrs bi' ss'"
    by (rule clean_up_temporal_preserves_wf_temporal_gc[OF wft cu'[symmetric] monoB monoA wfobs'])
  have sm': "until_cover proj I dn obs' A ss'"
    unfolding until_cover_def by (rule sats_cover_fut_clean[OF smt cu']) simp
  have PD: "{(w, m). \<exists>is. (w, is) \<in> set outp \<and> m \<in> set is}
           = UNTIL I obs' attrs A B - UNTIL I obs attrs A B"
    unfolding op by (rule insert_time_out_gc_fut[OF wf obs'_def notlit tslo tshi afroz pseqmax newts dedup wfobs])
  have outeq': "set (List.maps (\<lambda>(v, is). map (\<lambda>i. oVal i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) outp)
      = (\<lambda>(v, i). oVal i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) `
      (UNTIL I obs' attrs A B - UNTIL I obs attrs A B)"
    unfolding maps_oVal_set PD ..
  show ?thesis unfolding obs'_def[symmetric]
    by (intro exI[where x = bi'] exI[where x = ss'] exI[where x = "List.maps (\<lambda>(v, is). map (\<lambda>i. oVal i
            (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) outp"] conjI)
       (rule Meq, rule wf', rule sm', rule outeq, rule outeq')
qed

lemma until_op_step_Stl:
  assumes wf:   "wf_temporal_gc Temporal.Future (until_LB I dn obs A) (until_LA I dn obs A) A B \<alpha> \<beta>
                    proj I obs attrs back_index sats_seqs"
      and sm:   "until_cover proj I dn obs A sats_seqs"
      and dnd:  "dn' = dn(k := tps_insert c (dn k))"
      and st:   "step (until_op dn proj I obs attrs back_index sats_seqs) (Stl k c) = (out, M)"
      and wfobs: "wf_obs_seq obs"
  shows "\<exists>bi' ss'. M = until_op dn' proj I obs attrs bi' ss' \<and>
     wf_temporal_gc Temporal.Future (until_LB I dn' obs A) (until_LA I dn' obs A)
       A B \<alpha> \<beta> proj I obs attrs bi' ss' \<and>
     until_cover proj I dn' obs A ss' \<and> out = settle (newly_until dn obs dn' obs I)"
proof -
  obtain bi' ss' where cu: "clean_up_temporal (op_LB_fut I dn' obs sats_seqs) (op_LA_fut I dn' obs sats_seqs) back_index sats_seqs = (bi', ss')"
    by fastforce
  have stu: "step (until_op dn proj I obs attrs back_index sats_seqs) (Stl k c)
           = (settle (newly_until dn obs dn' obs I), until_op dn' proj I obs attrs bi' ss')"
    using cu unfolding dnd by (simp add: until_op_Stl Let_def case_prod_beta)
  have outeq: "out = settle (newly_until dn obs dn' obs I)"
    and Meq: "M = until_op dn' proj I obs attrs bi' ss'"
    using st stu by auto
  text \<open>A claim only adds time-points to one channel's completed set, so liveness only shrinks.\<close>
  have sub: "set_of (dn k') \<subseteq> set_of (dn' k')" for k' :: 2
    unfolding dnd by (cases "k' = k") auto
  have nar: "\<And>p. fst (approximate_ts p obs) \<le> fst (approximate_ts p obs)
                  \<and> snd (approximate_ts p obs) \<le> snd (approximate_ts p obs)" by simp
  have monoA: "\<And>a k. until_LA I dn' obs A a k \<Longrightarrow> until_LA I dn obs A a k"
    by (rule until_live_mono(1)[OF nar sub sub])
  have monoB: "\<And>a k. until_LB I dn' obs A a k \<Longrightarrow> until_LB I dn obs A a k"
    by (rule until_live_mono(2)[OF nar sub sub])
  have eqA: "op_LA_fut I dn' obs sats_seqs = until_LA I dn' obs A" by (rule op_live_eq_fut(1)[OF wf monoA])
  have eqB: "op_LB_fut I dn' obs sats_seqs = until_LB I dn' obs A" by (rule op_live_eq_fut(2)[OF wf monoA])
  have cu': "clean_up_temporal (until_LB I dn' obs A) (until_LA I dn' obs A) back_index sats_seqs = (bi', ss')"
    using cu unfolding eqA eqB .
  have wf': "wf_temporal_gc Temporal.Future (until_LB I dn' obs A) (until_LA I dn' obs A) A B \<alpha> \<beta> proj I obs attrs bi' ss'"
    by (rule clean_up_temporal_preserves_wf_temporal_gc[OF wf cu'[symmetric] monoB monoA wfobs])
  have sm': "until_cover proj I dn' obs A ss'"
    unfolding until_cover_def
    by (rule sats_cover_fut_clean[OF sm[unfolded until_cover_def] cu']) (rule until_OP_mono[OF nar sub sub])
  show ?thesis using Meq wf' sm' outeq by blast
qed

section \<open>The batch theorem\<close>

text \<open>The Future twin of \<open>since_op_steps\<close> (Since.thy), and like it the range twin of the
  prefix theorem: the channel carrier is threaded by \<^const>\<open>final_dn\<close>, the observation
  sequence a batch ends with is \<^const>\<open>obs_after\<close>, and the output contract is stated
  directly: the announced set of the batch is exactly the delta of \<^const>\<open>until_set\<close> across
  it, and the batch is a legal token stream against the completed set it starts from.
  \<^const>\<open>pinned_ins\<close> keeps a completed time-point dated, so a timestamp cannot release a
  verdict inside the set the operator has already announced.\<close>

lemma until_op_steps:
  "wf_temporal_gc Temporal.Future (until_LB I dn obs ooov\<alpha>) (until_LA I dn obs ooov\<alpha>)
      ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs back_index sats_seqs
   \<and> until_cover proj I dn obs ooov\<alpha> sats_seqs \<Longrightarrow>
   valid_inputs dn attrs is \<Longrightarrow>
   valid_ts obs is \<Longrightarrow>
   steps (until_op dn proj I obs attrs back_index sats_seqs) is = (out, M) \<Longrightarrow>
   pinned_ins dn obs is \<Longrightarrow>
   wf_obs_seq obs \<Longrightarrow>
   announced out \<union> until_set dn obs I
     = until_set (final_dn dn is) (obs_after obs is) I \<and>
   valid_outputs (until_set dn obs I) (length (sane_union (attrs 1) (attrs 2))) out \<and>
   (\<exists>back_index' sats_seqs'.
      M = until_op (final_dn dn is) proj I (obs_after obs is) attrs back_index' sats_seqs' \<and>
      wf_temporal_gc Temporal.Future
        (until_LB I (final_dn dn is) (obs_after obs is) (ooov\<alpha> \<union> {(v, i). Val 1 i v \<in> set is}))
        (until_LA I (final_dn dn is) (obs_after obs is) (ooov\<alpha> \<union> {(v, i). Val 1 i v \<in> set is}))
        (ooov\<alpha> \<union> {(v, i). Val 1 i v \<in> set is}) (ooov\<beta> \<union> {(v, i). Val 2 i v \<in> set is})
        \<alpha> \<beta> proj I (obs_after obs is)
        attrs back_index' sats_seqs' \<and>
      {(v, i). oVal i v \<in> set out}
        = (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) `
          (UNTIL I (obs_after obs is) attrs (ooov\<alpha> \<union> {(v, i). Val 1 i v \<in> set is})
                                             (ooov\<beta> \<union> {(v, i). Val 2 i v \<in> set is})
           - UNTIL I obs attrs ooov\<alpha> ooov\<beta>) \<and>
      UNTIL I obs attrs ooov\<alpha> ooov\<beta>
        \<subseteq> UNTIL I (obs_after obs is) attrs (ooov\<alpha> \<union> {(v, i). Val 1 i v \<in> set is})
                                              (ooov\<beta> \<union> {(v, i). Val 2 i v \<in> set is}) \<and>
      until_cover proj I (final_dn dn is) (obs_after obs is) (ooov\<alpha> \<union> {(v, i). Val 1 i v \<in> set is}) sats_seqs')"
proof (induct dn attrs "is" arbitrary: out M ooov\<alpha> ooov\<beta> obs back_index sats_seqs
       rule: valid_inputs.induct)
  case (1 dn attrs)
  from "1.prems"(4) have o: "out = []" "M = until_op dn proj I obs attrs back_index sats_seqs" by auto
  show ?case using o "1.prems"(1)
    by (auto intro!: exI[where x=back_index] exI[where x=sats_seqs])
next
  case (2 dn attrs k i v "is")
  have wfs2: "wf_temporal_gc Temporal.Future (until_LB I dn obs ooov\<alpha>) (until_LA I dn obs ooov\<alpha>)
      ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs back_index sats_seqs"
    using "2.prems"(1) by simp
  have sm2: "until_cover proj I dn obs ooov\<alpha> sats_seqs" using "2.prems"(1) by simp
  from "2.prems"(2) have nc: "\<not> covered (dn k) i" and vis: "valid_inputs dn attrs is" by auto
  obtain out_v M_v where sv: "step (until_op dn proj I obs attrs back_index sats_seqs) (Val k i v) = (out_v, M_v)"
    by fastforce
  obtain bi' ss' where Mv: "M_v = until_op dn proj I obs attrs bi' ss'"
    and wf': "wf_temporal_gc Temporal.Future
        (until_LB I dn obs (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>))
        (until_LA I dn obs (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>))
        (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>)
        \<alpha> \<beta> proj I obs attrs bi' ss'"
    and max': "until_cover proj I dn obs (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) ss'"
    and outv: "set out_v = (\<lambda>(v, i). oVal i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) `
        (if k = 1 then UNTIL I obs attrs (insert (v, i) ooov\<alpha>) ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>
         else UNTIL I obs attrs ooov\<alpha> (insert (v, i) ooov\<beta>) - UNTIL I obs attrs ooov\<alpha> ooov\<beta>)"
    using until_op_step_Val[OF wfs2 sm2 nc sv "2.prems"(6)] by blast
  obtain o_r M_r where sr: "steps (until_op dn proj I obs attrs bi' ss') is = (o_r, M_r)" by fastforce
  have outM: "out = out_v @ o_r" "M = M_r"
    using "2.prems"(4) sv Mv sr unfolding steps_Cons by (auto simp: split_beta)
  have vts: "valid_ts obs is" using "2.prems"(3) by simp
  have pint: "pinned_ins dn obs is" using "2.prems"(5) by simp
  note IH = 2(1)[OF conjI[OF wf' max'] vis vts sr pint "2.prems"(6)]
  from IH have ann_r: "announced o_r \<union> until_set dn obs I
      = until_set (final_dn dn is) (obs_after obs is) I" by blast
  from IH have leg_r: "valid_outputs (until_set dn obs I)
      (length (sane_union (attrs 1) (attrs 2))) o_r" by blast
  from IH obtain bi'' ss'' where Mr_eq: "M_r = until_op (final_dn dn is) proj I (obs_after obs is) attrs bi'' ss''"
    and wf_i: "wf_temporal_gc Temporal.Future
        (until_LB I (final_dn dn is) (obs_after obs is) ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is}))
        (until_LA I (final_dn dn is) (obs_after obs is) ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is}))
        ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is})
        ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). Val 2 m w \<in> set is})
        \<alpha> \<beta> proj I (obs_after obs is)
        attrs bi'' ss''"
    and val_i: "{(w, m). oVal m w \<in> set o_r}
        = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) `
          (UNTIL I (obs_after obs is) attrs
             ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is})
             ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). Val 2 m w \<in> set is})
           - UNTIL I obs attrs (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
                               (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>))"
    and mono_i: "UNTIL I obs attrs (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
                                   (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>)
        \<subseteq> UNTIL I (obs_after obs is) attrs
             ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is})
             ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). Val 2 m w \<in> set is})"
    and sm_i: "until_cover proj I (final_dn dn is) (obs_after obs is) ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is}) ss''"
    by blast
  have union\<alpha>: "ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set (Val k i v # is)}
              = (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is}"
    by (cases "k = 1") auto
  have union\<beta>: "ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set (Val k i v # is)}
              = (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). Val 2 m w \<in> set is}"
    by (cases "k = 1") (auto dest!: not1_2_eq_2)
  have sub\<alpha>: "ooov\<alpha> \<subseteq> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)" by auto
  have sub\<beta>: "ooov\<beta> \<subseteq> (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>)" by auto
  have BsubA: "UNTIL I obs attrs ooov\<alpha> ooov\<beta>
             \<subseteq> UNTIL I obs attrs (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
                                    (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>)"
    by (rule UNTIL_mono[OF sub\<alpha> sub\<beta>])
  have deltaeq: "(if k = 1 then UNTIL I obs attrs (insert (v, i) ooov\<alpha>) ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>
                  else UNTIL I obs attrs ooov\<alpha> (insert (v, i) ooov\<beta>) - UNTIL I obs attrs ooov\<alpha> ooov\<beta>)
                = UNTIL I obs attrs (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
                                    (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>)
                  - UNTIL I obs attrs ooov\<alpha> ooov\<beta>"
    by (cases "k = 1") auto
  have valout_v: "{(w, m). oVal m w \<in> set out_v}
      = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) `
        (UNTIL I obs attrs (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
                           (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>)
         - UNTIL I obs attrs ooov\<alpha> ooov\<beta>)"
    unfolding outv deltaeq by (fastforce simp: image_iff split: prod.splits)
  have allv_v: "\<forall>x \<in> set out_v. \<exists>j w. x = oVal j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)"
    using outv by (auto simp: image_iff split: prod.splits)
  have telescope: "{(w, m). oVal m w \<in> set out}
      = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) `
        (UNTIL I (obs_after obs is) attrs
           ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is})
           ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). Val 2 m w \<in> set is})
         - UNTIL I obs attrs ooov\<alpha> ooov\<beta>)"
  proof -
    have un: "(UNTIL I obs attrs (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
                                 (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>)
               - UNTIL I obs attrs ooov\<alpha> ooov\<beta>)
            \<union> (UNTIL I (obs_after obs is) attrs
                 ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is})
                 ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). Val 2 m w \<in> set is})
               - UNTIL I obs attrs (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
                                   (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>))
            = UNTIL I (obs_after obs is) attrs
                 ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is})
                 ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). Val 2 m w \<in> set is})
              - UNTIL I obs attrs ooov\<alpha> ooov\<beta>"
      using BsubA mono_i by blast
    have "{(w, m). oVal m w \<in> set out}
        = {(w, m). oVal m w \<in> set out_v} \<union> {(w, m). oVal m w \<in> set o_r}"
      unfolding outM(1) by auto
    also have "\<dots> = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) `
        ((UNTIL I obs attrs (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
                            (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>)
          - UNTIL I obs attrs ooov\<alpha> ooov\<beta>)
         \<union> (UNTIL I (obs_after obs is) attrs
              ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is})
              ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). Val 2 m w \<in> set is})
            - UNTIL I obs attrs (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
                                (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>)))"
      by (simp only: valout_v val_i image_Un)
    finally show ?thesis unfolding un .
  qed
  text \<open>The verdict sets here still carry the channel test \<open>if k = 1 then \<dots> else \<dots>\<close> in
    several argument positions; the simplifier would split every one of them.  So the goal is
    reduced ONCE with the two union equations, and facts that already match it exactly are handed
    over by \<open>rule\<close>.\<close>
  have dnfin: "final_dn dn (Val k i v # is) = final_dn dn is" by simp
  have obsaf: "obs_after obs (Val k i v # is) = obs_after obs is" by simp
  text \<open>\<^bold>\<open>The fact branch announces nothing and freezes nothing out.\<close>  What the branch
    owes is FRESHNESS: a verdict it releases may not land inside the set already announced.  It
    cannot, because a new \<^const>\<open>UNTIL\<close> cell must use the arriving tuple at its witness or
    inside its window, and both positions are \<^const>\<open>covered\<close> at a completed time-point
    while a legal \<^const>\<open>Val\<close> lands only where the channel is uncovered.\<close>
  have wfobs2: "wf_obs_seq obs" by (rule "2.prems"(6))
  have annv: "announced out_v = {}" by (rule announced_oVal_shape[OF allv_v])
  have freshv: "j \<notin> until_set dn obs I" if oj: "oVal j u \<in> set out_v" for j u
  proof
    assume "j \<in> until_set dn obs I"
    hence ok: "until_ok dn obs I j" unfolding until_set_def by simp
    from oj outv obtain w where
      wD: "(w, j) \<in> (if k = 1
              then UNTIL I obs attrs (insert (v, i) ooov\<alpha>) ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>
              else UNTIL I obs attrs ooov\<alpha> (insert (v, i) ooov\<beta>) - UNTIL I obs attrs ooov\<alpha> ooov\<beta>)"
      by (auto simp: image_iff split: prod.splits)
    show False
    proof (cases "k = 1")
      case True
      have nc1: "\<not> covered (dn 1) i" using nc True by simp
      have n1: "(w, j) \<in> UNTIL I obs attrs (insert (v, i) ooov\<alpha>) ooov\<beta>" using wD True by simp
      have n2: "(w, j) \<notin> UNTIL I obs attrs ooov\<alpha> ooov\<beta>" using wD True by simp
      show ?thesis by (rule until_ok_frozen_alpha[OF wfobs2 ok nc1 n1 n2])
    next
      case False
      hence k2: "k = 2" by (rule not1_2_eq_2)
      have nc2: "\<not> covered (dn 2) i" using nc k2 by simp
      have n1: "(w, j) \<in> UNTIL I obs attrs ooov\<alpha> (insert (v, i) ooov\<beta>)" using wD False by simp
      have n2: "(w, j) \<notin> UNTIL I obs attrs ooov\<alpha> ooov\<beta>" using wD False by simp
      show ?thesis by (rule until_ok_frozen_beta[OF ok wfobs2 nc2 n1 n2])
    qed
  qed
  have lenv: "length u = length (sane_union (attrs 1) (attrs 2))"
    if oj: "oVal j u \<in> set out_v" for j u
  proof -
    obtain j' w where "oVal j u = oVal j' (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)"
      using allv_v oj by blast
    thus ?thesis by simp
  qed
  have novs: "oStl c' \<notin> set out_v" for c'
    using allv_v by force
  have valsc: "\<And>j u. oVal j u \<in> set out_v \<Longrightarrow>
      j \<notin> until_set dn obs I \<and> length u = length (sane_union (attrs 1) (attrs 2))"
    using freshv lenv by blast
  show ?case
    unfolding union\<alpha> union\<beta> dnfin obsaf
  proof (intro conjI)
    have annout: "announced out = announced o_r" unfolding outM(1) using annv by simp
    show "announced out \<union> until_set dn obs I = until_set (final_dn dn is) (obs_after obs is) I"
      unfolding annout by (rule ann_r)
    show "valid_outputs (until_set dn obs I) (length (sane_union (attrs 1) (attrs 2))) out"
      unfolding outM(1) by (rule valid_outputs_Val_block[OF leg_r valsc novs])
    show "\<exists>back_index' sats_seqs'.
       M = until_op (final_dn dn is) proj I (obs_after obs is) attrs back_index' sats_seqs' \<and>
       wf_temporal_gc Temporal.Future
         (until_LB I (final_dn dn is) (obs_after obs is) ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is}))
         (until_LA I (final_dn dn is) (obs_after obs is) ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is}))
         ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is})
         ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). Val 2 m w \<in> set is})
         \<alpha> \<beta> proj I
         (obs_after obs is) attrs back_index' sats_seqs' \<and>
       {(w, m). oVal m w \<in> set out}
         = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) `
           (UNTIL I (obs_after obs is) attrs
              ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is})
              ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). Val 2 m w \<in> set is})
            - UNTIL I obs attrs ooov\<alpha> ooov\<beta>) \<and>
       UNTIL I obs attrs ooov\<alpha> ooov\<beta>
         \<subseteq> UNTIL I (obs_after obs is) attrs
              ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is})
              ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). Val 2 m w \<in> set is}) \<and>
       until_cover proj I (final_dn dn is) (obs_after obs is)
         ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is}) sats_seqs'"
    proof (intro exI[where x=bi''] exI[where x=ss''] conjI)
      show "M = until_op (final_dn dn is) proj I (obs_after obs is) attrs bi'' ss''"
        unfolding outM(2) by (rule Mr_eq)
      show "wf_temporal_gc Temporal.Future
         (until_LB I (final_dn dn is) (obs_after obs is) ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is}))
         (until_LA I (final_dn dn is) (obs_after obs is) ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is}))
         ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is})
         ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). Val 2 m w \<in> set is})
         \<alpha> \<beta> proj I
         (obs_after obs is) attrs bi'' ss''"
        by (rule wf_i)
      show "{(w, m). oVal m w \<in> set out}
         = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) `
           (UNTIL I (obs_after obs is) attrs
              ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is})
              ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). Val 2 m w \<in> set is})
            - UNTIL I obs attrs ooov\<alpha> ooov\<beta>)"
        by (rule telescope)
      show "UNTIL I obs attrs ooov\<alpha> ooov\<beta>
         \<subseteq> UNTIL I (obs_after obs is) attrs
              ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is})
              ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). Val 2 m w \<in> set is})"
        by (rule subset_trans[OF BsubA mono_i])
      show "until_cover proj I (final_dn dn is) (obs_after obs is)
         ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is}) ss''"
        by (rule sm_i)
    qed
  qed
next
  case (3 dn attrs tp t "is")
  define obs' where "obs' = insert_into_obsseq tp t obs"
  have wfs3: "wf_temporal_gc Temporal.Future (until_LB I dn obs ooov\<alpha>) (until_LA I dn obs ooov\<alpha>)
      ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs back_index sats_seqs"
    using "3.prems"(1) by simp
  have sm3: "until_cover proj I dn obs ooov\<alpha> sats_seqs" using "3.prems"(1) by simp
  have wfobs: "wf_obs_seq obs" by (rule "3.prems"(6))
  from "3.prems"(2) have vis: "valid_inputs dn attrs is" by simp
  from "3.prems"(3) have notlit: "\<And>u. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp u"
    and tslo: "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> t"
    and tshi: "enat t \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
    and vts': "valid_ts obs' is" by (simp_all add: obs'_def)
  have pinh: "pinned_dn dn obs" and pint: "pinned_ins dn obs' is"
    using "3.prems"(5) by (simp_all add: obs'_def)
  obtain out_t M_t where sv: "step (until_op dn proj I obs attrs back_index sats_seqs) (TS tp t) = (out_t, M_t)"
    by fastforce
  from until_op_step_TS[OF wfs3 sm3 notlit tslo tshi pinh sv wfobs, folded obs'_def]
  obtain bi_t ss_t vals_t where Mt: "M_t = until_op dn proj I obs' attrs bi_t ss_t"
    and wf': "wf_temporal_gc Temporal.Future (until_LB I dn obs' ooov\<alpha>) (until_LA I dn obs' ooov\<alpha>)
        ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs' attrs bi_t ss_t"
    and sm_t: "until_cover proj I dn obs' ooov\<alpha> ss_t"
    and outdec: "out_t = vals_t @ settle (newly_until dn obs dn obs' I)"
    and outt: "set vals_t = (\<lambda>(v, j). oVal j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) `
        (UNTIL I obs' attrs ooov\<alpha> ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>)"
    by blast
  obtain o_r M_r where sr: "steps (until_op dn proj I obs' attrs bi_t ss_t) is = (o_r, M_r)" by fastforce
  have outM: "out = out_t @ o_r" "M = M_r"
    using "3.prems"(4) sv Mt sr unfolding steps_Cons by (auto simp: split_beta)
  have wfobs': "wf_obs_seq obs'"
    unfolding obs'_def by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  note IH = 3(1)[OF conjI[OF wf' sm_t] vis vts' sr pint wfobs']
  from IH have ann_r: "announced o_r \<union> until_set dn obs' I
      = until_set (final_dn dn is) (obs_after obs' is) I" by blast
  from IH have leg_r: "valid_outputs (until_set dn obs' I)
      (length (sane_union (attrs 1) (attrs 2))) o_r" by blast
  from IH obtain bi'' ss'' where Mr_eq: "M_r = until_op (final_dn dn is) proj I (obs_after obs' is) attrs bi'' ss''"
    and wf_i: "wf_temporal_gc Temporal.Future
        (until_LB I (final_dn dn is) (obs_after obs' is) (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is}))
        (until_LA I (final_dn dn is) (obs_after obs' is) (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is}))
        (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is}) (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})
        \<alpha> \<beta> proj I (obs_after obs' is)
        attrs bi'' ss''"
    and val_i: "{(w, m). oVal m w \<in> set o_r}
        = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) `
          (UNTIL I (obs_after obs' is) attrs (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is})
                                              (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})
           - UNTIL I obs' attrs ooov\<alpha> ooov\<beta>)"
    and mono_i: "UNTIL I obs' attrs ooov\<alpha> ooov\<beta>
        \<subseteq> UNTIL I (obs_after obs' is) attrs (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is})
                                                (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})"
    and sm_i: "until_cover proj I (final_dn dn is) (obs_after obs' is) (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is}) ss''"
    by blast
  have BsubA: "UNTIL I obs attrs ooov\<alpha> ooov\<beta> \<subseteq> UNTIL I obs' attrs ooov\<alpha> ooov\<beta>"
    unfolding obs'_def by (rule UNTIL_obs_mono[OF wfobs notlit tslo tshi])
  have valset: "{(w, m). Val 1 m w \<in> set (TS tp t # is)} = {(w, m). Val 1 m w \<in> set is}"
               "{(w, m). Val 2 m w \<in> set (TS tp t # is)} = {(w, m). Val 2 m w \<in> set is}" by auto
  have obsafter: "obs_after obs (TS tp t # is) = obs_after obs' is" by (simp add: obs'_def)
  have oval_t: "{(w, m). oVal m w \<in> set out_t} = {(w, m). oVal m w \<in> set vals_t}"
    unfolding outdec using no_oVal_settle by auto
  have valout_t: "{(w, m). oVal m w \<in> set out_t}
      = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) `
        (UNTIL I obs' attrs ooov\<alpha> ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>)"
    unfolding oval_t outt by (fastforce simp: image_iff split: prod.splits)
  have allv_t: "\<forall>x \<in> set vals_t. \<exists>j w. x = oVal j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)"
    using outt by (auto simp: image_iff split: prod.splits)
  have telescope: "{(w, m). oVal m w \<in> set out}
      = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) `
        (UNTIL I (obs_after obs' is) attrs (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is})
                                            (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})
         - UNTIL I obs attrs ooov\<alpha> ooov\<beta>)"
  proof -
    have un: "(UNTIL I obs' attrs ooov\<alpha> ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>)
            \<union> (UNTIL I (obs_after obs' is) attrs (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is})
                                                     (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})
               - UNTIL I obs' attrs ooov\<alpha> ooov\<beta>)
            = UNTIL I (obs_after obs' is) attrs (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is})
                                                 (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})
              - UNTIL I obs attrs ooov\<alpha> ooov\<beta>"
      using BsubA mono_i by blast
    have "{(w, m). oVal m w \<in> set out}
        = {(w, m). oVal m w \<in> set out_t} \<union> {(w, m). oVal m w \<in> set o_r}"
      unfolding outM(1) by auto
    also have "\<dots> = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) `
        ((UNTIL I obs' attrs ooov\<alpha> ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>)
         \<union> (UNTIL I (obs_after obs' is) attrs (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is})
                                                  (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})
            - UNTIL I obs' attrs ooov\<alpha> ooov\<beta>))"
      by (simp only: valout_t val_i image_Un)
    finally show ?thesis unfolding un .
  qed
  text \<open>\<^bold>\<open>A timestamp is a COMPLETION event.\<close>  It narrows every admissible box, so
    \<^const>\<open>tp_fails\<close> can only become more true and the completed set grows.  The verdicts it
    releases go out FIRST and the claim last, and their freshness against the OLD completed set is
    the pinnedness argument.\<close>
  have narrow: "\<And>p. fst (approximate_ts p obs) \<le> fst (approximate_ts p obs')
                   \<and> snd (approximate_ts p obs') \<le> snd (approximate_ts p obs)"
    unfolding obs'_def by (rule approximate_ts_insert_narrow[OF wfobs notlit tslo tshi])
  have monoS: "until_set dn obs I \<subseteq> until_set dn obs' I" by (rule until_set_mono_obs[OF narrow])
  have annt: "announced out_t = newly_until dn obs dn obs' I"
    unfolding outdec announced_append announced_oVal_shape[OF allv_t]
      announced_settle[OF newly_until_finite] by simp
  have step1: "announced out_t \<union> until_set dn obs I = until_set dn obs' I"
    unfolding annt by (rule newly_until_union[OF monoS])
  have fresht: "j \<notin> until_set dn obs I" if oj: "oVal j u \<in> set vals_t" for j u
  proof
    assume "j \<in> until_set dn obs I"
    hence ok: "until_ok dn obs I j" unfolding until_set_def by simp
    from oj outt obtain w where
      wD: "(w, j) \<in> UNTIL I obs' attrs ooov\<alpha> ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>"
      by (auto simp: image_iff split: prod.splits)
    have n1: "(w, j) \<in> UNTIL I obs' attrs ooov\<alpha> ooov\<beta>" using wD by simp
    have n2: "(w, j) \<notin> UNTIL I obs attrs ooov\<alpha> ooov\<beta>" using wD by simp
    show False by (rule until_ok_frozen_TS[OF wfobs' narrow pinh ok n1 n2])
  qed
  have lent: "length u = length (sane_union (attrs 1) (attrs 2))"
    if oj: "oVal j u \<in> set vals_t" for j u
  proof -
    obtain j' w where "oVal j u = oVal j' (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)"
      using allv_t oj by blast
    thus ?thesis by simp
  qed
  have novt: "oStl c' \<notin> set vals_t" for c' using allv_t by force
  have valsct: "\<And>j u. oVal j u \<in> set vals_t \<Longrightarrow>
      j \<notin> until_set dn obs I \<and> length u = length (sane_union (attrs 1) (attrs 2))"
    using fresht lent by blast
  show ?case
  proof (intro conjI)
    show "announced out \<union> until_set dn obs I
        = until_set (final_dn dn (TS tp t # is)) (obs_after obs (TS tp t # is)) I"
    proof -
      have "announced out \<union> until_set dn obs I
          = announced o_r \<union> (announced out_t \<union> until_set dn obs I)"
        unfolding outM(1) by auto
      also have "\<dots> = announced o_r \<union> until_set dn obs' I" unfolding step1 ..
      also have "\<dots> = until_set (final_dn dn is) (obs_after obs' is) I" by (rule ann_r)
      finally have res: "announced out \<union> until_set dn obs I
          = until_set (final_dn dn is) (obs_after obs' is) I" .
      show ?thesis using res unfolding obsafter by simp
    qed
    show "valid_outputs (until_set dn obs I) (length (sane_union (attrs 1) (attrs 2))) out"
    proof -
      have eqU: "until_set dn obs I \<union> newly_until dn obs dn obs' I = until_set dn obs' I"
        using newly_until_union[OF monoS] by blast
      have r1: "valid_outputs (until_set dn obs I \<union> newly_until dn obs dn obs' I)
                  (length (sane_union (attrs 1) (attrs 2))) o_r"
        unfolding eqU by (rule leg_r)
      have r2: "valid_outputs (until_set dn obs I) (length (sane_union (attrs 1) (attrs 2)))
                  (settle (newly_until dn obs dn obs' I) @ o_r)"
        by (rule settle_legal[OF newly_until_finite newly_until_fresh r1])
      have "valid_outputs (until_set dn obs I) (length (sane_union (attrs 1) (attrs 2)))
              (vals_t @ (settle (newly_until dn obs dn obs' I) @ o_r))"
        by (rule valid_outputs_Val_block[OF r2 valsct novt])
      thus ?thesis unfolding outM(1) outdec by simp
    qed
    show "\<exists>back_index' sats_seqs'.
       M = until_op (final_dn dn (TS tp t # is)) proj I (obs_after obs (TS tp t # is)) attrs back_index' sats_seqs' \<and>
       wf_temporal_gc Temporal.Future
         (until_LB I (final_dn dn (TS tp t # is)) (obs_after obs (TS tp t # is)) (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set (TS tp t # is)}))
         (until_LA I (final_dn dn (TS tp t # is)) (obs_after obs (TS tp t # is)) (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set (TS tp t # is)}))
         (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set (TS tp t # is)})
         (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set (TS tp t # is)})
         \<alpha> \<beta> proj I
         (obs_after obs (TS tp t # is)) attrs back_index' sats_seqs' \<and>
       {(w, m). oVal m w \<in> set out}
         = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) `
           (UNTIL I (obs_after obs (TS tp t # is)) attrs
              (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set (TS tp t # is)})
              (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set (TS tp t # is)})
            - UNTIL I obs attrs ooov\<alpha> ooov\<beta>) \<and>
       UNTIL I obs attrs ooov\<alpha> ooov\<beta>
         \<subseteq> UNTIL I (obs_after obs (TS tp t # is)) attrs
              (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set (TS tp t # is)})
              (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set (TS tp t # is)}) \<and>
       until_cover proj I (final_dn dn (TS tp t # is)) (obs_after obs (TS tp t # is)) (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set (TS tp t # is)}) sats_seqs'"
    proof (intro exI[where x=bi''] exI[where x=ss''] conjI)
      show "M = until_op (final_dn dn (TS tp t # is)) proj I (obs_after obs (TS tp t # is)) attrs bi'' ss''"
        using outM(2) Mr_eq unfolding obsafter by simp
      show "wf_temporal_gc Temporal.Future
         (until_LB I (final_dn dn (TS tp t # is)) (obs_after obs (TS tp t # is)) (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set (TS tp t # is)}))
         (until_LA I (final_dn dn (TS tp t # is)) (obs_after obs (TS tp t # is)) (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set (TS tp t # is)}))
         (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set (TS tp t # is)})
         (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set (TS tp t # is)})
         \<alpha> \<beta> proj I
         (obs_after obs (TS tp t # is)) attrs bi'' ss''"
        using wf_i unfolding valset obsafter by simp
      show "{(w, m). oVal m w \<in> set out}
         = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) `
           (UNTIL I (obs_after obs (TS tp t # is)) attrs
              (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set (TS tp t # is)})
              (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set (TS tp t # is)})
            - UNTIL I obs attrs ooov\<alpha> ooov\<beta>)"
        using telescope unfolding valset obsafter by simp
      show "UNTIL I obs attrs ooov\<alpha> ooov\<beta>
         \<subseteq> UNTIL I (obs_after obs (TS tp t # is)) attrs
              (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set (TS tp t # is)})
              (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set (TS tp t # is)})"
        using BsubA mono_i unfolding valset obsafter by blast
      show "until_cover proj I (final_dn dn (TS tp t # is)) (obs_after obs (TS tp t # is)) (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set (TS tp t # is)}) ss''"
        using sm_i unfolding valset obsafter by simp
    qed
  qed
next
  case (4 dn attrs k c "is")
  let ?dn2 = "dn(k := tps_insert c (dn k))"
  have wfs4: "wf_temporal_gc Temporal.Future (until_LB I dn obs ooov\<alpha>) (until_LA I dn obs ooov\<alpha>)
      ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs back_index sats_seqs"
    using "4.prems"(1) by simp
  have sm4: "until_cover proj I dn obs ooov\<alpha> sats_seqs" using "4.prems"(1) by simp
  from "4.prems"(2) have vis: "valid_inputs ?dn2 attrs is" by simp
  from "4.prems"(3) have vts': "valid_ts obs is" by simp
  obtain out_c M_c where sc: "step (until_op dn proj I obs attrs back_index sats_seqs) (Stl k c) = (out_c, M_c)"
    by fastforce
  from until_op_step_Stl[OF wfs4 sm4 refl sc "4.prems"(6)]
  obtain bi_c ss_c where Mc: "M_c = until_op ?dn2 proj I obs attrs bi_c ss_c"
    and wfc: "wf_temporal_gc Temporal.Future (until_LB I ?dn2 obs ooov\<alpha>) (until_LA I ?dn2 obs ooov\<alpha>)
        ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs bi_c ss_c"
    and smc: "until_cover proj I ?dn2 obs ooov\<alpha> ss_c"
    and outc: "out_c = settle (newly_until dn obs ?dn2 obs I)" by blast
  obtain o_r M_r where sr: "steps (until_op ?dn2 proj I obs attrs bi_c ss_c) is = (o_r, M_r)" by fastforce
  have outM: "out = out_c @ o_r" "M = M_r"
    using "4.prems"(4) sc Mc sr unfolding steps_Cons by (auto simp: split_beta)
  have pint: "pinned_ins ?dn2 obs is" using "4.prems"(5) by simp
  note IH = 4(1)[OF conjI[OF wfc smc] vis vts' sr pint "4.prems"(6)]
  from IH have ann_r: "announced o_r \<union> until_set ?dn2 obs I
      = until_set (final_dn ?dn2 is) (obs_after obs is) I" by blast
  from IH have leg_r: "valid_outputs (until_set ?dn2 obs I)
      (length (sane_union (attrs 1) (attrs 2))) o_r" by blast
  have dnfin: "final_dn dn (Stl k c # is) = final_dn ?dn2 is" by simp
  have valset: "{(w, m). Val 1 m w \<in> set (Stl k c # is)} = {(w, m). Val 1 m w \<in> set is}"
               "{(w, m). Val 2 m w \<in> set (Stl k c # is)} = {(w, m). Val 2 m w \<in> set is}" by auto
  have obsafter: "obs_after obs (Stl k c # is) = obs_after obs is" by simp
  text \<open>\<^bold>\<open>The claim branch emits a claim and no verdict.\<close>  A child's claim never creates an
    \<^const>\<open>Until\<close> verdict; what it does is DISCHARGE window obligations, which is a pure
    growth of the completed set and hence a pure announcement.\<close>
  have monoS: "until_set dn obs I \<subseteq> until_set ?dn2 obs I"
    by (rule until_set_mono_dn[OF set_of_fun_upd_mono set_of_fun_upd_mono])
  have annc: "announced out_c = newly_until dn obs ?dn2 obs I"
    unfolding outc by (rule announced_settle[OF newly_until_finite])
  have step1: "announced out_c \<union> until_set dn obs I = until_set ?dn2 obs I"
    unfolding annc by (rule newly_until_union[OF monoS])
  have newconj: "announced out \<union> until_set dn obs I
      = until_set (final_dn dn (Stl k c # is)) (obs_after obs (Stl k c # is)) I"
  proof -
    have "announced out \<union> until_set dn obs I
        = announced o_r \<union> (announced out_c \<union> until_set dn obs I)"
      unfolding outM(1) by auto
    also have "\<dots> = announced o_r \<union> until_set ?dn2 obs I" unfolding step1 ..
    also have "\<dots> = until_set (final_dn ?dn2 is) (obs_after obs is) I" by (rule ann_r)
    finally show ?thesis unfolding dnfin obsafter .
  qed
  have legconj: "valid_outputs (until_set dn obs I) (length (sane_union (attrs 1) (attrs 2))) out"
  proof -
    have eqU: "until_set dn obs I \<union> newly_until dn obs ?dn2 obs I = until_set ?dn2 obs I"
      using newly_until_union[OF monoS] by blast
    have r1: "valid_outputs (until_set dn obs I \<union> newly_until dn obs ?dn2 obs I)
                (length (sane_union (attrs 1) (attrs 2))) o_r"
      unfolding eqU by (rule leg_r)
    show ?thesis unfolding outM(1) outc
      by (rule settle_legal[OF newly_until_finite newly_until_fresh r1])
  qed
  show ?case
  proof (intro conjI)
    show "announced out \<union> until_set dn obs I
        = until_set (final_dn dn (Stl k c # is)) (obs_after obs (Stl k c # is)) I"
      by (rule newconj)
    show "valid_outputs (until_set dn obs I) (length (sane_union (attrs 1) (attrs 2))) out"
      by (rule legconj)
    show "\<exists>back_index' sats_seqs'.
       M = until_op (final_dn dn (Stl k c # is)) proj I (obs_after obs (Stl k c # is)) attrs back_index' sats_seqs' \<and>
       wf_temporal_gc Temporal.Future
         (until_LB I (final_dn dn (Stl k c # is)) (obs_after obs (Stl k c # is)) (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set (Stl k c # is)}))
         (until_LA I (final_dn dn (Stl k c # is)) (obs_after obs (Stl k c # is)) (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set (Stl k c # is)}))
         (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set (Stl k c # is)})
         (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set (Stl k c # is)})
         \<alpha> \<beta> proj I
         (obs_after obs (Stl k c # is)) attrs back_index' sats_seqs' \<and>
       {(w, m). oVal m w \<in> set out}
         = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) `
           (UNTIL I (obs_after obs (Stl k c # is)) attrs
              (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set (Stl k c # is)})
              (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set (Stl k c # is)})
            - UNTIL I obs attrs ooov\<alpha> ooov\<beta>) \<and>
       UNTIL I obs attrs ooov\<alpha> ooov\<beta>
         \<subseteq> UNTIL I (obs_after obs (Stl k c # is)) attrs
              (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set (Stl k c # is)})
              (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set (Stl k c # is)}) \<and>
       until_cover proj I (final_dn dn (Stl k c # is)) (obs_after obs (Stl k c # is)) (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set (Stl k c # is)}) sats_seqs'"
    proof -
      have ovaleq: "{(w, m). oVal m w \<in> set out} = {(w, m). oVal m w \<in> set o_r}"
        unfolding outM(1) outc using no_oVal_settle by auto
      show ?thesis using IH unfolding ovaleq dnfin valset obsafter outM(2) by blast
    qed
  qed
qed

section \<open>The \<open>step_ok\<close> obligation\<close>

text \<open>The completed set is computed exactly: the failure guard of the operator is the one of the
  specification, by \<open>tp_fails_all_gaps\<close> (TemporalCommon) read with the time-point first.\<close>

lemma until_ok_compl_set:
  assumes refl: "obs_reflects \<pi> obs"
      and d1: "set_of (dn 1) = compl_set \<pi> \<alpha>"
      and d2: "set_of (dn 2) = compl_set \<pi> \<beta>"
  shows "until_set dn obs I = compl_set \<pi> (Until \<alpha> I \<beta>)"
  unfolding until_set_def until_ok_def covered_def tp_fails_all_gaps[OF refl] d1 d2 by auto

text \<open>Every tuple an \<^const>\<open>UNTIL\<close> cell carries comes from the BETA set, so the output
  permutation is only ever applied at beta arity, which is what makes it invertible and hence the
  image faithful.\<close>

lemma UNTIL_fst_in_B: "(w, m) \<in> UNTIL I obs attrs A B \<Longrightarrow> \<exists>j. (w, j) \<in> B"
  by (auto simp: UNTIL_def)

text \<open>\<^bold>\<open>The obligation, with all three conjuncts carrying content.\<close>  The verdict
  conjunct: the batch gives the image of a difference of \<^const>\<open>UNTIL\<close> sets, the spec
  bridge turns each into a \<^const>\<open>oooverdicts\<close> set, and injectivity of the output
  permutation moves the image inside the difference.  The other two are the completion channel,
  reading \<^const>\<open>until_set\<close> as the operator-side name of \<^const>\<open>compl_set\<close>, at
  \<open>\<pi>\<close> through the invariant's channel couplings and at \<open>\<pi>'\<close> through
  \<open>chann1\<close>/\<open>chann2\<close>.

  No case split on \<open>right I\<close> is needed: with an unbounded right endpoint
  \<^const>\<open>compl_set\<close> collapses to \<open>{}\<close> by \<open>compl_set_Until_right_infinite\<close>
  (Spec) and \<^const>\<open>until_set\<close> collapses with it through the bridge below.\<close>

theorem until_op_step_ok:
  assumes wf:      "wf_until \<pi> \<alpha> \<beta> dn proj I obs attrs back_index sats"
      and steps:   "steps (until_op dn proj I obs attrs back_index sats) is = (out, M)"
      and legal:   "valid_inputs dn attrs is"
      and legalts: "valid_ts obs is"
      and merge1:  "{(v, i). Val (1 :: 2) i v \<in> set is} = oooverdicts \<pi>' \<alpha> - oooverdicts \<pi> \<alpha>"
      and merge2:  "{(v, i). Val (2 :: 2) i v \<in> set is} = oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>"
      and mono1:   "oooverdicts \<pi> \<alpha> \<subseteq> oooverdicts \<pi>' \<alpha>"
      and mono2:   "oooverdicts \<pi> \<beta> \<subseteq> oooverdicts \<pi>' \<beta>"
      and pin:     "pinned_ins dn obs is"
      and chann1:  "set_of (final_dn dn is 1) = compl_set \<pi>' \<alpha>"
      and chann2:  "set_of (final_dn dn is 2) = compl_set \<pi>' \<beta>"
      and refl':   "obs_reflects \<pi>' (obs_after obs is)"
  shows "step_ok \<pi> \<pi>' out (Until \<alpha> I \<beta>)"
proof -
  note core = wf_untilD_core[OF wf]
  note sm = wf_untilD_sats[OF wf]
  from core[unfolded wf_temporal_gc_Future_unfold] have a1: "attrs (1 :: 2) = fv_tra \<alpha>"
    and a2: "attrs (2 :: 2) = fv_tra \<beta>" by blast+
  have fvS: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>" by (rule wf_temporal_shapeD_fv[OF wf_untilD_shape[OF wf]])
  have d2: "distinct (attrs (2 :: 2))" using a2 by simp
  have refl: "obs_reflects \<pi> obs" using wf_temporal_shapeD_obs[OF wf_untilD_shape[OF wf]] by blast
  have dn1: "set_of (dn 1) = compl_set \<pi> \<alpha>" and dn2: "set_of (dn 2) = compl_set \<pi> \<beta>"
    using wf_temporal_shapeD_dn[OF wf_untilD_shape[OF wf]] by blast+
  let ?P = "\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)"
  let ?obs' = "obs_after obs is"
  have wfobs: "wf_obs_seq obs" using wf_temporal_shapeD_obs[OF wf_untilD_shape[OF wf]] by blast
  note batch = until_op_steps[OF conjI[OF core sm] legal legalts steps pin wfobs]
  have unio: "announced out \<union> until_set dn obs I
            = until_set (final_dn dn is) ?obs' I" using batch by blast
  have legb: "valid_outputs (until_set dn obs I)
                (length (sane_union (attrs 1) (attrs 2))) out" using batch by blast
  from batch obtain bi' ss' where
        vd: "{(v, i). oVal i v \<in> set out}
           = ?P ` (UNTIL I ?obs' attrs (oooverdicts \<pi> \<alpha> \<union> {(v, i). Val 1 i v \<in> set is})
                                       (oooverdicts \<pi> \<beta> \<union> {(v, i). Val 2 i v \<in> set is})
                  - UNTIL I obs attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>))"
    and sub: "UNTIL I obs attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)
            \<subseteq> UNTIL I ?obs' attrs (oooverdicts \<pi> \<alpha> \<union> {(v, i). Val 1 i v \<in> set is})
                                     (oooverdicts \<pi> \<beta> \<union> {(v, i). Val 2 i v \<in> set is})"
    by blast
  have A: "oooverdicts \<pi> \<alpha> \<union> {(v, i). Val (1 :: 2) i v \<in> set is} = oooverdicts \<pi>' \<alpha>"
    unfolding merge1 using mono1 by blast
  have B: "oooverdicts \<pi> \<beta> \<union> {(v, i). Val (2 :: 2) i v \<in> set is} = oooverdicts \<pi>' \<beta>"
    unfolding merge2 using mono2 by blast
  have vd': "{(v, i). oVal i v \<in> set out}
           = ?P ` (UNTIL I ?obs' attrs (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>)
                  - UNTIL I obs attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>))"
    using vd unfolding A B .
  have sub': "UNTIL I obs attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)
            \<subseteq> UNTIL I ?obs' attrs (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>)"
    using sub unfolding A B .
  have setsu: "set (sane_union (attrs 1) (attrs 2)) = set (attrs 2)"
    using fvS a1 a2 by auto
  have subattr: "set (attrs 2) \<subseteq> set (sane_union (attrs 1) (attrs 2))" using setsu by simp
  have lenS: "length w = length (attrs 2)"
    if mem: "(w, m) \<in> UNTIL I ?obs' attrs (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>)" for w m
  proof -
    obtain j where j: "(w, j) \<in> oooverdicts \<pi>' \<beta>" using UNTIL_fst_in_B[OF mem] by blast
    have "length w = length (fv_tra \<beta>)" by (rule oooverdicts_length[OF j])
    thus ?thesis unfolding a2 .
  qed
  have injP: "inj_on ?P (UNTIL I ?obs' attrs (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>))"
    by (rule inj_on_perm_pair[OF d2 subattr lenS])
  have imdiff: "?P ` (UNTIL I ?obs' attrs (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>)
                     - UNTIL I obs attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>))
              = ?P ` UNTIL I ?obs' attrs (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>)
              - ?P ` UNTIL I obs attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)"
    by (rule inj_on_image_set_diff[OF injP _ sub']) blast
  have spec: "oooverdicts \<pi>' (Until \<alpha> I \<beta>)
            = ?P ` UNTIL I ?obs' attrs (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>)"
    by (rule oooverdicts_Until_UNTIL[OF refl' fvS a1 a2])
  have spec0: "oooverdicts \<pi> (Until \<alpha> I \<beta>)
             = ?P ` UNTIL I obs attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)"
    by (rule oooverdicts_Until_UNTIL[OF refl fvS a1 a2])
  have fvUntil: "fv_tra (Until \<alpha> I \<beta>) = sane_union (attrs 1) (attrs 2)"
    unfolding a1 a2 by (simp add: fv_tra_def)
  have S0: "until_set dn obs I = compl_set \<pi> (Until \<alpha> I \<beta>)"
    by (rule until_ok_compl_set[OF refl dn1 dn2])
  have S1: "until_set (final_dn dn is) ?obs' I = compl_set \<pi>' (Until \<alpha> I \<beta>)"
    by (rule until_ok_compl_set[OF refl' chann1 chann2])
  have legal': "valid_outputs (compl_set \<pi> (Until \<alpha> I \<beta>)) (length (fv_tra (Until \<alpha> I \<beta>))) out"
    using legb unfolding S0 fvUntil .
  have disj: "announced out \<inter> compl_set \<pi> (Until \<alpha> I \<beta>) = {}"
    using announced_fresh[OF legal'] .
  show ?thesis unfolding step_ok_def
  proof (intro conjI)
    show "{(v, i). oVal i v \<in> set out} = oooverdicts \<pi>' (Until \<alpha> I \<beta>) - oooverdicts \<pi> (Until \<alpha> I \<beta>)"
      unfolding vd' imdiff spec spec0 ..
    show "announced out = compl_set \<pi>' (Until \<alpha> I \<beta>) - compl_set \<pi> (Until \<alpha> I \<beta>)"
      using unio disj unfolding S0 S1 by blast
    show "valid_outputs (compl_set \<pi> (Until \<alpha> I \<beta>)) (length (fv_tra (Until \<alpha> I \<beta>))) out"
      by (rule legal')
  qed
qed

end
