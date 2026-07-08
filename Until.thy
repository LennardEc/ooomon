theory Until
  imports
    Temporal
begin

(* wm_until_op: shared utility used by Until operator *)
definition wm_until_op :: "Interval.\<I> \<Rightarrow> obs_seq \<Rightarrow> tp \<Rightarrow> tp" where
  "wm_until_op I obs m_in = Inf {i. \<forall>l < m_in. enat (fst (approximate_ts l obs)) \<le> snd (approximate_ts i obs) + right I}"

text \<open>Forward run: the @{const SEQ} dual. The \<alpha>-run goes UP from the output tp @{term i}
  to (just below) the future \<beta>-anchor @{term j}, with @{term \<open>i \<le> j\<close>}.\<close>
definition SEQ_fut :: "('a list \<Rightarrow> 'a list) \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat \<times> nat) set" where
"SEQ_fut proj A B =
  {(v, i, j). i \<le> j \<and> (v, j) \<in> B \<and> (\<forall>k \<in> {i ..< j}. (proj v, k) \<in> A)}"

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

text \<open>Future dual of @{const region_subsumes}: outputs lie BELOW the tp-region (@{term \<open>i \<le> tp\<close>}),
  the \<alpha>-run is forward (@{term \<open>{i ..< tp}\<close>}), the qualification swaps the tp arguments.\<close>
definition "region_subsumes_fut proj I obs ooov\<alpha> v s \<longleftrightarrow>
  (\<forall>tp i. lowest_tp s \<le> tp \<and> tp \<le> highest_tp s \<and> i \<le> tp
          \<and> tp_qualifies I obs i tp
          \<and> (\<forall>k\<in>{i ..< tp}. (proj v, k) \<in> ooov\<alpha>)
     \<longrightarrow> lowest_out s \<le> i \<and> i \<le> highest_out s)"

definition "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v s \<longleftrightarrow>
    wf_Sat_pre Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v s \<and>
    ({lowest_out s .. highest_out s} =
        {i. \<exists>j. (v, i, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s
                \<and> tp_qualifies I obs i j}) \<and>
    region_subsumes_fut proj I obs ooov\<alpha> v s"

lemma wf_Sat_fut_imp_pre:
  "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v s \<Longrightarrow> wf_Sat_pre Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v s"
  by (simp add: wf_Sat_fut_def)

lemma tp_qualifies_contig_fut:
  assumes wf: "wf_obs_seq obs"
      and i12: "i1 \<le> i2" and i23: "i2 \<le> i3"
      and q1: "tp_qualifies I obs i1 j" and q3: "tp_qualifies I obs i3 j"
  shows "tp_qualifies I obs i2 j"
proof -
  have m12: "fst (approximate_ts i1 obs) \<le> fst (approximate_ts i2 obs)"
    using i12 wf approximate_ts_mono_wf local.wf unfolding wf_obs_seq_def
    by (simp add: approximate_ts_mono)
  have m23: "snd (approximate_ts i2 obs) \<le> snd (approximate_ts i3 obs)"
    using i23 wf approximate_ts_mono_wf local.wf unfolding wf_obs_seq_def
    by (simp add: approximate_ts_mono)
  have L: "left I = 0 \<or> snd (approximate_ts i2 obs) + enat (left I) \<le> enat (fst (approximate_ts j obs))"
    using q3 m23 unfolding tp_qualifies_def using add_mono_thms_linordered_semiring(1) by fastforce
  have R: "snd (approximate_ts j obs) \<le> enat (fst (approximate_ts i2 obs)) + right I"
    using q1 m12 unfolding tp_qualifies_def by (meson add_right_mono enat_ord_simps(1) order_trans)
  show ?thesis unfolding tp_qualifies_def using L R by simp
qed

lemma qual_band_fut_in_range:
  assumes wf: "wf_obs_seq obs"
  shows "in_range i (qual_band_fut I obs j r) \<longleftrightarrow> in_range i r \<and> tp_qualifies I obs i j"
proof (cases r)
  case Empty thus ?thesis by (simp add: qual_band_fut_def in_range_def)
next
  case (Range a b)
  let ?Q = "{i \<in> {a..b}. tp_qualifies I obs i j}"
  have finQ: "finite ?Q" by simp
  show ?thesis
  proof (cases "?Q = {}")
    case True
    have "\<not> (in_range i r \<and> tp_qualifies I obs i j)"
      using True unfolding Range in_range_def by auto
    thus ?thesis using True Range by (simp add: qual_band_fut_def in_range_def)
  next
    case False
    have qb: "qual_band_fut I obs j r = Ranges.Range (Min ?Q) (Max ?Q)"
      using False Range by (simp add: qual_band_fut_def Let_def)
    have minQ: "Min ?Q \<in> ?Q" by (rule Min_in[OF finQ False])
    have maxQ: "Max ?Q \<in> ?Q" by (rule Max_in[OF finQ False])
    show ?thesis
    proof
      assume "in_range i (qual_band_fut I obs j r)"
      hence bnds: "Min ?Q \<le> i" "i \<le> Max ?Q" unfolding qb in_range_def by auto
      have qi: "tp_qualifies I obs i j"
        using tp_qualifies_contig_fut[OF wf bnds(1) bnds(2)] minQ maxQ by auto
      have "a \<le> Min ?Q" "Max ?Q \<le> b" using minQ maxQ by auto
      hence "in_range i r" using bnds Range by (simp add: in_range_def)
      thus "in_range i r \<and> tp_qualifies I obs i j" using qi by simp
    next
      assume "in_range i r \<and> tp_qualifies I obs i j"
      hence "i \<in> ?Q" unfolding Range in_range_def by auto
      hence "Min ?Q \<le> i \<and> i \<le> Max ?Q" using finQ by auto
      thus "in_range i (qual_band_fut I obs j r)" unfolding qb in_range_def by simp
    qed
  qed
qed

lemma qual_band_fut_le:
  assumes q: "qual_band_fut I obs j r = Ranges.Range l u"
  shows "l \<le> u"
proof (cases r)
  case Empty thus ?thesis using q by (simp add: qual_band_fut_def)
next
  case (Range a b)
  let ?Q = "{i \<in> {a..b}. tp_qualifies I obs i j}"
  have fin: "finite ?Q" by simp
  have ne: "?Q \<noteq> {}" and leq: "l = Min ?Q" and ueq: "u = Max ?Q"
    using q Range by (auto simp: qual_band_fut_def Let_def split: if_splits)
  have "Min ?Q \<le> Max ?Q" using Min_le[OF fin Max_in[OF fin ne]] .
  thus ?thesis using leq ueq by simp
qed

lemma qual_band_fut_run_mono:
  assumes q: "qual_band_fut I obs j (Ranges.Range a x) = Ranges.Range l u"
      and a'a: "a' \<le> a" and xx': "x \<le> x'"
  shows "\<exists>l' u'. qual_band_fut I obs j (Ranges.Range a' x') = Ranges.Range l' u' \<and> l' \<le> l \<and> u \<le> u'"
proof -
  let ?Q = "{i \<in> {a..x}. tp_qualifies I obs i j}"
  let ?Q' = "{i \<in> {a'..x'}. tp_qualifies I obs i j}"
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

text \<open>Future anchor-monotonicity: as the future anchor @{term j} grows, the qualifying band shifts UP
  (same conclusion direction as Past, but the proof swaps which qualification feeds which bound).\<close>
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
  have lq: "tp_qualifies I obs l j"
    using qual_band_fut_in_range[OF wfobs] lmem by auto
  have l'q: "tp_qualifies I obs l' j'" and l'r: "in_range l' r"
    using qual_band_fut_in_range[OF wfobs] l'mem by auto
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
      using l'q unfolding tp_qualifies_def by auto
    ultimately show ?thesis by (meson order_trans)
  qed
  have l'qj: "tp_qualifies I obs l' j" unfolding tp_qualifies_def using low up by simp
  have "in_range l' (qual_band_fut I obs j r)"
    using qual_band_fut_in_range[OF wfobs] l'qj l'r by auto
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
  have uq: "tp_qualifies I obs u j" and ur: "in_range u r"
    using qual_band_fut_in_range[OF wfobs] umem by auto
  have l'q: "tp_qualifies I obs l' j'" using qual_band_fut_in_range[OF wfobs] l'mem by auto
  have l'u: "l' \<le> u" using qual_band_fut_le[OF qb'] uu' by simp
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
      using l'q unfolding tp_qualifies_def by auto
    moreover have "enat (fst (approximate_ts l' obs)) \<le> enat (fst (approximate_ts u obs))"
      using mwf[of l' u] l'u by auto
    ultimately show ?thesis by (meson add_right_mono order_trans)
  qed
  have uqj': "tp_qualifies I obs u j'" unfolding tp_qualifies_def using low up by simp
  have "in_range u (qual_band_fut I obs j' r)"
    using qual_band_fut_in_range[OF wfobs] uqj' ur by auto
  hence "u \<le> u'" using qb' by (simp add: in_range_def)
  with uu' show False by simp
qed

text \<open>Future dual of @{const sat_endpoints_ok}. The qual_band_fut is taken over the Future output
  range @{term \<open>Ranges.Range (seq s) (highest_tp s)\<close>} (= update_sat's Future clamp [seq, highest_tp]):
  the lowest_tp anchor supplies the lower edge (clamped UP to @{term \<open>seq s\<close>}), the highest_tp anchor
  the upper edge (clamped DOWN to @{term \<open>highest_tp s\<close>}).\<close>
definition sat_endpoints_ok_fut :: "Interval.\<I> \<Rightarrow> obs_seq \<Rightarrow> Sat \<Rightarrow> bool" where
  "sat_endpoints_ok_fut I obs s \<longleftrightarrow>
     (\<exists>a1 b1 a2 b2.
        qual_band_fut I obs (lowest_tp s) (Ranges.Range (seq s) (highest_tp s)) = Range a1 b1 \<and>
        qual_band_fut I obs (highest_tp s) (Ranges.Range (seq s) (highest_tp s)) = Range a2 b2 \<and>
        lowest_out s = max a1 (seq s) \<and>
        highest_out s = min b2 (highest_tp s) \<and>
        a2 \<le> highest_out s)"


text \<open>Future dual of @{const wf_Sats}. active sorted/non-overlapping by tp-region (mode Future for
  overlap); each active Sat is @{const wf_Sat_fut} + @{const sat_endpoints_ok_fut}; the \<alpha>-runs go the
  Future way (parked: @{term \<open>{sequence s..beta_tp s - 1}\<close>}; active: @{term \<open>{highest_out s..highest_tp s - 1}\<close>});
  the SEQ_fut coverage dispatch uses the swapped qualification. (Run ranges provisional pending the
  maintenance proofs.)\<close>
definition "wf_Sats_fut proj I obs ooov\<alpha> ooov\<beta> v sats \<longleftrightarrow>
  (\<forall>s \<in> set (active sats). wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v s) \<and>
  sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (active sats) \<and>
  sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) (parked sats) \<and>
  \<not> overlap (active sats) Temporal.Future \<and>
  (\<forall>s \<in> set (active sats). sat_endpoints_ok_fut I obs s) \<and>
  (\<forall>s \<in> set (parked sats). \<forall>k \<in> {sequence s ..< beta_tp s}. (proj v, k) \<in> ooov\<alpha>) \<and>
  (\<forall>s \<in> set (parked sats). (v, beta_tp s) \<in> ooov\<beta>) \<and>
  (\<forall>i j. (v, i, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<longrightarrow>
    (if \<exists>i'. (v, i', j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs i' j
     then \<exists>s \<in> set (active sats). j \<in> {lowest_tp s..highest_tp s}
     else \<exists>s \<in> set (parked sats). beta_tp s = j)) \<and>
  (\<forall>s \<in> set (active sats). \<forall>k \<in> {highest_out s ..< highest_tp s}. (proj v, k) \<in> ooov\<alpha>)"

lemma obs_cover_mem_inside:
  assumes wf: "wf_obs_seq obs"
  shows "obs_cover k obs \<in> set obs" and "inside_tp k (obs_cover k obs)"
  using wf_obs_seq_find[OF wf, of k] by (metis find_Some_iff nth_mem) (metis find_Some_iff wf wf_obs_seq_find)

lemma approximate_ts_lo_le_hi:
  assumes wf: "wf_obs_seq obs"
  shows "enat (fst (approximate_ts i obs)) \<le> snd (approximate_ts i obs)"
proof -
  have m: "obs_cover i obs \<in> set obs" by (rule obs_cover_mem_inside(1)[OF wf])
  have ins: "inside_tp i (obs_cover i obs)" by (rule obs_cover_mem_inside(2)[OF wf])
  have eq: "approximate_ts i obs = to_ts_range (obs_cover i obs)" by (rule approximate_ts_cover[OF wf ins m])
  have wfe: "wf_obs (obs_cover i obs)" using wf m by (auto simp: wf_obs_seq_def list_all_iff)
  show ?thesis unfolding eq by (rule wf_obs_ts_le[OF wfe])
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
      using conjunct1[OF approximate_ts_mono[OF wf lj]] by simp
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

(* ===== Future operator-correctness toolkit (discharges until_op_steps) ===== *)

text \<open>Future dual of @{thm [source] compute_sat_Inr_shape}: the Sat that @{const compute_sat} builds at
  @{const Temporal.Future} (post eager-\<infinity> switch) has reach @{term \<open>low (get_pseq Temporal.Future i pseq)\<close>}
  (the downward run end) and output hull = the @{const qual_band_fut} edges.\<close>
lemma compute_sat_Inr_shape_fut:
  assumes "compute_sat Temporal.Future i I obs pseq = (Inr sat, r)"
  shows "sat = Sat i i (low (get_pseq Temporal.Future i pseq)) (low r) (up r) \<and>
         r = qual_band_fut I obs i (get_pseq Temporal.Future i pseq) \<and>
         low r \<le> up r"
proof -
  from assms
  have rov: "r = qual_band_fut I obs i (get_pseq Temporal.Future i pseq)"
    and sat: "sat = Sat i i (low (get_pseq Temporal.Future i pseq)) (low r) (up r)"
    and ne:  "r \<noteq> Empty"
    by (auto simp: compute_sat_def Let_def split: if_splits)
  have "low r \<le> up r"
  proof (cases r)
    case Empty thus ?thesis using ne by simp
  next
    case (Range l u)
    hence "qual_band_fut I obs i (get_pseq Temporal.Future i pseq) = Ranges.Range l u" using rov by simp
    thus ?thesis using Range qual_band_fut_le by fastforce
  qed
  with rov sat show ?thesis by blast
qed

text \<open>Future dual of @{thm [source] cs_Cons}: cons-recursion of @{const collect_seq} at @{const Temporal.Future}
  (downward, cmp @{term \<open>tp - 1 = x\<close>}). Reuses the mode-generic @{thm [source] collect_seq_acc}.\<close>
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

text \<open>Future dual of @{thm [source] cs_index_mem}: a tp in the collected downward run is in the list.\<close>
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

text \<open>Future dual of @{thm [source] cs_run_complete}: a consecutive DOWNWARD run present in a
  descending (sorted (rev xs)) distinct list is collected. Uses the collect_seq gotchas.\<close>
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

text \<open>Future payoff: a tp in the downward run of the FIXED (rev-sorted) get_pseq is an \<alpha>-member.\<close>
lemma get_pseq_run_alpha_fut:
  assumes "set pseq = {j. (proj v, j) \<in> ooov\<alpha>}"
      and "j < tp" and "low (get_pseq Temporal.Future tp pseq) \<le> j"
  shows "(proj v, j) \<in> ooov\<alpha>"
proof -
  have "tp - length (collect_seq Temporal.Future tp (filter (\<lambda>i. i < tp) (rev (sort pseq))) (\<lambda>i y. i - 1 = y) []) \<le> j"
    using assms(3) by (simp add: get_pseq_def)
  from cs_index_mem_fut[OF assms(2) this] have "j \<in> set (filter (\<lambda>i. i < tp) (rev (sort pseq)))" .
  then have "j \<in> set pseq" by auto
  with assms(1) show ?thesis by auto
qed

text \<open>Future converse: a downward run of \<alpha>-members reaches at least to the get_pseq lower bound.\<close>
lemma get_pseq_run_complete_fut:
  assumes inv: "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and dist: "distinct pseq"
      and run: "\<forall>k. j \<le> k \<and> k < tp \<longrightarrow> (proj v, k) \<in> ooov\<alpha>"
  shows "low (get_pseq Temporal.Future tp pseq) \<le> j"
proof -
  let ?xs = "filter (\<lambda>i. i < tp) (rev (sort pseq))"
  have srt: "sorted (rev ?xs)" by (simp add: rev_filter sorted_filter)
  have dst: "distinct ?xs" using dist by simp
  have lt: "\<forall>x\<in>set ?xs. x < tp" by auto
  have cov: "\<forall>k. j \<le> k \<and> k < tp \<longrightarrow> k \<in> set ?xs"
    using run inv by auto
  from cs_run_complete_fut[OF srt dst lt cov]
  have "tp - length (collect_seq Temporal.Future tp ?xs (\<lambda>i y. i - 1 = y) []) \<le> j" .
  thus ?thesis by (simp add: get_pseq_def)
qed

lemma low_get_pseq_Future_le: "low (get_pseq Temporal.Future tp pseq) \<le> tp"
  by (simp add: get_pseq_def)

text \<open>Future dual of @{thm [source] wf_Sat_pre_Past_unfold}: outputs lie BELOW the tp-region
  (lowest_out \<le> lowest_tp, seq \<le> lowest_tp), the run extends DOWN over {seq .. lowest_tp - 1}.\<close>
lemma wf_Sat_pre_Future_unfold:
  "wf_Sat_pre Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v s \<longleftrightarrow>
   lowest_tp s \<le> highest_tp s \<and> lowest_out s \<le> highest_out s \<and>
   seq s \<le> highest_tp s \<and> lowest_out s \<le> lowest_tp s \<and>
   highest_out s \<le> highest_tp s \<and> seq s \<le> lowest_out s \<and>
   (v, lowest_tp s) \<in> ooov\<beta> \<and> (v, highest_tp s) \<in> ooov\<beta> \<and>
   (\<forall>i\<in>{lowest_tp s + 1 .. highest_tp s - 1}. (proj v, i) \<in> ooov\<alpha> \<or> (v, i) \<in> ooov\<beta>) \<and>
   (\<forall>i\<in>{seq s ..< lowest_tp s}. (proj v, i) \<in> ooov\<alpha>)"
  by (auto simp: wf_Sat_pre_def)

text \<open>Future dual of @{thm [source] wf_Sat_pre_imp_wf}: assemble @{const wf_Sat_fut} from its three parts.\<close>
lemma wf_Sat_pre_imp_wf_fut:
  assumes "wf_Sat_pre Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v s"
      and "{lowest_out s .. highest_out s} =
            {i. \<exists>j. (v, i, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s
                    \<and> tp_qualifies I obs i j}"
      and "region_subsumes_fut proj I obs ooov\<alpha> v s"
    shows "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v s"
  using assms by (simp add: wf_Sat_fut_def)

text \<open>Future keystone — dual of @{thm [source] compute_sat_Inr_wf_Sat}: the Sat that compute_sat
  builds at Temporal.Future (post eager-\<infinity> switch + get_pseq fix) is @{const wf_Sat_fut}.\<close>
lemma compute_sat_Inr_wf_Sat_fut:
  assumes cs:   "compute_sat Temporal.Future i I obs pseq = (Inr lone, ov)"
      and wfobs: "wf_obs_seq obs"
      and inv:  "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and dist: "distinct pseq"
  shows "wf_Sat_fut proj I obs ooov\<alpha> (insert (v,i) ooov\<beta>) v lone"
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
    have "in_range q ov \<longleftrightarrow> in_range q (get_pseq Temporal.Future i pseq) \<and> tp_qualifies I obs q i"
      unfolding ov_eq by (rule qual_band_fut_in_range[OF wfobs])
    also have "\<dots> \<longleftrightarrow> (?S \<le> q \<and> q \<le> i \<and> tp_qualifies I obs q i)" using inr by blast
    finally show "in_range q ov \<longleftrightarrow> (?S \<le> q \<and> q \<le> i \<and> tp_qualifies I obs q i)" .
  qed
  have lo_mem: "in_range lo ov" and hi_mem: "in_range hi ov"
    using ov_R lohi low_ov up_ov by (simp_all add: in_range_def)
  have Slo: "?S \<le> low ov" and loi: "low ov \<le> i" using memiff[of lo] lo_mem low_ov by simp_all
  have Shi: "?S \<le> up ov" and hii: "up ov \<le> i" using memiff[of hi] hi_mem up_ov by simp_all
  have alpha: "\<And>k. k < i \<Longrightarrow> ?S \<le> k \<Longrightarrow> (proj v, k) \<in> ooov\<alpha>"
    using inv by (rule get_pseq_run_alpha_fut)
  have complete: "\<And>q. q \<le> i \<Longrightarrow> (\<forall>k\<in>{q..<i}. (proj v, k) \<in> ooov\<alpha>) \<Longrightarrow> ?S \<le> q"
  proof -
    fix q assume "q \<le> i" and run: "\<forall>k\<in>{q..<i}. (proj v, k) \<in> ooov\<alpha>"
    have "\<forall>k. q \<le> k \<and> k < i \<longrightarrow> (proj v, k) \<in> ooov\<alpha>" using run by auto
    thus "?S \<le> q" by (rule get_pseq_run_complete_fut[where proj=proj and v=v, OF inv dist])
  qed
  have ext: "\<forall>k\<in>{?S..<i}. (proj v, k) \<in> ooov\<alpha>" using alpha by auto
  have pre: "wf_Sat_pre Temporal.Future proj I obs ooov\<alpha> (insert (v,i) ooov\<beta>) v lone"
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
      have Sq: "?S \<le> q" using qi run by (rule complete)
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
    have Sq: "?S \<le> q" using qi run' by (rule complete)
    have "in_range q ov" using memiff Sq qi ir tpi by auto
    thus "low ov \<le> q \<and> q \<le> up ov" using ov_R low_ov up_ov by (simp add: in_range_def)
  qed
  show ?thesis using pre out rs by (rule wf_Sat_pre_imp_wf_fut)
qed

text \<open>Future dual of @{thm [source] compute_sat_Inr_wf_Sat_mem}: when the \<beta> is already present.\<close>
lemma compute_sat_Inr_wf_Sat_mem_fut:
  assumes cs:   "compute_sat Temporal.Future i I obs pseq = (Inr lone, ov)"
      and wfobs: "wf_obs_seq obs"
      and inv:  "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and dist: "distinct pseq"
      and mem:  "(v, i) \<in> ooov\<beta>"
  shows "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v lone"
proof -
  have e: "insert (v, i) ooov\<beta> = ooov\<beta>" using mem by blast
  have "wf_Sat_fut proj I obs ooov\<alpha> (insert (v, i) ooov\<beta>) v lone"
    using cs wfobs inv dist by (rule compute_sat_Inr_wf_Sat_fut)
  thus ?thesis using e by simp
qed

text \<open>Future dual of @{thm [source] is_connected_mono}: connection survives widening the FIRST Sat.
  tp-interval is [seq, highest_tp] (seq the downward reach); +1 sits on highest_tp, no underflow.\<close>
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

text \<open>Future dual of @{thm [source] is_connected_mono_snd}: widening the SECOND Sat.\<close>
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

text \<open>Future dual of @{thm [source] is_connected_PastD'}: extract the four overlap inequalities.\<close>
lemma is_connected_FutureD':
  assumes "seq a \<le> highest_tp a" "lowest_out a \<le> highest_out a"
      and "seq b \<le> highest_tp b" "lowest_out b \<le> highest_out b"
      and "is_connected Temporal.Future a b"
  shows "seq a \<le> highest_tp b \<and> seq b \<le> highest_tp a + 1 \<and>
         lowest_out a \<le> highest_out b \<and> lowest_out b \<le> highest_out a + 1"
  using assms by (auto simp: is_connected_def future_overlap_pair_def wf_overlapping_def min_def max_def)

text \<open>Future dual of @{const active_beta}: a \<beta>-tp i is active if some output i' \<le> i forms a
  SEQ_fut ending at i and qualifies (Future tp-arg order i' i).\<close>
definition "active_beta_fut proj ooov\<alpha> ooov\<beta> I obs v i \<longleftrightarrow>
  (\<exists>i'. (v, i', i) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs i' i)"

text \<open>⭐ Future dual of @{thm [source] gap_subsume_dir} — the FIRST non-mechanical mirror.
  A gap anchor tp \<in> (highest_tp x, lowest_tp y) with output i \<le> tp is covered by the UPPER Sat y's
  DOWNWARD reach (reach: seq y \<le> tp), re-anchoring i to lowest_tp y (case i \<ge> lowest_out y) or to
  highest_tp x (case i < lowest_out y).  x\<leftrightarrow>y roles swap vs Past; tp_qualifies args are output-first.\<close>
lemma gap_subsume_dir_fut:
  assumes wfx:  "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v x"
      and wfy:  "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v y"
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
    by (auto simp: wf_Sat_fut_def wf_Sat_pre_def)
  from wfy have y_out: "{lowest_out y .. highest_out y} =
      {i. \<exists>j. (v,i,j)\<in>SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> lowest_tp y \<le> j \<and> j \<le> highest_tp y \<and> tp_qualifies I obs i j}"
    by (simp add: wf_Sat_fut_def)
  from wfx have xbeta: "(v, highest_tp x) \<in> ooov\<beta>" and xlohi: "lowest_out x \<le> highest_out x"
    and xtp: "lowest_tp x \<le> highest_tp x" and xouthi: "highest_out x \<le> highest_tp x"
    by (auto simp: wf_Sat_fut_def wf_Sat_pre_def)
  from wfx have x_out: "{lowest_out x .. highest_out x} =
      {i. \<exists>j. (v,i,j)\<in>SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> lowest_tp x \<le> j \<and> j \<le> highest_tp x \<and> tp_qualifies I obs i j}"
    by (simp add: wf_Sat_fut_def)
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
      moreover have "snd (approximate_ts jy obs) \<le> enat (fst (approximate_ts (lowest_out y) obs)) + right I"
        using jy(4) unfolding tp_qualifies_def by auto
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
      moreover have "snd (approximate_ts tp obs) \<le> enat (fst (approximate_ts i obs)) + right I"
        using ir unfolding tp_qualifies_def by auto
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

text \<open>Future dual of @{thm [source] is_connected_eq_output_overlap}: connection \<equiv> output-overlap.
  Needs the corrected bound seq \<le> lowest_out so the output-interval \<subseteq> tp-overlap-region [seq,highest_tp].\<close>
lemma is_connected_eq_output_overlap_fut:
  assumes "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v a"
      and "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v b"
  shows "is_connected Temporal.Future a b =
         (lowest_out a \<le> highest_out b \<and> lowest_out b \<le> highest_out a + 1)"
proof -
  from assms(1) have ba: "seq a \<le> lowest_out a" "highest_out a \<le> highest_tp a"
      "seq a \<le> highest_tp a" "lowest_out a \<le> highest_out a"
    by (auto simp: wf_Sat_fut_def wf_Sat_pre_def)
  from assms(2) have bb: "seq b \<le> lowest_out b" "highest_out b \<le> highest_tp b"
      "seq b \<le> highest_tp b" "lowest_out b \<le> highest_out b"
    by (auto simp: wf_Sat_fut_def wf_Sat_pre_def)
  show ?thesis
    using ba bb
    by (auto simp: is_connected_def future_overlap_pair_def wf_overlapping_def min_def max_def)
qed

text \<open>Future dual of @{thm [source] wf_Sat_output_witness}: extract a SEQ_fut witness for an output i.\<close>
lemma wf_Sat_output_witness_fut:
  assumes "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v s"
      and "lowest_out s \<le> i" "i \<le> highest_out s"
  shows "\<exists>j. (v, i, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s
             \<and> tp_qualifies I obs i j"
proof -
  from assms(1) have "{lowest_out s..highest_out s}
    = {i. \<exists>j. (v,i,j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s
              \<and> tp_qualifies I obs i j}"
    by (simp add: wf_Sat_fut_def)
  with assms(2,3) show ?thesis by auto
qed

text \<open>Future dual of @{thm [source] approximation_subsume}: tp_qualifies is convex in the ANCHOR (the
  SECOND arg for Future): j1 \<le> j \<le> j2 with i qualifying both endpoints \<Longrightarrow> i qualifies j.\<close>
lemma approximation_subsume_fut:
  assumes wf: "wf_obs_seq obs" and jle1: "j1 \<le> j" and jle2: "j \<le> j2"
      and q1: "tp_qualifies I obs i j1"
      and q2: "tp_qualifies I obs i j2"
  shows "tp_qualifies I obs i j"
proof -
  have m1: "fst (approximate_ts j1 obs) \<le> fst (approximate_ts j obs)"
           "snd (approximate_ts j1 obs) \<le> snd (approximate_ts j obs)"
    using approximate_ts_mono_wf[OF wf jle1] by auto
  have m2: "fst (approximate_ts j obs) \<le> fst (approximate_ts j2 obs)"
           "snd (approximate_ts j obs) \<le> snd (approximate_ts j2 obs)"
    using approximate_ts_mono_wf[OF wf jle2] by auto
  have L: "left I = 0 \<or> snd (approximate_ts i obs) + enat (left I) \<le> enat (fst (approximate_ts j obs))"
  proof (cases "left I = 0")
    case True thus ?thesis by simp
  next
    case False
    hence "snd (approximate_ts i obs) + enat (left I) \<le> enat (fst (approximate_ts j1 obs))"
      using q1 unfolding tp_qualifies_def by auto
    moreover have "enat (fst (approximate_ts j1 obs)) \<le> enat (fst (approximate_ts j obs))"
      using m1(1) by simp
    ultimately show ?thesis by (meson order_trans)
  qed
  have R: "snd (approximate_ts j obs) \<le> enat (fst (approximate_ts i obs)) + right I"
  proof -
    have "snd (approximate_ts j obs) \<le> snd (approximate_ts j2 obs)"
      using m2(2) by simp
    moreover have "snd (approximate_ts j2 obs) \<le> enat (fst (approximate_ts i obs)) + right I"
      using q2 unfolding tp_qualifies_def by auto
    ultimately show ?thesis by (meson order_trans)
  qed
  show ?thesis unfolding tp_qualifies_def using L R by simp
qed

text \<open>⭐ Future dual of @{thm [source] wf_Sat_region_output_order} (non-mechanical): for tp-ordered
  non-connected A (below), B (above), outputs are ordered highest_out A < lowest_out B.  By contradiction:
  if reversed, re-anchor lowest_out A to lowest_tp B using B's DOWNWARD run (seq B \<le> lowest_out A).\<close>
lemma wf_Sat_region_output_order_fut:
  assumes wfA: "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v A"
      and wfB: "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v B"
      and wfobs: "wf_obs_seq obs"
      and reg:  "highest_tp A < lowest_tp B"
      and nc:   "\<not> is_connected Temporal.Future A B"
  shows "highest_out A < lowest_out B"
proof (rule ccontr)
  assume notlt: "\<not> highest_out A < lowest_out B"
  from nc is_connected_eq_output_overlap_fut[OF wfA wfB]
  have "\<not> (lowest_out A \<le> highest_out B \<and> lowest_out B \<le> highest_out A + 1)" by simp
  with notlt have loAgt: "highest_out B < lowest_out A" by simp
  from wfB have Bout: "{lowest_out B..highest_out B} =
       {i. \<exists>j. (v,i,j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> lowest_tp B \<le> j \<and> j \<le> highest_tp B
               \<and> tp_qualifies I obs i j}"
    and Bbeta: "(v, lowest_tp B) \<in> ooov\<beta>"
    and Bbe: "\<forall>k\<in>{seq B..<lowest_tp B}. (proj v,k) \<in> ooov\<alpha>"
    and BlhB: "lowest_out B \<le> highest_out B" and BseqloB: "seq B \<le> lowest_out B"
    and Bltht: "lowest_tp B \<le> highest_tp B" by (auto simp: wf_Sat_fut_def wf_Sat_pre_def)
  from wfA have Alh: "lowest_out A \<le> highest_out A" and Aohht: "highest_out A \<le> highest_tp A"
    by (auto simp: wf_Sat_fut_def wf_Sat_pre_def)
  from wf_Sat_output_witness_fut[OF wfA order_refl Alh] obtain jA where
    jA: "(v, lowest_out A, jA) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta>" "lowest_tp A \<le> jA" "jA \<le> highest_tp A"
        "tp_qualifies I obs (lowest_out A) jA" by auto
  from wf_Sat_output_witness_fut[OF wfB BlhB order_refl] obtain jB where
    jB: "(v, highest_out B, jB) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta>" "lowest_tp B \<le> jB" "jB \<le> highest_tp B"
        "tp_qualifies I obs (highest_out B) jB" by auto
  note mwf = approximate_ts_mono_wf[OF wfobs]
  have jAjB: "jA \<le> jB" using jA(3) reg jB(2) by simp
  have tqjB: "tp_qualifies I obs (lowest_out A) jB"
  proof -
    have low: "left I = 0 \<or> snd (approximate_ts (lowest_out A) obs) + enat (left I) \<le> enat (fst (approximate_ts jB obs))"
    proof (cases "left I = 0")
      case True thus ?thesis by simp
    next
      case False
      have "snd (approximate_ts (lowest_out A) obs) + enat (left I) \<le> enat (fst (approximate_ts jA obs))"
        using jA(4) False unfolding tp_qualifies_def by auto
      moreover have "enat (fst (approximate_ts jA obs)) \<le> enat (fst (approximate_ts jB obs))"
        using mwf[of jA jB] jAjB by auto
      ultimately show ?thesis by (meson order_trans)
    qed
    have up: "snd (approximate_ts jB obs) \<le> enat (fst (approximate_ts (lowest_out A) obs)) + right I"
    proof -
      have "snd (approximate_ts jB obs) \<le> enat (fst (approximate_ts (highest_out B) obs)) + right I"
        using jB(4) unfolding tp_qualifies_def by auto
      moreover have "enat (fst (approximate_ts (highest_out B) obs)) \<le> enat (fst (approximate_ts (lowest_out A) obs))"
        using mwf[of "highest_out B" "lowest_out A"] loAgt by auto
      ultimately show ?thesis by (meson add_right_mono order_trans)
    qed
    show ?thesis unfolding tp_qualifies_def using low up by simp
  qed
  have jAltB: "jA \<le> lowest_tp B" using jA(3) reg by simp
  have ltBjB: "lowest_tp B \<le> jB" using jB(2) by simp
  have tqB: "tp_qualifies I obs (lowest_out A) (lowest_tp B)"
    using approximation_subsume_fut[OF wfobs jAltB ltBjB jA(4) tqjB] .
  have loA_lt: "lowest_out A \<le> lowest_tp B" using Alh Aohht reg by linarith
  have seqB_loA: "seq B \<le> lowest_out A" using BseqloB BlhB loAgt by linarith
  have areach: "\<forall>k\<in>{lowest_out A..<lowest_tp B}. (proj v,k) \<in> ooov\<alpha>"
    using Bbe seqB_loA by auto
  have "(v, lowest_out A, lowest_tp B) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta>"
    using loA_lt Bbeta areach by (auto simp: SEQ_fut_def)
  with tqB Bltht Bout have "lowest_out A \<in> {lowest_out B..highest_out B}" by auto
  thus False using loAgt by simp
qed

text \<open>Future dual of @{thm [source] sorted_wrt_output_ordered}: tp-ordering \<Rightarrow> output-ordering.\<close>
lemma sorted_wrt_output_ordered_fut:
  assumes "\<forall>x\<in>set xs. wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v x"
      and "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) xs"
      and "\<not> overlap xs Temporal.Future"
      and "wf_obs_seq obs"
  shows "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) xs"
  using assms
proof (induct xs rule: induct_list012)
  case 1 thus ?case by simp
next
  case (2 x) thus ?case by simp
next
  case (3 x y rest)
  have wfx: "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v x" using "3.prems"(1) by simp
  have wfy: "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v y" using "3.prems"(1) by simp
  have reg: "highest_tp x < lowest_tp y" using "3.prems"(2) by simp
  have nc: "\<not> is_connected Temporal.Future x y" using "3.prems"(3) by simp
  have hoxloy: "highest_out x < lowest_out y"
    by (rule wf_Sat_region_output_order_fut[OF wfx wfy "3.prems"(4) reg nc])
  have ih: "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) (y # rest)"
  proof (rule "3.hyps")
    show "\<forall>x\<in>set (y#rest). wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v x" using "3.prems"(1) by simp
    show "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (y#rest)" using "3.prems"(2) by simp
    show "\<not> overlap (y#rest) Temporal.Future" using "3.prems"(3) by simp
    show "wf_obs_seq obs" using "3.prems"(4) .
  qed
  have wfylh: "lowest_out y \<le> highest_out y" using wfy by (auto simp: wf_Sat_fut_def wf_Sat_pre_def)
  have "\<forall>w\<in>set (y#rest). highest_out x < lowest_out w"
  proof
    fix w assume "w \<in> set (y#rest)"
    then consider "w = y" | "w \<in> set rest" by auto
    thus "highest_out x < lowest_out w"
    proof cases
      case 1 thus ?thesis using hoxloy by simp
    next
      case 2
      have "highest_out y < lowest_out w" using ih 2 by auto
      thus ?thesis using hoxloy wfylh by simp
    qed
  qed
  with ih show ?case by simp
qed

text \<open>Future dual of @{thm [source] active_output_gap}: tp-ordering \<Rightarrow> STRICT output gap (\<ge>2).\<close>
lemma active_output_gap_fut:
  assumes "\<forall>x\<in>set xs. wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v x"
      and "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) xs"
      and "\<not> overlap xs Temporal.Future"
      and "wf_obs_seq obs"
  shows "sorted_wrt (\<lambda>x y. Suc (highest_out x) < lowest_out y) xs"
  using assms
proof (induct xs rule: induct_list012)
  case 1 thus ?case by simp
next
  case (2 x) thus ?case by simp
next
  case (3 x y rest)
  have wfx: "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v x" using "3.prems"(1) by simp
  have wfy: "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v y" using "3.prems"(1) by simp
  have reg: "highest_tp x < lowest_tp y" using "3.prems"(2) by simp
  have nc: "\<not> is_connected Temporal.Future x y" using "3.prems"(3) by simp
  have hoxloy: "highest_out x < lowest_out y"
    by (rule wf_Sat_region_output_order_fut[OF wfx wfy "3.prems"(4) reg nc])
  have wfxlo: "lowest_out x \<le> highest_out x" using wfx by (auto simp: wf_Sat_fut_def wf_Sat_pre_def)
  have wfylo: "lowest_out y \<le> highest_out y" using wfy by (auto simp: wf_Sat_fut_def wf_Sat_pre_def)
  have e: "is_connected Temporal.Future x y = (lowest_out x \<le> highest_out y \<and> lowest_out y \<le> highest_out x + 1)"
    by (rule is_connected_eq_output_overlap_fut[OF wfx wfy])
  have gap2: "Suc (highest_out x) < lowest_out y"
  proof -
    from nc e have nco: "\<not> (lowest_out x \<le> highest_out y \<and> lowest_out y \<le> highest_out x + 1)" by simp
    have loxhoy: "lowest_out x \<le> highest_out y" using wfxlo hoxloy wfylo by linarith
    from nco loxhoy have "\<not> (lowest_out y \<le> highest_out x + 1)" by blast
    thus ?thesis by simp
  qed
  have ih: "sorted_wrt (\<lambda>x y. Suc (highest_out x) < lowest_out y) (y # rest)"
  proof (rule "3.hyps")
    show "\<forall>x\<in>set (y#rest). wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v x" using "3.prems"(1) by simp
    show "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (y#rest)" using "3.prems"(2) by simp
    show "\<not> overlap (y#rest) Temporal.Future" using "3.prems"(3) by simp
    show "wf_obs_seq obs" using "3.prems"(4) .
  qed
  have "\<forall>w\<in>set (y#rest). Suc (highest_out x) < lowest_out w"
  proof
    fix w assume "w \<in> set (y#rest)"
    then consider "w = y" | "w \<in> set rest" by auto
    thus "Suc (highest_out x) < lowest_out w"
    proof cases
      case 1 thus ?thesis using gap2 by simp
    next
      case 2
      have "Suc (highest_out y) < lowest_out w" using ih 2 by auto
      thus ?thesis using gap2 wfylo by linarith
    qed
  qed
  with ih show ?case by simp
qed

text \<open>Future chain_merge bounds (lt/ht/lo/ho are mode-independent — only seq differs in merge_sat).\<close>
lemma chain_merge_lowest_tp_fut:
  "lowest_tp (fst (chain_merge Temporal.Future sat xs acc)) = fold min (map lowest_tp xs) (lowest_tp sat)"
proof (induct xs arbitrary: sat acc)
  case Nil thus ?case by simp
next
  case (Cons x xs)
  obtain sat' out' where m: "merge_sat Temporal.Future sat x = (sat', out')"
    by (cases "merge_sat Temporal.Future sat x") auto
  have sat'_eq: "sat' = Sat (min (lowest_tp sat) (lowest_tp x)) (max (highest_tp sat) (highest_tp x)) (min (seq sat) (seq x)) (min (lowest_out sat) (lowest_out x)) (max (highest_out sat) (highest_out x))"
    using m by (simp add: merge_sat_def)
  have "lowest_tp (fst (chain_merge Temporal.Future sat (x#xs) acc)) = fold min (map lowest_tp xs) (lowest_tp sat')"
    using Cons.hyps by (simp add: m)
  thus ?case by (simp add: sat'_eq min.commute)
qed

lemma chain_merge_highest_tp_fut:
  "highest_tp (fst (chain_merge Temporal.Future sat xs acc)) = fold max (map highest_tp xs) (highest_tp sat)"
proof (induct xs arbitrary: sat acc)
  case Nil thus ?case by simp
next
  case (Cons x xs)
  obtain sat' out' where m: "merge_sat Temporal.Future sat x = (sat', out')"
    by (cases "merge_sat Temporal.Future sat x") auto
  have sat'_eq: "sat' = Sat (min (lowest_tp sat) (lowest_tp x)) (max (highest_tp sat) (highest_tp x)) (min (seq sat) (seq x)) (min (lowest_out sat) (lowest_out x)) (max (highest_out sat) (highest_out x))"
    using m by (simp add: merge_sat_def)
  have "highest_tp (fst (chain_merge Temporal.Future sat (x#xs) acc)) = fold max (map highest_tp xs) (highest_tp sat')"
    using Cons.hyps by (simp add: m)
  thus ?case by (simp add: sat'_eq max.commute)
qed

lemma chain_merge_lowest_out_fut:
  "lowest_out (fst (chain_merge Temporal.Future sat xs acc)) = fold min (map lowest_out xs) (lowest_out sat)"
proof (induct xs arbitrary: sat acc)
  case Nil thus ?case by simp
next
  case (Cons x xs)
  obtain sat' out' where m: "merge_sat Temporal.Future sat x = (sat', out')"
    by (cases "merge_sat Temporal.Future sat x") auto
  have sat'_eq: "sat' = Sat (min (lowest_tp sat) (lowest_tp x)) (max (highest_tp sat) (highest_tp x)) (min (seq sat) (seq x)) (min (lowest_out sat) (lowest_out x)) (max (highest_out sat) (highest_out x))"
    using m by (simp add: merge_sat_def)
  have "lowest_out (fst (chain_merge Temporal.Future sat (x#xs) acc)) = fold min (map lowest_out xs) (lowest_out sat')"
    using Cons.hyps by (simp add: m)
  thus ?case by (simp add: sat'_eq min.commute)
qed

lemma chain_merge_highest_out_fut:
  "highest_out (fst (chain_merge Temporal.Future sat xs acc)) = fold max (map highest_out xs) (highest_out sat)"
proof (induct xs arbitrary: sat acc)
  case Nil thus ?case by simp
next
  case (Cons x xs)
  obtain sat' out' where m: "merge_sat Temporal.Future sat x = (sat', out')"
    by (cases "merge_sat Temporal.Future sat x") auto
  have sat'_eq: "sat' = Sat (min (lowest_tp sat) (lowest_tp x)) (max (highest_tp sat) (highest_tp x)) (min (seq sat) (seq x)) (min (lowest_out sat) (lowest_out x)) (max (highest_out sat) (highest_out x))"
    using m by (simp add: merge_sat_def)
  have "highest_out (fst (chain_merge Temporal.Future sat (x#xs) acc)) = fold max (map highest_out xs) (highest_out sat')"
    using Cons.hyps by (simp add: m)
  thus ?case by (simp add: sat'_eq max.commute)
qed

text \<open>Future dual of @{thm [source] conn_band}: connection \<Longrightarrow> output bands within +1.\<close>
lemma conn_band_fut:
  assumes nw: "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v nw"
      and x:  "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v x"
      and c:  "is_connected Temporal.Future nw x \<or> is_connected Temporal.Future x nw"
  shows "lowest_out x \<le> highest_out nw + 1 \<and> lowest_out nw \<le> highest_out x + 1"
proof -
  consider "lowest_out nw \<le> highest_out x \<and> lowest_out x \<le> highest_out nw + 1"
         | "lowest_out x \<le> highest_out nw \<and> lowest_out nw \<le> highest_out x + 1"
    using c is_connected_eq_output_overlap_fut[OF nw x] is_connected_eq_output_overlap_fut[OF x nw] by auto
  thus ?thesis by cases linarith+
qed

text \<open>Future dual of @{thm [source] wf_Sat_output_region_order}: output order \<Longrightarrow> tp order.\<close>
lemma wf_Sat_output_region_order_fut:
  assumes wfA: "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v A"
      and wfB: "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v B"
      and wfobs: "wf_obs_seq obs"
      and disj: "highest_tp A < lowest_tp B \<or> highest_tp B < lowest_tp A"
      and out:  "highest_out A < lowest_out B"
  shows "highest_tp A < lowest_tp B"
proof -
  have ncBA: "\<not> is_connected Temporal.Future B A"
    using is_connected_eq_output_overlap_fut[OF wfB wfA] out by simp
  show ?thesis
  proof (rule ccontr)
    assume "\<not> highest_tp A < lowest_tp B"
    with disj have rba: "highest_tp B < lowest_tp A" by simp
    from wf_Sat_region_output_order_fut[OF wfB wfA wfobs rba ncBA]
    have "highest_out B < lowest_out A" .
    moreover have "lowest_out B \<le> highest_out B" using wfB by (auto simp: wf_Sat_fut_def wf_Sat_pre_def)
    moreover have "lowest_out A \<le> highest_out A" using wfA by (auto simp: wf_Sat_fut_def wf_Sat_pre_def)
    ultimately show False using out by linarith
  qed
qed

text \<open>Future dual of @{thm [source] nonconn_dichotomy}: \<not>connected \<Longrightarrow> output dichotomy (gap \<ge> 2 either way).\<close>
lemma nonconn_dichotomy_fut:
  assumes nw: "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v nw"
      and x:  "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v x"
      and nc: "\<not> (is_connected Temporal.Future nw x \<or> is_connected Temporal.Future x nw)"
  shows "highest_out x + 1 < lowest_out nw \<or> highest_out nw + 1 < lowest_out x"
proof (rule ccontr)
  assume "\<not> (highest_out x + 1 < lowest_out nw \<or> highest_out nw + 1 < lowest_out x)"
  hence A: "lowest_out nw \<le> highest_out x + 1" and B: "lowest_out x \<le> highest_out nw + 1" by auto
  have b1: "lowest_out nw \<le> highest_out nw" using nw by (auto simp: wf_Sat_fut_def wf_Sat_pre_def)
  have b2: "lowest_out x \<le> highest_out x" using x by (auto simp: wf_Sat_fut_def wf_Sat_pre_def)
  have "is_connected Temporal.Future nw x \<or> is_connected Temporal.Future x nw"
  proof (cases "lowest_out nw \<le> highest_out x")
    case True
    hence "is_connected Temporal.Future nw x" using B is_connected_eq_output_overlap_fut[OF nw x] by simp
    thus ?thesis ..
  next
    case False
    hence "lowest_out x \<le> highest_out nw" using A b1 b2 by linarith
    hence "is_connected Temporal.Future x nw" using A is_connected_eq_output_overlap_fut[OF x nw] by simp
    thus ?thesis ..
  qed
  with nc show False by simp
qed

text \<open>⭐ Future dual of @{thm [source] wf_Sat_region_overlap_imp_connected_E} (non-mechanical): overlapping
  tp-regions \<Longrightarrow> connected.  key re-anchors lowest_out a (= a1 from sat_endpoints_ok_fut's qual_band_fut at
  lowest_tp a) to lowest_tp a; run covered by {seq a..<lowest_tp a} since seq a \<le> lowest_out a.\<close>
lemma wf_Sat_region_overlap_imp_connected_E_fut:
  assumes wf1: "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v s1"
      and wf2: "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v s2"
      and eok1: "sat_endpoints_ok_fut I obs s1"
      and eok2: "sat_endpoints_ok_fut I obs s2"
      and reg:  "\<not> (highest_tp s1 < lowest_tp s2 \<or> highest_tp s2 < lowest_tp s1)"
      and wfobs: "wf_obs_seq obs"
  shows "is_connected Temporal.Future s1 s2 \<or> is_connected Temporal.Future s2 s1"
proof -
  have key: "\<And>a b. wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v a \<Longrightarrow>
                   wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v b \<Longrightarrow>
                   sat_endpoints_ok_fut I obs a \<Longrightarrow>
                   lowest_tp b \<le> lowest_tp a \<Longrightarrow> lowest_tp a \<le> highest_tp b \<Longrightarrow>
                   is_connected Temporal.Future a b"
  proof -
    fix a b
    assume wfa: "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v a"
       and wfb: "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v b"
       and eoka: "sat_endpoints_ok_fut I obs a"
       and tlba: "lowest_tp b \<le> lowest_tp a"
       and tabh: "lowest_tp a \<le> highest_tp b"
    from eoka obtain a1 b1 a2 b2 :: nat where
        apx1: "qual_band_fut I obs (lowest_tp a) (Ranges.Range (seq a) (highest_tp a)) = Ranges.Range a1 b1"
      and loa: "lowest_out a = max a1 (seq a)"
      unfolding sat_endpoints_ok_fut_def by blast
    have lt\<beta>: "(v, lowest_tp a) \<in> ooov\<beta>"
     and run: "\<forall>i\<in>{seq a..<lowest_tp a}. (proj v, i) \<in> ooov\<alpha>"
     and seqlo: "seq a \<le> lowest_out a"
     and lolt: "lowest_out a \<le> lowest_tp a"
     and loahoa: "lowest_out a \<le> highest_out a"
      using wfa by (auto simp: wf_Sat_fut_def wf_Sat_pre_def)
    have a1b1: "a1 \<le> b1" using qual_band_fut_le[OF apx1] .
    have a1mem: "in_range a1 (qual_band_fut I obs (lowest_tp a) (Ranges.Range (seq a) (highest_tp a)))"
      using apx1 a1b1 by (simp add: in_range_def)
    have a1q: "tp_qualifies I obs a1 (lowest_tp a)" and a1ge: "seq a \<le> a1"
      using qual_band_fut_in_range[OF wfobs] a1mem by (auto simp: in_range_def)
    have loeq: "lowest_out a = a1" using loa a1ge by simp
    have tq: "tp_qualifies I obs (lowest_out a) (lowest_tp a)" using loeq a1q by simp
    have areach: "\<forall>k\<in>{lowest_out a..<lowest_tp a}. (proj v, k) \<in> ooov\<alpha>"
      using run seqlo by auto
    have seqmem: "(v, lowest_out a, lowest_tp a) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta>"
      unfolding SEQ_fut_def using lt\<beta> lolt areach by auto
    have bouteq: "{lowest_out b..highest_out b} =
        {i. \<exists>j. (v,i,j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> lowest_tp b \<le> j \<and> j \<le> highest_tp b
                \<and> tp_qualifies I obs i j}"
      using wfb by (simp add: wf_Sat_fut_def)
    have loin: "lowest_out a \<in> {lowest_out b..highest_out b}"
      unfolding bouteq using seqmem tq tlba tabh by fast
    have "lowest_out a \<le> highest_out b \<and> lowest_out b \<le> highest_out a + 1"
      using loin loahoa by auto
    thus "is_connected Temporal.Future a b"
      using is_connected_eq_output_overlap_fut[OF wfa wfb] by simp
  qed
  from reg have r1: "lowest_tp s2 \<le> highest_tp s1" and r2: "lowest_tp s1 \<le> highest_tp s2" by auto
  show ?thesis
  proof (cases "lowest_tp s2 \<le> lowest_tp s1")
    case True
    from key[OF wf1 wf2 eok1 True r2] show ?thesis by simp
  next
    case False
    hence "lowest_tp s1 \<le> lowest_tp s2" by simp
    from key[OF wf2 wf1 eok2 this r1] show ?thesis by simp
  qed
qed

text \<open>Future dual of @{thm [source] conn_false_stays_right}: connection-off propagates rightward (output-sorted).\<close>
lemma conn_false_stays_right_fut:
  assumes wfall: "\<forall>x\<in>set (a#b#cs). wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v x"
      and wfnw:  "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v nw"
      and sord:  "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) (a#b#cs)"
      and ca:    "is_connected Temporal.Future nw a \<or> is_connected Temporal.Future a nw"
      and ncb:   "\<not> (is_connected Temporal.Future nw b \<or> is_connected Temporal.Future b nw)"
  shows "\<forall>c\<in>set (b#cs). \<not> (is_connected Temporal.Future nw c \<or> is_connected Temporal.Future c nw)"
proof
  fix c assume cin: "c \<in> set (b#cs)"
  have wfa: "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v a" using wfall by simp
  have wfb: "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v b" using wfall by simp
  have wfc: "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v c" using wfall cin by auto
  have lob: "lowest_out b \<le> highest_out b" using wfb by (auto simp: wf_Sat_fut_def wf_Sat_pre_def)
  have hoa_lob: "highest_out a < lowest_out b" using sord by simp
  have nwa: "lowest_out nw \<le> highest_out a + 1" using conn_band_fut[OF wfnw wfa ca] by simp
  have nwb: "highest_out nw + 1 < lowest_out b"
  proof -
    from nonconn_dichotomy_fut[OF wfnw wfb ncb]
    have "highest_out b + 1 < lowest_out nw \<or> highest_out nw + 1 < lowest_out b" .
    moreover have "\<not> (highest_out b + 1 < lowest_out nw)" using nwa hoa_lob lob by linarith
    ultimately show ?thesis by blast
  qed
  have lobc: "lowest_out b \<le> lowest_out c"
  proof (cases "c = b")
    case True thus ?thesis by simp
  next
    case False
    hence "c \<in> set cs" using cin by simp
    hence "highest_out b < lowest_out c" using sord by auto
    thus ?thesis using lob by simp
  qed
  show "\<not> (is_connected Temporal.Future nw c \<or> is_connected Temporal.Future c nw)"
  proof
    assume "is_connected Temporal.Future nw c \<or> is_connected Temporal.Future c nw"
    from conn_band_fut[OF wfnw wfc this] have "lowest_out c \<le> highest_out nw + 1" by simp
    with nwb lobc show False by linarith
  qed
qed

text \<open>Future dual of @{thm [source] wf_Sats_insert_into_active_merge_struct}: the merge-case of insert preserves the 3 structural invariants (active wf, tp-sorted, \<not>overlap). All sub-deps are _fut/mode-generic.\<close>
lemma wf_Sats_insert_into_active_merge_struct_fut:
  assumes wf_act:    "\<forall>s\<in>set (active sats). wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v s"
      and sorted_tp: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (active sats)"
      and nov:       "\<not> overlap (active sats) Temporal.Future"
      and cc_wf:     "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v
                        (fst (chain_merge Temporal.Future new_sat
                           (map snd (takeWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b)
                              (zip (map (\<lambda>sa. is_connected Temporal.Future new_sat sa \<or> is_connected Temporal.Future sa new_sat) (active sats)) (active sats))))) []))"
      and wf_new:    "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v new_sat"
      and wfobs:     "wf_obs_seq obs"
      and conn_ex:   "\<exists>s\<in>set (active sats). is_connected Temporal.Future new_sat s \<or> is_connected Temporal.Future s new_sat"
      and eok_new:   "sat_endpoints_ok_fut I obs new_sat"
      and eok_act:   "\<forall>s\<in>set (active sats). sat_endpoints_ok_fut I obs s"
  shows "(\<forall>s\<in>set (fst (merge_sat_into_active Temporal.Future new_sat (map (\<lambda>sa. is_connected Temporal.Future new_sat sa \<or> is_connected Temporal.Future sa new_sat) (active sats)) (active sats))). wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v s)
       \<and> sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (fst (merge_sat_into_active Temporal.Future new_sat (map (\<lambda>sa. is_connected Temporal.Future new_sat sa \<or> is_connected Temporal.Future sa new_sat) (active sats)) (active sats)))
       \<and> \<not> overlap (fst (merge_sat_into_active Temporal.Future new_sat (map (\<lambda>sa. is_connected Temporal.Future new_sat sa \<or> is_connected Temporal.Future sa new_sat) (active sats)) (active sats))) Temporal.Future"
proof -
  let ?conn = "map (\<lambda>sa. is_connected Temporal.Future new_sat sa \<or> is_connected Temporal.Future sa new_sat) (active sats)"
  let ?z = "zip ?conn (active sats)"
  let ?pre  = "map snd (takeWhile (\<lambda>(b,s). \<not>b) ?z)"
  let ?mid  = "map snd (takeWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) ?z))"
  let ?post = "map snd (dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) ?z))"
  let ?cc   = "fst (chain_merge Temporal.Future new_sat ?mid [])"
  have meq: "fst (merge_sat_into_active Temporal.Future new_sat ?conn (active sats)) = ?pre @ [?cc] @ ?post"
    by (simp add: merge_sat_into_active_def Let_def split: prod.split)
  have split: "?pre @ ?mid @ ?post = active sats"
    using active_split3[of ?conn "active sats"] by simp
  have active_eq: "active sats = ?pre @ ?mid @ ?post" using split by simp
  have seteq: "set (active sats) = set ?pre \<union> set ?mid \<union> set ?post"
    by (metis active_eq append.assoc set_append)
  have wf_pre: "\<forall>x\<in>set ?pre. wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v x" using wf_act seteq by auto
  have wf_mid: "\<forall>x\<in>set ?mid. wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v x" using wf_act seteq by auto
  have wf_post: "\<forall>x\<in>set ?post. wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v x" using wf_act seteq by auto
  have c1: "\<forall>s\<in>set (?pre @ [?cc] @ ?post). wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v s"
    using wf_pre wf_post cc_wf by auto
  have sorted_out: "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) (active sats)"
    by (rule sorted_wrt_output_ordered_fut[OF wf_act sorted_tp nov wfobs])
  have gap_out: "sorted_wrt (\<lambda>x y. Suc (highest_out x) < lowest_out y) (active sats)"
    by (rule active_output_gap_fut[OF wf_act sorted_tp nov wfobs])
  have mid_conn: "\<forall>m\<in>set ?mid. is_connected Temporal.Future new_sat m \<or> is_connected Temporal.Future m new_sat"
  proof
    fix m assume "m \<in> set ?mid"
    then obtain b where bm: "(b,m) \<in> set (takeWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) ?z))" by auto
    from set_takeWhileD[OF bm] have bt: "b" and ind: "(b,m) \<in> set (dropWhile (\<lambda>(b,s). \<not>b) ?z)" by auto
    from ind set_dropWhile_subset have "(b,m) \<in> set ?z" by fast
    then have "b = (is_connected Temporal.Future new_sat m \<or> is_connected Temporal.Future m new_sat)" by (rule in_zip_map_self)
    with bt show "is_connected Temporal.Future new_sat m \<or> is_connected Temporal.Future m new_sat" by simp
  qed
  have mid_ne: "?mid \<noteq> []"
  proof (rule takeWhile_mid_ne)
    show "length ?conn = length (active sats)" by simp
    show "\<exists>b\<in>set ?conn. b" using conn_ex by auto
  qed
  have cc_lt: "lowest_tp ?cc = fold min (map lowest_tp ?mid) (lowest_tp new_sat)" by (rule chain_merge_lowest_tp_fut)
  have cc_ht: "highest_tp ?cc = fold max (map highest_tp ?mid) (highest_tp new_sat)" by (rule chain_merge_highest_tp_fut)
  have cc_lo: "lowest_out ?cc = fold min (map lowest_out ?mid) (lowest_out new_sat)" by (rule chain_merge_lowest_out_fut)
  have cc_ho: "highest_out ?cc = fold max (map highest_out ?mid) (highest_out new_sat)" by (rule chain_merge_highest_out_fut)
  have sorted_tp': "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (?pre @ ?mid @ ?post)" unfolding split by (rule sorted_tp)
  have sorted_out': "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) (?pre @ ?mid @ ?post)" unfolding split by (rule sorted_out)
  have gap_out': "sorted_wrt (\<lambda>x y. Suc (highest_out x) < lowest_out y) (?pre @ ?mid @ ?post)" unfolding split by (rule gap_out)
  have tp_pre_mid: "\<forall>x\<in>set ?pre. \<forall>m\<in>set ?mid. highest_tp x < lowest_tp m"
    using sorted_tp' by (auto simp: sorted_wrt_append)
  have tp_pre_post: "\<forall>x\<in>set ?pre. \<forall>y\<in>set ?post. highest_tp x < lowest_tp y"
    using sorted_tp' by (auto simp: sorted_wrt_append)
  have tp_mid_post: "\<forall>m\<in>set ?mid. \<forall>y\<in>set ?post. highest_tp m < lowest_tp y"
    using sorted_tp' by (auto simp: sorted_wrt_append)
  have gap_pre_mid: "\<forall>x\<in>set ?pre. \<forall>m\<in>set ?mid. Suc (highest_out x) < lowest_out m"
    using gap_out' by (auto simp: sorted_wrt_append)
  have gap_mid_post: "\<forall>m\<in>set ?mid. \<forall>y\<in>set ?post. Suc (highest_out m) < lowest_out y"
    using gap_out' by (auto simp: sorted_wrt_append)
  have pre_nonconn: "\<forall>x\<in>set ?pre. \<not> (is_connected Temporal.Future new_sat x \<or> is_connected Temporal.Future x new_sat)"
  proof
    fix x assume "x \<in> set ?pre"
    then obtain b where bx: "(b,x) \<in> set (takeWhile (\<lambda>(b,s). \<not>b) ?z)" by auto
    from set_takeWhileD[OF bx] have bf: "\<not>b" and inz: "(b,x) \<in> set ?z" by auto
    from inz have "b = (is_connected Temporal.Future new_sat x \<or> is_connected Temporal.Future x new_sat)" by (rule in_zip_map_self)
    with bf show "\<not> (is_connected Temporal.Future new_sat x \<or> is_connected Temporal.Future x new_sat)" by simp
  qed
  have post_nonconn: "\<forall>y\<in>set ?post. \<not> (is_connected Temporal.Future new_sat y \<or> is_connected Temporal.Future y new_sat)"
  proof (cases "?post = []")
    case True show ?thesis by (simp add: True)
  next
    case False
    have Dne: "dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) ?z) \<noteq> []" using False by auto
    obtain bh sh ys where dwc: "dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) ?z) = (bh, sh) # ys"
      using Dne by (cases "dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) ?z)") auto
    from dwc have "\<not> (\<lambda>(b::bool,s::Sat). b) (bh, sh)" by (metis (no_types, lifting) dropWhile_eq_Cons_conv)
    hence bhF: "\<not> bh" by simp
    have hd_in: "(bh, sh) \<in> set ?z"
    proof -
      have "(bh,sh) \<in> set (dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) ?z))" using dwc by simp
      thus ?thesis using set_dropWhile_subset by (meson subset_iff)
    qed
    from hd_in have "bh = (is_connected Temporal.Future new_sat sh \<or> is_connected Temporal.Future sh new_sat)" by (rule in_zip_map_self)
    with bhF have ncb: "\<not> (is_connected Temporal.Future new_sat sh \<or> is_connected Temporal.Future sh new_sat)" by simp
    have post_cons: "?post = sh # map snd ys" using dwc by simp
    have lm_in: "last ?mid \<in> set ?mid" by (rule last_in_set[OF mid_ne])
    have ca: "is_connected Temporal.Future new_sat (last ?mid) \<or> is_connected Temporal.Future (last ?mid) new_sat"
      using mid_conn lm_in by blast
    have wf_lmpost: "\<forall>x\<in>set ((last ?mid) # ?post). wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v x"
      using wf_mid wf_post lm_in by auto
    have sordM: "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) (?mid @ ?post)"
      using sorted_out' by (auto simp: sorted_wrt_append)
    have sord_lmpost: "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) ((last ?mid) # ?post)"
    proof -
      from sordM have sP: "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) ?post"
        and mp: "\<forall>m\<in>set ?mid. \<forall>y\<in>set ?post. highest_out m < lowest_out y" by (auto simp: sorted_wrt_append)
      have "\<forall>y\<in>set ?post. highest_out (last ?mid) < lowest_out y" using mp lm_in by blast
      with sP show ?thesis by simp
    qed
    have "\<forall>c\<in>set (sh # map snd ys). \<not> (is_connected Temporal.Future new_sat c \<or> is_connected Temporal.Future c new_sat)"
    proof (rule conn_false_stays_right_fut)
      show "\<forall>x\<in>set ((last ?mid) # sh # map snd ys). wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v x"
        using wf_lmpost post_cons by simp
      show "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v new_sat" by (rule wf_new)
      show "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) ((last ?mid) # sh # map snd ys)"
        using sord_lmpost post_cons by simp
      show "is_connected Temporal.Future new_sat (last ?mid) \<or> is_connected Temporal.Future (last ?mid) new_sat" by (rule ca)
      show "\<not> (is_connected Temporal.Future new_sat sh \<or> is_connected Temporal.Future sh new_sat)" by (rule ncb)
    qed
    thus ?thesis using post_cons by simp
  qed
  have hd_in_mid: "hd ?mid \<in> set ?mid" by (rule hd_in_set[OF mid_ne])
  have last_in_mid: "last ?mid \<in> set ?mid" by (rule last_in_set[OF mid_ne])
  have cl_out: "\<forall>x\<in>set ?pre. highest_out x + 1 < lowest_out new_sat"
  proof
    fix x assume xpre: "x \<in> set ?pre"
    have wfx: "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v x" using wf_pre xpre by blast
    have ncx: "\<not> (is_connected Temporal.Future new_sat x \<or> is_connected Temporal.Future x new_sat)" using pre_nonconn xpre by blast
    have wfm: "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v (hd ?mid)" using wf_mid hd_in_mid by blast
    have cm: "is_connected Temporal.Future new_sat (hd ?mid) \<or> is_connected Temporal.Future (hd ?mid) new_sat" using mid_conn hd_in_mid by blast
    have loxhox: "lowest_out x \<le> highest_out x" using wfx by (auto simp: wf_Sat_fut_def wf_Sat_pre_def)
    from conn_band_fut[OF wf_new wfm cm] have m_le: "lowest_out (hd ?mid) \<le> highest_out new_sat + 1" by blast
    have gxm: "Suc (highest_out x) < lowest_out (hd ?mid)" using gap_pre_mid xpre hd_in_mid by blast
    from nonconn_dichotomy_fut[OF wf_new wfx ncx]
    have "highest_out x + 1 < lowest_out new_sat \<or> highest_out new_sat + 1 < lowest_out x" .
    moreover have "\<not> (highest_out new_sat + 1 < lowest_out x)" using loxhox m_le gxm by linarith
    ultimately show "highest_out x + 1 < lowest_out new_sat" by auto
  qed
  have cl_tp: "\<forall>x\<in>set ?pre. highest_tp x < lowest_tp new_sat"
  proof
    fix x assume xpre: "x \<in> set ?pre"
    have wfx: "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v x" using wf_pre xpre by blast
    have xact: "x \<in> set (active sats)" using xpre seteq by blast
    have "highest_out x + 1 < lowest_out new_sat" using cl_out xpre by blast
    hence outx: "highest_out x < lowest_out new_sat" by linarith
    have eokx: "sat_endpoints_ok_fut I obs x" using eok_act xact by blast
    have disjx: "highest_tp x < lowest_tp new_sat \<or> highest_tp new_sat < lowest_tp x"
      using wf_Sat_region_overlap_imp_connected_E_fut[OF wf_new wfx eok_new eokx] pre_nonconn xpre wfobs by blast
    show "highest_tp x < lowest_tp new_sat"
      by (rule wf_Sat_output_region_order_fut[OF wfx wf_new wfobs disjx outx])
  qed
  have cr_out: "\<forall>y\<in>set ?post. highest_out new_sat + 1 < lowest_out y"
  proof
    fix y assume ypost: "y \<in> set ?post"
    have wfy: "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v y" using wf_post ypost by blast
    have ncy: "\<not> (is_connected Temporal.Future new_sat y \<or> is_connected Temporal.Future y new_sat)" using post_nonconn ypost by blast
    have wfm: "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v (last ?mid)" using wf_mid last_in_mid by blast
    have cm: "is_connected Temporal.Future new_sat (last ?mid) \<or> is_connected Temporal.Future (last ?mid) new_sat" using mid_conn last_in_mid by blast
    have loyhoy: "lowest_out y \<le> highest_out y" using wfy by (auto simp: wf_Sat_fut_def wf_Sat_pre_def)
    from conn_band_fut[OF wf_new wfm cm] have m_le: "lowest_out new_sat \<le> highest_out (last ?mid) + 1" by blast
    have gmy: "Suc (highest_out (last ?mid)) < lowest_out y" using gap_mid_post last_in_mid ypost by blast
    from nonconn_dichotomy_fut[OF wf_new wfy ncy]
    have "highest_out y + 1 < lowest_out new_sat \<or> highest_out new_sat + 1 < lowest_out y" .
    moreover have "\<not> (highest_out y + 1 < lowest_out new_sat)" using loyhoy m_le gmy by linarith
    ultimately show "highest_out new_sat + 1 < lowest_out y" by blast
  qed
  have cr_tp: "\<forall>y\<in>set ?post. highest_tp new_sat < lowest_tp y"
  proof
    fix y assume ypost: "y \<in> set ?post"
    have wfy: "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v y" using wf_post ypost by blast
    have yact: "y \<in> set (active sats)" using ypost seteq by blast
    have "highest_out new_sat + 1 < lowest_out y" using cr_out ypost by blast
    hence outy: "highest_out new_sat < lowest_out y" by linarith
    have eoky: "sat_endpoints_ok_fut I obs y" using eok_act yact by blast
    have disjy: "highest_tp new_sat < lowest_tp y \<or> highest_tp y < lowest_tp new_sat"
      using wf_Sat_region_overlap_imp_connected_E_fut[OF wf_new wfy eok_new eoky] post_nonconn ypost wfobs by blast
    show "highest_tp new_sat < lowest_tp y"
      by (rule wf_Sat_output_region_order_fut[OF wf_new wfy wfobs disjy outy])
  qed
  have pre_cc: "\<forall>x\<in>set ?pre. highest_tp x < lowest_tp ?cc"
  proof
    fix x assume xpre: "x \<in> set ?pre"
    have "highest_tp x < lowest_tp new_sat" using cl_tp xpre by blast
    moreover have "\<forall>z\<in>set (map lowest_tp ?mid). highest_tp x < z" using tp_pre_mid xpre by auto
    ultimately have "highest_tp x < fold min (map lowest_tp ?mid) (lowest_tp new_sat)" by (simp add: less_fold_min_iff)
    thus "highest_tp x < lowest_tp ?cc" using cc_lt by simp
  qed
  have cc_post: "\<forall>y\<in>set ?post. highest_tp ?cc < lowest_tp y"
  proof
    fix y assume ypost: "y \<in> set ?post"
    have "highest_tp new_sat < lowest_tp y" using cr_tp ypost by blast
    moreover have "\<forall>z\<in>set (map highest_tp ?mid). z < lowest_tp y" using tp_mid_post ypost by auto
    ultimately have "fold max (map highest_tp ?mid) (highest_tp new_sat) < lowest_tp y" by (simp add: fold_max_less_iff)
    thus "highest_tp ?cc < lowest_tp y" using cc_ht by simp
  qed
  have sorted_pre: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) ?pre" using sorted_tp' by (auto simp: sorted_wrt_append)
  have sorted_post: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) ?post" using sorted_tp' by (auto simp: sorted_wrt_append)
  have c2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (?pre @ [?cc] @ ?post)"
    using sorted_pre sorted_post cc_post pre_cc tp_pre_post by (auto simp: sorted_wrt_append)
  have nov': "\<not> overlap (?pre @ ?mid @ ?post) Temporal.Future" using nov split by simp
  have nov_pre: "\<not> overlap ?pre Temporal.Future" using nov' by (rule not_overlap_append1)
  have nov_post: "\<not> overlap ?post Temporal.Future" using nov' not_overlap_append2 by blast
  have c4: "\<not> overlap (?pre @ [?cc] @ ?post) Temporal.Future"
  proof -
    have fmsl: "Suc (fold max XS (A::nat)) < B \<longleftrightarrow> Suc A < B \<and> (\<forall>x\<in>set XS. Suc x < B)" for XS A B
      by (induct XS arbitrary: A) (auto simp: max_def)
    have b3: "?pre = [] \<or> \<not> is_connected Temporal.Future (last ?pre) ?cc"
    proof (cases "?pre = []")
      case True thus ?thesis by simp
    next
      case False
      have lp: "last ?pre \<in> set ?pre" by (rule last_in_set[OF False])
      have wflp: "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v (last ?pre)" using wf_pre lp by blast
      have "highest_out (last ?pre) + 1 < lowest_out new_sat" using cl_out lp by blast
      moreover have "\<forall>m\<in>set ?mid. Suc (highest_out (last ?pre)) < lowest_out m" using gap_pre_mid lp by blast
      ultimately have "Suc (highest_out (last ?pre)) < fold min (map lowest_out ?mid) (lowest_out new_sat)"
        by (simp add: less_fold_min_iff)
      hence lt: "highest_out (last ?pre) + 1 < lowest_out ?cc" using cc_lo by simp
      have "\<not> is_connected Temporal.Future (last ?pre) ?cc"
        using is_connected_eq_output_overlap_fut[OF wflp cc_wf] lt by simp
      thus ?thesis by blast
    qed
    have b4: "?post = [] \<or> \<not> is_connected Temporal.Future ?cc (hd ?post)"
    proof (cases "?post = []")
      case True thus ?thesis by simp
    next
      case False
      have hp: "hd ?post \<in> set ?post" by (rule hd_in_set[OF False])
      have wfhp: "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v (hd ?post)" using wf_post hp by blast
      have a4: "highest_out new_sat + 1 < lowest_out (hd ?post)" using cr_out hp by blast
      have b4m: "\<forall>m\<in>set ?mid. Suc (highest_out m) < lowest_out (hd ?post)" using gap_mid_post hp by blast
      have "Suc (fold max (map highest_out ?mid) (highest_out new_sat)) < lowest_out (hd ?post)"
        using a4 b4m by (simp add: fmsl)
      hence gt: "highest_out ?cc + 1 < lowest_out (hd ?post)" using cc_ho by simp
      have "\<not> is_connected Temporal.Future ?cc (hd ?post)"
        using is_connected_eq_output_overlap_fut[OF cc_wf wfhp] gt by simp
      thus ?thesis by blast
    qed
    show ?thesis using nov_pre nov_post b3 b4 by (simp add: not_overlap_sandwich)
  qed
  show ?thesis unfolding meq using c1 c2 c4 by blast 
qed



text \<open>Future chain_merge seq = fold MIN (seq is the downward reach; min for Future vs max for Past).\<close>
lemma chain_merge_seq_fut:
  "seq (fst (chain_merge Temporal.Future sat xs acc)) = fold min (map seq xs) (seq sat)"
proof (induct xs arbitrary: sat acc)
  case Nil thus ?case by simp
next
  case (Cons x xs)
  obtain sat' out' where m: "merge_sat Temporal.Future sat x = (sat', out')"
    by (cases "merge_sat Temporal.Future sat x") auto
  have sat'_eq: "sat' = Sat (min (lowest_tp sat) (lowest_tp x)) (max (highest_tp sat) (highest_tp x)) (min (seq sat) (seq x)) (min (lowest_out sat) (lowest_out x)) (max (highest_out sat) (highest_out x))"
    using m by (simp add: merge_sat_def)
  have "seq (fst (chain_merge Temporal.Future sat (x#xs) acc)) = fold min (map seq xs) (seq sat')"
    using Cons.hyps by (simp add: m)
  thus ?case by (simp add: sat'_eq min.commute)
qed

text \<open>Future dual of @{thm [source] chain_merge_contains}: cc contains each element (seq cc \<le> seq y — flipped).\<close>
lemma chain_merge_contains_fut:
  assumes ein: "y \<in> insert sat (set xs)"
  shows "lowest_tp (fst (chain_merge Temporal.Future sat xs acc)) \<le> lowest_tp y \<and>
         seq (fst (chain_merge Temporal.Future sat xs acc)) \<le> seq y \<and>
         lowest_out (fst (chain_merge Temporal.Future sat xs acc)) \<le> lowest_out y \<and>
         highest_out y \<le> highest_out (fst (chain_merge Temporal.Future sat xs acc))"
proof (intro conjI)
  show "lowest_tp (fst (chain_merge Temporal.Future sat xs acc)) \<le> lowest_tp y"
    unfolding chain_merge_lowest_tp_fut
    using ein fold_min_le_base[of "map lowest_tp xs" "lowest_tp sat"]
              fold_min_le_elem[of y xs lowest_tp "lowest_tp sat"] by auto
next
  show "seq (fst (chain_merge Temporal.Future sat xs acc)) \<le> seq y"
    unfolding chain_merge_seq_fut
    using ein fold_min_le_base[of "map seq xs" "seq sat"]
              fold_min_le_elem[of y xs seq "seq sat"] by auto
next
  show "lowest_out (fst (chain_merge Temporal.Future sat xs acc)) \<le> lowest_out y"
    unfolding chain_merge_lowest_out_fut
    using ein fold_min_le_base[of "map lowest_out xs" "lowest_out sat"]
              fold_min_le_elem[of y xs lowest_out "lowest_out sat"] by auto
next
  show "highest_out y \<le> highest_out (fst (chain_merge Temporal.Future sat xs acc))"
    unfolding chain_merge_highest_out_fut
    using ein fold_max_ge_base[of "highest_out sat" "map highest_out xs"]
              fold_max_ge_elem[of y xs highest_out "highest_out sat"] by auto
qed

text \<open>⭐ CORRECT Future dual of @{thm [source] wf_Sat_imp_ho} — the reach-side output FLIPS to lowest_out
  (Future reach is downward {seq..<lowest_tp}).  lowest_out = max a1 (seq) where Range a1 b1 = qual_band_fut
  at lowest_tp; re-anchor lowest_out to lowest_tp; a1 is a valid output via the downward run.\<close>
lemma wf_Sat_imp_LO_fut:
  assumes wfobs: "wf_obs_seq obs"
      and wf:   "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v s"
      and apl:  "qual_band_fut I obs (lowest_tp s) (Ranges.Range (seq s) (highest_tp s)) = Ranges.Range a1 b1"
      and b1lo: "lowest_out s \<le> b1"
  shows "lowest_out s = max a1 (seq s)"
proof -
  let ?lt = "lowest_tp s" and ?ht = "highest_tp s" and ?lo = "lowest_out s" and ?ho = "highest_out s"
  have pre: "wf_Sat_pre Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v s" using wf by (simp add: wf_Sat_fut_def)
  from pre have P: "?lt \<le> ?ht" "?lo \<le> ?ho" "seq s \<le> ?ht" "?lo \<le> ?lt" "(v, ?lt) \<in> ooov\<beta>"
      "\<forall>i\<in>{seq s..<?lt}. (proj v, i) \<in> ooov\<alpha>" "seq s \<le> ?lo"
    by (auto simp: wf_Sat_pre_Future_unfold)
  have outeq: "{?lo .. ?ho} =
      {i. \<exists>j. (v,i,j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> ?lt \<le> j \<and> j \<le> ?ht
              \<and> tp_qualifies I obs i j}"
    using wf by (simp add: wf_Sat_fut_def)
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
      using tqj unfolding tp_qualifies_def by auto
    ultimately show ?thesis by (meson order_trans)
  qed
  have tqlt: "tp_qualifies I obs ?lo ?lt" unfolding tp_qualifies_def using low up by simp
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

text \<open>⭐ Future reach-flipped dual of @{thm [source] eok_lowest_out_mono}: highest_tp-mono \<Rightarrow> highest_out-mono.
  highest_out = b2 (= min b2 (highest_tp), b2\<le>highest_tp).  b2 \<le> b2' via a range-difference case split:
  b2 < seq b \<Rightarrow> b2 < a2' \<le> highest_out b directly; else contradiction (b2 qualifies at highest_tp b).\<close>
lemma eok_highest_out_mono_fut:
  assumes wfobs: "wf_obs_seq obs"
      and eok_a: "sat_endpoints_ok_fut I obs a"
      and eok_b: "sat_endpoints_ok_fut I obs b"
      and tp_le: "highest_tp a \<le> highest_tp b"
  shows "highest_out a \<le> highest_out b"
proof -
  from eok_a obtain a1 b1 a2 b2 :: nat where
      ra: "qual_band_fut I obs (highest_tp a) (Ranges.Range (seq a) (highest_tp a)) = Ranges.Range a2 b2"
    and hoa: "highest_out a = min b2 (highest_tp a)" unfolding sat_endpoints_ok_fut_def by blast
  from eok_b obtain a1' b1' a2' b2' :: nat where
      rb: "qual_band_fut I obs (highest_tp b) (Ranges.Range (seq b) (highest_tp b)) = Ranges.Range a2' b2'"
    and hob: "highest_out b = min b2' (highest_tp b)" and a2'ho: "a2' \<le> highest_out b"
    unfolding sat_endpoints_ok_fut_def by blast
  note mwf = approximate_ts_mono_wf[OF wfobs]
  have ab2: "a2 \<le> b2" using qual_band_fut_le[OF ra] .
  have b2mem: "in_range b2 (qual_band_fut I obs (highest_tp a) (Ranges.Range (seq a) (highest_tp a)))"
    using ra ab2 by (simp add: in_range_def)
  have b2q: "tp_qualifies I obs b2 (highest_tp a)" and b2r: "seq a \<le> b2" "b2 \<le> highest_tp a"
    using qual_band_fut_in_range[OF wfobs] b2mem by (auto simp: in_range_def)
  have ab2': "a2' \<le> b2'" using qual_band_fut_le[OF rb] .
  have a2'mem: "in_range a2' (qual_band_fut I obs (highest_tp b) (Ranges.Range (seq b) (highest_tp b)))"
    using rb ab2' by (simp add: in_range_def)
  have b2'mem: "in_range b2' (qual_band_fut I obs (highest_tp b) (Ranges.Range (seq b) (highest_tp b)))"
    using rb ab2' by (simp add: in_range_def)
  have b2'q: "tp_qualifies I obs b2' (highest_tp b)"
    using qual_band_fut_in_range[OF wfobs] b2'mem by auto
  have a2'r: "seq b \<le> a2'"
    using qual_band_fut_in_range[OF wfobs] a2'mem by (auto simp: in_range_def)
  have hoa_eq: "highest_out a = b2" using hoa b2r(2) by simp
  have hob_le: "highest_out b \<le> b2'" using hob by simp
  have b2le: "b2 \<le> b2'"
  proof (cases "b2 < seq b")
    case True
    have "b2 < highest_out b" using True a2'r a2'ho by linarith
    thus ?thesis using hob_le by linarith
  next
    case False
    hence b2seqb: "seq b \<le> b2" by simp
    show ?thesis
    proof (rule ccontr)
      assume "\<not> b2 \<le> b2'"
      hence mgt: "b2' < b2" by simp
      have low: "left I = 0 \<or> snd (approximate_ts b2 obs) + enat (left I) \<le> enat (fst (approximate_ts (highest_tp b) obs))"
      proof (cases "left I = 0")
        case True thus ?thesis by simp
      next
        case False
        have "snd (approximate_ts b2 obs) + enat (left I) \<le> enat (fst (approximate_ts (highest_tp a) obs))"
          using b2q False unfolding tp_qualifies_def by auto
        moreover have "enat (fst (approximate_ts (highest_tp a) obs)) \<le> enat (fst (approximate_ts (highest_tp b) obs))"
          using mwf[of "highest_tp a" "highest_tp b"] tp_le by auto
        ultimately show ?thesis by (meson order_trans)
      qed
      have up: "snd (approximate_ts (highest_tp b) obs) \<le> enat (fst (approximate_ts b2 obs)) + right I"
      proof -
        have "snd (approximate_ts (highest_tp b) obs) \<le> enat (fst (approximate_ts b2' obs)) + right I"
          using b2'q unfolding tp_qualifies_def by auto
        moreover have "enat (fst (approximate_ts b2' obs)) + right I \<le> enat (fst (approximate_ts b2 obs)) + right I"
          using mwf[of b2' b2] mgt by (auto simp: add_right_mono)
        ultimately show ?thesis by (meson order_trans)
      qed
      have b2qb: "tp_qualifies I obs b2 (highest_tp b)" unfolding tp_qualifies_def using low up by simp
      have "in_range b2 (qual_band_fut I obs (highest_tp b) (Ranges.Range (seq b) (highest_tp b)))"
        using qual_band_fut_in_range[OF wfobs] b2qb b2seqb b2r(2) tp_le by (auto simp: in_range_def)
      hence "b2 \<le> b2'" using rb by (simp add: in_range_def)
      with mgt show False by linarith
    qed
  qed
  show ?thesis using hoa_eq hob b2le b2r(2) tp_le by simp
qed

text \<open>⭐ Future dual of @{thm [source] chain_merge_endpoints}: reconstruct sat_endpoints_ok_fut for cc.
  Reach-flip: highest_out cc from e1 (max highest_tp) directly; lowest_out cc via wf_Sat_imp_LO_fut.\<close>
lemma chain_merge_endpoints_fut:
  assumes wfobs:   "wf_obs_seq obs"
      and cc_wf:   "wf_Sat_fut proj I obs ooov\<alpha> B v (fst (chain_merge Temporal.Future sat xs acc))"
      and eok:     "\<forall>e\<in>insert sat (set xs). sat_endpoints_ok_fut I obs e"
  shows "sat_endpoints_ok_fut I obs (fst (chain_merge Temporal.Future sat xs acc))"
proof -
  let ?cc = "fst (chain_merge Temporal.Future sat xs acc)"
  have fL: "lowest_tp ?cc = fold min (map lowest_tp xs) (lowest_tp sat)" by (rule chain_merge_lowest_tp_fut)
  have fH: "highest_tp ?cc = fold max (map highest_tp xs) (highest_tp sat)" by (rule chain_merge_highest_tp_fut)
  have fLO: "lowest_out ?cc = fold min (map lowest_out xs) (lowest_out sat)" by (rule chain_merge_lowest_out_fut)
  have fHO: "highest_out ?cc = fold max (map highest_out xs) (highest_out sat)" by (rule chain_merge_highest_out_fut)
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
  have eoke0: "sat_endpoints_ok_fut I obs e0" using eok e0in by blast
  have eoke1: "sat_endpoints_ok_fut I obs e1" using eok e1in by blast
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
    and e0lo: "lowest_out e0 = max a1 (seq e0)" unfolding sat_endpoints_ok_fut_def by blast
  from eoke1 obtain a1y b1y a2 b2 :: nat where
      e1a: "qual_band_fut I obs (highest_tp e1) (Ranges.Range (seq e1) (highest_tp e1)) = Ranges.Range a2 b2"
    and e1ho: "highest_out e1 = min b2 (highest_tp e1)" and e1a2: "a2 \<le> highest_out e1"
    unfolding sat_endpoints_ok_fut_def by blast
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
  have lo_cc: "lowest_out ?cc = max a1cc (seq ?cc)"
    by (rule wf_Sat_imp_LO_fut[OF wfobs cc_wf aplcc lo_b1cc])
  show ?thesis unfolding sat_endpoints_ok_fut_def
    using aplcc aphcc lo_cc ho_cc a2_cc by blast
qed

text \<open>Upper-live run-covered (Future): merge preserves the {highest_out..<highest_tp} run (dual of the
  lower-live merge_sat_run_covered). Mode-generic (ho/ht merge-fields are max, mode-independent).\<close>
lemma merge_sat_run_covered_upper_fut:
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

text \<open>Upper-live chain_merge run-covered (Future), via merge_sat_run_covered_upper_fut.\<close>
lemma chain_merge_run_covered_upper_fut:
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
    by (rule merge_sat_run_covered_upper_fut[where proj=proj and v=v, OF Cons.prems(1) xcov])
  have eq: "fst (chain_merge mode sat (x # xs) acc) = fst (chain_merge mode ?sat' xs (List.union (snd (merge_sat mode sat x)) acc))"
    by (simp add: case_prod_beta)
  have xscov: "\<forall>s\<in>set xs. \<forall>k\<in>{highest_out s..<highest_tp s}. (proj v, k) \<in> ooov\<alpha>" using Cons.prems(2) by simp
  show ?case unfolding eq by (rule Cons.hyps[OF cov' xscov])
qed

text \<open>Future: \<beta>-insert off the tp-region preserves wf_Sat_fut.\<close>
lemma wf_Sat_insert_beta_off_region_fut:
  assumes wf:  "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v s"
      and off: "tp < lowest_tp s \<or> highest_tp s < tp"
  shows "wf_Sat_fut proj I obs ooov\<alpha> (insert (v, tp) ooov\<beta>) v s"
proof -
  have pre: "wf_Sat_pre Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v s" using wf by (rule wf_Sat_fut_imp_pre)
  have pre': "wf_Sat_pre Temporal.Future proj I obs ooov\<alpha> (insert (v, tp) ooov\<beta>) v s"
    using pre by (auto simp: wf_Sat_pre_def)
  have seq_eq: "\<And>i j. lowest_tp s \<le> j \<Longrightarrow> j \<le> highest_tp s \<Longrightarrow>
      ((v,i,j) \<in> SEQ_fut proj ooov\<alpha> (insert (v,tp) ooov\<beta>)) = ((v,i,j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta>)"
    using off by (auto simp: SEQ_fut_def)
  have out: "{lowest_out s .. highest_out s} =
      {i. \<exists>j. (v,i,j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s \<and> tp_qualifies I obs i j}"
    using wf by (simp add: wf_Sat_fut_def)
  have out': "{lowest_out s .. highest_out s} =
      {i. \<exists>j. (v,i,j) \<in> SEQ_fut proj ooov\<alpha> (insert (v,tp) ooov\<beta>) \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s \<and> tp_qualifies I obs i j}"
  proof -
    have "{i. \<exists>j. (v,i,j) \<in> SEQ_fut proj ooov\<alpha> (insert (v,tp) ooov\<beta>) \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s \<and> tp_qualifies I obs i j}
        = {i. \<exists>j. (v,i,j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s \<and> tp_qualifies I obs i j}"
      using seq_eq by blast
    with out show ?thesis by simp
  qed
  have rs: "region_subsumes_fut proj I obs ooov\<alpha> v s" using wf by (simp add: wf_Sat_fut_def)
  show ?thesis using pre' out' rs by (simp add: wf_Sat_fut_def)
qed

text \<open>Future: \<beta>-insert inside the tp-region preserves wf_Sat_fut (the new output is region_subsumed).\<close>
lemma wf_Sat_insert_beta_in_region_fut:
  assumes wf:  "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v s"
      and reg1: "lowest_tp s \<le> tp" and reg2: "tp \<le> highest_tp s"
  shows "wf_Sat_fut proj I obs ooov\<alpha> (insert (v, tp) ooov\<beta>) v s"
proof -
  let ?\<beta>' = "insert (v, tp) ooov\<beta>"
  let ?R = "\<lambda>\<beta>. {i. \<exists>j. (v,i,j) \<in> SEQ_fut proj ooov\<alpha> \<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s \<and> tp_qualifies I obs i j}"
  from wf have pre: "wf_Sat_pre Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v s" by (rule wf_Sat_fut_imp_pre)
  from wf have sub: "region_subsumes_fut proj I obs ooov\<alpha> v s" by (simp add: wf_Sat_fut_def)
  have pre': "wf_Sat_pre Temporal.Future proj I obs ooov\<alpha> ?\<beta>' v s"
    using pre by (auto simp: wf_Sat_pre_Future_unfold)
  from wf have out: "{lowest_out s..highest_out s} = ?R ooov\<beta>" by (simp add: wf_Sat_fut_def)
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
  from pre' out' show ?thesis by (simp add: wf_Sat_fut_def sub)
qed

text \<open>Future dual of @{thm [source] wf_Sat_insert_beta_any}.\<close>
lemma wf_Sat_insert_beta_any_fut:
  assumes wf: "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v s"
  shows "wf_Sat_fut proj I obs ooov\<alpha> (insert (v, tp) ooov\<beta>) v s"
proof (cases "tp < lowest_tp s \<or> highest_tp s < tp")
  case True
  show ?thesis by (rule wf_Sat_insert_beta_off_region_fut[OF wf True])
next
  case False
  hence le1: "lowest_tp s \<le> tp" and le2: "tp \<le> highest_tp s" by auto
  show ?thesis by (rule wf_Sat_insert_beta_in_region_fut[OF wf le1 le2])
qed

text \<open>Future dual of @{thm [source] compute_sat_Inl_no_out}.\<close>
lemma compute_sat_Inl_no_out_fut:
  assumes cs:   "compute_sat Temporal.Future i I obs pseq = (Inl sq, ov)"
      and wfobs: "wf_obs_seq obs"
      and inv:  "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and dist: "distinct pseq"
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
    have "\<forall>m. k \<le> m \<and> m < i \<longrightarrow> (proj v,m) \<in> ooov\<alpha>" using run by auto
    thus "?S \<le> k" by (rule get_pseq_run_complete_fut[where proj=proj and v=v, OF inv dist])
  qed
  have gp: "get_pseq Temporal.Future i pseq = Range ?S i" by (simp add: get_pseq_def)
  have ov_emp: "qual_band_fut I obs i (get_pseq Temporal.Future i pseq) = Empty"
    using cs by (auto simp: compute_sat_def Let_def split: if_splits)
  have "in_range k (qual_band_fut I obs i (get_pseq Temporal.Future i pseq))"
    using qual_band_fut_in_range[OF wfobs] ik Sk tqk
    by (auto simp: in_range_def) (metis gp Ranges.simps(5))
  thus False using ov_emp by (simp add: in_range_def)
qed

text \<open>Future dual of @{thm [source] compute_sat_Inr_endpoints}: the single-tp Sat is sat_endpoints_ok_fut.\<close>
lemma compute_sat_Inr_endpoints_fut:
  assumes cs: "compute_sat Temporal.Future i I obs pseq = (Inr lone, ov)"
  shows "sat_endpoints_ok_fut I obs lone"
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
    unfolding sat_endpoints_ok_fut_def lone_eq Sat.sel
    using qb ov_R Slo hii lohi by auto
qed

text \<open>Future dual of @{thm [source] wf_Sats_insert_into_active_no_overlap_struct}: structural no-overlap insert.\<close>
lemma wf_Sats_insert_into_active_no_overlap_struct_fut:
  assumes wf_act:    "\<forall>s\<in>set (active sats). wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v s"
      and sorted_tp: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (active sats)"
      and nov:       "\<not> overlap (active sats) Temporal.Future"
      and wf_new:    "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v new_sat"
      and no_conn:
          "\<forall>s \<in> set (active sats). \<not> is_connected Temporal.Future new_sat s
                                  \<and> \<not> is_connected Temporal.Future s new_sat"
      and disjoint_reg:
          "\<forall>s \<in> set (active sats). highest_tp new_sat < lowest_tp s
                                  \<or> highest_tp s < lowest_tp new_sat"
  shows "(\<forall>s\<in>set (sort_key highest_tp (active sats @ [new_sat])). wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v s)
       \<and> sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (sort_key highest_tp (active sats @ [new_sat]))
       \<and> \<not> overlap (sort_key highest_tp (active sats @ [new_sat])) Temporal.Future"
proof -
  have bounds_active: "\<forall>s \<in> set (active sats). lowest_tp s \<le> highest_tp s"
    using wf_act by (auto simp: wf_Sat_fut_def wf_Sat_pre_def)
  have bounds_new: "lowest_tp new_sat \<le> highest_tp new_sat"
    using wf_new by (auto simp: wf_Sat_fut_def wf_Sat_pre_def)
  have htp_distinct: "\<forall>s \<in> set (active sats). highest_tp s \<noteq> highest_tp new_sat"
    using disjoint_reg bounds_active bounds_new by force
  have s_strict: "sorted_wrt (\<lambda>x y. highest_tp x < highest_tp y) (active sats)"
    using sorted_wrt_lt_implies_strict_highest[OF sorted_tp bounds_active] .
  have sort_eq: "sort_key highest_tp (active sats @ [new_sat])
              = insort_key highest_tp new_sat (active sats)"
    using sort_key_snoc_distinct_strict[OF s_strict htp_distinct] .
  have set_eq: "set (sort_key highest_tp (active sats @ [new_sat]))
              = insert new_sat (set (active sats))" by simp
  have c1: "\<forall>s\<in>set (sort_key highest_tp (active sats @ [new_sat])). wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v s"
    using wf_act wf_new set_eq by auto
  have c2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (sort_key highest_tp (active sats @ [new_sat]))"
    unfolding sort_eq
    using sorted_wrt_lt_insort_key_highest[OF sorted_tp disjoint_reg bounds_new bounds_active] .
  have c4: "\<not> overlap (sort_key highest_tp (active sats @ [new_sat])) Temporal.Future"
    unfolding sort_eq
    using not_overlap_insort_key[OF nov no_conn] .
  show ?thesis using c1 c2 c4 by blast
qed



text \<open>Coverage-based per-step structural insert (the \<alpha>-path replacement for the gapfree-based
  @{thm wf_Sats_insert_into_active_struct}): merge correctness comes from @{thm chain_merge_wf_cov}
  (coverage), discharged from the GLOBAL coverage "every firing \<beta> is covered by @{term \<open>insert new_sat (set (active sats))\<close>}"
  via @{thm merge_block_region_sep} (pre/post lie outside the cc-hull, so a covered \<beta> inside the hull
  is covered by an element of the merge block).  Also needs @{term disjoint_reg} (new_sat's tp-region
  disjoint from the active regions — true on the \<alpha>-path, the regions there are pairwise disjoint).\<close>




text \<open>⭐ Future dual of @{thm [source] chain_merge_wf_cov} (MANUAL — reach directions flipped: seq=fold min,
  wf_Sat_pre_Future conjuncts, run {seq..<lt} via min-seq elem, mid-gap & rs via the upper element's
  downward reach (gap_subsume_dir_fut), mirroring the Past's tp-vs-sat-region case split).\<close>
lemma chain_merge_wf_cov_fut:
  assumes wf_sat:  "wf_Sat_fut proj I obs ooov\<alpha> B v sat"
      and wf_xs:   "\<forall>x\<in>set xs. wf_Sat_fut proj I obs ooov\<alpha> B v x"
      and conn:    "\<forall>x\<in>set xs. is_connected Temporal.Future sat x \<or> is_connected Temporal.Future x sat"
      and cover:   "\<forall>j q. fold min (map lowest_tp xs) (lowest_tp sat) \<le> j
                          \<and> j \<le> fold max (map highest_tp xs) (highest_tp sat)
                          \<and> (v,q,j) \<in> SEQ_fut proj ooov\<alpha> B \<and> tp_qualifies I obs q j
                        \<longrightarrow> (\<exists>e\<in>insert sat (set xs). lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
      and wfobs:   "wf_obs_seq obs"
  shows "wf_Sat_fut proj I obs ooov\<alpha> B v (fst (chain_merge Temporal.Future sat xs acc))"
proof -
  let ?cc = "fst (chain_merge Temporal.Future sat xs acc)"
  let ?L = "fold min (map lowest_tp xs) (lowest_tp sat)"
  let ?H = "fold max (map highest_tp xs) (highest_tp sat)"
  let ?S = "fold min (map seq xs) (seq sat)"
  let ?LO = "fold min (map lowest_out xs) (lowest_out sat)"
  let ?HO = "fold max (map highest_out xs) (highest_out sat)"
  have fL: "lowest_tp ?cc = ?L" by (rule chain_merge_lowest_tp_fut)
  have fH: "highest_tp ?cc = ?H" by (rule chain_merge_highest_tp_fut)
  have fS: "seq ?cc = ?S" by (rule chain_merge_seq_fut)
  have fLO: "lowest_out ?cc = ?LO" by (rule chain_merge_lowest_out_fut)
  have fHO: "highest_out ?cc = ?HO" by (rule chain_merge_highest_out_fut)
  have wfp: "\<And>e. e \<in> insert sat (set xs) \<Longrightarrow> wf_Sat_pre Temporal.Future proj I obs ooov\<alpha> B v e"
    using wf_sat wf_xs wf_Sat_fut_imp_pre by blast
  have eb: "\<And>e. e \<in> insert sat (set xs) \<Longrightarrow>
       lowest_tp e \<le> highest_tp e \<and> lowest_out e \<le> highest_out e \<and>
       seq e \<le> highest_tp e \<and> lowest_out e \<le> lowest_tp e \<and>
       highest_out e \<le> highest_tp e \<and> seq e \<le> lowest_out e \<and>
       (v, lowest_tp e) \<in> B \<and> (v, highest_tp e) \<in> B \<and>
       (\<forall>m\<in>{lowest_tp e+1..highest_tp e-1}. (proj v,m)\<in>ooov\<alpha> \<or> (v,m)\<in>B) \<and>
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
  have pre: "wf_Sat_pre Temporal.Future proj I obs ooov\<alpha> B v ?cc"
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
    show "\<forall>k\<in>{?L+1..?H-1}. (proj v,k) \<in> ooov\<alpha> \<or> (v,k) \<in> B"
    proof
      fix k assume kin: "k \<in> {?L+1..?H-1}"
      hence kL: "?L < k" and kH: "k < ?H" by auto
      show "(proj v,k) \<in> ooov\<alpha> \<or> (v,k) \<in> B"
      proof (cases "\<exists>e\<in>insert sat (set xs). lowest_tp e \<le> k \<and> k \<le> highest_tp e")
        case True
        then obtain e where ein: "e\<in>insert sat (set xs)" and ek1: "lowest_tp e \<le> k" and ek2: "k \<le> highest_tp e" by blast
        have eint: "\<forall>m\<in>{lowest_tp e+1..highest_tp e-1}. (proj v,m)\<in>ooov\<alpha> \<or> (v,m)\<in>B"
          and eB1: "(v, lowest_tp e)\<in>B" and eB2: "(v, highest_tp e)\<in>B" using eb[OF ein] by blast+
        show ?thesis
        proof (cases "k = lowest_tp e \<or> k = highest_tp e")
          case True thus ?thesis using eB1 eB2 by auto
        next
          case False
          with ek1 ek2 have "k \<in> {lowest_tp e+1..highest_tp e-1}" by auto
          thus ?thesis using eint by blast
        qed
      next
        case False
        hence nogap: "\<forall>e\<in>insert sat (set xs). \<not>(lowest_tp e \<le> k \<and> k \<le> highest_tp e)" by blast
        show ?thesis
        proof (cases "k < lowest_tp sat")
          case True
          have "\<exists>e0\<in>insert sat (set xs). lowest_tp e0 = ?L" using fold_min_in[of lowest_tp xs "lowest_tp sat"] by auto
          then obtain e0 where e0in: "e0\<in>insert sat (set xs)" and e0L: "lowest_tp e0 = ?L" by blast
          have e0xs: "e0 \<in> set xs"
          proof (cases "e0 = sat")
            case True hence "lowest_tp sat = ?L" using e0L by simp
            with kL \<open>k < lowest_tp sat\<close> have False by linarith
            thus ?thesis ..
          next case False thus ?thesis using e0in by simp qed
          have e0_below: "highest_tp e0 < k" using nogap e0in e0L kL by force
          have "seq sat \<le> highest_tp e0 + 1" using cb[OF e0xs] by blast
          hence "seq sat \<le> k" using e0_below by linarith
          hence "k \<in> {seq sat..<lowest_tp sat}" using \<open>k < lowest_tp sat\<close> by simp
          with eb[OF insertI1] show ?thesis by blast
        next
          case False
          have ki: "highest_tp sat < k"
          proof - have a: "lowest_tp sat \<le> k" using False by simp
            have "\<not>(lowest_tp sat \<le> k \<and> k \<le> highest_tp sat)" using nogap by blast
            with a show ?thesis by auto qed
          have "\<exists>e1\<in>insert sat (set xs). highest_tp e1 = ?H" using fold_max_in[of highest_tp xs "highest_tp sat"] by auto
          then obtain e1 where e1in: "e1\<in>insert sat (set xs)" and e1H: "highest_tp e1 = ?H" by blast
          have e1xs: "e1 \<in> set xs"
          proof (cases "e1 = sat")
            case True hence "highest_tp sat = ?H" using e1H by simp
            with kH ki have False by linarith
            thus ?thesis ..
          next case False thus ?thesis using e1in by simp qed
          have e1_above: "k < lowest_tp e1" using nogap e1in e1H kH by force
          have "seq e1 \<le> highest_tp sat + 1" using cb[OF e1xs] by blast
          hence "seq e1 \<le> k" using ki by linarith
          hence "k \<in> {seq e1..<lowest_tp e1}" using e1_above by simp
          with eb[OF e1in] show ?thesis by blast
        qed
      qed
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
    hence "wf_Sat_fut proj I obs ooov\<alpha> B v e" using wf_sat wf_xs by auto
    thus "{lowest_out e..highest_out e} =
          {q. \<exists>j. (v,q,j)\<in>SEQ_fut proj ooov\<alpha> B \<and> lowest_tp e\<le>j \<and> j\<le>highest_tp e \<and> tp_qualifies I obs q j}"
      by (simp add: wf_Sat_fut_def)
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
    have "\<exists>e\<in>insert sat (set xs). lowest_tp e \<le> j \<and> j \<le> highest_tp e"
      using cover jL jH j1 j4 by blast
    then obtain e where ein: "e\<in>insert sat (set xs)" and ej1: "lowest_tp e\<le>j" and ej2: "j\<le>highest_tp e" by blast
    have "q \<in> {lowest_out e..highest_out e}" using eout[OF ein] j1 ej1 ej2 j4 by blast
    hence "lowest_out e \<le> q" and "q \<le> highest_out e" by auto
    moreover have "?LO \<le> lowest_out e" using fmin_le[where f=lowest_out, OF ein] by simp
    moreover have "highest_out e \<le> ?HO" using fmax_ge[where f=highest_out, OF ein] by simp
    ultimately show "q \<in> {?LO..?HO}" by simp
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
      have ers: "region_subsumes_fut proj I obs ooov\<alpha> v e" using wf_sat wf_xs ein by (auto simp: wf_Sat_fut_def)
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
        have wfe0: "wf_Sat_fut proj I obs ooov\<alpha> B v e0" using wf_xs e0xs by blast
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
        have wfe1: "wf_Sat_fut proj I obs ooov\<alpha> B v e1" using wf_xs e1xs by blast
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
  show ?thesis using pre out rs by (rule wf_Sat_pre_imp_wf_fut)
qed


lemma merge_block_region_sep_fut:
  assumes wf_act:    "\<forall>s\<in>set (active sats). wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v s"
      and sorted_tp: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (active sats)"
      and nov:       "\<not> overlap (active sats) Temporal.Future"
      and wf_new:    "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v new_sat"
      and wfobs:     "wf_obs_seq obs"
      and conn_ex:   "\<exists>s\<in>set (active sats). is_connected Temporal.Future new_sat s \<or> is_connected Temporal.Future s new_sat"
      and eok_new:   "sat_endpoints_ok_fut I obs new_sat"
      and eok_act:   "\<forall>s\<in>set (active sats). sat_endpoints_ok_fut I obs s"
  shows "(\<forall>x\<in>set (map snd (takeWhile (\<lambda>(b,s). \<not>b) (zip (map (\<lambda>sa. is_connected Temporal.Future new_sat sa \<or> is_connected Temporal.Future sa new_sat) (active sats)) (active sats)))).
            highest_tp x < lowest_tp (fst (chain_merge Temporal.Future new_sat (map snd (takeWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip (map (\<lambda>sa. is_connected Temporal.Future new_sat sa \<or> is_connected Temporal.Future sa new_sat) (active sats)) (active sats))))) [])))
       \<and> (\<forall>y\<in>set (map snd (dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip (map (\<lambda>sa. is_connected Temporal.Future new_sat sa \<or> is_connected Temporal.Future sa new_sat) (active sats)) (active sats))))).
            highest_tp (fst (chain_merge Temporal.Future new_sat (map snd (takeWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip (map (\<lambda>sa. is_connected Temporal.Future new_sat sa \<or> is_connected Temporal.Future sa new_sat) (active sats)) (active sats))))) [])) < lowest_tp y)"
proof -
  let ?conn = "map (\<lambda>sa. is_connected Temporal.Future new_sat sa \<or> is_connected Temporal.Future sa new_sat) (active sats)"
  let ?z = "zip ?conn (active sats)"
  let ?pre  = "map snd (takeWhile (\<lambda>(b,s). \<not>b) ?z)"
  let ?mid  = "map snd (takeWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) ?z))"
  let ?post = "map snd (dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) ?z))"
  let ?cc   = "fst (chain_merge Temporal.Future new_sat ?mid [])"
  have split: "?pre @ ?mid @ ?post = active sats"
    using active_split3[of ?conn "active sats"] by simp
  have active_eq: "active sats = ?pre @ ?mid @ ?post" using split by simp
  have seteq: "set (active sats) = set ?pre \<union> set ?mid \<union> set ?post"
    by (metis active_eq append.assoc set_append)
  have wf_pre: "\<forall>x\<in>set ?pre. wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v x" using wf_act seteq by auto
  have wf_mid: "\<forall>x\<in>set ?mid. wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v x" using wf_act seteq by auto
  have wf_post: "\<forall>x\<in>set ?post. wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v x" using wf_act seteq by auto
  have sorted_out: "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) (active sats)"
    by (rule sorted_wrt_output_ordered_fut[OF wf_act sorted_tp nov wfobs])
  have gap_out: "sorted_wrt (\<lambda>x y. Suc (highest_out x) < lowest_out y) (active sats)"
    by (rule active_output_gap_fut[OF wf_act sorted_tp nov wfobs])
  have mid_conn: "\<forall>m\<in>set ?mid. is_connected Temporal.Future new_sat m \<or> is_connected Temporal.Future m new_sat"
  proof
    fix m assume "m \<in> set ?mid"
    then obtain b where bm: "(b,m) \<in> set (takeWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) ?z))" by auto
    from set_takeWhileD[OF bm] have bt: "b" and ind: "(b,m) \<in> set (dropWhile (\<lambda>(b,s). \<not>b) ?z)" by auto
    from ind set_dropWhile_subset have "(b,m) \<in> set ?z" by fast
    then have "b = (is_connected Temporal.Future new_sat m \<or> is_connected Temporal.Future m new_sat)" by (rule in_zip_map_self)
    with bt show "is_connected Temporal.Future new_sat m \<or> is_connected Temporal.Future m new_sat" by simp
  qed
  have mid_ne: "?mid \<noteq> []"
  proof (rule takeWhile_mid_ne)
    show "length ?conn = length (active sats)" by simp
    show "\<exists>b\<in>set ?conn. b" using conn_ex by auto
  qed
  have cc_lt: "lowest_tp ?cc = fold min (map lowest_tp ?mid) (lowest_tp new_sat)" by (rule chain_merge_lowest_tp_fut)
  have cc_ht: "highest_tp ?cc = fold max (map highest_tp ?mid) (highest_tp new_sat)" by (rule chain_merge_highest_tp_fut)
  have sorted_tp': "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (?pre @ ?mid @ ?post)" unfolding split by (rule sorted_tp)
  have sorted_out': "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) (?pre @ ?mid @ ?post)" unfolding split by (rule sorted_out)
  have gap_out': "sorted_wrt (\<lambda>x y. Suc (highest_out x) < lowest_out y) (?pre @ ?mid @ ?post)" unfolding split by (rule gap_out)
  have tp_pre_mid: "\<forall>x\<in>set ?pre. \<forall>m\<in>set ?mid. highest_tp x < lowest_tp m"
    using sorted_tp' by (auto simp: sorted_wrt_append)
  have tp_mid_post: "\<forall>m\<in>set ?mid. \<forall>y\<in>set ?post. highest_tp m < lowest_tp y"
    using sorted_tp' by (auto simp: sorted_wrt_append)
  have gap_pre_mid: "\<forall>x\<in>set ?pre. \<forall>m\<in>set ?mid. Suc (highest_out x) < lowest_out m"
    using gap_out' by (auto simp: sorted_wrt_append)
  have gap_mid_post: "\<forall>m\<in>set ?mid. \<forall>y\<in>set ?post. Suc (highest_out m) < lowest_out y"
    using gap_out' by (auto simp: sorted_wrt_append)
  have pre_nonconn: "\<forall>x\<in>set ?pre. \<not> (is_connected Temporal.Future new_sat x \<or> is_connected Temporal.Future x new_sat)"
  proof
    fix x assume "x \<in> set ?pre"
    then obtain b where bx: "(b,x) \<in> set (takeWhile (\<lambda>(b,s). \<not>b) ?z)" by auto
    from set_takeWhileD[OF bx] have bf: "\<not>b" and inz: "(b,x) \<in> set ?z" by auto
    from inz have "b = (is_connected Temporal.Future new_sat x \<or> is_connected Temporal.Future x new_sat)" by (rule in_zip_map_self)
    with bf show "\<not> (is_connected Temporal.Future new_sat x \<or> is_connected Temporal.Future x new_sat)" by simp
  qed
  have post_nonconn: "\<forall>y\<in>set ?post. \<not> (is_connected Temporal.Future new_sat y \<or> is_connected Temporal.Future y new_sat)"
  proof (cases "?post = []")
    case True show ?thesis by (simp add: True)
  next
    case False
    have Dne: "dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) ?z) \<noteq> []" using False by auto
    obtain bh sh ys where dwc: "dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) ?z) = (bh, sh) # ys"
      using Dne by (cases "dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) ?z)") auto
    from dwc have "\<not> (\<lambda>(b::bool,s::Sat). b) (bh, sh)" by (metis (no_types, lifting) dropWhile_eq_Cons_conv)
    hence bhF: "\<not> bh" by simp
    have hd_in: "(bh, sh) \<in> set ?z"
    proof -
      have "(bh,sh) \<in> set (dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) ?z))" using dwc by simp
      thus ?thesis using set_dropWhile_subset by (meson subset_iff)
    qed
    from hd_in have "bh = (is_connected Temporal.Future new_sat sh \<or> is_connected Temporal.Future sh new_sat)" by (rule in_zip_map_self)
    with bhF have ncb: "\<not> (is_connected Temporal.Future new_sat sh \<or> is_connected Temporal.Future sh new_sat)" by simp
    have post_cons: "?post = sh # map snd ys" using dwc by simp
    have lm_in: "last ?mid \<in> set ?mid" by (rule last_in_set[OF mid_ne])
    have ca: "is_connected Temporal.Future new_sat (last ?mid) \<or> is_connected Temporal.Future (last ?mid) new_sat"
      using mid_conn lm_in by blast
    have wf_lmpost: "\<forall>x\<in>set ((last ?mid) # ?post). wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v x"
      using wf_mid wf_post lm_in by auto
    have sordM: "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) (?mid @ ?post)"
      using sorted_out' by (auto simp: sorted_wrt_append)
    have sord_lmpost: "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) ((last ?mid) # ?post)"
    proof -
      from sordM have sP: "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) ?post"
        and mp: "\<forall>m\<in>set ?mid. \<forall>y\<in>set ?post. highest_out m < lowest_out y" by (auto simp: sorted_wrt_append)
      have "\<forall>y\<in>set ?post. highest_out (last ?mid) < lowest_out y" using mp lm_in by blast
      with sP show ?thesis by simp
    qed
    have "\<forall>c\<in>set (sh # map snd ys). \<not> (is_connected Temporal.Future new_sat c \<or> is_connected Temporal.Future c new_sat)"
    proof (rule conn_false_stays_right_fut)
      show "\<forall>x\<in>set ((last ?mid) # sh # map snd ys). wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v x"
        using wf_lmpost post_cons by simp
      show "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v new_sat" by (rule wf_new)
      show "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) ((last ?mid) # sh # map snd ys)"
        using sord_lmpost post_cons by simp
      show "is_connected Temporal.Future new_sat (last ?mid) \<or> is_connected Temporal.Future (last ?mid) new_sat" by (rule ca)
      show "\<not> (is_connected Temporal.Future new_sat sh \<or> is_connected Temporal.Future sh new_sat)" by (rule ncb)
    qed
    thus ?thesis using post_cons by simp
  qed
  have hd_in_mid: "hd ?mid \<in> set ?mid" by (rule hd_in_set[OF mid_ne])
  have last_in_mid: "last ?mid \<in> set ?mid" by (rule last_in_set[OF mid_ne])
  have cl_out: "\<forall>x\<in>set ?pre. highest_out x + 1 < lowest_out new_sat"
  proof
    fix x assume xpre: "x \<in> set ?pre"
    have wfx: "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v x" using wf_pre xpre by blast
    have ncx: "\<not> (is_connected Temporal.Future new_sat x \<or> is_connected Temporal.Future x new_sat)" using pre_nonconn xpre by blast
    have wfm: "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v (hd ?mid)" using wf_mid hd_in_mid by blast
    have cm: "is_connected Temporal.Future new_sat (hd ?mid) \<or> is_connected Temporal.Future (hd ?mid) new_sat" using mid_conn hd_in_mid by blast
    have loxhox: "lowest_out x \<le> highest_out x" using wfx by (auto simp: wf_Sat_fut_def wf_Sat_pre_def)
    from conn_band_fut[OF wf_new wfm cm] have m_le: "lowest_out (hd ?mid) \<le> highest_out new_sat + 1" by blast
    have gxm: "Suc (highest_out x) < lowest_out (hd ?mid)" using gap_pre_mid xpre hd_in_mid by blast
    from nonconn_dichotomy_fut[OF wf_new wfx ncx]
    have "highest_out x + 1 < lowest_out new_sat \<or> highest_out new_sat + 1 < lowest_out x" .
    moreover have "\<not> (highest_out new_sat + 1 < lowest_out x)" using loxhox m_le gxm by linarith
    ultimately show "highest_out x + 1 < lowest_out new_sat" by auto
  qed
  have cl_tp: "\<forall>x\<in>set ?pre. highest_tp x < lowest_tp new_sat"
  proof
    fix x assume xpre: "x \<in> set ?pre"
    have wfx: "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v x" using wf_pre xpre by blast
    have xact: "x \<in> set (active sats)" using xpre seteq by blast
    have "highest_out x + 1 < lowest_out new_sat" using cl_out xpre by blast
    hence outx: "highest_out x < lowest_out new_sat" by linarith
    have eokx: "sat_endpoints_ok_fut I obs x" using eok_act xact by blast
    have disjx: "highest_tp x < lowest_tp new_sat \<or> highest_tp new_sat < lowest_tp x"
      using wf_Sat_region_overlap_imp_connected_E_fut[OF wf_new wfx eok_new eokx] pre_nonconn xpre wfobs by blast
    show "highest_tp x < lowest_tp new_sat"
      by (rule wf_Sat_output_region_order_fut[OF wfx wf_new wfobs disjx outx])
  qed
  have cr_out: "\<forall>y\<in>set ?post. highest_out new_sat + 1 < lowest_out y"
  proof
    fix y assume ypost: "y \<in> set ?post"
    have wfy: "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v y" using wf_post ypost by blast
    have ncy: "\<not> (is_connected Temporal.Future new_sat y \<or> is_connected Temporal.Future y new_sat)" using post_nonconn ypost by blast
    have wfm: "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v (last ?mid)" using wf_mid last_in_mid by blast
    have cm: "is_connected Temporal.Future new_sat (last ?mid) \<or> is_connected Temporal.Future (last ?mid) new_sat" using mid_conn last_in_mid by blast
    have loyhoy: "lowest_out y \<le> highest_out y" using wfy by (auto simp: wf_Sat_fut_def wf_Sat_pre_def)
    from conn_band_fut[OF wf_new wfm cm] have m_le: "lowest_out new_sat \<le> highest_out (last ?mid) + 1" by blast
    have gmy: "Suc (highest_out (last ?mid)) < lowest_out y" using gap_mid_post last_in_mid ypost by blast
    from nonconn_dichotomy_fut[OF wf_new wfy ncy]
    have "highest_out y + 1 < lowest_out new_sat \<or> highest_out new_sat + 1 < lowest_out y" .
    moreover have "\<not> (highest_out y + 1 < lowest_out new_sat)" using loyhoy m_le gmy by linarith
    ultimately show "highest_out new_sat + 1 < lowest_out y" by blast
  qed
  have cr_tp: "\<forall>y\<in>set ?post. highest_tp new_sat < lowest_tp y"
  proof
    fix y assume ypost: "y \<in> set ?post"
    have wfy: "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v y" using wf_post ypost by blast
    have yact: "y \<in> set (active sats)" using ypost seteq by blast
    have "highest_out new_sat + 1 < lowest_out y" using cr_out ypost by blast
    hence outy: "highest_out new_sat < lowest_out y" by linarith
    have eoky: "sat_endpoints_ok_fut I obs y" using eok_act yact by blast
    have disjy: "highest_tp new_sat < lowest_tp y \<or> highest_tp y < lowest_tp new_sat"
      using wf_Sat_region_overlap_imp_connected_E_fut[OF wf_new wfy eok_new eoky] post_nonconn ypost wfobs by blast
    show "highest_tp new_sat < lowest_tp y"
      by (rule wf_Sat_output_region_order_fut[OF wf_new wfy wfobs disjy outy])
  qed
  have pre_cc: "\<forall>x\<in>set ?pre. highest_tp x < lowest_tp ?cc"
  proof
    fix x assume xpre: "x \<in> set ?pre"
    have "highest_tp x < lowest_tp new_sat" using cl_tp xpre by blast
    moreover have "\<forall>z\<in>set (map lowest_tp ?mid). highest_tp x < z" using tp_pre_mid xpre by auto
    ultimately have "highest_tp x < fold min (map lowest_tp ?mid) (lowest_tp new_sat)" by (simp add: less_fold_min_iff)
    thus "highest_tp x < lowest_tp ?cc" using cc_lt by simp
  qed
  have cc_post: "\<forall>y\<in>set ?post. highest_tp ?cc < lowest_tp y"
  proof
    fix y assume ypost: "y \<in> set ?post"
    have "highest_tp new_sat < lowest_tp y" using cr_tp ypost by blast
    moreover have "\<forall>z\<in>set (map highest_tp ?mid). z < lowest_tp y" using tp_mid_post ypost by auto
    ultimately have "fold max (map highest_tp ?mid) (highest_tp new_sat) < lowest_tp y" by (simp add: fold_max_less_iff)
    thus "highest_tp ?cc < lowest_tp y" using cc_ht by simp
  qed
  from pre_cc cc_post show ?thesis by blast
qed


lemma region_output_overlap_fut:
  assumes s:    "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v s"
      and lone: "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v lone"
      and pt:   "highest_tp lone = lowest_tp lone"
      and reg:  "lowest_tp s \<le> lowest_tp lone" "lowest_tp lone \<le> highest_tp s"
  shows "lowest_out lone \<le> highest_out s \<and> lowest_out s \<le> highest_out lone + 1"
proof -
  from lone have lout: "{lowest_out lone..highest_out lone} =
      {i. \<exists>j. (v,i,j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> lowest_tp lone \<le> j \<and> j \<le> highest_tp lone
              \<and> tp_qualifies I obs i j}"
    by (simp add: wf_Sat_fut_def)
  from s have sout: "{lowest_out s..highest_out s} =
      {i. \<exists>j. (v,i,j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s
              \<and> tp_qualifies I obs i j}"
    by (simp add: wf_Sat_fut_def)
  have sub: "{lowest_out lone..highest_out lone} \<subseteq> {lowest_out s..highest_out s}"
    unfolding lout sout using pt reg by fastforce
  from lone have "lowest_out lone \<le> highest_out lone" 
    by (simp add: wf_Sat_fut_def wf_Sat_pre_def)
  with sub show ?thesis by (auto simp: subset_eq)
     (meson atLeastAtMost_iff le_SucI le_refl)
qed

lemma no_conn_single_imp_off_region_fut:
  assumes wf_s:    "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v s"
      and wf_lone: "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v lone"
      and single:  "highest_tp lone = lowest_tp lone"
      and ncon:    "\<not> is_connected Temporal.Future lone s"
  shows "highest_tp lone < lowest_tp s \<or> highest_tp s < lowest_tp lone"
proof (rule ccontr)
  assume "\<not> (highest_tp lone < lowest_tp s \<or> highest_tp s < lowest_tp lone)"
  hence reg1: "lowest_tp s \<le> lowest_tp lone" and reg2: "lowest_tp lone \<le> highest_tp s"
    using single by auto
  from region_output_overlap_fut[OF wf_s wf_lone single reg1 reg2]
  have "lowest_out lone \<le> highest_out s \<and> lowest_out s \<le> highest_out lone + 1" .
  hence "is_connected Temporal.Future lone s"
    using is_connected_eq_output_overlap_fut[OF wf_lone wf_s] by simp
  with ncon show False ..
qed


text \<open>Future band extension on the LOW end: dual of \<open>qual_band_fut_extend_up\<close>.
  As the range's lower endpoint drops (a' \<le> a), the band's Max is unchanged and its Min can only drop.
  Needed by the \<alpha>-growth maintenance: Future seq reaches DOWN, so growing \<alpha> lowers seq, widening
  @{term \<open>Range (seq sat) (highest_tp sat)\<close>} at the low end.\<close>
lemma qual_band_fut_extend_down:
  assumes q: "qual_band_fut I obs j (Ranges.Range a x) = Ranges.Range l u"
      and a'a: "a' \<le> a"
  shows "\<exists>l'. qual_band_fut I obs j (Ranges.Range a' x) = Ranges.Range l' u \<and> l' \<le> l"
proof -
  let ?Q = "{i \<in> {a..x}. tp_qualifies I obs i j}"
  let ?Q' = "{i \<in> {a'..x}. tp_qualifies I obs i j}"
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

text \<open>\<alpha>-KEYSTONE (Future): the per-Sat \<alpha>-update preserves @{const wf_Sat_fut} over the grown \<alpha>-set.
  Dual of @{thm [source] update_sat_alpha_wf}: Future @{const seq} reaches DOWN, so growing \<alpha> LOWERS
  seq to @{term \<open>R = low (get_pseq Temporal.Future (lowest_tp sat) pseq')\<close>}, widening the band-range
  @{term \<open>Range (seq sat) (highest_tp sat)\<close>} at the LOW end; lowest_out drops, highest_out stays.\<close>
lemma update_sat_alpha_wf_fut:
  assumes wfobs: "wf_obs_seq obs"
      and old:  "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v sat"
      and eok:  "sat_endpoints_ok_fut I obs sat"
      and inv': "set pseq' = {j. (proj v, j) \<in> ooov\<alpha>'}"
      and dist': "distinct pseq'"
      and sub:  "ooov\<alpha> \<subseteq> ooov\<alpha>'"
  shows "wf_Sat_fut proj I obs ooov\<alpha>' ooov\<beta> v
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
   and lo_eq: "lowest_out sat = max a1 (seq sat)"
   and ho_eq: "highest_out sat = min b2 ?ht"
   and a2ho: "a2 \<le> highest_out sat"
    by (auto simp: sat_endpoints_ok_fut_def)
  define R where "R \<equiv> low (get_pseq Temporal.Future ?lt pseq')"
  have a1lo: "a1 \<le> lowest_out sat" using lo_eq by simp
  have preo: "wf_Sat_pre Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v sat" using old by (rule wf_Sat_fut_imp_pre)
  from preo have P:
      "?lt \<le> ?ht" "lowest_out sat \<le> highest_out sat"
      "seq sat \<le> ?ht" "lowest_out sat \<le> ?lt" "highest_out sat \<le> ?ht" "seq sat \<le> lowest_out sat"
      "(v, ?lt) \<in> ooov\<beta>" "(v, ?ht) \<in> ooov\<beta>"
      "\<forall>k\<in>{?lt + 1 .. ?ht - 1}. (proj v, k) \<in> ooov\<alpha> \<or> (v, k) \<in> ooov\<beta>"
      "\<forall>k\<in>{seq sat ..< ?lt}. (proj v, k) \<in> ooov\<alpha>"
    by (auto simp: wf_Sat_pre_Future_unfold)
  have outo: "{lowest_out sat .. highest_out sat} =
      {q. \<exists>j. (v,q,j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> ?lt \<le> j \<and> j \<le> ?ht \<and> tp_qualifies I obs q j}"
    using old by (simp add: wf_Sat_fut_def)
  have seqR: "R \<le> seq sat"
  proof -
    have "\<forall>k. seq sat \<le> k \<and> k < ?lt \<longrightarrow> (proj v, k) \<in> ooov\<alpha>'" using P(10) sub by auto
    thus ?thesis unfolding R_def by (rule get_pseq_run_complete_fut[where proj=proj and v=v, OF inv' dist'])
  qed
  have Smin: "min (seq sat) R = R" by (rule min.absorb2[OF seqR])
  have extR: "\<And>k. R \<le> k \<Longrightarrow> k < ?lt \<Longrightarrow> (proj v, k) \<in> ooov\<alpha>'"
    unfolding R_def using get_pseq_run_alpha_fut[where proj=proj and v=v, OF inv'] by blast
  have s'eq: "pseq_fn_sat Temporal.Future sat pseq' = Sat ?lt ?ht R (lowest_out sat) (highest_out sat)"
    by (simp add: pseq_fn_sat_def Let_def R_def[symmetric] Smin)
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
    proof -
      have "\<forall>k. q \<le> k \<and> k < ?lt \<longrightarrow> (proj v,k) \<in> ooov\<alpha>'" using runq jlt by auto
      thus ?thesis unfolding R_def by (rule get_pseq_run_complete_fut[where proj=proj and v=v, OF inv' dist'])
    qed
    have qhT: "q \<le> ?ht" using jq jht by simp
    have qmem: "in_range q (qual_band_fut I obs tp (Ranges.Range R ?ht))"
      using qual_band_fut_in_range[OF wfobs] irj qR qhT by (auto simp: in_range_def)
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
        have up: "snd (approximate_ts ?lt obs) \<le> enat (fst (approximate_ts q obs)) + right I"
        proof -
          have "snd (approximate_ts ?lt obs) \<le> enat (fst (approximate_ts a1' obs)) + right I"
            using a1'q unfolding tp_qualifies_def by auto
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
  have pre': "wf_Sat_pre Temporal.Future proj I obs ooov\<alpha>' ooov\<beta> v ?res"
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
    show "\<forall>k\<in>{?lt + 1 .. ?ht - 1}. (proj v, k) \<in> ooov\<alpha>' \<or> (v, k) \<in> ooov\<beta>" using P(9) sub by auto
    show "\<forall>k\<in>{R ..< ?lt}. (proj v, k) \<in> ooov\<alpha>'" using extR by auto
  qed
  have "wf_Sat_fut proj I obs ooov\<alpha>' ooov\<beta> v ?res"
    using pre' outeq rs by (simp add: wf_Sat_fut_def)
  thus ?thesis using res_eq s'eq by simp
qed


text \<open>eok dual: the bare \<alpha>-clamp result is @{const sat_endpoints_ok_fut} (shares the keystone setup).\<close>
lemma update_sat_alpha_eok_fut:
  assumes wfobs: "wf_obs_seq obs"
      and old:  "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v sat"
      and eok:  "sat_endpoints_ok_fut I obs sat"
      and inv': "set pseq' = {j. (proj v, j) \<in> ooov\<alpha>'}"
      and dist': "distinct pseq'"
      and sub:  "ooov\<alpha> \<subseteq> ooov\<alpha>'"
  shows "sat_endpoints_ok_fut I obs
           (fst (update_sat Temporal.Future (pseq_fn_sat Temporal.Future sat pseq')
                   (qual_band_fut I obs (lowest_tp sat) (Ranges.Range (seq (pseq_fn_sat Temporal.Future sat pseq')) (highest_tp sat)))
                   (qual_band_fut I obs (highest_tp sat) (Ranges.Range (seq (pseq_fn_sat Temporal.Future sat pseq')) (highest_tp sat)))))"
proof -
  let ?lt = "lowest_tp sat" let ?ht = "highest_tp sat"
  from eok obtain a1 b1 a2 b2 where
       apl: "qual_band_fut I obs ?lt (Ranges.Range (seq sat) ?ht) = Ranges.Range a1 b1"
   and aph: "qual_band_fut I obs ?ht (Ranges.Range (seq sat) ?ht) = Ranges.Range a2 b2"
   and lo_eq: "lowest_out sat = max a1 (seq sat)"
   and ho_eq: "highest_out sat = min b2 ?ht"
   and a2ho: "a2 \<le> highest_out sat"
    by (auto simp: sat_endpoints_ok_fut_def)
  define R where "R \<equiv> low (get_pseq Temporal.Future ?lt pseq')"
  have a1lo: "a1 \<le> lowest_out sat" using lo_eq by simp
  have preo: "wf_Sat_pre Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v sat" using old by (rule wf_Sat_fut_imp_pre)
  from preo have P:
      "?lt \<le> ?ht" "lowest_out sat \<le> highest_out sat" "seq sat \<le> ?ht"
      "lowest_out sat \<le> ?lt" "highest_out sat \<le> ?ht" "seq sat \<le> lowest_out sat"
      "\<forall>k\<in>{seq sat ..< ?lt}. (proj v, k) \<in> ooov\<alpha>"
    by (auto simp: wf_Sat_pre_Future_unfold)
  have seqR: "R \<le> seq sat"
  proof -
    have "\<forall>k. seq sat \<le> k \<and> k < ?lt \<longrightarrow> (proj v, k) \<in> ooov\<alpha>'" using P(7) sub by auto
    thus ?thesis unfolding R_def by (rule get_pseq_run_complete_fut[where proj=proj and v=v, OF inv' dist'])
  qed
  have Smin: "min (seq sat) R = R" by (rule min.absorb2[OF seqR])
  have s'eq: "pseq_fn_sat Temporal.Future sat pseq' = Sat ?lt ?ht R (lowest_out sat) (highest_out sat)"
    by (simp add: pseq_fn_sat_def Let_def R_def[symmetric] Smin)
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
  have eokres: "sat_endpoints_ok_fut I obs (Sat ?lt ?ht R a1' (highest_out sat))"
    unfolding sat_endpoints_ok_fut_def Sat.sel
    using apl' aph' maxa1'R ho_eq a2'ho by auto
  thus ?thesis using res_eq s'eq by simp
qed


text \<open>Per-Sat \<alpha>-step (Future) preserves @{const wf_Sat_fut}: mirror of @{thm [source] update_sat_alpha_step_wf}
  against the corrected operator body (uses @{const new_output_fut} over @{term \<open>Range (seq s') (highest_tp s')\<close>}).\<close>
lemma update_sat_alpha_step_wf_fut:
  assumes wfobs: "wf_obs_seq obs"
      and old:  "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v sat"
      and eok:  "sat_endpoints_ok_fut I obs sat"
      and inv': "set pseq' = {j. (proj v, j) \<in> ooov\<alpha>'}"
      and dist': "distinct pseq'"
      and sub:  "ooov\<alpha> \<subseteq> ooov\<alpha>'"
  shows "wf_Sat_fut proj I obs ooov\<alpha>' ooov\<beta> v
           (let s' = pseq_fn_sat Temporal.Future sat pseq';
                prev = qual_band_fut I obs (lowest_tp s') (Ranges.Range (seq s') (highest_tp s'));
                curr = qual_band_fut I obs (highest_tp s') (Ranges.Range (seq s') (highest_tp s'))
            in if new_output_fut s' prev \<or> new_output_fut s' curr
               then fst (update_sat Temporal.Future s' prev curr) else s')"
proof -
  let ?lt = "lowest_tp sat" and ?ht = "highest_tp sat"
  let ?s' = "pseq_fn_sat Temporal.Future sat pseq'"
  note key = update_sat_alpha_wf_fut[OF wfobs old eok inv' dist' sub]
  from eok obtain a1 b1 a2 b2 where
       apl: "qual_band_fut I obs ?lt (Ranges.Range (seq sat) ?ht) = Ranges.Range a1 b1"
   and aph: "qual_band_fut I obs ?ht (Ranges.Range (seq sat) ?ht) = Ranges.Range a2 b2"
   and lo_eq: "lowest_out sat = max a1 (seq sat)"
   and ho_eq: "highest_out sat = min b2 ?ht"
   and a2ho: "a2 \<le> highest_out sat"
    by (auto simp: sat_endpoints_ok_fut_def)
  define R where "R \<equiv> low (get_pseq Temporal.Future ?lt pseq')"
  have a1lo: "a1 \<le> lowest_out sat" using lo_eq by simp
  have preo: "wf_Sat_pre Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v sat" using old by (rule wf_Sat_fut_imp_pre)
  from preo have P:
      "?lt \<le> ?ht" "lowest_out sat \<le> highest_out sat" "seq sat \<le> ?ht"
      "lowest_out sat \<le> ?lt" "highest_out sat \<le> ?ht" "seq sat \<le> lowest_out sat"
      "\<forall>k\<in>{seq sat ..< ?lt}. (proj v, k) \<in> ooov\<alpha>"
    by (auto simp: wf_Sat_pre_Future_unfold)
  have seqR: "R \<le> seq sat"
  proof -
    have "\<forall>k. seq sat \<le> k \<and> k < ?lt \<longrightarrow> (proj v, k) \<in> ooov\<alpha>'" using P(7) sub by auto
    thus ?thesis unfolding R_def by (rule get_pseq_run_complete_fut[where proj=proj and v=v, OF inv' dist'])
  qed
  have Smin: "min (seq sat) R = R" by (rule min.absorb2[OF seqR])
  have s'eq: "?s' = Sat ?lt ?ht R (lowest_out sat) (highest_out sat)"
    by (simp add: pseq_fn_sat_def Let_def R_def[symmetric] Smin)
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
    show ?thesis unfolding lets using True key by (simp add: s'eq)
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
    have wfs': "wf_Sat_fut proj I obs ooov\<alpha>' ooov\<beta> v ?s'"
      using key res_eq by (simp add: s'eq)
    show ?thesis unfolding lets using False wfs' by simp
  qed
qed

text \<open>Per-Sat \<alpha>-step (Future) preserves @{const sat_endpoints_ok_fut}.\<close>
lemma update_sat_alpha_step_eok_fut:
  assumes wfobs: "wf_obs_seq obs"
      and old:  "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v sat"
      and eok:  "sat_endpoints_ok_fut I obs sat"
      and inv': "set pseq' = {j. (proj v, j) \<in> ooov\<alpha>'}"
      and dist': "distinct pseq'"
      and sub:  "ooov\<alpha> \<subseteq> ooov\<alpha>'"
  shows "sat_endpoints_ok_fut I obs
           (let s' = pseq_fn_sat Temporal.Future sat pseq';
                prev = qual_band_fut I obs (lowest_tp s') (Ranges.Range (seq s') (highest_tp s'));
                curr = qual_band_fut I obs (highest_tp s') (Ranges.Range (seq s') (highest_tp s'))
            in if new_output_fut s' prev \<or> new_output_fut s' curr
               then fst (update_sat Temporal.Future s' prev curr) else s')"
proof -
  let ?lt = "lowest_tp sat" and ?ht = "highest_tp sat"
  let ?s' = "pseq_fn_sat Temporal.Future sat pseq'"
  note keyeok = update_sat_alpha_eok_fut[OF wfobs old eok inv' dist' sub]
  from eok obtain a1 b1 a2 b2 where
       apl: "qual_band_fut I obs ?lt (Ranges.Range (seq sat) ?ht) = Ranges.Range a1 b1"
   and aph: "qual_band_fut I obs ?ht (Ranges.Range (seq sat) ?ht) = Ranges.Range a2 b2"
   and lo_eq: "lowest_out sat = max a1 (seq sat)"
   and ho_eq: "highest_out sat = min b2 ?ht"
   and a2ho: "a2 \<le> highest_out sat"
    by (auto simp: sat_endpoints_ok_fut_def)
  define R where "R \<equiv> low (get_pseq Temporal.Future ?lt pseq')"
  have a1lo: "a1 \<le> lowest_out sat" using lo_eq by simp
  have preo: "wf_Sat_pre Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v sat" using old by (rule wf_Sat_fut_imp_pre)
  from preo have P:
      "?lt \<le> ?ht" "lowest_out sat \<le> highest_out sat" "seq sat \<le> ?ht"
      "lowest_out sat \<le> ?lt" "highest_out sat \<le> ?ht" "seq sat \<le> lowest_out sat"
      "\<forall>k\<in>{seq sat ..< ?lt}. (proj v, k) \<in> ooov\<alpha>"
    by (auto simp: wf_Sat_pre_Future_unfold)
  have seqR: "R \<le> seq sat"
  proof -
    have "\<forall>k. seq sat \<le> k \<and> k < ?lt \<longrightarrow> (proj v, k) \<in> ooov\<alpha>'" using P(7) sub by auto
    thus ?thesis unfolding R_def by (rule get_pseq_run_complete_fut[where proj=proj and v=v, OF inv' dist'])
  qed
  have Smin: "min (seq sat) R = R" by (rule min.absorb2[OF seqR])
  have s'eq: "?s' = Sat ?lt ?ht R (lowest_out sat) (highest_out sat)"
    by (simp add: pseq_fn_sat_def Let_def R_def[symmetric] Smin)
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
    have "sat_endpoints_ok_fut I obs ?s'"
      unfolding sat_endpoints_ok_fut_def s'eq Sat.sel
      using apl' aph' ho_eq a2'ho maxa1'R by auto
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
      and inv': "set pseq' = {j. (proj v, j) \<in> ooov\<alpha>'}"
      and dist': "distinct pseq'"
      and sub: "ooov\<alpha> \<subseteq> ooov\<alpha>'"
      and sats0wf: "\<forall>s\<in>set sats0. wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v s \<and> sat_endpoints_ok_fut I obs s"
      and keptwf: "\<forall>s\<in>set kept. wf_Sat_fut proj I obs ooov\<alpha>' ooov\<beta> v s"
      and updwf:  "\<forall>s\<in>set upd.  wf_Sat_fut proj I obs ooov\<alpha>' ooov\<beta> v s"
  shows "\<forall>s \<in> set (fst (split_on_opt_time_active Temporal.Future
                          (map (\<lambda>s. pseq_fn_sat Temporal.Future s pseq') sats0) kept upd acc obs I))
              \<union> set (fst (snd (split_on_opt_time_active Temporal.Future
                          (map (\<lambda>s. pseq_fn_sat Temporal.Future s pseq') sats0) kept upd acc obs I))).
         wf_Sat_fut proj I obs ooov\<alpha>' ooov\<beta> v s"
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
  thus "wf_Sat_fut proj I obs ooov\<alpha>' ooov\<beta> v s"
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
    have sw: "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v s0"
     and se: "sat_endpoints_ok_fut I obs s0" using sats0wf s0in by auto
    have s_eq: "s = (let s' = pseq_fn_sat Temporal.Future s0 pseq';
                         prev = qual_band_fut I obs (lowest_tp s') (Ranges.Range (seq s') (highest_tp s'));
                         curr = qual_band_fut I obs (highest_tp s') (Ranges.Range (seq s') (highest_tp s'))
                     in if new_output_fut s' prev \<or> new_output_fut s' curr
                        then fst (update_sat Temporal.Future s' prev curr) else s')"
      using seq by (simp add: Let_def)
    show "wf_Sat_fut proj I obs ooov\<alpha>' ooov\<beta> v s"
      unfolding s_eq by (rule update_sat_alpha_step_wf_fut[OF wfobs sw se inv' dist' sub])
  next
    assume "s \<in> set kept" thus ?thesis using keptwf by blast
  next
    assume "s \<in> set upd" thus ?thesis using updwf by blast
  qed
qed

lemma split_active_alpha_eok_fut:
  assumes wfobs: "wf_obs_seq obs"
      and inv': "set pseq' = {j. (proj v, j) \<in> ooov\<alpha>'}"
      and dist': "distinct pseq'"
      and sub: "ooov\<alpha> \<subseteq> ooov\<alpha>'"
      and sats0wf: "\<forall>s\<in>set sats0. wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v s \<and> sat_endpoints_ok_fut I obs s"
      and kept_eok: "\<forall>s\<in>set kept. sat_endpoints_ok_fut I obs s"
      and upd_eok:  "\<forall>s\<in>set upd.  sat_endpoints_ok_fut I obs s"
  shows "\<forall>s \<in> set (fst (split_on_opt_time_active Temporal.Future
                          (map (\<lambda>s. pseq_fn_sat Temporal.Future s pseq') sats0) kept upd acc obs I))
              \<union> set (fst (snd (split_on_opt_time_active Temporal.Future
                          (map (\<lambda>s. pseq_fn_sat Temporal.Future s pseq') sats0) kept upd acc obs I))).
         sat_endpoints_ok_fut I obs s"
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
  thus "sat_endpoints_ok_fut I obs s"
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
    have sw: "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v s0"
     and se: "sat_endpoints_ok_fut I obs s0" using sats0wf s0in by auto
    have s_eq: "s = (let s' = pseq_fn_sat Temporal.Future s0 pseq';
                         prev = qual_band_fut I obs (lowest_tp s') (Ranges.Range (seq s') (highest_tp s'));
                         curr = qual_band_fut I obs (highest_tp s') (Ranges.Range (seq s') (highest_tp s'))
                     in if new_output_fut s' prev \<or> new_output_fut s' curr
                        then fst (update_sat Temporal.Future s' prev curr) else s')"
      using seq by (simp add: Let_def)
    show "sat_endpoints_ok_fut I obs s"
      unfolding s_eq by (rule update_sat_alpha_step_eok_fut[OF wfobs sw se inv' dist' sub])
  next
    assume "s \<in> set kept" thus ?thesis using kept_eok by blast
  next
    assume "s \<in> set upd" thus ?thesis using upd_eok by blast
  qed
qed


text \<open>Descending collection (Future dual of @{thm [source] collect_seq_upt}): @{const collect_seq} at
  @{const Temporal.Future} walks a contiguous descending run to the bottom.\<close>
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

text \<open>Future dual of @{thm [source] get_pseq_upt}: the down-reach over a full contiguous block.\<close>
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


text \<open>Future dual of @{thm [source] pseq_fn_seq_run}: the remapped parked run (DOWN to the new bottom) stays \<alpha>'.\<close>
lemma pseq_fn_seq_run_fut:
  assumes inv': "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>'}"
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

text \<open>Future dual of @{thm [source] pseq_fn_seq_ready}: the remapped parked sequence is the DOWN-reach.\<close>
lemma pseq_fn_seq_ready_fut:
  assumes inv': "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>'}"
      and dist': "distinct pseq'"
      and sub:   "ooov\<alpha> \<subseteq> ooov\<alpha>'"
      and run:   "\<forall>k\<in>{sequence s0 ..< beta_tp s0}. (proj v, k) \<in> ooov\<alpha>"
  shows "sequence (pseq_fn_seq Temporal.Future s0 pseq') = low (get_pseq Temporal.Future (beta_tp s0) pseq')"
proof -
  let ?b = "beta_tp s0"
  let ?R = "low (get_pseq Temporal.Future ?b pseq')"
  have run': "\<forall>m. sequence s0 \<le> m \<and> m < ?b \<longrightarrow> (proj v, m) \<in> ooov\<alpha>'" using run sub by auto
  have "?R \<le> sequence s0"
    using run' by (rule get_pseq_run_complete_fut[where proj=proj and v=v, OF inv' dist'])
  hence "min (sequence s0) ?R = ?R" by simp
  thus ?thesis by (simp add: pseq_fn_seq_def Let_def)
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
    by (rule sorted_wrt_filter_keep[OF assms])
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

lemma out_gap_srt_fut:
  assumes a1: "\<forall>x\<in>set xs. wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v x"
      and a2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) xs"
      and a3: "\<not> overlap xs Temporal.Future"
      and a4: "wf_obs_seq obs"
  shows "sorted_wrt (\<lambda>a b. highest_out a + 1 < lowest_out b) xs"
proof -
  have h: "sorted_wrt (\<lambda>x y. Suc (highest_out x) < lowest_out y) xs"
    by (rule active_output_gap_fut[OF a1 a2 a3 a4])
  show ?thesis by (rule sorted_wrt_mono_rel[OF _ h]) presburger
qed



lemma out_gap_imp_no_overlap_fut:
  assumes wf:  "\<forall>x\<in>set ys. wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v x"
      and gap: "sorted_wrt (\<lambda>a b. highest_out a + 1 < lowest_out b) ys"
  shows "\<not> overlap ys Temporal.Future"
  using wf gap
proof (induct ys rule: induct_list012)
  case 1 thus ?case by simp
next
  case (2 x) thus ?case by simp
next
  case (3 x y rest)
  have wfx: "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v x"
   and wfy: "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v y" using "3.prems"(1) by simp_all
  have gxy: "highest_out x + 1 < lowest_out y" using "3.prems"(2) by simp
  have ncxy: "\<not> is_connected Temporal.Future x y"
    using is_connected_eq_output_overlap_fut[OF wfx wfy] gxy by auto
  have "\<not> overlap (y # rest) Temporal.Future"
  proof (rule "3.hyps")
    show "\<forall>x\<in>set (y # rest). wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v x" using "3.prems"(1) by simp
    show "sorted_wrt (\<lambda>a b. highest_out a + 1 < lowest_out b) (y # rest)" using "3.prems"(2) by simp
  qed
  thus ?case using ncxy by simp
qed

lemma no_overlap_kept_active_fut:
  assumes wfa:    "\<forall>x\<in>set acts. wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v x"
      and srt:    "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) acts"
      and nov:    "\<not> overlap acts Temporal.Future"
      and wfobs:  "wf_obs_seq obs"
      and keptwf: "\<forall>x\<in>set (fst (split_on_opt_time_active Temporal.Future
                       (map (\<lambda>s. pseq_fn_sat Temporal.Future s p) acts) [] [] [] obs I)).
                   wf_Sat_fut proj I obs ooov\<alpha>' ooov\<beta> v x"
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
    by (rule out_gap_srt_fut[OF wfa srt nov wfobs])
  have gm: "sorted_wrt (\<lambda>a b. highest_out a + 1 < lowest_out b) (map (\<lambda>s. pseq_fn_sat Temporal.Future s p) acts)"
    using ga by (simp add: sorted_wrt_map pseq_fn_sat_geom)
  have gf: "sorted_wrt (\<lambda>a b. highest_out a + 1 < lowest_out b)
              (filter ?Q (map (\<lambda>s. pseq_fn_sat Temporal.Future s p) acts))"
    by (rule sorted_wrt_filter_keep[OF gm])
  show ?thesis unfolding keq
    by (rule out_gap_imp_no_overlap_fut[OF keptwf[unfolded keq] gf])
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
    by (rule sorted_wrt_filter_keep)
  thus ?thesis by (simp add: split_active_filter_fut)
qed

lemma split_passive_new_wf_fut:
  assumes wfobs: "wf_obs_seq obs"
      and inv': "set pseq' = {j. (proj v, j) \<in> ooov\<alpha>'}"
      and dist': "distinct pseq'"
  shows "(\<forall>s\<in>set xs. (v, beta_tp s) \<in> ooov\<beta>
            \<and> sequence s = low (get_pseq Temporal.Future (beta_tp s) pseq')) \<Longrightarrow>
         (\<forall>s\<in>set new. wf_Sat_fut proj I obs ooov\<alpha>' ooov\<beta> v s) \<Longrightarrow>
         (\<forall>s \<in> set (fst (snd (split_on_opt_time_passive Temporal.Future xs old new acc obs I))).
            wf_Sat_fut proj I obs ooov\<alpha>' ooov\<beta> v s)"
proof (induction xs arbitrary: old new acc)
  case Nil thus ?case by simp
next
  case (Cons s xs)
  from Cons.prems(1) have beta\<beta>: "(v, beta_tp s) \<in> ooov\<beta>"
    and seqr: "sequence s = low (get_pseq Temporal.Future (beta_tp s) pseq')" by auto
  from Cons.prems(1) have restinv: "\<forall>s'\<in>set xs. (v, beta_tp s') \<in> ooov\<beta>
            \<and> sequence s' = low (get_pseq Temporal.Future (beta_tp s') pseq')" by auto
  have tpS: "sequence s \<le> beta_tp s" using seqr by (simp add: low_get_pseq_Future_le)
  have gp_eq: "get_pseq Temporal.Future (beta_tp s) [sequence s ..< Suc (beta_tp s)]
             = get_pseq Temporal.Future (beta_tp s) pseq'"
  proof -
    have "get_pseq Temporal.Future (beta_tp s) [sequence s ..< Suc (beta_tp s)] = Range (sequence s) (beta_tp s)"
      by (rule get_pseq_upt_fut[OF tpS])
    also have "... = Range (low (get_pseq Temporal.Future (beta_tp s) pseq')) (beta_tp s)" using seqr by simp
    also have "... = get_pseq Temporal.Future (beta_tp s) pseq'" by (simp add: get_pseq_def)
    finally show ?thesis .
  qed
  have cs_eq: "compute_sat Temporal.Future (beta_tp s) I obs [sequence s ..< Suc (beta_tp s)]
             = compute_sat Temporal.Future (beta_tp s) I obs pseq'"
    by (simp add: compute_sat_def gp_eq del: upt_Suc)
  obtain seq_sat out where cs: "compute_sat Temporal.Future (beta_tp s) I obs [sequence s ..< Suc (beta_tp s)] = (seq_sat, out)"
    by (cases "compute_sat Temporal.Future (beta_tp s) I obs [sequence s ..< Suc (beta_tp s)]") auto
  show ?case
  proof (cases seq_sat)
    case (Inr sat_val)
    have cs_pseq: "compute_sat Temporal.Future (beta_tp s) I obs pseq' = (Inr sat_val, out)"
      using cs cs_eq Inr by simp
    have wfval: "wf_Sat_fut proj I obs ooov\<alpha>' ooov\<beta> v sat_val"
      using cs_pseq inv' dist' beta\<beta> by (simp add: compute_sat_Inr_wf_Sat_mem_fut wfobs)
    have new': "\<forall>s\<in>set (sat_val # new). wf_Sat_fut proj I obs ooov\<alpha>' ooov\<beta> v s"
      using wfval Cons.prems(2) by auto
    show ?thesis using Cons.IH[OF restinv new'] cs Inr by (simp add: Let_def)
  next
    case (Inl seq_val)
    show ?thesis using Cons.IH[OF restinv Cons.prems(2)] cs Inl by (simp add: Let_def)
  qed
qed


lemma split_passive_new_eok_fut:
  shows "(\<forall>s\<in>set new. sat_endpoints_ok_fut I obs s) \<Longrightarrow>
         (\<forall>s \<in> set (fst (snd (split_on_opt_time_passive Temporal.Future xs old new acc obs I))).
            sat_endpoints_ok_fut I obs s)"
proof (induction xs arbitrary: old new acc)
  case Nil thus ?case by simp
next
  case (Cons s xs)
  obtain seq_sat out where cs: "compute_sat Temporal.Future (beta_tp s) I obs [sequence s ..< Suc (beta_tp s)] = (seq_sat, out)"
    by (cases "compute_sat Temporal.Future (beta_tp s) I obs [sequence s ..< Suc (beta_tp s)]") auto
  show ?case
  proof (cases seq_sat)
    case (Inr sat_val)
    have eokval: "sat_endpoints_ok_fut I obs sat_val"
      by (rule compute_sat_Inr_endpoints_fut[OF cs[unfolded Inr]])
    have new': "\<forall>s\<in>set (sat_val # new). sat_endpoints_ok_fut I obs s" using eokval Cons.prems by auto
    show ?thesis using Cons.IH[OF new'] cs Inr by (simp add: Let_def case_prod_beta)
  next
    case (Inl seq_val)
    show ?thesis using Cons.IH[OF Cons.prems] cs Inl by (simp add: Let_def case_prod_beta)
  qed
qed


text \<open>Future dual of @{thm [source] active_beta_imp_fires}: an active \<beta> (over the grown \<alpha>') makes
  @{const compute_sat} on the parked Seq's stored DOWN-range fire (return @{const Inr}).\<close>
lemma active_beta_imp_fires_fut:
  assumes inv': "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>'}"
      and dist': "distinct pseq'"
      and seqr: "sequence s = low (get_pseq Temporal.Future (beta_tp s) pseq')"
      and act:  "active_beta_fut proj ooov\<alpha>' ooov\<beta> I obs v (beta_tp s)"
      and wfobs: "wf_obs_seq obs"
  shows "\<exists>sat_val ov. compute_sat Temporal.Future (beta_tp s) I obs [sequence s ..< Suc (beta_tp s)] = (Inr sat_val, ov)"
proof -
  let ?b = "beta_tp s"
  from act obtain i' where seqt: "(v, i', ?b) \<in> SEQ_fut proj ooov\<alpha>' ooov\<beta>"
    and inr': "tp_qualifies I obs i' ?b" by (auto simp: active_beta_fut_def)
  from seqt have bi': "i' \<le> ?b" and run: "\<forall>k\<in>{i' ..< ?b}. (proj v, k) \<in> ooov\<alpha>'" by (auto simp: SEQ_fut_def)
  have run': "\<forall>k. i' \<le> k \<and> k < ?b \<longrightarrow> (proj v, k) \<in> ooov\<alpha>'" using run by auto
  have "low (get_pseq Temporal.Future ?b pseq') \<le> i'"
    by (rule get_pseq_run_complete_fut[where proj=proj and v=v, OF inv' dist' run'])
  hence i'seq: "sequence s \<le> i'" using seqr by simp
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


definition cl_inv_fut where
  "cl_inv_fut proj I obs ooov\<alpha> ooov\<beta> v Css \<longleftrightarrow>
     (\<forall>S\<in>set Css. finite S \<and> S \<noteq> {} \<and> output_convex S
        \<and> (\<forall>x\<in>S. wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v x \<and> sat_endpoints_ok_fut I obs x)) \<and>
     (\<forall>i j. i < j \<longrightarrow> j < length Css \<longrightarrow> Max (highest_tp`(Css!i)) < Min (lowest_tp`(Css!j))) \<and>
     (\<forall>i. Suc i < length Css \<longrightarrow> Suc (Max (highest_out`(Css!i))) < Min (lowest_out`(Css!(Suc i))))"

lemma cl_inv_fut_imp_sorted: "cl_inv_fut proj I obs ooov\<alpha> ooov\<beta> v Css \<Longrightarrow> sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (map set_merge Css)"
  by (rule cluster_sep_imp_sorted) (auto simp: cl_inv_fut_def)


text \<open>Future cluster-merge: dual of @{const set_merge} with seq = MIN (Future merged seq reaches DOWN),
  so the merged seq \<le> merged lowest_out (the @{const wf_Sat_fut} seq\<le>lowest_out conjunct).\<close>
definition set_merge_fut :: "Sat set \<Rightarrow> Sat" where
  "set_merge_fut S = Sat (Min (lowest_tp ` S)) (Max (highest_tp ` S)) (Min (seq ` S))
                         (Min (lowest_out ` S)) (Max (highest_out ` S))"

lemma set_merge_fut_sel:
  "lowest_tp (set_merge_fut S) = Min (lowest_tp ` S)"
  "highest_tp (set_merge_fut S) = Max (highest_tp ` S)"
  "seq (set_merge_fut S) = Min (seq ` S)"
  "lowest_out (set_merge_fut S) = Min (lowest_out ` S)"
  "highest_out (set_merge_fut S) = Max (highest_out ` S)"
  by (simp_all add: set_merge_fut_def)

lemma set_merge_fut_singleton: "set_merge_fut {a} = a"
  by (simp add: set_merge_fut_def)


lemma not_overlap_nth_fut:
  "(\<not> overlap xs Temporal.Future) = (\<forall>i. Suc i < length xs \<longrightarrow> \<not> is_connected Temporal.Future (xs!i) (xs!(Suc i)))"
proof (induct xs)
  case Nil thus ?case by simp
next
  case (Cons x xs)
  note IH = Cons.hyps
  show ?case
  proof (cases xs)
    case Nil thus ?thesis by simp
  next
    case (Cons y zs)
    hence xseq: "xs = y # zs" by simp
    have "(\<not> overlap (x # xs) Temporal.Future) = (\<not> is_connected Temporal.Future x y \<and> \<not> overlap xs Temporal.Future)"
      by (simp add: xseq)
    also have "\<dots> = (\<not> is_connected Temporal.Future x y \<and> (\<forall>i. Suc i < length xs \<longrightarrow> \<not> is_connected Temporal.Future (xs!i) (xs!(Suc i))))"
      using IH by simp
    also have "\<dots> = (\<forall>i. Suc i < length (x # xs) \<longrightarrow> \<not> is_connected Temporal.Future ((x # xs)!i) ((x # xs)!(Suc i)))"
      by (auto simp: xseq nth_Cons' less_Suc_eq_0_disj)
    finally show ?thesis .
  qed
qed

lemma cluster_sep_imp_noverlap_fut:
  assumes Sprop: "\<And>S. S \<in> set Css \<Longrightarrow> finite S \<and> S \<noteq> {} \<and> (\<forall>x\<in>S. lowest_out x \<le> highest_out x)"
      and outsep: "\<forall>i. Suc i < length Css \<longrightarrow> Suc (Max (highest_out`(Css!i))) < Min (lowest_out`(Css!(Suc i)))"
  shows "\<not> overlap (map set_merge_fut Css) Temporal.Future"
proof (unfold not_overlap_nth_fut, intro allI impI)
  fix i assume i: "Suc i < length (map set_merge_fut Css)"
  hence i': "Suc i < length Css" by simp
  have iS: "Css!i \<in> set Css" and i1S: "Css!(Suc i) \<in> set Css" using i' by auto
  have neI: "lowest_out`(Css!i) \<noteq> {}" "finite (lowest_out`(Css!i))"
        and neI1: "lowest_out`(Css!(Suc i)) \<noteq> {}" "finite (lowest_out`(Css!(Suc i)))"
        and hoI: "highest_out`(Css!i) \<noteq> {}" "finite (highest_out`(Css!i))"
    using Sprop[OF iS] Sprop[OF i1S] by auto
  have ilt: "i < length Css" using i' by simp
  have minle_k: "\<And>k. k < length Css \<Longrightarrow> Min (lowest_out`(Css!k)) \<le> Max (highest_out`(Css!k))"
  proof -
    fix k assume k: "k < length Css"
    hence kS: "Css!k \<in> set Css" by simp
    obtain e where e: "e \<in> Css!k" using Sprop[OF kS] by blast
    have "Min (lowest_out`(Css!k)) \<le> lowest_out e" using e Sprop[OF kS] by (simp)
    also have "\<dots> \<le> highest_out e" using e Sprop[OF kS] by simp
    also have "\<dots> \<le> Max (highest_out`(Css!k))" using e Sprop[OF kS] by (simp)
    finally show "Min (lowest_out`(Css!k)) \<le> Max (highest_out`(Css!k))" .
  qed
  from outsep i' have gap: "Suc (Max (highest_out`(Css!i))) < Min (lowest_out`(Css!(Suc i)))" by simp
  have nout: "\<not> wf_overlapping (Min (lowest_out`(Css!i))) (Max (highest_out`(Css!i))+1)
                               (Min (lowest_out`(Css!(Suc i)))) (Max (highest_out`(Css!(Suc i))))"
    using minle_k[OF ilt] minle_k[OF i'] gap by (simp add: wf_overlapping_def min_def max_def)
  show "\<not> is_connected Temporal.Future (map set_merge_fut Css ! i) (map set_merge_fut Css ! (Suc i))"
    using nout ilt i' by (simp add: is_connected_def future_overlap_pair_def set_merge_fut_sel)
qed


lemma cl_inv_fut_imp_noverlap: "cl_inv_fut proj I obs ooov\<alpha> ooov\<beta> v Css \<Longrightarrow> \<not> overlap (map set_merge_fut Css) Temporal.Future"
  by (rule cluster_sep_imp_noverlap_fut) (auto simp: cl_inv_fut_def wf_Sat_fut_def wf_Sat_pre_def)




lemma is_connected_set_merge_outD_fut:
  assumes ne: "S \<noteq> {}" and fin: "finite S"
      and Swf: "\<And>e. e \<in> S \<Longrightarrow> lowest_out e \<le> highest_out e"
      and uwf: "lowest_out u \<le> highest_out u"
      and conn: "is_connected Temporal.Future u (set_merge_fut S) \<or> is_connected Temporal.Future (set_merge_fut S) u"
  shows "lowest_out u \<le> Max (highest_out ` S) + 1 \<and> Min (lowest_out ` S) \<le> highest_out u + 1"
proof -
  have nemin: "Min (lowest_out ` S) \<le> Max (highest_out ` S)"
  proof -
    obtain e where e: "e \<in> S" using ne by blast
    have "Min (lowest_out ` S) \<le> lowest_out e" using e fin by (simp)
    also have "\<dots> \<le> highest_out e" using Swf e by simp
    also have "\<dots> \<le> Max (highest_out ` S)" using e fin by (simp)
    finally show ?thesis .
  qed
  show ?thesis using conn uwf nemin
    by (auto simp: is_connected_def future_overlap_pair_def wf_overlapping_def set_merge_fut_sel min_def max_def)
qed


lemma output_convex_insert_connected_fut:
  assumes finS: "finite \<S>" and Sne: "\<S> \<noteq> {}"
      and Sprop: "\<And>S. S \<in> \<S> \<Longrightarrow> finite S \<and> S \<noteq> {} \<and> output_convex S \<and> (\<forall>e\<in>S. wf_Sat_fut proj I obs ooov\<alpha> B v e)"
      and uwf: "wf_Sat_fut proj I obs ooov\<alpha> B v u"
      and uconn: "\<And>S. S \<in> \<S> \<Longrightarrow> is_connected Temporal.Future u (set_merge_fut S) \<or> is_connected Temporal.Future (set_merge_fut S) u"
  shows "output_convex (insert u (\<Union>\<S>))"
proof (unfold output_convex_def, intro allI impI)
  fix p assume pge: "Min (lowest_out ` insert u (\<Union>\<S>)) \<le> p"
            and ple: "p \<le> Max (highest_out ` insert u (\<Union>\<S>))"
  have finU: "finite (\<Union>\<S>)" using finS Sprop by auto
  have neU: "\<Union>\<S> \<noteq> {}" using Sne Sprop by auto
  have uho: "lowest_out u \<le> highest_out u" using uwf by (auto simp: wf_Sat_fut_def wf_Sat_pre_def)
  have fi1: "finite (lowest_out`\<Union>\<S>)" and fi2: "lowest_out`\<Union>\<S> \<noteq> {}"
   and fi3: "finite (highest_out`\<Union>\<S>)" and fi4: "highest_out`\<Union>\<S> \<noteq> {}" using finU neU by auto
  have minins: "Min (lowest_out ` insert u (\<Union>\<S>)) = min (lowest_out u) (Min (lowest_out`\<Union>\<S>))"
    using fi1 fi2 by (simp)
  have maxins: "Max (highest_out ` insert u (\<Union>\<S>)) = max (highest_out u) (Max (highest_out`\<Union>\<S>))"
    using fi3 fi4 by (simp)
  consider (mid) "lowest_out u \<le> p \<and> p \<le> highest_out u" | (hi) "highest_out u < p" | (lo) "p < lowest_out u"
    by linarith
  then show "\<exists>e\<in>insert u (\<Union>\<S>). lowest_out e \<le> p \<and> p \<le> highest_out e"
  proof cases
    case mid thus ?thesis by blast
  next
    case hi
    have hiMax: "p \<le> Max (highest_out`\<Union>\<S>)" using ple hi unfolding maxins by simp
    have "Max (highest_out`\<Union>\<S>) \<in> highest_out`\<Union>\<S>" using fi3 fi4 by (simp)
    then obtain e1 where e1: "e1 \<in> \<Union>\<S>" and e1m: "highest_out e1 = Max (highest_out`\<Union>\<S>)" by (metis imageE)
    from e1 obtain S1 where S1: "S1 \<in> \<S>" and e1S1: "e1 \<in> S1" by auto
    have finS1: "finite S1" and neS1: "S1 \<noteq> {}" and convS1: "output_convex S1"
     and S1wf: "\<And>e. e \<in> S1 \<Longrightarrow> wf_Sat_fut proj I obs ooov\<alpha> B v e" using Sprop[OF S1] by auto
    have S1lh: "\<And>e. e \<in> S1 \<Longrightarrow> lowest_out e \<le> highest_out e" using S1wf by (auto simp: wf_Sat_fut_def wf_Sat_pre_def)
    have outD: "lowest_out u \<le> Max (highest_out`S1) + 1 \<and> Min (lowest_out`S1) \<le> highest_out u + 1"
      using is_connected_set_merge_outD_fut[OF neS1 finS1 S1lh uho uconn[OF S1]] .
    have pMin: "Min (lowest_out`S1) \<le> p" using outD hi by linarith
    have pMax: "p \<le> Max (highest_out`S1)"
    proof -
      have "p \<le> highest_out e1" using hiMax e1m by simp
      also have "\<dots> \<le> Max (highest_out`S1)" using e1S1 finS1 by (simp)
      finally show ?thesis .
    qed
    from convS1[unfolded output_convex_def, rule_format, OF pMin pMax]
    obtain e where "e \<in> S1" "lowest_out e \<le> p" "p \<le> highest_out e" by blast
    thus ?thesis using S1 by auto
  next
    case lo
    have loMin: "Min (lowest_out`\<Union>\<S>) \<le> p" using pge lo unfolding minins by simp
    have "Min (lowest_out`\<Union>\<S>) \<in> lowest_out`\<Union>\<S>" using fi1 fi2 by (simp)
    then obtain e2 where e2: "e2 \<in> \<Union>\<S>" and e2m: "lowest_out e2 = Min (lowest_out`\<Union>\<S>)" by (metis imageE)
    from e2 obtain S2 where S2: "S2 \<in> \<S>" and e2S2: "e2 \<in> S2" by auto
    have finS2: "finite S2" and neS2: "S2 \<noteq> {}" and convS2: "output_convex S2"
     and S2wf: "\<And>e. e \<in> S2 \<Longrightarrow> wf_Sat_fut proj I obs ooov\<alpha> B v e" using Sprop[OF S2] by auto
    have S2lh: "\<And>e. e \<in> S2 \<Longrightarrow> lowest_out e \<le> highest_out e" using S2wf by (auto simp: wf_Sat_fut_def wf_Sat_pre_def)
    have outD: "lowest_out u \<le> Max (highest_out`S2) + 1 \<and> Min (lowest_out`S2) \<le> highest_out u + 1"
      using is_connected_set_merge_outD_fut[OF neS2 finS2 S2lh uho uconn[OF S2]] .
    have pMax: "p \<le> Max (highest_out`S2)" using outD lo by linarith
    have pMin: "Min (lowest_out`S2) \<le> p"
    proof -
      have "Min (lowest_out`S2) \<le> lowest_out e2" using e2S2 finS2 by (simp)
      also have "\<dots> = Min (lowest_out`\<Union>\<S>)" using e2m by simp
      also have "\<dots> \<le> p" using loMin .
      finally show ?thesis .
    qed
    from convS2[unfolded output_convex_def, rule_format, OF pMin pMax]
    obtain e where "e \<in> S2" "lowest_out e \<le> p" "p \<le> highest_out e" by blast
    thus ?thesis using S2 by auto
  qed
qed


lemma merge_new_cluster_props_fut:
  assumes midne: "mid \<noteq> []"
      and midprop: "\<forall>S\<in>set mid. finite S \<and> S \<noteq> {} \<and> output_convex S
                       \<and> (\<forall>x\<in>S. wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v x \<and> sat_endpoints_ok_fut I obs x)"
      and wfu: "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v u"
      and eoku: "sat_endpoints_ok_fut I obs u"
      and uconn: "\<forall>S\<in>set mid. is_connected Temporal.Future u (set_merge_fut S) \<or> is_connected Temporal.Future (set_merge_fut S) u"
  shows "finite (insert u (\<Union> (set mid))) \<and> insert u (\<Union> (set mid)) \<noteq> {} \<and> output_convex (insert u (\<Union> (set mid)))
         \<and> (\<forall>x\<in>insert u (\<Union> (set mid)). wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v x \<and> sat_endpoints_ok_fut I obs x)"
proof -
  have fin: "finite (insert u (\<Union> (set mid)))" using midprop by auto
  have ne: "insert u (\<Union> (set mid)) \<noteq> {}" by auto
  have conv: "output_convex (insert u (\<Union> (set mid)))"
  proof (rule output_convex_insert_connected_fut)
    show "finite (set mid)" by simp
    show "set mid \<noteq> {}" using midne by simp
    show "\<And>S. S \<in> set mid \<Longrightarrow> finite S \<and> S \<noteq> {} \<and> output_convex S \<and> (\<forall>e\<in>S. wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v e)"
      using midprop by blast
    show "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v u" by (rule wfu)
    show "\<And>S. S \<in> set mid \<Longrightarrow> is_connected Temporal.Future u (set_merge_fut S) \<or> is_connected Temporal.Future (set_merge_fut S) u"
      using uconn by blast
  qed
  have wfeok: "\<forall>x\<in>insert u (\<Union> (set mid)). wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v x \<and> sat_endpoints_ok_fut I obs x"
    using wfu eoku midprop by auto
  show ?thesis using fin ne conv wfeok by blast
qed


lemma cl_inv_singletons_fut:
  assumes wfobs: "wf_obs_seq obs"
      and c1: "\<forall>a\<in>set A. wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v a"
      and c2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) A"
      and c4: "\<not> overlap A Temporal.Future"
      and c6: "\<forall>a\<in>set A. sat_endpoints_ok_fut I obs a"
  shows "cl_inv_fut proj I obs ooov\<alpha> ooov\<beta> v (map (\<lambda>a. {a}) A)"
proof (unfold cl_inv_fut_def, intro conjI)
  show "\<forall>S\<in>set (map (\<lambda>a. {a}) A). finite S \<and> S \<noteq> {} \<and> output_convex S
          \<and> (\<forall>x\<in>S. wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v x \<and> sat_endpoints_ok_fut I obs x)"
    using c1 c6 by (auto simp: output_convex_singleton)
next
  show "\<forall>i j. i < j \<longrightarrow> j < length (map (\<lambda>a. {a}) A)
              \<longrightarrow> Max (highest_tp`((map (\<lambda>a. {a}) A)!i)) < Min (lowest_tp`((map (\<lambda>a. {a}) A)!j))"
  proof (intro allI impI)
    fix i j assume ij: "i < j" and jl': "j < length (map (\<lambda>a. {a}) A)"
    have jl: "j < length A" using jl' by simp
    have il: "i < length A" using ij jl by linarith
    have "highest_tp (A!i) < lowest_tp (A!j)" using sorted_wrt_nth_less[OF c2 ij jl] by simp
    thus "Max (highest_tp`((map (\<lambda>a. {a}) A)!i)) < Min (lowest_tp`((map (\<lambda>a. {a}) A)!j))"
      using il jl by (simp)
  qed
next
  show "\<forall>i. Suc i < length (map (\<lambda>a. {a}) A)
            \<longrightarrow> Suc (Max (highest_out`((map (\<lambda>a. {a}) A)!i))) < Min (lowest_out`((map (\<lambda>a. {a}) A)!(Suc i)))"
  proof (intro allI impI)
    fix i assume si': "Suc i < length (map (\<lambda>a. {a}) A)"
    have si: "Suc i < length A" using si' by simp
    have il: "i < length A" using si by linarith
    have gap: "sorted_wrt (\<lambda>x y. Suc (highest_out x) < lowest_out y) A"
      by (rule active_output_gap_fut[OF c1 c2 c4 wfobs])
    have "Suc (highest_out (A!i)) < lowest_out (A!(Suc i))" using sorted_wrt_nth_less[OF gap lessI si] by simp
    thus "Suc (Max (highest_out`((map (\<lambda>a. {a}) A)!i))) < Min (lowest_out`((map (\<lambda>a. {a}) A)!(Suc i)))"
      using il si by (simp)
  qed
qed




lemma chain_merge_assoc_fut:
  "fst (chain_merge Temporal.Future (fst (chain_merge Temporal.Future sat xs a1)) ys a2)
   = fst (chain_merge Temporal.Future sat (xs @ ys) a3)"
  by (rule Sat.expand)
     (simp_all add: chain_merge_lowest_tp_fut chain_merge_highest_tp_fut chain_merge_seq_fut
                    chain_merge_lowest_out_fut chain_merge_highest_out_fut)

lemma chain_merge_eq_set_merge_fut:
  "fst (chain_merge Temporal.Future c cs []) = set_merge_fut (set (c # cs))"
  by (rule Sat.expand)
     (simp only: set_merge_fut_def Sat.sel chain_merge_lowest_tp_fut chain_merge_highest_tp_fut chain_merge_seq_fut
                 chain_merge_lowest_out_fut chain_merge_highest_out_fut min_image_eq_fold max_image_eq_fold)


lemma wf_Sat_fut_unfold:
  "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v s \<longleftrightarrow>
   lowest_tp s \<le> highest_tp s \<and> lowest_out s \<le> highest_out s \<and>
   seq s \<le> highest_tp s \<and> lowest_out s \<le> lowest_tp s \<and>
   highest_out s \<le> highest_tp s \<and> seq s \<le> lowest_out s \<and>
   (v, lowest_tp s) \<in> ooov\<beta> \<and> (v, highest_tp s) \<in> ooov\<beta> \<and>
   (\<forall>i\<in>{lowest_tp s + 1 .. highest_tp s - 1}. (proj v, i) \<in> ooov\<alpha> \<or> (v, i) \<in> ooov\<beta>) \<and>
   (\<forall>i\<in>{seq s ..< lowest_tp s}. (proj v, i) \<in> ooov\<alpha>) \<and>
   ({lowest_out s .. highest_out s} =
     {i. \<exists>j. (v, i, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s
             \<and> tp_qualifies I obs i j})
   \<and> region_subsumes_fut proj I obs ooov\<alpha> v s"
  by (auto simp: wf_Sat_fut_def wf_Sat_pre_def)


lemma nested_output_dom_fut:
  assumes wfe: "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v e"
      and wfx: "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v x"
      and lec: "lowest_tp e \<le> lowest_tp x"
      and hec: "highest_tp x \<le> highest_tp e"
  shows "lowest_out e \<le> lowest_out x \<and> highest_out x \<le> highest_out e"
proof -
  have eset: "{lowest_out e .. highest_out e} =
        {i. \<exists>j. (v, i, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> lowest_tp e \<le> j \<and> j \<le> highest_tp e
                \<and> tp_qualifies I obs i j}"
    using wfe by (simp add: wf_Sat_fut_unfold)
  have xset: "{lowest_out x .. highest_out x} =
        {i. \<exists>j. (v, i, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> lowest_tp x \<le> j \<and> j \<le> highest_tp x
                \<and> tp_qualifies I obs i j}"
    using wfx by (simp add: wf_Sat_fut_unfold)
  have sub: "{lowest_out x .. highest_out x} \<subseteq> {lowest_out e .. highest_out e}"
    unfolding eset xset using lec hec by force
  have ne: "lowest_out x \<le> highest_out x" using wfx by (simp add: wf_Sat_fut_unfold)
  have h1: "lowest_out x \<in> {lowest_out x .. highest_out x}" using ne by simp
  have h2: "highest_out x \<in> {lowest_out x .. highest_out x}" using ne by simp
  from subsetD[OF sub h1] subsetD[OF sub h2] show ?thesis by simp
qed

lemma wf_Sat_fut_seq_bump:
  assumes wf: "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v s"
      and ge: "s' \<le> seq s"
      and reach: "\<forall>k\<in>{s' ..< lowest_tp s}. (proj v, k) \<in> ooov\<alpha>"
  shows "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v (Sat (lowest_tp s) (highest_tp s) s' (lowest_out s) (highest_out s))"
proof -
  have W: "lowest_tp s \<le> highest_tp s" "lowest_out s \<le> highest_out s"
          "seq s \<le> highest_tp s" "lowest_out s \<le> lowest_tp s"
          "highest_out s \<le> highest_tp s" "seq s \<le> lowest_out s"
          "(v, lowest_tp s) \<in> ooov\<beta>" "(v, highest_tp s) \<in> ooov\<beta>"
          "\<forall>i\<in>{lowest_tp s + 1 .. highest_tp s - 1}. (proj v, i) \<in> ooov\<alpha> \<or> (v, i) \<in> ooov\<beta>"
          "{lowest_out s .. highest_out s} = {i. \<exists>j. (v, i, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s \<and> tp_qualifies I obs i j}"
          "region_subsumes_fut proj I obs ooov\<alpha> v s"
    using wf by (simp_all add: wf_Sat_fut_unfold)
  have b1: "s' \<le> highest_tp s" using W(3) ge by linarith
  have b2: "s' \<le> lowest_out s" using W(6) ge by linarith
  show ?thesis
    unfolding wf_Sat_fut_unfold Sat.sel
    using W b1 b2 reach by (simp add: region_subsumes_fut_def)
qed


lemma chain_cluster_wf_fut_desc:
  assumes wfobs: "wf_obs_seq obs"
  shows "cl \<noteq> [] \<Longrightarrow>
         (\<forall>x\<in>set cl. wf_Sat_fut proj I obs ooov\<alpha> B v x) \<Longrightarrow>
         sorted_wrt (\<lambda>a b. highest_tp b < lowest_tp a) cl \<Longrightarrow>
         (\<forall>i. 0 < i \<longrightarrow> i < length cl \<longrightarrow>
            (\<exists>j. j < i \<and> (is_connected Temporal.Future (cl!i) (cl!j) \<or> is_connected Temporal.Future (cl!j) (cl!i)))) \<Longrightarrow>
         (\<forall>j q. lowest_tp (last cl) \<le> j \<longrightarrow> j \<le> highest_tp (hd cl) \<longrightarrow> (v,q,j) \<in> SEQ_fut proj ooov\<alpha> B
                \<longrightarrow> tp_qualifies I obs q j
                \<longrightarrow> (\<exists>e\<in>set cl. lowest_tp e \<le> j \<and> j \<le> highest_tp e)) \<Longrightarrow>
         wf_Sat_fut proj I obs ooov\<alpha> B v (fst (chain_merge Temporal.Future (hd cl) (tl cl) acc))"
proof (induction cl arbitrary: acc rule: rev_induct)
  case Nil thus ?case by simp
next
  case (snoc x xs)
  show ?case
  proof (cases "xs = []")
    case True
    have "wf_Sat_fut proj I obs ooov\<alpha> B v x" using snoc.prems(2) by simp
    thus ?thesis using True by simp
  next
    case False
    let ?cc = "fst (chain_merge Temporal.Future (hd xs) (tl xs) acc)"
    have xs_cons: "xs = hd xs # tl xs" using False by simp
    have hdfull: "hd (xs@[x]) = hd xs" using False by (cases xs) auto
    have wf_all: "\<forall>y\<in>set (xs @ [x]). wf_Sat_fut proj I obs ooov\<alpha> B v y" using snoc.prems(2) .
    have wf_x: "wf_Sat_fut proj I obs ooov\<alpha> B v x" using wf_all by simp
    have wf_xs: "\<forall>y\<in>set xs. wf_Sat_fut proj I obs ooov\<alpha> B v y" using wf_all by auto
    have srt_full: "sorted_wrt (\<lambda>a b. highest_tp b < lowest_tp a) (xs @ [x])" using snoc.prems(3) .
    have srt_xs: "sorted_wrt (\<lambda>a b. highest_tp b < lowest_tp a) xs" using srt_full by (simp add: sorted_wrt_append)
    have x_before: "\<forall>y\<in>set xs. highest_tp x < lowest_tp y" using srt_full by (auto simp: sorted_wrt_append)
    have bnd: "\<forall>y\<in>set (xs @ [x]). lowest_tp y \<le> highest_tp y \<and> seq y \<le> highest_tp y \<and> lowest_out y \<le> highest_out y"
      using wf_all by (auto simp: wf_Sat_fut_def wf_Sat_pre_def)
    have hd_after: "\<forall>e\<in>set (tl xs). highest_tp e < lowest_tp (hd xs)"
      using srt_xs xs_cons by (metis sorted_wrt.simps(2))
    have hd_bnd: "lowest_tp (hd xs) \<le> highest_tp (hd xs)" using bnd xs_cons by (metis list.set_intros(1) Un_iff set_append)
    have xbnd: "lowest_tp x \<le> highest_tp x" using bnd by simp
    (* hull-field facts for the merged prefix cc *)
    have cc_lt: "lowest_tp ?cc = fold min (map lowest_tp (tl xs)) (lowest_tp (hd xs))" by (rule chain_merge_lowest_tp_fut)
    have cc_ht: "highest_tp ?cc = fold max (map highest_tp (tl xs)) (highest_tp (hd xs))" by (rule chain_merge_highest_tp_fut)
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
    have cover_xs: "\<forall>j q. lowest_tp (last xs) \<le> j \<longrightarrow> j \<le> highest_tp (hd xs) \<longrightarrow> (v,q,j) \<in> SEQ_fut proj ooov\<alpha> B
            \<longrightarrow> tp_qualifies I obs q j \<longrightarrow> (\<exists>e\<in>set xs. lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
    proof (intro allI impI)
      fix j q assume L: "lowest_tp (last xs) \<le> j" and U: "j \<le> highest_tp (hd xs)"
                 and S: "(v,q,j) \<in> SEQ_fut proj ooov\<alpha> B" and R: "tp_qualifies I obs q j"
      have lastin: "last xs \<in> set xs" using False by simp
      have lastl: "highest_tp x < lowest_tp (last xs)" using x_before lastin by simp
      have lf: "lowest_tp (last (xs@[x])) = lowest_tp x" by simp
      have "lowest_tp (last (xs@[x])) \<le> j" using lf lastl xbnd L by linarith
      moreover have "j \<le> highest_tp (hd (xs@[x]))" using U hdfull by simp
      ultimately obtain e where ein: "e\<in>set (xs@[x])" and e1: "lowest_tp e \<le> j" and e2: "j \<le> highest_tp e"
        using snoc.prems(5) S R by blast
      have "e \<noteq> x" using e2 L lastl xbnd by (cases "e = x") auto
      thus "\<exists>e\<in>set xs. lowest_tp e \<le> j \<and> j \<le> highest_tp e" using ein e1 e2 by auto
    qed
    have cc_wf: "wf_Sat_fut proj I obs ooov\<alpha> B v ?cc"
      using snoc.IH[OF False wf_xs srt_xs conn_xs cover_xs] .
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
    have y_bnd: "seq y \<le> highest_tp y" "lowest_out y \<le> highest_out y" using y_in wf_xs by (auto simp: wf_Sat_fut_def wf_Sat_pre_def)
    have cc_conn: "is_connected Temporal.Future ?cc x \<or> is_connected Temporal.Future x ?cc"
      using y_conn
    proof
      assume "is_connected Temporal.Future x y"
      from is_connected_mono_snd_fut[OF this y_bnd(1) y_bnd(2) CCy(1) CCyht CCy(2) CCy(3)] show ?thesis by simp
    next
      assume "is_connected Temporal.Future y x"
      from is_connected_mono_fut[OF this y_bnd(1) y_bnd(2) CCy(1) CCyht CCy(2) CCy(3)] show ?thesis by simp
    qed
    (* coverage for the 1-element star (cc, [x]) *)
    have cover_step: "\<forall>j q. fold min (map lowest_tp [x]) (lowest_tp ?cc) \<le> j
            \<and> j \<le> fold max (map highest_tp [x]) (highest_tp ?cc)
            \<and> (v,q,j) \<in> SEQ_fut proj ooov\<alpha> B \<and> tp_qualifies I obs q j
          \<longrightarrow> (\<exists>e\<in>insert ?cc (set [x]). lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
    proof (intro allI impI)
      fix j q assume H: "fold min (map lowest_tp [x]) (lowest_tp ?cc) \<le> j
            \<and> j \<le> fold max (map highest_tp [x]) (highest_tp ?cc)
            \<and> (v,q,j) \<in> SEQ_fut proj ooov\<alpha> B \<and> tp_qualifies I obs q j"
      have jlo: "min (lowest_tp x) (lowest_tp ?cc) \<le> j" using H by simp
      have jhi: "j \<le> max (highest_tp x) (highest_tp ?cc)" using H by simp
      have Sj: "(v,q,j) \<in> SEQ_fut proj ooov\<alpha> B" using H by simp
      have Rj: "tp_qualifies I obs q j" using H by simp
      have lastcl: "lowest_tp (last (xs@[x])) = lowest_tp x" by simp
      have jL: "lowest_tp (last (xs@[x])) \<le> j"
      proof -
        have "lowest_tp x \<le> j" using jlo ltp_x_le_cc by (simp add: min_absorb1)
        thus ?thesis using lastcl by simp
      qed
      have jU: "j \<le> highest_tp (hd (xs@[x]))"
      proof -
        have "j \<le> highest_tp ?cc" using jhi htx_le_cc by (simp add: max_absorb2)
        hence "j \<le> highest_tp (hd xs)" using ht_cc_le_hd by linarith
        thus ?thesis using hdfull by simp
      qed
      from jL jU obtain e where ein: "e\<in>set (xs@[x])" and e1: "lowest_tp e \<le> j" and e2: "j \<le> highest_tp e"
        using snoc.prems(5) Sj Rj by blast
      from ein have "e = x \<or> e \<in> set xs" by auto
      thus "\<exists>e\<in>insert ?cc (set [x]). lowest_tp e \<le> j \<and> j \<le> highest_tp e"
      proof
        assume "e = x" thus ?thesis using e1 e2 by auto
      next
        assume exs: "e \<in> set xs"
        hence ein': "e \<in> insert (hd xs) (set (tl xs))" using xs_cons by (metis list.simps(15))
        from chain_merge_contains_fut[OF ein'] have "lowest_tp ?cc \<le> lowest_tp e" by simp
        hence cc1: "lowest_tp ?cc \<le> j" using e1 by simp
        have "highest_tp e \<le> highest_tp ?cc"
        proof -
          from exs xs_cons have "e = hd xs \<or> e \<in> set (tl xs)" by (metis set_ConsD)
          thus ?thesis
          proof
            assume "e = hd xs"
            thus ?thesis unfolding cc_ht using fold_max_ge_base[of "highest_tp (hd xs)" "map highest_tp (tl xs)"] by simp
          next
            assume "e \<in> set (tl xs)"
            thus ?thesis unfolding cc_ht using fold_max_ge_elem[of e "tl xs" highest_tp "highest_tp (hd xs)"] by simp
          qed
        qed
        hence cc2: "j \<le> highest_tp ?cc" using e2 by simp
        from cc1 cc2 show ?thesis by auto
      qed
    qed
    have wf_step: "wf_Sat_fut proj I obs ooov\<alpha> B v (fst (chain_merge Temporal.Future ?cc [x] acc))"
      by (rule chain_merge_wf_cov_fut[OF cc_wf _ _ cover_step wfobs]) (use wf_x cc_conn in auto)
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
      and wfeok: "\<forall>x\<in>set cl. wf_Sat_fut proj I obs ooov\<alpha> B v x \<and> sat_endpoints_ok_fut I obs x"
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
      have a2: "lowest_tp (cl!j) \<le> highest_tp (cl!j)" using wfeok jl by (auto simp: wf_Sat_fut_unfold)
      have htle: "highest_tp (cl!k) \<le> highest_tp (cl!j)" using a1 a2 by linarith
      have ej: "sat_endpoints_ok_fut I obs (cl!j)" using wfeok jl by simp
      have ek: "sat_endpoints_ok_fut I obs (cl!k)" using wfeok k by simp
      show ?thesis by (rule eok_highest_out_mono_fut[OF wfobs ek ej htle])
    qed
  qed
  have iin: "cl!i \<in> set cl" using ilen by simp
  have i0len: "0 < length cl" using ilen i0 by linarith
  have wii: "wf_Sat_fut proj I obs ooov\<alpha> B v (cl!i)" using wfeok iin by simp
  have loi_hoi: "lowest_out (cl!i) \<le> highest_out (cl!i)" using wii by (auto simp: wf_Sat_fut_unfold)
  have maxge: "highest_out (cl!i) \<le> Max (highest_out`set cl)" using iin by (simp)
  show "\<exists>j. j < i \<and> (is_connected Temporal.Future (cl!i) (cl!j) \<or> is_connected Temporal.Future (cl!j) (cl!i))"
  proof (cases "Max (highest_out`set cl) = highest_out (cl!i)")
    case True
    have "highest_out (cl!i) \<le> highest_out (cl!0)" using ho_mono[of 0 i] i0 ilen by simp
    moreover have "highest_out (cl!0) \<le> Max (highest_out`set cl)" using i0len by (simp)
    ultimately have ho0: "highest_out (cl!0) = highest_out (cl!i)" using True by simp
    have w0: "wf_Sat_fut proj I obs ooov\<alpha> B v (cl!0)" using wfeok i0len by simp
    have w0lh: "lowest_out (cl!0) \<le> highest_out (cl!0)" using w0 by (auto simp: wf_Sat_fut_unfold)
    have "is_connected Temporal.Future (cl!i) (cl!0) \<or> is_connected Temporal.Future (cl!0) (cl!i)"
      using is_connected_eq_output_overlap_fut[OF wii w0] ho0 loi_hoi w0lh by simp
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
    have we: "wf_Sat_fut proj I obs ooov\<alpha> B v e" using wfeok e by simp
    have c_lo: "lowest_out (cl!i) \<le> highest_out e" using loi_hoi ehoi by linarith
    have c_hi: "lowest_out e \<le> highest_out (cl!i) + 1" using elo by simp
    have "is_connected Temporal.Future (cl!i) e"
      using is_connected_eq_output_overlap_fut[OF wii we] c_lo c_hi by simp
    hence "is_connected Temporal.Future (cl!i) (cl!j)" using clj by simp
    thus ?thesis using jlti by blast
  qed
qed


lemma cl_inv_cluster_set_merge_wf_fut:
  assumes wfobs: "wf_obs_seq obs"
      and fin: "finite S" and ne: "S \<noteq> {}"
      and conv: "output_convex S"
      and wfeok: "\<forall>x\<in>S. wf_Sat_fut proj I obs ooov\<alpha> B v x \<and> sat_endpoints_ok_fut I obs x"
      and tpdisj: "\<forall>a\<in>S. \<forall>b\<in>S. a \<noteq> b \<longrightarrow> highest_tp a < lowest_tp b \<or> highest_tp b < lowest_tp a"
      and cover: "\<forall>j q. Min (lowest_tp ` S) \<le> j \<longrightarrow> j \<le> Max (highest_tp ` S) \<longrightarrow> (v,q,j) \<in> SEQ_fut proj ooov\<alpha> B
                        \<longrightarrow> tp_qualifies I obs q j \<longrightarrow> (\<exists>e\<in>S. lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
  shows "wf_Sat_fut proj I obs ooov\<alpha> B v (set_merge_fut S)"
proof -
  have bnd: "\<forall>a\<in>S. lowest_tp a \<le> highest_tp a" using wfeok by (auto simp: wf_Sat_fut_unfold)
  obtain cl0 where setcl: "set cl0 = S" and distcl: "distinct cl0"
    and srt: "sorted_wrt (\<lambda>a b. highest_tp a < lowest_tp b) cl0"
    using tpdisj_finite_sorted_list[OF fin tpdisj bnd] by blast
  define cl where "cl = rev cl0"
  have setcl': "set cl = S" using setcl by (simp add: cl_def)
  have clne: "cl \<noteq> []" using setcl' ne by auto
  have srt_desc: "sorted_wrt (\<lambda>a b. highest_tp b < lowest_tp a) cl"
    unfolding cl_def using srt by (simp add: sorted_wrt_rev)
  have wfeok_cl: "\<forall>x\<in>set cl. wf_Sat_fut proj I obs ooov\<alpha> B v x \<and> sat_endpoints_ok_fut I obs x"
    using wfeok setcl' by simp
  have wf_cl: "\<forall>x\<in>set cl. wf_Sat_fut proj I obs ooov\<alpha> B v x" using wfeok_cl by simp
  have conv_cl: "output_convex (set cl)" using conv setcl' by simp
  have idx: "\<forall>i. 0 < i \<longrightarrow> i < length cl \<longrightarrow> (\<exists>j. j < i \<and> (is_connected Temporal.Future (cl!i) (cl!j) \<or> is_connected Temporal.Future (cl!j) (cl!i)))"
    by (rule convex_sorted_imp_index_connected_fut[OF wfobs srt_desc wfeok_cl conv_cl])
  have hdin: "hd cl \<in> S" using clne setcl' by (metis hd_in_set)
  have lastin: "last cl \<in> S" using clne setcl' by (metis last_in_set)
  have cover': "\<forall>j q. lowest_tp (last cl) \<le> j \<longrightarrow> j \<le> highest_tp (hd cl) \<longrightarrow> (v,q,j) \<in> SEQ_fut proj ooov\<alpha> B
                      \<longrightarrow> tp_qualifies I obs q j \<longrightarrow> (\<exists>e\<in>set cl. lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
  proof (intro allI impI)
    fix j q assume a1: "lowest_tp (last cl) \<le> j" and a2: "j \<le> highest_tp (hd cl)"
       and a3: "(v,q,j) \<in> SEQ_fut proj ooov\<alpha> B" and a4: "tp_qualifies I obs q j"
    have "Min (lowest_tp ` S) \<le> lowest_tp (last cl)" using lastin fin by simp
    hence b1: "Min (lowest_tp ` S) \<le> j" using a1 by linarith
    have "highest_tp (hd cl) \<le> Max (highest_tp ` S)" using hdin fin by simp
    hence b2: "j \<le> Max (highest_tp ` S)" using a2 by linarith
    have "\<exists>e\<in>S. lowest_tp e \<le> j \<and> j \<le> highest_tp e" using cover b1 b2 a3 a4 by blast
    thus "\<exists>e\<in>set cl. lowest_tp e \<le> j \<and> j \<le> highest_tp e" using setcl' by simp
  qed
  have w: "wf_Sat_fut proj I obs ooov\<alpha> B v (fst (chain_merge Temporal.Future (hd cl) (tl cl) []))"
    by (rule chain_cluster_wf_fut_desc[OF wfobs clne wf_cl srt_desc idx cover'])
  have eq: "fst (chain_merge Temporal.Future (hd cl) (tl cl) []) = set_merge_fut S"
    using clne setcl' by (metis chain_merge_eq_set_merge_fut list.exhaust_sel)
  show ?thesis using w eq by simp
qed


lemma set_merge_fut_wf_general:
  assumes wfobs: "wf_obs_seq obs"
  shows "finite S \<Longrightarrow> S \<noteq> {} \<Longrightarrow> output_convex S \<Longrightarrow>
         (\<forall>x\<in>S. wf_Sat_fut proj I obs ooov\<alpha> B v x \<and> sat_endpoints_ok_fut I obs x) \<Longrightarrow>
         (\<forall>a\<in>S. \<forall>b\<in>S. highest_tp a < lowest_tp b \<or> highest_tp b < lowest_tp a
              \<or> (lowest_tp a \<le> lowest_tp b \<and> highest_tp b \<le> highest_tp a)
              \<or> (lowest_tp b \<le> lowest_tp a \<and> highest_tp a \<le> highest_tp b)) \<Longrightarrow>
         (\<forall>j q. Min (lowest_tp ` S) \<le> j \<longrightarrow> j \<le> Max (highest_tp ` S) \<longrightarrow> (v,q,j) \<in> SEQ_fut proj ooov\<alpha> B
                \<longrightarrow> tp_qualifies I obs q j \<longrightarrow> (\<exists>e\<in>S. lowest_tp e \<le> j \<and> j \<le> highest_tp e)) \<Longrightarrow>
         wf_Sat_fut proj I obs ooov\<alpha> B v (set_merge_fut S)"
proof (induct S rule: measure_induct_rule[where f = card])
  case (less S)
  note fin = less.prems(1) and ne = less.prems(2) and conv = less.prems(3)
   and wfeok = less.prems(4) and nopart = less.prems(5) and cover = less.prems(6)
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
    show ?thesis by (rule cl_inv_cluster_set_merge_wf_fut[OF wfobs fin ne conv wfeok tpdisj cover])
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
    have wfx: "wf_Sat_fut proj I obs ooov\<alpha> B v x" using wfeok xS by blast
    have wfe: "wf_Sat_fut proj I obs ooov\<alpha> B v e" using wfeok eS by blast
    have dom: "lowest_out e \<le> lowest_out x \<and> highest_out x \<le> highest_out e"
      by (rule nested_output_dom_fut[OF wfe wfx lec hec])
    have wfeok': "\<forall>y\<in>S'. wf_Sat_fut proj I obs ooov\<alpha> B v y \<and> sat_endpoints_ok_fut I obs y"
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
    have cover': "\<forall>j q. Min (lowest_tp ` S') \<le> j \<longrightarrow> j \<le> Max (highest_tp ` S') \<longrightarrow> (v,q,j) \<in> SEQ_fut proj ooov\<alpha> B
                  \<longrightarrow> tp_qualifies I obs q j \<longrightarrow> (\<exists>e\<in>S'. lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
    proof (intro allI impI)
      fix j q assume j1: "Min (lowest_tp ` S') \<le> j" and j2: "j \<le> Max (highest_tp ` S')"
         and sq: "(v,q,j) \<in> SEQ_fut proj ooov\<alpha> B" and ir: "tp_qualifies I obs q j"
      have a: "Min (lowest_tp ` S) \<le> j" using j1 blt by simp
      have b: "j \<le> Max (highest_tp ` S)" using j2 bht by simp
      have "\<exists>e0\<in>S. lowest_tp e0 \<le> j \<and> j \<le> highest_tp e0" using cover a b sq ir by blast
      then obtain e0 where e0S: "e0\<in>S" and e0j: "lowest_tp e0 \<le> j \<and> j \<le> highest_tp e0" by blast
      show "\<exists>e\<in>S'. lowest_tp e \<le> j \<and> j \<le> highest_tp e"
      proof (cases "e0 = x")
        case True
        have "lowest_tp e \<le> j \<and> j \<le> highest_tp e" using e0j lec hec True by auto
        thus ?thesis using eS' by blast
      next
        case False thus ?thesis using e0S e0j by (auto simp: S'_def)
      qed
    qed
    have IH: "wf_Sat_fut proj I obs ooov\<alpha> B v (set_merge_fut S')"
      by (rule less.hyps[OF cardlt fin' ne' conv' wfeok' nopart' cover'])
    have ge: "Min (seq ` S) \<le> seq (set_merge_fut S')"
    proof -
      have "seq ` S = insert (seq x) (seq ` S')" using Sins by simp
      hence "Min (seq ` S) = min (seq x) (Min (seq ` S'))" using fin' ne' by simp
      thus ?thesis by (simp add: set_merge_fut_def min.coboundedI2)
    qed
    have reach: "\<forall>k\<in>{Min (seq ` S) ..< lowest_tp (set_merge_fut S')}. (proj v, k) \<in> ooov\<alpha>"
    proof
      fix k assume kin: "k \<in> {Min (seq ` S) ..< lowest_tp (set_merge_fut S')}"
      have minin: "Min (seq ` S) \<in> seq ` S" using fin ne by (intro Min_in finite_imageI) auto
      then obtain es where esS: "es \<in> S" and esseq: "seq es = Min (seq ` S)" by auto
      have wfes: "wf_Sat_fut proj I obs ooov\<alpha> B v es" using wfeok esS by blast
      have ltes: "Min (lowest_tp ` S) \<le> lowest_tp es" using esS fin by (meson Min_le finite_imageI imageI)
      have ltm: "lowest_tp (set_merge_fut S') = Min (lowest_tp ` S)" using blt by (simp add: set_merge_fut_def)
      have R: "\<forall>i\<in>{seq es ..< lowest_tp es}. (proj v, i) \<in> ooov\<alpha>" using wfes by (simp add: wf_Sat_fut_unfold)
      have "k \<in> {seq es ..< lowest_tp es}" using kin esseq ltes ltm by auto
      thus "(proj v, k) \<in> ooov\<alpha>" using R by blast
    qed
    have seqbump: "wf_Sat_fut proj I obs ooov\<alpha> B v
        (Sat (lowest_tp (set_merge_fut S')) (highest_tp (set_merge_fut S')) (Min (seq ` S))
             (lowest_out (set_merge_fut S')) (highest_out (set_merge_fut S')))"
      by (rule wf_Sat_fut_seq_bump[OF IH ge reach])
    have eqmerge: "set_merge_fut S = Sat (lowest_tp (set_merge_fut S')) (highest_tp (set_merge_fut S')) (Min (seq ` S))
             (lowest_out (set_merge_fut S')) (highest_out (set_merge_fut S'))"
      using blt bht blo bho by (simp add: set_merge_fut_def set_merge_fut_sel)
    show ?thesis using seqbump eqmerge by simp
  qed
qed


lemma set_merge_fut_eok_general:
  assumes wfobs: "wf_obs_seq obs"
      and fin: "finite S" and ne: "S \<noteq> {}"
      and cc_wf: "wf_Sat_fut proj I obs ooov\<alpha> B v (set_merge_fut S)"
      and eok: "\<forall>x\<in>S. sat_endpoints_ok_fut I obs x"
  shows "sat_endpoints_ok_fut I obs (set_merge_fut S)"
proof -
  obtain cl where setcl: "set cl = S" and distcl: "distinct cl"
    using fin finite_distinct_list by blast
  have clne: "cl \<noteq> []" using setcl ne by auto
  have eq: "fst (chain_merge Temporal.Future (hd cl) (tl cl) []) = set_merge_fut S"
    using clne setcl by (metis chain_merge_eq_set_merge_fut list.exhaust_sel)
  have cc_wf': "wf_Sat_fut proj I obs ooov\<alpha> B v (fst (chain_merge Temporal.Future (hd cl) (tl cl) []))"
    using cc_wf eq by simp
  have eok_cl: "\<forall>e\<in>insert (hd cl) (set (tl cl)). sat_endpoints_ok_fut I obs e"
  proof -
    have "insert (hd cl) (set (tl cl)) = set cl" using clne by (metis list.exhaust_sel list.simps(15))
    thus ?thesis using eok setcl by auto
  qed
  have "sat_endpoints_ok_fut I obs (fst (chain_merge Temporal.Future (hd cl) (tl cl) []))"
    by (rule chain_merge_endpoints_fut[OF wfobs cc_wf' eok_cl])
  thus ?thesis using eq by simp
qed


lemma cl_inv_endpoint_active_wf_gen_fut:
  assumes wfobs: "wf_obs_seq obs"
      and inv: "cl_inv_fut proj I obs ooov\<alpha> ooov\<beta> v Css"
      and nopart_pts: "\<forall>a\<in>\<Union> (set Css). \<forall>b\<in>\<Union> (set Css). highest_tp a < lowest_tp b \<or> highest_tp b < lowest_tp a
              \<or> (lowest_tp a \<le> lowest_tp b \<and> highest_tp b \<le> highest_tp a)
              \<or> (lowest_tp b \<le> lowest_tp a \<and> highest_tp a \<le> highest_tp b)"
      and cover: "\<forall>S\<in>set Css. \<forall>j q. Min (lowest_tp ` S) \<le> j \<longrightarrow> j \<le> Max (highest_tp ` S) \<longrightarrow> (v,q,j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta>
                        \<longrightarrow> tp_qualifies I obs q j \<longrightarrow> (\<exists>e\<in>S. lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
  shows "(\<forall>s\<in>set (map set_merge_fut Css). wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v s)
       \<and> sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (map set_merge_fut Css)
       \<and> \<not> overlap (map set_merge_fut Css) Temporal.Future
       \<and> (\<forall>s\<in>set (map set_merge_fut Css). sat_endpoints_ok_fut I obs s)"
proof -
  have CV: "\<forall>S\<in>set Css. finite S \<and> S \<noteq> {} \<and> output_convex S
              \<and> (\<forall>x\<in>S. wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v x \<and> sat_endpoints_ok_fut I obs x)"
    using inv by (simp add: cl_inv_fut_def)
  have perS: "\<And>S. S \<in> set Css \<Longrightarrow> wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v (set_merge_fut S)
                                \<and> sat_endpoints_ok_fut I obs (set_merge_fut S)"
  proof -
    fix S assume S: "S \<in> set Css"
    have fin: "finite S" and ne: "S \<noteq> {}" and conv: "output_convex S"
      and we: "\<forall>x\<in>S. wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v x \<and> sat_endpoints_ok_fut I obs x"
      using CV S by auto
    have Ssub: "S \<subseteq> \<Union> (set Css)" using S by auto
    have np: "\<forall>a\<in>S. \<forall>b\<in>S. highest_tp a < lowest_tp b \<or> highest_tp b < lowest_tp a
              \<or> (lowest_tp a \<le> lowest_tp b \<and> highest_tp b \<le> highest_tp a)
              \<or> (lowest_tp b \<le> lowest_tp a \<and> highest_tp a \<le> highest_tp b)"
      using nopart_pts Ssub by blast
    have cov: "\<forall>j q. Min (lowest_tp ` S) \<le> j \<longrightarrow> j \<le> Max (highest_tp ` S) \<longrightarrow> (v,q,j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta>
                     \<longrightarrow> tp_qualifies I obs q j \<longrightarrow> (\<exists>e\<in>S. lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
      using cover S by auto
    have wfm: "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v (set_merge_fut S)"
      by (rule set_merge_fut_wf_general[OF wfobs fin ne conv we np cov])
    have eokS: "\<forall>x\<in>S. sat_endpoints_ok_fut I obs x" using we by simp
    have "sat_endpoints_ok_fut I obs (set_merge_fut S)"
      by (rule set_merge_fut_eok_general[OF wfobs fin ne wfm eokS])
    with wfm show "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v (set_merge_fut S) \<and> sat_endpoints_ok_fut I obs (set_merge_fut S)" ..
  qed
  have C1: "\<forall>s\<in>set (map set_merge_fut Css). wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v s" using perS by auto
  have C6: "\<forall>s\<in>set (map set_merge_fut Css). sat_endpoints_ok_fut I obs s" using perS by auto
  have C2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (map set_merge_fut Css)" using cl_inv_fut_imp_sorted[OF inv] by (simp add: sorted_wrt_map set_merge_fut_sel set_merge_sel)
  have C4: "\<not> overlap (map set_merge_fut Css) Temporal.Future" by (rule cl_inv_fut_imp_noverlap[OF inv])
  show ?thesis using C1 C2 C4 C6 by blast
qed



lemma cl_inv_imp_clsorted_tp_fut:
  "cl_inv_fut proj I obs ooov\<alpha> ooov\<beta> v Css \<Longrightarrow> sorted_wrt (\<lambda>S T. Max (highest_tp`S) < Min (lowest_tp`T)) Css"
  unfolding cl_inv_fut_def sorted_wrt_iff_nth_less by blast


lemma cl_inv_imp_clsorted_out_fut:
  assumes inv: "cl_inv_fut proj I obs ooov\<alpha> ooov\<beta> v Css"
  shows "sorted_wrt (\<lambda>S T. Suc (Max (highest_out`S)) < Min (lowest_out`T)) Css"
proof -
  have adj: "\<forall>i. Suc i < length Css \<longrightarrow> Suc (Max (highest_out`(Css!i))) < Min (lowest_out`(Css!(Suc i)))"
    using inv unfolding cl_inv_fut_def by blast
  have le: "\<forall>k. k < length Css \<longrightarrow> Min (lowest_out`(Css!k)) \<le> Max (highest_out`(Css!k))"
  proof (intro allI impI)
    fix k assume k: "k < length Css"
    hence kS: "Css!k \<in> set Css" by simp
    have fin: "finite (Css!k)" and ne: "Css!k \<noteq> {}" and lh: "\<forall>x\<in>Css!k. lowest_out x \<le> highest_out x"
      using inv kS by (auto simp: cl_inv_fut_def wf_Sat_fut_unfold)
    obtain e where e: "e \<in> Css!k" using ne by blast
    have "Min (lowest_out`(Css!k)) \<le> lowest_out e" using e fin by (simp)
    also have "\<dots> \<le> highest_out e" using lh e by simp
    also have "\<dots> \<le> Max (highest_out`(Css!k))" using e fin by (simp)
    finally show "Min (lowest_out`(Css!k)) \<le> Max (highest_out`(Css!k))" .
  qed
  have "\<forall>i j. i < j \<longrightarrow> j < length Css \<longrightarrow> Suc (Max (highest_out`(Css!i))) < Min (lowest_out`(Css!j))"
    using sorted_wrt_gap_from_adj[OF adj le] by blast
  thus ?thesis by (simp add: sorted_wrt_iff_nth_less)
qed


lemma cl_inv_imp_out_gap_fut:
  assumes inv: "cl_inv_fut proj I obs ooov\<alpha> ooov\<beta> v Css"
  shows "i < j \<Longrightarrow> j < length (map set_merge_fut Css)
         \<Longrightarrow> Suc (highest_out (map set_merge_fut Css ! i)) < lowest_out (map set_merge_fut Css ! j)"
proof -
  assume ij: "i < j" and jl: "j < length (map set_merge_fut Css)"
  have adj: "\<forall>i. Suc i < length (map set_merge_fut Css)
                 \<longrightarrow> Suc (highest_out (map set_merge_fut Css ! i)) < lowest_out (map set_merge_fut Css ! (Suc i))"
    using inv by (auto simp: cl_inv_fut_def set_merge_fut_sel)
  have le: "\<forall>k. k < length (map set_merge_fut Css) \<longrightarrow> lowest_out (map set_merge_fut Css ! k) \<le> highest_out (map set_merge_fut Css ! k)"
  proof (intro allI impI)
    fix k assume k: "k < length (map set_merge_fut Css)"
    hence kS: "Css!k \<in> set Css" by simp
    have fin: "finite (Css!k)" and ne: "Css!k \<noteq> {}"
     and lh: "\<forall>x\<in>Css!k. lowest_out x \<le> highest_out x"
      using inv kS by (auto simp: cl_inv_fut_def wf_Sat_fut_unfold)
    obtain e where e: "e \<in> Css!k" using ne by blast
    have "lowest_out (map set_merge_fut Css ! k) = Min (lowest_out`(Css!k))" using k by (simp add: set_merge_fut_sel)
    also have "\<dots> \<le> lowest_out e" using e fin by (simp)
    also have "\<dots> \<le> highest_out e" using lh e by simp
    also have "\<dots> \<le> Max (highest_out`(Css!k))" using e fin by (simp)
    also have "\<dots> = highest_out (map set_merge_fut Css ! k)" using k by (simp add:set_merge_fut_sel)
    finally show "lowest_out (map set_merge_fut Css ! k) \<le> highest_out (map set_merge_fut Css ! k)" .
  qed
  show ?thesis by (rule sorted_wrt_gap_from_adj[OF adj le ij jl])
qed



lemma cluster_outbelow_imp_tpbefore_fut:
  assumes wfobs: "wf_obs_seq obs"
      and Swf: "\<forall>e\<in>S. wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v e \<and> sat_endpoints_ok_fut I obs e"
      and uwf: "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v u"
      and ueok: "sat_endpoints_ok_fut I obs u"
      and below: "Max (highest_out ` S) < lowest_out u"
      and fin: "finite S" and ne: "S \<noteq> {}"
      and tpdisj: "\<forall>e\<in>S. highest_tp e < lowest_tp u \<or> highest_tp u < lowest_tp e"
  shows "Max (highest_tp ` S) < lowest_tp u"
proof -
  have ulh: "lowest_out u \<le> highest_out u" using uwf by (auto simp: wf_Sat_fut_unfold)
  have all: "\<forall>e\<in>S. highest_tp e < lowest_tp u"
  proof
    fix e assume e: "e \<in> S"
    have wfe: "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v e" and eok: "sat_endpoints_ok_fut I obs e" using Swf e by auto
    have eht: "lowest_tp e \<le> highest_tp e" using wfe by (auto simp: wf_Sat_fut_unfold)
    have hoe: "highest_out e < lowest_out u" using below e fin by (meson Max_ge finite_imageI imageI le_less_trans)
    show "highest_tp e < lowest_tp u"
    proof (rule ccontr)
      assume "\<not> highest_tp e < lowest_tp u"
      with tpdisj e have "highest_tp u < lowest_tp e" by blast
      hence "highest_tp u \<le> highest_tp e" using eht by linarith
      from eok_highest_out_mono_fut[OF wfobs ueok eok this] have "highest_out u \<le> highest_out e" .
      thus False using hoe ulh by linarith
    qed
  qed
  obtain e0 where "e0 \<in> S" and "Max (highest_tp ` S) = highest_tp e0" using fin ne by (metis (mono_tags) Max_in finite_imageI imageE image_is_empty)
  thus ?thesis using all by auto
qed

lemma cluster_outabove_imp_tpafter_fut:
  assumes wfobs: "wf_obs_seq obs"
      and Swf: "\<forall>e\<in>S. wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v e \<and> sat_endpoints_ok_fut I obs e"
      and uwf: "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v u"
      and ueok: "sat_endpoints_ok_fut I obs u"
      and above: "highest_out u < Min (lowest_out ` S)"
      and fin: "finite S" and ne: "S \<noteq> {}"
      and tpdisj: "\<forall>e\<in>S. highest_tp e < lowest_tp u \<or> highest_tp u < lowest_tp e"
  shows "highest_tp u < Min (lowest_tp ` S)"
proof -
  have uht: "lowest_tp u \<le> highest_tp u" using uwf by (auto simp: wf_Sat_fut_unfold)
  have all: "\<forall>e\<in>S. highest_tp u < lowest_tp e"
  proof
    fix e assume e: "e \<in> S"
    have wfe: "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v e" and eok: "sat_endpoints_ok_fut I obs e" using Swf e by auto
    have elh: "lowest_out e \<le> highest_out e" using wfe by (auto simp: wf_Sat_fut_unfold)
    have loe: "highest_out u < lowest_out e" using above e fin by (meson Min_le finite_imageI imageI less_le_trans)
    show "highest_tp u < lowest_tp e"
    proof (rule ccontr)
      assume "\<not> highest_tp u < lowest_tp e"
      with tpdisj e have "highest_tp e < lowest_tp u" by blast
      hence "highest_tp e \<le> highest_tp u" using uht by linarith
      from eok_highest_out_mono_fut[OF wfobs eok ueok this] have "highest_out e \<le> highest_out u" .
      thus False using loe elh by linarith
    qed
  qed
  have "Min (lowest_tp ` S) \<in> lowest_tp ` S" using fin ne by (simp)
  then obtain e0 where "e0 \<in> S" and "Min (lowest_tp ` S) = lowest_tp e0" by auto
  thus ?thesis using all by auto
qed

lemma cluster_pair_align_fut:
  assumes wfobs: "wf_obs_seq obs"
      and Swf: "\<forall>e\<in>S. wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v e \<and> sat_endpoints_ok_fut I obs e"
      and Twf: "\<forall>e\<in>T. wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v e \<and> sat_endpoints_ok_fut I obs e"
      and Sf: "finite S" "S \<noteq> {}" and Tf: "finite T" "T \<noteq> {}"
      and tpb: "Max (highest_tp`S) < Min (lowest_tp`T)"
      and outgap: "Suc (Max (highest_out`S)) < Min (lowest_out`T) \<or> Suc (Max (highest_out`T)) < Min (lowest_out`S)"
  shows "Suc (Max (highest_out`S)) < Min (lowest_out`T)"
proof (rule ccontr)
  assume "\<not> Suc (Max (highest_out`S)) < Min (lowest_out`T)"
  with outgap have ob: "Suc (Max (highest_out`T)) < Min (lowest_out`S)" by simp
  obtain e where e: "e \<in> S" and emaxho: "highest_out e = Max (highest_out`S)"
    using Sf by (metis (mono_tags) Max_in finite_imageI imageE image_is_empty)
  obtain f where f: "f \<in> T" using Tf(2) by blast
  have eoke: "sat_endpoints_ok_fut I obs e" using Swf e by auto
  have wff: "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v f" and eokf: "sat_endpoints_ok_fut I obs f" using Twf f by auto
  have eht: "highest_tp e \<le> Max (highest_tp`S)" using e Sf by (simp)
  have ftp: "Min (lowest_tp`T) \<le> lowest_tp f" using f Tf by simp
  have flh: "lowest_tp f \<le> highest_tp f" using wff by (auto simp: wf_Sat_fut_unfold)
  have htle: "highest_tp e \<le> highest_tp f" using eht tpb ftp flh by linarith
  from eok_highest_out_mono_fut[OF wfobs eoke eokf htle] have hoef: "highest_out e \<le> highest_out f" .
  have hofT: "highest_out f \<le> Max (highest_out`T)" using f Tf by (simp)
  have step1: "Max (highest_out`S) \<le> Max (highest_out`T)" using emaxho hoef hofT by linarith
  obtain e1 where e1: "e1 \<in> S" using Sf(2) by blast
  have wfe1: "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v e1" using Swf e1 by auto
  have e1lh: "lowest_out e1 \<le> highest_out e1" using wfe1 by (auto simp: wf_Sat_fut_unfold)
  have m1: "Min (lowest_out`S) \<le> lowest_out e1" using e1 Sf by simp
  have m2: "highest_out e1 \<le> Max (highest_out`S)" using e1 Sf by (simp)
  have m4: "Min (lowest_out`S) \<le> Max (highest_out`S)" using m1 e1lh m2 by linarith
  show False using ob step1 m4 by linarith
qed


lemma is_connected_eq_output_overlap_pre_fut:
  assumes "seq a \<le> lowest_out a" "highest_out a \<le> highest_tp a" "seq a \<le> highest_tp a" "lowest_out a \<le> highest_out a"
      and "seq b \<le> lowest_out b" "highest_out b \<le> highest_tp b" "seq b \<le> highest_tp b" "lowest_out b \<le> highest_out b"
  shows "is_connected Temporal.Future a b = (lowest_out a \<le> highest_out b \<and> lowest_out b \<le> highest_out a + 1)"
  using assms by (auto simp: is_connected_def future_overlap_pair_def wf_overlapping_def min_def max_def)

lemma conn_iff_OV_fut:
  assumes uf: "seq u \<le> lowest_out u \<and> lowest_out u \<le> highest_out u \<and> highest_out u \<le> highest_tp u"
      and xf: "seq x \<le> lowest_out x \<and> lowest_out x \<le> highest_out x \<and> highest_out x \<le> highest_tp x"
  shows "(is_connected Temporal.Future u x \<or> is_connected Temporal.Future x u)
         = (lowest_out u \<le> highest_out x + 1 \<and> lowest_out x \<le> highest_out u + 1)"
proof -
  from uf have u1: "seq u \<le> lowest_out u" and u2: "highest_out u \<le> highest_tp u" and u4: "lowest_out u \<le> highest_out u" by auto
  have u3: "seq u \<le> highest_tp u" using uf by linarith
  from xf have x1: "seq x \<le> lowest_out x" and x2: "highest_out x \<le> highest_tp x" and x4: "lowest_out x \<le> highest_out x" by auto
  have x3: "seq x \<le> highest_tp x" using xf by linarith
  have 1: "is_connected Temporal.Future u x = (lowest_out u \<le> highest_out x \<and> lowest_out x \<le> highest_out u + 1)"
    by (rule is_connected_eq_output_overlap_pre_fut[OF u1 u2 u3 u4 x1 x2 x3 x4])
  have 2: "is_connected Temporal.Future x u = (lowest_out x \<le> highest_out u \<and> lowest_out u \<le> highest_out x + 1)"
    by (rule is_connected_eq_output_overlap_pre_fut[OF x1 x2 x3 x4 u1 u2 u3 u4])
  show ?thesis using 1 2 u4 x4 by (auto; linarith)
qed

lemma set_merge_field_bounds_fut:
  assumes fin: "finite S" and ne: "S \<noteq> {}"
      and ford: "\<forall>x\<in>S. seq x \<le> lowest_out x \<and> lowest_out x \<le> highest_out x \<and> highest_out x \<le> highest_tp x"
  shows "seq (set_merge_fut S) \<le> lowest_out (set_merge_fut S)
       \<and> lowest_out (set_merge_fut S) \<le> highest_out (set_merge_fut S)
       \<and> highest_out (set_merge_fut S) \<le> highest_tp (set_merge_fut S)"
proof -
  have seq_lo: "Min (seq`S) \<le> Min (lowest_out`S)"
  proof (rule Min.boundedI)
    show "finite (lowest_out`S)" using fin by simp
    show "lowest_out`S \<noteq> {}" using ne by simp
    fix y assume "y \<in> lowest_out`S"
    then obtain x where x: "x\<in>S" and y: "y = lowest_out x" by auto
    have "Min (seq`S) \<le> seq x" using x fin by (simp)
    also have "\<dots> \<le> lowest_out x" using x ford by auto
    finally show "Min (seq`S) \<le> y" using y by simp
  qed
  have lo_ho: "Min (lowest_out`S) \<le> Max (highest_out`S)"
  proof -
    obtain x where x: "x\<in>S" using ne by blast
    have "Min (lowest_out`S) \<le> lowest_out x" using x fin by (simp)
    also have "\<dots> \<le> highest_out x" using x ford by auto
    also have "\<dots> \<le> Max (highest_out`S)" using x fin by (simp)
    finally show ?thesis .
  qed
  have ho_htp: "Max (highest_out`S) \<le> Max (highest_tp`S)"
  proof (rule Max.boundedI)
    show "finite (highest_out`S)" using fin by simp
    show "highest_out`S \<noteq> {}" using ne by simp
    fix y assume "y \<in> highest_out`S"
    then obtain x where x: "x\<in>S" and y: "y = highest_out x" by auto
    have "highest_out x \<le> highest_tp x" using x ford by auto
    also have "\<dots> \<le> Max (highest_tp`S)" using x fin by (simp)
    finally show "y \<le> Max (highest_tp`S)" using y by simp
  qed
  show ?thesis using seq_lo lo_ho ho_htp by (simp add: set_merge_fut_def)
qed


lemma noconn_imp_tpdisj_E_fut:
  assumes uwf: "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v u"
      and ueok: "sat_endpoints_ok_fut I obs u"
      and fin: "finite x" and ne: "x \<noteq> {}"
      and xwf: "\<forall>e\<in>x. wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v e \<and> sat_endpoints_ok_fut I obs e"
      and noconn: "\<not> is_connected Temporal.Future u (set_merge_fut x) \<and> \<not> is_connected Temporal.Future (set_merge_fut x) u"
      and wfobs: "wf_obs_seq obs"
  shows "\<forall>e\<in>x. highest_tp e < lowest_tp u \<or> highest_tp u < lowest_tp e"
proof
  fix e assume e: "e \<in> x"
  have ewf: "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v e"
   and eeok: "sat_endpoints_ok_fut I obs e" using xwf e by auto
  have uflds: "seq u \<le> lowest_out u \<and> lowest_out u \<le> highest_out u \<and> highest_out u \<le> highest_tp u"
    using uwf by (auto simp: wf_Sat_fut_unfold)
  have eflds: "seq e \<le> lowest_out e \<and> lowest_out e \<le> highest_out e \<and> highest_out e \<le> highest_tp e"
    using ewf by (auto simp: wf_Sat_fut_unfold)
  have xflds: "\<forall>d\<in>x. seq d \<le> lowest_out d \<and> lowest_out d \<le> highest_out d \<and> highest_out d \<le> highest_tp d"
    using xwf by (auto simp: wf_Sat_fut_unfold)
  have smflds: "seq (set_merge_fut x) \<le> lowest_out (set_merge_fut x) \<and> lowest_out (set_merge_fut x) \<le> highest_out (set_merge_fut x) \<and> highest_out (set_merge_fut x) \<le> highest_tp (set_merge_fut x)"
    using set_merge_field_bounds_fut[OF fin ne] xflds by blast
  show "highest_tp e < lowest_tp u \<or> highest_tp u < lowest_tp e"
  proof (rule ccontr)
    assume "\<not> (highest_tp e < lowest_tp u \<or> highest_tp u < lowest_tp e)"
    hence reg: "\<not> (highest_tp e < lowest_tp u \<or> highest_tp u < lowest_tp e)" .
    have "is_connected Temporal.Future e u \<or> is_connected Temporal.Future u e"
      by (rule wf_Sat_region_overlap_imp_connected_E_fut[OF ewf uwf eeok ueok reg wfobs])
    hence OV_ue: "lowest_out u \<le> highest_out e + 1 \<and> lowest_out e \<le> highest_out u + 1"
      using conn_iff_OV_fut[OF uflds eflds] by auto
    have lo_le: "lowest_out (set_merge_fut x) \<le> lowest_out e"
      using e fin unfolding set_merge_fut_sel by (meson Min_le finite_imageI imageI)
    have ho_ge: "highest_out e \<le> highest_out (set_merge_fut x)"
      using e fin unfolding set_merge_fut_sel by (meson Max_ge finite_imageI imageI)
    have "lowest_out u \<le> highest_out (set_merge_fut x) + 1 \<and> lowest_out (set_merge_fut x) \<le> highest_out u + 1"
      using OV_ue lo_le ho_ge by linarith
    hence "is_connected Temporal.Future u (set_merge_fut x) \<or> is_connected Temporal.Future (set_merge_fut x) u"
      using conn_iff_OV_fut[OF uflds smflds] by auto
    thus False using noconn by simp
  qed
qed

lemma cluster_step_noconn_fut:
  assumes wfobs: "wf_obs_seq obs"
      and inv: "cl_inv_fut proj I obs ooov\<alpha> ooov\<beta> v Css"
      and uwf: "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v u"
      and ueok: "sat_endpoints_ok_fut I obs u"
      and tpdisj: "\<forall>S\<in>set Css. \<forall>e\<in>S. highest_tp e < lowest_tp u \<or> highest_tp u < lowest_tp e"
      and noconn: "\<forall>S\<in>set Css. \<not> is_connected Temporal.Future u (set_merge_fut S) \<and> \<not> is_connected Temporal.Future (set_merge_fut S) u"
  shows "\<exists>Css'. sort_key highest_tp (map set_merge_fut Css @ [u]) = map set_merge_fut Css'
              \<and> cl_inv_fut proj I obs ooov\<alpha> ooov\<beta> v Css' \<and> \<Union> (set Css') = insert u (\<Union> (set Css))"
proof -
  define K  where "K  = (\<lambda>S::Sat set. Max (highest_tp ` S))"
  define Cs where "Cs = Css @ [{u}]"
  define Css' where "Css' = sort_key K Cs"
  have uV: "finite {u} \<and> {u} \<noteq> {} \<and> output_convex {u} \<and> (\<forall>x\<in>{u}. wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v x \<and> sat_endpoints_ok_fut I obs x)"
    using uwf ueok by (simp add: output_convex_singleton)
  have CV: "\<forall>S\<in>set Css. finite S \<and> S \<noteq> {} \<and> output_convex S \<and> (\<forall>x\<in>S. wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v x \<and> sat_endpoints_ok_fut I obs x)"
    using inv by (simp add: cl_inv_fut_def)
  have lhcl: "\<And>S. S \<in> set Cs \<Longrightarrow> Min (lowest_tp`S) \<le> Max (highest_tp`S)"
  proof -
    fix S assume "S \<in> set Cs"
    hence S: "finite S" "S \<noteq> {}" "\<forall>x\<in>S. lowest_tp x \<le> highest_tp x"
      using CV uV by (auto simp: Cs_def wf_Sat_fut_unfold)
    obtain e where e: "e\<in>S" using S(2) by blast
    have "Min (lowest_tp`S) \<le> lowest_tp e" using e S(1) by simp
    also have "\<dots> \<le> highest_tp e" using S(3) e by simp
    also have "\<dots> \<le> Max (highest_tp`S)" using e S(1) by simp
    finally show "Min (lowest_tp`S) \<le> Max (highest_tp`S)" .
  qed
  (* set / distinct *)
  have unotin: "{u} \<notin> set Css"
  proof
    assume "{u} \<in> set Css"
    hence "highest_tp u < lowest_tp u" using tpdisj by force
    moreover have "lowest_tp u \<le> highest_tp u" using uwf by (auto simp: wf_Sat_fut_unfold)
    ultimately show False by simp
  qed
  have setCs: "set Cs = insert {u} (set Css)" by (simp add: Cs_def)
  have setCss': "set Css' = insert {u} (set Css)" by (simp add: Css'_def setCs)
  have CsV: "\<forall>S\<in>set Cs. finite S \<and> S \<noteq> {} \<and> output_convex S \<and> (\<forall>x\<in>S. wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v x \<and> sat_endpoints_ok_fut I obs x)"
    using CV uV by (auto simp: setCs)
  (* pairwise tp / out gaps over set Cs *)
  have gtp: "\<forall>S\<in>set Cs. \<forall>T\<in>set Cs. S \<noteq> T \<longrightarrow> Max (highest_tp`S) < Min (lowest_tp`T) \<or> Max (highest_tp`T) < Min (lowest_tp`S)"
  proof (intro ballI impI)
    fix S T assume S: "S\<in>set Cs" and T: "T\<in>set Cs" and ne: "S\<noteq>T"
    show "Max (highest_tp`S) < Min (lowest_tp`T) \<or> Max (highest_tp`T) < Min (lowest_tp`S)"
    proof (cases "S\<in>set Css \<and> T\<in>set Css")
      case True thus ?thesis using sorted_wrt_pair[OF cl_inv_imp_clsorted_tp_fut[OF inv] _ _ ne] by blast
    next
      case False
      have ulr: "\<And>S0. S0 \<in> set Css \<Longrightarrow> Max (highest_tp`S0) < lowest_tp u \<or> highest_tp u < Min (lowest_tp`S0)"
      proof -
        fix S0 assume S0: "S0 \<in> set Css"
        have f0: "finite S0" "S0 \<noteq> {}" and w0: "\<forall>e\<in>S0. wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v e \<and> sat_endpoints_ok_fut I obs e"
          using CV S0 by auto
        have ufu: "seq u \<le> lowest_out u \<and> lowest_out u \<le> highest_out u \<and> highest_out u \<le> highest_tp u" using uwf by (auto simp: wf_Sat_fut_unfold)
        have ford0: "\<forall>e\<in>S0. seq e \<le> lowest_out e \<and> lowest_out e \<le> highest_out e \<and> highest_out e \<le> highest_tp e" using w0 by (auto simp: wf_Sat_fut_unfold)
        have nc: "\<not> (is_connected Temporal.Future u (set_merge_fut S0) \<or> is_connected Temporal.Future (set_merge_fut S0) u)"
          using noconn S0 by simp
        have ov: "\<not> (lowest_out u \<le> Max (highest_out`S0) + 1 \<and> Min (lowest_out`S0) \<le> highest_out u + 1)"
          using nc conn_iff_OV_fut[OF ufu set_merge_field_bounds_fut[OF f0(1) f0(2) ford0]] by (simp add: set_merge_fut_sel)
        consider "highest_out u + 1 < Min (lowest_out`S0)" | "Max (highest_out`S0) + 1 < lowest_out u" using ov by linarith
        thus "Max (highest_tp`S0) < lowest_tp u \<or> highest_tp u < Min (lowest_tp`S0)"
        proof cases
          case 1 hence "highest_out u < Min (lowest_out`S0)" by simp
          from cluster_outabove_imp_tpafter_fut[OF wfobs w0 uwf ueok this f0(1) f0(2)] tpdisj S0
          show ?thesis by auto
        next
          case 2 hence "Max (highest_out`S0) < lowest_out u" by simp
          from cluster_outbelow_imp_tpbefore_fut[OF wfobs w0 uwf ueok this f0(1) f0(2)] tpdisj S0
          show ?thesis by auto
        qed
      qed
      from False S T setCs ne consider "S\<in>set Css \<and> T={u}" | "S={u} \<and> T\<in>set Css" by auto
      thus ?thesis using ulr by (cases) auto
    qed
  qed
  have gout: "\<forall>S\<in>set Cs. \<forall>T\<in>set Cs. S \<noteq> T \<longrightarrow> Suc (Max (highest_out`S)) < Min (lowest_out`T) \<or> Suc (Max (highest_out`T)) < Min (lowest_out`S)"
  proof (intro ballI impI)
    fix S T assume S: "S\<in>set Cs" and T: "T\<in>set Cs" and ne: "S\<noteq>T"
    show "Suc (Max (highest_out`S)) < Min (lowest_out`T) \<or> Suc (Max (highest_out`T)) < Min (lowest_out`S)"
    proof (cases "S\<in>set Css \<and> T\<in>set Css")
      case True thus ?thesis using sorted_wrt_pair[OF cl_inv_imp_clsorted_out_fut[OF inv] _ _ ne] by blast
    next
      case False
      have ulr: "\<And>S0. S0 \<in> set Css \<Longrightarrow> Suc (Max (highest_out`S0)) < lowest_out u \<or> Suc (highest_out u) < Min (lowest_out`S0)"
      proof -
        fix S0 assume S0: "S0 \<in> set Css"
        have f0: "finite S0" "S0 \<noteq> {}" and w0: "\<forall>e\<in>S0. wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v e \<and> sat_endpoints_ok_fut I obs e"
          using CV S0 by auto
        have ufu: "seq u \<le> lowest_out u \<and> lowest_out u \<le> highest_out u \<and> highest_out u \<le> highest_tp u" using uwf by (auto simp: wf_Sat_fut_unfold)
        have ford0: "\<forall>e\<in>S0. seq e \<le> lowest_out e \<and> lowest_out e \<le> highest_out e \<and> highest_out e \<le> highest_tp e" using w0 by (auto simp: wf_Sat_fut_unfold)
        have nc: "\<not> (is_connected Temporal.Future u (set_merge_fut S0) \<or> is_connected Temporal.Future (set_merge_fut S0) u)"
          using noconn S0 by simp
        have ov: "\<not> (lowest_out u \<le> Max (highest_out`S0) + 1 \<and> Min (lowest_out`S0) \<le> highest_out u + 1)"
          using nc conn_iff_OV_fut[OF ufu set_merge_field_bounds_fut[OF f0(1) f0(2) ford0]] by (simp add: set_merge_fut_sel)
        thus "Suc (Max (highest_out`S0)) < lowest_out u \<or> Suc (highest_out u) < Min (lowest_out`S0)" by linarith
      qed
      from False S T setCs ne consider "S\<in>set Css \<and> T={u}" | "S={u} \<and> T\<in>set Css" by auto
      thus ?thesis using ulr by (cases) auto
    qed
  qed
  (* map equation *)
  have mapeq: "sort_key highest_tp (map set_merge_fut Css @ [u]) = map set_merge_fut Css'"
  proof -
    have "map set_merge_fut Cs = map set_merge_fut Css @ [u]" by (simp add: Cs_def set_merge_fut_singleton)
    moreover have "sort_key highest_tp (map set_merge_fut Cs) = map set_merge_fut (sort_key (highest_tp \<circ> set_merge_fut) Cs)"
      by (rule sort_key_map')
    moreover have "(highest_tp \<circ> set_merge_fut) = K" by (auto simp: K_def set_merge_fut_sel comp_def)
    ultimately show ?thesis by (simp add: Css'_def)
  qed
  (* distinctness of Css' *)
  have distCs: "distinct Cs"
  proof -
    have lhk: "\<And>k. k < length Css \<Longrightarrow> Min (lowest_tp`(Css!k)) \<le> Max (highest_tp`(Css!k))"
    proof -
      fix k assume k: "k < length Css"
      hence "Css!k \<in> set Cs" by (auto simp: Cs_def)
      thus "Min (lowest_tp`(Css!k)) \<le> Max (highest_tp`(Css!k))" by (rule lhcl)
    qed
    have tpij: "\<And>a b. a < b \<Longrightarrow> b < length Css \<Longrightarrow> Max (highest_tp`(Css!a)) < Min (lowest_tp`(Css!b))"
      using inv unfolding cl_inv_fut_def by blast
    have "distinct Css"
    proof (subst distinct_conv_nth, intro allI impI)
      fix i j assume i: "i < length Css" and j: "j < length Css" and ij: "i \<noteq> j"
      show "Css!i \<noteq> Css!j"
      proof (cases "i < j")
        case True
        have "Max (highest_tp`(Css!i)) < Min (lowest_tp`(Css!j))" using tpij[OF True j] .
        moreover have "Min (lowest_tp`(Css!j)) \<le> Max (highest_tp`(Css!j))" using lhk[OF j] .
        ultimately have "Max (highest_tp`(Css!i)) < Max (highest_tp`(Css!j))" by linarith
        thus ?thesis by auto
      next
        case False hence ji: "j < i" using ij by simp
        have "Max (highest_tp`(Css!j)) < Min (lowest_tp`(Css!i))" using tpij[OF ji i] .
        moreover have "Min (lowest_tp`(Css!i)) \<le> Max (highest_tp`(Css!i))" using lhk[OF i] .
        ultimately have "Max (highest_tp`(Css!j)) < Max (highest_tp`(Css!i))" by linarith
        thus ?thesis by auto
      qed
    qed
    thus ?thesis using unotin by (simp add: Cs_def)
  qed
  have distCss': "distinct Css'" using distCs by (simp add: Css'_def)
  (* sorted by K *)
  have srtK: "sorted_wrt (\<lambda>S T. Max (highest_tp`S) \<le> Max (highest_tp`T)) Css'"
  proof -
    have "sorted (map (\<lambda>S. Max (highest_tp`S)) Css')" unfolding Css'_def K_def by (rule sorted_sort_key)
    thus ?thesis by (simp add: sorted_map)
  qed
  (* gaps transported to Css' *)
  have gtp': "\<forall>S\<in>set Css'. \<forall>T\<in>set Css'. S\<noteq>T \<longrightarrow> Max(highest_tp`S)<Min(lowest_tp`T) \<or> Max(highest_tp`T)<Min(lowest_tp`S)"
    using gtp by (simp add: setCss' setCs)
  have gout': "\<forall>S\<in>set Css'. \<forall>T\<in>set Css'. S\<noteq>T \<longrightarrow> Suc(Max(highest_out`S))<Min(lowest_out`T) \<or> Suc(Max(highest_out`T))<Min(lowest_out`S)"
    using gout by (simp add: setCss' setCs)
  have bndK: "\<forall>S\<in>set Css'. Min (lowest_tp`S) \<le> K S" using lhcl by (auto simp: setCss' setCs K_def Cs_def)
  (* tp-sep *)
  have tpsep: "sorted_wrt (\<lambda>S T. Max (highest_tp`S) < Min (lowest_tp`T)) Css'"
  proof (rule sorted_byH_gap_imp_strict[where H="\<lambda>S. Max (highest_tp`S)" and L="\<lambda>S. Min (lowest_tp`S)"])
    show "sorted_wrt (\<lambda>S T. Max (highest_tp`S) \<le> Max (highest_tp`T)) Css'" by (rule srtK)
    show "distinct Css'" by (rule distCss')
    show "\<forall>x\<in>set Css'. Min (lowest_tp`x) \<le> Max (highest_tp`x)" using bndK by (simp add: K_def)
    show "\<forall>x\<in>set Css'. \<forall>y\<in>set Css'. x\<noteq>y \<longrightarrow> Max (highest_tp`x) < Min (lowest_tp`y) \<or> Max (highest_tp`y) < Min (lowest_tp`x)" by (rule gtp')
  qed
  (* cluster validity *)
  have clV: "\<forall>S\<in>set Css'. finite S \<and> S \<noteq> {} \<and> output_convex S \<and> (\<forall>x\<in>S. wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v x \<and> sat_endpoints_ok_fut I obs x)"
    using CsV by (simp add: Css'_def)
  (* out-sep adjacent, via tp-before + cluster_pair_align_fut *)
  have outsep: "\<forall>i. Suc i < length Css' \<longrightarrow> Suc (Max (highest_out`(Css'!i))) < Min (lowest_out`(Css'!(Suc i)))"
  proof (intro allI impI)
    fix i assume si: "Suc i < length Css'"
    have iS: "Css'!i \<in> set Css'" and i1S: "Css'!(Suc i) \<in> set Css'" using si by auto
    have tpb: "Max (highest_tp`(Css'!i)) < Min (lowest_tp`(Css'!(Suc i)))"
      using tpsep[unfolded sorted_wrt_iff_nth_less] si by simp
    have og: "Suc (Max (highest_out`(Css'!i))) < Min (lowest_out`(Css'!(Suc i))) \<or> Suc (Max (highest_out`(Css'!(Suc i)))) < Min (lowest_out`(Css'!i))"
      using gout' iS i1S distCss' si nth_eq_iff_index_eq by (metis Suc_lessD lessI less_irrefl_nat)
    have fS: "finite (Css'!i)" "Css'!i \<noteq> {}" and wS: "\<forall>e\<in>Css'!i. wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v e \<and> sat_endpoints_ok_fut I obs e"
         and fT: "finite (Css'!(Suc i))" "Css'!(Suc i) \<noteq> {}" and wT: "\<forall>e\<in>Css'!(Suc i). wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v e \<and> sat_endpoints_ok_fut I obs e"
      using clV iS i1S by auto
    show "Suc (Max (highest_out`(Css'!i))) < Min (lowest_out`(Css'!(Suc i)))"
      by (rule cluster_pair_align_fut[OF wfobs wS wT fS fT tpb og])
  qed
  have invCss': "cl_inv_fut proj I obs ooov\<alpha> ooov\<beta> v Css'"
    using clV tpsep[unfolded sorted_wrt_iff_nth_less] outsep by (simp add: cl_inv_fut_def)
  have partCss': "\<Union> (set Css') = insert u (\<Union> (set Css))" by (simp add: setCss')
  show ?thesis using mapeq invCss' partCss' by blast
qed


lemma set_merge_fut_flatten:
  assumes A: "finite \<C>" "\<C> \<noteq> {}" and S: "\<And>S. S \<in> \<C> \<Longrightarrow> finite S \<and> S \<noteq> {}"
  shows "set_merge_fut (set_merge_fut ` \<C>) = set_merge_fut (\<Union> \<C>)"
proof -
  have lt: "Min (lowest_tp ` set_merge_fut ` \<C>) = Min (lowest_tp ` \<Union>\<C>)"
  proof -
    have "Min (lowest_tp ` set_merge_fut ` \<C>) = Min ((\<lambda>S. Min (lowest_tp ` S)) ` \<C>)"
      by (simp add: image_image set_merge_fut_def)
    also have "\<dots> = Min (\<Union> ((\<lambda>S. lowest_tp ` S) ` \<C>))"
      by (rule Min_Union_image[symmetric]) (use A S in auto)
    also have "\<dots> = Min (lowest_tp ` \<Union>\<C>)" by (simp add: image_Union)
    finally show ?thesis .
  qed
  have ht: "Max (highest_tp ` set_merge_fut ` \<C>) = Max (highest_tp ` \<Union>\<C>)"
  proof -
    have "Max (highest_tp ` set_merge_fut ` \<C>) = Max ((\<lambda>S. Max (highest_tp ` S)) ` \<C>)"
      by (simp add: image_image set_merge_fut_def)
    also have "\<dots> = Max (\<Union> ((\<lambda>S. highest_tp ` S) ` \<C>))"
      by (rule Max_Union_image[symmetric]) (use A S in auto)
    also have "\<dots> = Max (highest_tp ` \<Union>\<C>)" by (simp add: image_Union)
    finally show ?thesis .
  qed
  have sq: "Min (seq ` set_merge_fut ` \<C>) = Min (seq ` \<Union>\<C>)"
  proof -
    have "Min (seq ` set_merge_fut ` \<C>) = Min ((\<lambda>S. Min (seq ` S)) ` \<C>)"
      by (simp add: image_image set_merge_fut_def)
    also have "\<dots> = Min (\<Union> ((\<lambda>S. seq ` S) ` \<C>))"
      by (rule Min_Union_image[symmetric]) (use A S in auto)
    also have "\<dots> = Min (seq ` \<Union>\<C>)" by (simp add: image_Union)
    finally show ?thesis .
  qed
  have lo: "Min (lowest_out ` set_merge_fut ` \<C>) = Min (lowest_out ` \<Union>\<C>)"
  proof -
    have "Min (lowest_out ` set_merge_fut ` \<C>) = Min ((\<lambda>S. Min (lowest_out ` S)) ` \<C>)"
      by (simp add: image_image set_merge_fut_def)
    also have "\<dots> = Min (\<Union> ((\<lambda>S. lowest_out ` S) ` \<C>))"
      by (rule Min_Union_image[symmetric]) (use A S in auto)
    also have "\<dots> = Min (lowest_out ` \<Union>\<C>)" by (simp add: image_Union)
    finally show ?thesis .
  qed
  have ho: "Max (highest_out ` set_merge_fut ` \<C>) = Max (highest_out ` \<Union>\<C>)"
  proof -
    have "Max (highest_out ` set_merge_fut ` \<C>) = Max ((\<lambda>S. Max (highest_out ` S)) ` \<C>)"
      by (simp add: image_image set_merge_fut_def)
    also have "\<dots> = Max (\<Union> ((\<lambda>S. highest_out ` S) ` \<C>))"
      by (rule Max_Union_image[symmetric]) (use A S in auto)
    also have "\<dots> = Max (highest_out ` \<Union>\<C>)" by (simp add: image_Union)
    finally show ?thesis .
  qed
  show ?thesis by (simp only: set_merge_fut_def lt ht sq lo ho)
qed


lemma chain_merge_clusters_eq_set_merge_fut:
  assumes "\<And>S. S \<in> set Css \<Longrightarrow> finite S \<and> S \<noteq> {}"
  shows "fst (chain_merge Temporal.Future u (map set_merge_fut Css) []) = set_merge_fut (insert u (\<Union> (set Css)))"
proof -
  have "fst (chain_merge Temporal.Future u (map set_merge_fut Css) []) = set_merge_fut (set (u # map set_merge_fut Css))"
    by (rule chain_merge_eq_set_merge_fut)
  also have "\<dots> = set_merge_fut (insert u (set_merge_fut ` set Css))" by simp
  also have "\<dots> = set_merge_fut (set_merge_fut ` insert {u} (set Css))"
    by (simp add: set_merge_fut_singleton)
  also have "\<dots> = set_merge_fut (\<Union> (insert {u} (set Css)))"
    by (rule set_merge_fut_flatten) (use assms in auto)
  also have "\<dots> = set_merge_fut (insert u (\<Union> (set Css)))" by simp
  finally show ?thesis .
qed

lemma conn_convex_fut:
  assumes outord: "\<forall>i j. i < j \<longrightarrow> j < length Rs \<longrightarrow> Suc (highest_out (Rs!i)) < lowest_out (Rs!j)"
      and ford: "\<forall>x\<in>set Rs. seq x \<le> lowest_out x \<and> lowest_out x \<le> highest_out x \<and> highest_out x \<le> highest_tp x"
      and uf: "seq u \<le> lowest_out u \<and> lowest_out u \<le> highest_out u \<and> highest_out u \<le> highest_tp u"
      and ab: "a \<le> b" and bc: "b \<le> c" and cl: "c < length Rs"
      and conna: "is_connected Temporal.Future u (Rs!a) \<or> is_connected Temporal.Future (Rs!a) u"
      and connc: "is_connected Temporal.Future u (Rs!c) \<or> is_connected Temporal.Future (Rs!c) u"
  shows "is_connected Temporal.Future u (Rs!b) \<or> is_connected Temporal.Future (Rs!b) u"
proof -
  have bl: "b < length Rs" using bc cl by linarith
  have al: "a < length Rs" using ab bl by linarith
  have fa: "seq (Rs!a) \<le> lowest_out (Rs!a) \<and> lowest_out (Rs!a) \<le> highest_out (Rs!a) \<and> highest_out (Rs!a) \<le> highest_tp (Rs!a)"
    using ford al by simp
  have fb: "seq (Rs!b) \<le> lowest_out (Rs!b) \<and> lowest_out (Rs!b) \<le> highest_out (Rs!b) \<and> highest_out (Rs!b) \<le> highest_tp (Rs!b)"
    using ford bl by simp
  have fc: "seq (Rs!c) \<le> lowest_out (Rs!c) \<and> lowest_out (Rs!c) \<le> highest_out (Rs!c) \<and> highest_out (Rs!c) \<le> highest_tp (Rs!c)"
    using ford cl by simp
  have OVa: "lowest_out u \<le> highest_out (Rs!a) + 1 \<and> lowest_out (Rs!a) \<le> highest_out u + 1"
    using conna conn_iff_OV_fut[OF uf fa] by simp
  have OVc: "lowest_out u \<le> highest_out (Rs!c) + 1 \<and> lowest_out (Rs!c) \<le> highest_out u + 1"
    using connc conn_iff_OV_fut[OF uf fc] by simp
  have hoab: "highest_out (Rs!a) \<le> highest_out (Rs!b)"
  proof (cases "a = b")
    case True thus ?thesis by simp
  next
    case False hence "a < b" using ab by simp
    hence "Suc (highest_out (Rs!a)) < lowest_out (Rs!b)" using outord bl by blast
    thus ?thesis using fb by linarith
  qed
  have lobc: "lowest_out (Rs!b) \<le> lowest_out (Rs!c)"
  proof (cases "b = c")
    case True thus ?thesis by simp
  next
    case False hence "b < c" using bc by simp
    hence "Suc (highest_out (Rs!b)) < lowest_out (Rs!c)" using outord cl by blast
    thus ?thesis using fb by linarith
  qed
  have "lowest_out u \<le> highest_out (Rs!b) + 1 \<and> lowest_out (Rs!b) \<le> highest_out u + 1"
    using OVa OVc hoab lobc by linarith
  thus ?thesis using conn_iff_OV_fut[OF uf fb] by simp
qed


lemma cluster_step_merge_fut:
  assumes wfobs: "wf_obs_seq obs"
      and inv: "cl_inv_fut proj I obs ooov\<alpha> ooov\<beta> v Css"
      and uwf: "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v u"
      and ueok: "sat_endpoints_ok_fut I obs u"
      and connex: "\<exists>S\<in>set Css. is_connected Temporal.Future u (set_merge_fut S) \<or> is_connected Temporal.Future (set_merge_fut S) u"
  shows "\<exists>Css'. fst (merge_sat_into_active Temporal.Future u
                       (map (\<lambda>sa. is_connected Temporal.Future u sa \<or> is_connected Temporal.Future sa u) (map set_merge_fut Css))
                       (map set_merge_fut Css)) = map set_merge_fut Css'
              \<and> cl_inv_fut proj I obs ooov\<alpha> ooov\<beta> v Css' \<and> \<Union> (set Css') = insert u (\<Union> (set Css))"
proof -
  define gc where "gc = (\<lambda>S::Sat set. is_connected Temporal.Future u (set_merge_fut S) \<or> is_connected Temporal.Future (set_merge_fut S) u)"
  define Css_pre  where "Css_pre  = takeWhile (\<lambda>S. \<not> gc S) Css"
  define Css_mid  where "Css_mid  = takeWhile gc (dropWhile (\<lambda>S. \<not> gc S) Css)"
  define Css_post where "Css_post = dropWhile gc (dropWhile (\<lambda>S. \<not> gc S) Css)"
  define N where "N = insert u (\<Union> (set Css_mid))"
  let ?conn = "map (\<lambda>sa. is_connected Temporal.Future u sa \<or> is_connected Temporal.Future sa u) (map set_merge_fut Css)"
  have conn_eq: "?conn = map gc Css" by (simp add: gc_def comp_def)
  have CV: "\<forall>S\<in>set Css. finite S \<and> S \<noteq> {} \<and> output_convex S \<and> (\<forall>x\<in>S. wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v x \<and> sat_endpoints_ok_fut I obs x)"
    using inv by (simp add: cl_inv_fut_def)
  have uflds: "seq u \<le> lowest_out u \<and> lowest_out u \<le> highest_out u \<and> highest_out u \<le> highest_tp u" using uwf by (auto simp: wf_Sat_fut_unfold)
  (* decomposition of Css *)
  have decomp: "Css = Css_pre @ Css_mid @ Css_post"
    by (simp add: Css_pre_def Css_mid_def Css_post_def)
  have setCss: "set Css = set Css_pre \<union> set Css_mid \<union> set Css_post" by (metis decomp set_append sup_assoc)
  (* positional equalities for the merge result *)
  have prefix_eq: "map snd (takeWhile (\<lambda>(b,s). \<not>b) (zip ?conn (map set_merge_fut Css))) = map set_merge_fut Css_pre"
    unfolding conn_eq Css_pre_def by (rule map_snd_takeWhile_zip_neg)
  have mid_eq: "map snd (takeWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip ?conn (map set_merge_fut Css)))) = map set_merge_fut Css_mid"
    unfolding conn_eq Css_mid_def by (simp add: dropWhile_zip_neg map_snd_takeWhile_zip_pos)
  have post_eq: "map snd (dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip ?conn (map set_merge_fut Css)))) = map set_merge_fut Css_post"
    unfolding conn_eq Css_post_def by (simp add: dropWhile_zip_neg map_snd_dropWhile_zip_pos)
  (* mid is non-empty and all connected; cc = set_merge_fut N *)
  have mid_conn: "\<forall>S\<in>set Css_mid. gc S" 
    by (auto simp add: Css_mid_def) (metis set_takeWhileD)
  have mid_sub: "set Css_mid \<subseteq> set Css" using decomp by (metis Un_iff set_append subsetI)
  have post_sub: "set Css_post \<subseteq> set Css" using decomp by (metis Un_iff set_append subsetI)
  have pre_sub: "set Css_pre \<subseteq> set Css" using decomp by (metis Un_iff set_append subsetI)
  have mid_ne: "Css_mid \<noteq> []"
  proof -
    have ex: "\<exists>S\<in>set Css. gc S" using connex by (auto simp: gc_def)
    hence dwne: "dropWhile (\<lambda>S. \<not> gc S) Css \<noteq> []" by (auto)
    obtain D Ds where DD: "dropWhile (\<lambda>S. \<not> gc S) Css = D # Ds"
      using dwne by (cases "dropWhile (\<lambda>S. \<not> gc S) Css") auto
    have gcD: "gc D" using hd_dropWhile[of "\<lambda>S. \<not> gc S" Css] dwne DD by simp
    show ?thesis unfolding Css_mid_def DD using gcD by simp
  qed
  have midprop: "\<forall>S\<in>set Css_mid. finite S \<and> S \<noteq> {} \<and> output_convex S \<and> (\<forall>x\<in>S. wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v x \<and> sat_endpoints_ok_fut I obs x)"
    using CV mid_sub by blast
  have uconn_mid: "\<forall>S\<in>set Css_mid. is_connected Temporal.Future u (set_merge_fut S) \<or> is_connected Temporal.Future (set_merge_fut S) u"
    using mid_conn by (simp add: gc_def)
  have Nprops: "finite N \<and> N \<noteq> {} \<and> output_convex N \<and> (\<forall>x\<in>N. wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v x \<and> sat_endpoints_ok_fut I obs x)"
    unfolding N_def using merge_new_cluster_props_fut[OF mid_ne midprop uwf ueok uconn_mid] .
  have ccN: "fst (chain_merge Temporal.Future u (map set_merge_fut Css_mid) []) = set_merge_fut N"
    unfolding N_def using chain_merge_clusters_eq_set_merge_fut[where u=u and Css=Css_mid] midprop by blast
  (* the merge result equals map set_merge_fut (Css_pre @ [N] @ Css_post) *)
  have meq0: "fst (merge_sat_into_active Temporal.Future u ?conn (map set_merge_fut Css))
              = map snd (takeWhile (\<lambda>(b,s). \<not>b) (zip ?conn (map set_merge_fut Css)))
                @ [fst (chain_merge Temporal.Future u (map snd (takeWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip ?conn (map set_merge_fut Css))))) [])]
                @ map snd (dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip ?conn (map set_merge_fut Css))))"
    by (simp del: map_map add: merge_sat_into_active_def Let_def split: prod.split)
  have meq: "fst (merge_sat_into_active Temporal.Future u ?conn (map set_merge_fut Css))
             = map set_merge_fut Css_pre @ [set_merge_fut N] @ map set_merge_fut Css_post"
    by (simp only: meq0 prefix_eq mid_eq post_eq ccN)
  define Css' where "Css' = Css_pre @ [N] @ Css_post"
  have mapeq: "fst (merge_sat_into_active Temporal.Future u ?conn (map set_merge_fut Css)) = map set_merge_fut Css'"
    using meq by (simp add: Css'_def)
  (* partition *)
  have partition: "\<Union> (set Css') = insert u (\<Union> (set Css))"
    using setCss by (auto simp: Css'_def N_def)
  (* === cl_inv_fut Css' === *)
  (* cluster validity *)
  have clV: "\<forall>S\<in>set Css'. finite S \<and> S \<noteq> {} \<and> output_convex S \<and> (\<forall>x\<in>S. wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v x \<and> sat_endpoints_ok_fut I obs x)"
    using CV Nprops pre_sub post_sub by (auto simp: Css'_def)
  (* field bounds for set_merge_futs (for conn_convex / cluster_outbelow etc.) *)
  have ford_R: "\<forall>x\<in>set (map set_merge_fut Css). seq x \<le> lowest_out x \<and> lowest_out x \<le> highest_out x \<and> highest_out x \<le> highest_tp x"
  proof
    fix x assume "x\<in>set (map set_merge_fut Css)"
    then obtain S where S: "S\<in>set Css" and xS: "x = set_merge_fut S" by auto
    have "finite S" "S\<noteq>{}" "\<forall>e\<in>S. seq e \<le> lowest_out e \<and> lowest_out e \<le> highest_out e \<and> highest_out e \<le> highest_tp e"
      using CV S by (auto simp: wf_Sat_fut_unfold)
    thus "seq x \<le> lowest_out x \<and> lowest_out x \<le> highest_out x \<and> highest_out x \<le> highest_tp x"
      using xS set_merge_field_bounds_fut by blast
  qed
  (* conn-convexity over Css (so post is all \<not>gc) *)
  have convex: "\<And>a b c. a \<le> b \<Longrightarrow> b \<le> c \<Longrightarrow> c < length Css \<Longrightarrow> gc (Css!a) \<Longrightarrow> gc (Css!c) \<Longrightarrow> gc (Css!b)"
  proof -
    fix a b c assume ab: "a\<le>b" and bc: "b\<le>c" and cl: "c<length Css" and ga: "gc (Css!a)" and gcc: "gc (Css!c)"
    have outo: "\<forall>i j. i<j \<longrightarrow> j<length (map set_merge_fut Css) \<longrightarrow> Suc (highest_out (map set_merge_fut Css!i)) < lowest_out (map set_merge_fut Css!j)"
      using cl_inv_imp_out_gap_fut[OF inv] by blast
    have "is_connected Temporal.Future u (map set_merge_fut Css!b) \<or> is_connected Temporal.Future (map set_merge_fut Css!b) u"
    proof (rule conn_convex_fut[where Rs="map set_merge_fut Css" and u=u and a=a and b=b and c=c])
      show "\<forall>i j. i<j \<longrightarrow> j<length (map set_merge_fut Css) \<longrightarrow> Suc (highest_out (map set_merge_fut Css!i)) < lowest_out (map set_merge_fut Css!j)" by (rule outo)
      show "\<forall>x\<in>set (map set_merge_fut Css). seq x \<le> lowest_out x \<and> lowest_out x \<le> highest_out x \<and> highest_out x \<le> highest_tp x" by (rule ford_R)
      show "seq u \<le> lowest_out u \<and> lowest_out u \<le> highest_out u \<and> highest_out u \<le> highest_tp u" by (rule uflds)
      show "a \<le> b" by (rule ab)
      show "b \<le> c" by (rule bc)
      show "c < length (map set_merge_fut Css)" using cl by simp
      show "is_connected Temporal.Future u (map set_merge_fut Css!a) \<or> is_connected Temporal.Future (map set_merge_fut Css!a) u"
        using ga cl ab bc by (simp add: gc_def)
      show "is_connected Temporal.Future u (map set_merge_fut Css!c) \<or> is_connected Temporal.Future (map set_merge_fut Css!c) u"
        using gcc cl by (simp add: gc_def)
    qed
    thus "gc (Css!b)" using cl ab bc by (simp add: gc_def)
  qed
  have post_noconn: "\<forall>S\<in>set Css_post. \<not> gc S"
    using dropWhile_post_neg[where P=gc and xs=Css, OF convex] 
    unfolding Css_post_def by fast
  (* pre/post are \<not>gc *)
  have pre_noconn: "\<forall>S\<in>set Css_pre. \<not> gc S"
  proof
    fix S assume a: "S \<in> set Css_pre"
    have "S \<in> set (takeWhile (\<lambda>S. \<not> gc S) Css)" using a by (simp add: Css_pre_def)
    from set_takeWhileD[OF this] show "\<not> gc S" by simp
  qed
  show ?thesis
  proof (intro exI conjI)
    show "fst (merge_sat_into_active Temporal.Future u ?conn (map set_merge_fut Css)) = map set_merge_fut Css'" by (rule mapeq)
    show "\<Union> (set Css') = insert u (\<Union> (set Css))" by (rule partition)
    show "cl_inv_fut proj I obs ooov\<alpha> ooov\<beta> v Css'"
    proof -
      let ?tp = "\<lambda>S T. Max (highest_tp`S) < Min (lowest_tp`T)"
      let ?ou = "\<lambda>S T. Suc (Max (highest_out`S)) < Min (lowest_out`T)"
      (* cluster output lo \<le> ho *)
      have cl_oo: "\<And>S. S \<in> set Css \<Longrightarrow> Min (lowest_out`S) \<le> Max (highest_out`S)"
      proof -
        fix S assume S: "S \<in> set Css"
        have fin: "finite S" and ne: "S \<noteq> {}" and lh: "\<forall>e\<in>S. lowest_out e \<le> highest_out e"
          using CV S by (auto simp: wf_Sat_fut_unfold)
        obtain e where e: "e \<in> S" using ne by blast
        have "Min (lowest_out`S) \<le> lowest_out e" using e fin by simp
        also have "\<dots> \<le> highest_out e" using lh e by simp
        also have "\<dots> \<le> Max (highest_out`S)" using e fin by simp
        finally show "Min (lowest_out`S) \<le> Max (highest_out`S)" .
      qed
      (* full output and tp orders on Css *)
      have outQ: "sorted_wrt ?ou Css" by (rule cl_inv_imp_clsorted_out_fut[OF inv])
      have tpR: "sorted_wrt ?tp Css" by (rule cl_inv_imp_clsorted_tp_fut[OF inv])
      (* gc characterization via output overlap *)
      have gc_iff: "\<And>S. S \<in> set Css \<Longrightarrow> gc S = (lowest_out u \<le> Max (highest_out`S) + 1 \<and> Min (lowest_out`S) \<le> highest_out u + 1)"
      proof -
        fix S assume S: "S \<in> set Css"
        have sf: "seq (set_merge_fut S) \<le> lowest_out (set_merge_fut S) \<and> lowest_out (set_merge_fut S) \<le> highest_out (set_merge_fut S) \<and> highest_out (set_merge_fut S) \<le> highest_tp (set_merge_fut S)"
          using ford_R S by auto
        have "gc S = (is_connected Temporal.Future u (set_merge_fut S) \<or> is_connected Temporal.Future (set_merge_fut S) u)"
          by (simp add: gc_def)
        also have "\<dots> = (lowest_out u \<le> highest_out (set_merge_fut S) + 1 \<and> lowest_out (set_merge_fut S) \<le> highest_out u + 1)"
          by (rule conn_iff_OV_fut[OF uflds sf])
        also have "\<dots> = (lowest_out u \<le> Max (highest_out`S) + 1 \<and> Min (lowest_out`S) \<le> highest_out u + 1)"
          by (simp add: set_merge_fut_sel)
        finally show "gc S = (lowest_out u \<le> Max (highest_out`S) + 1 \<and> Min (lowest_out`S) \<le> highest_out u + 1)" .
      qed
      (* append-derived order facts *)
      have tpR_pre: "sorted_wrt ?tp Css_pre"
        and tpR_midpost: "sorted_wrt ?tp (Css_mid @ Css_post)"
        and tpR_pre_rest: "\<forall>x\<in>set Css_pre. \<forall>z\<in>set (Css_mid @ Css_post). ?tp x z"
        using tpR[unfolded decomp] by (auto simp: sorted_wrt_append)
      from tpR_midpost have tpR_post: "sorted_wrt ?tp Css_post"
        and tpR_mid_post: "\<forall>x\<in>set Css_mid. \<forall>y\<in>set Css_post. ?tp x y"
        by (auto simp: sorted_wrt_append)
      have tpR_pre_mid: "\<forall>x\<in>set Css_pre. \<forall>z\<in>set Css_mid. ?tp x z" using tpR_pre_rest by auto
      have tpR_pre_post: "\<forall>x\<in>set Css_pre. \<forall>y\<in>set Css_post. ?tp x y" using tpR_pre_rest by auto
      have outQ_pre: "sorted_wrt ?ou Css_pre"
        and outQ_midpost: "sorted_wrt ?ou (Css_mid @ Css_post)"
        and outQ_pre_rest: "\<forall>x\<in>set Css_pre. \<forall>z\<in>set (Css_mid @ Css_post). ?ou x z"
        using outQ[unfolded decomp] by (auto simp: sorted_wrt_append)
      from outQ_midpost have outQ_post: "sorted_wrt ?ou Css_post"
        and outQ_mid_post: "\<forall>x\<in>set Css_mid. \<forall>y\<in>set Css_post. ?ou x y"
        by (auto simp: sorted_wrt_append)
      have outQ_pre_mid: "\<forall>x\<in>set Css_pre. \<forall>z\<in>set Css_mid. ?ou x z" using outQ_pre_rest by auto
      have outQ_pre_post: "\<forall>x\<in>set Css_pre. \<forall>y\<in>set Css_post. ?ou x y" using outQ_pre_rest by auto
      (* a witness mid cluster, connected to u *)
      obtain T0 where T0: "T0 \<in> set Css_mid" using mid_ne by (cases Css_mid) auto
      have T0Css: "T0 \<in> set Css" using T0 mid_sub by auto
      have gcT0: "lowest_out u \<le> Max (highest_out`T0) + 1 \<and> Min (lowest_out`T0) \<le> highest_out u + 1"
        using mid_conn T0 gc_iff[OF T0Css] by auto
      (* pre clusters strictly output-below u *)
      have pre_below: "\<And>x. x \<in> set Css_pre \<Longrightarrow> Suc (Max (highest_out`x)) < lowest_out u"
      proof -
        fix x assume xin: "x \<in> set Css_pre"
        have xCss: "x \<in> set Css" using xin pre_sub by auto
        have ng: "\<not> gc x" using pre_noconn xin by auto
        have xT0: "Suc (Max (highest_out`x)) < Min (lowest_out`T0)" using outQ_pre_mid xin T0 by auto
        have xoo: "Min (lowest_out`x) \<le> Max (highest_out`x)" using cl_oo xCss by simp
        from ng gc_iff[OF xCss]
        have "\<not> (lowest_out u \<le> Max (highest_out`x) + 1 \<and> Min (lowest_out`x) \<le> highest_out u + 1)" by simp
        hence "Max (highest_out`x) + 1 < lowest_out u \<or> highest_out u + 1 < Min (lowest_out`x)" by auto
        thus "Suc (Max (highest_out`x)) < lowest_out u"
        proof
          assume "Max (highest_out`x) + 1 < lowest_out u" thus ?thesis by linarith
        next
          assume "highest_out u + 1 < Min (lowest_out`x)"
          thus ?thesis using xT0 xoo gcT0 by linarith
        qed
      qed
      (* post clusters strictly output-above u *)
      have post_above: "\<And>y. y \<in> set Css_post \<Longrightarrow> Suc (highest_out u) < Min (lowest_out`y)"
      proof -
        fix y assume yin: "y \<in> set Css_post"
        have yCss: "y \<in> set Css" using yin post_sub by auto
        have ng: "\<not> gc y" using post_noconn yin by auto
        have T0y: "Suc (Max (highest_out`T0)) < Min (lowest_out`y)" using outQ_mid_post T0 yin by auto
        have yoo: "Min (lowest_out`y) \<le> Max (highest_out`y)" using cl_oo yCss by simp
        from ng gc_iff[OF yCss]
        have "\<not> (lowest_out u \<le> Max (highest_out`y) + 1 \<and> Min (lowest_out`y) \<le> highest_out u + 1)" by simp
        hence "Max (highest_out`y) + 1 < lowest_out u \<or> highest_out u + 1 < Min (lowest_out`y)" by auto
        thus "Suc (highest_out u) < Min (lowest_out`y)"
        proof
          assume "Max (highest_out`y) + 1 < lowest_out u"
          thus ?thesis using T0y yoo gcT0 by linarith
        next
          assume "highest_out u + 1 < Min (lowest_out`y)" thus ?thesis by linarith
        qed
      qed
      (* N membership and finiteness *)
      have Nmem: "\<And>z. z \<in> N \<Longrightarrow> z = u \<or> (\<exists>S\<in>set Css_mid. z \<in> S)" by (auto simp: N_def)
      have finN: "finite N" and neN: "N \<noteq> {}" using Nprops by auto
      (* tp before u for pre, after u for post *)
      have pre_tp_u: "\<And>x. x \<in> set Css_pre \<Longrightarrow> Max (highest_tp`x) < lowest_tp u"
      proof -
        fix x assume xin: "x \<in> set Css_pre"
        have xCss: "x \<in> set Css" using xin pre_sub by auto
        have Swf: "\<forall>e\<in>x. wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v e \<and> sat_endpoints_ok_fut I obs e" using CV xCss by auto
        have fin: "finite x" and ne: "x \<noteq> {}" using CV xCss by auto
        have below: "Max (highest_out`x) < lowest_out u" using pre_below[OF xin] by linarith
        have td: "\<forall>e\<in>x. highest_tp e < lowest_tp u \<or> highest_tp u < lowest_tp e"
        proof (rule noconn_imp_tpdisj_E_fut[OF uwf ueok fin ne Swf _ wfobs])
          show "\<not> is_connected Temporal.Future u (set_merge_fut x) \<and> \<not> is_connected Temporal.Future (set_merge_fut x) u"
            using pre_noconn xin by (auto simp: gc_def)
        qed
        show "Max (highest_tp`x) < lowest_tp u"
          by (rule cluster_outbelow_imp_tpbefore_fut[OF wfobs Swf uwf ueok below fin ne td])
      qed
      have post_tp_u: "\<And>y. y \<in> set Css_post \<Longrightarrow> highest_tp u < Min (lowest_tp`y)"
      proof -
        fix y assume yin: "y \<in> set Css_post"
        have yCss: "y \<in> set Css" using yin post_sub by auto
        have Swf: "\<forall>e\<in>y. wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v e \<and> sat_endpoints_ok_fut I obs e" using CV yCss by auto
        have fin: "finite y" and ne: "y \<noteq> {}" using CV yCss by auto
        have above: "highest_out u < Min (lowest_out`y)" using post_above[OF yin] by linarith
        have td: "\<forall>e\<in>y. highest_tp e < lowest_tp u \<or> highest_tp u < lowest_tp e"
        proof (rule noconn_imp_tpdisj_E_fut[OF uwf ueok fin ne Swf _ wfobs])
          show "\<not> is_connected Temporal.Future u (set_merge_fut y) \<and> \<not> is_connected Temporal.Future (set_merge_fut y) u"
            using post_noconn yin by (auto simp: gc_def)
        qed
        show "highest_tp u < Min (lowest_tp`y)"
          by (rule cluster_outabove_imp_tpafter_fut[OF wfobs Swf uwf ueok above fin ne td])
      qed
      (* cross facts F1,F2,G1,G2 *)
      have F1: "\<forall>x\<in>set Css_pre. Max (highest_tp`x) < Min (lowest_tp`N)"
      proof
        fix x assume xin: "x \<in> set Css_pre"
        have inner: "\<forall>z\<in>N. Max (highest_tp`x) < lowest_tp z"
        proof
          fix z assume z: "z \<in> N"
          from Nmem[OF z] show "Max (highest_tp`x) < lowest_tp z"
          proof
            assume "z = u" thus ?thesis using pre_tp_u[OF xin] by simp
          next
            assume "\<exists>S\<in>set Css_mid. z \<in> S"
            then obtain S where S: "S \<in> set Css_mid" and zS: "z \<in> S" by blast
            have finS: "finite S" using midprop S by auto
            have "Max (highest_tp`x) < Min (lowest_tp`S)" using tpR_pre_mid xin S by auto
            also have "\<dots> \<le> lowest_tp z" using zS finS by simp
            finally show ?thesis .
          qed
        qed
        obtain z0 where z0: "z0 \<in> N" and z0min: "Min (lowest_tp`N) = lowest_tp z0"
          using finN neN by (metis (mono_tags) Min_in finite_imageI imageE image_is_empty)
        show "Max (highest_tp`x) < Min (lowest_tp`N)" using inner z0 z0min by auto
      qed
      have F2: "\<forall>y\<in>set Css_post. Max (highest_tp`N) < Min (lowest_tp`y)"
      proof
        fix y assume yin: "y \<in> set Css_post"
        have inner: "\<forall>z\<in>N. highest_tp z < Min (lowest_tp`y)"
        proof
          fix z assume z: "z \<in> N"
          from Nmem[OF z] show "highest_tp z < Min (lowest_tp`y)"
          proof
            assume "z = u" thus ?thesis using post_tp_u[OF yin] by simp
          next
            assume "\<exists>S\<in>set Css_mid. z \<in> S"
            then obtain S where S: "S \<in> set Css_mid" and zS: "z \<in> S" by blast
            have finS: "finite S" using midprop S by auto
            have "highest_tp z \<le> Max (highest_tp`S)" using zS finS by simp
            also have "\<dots> < Min (lowest_tp`y)" using tpR_mid_post S yin by auto
            finally show ?thesis .
          qed
        qed
        obtain z0 where z0: "z0 \<in> N" and z0max: "Max (highest_tp`N) = highest_tp z0"
          using finN neN by (metis (mono_tags) Max_in finite_imageI imageE image_is_empty)
        show "Max (highest_tp`N) < Min (lowest_tp`y)" using inner z0 z0max by auto
      qed
      have G1: "\<forall>x\<in>set Css_pre. Suc (Max (highest_out`x)) < Min (lowest_out`N)"
      proof
        fix x assume xin: "x \<in> set Css_pre"
        have inner: "\<forall>z\<in>N. Suc (Max (highest_out`x)) < lowest_out z"
        proof
          fix z assume z: "z \<in> N"
          from Nmem[OF z] show "Suc (Max (highest_out`x)) < lowest_out z"
          proof
            assume "z = u" thus ?thesis using pre_below[OF xin] by simp
          next
            assume "\<exists>S\<in>set Css_mid. z \<in> S"
            then obtain S where S: "S \<in> set Css_mid" and zS: "z \<in> S" by blast
            have finS: "finite S" using midprop S by auto
            have "Suc (Max (highest_out`x)) < Min (lowest_out`S)" using outQ_pre_mid xin S by auto
            also have "\<dots> \<le> lowest_out z" using zS finS by simp
            finally show ?thesis .
          qed
        qed
        obtain z0 where z0: "z0 \<in> N" and z0min: "Min (lowest_out`N) = lowest_out z0"
          using finN neN by (metis (mono_tags) Min_in finite_imageI imageE image_is_empty)
        show "Suc (Max (highest_out`x)) < Min (lowest_out`N)" using inner z0 z0min by auto
      qed
      have G2: "\<forall>y\<in>set Css_post. Suc (Max (highest_out`N)) < Min (lowest_out`y)"
      proof
        fix y assume yin: "y \<in> set Css_post"
        have inner: "\<forall>z\<in>N. Suc (highest_out z) < Min (lowest_out`y)"
        proof
          fix z assume z: "z \<in> N"
          from Nmem[OF z] show "Suc (highest_out z) < Min (lowest_out`y)"
          proof
            assume "z = u" thus ?thesis using post_above[OF yin] by simp
          next
            assume "\<exists>S\<in>set Css_mid. z \<in> S"
            then obtain S where S: "S \<in> set Css_mid" and zS: "z \<in> S" by blast
            have finS: "finite S" using midprop S by auto
            have "highest_out z \<le> Max (highest_out`S)" using zS finS by simp
            hence "Suc (highest_out z) \<le> Suc (Max (highest_out`S))" by simp
            also have "\<dots> < Min (lowest_out`y)" using outQ_mid_post S yin by auto
            finally show ?thesis .
          qed
        qed
        obtain z0 where z0: "z0 \<in> N" and z0max: "Max (highest_out`N) = highest_out z0"
          using finN neN by (metis (mono_tags) Max_in finite_imageI imageE image_is_empty)
        show "Suc (Max (highest_out`N)) < Min (lowest_out`y)" using inner z0 z0max by auto
      qed
      (* assemble tp-sorted and out-sorted on Css' *)
      have tp_sorted: "sorted_wrt ?tp Css'"
        unfolding Css'_def
        using tpR_pre tpR_post F1 F2 tpR_pre_post by (auto simp: sorted_wrt_append)
      have out_sorted: "sorted_wrt ?ou Css'"
        unfolding Css'_def
        using outQ_pre outQ_post G1 G2 outQ_pre_post by (auto simp: sorted_wrt_append)
      (* conclude cl_inv_fut *)
      show "cl_inv_fut proj I obs ooov\<alpha> ooov\<beta> v Css'"
        unfolding cl_inv_fut_def
      proof (intro conjI)
        show "\<forall>S\<in>set Css'. finite S \<and> S \<noteq> {} \<and> output_convex S \<and> (\<forall>x\<in>S. wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v x \<and> sat_endpoints_ok_fut I obs x)"
          by (rule clV)
        show "\<forall>i j. i < j \<longrightarrow> j < length Css' \<longrightarrow> Max (highest_tp`(Css'!i)) < Min (lowest_tp`(Css'!j))"
          using tp_sorted[unfolded sorted_wrt_iff_nth_less] by blast
        show "\<forall>i. Suc i < length Css' \<longrightarrow> Suc (Max (highest_out`(Css'!i))) < Min (lowest_out`(Css'!(Suc i)))"
          using out_sorted[unfolded sorted_wrt_iff_nth_less] by blast
      qed
    qed
  qed
qed



lemma insert_into_active_inner_cluster_fut:
  assumes wfobs: "wf_obs_seq obs"
      and inv: "cl_inv_fut proj I obs ooov\<alpha> ooov\<beta> v Css"
      and uwf: "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v u"
      and ueok: "sat_endpoints_ok_fut I obs u"
  shows "\<exists>Css'. fst (insert_into_active_inner Temporal.Future (map set_merge_fut Css) u init_f) = map set_merge_fut Css'
              \<and> cl_inv_fut proj I obs ooov\<alpha> ooov\<beta> v Css' \<and> \<Union> (set Css') = insert u (\<Union> (set Css))"
proof -
  let ?conn = "map (\<lambda>sa. is_connected Temporal.Future u sa \<or> is_connected Temporal.Future sa u) (map set_merge_fut Css)"
  show ?thesis
  proof (cases "list_all Not ?conn")
    case True
    have noconn: "\<forall>S\<in>set Css. \<not> is_connected Temporal.Future u (set_merge_fut S) \<and> \<not> is_connected Temporal.Future (set_merge_fut S) u"
      using True by (auto simp: list_all_iff)
    have CV: "\<forall>S\<in>set Css. finite S \<and> S \<noteq> {} \<and> output_convex S \<and> (\<forall>x\<in>S. wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v x \<and> sat_endpoints_ok_fut I obs x)"
      using inv by (simp add: cl_inv_fut_def)
    have tpdisj: "\<forall>S\<in>set Css. \<forall>e\<in>S. highest_tp e < lowest_tp u \<or> highest_tp u < lowest_tp e"
    proof (rule ballI)
      fix S assume S: "S \<in> set Css"
      have finS: "finite S" and neS: "S \<noteq> {}"
        and xwfS: "\<forall>e\<in>S. wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v e \<and> sat_endpoints_ok_fut I obs e"
        using CV S by auto
      have ncS: "\<not> is_connected Temporal.Future u (set_merge_fut S) \<and> \<not> is_connected Temporal.Future (set_merge_fut S) u"
        using noconn S by auto
      show "\<forall>e\<in>S. highest_tp e < lowest_tp u \<or> highest_tp u < lowest_tp e"
        by (rule noconn_imp_tpdisj_E_fut[OF uwf ueok finS neS xwfS ncS wfobs])
    qed
    obtain Css' where Cs': "sort_key highest_tp (map set_merge_fut Css @ [u]) = map set_merge_fut Css'"
      and clinv: "cl_inv_fut proj I obs ooov\<alpha> ooov\<beta> v Css'" and un: "\<Union> (set Css') = insert u (\<Union> (set Css))"
      using cluster_step_noconn_fut[OF wfobs inv uwf ueok tpdisj noconn] by blast
    have "fst (insert_into_active_inner Temporal.Future (map set_merge_fut Css) u init_f) = sort_key highest_tp (map set_merge_fut Css @ [u])"
      using True by (simp add: insert_into_active_inner_def Let_def del: map_map)
    hence "fst (insert_into_active_inner Temporal.Future (map set_merge_fut Css) u init_f) = map set_merge_fut Css'" using Cs' by simp
    thus ?thesis using clinv un by blast
  next
    case False
    have connex: "\<exists>S\<in>set Css. is_connected Temporal.Future u (set_merge_fut S) \<or> is_connected Temporal.Future (set_merge_fut S) u"
      using False by (auto simp: list_all_iff)
    obtain Css' where Cs': "fst (merge_sat_into_active Temporal.Future u ?conn (map set_merge_fut Css)) = map set_merge_fut Css'"
      and clinv: "cl_inv_fut proj I obs ooov\<alpha> ooov\<beta> v Css'" and un: "\<Union> (set Css') = insert u (\<Union> (set Css))"
      using cluster_step_merge_fut[OF wfobs inv uwf ueok connex] by blast
    have "fst (insert_into_active_inner Temporal.Future (map set_merge_fut Css) u init_f) = fst (merge_sat_into_active Temporal.Future u ?conn (map set_merge_fut Css))"
      using False by (simp add: insert_into_active_inner_def Let_def del: map_map)
    hence "fst (insert_into_active_inner Temporal.Future (map set_merge_fut Css) u init_f) = map set_merge_fut Css'" using Cs' by simp
    thus ?thesis using clinv un by blast
  qed
qed


lemma cluster_fold_fut:
  assumes wfobs: "wf_obs_seq obs"
  shows "cl_inv_fut proj I obs ooov\<alpha> ooov\<beta> v Css \<Longrightarrow>
         (\<forall>x\<in>set updates. wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v x \<and> sat_endpoints_ok_fut I obs x) \<Longrightarrow>
         \<exists>Css'. foldl (\<lambda>A x. fst (insert_into_active_inner Temporal.Future A x False)) (map set_merge_fut Css) updates = map set_merge_fut Css'
              \<and> cl_inv_fut proj I obs ooov\<alpha> ooov\<beta> v Css' \<and> \<Union> (set Css') = \<Union> (set Css) \<union> set updates"
proof (induction updates arbitrary: Css)
  case Nil
  show ?case using Nil.prems(1) by auto
next
  case (Cons x xs)
  have wfx: "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v x" and eokx: "sat_endpoints_ok_fut I obs x"
    using Cons.prems(2) by auto
  obtain Css1 where C1eq: "fst (insert_into_active_inner Temporal.Future (map set_merge_fut Css) x False) = map set_merge_fut Css1"
    and inv1: "cl_inv_fut proj I obs ooov\<alpha> ooov\<beta> v Css1" and un1: "\<Union> (set Css1) = insert x (\<Union> (set Css))"
    using insert_into_active_inner_cluster_fut[where init_f=False, OF wfobs Cons.prems(1) wfx eokx] by blast
  have m2: "\<forall>y\<in>set xs. wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v y \<and> sat_endpoints_ok_fut I obs y"
    using Cons.prems(2) by auto
  obtain Css' where F: "foldl (\<lambda>A x. fst (insert_into_active_inner Temporal.Future A x False)) (map set_merge_fut Css1) xs = map set_merge_fut Css'"
    and inv': "cl_inv_fut proj I obs ooov\<alpha> ooov\<beta> v Css'" and un': "\<Union> (set Css') = \<Union> (set Css1) \<union> set xs"
    using Cons.IH[OF inv1 m2] by blast
  have eqf: "foldl (\<lambda>A x. fst (insert_into_active_inner Temporal.Future A x False)) (map set_merge_fut Css) (x # xs) = map set_merge_fut Css'"
    using F by (simp add: C1eq)
  have "\<Union> (set Css') = \<Union> (set Css) \<union> set (x # xs)" using un' un1 by auto
  thus ?case using eqf inv' by blast
qed


lemma fold_preserves_active_wf_fut:
  assumes wfobs: "wf_obs_seq obs"
      and kc1: "\<forall>a\<in>set kept. wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v a"
      and kc2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) kept"
      and kc4: "\<not> overlap kept Temporal.Future"
      and kc6: "\<forall>a\<in>set kept. sat_endpoints_ok_fut I obs a"
      and uwf: "\<forall>x\<in>set updates. wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v x \<and> sat_endpoints_ok_fut I obs x"
      and nopart: "\<forall>a\<in>set kept \<union> set updates. \<forall>b\<in>set kept \<union> set updates.
                     highest_tp a < lowest_tp b \<or> highest_tp b < lowest_tp a
                   \<or> (lowest_tp a \<le> lowest_tp b \<and> highest_tp b \<le> highest_tp a)
                   \<or> (lowest_tp b \<le> lowest_tp a \<and> highest_tp a \<le> highest_tp b)"
      and cover: "\<And>Css'. cl_inv_fut proj I obs ooov\<alpha> ooov\<beta> v Css' \<Longrightarrow> \<Union> (set Css') = set kept \<union> set updates \<Longrightarrow>
                    (\<forall>S\<in>set Css'. \<forall>j q. Min (lowest_tp ` S) \<le> j \<longrightarrow> j \<le> Max (highest_tp ` S) \<longrightarrow> (v,q,j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta>
                        \<longrightarrow> tp_qualifies I obs q j \<longrightarrow> (\<exists>e\<in>S. lowest_tp e \<le> j \<and> j \<le> highest_tp e))"
  shows "(\<forall>s\<in>set (fst (apply_updates_list Temporal.Future kept updates [])). wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v s)
       \<and> sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (fst (apply_updates_list Temporal.Future kept updates []))
       \<and> \<not> overlap (fst (apply_updates_list Temporal.Future kept updates [])) Temporal.Future
       \<and> (\<forall>s\<in>set (fst (apply_updates_list Temporal.Future kept updates [])). sat_endpoints_ok_fut I obs s)"
proof -
  have inv0: "cl_inv_fut proj I obs ooov\<alpha> ooov\<beta> v (map (\<lambda>a. {a}) kept)"
    by (rule cl_inv_singletons_fut[OF wfobs kc1 kc2 kc4 kc6])
  obtain Css' where F: "foldl (\<lambda>A x. fst (insert_into_active_inner Temporal.Future A x False)) (map set_merge_fut (map (\<lambda>a. {a}) kept)) updates = map set_merge_fut Css'"
    and inv': "cl_inv_fut proj I obs ooov\<alpha> ooov\<beta> v Css'" and un': "\<Union> (set Css') = \<Union> (set (map (\<lambda>a. {a}) kept)) \<union> set updates"
    using cluster_fold_fut[OF wfobs inv0 uwf] by blast
  have msingle: "map set_merge_fut (map (\<lambda>a. {a}) kept) = kept" by (simp add: set_merge_fut_singleton comp_def)
  have un'': "\<Union> (set Css') = set kept \<union> set updates" using un' by auto
  have npp: "\<forall>a\<in>\<Union> (set Css'). \<forall>b\<in>\<Union> (set Css').
              highest_tp a < lowest_tp b \<or> highest_tp b < lowest_tp a
            \<or> (lowest_tp a \<le> lowest_tp b \<and> highest_tp b \<le> highest_tp a)
            \<or> (lowest_tp b \<le> lowest_tp a \<and> highest_tp a \<le> highest_tp b)"
    using nopart un'' by simp
  have cov': "\<forall>S\<in>set Css'. \<forall>j q. Min (lowest_tp ` S) \<le> j \<longrightarrow> j \<le> Max (highest_tp ` S) \<longrightarrow> (v,q,j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta>
                  \<longrightarrow> tp_qualifies I obs q j \<longrightarrow> (\<exists>e\<in>S. lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
    by (rule cover[OF inv' un''])
  have endpt: "(\<forall>s\<in>set (map set_merge_fut Css'). wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v s)
       \<and> sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (map set_merge_fut Css')
       \<and> \<not> overlap (map set_merge_fut Css') Temporal.Future
       \<and> (\<forall>s\<in>set (map set_merge_fut Css'). sat_endpoints_ok_fut I obs s)"
    by (rule cl_inv_endpoint_active_wf_gen_fut[OF wfobs inv' npp cov'])
  have bridge: "fst (apply_updates_list Temporal.Future kept updates []) = map set_merge_fut Css'"
    using F msingle by (simp add: apply_updates_list_fst)
  show ?thesis using endpt bridge by simp
qed

lemma insert_into_active_inner_covers_fut:
  assumes ein: "e \<in> insert new (set A)"
      and jin: "j \<in> {lowest_tp e .. highest_tp e}"
  shows "\<exists>e'\<in>set (fst (insert_into_active_inner Temporal.Future A new f)). j \<in> {lowest_tp e' .. highest_tp e'}"
proof -
  let ?conn = "map (\<lambda>sa. is_connected Temporal.Future new sa \<or> is_connected Temporal.Future sa new) A"
  show ?thesis
  proof (cases "list_all Not ?conn")
    case True
    hence eq: "fst (insert_into_active_inner Temporal.Future A new f) = sort_key highest_tp (A @ [new])"
      by (simp add: insert_into_active_inner_def Let_def)
    have "e \<in> set (fst (insert_into_active_inner Temporal.Future A new f))" using ein eq by auto
    thus ?thesis using jin by blast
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
    have cc_lt: "lowest_tp ?cc = fold min (map lowest_tp ?mid) (lowest_tp new)" by (rule chain_merge_lowest_tp_fut)
    have cc_ht: "highest_tp ?cc = fold max (map highest_tp ?mid) (highest_tp new)" by (rule chain_merge_highest_tp_fut)
    have cc_in: "?cc \<in> set (fst (insert_into_active_inner Temporal.Future A new f))" using meq by simp
    have cc_cov_new: "{lowest_tp new .. highest_tp new} \<subseteq> {lowest_tp ?cc .. highest_tp ?cc}"
    proof -
      have "lowest_tp ?cc \<le> lowest_tp new"
        using cc_lt fold_min_le_base[of "map lowest_tp ?mid" "lowest_tp new"] by simp
      moreover have "highest_tp new \<le> highest_tp ?cc"
        using cc_ht fold_max_ge_base[of "highest_tp new" "map highest_tp ?mid"] by simp
      ultimately show ?thesis by auto
    qed
    have cc_cov_mid: "\<And>m. m\<in>set ?mid \<Longrightarrow> {lowest_tp m .. highest_tp m} \<subseteq> {lowest_tp ?cc .. highest_tp ?cc}"
    proof -
      fix m assume em: "m \<in> set ?mid"
      have "lowest_tp ?cc \<le> lowest_tp m" using cc_lt fold_min_le_elem[OF em] by simp
      moreover have "highest_tp m \<le> highest_tp ?cc" using cc_ht fold_max_ge_elem[OF em] by simp
      ultimately show "{lowest_tp m .. highest_tp m} \<subseteq> {lowest_tp ?cc .. highest_tp ?cc}" by auto
    qed
    from ein have "e = new \<or> e \<in> set A" by auto
    thus ?thesis
    proof
      assume "e = new"
      hence "j \<in> {lowest_tp ?cc .. highest_tp ?cc}" using jin cc_cov_new by auto
      thus ?thesis using cc_in by blast
    next
      assume "e \<in> set A"
      with setA have "e \<in> set ?pre \<or> e \<in> set ?mid \<or> e \<in> set ?post" by blast
      thus ?thesis
      proof (elim disjE)
        assume "e \<in> set ?pre" thus ?thesis using jin meq by auto
      next
        assume em: "e \<in> set ?mid"
        hence "j \<in> {lowest_tp ?cc .. highest_tp ?cc}" using jin cc_cov_mid[OF em] by auto
        thus ?thesis using cc_in by blast
      next
        assume "e \<in> set ?post" thus ?thesis using jin meq by auto
      qed
    qed
  qed
qed

lemma apply_updates_list_covers_fut:
  "e \<in> set A \<union> set updates \<Longrightarrow> j \<in> {lowest_tp e .. highest_tp e} \<Longrightarrow>
   \<exists>e'\<in>set (foldl (\<lambda>A x. fst (insert_into_active_inner Temporal.Future A x False)) A updates).
       j \<in> {lowest_tp e' .. highest_tp e'}"
proof (induction updates arbitrary: A e)
  case Nil thus ?case by auto
next
  case (Cons x xs)
  let ?A' = "fst (insert_into_active_inner Temporal.Future A x False)"
  from Cons.prems(1) have "e \<in> insert x (set A) \<or> e \<in> set xs" by auto
  thus ?case
  proof
    assume "e \<in> insert x (set A)"
    from insert_into_active_inner_covers_fut[OF this Cons.prems(2)]
    obtain e' where e': "e' \<in> set ?A'" and je': "j \<in> {lowest_tp e' .. highest_tp e'}" by blast
    have "e' \<in> set ?A' \<union> set xs" using e' by auto
    from Cons.IH[OF this je'] show ?thesis by simp
  next
    assume "e \<in> set xs"
    hence "e \<in> set ?A' \<union> set xs" by auto
    from Cons.IH[OF this Cons.prems(2)] show ?thesis by simp
  qed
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
  assumes inv':  "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>'}"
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
    show "(proj v, m) \<in> ooov\<alpha>'" using inv' km(2) lf get_pseq_run_alpha_fut by metis
  qed
  have "(v, lo, ?b) \<in> SEQ_fut proj ooov\<alpha>' ooov\<beta>"
    unfolding SEQ_fut_def using blo(2) bj run by auto
  thus ?thesis using tq by (auto simp: active_beta_fut_def)
qed


lemma merge_sat_run_covered_fut:
  assumes a: "\<forall>k\<in>{highest_out a ..< highest_tp a}. (proj v, k) \<in> ooov\<alpha>"
      and b: "\<forall>k\<in>{highest_out b ..< highest_tp b}. (proj v, k) \<in> ooov\<alpha>"
  shows "\<forall>k\<in>{highest_out (fst (merge_sat mode a b)) ..< highest_tp (fst (merge_sat mode a b))}. (proj v, k) \<in> ooov\<alpha>"
proof -
  have m1: "highest_tp (fst (merge_sat mode a b)) = max (highest_tp a) (highest_tp b)"
   and m2: "highest_out (fst (merge_sat mode a b)) = max (highest_out a) (highest_out b)"
    by (simp_all add: merge_sat_def Let_def)
  show ?thesis
  proof (intro ballI)
    fix k assume "k \<in> {highest_out (fst (merge_sat mode a b)) ..< highest_tp (fst (merge_sat mode a b))}"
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
  assumes "\<forall>k\<in>{highest_out sat ..< highest_tp sat}. (proj v, k) \<in> ooov\<alpha>"
      and "\<forall>s\<in>set xs. \<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> ooov\<alpha>"
  shows "\<forall>k\<in>{highest_out (fst (chain_merge mode sat xs acc)) ..< highest_tp (fst (chain_merge mode sat xs acc))}. (proj v, k) \<in> ooov\<alpha>"
  using assms
proof (induct xs arbitrary: sat acc)
  case Nil thus ?case by simp
next
  case (Cons x xs)
  let ?sat' = "fst (merge_sat mode sat x)"
  have xcov: "\<forall>k\<in>{highest_out x ..< highest_tp x}. (proj v, k) \<in> ooov\<alpha>" using Cons.prems(2) by simp
  have cov': "\<forall>k\<in>{highest_out ?sat' ..< highest_tp ?sat'}. (proj v, k) \<in> ooov\<alpha>"
    by (rule merge_sat_run_covered_fut[where proj=proj and v=v, OF Cons.prems(1) xcov])
  have eq: "fst (chain_merge mode sat (x # xs) acc) = fst (chain_merge mode ?sat' xs (List.union (snd (merge_sat mode sat x)) acc))"
    by (simp add: case_prod_beta)
  have xscov: "\<forall>s\<in>set xs. \<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> ooov\<alpha>" using Cons.prems(2) by simp
  show ?case unfolding eq by (rule Cons.hyps[OF cov' xscov])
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

text \<open>@{const split_on_opt_time_active}: the emitted accumulator only grows, and the kept (old) Sats
  come from the input.\<close>
lemma split_active_acc_mono_fut:
  "set acc \<subseteq> set (snd (snd (split_on_opt_time_active Temporal.Future xs old new acc obs I)))"
proof (induction xs arbitrary: old new acc)
  case Nil thus ?case by simp
next
  case (Cons sat xs)
  let ?pa = "qual_band_fut I obs (lowest_tp sat) (Ranges.Range (seq sat) (highest_tp sat))"
  let ?ca = "qual_band_fut I obs (highest_tp sat) (Ranges.Range (seq sat) (highest_tp sat))"
  show ?case
  proof (cases "new_output_fut sat ?pa \<or> new_output_fut sat ?ca")
    case True
    obtain sat' out where us: "update_sat Temporal.Future sat ?pa ?ca = (sat', out)" by (cases "update_sat Temporal.Future sat ?pa ?ca") auto
    have "split_on_opt_time_active Temporal.Future (sat#xs) old new acc obs I = split_on_opt_time_active Temporal.Future xs old (sat'#new) (List.remdups (out @ acc)) obs I"
      using True us by (simp add: Let_def)
    thus ?thesis using Cons.IH[where old=old and new="sat'#new" and acc="List.remdups (out @ acc)"] by auto
  next
    case False
    have "split_on_opt_time_active Temporal.Future (sat#xs) old new acc obs I = split_on_opt_time_active Temporal.Future xs (old @ [sat]) new acc obs I"
      using False by (simp add: Let_def)
    thus ?thesis using Cons.IH[where old="old @ [sat]" and new=new and acc=acc] by simp
  qed
qed

lemma split_active_old_subset_fut:
  "set (fst (split_on_opt_time_active Temporal.Future xs old new acc obs I)) \<subseteq> set old \<union> set xs"
proof (induction xs arbitrary: old new acc)
  case Nil thus ?case by simp
next
  case (Cons sat xs)
  let ?pa = "qual_band_fut I obs (lowest_tp sat) (Ranges.Range (seq sat) (highest_tp sat))"
  let ?ca = "qual_band_fut I obs (highest_tp sat) (Ranges.Range (seq sat) (highest_tp sat))"
  show ?case
  proof (cases "new_output_fut sat ?pa \<or> new_output_fut sat ?ca")
    case True
    obtain sat' out where us: "update_sat Temporal.Future sat ?pa ?ca = (sat', out)" by (cases "update_sat Temporal.Future sat ?pa ?ca") auto
    have "split_on_opt_time_active Temporal.Future (sat#xs) old new acc obs I = split_on_opt_time_active Temporal.Future xs old (sat'#new) (List.remdups (out @ acc)) obs I"
      using True us by (simp add: Let_def)
    thus ?thesis using Cons.IH[of old "sat'#new" "List.remdups (out @ acc)"] by auto
  next
    case False
    have "split_on_opt_time_active Temporal.Future (sat#xs) old new acc obs I = split_on_opt_time_active Temporal.Future xs (old @ [sat]) new acc obs I"
      using False by (simp add: Let_def)
    thus ?thesis using Cons.IH[of "old @ [sat]" new acc] by auto
  qed
qed

lemma split_active_new_mono_fut:
  "set new \<subseteq> set (fst (snd (split_on_opt_time_active Temporal.Future xs old new acc obs I)))"
proof (induction xs arbitrary: old new acc)
  case Nil thus ?case by simp
next
  case (Cons sat xs)
  let ?pa = "qual_band_fut I obs (lowest_tp sat) (Ranges.Range (seq sat) (highest_tp sat))"
  let ?ca = "qual_band_fut I obs (highest_tp sat) (Ranges.Range (seq sat) (highest_tp sat))"
  show ?case
  proof (cases "new_output_fut sat ?pa \<or> new_output_fut sat ?ca")
    case True
    obtain sat' out where us: "update_sat Temporal.Future sat ?pa ?ca = (sat', out)"
      by (cases "update_sat Temporal.Future sat ?pa ?ca") auto
    have "split_on_opt_time_active Temporal.Future (sat#xs) old new acc obs I
        = split_on_opt_time_active Temporal.Future xs old (sat'#new) (List.remdups (out @ acc)) obs I"
      using True us by (simp add: Let_def)
    thus ?thesis using Cons.IH[of old "sat'#new" "List.remdups (out @ acc)"]
      using local.Cons by fastforce
  next
    case False
    have "split_on_opt_time_active Temporal.Future (sat#xs) old new acc obs I
        = split_on_opt_time_active Temporal.Future xs (old @ [sat]) new acc obs I"
      using False by (simp add: Let_def)
    thus ?thesis using Cons.IH[of "old @ [sat]" new acc]
      using local.Cons by presburger
  qed
qed

lemma split_active_out_in_updated_fut:
  "set (snd (snd (split_on_opt_time_active Temporal.Future xs old new acc obs I)))
   \<subseteq> set acc \<union> (\<Union>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Future xs old new acc obs I))). {lowest_out s..highest_out s})"
proof (induction xs arbitrary: old new acc)
  case Nil thus ?case by simp
next
  case (Cons sat xs)
  let ?pa = "qual_band_fut I obs (lowest_tp sat) (Ranges.Range (seq sat) (highest_tp sat))"
  let ?ca = "qual_band_fut I obs (highest_tp sat) (Ranges.Range (seq sat) (highest_tp sat))"
  show ?case
  proof (cases "new_output_fut sat ?pa \<or> new_output_fut sat ?ca")
    case True
    obtain sat' out where us: "update_sat Temporal.Future sat ?pa ?ca = (sat', out)"
      by (cases "update_sat Temporal.Future sat ?pa ?ca") auto
    have rec: "split_on_opt_time_active Temporal.Future (sat#xs) old new acc obs I
        = split_on_opt_time_active Temporal.Future xs old (sat'#new) (List.remdups (out @ acc)) obs I"
      using True us by (simp add: Let_def)
    have outsub: "set out \<subseteq> {lowest_out sat'..highest_out sat'}"
      using update_sat_out_in_sat[of Temporal.Future sat ?pa ?ca] us by simp
    have sv_in: "sat' \<in> set (fst (snd (split_on_opt_time_active Temporal.Future xs old (sat'#new) (List.remdups (out @ acc)) obs I)))"
      using split_active_new_mono_fut[of "sat'#new" xs old "List.remdups (out @ acc)" obs I] by auto
    show ?thesis unfolding rec using Cons.IH[of old "sat'#new" "List.remdups (out @ acc)"] outsub sv_in by auto
  next
    case False
    have rec: "split_on_opt_time_active Temporal.Future (sat#xs) old new acc obs I
        = split_on_opt_time_active Temporal.Future xs (old @ [sat]) new acc obs I"
      using False by (simp add: Let_def)
    show ?thesis unfolding rec using Cons.IH[of "old @ [sat]" new acc] by simp
  qed
qed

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
      using split_active_acc_mono_fut[of "List.remdups (out @ acc)" xs old "sat'#new" obs I] by auto
    show ?thesis unfolding rec using Cons.IH[OF bnds_xs, of old "sat'#new" "List.remdups (out @ acc)"] sat'_reach outsub by auto
  next
    case False
    have rec: "split_on_opt_time_active Temporal.Future (sat#xs) old new acc obs I
        = split_on_opt_time_active Temporal.Future xs (old @ [sat]) new acc obs I"
      using False by (simp add: Let_def)
    show ?thesis unfolding rec using Cons.IH[OF bnds_xs, of "old @ [sat]" new acc] by auto
  qed
qed

lemma split_passive_out_unparked_gen_fut:
  "set acc = (\<Union>s\<in>set new. {lowest_out s..highest_out s}) \<Longrightarrow>
   set (snd (snd (split_on_opt_time_passive Temporal.Future xs old new acc obs I)))
   = (\<Union>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Future xs old new acc obs I))). {lowest_out s..highest_out s})"
proof (induction xs arbitrary: old new acc)
  case Nil thus ?case by simp
next
  case (Cons sat xs)
  obtain seq_sat r where cs: "compute_sat Temporal.Future (beta_tp sat) I obs [sequence sat ..< beta_tp sat + 1] = (seq_sat, r)"
    by fastforce
  show ?case
  proof (cases seq_sat)
    case (Inl seq_val)
    have rec: "split_on_opt_time_passive Temporal.Future (sat#xs) old new acc obs I
        = split_on_opt_time_passive Temporal.Future xs (old @ [seq_val]) new acc obs I"
      using cs Inl by (simp add: Let_def)
    show ?thesis unfolding rec using Cons.IH[OF Cons.prems] by blast
  next
    case (Inr sat_val)
    have rne: "r \<noteq> Empty" using cs[unfolded Inr] by (auto simp: compute_sat_def Let_def split: if_splits)
    have sv: "lowest_out sat_val = low r \<and> highest_out sat_val = up r"
      using compute_sat_Inr_shape_fut[OF cs[unfolded Inr]] by simp
    have rec: "split_on_opt_time_passive Temporal.Future (sat#xs) old new acc obs I
        = split_on_opt_time_passive Temporal.Future xs old (sat_val # new) (List.remdups ([low r ..< up r + 1] @ acc)) obs I"
      using cs Inr rne by (simp add: Let_def)
    have hyp': "set (List.remdups ([low r ..< up r + 1] @ acc)) = (\<Union>s\<in>set (sat_val # new). {lowest_out s..highest_out s})"
      using Cons.prems sv by auto
    show ?thesis unfolding rec using Cons.IH[OF hyp'] by blast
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


lemma apply_updates_list_reach_subset_fut:
  assumes wfobs: "wf_obs_seq obs"
      and kc1: "\<forall>a\<in>set kept. wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v a"
      and kc2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) kept"
      and kc4: "\<not> overlap kept Temporal.Future"
      and kc6: "\<forall>a\<in>set kept. sat_endpoints_ok_fut I obs a"
      and uwf: "\<forall>x\<in>set updates. wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v x \<and> sat_endpoints_ok_fut I obs x"
  shows "(\<Union>s\<in>set (fst (apply_updates_list Temporal.Future kept updates [])). {lowest_out s..highest_out s})
       \<subseteq> (\<Union>s\<in>set kept. {lowest_out s..highest_out s}) \<union> (\<Union>s\<in>set updates. {lowest_out s..highest_out s})"
proof -
  have inv0: "cl_inv_fut proj I obs ooov\<alpha> ooov\<beta> v (map (\<lambda>a. {a}) kept)"
    by (rule cl_inv_singletons_fut[OF wfobs kc1 kc2 kc4 kc6])
  obtain Css' where F: "foldl (\<lambda>A x. fst (insert_into_active_inner Temporal.Future A x False)) (map set_merge_fut (map (\<lambda>a. {a}) kept)) updates = map set_merge_fut Css'"
    and inv': "cl_inv_fut proj I obs ooov\<alpha> ooov\<beta> v Css'"
    and un': "\<Union> (set Css') = \<Union> (set (map (\<lambda>a. {a}) kept)) \<union> set updates"
    using cluster_fold_fut[OF wfobs inv0 uwf] by blast
  have msingle: "map set_merge_fut (map (\<lambda>a. {a}) kept) = kept" by (simp add: set_merge_fut_singleton comp_def)
  have bridge: "fst (apply_updates_list Temporal.Future kept updates []) = map set_merge_fut Css'"
    using F msingle by (simp add: apply_updates_list_fst)
  have un: "\<Union> (set Css') = set kept \<union> set updates" using un' by auto
  have "(\<Union>s\<in>set (fst (apply_updates_list Temporal.Future kept updates [])). {lowest_out s..highest_out s})
      = (\<Union>S\<in>set Css'. {lowest_out (set_merge_fut S)..highest_out (set_merge_fut S)})"
    using bridge by auto
  also have "\<dots> \<subseteq> (\<Union>S\<in>set Css'. \<Union>e\<in>S. {lowest_out e..highest_out e})"
  proof (rule UN_mono[OF subset_refl])
    fix S assume "S \<in> set Css'"
    hence cv: "output_convex S" using inv' by (auto simp: cl_inv_fut_def)
    show "{lowest_out (set_merge_fut S)..highest_out (set_merge_fut S)} \<subseteq> (\<Union>e\<in>S. {lowest_out e..highest_out e})"
      using cv by (auto simp: output_convex_def set_merge_fut_sel)
  qed
  also have "\<dots> = (\<Union>e\<in>\<Union>(set Css'). {lowest_out e..highest_out e})" by auto
  also have "\<dots> = (\<Union>s\<in>set kept. {lowest_out s..highest_out s}) \<union> (\<Union>s\<in>set updates. {lowest_out s..highest_out s})"
    using un by auto
  finally show ?thesis .
qed

lemma update_sats_time_out_sound_fut:
  "set (snd (update_sats_time Temporal.Future sats obs I))
   \<subseteq> (\<Union>s\<in>set (active (fst (update_sats_time Temporal.Future sats obs I))). {lowest_out s..highest_out s})"
proof -
  obtain prk unp out where sp:
    "split_on_opt_time_passive Temporal.Future (parked sats) [] [] [] obs I = (prk, unp, out)"
    by (cases "split_on_opt_time_passive Temporal.Future (parked sats) [] [] [] obs I") auto
  obtain kept upd out' where sa:
    "split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs I = (kept, upd, out')"
    by (cases "split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs I") auto
  obtain nact out'' where au:
    "apply_updates_list Temporal.Future kept (unp @ upd) [] = (nact, out'')"
    by (cases "apply_updates_list Temporal.Future kept (unp @ upd) []") auto
  have fst_eq: "active (fst (update_sats_time Temporal.Future sats obs I)) = nact"
    using sp sa au by (simp add: update_sats_time_def Let_def)
  have snd_sub: "set (snd (update_sats_time Temporal.Future sats obs I)) \<subseteq> set out \<union> set out' \<union> set out''"
    using sp sa au by (auto simp: update_sats_time_def Let_def)
  have nact_super: "(\<Union>s\<in>set kept. {lowest_out s..highest_out s}) \<union> (\<Union>s\<in>set (unp @ upd). {lowest_out s..highest_out s})
                    \<subseteq> (\<Union>s\<in>set nact. {lowest_out s..highest_out s})"
    using apply_updates_list_reach_super[where A=kept and updates="unp @ upd" and mode=Temporal.Future and res="[]"] au by simp
  have out_sub: "set out \<subseteq> (\<Union>s\<in>set nact. {lowest_out s..highest_out s})"
  proof -
    have "set (snd (snd (split_on_opt_time_passive Temporal.Future (parked sats) [] [] [] obs I)))
        = (\<Union>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Future (parked sats) [] [] [] obs I))). {lowest_out s..highest_out s})"
      by (rule split_passive_out_unparked_gen_fut) simp
    thus ?thesis using sp nact_super by auto
  qed
  have out'_sub: "set out' \<subseteq> (\<Union>s\<in>set nact. {lowest_out s..highest_out s})"
  proof -
    have "set (snd (snd (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs I)))
        \<subseteq> set [] \<union> (\<Union>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs I))). {lowest_out s..highest_out s})"
      by (rule split_active_out_in_updated_fut)
    thus ?thesis using sa nact_super by auto
  qed
  have out''_sub: "set out'' \<subseteq> (\<Union>s\<in>set nact. {lowest_out s..highest_out s})"
    using apply_updates_list_out_sound[where A=kept and updates="unp @ upd" and mode=Temporal.Future and res="[]"] au by simp
  show ?thesis using fst_eq snd_sub out_sub out'_sub out''_sub by auto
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
      and inv:  "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and dist: "distinct pseq"
  shows "{lowest_out lone .. highest_out lone} =
         {m. (v, m, i) \<in> SEQ_fut proj ooov\<alpha> (insert (v, i) ooov\<beta>)
             \<and> tp_qualifies I obs m i}"
proof -
  have wfl: "wf_Sat_fut proj I obs ooov\<alpha> (insert (v, i) ooov\<beta>) v lone"
    by (rule compute_sat_Inr_wf_Sat_fut[where proj=proj and v=v, OF cs wfobs inv dist])
  have lt: "lowest_tp lone = i" and ht: "highest_tp lone = i"
    using lone_output_bounds_fut(1)[OF cs] lone_output_bounds_fut(2)[OF cs] by simp_all
  have "{lowest_out lone..highest_out lone} =
        {m. \<exists>j. (v, m, j) \<in> SEQ_fut proj ooov\<alpha> (insert (v, i) ooov\<beta>) \<and> lowest_tp lone \<le> j \<and> j \<le> highest_tp lone
                \<and> tp_qualifies I obs m j}"
    using wfl by (simp add: wf_Sat_fut_def)
  also have "\<dots> = {m. (v, m, i) \<in> SEQ_fut proj ooov\<alpha> (insert (v, i) ooov\<beta>)
                     \<and> tp_qualifies I obs m i}"
    using lt ht by auto
  finally show ?thesis .
qed

lemma insert_into_active_inner_out_fut:
  assumes wfobs:  "wf_obs_seq obs"
      and wfsats: "\<forall>s\<in>set sats. wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v s"
      and sorted: "sorted_wrt (\<lambda>a b. highest_tp a < lowest_tp b) sats"
      and nov:    "\<not> overlap sats Temporal.Future"
      and lonef:  "seq lone \<le> lowest_out lone \<and> lowest_out lone \<le> highest_out lone \<and> highest_out lone \<le> highest_tp lone"
  shows "set (snd (insert_into_active_inner Temporal.Future sats lone True))
       = {lowest_out lone..highest_out lone} - (\<Union>s\<in>set sats. {lowest_out s..highest_out s})"
proof -
  define conn where "conn = (\<lambda>sa. is_connected Temporal.Future lone sa \<or> is_connected Temporal.Future sa lone)"
  define DW where "DW = dropWhile (\<lambda>x. \<not> conn x) sats"
  let ?L = "{lowest_out lone..highest_out lone}"
  have fsats: "\<And>s. s \<in> set sats \<Longrightarrow> seq s \<le> lowest_out s \<and> lowest_out s \<le> highest_out s \<and> highest_out s \<le> highest_tp s"
    using wfsats by (auto simp: wf_Sat_fut_unfold)
  have ov_conn: "\<And>s. s \<in> set sats \<Longrightarrow> ?L \<inter> {lowest_out s..highest_out s} \<noteq> {} \<Longrightarrow> conn s"
  proof -
    fix s assume s: "s \<in> set sats" and ne: "?L \<inter> {lowest_out s..highest_out s} \<noteq> {}"
    from ne obtain m where "m \<in> ?L" and "m \<in> {lowest_out s..highest_out s}" by blast
    hence "lowest_out lone \<le> highest_out s + 1 \<and> lowest_out s \<le> highest_out lone + 1" by auto
    thus "conn s" using conn_iff_OV_fut[OF lonef fsats[OF s]] by (simp add: conn_def)
  qed
  have nonconn_disj: "\<And>s. s \<in> set sats \<Longrightarrow> \<not> conn s \<Longrightarrow> ?L \<inter> {lowest_out s..highest_out s} = {}"
    using ov_conn by blast
  show ?thesis
  proof (cases "list_all Not (map conn sats)")
    case True
    have allnc: "\<forall>s\<in>set sats. \<not> conn s" using True by (simp add: list_all_iff)
    have out_eq: "snd (insert_into_active_inner Temporal.Future sats lone True) = [lowest_out lone..<highest_out lone + 1]"
      using True by (simp add: insert_into_active_inner_def Let_def conn_def)
    have disj: "?L \<inter> (\<Union>s\<in>set sats. {lowest_out s..highest_out s}) = {}"
      using allnc nonconn_disj by blast
    have "set (snd (insert_into_active_inner Temporal.Future sats lone True)) = ?L"
      using out_eq by auto
    thus ?thesis using disj by auto
  next
    case False
    have out_eq: "snd (insert_into_active_inner Temporal.Future sats lone True)
        = snd (merge_sat_into_active Temporal.Future lone (map conn sats) sats)"
      using False by (simp add: insert_into_active_inner_def Let_def conn_def)
    have connects'_eq: "map snd (takeWhile (\<lambda>(b, s). b) (dropWhile (\<lambda>(b, s). \<not> b) (zip (map conn sats) sats)))
        = takeWhile conn DW"
      unfolding DW_def by (simp add: map_snd_dropWhile_zip_neg_id map_snd_takeWhile_zip_pos_id)
    have merge_snd: "snd (merge_sat_into_active Temporal.Future lone (map conn sats) sats)
        = novel_output [lowest_out lone..<highest_out lone + 1]
            (snd (chain_merge Temporal.Future lone (takeWhile conn DW) []))"
    proof -
      obtain cc oo where co: "chain_merge Temporal.Future lone (takeWhile conn DW) [] = (cc, oo)" by fastforce
      show ?thesis using connects'_eq co by (simp add: merge_sat_into_active_def Let_def)
    qed
    have Lset: "set [lowest_out lone..<highest_out lone + 1] = ?L" by auto
    have setout: "set (snd (insert_into_active_inner Temporal.Future sats lone True))
        = ?L - (\<Union>x\<in>set (takeWhile conn DW). {lowest_out x..highest_out x})"
    proof -
      have "set (snd (insert_into_active_inner Temporal.Future sats lone True))
          = set [lowest_out lone..<highest_out lone + 1] - set (snd (chain_merge Temporal.Future lone (takeWhile conn DW) []))"
        using out_eq merge_snd by (auto simp: novel_output_def)
      also have "\<dots> = ?L - (\<Union>x\<in>set (takeWhile conn DW). {lowest_out x..highest_out x})"
        using Lset by (simp add: chain_merge_out_set)
      finally show ?thesis .
    qed
    have part: "set sats = set (takeWhile (\<lambda>x. \<not> conn x) sats) \<union> set (takeWhile conn DW) \<union> set (dropWhile conn DW)"
    proof -
      have "set sats = set (takeWhile (\<lambda>x. \<not> conn x) sats) \<union> set (dropWhile (\<lambda>x. \<not> conn x) sats)"
        by (metis set_append takeWhile_dropWhile_id)
      also have "set (dropWhile (\<lambda>x. \<not> conn x) sats) = set (takeWhile conn DW) \<union> set (dropWhile conn DW)"
        unfolding DW_def by (metis set_append takeWhile_dropWhile_id)
      finally show ?thesis by auto
    qed
    have pre_nc: "\<forall>s\<in>set (takeWhile (\<lambda>x. \<not> conn x) sats). \<not> conn s"
      by (auto dest: set_takeWhileD)
    have gapnth: "\<forall>i j. i < j \<longrightarrow> j < length sats \<longrightarrow> Suc (highest_out (sats!i)) < lowest_out (sats!j)"
      using active_output_gap_fut[OF wfsats sorted nov wfobs] by (simp add: sorted_wrt_iff_nth_less)
    have ford: "\<forall>x\<in>set sats. seq x \<le> lowest_out x \<and> lowest_out x \<le> highest_out x \<and> highest_out x \<le> highest_tp x"
      using fsats by blast
    have convex: "\<And>a b c. a \<le> b \<Longrightarrow> b \<le> c \<Longrightarrow> c < length sats \<Longrightarrow> conn (sats!a) \<Longrightarrow> conn (sats!c) \<Longrightarrow> conn (sats!b)"
      unfolding conn_def using conn_convex_fut[OF gapnth ford lonef] by blast
    have post_nc: "\<forall>s\<in>set (dropWhile conn DW). \<not> conn s"
      unfolding DW_def
    proof (rule dropWhile_post_neg)
      fix a b c assume "a \<le> b" and "b \<le> c" and "c < length sats" and "conn (sats ! a)" and "conn (sats ! c)"
      then show "conn (sats ! b)" by (rule convex)
    qed
    have conn_in: "\<And>s. s \<in> set sats \<Longrightarrow> conn s \<Longrightarrow> s \<in> set (takeWhile conn DW)"
      using part pre_nc post_nc by blast
    have inter_eq: "?L \<inter> (\<Union>s\<in>set sats. {lowest_out s..highest_out s})
                  = ?L \<inter> (\<Union>x\<in>set (takeWhile conn DW). {lowest_out x..highest_out x})"
    proof
      show "?L \<inter> (\<Union>s\<in>set sats. {lowest_out s..highest_out s})
          \<subseteq> ?L \<inter> (\<Union>x\<in>set (takeWhile conn DW). {lowest_out x..highest_out x})"
      proof
        fix m assume "m \<in> ?L \<inter> (\<Union>s\<in>set sats. {lowest_out s..highest_out s})"
        then obtain s where mL: "m \<in> ?L" and s: "s \<in> set sats" and ms: "m \<in> {lowest_out s..highest_out s}" by blast
        have "?L \<inter> {lowest_out s..highest_out s} \<noteq> {}" using mL ms by blast
        hence "s \<in> set (takeWhile conn DW)" using conn_in[OF s] ov_conn[OF s] by blast
        thus "m \<in> ?L \<inter> (\<Union>x\<in>set (takeWhile conn DW). {lowest_out x..highest_out x})" using mL ms by blast
      qed
    next
      show "?L \<inter> (\<Union>x\<in>set (takeWhile conn DW). {lowest_out x..highest_out x})
          \<subseteq> ?L \<inter> (\<Union>s\<in>set sats. {lowest_out s..highest_out s})"
        using part by blast
    qed
    have "?L - (\<Union>x\<in>set (takeWhile conn DW). {lowest_out x..highest_out x})
        = ?L - (\<Union>s\<in>set sats. {lowest_out s..highest_out s})"
      using inter_eq by blast
    thus ?thesis using setout by simp
  qed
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
  have aq: "tp_qualifies I obs a j" and ar: "in_range a (Ranges.Range lo hi)"
    using qual_band_fut_in_range[OF wf] am by auto
  have aq': "tp_qualifies I (insert_into_obsseq tp ts obs) a j"
    by (rule approximation_obs_mono[OF wf notlit tslo tshi aq])
  have "in_range a (qual_band_fut I (insert_into_obsseq tp ts obs) j (Ranges.Range lo hi))"
    using qual_band_fut_in_range[OF wf'] aq' ar by auto
  hence A: "a' \<le> a" using r' by (simp add: in_range_def)
  have bm: "in_range b (qual_band_fut I obs j (Ranges.Range lo hi))"
    using r qual_band_fut_le[OF r] by (simp add: in_range_def)
  have bq: "tp_qualifies I obs b j" and br: "in_range b (Ranges.Range lo hi)"
    using qual_band_fut_in_range[OF wf] bm by auto
  have bq': "tp_qualifies I (insert_into_obsseq tp ts obs) b j"
    by (rule approximation_obs_mono[OF wf notlit tslo tshi bq])
  have "in_range b (qual_band_fut I (insert_into_obsseq tp ts obs) j (Ranges.Range lo hi))"
    using qual_band_fut_in_range[OF wf'] bq' br by auto
  hence B: "b \<le> b'" using r' by (simp add: in_range_def)
  show ?thesis using A B by simp
qed


lemma update_sat_time_wf_fut:
  assumes wfobs:  "wf_obs_seq obs"
      and old:    "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v sat"
      and eok:    "sat_endpoints_ok_fut I obs sat"
      and live:   "\<forall>k\<in>{highest_out sat ..< highest_tp sat}. (proj v, k) \<in> ooov\<alpha>"
      and seqmax: "seq sat = 0 \<or> (proj v, seq sat - 1) \<notin> ooov\<alpha>"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
  shows "wf_Sat_fut proj I obs' ooov\<alpha> ooov\<beta> v
           (fst (update_sat Temporal.Future sat (qual_band_fut I obs' (lowest_tp sat) (Ranges.Range (seq sat) (highest_tp sat)))
                                                (qual_band_fut I obs' (highest_tp sat) (Ranges.Range (seq sat) (highest_tp sat)))))"
proof -
  let ?lt = "lowest_tp sat" let ?ht = "highest_tp sat"
  from eok obtain a1 b1 a2 b2 where
        apl: "qual_band_fut I obs ?lt (Ranges.Range (seq sat) ?ht) = Ranges.Range a1 b1"
    and aph: "qual_band_fut I obs ?ht (Ranges.Range (seq sat) ?ht) = Ranges.Range a2 b2"
    and lo_eq: "lowest_out sat = max a1 (seq sat)"
    and ho_eq: "highest_out sat = min b2 ?ht"
    and a2ho: "a2 \<le> highest_out sat"
    using eok by (auto simp: sat_endpoints_ok_fut_def)
  have preo: "wf_Sat_pre Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v sat" using old by (rule wf_Sat_fut_imp_pre)
  from preo have ltht: "?lt \<le> ?ht" and loho: "lowest_out sat \<le> highest_out sat"
    and seqht: "seq sat \<le> ?ht" and lolt: "lowest_out sat \<le> ?lt" and htho: "highest_out sat \<le> ?ht"
    and seqlo: "seq sat \<le> lowest_out sat" and blt\<beta>: "(v, ?lt) \<in> ooov\<beta>" and bht\<beta>: "(v, ?ht) \<in> ooov\<beta>"
    and pmid: "\<forall>k\<in>{?lt + 1 .. ?ht - 1}. (proj v, k) \<in> ooov\<alpha> \<or> (v, k) \<in> ooov\<beta>"
    and prun: "\<forall>k\<in>{seq sat ..< ?lt}. (proj v, k) \<in> ooov\<alpha>"
    by (auto simp: wf_Sat_pre_Future_unfold)
  have outo: "{lowest_out sat..highest_out sat} =
      {q. \<exists>j. (v,q,j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> ?lt \<le> j \<and> j \<le> ?ht \<and> tp_qualifies I obs q j}"
    using old by (simp add: wf_Sat_fut_def)
  have Sobs': "wf_obs_seq obs'" unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  have ab1: "a1 \<le> b1" using qual_band_fut_le[OF apl] .
  have ab2: "a2 \<le> b2" using qual_band_fut_le[OF aph] .
  have a1m: "in_range a1 (qual_band_fut I obs ?lt (Ranges.Range (seq sat) ?ht))" using apl ab1 by (simp add: in_range_def)
  have a1q: "tp_qualifies I obs a1 ?lt" and a1r: "in_range a1 (Ranges.Range (seq sat) ?ht)"
    using qual_band_fut_in_range[OF wfobs] a1m by auto
  have ial: "tp_qualifies I obs' a1 ?lt" unfolding obs' by (rule approximation_obs_mono[OF wfobs notlit tslo tshi a1q])
  have a1m': "in_range a1 (qual_band_fut I obs' ?lt (Ranges.Range (seq sat) ?ht))"
    using qual_band_fut_in_range[OF Sobs'] ial a1r by auto
  obtain a1' b1' where apl': "qual_band_fut I obs' ?lt (Ranges.Range (seq sat) ?ht) = Ranges.Range a1' b1'"
    using a1m' by (cases "qual_band_fut I obs' ?lt (Ranges.Range (seq sat) ?ht)") (auto simp: in_range_def)
  have a2m: "in_range a2 (qual_band_fut I obs ?ht (Ranges.Range (seq sat) ?ht))" using aph ab2 by (simp add: in_range_def)
  have a2q: "tp_qualifies I obs a2 ?ht" and a2r: "in_range a2 (Ranges.Range (seq sat) ?ht)"
    using qual_band_fut_in_range[OF wfobs] a2m by auto
  have iah: "tp_qualifies I obs' a2 ?ht" unfolding obs' by (rule approximation_obs_mono[OF wfobs notlit tslo tshi a2q])
  have a2m': "in_range a2 (qual_band_fut I obs' ?ht (Ranges.Range (seq sat) ?ht))"
    using qual_band_fut_in_range[OF Sobs'] iah a2r by auto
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
      have m1: "q \<le> seq sat - 1" using qlt by linarith
      have m2: "seq sat - 1 < tp" using qlt seqlo lolt jlt by linarith
      have "seq sat - 1 \<in> {q ..< tp}" using m1 m2 by simp
      hence "(proj v, seq sat - 1) \<in> ooov\<alpha>" using runq by blast
      thus False using seqmax qlt by auto
    qed
    have qht: "q \<le> ?ht" using jq jht by simp
    have qmem: "in_range q (qual_band_fut I obs' tp (Ranges.Range (seq sat) ?ht))"
      using qual_band_fut_in_range[OF Sobs'] irj qseq qht by (auto simp: in_range_def)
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
  have pre': "wf_Sat_pre Temporal.Future proj I obs' ooov\<alpha> ooov\<beta> v ?res"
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
    show "\<forall>k\<in>{?lt + 1 .. ?ht - 1}. (proj v, k) \<in> ooov\<alpha> \<or> (v, k) \<in> ooov\<beta>" by (rule pmid)
    show "\<forall>k\<in>{seq sat ..< ?lt}. (proj v, k) \<in> ooov\<alpha>" by (rule prun)
  qed
  have "wf_Sat_fut proj I obs' ooov\<alpha> ooov\<beta> v ?res"
    using pre' outeq rs' by (simp add: wf_Sat_fut_def)
  thus ?thesis using res_eq by simp
qed

lemma update_sat_time_eok_fut:
  assumes wfobs:  "wf_obs_seq obs"
      and old:    "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v sat"
      and eok:    "sat_endpoints_ok_fut I obs sat"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
  shows "sat_endpoints_ok_fut I obs'
           (fst (update_sat Temporal.Future sat (qual_band_fut I obs' (lowest_tp sat) (Ranges.Range (seq sat) (highest_tp sat)))
                                                (qual_band_fut I obs' (highest_tp sat) (Ranges.Range (seq sat) (highest_tp sat)))))"
proof -
  let ?lt = "lowest_tp sat" let ?ht = "highest_tp sat"
  from eok obtain a1 b1 a2 b2 where
        apl: "qual_band_fut I obs ?lt (Ranges.Range (seq sat) ?ht) = Ranges.Range a1 b1"
    and aph: "qual_band_fut I obs ?ht (Ranges.Range (seq sat) ?ht) = Ranges.Range a2 b2"
    and lo_eq: "lowest_out sat = max a1 (seq sat)"
    and ho_eq: "highest_out sat = min b2 ?ht"
    and a2ho: "a2 \<le> highest_out sat"
    using eok by (auto simp: sat_endpoints_ok_fut_def)
  have Sobs': "wf_obs_seq obs'" unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  have ab1: "a1 \<le> b1" using qual_band_fut_le[OF apl] .
  have ab2: "a2 \<le> b2" using qual_band_fut_le[OF aph] .
  have a1m: "in_range a1 (qual_band_fut I obs ?lt (Ranges.Range (seq sat) ?ht))" using apl ab1 by (simp add: in_range_def)
  have a1q: "tp_qualifies I obs a1 ?lt" and a1r: "in_range a1 (Ranges.Range (seq sat) ?ht)"
    using qual_band_fut_in_range[OF wfobs] a1m by auto
  have ial: "tp_qualifies I obs' a1 ?lt" unfolding obs' by (rule approximation_obs_mono[OF wfobs notlit tslo tshi a1q])
  have a1m': "in_range a1 (qual_band_fut I obs' ?lt (Ranges.Range (seq sat) ?ht))"
    using qual_band_fut_in_range[OF Sobs'] ial a1r by auto
  obtain a1' b1' where apl': "qual_band_fut I obs' ?lt (Ranges.Range (seq sat) ?ht) = Ranges.Range a1' b1'"
    using a1m' by (cases "qual_band_fut I obs' ?lt (Ranges.Range (seq sat) ?ht)") (auto simp: in_range_def)
  have a2m: "in_range a2 (qual_band_fut I obs ?ht (Ranges.Range (seq sat) ?ht))" using aph ab2 by (simp add: in_range_def)
  have a2q: "tp_qualifies I obs a2 ?ht" and a2r: "in_range a2 (Ranges.Range (seq sat) ?ht)"
    using qual_band_fut_in_range[OF wfobs] a2m by auto
  have iah: "tp_qualifies I obs' a2 ?ht" unfolding obs' by (rule approximation_obs_mono[OF wfobs notlit tslo tshi a2q])
  have a2m': "in_range a2 (qual_band_fut I obs' ?ht (Ranges.Range (seq sat) ?ht))"
    using qual_band_fut_in_range[OF Sobs'] iah a2r by auto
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
  show ?thesis unfolding res_eq sat_endpoints_ok_fut_def Sat.sel
    using apl' aph' eqlo eqho a2'b2' by auto
qed

lemma update_sat_time_step_wf_fut:
  assumes wfobs:  "wf_obs_seq obs"
      and old:    "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v sat"
      and eok:    "sat_endpoints_ok_fut I obs sat"
      and live:   "\<forall>k\<in>{highest_out sat ..< highest_tp sat}. (proj v, k) \<in> ooov\<alpha>"
      and seqmax: "seq sat = 0 \<or> (proj v, seq sat - 1) \<notin> ooov\<alpha>"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
  shows "wf_Sat_fut proj I obs' ooov\<alpha> ooov\<beta> v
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
    and lo_eq: "lowest_out sat = max a1 (seq sat)"
    and ho_eq: "highest_out sat = min b2 ?ht"
    and a2ho: "a2 \<le> highest_out sat"
    using eok by (auto simp: sat_endpoints_ok_fut_def)
  have Sobs': "wf_obs_seq obs'" unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  have preo: "wf_Sat_pre Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v sat" using old by (rule wf_Sat_fut_imp_pre)
  from preo have loho: "lowest_out sat \<le> highest_out sat" and seqlo: "seq sat \<le> lowest_out sat"
    and htho: "highest_out sat \<le> ?ht"
    by (auto simp: wf_Sat_pre_Future_unfold)
  have ab1: "a1 \<le> b1" using qual_band_fut_le[OF apl] .
  have ab2: "a2 \<le> b2" using qual_band_fut_le[OF aph] .
  have a1m: "in_range a1 (qual_band_fut I obs ?lt (Ranges.Range (seq sat) ?ht))" using apl ab1 by (simp add: in_range_def)
  have a1q: "tp_qualifies I obs a1 ?lt" and a1r: "in_range a1 (Ranges.Range (seq sat) ?ht)"
    using qual_band_fut_in_range[OF wfobs] a1m by auto
  have ial: "tp_qualifies I obs' a1 ?lt" unfolding obs' by (rule approximation_obs_mono[OF wfobs notlit tslo tshi a1q])
  have a1m': "in_range a1 (qual_band_fut I obs' ?lt (Ranges.Range (seq sat) ?ht))"
    using qual_band_fut_in_range[OF Sobs'] ial a1r by auto
  obtain a1' b1' where apl': "qual_band_fut I obs' ?lt (Ranges.Range (seq sat) ?ht) = Ranges.Range a1' b1'"
    using a1m' by (cases "qual_band_fut I obs' ?lt (Ranges.Range (seq sat) ?ht)") (auto simp: in_range_def)
  have a2m: "in_range a2 (qual_band_fut I obs ?ht (Ranges.Range (seq sat) ?ht))" using aph ab2 by (simp add: in_range_def)
  have a2q: "tp_qualifies I obs a2 ?ht" and a2r: "in_range a2 (Ranges.Range (seq sat) ?ht)"
    using qual_band_fut_in_range[OF wfobs] a2m by auto
  have iah: "tp_qualifies I obs' a2 ?ht" unfolding obs' by (rule approximation_obs_mono[OF wfobs notlit tslo tshi a2q])
  have a2m': "in_range a2 (qual_band_fut I obs' ?ht (Ranges.Range (seq sat) ?ht))"
    using qual_band_fut_in_range[OF Sobs'] iah a2r by auto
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
  have "wf_Sat_fut proj I obs' ooov\<alpha> ooov\<beta> v
          (fst (update_sat Temporal.Future sat (qual_band_fut I obs' ?lt (Ranges.Range (seq sat) ?ht))
                                               (qual_band_fut I obs' ?ht (Ranges.Range (seq sat) ?ht))))"
    by (rule update_sat_time_wf_fut[OF wfobs old eok live seqmax obs' notlit tslo tshi])
  hence "wf_Sat_fut proj I obs' ooov\<alpha> ooov\<beta> v sat" using rid by simp
  thus ?thesis using False by simp
qed

lemma update_sat_time_step_eok_fut:
  assumes wfobs:  "wf_obs_seq obs"
      and old:    "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v sat"
      and eok:    "sat_endpoints_ok_fut I obs sat"
      and live:   "\<forall>k\<in>{highest_out sat ..< highest_tp sat}. (proj v, k) \<in> ooov\<alpha>"
      and seqmax: "seq sat = 0 \<or> (proj v, seq sat - 1) \<notin> ooov\<alpha>"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
  shows "sat_endpoints_ok_fut I obs'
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
    and lo_eq: "lowest_out sat = max a1 (seq sat)"
    and ho_eq: "highest_out sat = min b2 ?ht"
    and a2ho: "a2 \<le> highest_out sat"
    using eok by (auto simp: sat_endpoints_ok_fut_def)
  have Sobs': "wf_obs_seq obs'" unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  have ab2: "a2 \<le> b2" using qual_band_fut_le[OF aph] .
  have a2m: "in_range a2 (qual_band_fut I obs ?ht (Ranges.Range (seq sat) ?ht))" using aph ab2 by (simp add: in_range_def)
  have a2q: "tp_qualifies I obs a2 ?ht" and a2r: "in_range a2 (Ranges.Range (seq sat) ?ht)"
    using qual_band_fut_in_range[OF wfobs] a2m by auto
  have iah: "tp_qualifies I obs' a2 ?ht" unfolding obs' by (rule approximation_obs_mono[OF wfobs notlit tslo tshi a2q])
  have a2m': "in_range a2 (qual_band_fut I obs' ?ht (Ranges.Range (seq sat) ?ht))"
    using qual_band_fut_in_range[OF Sobs'] iah a2r by auto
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
  have "sat_endpoints_ok_fut I obs'
          (fst (update_sat Temporal.Future sat (qual_band_fut I obs' ?lt (Ranges.Range (seq sat) ?ht))
                                               (qual_band_fut I obs' ?ht (Ranges.Range (seq sat) ?ht))))"
    by (rule update_sat_time_eok_fut[OF wfobs old eok obs' notlit tslo tshi])
  moreover have rid: "fst (update_sat Temporal.Future sat (qual_band_fut I obs' ?lt (Ranges.Range (seq sat) ?ht))
                                               (qual_band_fut I obs' ?ht (Ranges.Range (seq sat) ?ht))) = sat"
  proof -
    have preo: "wf_Sat_pre Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v sat" using old by (rule wf_Sat_fut_imp_pre)
    from preo have loho: "lowest_out sat \<le> highest_out sat" and htho: "highest_out sat \<le> ?ht"
      and seqlo: "seq sat \<le> lowest_out sat"
      by (auto simp: wf_Sat_pre_Future_unfold)
    have a1lt: "a1 \<le> b1" using qual_band_fut_le[OF apl] .
    have a1m: "in_range a1 (qual_band_fut I obs ?lt (Ranges.Range (seq sat) ?ht))" using apl a1lt by (simp add: in_range_def)
    have a1q: "tp_qualifies I obs a1 ?lt" and a1r: "in_range a1 (Ranges.Range (seq sat) ?ht)"
      using qual_band_fut_in_range[OF wfobs] a1m by auto
    have ial: "tp_qualifies I obs' a1 ?lt" unfolding obs' by (rule approximation_obs_mono[OF wfobs notlit tslo tshi a1q])
    have a1m': "in_range a1 (qual_band_fut I obs' ?lt (Ranges.Range (seq sat) ?ht))"
      using qual_band_fut_in_range[OF Sobs'] ial a1r by auto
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
  ultimately have "sat_endpoints_ok_fut I obs' sat" by simp
  thus ?thesis using False by simp
qed

lemma split_active_time_wf_fut:
  assumes wfobs: "wf_obs_seq obs"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and sats0wf: "\<forall>s\<in>set sats0. wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v s \<and> sat_endpoints_ok_fut I obs s
                      \<and> (\<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> ooov\<alpha>) \<and> (seq s = 0 \<or> (proj v, seq s - 1) \<notin> ooov\<alpha>)"
      and keptwf: "\<forall>s\<in>set kept. wf_Sat_fut proj I obs' ooov\<alpha> ooov\<beta> v s"
      and updwf:  "\<forall>s\<in>set upd.  wf_Sat_fut proj I obs' ooov\<alpha> ooov\<beta> v s"
  shows "\<forall>s \<in> set (fst (split_on_opt_time_active Temporal.Future sats0 kept upd acc obs' I))
              \<union> set (fst (snd (split_on_opt_time_active Temporal.Future sats0 kept upd acc obs' I))).
         wf_Sat_fut proj I obs' ooov\<alpha> ooov\<beta> v s"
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
  thus "wf_Sat_fut proj I obs' ooov\<alpha> ooov\<beta> v s"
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
    have sw: "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v s0"
     and se: "sat_endpoints_ok_fut I obs s0"
     and sl: "\<forall>k\<in>{highest_out s0 ..< highest_tp s0}. (proj v, k) \<in> ooov\<alpha>"
     and sm: "seq s0 = 0 \<or> (proj v, seq s0 - 1) \<notin> ooov\<alpha>" using sats0wf s0in by auto
    show "wf_Sat_fut proj I obs' ooov\<alpha> ooov\<beta> v s"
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
      and sats0wf: "\<forall>s\<in>set sats0. wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v s \<and> sat_endpoints_ok_fut I obs s
                      \<and> (\<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> ooov\<alpha>) \<and> (seq s = 0 \<or> (proj v, seq s - 1) \<notin> ooov\<alpha>)"
      and kepteok: "\<forall>s\<in>set kept. sat_endpoints_ok_fut I obs' s"
      and updeok:  "\<forall>s\<in>set upd.  sat_endpoints_ok_fut I obs' s"
  shows "\<forall>s \<in> set (fst (split_on_opt_time_active Temporal.Future sats0 kept upd acc obs' I))
              \<union> set (fst (snd (split_on_opt_time_active Temporal.Future sats0 kept upd acc obs' I))).
         sat_endpoints_ok_fut I obs' s"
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
  thus "sat_endpoints_ok_fut I obs' s"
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
    have sw: "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v s0"
     and se: "sat_endpoints_ok_fut I obs s0"
     and sl: "\<forall>k\<in>{highest_out s0 ..< highest_tp s0}. (proj v, k) \<in> ooov\<alpha>"
     and sm: "seq s0 = 0 \<or> (proj v, seq s0 - 1) \<notin> ooov\<alpha>" using sats0wf s0in by auto
    show "sat_endpoints_ok_fut I obs' s"
      unfolding seq by (rule update_sat_time_step_eok_fut[OF wfobs sw se sl sm obs' notlit tslo tshi])
  next
    assume "s \<in> set kept" thus ?thesis using kepteok by blast
  next
    assume "s \<in> set upd" thus ?thesis using updeok by blast
  qed
qed


lemma insert_time_dom_fut:
  "(fst (insert_time Temporal.Future tp obs' I back_index sats_seqs) \<alpha>_key = None)
     = (\<alpha>_key \<notin> fst ` set back_index)"
  by (simp add: insert_time_def Let_def map_of_zip_map set_back_index_all_\<alpha>)

lemma insert_time_lookup_fut:
  assumes a: "sats_seqs \<alpha>_key = Some (inner, pseq)" and m: "\<alpha>_key \<in> fst ` set back_index"
  shows "fst (insert_time Temporal.Future tp obs' I back_index sats_seqs) \<alpha>_key
       = Some (map_of (zip (back_index_all_\<beta> \<alpha>_key back_index)
              (map (\<lambda>\<beta>. fst (case inner \<beta> of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Future sats obs' I))
                   (back_index_all_\<beta> \<alpha>_key back_index))), pseq)"
  using a m by (simp add: insert_time_def Let_def map_of_zip_map set_back_index_all_\<alpha> comp_def)


lemma get_pseq_run_maximal_fut:
  assumes inv: "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and dist: "distinct pseq"
  shows "low (get_pseq Temporal.Future tp pseq) = 0 \<or> (proj v, low (get_pseq Temporal.Future tp pseq) - 1) \<notin> ooov\<alpha>"
proof (cases "low (get_pseq Temporal.Future tp pseq) = 0")
  case True thus ?thesis by simp
next
  case False
  hence pos: "1 \<le> low (get_pseq Temporal.Future tp pseq)" by simp
  have "(proj v, low (get_pseq Temporal.Future tp pseq) - 1) \<notin> ooov\<alpha>"
  proof
    assume mem: "(proj v, low (get_pseq Temporal.Future tp pseq) - 1) \<in> ooov\<alpha>"
    have run: "\<forall>k. low (get_pseq Temporal.Future tp pseq) - 1 \<le> k \<and> k < tp \<longrightarrow> (proj v, k) \<in> ooov\<alpha>"
    proof (intro allI impI, elim conjE)
      fix k assume ks: "low (get_pseq Temporal.Future tp pseq) - 1 \<le> k" and ktp: "k < tp"
      show "(proj v, k) \<in> ooov\<alpha>"
      proof (cases "low (get_pseq Temporal.Future tp pseq) \<le> k")
        case True show ?thesis by (rule get_pseq_run_alpha_fut[where proj=proj and v=v, OF inv ktp True])
      next
        case False with ks have "k = low (get_pseq Temporal.Future tp pseq) - 1" by simp
        with mem show ?thesis by simp
      qed
    qed
    have "low (get_pseq Temporal.Future tp pseq) \<le> low (get_pseq Temporal.Future tp pseq) - 1"
      by (rule get_pseq_run_complete_fut[where proj=proj and v=v, OF inv dist run])
    thus False using pos by simp
  qed
  thus ?thesis by simp
qed

lemma compute_sat_Inl_seq_fut:
  assumes "compute_sat Temporal.Future i I obs pseq = (Inl seq_val, r)"
  shows "seq_val = Seq i (low (get_pseq Temporal.Future i pseq))"
  using assms by (auto simp: compute_sat_def Let_def split: if_splits)

lemma compute_sat_Inr_seqmax_fut:
  assumes inv: "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}" and dist: "distinct pseq"
    and cs: "compute_sat Temporal.Future i I obs pseq = (Inr sat, r)"
  shows "seq sat = 0 \<or> (proj v, seq sat - 1) \<notin> ooov\<alpha>"
proof -
  have "seq sat = low (get_pseq Temporal.Future i pseq)" using compute_sat_Inr_shape_fut[OF cs] by simp
  thus ?thesis using get_pseq_run_maximal_fut[where proj=proj and v=v, OF inv dist] by simp
qed

lemma compute_sat_Inl_seqmax_fut:
  assumes inv: "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}" and dist: "distinct pseq"
    and cs: "compute_sat Temporal.Future i I obs pseq = (Inl seq_val, r)"
  shows "sequence seq_val \<le> beta_tp seq_val \<and> (sequence seq_val = 0 \<or> (proj v, sequence seq_val - 1) \<notin> ooov\<alpha>)"
proof -
  have sv: "seq_val = Seq i (low (get_pseq Temporal.Future i pseq))" by (rule compute_sat_Inl_seq_fut[OF cs])
  have b1: "sequence seq_val \<le> beta_tp seq_val" using sv by (simp add: low_get_pseq_Future_le)
  have b2: "sequence seq_val = 0 \<or> (proj v, sequence seq_val - 1) \<notin> ooov\<alpha>"
    using sv get_pseq_run_maximal_fut[where proj=proj and v=v, OF inv dist] by simp
  show ?thesis using b1 b2 by simp
qed

lemma merge_sat_seqmax_fut:
  assumes "seq a = 0 \<or> (proj v, seq a - 1) \<notin> ooov\<alpha>" and "seq b = 0 \<or> (proj v, seq b - 1) \<notin> ooov\<alpha>"
  shows "seq (fst (merge_sat Temporal.Future a b)) = 0 \<or> (proj v, seq (fst (merge_sat Temporal.Future a b)) - 1) \<notin> ooov\<alpha>"
  using assms by (auto simp: merge_sat_def Let_def min_def)

lemma chain_merge_seqmax_fut:
  assumes "seq sat = 0 \<or> (proj v, seq sat - 1) \<notin> ooov\<alpha>"
      and "\<forall>s\<in>set xs. seq s = 0 \<or> (proj v, seq s - 1) \<notin> ooov\<alpha>"
  shows "seq (fst (chain_merge Temporal.Future sat xs acc)) = 0 \<or> (proj v, seq (fst (chain_merge Temporal.Future sat xs acc)) - 1) \<notin> ooov\<alpha>"
  using assms
proof (induct xs arbitrary: sat acc)
  case Nil thus ?case by simp
next
  case (Cons x xs)
  let ?sat' = "fst (merge_sat Temporal.Future sat x)"
  have xm: "seq x = 0 \<or> (proj v, seq x - 1) \<notin> ooov\<alpha>" using Cons.prems(2) by simp
  have cov': "seq ?sat' = 0 \<or> (proj v, seq ?sat' - 1) \<notin> ooov\<alpha>" by (rule merge_sat_seqmax_fut[where proj=proj and v=v, OF Cons.prems(1) xm])
  have eq: "fst (chain_merge Temporal.Future sat (x # xs) acc) = fst (chain_merge Temporal.Future ?sat' xs (List.union (snd (merge_sat Temporal.Future sat x)) acc))"
    by (simp add: case_prod_beta)
  have xsm: "\<forall>s\<in>set xs. seq s = 0 \<or> (proj v, seq s - 1) \<notin> ooov\<alpha>" using Cons.prems(2) by simp
  show ?case unfolding eq by (rule Cons.hyps[OF cov' xsm])
qed

lemma merge_sat_into_active_seqmax_fut:
  assumes sats: "\<forall>s\<in>set sats. seq s = 0 \<or> (proj v, seq s - 1) \<notin> ooov\<alpha>"
      and sat: "seq sat = 0 \<or> (proj v, seq sat - 1) \<notin> ooov\<alpha>"
  shows "\<forall>s\<in>set (fst (merge_sat_into_active Temporal.Future sat connects sats)). seq s = 0 \<or> (proj v, seq s - 1) \<notin> ooov\<alpha>"
proof -
  have sub: "\<And>P. set (map snd (takeWhile P (zip connects sats))) \<subseteq> set sats"
    by (auto dest!: set_takeWhileD simp: set_zip)
  have subd: "\<And>P Q. set (map snd (takeWhile P (dropWhile Q (zip connects sats)))) \<subseteq> set sats"
    by (auto dest!: set_takeWhileD set_dropWhileD simp: set_zip)
  have subp: "\<And>P Q. set (map snd (dropWhile P (dropWhile Q (zip connects sats)))) \<subseteq> set sats"
    by (auto dest!: set_dropWhileD simp: set_zip)
  let ?connects' = "map snd (takeWhile fst (dropWhile (\<lambda>p. \<not> fst p) (zip connects sats)))"
  have cm: "seq (fst (chain_merge Temporal.Future sat ?connects' [])) = 0 \<or> (proj v, seq (fst (chain_merge Temporal.Future sat ?connects' [])) - 1) \<notin> ooov\<alpha>"
    by (rule chain_merge_seqmax_fut[where proj=proj and v=v, OF sat]) (use sats subd in blast)
  show ?thesis
  proof (intro ballI)
    fix s assume sin: "s \<in> set (fst (merge_sat_into_active Temporal.Future sat connects sats))"
    from sin[unfolded merge_sat_into_active_def Let_def case_prod_beta fst_conv]
    have "s \<in> set (map snd (takeWhile (\<lambda>p. \<not> fst p) (zip connects sats))) \<or> s = fst (chain_merge Temporal.Future sat ?connects' []) \<or> s \<in> set (map snd (dropWhile fst (dropWhile (\<lambda>p. \<not> fst p) (zip connects sats))))"
      by auto
    then consider "s \<in> set sats" | "s = fst (chain_merge Temporal.Future sat ?connects' [])"
      using sub[of "\<lambda>p. \<not> fst p"] subp[of "fst" "\<lambda>p. \<not> fst p"] by blast
    then show "seq s = 0 \<or> (proj v, seq s - 1) \<notin> ooov\<alpha>"
    proof cases
      case 1 thus ?thesis using sats by simp
    next
      case 2 thus ?thesis using cm by simp
    qed
  qed
qed

lemma insert_into_active_inner_seqmax_fut:
  assumes sats: "\<forall>s\<in>set sats. seq s = 0 \<or> (proj v, seq s - 1) \<notin> ooov\<alpha>"
      and sat: "seq sat = 0 \<or> (proj v, seq sat - 1) \<notin> ooov\<alpha>"
  shows "\<forall>s\<in>set (fst (insert_into_active_inner Temporal.Future sats sat f)). seq s = 0 \<or> (proj v, seq s - 1) \<notin> ooov\<alpha>"
proof (cases "list_all Not (map (\<lambda>sa. is_connected Temporal.Future sat sa \<or> is_connected Temporal.Future sa sat) sats)")
  case True
  thus ?thesis unfolding insert_into_active_inner_def Let_def using sats sat by auto
next
  case False
  thus ?thesis unfolding insert_into_active_inner_def Let_def
    using merge_sat_into_active_seqmax_fut[where proj=proj and v=v, OF sats sat] by auto
qed


lemma insert_beta_in_sats_seqmax_fut:
  assumes inv: "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}" and dist: "distinct pseq"
    and amax: "\<forall>s\<in>set (active sats). seq s = 0 \<or> (proj v, seq s - 1) \<notin> ooov\<alpha>"
    and pmax: "\<forall>s\<in>set (parked sats). sequence s \<le> beta_tp s \<and> (sequence s = 0 \<or> (proj v, sequence s - 1) \<notin> ooov\<alpha>)"
  shows "(\<forall>s\<in>set (active (fst (insert_beta_in_sats sats Temporal.Future i I obs pseq))). seq s = 0 \<or> (proj v, seq s - 1) \<notin> ooov\<alpha>)
       \<and> (\<forall>s\<in>set (parked (fst (insert_beta_in_sats sats Temporal.Future i I obs pseq))). sequence s \<le> beta_tp s \<and> (sequence s = 0 \<or> (proj v, sequence s - 1) \<notin> ooov\<alpha>))"
proof -
  obtain res r where cs: "compute_sat Temporal.Future i I obs pseq = (res, r)" by fastforce
  show ?thesis
  proof (cases res)
    case (Inr sat_val)
    have satmax: "seq sat_val = 0 \<or> (proj v, seq sat_val - 1) \<notin> ooov\<alpha>" by (rule compute_sat_Inr_seqmax_fut[where proj=proj and v=v, OF inv dist cs[unfolded Inr]])
    have eq: "insert_beta_in_sats sats Temporal.Future i I obs pseq = insert_into_active Temporal.Future sats sat_val True"
      using cs Inr by (simp add: insert_beta_in_sats_def Let_def case_prod_beta)
    have actmax: "\<forall>s\<in>set (active (fst (insert_into_active Temporal.Future sats sat_val True))). seq s = 0 \<or> (proj v, seq s - 1) \<notin> ooov\<alpha>"
      using insert_into_active_inner_seqmax_fut[where proj=proj and v=v, OF amax satmax] by (simp add: insert_into_active_def case_prod_beta)
    have parkeq: "parked (fst (insert_into_active Temporal.Future sats sat_val True)) = parked sats"
      by (simp add: insert_into_active_def case_prod_beta)
    show ?thesis using eq actmax parkeq pmax by simp
  next
    case (Inl seq_val)
    have svmax: "sequence seq_val \<le> beta_tp seq_val \<and> (sequence seq_val = 0 \<or> (proj v, sequence seq_val - 1) \<notin> ooov\<alpha>)" by (rule compute_sat_Inl_seqmax_fut[where proj=proj and v=v, OF inv dist cs[unfolded Inl]])
    have eq: "insert_beta_in_sats sats Temporal.Future i I obs pseq = insert_into_parked sats seq_val"
      using cs Inl by (simp add: insert_beta_in_sats_def Let_def case_prod_beta)
    have acteq: "active (fst (insert_into_parked sats seq_val)) = active sats"
      by (simp add: insert_into_parked_def Let_def split: if_splits)
    have parksub: "set (parked (fst (insert_into_parked sats seq_val))) \<subseteq> insert seq_val (set (parked sats))"
      by (auto simp: insert_into_parked_def Let_def split: if_splits)
    have AC: "\<forall>s\<in>set (active (fst (insert_into_parked sats seq_val))). seq s = 0 \<or> (proj v, seq s - 1) \<notin> ooov\<alpha>"
      using acteq amax by simp
    have PK: "\<forall>s\<in>set (parked (fst (insert_into_parked sats seq_val))). sequence s \<le> beta_tp s \<and> (sequence s = 0 \<or> (proj v, sequence s - 1) \<notin> ooov\<alpha>)"
    proof
      fix s assume "s \<in> set (parked (fst (insert_into_parked sats seq_val)))"
      hence "s \<in> insert seq_val (set (parked sats))" using parksub by blast
      thus "sequence s \<le> beta_tp s \<and> (sequence s = 0 \<or> (proj v, sequence s - 1) \<notin> ooov\<alpha>)" using pmax svmax by auto
    qed
    show ?thesis unfolding eq using AC PK by simp
  qed
qed

lemma apply_updates_list_seqmax_fut:
  assumes "\<forall>s\<in>set sats. seq s = 0 \<or> (proj v, seq s - 1) \<notin> ooov\<alpha>"
      and "\<forall>s\<in>set updates. seq s = 0 \<or> (proj v, seq s - 1) \<notin> ooov\<alpha>"
  shows "\<forall>s\<in>set (fst (apply_updates_list Temporal.Future sats updates res)). seq s = 0 \<or> (proj v, seq s - 1) \<notin> ooov\<alpha>"
  using assms
proof (induct updates arbitrary: sats res)
  case Nil thus ?case by simp
next
  case (Cons x xs)
  obtain sats' res' where ii: "insert_into_active_inner Temporal.Future sats x False = (sats', res')" by fastforce
  have sx: "seq x = 0 \<or> (proj v, seq x - 1) \<notin> ooov\<alpha>" using Cons.prems(2) by simp
  have sats': "\<forall>s\<in>set sats'. seq s = 0 \<or> (proj v, seq s - 1) \<notin> ooov\<alpha>"
    using insert_into_active_inner_seqmax_fut[where proj=proj and v=v and f=False, OF Cons.prems(1) sx] ii by simp
  have xs: "\<forall>s\<in>set xs. seq s = 0 \<or> (proj v, seq s - 1) \<notin> ooov\<alpha>" using Cons.prems(2) by simp
  have eq: "fst (apply_updates_list Temporal.Future sats (x # xs) res) = fst (apply_updates_list Temporal.Future sats' xs (res @ res'))"
    using ii by (simp add: case_prod_beta)
  show ?case unfolding eq by (rule Cons.hyps[OF sats' xs])
qed


lemma split_active_time_seqmax_fut:
  assumes "\<forall>s\<in>set sats. seq s = 0 \<or> (proj v, seq s - 1) \<notin> ooov\<alpha>"
      and "\<forall>s\<in>set old. seq s = 0 \<or> (proj v, seq s - 1) \<notin> ooov\<alpha>"
      and "\<forall>s\<in>set new. seq s = 0 \<or> (proj v, seq s - 1) \<notin> ooov\<alpha>"
  shows "(\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Future sats old new acc obs' I)). seq s = 0 \<or> (proj v, seq s - 1) \<notin> ooov\<alpha>)
       \<and> (\<forall>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Future sats old new acc obs' I))). seq s = 0 \<or> (proj v, seq s - 1) \<notin> ooov\<alpha>)"
  using assms
proof (induct sats arbitrary: old new acc)
  case Nil thus ?case by simp
next
  case (Cons sat xs)
  let ?prev = "qual_band_fut I obs' (lowest_tp sat) (Ranges.Range (seq sat) (highest_tp sat))"
  let ?curr = "qual_band_fut I obs' (highest_tp sat) (Ranges.Range (seq sat) (highest_tp sat))"
  have p1: "\<forall>s\<in>set xs. seq s = 0 \<or> (proj v, seq s - 1) \<notin> ooov\<alpha>" using Cons.prems(1) by simp
  show ?case
  proof (cases "new_output_fut sat ?prev \<or> new_output_fut sat ?curr")
    case True
    obtain sat' out where us: "update_sat Temporal.Future sat ?prev ?curr = (sat', out)" by fastforce
    have ss: "seq sat' = seq sat" using us update_sat_seq[of Temporal.Future sat ?prev ?curr] by simp
    have seq': "seq sat' = 0 \<or> (proj v, seq sat' - 1) \<notin> ooov\<alpha>" using ss Cons.prems(1) by simp
    have p3: "\<forall>s\<in>set (sat' # new). seq s = 0 \<or> (proj v, seq s - 1) \<notin> ooov\<alpha>" using Cons.prems(3) seq' by simp
    have eq: "split_on_opt_time_active Temporal.Future (sat # xs) old new acc obs' I = split_on_opt_time_active Temporal.Future xs old (sat' # new) (List.remdups (out @ acc)) obs' I"
      using True us by (simp add: Let_def case_prod_beta)
    show ?thesis unfolding eq by (rule Cons.hyps[OF p1 Cons.prems(2) p3])
  next
    case False
    have p2: "\<forall>s\<in>set (old @ [sat]). seq s = 0 \<or> (proj v, seq s - 1) \<notin> ooov\<alpha>" using Cons.prems(1,2) by simp
    have eq: "split_on_opt_time_active Temporal.Future (sat # xs) old new acc obs' I = split_on_opt_time_active Temporal.Future xs (old @ [sat]) new acc obs' I"
      using False by (simp add: Let_def)
    show ?thesis unfolding eq by (rule Cons.hyps[OF p1 p2 Cons.prems(3)])
  qed
qed


lemma split_passive_time_seqmax_fut:
  assumes inv': "set pseq' = {j. (proj v, j) \<in> ooov\<alpha>}"
      and dist': "distinct pseq'"
  shows "(\<forall>s\<in>set xs. sequence s = low (get_pseq Temporal.Future (beta_tp s) pseq')) \<Longrightarrow>
         (\<forall>s\<in>set new. seq s = 0 \<or> (proj v, seq s - 1) \<notin> ooov\<alpha>) \<Longrightarrow>
         (\<forall>s\<in>set old. sequence s \<le> beta_tp s \<and> (sequence s = 0 \<or> (proj v, sequence s - 1) \<notin> ooov\<alpha>)) \<Longrightarrow>
         (\<forall>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Future xs old new acc obs I))). seq s = 0 \<or> (proj v, seq s - 1) \<notin> ooov\<alpha>)
       \<and> (\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Future xs old new acc obs I)). sequence s \<le> beta_tp s \<and> (sequence s = 0 \<or> (proj v, sequence s - 1) \<notin> ooov\<alpha>))"
proof (induction xs arbitrary: old new acc)
  case Nil thus ?case by simp
next
  case (Cons s xs)
  from Cons.prems(1) have seqrs: "sequence s = low (get_pseq Temporal.Future (beta_tp s) pseq')"
    and restseqr: "\<forall>s'\<in>set xs. sequence s' = low (get_pseq Temporal.Future (beta_tp s') pseq')" by auto
  have tpS: "sequence s \<le> beta_tp s" using seqrs by (simp add: low_get_pseq_Future_le)
  have gp_eq: "get_pseq Temporal.Future (beta_tp s) [sequence s ..< Suc (beta_tp s)] = get_pseq Temporal.Future (beta_tp s) pseq'"
  proof -
    have "get_pseq Temporal.Future (beta_tp s) [sequence s ..< Suc (beta_tp s)] = Range (sequence s) (beta_tp s)" by (rule get_pseq_upt_fut[OF tpS])
    also have "... = Range (low (get_pseq Temporal.Future (beta_tp s) pseq')) (beta_tp s)" using seqrs by simp
    also have "... = get_pseq Temporal.Future (beta_tp s) pseq'" by (simp add: get_pseq_def)
    finally show ?thesis .
  qed
  have cs_eq: "compute_sat Temporal.Future (beta_tp s) I obs [sequence s ..< Suc (beta_tp s)] = compute_sat Temporal.Future (beta_tp s) I obs pseq'"
    by (simp add: compute_sat_def gp_eq del: upt_Suc)
  obtain seq_sat out where cs: "compute_sat Temporal.Future (beta_tp s) I obs [sequence s ..< Suc (beta_tp s)] = (seq_sat, out)"
    by (cases "compute_sat Temporal.Future (beta_tp s) I obs [sequence s ..< Suc (beta_tp s)]") auto
  show ?case
  proof (cases seq_sat)
    case (Inr sat_val)
    have cs_pseq: "compute_sat Temporal.Future (beta_tp s) I obs pseq' = (Inr sat_val, out)" using cs cs_eq Inr by simp
    have "seq sat_val = low (get_pseq Temporal.Future (beta_tp s) pseq')" using compute_sat_Inr_shape_fut[OF cs_pseq] by simp
    hence svmax: "seq sat_val = 0 \<or> (proj v, seq sat_val - 1) \<notin> ooov\<alpha>" using get_pseq_run_maximal_fut[where proj=proj and v=v, OF inv' dist'] by simp
    have new': "\<forall>s\<in>set (sat_val # new). seq s = 0 \<or> (proj v, seq s - 1) \<notin> ooov\<alpha>" using svmax Cons.prems(2) by auto
    show ?thesis using Cons.IH[OF restseqr new' Cons.prems(3)] cs Inr by (simp add: Let_def)
  next
    case (Inl seq_val)
    have cs_pseq: "compute_sat Temporal.Future (beta_tp s) I obs pseq' = (Inl seq_val, out)" using cs cs_eq Inl by simp
    have sv: "seq_val = Seq (beta_tp s) (low (get_pseq Temporal.Future (beta_tp s) pseq'))" using compute_sat_Inl_seq_fut[OF cs_pseq] by simp
    have svmax: "sequence seq_val = 0 \<or> (proj v, sequence seq_val - 1) \<notin> ooov\<alpha>" using sv get_pseq_run_maximal_fut[where proj=proj and v=v, OF inv' dist'] by simp
    have svtp: "sequence seq_val \<le> beta_tp seq_val" using sv by (simp add: low_get_pseq_Future_le)
    have old': "\<forall>s\<in>set (old @ [seq_val]). sequence s \<le> beta_tp s \<and> (sequence s = 0 \<or> (proj v, sequence s - 1) \<notin> ooov\<alpha>)" using svmax svtp Cons.prems(3) by auto
    show ?thesis using Cons.IH[OF restseqr Cons.prems(2) old'] cs Inl by (simp add: Let_def)
  qed
qed


lemma update_sats_time_seqmax_ready_fut:
  assumes aM:    "\<forall>s\<in>set (active sats). seq s = 0 \<or> (proj v, seq s - 1) \<notin> ooov\<alpha>"
      and seqr:  "\<forall>s\<in>set (parked sats). sequence s = low (get_pseq Temporal.Future (beta_tp s) pseq')"
      and inv':  "set pseq' = {j. (proj v, j) \<in> ooov\<alpha>}"
      and dist': "distinct pseq'"
  shows "active_seq_maximal_fut proj ooov\<alpha> v (fst (update_sats_time Temporal.Future sats obs' I))
       \<and> parked_seq_maximal_fut proj ooov\<alpha> v (fst (update_sats_time Temporal.Future sats obs' I))"
proof -
  have act: "(\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I)). seq s = 0 \<or> (proj v, seq s - 1) \<notin> ooov\<alpha>)
           \<and> (\<forall>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I))). seq s = 0 \<or> (proj v, seq s - 1) \<notin> ooov\<alpha>)"
    by (rule split_active_time_seqmax_fut[where proj=proj and v=v, OF aM]) auto
  have pass: "(\<forall>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Future (parked sats) [] [] [] obs' I))). seq s = 0 \<or> (proj v, seq s - 1) \<notin> ooov\<alpha>)
            \<and> (\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Future (parked sats) [] [] [] obs' I)). sequence s \<le> beta_tp s \<and> (sequence s = 0 \<or> (proj v, sequence s - 1) \<notin> ooov\<alpha>))"
    by (rule split_passive_time_seqmax_fut[where proj=proj and v=v, OF inv' dist' seqr]) auto
  obtain parked' unparked outp where sp: "split_on_opt_time_passive Temporal.Future (parked sats) [] [] [] obs' I = (parked', unparked, outp)"
    by (cases "split_on_opt_time_passive Temporal.Future (parked sats) [] [] [] obs' I") auto
  obtain kept updated outa where sa: "split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I = (kept, updated, outa)"
    by (cases "split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I") auto
  obtain nact outaa where au: "apply_updates_list Temporal.Future kept (unparked @ updated) [] = (nact, outaa)"
    by (cases "apply_updates_list Temporal.Future kept (unparked @ updated) []") auto
  have keptM: "\<forall>s\<in>set kept. seq s = 0 \<or> (proj v, seq s - 1) \<notin> ooov\<alpha>" using act sa by simp
  have updsM: "\<forall>s\<in>set (unparked @ updated). seq s = 0 \<or> (proj v, seq s - 1) \<notin> ooov\<alpha>" using act pass sa sp by auto
  have nactM: "\<forall>s\<in>set nact. seq s = 0 \<or> (proj v, seq s - 1) \<notin> ooov\<alpha>"
    using apply_updates_list_seqmax_fut[where proj=proj and v=v and res="[]", OF keptM updsM] au by simp
  have parkedM: "\<forall>s\<in>set parked'. sequence s \<le> beta_tp s \<and> (sequence s = 0 \<or> (proj v, sequence s - 1) \<notin> ooov\<alpha>)" using pass sp by simp
  have res: "fst (update_sats_time Temporal.Future sats obs' I) = Sats nact parked'"
    using sp sa au by (simp add: update_sats_time_def Let_def case_prod_beta)
  show ?thesis using nactM parkedM unfolding res by (simp add: active_seq_maximal_fut_def parked_seq_maximal_fut_def)
qed


lemma pseq_fn_sat_ready_fut:
  assumes inv': "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>'}"
      and dist': "distinct pseq'"
      and sub:   "ooov\<alpha> \<subseteq> ooov\<alpha>'"
      and run:   "\<forall>k\<in>{seq s0 ..< lowest_tp s0}. (proj v, k) \<in> ooov\<alpha>"
  shows "seq (pseq_fn_sat Temporal.Future s0 pseq') = low (get_pseq Temporal.Future (lowest_tp s0) pseq')"
proof -
  let ?b = "lowest_tp s0"
  let ?R = "low (get_pseq Temporal.Future ?b pseq')"
  have run': "\<forall>m. seq s0 \<le> m \<and> m < ?b \<longrightarrow> (proj v, m) \<in> ooov\<alpha>'" using run sub by auto
  have "?R \<le> seq s0" using run' by (rule get_pseq_run_complete_fut[where proj=proj and v=v, OF inv' dist'])
  hence "min (seq s0) ?R = ?R" by simp
  thus ?thesis by (simp add: pseq_fn_sat_def Let_def)
qed

lemma pseq_fn_sat_seqmax_fut:
  assumes inv': "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>'}"
      and dist': "distinct pseq'"
      and sub:   "ooov\<alpha> \<subseteq> ooov\<alpha>'"
      and run:   "\<forall>k\<in>{seq s0 ..< lowest_tp s0}. (proj v, k) \<in> ooov\<alpha>"
  shows "seq (pseq_fn_sat Temporal.Future s0 pseq') = 0 \<or> (proj v, seq (pseq_fn_sat Temporal.Future s0 pseq') - 1) \<notin> ooov\<alpha>'"
  using pseq_fn_sat_ready_fut[where proj=proj and v=v, OF inv' dist' sub run]
        get_pseq_run_maximal_fut[where proj=proj and v=v, OF inv' dist'] by simp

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

text \<open>⭐ THE CAPSTONE — until_op_steps (verdict-set-correctness core, dual of since_op_steps).
  Constructed; proof deferred to the Future operator-correctness toolkit (the big mirror grind).
  The watermark-dependent valid_outputs/valid_Adv are OMITTED here: Until outputs sit at the EARLIEST
  run tp i \<le> anchor j, so they are NOT bounded below by min wm (unlike Since) — the correct bound is
  the future-looking wm(Until) Inf (= 0 under eager-\<infinity>). That bound is discharged via UNTIL_delta_wm_core below.\<close>
lemma UNTIL_delta_wm_core:
  assumes wf: "wf_obs_seq obs"
      and jm: "m \<le> j" and w0j: "w0 \<le> j"
      and q: "tp_qualifies I obs m j"
  shows "wm_until_op I obs w0 \<le> m"
proof -
  have qr: "snd (approximate_ts j obs) \<le> enat (fst (approximate_ts m obs)) + right I"
    using q by (simp add: tp_qualifies_def)
  have mem_set: "\<forall>l < w0. enat (fst (approximate_ts l obs)) \<le> snd (approximate_ts m obs) + right I"
  proof (intro allI impI)
    fix l assume "l < w0"
    hence lj: "l \<le> j" using w0j by simp
    have "enat (fst (approximate_ts l obs)) \<le> enat (fst (approximate_ts j obs))"
      using conjunct1[OF approximate_ts_mono[OF wf lj]] by simp
    also have "\<dots> \<le> snd (approximate_ts j obs)" by (rule approximate_ts_lo_le_hi[OF wf])
    also have "\<dots> \<le> enat (fst (approximate_ts m obs)) + right I" by (rule qr)
    also have "\<dots> \<le> snd (approximate_ts m obs) + right I"
      using approximate_ts_lo_le_hi[OF wf] by (simp add: add_right_mono)
    finally show "enat (fst (approximate_ts l obs)) \<le> snd (approximate_ts m obs) + right I" .
  qed
  have "m \<in> {x. \<forall>l < w0. enat (fst (approximate_ts l obs)) \<le> snd (approximate_ts x obs) + right I}"
    using mem_set by simp
  thus ?thesis unfolding wm_until_op_def by (rule wellorder_Inf_le1)
qed

lemma UNTIL_Ainsert_delta_wm:
  assumes wf: "wf_obs_seq obs"
      and mem: "(w', m) \<in> UNTIL I obs attrs (insert (v, i) A) B - UNTIL I obs attrs A B"
      and le: "w0 \<le> i"
  shows "wm_until_op I obs w0 \<le> m"
proof -
  from mem have inU: "(w', m) \<in> UNTIL I obs attrs (insert (v, i) A) B"
    and notU: "(w', m) \<notin> UNTIL I obs attrs A B" by auto
  from inU obtain j where jm: "m \<le> j" and jB: "(w', j) \<in> B"
    and chain: "\<forall>k \<in> {m ..< j}. (perm_tuple (attrs 2) (attrs 1) w', k) \<in> insert (v, i) A"
    and q: "tp_qualifies I obs m j" by (auto simp: UNTIL_def)
  have "\<exists>k \<in> {m ..< j}. (perm_tuple (attrs 2) (attrs 1) w', k) = (v, i)"
  proof (rule ccontr)
    assume "\<not> (\<exists>k \<in> {m ..< j}. (perm_tuple (attrs 2) (attrs 1) w', k) = (v, i))"
    hence "\<forall>k \<in> {m ..< j}. (perm_tuple (attrs 2) (attrs 1) w', k) \<in> A" using chain by auto
    hence "(w', m) \<in> UNTIL I obs attrs A B" using jm jB q by (auto simp: UNTIL_def)
    thus False using notU by simp
  qed
  then obtain k where kmj: "k \<in> {m ..< j}" and ki: "(perm_tuple (attrs 2) (attrs 1) w', k) = (v, i)" by auto
  have "k = i" using ki by simp
  hence "w0 \<le> j" using le kmj by auto
  thus ?thesis using UNTIL_delta_wm_core[OF wf jm _ q] by simp
qed

lemma UNTIL_Binsert_delta_wm:
  assumes wf: "wf_obs_seq obs"
      and mem: "(w', m) \<in> UNTIL I obs attrs A (insert (v, i) B) - UNTIL I obs attrs A B"
      and le: "w0 \<le> i"
  shows "wm_until_op I obs w0 \<le> m"
proof -
  from mem have inU: "(w', m) \<in> UNTIL I obs attrs A (insert (v, i) B)"
    and notU: "(w', m) \<notin> UNTIL I obs attrs A B" by auto
  from inU obtain j where jm: "m \<le> j" and jB: "(w', j) \<in> insert (v, i) B"
    and chain: "\<forall>k \<in> {m ..< j}. (perm_tuple (attrs 2) (attrs 1) w', k) \<in> A"
    and q: "tp_qualifies I obs m j" by (auto simp: UNTIL_def)
  have "(w', j) = (v, i)"
  proof (rule ccontr)
    assume "(w', j) \<noteq> (v, i)"
    hence "(w', j) \<in> B" using jB by auto
    hence "(w', m) \<in> UNTIL I obs attrs A B" using jm chain q by (auto simp: UNTIL_def)
    thus False using notU by simp
  qed
  hence "j = i" by simp
  hence "w0 \<le> j" using le by simp
  thus ?thesis using UNTIL_delta_wm_core[OF wf jm _ q] by simp
qed

lemma UNTIL_TS_delta_wm:
  assumes wf: "wf_obs_seq obs"
      and wf': "wf_obs_seq obs'"
      and obs'_def: "obs' = insert_into_obsseq k i obs"
      and notlit: "\<And>t. obs ! (find_index_obs k compare_tp obs) \<noteq> Literal k t"
      and tslo: "fst (to_ts_range (obs ! (find_index_obs k compare_tp obs))) \<le> i"
      and tshi: "enat i \<le> snd (to_ts_range (obs ! (find_index_obs k compare_tp obs)))"
      and compl: "\<forall>p < w0. \<exists>t. find (inside_tp p) obs = Some (Literal p t)"
      and stab: "wm_until_op I obs w0 = wm_until_op I obs' w0"
      and mem: "(w', m) \<in> UNTIL I obs' attrs A B - UNTIL I obs attrs A B"
  shows "wm_until_op I obs w0 \<le> m"
proof -
  from mem have inU': "(w', m) \<in> UNTIL I obs' attrs A B" and notU: "(w', m) \<notin> UNTIL I obs attrs A B" by auto
  from inU' obtain j where jm: "m \<le> j" and jB: "(w', j) \<in> B"
    and chain: "\<forall>l \<in> {m ..< j}. (perm_tuple (attrs 2) (attrs 1) w', l) \<in> A"
    and q': "tp_qualifies I obs' m j" by (auto simp: UNTIL_def)
  have preq: "\<And>p. p < w0 \<Longrightarrow> approximate_ts p obs' = approximate_ts p obs"
  proof -
    fix p assume pw: "p < w0"
    then obtain t where lp: "find (inside_tp p) obs = Some (Literal p t)" using compl by blast
    have ap: "approximate_ts p obs = to_ts_range (Literal p t)" unfolding approximate_ts_def using lp by simp
    have exact: "snd (approximate_ts p obs) = enat (fst (approximate_ts p obs))" unfolding ap by simp
    show "approximate_ts p obs' = approximate_ts p obs"
      unfolding obs'_def by (rule approximate_ts_insert_exact[OF wf notlit tslo tshi exact])
  qed
  have jw: "w0 \<le> j"
  proof (rule ccontr)
    assume "\<not> w0 \<le> j" hence jlt: "j < w0" by simp
    hence mlt: "m < w0" using jm by simp
    have q: "tp_qualifies I obs m j"
      using q' preq[OF mlt] preq[OF jlt] by (simp add: tp_qualifies_def)
    have "(w', m) \<in> UNTIL I obs attrs A B" using jm jB chain q by (auto simp: UNTIL_def)
    thus False using notU by simp
  qed
  show ?thesis using stab UNTIL_delta_wm_core[OF wf' jm jw q'] by simp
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
      using conjunct1[OF approximate_ts_mono[OF wf lj]] by simp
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

lemma oooverdicts_Until_qualifies:
  assumes refl: "obs_reflects_trace \<pi> obs"
      and fv: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>"
  shows "oooverdicts \<pi> (Until \<alpha> I \<beta>)
       = (\<lambda>(v, i). (perm_tuple (fv_tra \<beta>) (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) v, i)) `
         {(v, i). \<exists>j\<ge>i. (v, j) \<in> oooverdicts \<pi> \<beta>
            \<and> (\<forall>k\<in>{i..<j}. (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<in> oooverdicts \<pi> \<alpha>)
            \<and> tp_qualifies I obs i j}"
proof -
  have setsu: "set (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) = set (fv_tra \<beta>)"
    using fv by (auto simp: sane_union_def)
  have set\<alpha>\<beta>: "set (fv_tra \<alpha>) \<subseteq> set (fv_tra \<beta>)" using fv by simp
  have subsu: "set (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) \<subseteq> set (fv_tra \<beta>)" using setsu by simp
  have fvS: "fv_tra (Until \<alpha> I \<beta>) = sane_union (fv_tra \<alpha>) (fv_tra \<beta>)" by (simp add: fv_tra_def)
  show ?thesis
  proof (intro equalityI subsetI)
    fix x assume "x \<in> oooverdicts \<pi> (Until \<alpha> I \<beta>)"
    then obtain w i where xeq: "x = (map (the \<circ> w) (fv_tra (Until \<alpha> I \<beta>)), i)"
      and mon: "ooomon \<pi> w i (Until \<alpha> I \<beta>)" and dm: "FV_tra (Until \<alpha> I \<beta>) \<subseteq> dom w"
      unfolding oooverdicts_def by blast
    have dm\<beta>: "FV_tra \<beta> \<subseteq> dom w" and dm\<alpha>: "FV_tra \<alpha> \<subseteq> dom w" using dm fv by auto
    from mon obtain j where ji: "i \<le> j"
      and win: "\<forall>\<tau> \<tau>'. ooolower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> oooupper \<pi> i \<longrightarrow>
                 ooolower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> oooupper \<pi> j \<longrightarrow> mem (\<tau>' - \<tau>) I"
      and mon\<beta>: "ooomon \<pi> w j \<beta>" and chain: "\<forall>k \<in> {i ..< j}. ooomon \<pi> w k \<alpha>" by auto
    define v where "v = map (the \<circ> w) (fv_tra \<beta>)"
    have v\<beta>: "(v, j) \<in> oooverdicts \<pi> \<beta>" unfolding oooverdicts_def v_def using mon\<beta> dm\<beta> by blast
    have permv: "perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v = map (the \<circ> w) (fv_tra \<alpha>)"
      unfolding v_def by (rule perm_tuple_restrict[OF set\<alpha>\<beta>])
    have chain': "\<forall>k\<in>{i..<j}. (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<in> oooverdicts \<pi> \<alpha>"
    proof (intro ballI)
      fix k assume "k \<in> {i..<j}"
      hence "ooomon \<pi> w k \<alpha>" using chain by auto
      thus "(perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<in> oooverdicts \<pi> \<alpha>"
        unfolding permv oooverdicts_def using dm\<alpha> by blast
    qed
    have q: "tp_qualifies I obs i j" using tp_qualifies_window[OF refl] win by blast
    have permu: "perm_tuple (fv_tra \<beta>) (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) v
               = map (the \<circ> w) (fv_tra (Until \<alpha> I \<beta>))"
      unfolding v_def fvS by (rule perm_tuple_restrict[OF subsu])
    show "x \<in> (\<lambda>(v, i). (perm_tuple (fv_tra \<beta>) (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) v, i)) `
         {(v, i). \<exists>j\<ge>i. (v, j) \<in> oooverdicts \<pi> \<beta>
            \<and> (\<forall>k\<in>{i..<j}. (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<in> oooverdicts \<pi> \<alpha>)
            \<and> tp_qualifies I obs i j}"
      unfolding xeq using ji v\<beta> chain' q permu by (auto intro!: image_eqI[of _ _ "(v, i)"])
  next
    fix x assume "x \<in> (\<lambda>(v, i). (perm_tuple (fv_tra \<beta>) (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) v, i)) `
         {(v, i). \<exists>j\<ge>i. (v, j) \<in> oooverdicts \<pi> \<beta>
            \<and> (\<forall>k\<in>{i..<j}. (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<in> oooverdicts \<pi> \<alpha>)
            \<and> tp_qualifies I obs i j}"
    then obtain v i j where xeq: "x = (perm_tuple (fv_tra \<beta>) (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) v, i)"
      and ji: "i \<le> j" and v\<beta>: "(v, j) \<in> oooverdicts \<pi> \<beta>"
      and chain: "\<forall>k\<in>{i..<j}. (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<in> oooverdicts \<pi> \<alpha>"
      and q: "tp_qualifies I obs i j" by auto
    from v\<beta> obtain w' where veq: "v = map (the \<circ> w') (fv_tra \<beta>)"
      and mon\<beta>: "ooomon \<pi> w' j \<beta>" and dm\<beta>: "FV_tra \<beta> \<subseteq> dom w'"
      unfolding oooverdicts_def by blast
    have dm\<alpha>: "FV_tra \<alpha> \<subseteq> dom w'" using dm\<beta> fv by auto
    have permv: "perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v = map (the \<circ> w') (fv_tra \<alpha>)"
      unfolding veq by (rule perm_tuple_restrict[OF set\<alpha>\<beta>])
    have chainw: "\<forall>k \<in> {i ..< j}. ooomon \<pi> w' k \<alpha>"
    proof (intro ballI)
      fix k assume "k \<in> {i ..< j}"
      hence "(map (the \<circ> w') (fv_tra \<alpha>), k) \<in> oooverdicts \<pi> \<alpha>" using chain permv by auto
      then obtain wk where tup: "map (the \<circ> wk) (fv_tra \<alpha>) = map (the \<circ> w') (fv_tra \<alpha>)"
        and monk: "ooomon \<pi> wk k \<alpha>" and dmk: "FV_tra \<alpha> \<subseteq> dom wk"
        unfolding oooverdicts_def by force
      have agree: "\<forall>y \<in> FV_tra \<alpha>. wk y = w' y"
      proof
        fix y assume yin: "y \<in> FV_tra \<alpha>"
        hence ymem: "y \<in> set (fv_tra \<alpha>)" by simp
        have "the (wk y) = the (w' y)" using tup ymem by auto
        moreover obtain a where "wk y = Some a" using dmk yin by blast
        moreover obtain b where "w' y = Some b" using dm\<alpha> yin by blast
        ultimately show "wk y = w' y" by simp
      qed
      show "ooomon \<pi> w' k \<alpha>" using monk ooomon_cong[OF agree] by blast
    qed
    have win: "\<forall>\<tau> \<tau>'. ooolower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> oooupper \<pi> i \<longrightarrow>
                 ooolower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> oooupper \<pi> j \<longrightarrow> mem (\<tau>' - \<tau>) I"
      using tp_qualifies_window[OF refl] q by blast
    have mon: "ooomon \<pi> w' i (Until \<alpha> I \<beta>)" using ji win mon\<beta> chainw by auto
    have dmS: "FV_tra (Until \<alpha> I \<beta>) \<subseteq> dom w'" using dm\<beta> fv by auto
    have permu: "perm_tuple (fv_tra \<beta>) (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) v
               = map (the \<circ> w') (fv_tra (Until \<alpha> I \<beta>))"
      unfolding veq fvS by (rule perm_tuple_restrict[OF subsu])
    show "x \<in> oooverdicts \<pi> (Until \<alpha> I \<beta>)"
      unfolding xeq permu oooverdicts_def using mon dmS by blast
  qed
qed


lemma oooverdicts_Until_UNTIL:
  assumes refl: "obs_reflects_trace \<pi> obs"
      and fv: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>"
      and a1: "attrs 1 = fv_tra \<alpha>" and a2: "attrs 2 = fv_tra \<beta>"
  shows "oooverdicts \<pi> (Until \<alpha> I \<beta>)
       = (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) ` UNTIL I obs attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)"
  unfolding oooverdicts_Until_qualifies[OF refl fv] UNTIL_def a1 a2 ..


text \<open>=== relocated from NegativeTemporal.thy: mode-generic live invariant + Future cleaner lemmas (negative operators now inherit these from here) ===\<close>

definition live_tp :: "tp \<Rightarrow> Interval.\<I> \<Rightarrow> obs_seq \<Rightarrow> tp \<Rightarrow> bool" where
  "live_tp m I obs n \<longleftrightarrow>
     \<not> (n < m \<and> enat (fst (approximate_ts n obs)) + right I < enat (fst (approximate_ts m obs)))"

definition "wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> v sats \<longleftrightarrow>
  (\<forall>s \<in> set (active sats). wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v s) \<and>
  sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (active sats) \<and>
  sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) (parked sats) \<and>
  \<not> overlap (active sats) Temporal.Future \<and>
  (\<forall>s \<in> set (active sats). sat_endpoints_ok_fut I obs s) \<and>
  (\<forall>s \<in> set (parked sats). \<forall>k \<in> {sequence s ..< beta_tp s}. (proj v, k) \<in> ooov\<alpha>) \<and>
  (\<forall>s \<in> set (parked sats). (v, beta_tp s) \<in> ooov\<beta>) \<and>
  (\<forall>i j. (v, i, j) \<in> SEQ_fut proj ooov\<alpha> {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j} \<longrightarrow>
    (if \<exists>i'. (v, i', j) \<in> SEQ_fut proj ooov\<alpha> {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j} \<and> tp_qualifies I obs i' j
     then \<exists>s \<in> set (active sats). j \<in> {lowest_tp s..highest_tp s}
     else \<exists>s \<in> set (parked sats). beta_tp s = j)) \<and>
  (\<forall>s \<in> set (active sats). \<forall>k \<in> {highest_out s ..< highest_tp s}. (proj v, k) \<in> ooov\<alpha>) \<and>
  (\<forall>s \<in> set (active sats). m \<le> highest_tp s) \<and>
  (\<forall>s \<in> set (parked sats). m \<le> beta_tp s)"

lemma clean_up_sats_Future_active_list:
  "clean_up_sats Temporal.Future m' I obs v sats = Some (v, sats') \<Longrightarrow>
   active sats' = filter (\<lambda>s. m' \<le> highest_tp s) (active sats)"
  by (auto simp: clean_up_sats_def Let_def not_less split: if_splits)

lemma clean_up_sats_Future_parked_list:
  "clean_up_sats Temporal.Future m' I obs v sats = Some (v, sats') \<Longrightarrow>
   parked sats' = filter (\<lambda>s. m' \<le> beta_tp s) (parked sats)"
  by (auto simp: clean_up_sats_def Let_def not_less split: if_splits)

lemma overlap_filter_nov_fut:
  assumes wfa:   "\<forall>x\<in>set sats. wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v x"
      and srt:   "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) sats"
      and nov:   "\<not> overlap sats Temporal.Future"
      and wfobs: "wf_obs_seq obs"
  shows "\<not> overlap (filter P sats) Temporal.Future"
proof -
  have ga: "sorted_wrt (\<lambda>a b. highest_out a + 1 < lowest_out b) sats"
    by (rule out_gap_srt_fut[OF wfa srt nov wfobs])
  have gf: "sorted_wrt (\<lambda>a b. highest_out a + 1 < lowest_out b) (filter P sats)"
    by (rule sorted_wrt_filter_keep[OF ga])
  have wff: "\<forall>x\<in>set (filter P sats). wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v x" using wfa by auto
  show ?thesis by (rule out_gap_imp_no_overlap_fut[OF wff gf])
qed

lemma clean_up_sats_preserves_wf_Sats_fut_live:
  assumes wf: "wf_obs_seq obs" and le: "m \<le> m'"
      and wfS: "wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> v sats"
      and cu: "clean_up_sats Temporal.Future m' I obs v sats = Some (v, sats')"
  shows "wf_Sats_fut_live m' proj I obs ooov\<alpha> ooov\<beta> v sats'"
proof -
  have c1: "\<forall>s\<in>set (active sats). wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v s"
   and c2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (active sats)"
   and c3: "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) (parked sats)"
   and c4: "\<not> overlap (active sats) Temporal.Future"
   and c5: "\<forall>s\<in>set (active sats). sat_endpoints_ok_fut I obs s"
   and c6: "\<forall>s\<in>set (parked sats). \<forall>k\<in>{sequence s ..< beta_tp s}. (proj v, k) \<in> ooov\<alpha>"
   and c7: "\<forall>s\<in>set (parked sats). (v, beta_tp s) \<in> ooov\<beta>"
   and c9: "\<forall>s\<in>set (active sats). \<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> ooov\<alpha>"
    using wfS unfolding wf_Sats_fut_live_def by simp_all
  have c8: "\<forall>i j. (v, i, j) \<in> SEQ_fut proj ooov\<alpha> {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j} \<longrightarrow>
     (if \<exists>i'. (v, i', j) \<in> SEQ_fut proj ooov\<alpha> {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j} \<and> tp_qualifies I obs i' j
      then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
      else \<exists>s\<in>set (parked sats). beta_tp s = j)"
    using wfS unfolding wf_Sats_fut_live_def by blast
  have actL: "active sats' = filter (\<lambda>s. m' \<le> highest_tp s) (active sats)"
    by (rule clean_up_sats_Future_active_list[OF cu])
  have parkL: "parked sats' = filter (\<lambda>s. m' \<le> beta_tp s) (parked sats)"
    by (rule clean_up_sats_Future_parked_list[OF cu])
  show ?thesis unfolding wf_Sats_fut_live_def
  proof (intro conjI)
    show "\<forall>s\<in>set (active sats'). wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v s" using c1 actL by auto
    show "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (active sats')"
      using actL sorted_wrt_filter_keep[OF c2] by simp
    show "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) (parked sats')"
      using parkL sorted_wrt_filter_keep[OF c3] by simp
    show "\<not> overlap (active sats') Temporal.Future"
      using actL overlap_filter_nov_fut[OF c1 c2 c4 wf] by simp
    show "\<forall>s\<in>set (active sats'). sat_endpoints_ok_fut I obs s" using c5 actL by auto
    show "\<forall>s\<in>set (parked sats'). \<forall>k\<in>{sequence s ..< beta_tp s}. (proj v, k) \<in> ooov\<alpha>"
      using c6 parkL by auto
    show "\<forall>s\<in>set (parked sats'). (v, beta_tp s) \<in> ooov\<beta>" using c7 parkL by auto
    show "\<forall>i j. (v, i, j) \<in> SEQ_fut proj ooov\<alpha> {(b, j). (b, j) \<in> ooov\<beta> \<and> m' \<le> j} \<longrightarrow>
       (if \<exists>i'. (v, i', j) \<in> SEQ_fut proj ooov\<alpha> {(b, j). (b, j) \<in> ooov\<beta> \<and> m' \<le> j} \<and> tp_qualifies I obs i' j
        then \<exists>s\<in>set (active sats'). j \<in> {lowest_tp s..highest_tp s}
        else \<exists>s\<in>set (parked sats'). beta_tp s = j)"
    proof (intro allI impI)
      fix i j assume H: "(v, i, j) \<in> SEQ_fut proj ooov\<alpha> {(b, j). (b, j) \<in> ooov\<beta> \<and> m' \<le> j}"
      have mj': "m' \<le> j" using H by (auto simp: SEQ_fut_def)
      have mj: "m \<le> j" using le mj' by simp
      have iff: "\<And>i''. ((v, i'', j) \<in> SEQ_fut proj ooov\<alpha> {(b, j). (b, j) \<in> ooov\<beta> \<and> m' \<le> j})
                      = ((v, i'', j) \<in> SEQ_fut proj ooov\<alpha> {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j})"
        using mj' mj by (auto simp: SEQ_fut_def)
      have Hm: "(v, i, j) \<in> SEQ_fut proj ooov\<alpha> {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j}" using H iff by blast
      from c8 Hm have cov:
        "if \<exists>i'. (v, i', j) \<in> SEQ_fut proj ooov\<alpha> {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j} \<and> tp_qualifies I obs i' j
         then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
         else \<exists>s\<in>set (parked sats). beta_tp s = j" by blast
      have br: "(\<exists>i'. (v, i', j) \<in> SEQ_fut proj ooov\<alpha> {(b, j). (b, j) \<in> ooov\<beta> \<and> m' \<le> j} \<and> tp_qualifies I obs i' j)
              = (\<exists>i'. (v, i', j) \<in> SEQ_fut proj ooov\<alpha> {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j} \<and> tp_qualifies I obs i' j)"
        using iff by blast
      show "if \<exists>i'. (v, i', j) \<in> SEQ_fut proj ooov\<alpha> {(b, j). (b, j) \<in> ooov\<beta> \<and> m' \<le> j} \<and> tp_qualifies I obs i' j
            then \<exists>s\<in>set (active sats'). j \<in> {lowest_tp s..highest_tp s}
            else \<exists>s\<in>set (parked sats'). beta_tp s = j"
      proof (cases "\<exists>i'. (v, i', j) \<in> SEQ_fut proj ooov\<alpha> {(b, j). (b, j) \<in> ooov\<beta> \<and> m' \<le> j} \<and> tp_qualifies I obs i' j")
        case True
        then have "\<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}" using cov br by presburger
        then obtain s where s: "s \<in> set (active sats)" "j \<in> {lowest_tp s..highest_tp s}" by blast
        have "m' \<le> highest_tp s" using s(2) mj' by auto
        then have "s \<in> set (active sats')" using s(1) actL by auto
        then show ?thesis using True s(2) by auto
      next
        case False
        with br have "\<not> (\<exists>i'. (v, i', j) \<in> SEQ_fut proj ooov\<alpha> {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j} \<and> tp_qualifies I obs i' j)" by simp
        with cov have "\<exists>s\<in>set (parked sats). beta_tp s = j" by simp
        then obtain s where s: "s \<in> set (parked sats)" "beta_tp s = j" by blast
        have "m' \<le> beta_tp s" using s(2) mj' by simp
        then have "s \<in> set (parked sats')" using s(1) parkL by auto
        then show ?thesis using False s(2) by auto
      qed
    qed
    show "\<forall>s\<in>set (active sats'). \<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> ooov\<alpha>"
      using c9 actL by auto
    show "\<forall>s\<in>set (active sats'). m' \<le> highest_tp s" using actL by auto
    show "\<forall>s\<in>set (parked sats'). m' \<le> beta_tp s" using parkL by auto
  qed
qed

lemma clean_up_inner_mapping_preserves_wf_Sats_fut_live:
  assumes cu: "clean_up_inner_mapping Temporal.Future m' I obs \<beta>s mapping = (\<beta>s', inner')"
      and wf: "\<And>b sats. mapping b = Some sats \<Longrightarrow> wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> b sats"
      and le: "m \<le> m'" and wfobs: "wf_obs_seq obs"
      and lk: "inner' b' = Some sats'"
  shows "wf_Sats_fut_live m' proj I obs ooov\<alpha> ooov\<beta> b' sats'"
proof -
  have inner'_eq: "inner' = map_of (map the (filter (\<lambda>i. i \<noteq> None)
       (map (\<lambda>b. case mapping b of None \<Rightarrow> None | Some sats \<Rightarrow> clean_up_sats Temporal.Future m' I obs b sats) \<beta>s)))"
    using cu by (simp add: clean_up_inner_mapping_def Let_def)
  from lk inner'_eq have "map_of (map the (filter (\<lambda>i. i \<noteq> None)
       (map (\<lambda>b. case mapping b of None \<Rightarrow> None | Some sats \<Rightarrow> clean_up_sats Temporal.Future m' I obs b sats) \<beta>s))) b' = Some sats'"
    by simp
  from map_of_clean_lookup[OF this] obtain b where b: "b \<in> set \<beta>s"
    and someb: "(case mapping b of None \<Rightarrow> None | Some sats \<Rightarrow> clean_up_sats Temporal.Future m' I obs b sats) = Some (b', sats')"
    by auto
  show ?thesis
  proof (cases "mapping b")
    case None with someb show ?thesis by simp
  next
    case (Some sats)
    with someb have cus: "clean_up_sats Temporal.Future m' I obs b sats = Some (b', sats')" by simp
    have bb: "b' = b" using cus by (auto simp: clean_up_sats_def Let_def split: if_splits)
    with Some have "mapping b' = Some sats" by simp
    hence wfold: "wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> b' sats" by (rule wf)
    from bb cus have cus': "clean_up_sats Temporal.Future m' I obs b' sats = Some (b', sats')" by simp
    show ?thesis by (rule clean_up_sats_preserves_wf_Sats_fut_live[OF wfobs le wfold cus'])
  qed
qed

lemma clean_up_sats_subset_fut:
  assumes "clean_up_sats Temporal.Future f_tp I obs \<beta> sats = Some (\<beta>', sats')"
  shows "set (active sats') \<subseteq> set (active sats) \<and> set (parked sats') \<subseteq> set (parked sats) \<and> \<beta>' = \<beta>"
  using assms unfolding clean_up_sats_def
  by (auto simp: Let_def split: if_splits prod.splits)

lemma clean_up_sats_alive_survives_fut:
  assumes "(\<exists>s\<in>set (active sats). f_tp \<le> highest_tp s) \<or> (\<exists>s\<in>set (parked sats). f_tp \<le> beta_tp s)"
  shows "\<exists>sats'. clean_up_sats Temporal.Future f_tp I obs \<beta> sats = Some (\<beta>, sats')"
proof -
  have "filter (\<lambda>sat. \<not> (highest_tp sat < f_tp)) (active sats) \<noteq> []
      \<or> filter (\<lambda>sat. \<not> (beta_tp sat < f_tp)) (parked sats) \<noteq> []"
    using assms by (auto simp: filter_empty_conv not_less)
  thus ?thesis by (auto simp: clean_up_sats_def Let_def)
qed

lemma clean_up_inner_mapping_dom_eq_fut:
  assumes "clean_up_inner_mapping Temporal.Future f_tp I obs \<beta>s mapping = (\<beta>s', inner')"
  shows "dom inner' = set \<beta>s'"
proof -
  define L where "L = map the (filter (\<lambda>i. i \<noteq> None) (map (\<lambda>b. case mapping b of None \<Rightarrow> None
              | Some sats \<Rightarrow> clean_up_sats Temporal.Future f_tp I obs b sats) \<beta>s))"
  have ie: "inner' = map_of L" using assms by (simp add: clean_up_inner_mapping_def Let_def L_def)
  have be: "\<beta>s' = map fst L" using assms by (simp add: clean_up_inner_mapping_def Let_def L_def split_def)
  have "dom inner' = fst ` set L" using ie by (simp add: dom_map_of_conv_image_fst)
  moreover have "set \<beta>s' = fst ` set L" using be by simp
  ultimately show ?thesis by simp
qed

lemma clean_up_inner_mapping_dom_fut:
  assumes cu: "clean_up_inner_mapping Temporal.Future f_tp I obs \<beta>s mapping = (\<beta>s', inner')"
      and lk: "inner' b' = Some sats'"
  shows "\<exists>sats. mapping b' = Some sats"
proof -
  have inner'_eq: "inner' = map_of (map the (filter (\<lambda>i. i \<noteq> None)
       (map (\<lambda>b. case mapping b of None \<Rightarrow> None | Some sats \<Rightarrow> clean_up_sats Temporal.Future f_tp I obs b sats) \<beta>s)))"
    using cu by (simp add: clean_up_inner_mapping_def Let_def)
  from lk inner'_eq have "map_of (map the (filter (\<lambda>i. i \<noteq> None)
       (map (\<lambda>b. case mapping b of None \<Rightarrow> None | Some sats \<Rightarrow> clean_up_sats Temporal.Future f_tp I obs b sats) \<beta>s))) b' = Some sats'"
    by simp
  from map_of_clean_lookup[OF this] obtain b where
    someb: "(case mapping b of None \<Rightarrow> None | Some sats \<Rightarrow> clean_up_sats Temporal.Future f_tp I obs b sats) = Some (b', sats')"
    by auto
  show ?thesis
  proof (cases "mapping b")
    case None with someb show ?thesis by simp
  next
    case (Some sats)
    with someb have cs: "clean_up_sats Temporal.Future f_tp I obs b sats = Some (b', sats')" by simp
    have "b' = b" using clean_up_sats_subset_fut[OF cs] by simp
    with Some show ?thesis by auto
  qed
qed

lemma clean_up_inner_mapping_betas_subset_fut:
  assumes "clean_up_inner_mapping Temporal.Future f_tp I obs \<beta>s mapping = (\<beta>s', inner')"
  shows "set \<beta>s' \<subseteq> set \<beta>s"
proof
  fix x assume xin: "x \<in> set \<beta>s'"
  have bs': "\<beta>s' = map (\<lambda>(\<beta>,_). \<beta>) (map the (filter (\<lambda>i. i \<noteq> None)
       (map (\<lambda>\<beta>. case mapping \<beta> of None \<Rightarrow> None | Some sats \<Rightarrow> clean_up_sats Temporal.Future f_tp I obs \<beta> sats) \<beta>s)))"
    using assms by (simp add: clean_up_inner_mapping_def Let_def)
  from xin have "x \<in> set (map (\<lambda>(\<beta>,_). \<beta>) (map the (filter (\<lambda>i. i \<noteq> None)
       (map (\<lambda>\<beta>. case mapping \<beta> of None \<Rightarrow> None | Some sats \<Rightarrow> clean_up_sats Temporal.Future f_tp I obs \<beta> sats) \<beta>s))))"
    using bs' by simp
  from map_clean_fst_some[OF this] obtain e where
    someE: "Some e \<in> set (map (\<lambda>\<beta>. case mapping \<beta> of None \<Rightarrow> None | Some sats \<Rightarrow> clean_up_sats Temporal.Future f_tp I obs \<beta> sats) \<beta>s)"
    and xe: "x = fst e" by blast
  from someE have "Some e \<in> (\<lambda>\<beta>. case mapping \<beta> of None \<Rightarrow> None | Some sats \<Rightarrow> clean_up_sats Temporal.Future f_tp I obs \<beta> sats) ` set \<beta>s" by simp
  then obtain \<beta>0 where \<beta>0: "\<beta>0 \<in> set \<beta>s"
    and ev: "(case mapping \<beta>0 of None \<Rightarrow> None | Some sats \<Rightarrow> clean_up_sats Temporal.Future f_tp I obs \<beta>0 sats) = Some e" by force
  show "x \<in> set \<beta>s"
  proof (cases "mapping \<beta>0")
    case None with ev show ?thesis by simp
  next
    case (Some sats)
    with ev have cs0: "clean_up_sats Temporal.Future f_tp I obs \<beta>0 sats = Some e" by simp
    obtain b s where bs: "e = (b, s)" by (cases e)
    with cs0 have "clean_up_sats Temporal.Future f_tp I obs \<beta>0 sats = Some (b, s)" by simp
    from clean_up_sats_subset_fut[OF this] have "b = \<beta>0" by simp
    with bs xe \<beta>0 show ?thesis by simp
  qed
qed

lemma clean_up_inner_mapping_survivor_fut:
  assumes cu: "clean_up_inner_mapping Temporal.Future f_tp I obs \<beta>s mapping = (\<beta>s', inner')"
      and bin: "b \<in> set \<beta>s"
      and mb:  "mapping b = Some sats"
      and cs:  "clean_up_sats Temporal.Future f_tp I obs b sats = Some (b, sats')"
  shows "b \<in> set \<beta>s' \<and> inner' b \<noteq> None"
proof -
  let ?fm = "map the (filter (\<lambda>i. i \<noteq> None)
      (map (\<lambda>\<beta>. case mapping \<beta> of None \<Rightarrow> None | Some s \<Rightarrow> clean_up_sats Temporal.Future f_tp I obs \<beta> s) \<beta>s))"
  have inSome: "Some (b, sats') \<in> set (map (\<lambda>\<beta>. case mapping \<beta> of None \<Rightarrow> None | Some s \<Rightarrow> clean_up_sats Temporal.Future f_tp I obs \<beta> s) \<beta>s)"
    using bin mb cs by force
  hence fm: "(b, sats') \<in> set ?fm" by (metis (mono_tags, lifting) image_eqI list.set_map mem_Collect_eq
        option.distinct(1) option.sel set_filter)
  have be: "\<beta>s' = map (\<lambda>(\<beta>,_). \<beta>) ?fm" using cu by (simp add: clean_up_inner_mapping_def Let_def)
  have ie: "inner' = map_of ?fm" using cu by (simp add: clean_up_inner_mapping_def Let_def)
  from fm have "b \<in> set \<beta>s'" unfolding be by force
  moreover from fm ie have "inner' b \<noteq> None" by (simp add: weak_map_of_SomeI)
  ultimately show ?thesis by blast
qed


text \<open>=== merged from UntilGC.thy: the GC'd positive Until operator (until_op) + invariant, cleaner, capstone ===\<close>


text \<open>GC-relativised invariant for POSITIVE Until \<dash> the \<open>wf_negi_gc\<close> lesson applied: state every
  per-cell/per-key conjunct AT the GC frontier m so that \<open>clean_up_temporal\<close> PRESERVES the invariant
  directly (no operator-commutation lemma \<dash> the wall the Since attempt hit).  The per-cell invariant
  is \<open>wf_Sats_fut_live\<close> instantiated at the PLAIN positive \<alpha>-slot (it is generic in ooov\<alpha>;
  absent_below was only the negative instantiation).  The pseq predicate is the \<forall>-DUAL of the
  negative reach form: positive walks COLLECT consecutive \<alpha>-runs downward from anchors \<ge> m, so GC
  must retain the whole contiguous run abutting the frontier from below (a live_tp cut would break
  parked readiness \<open>sequence = low (get_pseq \<dots>)\<close> for runs extending below m); entries under a gap
  are unreachable by any consecutive chain from \<ge> m and can go.\<close>

definition clean_up_pseq_fut_pos :: "tp \<Rightarrow> tp list \<Rightarrow> tp list" where
  "clean_up_pseq_fut_pos f_tp pseq = filter (\<lambda>n. f_tp \<le> n \<or> (\<forall>k. n < k \<and> k < f_tp \<longrightarrow> k \<in> set pseq)) pseq"

lemma clean_up_pseq_fut_pos_set:
  "set (clean_up_pseq_fut_pos f_tp pseq) = {n \<in> set pseq. f_tp \<le> n \<or> (\<forall>k. n < k \<and> k < f_tp \<longrightarrow> k \<in> set pseq)}"
  by (auto simp: clean_up_pseq_fut_pos_def)

lemma clean_up_pseq_fut_pos_distinct:
  "distinct pseq \<Longrightarrow> distinct (clean_up_pseq_fut_pos f_tp pseq)"
  by (simp add: clean_up_pseq_fut_pos_def)

text \<open>THE positive GC crux (dual of \<open>clean_up_pseq_fut_preserves_reach\<close>): raising the frontier
  m \<rightarrow> m' turns the m-run-retained set into the m'-run-retained set.\<close>

lemma clean_up_pseq_fut_pos_preserves:
  assumes sp: "set pseq = {i. (a, i) \<in> A \<and> (m \<le> i \<or> (\<forall>k. i < k \<and> k < m \<longrightarrow> (a, k) \<in> A))}"
      and le: "m \<le> m'"
  shows "set (clean_up_pseq_fut_pos m' pseq) = {i. (a, i) \<in> A \<and> (m' \<le> i \<or> (\<forall>k. i < k \<and> k < m' \<longrightarrow> (a, k) \<in> A))}"
proof
  show "set (clean_up_pseq_fut_pos m' pseq) \<subseteq> {i. (a, i) \<in> A \<and> (m' \<le> i \<or> (\<forall>k. i < k \<and> k < m' \<longrightarrow> (a, k) \<in> A))}"
  proof
    fix n assume "n \<in> set (clean_up_pseq_fut_pos m' pseq)"
    hence np: "n \<in> set pseq" and keep: "m' \<le> n \<or> (\<forall>k. n < k \<and> k < m' \<longrightarrow> k \<in> set pseq)"
      by (auto simp: clean_up_pseq_fut_pos_set)
    have nA: "(a, n) \<in> A" using np sp by auto
    show "n \<in> {i. (a, i) \<in> A \<and> (m' \<le> i \<or> (\<forall>k. i < k \<and> k < m' \<longrightarrow> (a, k) \<in> A))}"
    proof (cases "m' \<le> n")
      case True thus ?thesis using nA by auto
    next
      case False
      have run: "\<forall>k. n < k \<and> k < m' \<longrightarrow> (a, k) \<in> A"
      proof (intro allI impI, elim conjE)
        fix k assume nk: "n < k" and km: "k < m'"
        have "k \<in> set pseq" using keep False nk km by auto
        thus "(a, k) \<in> A" using sp by auto
      qed
      thus ?thesis using nA by auto
    qed
  qed
next
  show "{i. (a, i) \<in> A \<and> (m' \<le> i \<or> (\<forall>k. i < k \<and> k < m' \<longrightarrow> (a, k) \<in> A))} \<subseteq> set (clean_up_pseq_fut_pos m' pseq)"
  proof
    fix i assume "i \<in> {i. (a, i) \<in> A \<and> (m' \<le> i \<or> (\<forall>k. i < k \<and> k < m' \<longrightarrow> (a, k) \<in> A))}"
    hence iA: "(a, i) \<in> A" and ret': "m' \<le> i \<or> (\<forall>k. i < k \<and> k < m' \<longrightarrow> (a, k) \<in> A)" by auto
    have imem: "i \<in> set pseq"
    proof (cases "m \<le> i")
      case True thus ?thesis using iA sp by auto
    next
      case False
      hence im: "i < m" by simp
      have "\<forall>k. i < k \<and> k < m \<longrightarrow> (a, k) \<in> A"
      proof (intro allI impI, elim conjE)
        fix k assume ik: "i < k" and km: "k < m"
        have "k < m'" using km le by simp
        thus "(a, k) \<in> A" using ret' im le ik by auto
      qed
      thus ?thesis using iA sp by auto
    qed
    show "i \<in> set (clean_up_pseq_fut_pos m' pseq)"
    proof (cases "m' \<le> i")
      case True thus ?thesis using imem by (auto simp: clean_up_pseq_fut_pos_set)
    next
      case False
      hence im': "i < m'" by simp
      have runA: "\<forall>k. i < k \<and> k < m' \<longrightarrow> (a, k) \<in> A" using ret' im' by auto
      have keep: "\<forall>k. i < k \<and> k < m' \<longrightarrow> k \<in> set pseq"
      proof (intro allI impI, elim conjE)
        fix k assume ik: "i < k" and km': "k < m'"
        have kA: "(a, k) \<in> A" using runA ik km' by auto
        show "k \<in> set pseq"
        proof (cases "m \<le> k")
          case True thus ?thesis using kA sp by auto
        next
          case False
          hence km: "k < m" by simp
          have "\<forall>k'. k < k' \<and> k' < m \<longrightarrow> (a, k') \<in> A"
          proof (intro allI impI, elim conjE)
            fix k' assume kk': "k < k'" and k'm: "k' < m"
            have "i < k'" using ik kk' by simp
            moreover have "k' < m'" using k'm le by simp
            ultimately show "(a, k') \<in> A" using runA by auto
          qed
          thus ?thesis using kA sp by auto
        qed
      qed
      show ?thesis using imem keep by (auto simp: clean_up_pseq_fut_pos_set)
    qed
  qed
qed

text \<open>The GC-relativised instant invariant for positive Until: the \<open>wf_negi_gc\<close> Future skeleton with
  the PLAIN positive \<alpha>-slot, the run-retention pseq, the m-live \<beta>-anchor cell-existence, and the
  None-relaxations replacing \<open>wf_untili\<close>'s exact back_index-image conjuncts (GC deletes dead rows).\<close>

definition "wf_untili_gc m wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs \<longleftrightarrow>
  f (1 :: 2) = wm_\<alpha> \<and>
  f (2 :: 2) = wm_\<beta> \<and>
  proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) \<and>
  wf_obs_seq obs \<and>
  attrs (1 :: 2) = fv_tra \<alpha> \<and>
  attrs (2 :: 2) = fv_tra \<beta> \<and>
  FV_tra \<alpha> \<subseteq> FV_tra \<beta> \<and>
  length (attrs 1) \<le> length (attrs 2) \<and>
  distinct (attrs 1) \<and> distinct (attrs 2) \<and>
  (\<forall>(a, bs) \<in> set back_index. \<forall>b \<in> set bs. a = proj b) \<and>
  distinct (back_index_all_\<alpha> back_index) \<and>
  (\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
    Some ((inner, pseq)) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some (sats) \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
                    wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True)
      \<and> \<alpha>_key \<in> fst ` set back_index
      \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
      \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> (\<forall>k. i < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ooov\<alpha>))})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and>
              {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> (\<forall>k. i < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ooov\<alpha>))} = {}) \<and>
  (\<forall>b j. (b, j) \<in> ooov\<beta> \<and> m \<le> j \<longrightarrow>
     (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats))"

text \<open>The positive Future cleaner: \<open>clean_up_temporal_fut_reach\<close> with the pseq leg swapped to the
  run-retention filter.  Sats/inner cleaning is the shared mode-generic machinery.\<close>

definition clean_up_temporal_fut_pos :: "tp \<Rightarrow> Interval.\<I> \<Rightarrow> obs_seq \<Rightarrow> ('a list \<times> 'a list list) list \<Rightarrow> 'a \<alpha>_\<beta>_mapping \<Rightarrow> (('a list \<times> 'a list list) list \<times> 'a \<alpha>_\<beta>_mapping)" where
 "clean_up_temporal_fut_pos f_tp I obs_seq back_index mapping = (
   let
      \<alpha>s = back_index_all_\<alpha> back_index;
      mapping' = map (
       \<lambda>\<alpha>. case mapping \<alpha> of
           None \<Rightarrow> None
         | Some (inner, pseq) \<Rightarrow>
            (let
               pseq' = clean_up_pseq_fut_pos f_tp pseq;
               (\<beta>s', inner') = clean_up_inner_mapping Temporal.Future f_tp I obs_seq (back_index_all_\<beta> \<alpha> back_index) inner
             in
               if \<beta>s' = [] \<and> pseq' = [] then
                  None
               else
                  Some ((\<alpha>, \<beta>s'), (inner', pseq'))
            )
      ) \<alpha>s;
      mapping'' = filter (\<lambda>entry. entry \<noteq> None) mapping';
      mapping''' = map the mapping'';
      back_index' = map fst mapping''';
      new_map = map (\<lambda>((\<alpha>, _), x). (\<alpha>, x)) mapping'''
   in (back_index', map_of new_map))"

lemma pos_retained_antimono:
  assumes le: "(m :: nat) \<le> m'"
  shows "{i. (a, i) \<in> A \<and> (m' \<le> i \<or> (\<forall>k. i < k \<and> k < m' \<longrightarrow> (a, k) \<in> A))}
       \<subseteq> {i. (a, i) \<in> A \<and> (m \<le> i \<or> (\<forall>k. i < k \<and> k < m \<longrightarrow> (a, k) \<in> A))}"
  using le by force

lemma clean_up_temporal_mapping_lookup_fut_pos:
  assumes cu: "clean_up_temporal_fut_pos f_tp I obs back_index mapping = (back_index', sats_seqs')"
      and lk: "sats_seqs' \<alpha> = Some (inner', pseq')"
  shows "\<exists>inner pseq \<beta>s'. mapping \<alpha> = Some (inner, pseq)
         \<and> pseq' = clean_up_pseq_fut_pos f_tp pseq
         \<and> (\<beta>s', inner') = clean_up_inner_mapping Temporal.Future f_tp I obs (back_index_all_\<beta> \<alpha> back_index) inner"
proof -
  let ?per\<alpha> = "\<lambda>a. case mapping a of None \<Rightarrow> None | Some (inn, ps) \<Rightarrow>
      (let psC = clean_up_pseq_fut_pos f_tp ps;
           (bsC, inC) = clean_up_inner_mapping Temporal.Future f_tp I obs (back_index_all_\<beta> a back_index) inn
       in if bsC = [] \<and> psC = [] then None else Some ((a, bsC), (inC, psC)))"
  have ss_eq: "sats_seqs' = map_of (map (\<lambda>((a,_),x). (a, x))
        (map the (filter (\<lambda>i. i \<noteq> None) (map ?per\<alpha> (back_index_all_\<alpha> back_index)))))"
    using cu by (simp add: clean_up_temporal_fut_pos_def Let_def)
  from lk ss_eq have "map_of (map (\<lambda>((a,_),x). (a, x))
        (map the (filter (\<lambda>i. i \<noteq> None) (map ?per\<alpha> (back_index_all_\<alpha> back_index))))) \<alpha> = Some (inner', pseq')" by simp
  from map_of_fst_strip[OF this] obtain \<beta>s' where
    inmm: "((\<alpha>, \<beta>s'), (inner', pseq')) \<in> set (map the (filter (\<lambda>i. i \<noteq> None) (map ?per\<alpha> (back_index_all_\<alpha> back_index))))"
    ..
  from some_in_clean[OF inmm] have "Some ((\<alpha>, \<beta>s'), (inner', pseq')) \<in> set (map ?per\<alpha> (back_index_all_\<alpha> back_index))" .
  then obtain \<alpha>0 where ev: "?per\<alpha> \<alpha>0 = Some ((\<alpha>, \<beta>s'), (inner', pseq'))" by auto
  show ?thesis
  proof (cases "mapping \<alpha>0")
    case None with ev show ?thesis by simp
  next
    case (Some ip)
    obtain inn ps where ip: "ip = (inn, ps)" by (cases ip)
    obtain bsC inC where ci: "clean_up_inner_mapping Temporal.Future f_tp I obs (back_index_all_\<beta> \<alpha>0 back_index) inn = (bsC, inC)"
      by fastforce
    from Some ip ci ev have
      "(if bsC = [] \<and> clean_up_pseq_fut_pos f_tp ps = [] then None else Some ((\<alpha>0, bsC), (inC, clean_up_pseq_fut_pos f_tp ps)))
       = Some ((\<alpha>, \<beta>s'), (inner', pseq'))" by (simp add: Let_def)
    hence "Some ((\<alpha>0, bsC), (inC, clean_up_pseq_fut_pos f_tp ps)) = Some ((\<alpha>, \<beta>s'), (inner', pseq'))"
      by (auto split: if_splits)
    hence eqs: "\<alpha>0 = \<alpha>" "bsC = \<beta>s'" "inC = inner'" "clean_up_pseq_fut_pos f_tp ps = pseq'" by auto
    from Some ip eqs(1) have mp: "mapping \<alpha> = Some (inn, ps)" by simp
    have "pseq' = clean_up_pseq_fut_pos f_tp ps" using eqs(4) by simp
    moreover have "(\<beta>s', inner') = clean_up_inner_mapping Temporal.Future f_tp I obs (back_index_all_\<beta> \<alpha> back_index) inn"
      using ci eqs(1,2,3) by simp
    ultimately show ?thesis using mp by blast
  qed
qed

lemma clean_up_temporal_back_index_dom_fut_pos:
  assumes "clean_up_temporal_fut_pos fr_new I obs back_index mapping = (back_index', sats_seqs')"
  shows "fst ` set back_index' = dom sats_seqs'"
proof -
  let ?per\<alpha> = "\<lambda>a. case mapping a of None \<Rightarrow> None | Some (inn, ps) \<Rightarrow>
      (let psC = clean_up_pseq_fut_pos fr_new ps;
           (bsC, inC) = clean_up_inner_mapping Temporal.Future fr_new I obs (back_index_all_\<beta> a back_index) inn
       in if bsC = [] \<and> psC = [] then None else Some ((a, bsC), (inC, psC)))"
  let ?m3 = "map the (filter (\<lambda>i. i \<noteq> None) (map ?per\<alpha> (back_index_all_\<alpha> back_index)))"
  have bi: "back_index' = map fst ?m3"
    using assms by (simp add: clean_up_temporal_fut_pos_def Let_def)
  have ss: "sats_seqs' = map_of (map (\<lambda>((a,_),x). (a, x)) ?m3)"
    using assms by (simp add: clean_up_temporal_fut_pos_def Let_def)
  show ?thesis unfolding bi ss by (rule back_index_dom_helper)
qed

lemma clean_up_temporal_back_index_lookup_fut_pos:
  assumes cu: "clean_up_temporal_fut_pos f_tp I obs back_index mapping = (back_index', sats_seqs')"
      and mem: "(a, bs) \<in> set back_index'"
  shows "\<exists>inner pseq inner'. mapping a = Some (inner, pseq)
         \<and> (bs, inner') = clean_up_inner_mapping Temporal.Future f_tp I obs (back_index_all_\<beta> a back_index) inner"
proof -
  let ?per\<alpha> = "\<lambda>\<alpha>. case mapping \<alpha> of None \<Rightarrow> None | Some (inn, ps) \<Rightarrow>
      (let psC = clean_up_pseq_fut_pos f_tp ps;
           (bsC, inC) = clean_up_inner_mapping Temporal.Future f_tp I obs (back_index_all_\<beta> \<alpha> back_index) inn
       in if bsC = [] \<and> psC = [] then None else Some ((\<alpha>, bsC), (inC, psC)))"
  have bi_eq: "back_index' = map fst (map the (filter (\<lambda>i. i \<noteq> None) (map ?per\<alpha> (back_index_all_\<alpha> back_index))))"
    using cu by (simp add: clean_up_temporal_fut_pos_def Let_def)
  from mem have "(a, bs) \<in> set (map fst (map the (filter (\<lambda>i. i \<noteq> None) (map ?per\<alpha> (back_index_all_\<alpha> back_index)))))"
    using bi_eq by simp
  from fst_map_mem[OF this] obtain e where
    e: "e \<in> set (map the (filter (\<lambda>i. i \<noteq> None) (map ?per\<alpha> (back_index_all_\<alpha> back_index))))" and fe: "(a, bs) = fst e" by blast
  from some_in_clean[OF e] have "Some e \<in> set (map ?per\<alpha> (back_index_all_\<alpha> back_index))" .
  then obtain \<alpha>0 where ev: "?per\<alpha> \<alpha>0 = Some e" by auto
  show ?thesis
  proof (cases "mapping \<alpha>0")
    case None with ev show ?thesis by simp
  next
    case (Some ip)
    obtain inn ps where ipe: "ip = (inn, ps)" by (cases ip)
    obtain bsC inC where ci: "clean_up_inner_mapping Temporal.Future f_tp I obs (back_index_all_\<beta> \<alpha>0 back_index) inn = (bsC, inC)"
      by fastforce
    from Some ipe ci ev have "(if bsC = [] \<and> clean_up_pseq_fut_pos f_tp ps = [] then None else Some ((\<alpha>0, bsC), (inC, clean_up_pseq_fut_pos f_tp ps))) = Some e"
      by (simp add: Let_def)
    hence "e = ((\<alpha>0, bsC), (inC, clean_up_pseq_fut_pos f_tp ps))" by (auto split: if_splits)
    with fe have "(a, bs) = (\<alpha>0, bsC)" by simp
    hence ab: "a = \<alpha>0" "bs = bsC" by auto
    from Some ipe ci ab show ?thesis by auto
  qed
qed

lemma clean_up_temporal_dropped_pseq_empty_fut_pos:
  assumes cu: "clean_up_temporal_fut_pos f_tp I obs back_index mapping = (back_index', sats_seqs')"
      and lk: "sats_seqs' \<alpha> = None"
      and in\<alpha>s: "\<alpha> \<in> set (back_index_all_\<alpha> back_index)"
      and mp: "mapping \<alpha> = Some (inner, pseq)"
  shows "clean_up_pseq_fut_pos f_tp pseq = []"
proof (rule ccontr)
  assume ne: "clean_up_pseq_fut_pos f_tp pseq \<noteq> []"
  let ?per\<alpha> = "\<lambda>a. case mapping a of None \<Rightarrow> None | Some (inn, ps) \<Rightarrow>
      (let psC = clean_up_pseq_fut_pos f_tp ps;
           (bsC, inC) = clean_up_inner_mapping Temporal.Future f_tp I obs (back_index_all_\<beta> a back_index) inn
       in if bsC = [] \<and> psC = [] then None else Some ((a, bsC), (inC, psC)))"
  obtain bsC inC where ci: "clean_up_inner_mapping Temporal.Future f_tp I obs (back_index_all_\<beta> \<alpha> back_index) inner = (bsC, inC)"
    by (cases "clean_up_inner_mapping Temporal.Future f_tp I obs (back_index_all_\<beta> \<alpha> back_index) inner") auto
  have per\<alpha>: "?per\<alpha> \<alpha> = Some ((\<alpha>, bsC), (inC, clean_up_pseq_fut_pos f_tp pseq))"
    using mp ci ne by (simp add: Let_def)
  have ss_eq: "sats_seqs' = map_of (map (\<lambda>((a,_),x). (a, x))
        (map the (filter (\<lambda>i. i \<noteq> None) (map ?per\<alpha> (back_index_all_\<alpha> back_index)))))"
    using cu by (simp add: clean_up_temporal_fut_pos_def Let_def)
  have inSome: "Some ((\<alpha>, bsC), (inC, clean_up_pseq_fut_pos f_tp pseq)) \<in> set (map ?per\<alpha> (back_index_all_\<alpha> back_index))"
    using in\<alpha>s per\<alpha> by (metis (no_types, lifting) image_eqI set_map)
  have inThe: "((\<alpha>, bsC), (inC, clean_up_pseq_fut_pos f_tp pseq))
        \<in> set (map the (filter (\<lambda>i. i \<noteq> None) (map ?per\<alpha> (back_index_all_\<alpha> back_index))))"
    using inSome by auto (smt (verit) image_iff inSome list.set_map mem_Collect_eq option.sel)
  hence "\<alpha> \<in> fst ` set (map (\<lambda>((a,_),x). (a, x))
        (map the (filter (\<lambda>i. i \<noteq> None) (map ?per\<alpha> (back_index_all_\<alpha> back_index)))))"
    by (force simp: image_iff)
  hence "\<alpha> \<in> dom sats_seqs'" using ss_eq by (simp add: dom_map_of_conv_image_fst)
  thus False using lk by (simp add: domIff)
qed

lemma clean_up_temporal_key_survives_fut_pos:
  assumes cu: "clean_up_temporal_fut_pos f_tp I obs back_index mapping = (back_index', sats_seqs')"
      and ain: "\<alpha> \<in> set (back_index_all_\<alpha> back_index)"
      and mp:  "mapping \<alpha> = Some (inner, pseq)"
      and ci:  "clean_up_inner_mapping Temporal.Future f_tp I obs (back_index_all_\<beta> \<alpha> back_index) inner = (\<beta>s', inner')"
      and bsne:"\<beta>s' \<noteq> []"
  shows "\<alpha> \<in> fst ` set back_index'"
proof -
  let ?per\<alpha> = "\<lambda>a. case mapping a of None \<Rightarrow> None | Some (inn, ps) \<Rightarrow>
      (let psC = clean_up_pseq_fut_pos f_tp ps;
           (bsC, inC) = clean_up_inner_mapping Temporal.Future f_tp I obs (back_index_all_\<beta> a back_index) inn
       in if bsC = [] \<and> psC = [] then None else Some ((a, bsC), (inC, psC)))"
  let ?m3 = "map the (filter (\<lambda>i. i \<noteq> None) (map ?per\<alpha> (back_index_all_\<alpha> back_index)))"
  have bi: "back_index' = map fst ?m3" using cu by (simp add: clean_up_temporal_fut_pos_def Let_def)
  have per: "?per\<alpha> \<alpha> = Some ((\<alpha>, \<beta>s'), (inner', clean_up_pseq_fut_pos f_tp pseq))"
    using mp ci bsne by (simp add: case_prod_beta)
  hence "Some ((\<alpha>, \<beta>s'), (inner', clean_up_pseq_fut_pos f_tp pseq)) \<in> set (map ?per\<alpha> (back_index_all_\<alpha> back_index))"
    using ain by force
  hence inm3: "Some ((\<alpha>, \<beta>s'), (inner', clean_up_pseq_fut_pos f_tp pseq)) \<in> set (filter (\<lambda>i. i \<noteq> None) (map ?per\<alpha> (back_index_all_\<alpha> back_index)))" by simp
  have "((\<alpha>, \<beta>s'), (inner', clean_up_pseq_fut_pos f_tp pseq)) \<in> set ?m3"
  proof -
    have "the (Some ((\<alpha>, \<beta>s'), (inner', clean_up_pseq_fut_pos f_tp pseq)))
            \<in> the ` set (filter (\<lambda>i. i \<noteq> None) (map ?per\<alpha> (back_index_all_\<alpha> back_index)))"
      using inm3 by (rule imageI)
    thus ?thesis by simp
  qed
  hence "(\<alpha>, \<beta>s') \<in> set (map fst ?m3)" by force
  thus ?thesis using bi by force
qed

lemma clean_up_temporal_preserves_wf_Sats_fut_live_pos:
  assumes cu: "clean_up_temporal_fut_pos m' I obs back_index sats_seqs = (back_index', sats_seqs')"
      and wf: "\<And>\<alpha> inner pseq b sats. sats_seqs \<alpha> = Some (inner, pseq) \<Longrightarrow> inner b = Some sats
                  \<Longrightarrow> wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> b sats"
      and le: "m \<le> m'" and wfobs: "wf_obs_seq obs"
      and lk: "sats_seqs' \<alpha> = Some (inner', pseq')" and lkb: "inner' b' = Some sats'"
  shows "wf_Sats_fut_live m' proj I obs ooov\<alpha> ooov\<beta> b' sats'"
proof -
  from clean_up_temporal_mapping_lookup_fut_pos[OF cu lk] obtain inner pseq \<beta>s' where
    mp: "sats_seqs \<alpha> = Some (inner, pseq)"
    and ci: "(\<beta>s', inner') = clean_up_inner_mapping Temporal.Future m' I obs (back_index_all_\<beta> \<alpha> back_index) inner"
    by blast
  have wfinner: "\<And>b sats. inner b = Some sats \<Longrightarrow> wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> b sats"
    using wf mp by blast
  show ?thesis
    by (rule clean_up_inner_mapping_preserves_wf_Sats_fut_live[OF ci[symmetric] wfinner le wfobs lkb])
qed

lemma clean_up_inner_mapping_lookup_some_fut_pos:
  assumes cu: "clean_up_inner_mapping Temporal.Future f_tp I obs \<beta>s mapping = (\<beta>s', inner')"
      and lk: "inner' b' = Some sats'"
  shows "\<exists>sat0. mapping b' = Some sat0 \<and> clean_up_sats Temporal.Future f_tp I obs b' sat0 = Some (b', sats')"
proof -
  have inner'_eq: "inner' = map_of (map the (filter (\<lambda>i. i \<noteq> None) (map (\<lambda>b. case mapping b of None \<Rightarrow> None | Some sats \<Rightarrow> clean_up_sats Temporal.Future f_tp I obs b sats) \<beta>s)))"
    using cu by (simp add: clean_up_inner_mapping_def Let_def)
  from lk inner'_eq have "map_of (map the (filter (\<lambda>i. i \<noteq> None) (map (\<lambda>b. case mapping b of None \<Rightarrow> None | Some sats \<Rightarrow> clean_up_sats Temporal.Future f_tp I obs b sats) \<beta>s))) b' = Some sats'" by simp
  from map_of_clean_lookup[OF this] obtain b where
    someb: "(case mapping b of None \<Rightarrow> None | Some sats \<Rightarrow> clean_up_sats Temporal.Future f_tp I obs b sats) = Some (b', sats')" by auto
  show ?thesis
  proof (cases "mapping b")
    case None with someb show ?thesis by simp
  next
    case (Some sats)
    with someb have cs: "clean_up_sats Temporal.Future f_tp I obs b sats = Some (b', sats')" by simp
    have bb: "b' = b" using clean_up_sats_subset_fut[OF cs] by simp
    show ?thesis using Some cs bb by auto
  qed
qed

lemma clean_up_temporal_preserves_sats_maximal_fut_pos:
  assumes cu: "clean_up_temporal_fut_pos fr I obs back_index mapping = (back_index', sats_seqs')"
      and sm: "sats_maximal_fut proj ooov\<alpha> mapping"
  shows "sats_maximal_fut proj ooov\<alpha> sats_seqs'"
  unfolding sats_maximal_fut_def
proof (intro allI impI)
  fix \<alpha> inner' pseq' b' sats'
  assume lk: "sats_seqs' \<alpha> = Some (inner', pseq')" and lkb: "inner' b' = Some sats'"
  from clean_up_temporal_mapping_lookup_fut_pos[OF cu lk] obtain inner pseq \<beta>s' where
    mp: "mapping \<alpha> = Some (inner, pseq)"
    and ci: "(\<beta>s', inner') = clean_up_inner_mapping Temporal.Future fr I obs (back_index_all_\<beta> \<alpha> back_index) inner" by blast
  from clean_up_inner_mapping_lookup_some_fut_pos[OF ci[symmetric] lkb] obtain sat0 where
    i0: "inner b' = Some sat0" and cs: "clean_up_sats Temporal.Future fr I obs b' sat0 = Some (b', sats')" by blast
  have sub: "set (active sats') \<subseteq> set (active sat0) \<and> set (parked sats') \<subseteq> set (parked sat0)"
    using clean_up_sats_subset_fut[OF cs] by simp
  have m0: "active_seq_maximal_fut proj ooov\<alpha> b' sat0 \<and> parked_seq_maximal_fut proj ooov\<alpha> b' sat0"
    using sm mp i0 by (auto simp: sats_maximal_fut_def)
  show "active_seq_maximal_fut proj ooov\<alpha> b' sats' \<and> parked_seq_maximal_fut proj ooov\<alpha> b' sats'"
    using m0 sub by (simp add: active_seq_maximal_fut_def parked_seq_maximal_fut_def subset_code(1))
qed

text \<open>=== THE preservation lemma: clean-up at a raised frontier preserves the GC invariant.
  Port of \<open>clean_up_temporal_preserves_wf_negi_gc_fut\<close> with positive slots and the run-retention
  pseq leg; the None-branch emptiness is even simpler than the negative case (the retained set is
  ANTITONE in the frontier \<dash> \<open>pos_retained_antimono\<close>).\<close>

lemma clean_up_temporal_preserves_wf_untili_gc:
  assumes wf: "wf_untili_gc m wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
      and cu: "(back_index', sats_seqs') = clean_up_temporal_fut_pos m' I obs back_index sats_seqs"
      and le: "m \<le> m'"
  shows "wf_untili_gc m' wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index' sats_seqs'"
proof -
  note wfd = wf[unfolded wf_untili_gc_def]
  have wfobs: "wf_obs_seq obs" using wfd by blast
  from wfd have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
          wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> (\<forall>k. i < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ooov\<alpha>))})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> (\<forall>k. i < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ooov\<alpha>))} = {}"
    by meson
  have cu': "clean_up_temporal_fut_pos m' I obs back_index sats_seqs = (back_index', sats_seqs')" using cu by simp
  have bdom: "fst ` set back_index' = dom sats_seqs'" by (rule clean_up_temporal_back_index_dom_fut_pos[OF cu'])
  have dba: "distinct (back_index_all_\<alpha> back_index')"
  proof -
    let ?per\<alpha> = "\<lambda>\<alpha>. case sats_seqs \<alpha> of None \<Rightarrow> None | Some (inn, ps) \<Rightarrow>
        (let psC = clean_up_pseq_fut_pos m' ps;
             (bsC, inC) = clean_up_inner_mapping Temporal.Future m' I obs (back_index_all_\<beta> \<alpha> back_index) inn
         in if bsC = [] \<and> psC = [] then None else Some ((\<alpha>, bsC), (inC, psC)))"
    have bi: "back_index' = map fst (map the (filter (\<lambda>i. i \<noteq> None) (map ?per\<alpha> (back_index_all_\<alpha> back_index))))"
      using cu' by (simp add: clean_up_temporal_fut_pos_def Let_def)
    have cond: "\<And>\<alpha>. \<alpha> \<in> set (back_index_all_\<alpha> back_index) \<Longrightarrow> ?per\<alpha> \<alpha> \<noteq> None \<Longrightarrow> fst (fst (the (?per\<alpha> \<alpha>))) = \<alpha>"
      by (auto split: option.splits prod.splits if_splits simp: Let_def)
    have "back_index_all_\<alpha> back_index' = map (\<lambda>e. fst (fst e)) (map the (filter (\<lambda>i. i \<noteq> None) (map ?per\<alpha> (back_index_all_\<alpha> back_index))))"
      unfolding bi by (simp add: back_index_all_\<alpha>_def o_def case_prod_beta)
    also have "\<dots> = filter (\<lambda>\<alpha>. ?per\<alpha> \<alpha> \<noteq> None) (back_index_all_\<alpha> back_index)"
      by (rule map_fstfst_clean_eq_filter[OF cond])
    finally have eq: "back_index_all_\<alpha> back_index' = filter (\<lambda>\<alpha>. ?per\<alpha> \<alpha> \<noteq> None) (back_index_all_\<alpha> back_index)" .
    have "distinct (back_index_all_\<alpha> back_index)" using wfd by blast
    thus ?thesis unfolding eq by simp
  qed
  show ?thesis unfolding wf_untili_gc_def
  proof (intro conjI)
    show "f (1::2) = wm_\<alpha>" using wfd by blast
    show "f (2::2) = wm_\<beta>" using wfd by blast
    show "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)" using wfd by blast
    show "wf_obs_seq obs" by (rule wfobs)
    show "attrs (1::2) = fv_tra \<alpha>" using wfd by blast
    show "attrs (2::2) = fv_tra \<beta>" using wfd by blast
    show "FV_tra \<alpha> \<subseteq> FV_tra \<beta>" using wfd by blast
    show "length (attrs 1) \<le> length (attrs 2)" using wfd by blast
    show "distinct (attrs 1)" using wfd by blast
    show "distinct (attrs 2)" using wfd by blast
    show "\<forall>(a, bs)\<in>set back_index'. \<forall>b\<in>set bs. a = proj b"
    proof safe
      fix a bs b assume abm: "(a, bs) \<in> set back_index'" and bm: "b \<in> set bs"
      from clean_up_temporal_back_index_lookup_fut_pos[OF cu' abm] obtain inner pseq inner' where
        ci: "(bs, inner') = clean_up_inner_mapping Temporal.Future m' I obs (back_index_all_\<beta> a back_index) inner" by blast
      from clean_up_inner_mapping_betas_subset_fut[OF ci[symmetric]] bm have "b \<in> set (back_index_all_\<beta> a back_index)" by auto
      from back_index_all_\<beta>_mem[OF this] obtain vals where abi: "(a, vals) \<in> set back_index" and bvals: "b \<in> set vals" by blast
      have "\<forall>(x, vs)\<in>set back_index. \<forall>v\<in>set vs. x = proj v" using wfd by blast
      with abi bvals show "a = proj b" by fastforce
    qed
    show "distinct (back_index_all_\<alpha> back_index')" by (rule dba)
    show "\<forall>\<alpha>_key \<beta>_key. case sats_seqs' \<alpha>_key of
        Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
            Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
              wf_Sats_fut_live m' proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
          | None \<Rightarrow> True)
          \<and> \<alpha>_key \<in> fst ` set back_index' \<and> set (back_index_all_\<beta> \<alpha>_key back_index') = dom inner
          \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m' \<le> i \<or> (\<forall>k. i < k \<and> k < m' \<longrightarrow> (\<alpha>_key, k) \<in> ooov\<alpha>))})
      | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index' \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m' \<le> i \<or> (\<forall>k. i < k \<and> k < m' \<longrightarrow> (\<alpha>_key, k) \<in> ooov\<alpha>))} = {}"
    proof (intro allI)
      fix \<alpha>_key \<beta>_key
      show "case sats_seqs' \<alpha>_key of
          Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
              Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
                wf_Sats_fut_live m' proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
            | None \<Rightarrow> True)
            \<and> \<alpha>_key \<in> fst ` set back_index' \<and> set (back_index_all_\<beta> \<alpha>_key back_index') = dom inner
            \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m' \<le> i \<or> (\<forall>k. i < k \<and> k < m' \<longrightarrow> (\<alpha>_key, k) \<in> ooov\<alpha>))})
        | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index' \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m' \<le> i \<or> (\<forall>k. i < k \<and> k < m' \<longrightarrow> (\<alpha>_key, k) \<in> ooov\<alpha>))} = {}"
      proof (cases "sats_seqs' \<alpha>_key")
        case None
        note lk = None
        hence "\<alpha>_key \<notin> dom sats_seqs'" by (simp add: domIff)
        hence \<alpha>nbi: "\<alpha>_key \<notin> fst ` set back_index'" using bdom by simp
        have empty: "{i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m' \<le> i \<or> (\<forall>k. i < k \<and> k < m' \<longrightarrow> (\<alpha>_key, k) \<in> ooov\<alpha>))} = {}"
        proof (cases "sats_seqs \<alpha>_key")
          case None
          hence e0: "{i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> (\<forall>k. i < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ooov\<alpha>))} = {}"
            using PKin[rule_format, of \<alpha>_key \<beta>_key] by (auto split: option.splits)
          show ?thesis using pos_retained_antimono[OF le, of \<alpha>_key ooov\<alpha>] e0 by auto
        next
          case (Some ip)
          obtain inner pseq where ipe: "ip = (inner, pseq)" by (cases ip)
          with Some have mp: "sats_seqs \<alpha>_key = Some (inner, pseq)" by simp
          have inbi: "\<alpha>_key \<in> fst ` set back_index" using PKin[rule_format, of \<alpha>_key \<beta>_key] mp by (auto split: option.splits)
          hence in\<alpha>s: "\<alpha>_key \<in> set (back_index_all_\<alpha> back_index)" by (simp add: set_back_index_all_\<alpha>)
          have setp: "set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> (\<forall>k. i < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ooov\<alpha>))}"
            using PKin[rule_format, of \<alpha>_key \<beta>_key] mp by (auto split: option.splits)
          have "clean_up_pseq_fut_pos m' pseq = []"
            by (rule clean_up_temporal_dropped_pseq_empty_fut_pos[OF cu' lk in\<alpha>s mp])
          moreover have "set (clean_up_pseq_fut_pos m' pseq) = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m' \<le> i \<or> (\<forall>k. i < k \<and> k < m' \<longrightarrow> (\<alpha>_key, k) \<in> ooov\<alpha>))}"
            by (rule clean_up_pseq_fut_pos_preserves[OF setp le])
          ultimately show ?thesis by simp
        qed
        from lk \<alpha>nbi empty show ?thesis by simp
      next
        case (Some ip)
        obtain inner' pseq' where ipe: "ip = (inner', pseq')" by (cases ip)
        with Some have lk: "sats_seqs' \<alpha>_key = Some (inner', pseq')" by simp
        from clean_up_temporal_mapping_lookup_fut_pos[OF cu' lk] obtain inner pseq \<beta>s' where
          mp: "sats_seqs \<alpha>_key = Some (inner, pseq)"
          and psq: "pseq' = clean_up_pseq_fut_pos m' pseq"
          and ci: "(\<beta>s', inner') = clean_up_inner_mapping Temporal.Future m' I obs (back_index_all_\<beta> \<alpha>_key back_index) inner"
          by blast
        have pre\<alpha>\<beta>: "distinct pseq \<and> (case inner \<beta>_key of
                Some s \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
                  wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> \<beta>_key s
              | None \<Rightarrow> True)
              \<and> \<alpha>_key \<in> fst ` set back_index \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
              \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> (\<forall>k. i < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ooov\<alpha>))})"
          using PKin[rule_format, of \<alpha>_key \<beta>_key] mp by (auto split: option.splits)
        have wfall: "\<And>a inn ps b s. sats_seqs a = Some (inn, ps) \<Longrightarrow> inn b = Some s
              \<Longrightarrow> wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> b s"
        proof -
          fix a inn ps b s assume A: "sats_seqs a = Some (inn, ps)" and B: "inn b = Some s"
          show "wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> b s"
            using PKin[rule_format, of a b] A B by (auto split: option.splits)
        qed
        have dp: "distinct pseq" using pre\<alpha>\<beta> by simp
        have dpseq': "distinct pseq'" using psq dp by (simp add: clean_up_pseq_fut_pos_distinct)
        have inbi: "\<alpha>_key \<in> fst ` set back_index'" using lk bdom by (auto simp: domIff)
        have pseqrel: "set pseq' = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m' \<le> i \<or> (\<forall>k. i < k \<and> k < m' \<longrightarrow> (\<alpha>_key, k) \<in> ooov\<alpha>))}"
        proof -
          have sp: "set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> (\<forall>k. i < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ooov\<alpha>))}" using pre\<alpha>\<beta> by simp
          have "set (clean_up_pseq_fut_pos m' pseq) = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m' \<le> i \<or> (\<forall>k. i < k \<and> k < m' \<longrightarrow> (\<alpha>_key, k) \<in> ooov\<alpha>))}"
            by (rule clean_up_pseq_fut_pos_preserves[OF sp le])
          thus ?thesis using psq by simp
        qed
        have innercase: "case inner' \<beta>_key of
              Some s \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
                wf_Sats_fut_live m' proj I obs ooov\<alpha> ooov\<beta> \<beta>_key s
            | None \<Rightarrow> True"
        proof (cases "inner' \<beta>_key")
          case None thus ?thesis by simp
        next
          case (Some s)
          from clean_up_inner_mapping_dom_fut[OF ci[symmetric] Some] obtain so where iso: "inner \<beta>_key = Some so" by blast
          have memb: "\<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key" using pre\<alpha>\<beta> iso by (simp split: option.splits)
          have "wf_Sats_fut_live m' proj I obs ooov\<alpha> ooov\<beta> \<beta>_key s"
            by (rule clean_up_temporal_preserves_wf_Sats_fut_live_pos[OF cu' wfall le wfobs lk Some])
          with memb Some show ?thesis by simp
        qed
        have g1: "set (back_index_all_\<beta> \<alpha>_key back_index') = dom inner'"
        proof -
          from inbi obtain bs0 where mem0: "(\<alpha>_key, bs0) \<in> set back_index'" by (auto simp: image_iff)
          from clean_up_temporal_back_index_lookup_fut_pos[OF cu' mem0] obtain inner0 pseq0 inner'0 where
            mp0: "sats_seqs \<alpha>_key = Some (inner0, pseq0)"
            and ci0: "(bs0, inner'0) = clean_up_inner_mapping Temporal.Future m' I obs (back_index_all_\<beta> \<alpha>_key back_index) inner0" by blast
          from mp0 mp have ie0: "inner0 = inner" by simp
          from ci0 have ci0': "(bs0, inner'0) = clean_up_inner_mapping Temporal.Future m' I obs (back_index_all_\<beta> \<alpha>_key back_index) inner"
            using ie0 by simp
          have bbs: "bs0 = \<beta>s'" using ci0' ci by (metis Pair_inject)
          have "back_index_all_\<beta> \<alpha>_key back_index' = bs0" by (rule back_index_all_\<beta>_distinct_eq[OF mem0 dba])
          hence "back_index_all_\<beta> \<alpha>_key back_index' = \<beta>s'" using bbs by simp
          moreover have "dom inner' = set \<beta>s'" by (rule clean_up_inner_mapping_dom_eq_fut[OF ci[symmetric]])
          ultimately show ?thesis by simp
        qed
        show ?thesis using lk dpseq' innercase inbi pseqrel g1 by (simp split: option.splits)
      qed
    qed
    show "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> m' \<le> j \<longrightarrow>
        (\<exists>inner pseq sats. sats_seqs' (proj b) = Some (inner, pseq) \<and> inner b = Some sats)"
    proof (intro allI impI, elim conjE)
      fix b j assume bj: "(b, j) \<in> ooov\<beta>" and mj': "m' \<le> j"
      have mj: "m \<le> j" using le mj' by simp
      have OLDdt: "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> m \<le> j \<longrightarrow>
          (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats)"
        using wfd by blast
      from OLDdt bj mj obtain inner_b pseq_b sats_b where
        sqb: "sats_seqs (proj b) = Some (inner_b, pseq_b)" and innb: "inner_b b = Some sats_b" by blast
      have wfsb: "wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> b sats_b"
        using PKin[rule_format, of "proj b" b] sqb innb by (auto split: option.splits)
      have dompk: "set (back_index_all_\<beta> (proj b) back_index) = dom inner_b"
        using PKin[rule_format, of "proj b" b] sqb by (auto split: option.splits)
      have projbi: "proj b \<in> fst ` set back_index"
        using PKin[rule_format, of "proj b" b] sqb by (auto split: option.splits)
      have seqjj: "(b, j, j) \<in> SEQ_fut proj ooov\<alpha> {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j}"
        using bj mj by (auto simp: SEQ_fut_def)
      have cov: "(\<exists>s\<in>set (active sats_b). j \<in> {lowest_tp s..highest_tp s}) \<or> (\<exists>s\<in>set (parked sats_b). beta_tp s = j)"
      proof -
        have c8: "\<forall>i j'. (b, i, j') \<in> SEQ_fut proj ooov\<alpha> {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j} \<longrightarrow>
              (if \<exists>i'. (b, i', j') \<in> SEQ_fut proj ooov\<alpha> {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j} \<and> tp_qualifies I obs i' j'
               then \<exists>s\<in>set (active sats_b). j' \<in> {lowest_tp s..highest_tp s}
               else \<exists>s\<in>set (parked sats_b). beta_tp s = j')"
          using wfsb[unfolded wf_Sats_fut_live_def] by blast
        have "if \<exists>i'. (b, i', j) \<in> SEQ_fut proj ooov\<alpha> {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j} \<and> tp_qualifies I obs i' j
              then \<exists>s\<in>set (active sats_b). j \<in> {lowest_tp s..highest_tp s}
              else \<exists>s\<in>set (parked sats_b). beta_tp s = j"
          using c8 seqjj by blast
        thus ?thesis by (auto split: if_splits)
      qed
      have alive_sat: "(\<exists>s\<in>set (active sats_b). m' \<le> highest_tp s) \<or> (\<exists>s\<in>set (parked sats_b). m' \<le> beta_tp s)"
        using cov
      proof
        assume "\<exists>s\<in>set (active sats_b). j \<in> {lowest_tp s..highest_tp s}"
        then obtain s where s: "s \<in> set (active sats_b)" and js: "j \<le> highest_tp s" by auto
        have "m' \<le> highest_tp s" using mj' js by simp
        thus ?thesis using s by auto
      next
        assume "\<exists>s\<in>set (parked sats_b). beta_tp s = j"
        then obtain s where s: "s \<in> set (parked sats_b)" and bs: "beta_tp s = j" by auto
        have "m' \<le> beta_tp s" using mj' bs by simp
        thus ?thesis using s by auto
      qed
      from clean_up_sats_alive_survives_fut[OF alive_sat] obtain sats_b' where
        cs: "clean_up_sats Temporal.Future m' I obs b sats_b = Some (b, sats_b')" by blast
      have bin: "b \<in> set (back_index_all_\<beta> (proj b) back_index)" using innb dompk by auto
      obtain \<beta>s' inner'_im where ci: "clean_up_inner_mapping Temporal.Future m' I obs (back_index_all_\<beta> (proj b) back_index) inner_b = (\<beta>s', inner'_im)"
        by fastforce
      from clean_up_inner_mapping_survivor_fut[OF ci bin innb cs]
      have b\<beta>s': "b \<in> set \<beta>s'" and innim: "inner'_im b \<noteq> None" by auto
      have ain\<alpha>: "proj b \<in> set (back_index_all_\<alpha> back_index)" using projbi by (simp add: set_back_index_all_\<alpha>)
      have bsne: "\<beta>s' \<noteq> []" using b\<beta>s' by auto
      have "proj b \<in> fst ` set back_index'"
        by (rule clean_up_temporal_key_survives_fut_pos[OF cu[symmetric] ain\<alpha> sqb ci bsne])
      hence "proj b \<in> dom sats_seqs'"
        using clean_up_temporal_back_index_dom_fut_pos[OF cu[symmetric]] by simp
      then obtain inner'' pseq'' where ss': "sats_seqs' (proj b) = Some (inner'', pseq'')" by auto
      from clean_up_temporal_mapping_lookup_fut_pos[OF cu[symmetric] ss'] obtain inner2 pseq2 \<beta>s2 where
        mp2: "sats_seqs (proj b) = Some (inner2, pseq2)"
        and ci2: "(\<beta>s2, inner'') = clean_up_inner_mapping Temporal.Future m' I obs (back_index_all_\<beta> (proj b) back_index) inner2" by blast
      have "inner2 = inner_b" using mp2 sqb by simp
      with ci2 ci have "inner'' = inner'_im" by (metis Pair_inject)
      hence "inner'' b \<noteq> None" using innim by simp
      then obtain sats'' where "inner'' b = Some sats''" by auto
      thus "\<exists>inner pseq sats. sats_seqs' (proj b) = Some (inner, pseq) \<and> inner b = Some sats" using ss' by blast
    qed
  qed
qed

text \<open>=== get_pseq agreement (hard kernel #2): the Future walk from any anchor at/above the
  frontier is unchanged by the run-retention GC.  Instead of fighting \<open>collect_seq\<close> directly, we
  use the existing run characterisations of \<open>low (get_pseq Future \<dots>)\<close> (completeness + membership),
  instantiated at a synthetic verdict set, to pin \<open>low\<close> from the point-set alone; agreement is then
  a two-way run transfer (retained runs stay complete; truncated runs are sub-runs). ===\<close>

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
  have inv: "set ps = {k. (id ([] :: unit list), k) \<in> V}" by (auto simp: V_def)
  have run': "\<forall>k. j \<le> k \<and> k < b \<longrightarrow> (id ([] :: unit list), k) \<in> V" using run by (auto simp: V_def)
  show ?thesis by (rule get_pseq_run_complete_fut[where proj=id and v="[] :: unit list" and ooov\<alpha>=V, OF inv dist run'])
qed

lemma get_pseq_Future_low_mem_set:
  fixes ps :: "nat list"
  assumes jb: "j < b"
      and lj: "low (get_pseq Temporal.Future b ps) \<le> j"
  shows "j \<in> set ps"
proof -
  define V where "V = Pair ([] :: unit list) ` set ps"
  have inv: "set ps = {k. (id ([] :: unit list), k) \<in> V}" by (auto simp: V_def)
  have "(id ([] :: unit list), j) \<in> V"
    by (rule get_pseq_run_alpha_fut[where proj=id and v="[] :: unit list", OF inv jb lj])
  thus ?thesis by (auto simp: V_def)
qed

lemma get_pseq_Future_low_mono_subset:
  fixes ps1 :: "nat list"
  assumes dist1: "distinct ps1" and sub: "set ps2 \<subseteq> set ps1"
  shows "low (get_pseq Temporal.Future b ps1) \<le> low (get_pseq Temporal.Future b ps2)"
proof -
  obtain l2 where g2: "get_pseq Temporal.Future b ps2 = Ranges.Range l2 b" and l2b: "l2 \<le> b"
    using get_pseq_Future_shape by blast
  have low2: "low (get_pseq Temporal.Future b ps2) = l2" using g2 by simp
  have run2: "\<forall>k. l2 \<le> k \<and> k < b \<longrightarrow> k \<in> set ps1"
  proof (intro allI impI, elim conjE)
    fix k assume "l2 \<le> k" "k < b"
    hence "k \<in> set ps2" using get_pseq_Future_low_mem_set low2 by blast
    thus "k \<in> set ps1" using sub by blast
  qed
  show ?thesis using get_pseq_Future_low_le_set[OF dist1 run2] low2 by simp
qed

lemma get_pseq_fut_pos_agree:
  assumes dist: "distinct ps"
      and fb: "f_tp \<le> b"
  shows "get_pseq Temporal.Future b (clean_up_pseq_fut_pos f_tp ps) = get_pseq Temporal.Future b ps"
proof -
  let ?T = "clean_up_pseq_fut_pos f_tp ps"
  have distT: "distinct ?T" by (rule clean_up_pseq_fut_pos_distinct[OF dist])
  obtain l1 where g1: "get_pseq Temporal.Future b ps = Ranges.Range l1 b" and l1b: "l1 \<le> b"
    using get_pseq_Future_shape by blast
  obtain l2 where g2: "get_pseq Temporal.Future b ?T = Ranges.Range l2 b" and l2b: "l2 \<le> b"
    using get_pseq_Future_shape by blast
  have low1: "low (get_pseq Temporal.Future b ps) = l1" using g1 by simp
  have low2: "low (get_pseq Temporal.Future b ?T) = l2" using g2 by simp
  have Tsub: "set ?T \<subseteq> set ps" by (auto simp: clean_up_pseq_fut_pos_set)
  have run1: "\<forall>k. l1 \<le> k \<and> k < b \<longrightarrow> k \<in> set ps"
  proof (intro allI impI, elim conjE)
    fix k assume "l1 \<le> k" "k < b"
    thus "k \<in> set ps" using get_pseq_Future_low_mem_set low1 by blast
  qed
  have run1T: "\<forall>k. l1 \<le> k \<and> k < b \<longrightarrow> k \<in> set ?T"
  proof (intro allI impI, elim conjE)
    fix k assume lk: "l1 \<le> k" and kb: "k < b"
    have kmem: "k \<in> set ps" using run1 lk kb by blast
    have keep: "f_tp \<le> k \<or> (\<forall>k'. k < k' \<and> k' < f_tp \<longrightarrow> k' \<in> set ps)"
    proof (cases "f_tp \<le> k")
      case True thus ?thesis by simp
    next
      case False
      have "\<forall>k'. k < k' \<and> k' < f_tp \<longrightarrow> k' \<in> set ps"
      proof (intro allI impI, elim conjE)
        fix k' assume kk': "k < k'" and kf: "k' < f_tp"
        have "l1 \<le> k'" using lk kk' by simp
        moreover have "k' < b" using kf fb by simp
        ultimately show "k' \<in> set ps" using run1 by blast
      qed
      thus ?thesis by simp
    qed
    show "k \<in> set ?T" using kmem keep by (auto simp: clean_up_pseq_fut_pos_set)
  qed
  have le21: "l2 \<le> l1"
    using get_pseq_Future_low_le_set[OF distT run1T] low2 by simp
  have run2: "\<forall>k. l2 \<le> k \<and> k < b \<longrightarrow> k \<in> set ps"
  proof (intro allI impI, elim conjE)
    fix k assume "l2 \<le> k" "k < b"
    hence "k \<in> set ?T" using get_pseq_Future_low_mem_set low2 by blast
    thus "k \<in> set ps" using Tsub by blast
  qed
  have le12: "l1 \<le> l2"
    using get_pseq_Future_low_le_set[OF dist run2] low1 by simp
  have "l1 = l2" using le12 le21 by simp
  thus ?thesis using g1 g2 by simp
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

lemma pseq_fn_sat_fut_gc_agree:
  assumes dist: "distinct ps" and mf: "m \<le> lowest_tp sat"
  shows "pseq_fn_sat Temporal.Future sat (clean_up_pseq_fut_pos m ps) = pseq_fn_sat Temporal.Future sat ps"
  using get_pseq_fut_pos_agree[OF dist mf]
  by (simp add: pseq_fn_sat_def Let_def)

lemma pseq_fn_seq_fut_gc_agree:
  assumes dist: "distinct ps" and mf: "m \<le> beta_tp sv"
  shows "pseq_fn_seq Temporal.Future sv (clean_up_pseq_fut_pos m ps) = pseq_fn_seq Temporal.Future sv ps"
  using get_pseq_fut_pos_agree[OF dist mf]
  by (simp add: pseq_fn_seq_def Let_def)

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

lemma pseq_fn_seq_fut_fix:
  fixes ps :: "nat list"
  assumes sf: "sequence sv \<le> beta_tp sv"
      and mx: "sequence sv = 0 \<or> sequence sv - 1 \<notin> set ps"
  shows "pseq_fn_seq Temporal.Future sv ps = Seq (beta_tp sv) (sequence sv)"
proof -
  have "sequence sv \<le> low (get_pseq Temporal.Future (beta_tp sv) ps)"
    by (rule get_pseq_Future_low_ge_max[OF sf mx])
  hence m1: "min (sequence sv) (low (get_pseq Temporal.Future (beta_tp sv) ps)) = sequence sv"
    by (simp add: min_absorb1)
  show ?thesis by (simp add: pseq_fn_seq_def Let_def m1)
qed

lemma pseq_fn_sat_fut_gc_absorb:
  fixes ps :: "nat list"
  assumes dist: "distinct ps"
      and sf: "seq sat \<le> lowest_tp sat"
      and mx: "seq sat = 0 \<or> seq sat - 1 \<notin> set ps"
  shows "pseq_fn_sat Temporal.Future sat (clean_up_pseq_fut_pos m ps) = pseq_fn_sat Temporal.Future sat ps"
proof -
  have full: "seq sat \<le> low (get_pseq Temporal.Future (lowest_tp sat) ps)"
    by (rule get_pseq_Future_low_ge_max[OF sf mx])
  have sub: "set (clean_up_pseq_fut_pos m ps) \<subseteq> set ps"
    by (auto simp: clean_up_pseq_fut_pos_set)
  have "low (get_pseq Temporal.Future (lowest_tp sat) ps)
      \<le> low (get_pseq Temporal.Future (lowest_tp sat) (clean_up_pseq_fut_pos m ps))"
    by (rule get_pseq_Future_low_mono_subset[OF dist sub])
  with full have trunc: "seq sat \<le> low (get_pseq Temporal.Future (lowest_tp sat) (clean_up_pseq_fut_pos m ps))"
    by simp
  have m1: "min (seq sat) (low (get_pseq Temporal.Future (lowest_tp sat) ps)) = seq sat"
    using full by (simp add: min_absorb1)
  have m2: "min (seq sat) (low (get_pseq Temporal.Future (lowest_tp sat) (clean_up_pseq_fut_pos m ps))) = seq sat"
    using trunc by (simp add: min_absorb1)
  show ?thesis by (simp add: pseq_fn_sat_def Let_def m1 m2)
qed

lemma pseq_fn_seq_fut_gc_absorb:
  fixes ps :: "nat list"
  assumes dist: "distinct ps"
      and sf: "sequence sv \<le> beta_tp sv"
      and mx: "sequence sv = 0 \<or> sequence sv - 1 \<notin> set ps"
  shows "pseq_fn_seq Temporal.Future sv (clean_up_pseq_fut_pos m ps) = pseq_fn_seq Temporal.Future sv ps"
proof -
  have full: "sequence sv \<le> low (get_pseq Temporal.Future (beta_tp sv) ps)"
    by (rule get_pseq_Future_low_ge_max[OF sf mx])
  have sub: "set (clean_up_pseq_fut_pos m ps) \<subseteq> set ps"
    by (auto simp: clean_up_pseq_fut_pos_set)
  have "low (get_pseq Temporal.Future (beta_tp sv) ps)
      \<le> low (get_pseq Temporal.Future (beta_tp sv) (clean_up_pseq_fut_pos m ps))"
    by (rule get_pseq_Future_low_mono_subset[OF dist sub])
  with full have trunc: "sequence sv \<le> low (get_pseq Temporal.Future (beta_tp sv) (clean_up_pseq_fut_pos m ps))"
    by simp
  have m1: "min (sequence sv) (low (get_pseq Temporal.Future (beta_tp sv) ps)) = sequence sv"
    using full by (simp add: min_absorb1)
  have m2: "min (sequence sv) (low (get_pseq Temporal.Future (beta_tp sv) (clean_up_pseq_fut_pos m ps))) = sequence sv"
    using trunc by (simp add: min_absorb1)
  show ?thesis by (simp add: pseq_fn_seq_def Let_def m1 m2)
qed

text \<open>=== retained-set algebra for the insert waves (item 4): a fresh \<alpha> at/above the frontier
  extends the retained set pointwise (sub-frontier gap windows are untouched, so no dropped entry
  is resurrected); inserts under a DIFFERENT key leave the retained set unchanged. ===\<close>

lemma pos_retained_insert_ge:
  assumes mt: "(m :: nat) \<le> tp"
  shows "{i. (a, i) \<in> insert (a, tp) A \<and> (m \<le> i \<or> (\<forall>k. i < k \<and> k < m \<longrightarrow> (a, k) \<in> insert (a, tp) A))}
       = insert tp {i. (a, i) \<in> A \<and> (m \<le> i \<or> (\<forall>k. i < k \<and> k < m \<longrightarrow> (a, k) \<in> A))}"
proof -
  have win: "\<And>i k. i < k \<Longrightarrow> k < m \<Longrightarrow> ((a, k) \<in> insert (a, tp) A) = ((a, k) \<in> A)"
    using mt by auto
  show ?thesis
  proof (intro set_eqI iffI)
    fix i assume "i \<in> {i. (a, i) \<in> insert (a, tp) A \<and> (m \<le> i \<or> (\<forall>k. i < k \<and> k < m \<longrightarrow> (a, k) \<in> insert (a, tp) A))}"
    hence mem: "(a, i) \<in> insert (a, tp) A"
      and ret: "m \<le> i \<or> (\<forall>k. i < k \<and> k < m \<longrightarrow> (a, k) \<in> insert (a, tp) A)" by auto
    show "i \<in> insert tp {i. (a, i) \<in> A \<and> (m \<le> i \<or> (\<forall>k. i < k \<and> k < m \<longrightarrow> (a, k) \<in> A))}"
    proof (cases "i = tp")
      case True thus ?thesis by simp
    next
      case False
      hence memA: "(a, i) \<in> A" using mem by auto
      have "m \<le> i \<or> (\<forall>k. i < k \<and> k < m \<longrightarrow> (a, k) \<in> A)" using ret win by blast
      thus ?thesis using memA by auto
    qed
  next
    fix i assume "i \<in> insert tp {i. (a, i) \<in> A \<and> (m \<le> i \<or> (\<forall>k. i < k \<and> k < m \<longrightarrow> (a, k) \<in> A))}"
    thus "i \<in> {i. (a, i) \<in> insert (a, tp) A \<and> (m \<le> i \<or> (\<forall>k. i < k \<and> k < m \<longrightarrow> (a, k) \<in> insert (a, tp) A))}"
      using mt by auto
  qed
qed

lemma pos_retained_insert_other:
  assumes ne: "a' \<noteq> a"
  shows "{i. (a', i) \<in> insert (a, tp) A \<and> ((m :: nat) \<le> i \<or> (\<forall>k. i < k \<and> k < m \<longrightarrow> (a', k) \<in> insert (a, tp) A))}
       = {i. (a', i) \<in> A \<and> (m \<le> i \<or> (\<forall>k. i < k \<and> k < m \<longrightarrow> (a', k) \<in> A))}"
proof -
  have "\<And>k. ((a', k) \<in> insert (a, tp) A) = ((a', k) \<in> A)" using ne by auto
  thus ?thesis by auto
qed

text \<open>=== set-level bridges: the invariant pins the stored pseq only by its SET, so lift the
  agreement kernel to set form.  \<open>get_pseq\<close> depends on its list argument only through \<open>sort\<close>,
  hence is a congruence over distinct set-equal lists; combining with the filter-level agreement
  bridges ANY stored list whose set is the m-retained set against ANY full-inventory list.  The
  retained-emptiness kernel replaces the dropped back_index-exactness derivation in the fresh-key
  branches: an empty retained set forces the full walk from any anchor \<ge> m to be empty (a nonempty
  chain would make its top element retained — either \<ge> m directly, or by a vacuous gap window).
  \<open>compute_sat\<close> consumes its pseq only through \<open>get_pseq\<close>, so it inherits every bridge. ===\<close>

lemma get_pseq_set_cong:
  assumes d1: "distinct ps1" and d2: "distinct ps2" and s: "set ps1 = set ps2"
  shows "get_pseq mode b ps1 = get_pseq mode b ps2"
proof -
  have "sort ps1 = sort ps2"
    using d1 d2 s by (intro sorted_distinct_set_unique) auto
  thus ?thesis unfolding get_pseq_def Let_def by simp
qed

lemma get_pseq_fut_pos_agree_set:
  fixes psF :: "nat list"
  assumes dT: "distinct psT" and dF: "distinct psF"
      and sT: "set psT = {i. i \<in> set psF \<and> (m \<le> i \<or> (\<forall>k. i < k \<and> k < m \<longrightarrow> k \<in> set psF))}"
      and mb: "m \<le> b"
  shows "get_pseq Temporal.Future b psT = get_pseq Temporal.Future b psF"
proof -
  have s2: "set psT = set (clean_up_pseq_fut_pos m psF)"
    unfolding clean_up_pseq_fut_pos_set sT by auto
  have "get_pseq Temporal.Future b psT = get_pseq Temporal.Future b (clean_up_pseq_fut_pos m psF)"
    by (rule get_pseq_set_cong[OF dT clean_up_pseq_fut_pos_distinct[OF dF] s2])
  also have "... = get_pseq Temporal.Future b psF"
    by (rule get_pseq_fut_pos_agree[OF dF mb])
  finally show ?thesis .
qed

lemma get_pseq_fut_retained_empty:
  fixes psF :: "nat list"
  assumes empty: "{i. i \<in> set psF \<and> ((m :: nat) \<le> i \<or> (\<forall>k. i < k \<and> k < m \<longrightarrow> k \<in> set psF))} = {}"
      and mb: "m \<le> b"
  shows "get_pseq Temporal.Future b psF = Ranges.Range b b"
proof -
  obtain l where g: "get_pseq Temporal.Future b psF = Ranges.Range l b" and lb: "l \<le> b"
    using get_pseq_Future_shape by blast
  have lowg: "low (get_pseq Temporal.Future b psF) = l" using g by simp
  have "l = b"
  proof (rule ccontr)
    assume "l \<noteq> b"
    hence lltb: "l < b" using lb by simp
    hence "l \<le> b - 1" "b - 1 < b" by auto
    hence mem: "b - 1 \<in> set psF" using get_pseq_Future_low_mem_set lowg by blast
    have "b - 1 \<in> {i. i \<in> set psF \<and> (m \<le> i \<or> (\<forall>k. i < k \<and> k < m \<longrightarrow> k \<in> set psF))}"
    proof (cases "m \<le> b - 1")
      case True thus ?thesis using mem by auto
    next
      case False
      hence "m = b" using mb lltb by simp
      hence "\<forall>k. b - 1 < k \<and> k < m \<longrightarrow> k \<in> set psF" using lltb by auto
      thus ?thesis using mem by auto
    qed
    thus False using empty by auto
  qed
  thus ?thesis using g by simp
qed

lemma get_pseq_fut_retained_empty_nil:
  fixes psF :: "nat list"
  assumes empty: "{i. i \<in> set psF \<and> ((m :: nat) \<le> i \<or> (\<forall>k. i < k \<and> k < m \<longrightarrow> k \<in> set psF))} = {}"
      and mb: "m \<le> b"
  shows "get_pseq Temporal.Future b psF = get_pseq Temporal.Future b []"
  using get_pseq_fut_retained_empty[OF empty mb] by (simp add: get_pseq_def Let_def)

lemma compute_sat_fut_cong:
  assumes "get_pseq Temporal.Future tp ps1 = get_pseq Temporal.Future tp ps2"
  shows "compute_sat Temporal.Future tp I obs ps1 = compute_sat Temporal.Future tp I obs ps2"
  using assms by (simp add: compute_sat_def Let_def)

text \<open>=== operator-level glue for the \<beta>-insert wave: \<open>insert_beta_in_sats\<close> inherits the
  \<open>get_pseq\<close> congruence (its pseq flows only through \<open>compute_sat\<close>); ghost full-inventory lists
  exist for finite verdict sets; and a key with no m-live \<beta> has a vacuously live empty cell. ===\<close>

lemma insert_beta_in_sats_fut_cong:
  assumes "get_pseq Temporal.Future tp ps1 = get_pseq Temporal.Future tp ps2"
  shows "insert_beta_in_sats sats Temporal.Future tp I obs ps1
       = insert_beta_in_sats sats Temporal.Future tp I obs ps2"
  using compute_sat_fut_cong[OF assms] by (simp add: insert_beta_in_sats_def)

lemma slot_finite:
  assumes fin: "finite (A :: ('a \<times> nat) set)"
  shows "finite {j. (a, j) \<in> A}"
proof -
  have "{j. (a, j) \<in> A} \<subseteq> snd ` A" by force
  thus ?thesis using fin by (meson finite_imageI finite_subset)
qed

lemma slot_ghost_exists:
  assumes fin: "finite (A :: ('a \<times> nat) set)"
  shows "\<exists>psF. distinct psF \<and> set psF = {j. (a, j) \<in> A}"
proof -
  have "finite {j. (a, j) \<in> A}" by (rule slot_finite[OF fin])
  thus ?thesis
    by (intro exI[of _ "sorted_list_of_set {j. (a, j) \<in> A}"]) simp
qed

lemma wf_Sats_fut_live_empty:
  assumes nolive: "\<And>j. (v, j) \<in> ooov\<beta> \<Longrightarrow> j < (m :: nat)"
  shows "wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> v (Sats [] [])"
proof -
  have seq_empty: "\<And>i j. (v, i, j) \<in> SEQ_fut proj ooov\<alpha> {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j} \<Longrightarrow> False"
  proof -
    fix i j assume "(v, i, j) \<in> SEQ_fut proj ooov\<alpha> {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j}"
    hence "(v, j) \<in> ooov\<beta>" "m \<le> j" by (auto simp: SEQ_fut_def)
    thus False using nolive[of j] by simp
  qed
  show ?thesis
    unfolding wf_Sats_fut_live_def using seq_empty by auto
qed

lemma wf_Sats_fut_live_insert_beta_in_sats:
  assumes wf:       "wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> v sats"
      and pseq_inv: "set pseq = {j. (proj v, j) \<in> ooov\<alpha>}"
      and pseq_dst: "distinct pseq"
      and wfobs:    "wf_obs_seq obs"
      and mi:       "m \<le> i"
  shows "wf_Sats_fut_live m proj I obs ooov\<alpha> (insert (v, i) ooov\<beta>) v
           (fst (insert_beta_in_sats sats Temporal.Future i I obs pseq))"
proof -
  let ?\<beta>' = "insert (v, i) ooov\<beta>"
  let ?B = "{(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j}"
  let ?B' = "{(b, j). (b, j) \<in> ?\<beta>' \<and> m \<le> j}"
  obtain res ov where cs: "compute_sat Temporal.Future i I obs pseq = (res, ov)"
    by (cases "compute_sat Temporal.Future i I obs pseq") auto
  have wf_act: "\<forall>s\<in>set (active sats). wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v s"
    using wf by (simp add: wf_Sats_fut_live_def)
  have sorted_tp: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (active sats)"
    using wf by (simp add: wf_Sats_fut_live_def)
  have sorted_p: "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) (parked sats)"
    using wf by (simp add: wf_Sats_fut_live_def)
  have nov: "\<not> overlap (active sats) Temporal.Future" using wf by (simp add: wf_Sats_fut_live_def)
  have park_beta\<beta>_base: "\<forall>s\<in>set (parked sats). (v, beta_tp s) \<in> ooov\<beta>" using wf by (simp add: wf_Sats_fut_live_def)
  have park_beta\<beta>': "\<forall>s\<in>set (parked sats). (v, beta_tp s) \<in> ?\<beta>'" using park_beta\<beta>_base by blast
  have hact: "\<forall>s\<in>set (active sats). m \<le> highest_tp s" using wf by (simp add: wf_Sats_fut_live_def)
  have bpark: "\<forall>s\<in>set (parked sats). m \<le> beta_tp s" using wf by (simp add: wf_Sats_fut_live_def)
  have c6_base:
    "\<forall>i' j. (v,i',j) \<in> SEQ_fut proj ooov\<alpha> ?B \<longrightarrow>
       (if \<exists>k. (v,k,j) \<in> SEQ_fut proj ooov\<alpha> ?B \<and> tp_qualifies I obs k j
        then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
        else \<exists>s\<in>set (parked sats). beta_tp s = j)"
    using wf by (simp add: wf_Sats_fut_live_def) (meson atLeastAtMost_iff)
  have wf_act': "\<forall>s\<in>set (active sats). wf_Sat_fut proj I obs ooov\<alpha> ?\<beta>' v s"
    using wf_act wf_Sat_insert_beta_any_fut by blast
  have seq_eq_off: "\<And>i' j. j \<noteq> i \<Longrightarrow>
      ((v,i',j) \<in> SEQ_fut proj ooov\<alpha> ?B') = ((v,i',j) \<in> SEQ_fut proj ooov\<alpha> ?B)"
    by (auto simp: SEQ_fut_def)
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
    have d_p: "distinct (map beta_tp (parked sats))"
      using sorted_p sorted_wrt_map_mono strict_sorted_iff by blast
    let ?ys = "parked sats @ [seq_val]"
    have d_y: "distinct (map beta_tp ?ys)" using d_p fresh' by auto
    have d_z: "distinct (map beta_tp ?parked')"
      by (metis (no_types, lifting) d_y length_map length_sort set_sort
            card_distinct distinct_card set_map)
    have s_z: "sorted (map beta_tp ?parked')" by (rule sorted_sort_key)
    have c3: "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) ?parked'"
      using sorted_distinct_imp_strict_by_key[OF s_z d_z] .
    have set_parked'_eq: "set ?parked' = insert seq_val (set (parked sats))" by simp
    have cs_Inl: "compute_sat Temporal.Future i I obs pseq = (Inl seq_val, ov)" using cs Inl by simp
    have no_out_i: "\<not> (\<exists>k. (v,k,i) \<in> SEQ_fut proj ooov\<alpha> ?\<beta>'
                         \<and> tp_qualifies I obs k i)"
      using compute_sat_Inl_no_out_fut[where proj=proj and v=v, OF cs_Inl wfobs pseq_inv pseq_dst] by simp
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
    have eok_act': "\<forall>s\<in>set (active sats). sat_endpoints_ok_fut I obs s" using wf by (simp add: wf_Sats_fut_live_def)
    have run_park': "\<forall>s\<in>set (parked sats). \<forall>k\<in>{sequence s ..< beta_tp s}. (proj v, k) \<in> ooov\<alpha>"
      using wf by (simp add: wf_Sats_fut_live_def)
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
    have c9inl: "\<forall>s\<in>set (active sats). \<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> ooov\<alpha>" using wf by (simp add: wf_Sats_fut_live_def)
    (* c11: the fresh parked cell anchors at i \<ge> m; the rest carry the assumption *)
    have c11: "\<forall>s\<in>set ?parked'. m \<le> beta_tp s"
      using bpark set_parked'_eq beta_seq mi by auto
    show ?thesis
      unfolding result_eq wf_Sats_fut_live_def Sats.sel
      using wf_act' sorted_tp c3 nov eok_act' c_run c8_inl c6 c9inl hact c11 by blast
    qed
  next
    case (Inr lone)
    have cs_Inr: "compute_sat Temporal.Future i I obs pseq = (Inr lone, ov)" using cs Inr by simp
    have wf_lone': "wf_Sat_fut proj I obs ooov\<alpha> ?\<beta>' v lone"
      using compute_sat_Inr_wf_Sat_fut[where proj=proj and v=v, OF cs_Inr wfobs pseq_inv pseq_dst] by simp
    from compute_sat_Inr_shape_fut[OF cs_Inr]
    have lone_shape: "lone = Sat i i (low (get_pseq Temporal.Future i pseq)) (low ov) (up ov)" by simp
    have lone_lt: "lowest_tp lone = i" and lone_ht: "highest_tp lone = i" by (simp_all add: lone_shape)
    have single': "highest_tp lone = lowest_tp lone" using lone_lt lone_ht by simp
    have eok_lone: "sat_endpoints_ok_fut I obs lone"
      by (rule compute_sat_Inr_endpoints_fut[OF cs_Inr])
    have eok_act'': "\<forall>s\<in>set (active sats). sat_endpoints_ok_fut I obs s" using wf by (simp add: wf_Sats_fut_live_def)
    have run_park'': "\<forall>s\<in>set (parked sats). \<forall>k\<in>{sequence s ..< beta_tp s}. (proj v, k) \<in> ooov\<alpha>"
      using wf by (simp add: wf_Sats_fut_live_def)
    have live_act: "\<forall>s\<in>set (active sats). \<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> ooov\<alpha>"
      using wf by (simp add: wf_Sats_fut_live_def)
    have live_lone: "\<forall>k\<in>{highest_out lone ..< highest_tp lone}. (proj v, k) \<in> ooov\<alpha>"
    proof -
      have run: "\<forall>k\<in>{seq lone ..< lowest_tp lone}. (proj v, k) \<in> ooov\<alpha>"
        using wf_lone' by (auto simp: wf_Sat_fut_def wf_Sat_pre_def)
      have b1: "seq lone \<le> lowest_out lone" and b2: "lowest_out lone \<le> highest_out lone"
        using wf_lone' by (auto simp: wf_Sat_fut_def wf_Sat_pre_def)
      have slo: "seq lone \<le> highest_out lone" using b1 b2 by linarith
      show ?thesis using run slo lone_lt lone_ht by force
    qed
    (* lone produces output exactly at tp i: active_beta over ?\<beta>' holds at i *)
    have lone_out: "{lowest_out lone..highest_out lone}
          = {q. \<exists>j'. (v,q,j') \<in> SEQ_fut proj ooov\<alpha> ?\<beta>' \<and> lowest_tp lone \<le> j' \<and> j' \<le> highest_tp lone
                     \<and> tp_qualifies I obs q j'}"
      using wf_lone' by (simp add: wf_Sat_fut_def)
    have lone_lohi: "lowest_out lone \<le> highest_out lone"
      using wf_lone' by (simp add: wf_Sat_fut_def wf_Sat_pre_def)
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
        have wfs': "wf_Sat_fut proj I obs ooov\<alpha> ?\<beta>' v s" using wf_act' s_in by blast
        have nc: "\<not> is_connected Temporal.Future lone s" using no_conn s_in by blast
        show "highest_tp lone < lowest_tp s \<or> highest_tp s < lowest_tp lone"
          by (rule no_conn_single_imp_off_region_fut[OF wfs' wf_lone' single' nc])
      qed
      from wf_Sats_insert_into_active_no_overlap_struct_fut[OF wf_act' sorted_tp nov wf_lone' no_conn dr']
      have c1: "\<forall>s\<in>set (sort_key highest_tp (active sats @ [lone])). wf_Sat_fut proj I obs ooov\<alpha> ?\<beta>' v s"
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
            have "m \<le> i" by (rule mi)
            hence "(v,k,i) \<in> SEQ_fut proj ooov\<alpha> ?B'" using H by (auto simp: SEQ_fut_def)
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
      have c_eok: "\<forall>s\<in>set (sort_key highest_tp (active sats @ [lone])). sat_endpoints_ok_fut I obs s"
        using eok_act'' eok_lone set_act'_eq by auto
      have c9no: "\<forall>s\<in>set (sort_key highest_tp (active sats @ [lone])). \<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> ooov\<alpha>"
        using live_act live_lone set_act'_eq by auto
      (* c10: lone anchors at i \<ge> m; the rest carry the assumption *)
      have cc10: "\<forall>s\<in>set (sort_key highest_tp (active sats @ [lone])). m \<le> highest_tp s"
        using hact set_act'_eq lone_ht mi by auto
      show ?thesis
        unfolding result_eq inner_eq wf_Sats_fut_live_def Sats.sel
        using c1 c2 sorted_p c4 c_eok run_park'' park_beta\<beta>' c6 c9no cc10 bpark by blast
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
      have wf_mid': "\<forall>x\<in>set ?mid. wf_Sat_fut proj I obs ooov\<alpha> ?\<beta>' v x"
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
      (* frontier bound over the whole merge block: needed for the sub-frontier coverage case *)
      have block_alive: "\<forall>e\<in>insert lone (set ?mid). m \<le> highest_tp e"
        using hact mid_sub lone_ht mi by auto
      have cover': "\<forall>j q. fold min (map lowest_tp ?mid) (lowest_tp lone) \<le> j
                          \<and> j \<le> fold max (map highest_tp ?mid) (highest_tp lone)
                          \<and> (v,q,j) \<in> SEQ_fut proj ooov\<alpha> ?\<beta>' \<and> tp_qualifies I obs q j
                        \<longrightarrow> (\<exists>e\<in>insert lone (set ?mid). lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
      proof (intro allI impI, elim conjE)
        fix j q
        assume jL: "fold min (map lowest_tp ?mid) (lowest_tp lone) \<le> j"
           and jH: "j \<le> fold max (map highest_tp ?mid) (highest_tp lone)"
           and seqj: "(v,q,j) \<in> SEQ_fut proj ooov\<alpha> ?\<beta>'"
           and irq: "tp_qualifies I obs q j"
        show "\<exists>e\<in>insert lone (set ?mid). lowest_tp e \<le> j \<and> j \<le> highest_tp e"
        proof (cases "j = i")
          case True
          have "lowest_tp lone \<le> j \<and> j \<le> highest_tp lone" using lone_lt lone_ht True by simp
          thus ?thesis by blast
        next
          case Fji: False
          show ?thesis
          proof (cases "m \<le> j")
            case True
            have seqB': "(v,q,j) \<in> SEQ_fut proj ooov\<alpha> ?B'" using seqj True by (auto simp: SEQ_fut_def)
            have seqB: "(v,q,j) \<in> SEQ_fut proj ooov\<alpha> ?B" using seqB' seq_eq_off[OF Fji] by simp
            have cond: "\<exists>k. (v,k,j) \<in> SEQ_fut proj ooov\<alpha> ?B \<and> tp_qualifies I obs k j"
              using seqB irq by blast
            have "\<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}"
            proof -
              from c6_base seqB
              have "if \<exists>k. (v,k,j) \<in> SEQ_fut proj ooov\<alpha> ?B \<and> tp_qualifies I obs k j
                    then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
                    else \<exists>s\<in>set (parked sats). beta_tp s = j" by blast
              thus ?thesis using cond by simp
            qed
            then obtain s where sin: "s\<in>set (active sats)" and sj1: "lowest_tp s \<le> j" and sj2: "j \<le> highest_tp s" by auto
            have sep: "(\<forall>x\<in>set (map snd (takeWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats)))).
                          highest_tp x < lowest_tp (fst (chain_merge Temporal.Future lone ?mid [])))
                     \<and> (\<forall>y\<in>set (map snd (dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats))))).
                          highest_tp (fst (chain_merge Temporal.Future lone ?mid [])) < lowest_tp y)"
              by (rule merge_block_region_sep_fut[OF wf_act' sorted_tp nov wf_lone' wfobs conn_ex eok_lone eok_act''])
            have cclt: "lowest_tp (fst (chain_merge Temporal.Future lone ?mid [])) = fold min (map lowest_tp ?mid) (lowest_tp lone)"
              by (rule chain_merge_lowest_tp_fut)
            have ccht: "highest_tp (fst (chain_merge Temporal.Future lone ?mid [])) = fold max (map highest_tp ?mid) (highest_tp lone)"
              by (rule chain_merge_highest_tp_fut)
            have split3: "(map snd (takeWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats)))) @ ?mid
                        @ (map snd (dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats))))) = active sats"
              using active_split3[of ?conn "active sats"] by simp
            have "s \<in> set ?mid"
            proof -
              have "s \<in> set (map snd (takeWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats))))
                  \<or> s \<in> set ?mid
                  \<or> s \<in> set (map snd (dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats)))))"
                using sin split3 by auto (metis (no_types, lifting) Un_iff list.set_map set_append)
              moreover have "s \<notin> set (map snd (takeWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats))))"
              proof
                assume "s \<in> set (map snd (takeWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats))))"
                hence "highest_tp s < lowest_tp (fst (chain_merge Temporal.Future lone ?mid []))" using sep by blast
                with cclt jL sj2 show False by linarith
              qed
              moreover have "s \<notin> set (map snd (dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats)))))"
              proof
                assume "s \<in> set (map snd (dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats)))))"
                hence "highest_tp (fst (chain_merge Temporal.Future lone ?mid [])) < lowest_tp s" using sep by blast
                with ccht jH sj1 show False by linarith
              qed
              ultimately show ?thesis by blast
            qed
            thus ?thesis using sj1 sj2 by blast
          next
            case mdead: False
            (* sub-frontier anchor: inlined dead_tp_within_cluster_sat_fut@NegativeUntil617
               (NU-local, hence not importable) - the min-lowest block element e has
               m \<le> highest_tp e, and j < m forces j \<le> highest_tp e *)
            have neB: "insert lone (set ?mid) \<noteq> {}" by blast
            have finB: "finite (insert lone (set ?mid))" by simp
            have jlo: "Min (lowest_tp ` insert lone (set ?mid)) \<le> j"
            proof -
              have seteq: "lowest_tp ` insert lone (set ?mid) = set (lowest_tp lone # map lowest_tp ?mid)"
                by (simp add: image_image)
              have "Min (lowest_tp ` insert lone (set ?mid)) = fold min (map lowest_tp ?mid) (lowest_tp lone)"
                unfolding seteq by (rule Min.set_eq_fold)
              thus ?thesis using jL by simp
            qed
            have "Min (lowest_tp ` insert lone (set ?mid)) \<in> lowest_tp ` insert lone (set ?mid)"
            proof (rule Min_in)
              show "finite (lowest_tp ` insert lone (set ?mid))"
                by (rule finite_imageI[OF finB])
              show "lowest_tp ` insert lone (set ?mid) \<noteq> {}" by simp
            qed
            then obtain e where e_in: "e \<in> insert lone (set ?mid)"
              and elo: "lowest_tp e = Min (lowest_tp ` insert lone (set ?mid))" by force
            have aelive: "m \<le> highest_tp e" using block_alive e_in by blast
            have jle: "j \<le> highest_tp e"
            proof (rule ccontr)
              assume "\<not> j \<le> highest_tp e"
              hence "highest_tp e \<le> j" by simp
              hence "m \<le> j" using aelive by simp
              thus False using mdead by simp
            qed
            have "lowest_tp e \<le> j" using elo jlo by simp
            thus ?thesis using e_in jle by blast
          qed
        qed
      qed
      have cc_wf: "wf_Sat_fut proj I obs ooov\<alpha> ?\<beta>' v (fst (chain_merge Temporal.Future lone ?mid []))"
        by (rule chain_merge_wf_cov_fut[OF wf_lone' wf_mid' conn_mid cover' wfobs])
      from wf_Sats_insert_into_active_merge_struct_fut[OF wf_act' sorted_tp nov cc_wf wf_lone' wfobs conn_ex eok_lone eok_act'']
      have c1: "\<forall>s\<in>set (fst (merge_sat_into_active Temporal.Future lone ?conn (active sats))).
                  wf_Sat_fut proj I obs ooov\<alpha> ?\<beta>' v s"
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
      have cc_lt: "lowest_tp ?cc = fold min (map lowest_tp ?mid) (lowest_tp lone)" by (rule chain_merge_lowest_tp_fut)
      have cc_ht: "highest_tp ?cc = fold max (map highest_tp ?mid) (highest_tp lone)" by (rule chain_merge_highest_tp_fut)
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
            have "m \<le> i" by (rule mi)
            hence "(v,k,i) \<in> SEQ_fut proj ooov\<alpha> ?B'" using H by (auto simp: SEQ_fut_def)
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
      have eok_mid: "\<forall>e\<in>insert lone (set ?mid). sat_endpoints_ok_fut I obs e"
        using eok_lone eok_act'' mid_sub by auto
      have eok_cc: "sat_endpoints_ok_fut I obs ?cc"
        by (rule chain_merge_endpoints_fut[OF wfobs cc_wf eok_mid])
      have c_eok: "\<forall>s\<in>set ?res. sat_endpoints_ok_fut I obs s"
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
          by (rule chain_merge_run_covered_upper_fut[where proj=proj and v=v, OF live_lone live_mid])
        show ?thesis unfolding meq_h using live_act live_cc pre_sub post_sub by auto
      qed
      (* c10: merged cell takes fold-max of highest_tp \<ge> highest_tp lone = i \<ge> m; pre/post carry *)
      have cc10: "\<forall>s\<in>set ?res. m \<le> highest_tp s"
      proof -
        have cc_ge: "m \<le> highest_tp ?cc"
          using cc_ht lone_ht mi fold_max_ge_base[of "highest_tp lone" "map highest_tp ?mid"] by simp
        show ?thesis unfolding meq using hact cc_ge
          by (auto dest!: set_zip_rightD set_takeWhileD set_dropWhile_subset[THEN subsetD])
      qed
      show ?thesis
        unfolding result_eq inner_eq wf_Sats_fut_live_def Sats.sel
        using c1 c2 sorted_p c4 c_eok run_park'' park_beta\<beta>' c6 c9mrg cc10 bpark by blast
    qed
  qed
qed

lemma back_index_all_\<beta>_notin_nil:
  assumes nbi: "a \<notin> fst ` set back_index"
  shows "back_index_all_\<beta> a back_index = []"
proof (cases "find (\<lambda>(val, _). val = a) back_index")
  case None thus ?thesis by (simp add: back_index_all_\<beta>_def)
next
  case (Some z)
  obtain val' vals where zz: "z = (val', vals)" by (cases z)
  with Some have fv: "find (\<lambda>(val, _). val = a) back_index = Some (val', vals)" by simp
  have inbi: "(val', vals) \<in> set back_index" by (metis fv find_Some_iff nth_mem)
  have va: "val' = a" by (metis (mono_tags, lifting) case_prodD find_Some_iff2 fv)
  have "a \<in> fst ` set back_index" using inbi va by force
  with nbi show ?thesis by simp
qed

text \<open>Live congruence: \<open>wf_Sats_fut_live\<close> only consults \<open>ooov\<alpha>\<close> at key \<open>proj v\<close> and \<open>ooov\<beta>\<close>
  at key \<open>v\<close> (the live-anchored SEQ set \<open>{(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j}\<close> is only entered
  through \<open>(v, \<cdot>)\<close> pairs of the SEQ triple).  Port of \<open>wf_Sats_cong_fut\<close>@Until.thy:4614 with
  the identical simp incantation plus the live filter (discharged by the same pointwise
  rewrites after \<open>SEQ_fut_def\<close>/case-prod normalisation).\<close>
lemma wf_Sats_fut_live_cong:
  assumes a: "\<forall>j. ((proj v, j) \<in> ooov\<alpha>') = ((proj v, j) \<in> ooov\<alpha>)"
      and b: "\<forall>j. ((v, j) \<in> ooov\<beta>') = ((v, j) \<in> ooov\<beta>)"
  shows "wf_Sats_fut_live m proj I obs ooov\<alpha>' ooov\<beta>' v sats
       = wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> v sats"
  using a b
  by (simp add: wf_Sats_fut_live_def wf_Sat_pre_def wf_Sat_fut_def active_beta_fut_def
                SEQ_fut_def region_subsumes_fut_def)

text \<open>Off-key cells are untouched by a \<beta>-insert under a DIFFERENT \<beta>-key: C1/C7/C8's \<open>ooov\<beta>\<close>
  occurrences only pick up \<open>(v', \<cdot>)\<close> pairs, and the output-hull equality in \<open>wf_Sat_fut\<close> is
  invariant because \<open>SEQ_fut\<close> only gains \<open>(v, \<cdot>, \<cdot>)\<close> triples.  (Live analogue of the
  \<open>cong\<close>/\<open>memb\<close> pair inside \<open>wf_sats_content_insert_beta_fut\<close>@Until.thy:4684.)\<close>
lemma wf_Sats_fut_live_offkey:
  assumes ne: "v' \<noteq> v"
      and wf: "wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> v' sats"
  shows "wf_Sats_fut_live m proj I obs ooov\<alpha> (insert (v, i) ooov\<beta>) v' sats"
proof -
  have a: "\<forall>j. ((proj v', j) \<in> ooov\<alpha>) = ((proj v', j) \<in> ooov\<alpha>)" by simp
  have b: "\<forall>j. ((v', j) \<in> insert (v, i) ooov\<beta>) = ((v', j) \<in> ooov\<beta>)" using ne by auto
  show ?thesis
    using wf wf_Sats_fut_live_cong[where proj=proj and v=v' and m=m and I=I and obs=obs
        and ooov\<alpha>'=ooov\<alpha> and ooov\<alpha>=ooov\<alpha>
        and ooov\<beta>'="insert (v, i) ooov\<beta>" and ooov\<beta>=ooov\<beta> and sats=sats, OF a b]
    by simp
qed

(* ===== shared scaffolding: the operator's pre-cell data extracted from wf_untili_gc ===== *)

text \<open>The stored pseq at any key is distinct and equal to the m-retained set.  (Replaces the
  full-slot equation of \<open>wf_untili\<close>; the fresh-key case yields the EMPTY retained set from the
  invariant's None branch.)  Stated over the operator's case expression so all three trio
  members share it.\<close>
lemma wf_untili_gc_pseq_facts:
  assumes wf: "wf_untili_gc m wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
  shows "distinct (case sats_seqs a of Some (_, p) \<Rightarrow> p | None \<Rightarrow> [])"
    and "set (case sats_seqs a of Some (_, p) \<Rightarrow> p | None \<Rightarrow> [])
       = {j. (a, j) \<in> ooov\<alpha> \<and> (m \<le> j \<or> (\<forall>k. j < k \<and> k < m \<longrightarrow> (a, k) \<in> ooov\<alpha>))}"
proof -
  note wfd = wf[unfolded wf_untili_gc_def]
  from wfd have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
          wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
        \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> (\<forall>k. i < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ooov\<alpha>))})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index
        \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> (\<forall>k. i < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ooov\<alpha>))} = {}"
    by meson
  show "distinct (case sats_seqs a of Some (_, p) \<Rightarrow> p | None \<Rightarrow> [])"
  proof (cases "sats_seqs a")
    case None thus ?thesis by simp
  next
    case (Some ip)
    obtain inn p where ipe: "ip = (inn, p)" by (cases ip)
    have "distinct p" using PKin[rule_format, of a a] Some ipe by (auto split: option.splits)
    thus ?thesis using Some ipe by simp
  qed
  show "set (case sats_seqs a of Some (_, p) \<Rightarrow> p | None \<Rightarrow> [])
      = {j. (a, j) \<in> ooov\<alpha> \<and> (m \<le> j \<or> (\<forall>k. j < k \<and> k < m \<longrightarrow> (a, k) \<in> ooov\<alpha>))}"
  proof (cases "sats_seqs a")
    case None
    have "{j. (a, j) \<in> ooov\<alpha> \<and> (m \<le> j \<or> (\<forall>k. j < k \<and> k < m \<longrightarrow> (a, k) \<in> ooov\<alpha>))} = {}"
      using PKin[rule_format, of a a] None by (auto split: option.splits)
    thus ?thesis using None by simp
  next
    case (Some ip)
    obtain inn p where ipe: "ip = (inn, p)" by (cases ip)
    have "set p = {j. (a, j) \<in> ooov\<alpha> \<and> (m \<le> j \<or> (\<forall>k. j < k \<and> k < m \<longrightarrow> (a, k) \<in> ooov\<alpha>))}"
      using PKin[rule_format, of a a] Some ipe by (auto split: option.splits)
    thus ?thesis using Some ipe by simp
  qed
qed

text \<open>The operator's pre-cell at key \<open>proj v\<close> / \<beta>-key \<open>v\<close> is live-wf: stored cells by the
  invariant's Some-branch; MISSING cells (fresh key, or key without a v-cell) are \<open>Sats [] []\<close>
  and live-wf by \<open>wf_Sats_fut_live_empty\<close> - an m-live \<open>(v, j) \<in> ooov\<beta>\<close> would force the cell to
  exist via the invariant's cell-existence conjunct.  CAUTION: this replaces the base
  None-branch derivations at Until.thy:9910/11692-11695 which used \<open>wf_untili\<close>'s DROPPED
  image equations to get \<open>v \<notin> fst ` ooov\<beta>\<close> / an empty \<alpha>-slot - unavailable under GC.\<close>
lemma wf_untili_gc_cell_live:
  assumes wf: "wf_untili_gc m wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
  shows "wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> v
           (case sats_seqs (proj v) of
              Some (inner, _) \<Rightarrow> (case inner v of Some s \<Rightarrow> s | None \<Rightarrow> Sats [] [])
            | None \<Rightarrow> Sats [] [])"
proof -
  note wfd = wf[unfolded wf_untili_gc_def]
  from wfd have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
          wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
        \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> (\<forall>k. i < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ooov\<alpha>))})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index
        \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> (\<forall>k. i < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ooov\<alpha>))} = {}"
    by meson
  have CE: "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> m \<le> j \<longrightarrow>
      (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats)"
    using wfd by blast
  show ?thesis
  proof (cases "sats_seqs (proj v)")
    case None
    have blt: "\<And>j. (v, j) \<in> ooov\<beta> \<Longrightarrow> j < m"
    proof -
      fix j assume vj: "(v, j) \<in> ooov\<beta>"
      show "j < m"
      proof (rule ccontr)
        assume "\<not> j < m"
        hence "m \<le> j" by simp
        then obtain inner pseq sats where "sats_seqs (proj v) = Some (inner, pseq)"
          using CE vj by blast
        thus False using None by simp
      qed
    qed
    show ?thesis using None wf_Sats_fut_live_empty[OF blt] by simp
  next
    case (Some ip)
    obtain inner0 p0 where ipe: "ip = (inner0, p0)" by (cases ip)
    have spv: "sats_seqs (proj v) = Some (inner0, p0)" using Some ipe by simp
    show ?thesis
    proof (cases "inner0 v")
      case None
      have blt: "\<And>j. (v, j) \<in> ooov\<beta> \<Longrightarrow> j < m"
      proof -
        fix j assume vj: "(v, j) \<in> ooov\<beta>"
        show "j < m"
        proof (rule ccontr)
          assume "\<not> j < m"
          hence "m \<le> j" by simp
          then obtain inner pseq sats where e1: "sats_seqs (proj v) = Some (inner, pseq)"
            and e2: "inner v = Some sats" using CE vj by blast
          have "inner = inner0" using e1 spv by simp
          thus False using e2 None by simp
        qed
      qed
      show ?thesis using spv None wf_Sats_fut_live_empty[OF blt] by simp
    next
      case (Some s)
      have "wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> v s"
        using PKin[rule_format, of "proj v" v] spv Some by (auto split: option.splits)
      thus ?thesis using spv Some by simp
    qed
  qed
qed

text \<open>GHOST BRIDGE: the stored (m-retained) pseq drives \<open>insert_beta_in_sats\<close> at anchor
  \<open>i \<ge> m\<close> exactly like the ghost FULL-slot list - the operator consults pseq only through
  \<open>get_pseq Temporal.Future i\<close> (\<open>insert_beta_in_sats_fut_cong\<close>), and the retained walk agrees
  with the full walk at anchors \<ge> m (\<open>get_pseq_fut_pos_agree_set\<close>).  The fresh-key branch
  (psT = [], retained set empty) is the degenerate instance of the same agreement lemma
  (set [] = the empty psF-relative retained set), so no separate nil bridge is needed
  (\<open>get_pseq_fut_retained_empty_nil\<close> remains available as a fallback).\<close>
lemma gc_pseq_bridge:
  fixes m :: nat
  assumes dT: "distinct psT"
      and rT: "set psT = {j. (a, j) \<in> A \<and> (m \<le> j \<or> (\<forall>k. j < k \<and> k < m \<longrightarrow> (a, k) \<in> A))}"
      and dF: "distinct psF"
      and sF: "set psF = {j. (a, j) \<in> A}"
      and mi: "m \<le> i"
  shows "insert_beta_in_sats sats Temporal.Future i I obs psT
       = insert_beta_in_sats sats Temporal.Future i I obs psF"
proof -
  have sT: "set psT = {j. j \<in> set psF \<and> (m \<le> j \<or> (\<forall>k. j < k \<and> k < m \<longrightarrow> k \<in> set psF))}"
    using rT by (auto simp: sF)
  show ?thesis
    by (rule insert_beta_in_sats_fut_cong[OF get_pseq_fut_pos_agree_set[OF dT dF sT mi]])
qed

(* ===== the live out heart (genuinely new content: the watermark leg, design point D) ===== *)

text \<open>Cell-level output equation at the LIVE invariant.  Port of
  \<open>insert_beta_in_sats_out_fut\<close>@Until.thy:9816 with \<open>wf_Sats_fut \<rightarrow> wf_Sats_fut_live\<close>.
  The pseq hypothesis stays the FULL slot (callers instantiate at the ghost).  New hypothesis
  \<open>bandm\<close>: every output of the new band is \<ge> m.  It closes the GC gap: under GC the per-cell
  coverage (C8) only covers m-LIVE anchors, so the subtraction hull could in principle miss
  outputs anchored ONLY by dead (GC'd) \<beta>'s - but any full-SEQ witness \<open>(v, q, j)\<close> of a band
  output q has \<open>q \<le> j\<close> (\<open>SEQ_fut\<close> runs UP), hence \<open>m \<le> q \<le> j\<close>: the anchor is live and
  live-C8 coverage applies exactly as in the base proof.  Dead-only-anchored old outputs are
  < m (dead cells had \<open>highest_out \<le> highest_tp < m\<close>) and thus never meet the band.\<close>
lemma insert_beta_in_sats_out_fut_live:
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> v sats"
      and inv:   "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and dist:  "distinct pseq"
      and bandm: "\<And>q. (v, q, i) \<in> SEQ_fut proj ooov\<alpha> (insert (v, i) ooov\<beta>)
                    \<Longrightarrow> tp_qualifies I obs q i \<Longrightarrow> m \<le> q"
  shows "set (snd (insert_beta_in_sats sats Temporal.Future i I obs pseq))
       = {q. (v, q, i) \<in> SEQ_fut proj ooov\<alpha> (insert (v, i) ooov\<beta>)
             \<and> tp_qualifies I obs q i
             \<and> \<not> (\<exists>j. (v, q, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs q j)}"
  (is "_ = ?D")
proof -
  obtain result ov where cs: "compute_sat Temporal.Future i I obs pseq = (result, ov)" by fastforce
  show ?thesis
  proof (cases result)
    case (Inl sq)
    have csInl: "compute_sat Temporal.Future i I obs pseq = (Inl sq, ov)" using cs Inl by simp
    have noout: "\<not> (\<exists>k. (v, k, i) \<in> SEQ_fut proj ooov\<alpha> (insert (v, i) ooov\<beta>)
                       \<and> tp_qualifies I obs k i)"
      using compute_sat_Inl_no_out_fut[where proj = proj and v = v, OF csInl wfobs inv dist] by simp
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
    have wfl: "wf_Sat_fut proj I obs ooov\<alpha> (insert (v, i) ooov\<beta>) v lone"
      by (rule compute_sat_Inr_wf_Sat_fut[where proj = proj and v = v, OF csInr wfobs inv dist])
    have lonef: "seq lone \<le> lowest_out lone \<and> lowest_out lone \<le> highest_out lone \<and> highest_out lone \<le> highest_tp lone"
      using wfl by (auto simp: wf_Sat_fut_unfold)
    from wf[unfolded wf_Sats_fut_live_def]
    have wfa: "\<forall>s\<in>set (active sats). wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v s"
      and srt: "sorted_wrt (\<lambda>a b. highest_tp a < lowest_tp b) (active sats)"
      and nov: "\<not> overlap (active sats) Temporal.Future" by blast+
    have c8: "\<forall>q j. (v, q, j) \<in> SEQ_fut proj ooov\<alpha> {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j} \<longrightarrow>
          (if \<exists>q'. (v, q', j) \<in> SEQ_fut proj ooov\<alpha> {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j} \<and> tp_qualifies I obs q' j
           then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
           else \<exists>s\<in>set (parked sats). beta_tp s = j)"
      using wf[unfolded wf_Sats_fut_live_def] by blast
    have uo: "set (snd (insert_into_active_inner Temporal.Future (active sats) lone True))
        = {lowest_out lone..highest_out lone} - (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
      by (rule insert_into_active_inner_out_fut[OF wfobs wfa srt nov lonef])
    have nr: "{lowest_out lone..highest_out lone}
        = {q. (v, q, i) \<in> SEQ_fut proj ooov\<alpha> (insert (v, i) ooov\<beta>) \<and> tp_qualifies I obs q i}"
      by (rule compute_sat_Inr_newreach_fut[where proj = proj and v = v and ooov\<beta> = ooov\<beta>,
            OF csInr wfobs inv dist])
    have hullsub: "(\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})
        \<subseteq> {q. \<exists>j. (v, q, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs q j}"
    proof
      fix q assume "q \<in> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
      then obtain s where sa: "s \<in> set (active sats)" and qs: "q \<in> {lowest_out s..highest_out s}" by blast
      have wfs: "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v s" using wfa sa by blast
      have "{lowest_out s..highest_out s} =
            {q. \<exists>j. (v, q, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s
                    \<and> tp_qualifies I obs q j}"
        using wfs by (simp add: wf_Sat_fut_def)
      thus "q \<in> {q. \<exists>j. (v, q, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs q j}"
        using qs by auto
    qed
    have covband: "\<And>q j. q \<in> {lowest_out lone..highest_out lone}
        \<Longrightarrow> (v, q, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<Longrightarrow> tp_qualifies I obs q j
        \<Longrightarrow> \<exists>s\<in>set (active sats). lowest_out s \<le> q \<and> q \<le> highest_out s"
    proof -
      fix q j assume qb: "q \<in> {lowest_out lone..highest_out lone}"
        and seqj: "(v, q, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta>" and qj: "tp_qualifies I obs q j"
      have mem_nr: "(v, q, i) \<in> SEQ_fut proj ooov\<alpha> (insert (v, i) ooov\<beta>) \<and> tp_qualifies I obs q i"
        using qb nr by blast
      have mq: "m \<le> q" using bandm mem_nr by blast
      have qlej: "q \<le> j" using seqj by (auto simp: SEQ_fut_def)
      have mj: "m \<le> j" using mq qlej by simp
      have live: "(v, q, j) \<in> SEQ_fut proj ooov\<alpha> {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j}"
        using seqj mj by (auto simp: SEQ_fut_def)
      have exq: "\<exists>q'. (v, q', j) \<in> SEQ_fut proj ooov\<alpha> {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j}
                      \<and> tp_qualifies I obs q' j"
        using live qj by blast
      have "if \<exists>q'. (v, q', j) \<in> SEQ_fut proj ooov\<alpha> {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j} \<and> tp_qualifies I obs q' j
            then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
            else \<exists>s\<in>set (parked sats). beta_tp s = j"
        using c8 live by blast
      hence "\<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}"
        using exq by (auto split: if_splits)
      then obtain s where sa: "s \<in> set (active sats)" and jr: "j \<in> {lowest_tp s..highest_tp s}" by blast
      have wfs: "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v s" using wfa sa by blast
      have houteq: "{lowest_out s..highest_out s} =
            {q. \<exists>j'. (v, q, j') \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> lowest_tp s \<le> j' \<and> j' \<le> highest_tp s
                     \<and> tp_qualifies I obs q j'}"
        using wfs by (simp add: wf_Sat_fut_def)
      have "q \<in> {lowest_out s..highest_out s}" using houteq seqj qj jr by auto
      thus "\<exists>s\<in>set (active sats). lowest_out s \<le> q \<and> q \<le> highest_out s" using sa by auto
    qed
    have seteq: "set (snd (insert_beta_in_sats sats Temporal.Future i I obs pseq))
        = {lowest_out lone..highest_out lone} - (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
      using out_eq uo by simp
    show ?thesis
    proof (intro set_eqI iffI)
      fix q assume "q \<in> set (snd (insert_beta_in_sats sats Temporal.Future i I obs pseq))"
      hence qb: "q \<in> {lowest_out lone..highest_out lone}"
        and qnh: "q \<notin> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
        using seteq by auto
      have nex: "\<not> (\<exists>j. (v, q, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs q j)"
      proof
        assume "\<exists>j. (v, q, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs q j"
        then obtain j where sj: "(v, q, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta>"
          and tj: "tp_qualifies I obs q j" by blast
        have "\<exists>s\<in>set (active sats). lowest_out s \<le> q \<and> q \<le> highest_out s"
          by (rule covband[OF qb sj tj])
        thus False using qnh by auto
      qed
      show "q \<in> ?D" using qb nr nex by auto
    next
      fix q assume "q \<in> ?D"
      hence qb': "(v, q, i) \<in> SEQ_fut proj ooov\<alpha> (insert (v, i) ooov\<beta>)"
        and tq: "tp_qualifies I obs q i"
        and nex: "\<not> (\<exists>j. (v, q, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs q j)" by auto
      have qb: "q \<in> {lowest_out lone..highest_out lone}" using nr qb' tq by auto
      have "q \<notin> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
        using hullsub nex by blast
      thus "q \<in> set (snd (insert_beta_in_sats sats Temporal.Future i I obs pseq))"
        using seteq qb by auto
    qed
  qed
qed

(* ===== 1. the invariant lemma ===== *)

text \<open>Port of \<open>wf_untili_insert_beta\<close>@Until.thy:4853 at the GC invariant.  Same frontier m;
  \<open>ooov\<beta>\<close> grows to \<open>insert (v, i) ooov\<beta>\<close>.  The base packaging
  (\<open>wf_sats_content_insert_beta_fut\<close> etc.) is bypassed: it is welded to \<open>wf_untili\<close>'s exact
  image equations; the GC invariant's relaxed None-branches make a direct per-key proof
  SHORTER (inner-None \<Rightarrow> True).  The heart is applied AT THE GHOST full-slot list and
  transported back via \<open>gc_pseq_bridge\<close>.\<close>
lemma wf_untili_gc_insert_beta:
  assumes wf:  "wf_untili_gc m wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
      and fin: "finite ooov\<alpha>"
      and mi:  "m \<le> i"
  shows "wf_untili_gc m wm_\<alpha> wm_\<beta> ooov\<alpha> (insert (v, i) ooov\<beta>) \<alpha> \<beta> f proj I obs attrs
           (back_index_add_\<beta> (proj v) v back_index)
           (fst (insert_beta Temporal.Future (proj v) v i I obs sats_seqs))"
proof -
  let ?\<beta>' = "insert (v, i) ooov\<beta>"
  let ?ss' = "fst (insert_beta Temporal.Future (proj v) v i I obs sats_seqs)"
  let ?bi' = "back_index_add_\<beta> (proj v) v back_index"
  note wfd = wf[unfolded wf_untili_gc_def]
  have wfobs: "wf_obs_seq obs" using wfd by blast
  from wfd have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
          wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
        \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> (\<forall>k. i < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ooov\<alpha>))})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index
        \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> (\<forall>k. i < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ooov\<alpha>))} = {}"
    by meson
  have CE: "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> m \<le> j \<longrightarrow>
      (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats)"
    using wfd by blast
  have BIproj: "\<forall>(a, bs)\<in>set back_index. \<forall>b\<in>set bs. a = proj b" using wfd by blast
  have DBA: "distinct (back_index_all_\<alpha> back_index)" using wfd by blast
  obtain psF where dF: "distinct psF" and sF: "set psF = {j. (proj v, j) \<in> ooov\<alpha>}"
    using slot_ghost_exists[OF fin] by blast
  define s0 where "s0 = (case sats_seqs (proj v) of
      Some (inner, _) \<Rightarrow> (case inner v of Some s \<Rightarrow> s | None \<Rightarrow> Sats [] []) | None \<Rightarrow> Sats [] [])"
  define pseq0 where "pseq0 = (case sats_seqs (proj v) of Some (_, p) \<Rightarrow> p | None \<Rightarrow> [])"
  define inner_base where
    "inner_base = (case sats_seqs (proj v) of Some (inner, _) \<Rightarrow> inner | None \<Rightarrow> Map.empty)"
  define ns where "ns = fst (insert_beta_in_sats s0 Temporal.Future i I obs pseq0)"
  have nm: "?ss' = sats_seqs(proj v \<mapsto> (inner_base(v \<mapsto> ns), pseq0))"
    by (auto simp: insert_beta_def s0_def pseq0_def inner_base_def ns_def Let_def case_prod_beta
             split: option.splits prod.splits)
  have dst0: "distinct pseq0"
    unfolding pseq0_def by (rule wf_untili_gc_pseq_facts(1)[OF wf])
  have ret0: "set pseq0 = {j. (proj v, j) \<in> ooov\<alpha> \<and> (m \<le> j \<or> (\<forall>k. j < k \<and> k < m \<longrightarrow> (proj v, k) \<in> ooov\<alpha>))}"
    unfolding pseq0_def by (rule wf_untili_gc_pseq_facts(2)[OF wf])
  have bridge: "insert_beta_in_sats s0 Temporal.Future i I obs pseq0
              = insert_beta_in_sats s0 Temporal.Future i I obs psF"
    by (rule gc_pseq_bridge[OF dst0 ret0 dF sF mi])
  have wfs0: "wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> v s0"
    unfolding s0_def by (rule wf_untili_gc_cell_live[OF wf])
  have wfns: "wf_Sats_fut_live m proj I obs ooov\<alpha> ?\<beta>' v ns"
  proof -
    have "wf_Sats_fut_live m proj I obs ooov\<alpha> ?\<beta>' v
            (fst (insert_beta_in_sats s0 Temporal.Future i I obs psF))"
      by (rule wf_Sats_fut_live_insert_beta_in_sats[OF wfs0 sF dF wfobs mi])
    thus ?thesis by (simp add: ns_def bridge)
  qed
  have domb: "set (back_index_all_\<beta> (proj v) back_index) = dom inner_base"
  proof (cases "sats_seqs (proj v)")
    case None
    have nbi: "proj v \<notin> fst ` set back_index"
      using PKin[rule_format, of "proj v" v] None by (auto split: option.splits)
    have "back_index_all_\<beta> (proj v) back_index = []"
      by (rule back_index_all_\<beta>_notin_nil[OF nbi])
    moreover have "inner_base = Map.empty" using None by (simp add: inner_base_def)
    ultimately show ?thesis by simp
  next
    case (Some ip)
    obtain inner0 p0 where ipe: "ip = (inner0, p0)" by (cases ip)
    have spv: "sats_seqs (proj v) = Some (inner0, p0)" using Some ipe by simp
    have "set (back_index_all_\<beta> (proj v) back_index) = dom inner0"
      using PKin[rule_format, of "proj v" v] spv by (auto split: option.splits)
    moreover have "inner_base = inner0" using spv by (simp add: inner_base_def)
    ultimately show ?thesis by simp
  qed
  show ?thesis unfolding wf_untili_gc_def
  proof (intro conjI)
    show "f (1::2) = wm_\<alpha>" using wfd by blast
    show "f (2::2) = wm_\<beta>" using wfd by blast
    show "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)" using wfd by blast
    show "wf_obs_seq obs" by (rule wfobs)
    show "attrs (1::2) = fv_tra \<alpha>" using wfd by blast
    show "attrs (2::2) = fv_tra \<beta>" using wfd by blast
    show "FV_tra \<alpha> \<subseteq> FV_tra \<beta>" using wfd by blast
    show "length (attrs 1) \<le> length (attrs 2)" using wfd by blast
    show "distinct (attrs 1)" using wfd by blast
    show "distinct (attrs 2)" using wfd by blast
    show "\<forall>(a, bs)\<in>set ?bi'. \<forall>b\<in>set bs. a = proj b"
      using BIproj by (fastforce simp: set_back_index_add_\<beta> split: if_splits)
    show "distinct (back_index_all_\<alpha> ?bi')"
      using DBA by (auto simp: back_index_all_\<alpha>_add_\<beta> set_back_index_all_\<alpha>)
    show "\<forall>\<alpha>_key \<beta>_key. case ?ss' \<alpha>_key of
        Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
            Some sats \<Rightarrow> \<beta>_key \<in> fst ` ?\<beta>' \<and> \<alpha>_key = proj \<beta>_key \<and>
              wf_Sats_fut_live m proj I obs ooov\<alpha> ?\<beta>' \<beta>_key sats
          | None \<Rightarrow> True)
          \<and> \<alpha>_key \<in> fst ` set ?bi' \<and> set (back_index_all_\<beta> \<alpha>_key ?bi') = dom inner
          \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> (\<forall>k. i < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ooov\<alpha>))})
      | None \<Rightarrow> \<alpha>_key \<notin> fst ` set ?bi'
          \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> (\<forall>k. i < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ooov\<alpha>))} = {}"
    proof (intro allI)
      fix \<alpha>_key \<beta>_key
      show "case ?ss' \<alpha>_key of
          Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
              Some sats \<Rightarrow> \<beta>_key \<in> fst ` ?\<beta>' \<and> \<alpha>_key = proj \<beta>_key \<and>
                wf_Sats_fut_live m proj I obs ooov\<alpha> ?\<beta>' \<beta>_key sats
            | None \<Rightarrow> True)
            \<and> \<alpha>_key \<in> fst ` set ?bi' \<and> set (back_index_all_\<beta> \<alpha>_key ?bi') = dom inner
            \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> (\<forall>k. i < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ooov\<alpha>))})
        | None \<Rightarrow> \<alpha>_key \<notin> fst ` set ?bi'
            \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> (\<forall>k. i < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ooov\<alpha>))} = {}"
      proof (cases "\<alpha>_key = proj v")
        case True
        have lk: "?ss' \<alpha>_key = Some (inner_base(v \<mapsto> ns), pseq0)" using True nm by simp
        have inbi: "\<alpha>_key \<in> fst ` set ?bi'" using True by (simp add: fst_set_back_index_add_\<beta>)
        have domeq: "set (back_index_all_\<beta> \<alpha>_key ?bi') = dom (inner_base(v \<mapsto> ns))"
        proof -
          have "back_index_all_\<beta> (proj v) ?bi' = List.insert v (back_index_all_\<beta> (proj v) back_index)"
            by (simp add: back_index_all_\<beta>_add_\<beta>)
          hence "set (back_index_all_\<beta> (proj v) ?bi')
               = insert v (set (back_index_all_\<beta> (proj v) back_index))" by simp
          also have "\<dots> = insert v (dom inner_base)" using domb by simp
          also have "\<dots> = dom (inner_base(v \<mapsto> ns))" by auto
          finally show ?thesis using True by simp
        qed
        have retc: "set pseq0 = {j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> (m \<le> j \<or> (\<forall>k. j < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ooov\<alpha>))}"
          using ret0 True by simp
        have innercase: "case (inner_base(v \<mapsto> ns)) \<beta>_key of
            Some sats \<Rightarrow> \<beta>_key \<in> fst ` ?\<beta>' \<and> \<alpha>_key = proj \<beta>_key \<and>
              wf_Sats_fut_live m proj I obs ooov\<alpha> ?\<beta>' \<beta>_key sats
          | None \<Rightarrow> True"
        proof (cases "\<beta>_key = v")
          case True2: True
          have vmem: "v \<in> fst ` ?\<beta>'" by force
          have "(inner_base(v \<mapsto> ns)) \<beta>_key = Some ns" using True2 by simp
          thus ?thesis using wfns vmem True2 True by simp
        next
          case False2: False
          have ib: "(inner_base(v \<mapsto> ns)) \<beta>_key = inner_base \<beta>_key" using False2 by simp
          show ?thesis
          proof (cases "inner_base \<beta>_key")
            case None thus ?thesis using ib by simp
          next
            case (Some s)
            have nn: "sats_seqs (proj v) \<noteq> None"
            proof
              assume "sats_seqs (proj v) = None"
              hence "inner_base = Map.empty" by (simp add: inner_base_def)
              thus False using Some by simp
            qed
            then obtain ip where sip: "sats_seqs (proj v) = Some ip" by blast
            obtain inner0 p0 where ipe: "ip = (inner0, p0)" by (cases ip)
            have spv: "sats_seqs (proj v) = Some (inner0, p0)" using sip ipe by simp
            have ibe: "inner_base = inner0" using spv by (simp add: inner_base_def)
            have i0: "inner0 \<beta>_key = Some s" using Some ibe by simp
            have h: "\<beta>_key \<in> fst ` ooov\<beta> \<and> proj v = proj \<beta>_key \<and>
                     wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> \<beta>_key s"
              using PKin[rule_format, of "proj v" \<beta>_key] spv i0 by (auto split: option.splits)
            have h1: "\<beta>_key \<in> fst ` ooov\<beta>" and h2: "proj v = proj \<beta>_key"
              and h3: "wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> \<beta>_key s" using h by blast+
            have "wf_Sats_fut_live m proj I obs ooov\<alpha> ?\<beta>' \<beta>_key s"
              by (rule wf_Sats_fut_live_offkey[OF False2 h3])
            moreover have "\<beta>_key \<in> fst ` ?\<beta>'" using h1 by (force simp: image_iff)
            ultimately show ?thesis using ib Some h2 True by simp
          qed
        qed
        show ?thesis using lk dst0 innercase inbi domeq retc by (simp split: option.splits)
      next
        case False
        have lk: "?ss' \<alpha>_key = sats_seqs \<alpha>_key" using False nm by simp
        show ?thesis
        proof (cases "sats_seqs \<alpha>_key")
          case None
          have pre: "\<alpha>_key \<notin> fst ` set back_index
              \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> (\<forall>k. i < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ooov\<alpha>))} = {}"
            using PKin[rule_format, of \<alpha>_key \<beta>_key] None by (auto split: option.splits)
          have nbi': "\<alpha>_key \<notin> fst ` set ?bi'"
            using pre False by (simp add: fst_set_back_index_add_\<beta>)
          show ?thesis using lk None nbi' pre by simp
        next
          case (Some ip)
          obtain inn ps where ipe: "ip = (inn, ps)" by (cases ip)
          have look: "sats_seqs \<alpha>_key = Some (inn, ps)" using Some ipe by simp
          have pre: "distinct ps \<and> (case inn \<beta>_key of
                Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
                  wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
              | None \<Rightarrow> True)
              \<and> \<alpha>_key \<in> fst ` set back_index \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inn
              \<and> (set ps = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> (\<forall>k. i < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ooov\<alpha>))})"
            using PKin[rule_format, of \<alpha>_key \<beta>_key] look by (auto split: option.splits)
          have inbi': "\<alpha>_key \<in> fst ` set ?bi'"
            using pre by (auto simp: fst_set_back_index_add_\<beta>)
          have domeq': "set (back_index_all_\<beta> \<alpha>_key ?bi') = dom inn"
            using pre False by (simp add: back_index_all_\<beta>_add_\<beta>)
          have innercase': "case inn \<beta>_key of
              Some sats \<Rightarrow> \<beta>_key \<in> fst ` ?\<beta>' \<and> \<alpha>_key = proj \<beta>_key \<and>
                wf_Sats_fut_live m proj I obs ooov\<alpha> ?\<beta>' \<beta>_key sats
            | None \<Rightarrow> True"
          proof (cases "inn \<beta>_key")
            case None thus ?thesis by simp
          next
            case (Some s)
            have h1: "\<beta>_key \<in> fst ` ooov\<beta>" and h2: "\<alpha>_key = proj \<beta>_key"
              and h3: "wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> \<beta>_key s"
              using pre Some by auto
            have ne: "\<beta>_key \<noteq> v" using h2 False by auto
            have "wf_Sats_fut_live m proj I obs ooov\<alpha> ?\<beta>' \<beta>_key s"
              by (rule wf_Sats_fut_live_offkey[OF ne h3])
            moreover have "\<beta>_key \<in> fst ` ?\<beta>'" using h1 by (force simp: image_iff)
            ultimately show ?thesis using Some h2 by simp
          qed
          show ?thesis using lk look pre innercase' inbi' domeq' by (simp split: option.splits)
        qed
      qed
    qed
    show "\<forall>b j. (b, j) \<in> ?\<beta>' \<and> m \<le> j \<longrightarrow>
        (\<exists>inner pseq sats. ?ss' (proj b) = Some (inner, pseq) \<and> inner b = Some sats)"
    proof (intro allI impI, elim conjE)
      fix b j assume bj: "(b, j) \<in> ?\<beta>'" and mj: "m \<le> j"
      show "\<exists>inner pseq sats. ?ss' (proj b) = Some (inner, pseq) \<and> inner b = Some sats"
      proof (cases "(b, j) = (v, i)")
        case True
        hence bv: "b = v" by simp
        have "?ss' (proj v) = Some (inner_base(v \<mapsto> ns), pseq0)" using nm by simp
        moreover have "(inner_base(v \<mapsto> ns)) v = Some ns" by simp
        ultimately show ?thesis using bv by blast
      next
        case False
        hence bjo: "(b, j) \<in> ooov\<beta>" using bj by auto
        from CE bjo mj obtain inner_b pseq_b sats_b where
          sqb: "sats_seqs (proj b) = Some (inner_b, pseq_b)" and innb: "inner_b b = Some sats_b" by blast
        show ?thesis
        proof (cases "proj b = proj v")
          case True
          have spv: "sats_seqs (proj v) = Some (inner_b, pseq_b)" using sqb True by simp
          have ibe: "inner_base = inner_b" using spv by (simp add: inner_base_def)
          have lk: "?ss' (proj b) = Some (inner_base(v \<mapsto> ns), pseq0)" using nm True by simp
          show ?thesis
          proof (cases "b = v")
            case True2: True
            have "(inner_base(v \<mapsto> ns)) b = Some ns" using True2 by simp
            thus ?thesis using lk by blast
          next
            case False2: False
            have "(inner_base(v \<mapsto> ns)) b = Some sats_b" using False2 innb ibe by simp
            thus ?thesis using lk by blast
          qed
        next
          case False
          have "?ss' (proj b) = sats_seqs (proj b)" using nm False by simp
          thus ?thesis using sqb innb by auto
        qed
      qed
    qed
  qed
qed

(* ===== 2. seq-maximality ===== *)

text \<open>Port of \<open>insert_beta_seqmax_fut\<close>@Until.thy:11678.  Base structure kept; the two uses of
  \<open>wf_untili\<close>'s exact equations are replaced: (fresh key) the empty-slot derivation via
  \<open>wf_back_index\<close> \<rightarrow> the leaf lemma is applied AT THE GHOST full-slot list instead (its \<open>inv\<close>
  hypothesis holds there by construction); (stored key) the full-slot pseq \<rightarrow> the ghost bridge
  rewrites the operator application from the stored retained pseq to the ghost.\<close>
lemma insert_beta_gc_seqmax_fut:
  assumes wf:  "wf_untili_gc m wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
      and sm:  "sats_maximal_fut proj ooov\<alpha> sats_seqs"
      and fin: "finite ooov\<alpha>"
      and mi:  "m \<le> i"
  shows "sats_maximal_fut proj ooov\<alpha> (fst (insert_beta Temporal.Future (proj v) v i I obs sats_seqs))"
proof -
  obtain psF where dF: "distinct psF" and sF: "set psF = {j. (proj v, j) \<in> ooov\<alpha>}"
    using slot_ghost_exists[OF fin] by blast
  define s0 where "s0 = (case sats_seqs (proj v) of
      Some (inner, _) \<Rightarrow> (case inner v of Some s \<Rightarrow> s | None \<Rightarrow> Sats [] []) | None \<Rightarrow> Sats [] [])"
  define pseq0 where "pseq0 = (case sats_seqs (proj v) of Some (_, p) \<Rightarrow> p | None \<Rightarrow> [])"
  define inner_base where
    "inner_base = (case sats_seqs (proj v) of Some (inner, _) \<Rightarrow> inner | None \<Rightarrow> Map.empty)"
  define ns where "ns = fst (insert_beta_in_sats s0 Temporal.Future i I obs pseq0)"
  have nm: "fst (insert_beta Temporal.Future (proj v) v i I obs sats_seqs)
          = sats_seqs(proj v \<mapsto> (inner_base(v \<mapsto> ns), pseq0))"
    by (auto simp: insert_beta_def s0_def pseq0_def inner_base_def ns_def Let_def case_prod_beta
             split: option.splits prod.splits)
  have dst0: "distinct pseq0"
    unfolding pseq0_def by (rule wf_untili_gc_pseq_facts(1)[OF wf])
  have ret0: "set pseq0 = {j. (proj v, j) \<in> ooov\<alpha> \<and> (m \<le> j \<or> (\<forall>k. j < k \<and> k < m \<longrightarrow> (proj v, k) \<in> ooov\<alpha>))}"
    unfolding pseq0_def by (rule wf_untili_gc_pseq_facts(2)[OF wf])
  have bridge: "insert_beta_in_sats s0 Temporal.Future i I obs pseq0
              = insert_beta_in_sats s0 Temporal.Future i I obs psF"
    by (rule gc_pseq_bridge[OF dst0 ret0 dF sF mi])
  have s0max: "active_seq_maximal_fut proj ooov\<alpha> v s0 \<and> parked_seq_maximal_fut proj ooov\<alpha> v s0"
  proof (cases "sats_seqs (proj v)")
    case None
    thus ?thesis by (simp add: s0_def active_seq_maximal_fut_def parked_seq_maximal_fut_def)
  next
    case (Some ip)
    obtain inner0 p0 where ipe: "ip = (inner0, p0)" by (cases ip)
    have spv: "sats_seqs (proj v) = Some (inner0, p0)" using Some ipe by simp
    show ?thesis
    proof (cases "inner0 v")
      case None
      thus ?thesis using spv by (simp add: s0_def active_seq_maximal_fut_def parked_seq_maximal_fut_def)
    next
      case (Some s)
      have "s0 = s" using spv Some by (simp add: s0_def)
      thus ?thesis using sm spv Some by (auto simp: sats_maximal_fut_def)
    qed
  qed
  have amax0: "\<forall>s\<in>set (active s0). seq s = 0 \<or> (proj v, seq s - 1) \<notin> ooov\<alpha>"
    using s0max by (simp add: active_seq_maximal_fut_def)
  have pmax0: "\<forall>s\<in>set (parked s0). sequence s \<le> beta_tp s \<and> (sequence s = 0 \<or> (proj v, sequence s - 1) \<notin> ooov\<alpha>)"
    using s0max by (simp add: parked_seq_maximal_fut_def)
  have leafF: "(\<forall>s\<in>set (active (fst (insert_beta_in_sats s0 Temporal.Future i I obs psF))).
                  seq s = 0 \<or> (proj v, seq s - 1) \<notin> ooov\<alpha>)
             \<and> (\<forall>s\<in>set (parked (fst (insert_beta_in_sats s0 Temporal.Future i I obs psF))).
                  sequence s \<le> beta_tp s \<and> (sequence s = 0 \<or> (proj v, sequence s - 1) \<notin> ooov\<alpha>))"
    by (rule insert_beta_in_sats_seqmax_fut[where proj = proj and v = v, OF sF dF amax0 pmax0])
  have nse: "ns = fst (insert_beta_in_sats s0 Temporal.Future i I obs psF)"
    by (simp add: ns_def bridge)
  have nsmax: "(\<forall>s\<in>set (active ns). seq s = 0 \<or> (proj v, seq s - 1) \<notin> ooov\<alpha>)
             \<and> (\<forall>s\<in>set (parked ns). sequence s \<le> beta_tp s \<and> (sequence s = 0 \<or> (proj v, sequence s - 1) \<notin> ooov\<alpha>))"
    using leafF nse by simp
  show ?thesis unfolding nm sats_maximal_fut_def
  proof (intro allI impI)
    fix \<alpha>k inn pq \<beta>k sts
    assume a: "(sats_seqs(proj v \<mapsto> (inner_base(v \<mapsto> ns), pseq0))) \<alpha>k = Some (inn, pq)"
       and b: "inn \<beta>k = Some sts"
    show "active_seq_maximal_fut proj ooov\<alpha> \<beta>k sts \<and> parked_seq_maximal_fut proj ooov\<alpha> \<beta>k sts"
    proof (cases "\<alpha>k = proj v")
      case True
      hence ieq: "inn = inner_base(v \<mapsto> ns)" using a by simp
      show ?thesis
      proof (cases "\<beta>k = v")
        case True
        thus ?thesis using ieq b nsmax
          by (auto simp: active_seq_maximal_fut_def parked_seq_maximal_fut_def)
      next
        case False
        hence ibk: "inner_base \<beta>k = Some sts" using ieq b by simp
        show ?thesis
        proof (cases "sats_seqs (proj v)")
          case None
          hence "inner_base = Map.empty" by (simp add: inner_base_def)
          with ibk show ?thesis by simp
        next
          case (Some ip)
          obtain inner0 p0 where ipe: "ip = (inner0, p0)" by (cases ip)
          have spv: "sats_seqs (proj v) = Some (inner0, p0)" using Some ipe by simp
          have "inner0 \<beta>k = Some sts" using ibk spv by (simp add: inner_base_def)
          thus ?thesis using sm spv by (auto simp: sats_maximal_fut_def)
        qed
      qed
    next
      case False
      hence "sats_seqs \<alpha>k = Some (inn, pq)" using a by simp
      thus ?thesis using sm b by (auto simp: sats_maximal_fut_def)
    qed
  qed
qed

(* ===== 3. the output equation ===== *)

text \<open>Port of \<open>insert_beta_out_fut\<close>@Until.thy:9878 at the GC invariant.  Conclusion is the
  IDENTICAL SEQ-delta equation (the downstream UNTIL-delta conversion,
  \<open>until_delta_via_seq\<close>@Until.thy:9615, is state-free and applies unchanged).
  Watermark hypotheses (design point D): \<open>wm_until_op\<close> takes \<open>I obs\<close> and a SINGLE watermark
  (Until.thy:7); the operator's emitted frontier is \<open>wm_until_op I obs (min (f 1) (f 2))\<close>
  (Until.thy:24-26), so we assume \<open>mfr: m < wm_until_op I obs (min wm_\<alpha> wm_\<beta>)\<close> - the state's
  GC frontier trails the emitted watermark - plus the step guard \<open>wmi: wm_\<beta> \<le> i\<close>.  Then any
  band output q (which qualifies at anchor i with \<open>q \<le> i\<close> by \<open>SEQ_fut\<close>) satisfies
  \<open>wm_until_op I obs (min wm_\<alpha> wm_\<beta>) \<le> q\<close> by \<open>UNTIL_delta_wm_core\<close>@Until.thy:12240 (whose only
  side conditions are \<open>wf_obs_seq obs\<close>, \<open>q \<le> i\<close>, \<open>min wm_\<alpha> wm_\<beta> \<le> i\<close> - no valid-ts needed),
  hence \<open>m \<le> q\<close>: the band never reaches the dead region.\<close>
lemma insert_beta_gc_out_fut:
  assumes wf:  "wf_untili_gc m wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
      and fin: "finite ooov\<alpha>"
      and mi:  "m \<le> i"
      and wmi: "wm_\<beta> \<le> i"
      and mfr: "m = 0 \<or> m < wm_until_op I obs (min wm_\<alpha> wm_\<beta>)"
  shows "set (snd (insert_beta Temporal.Future (proj v) v i I obs sats_seqs))
       = {q. (v, q, i) \<in> SEQ_fut proj ooov\<alpha> (insert (v, i) ooov\<beta>)
             \<and> tp_qualifies I obs q i
             \<and> \<not> (\<exists>j. (v, q, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs q j)}"
  (is "_ = ?D")
proof -
  note wfd = wf[unfolded wf_untili_gc_def]
  have wfobs: "wf_obs_seq obs" using wfd by blast
  have bandm: "\<And>q. (v, q, i) \<in> SEQ_fut proj ooov\<alpha> (insert (v, i) ooov\<beta>)
                 \<Longrightarrow> tp_qualifies I obs q i \<Longrightarrow> m \<le> q"
  proof -
    fix q assume sq: "(v, q, i) \<in> SEQ_fut proj ooov\<alpha> (insert (v, i) ooov\<beta>)"
      and tq: "tp_qualifies I obs q i"
    have qi: "q \<le> i" using sq by (auto simp: SEQ_fut_def)
    have w0i: "min wm_\<alpha> wm_\<beta> \<le> i" using wmi by simp
    have "wm_until_op I obs (min wm_\<alpha> wm_\<beta>) \<le> q"
      by (rule UNTIL_delta_wm_core[OF wfobs qi w0i tq])
    thus "m \<le> q" using mfr by linarith
  qed
  obtain psF where dF: "distinct psF" and sF: "set psF = {j. (proj v, j) \<in> ooov\<alpha>}"
    using slot_ghost_exists[OF fin] by blast
  define s0 where "s0 = (case sats_seqs (proj v) of
      Some (inner, _) \<Rightarrow> (case inner v of Some s \<Rightarrow> s | None \<Rightarrow> Sats [] []) | None \<Rightarrow> Sats [] [])"
  define pseq0 where "pseq0 = (case sats_seqs (proj v) of Some (_, p) \<Rightarrow> p | None \<Rightarrow> [])"
  have out_nm: "snd (insert_beta Temporal.Future (proj v) v i I obs sats_seqs)
              = snd (insert_beta_in_sats s0 Temporal.Future i I obs pseq0)"
    by (auto simp: insert_beta_def s0_def pseq0_def Let_def case_prod_beta
             split: option.splits prod.splits)
  have dst0: "distinct pseq0"
    unfolding pseq0_def by (rule wf_untili_gc_pseq_facts(1)[OF wf])
  have ret0: "set pseq0 = {j. (proj v, j) \<in> ooov\<alpha> \<and> (m \<le> j \<or> (\<forall>k. j < k \<and> k < m \<longrightarrow> (proj v, k) \<in> ooov\<alpha>))}"
    unfolding pseq0_def by (rule wf_untili_gc_pseq_facts(2)[OF wf])
  have bridge: "insert_beta_in_sats s0 Temporal.Future i I obs pseq0
              = insert_beta_in_sats s0 Temporal.Future i I obs psF"
    by (rule gc_pseq_bridge[OF dst0 ret0 dF sF mi])
  have wfs0: "wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> v s0"
    unfolding s0_def by (rule wf_untili_gc_cell_live[OF wf])
  have res: "set (snd (insert_beta_in_sats s0 Temporal.Future i I obs psF)) = ?D"
    by (rule insert_beta_in_sats_out_fut_live[OF wfobs wfs0 sF dF bandm])
  show ?thesis using out_nm bridge res by simp
qed

lemma dead_tp_within_cluster_sat_fut:
  assumes fin: "finite S" and ne: "S \<noteq> {}"
      and alive: "\<forall>e\<in>S. m \<le> highest_tp e"
      and jlo: "Min (lowest_tp ` S) \<le> j"
      and jdead: "\<not> m \<le> j"
  shows "\<exists>e\<in>S. lowest_tp e \<le> j \<and> j \<le> highest_tp e"
proof -
  have "Min (lowest_tp ` S) \<in> lowest_tp ` S" using fin ne by simp
  then obtain e where e: "e \<in> S" and elo: "lowest_tp e = Min (lowest_tp ` S)" by auto
  have aelive: "m \<le> highest_tp e" using alive e by simp
  have jle: "j \<le> highest_tp e"
  proof (rule ccontr)
    assume "\<not> j \<le> highest_tp e"
    hence "highest_tp e \<le> j" by simp
    hence "m \<le> j" using aelive by simp
    thus False using jdead by simp
  qed
  have "lowest_tp e \<le> j" using elo jlo by simp
  thus ?thesis using e jle by blast
qed

lemma update_time_parked'_ready_live_fut:
  assumes wf:    "wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> v sats"
      and inv':  "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>}"
      and dist': "distinct pseq'"
      and pmax:  "parked_seq_maximal_fut proj ooov\<alpha> v sats"
  shows "\<forall>s\<in>set (parked sats). (v, beta_tp s) \<in> ooov\<beta> \<and> sequence s = low (get_pseq Temporal.Future (beta_tp s) pseq')"
proof
  fix s assume sin: "s \<in> set (parked sats)"
  have b: "(v, beta_tp s) \<in> ooov\<beta>" using wf sin by (simp add: wf_Sats_fut_live_def)
  have run: "\<forall>k\<in>{sequence s ..< beta_tp s}. (proj v, k) \<in> ooov\<alpha>" using wf sin by (simp add: wf_Sats_fut_live_def)
  have tpS: "sequence s \<le> beta_tp s" and mx: "sequence s = 0 \<or> (proj v, sequence s - 1) \<notin> ooov\<alpha>"
    using pmax sin by (simp_all add: parked_seq_maximal_fut_def)
  have run': "\<forall>k. sequence s \<le> k \<and> k < beta_tp s \<longrightarrow> (proj v, k) \<in> ooov\<alpha>" using run by auto
  have lower: "low (get_pseq Temporal.Future (beta_tp s) pseq') \<le> sequence s"
    by (rule get_pseq_run_complete_fut[where proj=proj and v=v, OF inv' dist' run'])
  have upper: "sequence s \<le> low (get_pseq Temporal.Future (beta_tp s) pseq')"
  proof (rule ccontr)
    assume neg: "\<not> sequence s \<le> low (get_pseq Temporal.Future (beta_tp s) pseq')"
    have ge: "low (get_pseq Temporal.Future (beta_tp s) pseq') \<le> sequence s - 1" using neg by linarith
    have lt: "sequence s - 1 < beta_tp s" using tpS neg by linarith
    from get_pseq_run_alpha_fut[where proj=proj and v=v, OF inv' lt ge] have "(proj v, sequence s - 1) \<in> ooov\<alpha>" .
    thus False using mx neg by auto
  qed
  show "(v, beta_tp s) \<in> ooov\<beta> \<and> sequence s = low (get_pseq Temporal.Future (beta_tp s) pseq')"
    using b lower upper by simp
qed

lemma update_sats_time_seqmax_live_fut:
  assumes wf: "wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> v sats"
      and amax: "active_seq_maximal_fut proj ooov\<alpha> v sats"
      and pmax: "parked_seq_maximal_fut proj ooov\<alpha> v sats"
      and inv': "set pseq' = {j. (proj v, j) \<in> ooov\<alpha>}"
      and dist': "distinct pseq'"
  shows "active_seq_maximal_fut proj ooov\<alpha> v (fst (update_sats_time Temporal.Future sats obs' I))
       \<and> parked_seq_maximal_fut proj ooov\<alpha> v (fst (update_sats_time Temporal.Future sats obs' I))"
proof -
  have aM: "\<forall>s\<in>set (active sats). seq s = 0 \<or> (proj v, seq s - 1) \<notin> ooov\<alpha>" using amax by (simp add: active_seq_maximal_fut_def)
  have seqr: "\<forall>s\<in>set (parked sats). sequence s = low (get_pseq Temporal.Future (beta_tp s) pseq')"
    using update_time_parked'_ready_live_fut[OF wf inv' dist' pmax] by simp
  have act: "(\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I)). seq s = 0 \<or> (proj v, seq s - 1) \<notin> ooov\<alpha>)
           \<and> (\<forall>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I))). seq s = 0 \<or> (proj v, seq s - 1) \<notin> ooov\<alpha>)"
    by (rule split_active_time_seqmax_fut[where proj=proj and v=v, OF aM]) auto
  have pass: "(\<forall>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Future (parked sats) [] [] [] obs' I))). seq s = 0 \<or> (proj v, seq s - 1) \<notin> ooov\<alpha>)
            \<and> (\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Future (parked sats) [] [] [] obs' I)). sequence s \<le> beta_tp s \<and> (sequence s = 0 \<or> (proj v, sequence s - 1) \<notin> ooov\<alpha>))"
    by (rule split_passive_time_seqmax_fut[where proj=proj and v=v, OF inv' dist' seqr]) auto
  obtain parked' unparked outp where sp: "split_on_opt_time_passive Temporal.Future (parked sats) [] [] [] obs' I = (parked', unparked, outp)"
    by (cases "split_on_opt_time_passive Temporal.Future (parked sats) [] [] [] obs' I") auto
  obtain kept updated outa where sa: "split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I = (kept, updated, outa)"
    by (cases "split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I") auto
  obtain nact outaa where au: "apply_updates_list Temporal.Future kept (unparked @ updated) [] = (nact, outaa)"
    by (cases "apply_updates_list Temporal.Future kept (unparked @ updated) []") auto
  have keptM: "\<forall>s\<in>set kept. seq s = 0 \<or> (proj v, seq s - 1) \<notin> ooov\<alpha>" using act sa by simp
  have updsM: "\<forall>s\<in>set (unparked @ updated). seq s = 0 \<or> (proj v, seq s - 1) \<notin> ooov\<alpha>" using act pass sa sp by auto
  have nactM: "\<forall>s\<in>set nact. seq s = 0 \<or> (proj v, seq s - 1) \<notin> ooov\<alpha>"
    using apply_updates_list_seqmax_fut[where proj=proj and v=v and res="[]", OF keptM updsM] au by simp
  have parkedM: "\<forall>s\<in>set parked'. sequence s \<le> beta_tp s \<and> (sequence s = 0 \<or> (proj v, sequence s - 1) \<notin> ooov\<alpha>)" using pass sp by simp
  have res: "fst (update_sats_time Temporal.Future sats obs' I) = Sats nact parked'"
    using sp sa au by (simp add: update_sats_time_def Let_def case_prod_beta)
  show ?thesis using nactM parkedM unfolding res by (simp add: active_seq_maximal_fut_def parked_seq_maximal_fut_def)
qed

lemma active_out_imp_seq_gc_fut:
  assumes wf: "wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> v sats"
      and s:  "s \<in> set (active sats)"
      and m1: "lowest_out s \<le> mm" and m2: "mm \<le> highest_out s"
  shows "\<exists>j. (v, mm, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs mm j"
proof -
  from wf[unfolded wf_Sats_fut_live_def] s have wfs: "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v s" by blast
  have "{lowest_out s..highest_out s} =
        {i. \<exists>j. (v, i, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s
                \<and> tp_qualifies I obs i j}"
    using wfs by (simp add: wf_Sat_fut_def)
  with m1 m2 show ?thesis by auto
qed

lemma seq_imp_active_out_gc_fut:
  assumes wf:  "wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> v sats"
      and seq: "(v, mm, j) \<in> SEQ_fut proj ooov\<alpha> {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j}"
      and ir:  "tp_qualifies I obs mm j"
  shows "\<exists>s\<in>set (active sats). lowest_out s \<le> mm \<and> mm \<le> highest_out s"
proof -
  from wf[unfolded wf_Sats_fut_live_def]
  have cov: "\<forall>i j. (v, i, j) \<in> SEQ_fut proj ooov\<alpha> {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j} \<longrightarrow>
      (if \<exists>i'. (v, i', j) \<in> SEQ_fut proj ooov\<alpha> {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j} \<and> tp_qualifies I obs i' j
       then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
       else \<exists>s\<in>set (parked sats). beta_tp s = j)" by blast
  have act: "\<exists>i'. (v, i', j) \<in> SEQ_fut proj ooov\<alpha> {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j} \<and> tp_qualifies I obs i' j"
    using seq ir by blast
  have "\<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}"
    using cov[rule_format, OF seq] act by simp
  then obtain s where s: "s \<in> set (active sats)" and jin: "j \<in> {lowest_tp s..highest_tp s}" by blast
  from wf[unfolded wf_Sats_fut_live_def] s have wfs: "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v s" by blast
  have seqf: "(v, mm, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta>" using seq by (auto simp: SEQ_fut_def)
  have outeq: "{lowest_out s..highest_out s} =
        {i. \<exists>j'. (v, i, j') \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> lowest_tp s \<le> j' \<and> j' \<le> highest_tp s
                 \<and> tp_qualifies I obs i j'}"
    using wfs by (simp add: wf_Sat_fut_def)
  have "mm \<in> {i. \<exists>j'. (v, i, j') \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> lowest_tp s \<le> j' \<and> j' \<le> highest_tp s
                 \<and> tp_qualifies I obs i j'}"
    using seqf ir jin by auto
  with outeq have "mm \<in> {lowest_out s..highest_out s}" by blast
  thus ?thesis using s by auto
qed

lemma update_time_sats_parked_wf_fut_live:
  assumes wf:    "wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> v sats"
      and pmax:  "parked_seq_maximal_fut proj ooov\<alpha> v sats"
  shows "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) (fst (split_on_opt_time_passive Temporal.Future (parked sats) [] [] [] obs' I))
       \<and> (\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Future (parked sats) [] [] [] obs' I)). \<forall>k\<in>{sequence s ..< beta_tp s}. (proj v, k) \<in> ooov\<alpha>)
       \<and> (\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Future (parked sats) [] [] [] obs' I)). (v, beta_tp s) \<in> ooov\<beta>)"
proof -
  have pC3: "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) (parked sats)" using wf by (simp add: wf_Sats_fut_live_def)
  have pC8: "\<forall>s\<in>set (parked sats). (v, beta_tp s) \<in> ooov\<beta>" using wf by (simp add: wf_Sats_fut_live_def)
  have C3: "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) (fst (split_on_opt_time_passive Temporal.Future (parked sats) [] [] [] obs' I))"
    by (rule sorted_parked_still_fut[OF pC3])
  have ready: "\<forall>s\<in>set (parked sats). sequence s \<le> beta_tp s \<and> (\<forall>k\<in>{sequence s ..< beta_tp s}. (proj v, k) \<in> ooov\<alpha>)"
  proof
    fix s assume sin: "s \<in> set (parked sats)"
    have "\<forall>k\<in>{sequence s ..< beta_tp s}. (proj v, k) \<in> ooov\<alpha>" using wf sin by (simp add: wf_Sats_fut_live_def)
    moreover have "sequence s \<le> beta_tp s" using pmax sin by (simp add: parked_seq_maximal_fut_def)
    ultimately show "sequence s \<le> beta_tp s \<and> (\<forall>k\<in>{sequence s ..< beta_tp s}. (proj v, k) \<in> ooov\<alpha>)" by blast
  qed
  have C7: "\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Future (parked sats) [] [] [] obs' I)). \<forall>k\<in>{sequence s ..< beta_tp s}. (proj v, k) \<in> ooov\<alpha>"
    by (rule split_passive_old_run_fut) (simp_all add: ready)
  have C8: "\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Future (parked sats) [] [] [] obs' I)). (v, beta_tp s) \<in> ooov\<beta>"
    by (rule split_passive_old_beta\<beta>_fut) (simp_all add: pC8)
  show ?thesis using C3 C7 C8 by blast
qed

lemma update_time_union_cover_fut_live:
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> v sats"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and pmax:  "parked_seq_maximal_fut proj ooov\<alpha> v sats"
      and inv':  "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>}"
      and dist': "distinct pseq'"
  shows "\<forall>j q. (v, q, j) \<in> SEQ_fut proj ooov\<alpha> {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j} \<longrightarrow> tp_qualifies I obs' q j \<longrightarrow>
           (\<exists>e \<in> set (fst (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I))
                 \<union> set (fst (snd (split_on_opt_time_passive Temporal.Future (parked sats) [] [] [] obs' I)))
                 \<union> set (fst (snd (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I))).
                lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
proof (intro allI impI)
  fix j q assume seq: "(v, q, j) \<in> SEQ_fut proj ooov\<alpha> {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j}"
    and ir: "tp_qualifies I obs' q j"
  let ?kept = "fst (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I)"
  let ?updated = "fst (snd (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I))"
  let ?unparked = "fst (snd (split_on_opt_time_passive Temporal.Future (parked sats) [] [] [] obs' I))"
  have actj: "active_beta_fut proj ooov\<alpha> {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j} I obs' v j" using seq ir by (auto simp: active_beta_fut_def)
  have wfobs': "wf_obs_seq obs'"
    unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  have bj: "(v, j) \<in> {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j}" using seq by (auto simp: SEQ_fut_def)
  have triv: "(v, j, j) \<in> SEQ_fut proj ooov\<alpha> {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j}" using bj by (auto simp: SEQ_fut_def)
  from wf[unfolded wf_Sats_fut_live_def] have C5: "\<forall>i' j'. (v, i', j') \<in> SEQ_fut proj ooov\<alpha> {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j} \<longrightarrow>
      (if \<exists>i''. (v, i'', j') \<in> SEQ_fut proj ooov\<alpha> {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j} \<and> tp_qualifies I obs i'' j'
       then \<exists>s\<in>set (active sats). j' \<in> {lowest_tp s..highest_tp s}
       else \<exists>s\<in>set (parked sats). beta_tp s = j')" by blast
  show "\<exists>e \<in> set ?kept \<union> set ?unparked \<union> set ?updated. lowest_tp e \<le> j \<and> j \<le> highest_tp e"
  proof (cases "\<exists>i''. (v, i'', j) \<in> SEQ_fut proj ooov\<alpha> {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j} \<and> tp_qualifies I obs i'' j")
    case True
    have "\<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}" using C5[rule_format, OF triv] True by simp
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
    have "\<exists>s\<in>set (parked sats). beta_tp s = j" using C5[rule_format, OF triv] False by simp
    then obtain s0 where s0: "s0 \<in> set (parked sats)" and bt: "beta_tp s0 = j" by blast
    have rdy: "(v, beta_tp s0) \<in> ooov\<beta> \<and> sequence s0 = low (get_pseq Temporal.Future (beta_tp s0) pseq')"
      using update_time_parked'_ready_live_fut[OF wf inv' dist' pmax] s0 by blast
    have seqr: "sequence s0 = low (get_pseq Temporal.Future (beta_tp s0) pseq')" using rdy by simp
    have actj': "active_beta_fut proj ooov\<alpha> {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j} I obs' v (beta_tp s0)" using actj bt by simp
    from active_beta_imp_fires_fut[where proj=proj and v=v, OF inv' dist' seqr actj' wfobs'] obtain sat_val ov
      where fires: "compute_sat Temporal.Future (beta_tp s0) I obs' [sequence s0 ..< Suc (beta_tp s0)] = (Inr sat_val, ov)" by blast
    have covin: "sat_val \<in> set ?unparked" by (rule split_passive_new_covers_fut[OF s0 fires])
    have satreg: "lowest_tp sat_val = j \<and> highest_tp sat_val = j"
      using compute_sat_Inr_shape_fut[OF fires] bt by simp
    show ?thesis using covin satreg by auto
  qed
qed

lemma update_time_sats_kept_wf_fut_live:
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> v sats"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and amax:  "active_seq_maximal_fut proj ooov\<alpha> v sats"
  shows "(\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I)). wf_Sat_fut proj I obs' ooov\<alpha> ooov\<beta> v s)
       \<and> sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (fst (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I))
       \<and> \<not> overlap (fst (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I)) Temporal.Future
       \<and> (\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I)). sat_endpoints_ok_fut I obs' s)"
proof -
  have aC1: "\<forall>s\<in>set (active sats). wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v s" using wf by (simp add: wf_Sats_fut_live_def)
  have aC2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (active sats)" using wf by (simp add: wf_Sats_fut_live_def)
  have aC4: "\<not> overlap (active sats) Temporal.Future" using wf by (simp add: wf_Sats_fut_live_def)
  have aC6: "\<forall>s\<in>set (active sats). sat_endpoints_ok_fut I obs s" using wf by (simp add: wf_Sats_fut_live_def)
  have aC9: "\<forall>s\<in>set (active sats). \<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> ooov\<alpha>" using wf by (simp add: wf_Sats_fut_live_def)
  have aSM: "\<forall>s\<in>set (active sats). seq s = 0 \<or> (proj v, seq s - 1) \<notin> ooov\<alpha>" using amax by (simp add: active_seq_maximal_fut_def)
  have sats0wf: "\<forall>s\<in>set (active sats). wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v s \<and> sat_endpoints_ok_fut I obs s
                  \<and> (\<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> ooov\<alpha>) \<and> (seq s = 0 \<or> (proj v, seq s - 1) \<notin> ooov\<alpha>)"
    using aC1 aC6 aC9 aSM by blast
  have keptupd_wf: "\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I)) \<union> set (fst (snd (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I))). wf_Sat_fut proj I obs' ooov\<alpha> ooov\<beta> v s"
    by (rule split_active_time_wf_fut[where proj=proj and v=v, OF wfobs obs' notlit tslo tshi sats0wf]) auto
  have kept_wf: "\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I)). wf_Sat_fut proj I obs' ooov\<alpha> ooov\<beta> v s"
    using keptupd_wf by blast
  have keptupd_eok: "\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I)) \<union> set (fst (snd (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I))). sat_endpoints_ok_fut I obs' s"
    by (rule split_active_time_eok_fut[where proj=proj and v=v, OF wfobs obs' notlit tslo tshi sats0wf]) auto
  have kept_eok: "\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I)). sat_endpoints_ok_fut I obs' s"
    using keptupd_eok by blast
  have keq: "fst (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I)
             = filter (\<lambda>e. \<not> (new_output_fut e (qual_band_fut I obs' (lowest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                              \<or> new_output_fut e (qual_band_fut I obs' (highest_tp e) (Ranges.Range (seq e) (highest_tp e))))) (active sats)"
    by (simp add: split_active_filter_fut)
  have kept_sorted: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (fst (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I))"
    unfolding keq by (rule sorted_wrt_filter_keep[OF aC2])
  have ga: "sorted_wrt (\<lambda>a b. highest_out a + 1 < lowest_out b) (active sats)"
    by (rule out_gap_srt_fut[OF aC1 aC2 aC4 wfobs])
  have gf: "sorted_wrt (\<lambda>a b. highest_out a + 1 < lowest_out b)
              (filter (\<lambda>e. \<not> (new_output_fut e (qual_band_fut I obs' (lowest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                              \<or> new_output_fut e (qual_band_fut I obs' (highest_tp e) (Ranges.Range (seq e) (highest_tp e))))) (active sats))"
    by (rule sorted_wrt_filter_keep[OF ga])
  have kept_nov: "\<not> overlap (fst (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I)) Temporal.Future"
    unfolding keq by (rule out_gap_imp_no_overlap_fut[OF kept_wf[unfolded keq] gf])
  show ?thesis using kept_wf kept_sorted kept_nov kept_eok by blast
qed

lemma update_time_sats_updates_wf_fut_live:
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> v sats"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and amax:  "active_seq_maximal_fut proj ooov\<alpha> v sats"
      and pmax:  "parked_seq_maximal_fut proj ooov\<alpha> v sats"
      and inv':  "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>}"
      and dist': "distinct pseq'"
  shows "\<forall>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Future (parked sats) [] [] [] obs' I))
               @ fst (snd (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I))).
           wf_Sat_fut proj I obs' ooov\<alpha> ooov\<beta> v s \<and> sat_endpoints_ok_fut I obs' s"
proof -
  have aC1: "\<forall>s\<in>set (active sats). wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v s" using wf by (simp add: wf_Sats_fut_live_def)
  have aC6: "\<forall>s\<in>set (active sats). sat_endpoints_ok_fut I obs s" using wf by (simp add: wf_Sats_fut_live_def)
  have aC9: "\<forall>s\<in>set (active sats). \<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> ooov\<alpha>" using wf by (simp add: wf_Sats_fut_live_def)
  have aSM: "\<forall>s\<in>set (active sats). seq s = 0 \<or> (proj v, seq s - 1) \<notin> ooov\<alpha>" using amax by (simp add: active_seq_maximal_fut_def)
  have sats0wf: "\<forall>s\<in>set (active sats). wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v s \<and> sat_endpoints_ok_fut I obs s
                  \<and> (\<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> ooov\<alpha>) \<and> (seq s = 0 \<or> (proj v, seq s - 1) \<notin> ooov\<alpha>)"
    using aC1 aC6 aC9 aSM by blast
  have updated_wf: "\<forall>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I))). wf_Sat_fut proj I obs' ooov\<alpha> ooov\<beta> v s"
    using split_active_time_wf_fut[where proj=proj and v=v, OF wfobs obs' notlit tslo tshi sats0wf, of "[]" "[]" "[]"] by auto
  have updated_eok: "\<forall>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I))). sat_endpoints_ok_fut I obs' s"
    using split_active_time_eok_fut[where proj=proj and v=v, OF wfobs obs' notlit tslo tshi sats0wf, of "[]" "[]" "[]"] by auto
  have Sobs': "wf_obs_seq obs'" unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  have ready': "\<forall>s\<in>set (parked sats). (v, beta_tp s) \<in> ooov\<beta> \<and> sequence s = low (get_pseq Temporal.Future (beta_tp s) pseq')"
    by (rule update_time_parked'_ready_live_fut[OF wf inv' dist' pmax])
  have unparked_wf: "\<forall>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Future (parked sats) [] [] [] obs' I))). wf_Sat_fut proj I obs' ooov\<alpha> ooov\<beta> v s"
    by (rule split_passive_new_wf_fut[where proj=proj and v=v, OF Sobs' inv' dist' ready']) simp
  have unparked_eok: "\<forall>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Future (parked sats) [] [] [] obs' I))). sat_endpoints_ok_fut I obs' s"
    by (rule split_passive_new_eok_fut) simp
  show ?thesis using updated_wf updated_eok unparked_wf unparked_eok by auto
qed

lemma foldl_insert_active_inner_htp_achieved_fut:
  assumes wfobs: "wf_obs_seq obs"
      and kc1: "\<forall>a\<in>set kept. wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v a"
      and kc2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) kept"
      and kc4: "\<not> overlap kept Temporal.Future"
      and kc6: "\<forall>a\<in>set kept. sat_endpoints_ok_fut I obs a"
      and uwf: "\<forall>x\<in>set updates. wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v x \<and> sat_endpoints_ok_fut I obs x"
  shows "\<forall>s\<in>set (fst (apply_updates_list Temporal.Future kept updates [])). \<exists>a\<in>set kept \<union> set updates. highest_tp s = highest_tp a"
proof -
  have inv0: "cl_inv_fut proj I obs ooov\<alpha> ooov\<beta> v (map (\<lambda>a. {a}) kept)"
    by (rule cl_inv_singletons_fut[OF wfobs kc1 kc2 kc4 kc6])
  obtain Css' where F: "foldl (\<lambda>A x. fst (insert_into_active_inner Temporal.Future A x False)) (map set_merge_fut (map (\<lambda>a. {a}) kept)) updates = map set_merge_fut Css'"
    and inv': "cl_inv_fut proj I obs ooov\<alpha> ooov\<beta> v Css'" and un': "\<Union> (set Css') = \<Union> (set (map (\<lambda>a. {a}) kept)) \<union> set updates"
    using cluster_fold_fut[OF wfobs inv0 uwf] by blast
  have msingle: "map set_merge_fut (map (\<lambda>a. {a}) kept) = kept" by (simp add: set_merge_fut_singleton comp_def)
  have un'': "\<Union> (set Css') = set kept \<union> set updates" using un' by auto
  have bridge: "fst (apply_updates_list Temporal.Future kept updates []) = map set_merge_fut Css'"
    using F msingle by (simp add: apply_updates_list_fst)
  show ?thesis
  proof
    fix s assume "s \<in> set (fst (apply_updates_list Temporal.Future kept updates []))"
    then obtain S where S: "S \<in> set Css'" and seq: "s = set_merge_fut S" using bridge by auto
    have ne: "S \<noteq> {}" and fin: "finite S" using inv' S unfolding cl_inv_fut_def by auto
    have "highest_tp s = Max (highest_tp ` S)" using seq by (simp add: set_merge_fut_sel)
    moreover have "Max (highest_tp ` S) \<in> highest_tp ` S" using fin ne by (intro Max_in) auto
    ultimately obtain a where aS: "a \<in> S" and ha: "highest_tp s = highest_tp a" by auto
    have "a \<in> set kept \<union> set updates" using aS S un'' by auto
    thus "\<exists>a\<in>set kept \<union> set updates. highest_tp s = highest_tp a" using ha by auto
  qed
qed

lemma update_sats_time_frontier_fut:
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> v sats"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and amax:  "active_seq_maximal_fut proj ooov\<alpha> v sats"
      and pmax:  "parked_seq_maximal_fut proj ooov\<alpha> v sats"
      and inv':  "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>}"
      and dist': "distinct pseq'"
      and afr:   "\<forall>s\<in>set (active sats). m \<le> highest_tp s"
      and pfr:   "\<forall>s\<in>set (parked sats). m \<le> beta_tp s"
  shows "(\<forall>s\<in>set (active (fst (update_sats_time Temporal.Future sats obs' I))). m \<le> highest_tp s)
       \<and> (\<forall>s\<in>set (parked (fst (update_sats_time Temporal.Future sats obs' I))). m \<le> beta_tp s)"
proof -
  let ?kept = "fst (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I)"
  let ?updated = "fst (snd (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I))"
  let ?unparked = "fst (snd (split_on_opt_time_passive Temporal.Future (parked sats) [] [] [] obs' I))"
  let ?stillparked = "fst (split_on_opt_time_passive Temporal.Future (parked sats) [] [] [] obs' I)"
  let ?new_active = "fst (apply_updates_list Temporal.Future ?kept (?unparked @ ?updated) [])"
  have result_eq: "fst (update_sats_time Temporal.Future sats obs' I) = Sats ?new_active ?stillparked"
    by (simp add: update_sats_time_def Let_def split: prod.split)
  have kept: "(\<forall>s\<in>set ?kept. wf_Sat_fut proj I obs' ooov\<alpha> ooov\<beta> v s)
       \<and> sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) ?kept
       \<and> \<not> overlap ?kept Temporal.Future
       \<and> (\<forall>s\<in>set ?kept. sat_endpoints_ok_fut I obs' s)"
    by (rule update_time_sats_kept_wf_fut_live[OF wfobs wf obs' notlit tslo tshi amax])
  have uwf: "\<forall>s\<in>set (?unparked @ ?updated). wf_Sat_fut proj I obs' ooov\<alpha> ooov\<beta> v s \<and> sat_endpoints_ok_fut I obs' s"
    by (rule update_time_sats_updates_wf_fut_live[OF wfobs wf obs' notlit tslo tshi amax pmax inv' dist'])
  have Sobs': "wf_obs_seq obs'" unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  have htp: "\<forall>s\<in>set ?new_active. \<exists>a\<in>set ?kept \<union> set (?unparked @ ?updated). highest_tp s = highest_tp a"
  proof (rule foldl_insert_active_inner_htp_achieved_fut[OF Sobs'])
    show "\<forall>a\<in>set ?kept. wf_Sat_fut proj I obs' ooov\<alpha> ooov\<beta> v a" using kept by blast
    show "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) ?kept" using kept by blast
    show "\<not> overlap ?kept Temporal.Future" using kept by blast
    show "\<forall>a\<in>set ?kept. sat_endpoints_ok_fut I obs' a" using kept by blast
    show "\<forall>x\<in>set (?unparked @ ?updated). wf_Sat_fut proj I obs' ooov\<alpha> ooov\<beta> v x \<and> sat_endpoints_ok_fut I obs' x" using uwf by blast
  qed
  have ku_reg: "\<forall>s\<in>set ?kept \<union> set ?updated. \<exists>a\<in>set (active sats). highest_tp s = highest_tp a"
  proof
    fix s assume "s \<in> set ?kept \<union> set ?updated"
    then obtain a where a: "a \<in> set (active sats)"
      and seqe: "s = (if new_output_fut a (qual_band_fut I obs' (lowest_tp a) (Ranges.Range (seq a) (highest_tp a))) \<or> new_output_fut a (qual_band_fut I obs' (highest_tp a) (Ranges.Range (seq a) (highest_tp a)))
                     then fst (update_sat Temporal.Future a (qual_band_fut I obs' (lowest_tp a) (Ranges.Range (seq a) (highest_tp a))) (qual_band_fut I obs' (highest_tp a) (Ranges.Range (seq a) (highest_tp a)))) else a)"
      using split_active_set_fut[of "active sats" "[]" "[]" "[]" obs' I] by auto
    show "\<exists>a\<in>set (active sats). highest_tp s = highest_tp a" using a seqe by (auto simp: update_sat_geom split: if_splits)
  qed
  have unp: "\<forall>s\<in>set ?unparked. \<exists>s0\<in>set (parked sats). highest_tp s = beta_tp s0"
  proof
    fix s assume "s \<in> set ?unparked"
    then obtain s0 ov where s0: "s0 \<in> set (parked sats)"
      and cs: "compute_sat Temporal.Future (beta_tp s0) I obs' [sequence s0 ..< Suc (beta_tp s0)] = (Inr s, ov)"
      using split_passive_new_set_fut[of "parked sats" "[]" "[]" "[]" obs' I] by auto
    have "highest_tp s = beta_tp s0" using compute_sat_Inr_shape_fut[OF cs] by simp
    thus "\<exists>s0\<in>set (parked sats). highest_tp s = beta_tp s0" using s0 by blast
  qed
  have inm: "\<forall>a\<in>set ?kept \<union> set (?unparked @ ?updated). m \<le> highest_tp a"
  proof
    fix a assume ain: "a \<in> set ?kept \<union> set (?unparked @ ?updated)"
    show "m \<le> highest_tp a"
    proof (cases "a \<in> set ?unparked")
      case True
      then obtain s0 where "s0 \<in> set (parked sats)" and "highest_tp a = beta_tp s0" using unp by blast
      thus ?thesis using pfr by auto
    next
      case False
      with ain have "a \<in> set ?kept \<union> set ?updated" by auto
      then obtain a0 where "a0 \<in> set (active sats)" and "highest_tp a = highest_tp a0" using ku_reg by blast
      thus ?thesis using afr by auto
    qed
  qed
  have act: "\<forall>s\<in>set ?new_active. m \<le> highest_tp s"
  proof
    fix s assume "s \<in> set ?new_active"
    then obtain a where "a \<in> set ?kept \<union> set (?unparked @ ?updated)" and "highest_tp s = highest_tp a" using htp by blast
    thus "m \<le> highest_tp s" using inm by auto
  qed
  have park: "\<forall>s\<in>set ?stillparked. m \<le> beta_tp s"
  proof
    fix s assume sin: "s \<in> set ?stillparked"
    have sub: "set (map beta_tp ?stillparked) \<subseteq> beta_tp ` set (parked sats)"
      using split_passive_old_beta_fut[of "parked sats" "[]" "[]" "[]" obs' I] by auto
    have "beta_tp s \<in> beta_tp ` set (parked sats)" using sin sub by auto
    then obtain p where "p \<in> set (parked sats)" and "beta_tp p = beta_tp s" by auto
    thus "m \<le> beta_tp s" using pfr by auto
  qed
  show ?thesis using result_eq act park by simp
qed

lemma wf_Sats_fut_live_update_sats_time:
  assumes wf:     "wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> v sats"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and wfobs:  "wf_obs_seq obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and seqmax: "active_seq_maximal_fut proj ooov\<alpha> v sats"
      and pseqmax: "parked_seq_maximal_fut proj ooov\<alpha> v sats"
      and inv':   "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>}"
      and dist':  "distinct pseq'"
      and afr:    "\<forall>s\<in>set (active sats). m \<le> highest_tp s"
      and pfr:    "\<forall>s\<in>set (parked sats). m \<le> beta_tp s"
  shows "wf_Sats_fut_live m proj I obs' ooov\<alpha> ooov\<beta> v (fst (update_sats_time Temporal.Future sats obs' I))"
proof -
  let ?kept = "fst (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I)"
  let ?updated = "fst (snd (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I))"
  let ?unparked = "fst (snd (split_on_opt_time_passive Temporal.Future (parked sats) [] [] [] obs' I))"
  let ?stillparked = "fst (split_on_opt_time_passive Temporal.Future (parked sats) [] [] [] obs' I)"
  let ?new_active = "fst (apply_updates_list Temporal.Future ?kept (?unparked @ ?updated) [])"
  have Sobs': "wf_obs_seq obs'" unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  have result_eq: "fst (update_sats_time Temporal.Future sats obs' I) = Sats ?new_active ?stillparked"
    by (simp add: update_sats_time_def Let_def split: prod.split)
  have nae: "?new_active = foldl (\<lambda>A x. fst (insert_into_active_inner Temporal.Future A x False)) ?kept (?unparked @ ?updated)"
    by (rule apply_updates_list_fst)
  have p3: "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) ?stillparked"
    and p7: "\<forall>s\<in>set ?stillparked. \<forall>k\<in>{sequence s ..< beta_tp s}. (proj v, k) \<in> ooov\<alpha>"
    and p8: "\<forall>s\<in>set ?stillparked. (v, beta_tp s) \<in> ooov\<beta>"
    using update_time_sats_parked_wf_fut_live[OF wf pseqmax] by blast+
  have kc1: "\<forall>s\<in>set ?kept. wf_Sat_fut proj I obs' ooov\<alpha> ooov\<beta> v s"
    and kc2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) ?kept"
    and kc4: "\<not> overlap ?kept Temporal.Future"
    and kc6: "\<forall>s\<in>set ?kept. sat_endpoints_ok_fut I obs' s"
    using update_time_sats_kept_wf_fut_live[OF wfobs wf obs' notlit tslo tshi seqmax] by blast+
  have uwf: "\<forall>s\<in>set (?unparked @ ?updated). wf_Sat_fut proj I obs' ooov\<alpha> ooov\<beta> v s \<and> sat_endpoints_ok_fut I obs' s"
    using update_time_sats_updates_wf_fut_live[OF wfobs wf obs' notlit tslo tshi seqmax pseqmax inv' dist'] by blast
  have src_sorted: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (active sats)"
    using wf by (simp add: wf_Sats_fut_live_def)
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
  have wf_lh: "\<forall>s\<in>set ?kept \<union> set ?updated \<union> set ?unparked. lowest_tp s \<le> highest_tp s"
    using kc1 uwf by (auto simp: wf_Sat_fut_unfold)
  have nopart: "\<forall>a\<in>set ?kept \<union> set (?unparked @ ?updated). \<forall>b\<in>set ?kept \<union> set (?unparked @ ?updated).
       highest_tp a < lowest_tp b \<or> highest_tp b < lowest_tp a
     \<or> (lowest_tp a \<le> lowest_tp b \<and> highest_tp b \<le> highest_tp a)
     \<or> (lowest_tp b \<le> lowest_tp a \<and> highest_tp a \<le> highest_tp b)"
    by (rule nopart_from_pieces[OF ku_reg src_sorted unp_pts wf_lh])
  have ucovL: "\<forall>j q. (v, q, j) \<in> SEQ_fut proj ooov\<alpha> {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j} \<longrightarrow> tp_qualifies I obs' q j \<longrightarrow>
       (\<exists>e\<in>set ?kept \<union> set ?unparked \<union> set ?updated. lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
    using update_time_union_cover_fut_live[OF wfobs wf obs' notlit tslo tshi pseqmax inv' dist'] by blast
  have unp: "\<forall>s\<in>set ?unparked. \<exists>s0\<in>set (parked sats). highest_tp s = beta_tp s0"
  proof
    fix s assume "s \<in> set ?unparked"
    then obtain s0 ov where s0: "s0 \<in> set (parked sats)"
      and cs: "compute_sat Temporal.Future (beta_tp s0) I obs' [sequence s0 ..< Suc (beta_tp s0)] = (Inr s, ov)"
      using split_passive_new_set_fut[of "parked sats" "[]" "[]" "[]" obs' I] by auto
    have "highest_tp s = beta_tp s0" using compute_sat_Inr_shape_fut[OF cs] by simp
    thus "\<exists>s0\<in>set (parked sats). highest_tp s = beta_tp s0" using s0 by blast
  qed
  have pieces_fr: "\<forall>s\<in>set ?kept \<union> set (?unparked @ ?updated). m \<le> highest_tp s"
  proof
    fix s assume sin: "s \<in> set ?kept \<union> set (?unparked @ ?updated)"
    show "m \<le> highest_tp s"
    proof (cases "s \<in> set ?unparked")
      case True
      then obtain s0 where "s0 \<in> set (parked sats)" and "highest_tp s = beta_tp s0" using unp by blast
      thus ?thesis using pfr by auto
    next
      case False
      with sin have "s \<in> set ?kept \<union> set ?updated" by auto
      then obtain a0 where "a0 \<in> set (active sats)" and "highest_tp s = highest_tp a0" using ku_reg by blast
      thus ?thesis using afr by auto
    qed
  qed
  have coverH: "\<And>Css'. cl_inv_fut proj I obs' ooov\<alpha> ooov\<beta> v Css' \<Longrightarrow> \<Union> (set Css') = set ?kept \<union> set (?unparked @ ?updated) \<Longrightarrow>
       (\<forall>S\<in>set Css'. \<forall>j q. Min (lowest_tp ` S) \<le> j \<longrightarrow> j \<le> Max (highest_tp ` S) \<longrightarrow> (v, q, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta>
           \<longrightarrow> tp_qualifies I obs' q j \<longrightarrow> (\<exists>e\<in>S. lowest_tp e \<le> j \<and> j \<le> highest_tp e))"
  proof -
    fix Css' assume clinv: "cl_inv_fut proj I obs' ooov\<alpha> ooov\<beta> v Css'"
      and un: "\<Union> (set Css') = set ?kept \<union> set (?unparked @ ?updated)"
    show "\<forall>S\<in>set Css'. \<forall>j q. Min (lowest_tp ` S) \<le> j \<longrightarrow> j \<le> Max (highest_tp ` S) \<longrightarrow> (v, q, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta>
           \<longrightarrow> tp_qualifies I obs' q j \<longrightarrow> (\<exists>e\<in>S. lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
    proof (intro ballI allI impI)
      fix S j q assume S: "S \<in> set Css'" and jlo: "Min (lowest_tp ` S) \<le> j" and jhi: "j \<le> Max (highest_tp ` S)"
        and sq: "(v, q, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta>" and ir: "tp_qualifies I obs' q j"
      show "\<exists>e\<in>S. lowest_tp e \<le> j \<and> j \<le> highest_tp e"
      proof (cases "m \<le> j")
        case True
        have bj: "(v, j) \<in> ooov\<beta>" using sq by (auto simp: SEQ_fut_def)
        have sqB: "(v, q, j) \<in> SEQ_fut proj ooov\<alpha> {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j}" using sq True bj by (auto simp: SEQ_fut_def)
        from ucovL sqB ir obtain e where eU: "e \<in> set ?kept \<union> set ?unparked \<union> set ?updated"
          and ej: "lowest_tp e \<le> j \<and> j \<le> highest_tp e" by blast
        have eUC: "e \<in> \<Union> (set Css')" using eU un by auto
        from eUC obtain S' where S': "S' \<in> set Css'" and eS': "e \<in> S'" by blast
        have finS': "finite S'" using clinv S' by (auto simp: cl_inv_fut_def)
        have jlo': "Min (lowest_tp ` S') \<le> j" using eS' finS' ej by (meson Min_le finite_imageI imageI le_trans)
        have jhi': "j \<le> Max (highest_tp ` S')" using eS' finS' ej by (meson Max_ge finite_imageI imageI le_trans)
        have tpsep: "\<forall>a b. a < b \<longrightarrow> b < length Css' \<longrightarrow> Max (highest_tp`(Css'!a)) < Min (lowest_tp`(Css'!b))"
          using clinv unfolding cl_inv_fut_def by blast
        have "S = S'"
        proof (rule ccontr)
          assume ne: "S \<noteq> S'"
          obtain i where i: "i < length Css'" and iS: "Css'!i = S" using S by (meson in_set_conv_nth)
          obtain k where k: "k < length Css'" and kS: "Css'!k = S'" using S' by (meson in_set_conv_nth)
          have ik: "i \<noteq> k" using ne iS kS by auto
          show False
          proof (cases "i < k")
            case True
            have "Max (highest_tp`S) < Min (lowest_tp`S')" using tpsep True k iS kS by auto
            thus False using jhi jlo' by linarith
          next
            case False hence "k < i" using ik by linarith
            have "Max (highest_tp`S') < Min (lowest_tp`S)" using tpsep \<open>k<i\<close> i iS kS by auto
            thus False using jhi' jlo by linarith
          qed
        qed
        thus ?thesis using eS' ej by blast
      next
        case False
        have finS: "finite S" using clinv S by (auto simp: cl_inv_fut_def)
        have neS: "S \<noteq> {}" using clinv S by (auto simp: cl_inv_fut_def)
        have aliveS: "\<forall>e\<in>S. m \<le> highest_tp e"
        proof
          fix e assume "e \<in> S"
          hence "e \<in> set ?kept \<union> set (?unparked @ ?updated)" using S un by auto
          thus "m \<le> highest_tp e" using pieces_fr by auto
        qed
        show ?thesis by (rule dead_tp_within_cluster_sat_fut[OF finS neS aliveS jlo False])
      qed
    qed
  qed
  have a1: "\<forall>s\<in>set ?new_active. wf_Sat_fut proj I obs' ooov\<alpha> ooov\<beta> v s"
    and a2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) ?new_active"
    and a4: "\<not> overlap ?new_active Temporal.Future"
    and a6: "\<forall>s\<in>set ?new_active. sat_endpoints_ok_fut I obs' s"
    using fold_preserves_active_wf_fut[where ooov\<alpha> = ooov\<alpha>, OF Sobs' kc1 kc2 kc4 kc6 uwf nopart coverH] by blast+
  from wf[unfolded wf_Sats_fut_live_def] have C5in: "\<forall>i j. (v, i, j) \<in> SEQ_fut proj ooov\<alpha> {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j} \<longrightarrow>
      (if \<exists>i'. (v, i', j) \<in> SEQ_fut proj ooov\<alpha> {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j} \<and> tp_qualifies I obs i' j
       then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
       else \<exists>s\<in>set (parked sats). beta_tp s = j)" by blast
  have C5: "\<forall>i j. (v, i, j) \<in> SEQ_fut proj ooov\<alpha> {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j} \<longrightarrow>
      (if \<exists>i'. (v, i', j) \<in> SEQ_fut proj ooov\<alpha> {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j} \<and> tp_qualifies I obs' i' j
       then \<exists>s\<in>set ?new_active. j \<in> {lowest_tp s..highest_tp s}
       else \<exists>s\<in>set ?stillparked. beta_tp s = j)"
  proof (intro allI impI)
    fix i j assume seqij: "(v, i, j) \<in> SEQ_fut proj ooov\<alpha> {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j}"
    show "if \<exists>i'. (v, i', j) \<in> SEQ_fut proj ooov\<alpha> {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j} \<and> tp_qualifies I obs' i' j
          then \<exists>s\<in>set ?new_active. j \<in> {lowest_tp s..highest_tp s}
          else \<exists>s\<in>set ?stillparked. beta_tp s = j"
    proof (cases "\<exists>i'. (v, i', j) \<in> SEQ_fut proj ooov\<alpha> {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j} \<and> tp_qualifies I obs' i' j")
      case True
      then obtain i' where i': "(v, i', j) \<in> SEQ_fut proj ooov\<alpha> {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j}" "tp_qualifies I obs' i' j" by blast
      from ucovL i' obtain e where e: "e \<in> set ?kept \<union> set ?unparked \<union> set ?updated"
        and ej: "lowest_tp e \<le> j \<and> j \<le> highest_tp e" by blast
      have eku: "e \<in> set ?kept \<union> set (?unparked @ ?updated)" using e by auto
      have jset: "j \<in> {lowest_tp e .. highest_tp e}" using ej by simp
      from apply_updates_list_covers_fut[OF eku jset]
      obtain e' where "e' \<in> set (foldl (\<lambda>A x. fst (insert_into_active_inner Temporal.Future A x False)) ?kept (?unparked @ ?updated))"
        and "j \<in> {lowest_tp e' .. highest_tp e'}" by blast
      hence "\<exists>s\<in>set ?new_active. j \<in> {lowest_tp s..highest_tp s}" using nae by auto
      thus ?thesis using True by simp
    next
      case False
      have bj: "(v, j) \<in> {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j}" using seqij by (auto simp: SEQ_fut_def)
      have triv: "(v, j, j) \<in> SEQ_fut proj ooov\<alpha> {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j}" using bj by (auto simp: SEQ_fut_def)
      have noi: "\<not> (\<exists>i'. (v, i', j) \<in> SEQ_fut proj ooov\<alpha> {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j} \<and> tp_qualifies I obs i' j)"
      proof
        assume "\<exists>i'. (v, i', j) \<in> SEQ_fut proj ooov\<alpha> {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j} \<and> tp_qualifies I obs i' j"
        then obtain i' where si: "(v, i', j) \<in> SEQ_fut proj ooov\<alpha> {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j}" and iri: "tp_qualifies I obs i' j" by blast
        have "tp_qualifies I obs' i' j" using iri unfolding obs' by (rule approximation_obs_mono[OF wfobs notlit tslo tshi])
        with si False show False by blast
      qed
      have "\<exists>s\<in>set (parked sats). beta_tp s = j" using C5in[rule_format, OF triv] noi by simp
      then obtain s0 where s0: "s0 \<in> set (parked sats)" and bt: "beta_tp s0 = j" by blast
      have rdy: "(v, beta_tp s0) \<in> ooov\<beta> \<and> sequence s0 = low (get_pseq Temporal.Future (beta_tp s0) pseq')"
        using update_time_parked'_ready_live_fut[OF wf inv' dist' pseqmax] s0 by blast
      have bj0: "(v, beta_tp s0) \<in> ooov\<beta>" and seqr: "sequence s0 = low (get_pseq Temporal.Future (beta_tp s0) pseq')" using rdy by simp_all
      have notfire: "\<not> (\<exists>sat_val ov. compute_sat Temporal.Future (beta_tp s0) I obs' [sequence s0 ..< Suc (beta_tp s0)] = (Inr sat_val, ov))"
      proof
        assume "\<exists>sat_val ov. compute_sat Temporal.Future (beta_tp s0) I obs' [sequence s0 ..< Suc (beta_tp s0)] = (Inr sat_val, ov)"
        then obtain sat_val ov where csInr: "compute_sat Temporal.Future (beta_tp s0) I obs' [sequence s0 ..< Suc (beta_tp s0)] = (Inr sat_val, ov)" by blast
        have "active_beta_fut proj ooov\<alpha> ooov\<beta> I obs' v (beta_tp s0)"
          by (rule fires_imp_active_fut[where proj = proj and v = v, OF inv' bj0 seqr csInr])
        hence "\<exists>i'. (v, i', j) \<in> SEQ_fut proj ooov\<alpha> {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j} \<and> tp_qualifies I obs' i' j" using bt bj by (auto simp: active_beta_fut_def SEQ_fut_def)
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
    using wf by (simp add: wf_Sats_fut_live_def)
  have ku_live: "\<forall>s\<in>set ?kept \<union> set ?updated. \<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> ooov\<alpha>"
  proof
    fix s assume "s \<in> set ?kept \<union> set ?updated"
    then obtain a where a: "a \<in> set (active sats)"
      and seqe: "s = (if new_output_fut a (qual_band_fut I obs' (lowest_tp a) (Ranges.Range (seq a) (highest_tp a))) \<or> new_output_fut a (qual_band_fut I obs' (highest_tp a) (Ranges.Range (seq a) (highest_tp a)))
                     then fst (update_sat Temporal.Future a (qual_band_fut I obs' (lowest_tp a) (Ranges.Range (seq a) (highest_tp a))) (qual_band_fut I obs' (highest_tp a) (Ranges.Range (seq a) (highest_tp a)))) else a)"
      using split_active_set_fut[of "active sats" "[]" "[]" "[]" obs' I] by auto
    have aho: "highest_out a \<le> highest_tp a" using a wf by (auto simp: wf_Sats_fut_live_def wf_Sat_fut_def wf_Sat_pre_def)
    have "highest_tp s = highest_tp a \<and> highest_out a \<le> highest_out s"
      using seqe aho by (auto simp: update_sat_def Let_def split: if_splits prod.split Ranges.split)
    thus "\<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> ooov\<alpha>" using a act_live by force
  qed
  have unp_live: "\<forall>s\<in>set ?unparked. \<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> ooov\<alpha>"
  proof
    fix s assume sin: "s \<in> set ?unparked"
    have wfs: "wf_Sat_fut proj I obs' ooov\<alpha> ooov\<beta> v s" using uwf sin by auto
    have pt: "lowest_tp s = highest_tp s" using unp_pts sin by auto
    have reach: "{lowest_out s..highest_out s} = {q. \<exists>j. (v,q,j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s \<and> tp_qualifies I obs' q j}"
      using wfs by (simp add: wf_Sat_fut_def)
    have lohi: "lowest_out s \<le> highest_out s" using wfs by (simp add: wf_Sat_fut_def wf_Sat_pre_def)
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
  have frontier: "(\<forall>s\<in>set (active (fst (update_sats_time Temporal.Future sats obs' I))). m \<le> highest_tp s)
       \<and> (\<forall>s\<in>set (parked (fst (update_sats_time Temporal.Future sats obs' I))). m \<le> beta_tp s)"
    by (rule update_sats_time_frontier_fut[OF wfobs wf obs' notlit tslo tshi seqmax pseqmax inv' dist' afr pfr])
  have C10: "\<forall>s\<in>set ?new_active. m \<le> highest_tp s" using frontier result_eq by simp
  have C11: "\<forall>s\<in>set ?stillparked. m \<le> beta_tp s" using frontier result_eq by simp
  show ?thesis unfolding result_eq
    by (simp only: wf_Sats_fut_live_def Sats.sel)
       (intro conjI; (rule a1 | rule a2 | rule p3 | rule a4 | rule a6 | rule p7 | rule p8 | rule C5 | rule a9 | rule C10 | rule C11))
qed

lemma neguntil_full_below_fr_eq:
  assumes wfobs:  "wf_obs_seq obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and exJ:    "\<And>p. p < fr \<Longrightarrow> snd (approximate_ts p obs) = enat (fst (approximate_ts p obs))"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and mmj:    "mm \<le> j"
      and jfr:    "j < fr"
  shows "tp_qualifies I obs' mm j = tp_qualifies I obs mm j"
proof -
  have mmfr: "mm < fr" using mmj jfr by simp
  show ?thesis
    unfolding obs' by (rule tp_qualifies_insert_det[OF wfobs notlit tslo tshi exJ[OF mmfr] exJ[OF jfr]])
qed

lemma update_time_out_gc_fut:
  assumes wf:     "wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> v sats"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and wfobs:  "wf_obs_seq obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and amax:   "active_seq_maximal_fut proj ooov\<alpha> v sats"
      and pmax:   "parked_seq_maximal_fut proj ooov\<alpha> v sats"
      and inv':   "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>}"
      and dist':  "distinct pseq'"
      and exJ:    "\<And>j. j < m \<Longrightarrow> snd (approximate_ts j obs) = enat (fst (approximate_ts j obs))"
      and exFr:   "0 < m \<Longrightarrow> snd (approximate_ts m obs) = enat (fst (approximate_ts m obs))"
      and exM:    "0 < m \<Longrightarrow> (\<And>p. enat (fst (approximate_ts p obs)) \<le> enat (fst (approximate_ts m obs)) + right I \<Longrightarrow> snd (approximate_ts p obs) = enat (fst (approximate_ts p obs)))"
  shows "set (snd (update_sats_time Temporal.Future sats obs' I))
       = {mm. \<exists>j. (v, mm, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs' mm j}
         - {mm. \<exists>j. (v, mm, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs mm j}"
proof -
  have Sobs': "wf_obs_seq obs'" unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  have afr: "\<forall>s\<in>set (active sats). m \<le> highest_tp s" using wf by (simp add: wf_Sats_fut_live_def)
  have pfr: "\<forall>s\<in>set (parked sats). m \<le> beta_tp s" using wf by (simp add: wf_Sats_fut_live_def)
  have wf': "wf_Sats_fut_live m proj I obs' ooov\<alpha> ooov\<beta> v (fst (update_sats_time Temporal.Future sats obs' I))"
    by (rule wf_Sats_fut_live_update_sats_time[OF wf obs' wfobs notlit tslo tshi amax pmax inv' dist' afr pfr])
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
  have kc: "\<forall>a\<in>set kept. wf_Sat_fut proj I obs' ooov\<alpha> ooov\<beta> v a"
   and kc2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) kept"
   and kc4: "\<not> overlap kept Temporal.Future"
   and kc6: "\<forall>a\<in>set kept. sat_endpoints_ok_fut I obs' a"
    using update_time_sats_kept_wf_fut_live[OF wfobs wf obs' notlit tslo tshi amax] sa by auto
  have uwf: "\<forall>x\<in>set (unp @ upd). wf_Sat_fut proj I obs' ooov\<alpha> ooov\<beta> v x \<and> sat_endpoints_ok_fut I obs' x"
    using update_time_sats_updates_wf_fut_live[OF wfobs wf obs' notlit tslo tshi amax pmax inv' dist'] sp sa by simp
  have aul_sub: "(\<Union>s\<in>set nact. {lowest_out s..highest_out s}) \<subseteq> (\<Union>s\<in>set kept. {lowest_out s..highest_out s}) \<union> (\<Union>s\<in>set (unp @ upd). {lowest_out s..highest_out s})"
    using apply_updates_list_reach_subset_fut[OF Sobs' kc kc2 kc4 kc6 uwf] au by simp
  have kept_sub: "set kept \<subseteq> set (active sats)" using split_active_old_subset_fut[of "active sats" "[]" "[]" "[]" obs' I] sa by simp
  have unp_out: "(\<Union>s\<in>set unp. {lowest_out s..highest_out s}) = set out"
  proof -
    have "set (snd (snd (split_on_opt_time_passive Temporal.Future (parked sats) [] [] [] obs' I)))
        = (\<Union>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Future (parked sats) [] [] [] obs' I))). {lowest_out s..highest_out s})"
      by (rule split_passive_out_unparked_gen_fut) simp
    thus ?thesis using sp by simp
  qed
  have act_bounds: "\<forall>s\<in>set (active sats). seq s \<le> lowest_out s \<and> lowest_out s \<le> highest_out s \<and> highest_out s \<le> highest_tp s"
  proof
    fix s assume "s \<in> set (active sats)"
    hence "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v s" using wf by (simp add: wf_Sats_fut_live_def)
    thus "seq s \<le> lowest_out s \<and> lowest_out s \<le> highest_out s \<and> highest_out s \<le> highest_tp s" by (auto simp: wf_Sat_fut_unfold)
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
        using mm update_sats_time_out_sound_fut[of sats obs' I] by blast
      then obtain s where s: "s \<in> set (active (fst (update_sats_time Temporal.Future sats obs' I)))" and mms: "mm \<in> {lowest_out s..highest_out s}" by blast
      have mm_newfull: "\<exists>j. (v, mm, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs' mm j"
        using active_out_imp_seq_gc_fut[OF wf' s] mms by auto
      have mm_notoldfull: "\<not> (\<exists>j. (v, mm, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs mm j)"
      proof
        assume "\<exists>j. (v, mm, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs mm j"
        then obtain j where jseq: "(v, mm, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta>" and jqual: "tp_qualifies I obs mm j" by blast
        have jmm: "mm \<le> j" using jseq by (simp add: SEQ_fut_def)
        have jbeta: "(v, j) \<in> ooov\<beta>" using jseq by (simp add: SEQ_fut_def)
        show False
        proof (cases "m \<le> j")
          case True
          have jseqB: "(v, mm, j) \<in> SEQ_fut proj ooov\<alpha> {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j}"
            using jseq jbeta True by (auto simp: SEQ_fut_def)
          have "mm \<in> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
            using seq_imp_active_out_gc_fut[OF wf jseqB jqual] by auto
          with mm_notoldregion show False by blast
        next
          case False
          hence jm: "j < m" by simp
          have mmm: "mm < m" using jmm jm by simp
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
            have wfs0: "wf_Sat_fut proj I obs' ooov\<alpha> ooov\<beta> v s0" using s0 uwf by simp
            have reg0: "{lowest_out s0..highest_out s0} =
                {i. \<exists>j'. (v, i, j') \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> lowest_tp s0 \<le> j' \<and> j' \<le> highest_tp s0 \<and> tp_qualifies I obs' i j'}"
              using wfs0 by (simp add: wf_Sat_fut_def)
            from mms0 reg0 obtain j0 where j0seq: "(v, mm, j0) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta>"
              and j0lo: "lowest_tp s0 \<le> j0" and j0hi: "j0 \<le> highest_tp s0" and j0q': "tp_qualifies I obs' mm j0" by auto
            have j0q: "tp_qualifies I obs mm j0"
            proof -
              have mmex: "snd (approximate_ts mm obs) = enat (fst (approximate_ts mm obs))" using exJ[OF mmm] .
              have mmeq: "approximate_ts mm obs' = approximate_ts mm obs"
                unfolding obs' by (rule approximate_ts_insert_exact[OF wfobs notlit tslo tshi mmex])
              have q2: "snd (approximate_ts j0 obs') \<le> enat (fst (approximate_ts mm obs)) + right I"
                using j0q' mmeq by (simp add: tp_qualifies_def)
              have narrow: "fst (approximate_ts j0 obs) \<le> fst (approximate_ts j0 obs')"
                using approximate_ts_insert_narrow[OF wfobs notlit tslo tshi, of j0] unfolding obs' by simp
              have lohi: "enat (fst (approximate_ts j0 obs')) \<le> snd (approximate_ts j0 obs')"
                by (rule approximate_ts_lo_le_hi[OF Sobs'])
              have monom: "fst (approximate_ts mm obs) \<le> fst (approximate_ts m obs)"
                using approximate_ts_mono[OF wfobs less_imp_le[OF mmm]] by simp
              have bnd: "enat (fst (approximate_ts j0 obs)) \<le> enat (fst (approximate_ts m obs)) + right I"
              proof -
                have "enat (fst (approximate_ts j0 obs)) \<le> enat (fst (approximate_ts j0 obs'))" using narrow by simp
                also have "\<dots> \<le> snd (approximate_ts j0 obs')" using lohi .
                also have "\<dots> \<le> enat (fst (approximate_ts mm obs)) + right I" using q2 .
                also have "\<dots> \<le> enat (fst (approximate_ts m obs)) + right I" using monom by simp
                finally show ?thesis .
              qed
              have pos: "0 < m" using mmm by linarith
              have j0ex: "snd (approximate_ts j0 obs) = enat (fst (approximate_ts j0 obs))" using bnd by (rule exM[OF pos])
              show ?thesis
                using tp_qualifies_insert_det[OF wfobs notlit tslo tshi mmex j0ex] j0q' unfolding obs' by simp
            qed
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
              have wfa: "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v a" using a wf by (simp add: wf_Sats_fut_live_def)
              have rega: "{lowest_out a..highest_out a} =
                  {i. \<exists>j'. (v, i, j') \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> lowest_tp a \<le> j' \<and> j' \<le> highest_tp a \<and> tp_qualifies I obs i j'}"
                using wfa by (simp add: wf_Sat_fut_def)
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
              have mj0: "m \<le> j0" using source pfr j0eq by simp
              have jbeta: "(v, j0) \<in> ooov\<beta>" using j0seq by (simp add: SEQ_fut_def)
              have jseqB: "(v, mm, j0) \<in> SEQ_fut proj ooov\<alpha> {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j}"
                using j0seq jbeta mj0 by (auto simp: SEQ_fut_def)
              show ?thesis using seq_imp_active_out_gc_fut[OF wf jseqB j0q] by auto
            qed
          qed
          with mm_notoldregion show False by blast
        qed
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
      have jmm: "mm \<le> j" using jseq by (simp add: SEQ_fut_def)
      have jbeta: "(v, j) \<in> ooov\<beta>" using jseq by (simp add: SEQ_fut_def)
      have mgej: "m \<le> j"
      proof (rule ccontr)
        assume "\<not> m \<le> j" hence jm: "j < m" by simp
        have "tp_qualifies I obs' mm j = tp_qualifies I obs mm j"
          by (rule neguntil_full_below_fr_eq[OF wfobs notlit tslo tshi exJ obs' jmm jm])
        hence "tp_qualifies I obs mm j" using jqual' by simp
        thus False using jseq mmnotold by blast
      qed
      have jseqB: "(v, mm, j) \<in> SEQ_fut proj ooov\<alpha> {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j}"
        using jseq jbeta mgej by (auto simp: SEQ_fut_def)
      have mm_newregion: "mm \<in> (\<Union>s\<in>set nact. {lowest_out s..highest_out s})"
        using seq_imp_active_out_gc_fut[OF wf' jseqB jqual'] nact_eq by auto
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

lemma dead_tp_within_cluster_sat_fut_pos:
  fixes m :: nat
  assumes fin: "finite S" and ne: "S \<noteq> {}"
      and alive: "\<forall>e\<in>S. m \<le> highest_tp e"
      and jlo: "Min (lowest_tp ` S) \<le> j"
      and jdead: "\<not> m \<le> j"
  shows "\<exists>e\<in>S. lowest_tp e \<le> j \<and> j \<le> highest_tp e"
proof -
  have "Min (lowest_tp ` S) \<in> lowest_tp ` S"
  proof (rule Min_in)
    show "finite (lowest_tp ` S)" by (rule finite_imageI[OF fin])
    show "lowest_tp ` S \<noteq> {}" using ne by simp
  qed
  then obtain e where e: "e \<in> S" and elo: "lowest_tp e = Min (lowest_tp ` S)" by force
  have aelive: "m \<le> highest_tp e" using alive e by blast
  have jle: "j \<le> highest_tp e"
  proof (rule ccontr)
    assume "\<not> j \<le> highest_tp e"
    hence "highest_tp e \<le> j" by simp
    hence "m \<le> j" using aelive by simp
    thus False using jdead by simp
  qed
  have "lowest_tp e \<le> j" using elo jlo by simp
  thus ?thesis using e jle by blast
qed

lemma cover_per_cluster_from_union_gen_fut:
  fixes P :: "nat \<Rightarrow> nat \<Rightarrow> bool"
  assumes inv: "cl_inv_fut proj I obs ooov\<alpha> ooov\<beta> v Css'"
      and ucov: "\<forall>j q. P q j \<longrightarrow> (\<exists>e\<in>\<Union> (set Css'). lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
  shows "\<forall>S\<in>set Css'. \<forall>j q. Min (lowest_tp ` S) \<le> j \<longrightarrow> j \<le> Max (highest_tp ` S) \<longrightarrow> P q j
            \<longrightarrow> (\<exists>e\<in>S. lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
proof (intro ballI allI impI)
  fix S j q assume S: "S \<in> set Css'" and jlo: "Min (lowest_tp ` S) \<le> j" and jhi: "j \<le> Max (highest_tp ` S)"
     and pj: "P q j"
  from ucov pj obtain e where eU: "e \<in> \<Union> (set Css')" and je: "lowest_tp e \<le> j \<and> j \<le> highest_tp e" by blast
  from eU obtain S' where S': "S' \<in> set Css'" and eS': "e \<in> S'" by blast
  have finS': "finite S'" using inv S' by (auto simp: cl_inv_fut_def)
  have jlo': "Min (lowest_tp ` S') \<le> j" using eS' finS' je by (meson Min_le finite_imageI imageI le_trans)
  have jhi': "j \<le> Max (highest_tp ` S')" using eS' finS' je by (meson Max_ge finite_imageI imageI le_trans)
  have tpsep: "\<forall>a b. a < b \<longrightarrow> b < length Css' \<longrightarrow> Max (highest_tp`(Css'!a)) < Min (lowest_tp`(Css'!b))"
    using inv unfolding cl_inv_fut_def by blast
  have "S = S'"
  proof (rule ccontr)
    assume ne: "S \<noteq> S'"
    obtain i where i: "i < length Css'" and iS: "Css'!i = S" using S by (meson in_set_conv_nth)
    obtain k where k: "k < length Css'" and kS: "Css'!k = S'" using S' by (meson in_set_conv_nth)
    have ik: "i \<noteq> k" using ne iS kS by auto
    show False
    proof (cases "i < k")
      case True
      have "Max (highest_tp`S) < Min (lowest_tp`S')" using tpsep True k iS kS by auto
      thus False using jhi jlo' by linarith
    next
      case False hence "k < i" using ik by linarith
      have "Max (highest_tp`S') < Min (lowest_tp`S)" using tpsep \<open>k<i\<close> i iS kS by auto
      thus False using jhi' jlo by linarith
    qed
  qed
  thus "\<exists>e\<in>S. lowest_tp e \<le> j \<and> j \<le> highest_tp e" using eS' je by blast
qed

lemma merge_sat_into_active_htp_bound_fut:
  fixes m :: nat
  assumes a: "m \<le> highest_tp sat"
      and b: "\<forall>s\<in>set sats. m \<le> highest_tp s"
  shows "\<forall>s\<in>set (fst (merge_sat_into_active Temporal.Future sat connects sats)). m \<le> highest_tp s"
proof -
  let ?mid = "map snd (takeWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip connects sats)))"
  have meq: "fst (merge_sat_into_active Temporal.Future sat connects sats)
           = map snd (takeWhile (\<lambda>(b,s). \<not>b) (zip connects sats))
             @ [fst (chain_merge Temporal.Future sat ?mid [])]
             @ map snd (dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip connects sats)))"
    by (simp add: merge_sat_into_active_def Let_def split: prod.split)
  have cc_ht: "highest_tp (fst (chain_merge Temporal.Future sat ?mid [])) = fold max (map highest_tp ?mid) (highest_tp sat)"
    by (rule chain_merge_highest_tp_fut)
  have cc_ge: "m \<le> highest_tp (fst (chain_merge Temporal.Future sat ?mid []))"
    using a fold_max_ge_base[of "highest_tp sat" "map highest_tp ?mid"] cc_ht by linarith
  show ?thesis unfolding meq using b cc_ge
    by (auto dest!: set_zip_rightD set_takeWhileD set_dropWhile_subset[THEN subsetD])
qed

lemma insert_into_active_inner_htp_bound_fut:
  fixes m :: nat
  assumes a: "m \<le> highest_tp sat"
      and b: "\<forall>s\<in>set A. m \<le> highest_tp s"
  shows "\<forall>s\<in>set (fst (insert_into_active_inner Temporal.Future A sat f)). m \<le> highest_tp s"
proof (cases "list_all Not (map (\<lambda>sa. is_connected Temporal.Future sat sa \<or> is_connected Temporal.Future sa sat) A)")
  case True
  hence "fst (insert_into_active_inner Temporal.Future A sat f) = sort_key highest_tp (A @ [sat])"
    by (simp add: insert_into_active_inner_def Let_def)
  thus ?thesis using a b by auto
next
  case False
  hence "fst (insert_into_active_inner Temporal.Future A sat f)
       = fst (merge_sat_into_active Temporal.Future sat (map (\<lambda>sa. is_connected Temporal.Future sat sa \<or> is_connected Temporal.Future sa sat) A) A)"
    by (simp add: insert_into_active_inner_def Let_def)
  thus ?thesis using merge_sat_into_active_htp_bound_fut[OF a b] by simp
qed

lemma apply_updates_list_htp_bound_fut:
  fixes m :: nat
  assumes A: "\<forall>s\<in>set As. m \<le> highest_tp s"
      and U: "\<forall>x\<in>set updates. m \<le> highest_tp x"
  shows "\<forall>s\<in>set (fst (apply_updates_list Temporal.Future As updates res)). m \<le> highest_tp s"
proof -
  have "\<forall>s\<in>set (foldl (\<lambda>A x. fst (insert_into_active_inner Temporal.Future A x False)) As updates). m \<le> highest_tp s"
    using A U
  proof (induct updates arbitrary: As)
    case Nil thus ?case by simp
  next
    case (Cons x xs)
    have xb: "m \<le> highest_tp x" using Cons.prems(2) by simp
    have step: "\<forall>s\<in>set (fst (insert_into_active_inner Temporal.Future As x False)). m \<le> highest_tp s"
      by (rule insert_into_active_inner_htp_bound_fut[OF xb Cons.prems(1)])
    have xsb: "\<forall>x'\<in>set xs. m \<le> highest_tp x'" using Cons.prems(2) by simp
    have "foldl (\<lambda>A x. fst (insert_into_active_inner Temporal.Future A x False)) As (x # xs)
        = foldl (\<lambda>A x. fst (insert_into_active_inner Temporal.Future A x False)) (fst (insert_into_active_inner Temporal.Future As x False)) xs" by simp
    thus ?case using Cons.hyps[OF step xsb] by simp
  qed
  thus ?thesis by (simp add: apply_updates_list_fst)
qed

lemma update_alpha_sats_parked_wf_fut_live:
  assumes wf:    "wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> v sats"
      and inv':  "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>'}"
      and dist': "distinct pseq'"
      and sub:   "ooov\<alpha> \<subseteq> ooov\<alpha>'"
  defines parked'_def: "parked' \<equiv> map (\<lambda>sat. pseq_fn_seq Temporal.Future sat pseq') (parked sats)"
  shows "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) (fst (split_on_opt_time_passive Temporal.Future parked' [] [] [] obs I))
       \<and> (\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Future parked' [] [] [] obs I)). \<forall>k\<in>{sequence s ..< beta_tp s}. (proj v, k) \<in> ooov\<alpha>')
       \<and> (\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Future parked' [] [] [] obs I)). (v, beta_tp s) \<in> ooov\<beta>)"
proof -
  have pC3: "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) (parked sats)" using wf by (simp add: wf_Sats_fut_live_def)
  have pC7: "\<forall>s\<in>set (parked sats). \<forall>k\<in>{sequence s ..< beta_tp s}. (proj v, k) \<in> ooov\<alpha>" using wf by (simp add: wf_Sats_fut_live_def)
  have pC8: "\<forall>s\<in>set (parked sats). (v, beta_tp s) \<in> ooov\<beta>" using wf by (simp add: wf_Sats_fut_live_def)
  have parked'_sorted: "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) parked'"
    using pC3 by (simp add: parked'_def sorted_wrt_map pseq_fn_seq_beta_tp)
  have C3: "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) (fst (split_on_opt_time_passive Temporal.Future parked' [] [] [] obs I))"
    by (rule sorted_parked_still_fut[OF parked'_sorted])
  have parked'_ready: "\<forall>s\<in>set parked'. sequence s \<le> beta_tp s \<and> (\<forall>k\<in>{sequence s ..< beta_tp s}. (proj v, k) \<in> ooov\<alpha>')"
  proof
    fix s assume "s \<in> set parked'"
    then obtain s0 where s0: "s0 \<in> set (parked sats)" and s_eq: "s = pseq_fn_seq Temporal.Future s0 pseq'"
      by (auto simp: parked'_def)
    have s0run: "\<forall>k\<in>{sequence s0 ..< beta_tp s0}. (proj v, k) \<in> ooov\<alpha>" using pC7 s0 by blast
    have run': "\<forall>k\<in>{sequence s ..< beta_tp s}. (proj v, k) \<in> ooov\<alpha>'"
      using s_eq pseq_fn_seq_run_fut[where proj=proj and v=v, OF inv' sub s0run] by simp
    have ready: "sequence s = low (get_pseq Temporal.Future (beta_tp s0) pseq')"
      using s_eq pseq_fn_seq_ready_fut[where proj=proj and v=v, OF inv' dist' sub s0run] by simp
    have bt: "beta_tp s = beta_tp s0" using s_eq by (simp add: pseq_fn_seq_beta_tp)
    have "sequence s \<le> beta_tp s" using ready bt low_get_pseq_Future_le[of "beta_tp s0" pseq'] by simp
    thus "sequence s \<le> beta_tp s \<and> (\<forall>k\<in>{sequence s ..< beta_tp s}. (proj v, k) \<in> ooov\<alpha>')" using run' by blast
  qed
  have C7: "\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Future parked' [] [] [] obs I)). \<forall>k\<in>{sequence s ..< beta_tp s}. (proj v, k) \<in> ooov\<alpha>'"
    by (rule split_passive_old_run_fut) (simp_all add: parked'_ready)
  have parked'_beta: "\<forall>s\<in>set parked'. (v, beta_tp s) \<in> ooov\<beta>"
  proof
    fix s assume "s \<in> set parked'"
    then obtain s0 where s0: "s0 \<in> set (parked sats)" and s_eq: "s = pseq_fn_seq Temporal.Future s0 pseq'"
      by (auto simp: parked'_def)
    have "(v, beta_tp s0) \<in> ooov\<beta>" using pC8 s0 by blast
    thus "(v, beta_tp s) \<in> ooov\<beta>" using s_eq by (simp add: pseq_fn_seq_beta_tp)
  qed
  have C8: "\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Future parked' [] [] [] obs I)). (v, beta_tp s) \<in> ooov\<beta>"
    by (rule split_passive_old_beta\<beta>_fut) (simp_all add: parked'_beta)
  show ?thesis using C3 C7 C8 by blast
qed

text \<open>Live clone of update_alpha_sats_kept_wf_fut@Until5944 (uses conjuncts 1/2/4/5 only).\<close>
lemma update_alpha_sats_kept_wf_fut_live:
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> v sats"
      and inv':  "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>'}"
      and dist': "distinct pseq'"
      and sub:   "ooov\<alpha> \<subseteq> ooov\<alpha>'"
  defines active'_def: "active' \<equiv> map (\<lambda>sat. pseq_fn_sat Temporal.Future sat pseq') (active sats)"
  shows "(\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Future active' [] [] [] obs I)). wf_Sat_fut proj I obs ooov\<alpha>' ooov\<beta> v s)
       \<and> sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (fst (split_on_opt_time_active Temporal.Future active' [] [] [] obs I))
       \<and> \<not> overlap (fst (split_on_opt_time_active Temporal.Future active' [] [] [] obs I)) Temporal.Future
       \<and> (\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Future active' [] [] [] obs I)). sat_endpoints_ok_fut I obs s)"
proof -
  have aC1: "\<forall>s\<in>set (active sats). wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v s" using wf by (simp add: wf_Sats_fut_live_def)
  have aC2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (active sats)" using wf by (simp add: wf_Sats_fut_live_def)
  have aC4: "\<not> overlap (active sats) Temporal.Future" using wf by (simp add: wf_Sats_fut_live_def)
  have aC6: "\<forall>s\<in>set (active sats). sat_endpoints_ok_fut I obs s" using wf by (simp add: wf_Sats_fut_live_def)
  have sats0wf: "\<forall>s\<in>set (active sats). wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v s \<and> sat_endpoints_ok_fut I obs s"
    using aC1 aC6 by blast
  have keptupd_wf: "\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Future active' [] [] [] obs I)) \<union> set (fst (snd (split_on_opt_time_active Temporal.Future active' [] [] [] obs I))). wf_Sat_fut proj I obs ooov\<alpha>' ooov\<beta> v s"
    unfolding active'_def
    by (rule split_active_alpha_wf_fut[where proj=proj and v=v, OF wfobs inv' dist' sub sats0wf]) auto
  have kept_wf: "\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Future active' [] [] [] obs I)). wf_Sat_fut proj I obs ooov\<alpha>' ooov\<beta> v s"
    using keptupd_wf by blast
  have keptupd_eok: "\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Future active' [] [] [] obs I)) \<union> set (fst (snd (split_on_opt_time_active Temporal.Future active' [] [] [] obs I))). sat_endpoints_ok_fut I obs s"
    unfolding active'_def
    by (rule split_active_alpha_eok_fut[where proj=proj and v=v, OF wfobs inv' dist' sub sats0wf]) auto
  have kept_eok: "\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Future active' [] [] [] obs I)). sat_endpoints_ok_fut I obs s"
    using keptupd_eok by blast
  have kept_sorted: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (fst (split_on_opt_time_active Temporal.Future active' [] [] [] obs I))"
    unfolding active'_def by (rule sorted_kept_active_fut[OF aC2])
  have kept_nov: "\<not> overlap (fst (split_on_opt_time_active Temporal.Future active' [] [] [] obs I)) Temporal.Future"
    unfolding active'_def by (rule no_overlap_kept_active_fut[OF aC1 aC2 aC4 wfobs]) (rule kept_wf[unfolded active'_def])
  show ?thesis using kept_wf kept_sorted kept_nov kept_eok by blast
qed

text \<open>Live clone of update_alpha_parked'_ready_fut@Until6056 (uses conjuncts 6/7 only).\<close>
lemma update_alpha_parked'_ready_fut_live:
  assumes wf:    "wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> v sats"
      and inv':  "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>'}"
      and dist': "distinct pseq'"
      and sub:   "ooov\<alpha> \<subseteq> ooov\<alpha>'"
  shows "\<forall>s\<in>set (map (\<lambda>sat. pseq_fn_seq Temporal.Future sat pseq') (parked sats)).
           (v, beta_tp s) \<in> ooov\<beta> \<and> sequence s = low (get_pseq Temporal.Future (beta_tp s) pseq')"
proof
  fix s assume "s \<in> set (map (\<lambda>sat. pseq_fn_seq Temporal.Future sat pseq') (parked sats))"
  then obtain s0 where s0: "s0 \<in> set (parked sats)"
    and s_eq: "s = pseq_fn_seq Temporal.Future s0 pseq'" by auto
  have btp: "beta_tp s = beta_tp s0" using s_eq by (simp add: pseq_fn_seq_beta_tp)
  have C8: "\<forall>s\<in>set (parked sats). (v, beta_tp s) \<in> ooov\<beta>" using wf by (simp add: wf_Sats_fut_live_def)
  have C7: "\<forall>s\<in>set (parked sats). \<forall>k\<in>{sequence s ..< beta_tp s}. (proj v, k) \<in> ooov\<alpha>"
    using wf by (simp add: wf_Sats_fut_live_def)
  have mem: "(v, beta_tp s0) \<in> ooov\<beta>" using C8 s0 by blast
  have run: "\<forall>k\<in>{sequence s0 ..< beta_tp s0}. (proj v, k) \<in> ooov\<alpha>" using C7 s0 by blast
  have seq: "sequence s = low (get_pseq Temporal.Future (beta_tp s0) pseq')"
    using s_eq pseq_fn_seq_ready_fut[where proj=proj and v=v, OF inv' dist' sub run] by simp
  show "(v, beta_tp s) \<in> ooov\<beta> \<and> sequence s = low (get_pseq Temporal.Future (beta_tp s) pseq')"
    using mem btp seq by simp
qed

text \<open>Live clone of update_alpha_sats_updates_wf_fut@Until6080 (uses conjuncts 1/5 + the
  live ready clone).\<close>
lemma update_alpha_sats_updates_wf_fut_live:
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> v sats"
      and inv':  "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>'}"
      and dist': "distinct pseq'"
      and sub:   "ooov\<alpha> \<subseteq> ooov\<alpha>'"
  defines active'_def: "active' \<equiv> map (\<lambda>sat. pseq_fn_sat Temporal.Future sat pseq') (active sats)"
      and parked'_def: "parked' \<equiv> map (\<lambda>sat. pseq_fn_seq Temporal.Future sat pseq') (parked sats)"
  shows "\<forall>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Future parked' [] [] [] obs I))
               @ fst (snd (split_on_opt_time_active Temporal.Future active' [] [] [] obs I))).
           wf_Sat_fut proj I obs ooov\<alpha>' ooov\<beta> v s \<and> sat_endpoints_ok_fut I obs s"
proof -
  have aC1: "\<forall>s\<in>set (active sats). wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v s" using wf by (simp add: wf_Sats_fut_live_def)
  have aC6: "\<forall>s\<in>set (active sats). sat_endpoints_ok_fut I obs s" using wf by (simp add: wf_Sats_fut_live_def)
  have sats0wf: "\<forall>s\<in>set (active sats). wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v s \<and> sat_endpoints_ok_fut I obs s"
    using aC1 aC6 by blast
  have updated_wf: "\<forall>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Future active' [] [] [] obs I))). wf_Sat_fut proj I obs ooov\<alpha>' ooov\<beta> v s"
    unfolding active'_def
    using split_active_alpha_wf_fut[where proj=proj and v=v, OF wfobs inv' dist' sub sats0wf, of "[]" "[]" "[]"] by auto
  have updated_eok: "\<forall>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Future active' [] [] [] obs I))). sat_endpoints_ok_fut I obs s"
    unfolding active'_def
    using split_active_alpha_eok_fut[where proj=proj and v=v, OF wfobs inv' dist' sub sats0wf, of "[]" "[]" "[]"] by auto
  have ready': "\<forall>s\<in>set parked'. (v, beta_tp s) \<in> ooov\<beta> \<and> sequence s = low (get_pseq Temporal.Future (beta_tp s) pseq')"
    unfolding parked'_def by (rule update_alpha_parked'_ready_fut_live[OF wf inv' dist' sub])
  have unparked_wf: "\<forall>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Future parked' [] [] [] obs I))). wf_Sat_fut proj I obs ooov\<alpha>' ooov\<beta> v s"
    by (rule split_passive_new_wf_fut[where proj=proj and v=v, OF wfobs inv' dist' ready']) simp
  have unparked_eok: "\<forall>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Future parked' [] [] [] obs I))). sat_endpoints_ok_fut I obs s"
    by (rule split_passive_new_eok_fut) simp
  show ?thesis using updated_wf updated_eok unparked_wf unparked_eok by auto
qed

text \<open>Live port of update_alpha_union_cover_fut@Until6180: SEQ-completeness relativised to
  the m-restricted \<beta>-slot.  The dispatch condition is live-C8's own condition; on a live
  anchor \<open>j\<close> (\<open>m \<le> j\<close> comes with slot membership) the full-slot and restricted-slot SEQ
  memberships at anchor \<open>j\<close> agree, so the base's fires-argument (over the FULL slot, as
  active_beta_imp_fires_fut demands) goes through unchanged.\<close>
lemma update_alpha_union_cover_fut_live:
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> v sats"
      and inv':  "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>'}"
      and dist': "distinct pseq'"
      and sub:   "ooov\<alpha> \<subseteq> ooov\<alpha>'"
  defines active'_def: "active' \<equiv> map (\<lambda>sat. pseq_fn_sat Temporal.Future sat pseq') (active sats)"
      and parked'_def: "parked' \<equiv> map (\<lambda>sat. pseq_fn_seq Temporal.Future sat pseq') (parked sats)"
  shows "\<forall>j q. (v, q, j) \<in> SEQ_fut proj ooov\<alpha>' {(b, j'). (b, j') \<in> ooov\<beta> \<and> m \<le> j'} \<longrightarrow> tp_qualifies I obs q j \<longrightarrow>
           (\<exists>e \<in> set (fst (split_on_opt_time_active Temporal.Future active' [] [] [] obs I))
                 \<union> set (fst (snd (split_on_opt_time_passive Temporal.Future parked' [] [] [] obs I)))
                 \<union> set (fst (snd (split_on_opt_time_active Temporal.Future active' [] [] [] obs I))).
                lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
proof (intro allI impI)
  fix j q assume seqB: "(v, q, j) \<in> SEQ_fut proj ooov\<alpha>' {(b, j'). (b, j') \<in> ooov\<beta> \<and> m \<le> j'}"
    and ir: "tp_qualifies I obs q j"
  let ?B = "{(b, j'). (b, j') \<in> ooov\<beta> \<and> m \<le> j'}"
  let ?kept = "fst (split_on_opt_time_active Temporal.Future active' [] [] [] obs I)"
  let ?updated = "fst (snd (split_on_opt_time_active Temporal.Future active' [] [] [] obs I))"
  let ?unparked = "fst (snd (split_on_opt_time_passive Temporal.Future parked' [] [] [] obs I))"
  have bj: "(v, j) \<in> ooov\<beta>" and mj: "m \<le> j" using seqB by (auto simp: SEQ_fut_def)
  have seqfull: "(v, q, j) \<in> SEQ_fut proj ooov\<alpha>' ooov\<beta>" using seqB by (auto simp: SEQ_fut_def)
  have actj: "active_beta_fut proj ooov\<alpha>' ooov\<beta> I obs v j" using seqfull ir by (auto simp: active_beta_fut_def)
  have triv: "(v, j, j) \<in> SEQ_fut proj ooov\<alpha> ?B" using bj mj by (auto simp: SEQ_fut_def)
  from wf[unfolded wf_Sats_fut_live_def] have C5: "\<forall>i' j'. (v, i', j') \<in> SEQ_fut proj ooov\<alpha> ?B \<longrightarrow>
      (if \<exists>i''. (v, i'', j') \<in> SEQ_fut proj ooov\<alpha> ?B \<and> tp_qualifies I obs i'' j'
       then \<exists>s\<in>set (active sats). j' \<in> {lowest_tp s..highest_tp s}
       else \<exists>s\<in>set (parked sats). beta_tp s = j')" by blast
  show "\<exists>e \<in> set ?kept \<union> set ?unparked \<union> set ?updated. lowest_tp e \<le> j \<and> j \<le> highest_tp e"
  proof (cases "\<exists>i''. (v, i'', j) \<in> SEQ_fut proj ooov\<alpha> ?B \<and> tp_qualifies I obs i'' j")
    case True
    have "\<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}" using C5[rule_format, OF triv] True by simp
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
    have "\<exists>s\<in>set (parked sats). beta_tp s = j" using C5[rule_format, OF triv] False by simp
    then obtain s0 where s0: "s0 \<in> set (parked sats)" and bt: "beta_tp s0 = j" by blast
    let ?s0' = "pseq_fn_seq Temporal.Future s0 pseq'"
    have s0'in: "?s0' \<in> set parked'" using s0 by (simp add: parked'_def)
    have bt': "beta_tp ?s0' = j" using bt by (simp add: pseq_fn_seq_beta_tp)
    have C7: "\<forall>s\<in>set (parked sats). \<forall>k\<in>{sequence s ..< beta_tp s}. (proj v, k) \<in> ooov\<alpha>" using wf by (simp add: wf_Sats_fut_live_def)
    have run: "\<forall>k\<in>{sequence s0 ..< beta_tp s0}. (proj v, k) \<in> ooov\<alpha>" using C7 s0 by blast
    have ready: "sequence ?s0' = low (get_pseq Temporal.Future (beta_tp ?s0') pseq')"
      using pseq_fn_seq_ready_fut[where proj=proj and v=v, OF inv' dist' sub run] by (simp add: pseq_fn_seq_beta_tp)
    have actj': "active_beta_fut proj ooov\<alpha>' ooov\<beta> I obs v (beta_tp ?s0')" using actj bt' by simp
    from active_beta_imp_fires_fut[where proj=proj and v=v, OF inv' dist' ready actj' wfobs] obtain sat_val ov
      where fires: "compute_sat Temporal.Future (beta_tp ?s0') I obs [sequence ?s0' ..< Suc (beta_tp ?s0')] = (Inr sat_val, ov)" by blast
    have covin: "sat_val \<in> set ?unparked" by (rule split_passive_new_covers_fut[OF s0'in fires])
    have satreg: "lowest_tp sat_val = j \<and> highest_tp sat_val = j"
      using compute_sat_Inr_shape_fut[OF fires] bt' by simp
    show ?thesis using covin satreg by auto
  qed
qed

(* --------------------------------------------------------------------------------------
   THE HEART: live port of wf_Sats_update_alpha_sats_fut@Until8647.
   -------------------------------------------------------------------------------------- *)

text \<open>\<alpha>-path per-cell heart at the GC invariant: growing the \<alpha>-slot (full-pseq inventory at
  the grown slot) preserves \<open>wf_Sats_fut_live\<close>.  Conjuncts 1-7 and 9 are the base
  proof routed through the live helper clones; conjunct 8's slot is LITERALLY UNCHANGED
  (only the \<alpha>-side of SEQ_fut grows - the parked\<rightarrow>active qualification flip is handled
  exactly as in the base, with the fires-transfer at a live anchor); the fold-cover premise
  is re-established over the FULL \<beta>-slot from the live union cover (live anchors) + the
  dead-anchor cluster trick (C10-alive cells span every sub-frontier tp in their cluster
  range); conjuncts 10/11 track \<open>m \<le> highest_tp\<close> / \<open>m \<le> beta_tp\<close> through remap (geometry
  copied verbatim by pseq_fn_sat/pseq_fn_seq), activation (an activated cell is the point
  \<open>beta_tp s0 \<ge> m\<close>) and merge (fold-max of highest_tp).\<close>
lemma wf_Sats_fut_live_update_alpha_sats:
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> v sats"
      and inv':  "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>'}"
      and dist': "distinct pseq'"
      and sub:   "ooov\<alpha> \<subseteq> ooov\<alpha>'"
  shows "wf_Sats_fut_live m proj I obs ooov\<alpha>' ooov\<beta> v (fst (update_alpha_sats Temporal.Future sats pseq' obs I))"
proof -
  let ?B = "{(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j}"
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
  have p3: "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) ?stillparked"
    and p7: "\<forall>s\<in>set ?stillparked. \<forall>k\<in>{sequence s ..< beta_tp s}. (proj v, k) \<in> ooov\<alpha>'"
    and p8: "\<forall>s\<in>set ?stillparked. (v, beta_tp s) \<in> ooov\<beta>"
    using update_alpha_sats_parked_wf_fut_live[OF wf inv' dist' sub] unfolding parked'_def by blast+
  have kc1: "\<forall>s\<in>set ?kept. wf_Sat_fut proj I obs ooov\<alpha>' ooov\<beta> v s"
    and kc2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) ?kept"
    and kc4: "\<not> overlap ?kept Temporal.Future"
    and kc6: "\<forall>s\<in>set ?kept. sat_endpoints_ok_fut I obs s"
    using update_alpha_sats_kept_wf_fut_live[OF wfobs wf inv' dist' sub] unfolding active'_def by blast+
  have uwf: "\<forall>s\<in>set (?unparked @ ?updated). wf_Sat_fut proj I obs ooov\<alpha>' ooov\<beta> v s \<and> sat_endpoints_ok_fut I obs s"
    using update_alpha_sats_updates_wf_fut_live[OF wfobs wf inv' dist' sub] unfolding active'_def parked'_def by blast
  have src_sorted: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) active'"
    using wf unfolding active'_def by (simp add: sorted_map_pseq_fn_sat wf_Sats_fut_live_def)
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
    using kc1 uwf by (auto simp: wf_Sat_fut_unfold)
  have nopart: "\<forall>a\<in>set ?kept \<union> set (?unparked @ ?updated). \<forall>b\<in>set ?kept \<union> set (?unparked @ ?updated).
       highest_tp a < lowest_tp b \<or> highest_tp b < lowest_tp a
     \<or> (lowest_tp a \<le> lowest_tp b \<and> highest_tp b \<le> highest_tp a)
     \<or> (lowest_tp b \<le> lowest_tp a \<and> highest_tp a \<le> highest_tp b)"
    by (rule nopart_from_pieces[OF ku_reg src_sorted unp_pts wf_lh])
  have ucov: "\<forall>j q. (v, q, j) \<in> SEQ_fut proj ooov\<alpha>' ?B \<longrightarrow> tp_qualifies I obs q j \<longrightarrow>
       (\<exists>e\<in>set ?kept \<union> set ?unparked \<union> set ?updated. lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
    using update_alpha_union_cover_fut_live[OF wfobs wf inv' dist' sub] unfolding active'_def parked'_def by blast
  have hact: "\<forall>s\<in>set (active sats). m \<le> highest_tp s" using wf by (simp add: wf_Sats_fut_live_def)
  have bpark: "\<forall>s\<in>set (parked sats). m \<le> beta_tp s" using wf by (simp add: wf_Sats_fut_live_def)
  have active'_htp: "\<forall>s\<in>set active'. m \<le> highest_tp s"
  proof
    fix s assume "s \<in> set active'"
    then obtain a where a: "a \<in> set (active sats)" and s_eq: "s = pseq_fn_sat Temporal.Future a pseq'"
      unfolding active'_def by auto
    show "m \<le> highest_tp s" using hact a s_eq by (simp add: pseq_fn_sat_geom)
  qed
  have parked'_btp: "\<forall>s\<in>set parked'. m \<le> beta_tp s"
  proof
    fix s assume "s \<in> set parked'"
    then obtain s0 where s0: "s0 \<in> set (parked sats)" and s_eq: "s = pseq_fn_seq Temporal.Future s0 pseq'"
      unfolding parked'_def by auto
    show "m \<le> beta_tp s" using bpark s0 s_eq by (simp add: pseq_fn_seq_beta_tp)
  qed
  have ku_alive: "\<forall>s\<in>set ?kept \<union> set ?updated. m \<le> highest_tp s"
  proof
    fix s assume "s \<in> set ?kept \<union> set ?updated"
    then obtain a where a: "a \<in> set active'" and r: "lowest_tp s = lowest_tp a \<and> highest_tp s = highest_tp a"
      using ku_reg by blast
    show "m \<le> highest_tp s" using active'_htp a r by auto
  qed
  have unp_alive: "\<forall>s\<in>set ?unparked. m \<le> highest_tp s"
  proof
    fix s assume sin: "s \<in> set ?unparked"
    hence "s \<in> set [] \<or> (\<exists>p\<in>set parked'. \<exists>ov. compute_sat Temporal.Future (beta_tp p) I obs [sequence p ..< Suc (beta_tp p)] = (Inr s, ov))"
      unfolding split_passive_new_set_fut by blast
    then obtain p ov where pin: "p \<in> set parked'"
      and cs: "compute_sat Temporal.Future (beta_tp p) I obs [sequence p ..< Suc (beta_tp p)] = (Inr s, ov)" by auto
    have "highest_tp s = beta_tp p" using compute_sat_Inr_shape_fut[OF cs] by simp
    thus "m \<le> highest_tp s" using parked'_btp pin by auto
  qed
  have kept_alive: "\<forall>s\<in>set ?kept. m \<le> highest_tp s" using ku_alive by auto
  have upd_alive: "\<forall>x\<in>set (?unparked @ ?updated). m \<le> highest_tp x" using ku_alive unp_alive by auto
  have coverH: "\<And>Css'. cl_inv_fut proj I obs ooov\<alpha>' ooov\<beta> v Css' \<Longrightarrow> \<Union> (set Css') = set ?kept \<union> set (?unparked @ ?updated) \<Longrightarrow>
       (\<forall>S\<in>set Css'. \<forall>j q. Min (lowest_tp ` S) \<le> j \<longrightarrow> j \<le> Max (highest_tp ` S) \<longrightarrow> (v, q, j) \<in> SEQ_fut proj ooov\<alpha>' ooov\<beta>
           \<longrightarrow> tp_qualifies I obs q j \<longrightarrow> (\<exists>e\<in>S. lowest_tp e \<le> j \<and> j \<le> highest_tp e))"
  proof -
    fix Css' assume clinv: "cl_inv_fut proj I obs ooov\<alpha>' ooov\<beta> v Css'"
      and un: "\<Union> (set Css') = set ?kept \<union> set (?unparked @ ?updated)"
    have setU: "\<Union> (set Css') = set ?kept \<union> set ?unparked \<union> set ?updated" using un by auto
    have ucov': "\<forall>j q. (v, q, j) \<in> SEQ_fut proj ooov\<alpha>' ?B \<longrightarrow> tp_qualifies I obs q j
                \<longrightarrow> (\<exists>e\<in>\<Union> (set Css'). lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
      using ucov setU by simp
    have ucovP: "\<forall>j q. ((v, q, j) \<in> SEQ_fut proj ooov\<alpha>' ?B \<and> tp_qualifies I obs q j)
                \<longrightarrow> (\<exists>e\<in>\<Union> (set Css'). lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
      using ucov' by blast
    have perc: "\<forall>S\<in>set Css'. \<forall>j q. Min (lowest_tp ` S) \<le> j \<longrightarrow> j \<le> Max (highest_tp ` S)
           \<longrightarrow> ((v, q, j) \<in> SEQ_fut proj ooov\<alpha>' ?B \<and> tp_qualifies I obs q j)
           \<longrightarrow> (\<exists>e\<in>S. lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
      by (rule cover_per_cluster_from_union_gen_fut[where P = "\<lambda>q j. (v, q, j) \<in> SEQ_fut proj ooov\<alpha>' ?B \<and> tp_qualifies I obs q j", OF clinv ucovP])
    have all_alive: "\<forall>e\<in>\<Union> (set Css'). m \<le> highest_tp e"
      using kept_alive upd_alive un by auto
    show "\<forall>S\<in>set Css'. \<forall>j q. Min (lowest_tp ` S) \<le> j \<longrightarrow> j \<le> Max (highest_tp ` S) \<longrightarrow> (v, q, j) \<in> SEQ_fut proj ooov\<alpha>' ooov\<beta>
           \<longrightarrow> tp_qualifies I obs q j \<longrightarrow> (\<exists>e\<in>S. lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
    proof (intro ballI allI impI)
      fix S j q assume S: "S \<in> set Css'" and jlo: "Min (lowest_tp ` S) \<le> j" and jhi: "j \<le> Max (highest_tp ` S)"
        and seqj: "(v, q, j) \<in> SEQ_fut proj ooov\<alpha>' ooov\<beta>" and irq: "tp_qualifies I obs q j"
      show "\<exists>e\<in>S. lowest_tp e \<le> j \<and> j \<le> highest_tp e"
      proof (cases "m \<le> j")
        case True
        have bj: "(v, j) \<in> ooov\<beta>" using seqj by (auto simp: SEQ_fut_def)
        have seqB: "(v, q, j) \<in> SEQ_fut proj ooov\<alpha>' ?B" using seqj bj True by (auto simp: SEQ_fut_def)
        show ?thesis using perc S jlo jhi seqB irq by blast
      next
        case False
        have finS: "finite S" and neS: "S \<noteq> {}" using clinv S by (auto simp: cl_inv_fut_def)
        have aliveS: "\<forall>e\<in>S. m \<le> highest_tp e" using all_alive S by blast
        show ?thesis by (rule dead_tp_within_cluster_sat_fut_pos[OF finS neS aliveS jlo False])
      qed
    qed
  qed
  have a1: "\<forall>s\<in>set ?new_active. wf_Sat_fut proj I obs ooov\<alpha>' ooov\<beta> v s"
    and a2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) ?new_active"
    and a4: "\<not> overlap ?new_active Temporal.Future"
    and a6: "\<forall>s\<in>set ?new_active. sat_endpoints_ok_fut I obs s"
    using fold_preserves_active_wf_fut[where ooov\<alpha> = ooov\<alpha>', OF wfobs kc1 kc2 kc4 kc6 uwf nopart coverH] by blast+
  from wf[unfolded wf_Sats_fut_live_def] have C5in: "\<forall>i j. (v, i, j) \<in> SEQ_fut proj ooov\<alpha> ?B \<longrightarrow>
      (if \<exists>i'. (v, i', j) \<in> SEQ_fut proj ooov\<alpha> ?B \<and> tp_qualifies I obs i' j
       then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
       else \<exists>s\<in>set (parked sats). beta_tp s = j)" by blast
  have C5: "\<forall>i j. (v, i, j) \<in> SEQ_fut proj ooov\<alpha>' ?B \<longrightarrow>
      (if \<exists>i'. (v, i', j) \<in> SEQ_fut proj ooov\<alpha>' ?B \<and> tp_qualifies I obs i' j
       then \<exists>s\<in>set ?new_active. j \<in> {lowest_tp s..highest_tp s}
       else \<exists>s\<in>set ?stillparked. beta_tp s = j)"
  proof (intro allI impI)
    fix i j assume seq: "(v, i, j) \<in> SEQ_fut proj ooov\<alpha>' ?B"
    show "if \<exists>i'. (v, i', j) \<in> SEQ_fut proj ooov\<alpha>' ?B \<and> tp_qualifies I obs i' j
          then \<exists>s\<in>set ?new_active. j \<in> {lowest_tp s..highest_tp s}
          else \<exists>s\<in>set ?stillparked. beta_tp s = j"
    proof (cases "\<exists>i'. (v, i', j) \<in> SEQ_fut proj ooov\<alpha>' ?B \<and> tp_qualifies I obs i' j")
      case True
      then obtain i' where i': "(v, i', j) \<in> SEQ_fut proj ooov\<alpha>' ?B" "tp_qualifies I obs i' j" by blast
      from ucov i' obtain e where e: "e \<in> set ?kept \<union> set ?unparked \<union> set ?updated"
        and ej: "lowest_tp e \<le> j \<and> j \<le> highest_tp e" by blast
      have eku: "e \<in> set ?kept \<union> set (?unparked @ ?updated)" using e by auto
      have jset: "j \<in> {lowest_tp e .. highest_tp e}" using ej by simp
      from apply_updates_list_covers_fut[OF eku jset]
      obtain e' where "e' \<in> set (foldl (\<lambda>A x. fst (insert_into_active_inner Temporal.Future A x False)) ?kept (?unparked @ ?updated))"
        and "j \<in> {lowest_tp e' .. highest_tp e'}" by blast
      hence "\<exists>s\<in>set ?new_active. j \<in> {lowest_tp s..highest_tp s}" using nae by auto
      thus ?thesis using True by simp
    next
      case False
      have bj: "(v, j) \<in> ooov\<beta>" and mj: "m \<le> j" using seq by (auto simp: SEQ_fut_def)
      have triv: "(v, j, j) \<in> SEQ_fut proj ooov\<alpha> ?B" using bj mj by (auto simp: SEQ_fut_def)
      have noi: "\<not> (\<exists>i'. (v, i', j) \<in> SEQ_fut proj ooov\<alpha> ?B \<and> tp_qualifies I obs i' j)"
      proof
        assume "\<exists>i'. (v, i', j) \<in> SEQ_fut proj ooov\<alpha> ?B \<and> tp_qualifies I obs i' j"
        then obtain i' where "(v, i', j) \<in> SEQ_fut proj ooov\<alpha> ?B" and "tp_qualifies I obs i' j" by blast
        hence "(v, i', j) \<in> SEQ_fut proj ooov\<alpha>' ?B \<and> tp_qualifies I obs i' j"
          using SEQ_fut_mono_alpha[OF sub] by blast
        thus False using False by blast
      qed
      have "\<exists>s\<in>set (parked sats). beta_tp s = j" using C5in[rule_format, OF triv] noi by simp
      then obtain s0 where s0: "s0 \<in> set (parked sats)" and bt: "beta_tp s0 = j" by blast
      let ?s0' = "pseq_fn_seq Temporal.Future s0 pseq'"
      have s0'in: "?s0' \<in> set parked'" using s0 by (simp add: parked'_def)
      have bt': "beta_tp ?s0' = j" using bt by (simp add: pseq_fn_seq_beta_tp)
      have bj': "(v, beta_tp ?s0') \<in> ooov\<beta>" using bt' bj by simp
      have ready: "sequence ?s0' = low (get_pseq Temporal.Future (beta_tp ?s0') pseq')"
        using update_alpha_parked'_ready_fut_live[OF wf inv' dist' sub] s0'in unfolding parked'_def by blast
      have notfire: "\<not> (\<exists>sat_val ov. compute_sat Temporal.Future (beta_tp ?s0') I obs [sequence ?s0' ..< Suc (beta_tp ?s0')] = (Inr sat_val, ov))"
      proof
        assume "\<exists>sat_val ov. compute_sat Temporal.Future (beta_tp ?s0') I obs [sequence ?s0' ..< Suc (beta_tp ?s0')] = (Inr sat_val, ov)"
        then obtain sat_val ov where csInr: "compute_sat Temporal.Future (beta_tp ?s0') I obs [sequence ?s0' ..< Suc (beta_tp ?s0')] = (Inr sat_val, ov)" by blast
        have "active_beta_fut proj ooov\<alpha>' ooov\<beta> I obs v (beta_tp ?s0')"
          by (rule fires_imp_active_fut[where proj = proj and v = v, OF inv' bj' ready csInr])
        then obtain k where kseq: "(v, k, beta_tp ?s0') \<in> SEQ_fut proj ooov\<alpha>' ooov\<beta>"
          and kq: "tp_qualifies I obs k (beta_tp ?s0')" by (auto simp: active_beta_fut_def)
        have "(v, k, j) \<in> SEQ_fut proj ooov\<alpha>' ?B"
          using kseq bt' bj mj by (auto simp: SEQ_fut_def)
        thus False using False kq bt' by blast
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
    using wf by (simp add: wf_Sats_fut_live_def)
  have active'_ho_htp: "\<forall>s\<in>set active'. highest_out s \<le> highest_tp s"
    using wf unfolding active'_def by (auto simp: wf_Sats_fut_live_def wf_Sat_fut_def wf_Sat_pre_def pseq_fn_sat_def)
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
    have aho: "highest_out a \<le> highest_tp a" using active'_ho_htp a by blast
    have "highest_tp s = highest_tp a \<and> highest_out a \<le> highest_out s"
      using seq aho by (auto simp: update_sat_def Let_def split: if_splits prod.split Ranges.split)
    thus "\<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> ooov\<alpha>'" using a active'_live by force
  qed
  have unp_live: "\<forall>s\<in>set ?unparked. \<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> ooov\<alpha>'"
  proof
    fix s assume sin: "s \<in> set ?unparked"
    have wfs: "wf_Sat_fut proj I obs ooov\<alpha>' ooov\<beta> v s" using uwf sin by auto
    have pt: "lowest_tp s = highest_tp s" using unp_pts sin by auto
    have reach: "{lowest_out s..highest_out s} = {q. \<exists>j. (v,q,j) \<in> SEQ_fut proj ooov\<alpha>' ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s \<and> tp_qualifies I obs q j}"
      using wfs by (simp add: wf_Sat_fut_def)
    have lohi: "lowest_out s \<le> highest_out s" using wfs by (simp add: wf_Sat_fut_def wf_Sat_pre_def)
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
  have a10: "\<forall>s\<in>set ?new_active. m \<le> highest_tp s"
    by (rule apply_updates_list_htp_bound_fut[OF kept_alive upd_alive])
  have p11: "\<forall>s\<in>set ?stillparked. m \<le> beta_tp s"
  proof
    fix s assume "s \<in> set ?stillparked"
    hence "beta_tp s \<in> set (map beta_tp ?stillparked)" by simp
    hence "beta_tp s \<in> beta_tp ` set parked'"
      unfolding split_passive_old_beta_fut by auto
    thus "m \<le> beta_tp s" using parked'_btp by auto
  qed
  show ?thesis unfolding result_eq
    by (simp only: wf_Sats_fut_live_def Sats.sel)
       (intro conjI; (rule a1 | rule a2 | rule p3 | rule a4 | rule a6 | rule p7 | rule p8 | rule C5 | rule a9 | rule a10 | rule p11))
qed

text \<open>Insert-form corollary for drop-in use at the operator level (\<open>ooov\<alpha>' :=
  insert (proj v, i) ooov\<alpha>\<close>, \<open>pseq'\<close> the inventory of the grown slot).  The frontier
  hypothesis \<open>mi: m \<le> i\<close> is carried for interface compatibility with the roadmap's \<alpha>-path
  signature but is VACUOUS: the live invariant restricts only \<beta>-anchors by the frontier,
  never the \<alpha>-slot, so \<alpha>-growth below \<open>m\<close> is harmless.\<close>
corollary wf_Sats_fut_live_update_alpha_sats_insert:
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> v sats"
      and inv':  "set pseq' = {k. (proj v, k) \<in> insert (proj v, i) ooov\<alpha>}"
      and dist': "distinct pseq'"
      and mi:    "m \<le> i"
  shows "wf_Sats_fut_live m proj I obs (insert (proj v, i) ooov\<alpha>) ooov\<beta> v
           (fst (update_alpha_sats Temporal.Future sats pseq' obs I))"
  by (rule wf_Sats_fut_live_update_alpha_sats[OF wfobs wf inv' dist' subset_insertI])

(* ======================================================================================
   Operator-level \<alpha>-insert trio at the GC invariant (wf_untili_gc) - DRAFT for UntilGC.thy.

   Ports of Until.thy: wf_untili_insert_alpha @8843, insert_alpha_seqmax_fut @11952,
   insert_alpha_out_fut @9465, at the frontier-relativised invariant wf_untili_gc
   (UntilGC.thy:109).

   ASSUMED (sibling drafter, referenced but NOT defined here):

     lemma wf_Sats_fut_live_update_alpha_sats:
       assumes wfobs: "wf_obs_seq obs"
           and wf:    "wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> v sats"
           and inv':  "set pseq' = {k. (proj v, k) \<in> insert (proj v, i) ooov\<alpha>}"
           and dist': "distinct pseq'"
           and mi:    "m \<le> i"
       shows "wf_Sats_fut_live m proj I obs (insert (proj v, i) ooov\<alpha>) ooov\<beta> v
                (fst (update_alpha_sats Temporal.Future sats pseq' obs I))"

   (If the sibling kept the base's abstract ooov\<alpha>' + sub form, every call site below
    changes by inserting `subset_insertI` before `mi` in the OF-list - see the report.)

   NOTE ON HYPOTHESES (deviation from the brief): ALL THREE trio members carry
   sm: sats_maximal_fut proj ooov\<alpha> sats_seqs.  The ghost bridge for update_alpha_sats
   needs seq-maximality on the STRADDLING active cells (lowest_tp < m): without it the
   truncated pseq and the ghost full-slot pseq can walk to different run bottoms below
   the frontier.  sm is threaded through the whole ooomon proof, so it is available at
   every prospective call site.

   Dependency order inside this file:
     wf_Sats_fut_live_offkey_alpha                                   (design point D)
     pseq_fn_sat_fut_bridge / pseq_fn_seq_fut_bridge
       \<rightarrow> update_alpha_sats_gc_bridge                                 (design point B)
     gc_alpha_pseq_retention                                         (design point C)
     sats_maximal_fut_cell, wf_untili_gc_cell_live_at                (extraction glue)
     insert_alpha_cell_bridge                                        (per-cell packaged bridge)
     update_alpha_parked'_ready_fut_live
     update_alpha_sats_kept_wf_fut_live
     update_alpha_sats_updates_wf_fut_live                           (live copies of the
     update_alpha_sats_seqmax_fut_live                                full-wf leaves)
     update_alpha_sats_out_fut_live                                  (THE live out heart)
     wf_untili_gc_insert_alpha
     insert_alpha_gc_seqmax_fut
     insert_alpha_gc_out_fut
   ====================================================================================== *)

text \<open>\<alpha>-side analogue of \<open>wf_Sats_fut_live_offkey\<close>: a fresh \<alpha> under a DIFFERENT
  \<alpha>-key leaves a cell's live-wf untouched.  All \<open>ooov\<alpha>\<close> occurrences in the live invariant go
  through key \<open>proj v'\<close> (\<open>wf_Sats_fut_live_cong\<close>), and \<open>proj v' \<noteq> a\<close> makes the insert
  invisible there.  Explicit-where idiom copied from the proven \<open>wf_Sats_fut_live_offkey\<close>.\<close>
lemma wf_Sats_fut_live_offkey_alpha:
  assumes ne: "proj v' \<noteq> a"
      and wf: "wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> v' sats"
  shows "wf_Sats_fut_live m proj I obs (insert (a, i) ooov\<alpha>) ooov\<beta> v' sats"
proof -
  have a: "\<forall>j. ((proj v', j) \<in> insert (a, i) ooov\<alpha>) = ((proj v', j) \<in> ooov\<alpha>)" using ne by auto
  have b: "\<forall>j. ((v', j) \<in> ooov\<beta>) = ((v', j) \<in> ooov\<beta>)" by simp
  show ?thesis
    using wf wf_Sats_fut_live_cong[where proj=proj and v=v' and m=m and I=I and obs=obs
        and ooov\<alpha>'="insert (a, i) ooov\<alpha>" and ooov\<alpha>=ooov\<alpha>
        and ooov\<beta>'=ooov\<beta> and ooov\<beta>=ooov\<beta> and sats=sats, OF a b]
    by simp
qed

text \<open>Per-cell bridge, active leg: the remap of an active Sat is insensitive to swapping the
  m-retained list for the full-slot list, provided the cell either sits at/above the frontier
  (walk agreement, \<open>get_pseq_fut_pos_agree_set\<close>) or is a straddler whose stored seq is already
  the true run bottom of the FULL list (double min-absorption via \<open>pseq_fn_sat_fut_fix\<close>).\<close>
lemma pseq_fn_sat_fut_bridge:
  fixes psT psF :: "nat list" and m :: nat
  assumes dT: "distinct psT" and dF: "distinct psF"
      and sT: "set psT = {j. j \<in> set psF \<and> (m \<le> j \<or> (\<forall>k. j < k \<and> k < m \<longrightarrow> k \<in> set psF))}"
      and side: "m \<le> lowest_tp sat \<or> (seq sat \<le> lowest_tp sat \<and> (seq sat = 0 \<or> seq sat - 1 \<notin> set psF))"
  shows "pseq_fn_sat Temporal.Future sat psT = pseq_fn_sat Temporal.Future sat psF"
proof (cases "m \<le> lowest_tp sat")
  case True
  have "get_pseq Temporal.Future (lowest_tp sat) psT = get_pseq Temporal.Future (lowest_tp sat) psF"
    by (rule get_pseq_fut_pos_agree_set[OF dT dF sT True])
  thus ?thesis by (simp add: pseq_fn_sat_def Let_def)
next
  case False
  have sf: "seq sat \<le> lowest_tp sat" and mxF: "seq sat = 0 \<or> seq sat - 1 \<notin> set psF"
    using side False by auto
  have TsubF: "set psT \<subseteq> set psF" using sT by auto
  have mxT: "seq sat = 0 \<or> seq sat - 1 \<notin> set psT" using mxF TsubF by auto
  show ?thesis
    using pseq_fn_sat_fut_fix[OF sf mxT] pseq_fn_sat_fut_fix[OF sf mxF] by simp
qed

text \<open>Per-cell bridge, parked leg: parked cells anchor at \<open>beta_tp \<ge> m\<close> (live C11), so the walk
  agreement applies unconditionally.\<close>
lemma pseq_fn_seq_fut_bridge:
  fixes psT psF :: "nat list" and m :: nat
  assumes dT: "distinct psT" and dF: "distinct psF"
      and sT: "set psT = {j. j \<in> set psF \<and> (m \<le> j \<or> (\<forall>k. j < k \<and> k < m \<longrightarrow> k \<in> set psF))}"
      and mb: "m \<le> beta_tp sv"
  shows "pseq_fn_seq Temporal.Future sv psT = pseq_fn_seq Temporal.Future sv psF"
  using get_pseq_fut_pos_agree_set[OF dT dF sT mb]
  by (simp add: pseq_fn_seq_def Let_def)

text \<open>THE \<alpha> GHOST BRIDGE (design point B, the \<alpha> analogue of \<open>gc_pseq_bridge\<close>):
  \<open>update_alpha_sats\<close> consumes its pseq argument ONLY through the \<open>pseq_fn_sat\<close>/\<open>pseq_fn_seq\<close>
  remaps of the cell's active/parked lists (Temporal.thy:468-474 - \<open>update_sats_time\<close> takes no
  pseq), so the state-level bridge reduces to the two pointwise legs above.\<close>
lemma update_alpha_sats_gc_bridge:
  fixes psT psF :: "nat list" and m :: nat
  assumes dT: "distinct psT" and dF: "distinct psF"
      and sT: "set psT = {j. j \<in> set psF \<and> (m \<le> j \<or> (\<forall>k. j < k \<and> k < m \<longrightarrow> k \<in> set psF))}"
      and park: "\<forall>s\<in>set (parked sats). m \<le> beta_tp s"
      and act:  "\<forall>s\<in>set (active sats). m \<le> lowest_tp s \<or> (seq s \<le> lowest_tp s \<and> (seq s = 0 \<or> seq s - 1 \<notin> set psF))"
  shows "update_alpha_sats Temporal.Future sats psT obs I = update_alpha_sats Temporal.Future sats psF obs I"
proof -
  have peq: "map (\<lambda>sat. pseq_fn_seq Temporal.Future sat psT) (parked sats)
           = map (\<lambda>sat. pseq_fn_seq Temporal.Future sat psF) (parked sats)"
  proof (rule map_cong[OF refl])
    fix s assume "s \<in> set (parked sats)"
    thus "pseq_fn_seq Temporal.Future s psT = pseq_fn_seq Temporal.Future s psF"
      by (intro pseq_fn_seq_fut_bridge[OF dT dF sT]) (rule park[rule_format])
  qed
  have aeq: "map (\<lambda>sat. pseq_fn_sat Temporal.Future sat psT) (active sats)
           = map (\<lambda>sat. pseq_fn_sat Temporal.Future sat psF) (active sats)"
  proof (rule map_cong[OF refl])
    fix s assume "s \<in> set (active sats)"
    thus "pseq_fn_sat Temporal.Future s psT = pseq_fn_sat Temporal.Future s psF"
      by (intro pseq_fn_sat_fut_bridge[OF dT dF sT]) (rule act[rule_format])
  qed
  show ?thesis by (simp add: update_alpha_sats_def Let_def peq aeq)
qed

text \<open>Retention algebra after growing both lists by the fresh \<alpha> at \<open>i \<ge> m\<close> (design point C):
  the grown truncated list is exactly the m-retained subset of the grown ghost list.\<close>
lemma gc_alpha_pseq_retention:
  fixes psT psF :: "nat list" and m :: nat
  assumes rT: "set psT = {j. (a, j) \<in> A \<and> (m \<le> j \<or> (\<forall>k. j < k \<and> k < m \<longrightarrow> (a, k) \<in> A))}"
      and sF: "set psF = {j. (a, j) \<in> A}"
      and mi: "m \<le> i"
  shows "set (List.insert i psT)
       = {j. j \<in> set (List.insert i psF) \<and> (m \<le> j \<or> (\<forall>k. j < k \<and> k < m \<longrightarrow> k \<in> set (List.insert i psF)))}"
proof -
  have sF': "set (List.insert i psF) = {j. (a, j) \<in> insert (a, i) A}" using sF by auto
  have "{j. j \<in> set (List.insert i psF) \<and> (m \<le> j \<or> (\<forall>k. j < k \<and> k < m \<longrightarrow> k \<in> set (List.insert i psF)))}
      = {j. (a, j) \<in> insert (a, i) A \<and> (m \<le> j \<or> (\<forall>k. j < k \<and> k < m \<longrightarrow> (a, k) \<in> insert (a, i) A))}"
    unfolding sF' by auto
  also have "\<dots> = insert i {j. (a, j) \<in> A \<and> (m \<le> j \<or> (\<forall>k. j < k \<and> k < m \<longrightarrow> (a, k) \<in> A))}"
    by (rule pos_retained_insert_ge[OF mi])
  also have "\<dots> = insert i (set psT)" using rT by simp
  also have "\<dots> = set (List.insert i psT)" by simp
  finally show ?thesis by simp
qed

text \<open>Maximality of the operator's pre-cell (default \<open>Sats [] []\<close> is vacuously maximal).\<close>
lemma sats_maximal_fut_cell:
  assumes sm: "sats_maximal_fut proj ooov\<alpha> sats_seqs"
      and spv: "sats_seqs a = Some (inner_map, pseq0)"
  shows "active_seq_maximal_fut proj ooov\<alpha> w (case inner_map w of None \<Rightarrow> Sats [] [] | Some x \<Rightarrow> x)
       \<and> parked_seq_maximal_fut proj ooov\<alpha> w (case inner_map w of None \<Rightarrow> Sats [] [] | Some x \<Rightarrow> x)"
proof (cases "inner_map w")
  case None thus ?thesis by (simp add: active_seq_maximal_fut_def parked_seq_maximal_fut_def)
next
  case (Some s) thus ?thesis using sm spv by (auto simp: sats_maximal_fut_def)
qed

text \<open>Lookup-shaped form of \<open>wf_untili_gc_cell_live\<close> for the \<alpha>-insert's cells
  (\<beta>-key \<open>w\<close> under \<alpha>-key \<open>proj w\<close> whose sats_seqs entry is known).\<close>
lemma wf_untili_gc_cell_live_at:
  assumes wf: "wf_untili_gc m wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
      and spw: "sats_seqs (proj w) = Some (inner_map, pseq0)"
  shows "wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> w (case inner_map w of None \<Rightarrow> Sats [] [] | Some x \<Rightarrow> x)"
proof -
  have "wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> w
          (case sats_seqs (proj w) of
             Some (inner, _) \<Rightarrow> (case inner w of Some s \<Rightarrow> s | None \<Rightarrow> Sats [] [])
           | None \<Rightarrow> Sats [] [])"
    by (rule wf_untili_gc_cell_live[OF wf])
  thus ?thesis using spw by (simp split: option.splits)
qed

text \<open>Per-cell packaged bridge for the \<alpha>-insert (shared by all three trio members): the
  operator's remap of the cell of \<beta>-key \<open>w\<close> at the GROWN TRUNCATED pseq equals the remap at the
  GROWN GHOST full-slot list.  Straddler side conditions from sm (see file header note).\<close>
lemma insert_alpha_cell_bridge:
  fixes psF :: "nat list"
  assumes wf:  "wf_untili_gc m wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
      and sm:  "sats_maximal_fut proj ooov\<alpha> sats_seqs"
      and spv: "sats_seqs v = Some (inner_map, pseq0)"
      and pw:  "v = proj w"
      and dF:  "distinct psF" and sF: "set psF = {j. (v, j) \<in> ooov\<alpha>}"
      and mi:  "m \<le> i"
  shows "update_alpha_sats Temporal.Future (case inner_map w of None \<Rightarrow> Sats [] [] | Some x \<Rightarrow> x) (List.insert i pseq0) obs I
       = update_alpha_sats Temporal.Future (case inner_map w of None \<Rightarrow> Sats [] [] | Some x \<Rightarrow> x) (List.insert i psF) obs I"
proof -
  define sw where "sw = (case inner_map w of None \<Rightarrow> Sats [] [] | Some x \<Rightarrow> x)"
  have spw: "sats_seqs (proj w) = Some (inner_map, pseq0)" using spv pw by simp
  have wfsw: "wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> w sw"
    unfolding sw_def by (rule wf_untili_gc_cell_live_at[OF wf spw])
  have dst0: "distinct pseq0"
    using wf_untili_gc_pseq_facts(1)[OF wf, of v] spv by simp
  have ret0: "set pseq0 = {j. (v, j) \<in> ooov\<alpha> \<and> (m \<le> j \<or> (\<forall>k. j < k \<and> k < m \<longrightarrow> (v, k) \<in> ooov\<alpha>))}"
    using wf_untili_gc_pseq_facts(2)[OF wf, of v] spv by simp
  have dT': "distinct (List.insert i pseq0)" using dst0 by simp
  have dF': "distinct (List.insert i psF)" using dF by simp
  have sT': "set (List.insert i pseq0)
           = {j. j \<in> set (List.insert i psF) \<and> (m \<le> j \<or> (\<forall>k. j < k \<and> k < m \<longrightarrow> k \<in> set (List.insert i psF)))}"
    by (rule gc_alpha_pseq_retention[OF ret0 sF mi])
  have park: "\<forall>s\<in>set (parked sw). m \<le> beta_tp s"
    using wfsw by (simp add: wf_Sats_fut_live_def)
  have amax: "\<forall>s\<in>set (active sw). seq s = 0 \<or> (proj w, seq s - 1) \<notin> ooov\<alpha>"
    using sats_maximal_fut_cell[OF sm spv, of w]
    by (simp add: sw_def active_seq_maximal_fut_def)
  have act: "\<forall>s\<in>set (active sw). m \<le> lowest_tp s \<or> (seq s \<le> lowest_tp s \<and> (seq s = 0 \<or> seq s - 1 \<notin> set (List.insert i psF)))"
  proof
    fix s assume sin: "s \<in> set (active sw)"
    have wfS: "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> w s"
      using wfsw sin by (auto simp: wf_Sats_fut_live_def)
    have s1: "seq s \<le> lowest_out s" and s2: "lowest_out s \<le> lowest_tp s"
      using wfS by (auto simp: wf_Sat_fut_def wf_Sat_pre_def)
    have sf: "seq s \<le> lowest_tp s" using s1 s2 by linarith
    show "m \<le> lowest_tp s \<or> (seq s \<le> lowest_tp s \<and> (seq s = 0 \<or> seq s - 1 \<notin> set (List.insert i psF)))"
    proof (cases "m \<le> lowest_tp s")
      case True thus ?thesis by simp
    next
      case False
      hence ltm: "lowest_tp s < m" by simp
      show ?thesis
      proof (cases "seq s = 0")
        case True thus ?thesis using sf by simp
      next
        case sne: False
        have notA: "(v, seq s - 1) \<notin> ooov\<alpha>" using amax sin sne pw by auto
        have "seq s < i" using sf ltm mi by linarith
        hence nei: "seq s - 1 \<noteq> i" by simp
        have "set (List.insert i psF) = insert i {j. (v, j) \<in> ooov\<alpha>}" using sF by auto
        hence "seq s - 1 \<notin> set (List.insert i psF)" using notA nei by auto
        thus ?thesis using sf by simp
      qed
    qed
  qed
  show ?thesis
    unfolding sw_def[symmetric]
    by (rule update_alpha_sats_gc_bridge[OF dT' dF' sT' park act])
qed

(* ===== live copies of the full-wf update_alpha_sats leaves (they only ever extract
   per-sat conjuncts C1/C2/C4/eok/C7/C8-park\<beta>, all of which wf_Sats_fut_live shares) ===== *)

text \<open>Live copy of \<open>update_alpha_parked'_ready_fut\<close> (Until.thy:6056): uses only the
  parked \<beta>-membership and parked-run conjuncts, shared verbatim by the live invariant.\<close>
(* duplicate of the heart-wave copy: update_alpha_parked'_ready_fut_live *)

text \<open>Live copy of \<open>update_alpha_sats_kept_wf_fut\<close> (Until.thy:5944): per-sat
  extractions only; the underlying split-lemmas take per-sat hypotheses.\<close>
(* duplicate of the heart-wave copy: update_alpha_sats_kept_wf_fut_live *)

text \<open>Live copy of \<open>update_alpha_sats_updates_wf_fut\<close> (Until.thy:6080).\<close>
(* duplicate of the heart-wave copy: update_alpha_sats_updates_wf_fut_live *)

text \<open>Live copy of \<open>update_alpha_sats_seqmax_fut\<close> (Until.thy:11920): per-sat run
  facts + the live parked'-readiness; the maximality of the RESULT is recomputed from the full
  pseq' knowledge (\<open>get_pseq_run_maximal_fut\<close>), no input maximality needed.\<close>
lemma update_alpha_sats_seqmax_fut_live:
  assumes wf:    "wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> v sats"
      and inv':  "set pseq' = {j. (proj v, j) \<in> ooov\<alpha>'}"
      and dist': "distinct pseq'"
      and sub:   "ooov\<alpha> \<subseteq> ooov\<alpha>'"
  shows "active_seq_maximal_fut proj ooov\<alpha>' v (fst (update_alpha_sats Temporal.Future sats pseq' obs' I))
       \<and> parked_seq_maximal_fut proj ooov\<alpha>' v (fst (update_alpha_sats Temporal.Future sats pseq' obs' I))"
proof -
  define active' where "active' = map (\<lambda>sat. pseq_fn_sat Temporal.Future sat pseq') (active sats)"
  define parked' where "parked' = map (\<lambda>sat. pseq_fn_seq Temporal.Future sat pseq') (parked sats)"
  have aM': "\<forall>s\<in>set active'. seq s = 0 \<or> (proj v, seq s - 1) \<notin> ooov\<alpha>'"
    unfolding active'_def
  proof
    fix s assume "s \<in> set (map (\<lambda>sat. pseq_fn_sat Temporal.Future sat pseq') (active sats))"
    then obtain s0 where s0: "s0 \<in> set (active sats)" and seqs: "s = pseq_fn_sat Temporal.Future s0 pseq'" by auto
    have wfs0: "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v s0" using wf s0 by (auto simp: wf_Sats_fut_live_def)
    have pre: "wf_Sat_pre Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v s0" using wfs0 by (simp add: wf_Sat_fut_def)
    have run: "\<forall>k\<in>{seq s0 ..< lowest_tp s0}. (proj v, k) \<in> ooov\<alpha>" using pre by (simp add: wf_Sat_pre_Future_unfold)
    show "seq s = 0 \<or> (proj v, seq s - 1) \<notin> ooov\<alpha>'"
      using seqs pseq_fn_sat_seqmax_fut[where proj=proj and v=v, OF inv' dist' sub run] by simp
  qed
  have seqr': "\<forall>s\<in>set parked'. sequence s = low (get_pseq Temporal.Future (beta_tp s) pseq')"
    unfolding parked'_def using update_alpha_parked'_ready_fut_live[OF wf inv' dist' sub] by auto
  have res: "fst (update_alpha_sats Temporal.Future sats pseq' obs' I) = fst (update_sats_time Temporal.Future (Sats active' parked') obs' I)"
    unfolding active'_def parked'_def by (simp add: update_alpha_sats_def Let_def)
  show ?thesis unfolding res
  proof (rule update_sats_time_seqmax_ready_fut[where ooov\<alpha>=ooov\<alpha>' and v=v and proj=proj and pseq'=pseq', OF _ _ inv' dist'])
    show "\<forall>s\<in>set (active (Sats active' parked')). seq s = 0 \<or> (proj v, seq s - 1) \<notin> ooov\<alpha>'" using aM' by simp
    show "\<forall>s\<in>set (parked (Sats active' parked')). sequence s = low (get_pseq Temporal.Future (beta_tp s) pseq')" using seqr' by simp
  qed
qed

(* ===== THE live out heart (design point E) ===== *)

text \<open>Cell-level output equation for the \<alpha>-remap at the LIVE invariant.  Port of
  \<open>update_alpha_out_fut\<close> (Until.thy:9369) with \<open>wf_Sats_fut \<rightarrow> wf_Sats_fut_live m\<close>
  on BOTH input and result (the result live-wf is a hypothesis, discharged by the sibling heart
  at the call sites) plus the watermark hypothesis \<open>novel\<close>: any NOVEL SEQ-witness (present at the
  grown slot but not the old one) sits at/above the frontier.

  Proof architecture (replaces the base's full-knowledge newR/oldR reach equalities):
    E \<subseteq> H_res (structural, \<open>update_sats_time_out_sound_fut\<close>) \<subseteq> newReach (result per-sat hulls);
    E \<inter> H_in = {} (structural filter, \<open>update_sats_time_out_disj_fut\<close> + \<open>pseq_fn_sat_out\<close>);
    old witnesses of emitted points are killed by a three-way anchor split:
      anchor \<ge> m           \<rightarrow> input live-C8 + input full hull-eq \<Rightarrow> q \<in> H_in, contradiction;
      emitted q < m, its H_res-hull witness NOVEL  \<rightarrow> \<open>novel\<close> \<Rightarrow> m \<le> q, contradiction;
      emitted q < m, hull witness OLD  \<rightarrow> the witness anchor is provably inside an INPUT cell's
        tp-region (unparked cells are POINTS at parked beta_tps \<ge> m via
        \<open>split_passive_new_set_fut\<close> + \<open>compute_sat_Inr_shape_fut\<close>; updated cells inherit their
        input region via \<open>split_active_set_fut\<close> + \<open>update_sat_geom\<close>) \<Rightarrow> the INPUT cell's full
        hull equation catches q \<Rightarrow> q \<in> H_in, contradiction;
    completeness: novel q is \<ge> m (novel) \<Rightarrow> live anchor \<Rightarrow> result live-C8 + result hull-eq put
      q \<in> H_res; q \<notin> H_in (input hulls \<subseteq> oldReach); the base's aul_sub/kept_sub/unp_out/upd_sub
      decomposition places q in the emitted accumulator, and the filter passes.\<close>
lemma update_alpha_sats_out_fut_live:
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> v sats"
      and inv':  "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>'}"
      and dist': "distinct pseq'"
      and sub:   "ooov\<alpha> \<subseteq> ooov\<alpha>'"
      and novel: "\<And>q j. (v, q, j) \<in> SEQ_fut proj ooov\<alpha>' ooov\<beta> \<Longrightarrow> tp_qualifies I obs q j
                    \<Longrightarrow> (v, q, j) \<notin> SEQ_fut proj ooov\<alpha> ooov\<beta> \<Longrightarrow> m \<le> q"
      and wfres: "wf_Sats_fut_live m proj I obs ooov\<alpha>' ooov\<beta> v (fst (update_alpha_sats Temporal.Future sats pseq' obs I))"
  shows "set (snd (update_alpha_sats Temporal.Future sats pseq' obs I))
       = {q. \<exists>j. (v, q, j) \<in> SEQ_fut proj ooov\<alpha>' ooov\<beta> \<and> tp_qualifies I obs q j}
         - {q. \<exists>j. (v, q, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs q j}"
  (is "?E = ?new - ?old")
proof -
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
  have wfa: "\<forall>s\<in>set (active sats). wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v s"
    using wf by (simp add: wf_Sats_fut_live_def)
  have bpark: "\<forall>s\<in>set (parked sats). m \<le> beta_tp s" using wf by (simp add: wf_Sats_fut_live_def)
  have c8in: "\<forall>q j. (v, q, j) \<in> SEQ_fut proj ooov\<alpha> {(b, jj). (b, jj) \<in> ooov\<beta> \<and> m \<le> jj} \<longrightarrow>
        (if \<exists>q'. (v, q', j) \<in> SEQ_fut proj ooov\<alpha> {(b, jj). (b, jj) \<in> ooov\<beta> \<and> m \<le> jj} \<and> tp_qualifies I obs q' j
         then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
         else \<exists>s\<in>set (parked sats). beta_tp s = j)"
    using wf[unfolded wf_Sats_fut_live_def] by blast
  have oldsound: "?Hin \<subseteq> ?old"
  proof
    fix q assume "q \<in> ?Hin"
    then obtain s where sa0: "s \<in> set (active sats)" and qs: "q \<in> {lowest_out s..highest_out s}" by blast
    have "{lowest_out s..highest_out s} =
          {q. \<exists>j. (v, q, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s
                  \<and> tp_qualifies I obs q j}"
      using wfa sa0 by (auto simp: wf_Sat_fut_def)
    thus "q \<in> ?old" using qs by auto
  qed
  have oldcov: "\<And>q j'. (v, q, j') \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<Longrightarrow> tp_qualifies I obs q j' \<Longrightarrow> m \<le> j' \<Longrightarrow> q \<in> ?Hin"
  proof -
    fix q j' assume s: "(v, q, j') \<in> SEQ_fut proj ooov\<alpha> ooov\<beta>" and t: "tp_qualifies I obs q j'" and mj: "m \<le> j'"
    have live: "(v, q, j') \<in> SEQ_fut proj ooov\<alpha> {(b, jj). (b, jj) \<in> ooov\<beta> \<and> m \<le> jj}"
      using s mj by (auto simp: SEQ_fut_def)
    have exq: "\<exists>q'. (v, q', j') \<in> SEQ_fut proj ooov\<alpha> {(b, jj). (b, jj) \<in> ooov\<beta> \<and> m \<le> jj} \<and> tp_qualifies I obs q' j'"
      using live t by blast
    have "if \<exists>q'. (v, q', j') \<in> SEQ_fut proj ooov\<alpha> {(b, jj). (b, jj) \<in> ooov\<beta> \<and> m \<le> jj} \<and> tp_qualifies I obs q' j'
          then \<exists>s\<in>set (active sats). j' \<in> {lowest_tp s..highest_tp s}
          else \<exists>s\<in>set (parked sats). beta_tp s = j'"
      using c8in live by blast
    hence "\<exists>s\<in>set (active sats). j' \<in> {lowest_tp s..highest_tp s}" using exq by (auto split: if_splits)
    then obtain s0 where s0in: "s0 \<in> set (active sats)" and jr: "j' \<in> {lowest_tp s0..highest_tp s0}" by blast
    have houteq: "{lowest_out s0..highest_out s0} =
          {q. \<exists>j. (v, q, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> lowest_tp s0 \<le> j \<and> j \<le> highest_tp s0
                  \<and> tp_qualifies I obs q j}"
      using wfa s0in by (auto simp: wf_Sat_fut_def)
    have "q \<in> {lowest_out s0..highest_out s0}" using houteq s t jr by auto
    thus "q \<in> ?Hin" using s0in by auto
  qed
  have wfr: "\<forall>s\<in>set nact. wf_Sat_fut proj I obs ooov\<alpha>' ooov\<beta> v s"
    using wfres nact_eq by (auto simp: wf_Sats_fut_live_def)
  have c8res: "\<forall>q j. (v, q, j) \<in> SEQ_fut proj ooov\<alpha>' {(b, jj). (b, jj) \<in> ooov\<beta> \<and> m \<le> jj} \<longrightarrow>
        (if \<exists>q'. (v, q', j) \<in> SEQ_fut proj ooov\<alpha>' {(b, jj). (b, jj) \<in> ooov\<beta> \<and> m \<le> jj} \<and> tp_qualifies I obs q' j
         then \<exists>s\<in>set nact. j \<in> {lowest_tp s..highest_tp s}
         else \<exists>s\<in>set (parked (fst ?U)). beta_tp s = j)"
    using wfres[unfolded wf_Sats_fut_live_def, THEN conjunct2, THEN conjunct2, THEN conjunct2,
                THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1]
    unfolding nact_eq by blast
  have ressound: "(\<Union>s\<in>set nact. {lowest_out s..highest_out s}) \<subseteq> ?new"
  proof
    fix q assume "q \<in> (\<Union>s\<in>set nact. {lowest_out s..highest_out s})"
    then obtain s where sn: "s \<in> set nact" and qs: "q \<in> {lowest_out s..highest_out s}" by blast
    have "{lowest_out s..highest_out s} =
          {q. \<exists>j. (v, q, j) \<in> SEQ_fut proj ooov\<alpha>' ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s
                  \<and> tp_qualifies I obs q j}"
      using wfr sn by (auto simp: wf_Sat_fut_def)
    thus "q \<in> ?new" using qs by auto
  qed
  have sound: "?E \<subseteq> (\<Union>s\<in>set nact. {lowest_out s..highest_out s})"
  proof -
    have "set (snd (update_sats_time Temporal.Future (Sats active' parked') obs I))
        \<subseteq> (\<Union>s\<in>set (active (fst (update_sats_time Temporal.Future (Sats active' parked') obs I))). {lowest_out s..highest_out s})"
      by (rule update_sats_time_out_sound_fut)
    thus ?thesis using ua nact_eq by simp
  qed
  have disj: "?E \<inter> ?Hin = {}"
    using update_sats_time_out_disj_fut[of "Sats active' parked'" obs I] ua av'_out by simp
  have kc1: "\<forall>a\<in>set kept. wf_Sat_fut proj I obs ooov\<alpha>' ooov\<beta> v a"
   and kc2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) kept"
   and kc4: "\<not> overlap kept Temporal.Future"
   and kc6: "\<forall>a\<in>set kept. sat_endpoints_ok_fut I obs a"
    using update_alpha_sats_kept_wf_fut_live[OF wfobs wf inv' dist' sub] sa by (auto simp: active'_def)
  have uwf: "\<forall>x\<in>set (unp @ upd). wf_Sat_fut proj I obs ooov\<alpha>' ooov\<beta> v x \<and> sat_endpoints_ok_fut I obs x"
    using update_alpha_sats_updates_wf_fut_live[OF wfobs wf inv' dist' sub] sp sa
    by (simp add: active'_def parked'_def)
  have aul_sub: "(\<Union>s\<in>set nact. {lowest_out s..highest_out s})
      \<subseteq> (\<Union>s\<in>set kept. {lowest_out s..highest_out s}) \<union> (\<Union>s\<in>set (unp @ upd). {lowest_out s..highest_out s})"
    using apply_updates_list_reach_subset_fut[OF wfobs kc1 kc2 kc4 kc6 uwf] au by simp
  have kept_sub: "set kept \<subseteq> set active'"
    using split_active_old_subset_fut[of active' "[]" "[]" "[]" obs I] sa by simp
  have unp_out: "(\<Union>s\<in>set unp. {lowest_out s..highest_out s}) = set out"
  proof -
    have "set (snd (snd (split_on_opt_time_passive Temporal.Future parked' [] [] [] obs I)))
        = (\<Union>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Future parked' [] [] [] obs I))). {lowest_out s..highest_out s})"
      by (rule split_passive_out_unparked_gen_fut) simp
    thus ?thesis using sp by simp
  qed
  have act'_bounds: "\<forall>s\<in>set active'. seq s \<le> lowest_out s \<and> lowest_out s \<le> highest_out s \<and> highest_out s \<le> highest_tp s"
  proof
    fix s assume "s \<in> set active'"
    then obtain s0 where s0: "s0 \<in> set (active sats)" and se: "s = pseq_fn_sat Temporal.Future s0 pseq'"
      unfolding active'_def by auto
    have "wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v s0" using s0 wfa by blast
    hence "seq s0 \<le> lowest_out s0 \<and> lowest_out s0 \<le> highest_out s0 \<and> highest_out s0 \<le> highest_tp s0"
      by (auto simp: wf_Sat_fut_unfold)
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
      show False
      proof (cases "m \<le> j'")
        case True
        have "q \<in> ?Hin" by (rule oldcov[OF wj' tj' True])
        thus False using qnotHin by simp
      next
        case False
        have qj': "q \<le> j'" using wj' by (auto simp: SEQ_fut_def)
        have qm: "q < m" using qj' False by simp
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
          have mbt: "m \<le> beta_tp s0" using bpark p0 s0e by (simp add: pseq_fn_seq_beta_tp)
          have wfu: "wf_Sat_fut proj I obs ooov\<alpha>' ooov\<beta> v u" using uwf UNP(1) by auto
          have houteq: "{lowest_out u..highest_out u} =
                {q. \<exists>j. (v, q, j) \<in> SEQ_fut proj ooov\<alpha>' ooov\<beta> \<and> lowest_tp u \<le> j \<and> j \<le> highest_tp u
                        \<and> tp_qualifies I obs q j}"
            using wfu by (simp add: wf_Sat_fut_def)
          from UNP(2) houteq obtain j'' where w'': "(v, q, j'') \<in> SEQ_fut proj ooov\<alpha>' ooov\<beta>"
            and jb'': "lowest_tp u \<le> j''" "j'' \<le> highest_tp u" and t'': "tp_qualifies I obs q j''" by auto
          have j''m: "m \<le> j''" using jb'' ushape mbt by simp
          show False
          proof (cases "(v, q, j'') \<in> SEQ_fut proj ooov\<alpha> ooov\<beta>")
            case True
            have "q \<in> ?Hin" by (rule oldcov[OF True t'' j''m])
            thus False using qnotHin by simp
          next
            case False
            have "m \<le> q" by (rule novel[OF w'' t'' False])
            thus False using qm by simp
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
          have wfu: "wf_Sat_fut proj I obs ooov\<alpha>' ooov\<beta> v u" using uwf UPD(1) by auto
          have houteq: "{lowest_out u..highest_out u} =
                {q. \<exists>j. (v, q, j) \<in> SEQ_fut proj ooov\<alpha>' ooov\<beta> \<and> lowest_tp u \<le> j \<and> j \<le> highest_tp u
                        \<and> tp_qualifies I obs q j}"
            using wfu by (simp add: wf_Sat_fut_def)
          from UPD(2) houteq obtain j'' where w'': "(v, q, j'') \<in> SEQ_fut proj ooov\<alpha>' ooov\<beta>"
            and jb'': "lowest_tp u \<le> j''" "j'' \<le> highest_tp u" and t'': "tp_qualifies I obs q j''" by auto
          have jreg0: "lowest_tp a0 \<le> j''" "j'' \<le> highest_tp a0" using jb'' regu rega by simp_all
          show False
          proof (cases "(v, q, j'') \<in> SEQ_fut proj ooov\<alpha> ooov\<beta>")
            case True
            have houteq0: "{lowest_out a0..highest_out a0} =
                  {q. \<exists>j. (v, q, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> lowest_tp a0 \<le> j \<and> j \<le> highest_tp a0
                          \<and> tp_qualifies I obs q j}"
              using wfa a0in by (auto simp: wf_Sat_fut_def)
            have "q \<in> {lowest_out a0..highest_out a0}" using houteq0 True t'' jreg0 by auto
            hence "q \<in> ?Hin" using a0in by auto
            thus False using qnotHin by simp
          next
            case False
            have "m \<le> q" by (rule novel[OF w'' t'' False])
            thus False using qm by simp
          qed
        qed
      qed
    qed
    show "q \<in> ?new - ?old" using qnew qnotold by blast
  next
    fix q assume "q \<in> ?new - ?old"
    hence qn: "q \<in> ?new" and qno: "q \<notin> ?old" by auto
    from qn obtain j where wj: "(v, q, j) \<in> SEQ_fut proj ooov\<alpha>' ooov\<beta>" and tj: "tp_qualifies I obs q j" by blast
    have nov: "(v, q, j) \<notin> SEQ_fut proj ooov\<alpha> ooov\<beta>" using qno tj by blast
    have mq: "m \<le> q" by (rule novel[OF wj tj nov])
    have qj: "q \<le> j" using wj by (auto simp: SEQ_fut_def)
    have mj: "m \<le> j" using mq qj by simp
    have livew: "(v, q, j) \<in> SEQ_fut proj ooov\<alpha>' {(b, jj). (b, jj) \<in> ooov\<beta> \<and> m \<le> jj}"
      using wj mj by (auto simp: SEQ_fut_def)
    have exq: "\<exists>q'. (v, q', j) \<in> SEQ_fut proj ooov\<alpha>' {(b, jj). (b, jj) \<in> ooov\<beta> \<and> m \<le> jj} \<and> tp_qualifies I obs q' j"
      using livew tj by blast
    have "if \<exists>q'. (v, q', j) \<in> SEQ_fut proj ooov\<alpha>' {(b, jj). (b, jj) \<in> ooov\<beta> \<and> m \<le> jj} \<and> tp_qualifies I obs q' j
          then \<exists>s\<in>set nact. j \<in> {lowest_tp s..highest_tp s}
          else \<exists>s\<in>set (parked (fst ?U)). beta_tp s = j"
      using c8res livew by blast
    hence "\<exists>s\<in>set nact. j \<in> {lowest_tp s..highest_tp s}" using exq by (auto split: if_splits)
    then obtain s' where s'n: "s' \<in> set nact" and jr': "j \<in> {lowest_tp s'..highest_tp s'}" by blast
    have houteq': "{lowest_out s'..highest_out s'} =
          {q. \<exists>j. (v, q, j) \<in> SEQ_fut proj ooov\<alpha>' ooov\<beta> \<and> lowest_tp s' \<le> j \<and> j \<le> highest_tp s'
                  \<and> tp_qualifies I obs q j}"
      using wfr s'n by (auto simp: wf_Sat_fut_def)
    have qmem: "q \<in> {lowest_out s'..highest_out s'}"
      unfolding houteq' using wj tj jr' by fastforce
    have qHres: "q \<in> (\<Union>s\<in>set nact. {lowest_out s..highest_out s})"
      using qmem s'n by blast
    have qnotHin: "q \<notin> ?Hin" using oldsound qno by blast
    have qacc: "q \<in> set (out @ out' @ out'')" using claimA qHres qnotHin by force
    have "q \<notin> set (concat (map (\<lambda>s. [lowest_out s ..< highest_out s + 1]) active'))"
      using filt_eq qnotHin by simp
    thus "q \<in> ?E" using qacc snd_eq by force
  qed
qed

(* ===== 1. the invariant lemma ===== *)

text \<open>Port of \<open>wf_untili_insert_alpha\<close> (Until.thy:8843) at the GC invariant.
  Same frontier m; \<open>ooov\<alpha>\<close> grows.  The base's fresh-key branch derivations through
  \<open>wf_untili\<close>'s exact image equations (@8924-8930: \<open>v \<notin> fst ` ooov\<alpha>\<close>, \<open>v \<notin> proj ` fst ` ooov\<beta>\<close>
  via \<open>sats_dom_ok\<close>/\<open>wf_back_index\<close>) are replaced by the GC None-branch data
  (\<open>v \<notin> fst \` set back_index\<close> + EMPTY retained set, extended by \<open>pos_retained_insert_ge\<close>);
  the stored-key branch's per-cell heart is applied AT THE GHOST full-slot list and
  transported back through \<open>insert_alpha_cell_bridge\<close>.  Under GC the operator's
  \<open>None \<Rightarrow> Sats [] []\<close> cell default is dead code on the stored branch: the invariant's
  dom-equation \<open>set (back_index_all_\<beta> v back_index) = dom inner\<close> forces a stored cell for
  every remapped \<beta>-key.\<close>
lemma wf_untili_gc_insert_alpha:
  assumes wf:  "wf_untili_gc m wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
      and sm:  "sats_maximal_fut proj ooov\<alpha> sats_seqs"
      and fin: "finite ooov\<alpha>"
      and mi:  "m \<le> i"
  shows "wf_untili_gc m wm_\<alpha> wm_\<beta> (insert (v, i) ooov\<alpha>) ooov\<beta> \<alpha> \<beta> f proj I obs attrs
           (back_index_add_\<alpha> v back_index)
           (fst (insert_alpha Temporal.Future v i obs I (back_index_add_\<alpha> v back_index) sats_seqs))"
proof -
  let ?\<alpha>' = "insert (v, i) ooov\<alpha>"
  let ?bi' = "back_index_add_\<alpha> v back_index"
  let ?ss' = "fst (insert_alpha Temporal.Future v i obs I ?bi' sats_seqs)"
  note wfd = wf[unfolded wf_untili_gc_def]
  have wfobs: "wf_obs_seq obs" using wfd by blast
  from wfd have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
          wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
        \<and> (set pseq = {j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> (m \<le> j \<or> (\<forall>k. j < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ooov\<alpha>))})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index
        \<and> {j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> (m \<le> j \<or> (\<forall>k. j < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ooov\<alpha>))} = {}"
    by meson
  have CE: "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> m \<le> j \<longrightarrow>
      (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats)"
    using wfd by blast
  have BIproj: "\<forall>(a, bs)\<in>set back_index. \<forall>b\<in>set bs. a = proj b" using wfd by blast
  have DBA: "distinct (back_index_all_\<alpha> back_index)" using wfd by blast
  have fst_bi': "fst ` set ?bi' = insert v (fst ` set back_index)"
    by (auto simp: set_back_index_add_\<alpha> split: if_splits)
  have BIproj': "\<forall>(a, bs)\<in>set ?bi'. \<forall>b\<in>set bs. a = proj b"
    using BIproj by (auto simp: set_back_index_add_\<alpha> split: if_splits)
  have DBA': "distinct (back_index_all_\<alpha> ?bi')"
  proof (cases "find (\<lambda>(val, _). val = v) back_index")
    case None
    hence nbi: "v \<notin> fst ` set back_index" by (fastforce simp: find_None_iff)
    have e: "?bi' = (v, []) # back_index" using None by (simp add: back_index_add_\<alpha>_def)
    have "back_index_all_\<alpha> ?bi' = v # back_index_all_\<alpha> back_index"
      unfolding e by (simp add: back_index_all_\<alpha>_def)
    moreover have "v \<notin> set (back_index_all_\<alpha> back_index)" using nbi by (simp add: set_back_index_all_\<alpha>)
    ultimately show ?thesis using DBA by simp
  next
    case (Some x) thus ?thesis using DBA by (simp add: back_index_add_\<alpha>_def)
  qed
  obtain psF where dF: "distinct psF" and sF: "set psF = {j. (v, j) \<in> ooov\<alpha>}"
    using slot_ghost_exists[OF fin] by blast
  show ?thesis
  proof (cases "sats_seqs v")
    case None
    have nbi: "v \<notin> fst ` set back_index"
      using PKin[rule_format, of v v] None by (auto split: option.splits)
    have retv0: "{j. (v, j) \<in> ooov\<alpha> \<and> (m \<le> j \<or> (\<forall>k. j < k \<and> k < m \<longrightarrow> (v, k) \<in> ooov\<alpha>))} = {}"
      using PKin[rule_format, of v v] None by (auto split: option.splits)
    have nm: "?ss' = sats_seqs(v \<mapsto> (Map.empty, [i]))"
      using None by (simp add: insert_alpha_def)
    show ?thesis unfolding wf_untili_gc_def
    proof (intro conjI)
      show "f (1::2) = wm_\<alpha>" using wfd by blast
      show "f (2::2) = wm_\<beta>" using wfd by blast
      show "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)" using wfd by blast
      show "wf_obs_seq obs" by (rule wfobs)
      show "attrs (1::2) = fv_tra \<alpha>" using wfd by blast
      show "attrs (2::2) = fv_tra \<beta>" using wfd by blast
      show "FV_tra \<alpha> \<subseteq> FV_tra \<beta>" using wfd by blast
      show "length (attrs 1) \<le> length (attrs 2)" using wfd by blast
      show "distinct (attrs 1)" using wfd by blast
      show "distinct (attrs 2)" using wfd by blast
      show "\<forall>(a, bs)\<in>set ?bi'. \<forall>b\<in>set bs. a = proj b" by (rule BIproj')
      show "distinct (back_index_all_\<alpha> ?bi')" by (rule DBA')
      show "\<forall>\<alpha>_key \<beta>_key. case ?ss' \<alpha>_key of
          Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
              Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
                wf_Sats_fut_live m proj I obs ?\<alpha>' ooov\<beta> \<beta>_key sats
            | None \<Rightarrow> True)
            \<and> \<alpha>_key \<in> fst ` set ?bi' \<and> set (back_index_all_\<beta> \<alpha>_key ?bi') = dom inner
            \<and> (set pseq = {j. (\<alpha>_key, j) \<in> ?\<alpha>' \<and> (m \<le> j \<or> (\<forall>k. j < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ?\<alpha>'))})
        | None \<Rightarrow> \<alpha>_key \<notin> fst ` set ?bi'
            \<and> {j. (\<alpha>_key, j) \<in> ?\<alpha>' \<and> (m \<le> j \<or> (\<forall>k. j < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ?\<alpha>'))} = {}"
      proof (intro allI)
        fix \<alpha>_key \<beta>_key
        show "case ?ss' \<alpha>_key of
            Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
                Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
                  wf_Sats_fut_live m proj I obs ?\<alpha>' ooov\<beta> \<beta>_key sats
              | None \<Rightarrow> True)
              \<and> \<alpha>_key \<in> fst ` set ?bi' \<and> set (back_index_all_\<beta> \<alpha>_key ?bi') = dom inner
              \<and> (set pseq = {j. (\<alpha>_key, j) \<in> ?\<alpha>' \<and> (m \<le> j \<or> (\<forall>k. j < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ?\<alpha>'))})
          | None \<Rightarrow> \<alpha>_key \<notin> fst ` set ?bi'
              \<and> {j. (\<alpha>_key, j) \<in> ?\<alpha>' \<and> (m \<le> j \<or> (\<forall>k. j < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ?\<alpha>'))} = {}"
        proof (cases "\<alpha>_key = v")
          case True
          have lk: "?ss' \<alpha>_key = Some (Map.empty, [i])" using True nm by simp
          have inbi: "\<alpha>_key \<in> fst ` set ?bi'" using True fst_bi' by simp
          have domeq: "set (back_index_all_\<beta> \<alpha>_key ?bi') = {}"
          proof -
            have "back_index_all_\<beta> v ?bi' = back_index_all_\<beta> v back_index" by simp
            also have "\<dots> = []" by (rule back_index_all_\<beta>_notin_nil[OF nbi])
            finally show ?thesis using True by simp
          qed
          have retc: "set [i] = {j. (\<alpha>_key, j) \<in> ?\<alpha>' \<and> (m \<le> j \<or> (\<forall>k. j < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ?\<alpha>'))}"
          proof -
            have "{j. (v, j) \<in> ?\<alpha>' \<and> (m \<le> j \<or> (\<forall>k. j < k \<and> k < m \<longrightarrow> (v, k) \<in> ?\<alpha>'))}
                = insert i {j. (v, j) \<in> ooov\<alpha> \<and> (m \<le> j \<or> (\<forall>k. j < k \<and> k < m \<longrightarrow> (v, k) \<in> ooov\<alpha>))}"
              by (rule pos_retained_insert_ge[OF mi])
            also have "\<dots> = {i}" by (simp add: retv0)
            finally show ?thesis using True by simp
          qed
          show ?thesis using lk inbi domeq retc by (simp split: option.splits)
        next
          case False
          have lk: "?ss' \<alpha>_key = sats_seqs \<alpha>_key" using False nm by simp
          have bieq: "(\<alpha>_key \<in> fst ` set ?bi') = (\<alpha>_key \<in> fst ` set back_index)"
            using fst_bi' False by auto
          have reteq: "{j. (\<alpha>_key, j) \<in> ?\<alpha>' \<and> (m \<le> j \<or> (\<forall>k. j < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ?\<alpha>'))}
                     = {j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> (m \<le> j \<or> (\<forall>k. j < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ooov\<alpha>))}"
            by (rule pos_retained_insert_other[OF False])
          show ?thesis
          proof (cases "sats_seqs \<alpha>_key")
            case None2: None
            have pre: "\<alpha>_key \<notin> fst ` set back_index
                \<and> {j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> (m \<le> j \<or> (\<forall>k. j < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ooov\<alpha>))} = {}"
              using PKin[rule_format, of \<alpha>_key \<beta>_key] None2 by (auto split: option.splits)
            show ?thesis using lk None2 pre bieq reteq by simp
          next
            case (Some ip)
            obtain inn ps where ipe: "ip = (inn, ps)" by (cases ip)
            have look: "sats_seqs \<alpha>_key = Some (inn, ps)" using Some ipe by simp
            have pre: "distinct ps \<and> (case inn \<beta>_key of
                  Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
                    wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
                | None \<Rightarrow> True)
                \<and> \<alpha>_key \<in> fst ` set back_index \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inn
                \<and> (set ps = {j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> (m \<le> j \<or> (\<forall>k. j < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ooov\<alpha>))})"
              using PKin[rule_format, of \<alpha>_key \<beta>_key] look by (auto split: option.splits)
            have innercase: "case inn \<beta>_key of
                Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
                  wf_Sats_fut_live m proj I obs ?\<alpha>' ooov\<beta> \<beta>_key sats
              | None \<Rightarrow> True"
            proof (cases "inn \<beta>_key")
              case None3: None thus ?thesis by simp
            next
              case (Some s)
              have h1: "\<beta>_key \<in> fst ` ooov\<beta>" and h2: "\<alpha>_key = proj \<beta>_key"
                and h3: "wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> \<beta>_key s"
                using pre Some by auto
              have ne: "proj \<beta>_key \<noteq> v" using h2 False by simp
              have "wf_Sats_fut_live m proj I obs ?\<alpha>' ooov\<beta> \<beta>_key s"
                by (rule wf_Sats_fut_live_offkey_alpha[OF ne h3])
              thus ?thesis using Some h1 h2 by simp
            qed
            show ?thesis using lk look pre innercase bieq reteq by (simp split: option.splits)
          qed
        qed
      qed
      show "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> m \<le> j \<longrightarrow>
          (\<exists>inner pseq sats. ?ss' (proj b) = Some (inner, pseq) \<and> inner b = Some sats)"
      proof (intro allI impI, elim conjE)
        fix b j assume bj: "(b, j) \<in> ooov\<beta>" and mj: "m \<le> j"
        from CE bj mj obtain inner_b pseq_b sats_b where
          sqb: "sats_seqs (proj b) = Some (inner_b, pseq_b)" and innb: "inner_b b = Some sats_b" by blast
        have "proj b \<noteq> v" using sqb None by auto
        hence "?ss' (proj b) = sats_seqs (proj b)" using nm by simp
        thus "\<exists>inner pseq sats. ?ss' (proj b) = Some (inner, pseq) \<and> inner b = Some sats"
          using sqb innb by auto
      qed
    qed
  next
    case (Some ip0)
    obtain inner_map pseq0 where ipe0: "ip0 = (inner_map, pseq0)" by (cases ip0)
    have spv: "sats_seqs v = Some (inner_map, pseq0)" using Some ipe0 by simp
    define g where "g = (\<lambda>w. fst (update_alpha_sats Temporal.Future
        (case inner_map w of None \<Rightarrow> Sats [] [] | Some x \<Rightarrow> x) (List.insert i pseq0) obs I))"
    have nm: "?ss' = sats_seqs(v \<mapsto> (map_of (map (\<lambda>w. (w, g w)) (back_index_all_\<beta> v back_index)), List.insert i pseq0))"
      using spv by (simp add: insert_alpha_def Let_def case_prod_beta g_def comp_def)
    have dst0: "distinct pseq0"
      using wf_untili_gc_pseq_facts(1)[OF wf, of v] spv by simp
    have ret0: "set pseq0 = {j. (v, j) \<in> ooov\<alpha> \<and> (m \<le> j \<or> (\<forall>k. j < k \<and> k < m \<longrightarrow> (v, k) \<in> ooov\<alpha>))}"
      using wf_untili_gc_pseq_facts(2)[OF wf, of v] spv by simp
    have dom\<beta>: "set (back_index_all_\<beta> v back_index) = dom inner_map"
      using PKin[rule_format, of v v] spv by (auto split: option.splits)
    have dom': "dom (map_of (map (\<lambda>w. (w, g w)) (back_index_all_\<beta> v back_index)))
              = set (back_index_all_\<beta> v back_index)"
      by (force simp: dom_map_of_conv_image_fst)
    show ?thesis unfolding wf_untili_gc_def
    proof (intro conjI)
      show "f (1::2) = wm_\<alpha>" using wfd by blast
      show "f (2::2) = wm_\<beta>" using wfd by blast
      show "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)" using wfd by blast
      show "wf_obs_seq obs" by (rule wfobs)
      show "attrs (1::2) = fv_tra \<alpha>" using wfd by blast
      show "attrs (2::2) = fv_tra \<beta>" using wfd by blast
      show "FV_tra \<alpha> \<subseteq> FV_tra \<beta>" using wfd by blast
      show "length (attrs 1) \<le> length (attrs 2)" using wfd by blast
      show "distinct (attrs 1)" using wfd by blast
      show "distinct (attrs 2)" using wfd by blast
      show "\<forall>(a, bs)\<in>set ?bi'. \<forall>b\<in>set bs. a = proj b" by (rule BIproj')
      show "distinct (back_index_all_\<alpha> ?bi')" by (rule DBA')
      show "\<forall>\<alpha>_key \<beta>_key. case ?ss' \<alpha>_key of
          Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
              Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
                wf_Sats_fut_live m proj I obs ?\<alpha>' ooov\<beta> \<beta>_key sats
            | None \<Rightarrow> True)
            \<and> \<alpha>_key \<in> fst ` set ?bi' \<and> set (back_index_all_\<beta> \<alpha>_key ?bi') = dom inner
            \<and> (set pseq = {j. (\<alpha>_key, j) \<in> ?\<alpha>' \<and> (m \<le> j \<or> (\<forall>k. j < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ?\<alpha>'))})
        | None \<Rightarrow> \<alpha>_key \<notin> fst ` set ?bi'
            \<and> {j. (\<alpha>_key, j) \<in> ?\<alpha>' \<and> (m \<le> j \<or> (\<forall>k. j < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ?\<alpha>'))} = {}"
      proof (intro allI)
        fix \<alpha>_key \<beta>_key
        show "case ?ss' \<alpha>_key of
            Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
                Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
                  wf_Sats_fut_live m proj I obs ?\<alpha>' ooov\<beta> \<beta>_key sats
              | None \<Rightarrow> True)
              \<and> \<alpha>_key \<in> fst ` set ?bi' \<and> set (back_index_all_\<beta> \<alpha>_key ?bi') = dom inner
              \<and> (set pseq = {j. (\<alpha>_key, j) \<in> ?\<alpha>' \<and> (m \<le> j \<or> (\<forall>k. j < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ?\<alpha>'))})
          | None \<Rightarrow> \<alpha>_key \<notin> fst ` set ?bi'
              \<and> {j. (\<alpha>_key, j) \<in> ?\<alpha>' \<and> (m \<le> j \<or> (\<forall>k. j < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ?\<alpha>'))} = {}"
        proof (cases "\<alpha>_key = v")
          case True
          have lk: "?ss' \<alpha>_key = Some (map_of (map (\<lambda>w. (w, g w)) (back_index_all_\<beta> v back_index)), List.insert i pseq0)"
            using True nm by simp
          have dst': "distinct (List.insert i pseq0)" using dst0 by simp
          have inbi: "\<alpha>_key \<in> fst ` set ?bi'" using True fst_bi' by simp
          have domeq: "set (back_index_all_\<beta> \<alpha>_key ?bi') = dom (map_of (map (\<lambda>w. (w, g w)) (back_index_all_\<beta> v back_index)))"
            using True dom' by simp
          have retc: "set (List.insert i pseq0)
              = {j. (\<alpha>_key, j) \<in> ?\<alpha>' \<and> (m \<le> j \<or> (\<forall>k. j < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ?\<alpha>'))}"
          proof -
            have "{j. (v, j) \<in> ?\<alpha>' \<and> (m \<le> j \<or> (\<forall>k. j < k \<and> k < m \<longrightarrow> (v, k) \<in> ?\<alpha>'))}
                = insert i {j. (v, j) \<in> ooov\<alpha> \<and> (m \<le> j \<or> (\<forall>k. j < k \<and> k < m \<longrightarrow> (v, k) \<in> ooov\<alpha>))}"
              by (rule pos_retained_insert_ge[OF mi])
            also have "\<dots> = insert i (set pseq0)" using ret0 by simp
            also have "\<dots> = set (List.insert i pseq0)" by simp
            finally show ?thesis using True by simp
          qed
          have inner_mem: "map_of (map (\<lambda>w. (w, g w)) (back_index_all_\<beta> v back_index)) \<beta>_key
                = (if \<beta>_key \<in> set (back_index_all_\<beta> v back_index) then Some (g \<beta>_key) else None)"
            by (rule map_of_map_self)
          have innercase: "case map_of (map (\<lambda>w. (w, g w)) (back_index_all_\<beta> v back_index)) \<beta>_key of
              Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
                wf_Sats_fut_live m proj I obs ?\<alpha>' ooov\<beta> \<beta>_key sats
            | None \<Rightarrow> True"
          proof (cases "\<beta>_key \<in> set (back_index_all_\<beta> v back_index)")
            case False2: False thus ?thesis using inner_mem by simp
          next
            case True2: True
            from back_index_all_\<beta>_mem[OF True2] obtain vals where
              vbs: "(v, vals) \<in> set back_index" and \<beta>bs: "\<beta>_key \<in> set vals" by blast
            have pw: "v = proj \<beta>_key" using BIproj vbs \<beta>bs by fastforce
            have "\<beta>_key \<in> dom inner_map" using True2 dom\<beta> by blast
            then obtain s_old where iso: "inner_map \<beta>_key = Some s_old" by auto
            have h1: "\<beta>_key \<in> fst ` ooov\<beta>"
              using PKin[rule_format, of v \<beta>_key] spv iso by (auto split: option.splits)
            have bridge: "update_alpha_sats Temporal.Future (case inner_map \<beta>_key of None \<Rightarrow> Sats [] [] | Some x \<Rightarrow> x) (List.insert i pseq0) obs I
                        = update_alpha_sats Temporal.Future (case inner_map \<beta>_key of None \<Rightarrow> Sats [] [] | Some x \<Rightarrow> x) (List.insert i psF) obs I"
              by (rule insert_alpha_cell_bridge[OF wf sm spv pw dF sF mi])
            have spw: "sats_seqs (proj \<beta>_key) = Some (inner_map, pseq0)" using spv pw by simp
            have wfsw: "wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> \<beta>_key (case inner_map \<beta>_key of None \<Rightarrow> Sats [] [] | Some x \<Rightarrow> x)"
              by (rule wf_untili_gc_cell_live_at[OF wf spw])
            have dF': "distinct (List.insert i psF)" using dF by simp
            have invF': "set (List.insert i psF) = {k. (proj \<beta>_key, k) \<in> insert (proj \<beta>_key, i) ooov\<alpha>}"
              using sF pw by auto
            have heart: "wf_Sats_fut_live m proj I obs (insert (proj \<beta>_key, i) ooov\<alpha>) ooov\<beta> \<beta>_key
                (fst (update_alpha_sats Temporal.Future (case inner_map \<beta>_key of None \<Rightarrow> Sats [] [] | Some x \<Rightarrow> x) (List.insert i psF) obs I))"
              by (rule wf_Sats_fut_live_update_alpha_sats_insert[where i = i, OF wfobs wfsw invF' dF' mi])
            have wfg: "wf_Sats_fut_live m proj I obs ?\<alpha>' ooov\<beta> \<beta>_key (g \<beta>_key)"
              using heart bridge pw by (simp add: g_def)
            show ?thesis using inner_mem True2 h1 pw True wfg by simp
          qed
          show ?thesis using lk dst' innercase inbi domeq retc by (simp split: option.splits)
        next
          case False
          have lk: "?ss' \<alpha>_key = sats_seqs \<alpha>_key" using False nm by simp
          have bieq: "(\<alpha>_key \<in> fst ` set ?bi') = (\<alpha>_key \<in> fst ` set back_index)"
            using fst_bi' False by auto
          have reteq: "{j. (\<alpha>_key, j) \<in> ?\<alpha>' \<and> (m \<le> j \<or> (\<forall>k. j < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ?\<alpha>'))}
                     = {j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> (m \<le> j \<or> (\<forall>k. j < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ooov\<alpha>))}"
            by (rule pos_retained_insert_other[OF False])
          show ?thesis
          proof (cases "sats_seqs \<alpha>_key")
            case None2: None
            have pre: "\<alpha>_key \<notin> fst ` set back_index
                \<and> {j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> (m \<le> j \<or> (\<forall>k. j < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ooov\<alpha>))} = {}"
              using PKin[rule_format, of \<alpha>_key \<beta>_key] None2 by (auto split: option.splits)
            show ?thesis using lk None2 pre bieq reteq by simp
          next
            case Some2: (Some ip)
            obtain inn ps where ipe: "ip = (inn, ps)" by (cases ip)
            have look: "sats_seqs \<alpha>_key = Some (inn, ps)" using Some2 ipe by simp
            have pre: "distinct ps \<and> (case inn \<beta>_key of
                  Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
                    wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
                | None \<Rightarrow> True)
                \<and> \<alpha>_key \<in> fst ` set back_index \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inn
                \<and> (set ps = {j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> (m \<le> j \<or> (\<forall>k. j < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ooov\<alpha>))})"
              using PKin[rule_format, of \<alpha>_key \<beta>_key] look by (auto split: option.splits)
            have innercase: "case inn \<beta>_key of
                Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
                  wf_Sats_fut_live m proj I obs ?\<alpha>' ooov\<beta> \<beta>_key sats
              | None \<Rightarrow> True"
            proof (cases "inn \<beta>_key")
              case None3: None thus ?thesis by simp
            next
              case Some3: (Some s)
              have h1: "\<beta>_key \<in> fst ` ooov\<beta>" and h2: "\<alpha>_key = proj \<beta>_key"
                and h3: "wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> \<beta>_key s"
                using pre Some3 by auto
              have ne: "proj \<beta>_key \<noteq> v" using h2 False by simp
              have "wf_Sats_fut_live m proj I obs ?\<alpha>' ooov\<beta> \<beta>_key s"
                by (rule wf_Sats_fut_live_offkey_alpha[OF ne h3])
              thus ?thesis using Some3 h1 h2 by simp
            qed
            show ?thesis using lk look pre innercase bieq reteq by (simp split: option.splits)
          qed
        qed
      qed
      show "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> m \<le> j \<longrightarrow>
          (\<exists>inner pseq sats. ?ss' (proj b) = Some (inner, pseq) \<and> inner b = Some sats)"
      proof (intro allI impI, elim conjE)
        fix b j assume bj: "(b, j) \<in> ooov\<beta>" and mj: "m \<le> j"
        from CE bj mj obtain inner_b pseq_b sats_b where
          sqb: "sats_seqs (proj b) = Some (inner_b, pseq_b)" and innb: "inner_b b = Some sats_b" by blast
        show "\<exists>inner pseq sats. ?ss' (proj b) = Some (inner, pseq) \<and> inner b = Some sats"
        proof (cases "proj b = v")
          case True
          have ibe: "inner_b = inner_map" using sqb True spv by simp
          have "b \<in> dom inner_map" using innb ibe by auto
          hence bin: "b \<in> set (back_index_all_\<beta> v back_index)" using dom\<beta> by blast
          have lk: "?ss' (proj b) = Some (map_of (map (\<lambda>w. (w, g w)) (back_index_all_\<beta> v back_index)), List.insert i pseq0)"
            using nm True by simp
          have "map_of (map (\<lambda>w. (w, g w)) (back_index_all_\<beta> v back_index)) b = Some (g b)"
            using bin by (simp add: map_of_map_self)
          thus ?thesis using lk by blast
        next
          case False
          have "?ss' (proj b) = sats_seqs (proj b)" using nm False by simp
          thus ?thesis using sqb innb by auto
        qed
      qed
    qed
  qed
qed

(* ===== 2. seq-maximality ===== *)

text \<open>Port of \<open>insert_alpha_seqmax_fut\<close> (Until.thy:11952) at the GC invariant.
  Conclusion is at the GROWN slot (as in the base).  The two full-wf leaves are replaced by
  their live copies; the remap is rewritten onto the ghost by \<open>insert_alpha_cell_bridge\<close>
  before the live leaf (whose \<open>inv'\<close> hypothesis is the FULL grown slot) is applied.\<close>
lemma insert_alpha_gc_seqmax_fut:
  assumes wf:  "wf_untili_gc m wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
      and sm:  "sats_maximal_fut proj ooov\<alpha> sats_seqs"
      and fin: "finite ooov\<alpha>"
      and mi:  "m \<le> i"
  shows "sats_maximal_fut proj (insert (v, i) ooov\<alpha>)
           (fst (insert_alpha Temporal.Future v i obs I (back_index_add_\<alpha> v back_index) sats_seqs))"
proof -
  let ?\<alpha>' = "insert (v, i) ooov\<alpha>"
  let ?bi' = "back_index_add_\<alpha> v back_index"
  let ?ss' = "fst (insert_alpha Temporal.Future v i obs I ?bi' sats_seqs)"
  note wfd = wf[unfolded wf_untili_gc_def]
  have wfobs: "wf_obs_seq obs" using wfd by blast
  from wfd have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
          wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
        \<and> (set pseq = {j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> (m \<le> j \<or> (\<forall>k. j < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ooov\<alpha>))})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index
        \<and> {j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> (m \<le> j \<or> (\<forall>k. j < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ooov\<alpha>))} = {}"
    by meson
  have BIproj: "\<forall>(a, bs)\<in>set back_index. \<forall>b\<in>set bs. a = proj b" using wfd by blast
  obtain psF where dF: "distinct psF" and sF: "set psF = {j. (v, j) \<in> ooov\<alpha>}"
    using slot_ghost_exists[OF fin] by blast
  show ?thesis unfolding sats_maximal_fut_def
  proof (intro allI impI)
    fix \<alpha>_key inner pseq \<beta>_key sats
    assume look: "?ss' \<alpha>_key = Some (inner, pseq)" and inn: "inner \<beta>_key = Some sats"
    show "active_seq_maximal_fut proj ?\<alpha>' \<beta>_key sats \<and> parked_seq_maximal_fut proj ?\<alpha>' \<beta>_key sats"
    proof (cases "\<alpha>_key = v")
      case False
      have ss'_eq: "?ss' \<alpha>_key = sats_seqs \<alpha>_key"
        using False by (auto simp: insert_alpha_def Let_def case_prod_beta split: option.splits)
      hence sq: "sats_seqs \<alpha>_key = Some (inner, pseq)" using look by simp
      have base: "active_seq_maximal_fut proj ooov\<alpha> \<beta>_key sats \<and> parked_seq_maximal_fut proj ooov\<alpha> \<beta>_key sats"
        using sm sq inn by (auto simp: sats_maximal_fut_def)
      have p\<beta>: "\<alpha>_key = proj \<beta>_key"
        using PKin[rule_format, of \<alpha>_key \<beta>_key] sq inn by (auto split: option.splits)
      hence "proj \<beta>_key \<noteq> v" using False by simp
      thus ?thesis using base by (auto simp: active_seq_maximal_fut_def parked_seq_maximal_fut_def)
    next
      case True
      show ?thesis
      proof (cases "sats_seqs v")
        case None
        have ss'v: "?ss' v = Some (Map.empty, [i])" using None by (simp add: insert_alpha_def)
        have "inner = Map.empty" using look True ss'v by simp
        thus ?thesis using inn by simp
      next
        case (Some ip0)
        obtain inner_map pseq0 where ipe0: "ip0 = (inner_map, pseq0)" by (cases ip0)
        have spv: "sats_seqs v = Some (inner_map, pseq0)" using Some ipe0 by simp
        define g where "g = (\<lambda>w. fst (update_alpha_sats Temporal.Future
            (case inner_map w of None \<Rightarrow> Sats [] [] | Some x \<Rightarrow> x) (List.insert i pseq0) obs I))"
        have ss'v: "?ss' v = Some (map_of (map (\<lambda>w. (w, g w)) (back_index_all_\<beta> v back_index)), List.insert i pseq0)"
          using spv by (simp add: insert_alpha_def Let_def case_prod_beta g_def comp_def)
        have inner_eq: "inner = map_of (map (\<lambda>w. (w, g w)) (back_index_all_\<beta> v back_index))"
          using look True ss'v by simp
        have inner_mem: "inner \<beta>_key = (if \<beta>_key \<in> set (back_index_all_\<beta> v back_index) then Some (g \<beta>_key) else None)"
          unfolding inner_eq by (rule map_of_map_self)
        have \<beta>in_all: "\<beta>_key \<in> set (back_index_all_\<beta> v back_index)" and satg: "sats = g \<beta>_key"
          using inn inner_mem by (auto split: if_splits)
        from back_index_all_\<beta>_mem[OF \<beta>in_all] obtain vals where
          vbs: "(v, vals) \<in> set back_index" and \<beta>bs: "\<beta>_key \<in> set vals" by blast
        have pw: "v = proj \<beta>_key" using BIproj vbs \<beta>bs by fastforce
        have wfsw: "wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> \<beta>_key (case inner_map \<beta>_key of None \<Rightarrow> Sats [] [] | Some x \<Rightarrow> x)"
        proof -
          have spw: "sats_seqs (proj \<beta>_key) = Some (inner_map, pseq0)" using spv pw by simp
          show ?thesis by (rule wf_untili_gc_cell_live_at[OF wf spw])
        qed
        have bridge: "update_alpha_sats Temporal.Future (case inner_map \<beta>_key of None \<Rightarrow> Sats [] [] | Some x \<Rightarrow> x) (List.insert i pseq0) obs I
                    = update_alpha_sats Temporal.Future (case inner_map \<beta>_key of None \<Rightarrow> Sats [] [] | Some x \<Rightarrow> x) (List.insert i psF) obs I"
          by (rule insert_alpha_cell_bridge[OF wf sm spv pw dF sF mi])
        have dF': "distinct (List.insert i psF)" using dF by simp
        have invF: "set (List.insert i psF) = {j. (proj \<beta>_key, j) \<in> ?\<alpha>'}"
          using sF pw by auto
        have "active_seq_maximal_fut proj ?\<alpha>' \<beta>_key
                (fst (update_alpha_sats Temporal.Future (case inner_map \<beta>_key of None \<Rightarrow> Sats [] [] | Some x \<Rightarrow> x) (List.insert i psF) obs I))
            \<and> parked_seq_maximal_fut proj ?\<alpha>' \<beta>_key
                (fst (update_alpha_sats Temporal.Future (case inner_map \<beta>_key of None \<Rightarrow> Sats [] [] | Some x \<Rightarrow> x) (List.insert i psF) obs I))"
          by (rule update_alpha_sats_seqmax_fut_live[OF wfsw invF dF' subset_insertI])
        thus ?thesis using satg bridge by (simp add: g_def)
      qed
    qed
  qed
qed

(* ===== 3. the output equation ===== *)

text \<open>Port of \<open>insert_alpha_out_fut\<close> (Until.thy:9465) at the GC invariant.
  Conclusion is the IDENTICAL packaged UNTIL-delta equation.  GC patches:
  (a) the base's \<open>cov\<close> leg used \<open>wf_back_index\<close>'s DROPPED \<beta>-membership equation; here every
      NOVEL pair carries a chain element \<open>(v, i)\<close>, so \<open>UNTIL_delta_wm_core\<close> (with \<open>wmi\<close>/\<open>mfr\<close>)
      pushes it above the frontier and the CELL-EXISTENCE conjunct + the per-key dom-equation
      relocate its \<beta>-key inside \<open>back_index_all_\<beta> v back_index\<close> (helper \<open>novelcell\<close> below);
  (b) the fresh-key branch derives RHS = {} from \<open>novelcell\<close> against \<open>sats_seqs v = None\<close>
      (instead of the base's empty back_index row);
  (c) the per-cell delta is the LIVE out heart at the GHOST, transported back through
      \<open>insert_alpha_cell_bridge\<close> (whole-pair equality, so the snd transfers).\<close>
lemma insert_alpha_gc_out_fut:
  assumes wf:  "wf_untili_gc m wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
      and sm:  "sats_maximal_fut proj ooov\<alpha> sats_seqs"
      and fin: "finite ooov\<alpha>"
      and mi:  "m \<le> i"
      and wmi: "wm_\<alpha> \<le> i"
      and mfr: "m = 0 \<or> m < wm_until_op I obs (min wm_\<alpha> wm_\<beta>)"
  shows "set (List.maps (\<lambda>(w, is). map (\<lambda>q. output.Val q w) is)
              (snd (insert_alpha Temporal.Future v i obs I (back_index_add_\<alpha> v back_index) sats_seqs)))
       = (\<lambda>(w, q). output.Val q w) ` (UNTIL I obs attrs (insert (v, i) ooov\<alpha>) ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>)"
proof -
  let ?\<alpha>' = "insert (v, i) ooov\<alpha>"
  let ?bi' = "back_index_add_\<alpha> v back_index"
  note wfd = wf[unfolded wf_untili_gc_def]
  have wfobs: "wf_obs_seq obs" using wfd by blast
  from wfd have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
          wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
        \<and> (set pseq = {j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> (m \<le> j \<or> (\<forall>k. j < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ooov\<alpha>))})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index
        \<and> {j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> (m \<le> j \<or> (\<forall>k. j < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ooov\<alpha>))} = {}"
    by meson
  have CE: "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> m \<le> j \<longrightarrow>
      (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats)"
    using wfd by blast
  have BIproj: "\<forall>(a, bs)\<in>set back_index. \<forall>b\<in>set bs. a = proj b" using wfd by blast
  have S3: "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)" using wfd by blast
  have S5: "attrs (1::2) = fv_tra \<alpha>" using wfd by blast
  have S6: "attrs (2::2) = fv_tra \<beta>" using wfd by blast
  have pj: "perm_tuple (attrs 2) (attrs 1) = proj" using S3 S5 S6 by simp
  have until_seq: "\<And>w q A. ((w, q) \<in> UNTIL I obs attrs A ooov\<beta>)
        = (\<exists>j. (w, q, j) \<in> SEQ_fut proj A ooov\<beta> \<and> tp_qualifies I obs q j)"
    by (auto simp: UNTIL_def SEQ_fut_def pj)
  define D where "D = (\<lambda>w. {q. \<exists>j. (w, q, j) \<in> SEQ_fut proj ?\<alpha>' ooov\<beta> \<and> tp_qualifies I obs q j}
                          - {q. \<exists>j. (w, q, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs q j})"
  have Dchar: "\<And>w. D w = {q. (w, q) \<in> UNTIL I obs attrs ?\<alpha>' ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>}"
    unfolding D_def using until_seq by auto
  have novelcell: "\<And>w q. (w, q) \<in> UNTIL I obs attrs ?\<alpha>' ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>
      \<Longrightarrow> proj w = v \<and> (\<exists>inner pseq sats. sats_seqs v = Some (inner, pseq) \<and> inner w = Some sats)"
  proof -
    fix w q assume mem: "(w, q) \<in> UNTIL I obs attrs ?\<alpha>' ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>"
    have pin: "(w, q) \<in> UNTIL I obs attrs ?\<alpha>' ooov\<beta>"
      and pout: "(w, q) \<notin> UNTIL I obs attrs ooov\<alpha> ooov\<beta>" using mem by auto
    from pin obtain j where seqw: "(w, q, j) \<in> SEQ_fut proj ?\<alpha>' ooov\<beta>"
      and tq: "tp_qualifies I obs q j" using until_seq by blast
    have qj: "q \<le> j" and bj: "(w, j) \<in> ooov\<beta>"
      and chain: "\<forall>k\<in>{q..<j}. (proj w, k) \<in> ?\<alpha>'"
      using seqw by (auto simp: SEQ_fut_def)
    have "\<not> (\<forall>k\<in>{q..<j}. (proj w, k) \<in> ooov\<alpha>)"
    proof
      assume "\<forall>k\<in>{q..<j}. (proj w, k) \<in> ooov\<alpha>"
      hence "(w, q, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta>" using qj bj by (auto simp: SEQ_fut_def)
      hence "(w, q) \<in> UNTIL I obs attrs ooov\<alpha> ooov\<beta>" using tq until_seq by blast
      thus False using pout by simp
    qed
    then obtain k where kb: "k \<in> {q..<j}" and knot: "(proj w, k) \<notin> ooov\<alpha>" by blast
    have kin: "(proj w, k) \<in> ?\<alpha>'" using chain kb by blast
    have kvi: "(proj w, k) = (v, i)" using kin knot by auto
    have pwv: "proj w = v" and ki: "k = i" using kvi by auto
    have ij: "i < j" using kb ki by auto
    have minj: "min wm_\<alpha> wm_\<beta> \<le> j" using wmi ij by (simp add: min.coboundedI1)
    have wmq: "wm_until_op I obs (min wm_\<alpha> wm_\<beta>) \<le> q"
      by (rule UNTIL_delta_wm_core[OF wfobs qj minj tq])
    have mq: "m \<le> q" using mfr wmq by linarith
    have mj: "m \<le> j" using mq qj by simp
    from CE bj mj obtain inner pseq sats where
      cell: "sats_seqs (proj w) = Some (inner, pseq)" and innw: "inner w = Some sats" by blast
    show "proj w = v \<and> (\<exists>inner pseq sats. sats_seqs v = Some (inner, pseq) \<and> inner w = Some sats)"
      using pwv cell innw by auto
  qed
  show ?thesis
  proof (cases "sats_seqs v")
    case None
    have snd0: "snd (insert_alpha Temporal.Future v i obs I ?bi' sats_seqs) = []"
      using None by (simp add: insert_alpha_def)
    have delta0: "UNTIL I obs attrs ?\<alpha>' ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta> = {}"
    proof (rule ccontr)
      assume "UNTIL I obs attrs ?\<alpha>' ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta> \<noteq> {}"
      then obtain p where "p \<in> UNTIL I obs attrs ?\<alpha>' ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>" by auto
      then obtain w q where "(w, q) \<in> UNTIL I obs attrs ?\<alpha>' ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>"
        by (cases p) auto
      from novelcell[OF this] obtain inner pseq sats where "sats_seqs v = Some (inner, pseq)" by blast
      thus False using None by simp
    qed
    show ?thesis by (simp add: snd0 delta0)
  next
    case (Some ip0)
    obtain inner_map pseq0 where ipe0: "ip0 = (inner_map, pseq0)" by (cases ip0)
    have spv: "sats_seqs v = Some (inner_map, pseq0)" using Some ipe0 by simp
    have dom\<beta>: "set (back_index_all_\<beta> v back_index) = dom inner_map"
      using PKin[rule_format, of v v] spv by (auto split: option.splits)
    have cov: "\<And>w q. (w, q) \<in> UNTIL I obs attrs ?\<alpha>' ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>
                  \<Longrightarrow> w \<in> set (back_index_all_\<beta> v back_index)"
    proof -
      fix w q assume mem: "(w, q) \<in> UNTIL I obs attrs ?\<alpha>' ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>"
      from novelcell[OF mem] obtain inner pseq sats where
        cell: "sats_seqs v = Some (inner, pseq)" and innw: "inner w = Some sats" by blast
      have "inner = inner_map" using cell spv by simp
      hence "w \<in> dom inner_map" using innw by auto
      thus "w \<in> set (back_index_all_\<beta> v back_index)" using dom\<beta> by blast
    qed
    have RHS_eq: "(\<lambda>(w, q). output.Val q w) ` (UNTIL I obs attrs ?\<alpha>' ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>)
        = (\<Union>w\<in>set (back_index_all_\<beta> v back_index). (\<lambda>q. output.Val q w) ` (D w))"
    proof (rule set_eqI, rule iffI)
      fix x assume "x \<in> (\<lambda>(w, q). output.Val q w) ` (UNTIL I obs attrs ?\<alpha>' ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>)"
      then obtain p where xp: "x = (\<lambda>(w, q). output.Val q w) p"
        and pin: "p \<in> UNTIL I obs attrs ?\<alpha>' ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>" by blast
      obtain w q where pwq: "p = (w, q)" by (cases p)
      have xwq: "x = output.Val q w" using xp pwq by simp
      have d: "(w, q) \<in> UNTIL I obs attrs ?\<alpha>' ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>" using pin pwq by simp
      have "w \<in> set (back_index_all_\<beta> v back_index)" using d cov by blast
      moreover have "q \<in> D w" using d by (simp add: Dchar)
      ultimately show "x \<in> (\<Union>w\<in>set (back_index_all_\<beta> v back_index). (\<lambda>q. output.Val q w) ` (D w))"
        using xwq by auto
    next
      fix x assume "x \<in> (\<Union>w\<in>set (back_index_all_\<beta> v back_index). (\<lambda>q. output.Val q w) ` (D w))"
      then obtain w where w: "w \<in> set (back_index_all_\<beta> v back_index)"
        and xw: "x \<in> (\<lambda>q. output.Val q w) ` (D w)" by blast
      obtain q where qD: "q \<in> D w" and xwq: "x = output.Val q w" using xw by blast
      have dq: "(w, q) \<in> UNTIL I obs attrs ?\<alpha>' ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>" using qD by (simp add: Dchar)
      have "output.Val q w \<in> (\<lambda>(w, q). output.Val q w) ` (UNTIL I obs attrs ?\<alpha>' ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>)"
        by (rule image_eqI[OF _ dq]) simp
      thus "x \<in> (\<lambda>(w, q). output.Val q w) ` (UNTIL I obs attrs ?\<alpha>' ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>)"
        using xwq by simp
    qed
    have outp_eq: "snd (insert_alpha Temporal.Future v i obs I ?bi' sats_seqs)
        = map (\<lambda>w. (w, snd (update_alpha_sats Temporal.Future
              (case inner_map w of None \<Rightarrow> Sats [] [] | Some x \<Rightarrow> x) (List.insert i pseq0) obs I)))
            (back_index_all_\<beta> v back_index)"
      using spv by (simp add: insert_alpha_def Let_def case_prod_beta comp_def)
    obtain psF where dF: "distinct psF" and sF: "set psF = {j. (v, j) \<in> ooov\<alpha>}"
      using slot_ghost_exists[OF fin] by blast
    have perw: "\<And>w. w \<in> set (back_index_all_\<beta> v back_index) \<Longrightarrow>
        set (snd (update_alpha_sats Temporal.Future
              (case inner_map w of None \<Rightarrow> Sats [] [] | Some x \<Rightarrow> x) (List.insert i pseq0) obs I)) = D w"
    proof -
      fix w assume w: "w \<in> set (back_index_all_\<beta> v back_index)"
      from back_index_all_\<beta>_mem[OF w] obtain vals where
        vbs: "(v, vals) \<in> set back_index" and wbs: "w \<in> set vals" by blast
      have pw: "v = proj w" using BIproj vbs wbs by fastforce
      have spw: "sats_seqs (proj w) = Some (inner_map, pseq0)" using spv pw by simp
      define sw where "sw = (case inner_map w of None \<Rightarrow> Sats [] [] | Some x \<Rightarrow> x)"
      have wfsw: "wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> w sw"
        unfolding sw_def by (rule wf_untili_gc_cell_live_at[OF wf spw])
      have bridge: "update_alpha_sats Temporal.Future sw (List.insert i pseq0) obs I
                  = update_alpha_sats Temporal.Future sw (List.insert i psF) obs I"
        unfolding sw_def by (rule insert_alpha_cell_bridge[OF wf sm spv pw dF sF mi])
      have dF': "distinct (List.insert i psF)" using dF by simp
      have invF: "set (List.insert i psF) = {k. (proj w, k) \<in> ?\<alpha>'}" using sF pw by auto
      have invF': "set (List.insert i psF) = {k. (proj w, k) \<in> insert (proj w, i) ooov\<alpha>}"
        using invF pw by simp
      have novelw: "\<And>q j. (w, q, j) \<in> SEQ_fut proj ?\<alpha>' ooov\<beta> \<Longrightarrow> tp_qualifies I obs q j
                      \<Longrightarrow> (w, q, j) \<notin> SEQ_fut proj ooov\<alpha> ooov\<beta> \<Longrightarrow> m \<le> q"
      proof -
        fix q j assume seqw: "(w, q, j) \<in> SEQ_fut proj ?\<alpha>' ooov\<beta>"
          and tq: "tp_qualifies I obs q j" and notold: "(w, q, j) \<notin> SEQ_fut proj ooov\<alpha> ooov\<beta>"
        have qj: "q \<le> j" and bj: "(w, j) \<in> ooov\<beta>"
          and chain: "\<forall>k\<in>{q..<j}. (proj w, k) \<in> ?\<alpha>'"
          using seqw by (auto simp: SEQ_fut_def)
        have "\<not> (\<forall>k\<in>{q..<j}. (proj w, k) \<in> ooov\<alpha>)"
        proof
          assume "\<forall>k\<in>{q..<j}. (proj w, k) \<in> ooov\<alpha>"
          hence "(w, q, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta>" using qj bj by (auto simp: SEQ_fut_def)
          thus False using notold by simp
        qed
        then obtain k where kb: "k \<in> {q..<j}" and knot: "(proj w, k) \<notin> ooov\<alpha>" by blast
        have "(proj w, k) \<in> ?\<alpha>'" using chain kb by blast
        hence ki: "k = i" using knot by (auto simp: pw[symmetric])
        have ij: "i < j" using kb ki by auto
        have minj: "min wm_\<alpha> wm_\<beta> \<le> j" using wmi ij by (simp add: min.coboundedI1)
        have "wm_until_op I obs (min wm_\<alpha> wm_\<beta>) \<le> q"
          by (rule UNTIL_delta_wm_core[OF wfobs qj minj tq])
        thus "m \<le> q" using mfr by linarith
      qed
      have heart: "wf_Sats_fut_live m proj I obs (insert (proj w, i) ooov\<alpha>) ooov\<beta> w
          (fst (update_alpha_sats Temporal.Future sw (List.insert i psF) obs I))"
        by (rule wf_Sats_fut_live_update_alpha_sats_insert[where i = i, OF wfobs wfsw invF' dF' mi])
      have wfres: "wf_Sats_fut_live m proj I obs ?\<alpha>' ooov\<beta> w
          (fst (update_alpha_sats Temporal.Future sw (List.insert i psF) obs I))"
        using heart pw by simp
      have outg: "set (snd (update_alpha_sats Temporal.Future sw (List.insert i psF) obs I))
          = {q. \<exists>j. (w, q, j) \<in> SEQ_fut proj ?\<alpha>' ooov\<beta> \<and> tp_qualifies I obs q j}
            - {q. \<exists>j. (w, q, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs q j}"
        by (rule update_alpha_sats_out_fut_live[OF wfobs wfsw invF dF' subset_insertI novelw wfres])
      show "set (snd (update_alpha_sats Temporal.Future
              (case inner_map w of None \<Rightarrow> Sats [] [] | Some x \<Rightarrow> x) (List.insert i pseq0) obs I)) = D w"
        using outg bridge by (simp add: sw_def D_def)
    qed
    have lhsS: "set (List.maps (\<lambda>(w, is). map (\<lambda>q. output.Val q w) is)
                  (snd (insert_alpha Temporal.Future v i obs I ?bi' sats_seqs)))
        = (\<Union>w\<in>set (back_index_all_\<beta> v back_index). (\<lambda>q. output.Val q w) ` set (snd (update_alpha_sats Temporal.Future
              (case inner_map w of None \<Rightarrow> Sats [] [] | Some x \<Rightarrow> x) (List.insert i pseq0) obs I)))"
      unfolding outp_eq by (auto simp: case_prod_beta)
    have lhsD: "(\<Union>w\<in>set (back_index_all_\<beta> v back_index). (\<lambda>q. output.Val q w) ` set (snd (update_alpha_sats Temporal.Future
              (case inner_map w of None \<Rightarrow> Sats [] [] | Some x \<Rightarrow> x) (List.insert i pseq0) obs I)))
        = (\<Union>w\<in>set (back_index_all_\<beta> v back_index). (\<lambda>q. output.Val q w) ` (D w))"
    proof (rule SUP_cong[OF refl])
      fix w assume w: "w \<in> set (back_index_all_\<beta> v back_index)"
      show "(\<lambda>q. output.Val q w) ` set (snd (update_alpha_sats Temporal.Future
              (case inner_map w of None \<Rightarrow> Sats [] [] | Some x \<Rightarrow> x) (List.insert i pseq0) obs I))
          = (\<lambda>q. output.Val q w) ` (D w)"
        using perw[OF w] by simp
    qed
    show ?thesis using lhsS lhsD RHS_eq by simp
  qed
qed

text \<open>=== the GC'd positive Until operator: byte-identical to \<open>until_op\<close> except the Adv branch
  runs the positive run-retention cleaner at the (new) emitted watermark minus one — exactly the
  \<open>neg_until_op\<close> Adv pattern, minus the extend leg (positive Adv creates no verdicts).  Defined
  HERE (not by editing Until.thy) so nothing downstream re-elaborates; Correct.thy will build
  Until with this operator. ===\<close>

primcorec until_op :: "(2 \<Rightarrow> tp) \<Rightarrow> ('a list \<Rightarrow> 'a list) \<Rightarrow> Interval.\<I> \<Rightarrow> obs_seq \<Rightarrow> (2 \<Rightarrow> nat list) \<Rightarrow> ('a list \<times> 'a list list) list \<Rightarrow> 'a \<alpha>_\<beta>_mapping \<Rightarrow> 'a binary_operator" where
  "until_op f proj I obs attrs back_index sats_seqs = Op (\<lambda>i. case i of 
     input.Val k i v \<Rightarrow> (if k=1 
      then (let back_index = back_index_add_\<alpha> v back_index;
                (sats_seqs, output) = insert_alpha Temporal.Future v i obs I back_index sats_seqs
             in (List.maps (\<lambda>(v, is). map (\<lambda>i. output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) output, until_op f proj I obs attrs back_index sats_seqs)) 
      else (let \<alpha>_key = proj v;
                back_index = back_index_add_\<beta> \<alpha>_key v back_index;
                (sats_seqs, output) = insert_beta Temporal.Future \<alpha>_key v i I obs sats_seqs
             in (map (\<lambda>i. output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) output, until_op f proj I obs attrs back_index sats_seqs)))
   |  input.TS i t \<Rightarrow> (let obs' = insert_into_obsseq i t obs;
                         (sats_seqs, output) = insert_time Temporal.Future i obs' I back_index sats_seqs
                      in (List.maps (\<lambda>(v, is). map (\<lambda>i. output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) output, until_op f proj I obs' attrs back_index sats_seqs))
   | input.Adv k i  \<Rightarrow> (let f' = f(k := i);
                m_old = wm_until_op I obs (min (f 1) (f 2));
                m_new = wm_until_op I obs (min (f' 1) (f' 2));
                adv = if m_old < m_new then [output.Adv m_new] else [];
                (back_index', sats_seqs') = clean_up_temporal_fut_pos (m_new - 1) I obs back_index sats_seqs
            in (adv, until_op f' proj I obs attrs back_index' sats_seqs'))
)"

(* ============================================================================
   TS-input operator trio at the GC invariant - DRAFT, ready to append to
   UntilGC.thy (after insert_alpha_gc_out_fut, before the operator/capstone).

   Port of the base TS machinery
     wf_untili_insert_time   @Until.thy:11057
     insert_time_seqmax_fut  @Until.thy:12105
     insert_time_out_fut     @Until.thy:11277
   to wf_untili_gc (UntilGC.thy:109), consumed by the until_op_step_TS
   analogue in the forthcoming GC capstone.

   Design points (mirror the proven beta/alpha GC waves in this file):
   - insert_time (Temporal.thy:433) does NOT touch pseqs (each alpha-entry
     keeps its stored pseq verbatim) and update_sats_time takes NO pseq
     argument - so the retained-set conjunct carries unchanged, and the
     per-cell lemmas' FULL-slot inv'/dist' side facts are discharged at a
     GHOST full-slot list (slot_ghost_exists, needs fin: finite ooov_alpha).
   - the base's wf_back_index/sats_dom_ok derivations are replaced by the
     GC invariant's own None-branch (dom facts), dom-conjunct
     (set (back_index_all_beta a bi) = dom inner => inner total on the
     back index), and cell-existence conjunct CE (m-live beta anchors).
   - per-cell legs: wf_Sats_fut_live_update_sats_time (UntilGC.thy:2849),
     update_sats_time_seqmax_live_fut (UntilGC.thy:2443),
     update_time_out_gc_fut (UntilGC.thy:3131).
   - the out lemma additionally needs the ts-exactness hypotheses
     exJ/exFr/exM that update_time_out_gc_fut demands, plus
     neguntil_full_below_fr_eq (UntilGC.thy:3109) for the sub-frontier
     witness isolation in the RHS->LHS direction (dead cells were GC'd, so
     TS-delta outputs anchored ONLY below m must be impossible).
     TS does NOT move the frontier: same m on both sides everywhere.
   ============================================================================ *)

(* ===== 1. wf preservation ===== *)

text \<open>Port of \<open>wf_untili_insert_time\<close>@Until.thy:11057 to \<open>wf_untili_gc\<close>.  The per-cell
  leg is the transplanted \<open>wf_Sats_fut_live_update_sats_time\<close> applied AT THE GHOST full-slot
  list (\<open>slot_ghost_exists\<close>; the stored pseq is only the m-retained set); its \<open>afr\<close>/\<open>pfr\<close>
  side conditions are conjuncts 10/11 of the live per-cell invariant itself.  The base's
  \<open>sats_dom_ok\<close>/\<open>wf_back_index\<close> steps (Until.thy:11099/11133-11135, using the DROPPED image
  equations) are replaced by the invariant's None-branch, the dom-conjunct (which makes the
  inner map TOTAL on \<open>back_index_all_\<beta>\<close>, so the base's False-derivation for None-inner cells
  becomes a direct totality argument), and the CE conjunct.  pseqs are untouched by
  \<open>insert_time\<close>, so distinctness and the m-retained equation carry verbatim; \<open>m\<close> is unchanged
  (TS does not move the frontier).\<close>
lemma wf_untili_gc_insert_time:
  assumes wf:     "wf_untili_gc m wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
      and fin:    "finite ooov\<alpha>"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and sm:     "sats_maximal_fut proj ooov\<alpha> sats_seqs"
  shows "wf_untili_gc m wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs' attrs back_index
           (fst (insert_time Temporal.Future tp obs' I back_index sats_seqs))"
proof -
  let ?ss' = "fst (insert_time Temporal.Future tp obs' I back_index sats_seqs)"
  note wfd = wf[unfolded wf_untili_gc_def]
  have wfobs: "wf_obs_seq obs" using wfd by blast
  from wfd have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
          wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
        \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> (\<forall>k. i < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ooov\<alpha>))})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index
        \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> (\<forall>k. i < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ooov\<alpha>))} = {}"
    by meson
  have CE: "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> m \<le> j \<longrightarrow>
      (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats)"
    using wfd by blast
  have BIproj: "\<forall>(a, bs)\<in>set back_index. \<forall>b\<in>set bs. a = proj b" using wfd by blast
  have DBA: "distinct (back_index_all_\<alpha> back_index)" using wfd by blast
  have Sobs': "wf_obs_seq obs'" unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  have PK': "\<forall>\<alpha>_key \<beta>_key. case ?ss' \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
          wf_Sats_fut_live m proj I obs' ooov\<alpha> ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
        \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> (\<forall>k. i < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ooov\<alpha>))})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index
        \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> (\<forall>k. i < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ooov\<alpha>))} = {}"
  proof (intro allI)
    fix \<alpha>_key \<beta>_key
    show "case ?ss' \<alpha>_key of
        Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
          Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
            wf_Sats_fut_live m proj I obs' ooov\<alpha> ooov\<beta> \<beta>_key sats
        | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
          \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
          \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> (\<forall>k. i < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ooov\<alpha>))})
      | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index
          \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> (\<forall>k. i < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ooov\<alpha>))} = {}"
    proof (cases "sats_seqs \<alpha>_key")
      case None
      have nbi: "\<alpha>_key \<notin> fst ` set back_index"
        using PKin[rule_format, of \<alpha>_key \<beta>_key] None by (auto split: option.splits)
      have rete: "{i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> (\<forall>k. i < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ooov\<alpha>))} = {}"
        using PKin[rule_format, of \<alpha>_key \<beta>_key] None by (auto split: option.splits)
      have "?ss' \<alpha>_key = None" using nbi by (simp add: insert_time_dom_fut)
      thus ?thesis using nbi rete by simp
    next
      case Some2: (Some ip)
      obtain inner pseq where sq: "sats_seqs \<alpha>_key = Some (inner, pseq)"
        using Some2 by (cases ip) auto
      have vkey: "distinct pseq \<and> (case inner \<beta>_key of
          Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
            wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
        | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
          \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
          \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> (\<forall>k. i < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ooov\<alpha>))})"
        using PKin[rule_format, of \<alpha>_key \<beta>_key] sq by simp
      have m\<alpha>: "\<alpha>_key \<in> fst ` set back_index" using vkey by blast
      have dome: "set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner" using vkey by blast
      define inn where "inn = map_of (zip (back_index_all_\<beta> \<alpha>_key back_index)
              (map (\<lambda>\<beta>. fst (case inner \<beta> of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Future sats obs' I))
                   (back_index_all_\<beta> \<alpha>_key back_index)))"
      have look: "?ss' \<alpha>_key = Some (inn, pseq)"
        unfolding inn_def by (rule insert_time_lookup_fut[where sats_seqs=sats_seqs and \<alpha>_key=\<alpha>_key, OF sq m\<alpha>])
      have dom': "set (back_index_all_\<beta> \<alpha>_key back_index) = dom inn"
        unfolding inn_def dom_def by (auto simp: map_of_zip_map split: if_splits)
      have innercase: "case inn \<beta>_key of
          Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
            wf_Sats_fut_live m proj I obs' ooov\<alpha> ooov\<beta> \<beta>_key sats
        | None \<Rightarrow> True"
      proof (cases "\<beta>_key \<in> set (back_index_all_\<beta> \<alpha>_key back_index)")
        case True
        have iv: "inn \<beta>_key = Some (fst (case inner \<beta>_key of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Future sats obs' I))"
          unfolding inn_def using True by (simp add: map_of_zip_map)
        have "\<beta>_key \<in> dom inner" using True dome by blast
        then obtain sats0 where bs0: "inner \<beta>_key = Some sats0" by blast
        have \<beta>in: "\<beta>_key \<in> fst ` ooov\<beta>" and p\<beta>: "\<alpha>_key = proj \<beta>_key"
          and wfs0: "wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats0"
          using vkey bs0 by (auto split: option.splits)
        have am: "active_seq_maximal_fut proj ooov\<alpha> \<beta>_key sats0"
          using sm[unfolded sats_maximal_fut_def] sq bs0 by blast
        have pm: "parked_seq_maximal_fut proj ooov\<alpha> \<beta>_key sats0"
          using sm[unfolded sats_maximal_fut_def] sq bs0 by blast
        obtain psF where dF: "distinct psF" and sF: "set psF = {j. (proj \<beta>_key, j) \<in> ooov\<alpha>}"
          using slot_ghost_exists[OF fin] by blast
        have afr: "\<forall>s\<in>set (active sats0). m \<le> highest_tp s"
          using wfs0 by (simp add: wf_Sats_fut_live_def)
        have pfr: "\<forall>s\<in>set (parked sats0). m \<le> beta_tp s"
          using wfs0 by (simp add: wf_Sats_fut_live_def)
        have wfnew: "wf_Sats_fut_live m proj I obs' ooov\<alpha> ooov\<beta> \<beta>_key
                (fst (update_sats_time Temporal.Future sats0 obs' I))"
          by (rule wf_Sats_fut_live_update_sats_time[OF wfs0 obs' wfobs notlit tslo tshi am pm sF dF afr pfr])
        show ?thesis unfolding iv using bs0 \<beta>in p\<beta> wfnew by simp
      next
        case False
        have iv: "inn \<beta>_key = None" unfolding inn_def using False by (simp add: map_of_zip_map)
        show ?thesis unfolding iv by simp
      qed
      have "distinct pseq \<and> (case inn \<beta>_key of
          Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
            wf_Sats_fut_live m proj I obs' ooov\<alpha> ooov\<beta> \<beta>_key sats
        | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
          \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inn
          \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> (\<forall>k. i < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ooov\<alpha>))})"
        using vkey innercase m\<alpha> dom' by blast
      thus ?thesis unfolding look by simp
    qed
  qed
  have CE': "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> m \<le> j \<longrightarrow>
      (\<exists>inner pseq sats. ?ss' (proj b) = Some (inner, pseq) \<and> inner b = Some sats)"
  proof (intro allI impI, elim conjE)
    fix b j assume bj: "(b, j) \<in> ooov\<beta>" and mj: "m \<le> j"
    obtain inner0 pseq0 sats0 where sq: "sats_seqs (proj b) = Some (inner0, pseq0)"
      and bs: "inner0 b = Some sats0" using CE bj mj by blast
    have m\<alpha>: "proj b \<in> fst ` set back_index"
      using PKin[rule_format, of "proj b" b] sq by (auto split: option.splits)
    have dome: "set (back_index_all_\<beta> (proj b) back_index) = dom inner0"
      using PKin[rule_format, of "proj b" b] sq by (auto split: option.splits)
    define inn where "inn = map_of (zip (back_index_all_\<beta> (proj b) back_index)
            (map (\<lambda>\<beta>. fst (case inner0 \<beta> of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Future sats obs' I))
                 (back_index_all_\<beta> (proj b) back_index)))"
    have look: "?ss' (proj b) = Some (inn, pseq0)"
      unfolding inn_def by (rule insert_time_lookup_fut[where sats_seqs=sats_seqs and \<alpha>_key="proj b", OF sq m\<alpha>])
    have bin: "b \<in> set (back_index_all_\<beta> (proj b) back_index)"
      using dome bs by (auto simp: dom_def)
    have "inn b = Some (fst (case inner0 b of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Future sats obs' I))"
      unfolding inn_def using bin by (simp add: map_of_zip_map)
    hence "inn b = Some (fst (update_sats_time Temporal.Future sats0 obs' I))" using bs by simp
    thus "\<exists>inner pseq sats. ?ss' (proj b) = Some (inner, pseq) \<and> inner b = Some sats"
      using look by blast
  qed
  show ?thesis unfolding wf_untili_gc_def
  proof (intro conjI)
    show "f (1::2) = wm_\<alpha>" using wfd by blast
    show "f (2::2) = wm_\<beta>" using wfd by blast
    show "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)" using wfd by blast
    show "wf_obs_seq obs'" by (rule Sobs')
    show "attrs (1::2) = fv_tra \<alpha>" using wfd by blast
    show "attrs (2::2) = fv_tra \<beta>" using wfd by blast
    show "FV_tra \<alpha> \<subseteq> FV_tra \<beta>" using wfd by blast
    show "length (attrs 1) \<le> length (attrs 2)" using wfd by blast
    show "distinct (attrs 1)" using wfd by blast
    show "distinct (attrs 2)" using wfd by blast
    show "\<forall>(a, bs)\<in>set back_index. \<forall>b\<in>set bs. a = proj b" by (rule BIproj)
    show "distinct (back_index_all_\<alpha> back_index)" by (rule DBA)
    show "\<forall>\<alpha>_key \<beta>_key. case ?ss' \<alpha>_key of
        Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
          Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
            wf_Sats_fut_live m proj I obs' ooov\<alpha> ooov\<beta> \<beta>_key sats
        | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
          \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
          \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> (\<forall>k. i < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ooov\<alpha>))})
      | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index
          \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> (\<forall>k. i < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ooov\<alpha>))} = {}"
      by (rule PK')
    show "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> m \<le> j \<longrightarrow>
        (\<exists>inner pseq sats. ?ss' (proj b) = Some (inner, pseq) \<and> inner b = Some sats)"
      by (rule CE')
  qed
qed

(* ===== 2. seq-maximality preservation ===== *)

text \<open>Port of \<open>insert_time_seqmax_fut\<close>@Until.thy:12105 to the GC invariant, in the GC-wave
  in/out form (\<open>sats_maximal_fut\<close> in, \<open>sats_maximal_fut\<close> out, matching
  \<open>insert_beta_gc_seqmax_fut\<close>/\<open>insert_alpha_gc_seqmax_fut\<close>).  The per-cell piece is the
  transplanted \<open>update_sats_time_seqmax_live_fut\<close> at the ghost full-slot list; \<open>ooov\<alpha>\<close> is
  unchanged by a TS input, so maximality is preserved verbatim.  NOTE: the obs-insert side
  conditions (obs'/notlit/tslo/tshi) are vestigial here - the per-cell lemma is obs'-free -
  but are kept so the capstone can pass one uniform hypothesis bundle to all three trio
  members, mirroring the base \<open>until_op_steps\<close> TS case (Until.thy:12593-12604).\<close>
lemma insert_time_gc_seqmax_fut:
  assumes wf:     "wf_untili_gc m wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
      and fin:    "finite ooov\<alpha>"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and sm:     "sats_maximal_fut proj ooov\<alpha> sats_seqs"
  shows "sats_maximal_fut proj ooov\<alpha> (fst (insert_time Temporal.Future tp obs' I back_index sats_seqs))"
proof -
  let ?ss' = "fst (insert_time Temporal.Future tp obs' I back_index sats_seqs)"
  note wfd = wf[unfolded wf_untili_gc_def]
  from wfd have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
          wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
        \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> (\<forall>k. i < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ooov\<alpha>))})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index
        \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> (\<forall>k. i < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ooov\<alpha>))} = {}"
    by meson
  have key: "\<And>\<alpha>_key inner pseq \<beta>_key sats. ?ss' \<alpha>_key = Some (inner, pseq) \<Longrightarrow> inner \<beta>_key = Some sats \<Longrightarrow>
               active_seq_maximal_fut proj ooov\<alpha> \<beta>_key sats \<and> parked_seq_maximal_fut proj ooov\<alpha> \<beta>_key sats"
  proof -
    fix \<alpha>_key inner pseq \<beta>_key sats
    assume look': "?ss' \<alpha>_key = Some (inner, pseq)" and inn': "inner \<beta>_key = Some sats"
    have a_some: "sats_seqs \<alpha>_key \<noteq> None"
    proof
      assume n: "sats_seqs \<alpha>_key = None"
      have "\<alpha>_key \<notin> fst ` set back_index"
        using PKin[rule_format, of \<alpha>_key \<beta>_key] n by (auto split: option.splits)
      hence "?ss' \<alpha>_key = None" by (simp add: insert_time_dom_fut)
      thus False using look' by simp
    qed
    then obtain old_inner opseq where sq: "sats_seqs \<alpha>_key = Some (old_inner, opseq)" by auto
    have m\<alpha>: "\<alpha>_key \<in> fst ` set back_index"
      using PKin[rule_format, of \<alpha>_key \<beta>_key] sq by (auto split: option.splits)
    define inn where "inn = map_of (zip (back_index_all_\<beta> \<alpha>_key back_index)
            (map (\<lambda>\<beta>. fst (case old_inner \<beta> of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Future sats obs' I))
                 (back_index_all_\<beta> \<alpha>_key back_index)))"
    have look: "?ss' \<alpha>_key = Some (inn, opseq)"
      unfolding inn_def by (rule insert_time_lookup_fut[where sats_seqs=sats_seqs and \<alpha>_key=\<alpha>_key, OF sq m\<alpha>])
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
    show "active_seq_maximal_fut proj ooov\<alpha> \<beta>_key sats \<and> parked_seq_maximal_fut proj ooov\<alpha> \<beta>_key sats"
    proof (cases "old_inner \<beta>_key")
      case None
      thus ?thesis using sats_eq by (simp add: active_seq_maximal_fut_def parked_seq_maximal_fut_def)
    next
      case Some2: (Some os)
      have wfos: "wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> \<beta>_key os"
        using PKin[rule_format, of \<alpha>_key \<beta>_key] sq Some2 by (auto split: option.splits)
      have amos: "active_seq_maximal_fut proj ooov\<alpha> \<beta>_key os"
        using sm[unfolded sats_maximal_fut_def] sq Some2 by blast
      have pmos: "parked_seq_maximal_fut proj ooov\<alpha> \<beta>_key os"
        using sm[unfolded sats_maximal_fut_def] sq Some2 by blast
      obtain psF where dF: "distinct psF" and sF: "set psF = {j. (proj \<beta>_key, j) \<in> ooov\<alpha>}"
        using slot_ghost_exists[OF fin] by blast
      have se: "sats = fst (update_sats_time Temporal.Future os obs' I)" using sats_eq Some2 by simp
      show ?thesis unfolding se
        by (rule update_sats_time_seqmax_live_fut[OF wfos amos pmos sF dF])
    qed
  qed
  show ?thesis unfolding sats_maximal_fut_def using key by blast
qed

lemma insert_time_gc_out_fut:
  assumes wf:     "wf_untili_gc m wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
      and fin:    "finite ooov\<alpha>"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and sm:     "sats_maximal_fut proj ooov\<alpha> sats_seqs"
      and exJ:    "\<And>j. j < m \<Longrightarrow> snd (approximate_ts j obs) = enat (fst (approximate_ts j obs))"
      and exFr:   "0 < m \<Longrightarrow> snd (approximate_ts m obs) = enat (fst (approximate_ts m obs))"
      and exM:    "0 < m \<Longrightarrow> (\<And>p. enat (fst (approximate_ts p obs)) \<le> enat (fst (approximate_ts m obs)) + right I \<Longrightarrow> snd (approximate_ts p obs) = enat (fst (approximate_ts p obs)))"
  shows "set (List.maps (\<lambda>(w, is). map (\<lambda>mm. output.Val mm w) is) (snd (insert_time Temporal.Future tp obs' I back_index sats_seqs)))
       = (\<lambda>(w, mm). output.Val mm w) ` (UNTIL I obs' attrs ooov\<alpha> ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>)"
proof -
  note wfd = wf[unfolded wf_untili_gc_def]
  have Sobs: "wf_obs_seq obs" using wfd by blast
  from wfd have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
          wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
        \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> (\<forall>k. i < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ooov\<alpha>))})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index
        \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> (\<forall>k. i < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ooov\<alpha>))} = {}"
    by meson
  have CE: "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> m \<le> j \<longrightarrow>
      (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats)"
    using wfd by blast
  have S3: "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)" using wfd by blast
  have S5: "attrs (1::2) = fv_tra \<alpha>" using wfd by blast
  have S6: "attrs (2::2) = fv_tra \<beta>" using wfd by blast
  have pj: "perm_tuple (attrs 2) (attrs 1) = proj" using S3 S5 S6 by simp
  have Sobs': "wf_obs_seq obs'" unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF Sobs notlit tslo tshi])
  have until_seq: "\<And>w mm obs0. ((w, mm) \<in> UNTIL I obs0 attrs ooov\<alpha> ooov\<beta>)
        = (\<exists>j. (w, mm, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs0 mm j)"
    by (auto simp: UNTIL_def SEQ_fut_def pj)
  define D where "D = (\<lambda>w. {mm. \<exists>j. (w, mm, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs' mm j}
                          - {mm. \<exists>j. (w, mm, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs mm j})"
  have Dchar: "\<And>w mm. (mm \<in> D w) = ((w, mm) \<in> UNTIL I obs' attrs ooov\<alpha> ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>)"
    unfolding D_def using until_seq by auto
  have covb: "\<And>w mm. (w, mm) \<in> UNTIL I obs' attrs ooov\<alpha> ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta> \<Longrightarrow> w \<in> fst ` ooov\<beta>"
  proof -
    fix w mm assume "(w, mm) \<in> UNTIL I obs' attrs ooov\<alpha> ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>"
    hence "(w, mm) \<in> UNTIL I obs' attrs ooov\<alpha> ooov\<beta>" by auto
    then obtain j where "(w, mm, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta>" using until_seq by blast
    thus "w \<in> fst ` ooov\<beta>" by (force simp: SEQ_fut_def image_iff)
  qed
  have RHS_eq: "(\<lambda>(w, mm). output.Val mm w) ` (UNTIL I obs' attrs ooov\<alpha> ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>)
      = (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>mm. output.Val mm w) ` (D w))"
  proof (rule set_eqI, rule iffI)
    fix x assume "x \<in> (\<lambda>(w, mm). output.Val mm w) ` (UNTIL I obs' attrs ooov\<alpha> ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>)"
    then obtain w mm where xwm: "x = output.Val mm w" and d: "(w, mm) \<in> UNTIL I obs' attrs ooov\<alpha> ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>" by auto
    have "w \<in> fst ` ooov\<beta>" using d covb by blast
    moreover have "mm \<in> D w" using d by (simp add: Dchar)
    ultimately show "x \<in> (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>mm. output.Val mm w) ` (D w))" using xwm by auto
  next
    fix x assume "x \<in> (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>mm. output.Val mm w) ` (D w))"
    then obtain w mm where mD: "mm \<in> D w" and xwm: "x = output.Val mm w" by blast
    hence "(w, mm) \<in> UNTIL I obs' attrs ooov\<alpha> ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>" by (simp add: Dchar)
    thus "x \<in> (\<lambda>(w, mm). output.Val mm w) ` (UNTIL I obs' attrs ooov\<alpha> ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>)" using xwm by auto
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
    by (smt (verit, del_insts) case_prod_unfold comp_def
        map_eq_conv nn option.simps(5) snd_conv)
  have perw: "\<And>\<alpha>k \<beta>k inner pseq sats. sats_seqs \<alpha>k = Some (inner, pseq) \<Longrightarrow> inner \<beta>k = Some sats \<Longrightarrow>
        set (snd (update_sats_time Temporal.Future sats obs' I)) = D \<beta>k"
  proof -
    fix \<alpha>k \<beta>k inner pseq sats assume sq: "sats_seqs \<alpha>k = Some (inner, pseq)" and bs: "inner \<beta>k = Some sats"
    have wfs: "wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> \<beta>k sats"
      using PKin[rule_format, of \<alpha>k \<beta>k] sq bs by (auto split: option.splits)
    have am: "active_seq_maximal_fut proj ooov\<alpha> \<beta>k sats"
      using sm[unfolded sats_maximal_fut_def] sq bs by blast
    have pm: "parked_seq_maximal_fut proj ooov\<alpha> \<beta>k sats"
      using sm[unfolded sats_maximal_fut_def] sq bs by blast
    obtain psF where dF: "distinct psF" and sF: "set psF = {k. (proj \<beta>k, k) \<in> ooov\<alpha>}"
      using slot_ghost_exists[OF fin] by blast
    show "set (snd (update_sats_time Temporal.Future sats obs' I)) = D \<beta>k"
      unfolding D_def by (rule update_time_out_gc_fut[OF wfs obs' Sobs notlit tslo tshi am pm sF dF exJ exFr exM])
  qed
  have lhs_eq: "set (List.maps (\<lambda>(w, is). map (\<lambda>mm. output.Val mm w) is) (snd (insert_time Temporal.Future tp obs' I back_index sats_seqs)))
      = (\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index). \<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index).
           (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. output.Val mm \<beta>k) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Future sats obs' I)) | None \<Rightarrow> {}))"
  proof -
    have "set (List.maps (\<lambda>(w, is). map (\<lambda>mm. output.Val mm w) is) (snd (insert_time Temporal.Future tp obs' I back_index sats_seqs)))
        = (\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index). set (List.maps (\<lambda>(w, is). map (\<lambda>mm. output.Val mm w) is) (case sats_seqs \<alpha>k of None \<Rightarrow> [] | Some (inner, pseq) \<Rightarrow> zip (back_index_all_\<beta> \<alpha>k back_index) (map (\<lambda>\<beta>k. snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Future sats obs' I)) (back_index_all_\<beta> \<alpha>k back_index)))))"
      unfolding outp_eq maps_concat by (simp add: image_image)
    also have "... = (\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index). \<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index). (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. output.Val mm \<beta>k) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Future sats obs' I)) | None \<Rightarrow> {}))"
    proof (rule SUP_cong[OF refl])
      fix \<alpha>k assume "\<alpha>k \<in> set (back_index_all_\<alpha> back_index)"
      show "set (List.maps (\<lambda>(w, is). map (\<lambda>mm. output.Val mm w) is) (case sats_seqs \<alpha>k of None \<Rightarrow> [] | Some (inner, pseq) \<Rightarrow> zip (back_index_all_\<beta> \<alpha>k back_index) (map (\<lambda>\<beta>k. snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Future sats obs' I)) (back_index_all_\<beta> \<alpha>k back_index))))
          = (\<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index). (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. output.Val mm \<beta>k) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Future sats obs' I)) | None \<Rightarrow> {}))"
      proof (cases "sats_seqs \<alpha>k")
        case None thus ?thesis by simp
      next
        case Some2: (Some ip)
        obtain inner pseq where ip: "ip = (inner, pseq)" by fastforce
        have "set (List.maps (\<lambda>(w, is). map (\<lambda>mm. output.Val mm w) is) (zip (back_index_all_\<beta> \<alpha>k back_index) (map (\<lambda>\<beta>k. snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Future sats obs' I)) (back_index_all_\<beta> \<alpha>k back_index))))
            = (\<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index). (\<lambda>mm. output.Val mm \<beta>k) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Future sats obs' I)))"
          by (rule set_maps_zip_map[where g=\<open>\<lambda>w mm. output.Val mm w\<close> and h=\<open>\<lambda>\<beta>k. snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Future sats obs' I)\<close>])
        thus ?thesis unfolding Some2 ip by simp
      qed
    qed
    finally show ?thesis .
  qed
  have lhsD: "(\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index). \<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index).
           (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. output.Val mm \<beta>k) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Future sats obs' I)) | None \<Rightarrow> {}))
      = (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>mm. output.Val mm w) ` (D w))"
  proof (rule set_eqI, rule iffI)
    fix x assume "x \<in> (\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index). \<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index).
           (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. output.Val mm \<beta>k) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Future sats obs' I)) | None \<Rightarrow> {}))"
    then obtain \<alpha>k \<beta>k where ak: "\<alpha>k \<in> set (back_index_all_\<alpha> back_index)" and bk: "\<beta>k \<in> set (back_index_all_\<beta> \<alpha>k back_index)"
      and xin: "x \<in> (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. output.Val mm \<beta>k) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Future sats obs' I)) | None \<Rightarrow> {})" by blast
    then obtain inner pseq where sq: "sats_seqs \<alpha>k = Some (inner, pseq)" by (cases "sats_seqs \<alpha>k") auto
    show "x \<in> (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>mm. output.Val mm w) ` (D w))"
    proof (cases "inner \<beta>k")
      case None thus ?thesis using xin sq by simp
    next
      case Some2: (Some sats)
      have "\<beta>k \<in> fst ` ooov\<beta>" using PKin[rule_format, of \<alpha>k \<beta>k] sq Some2 by (auto split: option.splits)
      moreover have "x \<in> (\<lambda>mm. output.Val mm \<beta>k) ` (D \<beta>k)" using xin sq Some2 perw[OF sq Some2] by simp
      ultimately show ?thesis by auto
    qed
  next
    fix x assume "x \<in> (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>mm. output.Val mm w) ` (D w))"
    then obtain w m0 where w: "w \<in> fst ` ooov\<beta>" and m0D: "m0 \<in> D w" and xwm: "x = output.Val m0 w" by blast
    have m0new: "\<exists>j. (w, m0, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs' m0 j"
      and m0notold: "\<not> (\<exists>j. (w, m0, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs m0 j)"
      using m0D unfolding D_def by auto
    from m0new obtain j where jseq: "(w, m0, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta>" and jqual': "tp_qualifies I obs' m0 j" by blast
    have jm0: "m0 \<le> j" using jseq by (simp add: SEQ_fut_def)
    have mj: "m \<le> j"
    proof (rule ccontr)
      assume "\<not> m \<le> j" hence jlt: "j < m" by simp
      have "tp_qualifies I obs' m0 j = tp_qualifies I obs m0 j"
        by (rule neguntil_full_below_fr_eq[OF Sobs notlit tslo tshi exJ obs' jm0 jlt])
      hence "tp_qualifies I obs m0 j" using jqual' by simp
      thus False using jseq m0notold by blast
    qed
    have jbeta: "(w, j) \<in> ooov\<beta>" using jseq by (simp add: SEQ_fut_def)
    then obtain inner pseq sats where sq: "sats_seqs (proj w) = Some (inner, pseq)" and bs: "inner w = Some sats"
      using CE mj by blast
    have wbk: "w \<in> set (back_index_all_\<beta> (proj w) back_index)"
    proof -
      have "set (back_index_all_\<beta> (proj w) back_index) = dom inner"
        using PKin[rule_format, of "proj w" w] sq by (auto split: option.splits)
      thus ?thesis using bs by (auto simp: dom_def)
    qed
    have akbi: "proj w \<in> set (back_index_all_\<alpha> back_index)"
    proof -
      have "proj w \<in> fst ` set back_index"
        using PKin[rule_format, of "proj w" w] sq by (auto split: option.splits)
      thus ?thesis by (simp add: set_back_index_all_\<alpha>)
    qed
    have xup: "x \<in> (\<lambda>mm. output.Val mm w) ` set (snd (update_sats_time Temporal.Future sats obs' I))"
      using m0D perw[OF sq bs] xwm by simp
    have xcase: "x \<in> (case sats_seqs (proj w) of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. output.Val mm w) ` set (snd (case inner w of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Future sats obs' I)) | None \<Rightarrow> {})"
      using xup sq bs by simp
    show "x \<in> (\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index). \<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index).
           (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. output.Val mm \<beta>k) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Future sats obs' I)) | None \<Rightarrow> {}))"
      using akbi wbk xcase by blast
  qed
  show ?thesis unfolding lhs_eq lhsD by (rule RHS_eq[symmetric])
qed

(* ================================================================================================
   fin_pack_draft.thy — DRAFT, ready to APPEND to UntilGC.thy immediately before its final `end`.

   Contents (dependency-ordered):
     PART 0  helpers: map_the_index, map_const_on, finite_input_Val_pairs, finite_output_Val_pairs
     PART 1  finite_oooverdicts  (Base-level material only: oooverdicts/ooomon/wm/ooo\<Gamma>/ooo\<tau>,
             perm_tuple_restrict, fv_tra_FilterEq, fv_tra_ExtendEq_set, finite_ooo\<tau> — ALL in Base.thy,
             hence available anywhere in UntilGC's chain)
     PART 2  positive wm bridge from obs_reflects_trace (Temporal.thy, in chain)
     PART 3  wf_until_gc + packaging quintet (init / imp_fin / imp_sats_maximal / imp_obs_reflects /
             repack) + finite_oooverdicts_upd (one-step fin transport for Correct.thy) +
             wf_until_gc_init_state (build case)

   DESIGN DECISION (flagged, see fin_pack_report.md):
     wf_until_gc carries the conjunct `finite (oooverdicts \<pi> \<alpha>)`.  The GC Val-insert machinery
     (wf_untili_gc_insert_alpha/-beta, insert_*_gc_seqmax_fut, insert_*_gc_out_fut) takes
     `finite ooov\<alpha>`, so the capstone until_op_steps_gc threads `finite ooov\<alpha>` and Correct.thy
     must discharge it at \<pi> AND re-establish it at \<pi>'.  Carrying it in the invariant makes both
     one-liners (via wf_until_gc_imp_fin and finite_oooverdicts_upd); no trace-level induction is
     needed inside step_correct.  finite_oooverdicts itself is the semantic justification of the
     conjunct and the fallback discharge route (needs wf_tra + per-cell \<Gamma>-finiteness, which the
     oootrace typedef does NOT provide — see report).
   ================================================================================================ *)

section \<open>Finiteness of \<open>oooverdicts\<close> and trace-level packaging for the GC'd positive Until\<close>

text \<open>=== PART 0: helpers ===\<close>

text \<open>Reading a component of a verdict tuple back through \<open>index\<close> (the \<open>perm_tuple\<close>
  mechanism, pointwise).\<close>
lemma map_the_index:
  assumes x: "x \<in> set L"
  shows "map f L ! index L x = f x"
proof -
  have lt: "index L x < length L" using x by (simp add: index_less_size_conv)
  have "map f L ! index L x = f (L ! index L x)" by (rule nth_map[OF lt])
  also have "f (L ! index L x) = f x" by (simp add: nth_index[OF x])
  finally show ?thesis .
qed

lemma map_const_on:
  assumes "\<And>y. y \<in> set L \<Longrightarrow> f y = c"
  shows "map f L = replicate (length L) c"
  using assms by (induct L) auto

text \<open>The (tuple, position) pairs mentioned by the Val entries of a finite input/output list form
  a finite set.  Used to transport \<open>finite (oooverdicts \<pi> \<alpha>)\<close> across one \<open>extend_pinput\<close>
  step (the delta is exactly the child's output list) and inside the capstone's induction.\<close>
lemma finite_input_Val_pairs:
  "finite {(v, i). input.Val k i v \<in> set (is :: ('k, 'a) input list)}"
proof (rule finite_subset)
  show "{(v, i). input.Val k i v \<in> set is}
      \<subseteq> (\<lambda>x. case x of input.Val k' i' v' \<Rightarrow> (v', i') | input.Adv k' i' \<Rightarrow> ([], 0)
              | input.TS i' t' \<Rightarrow> ([], 0)) ` set is"
  proof
    fix q assume "q \<in> {(v, i). input.Val k i v \<in> set is}"
    then obtain v i where qeq: "q = (v, i)" and mem: "input.Val k i v \<in> set is" by auto
    show "q \<in> (\<lambda>x. case x of input.Val k' i' v' \<Rightarrow> (v', i') | input.Adv k' i' \<Rightarrow> ([], 0)
                   | input.TS i' t' \<Rightarrow> ([], 0)) ` set is"
      by (rule rev_image_eqI[OF mem]) (simp add: qeq)
  qed
  show "finite ((\<lambda>x. case x of input.Val k' i' v' \<Rightarrow> (v', i') | input.Adv k' i' \<Rightarrow> ([], 0)
                     | input.TS i' t' \<Rightarrow> ([], 0)) ` set is)"
    by simp
qed

lemma finite_output_Val_pairs:
  "finite {(v, i). output.Val i v \<in> set (outs :: 'a output list)}"
proof (rule finite_subset)
  show "{(v, i). output.Val i v \<in> set outs}
      \<subseteq> (\<lambda>x. case x of output.Val i' v' \<Rightarrow> (v', i') | output.Adv i' \<Rightarrow> ([], 0)) ` set outs"
  proof
    fix q assume "q \<in> {(v, i). output.Val i v \<in> set outs}"
    then obtain v i where qeq: "q = (v, i)" and mem: "output.Val i v \<in> set outs" by auto
    show "q \<in> (\<lambda>x. case x of output.Val i' v' \<Rightarrow> (v', i') | output.Adv i' \<Rightarrow> ([], 0)) ` set outs"
      by (rule rev_image_eqI[OF mem]) (simp add: qeq)
  qed
  show "finite ((\<lambda>x. case x of output.Val i' v' \<Rightarrow> (v', i') | output.Adv i' \<Rightarrow> ([], 0)) ` set outs)"
    by simp
qed

text \<open>=== PART 1: \<open>oooverdicts\<close> is finite ===

  Hypotheses (both NECESSARY, see the report for counterexamples):
  \<^item> per-cell finiteness of the trace: the @{typ \<open>'a oootrace\<close>} typedef does NOT constrain the
    event sets, so \<open>Pred r [Var 0]\<close> over an infinite \<Gamma>-cell has infinitely many verdicts;
  \<^item> \<open>wf_tra\<close>: \<open>Equality (Var 0) (Var 0)\<close> (excluded by wf_tra) is satisfied by every
    valuation, i.e. has one verdict per @{typ event_data} at every timestamped position.

  Structure of every case: exhibit a finite set S and a function g with
  \<open>oooverdicts \<pi> \<phi> \<subseteq> g ` S\<close> (or a product of finite tuple/position sets for the temporal
  operators — positions of a temporal verdict are anchored either at a \<beta>-verdict position, at an
  \<alpha>-verdict position inside the run window, or below \<open>wm \<pi> \<alpha>\<close> for the negated operators).\<close>

(* finite_oooverdicts (semantic finiteness of the verdict set, by 14-case structural
   induction) was drafted but its Pred/Equality/tuple-shape cases need per-case repair
   (perm_tuple_map + set_sane_union facts) — parked in scratchpad/fin_pack_draft.thy.
   NOT needed for the capstone: wf_until_gc carries finiteness as a conjunct, transported
   by finite_oooverdicts_upd below and trivial at the initial state. *)
text \<open>=== PART 2: positive wm bridge from the ts reflection alone ===

  Twin of \<open>wm_until_op_eq_wm\<close> (Until.thy:390) but with the hypothesis weakened from full
  \<open>wf_until\<close> to \<open>obs_reflects_trace\<close> (the only conjunct its proof uses) — the shape the
  PROVEN NegUntil case consumes (\<open>wm_until_op_eq_wm_neguntil\<close>@Correct.thy:863, which is OUT of
  UntilGC's import chain and NegUntil-specific; the Until and NegUntil spec watermarks have
  identical defining sets, cf. @{thm wm.simps(12,14)}).  Proof body copied verbatim.\<close>

lemma wm_until_op_eq_wm_until:
  assumes refl: "obs_reflects_trace \<pi> obs"
  shows "wm_until_op I obs (min (wm \<pi> \<alpha>) (wm \<pi> \<beta>)) = wm \<pi> (Until \<alpha> I \<beta>)"
proof -
  have ats: "\<And>k. approximate_ts k obs = oooTsInterval \<pi> k"
    using refl unfolding obs_reflects_trace_def by blast
  have up: "\<And>j. snd (approximate_ts j obs) = oooupper \<pi> j" using ats by (simp add: oooTsInterval_def)
  have rng: "\<And>k. k < min (wm \<pi> \<alpha>) (wm \<pi> \<beta>) \<Longrightarrow> k < wm_pred \<pi>"
    by (meson less_le_trans min.cobounded1 wm_wm_pred)
  have low: "\<And>l. l < min (wm \<pi> \<alpha>) (wm \<pi> \<beta>) \<Longrightarrow> enat (fst (approximate_ts l obs)) = enat (the (ooo\<tau> \<pi> l))"
  proof -
    fix l assume l: "l < min (wm \<pi> \<alpha>) (wm \<pi> \<beta>)"
    from rng[OF l] obtain t where "ooo\<tau> \<pi> l = Some t" using nonzero_wm_pred_ooo\<tau> by blast
    thus "enat (fst (approximate_ts l obs)) = enat (the (ooo\<tau> \<pi> l))"
      using ats by (simp add: oooTsInterval_def ooo\<tau>_Some_eq_ooolower)
  qed
  have seteq: "{i. \<forall>l < min (wm \<pi> \<alpha>) (wm \<pi> \<beta>). enat (fst (approximate_ts l obs)) \<le> snd (approximate_ts i obs) + right I}
             = {i. \<forall>k. k < wm_pred \<pi> \<and> k < min (wm \<pi> \<alpha>) (wm \<pi> \<beta>) \<longrightarrow> oooupper \<pi> i + right I \<ge> the (ooo\<tau> \<pi> k)}"
  proof (intro Collect_cong iffI allI impI)
    fix i k
    assume L: "\<forall>l < min (wm \<pi> \<alpha>) (wm \<pi> \<beta>). enat (fst (approximate_ts l obs)) \<le> snd (approximate_ts i obs) + right I"
      and k: "k < wm_pred \<pi> \<and> k < min (wm \<pi> \<alpha>) (wm \<pi> \<beta>)"
    from L k have "enat (fst (approximate_ts k obs)) \<le> snd (approximate_ts i obs) + right I" by blast
    thus "the (ooo\<tau> \<pi> k) \<le> oooupper \<pi> i + right I" using low[OF conjunct2[OF k]] up by simp
  next
    fix i l
    assume R: "\<forall>k. k < wm_pred \<pi> \<and> k < min (wm \<pi> \<alpha>) (wm \<pi> \<beta>) \<longrightarrow> oooupper \<pi> i + right I \<ge> the (ooo\<tau> \<pi> k)"
      and l: "l < min (wm \<pi> \<alpha>) (wm \<pi> \<beta>)"
    from R l rng[OF l] have "the (ooo\<tau> \<pi> l) \<le> oooupper \<pi> i + right I" by blast
    thus "enat (fst (approximate_ts l obs)) \<le> snd (approximate_ts i obs) + right I" using low[OF l] up by simp
  qed
  show ?thesis unfolding wm.simps wm_until_op_def by (rule arg_cong[where f=Inf, OF seteq])
qed

text \<open>=== PART 3: trace-level packaging for \<open>until_op\<close> ===

  Mirror of \<open>wf_neguntil_gc\<close>@NegativeUntil.thy:6994 at the positive pieces:
  \<^item> \<open>wf_negi_gc Temporal.Future\<close>  \<rightarrow>  \<open>wf_untili_gc\<close> (same frontier \<open>wm_until_op \<dots> - 1\<close>);
  \<^item> the sat-maximality conjunct at the PLAIN \<alpha>-slot (no \<open>absent_below\<close>) — verbatim the two
    trailing conjuncts of \<open>wf_until\<close> (Until.thy:359-361), i.e. exactly
    \<open>sats_maximal_fut proj (oooverdicts \<pi> \<alpha>) sats_seqs\<close> unfolded;
  \<^item> the identical obs\<leftrightarrow>\<pi> bridge (three conjuncts = \<open>obs_reflects_trace\<close> unfolded);
  \<^item> NEW (positive-only): \<open>finite (oooverdicts \<pi> \<alpha>)\<close> — the GC \<alpha>/\<beta>-insert machinery
    (wf_untili_gc_insert_alpha/-beta \<dots>) requires \<open>finite ooov\<alpha>\<close>, so the capstone
    until_op_steps_gc threads it; carrying it here makes the Correct.thy discharge a projection
    and the re-establishment at \<pi>' a union with the (finite) child output delta.\<close>

definition "wf_until_gc \<pi> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs \<longleftrightarrow>
  wf_untili_gc (wm_until_op I obs (min (wm \<pi> \<alpha>) (wm \<pi> \<beta>)) - 1) (wm \<pi> \<alpha>) (wm \<pi> \<beta>)
      (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>) \<alpha> \<beta> f proj I obs attrs back_index sats_seqs \<and>
  finite (oooverdicts \<pi> \<alpha>) \<and>
  (\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow>
      (\<forall>s\<in>set (active sats). seq s = 0 \<or> (proj \<beta>_key, seq s - 1) \<notin> oooverdicts \<pi> \<alpha>)
    \<and> (\<forall>s\<in>set (parked sats). sequence s \<le> beta_tp s \<and> (sequence s = 0 \<or> (proj \<beta>_key, sequence s - 1) \<notin> oooverdicts \<pi> \<alpha>))) \<and>
  (\<forall>k t. ooo\<tau> \<pi> k = Some t \<longrightarrow> find (inside_tp k) obs = Some (Literal k t)) \<and>
  (\<forall>k t. find (inside_tp k) obs = Some (Literal k t) \<longrightarrow> ooo\<tau> \<pi> k = Some t) \<and>
  (\<forall>k. approximate_ts k obs = oooTsInterval \<pi> k)"

text \<open>Projections onto the capstone's premises (mirrors of wf_negi_gc_init_fut@NU:7541,
  wf_neguntil_gc_imp_sats_maximal@NU:7545, wf_neguntil_gc_imp_obs_reflects@NU:7549).\<close>

lemma wf_untili_gc_init: "wf_until_gc \<pi> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs \<Longrightarrow>
  wf_untili_gc (wm_until_op I obs (min (wm \<pi> \<alpha>) (wm \<pi> \<beta>)) - 1) (wm \<pi> \<alpha>) (wm \<pi> \<beta>)
    (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>) \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
  unfolding wf_until_gc_def by blast

lemma wf_until_gc_imp_fin: "wf_until_gc \<pi> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs \<Longrightarrow>
  finite (oooverdicts \<pi> \<alpha>)"
  unfolding wf_until_gc_def by blast

lemma wf_until_gc_imp_sats_maximal: "wf_until_gc \<pi> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs \<Longrightarrow>
  sats_maximal_fut proj (oooverdicts \<pi> \<alpha>) sats_seqs"
  unfolding wf_until_gc_def sats_maximal_fut_def active_seq_maximal_fut_def parked_seq_maximal_fut_def
  by blast

lemma wf_until_gc_imp_obs_reflects: "wf_until_gc \<pi> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs \<Longrightarrow>
  obs_reflects_trace \<pi> obs"
  unfolding wf_until_gc_def obs_reflects_trace_def by blast

text \<open>Reverse packaging after a steps run (mirror of wf_neguntil_gc_repack@NU:7552; the frontier
  in the definition is stated AS \<open>wm_until_op I obs (min \<dots>) - 1\<close>, so no wm bridge is needed here;
  the extra \<open>fin\<close> assumption re-packs the new conjunct — in Correct.thy it is discharged from the
  pre-step invariant plus the finiteness of the child output delta, see finite_oooverdicts_upd.\<close>

lemma wf_until_gc_repack:
  assumes wfi: "wf_untili_gc (wm_until_op I obs (min (wm \<pi> \<alpha>) (wm \<pi> \<beta>)) - 1) (wm \<pi> \<alpha>) (wm \<pi> \<beta>)
                  (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>) \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
      and sm: "sats_maximal_fut proj (oooverdicts \<pi> \<alpha>) sats_seqs"
      and refl: "obs_reflects_trace \<pi> obs"
      and fin: "finite (oooverdicts \<pi> \<alpha>)"
  shows "wf_until_gc \<pi> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
  using wfi sm refl fin
  unfolding wf_until_gc_def sats_maximal_fut_def active_seq_maximal_fut_def
    parked_seq_maximal_fut_def obs_reflects_trace_def
  by fast

text \<open>One-step transport of the finiteness conjunct: the post-step verdict set is the pre-step
  set union the child's output delta (Correct.thy's \<open>*\<close>-facts), and output lists are finite.\<close>

lemma finite_oooverdicts_upd:
  assumes fin: "finite (oooverdicts \<pi> \<phi>)"
      and eq: "oooverdicts \<pi> \<phi> \<union> {(v, i). output.Val i v \<in> set outs} = oooverdicts \<pi>' \<phi>"
  shows "finite (oooverdicts \<pi>' \<phi>)"
proof -
  have "finite (oooverdicts \<pi> \<phi> \<union> {(v, i). output.Val i v \<in> set outs})"
    by (rule finite_UnI[OF fin finite_output_Val_pairs])
  thus ?thesis unfolding eq .
qed

text \<open>Initial state for the build case (Correct.thy wf_state_build, Until case): the GC invariant
  holds at \<open>oooempty\<close> with the empty operator state.  Plumbing (low0/up0/tsint) copied from
  the proven Since/Until/NegUntil build cases; all per-key conjuncts are vacuous at
  \<open>Map.empty\<close>/\<open>[]\<close>, the retained sets are empty because \<open>oooverdicts_oooempty\<close>, and the
  finiteness conjunct is \<open>finite {}\<close>.\<close>

lemma wf_until_gc_init_state:
  assumes sub: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>"
  shows "wf_until_gc oooempty \<alpha> \<beta> (\<lambda>_. 0) (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I [InfInterval 0 0]
           (\<lambda>k. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>) [] Map.empty"
proof -
  have lenle: "length (fv_tra \<alpha>) \<le> length (fv_tra \<beta>)" using sub by (simp add: card_mono)
  have wfobs0: "wf_obs_seq [InfInterval 0 0]" unfolding wf_obs_seq_def by auto
  have len0: "ooolength oooempty = 0" by transfer simp
  have low0: "ooolower oooempty k = 0" for k
  proof -
    have "ooo\<tau> oooempty ` {x. x \<le> k} = {None}" by (auto simp: image_iff)
    hence e: "Option.these (ooo\<tau> oooempty ` {x. x \<le> k}) = {}" by (auto simp: Option.these_def)
    show ?thesis unfolding ooolower_def e by simp
  qed
  have up0: "oooupper oooempty k = \<infinity>" for k
    by (auto simp: oooupper_def len0 Option.these_def)
  have tsint: "approximate_ts k [InfInterval 0 0] = oooTsInterval oooempty k" for k
    by (simp add: approximate_ts_def oooTsInterval_def low0 up0)
  show ?thesis
    unfolding wf_until_gc_def wf_untili_gc_def
    using sub lenle
    by (auto simp: wfobs0 tsint back_index_all_\<alpha>_def back_index_all_\<beta>_def)
qed

lemma compl_imp_exact:
  assumes compl: "\<forall>p < L. \<exists>t. find (inside_tp p) obs = Some (Literal p t)"
      and jL: "j < L"
  shows "snd (approximate_ts j obs) = enat (fst (approximate_ts j obs))"
proof -
  from compl jL obtain t where lit: "find (inside_tp j) obs = Some (Literal j t)" by blast
  have "approximate_ts j obs = to_ts_range (Literal j t)" unfolding approximate_ts_def lit by simp
  thus ?thesis by simp
qed

lemma wm_until_op_le_arg:
  assumes wf: "wf_obs_seq obs"
  shows "wm_until_op I obs w0 \<le> w0"
proof -
  have "w0 \<in> {i. \<forall>l < w0. enat (fst (approximate_ts l obs)) \<le> snd (approximate_ts i obs) + right I}"
  proof (intro CollectI allI impI)
    fix l assume lw: "l < w0"
    hence lle: "l \<le> w0" by simp
    have "enat (fst (approximate_ts l obs)) \<le> enat (fst (approximate_ts w0 obs))"
      using conjunct1[OF approximate_ts_mono[OF wf lle]] by simp
    also have "\<dots> \<le> snd (approximate_ts w0 obs)" by (rule approximate_ts_lo_le_hi[OF wf])
    also have "\<dots> \<le> snd (approximate_ts w0 obs) + right I" by simp
    finally show "enat (fst (approximate_ts l obs)) \<le> snd (approximate_ts w0 obs) + right I" .
  qed
  thus ?thesis unfolding wm_until_op_def by (rule wellorder_Inf_le1)
qed

text \<open>=== PART 1: Val step at the GC invariant ===

  Fusion of \<open>until_op_step_Val\<close>@Until:9943 (operational unfold + out-conversion) and
  \<open>until_op_step_Val_max\<close>@Until:12185 (the maximality conjunct), with the base building blocks
  replaced by the GC wave: \<open>wf_untili_gc_insert_alpha\<close>/\<open>_beta\<close>, \<open>insert_alpha_gc_seqmax_fut\<close>/
  \<open>insert_beta_gc_seqmax_fut\<close>, \<open>insert_alpha_gc_out_fut\<close>/\<open>insert_beta_gc_out_fut\<close>.
  Extra hypotheses vs the base: \<open>fin\<close> (ghost slot), \<open>mi: m \<le> i\<close> (frontier below the arrival) and
  \<open>mfr\<close> in the DISJUNCTIVE form (see the micro-patch header) - the capstone discharges
  \<open>mi\<close>/\<open>mfr\<close> from the pinned frontier via wm_until_op_le_arg.\<close>

lemma until_op_step_Val_max:
  assumes wf:  "wf_untili_gc m wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
      and sm:  "sats_maximal_fut proj ooov\<alpha> sats_seqs"
      and fin: "finite ooov\<alpha>"
      and wm:  "if k = 1 then wm_\<alpha> \<le> i else wm_\<beta> \<le> i"
      and mi:  "m \<le> i"
      and mfr: "m = 0 \<or> m < wm_until_op I obs (min wm_\<alpha> wm_\<beta>)"
      and len: "length v = length (attrs k)"
      and st:  "step (until_op f proj I obs attrs back_index sats_seqs) (input.Val k i v) = (out, M)"
  shows "\<exists>back_index' sats_seqs'. M = until_op f proj I obs attrs back_index' sats_seqs' \<and>
     wf_untili_gc m wm_\<alpha> wm_\<beta> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
       (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<alpha> \<beta> f proj I obs attrs back_index' sats_seqs' \<and>
     sats_maximal_fut proj (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) sats_seqs' \<and>
     set out = (\<lambda>(v, i). output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) `
       (if k = 1 then UNTIL I obs attrs (insert (v, i) ooov\<alpha>) ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>
        else UNTIL I obs attrs ooov\<alpha> (insert (v, i) ooov\<beta>) - UNTIL I obs attrs ooov\<alpha> ooov\<beta>)"
proof (cases "k = 1")
  case True
  obtain ss' outp where ia: "insert_alpha Temporal.Future v i obs I (back_index_add_\<alpha> v back_index) sats_seqs = (ss', outp)"
    by (cases "insert_alpha Temporal.Future v i obs I (back_index_add_\<alpha> v back_index) sats_seqs") auto
  have stu: "step (until_op f proj I obs attrs back_index sats_seqs) (input.Val k i v)
             = (List.maps (\<lambda>(v, is). map (\<lambda>i. output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) outp,
                until_op f proj I obs attrs (back_index_add_\<alpha> v back_index) ss')"
    using True ia by (simp add: Let_def case_prod_beta)
  have outeq: "out = List.maps (\<lambda>(v, is). map (\<lambda>i. output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) outp"
    and Meq: "M = until_op f proj I obs attrs (back_index_add_\<alpha> v back_index) ss'"
    using st stu by auto
  have wmi1: "wm_\<alpha> \<le> i" using wm True by simp
  have e: "ss' = fst (insert_alpha Temporal.Future v i obs I (back_index_add_\<alpha> v back_index) sats_seqs)" using ia by simp
  have wf': "wf_untili_gc m wm_\<alpha> wm_\<beta> (insert (v, i) ooov\<alpha>) ooov\<beta> \<alpha> \<beta> f proj I obs attrs (back_index_add_\<alpha> v back_index) ss'"
    unfolding e by (rule wf_untili_gc_insert_alpha[OF wf sm fin mi])
  have max': "sats_maximal_fut proj (insert (v, i) ooov\<alpha>) ss'"
    unfolding e by (rule insert_alpha_gc_seqmax_fut[OF wf sm fin mi])
  have outeq': "set out = (\<lambda>(v, i). output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) `
       (UNTIL I obs attrs (insert (v, i) ooov\<alpha>) ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>)"
  proof -
    have op: "outp = snd (insert_alpha Temporal.Future v i obs I (back_index_add_\<alpha> v back_index) sats_seqs)"
      using ia by simp
    have base: "(\<lambda>(w, q). output.Val q w) ` {(w, q). \<exists>is. (w, is) \<in> set outp \<and> q \<in> set is}
              = (\<lambda>(w, q). output.Val q w) ` (UNTIL I obs attrs (insert (v, i) ooov\<alpha>) ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>)"
      using insert_alpha_gc_out_fut[where v=v, OF wf sm fin mi wmi1 mfr]
      unfolding op[symmetric] maps_Val_set[of "\<lambda>x. x"] .
    hence PD: "{(w, q). \<exists>is. (w, is) \<in> set outp \<and> q \<in> set is}
             = UNTIL I obs attrs (insert (v, i) ooov\<alpha>) ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>"
      by (simp add: Val_image_eq_iff)
    show ?thesis unfolding outeq maps_Val_set PD ..
  qed
  show ?thesis using Meq wf' max' outeq' True
    by (auto intro!: exI[where x="back_index_add_\<alpha> v back_index"] exI[where x=ss'])
next
  case False
  obtain ss' outp where ib: "insert_beta Temporal.Future (proj v) v i I obs sats_seqs = (ss', outp)"
    by (cases "insert_beta Temporal.Future (proj v) v i I obs sats_seqs") auto
  have stu: "step (until_op f proj I obs attrs back_index sats_seqs) (input.Val k i v)
             = (map (\<lambda>i. output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) outp,
                until_op f proj I obs attrs (back_index_add_\<beta> (proj v) v back_index) ss')"
    using False ib by (simp add: Let_def case_prod_beta)
  have outeq: "out = map (\<lambda>i. output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) outp"
    and Meq: "M = until_op f proj I obs attrs (back_index_add_\<beta> (proj v) v back_index) ss'"
    using st stu by auto
  have wmi2: "wm_\<beta> \<le> i" using wm False by simp
  have e: "ss' = fst (insert_beta Temporal.Future (proj v) v i I obs sats_seqs)" using ib by simp
  have wf': "wf_untili_gc m wm_\<alpha> wm_\<beta> ooov\<alpha> (insert (v, i) ooov\<beta>) \<alpha> \<beta> f proj I obs attrs (back_index_add_\<beta> (proj v) v back_index) ss'"
    unfolding e by (rule wf_untili_gc_insert_beta[OF wf fin mi])
  have max': "sats_maximal_fut proj ooov\<alpha> ss'"
    unfolding e by (rule insert_beta_gc_seqmax_fut[OF wf sm fin mi])
  have outeq': "set out = (\<lambda>(v, i). output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) `
       (UNTIL I obs attrs ooov\<alpha> (insert (v, i) ooov\<beta>) - UNTIL I obs attrs ooov\<alpha> ooov\<beta>)"
  proof -
    from wf[unfolded wf_untili_gc_def] have S3: "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)"
      and S5: "attrs (1::2) = fv_tra \<alpha>" and S6: "attrs (2::2) = fv_tra \<beta>" by blast+
    have pj: "perm_tuple (attrs 2) (attrs 1) = proj" using S3 S5 S6 by simp
    have until_seq: "\<And>q. ((v, q) \<in> UNTIL I obs attrs ooov\<alpha> ooov\<beta>)
          = (\<exists>j. (v, q, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs q j)"
      by (auto simp: UNTIL_def SEQ_fut_def pj)
    have op: "outp = snd (insert_beta Temporal.Future (proj v) v i I obs sats_seqs)" using ib by simp
    have so: "set outp = {q. (v, q, i) \<in> SEQ_fut proj ooov\<alpha> (insert (v, i) ooov\<beta>)
                \<and> tp_qualifies I obs q i
                \<and> \<not> (\<exists>j. (v, q, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs q j)}"
      using insert_beta_gc_out_fut[OF wf fin mi wmi2 mfr] op by simp
    have eqD: "{q. (v, q, i) \<in> SEQ_fut proj ooov\<alpha> (insert (v, i) ooov\<beta>)
                \<and> tp_qualifies I obs q i
                \<and> \<not> (\<exists>j. (v, q, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs q j)}
            = {q. (v, q, i) \<in> SEQ_fut proj ooov\<alpha> (insert (v, i) ooov\<beta>)
                \<and> tp_qualifies I obs q i
                \<and> (v, q) \<notin> UNTIL I obs attrs ooov\<alpha> ooov\<beta>}"
      using until_seq by auto
    have sd: "UNTIL I obs attrs ooov\<alpha> (insert (v, i) ooov\<beta>) - UNTIL I obs attrs ooov\<alpha> ooov\<beta>
        = (\<lambda>q. (v, q)) ` {q. (v, q, i) \<in> SEQ_fut proj ooov\<alpha> (insert (v, i) ooov\<beta>)
                \<and> tp_qualifies I obs q i
                \<and> (v, q) \<notin> UNTIL I obs attrs ooov\<alpha> ooov\<beta>}"
      by (rule until_delta_via_seq[OF pj])
    have "set out = (\<lambda>i. output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) ` set outp"
      using outeq by simp
    also have "\<dots> = (\<lambda>i. output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) `
        {q. (v, q, i) \<in> SEQ_fut proj ooov\<alpha> (insert (v, i) ooov\<beta>)
            \<and> tp_qualifies I obs q i
            \<and> (v, q) \<notin> UNTIL I obs attrs ooov\<alpha> ooov\<beta>}"
      using so eqD by simp
    also have "\<dots> = (\<lambda>(v, i). output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) `
        (UNTIL I obs attrs ooov\<alpha> (insert (v, i) ooov\<beta>) - UNTIL I obs attrs ooov\<alpha> ooov\<beta>)"
      unfolding sd by (simp add: image_image)
    finally show ?thesis .
  qed
  show ?thesis using Meq wf' max' outeq' False
    by (auto intro!: exI[where x="back_index_add_\<beta> (proj v) v back_index"] exI[where x=ss'])
qed

text \<open>=== PART 2: TS step at the GC invariant ===

  Mirror of \<open>until_op_step_TS\<close>@Until:11435, consuming the TS trio.  m unchanged (TS does not move
  the frontier); the sats-maximality conjunct is added to the conclusion (the GC trio provides it,
  and the capstone consumes it).  The ts-exactness hypotheses exJ/exFr/exM are threaded verbatim
  from \<open>insert_time_gc_out_fut\<close> - the capstone derives them at the pinned frontier from the
  completeness premise (compl_imp_exact + the Inf-characterization block below).\<close>

lemma until_op_step_TS:
  assumes wf:     "wf_untili_gc m wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
      and fin:    "finite ooov\<alpha>"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and sm:     "sats_maximal_fut proj ooov\<alpha> sats_seqs"
      and exJ:    "\<And>j. j < m \<Longrightarrow> snd (approximate_ts j obs) = enat (fst (approximate_ts j obs))"
      and exFr:   "0 < m \<Longrightarrow> snd (approximate_ts m obs) = enat (fst (approximate_ts m obs))"
      and exM:    "0 < m \<Longrightarrow> (\<And>p. enat (fst (approximate_ts p obs)) \<le> enat (fst (approximate_ts m obs)) + right I \<Longrightarrow> snd (approximate_ts p obs) = enat (fst (approximate_ts p obs)))"
      and st:     "step (until_op f proj I obs attrs back_index sats_seqs) (input.TS tp ts) = (out, M)"
  shows "\<exists>back_index' sats_seqs'. M = until_op f proj I (insert_into_obsseq tp ts obs) attrs back_index' sats_seqs' \<and>
     wf_untili_gc m wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I (insert_into_obsseq tp ts obs) attrs back_index' sats_seqs' \<and>
     sats_maximal_fut proj ooov\<alpha> sats_seqs' \<and>
     set out = (\<lambda>(v, i). output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) `
       (UNTIL I (insert_into_obsseq tp ts obs) attrs ooov\<alpha> ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>)"
proof -
  define obs' where "obs' = insert_into_obsseq tp ts obs"
  obtain ss' outp where it: "insert_time Temporal.Future tp obs' I back_index sats_seqs = (ss', outp)"
    by (cases "insert_time Temporal.Future tp obs' I back_index sats_seqs") auto
  have stu: "step (until_op f proj I obs attrs back_index sats_seqs) (input.TS tp ts)
             = (List.maps (\<lambda>(v, is). map (\<lambda>i. output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) outp,
                until_op f proj I obs' attrs back_index ss')"
    using it by (simp add: Let_def case_prod_beta obs'_def)
  have outeq: "out = List.maps (\<lambda>(v, is). map (\<lambda>i. output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) outp"
    and Meq: "M = until_op f proj I obs' attrs back_index ss'"
    using st stu by auto
  have e: "ss' = fst (insert_time Temporal.Future tp obs' I back_index sats_seqs)" using it by simp
  have wf': "wf_untili_gc m wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs' attrs back_index ss'"
    unfolding e by (rule wf_untili_gc_insert_time[OF wf fin obs'_def notlit tslo tshi sm])
  have sm': "sats_maximal_fut proj ooov\<alpha> ss'"
    unfolding e by (rule insert_time_gc_seqmax_fut[OF wf fin obs'_def notlit tslo tshi sm])
  have outeq': "set out = (\<lambda>(v, i). output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) `
       (UNTIL I obs' attrs ooov\<alpha> ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>)"
  proof -
    have op: "outp = snd (insert_time Temporal.Future tp obs' I back_index sats_seqs)" using it by simp
    have base: "(\<lambda>(w, mm). output.Val mm w) ` {(w, mm). \<exists>is. (w, is) \<in> set outp \<and> mm \<in> set is}
              = (\<lambda>(w, mm). output.Val mm w) ` (UNTIL I obs' attrs ooov\<alpha> ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>)"
      using insert_time_gc_out_fut[OF wf fin obs'_def notlit tslo tshi sm exJ exFr exM]
      unfolding op[symmetric] maps_Val_set[of "\<lambda>x. x"] .
    hence PD: "{(w, mm). \<exists>is. (w, is) \<in> set outp \<and> mm \<in> set is}
             = UNTIL I obs' attrs ooov\<alpha> ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>"
      by (simp add: Val_image_eq_iff)
    show ?thesis unfolding outeq maps_Val_set PD ..
  qed
  show ?thesis using Meq wf' sm' outeq' by (auto simp: obs'_def)
qed

text \<open>=== PART 3: the CLEAN-ONLY Adv step ===

  Mirror of \<open>neg_until_op_step_Adv_max_unified_gc\<close>@NU:6107 MINUS the extend leg (the positive Adv
  branch produces no Val outputs).  FRONTIER PARAMETRISATION: m is pinned to
  \<open>wm_until_op I obs (min wm_\<alpha> wm_\<beta>) - 1\<close> in the hypothesis and to the RAISED
  \<open>wm_until_op I obs (min wm_\<alpha>' wm_\<beta>') - 1\<close> in the conclusion - exactly what the capstone
  induction re-establishes for the IH.  Unlike the negative twin, NO exFr is needed: the only
  legs are \<open>clean_up_temporal_preserves_wf_untili_gc\<close> (needs m \<le> m_new - 1, from
  \<open>wm_until_op_mono\<close> + min-monotonicity in the bumped channel), the sats-maximality preservation,
  and the f-update plumbing on the first two invariant conjuncts.\<close>

lemma until_op_step_Adv:
  assumes wf:    "wf_untili_gc (wm_until_op I obs (min wm_\<alpha> wm_\<beta>) - 1) wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
      and sm:    "sats_maximal_fut proj ooov\<alpha> sats_seqs"
      and wm_gt: "if k = 1 then wm_\<alpha> < i else wm_\<beta> < i"
      and st:    "step (until_op f proj I obs attrs back_index sats_seqs) (input.Adv k i) = (out, M)"
  shows "\<exists>back_index' sats_seqs'. M = until_op (f(k := i)) proj I obs attrs back_index' sats_seqs' \<and>
     wf_untili_gc (wm_until_op I obs (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>)) - 1)
       (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>) ooov\<alpha> ooov\<beta> \<alpha> \<beta> (f(k := i)) proj I obs attrs back_index' sats_seqs' \<and>
     sats_maximal_fut proj ooov\<alpha> sats_seqs' \<and>
     out = (if wm_until_op I obs (min wm_\<alpha> wm_\<beta>) < wm_until_op I obs (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>))
            then [output.Adv (wm_until_op I obs (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>)))] else [])"
proof -
  have S1: "f 1 = wm_\<alpha>" and S2: "f 2 = wm_\<beta>" and Sobs: "wf_obs_seq obs"
    using wf[unfolded wf_untili_gc_def] by blast+
  have feq1: "(f(k := i)) 1 = (if k = 1 then i else wm_\<alpha>)" using S1 by simp
  have feq2: "(f(k := i)) 2 = (if k = 2 then i else wm_\<beta>)" using S2 by simp
  obtain bi'' ss'' where it2: "clean_up_temporal_fut_pos (wm_until_op I obs (min ((f(k := i)) 1) ((f(k := i)) 2)) - 1) I obs back_index sats_seqs = (bi'', ss'')"
    by (cases "clean_up_temporal_fut_pos (wm_until_op I obs (min ((f(k := i)) 1) ((f(k := i)) 2)) - 1) I obs back_index sats_seqs") auto
  have stu: "step (until_op f proj I obs attrs back_index sats_seqs) (input.Adv k i)
           = ((if wm_until_op I obs (min (f 1) (f 2)) < wm_until_op I obs (min ((f(k := i)) 1) ((f(k := i)) 2))
               then [output.Adv (wm_until_op I obs (min ((f(k := i)) 1) ((f(k := i)) 2)))] else []),
              until_op (f(k := i)) proj I obs attrs bi'' ss'')"
    using it2 by (simp add: Let_def case_prod_beta)
  have Meq: "M = until_op (f(k := i)) proj I obs attrs bi'' ss''" using st stu by auto
  have outeq: "out = (if wm_until_op I obs (min wm_\<alpha> wm_\<beta>) < wm_until_op I obs (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>))
                      then [output.Adv (wm_until_op I obs (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>)))] else [])"
    using st stu by (auto simp: S1 S2 feq1 feq2)
  have wle: "wm_\<alpha> \<le> (if k = 1 then i else wm_\<alpha>)" "wm_\<beta> \<le> (if k = 2 then i else wm_\<beta>)"
    using wm_gt by (auto split: if_splits)
  have minmono: "min wm_\<alpha> wm_\<beta> \<le> min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>)"
    by (rule min.mono[OF wle(1) wle(2)])
  have wmmono: "wm_until_op I obs (min wm_\<alpha> wm_\<beta>) \<le> wm_until_op I obs (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>))"
    by (rule wm_until_op_mono[OF Sobs minmono])
  have leC: "wm_until_op I obs (min wm_\<alpha> wm_\<beta>) - 1 \<le> wm_until_op I obs (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>)) - 1"
    using wmmono by simp
  have it2': "clean_up_temporal_fut_pos (wm_until_op I obs (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>)) - 1) I obs back_index sats_seqs = (bi'', ss'')"
    using it2 unfolding feq1 feq2 .
  have wfC: "wf_untili_gc (wm_until_op I obs (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>)) - 1) wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs bi'' ss''"
    by (rule clean_up_temporal_preserves_wf_untili_gc[OF wf it2'[symmetric] leC])
  have wfR: "wf_untili_gc (wm_until_op I obs (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>)) - 1)
       (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>) ooov\<alpha> ooov\<beta> \<alpha> \<beta> (f(k := i)) proj I obs attrs bi'' ss''"
    unfolding wf_untili_gc_def
    by (rule conjI[OF feq1 conjI[OF feq2 wfC[unfolded wf_untili_gc_def, THEN conjunct2, THEN conjunct2]]])
  have sm'': "sats_maximal_fut proj ooov\<alpha> ss''"
    by (rule clean_up_temporal_preserves_sats_maximal_fut_pos[OF it2' sm])
  show ?thesis
  proof (intro exI[where x=bi''] exI[where x=ss''] conjI)
    show "M = until_op (f(k := i)) proj I obs attrs bi'' ss''" by (rule Meq)
    show "wf_untili_gc (wm_until_op I obs (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>)) - 1)
       (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>) ooov\<alpha> ooov\<beta> \<alpha> \<beta> (f(k := i)) proj I obs attrs bi'' ss''"
      by (rule wfR)
    show "sats_maximal_fut proj ooov\<alpha> ss''" by (rule sm'')
    show "out = (if wm_until_op I obs (min wm_\<alpha> wm_\<beta>) < wm_until_op I obs (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>))
                 then [output.Adv (wm_until_op I obs (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>)))] else [])"
      by (rule outeq)
  qed
qed

text \<open>=== PART 4: THE CAPSTONE ===

  Positive twin of \<open>neg_until_op_steps_gc\<close>@NU:7008 (same three-part conclusion - valid_outputs,
  the \<exists>-state-bundle, valid_Adv - which is exactly the shape Correct.thy's NegUntil case consumes
  in ONE lemma, cf. Correct.thy:2479/2501-2509/2561-2562/2617-2619) at until_op / wf_untili_gc /
  UNTIL, structurally the GC version of \<open>until_op_steps_strong\<close>@Until:12786.
  Premise order = NU's (so the per-case "n.prems"(1..6) references port 1:1), with the NEW
  \<open>finite ooov\<alpha>\<close> premise LAST ("n.prems"(7)); arrivals keep it finite, so the threading is by simp.
  The invariant frontier is PINNED at \<open>wm_until_op I obs (min wm_\<alpha> wm_\<beta>) - 1\<close> on both ends
  (matching wf_untili_gc_init / wf_until_gc_repack).  Val/Adv leave obs unchanged; obs' moves only
  via TS.  On Adv the UNTIL spec is frontier-free (unlike NEGUNTIL), so the step contributes no
  Val delta and no BsubA leg is needed there.\<close>

lemma until_op_steps:
  "wf_untili_gc (wm_until_op I obs (min wm_\<alpha> wm_\<beta>) - 1) wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs \<and> sats_maximal_fut proj ooov\<alpha> sats_seqs \<Longrightarrow>
   valid_inputs f attrs is \<Longrightarrow> valid_ts f obs is \<Longrightarrow>
   steps (until_op f proj I obs attrs back_index sats_seqs) is = (out, M) \<Longrightarrow>
   (\<forall>p < min wm_\<alpha> wm_\<beta>. \<exists>t. find (inside_tp p) obs = Some (Literal p t)) \<Longrightarrow>
   (\<forall>(v, j)\<in>ooov\<beta>. length v = length (attrs 2)) \<Longrightarrow>
   finite ooov\<alpha> \<Longrightarrow>
   valid_outputs (wm_until_op I obs (min wm_\<alpha> wm_\<beta>)) (length (sane_union (attrs 1) (attrs 2))) out \<and>
   (\<exists>f' back_index' sats_seqs' obs'. M = until_op f' proj I obs' attrs back_index' sats_seqs' \<and>
     wf_untili_gc
       (wm_until_op I obs' (min (Max (insert wm_\<alpha> {i. input.Adv 1 i \<in> set is})) (Max (insert wm_\<beta> {i. input.Adv 2 i \<in> set is}))) - 1)
       (Max (insert wm_\<alpha> {i. input.Adv 1 i \<in> set is}))
       (Max (insert wm_\<beta> {i. input.Adv 2 i \<in> set is}))
       (ooov\<alpha> \<union> {(v, i). input.Val 1 i v \<in> set is})
       (ooov\<beta> \<union> {(v, i). input.Val 2 i v \<in> set is}) \<alpha> \<beta> f' proj I obs' attrs back_index' sats_seqs' \<and>
     {(v, i). output.Val i v \<in> set out} =
       (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) `
       (UNTIL I obs' attrs (ooov\<alpha> \<union> {(v,i). input.Val 1 i v \<in> set is}) (ooov\<beta> \<union> {(v,i). input.Val 2 i v \<in> set is}) -
        UNTIL I obs attrs ooov\<alpha> ooov\<beta>) \<and>
     UNTIL I obs attrs ooov\<alpha> ooov\<beta> \<subseteq> UNTIL I obs' attrs (ooov\<alpha> \<union> {(v, i). input.Val 1 i v \<in> set is}) (ooov\<beta> \<union> {(v, i). input.Val 2 i v \<in> set is}) \<and>
     obs' = obs_after obs is \<and>
     sats_maximal_fut proj (ooov\<alpha> \<union> {(v, i). input.Val 1 i v \<in> set is}) sats_seqs') \<and>
   valid_Adv {i. output.Adv i \<in> set out} (wm_until_op I obs (min wm_\<alpha> wm_\<beta>))
       (wm_until_op I (obs_after obs is) (min (Max (insert wm_\<alpha> {i. input.Adv 1 i \<in> set is})) (Max (insert wm_\<beta> {i. input.Adv 2 i \<in> set is}))))"
proof (induct f attrs "is" arbitrary: out M wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> obs back_index sats_seqs rule: valid_inputs.induct)
  case (1 f attrs)
  from "1.prems"(4) have o: "out = []" "M = until_op f proj I obs attrs back_index sats_seqs" by auto
  show ?case using o "1.prems"(1)
    by (auto intro!: exI[where x=f] exI[where x=back_index] exI[where x=sats_seqs] exI[where x=obs] simp: valid_Adv_def)
next
  case (2 f attrs k i v "is")
  have wfs2: "wf_untili_gc (wm_until_op I obs (min wm_\<alpha> wm_\<beta>) - 1) wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
    using "2.prems"(1) by simp
  have sm2: "sats_maximal_fut proj ooov\<alpha> sats_seqs" using "2.prems"(1) by simp
  have fin2: "finite ooov\<alpha>" using "2.prems"(7) by simp
  from "2.prems"(2) have fki: "f k \<le> i" and lenv: "length v = length (attrs k)" and vis: "valid_inputs f attrs is" by auto
  have wmf2: "f 1 = wm_\<alpha>" "f 2 = wm_\<beta>" using wfs2 by (simp_all add: wf_untili_gc_def)
  have wm: "if k = 1 then wm_\<alpha> \<le> i else wm_\<beta> \<le> i" using fki wmf2 by (cases "k = 1") (auto dest!: not1_2_eq_2)
  have wfobs2: "wf_obs_seq obs" using wfs2 by (simp add: wf_untili_gc_def)
  have wmle2: "wm_until_op I obs (min wm_\<alpha> wm_\<beta>) \<le> min wm_\<alpha> wm_\<beta>" by (rule wm_until_op_le_arg[OF wfobs2])
  have imin2: "min wm_\<alpha> wm_\<beta> \<le> i" using wm by (cases "k = 1") (auto simp: min_le_iff_disj)
  have mi2: "wm_until_op I obs (min wm_\<alpha> wm_\<beta>) - 1 \<le> i" using wmle2 imin2 by linarith
  have mfr2: "wm_until_op I obs (min wm_\<alpha> wm_\<beta>) - 1 = 0 \<or> wm_until_op I obs (min wm_\<alpha> wm_\<beta>) - 1 < wm_until_op I obs (min wm_\<alpha> wm_\<beta>)"
    by (cases "wm_until_op I obs (min wm_\<alpha> wm_\<beta>)") auto
  obtain out_v M_v where sv: "step (until_op f proj I obs attrs back_index sats_seqs) (input.Val k i v) = (out_v, M_v)" by fastforce
  obtain bi' ss' where Mv: "M_v = until_op f proj I obs attrs bi' ss'"
    and wf': "wf_untili_gc (wm_until_op I obs (min wm_\<alpha> wm_\<beta>) - 1) wm_\<alpha> wm_\<beta> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<alpha> \<beta> f proj I obs attrs bi' ss'"
    and max': "sats_maximal_fut proj (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) ss'"
    and outv: "set out_v = (\<lambda>(v, i). output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) ` (if k = 1 then UNTIL I obs attrs (insert (v, i) ooov\<alpha>) ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta> else UNTIL I obs attrs ooov\<alpha> (insert (v, i) ooov\<beta>) - UNTIL I obs attrs ooov\<alpha> ooov\<beta>)"
    using until_op_step_Val_max[OF wfs2 sm2 fin2 wm mi2 mfr2 lenv sv] by blast
  obtain o_r M_r where sr: "steps (until_op f proj I obs attrs bi' ss') is = (o_r, M_r)" by fastforce
  have outM: "out = out_v @ o_r" "M = M_r" using "2.prems"(4) sv Mv sr unfolding steps_Cons by (auto simp: split_beta)
  have vts: "valid_ts f obs is" using "2.prems"(3) by simp
  note compl2 = "2.prems"(5)
  have D2': "\<forall>(va, j)\<in>(if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>). length va = length (attrs 2)"
  proof (cases "k = 1")
    case True thus ?thesis using "2.prems"(6) by simp
  next
    case False
    hence k2: "k = 2" by (rule not1_2_eq_2)
    have "length v = length (attrs 2)" using lenv k2 by simp
    thus ?thesis using "2.prems"(6) False by auto
  qed
  have fin2': "finite (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)" using fin2 by simp
  note IH = 2(1)[OF conjI[OF wf' max'] vis vts sr compl2 D2' fin2']
  have vo_r: "valid_outputs (wm_until_op I obs (min wm_\<alpha> wm_\<beta>)) (length (sane_union (attrs 1) (attrs 2))) o_r"
    by (rule conjunct1[OF IH])
  have adv_r: "valid_Adv {ia. output.Adv ia \<in> set o_r} (wm_until_op I obs (min wm_\<alpha> wm_\<beta>)) (wm_until_op I (obs_after obs is) (min (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set is})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set is}))))"
    by (rule conjunct2[OF conjunct2[OF IH]])
  from IH[THEN conjunct2, THEN conjunct1] obtain f'' bi'' ss'' obs'' where Mr_eq: "M_r = until_op f'' proj I obs'' attrs bi'' ss''"
    and wf_i: "wf_untili_gc (wm_until_op I obs'' (min (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set is})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set is}))) - 1) (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set is})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set is})) ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). input.Val 1 m w \<in> set is}) ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). input.Val 2 m w \<in> set is}) \<alpha> \<beta> f'' proj I obs'' attrs bi'' ss''"
    and val_i: "{(w, m). output.Val m w \<in> set o_r} = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) ` (UNTIL I obs'' attrs ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). input.Val 1 m w \<in> set is}) ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). input.Val 2 m w \<in> set is}) - UNTIL I obs attrs (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>))"
    and mono_i: "UNTIL I obs attrs (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<subseteq> UNTIL I obs'' attrs ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). input.Val 1 m w \<in> set is}) ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). input.Val 2 m w \<in> set is})"
    and obsp: "obs'' = obs_after obs is"
    and sm_i: "sats_maximal_fut proj ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). input.Val 1 m w \<in> set is}) ss''" by blast
  have advset: "{ia. input.Adv 1 ia \<in> set (input.Val k i v # is)} = {ia. input.Adv 1 ia \<in> set is}"
               "{ia. input.Adv 2 ia \<in> set (input.Val k i v # is)} = {ia. input.Adv 2 ia \<in> set is}" by auto
  have union\<alpha>: "ooov\<alpha> \<union> {(w, m). input.Val 1 m w \<in> set (input.Val k i v # is)} = (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). input.Val 1 m w \<in> set is}"
    by (cases "k = 1") auto
  have union\<beta>: "ooov\<beta> \<union> {(w, m). input.Val 2 m w \<in> set (input.Val k i v # is)} = (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). input.Val 2 m w \<in> set is}"
    by (cases "k = 1") (auto dest!: not1_2_eq_2)
  have sub\<alpha>: "ooov\<alpha> \<subseteq> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)" by auto
  have sub\<beta>: "ooov\<beta> \<subseteq> (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>)" by auto
  have BsubA: "UNTIL I obs attrs ooov\<alpha> ooov\<beta> \<subseteq> UNTIL I obs attrs (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>)"
    by (rule UNTIL_mono[OF sub\<alpha> sub\<beta>])
  have deltaeq: "(if k = 1 then UNTIL I obs attrs (insert (v, i) ooov\<alpha>) ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta> else UNTIL I obs attrs ooov\<alpha> (insert (v, i) ooov\<beta>) - UNTIL I obs attrs ooov\<alpha> ooov\<beta>) = UNTIL I obs attrs (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) - UNTIL I obs attrs ooov\<alpha> ooov\<beta>"
    by (cases "k = 1") auto
  have valout_v: "{(w, m). output.Val m w \<in> set out_v} = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) ` (UNTIL I obs attrs (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) - UNTIL I obs attrs ooov\<alpha> ooov\<beta>)"
    unfolding outv deltaeq by (fastforce simp: image_iff split: prod.splits)
  have allvals: "\<forall>x\<in>set out_v. \<exists>w e. x = output.Val e w" using outv by (auto simp: image_iff split: prod.splits)
  have telescope: "{(w, m). output.Val m w \<in> set out} = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) ` (UNTIL I obs'' attrs ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). input.Val 1 m w \<in> set is}) ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). input.Val 2 m w \<in> set is}) - UNTIL I obs attrs ooov\<alpha> ooov\<beta>)"
  proof -
    have un: "(UNTIL I obs attrs (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) - UNTIL I obs attrs ooov\<alpha> ooov\<beta>) \<union> (UNTIL I obs'' attrs ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). input.Val 1 m w \<in> set is}) ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). input.Val 2 m w \<in> set is}) - UNTIL I obs attrs (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>)) = UNTIL I obs'' attrs ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). input.Val 1 m w \<in> set is}) ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). input.Val 2 m w \<in> set is}) - UNTIL I obs attrs ooov\<alpha> ooov\<beta>"
      using BsubA mono_i by blast
    have "{(w, m). output.Val m w \<in> set out} = {(w, m). output.Val m w \<in> set out_v} \<union> {(w, m). output.Val m w \<in> set o_r}"
      unfolding outM(1) by auto
    also have "... = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) ` ((UNTIL I obs attrs (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) - UNTIL I obs attrs ooov\<alpha> ooov\<beta>) \<union> (UNTIL I obs'' attrs ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). input.Val 1 m w \<in> set is}) ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). input.Val 2 m w \<in> set is}) - UNTIL I obs attrs (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>)))"
      by (simp add: valout_v val_i image_Un)
    finally show ?thesis unfolding un .
  qed
  show ?case
  proof (intro conjI)
    have voa: "valid_outputs (wm_until_op I obs (min wm_\<alpha> wm_\<beta>)) (length (sane_union (attrs 1) (attrs 2))) out_v"
    proof (rule valid_outputs_all_Val, intro ballI)
      fix x assume xin: "x \<in> set out_v"
      then obtain w m where xeq: "x = output.Val m w" using outv by (auto simp: image_iff split: prod.splits)
      have "(w, m) \<in> {(w, m). output.Val m w \<in> set out_v}" using xin xeq by simp
      hence "(w, m) \<in> (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) ` (UNTIL I obs attrs (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) - UNTIL I obs attrs ooov\<alpha> ooov\<beta>)"
        using valout_v by blast
      then obtain w' where mem: "(w', m) \<in> UNTIL I obs attrs (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) - UNTIL I obs attrs ooov\<alpha> ooov\<beta>"
        and weq: "w = perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w'" by auto
      have wj: "wm_until_op I obs (min wm_\<alpha> wm_\<beta>) \<le> m"
      proof (cases "k = 1")
        case True
        have memA: "(w', m) \<in> UNTIL I obs attrs (insert (v, i) ooov\<alpha>) ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>" using mem True by simp
        have "min wm_\<alpha> wm_\<beta> \<le> i" using wm True by (simp add: min.coboundedI1)
        thus ?thesis by (rule UNTIL_Ainsert_delta_wm[OF wfobs2 memA])
      next
        case False
        have memB: "(w', m) \<in> UNTIL I obs attrs ooov\<alpha> (insert (v, i) ooov\<beta>) - UNTIL I obs attrs ooov\<alpha> ooov\<beta>" using mem False by simp
        have "min wm_\<alpha> wm_\<beta> \<le> i" using wm False not1_2_eq_2 by (auto simp: min.coboundedI2)
        thus ?thesis by (rule UNTIL_Binsert_delta_wm[OF wfobs2 memB])
      qed
      have "length w = length (sane_union (attrs 1) (attrs 2))" using weq by simp
      thus "\<exists>ia va. x = output.Val ia va \<and> wm_until_op I obs (min wm_\<alpha> wm_\<beta>) \<le> ia \<and> length va = length (sane_union (attrs 1) (attrs 2))"
        using xeq wj by auto
    qed
    show "valid_outputs (wm_until_op I obs (min wm_\<alpha> wm_\<beta>)) (length (sane_union (attrs 1) (attrs 2))) out"
      unfolding outM(1) by (rule valid_outputs_append[OF voa vo_r allvals])
  next
    show "\<exists>f' back_index' sats_seqs' obs'. M = until_op f' proj I obs' attrs back_index' sats_seqs' \<and>
       wf_untili_gc (wm_until_op I obs' (min (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Val k i v # is)})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Val k i v # is)}))) - 1) (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Val k i v # is)})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Val k i v # is)})) (ooov\<alpha> \<union> {(w, m). input.Val 1 m w \<in> set (input.Val k i v # is)}) (ooov\<beta> \<union> {(w, m). input.Val 2 m w \<in> set (input.Val k i v # is)}) \<alpha> \<beta> f' proj I obs' attrs back_index' sats_seqs' \<and>
       {(w, m). output.Val m w \<in> set out} = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) ` (UNTIL I obs' attrs (ooov\<alpha> \<union> {(w, m). input.Val 1 m w \<in> set (input.Val k i v # is)}) (ooov\<beta> \<union> {(w, m). input.Val 2 m w \<in> set (input.Val k i v # is)}) - UNTIL I obs attrs ooov\<alpha> ooov\<beta>) \<and>
       UNTIL I obs attrs ooov\<alpha> ooov\<beta> \<subseteq> UNTIL I obs' attrs (ooov\<alpha> \<union> {(w, m). input.Val 1 m w \<in> set (input.Val k i v # is)}) (ooov\<beta> \<union> {(w, m). input.Val 2 m w \<in> set (input.Val k i v # is)}) \<and>
       obs' = obs_after obs (input.Val k i v # is) \<and>
       sats_maximal_fut proj (ooov\<alpha> \<union> {(w, m). input.Val 1 m w \<in> set (input.Val k i v # is)}) sats_seqs'"
    proof (intro exI[where x=f''] exI[where x=bi''] exI[where x=ss''] exI[where x=obs''] conjI)
      show "M = until_op f'' proj I obs'' attrs bi'' ss''" using outM(2) Mr_eq by simp
      show "wf_untili_gc (wm_until_op I obs'' (min (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Val k i v # is)})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Val k i v # is)}))) - 1) (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Val k i v # is)})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Val k i v # is)})) (ooov\<alpha> \<union> {(w, m). input.Val 1 m w \<in> set (input.Val k i v # is)}) (ooov\<beta> \<union> {(w, m). input.Val 2 m w \<in> set (input.Val k i v # is)}) \<alpha> \<beta> f'' proj I obs'' attrs bi'' ss''"
        using wf_i unfolding advset union\<alpha> union\<beta> by simp
      show "{(w, m). output.Val m w \<in> set out} = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) ` (UNTIL I obs'' attrs (ooov\<alpha> \<union> {(w, m). input.Val 1 m w \<in> set (input.Val k i v # is)}) (ooov\<beta> \<union> {(w, m). input.Val 2 m w \<in> set (input.Val k i v # is)}) - UNTIL I obs attrs ooov\<alpha> ooov\<beta>)"
        using telescope unfolding union\<alpha> union\<beta> by simp
      show "UNTIL I obs attrs ooov\<alpha> ooov\<beta> \<subseteq> UNTIL I obs'' attrs (ooov\<alpha> \<union> {(w, m). input.Val 1 m w \<in> set (input.Val k i v # is)}) (ooov\<beta> \<union> {(w, m). input.Val 2 m w \<in> set (input.Val k i v # is)})"
        using BsubA mono_i unfolding union\<alpha> union\<beta> by blast
      show "obs'' = obs_after obs (input.Val k i v # is)" using obsp by simp
      show "sats_maximal_fut proj (ooov\<alpha> \<union> {(w, m). input.Val 1 m w \<in> set (input.Val k i v # is)}) ss''"
        using sm_i unfolding union\<alpha> by simp
    qed
  next
    show "valid_Adv {ia. output.Adv ia \<in> set out} (wm_until_op I obs (min wm_\<alpha> wm_\<beta>)) (wm_until_op I (obs_after obs (input.Val k i v # is)) (min (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Val k i v # is)})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Val k i v # is)}))))"
    proof -
      have "{ia. output.Adv ia \<in> set out} = {ia. output.Adv ia \<in> set o_r}" unfolding outM(1) using allvals by auto
      thus ?thesis using adv_r unfolding advset by simp
    qed
  qed
next
  case (3 f attrs k i "is")
  have wf3: "wf_untili_gc (wm_until_op I obs (min wm_\<alpha> wm_\<beta>) - 1) wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
    using "3.prems"(1) by simp
  have sm3: "sats_maximal_fut proj ooov\<alpha> sats_seqs" using "3.prems"(1) by simp
  have fin3: "finite ooov\<alpha>" using "3.prems"(7) by simp
  have wfobs3: "wf_obs_seq obs" using wf3 by (simp add: wf_untili_gc_def)
  have wmf: "f 1 = wm_\<alpha>" "f 2 = wm_\<beta>" using wf3 by (simp_all add: wf_untili_gc_def)
  from "3.prems"(2) have ki: "f k < i" and vis: "valid_inputs (f(k := i)) attrs is" by auto
  have wm_gt: "if k = 1 then wm_\<alpha> < i else wm_\<beta> < i" using ki wmf by (cases "k = 1") (auto dest!: not1_2_eq_2)
  obtain out_a M_a where sa: "step (until_op f proj I obs attrs back_index sats_seqs) (input.Adv k i) = (out_a, M_a)" by fastforce
  from until_op_step_Adv[OF wf3 sm3 wm_gt sa] obtain bi_a ss_a where
      Ma: "M_a = until_op (f(k := i)) proj I obs attrs bi_a ss_a"
    and wfa: "wf_untili_gc (wm_until_op I obs (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>)) - 1) (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>) ooov\<alpha> ooov\<beta> \<alpha> \<beta> (f(k := i)) proj I obs attrs bi_a ss_a"
    and maxa: "sats_maximal_fut proj ooov\<alpha> ss_a"
    and outa: "out_a = (if wm_until_op I obs (min wm_\<alpha> wm_\<beta>) < wm_until_op I obs (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>)) then [output.Adv (wm_until_op I obs (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>)))] else [])"
    by blast
  obtain oi Mi where si: "steps (until_op (f(k := i)) proj I obs attrs bi_a ss_a) is = (oi, Mi)" by fastforce
  have outM: "out = out_a @ oi" "M = Mi" using "3.prems"(4) sa Ma si unfolding steps_Cons by (auto simp: split_beta)
  have vts: "valid_ts (f(k := i)) obs is" using "3.prems"(3) by simp
  have advprec: "\<forall>p < i. \<exists>t. find (inside_tp p) obs = Some (Literal p t)" using "3.prems"(3) by simp
  have minle3: "min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>) \<le> i" by (cases "k = 1") (auto dest!: not1_2_eq_2)
  have compl3: "\<forall>p < min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>). \<exists>t. find (inside_tp p) obs = Some (Literal p t)"
  proof (intro allI impI)
    fix p assume "p < min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>)"
    hence "p < i" using minle3 by linarith
    thus "\<exists>t. find (inside_tp p) obs = Some (Literal p t)" using advprec by blast
  qed
  note IH = 3(1)[OF conjI[OF wfa maxa] vis vts si compl3 "3.prems"(6) fin3]
  from IH have vo_i: "valid_outputs (wm_until_op I obs (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>))) (length (sane_union (attrs 1) (attrs 2))) oi"
    and adv_i: "valid_Adv {ia. output.Adv ia \<in> set oi} (wm_until_op I obs (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>))) (wm_until_op I (obs_after obs is) (min (Max (insert (if k = 1 then i else wm_\<alpha>) {ia. input.Adv 1 ia \<in> set is})) (Max (insert (if k = 2 then i else wm_\<beta>) {ia. input.Adv 2 ia \<in> set is}))))" by auto
  from IH obtain f'' bi' ss' obs' where Mi_eq: "Mi = until_op f'' proj I obs' attrs bi' ss'"
    and wf_i: "wf_untili_gc (wm_until_op I obs' (min (Max (insert (if k = 1 then i else wm_\<alpha>) {ia. input.Adv 1 ia \<in> set is})) (Max (insert (if k = 2 then i else wm_\<beta>) {ia. input.Adv 2 ia \<in> set is}))) - 1) (Max (insert (if k = 1 then i else wm_\<alpha>) {ia. input.Adv 1 ia \<in> set is})) (Max (insert (if k = 2 then i else wm_\<beta>) {ia. input.Adv 2 ia \<in> set is})) (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set is}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set is}) \<alpha> \<beta> f'' proj I obs' attrs bi' ss'"
    and val_i: "{(v, ia). output.Val ia v \<in> set oi} = (\<lambda>(v, ia). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, ia)) ` (UNTIL I obs' attrs (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set is}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set is}) - UNTIL I obs attrs ooov\<alpha> ooov\<beta>)"
    and mono_i: "UNTIL I obs attrs ooov\<alpha> ooov\<beta> \<subseteq> UNTIL I obs' attrs (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set is}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set is})"
    and obsp: "obs' = obs_after obs is"
    and sm_i: "sats_maximal_fut proj (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set is}) ss'" by blast
  have m01: "wm_until_op I obs (min wm_\<alpha> wm_\<beta>) \<le> wm_until_op I obs (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>))"
    by (rule wm_until_op_mono[OF wfobs3]) (use wm_gt in \<open>auto split: if_splits\<close>)
  have m12: "wm_until_op I obs (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>)) \<le> wm_until_op I (obs_after obs is) (min (Max (insert (if k = 1 then i else wm_\<alpha>) {ia. input.Adv 1 ia \<in> set is})) (Max (insert (if k = 2 then i else wm_\<beta>) {ia. input.Adv 2 ia \<in> set is})))"
    by (rule valid_Adv_imp_le[OF adv_i])
  have voi0: "valid_outputs (wm_until_op I obs (min wm_\<alpha> wm_\<beta>)) (length (sane_union (attrs 1) (attrs 2))) oi"
    using valid_outputs_antimono[OF vo_i m01] .
  have obsafter_adv: "obs_after obs (input.Adv k i # is) = obs_after obs is" by simp
  have fina: "finite {ia. input.Adv 1 ia \<in> set is}" "finite {ia. input.Adv 2 ia \<in> set is}" by (rule finite_adv)+
  have advset: "{ia. input.Adv 1 ia \<in> set (input.Adv k i # is)} = (if k = 1 then insert i {ia. input.Adv 1 ia \<in> set is} else {ia. input.Adv 1 ia \<in> set is})"
               "{ia. input.Adv 2 ia \<in> set (input.Adv k i # is)} = (if k = 2 then insert i {ia. input.Adv 2 ia \<in> set is} else {ia. input.Adv 2 ia \<in> set is})" by auto
  have valset: "{(v, ia). input.Val 1 ia v \<in> set (input.Adv k i # is)} = {(v, ia). input.Val 1 ia v \<in> set is}"
               "{(v, ia). input.Val 2 ia v \<in> set (input.Adv k i # is)} = {(v, ia). input.Val 2 ia v \<in> set is}" by auto
  have mxa: "Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)}) = Max (insert (if k = 1 then i else wm_\<alpha>) {ia. input.Adv 1 ia \<in> set is})"
  proof (cases "k = 1")
    case True
    have "Max (insert wm_\<alpha> (insert i {ia. input.Adv 1 ia \<in> set is})) = max wm_\<alpha> (Max (insert i {ia. input.Adv 1 ia \<in> set is}))"
      using fina(1) by (simp add: Max_insert)
    also have "\<dots> = Max (insert i {ia. input.Adv 1 ia \<in> set is})"
    proof -
      have "i \<le> Max (insert i {ia. input.Adv 1 ia \<in> set is})" by (rule Max_ge[OF finite.insertI[OF fina(1)] insertI1])
      thus ?thesis using True wm_gt by simp
    qed
    finally show ?thesis using True advset(1) by simp
  next
    case False thus ?thesis by (simp add: advset(1))
  qed
  have mxb: "Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Adv k i # is)}) = Max (insert (if k = 2 then i else wm_\<beta>) {ia. input.Adv 2 ia \<in> set is})"
  proof (cases "k = 2")
    case True
    have "Max (insert wm_\<beta> (insert i {ia. input.Adv 2 ia \<in> set is})) = max wm_\<beta> (Max (insert i {ia. input.Adv 2 ia \<in> set is}))"
      using fina(2) by (simp add: Max_insert)
    also have "\<dots> = Max (insert i {ia. input.Adv 2 ia \<in> set is})"
    proof -
      have "i \<le> Max (insert i {ia. input.Adv 2 ia \<in> set is})" by (rule Max_ge[OF finite.insertI[OF fina(2)] insertI1])
      thus ?thesis using True wm_gt by simp
    qed
    finally show ?thesis using True advset(2) by simp
  next
    case False thus ?thesis using not2_2_eq_1 by (auto simp: advset(2))
  qed
  have novals_a: "{(w, m). output.Val m w \<in> set out_a} = {}"
    unfolding outa by (auto split: if_splits)
  have advout_a: "{ia. output.Adv ia \<in> set out_a} = (if wm_until_op I obs (min wm_\<alpha> wm_\<beta>) < wm_until_op I obs (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>)) then {wm_until_op I obs (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>))} else {})"
    unfolding outa by (auto split: if_splits)
  have stepAdv: "valid_Adv {ia. output.Adv ia \<in> set out_a} (wm_until_op I obs (min wm_\<alpha> wm_\<beta>)) (wm_until_op I obs (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>)))"
    unfolding advout_a using m01
    by (cases "wm_until_op I obs (min wm_\<alpha> wm_\<beta>) < wm_until_op I obs (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>))") (auto simp: valid_Adv_def)
  show ?case
  proof (intro conjI)
    show "valid_outputs (wm_until_op I obs (min wm_\<alpha> wm_\<beta>)) (length (sane_union (attrs 1) (attrs 2))) out"
      unfolding outM(1) outa
    proof (cases "wm_until_op I obs (min wm_\<alpha> wm_\<beta>) < wm_until_op I obs (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>))")
      case True
      have "valid_outputs (wm_until_op I obs (min wm_\<alpha> wm_\<beta>)) (length (sane_union (attrs 1) (attrs 2))) ([output.Adv (wm_until_op I obs (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>)))] @ oi)"
        using True vo_i by simp
      thus "valid_outputs (wm_until_op I obs (min wm_\<alpha> wm_\<beta>)) (length (sane_union (attrs 1) (attrs 2))) ((if wm_until_op I obs (min wm_\<alpha> wm_\<beta>) < wm_until_op I obs (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>)) then [output.Adv (wm_until_op I obs (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>)))] else []) @ oi)"
        using True by simp
    next
      case False
      thus "valid_outputs (wm_until_op I obs (min wm_\<alpha> wm_\<beta>)) (length (sane_union (attrs 1) (attrs 2))) ((if wm_until_op I obs (min wm_\<alpha> wm_\<beta>) < wm_until_op I obs (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>)) then [output.Adv (wm_until_op I obs (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>)))] else []) @ oi)"
        using voi0 by simp
    qed
  next
    show "\<exists>f' back_index' sats_seqs' obs'. M = until_op f' proj I obs' attrs back_index' sats_seqs' \<and>
       wf_untili_gc (wm_until_op I obs' (min (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Adv k i # is)}))) - 1) (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Adv k i # is)})) (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.Adv k i # is)}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set (input.Adv k i # is)}) \<alpha> \<beta> f' proj I obs' attrs back_index' sats_seqs' \<and>
       {(v, ia). output.Val ia v \<in> set out} = (\<lambda>(v, ia). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, ia)) ` (UNTIL I obs' attrs (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.Adv k i # is)}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set (input.Adv k i # is)}) - UNTIL I obs attrs ooov\<alpha> ooov\<beta>) \<and>
       UNTIL I obs attrs ooov\<alpha> ooov\<beta> \<subseteq> UNTIL I obs' attrs (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.Adv k i # is)}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set (input.Adv k i # is)}) \<and>
       obs' = obs_after obs (input.Adv k i # is) \<and>
       sats_maximal_fut proj (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.Adv k i # is)}) sats_seqs'"
    proof (intro exI[where x=f''] exI[where x=bi'] exI[where x=ss'] exI[where x=obs'] conjI)
      show "M = until_op f'' proj I obs' attrs bi' ss'" using outM(2) Mi_eq by simp
      show "wf_untili_gc (wm_until_op I obs' (min (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Adv k i # is)}))) - 1) (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Adv k i # is)})) (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.Adv k i # is)}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set (input.Adv k i # is)}) \<alpha> \<beta> f'' proj I obs' attrs bi' ss'"
        using wf_i unfolding mxa mxb valset by simp
      show "{(v, ia). output.Val ia v \<in> set out} = (\<lambda>(v, ia). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, ia)) ` (UNTIL I obs' attrs (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.Adv k i # is)}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set (input.Adv k i # is)}) - UNTIL I obs attrs ooov\<alpha> ooov\<beta>)"
        using val_i outM(1) novals_a unfolding valset by auto
      show "UNTIL I obs attrs ooov\<alpha> ooov\<beta> \<subseteq> UNTIL I obs' attrs (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.Adv k i # is)}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set (input.Adv k i # is)})"
        using mono_i unfolding valset by simp
      show "obs' = obs_after obs (input.Adv k i # is)" using obsp by simp
      show "sats_maximal_fut proj (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.Adv k i # is)}) ss'"
        using sm_i unfolding valset by simp
    qed
  next
    have setout: "{ia. output.Adv ia \<in> set out} = {ia. output.Adv ia \<in> set out_a} \<union> {ia. output.Adv ia \<in> set oi}"
      unfolding outM(1) by auto
    show "valid_Adv {ia. output.Adv ia \<in> set out} (wm_until_op I obs (min wm_\<alpha> wm_\<beta>)) (wm_until_op I (obs_after obs (input.Adv k i # is)) (min (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Adv k i # is)}))))"
      unfolding setout mxa mxb obsafter_adv
      using valid_Adv_trans[OF stepAdv adv_i m01 m12] by simp
  qed
next
  case (4 f attrs tp ts "is")
  define obs' where "obs' = insert_into_obsseq tp ts obs"
  have wfs4: "wf_untili_gc (wm_until_op I obs (min wm_\<alpha> wm_\<beta>) - 1) wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
    using "4.prems"(1) by simp
  have sm4: "sats_maximal_fut proj ooov\<alpha> sats_seqs" using "4.prems"(1) by simp
  have fin4: "finite ooov\<alpha>" using "4.prems"(7) by simp
  have wfobs: "wf_obs_seq obs" using wfs4 by (simp add: wf_untili_gc_def)
  have wmle: "wm_until_op I obs (min wm_\<alpha> wm_\<beta>) \<le> min wm_\<alpha> wm_\<beta>" by (rule wm_until_op_le_arg[OF wfobs])
  from "4.prems"(2) have vis: "valid_inputs f attrs is" by simp
  have C3: "min (f 1) (f 2) \<le> tp \<and> (\<forall>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t)
         \<and> fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts
         \<and> enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))
         \<and> valid_ts f (insert_into_obsseq tp ts obs) is"
    using "4.prems"(3) by simp
  have tpc: "min (f 1) (f 2) \<le> tp" using C3 by simp
  have notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t" using C3 by simp
  have tslo: "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts" using C3 by simp
  have tshi: "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))" using C3 by simp
  have vts': "valid_ts f obs' is" using C3 by (simp add: obs'_def)
  have S1: "f 1 = wm_\<alpha>" using wfs4 by (simp add: wf_untili_gc_def)
  have S2: "f 2 = wm_\<beta>" using wfs4 by (simp add: wf_untili_gc_def)
  have exJ: "\<And>j. j < wm_until_op I obs (min wm_\<alpha> wm_\<beta>) - 1 \<Longrightarrow> snd (approximate_ts j obs) = enat (fst (approximate_ts j obs))"
  proof -
    fix j assume "j < wm_until_op I obs (min wm_\<alpha> wm_\<beta>) - 1"
    hence "j < min wm_\<alpha> wm_\<beta>" using wmle by linarith
    thus "snd (approximate_ts j obs) = enat (fst (approximate_ts j obs))" by (rule compl_imp_exact[OF "4.prems"(5)])
  qed
  have exFr: "0 < wm_until_op I obs (min wm_\<alpha> wm_\<beta>) - 1 \<Longrightarrow> snd (approximate_ts (wm_until_op I obs (min wm_\<alpha> wm_\<beta>) - 1) obs) = enat (fst (approximate_ts (wm_until_op I obs (min wm_\<alpha> wm_\<beta>) - 1) obs))"
  proof -
    assume "0 < wm_until_op I obs (min wm_\<alpha> wm_\<beta>) - 1"
    hence "wm_until_op I obs (min wm_\<alpha> wm_\<beta>) - 1 < min wm_\<alpha> wm_\<beta>" using wmle by linarith
    thus ?thesis by (rule compl_imp_exact[OF "4.prems"(5)])
  qed
  have exM: "0 < wm_until_op I obs (min wm_\<alpha> wm_\<beta>) - 1 \<Longrightarrow> (\<And>p. enat (fst (approximate_ts p obs)) \<le> enat (fst (approximate_ts (wm_until_op I obs (min wm_\<alpha> wm_\<beta>) - 1) obs)) + right I \<Longrightarrow> snd (approximate_ts p obs) = enat (fst (approximate_ts p obs)))"
  proof -
    assume pos: "0 < wm_until_op I obs (min wm_\<alpha> wm_\<beta>) - 1"
    have ne: "{i. \<forall>l < min wm_\<alpha> wm_\<beta>. enat (fst (approximate_ts l obs)) \<le> snd (approximate_ts i obs) + right I} \<noteq> {}"
      by (rule wm_until_op_set_nonempty[OF wfobs])
    have notin: "wm_until_op I obs (min wm_\<alpha> wm_\<beta>) - 1 \<notin> {i. \<forall>l < min wm_\<alpha> wm_\<beta>. enat (fst (approximate_ts l obs)) \<le> snd (approximate_ts i obs) + right I}"
    proof
      assume a: "wm_until_op I obs (min wm_\<alpha> wm_\<beta>) - 1 \<in> {i. \<forall>l < min wm_\<alpha> wm_\<beta>. enat (fst (approximate_ts l obs)) \<le> snd (approximate_ts i obs) + right I}"
      have le1: "Inf {i. \<forall>l < min wm_\<alpha> wm_\<beta>. enat (fst (approximate_ts l obs)) \<le> snd (approximate_ts i obs) + right I} \<le> wm_until_op I obs (min wm_\<alpha> wm_\<beta>) - 1"
        by (rule wellorder_Inf_le1[OF a])
      have "wm_until_op I obs (min wm_\<alpha> wm_\<beta>) \<le> wm_until_op I obs (min wm_\<alpha> wm_\<beta>) - 1"
        using le1 by (simp add: wm_until_op_def)
      thus False using pos by linarith
    qed
    from notin obtain l0 where l0lt: "l0 < min wm_\<alpha> wm_\<beta>"
      and l0gt: "\<not> (enat (fst (approximate_ts l0 obs)) \<le> snd (approximate_ts (wm_until_op I obs (min wm_\<alpha> wm_\<beta>) - 1) obs) + right I)"
      by blast
    fix p assume hp: "enat (fst (approximate_ts p obs)) \<le> enat (fst (approximate_ts (wm_until_op I obs (min wm_\<alpha> wm_\<beta>) - 1) obs)) + right I"
    have lohi: "enat (fst (approximate_ts (wm_until_op I obs (min wm_\<alpha> wm_\<beta>) - 1) obs)) \<le> snd (approximate_ts (wm_until_op I obs (min wm_\<alpha> wm_\<beta>) - 1) obs)"
      by (rule approximate_ts_lo_le_hi[OF wfobs])
    have chain: "enat (fst (approximate_ts p obs)) < enat (fst (approximate_ts l0 obs))"
    proof -
      have s1: "enat (fst (approximate_ts (wm_until_op I obs (min wm_\<alpha> wm_\<beta>) - 1) obs)) + right I \<le> snd (approximate_ts (wm_until_op I obs (min wm_\<alpha> wm_\<beta>) - 1) obs) + right I"
        using lohi by (rule add_right_mono)
      have s2: "enat (fst (approximate_ts p obs)) \<le> snd (approximate_ts (wm_until_op I obs (min wm_\<alpha> wm_\<beta>) - 1) obs) + right I"
        using hp s1 by (rule order_trans)
      have s3: "snd (approximate_ts (wm_until_op I obs (min wm_\<alpha> wm_\<beta>) - 1) obs) + right I < enat (fst (approximate_ts l0 obs))"
        using l0gt by (simp add: not_le)
      show ?thesis using s2 s3 by (rule order.strict_trans1)
    qed
    have plt: "p < l0"
    proof (rule ccontr)
      assume "\<not> p < l0"
      hence le: "l0 \<le> p" by simp
      have "fst (approximate_ts l0 obs) \<le> fst (approximate_ts p obs)"
        by (rule conjunct1[OF approximate_ts_mono[OF wfobs le]])
      thus False using chain by simp
    qed
    have "p < min wm_\<alpha> wm_\<beta>" using plt l0lt by (rule less_trans)
    thus "snd (approximate_ts p obs) = enat (fst (approximate_ts p obs))"
      by (rule compl_imp_exact[OF "4.prems"(5)])
  qed
  obtain out_t M_t where stt: "step (until_op f proj I obs attrs back_index sats_seqs) (input.TS tp ts) = (out_t, M_t)" by fastforce
  from until_op_step_TS[OF wfs4 fin4 notlit tslo tshi sm4 exJ exFr exM stt] obtain bi_t ss_t where
      Mt: "M_t = until_op f proj I (insert_into_obsseq tp ts obs) attrs bi_t ss_t"
    and wf': "wf_untili_gc (wm_until_op I obs (min wm_\<alpha> wm_\<beta>) - 1) wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I (insert_into_obsseq tp ts obs) attrs bi_t ss_t"
    and sm_t: "sats_maximal_fut proj ooov\<alpha> ss_t"
    and outt: "set out_t = (\<lambda>(v, ia). output.Val ia (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) ` (UNTIL I (insert_into_obsseq tp ts obs) attrs ooov\<alpha> ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>)"
    by blast
  have Mt': "M_t = until_op f proj I obs' attrs bi_t ss_t" using Mt by (simp add: obs'_def)
  have wf'o: "wf_untili_gc (wm_until_op I obs (min wm_\<alpha> wm_\<beta>) - 1) wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs' attrs bi_t ss_t"
    using wf' by (simp add: obs'_def)
  have outt': "set out_t = (\<lambda>(v, ia). output.Val ia (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) ` (UNTIL I obs' attrs ooov\<alpha> ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>)"
    using outt by (simp add: obs'_def)
  have wfobs': "wf_obs_seq obs'" unfolding obs'_def by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  have preqc: "\<And>p. p < min wm_\<alpha> wm_\<beta> \<Longrightarrow> approximate_ts p obs' = approximate_ts p obs"
  proof -
    fix p assume pw: "p < min wm_\<alpha> wm_\<beta>"
    have exact: "snd (approximate_ts p obs) = enat (fst (approximate_ts p obs))" by (rule compl_imp_exact[OF "4.prems"(5) pw])
    show "approximate_ts p obs' = approximate_ts p obs"
      unfolding obs'_def by (rule approximate_ts_insert_exact[OF wfobs notlit tslo tshi exact])
  qed
  have stab: "wm_until_op I obs (min wm_\<alpha> wm_\<beta>) = wm_until_op I obs' (min wm_\<alpha> wm_\<beta>)"
  proof (cases "min wm_\<alpha> wm_\<beta> = 0")
    case True thus ?thesis by (simp add: wm_until_op_def)
  next
    case False hence pos: "0 < min wm_\<alpha> wm_\<beta>" by simp
    show ?thesis by (rule wm_until_op_TS_stable[OF wfobs preqc pos])
  qed
  have wf'2: "wf_untili_gc (wm_until_op I obs' (min wm_\<alpha> wm_\<beta>) - 1) wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs' attrs bi_t ss_t"
    using wf'o stab by simp
  obtain o_r M_r where sr: "steps (until_op f proj I obs' attrs bi_t ss_t) is = (o_r, M_r)" by fastforce
  have outM: "out = out_t @ o_r" "M = M_r"
    using "4.prems"(4) stt Mt' sr unfolding steps_Cons by (auto simp: split_beta)
  have complTS: "\<forall>p < min wm_\<alpha> wm_\<beta>. \<exists>t. find (inside_tp p) obs' = Some (Literal p t)"
  proof (intro allI impI)
    fix p assume pm: "p < min wm_\<alpha> wm_\<beta>"
    then obtain t where lp: "find (inside_tp p) obs = Some (Literal p t)" using "4.prems"(5) by blast
    have tpne: "tp \<noteq> 0" using tpc pm S1 S2 by auto
    have "find (inside_tp p) obs' = Some (Literal p t)"
      unfolding obs'_def by (rule insert_preserves_lit_cover[OF wfobs notlit tslo tshi tpne lp])
    thus "\<exists>t. find (inside_tp p) obs' = Some (Literal p t)" by blast
  qed
  note IH = 4(1)[OF conjI[OF wf'2 sm_t] vis vts' sr complTS "4.prems"(6) fin4]
  from IH have vo_i0: "valid_outputs (wm_until_op I obs' (min wm_\<alpha> wm_\<beta>)) (length (sane_union (attrs 1) (attrs 2))) o_r"
    and adv_i0: "valid_Adv {ia. output.Adv ia \<in> set o_r} (wm_until_op I obs' (min wm_\<alpha> wm_\<beta>)) (wm_until_op I (obs_after obs' is) (min (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set is})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set is}))))" by auto
  have vo_i: "valid_outputs (wm_until_op I obs (min wm_\<alpha> wm_\<beta>)) (length (sane_union (attrs 1) (attrs 2))) o_r" using vo_i0 stab by simp
  have adv_i: "valid_Adv {ia. output.Adv ia \<in> set o_r} (wm_until_op I obs (min wm_\<alpha> wm_\<beta>)) (wm_until_op I (obs_after obs' is) (min (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set is})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set is}))))" using adv_i0 stab by simp
  from IH obtain f'' bi'' ss'' obs'' where Mr_eq: "M_r = until_op f'' proj I obs'' attrs bi'' ss''"
    and wf_i: "wf_untili_gc (wm_until_op I obs'' (min (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set is})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set is}))) - 1) (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set is})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set is})) (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set is}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set is}) \<alpha> \<beta> f'' proj I obs'' attrs bi'' ss''"
    and val_i: "{(v, ia). output.Val ia v \<in> set o_r} = (\<lambda>(v, ia). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, ia)) ` (UNTIL I obs'' attrs (ooov\<alpha> \<union> {(v,ia). input.Val 1 ia v \<in> set is}) (ooov\<beta> \<union> {(v,ia). input.Val 2 ia v \<in> set is}) - UNTIL I obs' attrs ooov\<alpha> ooov\<beta>)"
    and mono_i: "UNTIL I obs' attrs ooov\<alpha> ooov\<beta> \<subseteq> UNTIL I obs'' attrs (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set is}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set is})"
    and obsp: "obs'' = obs_after obs' is"
    and sm_i: "sats_maximal_fut proj (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set is}) ss''" by blast
  have BsubA: "UNTIL I obs attrs ooov\<alpha> ooov\<beta> \<subseteq> UNTIL I obs' attrs ooov\<alpha> ooov\<beta>"
    unfolding obs'_def by (rule UNTIL_obs_mono[OF wfobs notlit tslo tshi])
  have obsafter_ts: "obs_after obs (input.TS tp ts # is) = obs_after obs' is" by (simp add: obs'_def)
  have advset: "{ia. input.Adv 1 ia \<in> set (input.TS tp ts # is)} = {ia. input.Adv 1 ia \<in> set is}"
               "{ia. input.Adv 2 ia \<in> set (input.TS tp ts # is)} = {ia. input.Adv 2 ia \<in> set is}" by auto
  have valset: "{(v, ia). input.Val 1 ia v \<in> set (input.TS tp ts # is)} = {(v, ia). input.Val 1 ia v \<in> set is}"
               "{(v, ia). input.Val 2 ia v \<in> set (input.TS tp ts # is)} = {(v, ia). input.Val 2 ia v \<in> set is}" by auto
  have valout_t: "{(v, ia). output.Val ia v \<in> set out_t} = (\<lambda>(v, ia). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, ia)) ` (UNTIL I obs' attrs ooov\<alpha> ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>)"
    unfolding outt' by (fastforce simp: image_iff split: prod.splits)
  have allvals_t: "\<forall>x\<in>set out_t. \<exists>w e. x = output.Val e w" using outt' by (auto simp: image_iff split: prod.splits)
  have telescope: "{(v, ia). output.Val ia v \<in> set out} = (\<lambda>(v, ia). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, ia)) ` (UNTIL I obs'' attrs (ooov\<alpha> \<union> {(v,ia). input.Val 1 ia v \<in> set is}) (ooov\<beta> \<union> {(v,ia). input.Val 2 ia v \<in> set is}) - UNTIL I obs attrs ooov\<alpha> ooov\<beta>)"
  proof -
    have un: "(UNTIL I obs' attrs ooov\<alpha> ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>) \<union> (UNTIL I obs'' attrs (ooov\<alpha> \<union> {(v,ia). input.Val 1 ia v \<in> set is}) (ooov\<beta> \<union> {(v,ia). input.Val 2 ia v \<in> set is}) - UNTIL I obs' attrs ooov\<alpha> ooov\<beta>) = UNTIL I obs'' attrs (ooov\<alpha> \<union> {(v,ia). input.Val 1 ia v \<in> set is}) (ooov\<beta> \<union> {(v,ia). input.Val 2 ia v \<in> set is}) - UNTIL I obs attrs ooov\<alpha> ooov\<beta>"
      using BsubA mono_i by blast
    have "{(v, ia). output.Val ia v \<in> set out} = {(v, ia). output.Val ia v \<in> set out_t} \<union> {(v, ia). output.Val ia v \<in> set o_r}"
      unfolding outM(1) by auto
    also have "... = (\<lambda>(v, ia). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, ia)) ` ((UNTIL I obs' attrs ooov\<alpha> ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>) \<union> (UNTIL I obs'' attrs (ooov\<alpha> \<union> {(v,ia). input.Val 1 ia v \<in> set is}) (ooov\<beta> \<union> {(v,ia). input.Val 2 ia v \<in> set is}) - UNTIL I obs' attrs ooov\<alpha> ooov\<beta>))"
      by (simp only: valout_t val_i image_Un)
    finally show ?thesis unfolding un .
  qed
  show ?case
  proof (intro conjI)
    have voa: "valid_outputs (wm_until_op I obs (min wm_\<alpha> wm_\<beta>)) (length (sane_union (attrs 1) (attrs 2))) out_t"
    proof (rule valid_outputs_all_Val, intro ballI)
      fix x assume xin: "x \<in> set out_t"
      then obtain w j where xeq: "x = output.Val j w" using allvals_t by blast
      have "(w, j) \<in> {(w, j). output.Val j w \<in> set out_t}" using xin xeq by simp
      hence "(w, j) \<in> (\<lambda>(v, ia). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, ia)) ` (UNTIL I obs' attrs ooov\<alpha> ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>)"
        using valout_t by blast
      then obtain w' where mem: "(w', j) \<in> UNTIL I obs' attrs ooov\<alpha> ooov\<beta> - UNTIL I obs attrs ooov\<alpha> ooov\<beta>"
        and weq: "w = perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w'" by auto
      have wj: "wm_until_op I obs (min wm_\<alpha> wm_\<beta>) \<le> j"
        by (rule UNTIL_TS_delta_wm[OF wfobs wfobs' obs'_def notlit tslo tshi "4.prems"(5) stab mem])
      have "length w = length (sane_union (attrs 1) (attrs 2))" using weq by simp
      thus "\<exists>ia va. x = output.Val ia va \<and> wm_until_op I obs (min wm_\<alpha> wm_\<beta>) \<le> ia \<and> length va = length (sane_union (attrs 1) (attrs 2))"
        using xeq wj by auto
    qed
    show "valid_outputs (wm_until_op I obs (min wm_\<alpha> wm_\<beta>)) (length (sane_union (attrs 1) (attrs 2))) out"
      unfolding outM(1) by (rule valid_outputs_append[OF voa vo_i allvals_t])
  next
    show "\<exists>f' back_index' sats_seqs' obs'. M = until_op f' proj I obs' attrs back_index' sats_seqs' \<and>
       wf_untili_gc (wm_until_op I obs' (min (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.TS tp ts # is)})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.TS tp ts # is)}))) - 1) (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.TS tp ts # is)})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.TS tp ts # is)})) (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.TS tp ts # is)}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set (input.TS tp ts # is)}) \<alpha> \<beta> f' proj I obs' attrs back_index' sats_seqs' \<and>
       {(v, ia). output.Val ia v \<in> set out} = (\<lambda>(v, ia). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, ia)) ` (UNTIL I obs' attrs (ooov\<alpha> \<union> {(v,ia). input.Val 1 ia v \<in> set (input.TS tp ts # is)}) (ooov\<beta> \<union> {(v,ia). input.Val 2 ia v \<in> set (input.TS tp ts # is)}) - UNTIL I obs attrs ooov\<alpha> ooov\<beta>) \<and>
       UNTIL I obs attrs ooov\<alpha> ooov\<beta> \<subseteq> UNTIL I obs' attrs (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.TS tp ts # is)}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set (input.TS tp ts # is)}) \<and>
       obs' = obs_after obs (input.TS tp ts # is) \<and>
       sats_maximal_fut proj (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.TS tp ts # is)}) sats_seqs'"
    proof (intro exI[where x=f''] exI[where x=bi''] exI[where x=ss''] exI[where x=obs''] conjI)
      show "M = until_op f'' proj I obs'' attrs bi'' ss''" using outM(2) Mr_eq by simp
      show "wf_untili_gc (wm_until_op I obs'' (min (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.TS tp ts # is)})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.TS tp ts # is)}))) - 1) (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.TS tp ts # is)})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.TS tp ts # is)})) (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.TS tp ts # is)}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set (input.TS tp ts # is)}) \<alpha> \<beta> f'' proj I obs'' attrs bi'' ss''"
        using wf_i unfolding advset valset by simp
      show "{(v, ia). output.Val ia v \<in> set out} = (\<lambda>(v, ia). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, ia)) ` (UNTIL I obs'' attrs (ooov\<alpha> \<union> {(v,ia). input.Val 1 ia v \<in> set (input.TS tp ts # is)}) (ooov\<beta> \<union> {(v,ia). input.Val 2 ia v \<in> set (input.TS tp ts # is)}) - UNTIL I obs attrs ooov\<alpha> ooov\<beta>)"
        using telescope unfolding valset by simp
      show "UNTIL I obs attrs ooov\<alpha> ooov\<beta> \<subseteq> UNTIL I obs'' attrs (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.TS tp ts # is)}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set (input.TS tp ts # is)})"
        using BsubA mono_i unfolding valset by blast
      show "obs'' = obs_after obs (input.TS tp ts # is)" using obsp by (simp add: obs'_def)
      show "sats_maximal_fut proj (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.TS tp ts # is)}) ss''"
        using sm_i unfolding valset by simp
    qed
  next
    show "valid_Adv {ia. output.Adv ia \<in> set out} (wm_until_op I obs (min wm_\<alpha> wm_\<beta>)) (wm_until_op I (obs_after obs (input.TS tp ts # is)) (min (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.TS tp ts # is)})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.TS tp ts # is)}))))"
    proof -
      have "{ia. output.Adv ia \<in> set out} = {ia. output.Adv ia \<in> set o_r}"
        unfolding outM(1) using allvals_t by auto
      thus ?thesis using adv_i unfolding advset obsafter_ts by simp
    qed
  qed
qed

end
