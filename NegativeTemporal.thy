theory NegativeTemporal
imports
  Until
  Since
begin

text \<open>Shared invariant for the negated temporal operators: NegSince (mode = Past) and
  NegUntil (mode = Future).  The sequence condition is the ABSENCE of \<alpha> below the
  \<alpha>-frontier; \<open>absent_below\<close> is the confirmed-absence set fed into the \<alpha>-slot of the
  reused Since/Until sat machinery (\<open>wf_Sats\<close> / \<open>wf_Sats_fut\<close>).  \<open>mode\<close> dispatches direction.\<close>

definition absent_below :: "nat \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set" where
  "absent_below wmi A = {(a, k). k < wmi \<and> (a, k) \<notin> A}"

text \<open>\<open>live_tp m I obs n\<close>: the tp \<open>n\<close> is NOT garbage-collected at frontier \<open>m\<close>.  This is
  exactly the (negated) drop condition of \<open>clean_up_pseq\<close> / \<open>clean_up_sats\<close> (Past) \<dash> a tp is
  dead iff it lies below the frontier AND its interval has fully expired by the frontier ts.
  Used to relativise the state\<dash>verdict relation in \<open>wf_negi\<close> to the live region, so that
  \<open>clean_up_temporal\<close> preserves the invariant intrinsically (cf. AntiJoin \<open>wf_antijoini\<close>).\<close>
definition live_tp :: "tp \<Rightarrow> Interval.\<I> \<Rightarrow> obs_seq \<Rightarrow> tp \<Rightarrow> bool" where
  "live_tp m I obs n \<longleftrightarrow>
     \<not> (n < m \<and> enat (fst (approximate_ts n obs)) + right I < enat (fst (approximate_ts m obs)))"

definition live_verdicts :: "tp \<Rightarrow> Interval.\<I> \<Rightarrow> obs_seq \<Rightarrow> ('a list \<times> tp) set \<Rightarrow> ('a list \<times> tp) set" where
  "live_verdicts m I obs V = {(v, tp) \<in> V. live_tp m I obs tp}"

text \<open>\<open>live_tp\<close> is definitionally positive Since's \<open>alive_tp\<close>, so all of that file's GC machinery
  (\<open>alive_tp_mono\<close>, \<open>clean_up_pseq_relativised\<close>, \<open>clean_up_temporal_mapping_lookup\<close>,
  \<open>clean_up_temporal_back_index_dom\<close>, \<dots>) applies to the NegSince state directly.\<close>
lemma live_tp_eq_alive_tp: "live_tp m I obs n = alive_tp m I obs n"
  by (simp add: live_tp_def alive_tp_def)

text \<open>A point at/above the frontier is always live \<dash> the workhorse for the producer re-proofs:
  a freshly-inserted \<alpha>-point or \<beta>-anchor arrives at \<open>i \<ge> wm \<ge> m\<close>, hence is live.\<close>
lemma live_tp_ge: "m \<le> i \<Longrightarrow> live_tp m I obs i"
  by (simp add: live_tp_def)

text \<open>Keystone validation: \<open>live_tp\<close> is exactly the keep-condition of the garbage collector.\<close>

lemma clean_up_pseq_eq_live:
  "set (clean_up_pseq f_tp I obs pseq) = {i \<in> set pseq. live_tp f_tp I obs i}"
  by (auto simp: clean_up_pseq_def live_tp_def)

lemma clean_up_sats_Past_active_live:
  assumes "clean_up_sats Temporal.Past f_tp I obs \<beta> sats = Some (\<beta>', sats')"
  shows "set (active sats') = {s \<in> set (active sats). live_tp f_tp I obs (highest_tp s)}"
  using assms
  by (auto simp: clean_up_sats_def live_tp_def Let_def case_prod_beta split: if_splits)

lemma clean_up_sats_Past_parked_live:
  assumes "clean_up_sats Temporal.Past f_tp I obs \<beta> sats = Some (\<beta>', sats')"
  shows "set (parked sats') = {s \<in> set (parked sats). live_tp f_tp I obs (beta_tp s)}"
  using assms
  by (auto simp: clean_up_sats_def live_tp_def Let_def case_prod_beta split: if_splits)

text \<open>Advancing the frontier only kills more: liveness is antitone in the frontier.  This is
  what makes \<open>clean_up_temporal\<close> preserve the relativised invariant: cleaning at a higher
  frontier \<open>m'\<close> drops exactly the entries that the live slice at \<open>m'\<close> excludes.\<close>
lemma live_tp_antimono:
  assumes wf: "wf_obs_seq obs" and le: "m \<le> m'" and L: "live_tp m' I obs n"
  shows "live_tp m I obs n"
proof -
  have ts: "fst (approximate_ts m obs) \<le> fst (approximate_ts m' obs)"
    using approximate_ts_mono[OF wf le] by simp
  show ?thesis
  proof (rule ccontr)
    assume "\<not> live_tp m I obs n"
    then have d: "n < m" "enat (fst (approximate_ts n obs)) + right I < enat (fst (approximate_ts m obs))"
      unfolding live_tp_def by auto
    from d(1) le have "n < m'" by simp
    moreover from d(2) ts have "enat (fst (approximate_ts n obs)) + right I < enat (fst (approximate_ts m' obs))"
      by (meson enat_ord_simps(1) order_less_le_trans)
    ultimately show False using L unfolding live_tp_def by auto
  qed
qed

text \<open>Liveness is UPWARD-closed in the tp (for a fixed frontier): if a lower tp is live, every
  higher tp is live.  This is what makes the SEQ-completeness survive GC \<dash> the sat covering a
  live anchor \<open>j\<close> has \<open>highest_tp \<ge> j\<close> (resp. \<open>beta_tp = j\<close>), hence is itself live and kept.\<close>
lemma live_tp_upward:
  assumes wf: "wf_obs_seq obs" and le: "n \<le> n'" and L: "live_tp m I obs n"
  shows "live_tp m I obs n'"
proof (rule ccontr)
  assume "\<not> live_tp m I obs n'"
  then have d: "n' < m" "enat (fst (approximate_ts n' obs)) + right I < enat (fst (approximate_ts m obs))"
    unfolding live_tp_def by auto
  from d(1) le have nm: "n < m" by simp
  have ts: "fst (approximate_ts n obs) \<le> fst (approximate_ts n' obs)"
    using approximate_ts_mono[OF wf le] by simp
  from d(2) ts have "enat (fst (approximate_ts n obs)) + right I < enat (fst (approximate_ts m obs))"
    by (meson enat_ord_simps(1) add_right_mono order_le_less_trans)
  with nm L show False unfolding live_tp_def by auto
qed

text \<open>Hence cleaning a live-\<open>m\<close> slice at a higher frontier \<open>m'\<close> yields exactly the live-\<open>m'\<close>
  slice: the relativised \<open>pseq\<close> condition is preserved by \<open>clean_up_pseq\<close>.\<close>
lemma clean_up_pseq_preserves_live:
  assumes wf: "wf_obs_seq obs" and le: "m \<le> m'"
      and pseq: "set pseq = {i. P i \<and> live_tp m I obs i}"
  shows "set (clean_up_pseq m' I obs pseq) = {i. P i \<and> live_tp m' I obs i}"
proof -
  have "set (clean_up_pseq m' I obs pseq) = {i \<in> set pseq. live_tp m' I obs i}"
    by (rule clean_up_pseq_eq_live)
  also have "\<dots> = {i. P i \<and> live_tp m I obs i \<and> live_tp m' I obs i}"
    using pseq by auto
  also have "\<dots> = {i. P i \<and> live_tp m' I obs i}"
    using live_tp_antimono[OF wf le] by blast
  finally show ?thesis .
qed

text \<open>Same for the active / parked sat sets: a live-\<open>m\<close> slice cleaned at \<open>m'\<close> is the live-\<open>m'\<close>
  slice.  Together with \<open>clean_up_pseq_preserves_live\<close> these are the per-component pieces of
  \<open>clean_up_temporal\<close>-preserves-\<open>wf_negi\<close> (relativised form).\<close>
lemma clean_up_sats_Past_active_preserves_live:
  assumes wf: "wf_obs_seq obs" and le: "m \<le> m'"
      and inv: "set (active sats) = {s. Q s \<and> live_tp m I obs (highest_tp s)}"
      and cu: "clean_up_sats Temporal.Past m' I obs \<beta> sats = Some (\<beta>', sats')"
  shows "set (active sats') = {s. Q s \<and> live_tp m' I obs (highest_tp s)}"
proof -
  have "set (active sats') = {s \<in> set (active sats). live_tp m' I obs (highest_tp s)}"
    by (rule clean_up_sats_Past_active_live[OF cu])
  also have "\<dots> = {s. Q s \<and> live_tp m I obs (highest_tp s) \<and> live_tp m' I obs (highest_tp s)}"
    using inv by auto
  also have "\<dots> = {s. Q s \<and> live_tp m' I obs (highest_tp s)}"
    using live_tp_antimono[OF wf le] by blast
  finally show ?thesis .
qed

lemma clean_up_sats_Past_parked_preserves_live:
  assumes wf: "wf_obs_seq obs" and le: "m \<le> m'"
      and inv: "set (parked sats) = {s. Q s \<and> live_tp m I obs (beta_tp s)}"
      and cu: "clean_up_sats Temporal.Past m' I obs \<beta> sats = Some (\<beta>', sats')"
  shows "set (parked sats') = {s. Q s \<and> live_tp m' I obs (beta_tp s)}"
proof -
  have "set (parked sats') = {s \<in> set (parked sats). live_tp m' I obs (beta_tp s)}"
    by (rule clean_up_sats_Past_parked_live[OF cu])
  also have "\<dots> = {s. Q s \<and> live_tp m I obs (beta_tp s) \<and> live_tp m' I obs (beta_tp s)}"
    using inv by auto
  also have "\<dots> = {s. Q s \<and> live_tp m' I obs (beta_tp s)}"
    using live_tp_antimono[OF wf le] by blast
  finally show ?thesis .
qed

text \<open>The SEQ anchor sits in the \<open>\<beta>\<close>-slot, so relativising that slot to the live verdicts
  filters SEQ-tuples to live anchors; and for a live anchor the live and full SEQ coincide.\<close>
lemma SEQ_live_anchor:
  "(v, i, j) \<in> SEQ proj A (live_verdicts m I obs B) \<Longrightarrow> live_tp m I obs j"
  by (auto simp: SEQ_def live_verdicts_def)

lemma SEQ_live_iff:
  "live_tp m I obs j \<Longrightarrow>
   ((v, i, j) \<in> SEQ proj A (live_verdicts m I obs B)) = ((v, i, j) \<in> SEQ proj A B)"
  by (auto simp: SEQ_def live_verdicts_def)

text \<open>\<open>wf_Sats_live\<close>: the NegSince state invariant.  Identical to \<open>wf_Sats Past\<close> EXCEPT the
  SEQ-completeness obligation is relativised to live anchors (live \<open>\<beta>\<close>-slot).  \<open>\<beta>\<close>-membership in
  \<open>wf_Sat_pre\<close> stays over the FULL \<open>ooov\<beta>\<close> (so a GC-surviving multi-anchor active sat whose
  \<open>lowest_tp\<close> has dropped below the frontier is still well-formed); only completeness drops the
  dead anchors, which is exactly what GC removes.\<close>
definition "wf_Sats_live m proj I obs ooov\<alpha> ooov\<beta> v sats \<longleftrightarrow>
  (\<forall>s \<in> set (active sats). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s) \<and>
  sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (active sats) \<and>
  sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) (parked sats) \<and>
  \<not> overlap (active sats) Temporal.Past \<and>
  (\<forall>s \<in> set (active sats). sat_endpoints_ok I obs s) \<and>
  (\<forall>s \<in> set (parked sats). \<forall>k \<in> {beta_tp s + 1 .. sequence s}. (proj v, k) \<in> ooov\<alpha>) \<and>
  (\<forall>s \<in> set (parked sats). (v, beta_tp s) \<in> ooov\<beta>) \<and>
  (\<forall>i j. (v, i, j) \<in> SEQ proj ooov\<alpha> (live_verdicts m I obs ooov\<beta>) \<longrightarrow>
    (if \<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> (live_verdicts m I obs ooov\<beta>) \<and> tp_qualifies I obs j i'
     then \<exists>s \<in> set (active sats). j \<in> {lowest_tp s..highest_tp s}
     else \<exists>s \<in> set (parked sats). beta_tp s = j)) \<and>
  (\<forall>s \<in> set (active sats). \<forall>k \<in> {lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>) \<and>
  (\<forall>s \<in> set (active sats). live_tp m I obs (highest_tp s)) \<and>
  (\<forall>s \<in> set (parked sats). live_tp m I obs (beta_tp s))"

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

text \<open>The producer lemmas establish the full \<open>wf_Sats Past\<close>; it implies \<open>wf_Sats_live\<close> for any
  frontier (completeness over live anchors is weaker, and on live anchors live/full SEQ agree).\<close>
lemma wf_Sats_imp_wf_Sats_live:
  assumes "wf_Sats Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sats"
      and "\<forall>s\<in>set (active sats). live_tp m I obs (highest_tp s)"
      and "\<forall>s\<in>set (parked sats). live_tp m I obs (beta_tp s)"
  shows "wf_Sats_live m proj I obs ooov\<alpha> ooov\<beta> v sats"
  using assms unfolding wf_Sats_def wf_Sats_live_def
  by (smt (verit, best) SEQ_live_anchor SEQ_live_iff)

lemma clean_up_sats_Past_active_list:
  "clean_up_sats Temporal.Past m' I obs \<beta> sats = Some (\<beta>', sats') \<Longrightarrow>
   active sats' = filter (\<lambda>s. live_tp m' I obs (highest_tp s)) (active sats)"
  by (auto simp: clean_up_sats_def live_tp_def Let_def case_prod_beta split: if_splits)

lemma clean_up_sats_Past_parked_list:
  "clean_up_sats Temporal.Past m' I obs \<beta> sats = Some (\<beta>', sats') \<Longrightarrow>
   parked sats' = filter (\<lambda>s. live_tp m' I obs (beta_tp s)) (parked sats)"
  by (auto simp: clean_up_sats_def live_tp_def Let_def case_prod_beta split: if_splits)

text \<open>CRUX: \<open>clean_up_sats\<close> preserves \<open>wf_Sats_live\<close>.  Surviving sats are unchanged \<dash> conjuncts
  1\<dash>7,9 are inherited by the filtered sublist.  Completeness (8): a live-\<open>m'\<close> anchor \<open>j\<close>'s
  covering active sat has \<open>highest_tp \<ge> j\<close> (resp. parked \<open>beta_tp = j\<close>), hence is live-\<open>m'\<close>
  (\<open>live_tp_upward\<close>) and survives GC.\<close>
lemma clean_up_sats_preserves_wf_Sats_live:
  assumes wf: "wf_obs_seq obs" and le: "m \<le> m'"
      and wfS: "wf_Sats_live m proj I obs ooov\<alpha> ooov\<beta> v sats"
      and cu: "clean_up_sats Temporal.Past m' I obs v sats = Some (v, sats')"
  shows "wf_Sats_live m' proj I obs ooov\<alpha> ooov\<beta> v sats'"
proof -
  have c1: "\<forall>s\<in>set (active sats). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s"
   and c2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (active sats)"
   and c3: "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) (parked sats)"
   and c4: "\<not> overlap (active sats) Temporal.Past"
   and c5: "\<forall>s\<in>set (active sats). sat_endpoints_ok I obs s"
   and c6: "\<forall>s\<in>set (parked sats). \<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> ooov\<alpha>"
   and c7: "\<forall>s\<in>set (parked sats). (v, beta_tp s) \<in> ooov\<beta>"
   and c9: "\<forall>s\<in>set (active sats). \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>"
    using wfS unfolding wf_Sats_live_def by simp_all
  have c8: "\<forall>i j. (v, i, j) \<in> SEQ proj ooov\<alpha> (live_verdicts m I obs ooov\<beta>) \<longrightarrow>
     (if \<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> (live_verdicts m I obs ooov\<beta>) \<and> tp_qualifies I obs j i'
      then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
      else \<exists>s\<in>set (parked sats). beta_tp s = j)"
    by (rule wfS[unfolded wf_Sats_live_def, THEN conjunct2, THEN conjunct2, THEN conjunct2,
                 THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1])
  have actL: "active sats' = filter (\<lambda>s. live_tp m' I obs (highest_tp s)) (active sats)"
    by (rule clean_up_sats_Past_active_list[OF cu])
  have parkL: "parked sats' = filter (\<lambda>s. live_tp m' I obs (beta_tp s)) (parked sats)"
    by (rule clean_up_sats_Past_parked_list[OF cu])
  show ?thesis unfolding wf_Sats_live_def
  proof (intro conjI)
    show "\<forall>s\<in>set (active sats'). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s"
      using c1 actL by auto
    show "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (active sats')"
      using actL sorted_wrt_filter_keep[OF c2] by simp
    show "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) (parked sats')"
      using parkL sorted_wrt_filter_keep[OF c3] by simp
    show "\<not> overlap (active sats') Temporal.Past"
      using actL overlap_filter_nov[OF c1 c2 c4 wf] by simp
    show "\<forall>s\<in>set (active sats'). sat_endpoints_ok I obs s" using c5 actL by auto
    show "\<forall>s\<in>set (parked sats'). \<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> ooov\<alpha>"
      using c6 parkL by auto
    show "\<forall>s\<in>set (parked sats'). (v, beta_tp s) \<in> ooov\<beta>" using c7 parkL by auto
    show "\<forall>s\<in>set (active sats'). \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>"
      using c9 actL by auto
    show "\<forall>i j. (v, i, j) \<in> SEQ proj ooov\<alpha> (live_verdicts m' I obs ooov\<beta>) \<longrightarrow>
       (if \<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> (live_verdicts m' I obs ooov\<beta>) \<and> tp_qualifies I obs j i'
        then \<exists>s\<in>set (active sats'). j \<in> {lowest_tp s..highest_tp s}
        else \<exists>s\<in>set (parked sats'). beta_tp s = j)"
    proof (intro allI impI)
      fix i j assume H: "(v, i, j) \<in> SEQ proj ooov\<alpha> (live_verdicts m' I obs ooov\<beta>)"
      have ljm': "live_tp m' I obs j" by (rule SEQ_live_anchor[OF H])
      have ljm: "live_tp m I obs j" by (rule live_tp_antimono[OF wf le ljm'])
      have Hfull: "(v, i, j) \<in> SEQ proj ooov\<alpha> ooov\<beta>" by (metis H SEQ_live_iff[OF ljm'])
      have Hm: "(v, i, j) \<in> SEQ proj ooov\<alpha> (live_verdicts m I obs ooov\<beta>)"
        by (metis Hfull SEQ_live_iff[OF ljm])
      have br: "(\<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> (live_verdicts m' I obs ooov\<beta>) \<and> tp_qualifies I obs j i')
              = (\<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> (live_verdicts m I obs ooov\<beta>) \<and> tp_qualifies I obs j i')"
        using SEQ_live_iff[OF ljm'] SEQ_live_iff[OF ljm] by metis
      from c8 Hm have cov:
        "if \<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> (live_verdicts m I obs ooov\<beta>) \<and> tp_qualifies I obs j i'
         then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
         else \<exists>s\<in>set (parked sats). beta_tp s = j" by blast
      show "if \<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> (live_verdicts m' I obs ooov\<beta>) \<and> tp_qualifies I obs j i'
            then \<exists>s\<in>set (active sats'). j \<in> {lowest_tp s..highest_tp s}
            else \<exists>s\<in>set (parked sats'). beta_tp s = j"
      proof (cases "\<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> (live_verdicts m' I obs ooov\<beta>) \<and> tp_qualifies I obs j i'")
        case True
        then have "\<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}" using cov br by presburger
        then obtain s where s: "s \<in> set (active sats)" "j \<in> {lowest_tp s..highest_tp s}" by blast
        have "j \<le> highest_tp s" using s(2) by simp
        then have "live_tp m' I obs (highest_tp s)" using live_tp_upward[OF wf _ ljm'] by blast
        then have "s \<in> set (active sats')" using s(1) actL by auto
        then show ?thesis using True s(2) by auto
      next
        case False
        with br have "\<not> (\<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> (live_verdicts m I obs ooov\<beta>) \<and> tp_qualifies I obs j i')"
          by simp
        with cov have "\<exists>s\<in>set (parked sats). beta_tp s = j" by simp
        then obtain s where s: "s \<in> set (parked sats)" "beta_tp s = j" by blast
        have "live_tp m' I obs (beta_tp s)" using ljm' s(2) by simp
        then have "s \<in> set (parked sats')" using s(1) parkL by auto
        then show ?thesis using False s by auto
      qed
    qed
    show "\<forall>s\<in>set (active sats'). live_tp m' I obs (highest_tp s)" using actL by auto
    show "\<forall>s\<in>set (parked sats'). live_tp m' I obs (beta_tp s)" using parkL by auto
  qed
qed

text \<open>\<beta>-map level: lift \<open>clean_up_sats_preserves_wf_Sats_live\<close> over the \<beta>-iteration (mirror of
  positive Since's \<open>clean_up_inner_mapping_preserves\<close>, with my complete sats lemma).\<close>
lemma clean_up_inner_mapping_preserves_live:
  assumes cu: "clean_up_inner_mapping Temporal.Past m' I obs \<beta>s mapping = (\<beta>s', inner')"
      and wf: "\<And>b sats. mapping b = Some sats \<Longrightarrow> wf_Sats_live m proj I obs ooov\<alpha> ooov\<beta> b sats"
      and le: "m \<le> m'" and wfobs: "wf_obs_seq obs"
      and lk: "inner' b' = Some sats'"
  shows "wf_Sats_live m' proj I obs ooov\<alpha> ooov\<beta> b' sats'"
proof -
  have inner'_eq: "inner' = map_of (map the (filter (\<lambda>i. i \<noteq> None)
       (map (\<lambda>b. case mapping b of None \<Rightarrow> None | Some sats \<Rightarrow> clean_up_sats Temporal.Past m' I obs b sats) \<beta>s)))"
    using cu by (simp add: clean_up_inner_mapping_def Let_def)
  from lk inner'_eq have "map_of (map the (filter (\<lambda>i. i \<noteq> None)
       (map (\<lambda>b. case mapping b of None \<Rightarrow> None | Some sats \<Rightarrow> clean_up_sats Temporal.Past m' I obs b sats) \<beta>s))) b' = Some sats'"
    by simp
  from map_of_clean_lookup[OF this] obtain b where b: "b \<in> set \<beta>s"
    and someb: "(case mapping b of None \<Rightarrow> None | Some sats \<Rightarrow> clean_up_sats Temporal.Past m' I obs b sats) = Some (b', sats')"
    by auto
  show ?thesis
  proof (cases "mapping b")
    case None with someb show ?thesis by simp
  next
    case (Some sats)
    with someb have cus: "clean_up_sats Temporal.Past m' I obs b sats = Some (b', sats')" by simp
    have bb: "b' = b" using clean_up_sats_subset[OF cus] by simp
    with Some have "mapping b' = Some sats" by simp
    hence wfold: "wf_Sats_live m proj I obs ooov\<alpha> ooov\<beta> b' sats" by (rule wf)
    from bb cus have cus': "clean_up_sats Temporal.Past m' I obs b' sats = Some (b', sats')" by simp
    show ?thesis by (rule clean_up_sats_preserves_wf_Sats_live[OF wfobs le wfold cus'])
  qed
qed

text \<open>\<alpha>-level: assemble \<open>clean_up_temporal_mapping_lookup\<close> (reused) + the \<beta>-map lemma.\<close>
lemma clean_up_temporal_preserves_wf_Sats_live:
  assumes cu: "clean_up_temporal Temporal.Past m' I obs back_index sats_seqs = (back_index', sats_seqs')"
      and wf: "\<And>\<alpha> inner pseq b sats. sats_seqs \<alpha> = Some (inner, pseq) \<Longrightarrow> inner b = Some sats
                  \<Longrightarrow> wf_Sats_live m proj I obs ooov\<alpha> ooov\<beta> b sats"
      and le: "m \<le> m'" and wfobs: "wf_obs_seq obs"
      and lk: "sats_seqs' \<alpha> = Some (inner', pseq')" and lkb: "inner' b' = Some sats'"
  shows "wf_Sats_live m' proj I obs ooov\<alpha> ooov\<beta> b' sats'"
proof -
  from clean_up_temporal_mapping_lookup[OF cu lk] obtain inner pseq \<beta>s' where
    mp: "sats_seqs \<alpha> = Some (inner, pseq)"
    and ci: "(\<beta>s', inner') = clean_up_inner_mapping Temporal.Past m' I obs (back_index_all_\<beta> \<alpha> back_index) inner"
    by blast
  have wfinner: "\<And>b sats. inner b = Some sats \<Longrightarrow> wf_Sats_live m proj I obs ooov\<alpha> ooov\<beta> b sats"
    using wf mp by blast
  show ?thesis
    by (rule clean_up_inner_mapping_preserves_live[OF ci[symmetric] wfinner le wfobs lkb])
qed

text \<open>For the structural back_index\<leftrightarrow>sats_seqs domain tie under GC we REUSE positive Since's
  \<open>clean_up_temporal_back_index_dom\<close> (\<open>fst ` set back_index' = dom sats_seqs'\<close>) and the \<open>\<alpha>\<close>-level
  \<open>clean_up_temporal_mapping_lookup\<close> \<dash> NegSince mirrors positive Since's \<open>wf_sincei'\<close> design
  (drop the GC-broken ooov-domain equalities, keep the structural tie).\<close>

definition "wf_negi mode wm_\<alpha> wm_\<beta> ooov_\<alpha> ooov_\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs \<longleftrightarrow>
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
  (fst ` ooov_\<alpha> \<union> proj ` fst ` ooov_\<beta> = fst ` set back_index) \<and>
  (fst ` ooov_\<beta> = {b. b \<in> set (back_index_all_\<beta> (proj b) back_index)}) \<and>
  distinct (back_index_all_\<alpha> back_index) \<and>
  (\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
    Some ((inner, pseq)) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
      Some (sats) \<Rightarrow> \<beta>_key \<in> fst ` ooov_\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
                    (if mode = Temporal.Past
                     then wf_Sats Temporal.Past proj I obs (absent_below wm_\<alpha> ooov_\<alpha>) ooov_\<beta> \<beta>_key sats
                     else wf_Sats_fut           proj I obs (absent_below wm_\<alpha> ooov_\<alpha>) ooov_\<beta> \<beta>_key sats)
      | None \<Rightarrow> \<beta>_key \<notin> fst ` ooov_\<beta> \<or> proj \<beta>_key \<noteq> \<alpha>_key) \<and>
      \<alpha>_key \<in> fst ` set back_index \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov_\<alpha>})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index)"

text \<open>The relativised (GC-baked-in) invariant.  Identical to \<open>wf_negi\<close> EXCEPT the state\<dash>verdict
  relation is taken over the LIVE slice (frontier \<open>min wm_\<alpha> wm_\<beta>\<close>): mirror-\<open>\<alpha>\<close>/\<open>\<beta>\<close> and \<open>pseq\<close>
  range over live verdicts/anchors, and the Past sat-block uses \<open>wf_Sats_live\<close>.  \<open>absent_below\<close>
  stays over the FULL \<open>ooov_\<alpha>\<close>.  \<open>clean_up_temporal\<close> preserves this intrinsically.\<close>
definition "wf_negi_gc mode m wm_\<alpha> wm_\<beta> ooov_\<alpha> ooov_\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs \<longleftrightarrow>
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
        Some (sats) \<Rightarrow> \<beta>_key \<in> fst ` ooov_\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
                    (if mode = Temporal.Past
                     then wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov_\<alpha>) ooov_\<beta> \<beta>_key sats
                     else wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov_\<alpha>) ooov_\<beta> \<beta>_key sats)
      | None \<Rightarrow> True)
      \<and> \<alpha>_key \<in> fst ` set back_index
      \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
      \<and> (set pseq = (if mode = Temporal.Past
                       then {i. (\<alpha>_key, i) \<in> ooov_\<alpha> \<and> live_tp m I obs i}
                       else {i. (\<alpha>_key, i) \<in> ooov_\<alpha> \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov_\<alpha> \<and> i < j \<and> j < m))}))
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> (if mode = Temporal.Past
                       then {i. (\<alpha>_key, i) \<in> ooov_\<alpha> \<and> live_tp m I obs i}
                       else {i. (\<alpha>_key, i) \<in> ooov_\<alpha> \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov_\<alpha> \<and> i < j \<and> j < m))}) = {}) \<and>
  (\<forall>b j. (b, j) \<in> ooov_\<beta> \<and> (if mode = Temporal.Future then m \<le> j else live_tp m I obs j) \<longrightarrow>
     (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats))"

(* ===== wf_negi_gc_Future_unfold : reduce concrete-Future def to plain reach/m<=j forms ===== *)
lemma wf_negi_gc_Future_unfold:
  "wf_negi_gc Temporal.Future m wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs \<longleftrightarrow>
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
                    wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True)
      \<and> \<alpha>_key \<in> fst ` set back_index
      \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
      \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> i < j \<and> j < m))})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> i < j \<and> j < m))} = {}) \<and>
  (\<forall>b j. (b, j) \<in> ooov\<beta> \<and> m \<le> j \<longrightarrow>
     (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats))"
proof -
  have cell: "(case sats_seqs \<alpha>_key of
    Some ((inner, pseq)) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some (sats) \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
                    (if Temporal.Future = Temporal.Past
                     then wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key sats
                     else wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key sats)
      | None \<Rightarrow> True)
      \<and> \<alpha>_key \<in> fst ` set back_index
      \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
      \<and> (set pseq = (if Temporal.Future = Temporal.Past
                       then {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i}
                       else {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> i < j \<and> j < m))}))
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> (if Temporal.Future = Temporal.Past
                       then {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i}
                       else {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> i < j \<and> j < m))}) = {})
    = (case sats_seqs \<alpha>_key of
    Some ((inner, pseq)) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some (sats) \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
                    wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True)
      \<and> \<alpha>_key \<in> fst ` set back_index
      \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
      \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> i < j \<and> j < m))})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> i < j \<and> j < m))} = {})"
    for \<alpha>_key \<beta>_key
    by (cases "sats_seqs \<alpha>_key") (auto simp add: case_prod_beta split: option.splits prod.split)
  have PKeq: "(\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
    Some ((inner, pseq)) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some (sats) \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
                    (if Temporal.Future = Temporal.Past
                     then wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key sats
                     else wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key sats)
      | None \<Rightarrow> True)
      \<and> \<alpha>_key \<in> fst ` set back_index
      \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
      \<and> (set pseq = (if Temporal.Future = Temporal.Past
                       then {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i}
                       else {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> i < j \<and> j < m))}))
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> (if Temporal.Future = Temporal.Past
                       then {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i}
                       else {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> i < j \<and> j < m))}) = {})
    = (\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
    Some ((inner, pseq)) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some (sats) \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
                    wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True)
      \<and> \<alpha>_key \<in> fst ` set back_index
      \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
      \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> i < j \<and> j < m))})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> i < j \<and> j < m))} = {})"
    using cell by blast
  show ?thesis unfolding wf_negi_gc_def PKeq by simp
qed

text \<open>THE clean-up preservation for NegSince \<dash> mirror of positive Since's
  \<open>clean_up_temporal_preserves_wf_sincei'\<close>, with \<open>wf_Sats_live\<close> / \<open>live_tp\<close> in place of
  \<open>wf_Sats'\<close> / \<open>alive_tp\<close>, assembling the reused structural lemmas + my complete sats preservation.\<close>
lemma clean_up_temporal_preserves_wf_negi_gc:
  assumes wf: "wf_negi_gc Temporal.Past m wm_\<alpha> wm_\<beta> ooov_\<alpha> ooov_\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
      and cu: "(back_index', sats_seqs') = clean_up_temporal Temporal.Past m' I obs back_index sats_seqs"
      and le: "m \<le> m'"
  shows "wf_negi_gc Temporal.Past m' wm_\<alpha> wm_\<beta> ooov_\<alpha> ooov_\<beta> \<alpha> \<beta> f proj I obs attrs back_index' sats_seqs'"
proof -
  note wfd = wf[unfolded wf_negi_gc_def]
  have wfobs: "wf_obs_seq obs" using wfd by blast
  have cu': "clean_up_temporal Temporal.Past m' I obs back_index sats_seqs = (back_index', sats_seqs')" using cu by simp
  have bdom: "fst ` set back_index' = dom sats_seqs'" by (rule clean_up_temporal_back_index_dom[OF cu'])
  have dba: "distinct (back_index_all_\<alpha> back_index')"
  proof -
    let ?per\<alpha> = "\<lambda>\<alpha>. case sats_seqs \<alpha> of None \<Rightarrow> None | Some (inn, ps) \<Rightarrow>
        (let psC = clean_up_pseq m' I obs ps;
             (bsC, inC) = clean_up_inner_mapping Temporal.Past m' I obs (back_index_all_\<beta> \<alpha> back_index) inn
         in if bsC = [] \<and> psC = [] then None else Some ((\<alpha>, bsC), (inC, psC)))"
    have bi: "back_index' = map fst (map the (filter (\<lambda>i. i \<noteq> None) (map ?per\<alpha> (back_index_all_\<alpha> back_index))))"
      using cu' by (simp add: clean_up_temporal_def Let_def)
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
  show ?thesis unfolding wf_negi_gc_def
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
      from clean_up_temporal_back_index_lookup[OF cu' abm] obtain inner pseq inner' where
        ci: "(bs, inner') = clean_up_inner_mapping Temporal.Past m' I obs (back_index_all_\<beta> a back_index) inner" by blast
      from clean_up_inner_mapping_betas_subset[OF ci[symmetric]] bm have "b \<in> set (back_index_all_\<beta> a back_index)" by auto
      from back_index_all_\<beta>_mem[OF this] obtain vals where abi: "(a, vals) \<in> set back_index" and bvals: "b \<in> set vals" by blast
      have "\<forall>(x, vs)\<in>set back_index. \<forall>v\<in>set vs. x = proj v" using wfd by blast
      with abi bvals show "a = proj b" by fastforce
    qed
    show "distinct (back_index_all_\<alpha> back_index')" by (rule dba)
    show "\<forall>\<alpha>_key \<beta>_key. case sats_seqs' \<alpha>_key of
        Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
            Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov_\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
              (if Temporal.Past = Temporal.Past
               then wf_Sats_live m' proj I obs (absent_below wm_\<alpha> ooov_\<alpha>) ooov_\<beta> \<beta>_key sats
               else wf_Sats_fut_live m' proj I obs (absent_below wm_\<alpha> ooov_\<alpha>) ooov_\<beta> \<beta>_key sats)
          | None \<Rightarrow> True)
          \<and> \<alpha>_key \<in> fst ` set back_index' \<and> set (back_index_all_\<beta> \<alpha>_key back_index') = dom inner
          \<and> (set pseq = (if Temporal.Past = Temporal.Past then {i. (\<alpha>_key, i) \<in> ooov_\<alpha> \<and> live_tp m' I obs i} else {i. (\<alpha>_key, i) \<in> ooov_\<alpha> \<and> (m' \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov_\<alpha> \<and> i < j \<and> j < m'))}))
      | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index' \<and> (if Temporal.Past = Temporal.Past then {i. (\<alpha>_key, i) \<in> ooov_\<alpha> \<and> live_tp m' I obs i} else {i. (\<alpha>_key, i) \<in> ooov_\<alpha> \<and> (m' \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov_\<alpha> \<and> i < j \<and> j < m'))}) = {}"
    proof (intro allI)
      fix \<alpha>_key \<beta>_key
      show "case sats_seqs' \<alpha>_key of
          Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
              Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov_\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
                (if Temporal.Past = Temporal.Past
                 then wf_Sats_live m' proj I obs (absent_below wm_\<alpha> ooov_\<alpha>) ooov_\<beta> \<beta>_key sats
                 else wf_Sats_fut_live m' proj I obs (absent_below wm_\<alpha> ooov_\<alpha>) ooov_\<beta> \<beta>_key sats)
            | None \<Rightarrow> True)
            \<and> \<alpha>_key \<in> fst ` set back_index' \<and> set (back_index_all_\<beta> \<alpha>_key back_index') = dom inner
            \<and> (set pseq = (if Temporal.Past = Temporal.Past then {i. (\<alpha>_key, i) \<in> ooov_\<alpha> \<and> live_tp m' I obs i} else {i. (\<alpha>_key, i) \<in> ooov_\<alpha> \<and> (m' \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov_\<alpha> \<and> i < j \<and> j < m'))}))
        | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index' \<and> (if Temporal.Past = Temporal.Past then {i. (\<alpha>_key, i) \<in> ooov_\<alpha> \<and> live_tp m' I obs i} else {i. (\<alpha>_key, i) \<in> ooov_\<alpha> \<and> (m' \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov_\<alpha> \<and> i < j \<and> j < m'))}) = {}"
      proof (cases "sats_seqs' \<alpha>_key")
        case None
        note lk = None
        hence "\<alpha>_key \<notin> dom sats_seqs'" by (simp add: domIff)
        hence \<alpha>nbi: "\<alpha>_key \<notin> fst ` set back_index'" using bdom by simp
        have empty: "{i. (\<alpha>_key, i) \<in> ooov_\<alpha> \<and> live_tp m' I obs i} = {}"
        proof (cases "sats_seqs \<alpha>_key")
          case None
          hence "{i. (\<alpha>_key, i) \<in> ooov_\<alpha> \<and> live_tp m I obs i} = {}"
            using wfd by simp (smt (verit, best) empty_Collect_eq option.simps(4))
          thus ?thesis using live_tp_antimono[OF wfobs le] by blast
        next
          case (Some ip)
          obtain inner pseq where ipe: "ip = (inner, pseq)" by (cases ip)
          with Some have mp: "sats_seqs \<alpha>_key = Some (inner, pseq)" by simp
          have inbi: "\<alpha>_key \<in> fst ` set back_index" using wfd mp by (fastforce split: option.splits)
          hence in\<alpha>s: "\<alpha>_key \<in> set (back_index_all_\<alpha> back_index)" by (simp add: set_back_index_all_\<alpha>)
          have setp: "set pseq = {i. (\<alpha>_key, i) \<in> ooov_\<alpha> \<and> live_tp m I obs i}"
            using wfd mp by (fastforce split: option.splits)
          have "clean_up_pseq m' I obs pseq = []"
            by (rule clean_up_temporal_dropped_pseq_empty[OF cu' lk in\<alpha>s mp])
          moreover have "set (clean_up_pseq m' I obs pseq) = {i. (\<alpha>_key, i) \<in> ooov_\<alpha> \<and> live_tp m' I obs i}"
            by (rule clean_up_pseq_preserves_live[OF wfobs le setp])
          ultimately show ?thesis by simp
        qed
        from lk \<alpha>nbi empty show ?thesis by simp
      next
        case (Some ip)
        obtain inner' pseq' where ipe: "ip = (inner', pseq')" by (cases ip)
        with Some have lk: "sats_seqs' \<alpha>_key = Some (inner', pseq')" by simp
        from clean_up_temporal_mapping_lookup[OF cu' lk] obtain inner pseq \<beta>s' where
          mp: "sats_seqs \<alpha>_key = Some (inner, pseq)"
          and psq: "pseq' = clean_up_pseq m' I obs pseq"
          and ci: "(\<beta>s', inner') = clean_up_inner_mapping Temporal.Past m' I obs (back_index_all_\<beta> \<alpha>_key back_index) inner"
          by blast
        have pre\<alpha>\<beta>: "distinct pseq \<and> (case inner \<beta>_key of
                Some s \<Rightarrow> \<beta>_key \<in> fst ` ooov_\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
                  wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov_\<alpha>) ooov_\<beta> \<beta>_key s
              | None \<Rightarrow> True)
              \<and> \<alpha>_key \<in> fst ` set back_index \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
              \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov_\<alpha> \<and> live_tp m I obs i})"
          using wfd mp by (auto split: option.splits)
        have wfall: "\<And>a inn ps b s. sats_seqs a = Some (inn, ps) \<Longrightarrow> inn b = Some s
              \<Longrightarrow> wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov_\<alpha>) ooov_\<beta> b s"
          using wfd by (fastforce split: option.splits)
        have dp: "distinct pseq" using pre\<alpha>\<beta> by simp
        have dpseq': "distinct pseq'" using psq dp by (simp add: clean_up_pseq_distinct)
        have inbi: "\<alpha>_key \<in> fst ` set back_index'" using lk bdom by (auto simp: domIff)
        have pseqrel: "set pseq' = {i. (\<alpha>_key, i) \<in> ooov_\<alpha> \<and> live_tp m' I obs i}"
        proof -
          have sp: "set pseq = {i. (\<alpha>_key, i) \<in> ooov_\<alpha> \<and> live_tp m I obs i}" using pre\<alpha>\<beta> by simp
          have "set (clean_up_pseq m' I obs pseq) = {i. (\<alpha>_key, i) \<in> ooov_\<alpha> \<and> live_tp m' I obs i}"
            by (rule clean_up_pseq_preserves_live[OF wfobs le sp])
          thus ?thesis using psq by simp
        qed
        have innercase: "case inner' \<beta>_key of
              Some s \<Rightarrow> \<beta>_key \<in> fst ` ooov_\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
                wf_Sats_live m' proj I obs (absent_below wm_\<alpha> ooov_\<alpha>) ooov_\<beta> \<beta>_key s
            | None \<Rightarrow> True"
        proof (cases "inner' \<beta>_key")
          case None thus ?thesis by simp
        next
          case (Some s)
          from clean_up_inner_mapping_dom[OF ci[symmetric] Some] obtain so where iso: "inner \<beta>_key = Some so" by blast
          have memb: "\<beta>_key \<in> fst ` ooov_\<beta> \<and> \<alpha>_key = proj \<beta>_key" using pre\<alpha>\<beta> iso by (simp split: option.splits)
          have "wf_Sats_live m' proj I obs (absent_below wm_\<alpha> ooov_\<alpha>) ooov_\<beta> \<beta>_key s"
            by (rule clean_up_temporal_preserves_wf_Sats_live[OF cu' wfall le wfobs lk Some])
          with memb Some show ?thesis by simp
        qed
        have g1: "set (back_index_all_\<beta> \<alpha>_key back_index') = dom inner'"
        proof -
          from inbi obtain bs0 where mem0: "(\<alpha>_key, bs0) \<in> set back_index'" by (auto simp: image_iff)
          from clean_up_temporal_back_index_lookup[OF cu' mem0] obtain inner0 pseq0 inner'0 where
            mp0: "sats_seqs \<alpha>_key = Some (inner0, pseq0)"
            and ci0: "(bs0, inner'0) = clean_up_inner_mapping Temporal.Past m' I obs (back_index_all_\<beta> \<alpha>_key back_index) inner0" by blast
          from mp0 mp have ie0: "inner0 = inner" by simp
          from ci0 have ci0': "(bs0, inner'0) = clean_up_inner_mapping Temporal.Past m' I obs (back_index_all_\<beta> \<alpha>_key back_index) inner"
            using ie0 by simp
          have bbs: "bs0 = \<beta>s'" using ci0' ci by (metis Pair_inject)
          have "back_index_all_\<beta> \<alpha>_key back_index' = bs0" by (rule back_index_all_\<beta>_distinct_eq[OF mem0 dba])
          hence "back_index_all_\<beta> \<alpha>_key back_index' = \<beta>s'" using bbs by simp
          moreover have "dom inner' = set \<beta>s'" by (rule clean_up_inner_mapping_dom_eq[OF ci[symmetric]])
          ultimately show ?thesis by simp
        qed
        show ?thesis using lk dpseq' innercase inbi pseqrel g1 by (simp split: option.splits)
      qed
    qed
    show "\<forall>b j. (b, j) \<in> ooov_\<beta> \<and> (if Temporal.Past = Temporal.Future then m' \<le> j else live_tp m' I obs j) \<longrightarrow>
        (\<exists>inner pseq sats. sats_seqs' (proj b) = Some (inner, pseq) \<and> inner b = Some sats)"
    proof (intro allI impI, elim conjE)
      fix b j assume bj: "(b, j) \<in> ooov_\<beta>" and aj_new0: "(if Temporal.Past = Temporal.Future then m' \<le> j else live_tp m' I obs j)"
      have aj_new: "live_tp m' I obs j" using aj_new0 by simp
      have aj_old: "live_tp m I obs j" using live_tp_antimono[OF wfobs le aj_new] .
      from wfd have OLDdt: "\<forall>b j. (b, j) \<in> ooov_\<beta> \<and> live_tp m I obs j \<longrightarrow>
          (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats)" by auto
      from OLDdt bj aj_old obtain inner_b pseq_b sats_b where
        sqb: "sats_seqs (proj b) = Some (inner_b, pseq_b)" and innb: "inner_b b = Some sats_b" by blast
      have wfsb: "wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov_\<alpha>) ooov_\<beta> b sats_b"
        using wfd sqb innb by (fastforce split: option.splits)
      have dompk: "set (back_index_all_\<beta> (proj b) back_index) = dom inner_b"
        using wfd sqb by (fastforce split: option.splits)
      have projbi: "proj b \<in> fst ` set back_index"
        using wfd sqb by (fastforce split: option.splits)
      have seqjj: "(b, j, j) \<in> SEQ proj (absent_below wm_\<alpha> ooov_\<alpha>) (live_verdicts m I obs ooov_\<beta>)"
        using bj aj_old by (auto simp: SEQ_def live_verdicts_def)
      have cov: "(\<exists>s\<in>set (active sats_b). j \<in> {lowest_tp s..highest_tp s}) \<or> (\<exists>s\<in>set (parked sats_b). beta_tp s = j)"
      proof -
        have c8: "\<forall>i j'. (b, i, j') \<in> SEQ proj (absent_below wm_\<alpha> ooov_\<alpha>) (live_verdicts m I obs ooov_\<beta>) \<longrightarrow>
              (if \<exists>i'. (b, i', j') \<in> SEQ proj (absent_below wm_\<alpha> ooov_\<alpha>) (live_verdicts m I obs ooov_\<beta>) \<and> tp_qualifies I obs j' i'
               then \<exists>s\<in>set (active sats_b). j' \<in> {lowest_tp s..highest_tp s}
               else \<exists>s\<in>set (parked sats_b). beta_tp s = j')"
          using wfsb[unfolded wf_Sats_live_def] by blast
        have "if \<exists>i'. (b, i', j) \<in> SEQ proj (absent_below wm_\<alpha> ooov_\<alpha>) (live_verdicts m I obs ooov_\<beta>) \<and> tp_qualifies I obs j i'
              then \<exists>s\<in>set (active sats_b). j \<in> {lowest_tp s..highest_tp s}
              else \<exists>s\<in>set (parked sats_b). beta_tp s = j"
          using c8 seqjj by blast
        thus ?thesis by (auto split: if_splits)
      qed
      have alive_sat: "(\<exists>s\<in>set (active sats_b). alive_act m' I obs s) \<or> (\<exists>s\<in>set (parked sats_b). alive_park m' I obs s)"
        using cov
      proof
        assume "\<exists>s\<in>set (active sats_b). j \<in> {lowest_tp s..highest_tp s}"
        then obtain s where s: "s \<in> set (active sats_b)" and js: "j \<le> highest_tp s" by auto
        have "live_tp m' I obs (highest_tp s)" using live_tp_upward[OF wfobs js aj_new] .
        thus ?thesis using s by (auto simp: alive_act_def live_tp_eq_alive_tp)
      next
        assume "\<exists>s\<in>set (parked sats_b). beta_tp s = j"
        then obtain s where s: "s \<in> set (parked sats_b)" and bs: "beta_tp s = j" by auto
        have "live_tp m' I obs (beta_tp s)" using bs aj_new by simp
        thus ?thesis using s by (auto simp: alive_park_def live_tp_eq_alive_tp)
      qed
      from clean_up_sats_alive_survives[OF alive_sat] obtain sats_b' where
        cs: "clean_up_sats Temporal.Past m' I obs b sats_b = Some (b, sats_b')" by blast
      have bin: "b \<in> set (back_index_all_\<beta> (proj b) back_index)" using innb dompk by auto
      obtain \<beta>s' inner'_im where ci: "clean_up_inner_mapping Temporal.Past m' I obs (back_index_all_\<beta> (proj b) back_index) inner_b = (\<beta>s', inner'_im)"
        by fastforce
      from clean_up_inner_mapping_survivor[OF ci bin innb cs]
      have b\<beta>s': "b \<in> set \<beta>s'" and innim: "inner'_im b \<noteq> None" by auto
      have ain\<alpha>: "proj b \<in> set (back_index_all_\<alpha> back_index)" using projbi by (simp add: set_back_index_all_\<alpha>)
      have bsne: "\<beta>s' \<noteq> []" using b\<beta>s' by auto
      have "proj b \<in> fst ` set back_index'"
        by (rule clean_up_temporal_key_survives[OF cu[symmetric] ain\<alpha> sqb ci bsne])
      hence "proj b \<in> dom sats_seqs'"
        using clean_up_temporal_back_index_dom[OF cu[symmetric]] by simp
      then obtain inner'' pseq'' where ss': "sats_seqs' (proj b) = Some (inner'', pseq'')" by auto
      from clean_up_temporal_mapping_lookup[OF cu[symmetric] ss'] obtain inner2 pseq2 \<beta>s2 where
        mp2: "sats_seqs (proj b) = Some (inner2, pseq2)"
        and ci2: "(\<beta>s2, inner'') = clean_up_inner_mapping Temporal.Past m' I obs (back_index_all_\<beta> (proj b) back_index) inner2" by blast
      have "inner2 = inner_b" using mp2 sqb by simp
      with ci2 ci have "inner'' = inner'_im" by (metis Pair_inject)
      hence "inner'' b \<noteq> None" using innim by simp
      then obtain sats'' where "inner'' b = Some sats''" by auto
      thus "\<exists>inner pseq sats. sats_seqs' (proj b) = Some (inner, pseq) \<and> inner b = Some sats" using ss' by blast
    qed
  qed
qed

\<comment> \<open>=== A2: Future clean-up preservation (dual of clean_up_temporal_preserves_wf_negi_gc).
   Future cleanup is NAIVE (keep highest_tp/beta_tp \<ge> m'); wf_Sats_fut_live = simple liveness;
   \<beta>-coverage is m'\<le>j. Leaves proven; crux + top-level STUBBED. ===\<close>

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

definition clean_up_temporal_fut_reach :: "tp \<Rightarrow> Interval.\<I> \<Rightarrow> obs_seq \<Rightarrow> ('a list \<times> 'a list list) list \<Rightarrow> 'a \<alpha>_\<beta>_mapping \<Rightarrow> (('a list \<times> 'a list list) list \<times> 'a \<alpha>_\<beta>_mapping)" where
 \<comment> \<open>Future/NEGATIVE clean-up: clean_up_temporal with the REACH-AWARE pseq GC (Option A) in place of the
    live GC.  Own copy so the shared \<open>clean_up_temporal\<close> (positive Since + NegSince, Past) stays untouched.\<close>
 "clean_up_temporal_fut_reach f_tp I obs_seq back_index mapping = (
   let
      \<alpha>s = back_index_all_\<alpha> back_index;
      mapping' = map (
       \<lambda>\<alpha>. case mapping \<alpha> of 
           None \<Rightarrow> None 
         | Some (inner, pseq) \<Rightarrow> 
            (let 
               pseq' = clean_up_pseq_fut f_tp pseq;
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

lemma clean_up_temporal_mapping_lookup_fut:
  \<comment> \<open>Future twin of \<open>clean_up_temporal_mapping_lookup\<close> (Since.thy): the proof is mode-agnostic
     (mode only threads through \<open>clean_up_temporal_def\<close>/\<open>clean_up_inner_mapping\<close>), so it is a literal
     Past\<rightarrow>Future copy reusing the Since.thy plumbing helpers \<open>map_of_fst_strip\<close>, \<open>some_in_clean\<close>.\<close>
  assumes cu: "clean_up_temporal_fut_reach f_tp I obs back_index mapping = (back_index', sats_seqs')"
      and lk: "sats_seqs' \<alpha> = Some (inner', pseq')"
  shows "\<exists>inner pseq \<beta>s'. mapping \<alpha> = Some (inner, pseq)
         \<and> pseq' = clean_up_pseq_fut f_tp pseq
         \<and> (\<beta>s', inner') = clean_up_inner_mapping Temporal.Future f_tp I obs (back_index_all_\<beta> \<alpha> back_index) inner"
proof -
  let ?per\<alpha> = "\<lambda>a. case mapping a of None \<Rightarrow> None | Some (inn, ps) \<Rightarrow>
      (let psC = clean_up_pseq_fut f_tp ps;
           (bsC, inC) = clean_up_inner_mapping Temporal.Future f_tp I obs (back_index_all_\<beta> a back_index) inn
       in if bsC = [] \<and> psC = [] then None else Some ((a, bsC), (inC, psC)))"
  have ss_eq: "sats_seqs' = map_of (map (\<lambda>((a,_),x). (a, x))
        (map the (filter (\<lambda>i. i \<noteq> None) (map ?per\<alpha> (back_index_all_\<alpha> back_index)))))"
    using cu by (simp add: clean_up_temporal_fut_reach_def Let_def)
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
      "(if bsC = [] \<and> clean_up_pseq_fut f_tp ps = [] then None else Some ((\<alpha>0, bsC), (inC, clean_up_pseq_fut f_tp ps)))
       = Some ((\<alpha>, \<beta>s'), (inner', pseq'))" by (simp add: Let_def)
    hence "Some ((\<alpha>0, bsC), (inC, clean_up_pseq_fut f_tp ps)) = Some ((\<alpha>, \<beta>s'), (inner', pseq'))"
      by (auto split: if_splits)
    hence eqs: "\<alpha>0 = \<alpha>" "bsC = \<beta>s'" "inC = inner'" "clean_up_pseq_fut f_tp ps = pseq'" by auto
    from Some ip eqs(1) have mp: "mapping \<alpha> = Some (inn, ps)" by simp
    have "pseq' = clean_up_pseq_fut f_tp ps" using eqs(4) by simp
    moreover have "(\<beta>s', inner') = clean_up_inner_mapping Temporal.Future f_tp I obs (back_index_all_\<beta> \<alpha> back_index) inn"
      using ci eqs(1,2,3) by simp
    ultimately show ?thesis using mp by blast
  qed
qed

lemma clean_up_temporal_preserves_wf_Sats_fut_live:
  assumes cu: "clean_up_temporal_fut_reach m' I obs back_index sats_seqs = (back_index', sats_seqs')"
      and wf: "\<And>\<alpha> inner pseq b sats. sats_seqs \<alpha> = Some (inner, pseq) \<Longrightarrow> inner b = Some sats
                  \<Longrightarrow> wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> b sats"
      and le: "m \<le> m'" and wfobs: "wf_obs_seq obs"
      and lk: "sats_seqs' \<alpha> = Some (inner', pseq')" and lkb: "inner' b' = Some sats'"
  shows "wf_Sats_fut_live m' proj I obs ooov\<alpha> ooov\<beta> b' sats'"
proof -
  from clean_up_temporal_mapping_lookup_fut[OF cu lk] obtain inner pseq \<beta>s' where
    mp: "sats_seqs \<alpha> = Some (inner, pseq)"
    and ci: "(\<beta>s', inner') = clean_up_inner_mapping Temporal.Future m' I obs (back_index_all_\<beta> \<alpha> back_index) inner"
    by blast
  have wfinner: "\<And>b sats. inner b = Some sats \<Longrightarrow> wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> b sats"
    using wf mp by blast
  show ?thesis
    by (rule clean_up_inner_mapping_preserves_wf_Sats_fut_live[OF ci[symmetric] wfinner le wfobs lkb])
qed

lemma clean_up_sats_subset_fut:
  assumes "clean_up_sats Temporal.Future f_tp I obs \<beta> sats = Some (\<beta>', sats')"
  shows "set (active sats') \<subseteq> set (active sats) \<and> set (parked sats') \<subseteq> set (parked sats) \<and> \<beta>' = \<beta>"
  using assms unfolding clean_up_sats_def
  by (auto simp: Let_def split: if_splits prod.splits)

lemma clean_up_sats_alive_survives_fut:
  \<comment> \<open>Future twin of \<open>clean_up_sats_alive_survives\<close>: NAIVE survival \<dash> a component with \<open>f_tp \<le> highest_tp\<close>
     (active) or \<open>f_tp \<le> beta_tp\<close> (parked) keeps the corresponding Future filter (\<open>\<not>(_ < f_tp)\<close>) nonempty.\<close>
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

lemma clean_up_temporal_back_index_dom_fut:
  assumes "clean_up_temporal_fut_reach fr_new I obs back_index mapping = (back_index', sats_seqs')"
  shows "fst ` set back_index' = dom sats_seqs'"
proof -
  let ?per\<alpha> = "\<lambda>a. case mapping a of None \<Rightarrow> None | Some (inn, ps) \<Rightarrow>
      (let psC = clean_up_pseq_fut fr_new ps;
           (bsC, inC) = clean_up_inner_mapping Temporal.Future fr_new I obs (back_index_all_\<beta> a back_index) inn
       in if bsC = [] \<and> psC = [] then None else Some ((a, bsC), (inC, psC)))"
  let ?m3 = "map the (filter (\<lambda>i. i \<noteq> None) (map ?per\<alpha> (back_index_all_\<alpha> back_index)))"
  have bi: "back_index' = map fst ?m3"
    using assms by (simp add: clean_up_temporal_fut_reach_def Let_def)
  have ss: "sats_seqs' = map_of (map (\<lambda>((a,_),x). (a, x)) ?m3)"
    using assms by (simp add: clean_up_temporal_fut_reach_def Let_def)
  show ?thesis unfolding bi ss by (rule back_index_dom_helper)
qed

lemma clean_up_temporal_back_index_lookup_fut:
  assumes cu: "clean_up_temporal_fut_reach f_tp I obs back_index mapping = (back_index', sats_seqs')"
      and mem: "(a, bs) \<in> set back_index'"
  shows "\<exists>inner pseq inner'. mapping a = Some (inner, pseq)
         \<and> (bs, inner') = clean_up_inner_mapping Temporal.Future f_tp I obs (back_index_all_\<beta> a back_index) inner"
proof -
  let ?per\<alpha> = "\<lambda>\<alpha>. case mapping \<alpha> of None \<Rightarrow> None | Some (inn, ps) \<Rightarrow>
      (let psC = clean_up_pseq_fut f_tp ps;
           (bsC, inC) = clean_up_inner_mapping Temporal.Future f_tp I obs (back_index_all_\<beta> \<alpha> back_index) inn
       in if bsC = [] \<and> psC = [] then None else Some ((\<alpha>, bsC), (inC, psC)))"
  have bi_eq: "back_index' = map fst (map the (filter (\<lambda>i. i \<noteq> None) (map ?per\<alpha> (back_index_all_\<alpha> back_index))))"
    using cu by (simp add: clean_up_temporal_fut_reach_def Let_def)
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
    from Some ipe ci ev have "(if bsC = [] \<and> clean_up_pseq_fut f_tp ps = [] then None else Some ((\<alpha>0, bsC), (inC, clean_up_pseq_fut f_tp ps))) = Some e"
      by (simp add: Let_def)
    hence "e = ((\<alpha>0, bsC), (inC, clean_up_pseq_fut f_tp ps))" by (auto split: if_splits)
    with fe have "(a, bs) = (\<alpha>0, bsC)" by simp
    hence ab: "a = \<alpha>0" "bs = bsC" by auto
    from Some ipe ci ab show ?thesis by auto
  qed
qed

lemma clean_up_temporal_dropped_pseq_empty_fut:
  assumes cu: "clean_up_temporal_fut_reach f_tp I obs back_index mapping = (back_index', sats_seqs')"
      and lk: "sats_seqs' \<alpha> = None"
      and in\<alpha>s: "\<alpha> \<in> set (back_index_all_\<alpha> back_index)"
      and mp: "mapping \<alpha> = Some (inner, pseq)"
  shows "clean_up_pseq_fut f_tp pseq = []"
proof (rule ccontr)
  assume ne: "clean_up_pseq_fut f_tp pseq \<noteq> []"
  let ?per\<alpha> = "\<lambda>a. case mapping a of None \<Rightarrow> None | Some (inn, ps) \<Rightarrow>
      (let psC = clean_up_pseq_fut f_tp ps;
           (bsC, inC) = clean_up_inner_mapping Temporal.Future f_tp I obs (back_index_all_\<beta> a back_index) inn
       in if bsC = [] \<and> psC = [] then None else Some ((a, bsC), (inC, psC)))"
  obtain bsC inC where ci: "clean_up_inner_mapping Temporal.Future f_tp I obs (back_index_all_\<beta> \<alpha> back_index) inner = (bsC, inC)"
    by (cases "clean_up_inner_mapping Temporal.Future f_tp I obs (back_index_all_\<beta> \<alpha> back_index) inner") auto
  have per\<alpha>: "?per\<alpha> \<alpha> = Some ((\<alpha>, bsC), (inC, clean_up_pseq_fut f_tp pseq))"
    using mp ci ne by (simp add: Let_def)
  have ss_eq: "sats_seqs' = map_of (map (\<lambda>((a,_),x). (a, x))
        (map the (filter (\<lambda>i. i \<noteq> None) (map ?per\<alpha> (back_index_all_\<alpha> back_index)))))"
    using cu by (simp add: clean_up_temporal_fut_reach_def Let_def)
  have inSome: "Some ((\<alpha>, bsC), (inC, clean_up_pseq_fut f_tp pseq)) \<in> set (map ?per\<alpha> (back_index_all_\<alpha> back_index))"
    using in\<alpha>s per\<alpha> by (metis (no_types, lifting) image_eqI set_map)
  have inThe: "((\<alpha>, bsC), (inC, clean_up_pseq_fut f_tp pseq))
        \<in> set (map the (filter (\<lambda>i. i \<noteq> None) (map ?per\<alpha> (back_index_all_\<alpha> back_index))))"
    using inSome by auto (smt (verit) image_iff inSome list.set_map mem_Collect_eq option.sel)
  hence "\<alpha> \<in> fst ` set (map (\<lambda>((a,_),x). (a, x))
        (map the (filter (\<lambda>i. i \<noteq> None) (map ?per\<alpha> (back_index_all_\<alpha> back_index)))))"
    by (force simp: image_iff)
  hence "\<alpha> \<in> dom sats_seqs'" using ss_eq by (simp add: dom_map_of_conv_image_fst)
  thus False using lk by (simp add: domIff)
qed

lemma clean_up_temporal_key_survives_fut:
  assumes cu: "clean_up_temporal_fut_reach f_tp I obs back_index mapping = (back_index', sats_seqs')"
      and ain: "\<alpha> \<in> set (back_index_all_\<alpha> back_index)"
      and mp:  "mapping \<alpha> = Some (inner, pseq)"
      and ci:  "clean_up_inner_mapping Temporal.Future f_tp I obs (back_index_all_\<beta> \<alpha> back_index) inner = (\<beta>s', inner')"
      and bsne:"\<beta>s' \<noteq> []"
  shows "\<alpha> \<in> fst ` set back_index'"
proof -
  let ?per\<alpha> = "\<lambda>a. case mapping a of None \<Rightarrow> None | Some (inn, ps) \<Rightarrow>
      (let psC = clean_up_pseq_fut f_tp ps;
           (bsC, inC) = clean_up_inner_mapping Temporal.Future f_tp I obs (back_index_all_\<beta> a back_index) inn
       in if bsC = [] \<and> psC = [] then None else Some ((a, bsC), (inC, psC)))"
  let ?m3 = "map the (filter (\<lambda>i. i \<noteq> None) (map ?per\<alpha> (back_index_all_\<alpha> back_index)))"
  have bi: "back_index' = map fst ?m3" using cu by (simp add: clean_up_temporal_fut_reach_def Let_def)
  have per: "?per\<alpha> \<alpha> = Some ((\<alpha>, \<beta>s'), (inner', clean_up_pseq_fut f_tp pseq))"
    using mp ci bsne by (simp add: case_prod_beta)
  hence "Some ((\<alpha>, \<beta>s'), (inner', clean_up_pseq_fut f_tp pseq)) \<in> set (map ?per\<alpha> (back_index_all_\<alpha> back_index))"
    using ain by force
  hence inm3: "Some ((\<alpha>, \<beta>s'), (inner', clean_up_pseq_fut f_tp pseq)) \<in> set (filter (\<lambda>i. i \<noteq> None) (map ?per\<alpha> (back_index_all_\<alpha> back_index)))" by simp
  have "((\<alpha>, \<beta>s'), (inner', clean_up_pseq_fut f_tp pseq)) \<in> set ?m3"
  proof -
    have "the (Some ((\<alpha>, \<beta>s'), (inner', clean_up_pseq_fut f_tp pseq)))
            \<in> the ` set (filter (\<lambda>i. i \<noteq> None) (map ?per\<alpha> (back_index_all_\<alpha> back_index)))"
      using inm3 by (rule imageI)
    thus ?thesis by simp
  qed
  hence "(\<alpha>, \<beta>s') \<in> set (map fst ?m3)" by force
  thus ?thesis using bi by force
qed

lemma reach_set_empty_no_alpha:
  \<comment> \<open>the reach-aware set is empty iff the key has NO \<alpha> at all: any \<alpha> would put either itself
     (\<ge> m) or the topmost sub-m \<alpha> into the set.\<close>
  assumes "{i. (a, i) \<in> A \<and> ((m::nat) \<le> i \<or> \<not> (\<exists>j. (a, j) \<in> A \<and> i < j \<and> j < m))} = {}"
  shows "(a, x) \<notin> A"
proof
  assume xa: "(a, x) \<in> A"
  show False
  proof (cases "m \<le> x")
    case True thus False using assms xa by auto
  next
    case False
    define BB where "BB = {j. (a, j) \<in> A \<and> j < m}"
    have xBB: "x \<in> BB" using xa False by (auto simp: BB_def)
    have finBB: "finite BB" unfolding BB_def by (rule finite_subset[of _ "{..<m}"]) auto
    have neBB: "BB \<noteq> {}" using xBB by auto
    define h where "h = Max BB"
    have hBB: "h \<in> BB" unfolding h_def by (rule Max_in[OF finBB neBB])
    have ha: "(a, h) \<in> A" and hm: "h < m" using hBB by (auto simp: BB_def)
    have notex: "\<not> (\<exists>j. (a, j) \<in> A \<and> h < j \<and> j < m)"
    proof
      assume "\<exists>j. (a, j) \<in> A \<and> h < j \<and> j < m"
      then obtain j where jBB: "j \<in> BB" and hj: "h < j" by (auto simp: BB_def)
      have "j \<le> h" unfolding h_def by (rule Max_ge[OF finBB jBB])
      thus False using hj by simp
    qed
    have "(a, h) \<in> A \<and> (m \<le> h \<or> \<not> (\<exists>j. (a, j) \<in> A \<and> h < j \<and> j < m))" using ha notex by blast
    thus False using assms[unfolded Collect_empty_eq] by blast
  qed
qed

lemma clean_up_pseq_fut_preserves_reach:
  \<comment> \<open>THE Option A GC crux: reach-aware GC at m' turns the reach-m set into the reach-m' set
     (keeps \<alpha> \<ge> m' + the topmost \<alpha> < m'; every other sub-m' member is dominated by that topmost).\<close>
  assumes sp: "set pseq = {i. (a, i) \<in> A \<and> (m \<le> i \<or> \<not> (\<exists>j. (a, j) \<in> A \<and> i < j \<and> j < m))}"
      and le: "m \<le> m'"
  shows "set (clean_up_pseq_fut m' pseq) = {i. (a, i) \<in> A \<and> (m' \<le> i \<or> \<not> (\<exists>j. (a, j) \<in> A \<and> i < j \<and> j < m'))}"
proof -
  have filt: "set (clean_up_pseq_fut m' pseq) = {n \<in> set pseq. m' \<le> n \<or> (\<forall>p\<in>set pseq. p < m' \<longrightarrow> p \<le> n)}"
    by (auto simp: clean_up_pseq_fut_def)
  show ?thesis
  proof
    show "set (clean_up_pseq_fut m' pseq) \<subseteq> {i. (a, i) \<in> A \<and> (m' \<le> i \<or> \<not> (\<exists>j. (a, j) \<in> A \<and> i < j \<and> j < m'))}"
    proof
      fix n assume "n \<in> set (clean_up_pseq_fut m' pseq)"
      hence nn: "n \<in> set pseq" and cond: "m' \<le> n \<or> (\<forall>p\<in>set pseq. p < m' \<longrightarrow> p \<le> n)" using filt by auto
      have na: "(a, n) \<in> A" using nn sp by auto
      show "n \<in> {i. (a, i) \<in> A \<and> (m' \<le> i \<or> \<not> (\<exists>j. (a, j) \<in> A \<and> i < j \<and> j < m'))}"
      proof (cases "m' \<le> n")
        case True thus ?thesis using na by auto
      next
        case False
        have below: "\<forall>p\<in>set pseq. p < m' \<longrightarrow> p \<le> n" using cond False by auto
        have "\<not> (\<exists>j. (a, j) \<in> A \<and> n < j \<and> j < m')"
        proof
          assume "\<exists>j. (a, j) \<in> A \<and> n < j \<and> j < m'"
          then obtain q where qa: "(a, q) \<in> A" and nq: "n < q" and qm': "q < m'" by blast
          show False
          proof (cases "m \<le> q")
            case True
            hence "q \<in> set pseq" using qa sp by auto
            thus False using below qm' nq by auto
          next
            case False
            define BB where "BB = {j. (a, j) \<in> A \<and> j < m}"
            have qBB: "q \<in> BB" using qa False by (auto simp: BB_def)
            have finBB: "finite BB" unfolding BB_def by (rule finite_subset[of _ "{..<m}"]) auto
            have neBB: "BB \<noteq> {}" using qBB by auto
            define h where "h = Max BB"
            have hBB: "h \<in> BB" unfolding h_def by (rule Max_in[OF finBB neBB])
            have ha: "(a, h) \<in> A" and hm: "h < m" using hBB by (auto simp: BB_def)
            have qh: "q \<le> h" unfolding h_def by (rule Max_ge[OF finBB qBB])
            have notex: "\<not> (\<exists>j. (a, j) \<in> A \<and> h < j \<and> j < m)"
            proof
              assume "\<exists>j. (a, j) \<in> A \<and> h < j \<and> j < m"
              then obtain j where jBB: "j \<in> BB" and hj: "h < j" by (auto simp: BB_def)
              have "j \<le> h" unfolding h_def by (rule Max_ge[OF finBB jBB])
              thus False using hj by simp
            qed
            have hpseq: "h \<in> set pseq" using ha notex sp by auto
            have "h < m'" using hm le by simp
            hence "h \<le> n" using below hpseq by auto
            thus False using qh nq by simp
          qed
        qed
        thus ?thesis using na by auto
      qed
    qed
  next
    show "{i. (a, i) \<in> A \<and> (m' \<le> i \<or> \<not> (\<exists>j. (a, j) \<in> A \<and> i < j \<and> j < m'))} \<subseteq> set (clean_up_pseq_fut m' pseq)"
    proof
      fix n assume "n \<in> {i. (a, i) \<in> A \<and> (m' \<le> i \<or> \<not> (\<exists>j. (a, j) \<in> A \<and> i < j \<and> j < m'))}"
      hence na: "(a, n) \<in> A" and cond': "m' \<le> n \<or> \<not> (\<exists>j. (a, j) \<in> A \<and> n < j \<and> j < m')" by auto
      have npseq: "n \<in> set pseq"
      proof (cases "m \<le> n")
        case True thus ?thesis using na sp by auto
      next
        case False
        have "\<not> m' \<le> n" using False le by simp
        hence noj': "\<not> (\<exists>j. (a, j) \<in> A \<and> n < j \<and> j < m')" using cond' by simp
        hence "\<not> (\<exists>j. (a, j) \<in> A \<and> n < j \<and> j < m)" using le by auto
        thus ?thesis using na sp by auto
      qed
      have keep: "m' \<le> n \<or> (\<forall>p\<in>set pseq. p < m' \<longrightarrow> p \<le> n)"
      proof (cases "m' \<le> n")
        case True thus ?thesis by simp
      next
        case False
        have noj': "\<not> (\<exists>j. (a, j) \<in> A \<and> n < j \<and> j < m')" using cond' False by simp
        have "\<forall>p\<in>set pseq. p < m' \<longrightarrow> p \<le> n"
        proof (intro ballI impI)
          fix p assume pp: "p \<in> set pseq" and pm': "p < m'"
          have pa: "(a, p) \<in> A" using pp sp by auto
          show "p \<le> n"
          proof (rule ccontr)
            assume "\<not> p \<le> n"
            hence "n < p" by simp
            thus False using noj' pa pm' by blast
          qed
        qed
        thus ?thesis by simp
      qed
      show "n \<in> set (clean_up_pseq_fut m' pseq)" using npseq keep filt by auto
    qed
  qed
qed

lemma clean_up_temporal_preserves_wf_negi_gc_fut:
  assumes wf: "wf_negi_gc Temporal.Future m wm_\<alpha> wm_\<beta> ooov_\<alpha> ooov_\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
      and cu: "(back_index', sats_seqs') = clean_up_temporal_fut_reach m' I obs back_index sats_seqs"
      and le: "m \<le> m'"
  shows "wf_negi_gc Temporal.Future m' wm_\<alpha> wm_\<beta> ooov_\<alpha> ooov_\<beta> \<alpha> \<beta> f proj I obs attrs back_index' sats_seqs'"
proof -
  note wfd = wf[unfolded wf_negi_gc_Future_unfold]
  have wfobs: "wf_obs_seq obs" using wfd by blast
  from wfd have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov_\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
          wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov_\<alpha>) ooov_\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov_\<alpha> \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov_\<alpha> \<and> i < j \<and> j < m))})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov_\<alpha> \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov_\<alpha> \<and> i < j \<and> j < m))} = {}"
    by meson
  have cu': "clean_up_temporal_fut_reach m' I obs back_index sats_seqs = (back_index', sats_seqs')" using cu by simp
  have bdom: "fst ` set back_index' = dom sats_seqs'" by (rule clean_up_temporal_back_index_dom_fut[OF cu'])
  have dba: "distinct (back_index_all_\<alpha> back_index')"
  proof -
    let ?per\<alpha> = "\<lambda>\<alpha>. case sats_seqs \<alpha> of None \<Rightarrow> None | Some (inn, ps) \<Rightarrow>
        (let psC = clean_up_pseq_fut m' ps;
             (bsC, inC) = clean_up_inner_mapping Temporal.Future m' I obs (back_index_all_\<beta> \<alpha> back_index) inn
         in if bsC = [] \<and> psC = [] then None else Some ((\<alpha>, bsC), (inC, psC)))"
    have bi: "back_index' = map fst (map the (filter (\<lambda>i. i \<noteq> None) (map ?per\<alpha> (back_index_all_\<alpha> back_index))))"
      using cu' by (simp add: clean_up_temporal_fut_reach_def Let_def)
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
  show ?thesis unfolding wf_negi_gc_Future_unfold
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
      from clean_up_temporal_back_index_lookup_fut[OF cu' abm] obtain inner pseq inner' where
        ci: "(bs, inner') = clean_up_inner_mapping Temporal.Future m' I obs (back_index_all_\<beta> a back_index) inner" by blast
      from clean_up_inner_mapping_betas_subset_fut[OF ci[symmetric]] bm have "b \<in> set (back_index_all_\<beta> a back_index)" by auto
      from back_index_all_\<beta>_mem[OF this] obtain vals where abi: "(a, vals) \<in> set back_index" and bvals: "b \<in> set vals" by blast
      have "\<forall>(x, vs)\<in>set back_index. \<forall>v\<in>set vs. x = proj v" using wfd by blast
      with abi bvals show "a = proj b" by fastforce
    qed
    show "distinct (back_index_all_\<alpha> back_index')" by (rule dba)
    show "\<forall>\<alpha>_key \<beta>_key. case sats_seqs' \<alpha>_key of
        Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
            Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov_\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
              wf_Sats_fut_live m' proj I obs (absent_below wm_\<alpha> ooov_\<alpha>) ooov_\<beta> \<beta>_key sats
          | None \<Rightarrow> True)
          \<and> \<alpha>_key \<in> fst ` set back_index' \<and> set (back_index_all_\<beta> \<alpha>_key back_index') = dom inner
          \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov_\<alpha> \<and> (m' \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov_\<alpha> \<and> i < j \<and> j < m'))})
      | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index' \<and> {i. (\<alpha>_key, i) \<in> ooov_\<alpha> \<and> (m' \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov_\<alpha> \<and> i < j \<and> j < m'))} = {}"
    proof (intro allI)
      fix \<alpha>_key \<beta>_key
      show "case sats_seqs' \<alpha>_key of
          Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
              Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov_\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
                wf_Sats_fut_live m' proj I obs (absent_below wm_\<alpha> ooov_\<alpha>) ooov_\<beta> \<beta>_key sats
            | None \<Rightarrow> True)
            \<and> \<alpha>_key \<in> fst ` set back_index' \<and> set (back_index_all_\<beta> \<alpha>_key back_index') = dom inner
            \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov_\<alpha> \<and> (m' \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov_\<alpha> \<and> i < j \<and> j < m'))})
        | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index' \<and> {i. (\<alpha>_key, i) \<in> ooov_\<alpha> \<and> (m' \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov_\<alpha> \<and> i < j \<and> j < m'))} = {}"
      proof (cases "sats_seqs' \<alpha>_key")
        case None
        note lk = None
        hence "\<alpha>_key \<notin> dom sats_seqs'" by (simp add: domIff)
        hence \<alpha>nbi: "\<alpha>_key \<notin> fst ` set back_index'" using bdom by simp
        have empty: "{i. (\<alpha>_key, i) \<in> ooov_\<alpha> \<and> (m' \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov_\<alpha> \<and> i < j \<and> j < m'))} = {}"
        proof (cases "sats_seqs \<alpha>_key")
          case None
          hence "{i. (\<alpha>_key, i) \<in> ooov_\<alpha> \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov_\<alpha> \<and> i < j \<and> j < m))} = {}"
            using PKin[rule_format, of \<alpha>_key \<beta>_key] by (auto split: option.splits)
          hence "\<And>x. (\<alpha>_key, x) \<notin> ooov_\<alpha>" by (rule reach_set_empty_no_alpha)
          thus ?thesis by auto
        next
          case (Some ip)
          obtain inner pseq where ipe: "ip = (inner, pseq)" by (cases ip)
          with Some have mp: "sats_seqs \<alpha>_key = Some (inner, pseq)" by simp
          have inbi: "\<alpha>_key \<in> fst ` set back_index" using PKin[rule_format, of \<alpha>_key \<beta>_key] mp by (auto split: option.splits)
          hence in\<alpha>s: "\<alpha>_key \<in> set (back_index_all_\<alpha> back_index)" by (simp add: set_back_index_all_\<alpha>)
          have setp: "set pseq = {i. (\<alpha>_key, i) \<in> ooov_\<alpha> \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov_\<alpha> \<and> i < j \<and> j < m))}"
            using PKin[rule_format, of \<alpha>_key \<beta>_key] mp by (auto split: option.splits)
          have "clean_up_pseq_fut m' pseq = []"
            by (rule clean_up_temporal_dropped_pseq_empty_fut[OF cu' lk in\<alpha>s mp])
          moreover have "set (clean_up_pseq_fut m' pseq) = {i. (\<alpha>_key, i) \<in> ooov_\<alpha> \<and> (m' \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov_\<alpha> \<and> i < j \<and> j < m'))}"
            by (rule clean_up_pseq_fut_preserves_reach[OF setp le])
          ultimately show ?thesis by simp
        qed
        from lk \<alpha>nbi empty show ?thesis by simp
      next
        case (Some ip)
        obtain inner' pseq' where ipe: "ip = (inner', pseq')" by (cases ip)
        with Some have lk: "sats_seqs' \<alpha>_key = Some (inner', pseq')" by simp
        from clean_up_temporal_mapping_lookup_fut[OF cu' lk] obtain inner pseq \<beta>s' where
          mp: "sats_seqs \<alpha>_key = Some (inner, pseq)"
          and psq: "pseq' = clean_up_pseq_fut m' pseq"
          and ci: "(\<beta>s', inner') = clean_up_inner_mapping Temporal.Future m' I obs (back_index_all_\<beta> \<alpha>_key back_index) inner"
          by blast
        have pre\<alpha>\<beta>: "distinct pseq \<and> (case inner \<beta>_key of
                Some s \<Rightarrow> \<beta>_key \<in> fst ` ooov_\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
                  wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov_\<alpha>) ooov_\<beta> \<beta>_key s
              | None \<Rightarrow> True)
              \<and> \<alpha>_key \<in> fst ` set back_index \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
              \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov_\<alpha> \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov_\<alpha> \<and> i < j \<and> j < m))})"
          using PKin[rule_format, of \<alpha>_key \<beta>_key] mp by (auto split: option.splits)
        have wfall: "\<And>a inn ps b s. sats_seqs a = Some (inn, ps) \<Longrightarrow> inn b = Some s
              \<Longrightarrow> wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov_\<alpha>) ooov_\<beta> b s"
        proof -
          fix a inn ps b s assume A: "sats_seqs a = Some (inn, ps)" and B: "inn b = Some s"
          show "wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov_\<alpha>) ooov_\<beta> b s"
            using PKin[rule_format, of a b] A B by (auto split: option.splits)
        qed
        have dp: "distinct pseq" using pre\<alpha>\<beta> by simp
        have dpseq': "distinct pseq'" using psq dp by (simp add: clean_up_pseq_fut_distinct)
        have inbi: "\<alpha>_key \<in> fst ` set back_index'" using lk bdom by (auto simp: domIff)
        have pseqrel: "set pseq' = {i. (\<alpha>_key, i) \<in> ooov_\<alpha> \<and> (m' \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov_\<alpha> \<and> i < j \<and> j < m'))}"
        proof -
          have sp: "set pseq = {i. (\<alpha>_key, i) \<in> ooov_\<alpha> \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov_\<alpha> \<and> i < j \<and> j < m))}" using pre\<alpha>\<beta> by simp
          have "set (clean_up_pseq_fut m' pseq) = {i. (\<alpha>_key, i) \<in> ooov_\<alpha> \<and> (m' \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov_\<alpha> \<and> i < j \<and> j < m'))}"
            by (rule clean_up_pseq_fut_preserves_reach[OF sp le])
          thus ?thesis using psq by simp
        qed
        have innercase: "case inner' \<beta>_key of
              Some s \<Rightarrow> \<beta>_key \<in> fst ` ooov_\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
                wf_Sats_fut_live m' proj I obs (absent_below wm_\<alpha> ooov_\<alpha>) ooov_\<beta> \<beta>_key s
            | None \<Rightarrow> True"
        proof (cases "inner' \<beta>_key")
          case None thus ?thesis by simp
        next
          case (Some s)
          from clean_up_inner_mapping_dom_fut[OF ci[symmetric] Some] obtain so where iso: "inner \<beta>_key = Some so" by blast
          have memb: "\<beta>_key \<in> fst ` ooov_\<beta> \<and> \<alpha>_key = proj \<beta>_key" using pre\<alpha>\<beta> iso by (simp split: option.splits)
          have "wf_Sats_fut_live m' proj I obs (absent_below wm_\<alpha> ooov_\<alpha>) ooov_\<beta> \<beta>_key s"
            by (rule clean_up_temporal_preserves_wf_Sats_fut_live[OF cu' wfall le wfobs lk Some])
          with memb Some show ?thesis by simp
        qed
        have g1: "set (back_index_all_\<beta> \<alpha>_key back_index') = dom inner'"
        proof -
          from inbi obtain bs0 where mem0: "(\<alpha>_key, bs0) \<in> set back_index'" by (auto simp: image_iff)
          from clean_up_temporal_back_index_lookup_fut[OF cu' mem0] obtain inner0 pseq0 inner'0 where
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
    show "\<forall>b j. (b, j) \<in> ooov_\<beta> \<and> m' \<le> j \<longrightarrow>
        (\<exists>inner pseq sats. sats_seqs' (proj b) = Some (inner, pseq) \<and> inner b = Some sats)"
    proof (intro allI impI, elim conjE)
      fix b j assume bj: "(b, j) \<in> ooov_\<beta>" and aj_new0: "m' \<le> j"
      have mj': "m' \<le> j" using aj_new0 by simp
      have mj: "m \<le> j" using le mj' by simp
      have OLDraw: "\<forall>b j. (b, j) \<in> ooov_\<beta> \<and> m \<le> j \<longrightarrow>
          (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats)"
        using wfd by blast
      have OLDdt: "\<forall>b j. (b, j) \<in> ooov_\<beta> \<and> m \<le> j \<longrightarrow>
          (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats)"
        using OLDraw by simp
      from OLDdt bj mj obtain inner_b pseq_b sats_b where
        sqb: "sats_seqs (proj b) = Some (inner_b, pseq_b)" and innb: "inner_b b = Some sats_b" by blast
      have wfsb: "wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov_\<alpha>) ooov_\<beta> b sats_b"
        using PKin[rule_format, of "proj b" b] sqb innb by (auto split: option.splits)
      have dompk: "set (back_index_all_\<beta> (proj b) back_index) = dom inner_b"
        using PKin[rule_format, of "proj b" b] sqb by (auto split: option.splits)
      have projbi: "proj b \<in> fst ` set back_index"
        using PKin[rule_format, of "proj b" b] sqb by (auto split: option.splits)
      have seqjj: "(b, j, j) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov_\<alpha>) {(b, j). (b, j) \<in> ooov_\<beta> \<and> m \<le> j}"
        using bj mj by (auto simp: SEQ_fut_def)
      have cov: "(\<exists>s\<in>set (active sats_b). j \<in> {lowest_tp s..highest_tp s}) \<or> (\<exists>s\<in>set (parked sats_b). beta_tp s = j)"
      proof -
        have c8: "\<forall>i j'. (b, i, j') \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov_\<alpha>) {(b, j). (b, j) \<in> ooov_\<beta> \<and> m \<le> j} \<longrightarrow>
              (if \<exists>i'. (b, i', j') \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov_\<alpha>) {(b, j). (b, j) \<in> ooov_\<beta> \<and> m \<le> j} \<and> tp_qualifies I obs i' j'
               then \<exists>s\<in>set (active sats_b). j' \<in> {lowest_tp s..highest_tp s}
               else \<exists>s\<in>set (parked sats_b). beta_tp s = j')"
          using wfsb[unfolded wf_Sats_fut_live_def] by blast
        have "if \<exists>i'. (b, i', j) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov_\<alpha>) {(b, j). (b, j) \<in> ooov_\<beta> \<and> m \<le> j} \<and> tp_qualifies I obs i' j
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
        by (rule clean_up_temporal_key_survives_fut[OF cu[symmetric] ain\<alpha> sqb ci bsne])
      hence "proj b \<in> dom sats_seqs'"
        using clean_up_temporal_back_index_dom_fut[OF cu[symmetric]] by simp
      then obtain inner'' pseq'' where ss': "sats_seqs' (proj b) = Some (inner'', pseq'')" by auto
      from clean_up_temporal_mapping_lookup_fut[OF cu[symmetric] ss'] obtain inner2 pseq2 \<beta>s2 where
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

text \<open>\<open>get_anti_sequence Past gaps s e\<close> depends only on the gaps STRICTLY ABOVE \<open>s\<close>.  Hence two
  pseqs agreeing on \<open>{g. g > s}\<close> give the same absence-run \<dash> the foundation for the recompute
  being unaffected by GC: a live anchor \<open>s\<close> has no dead \<alpha>-point above it (\<open>live_tp_upward\<close>), so
  the live pseq and the full pseq agree above \<open>s\<close>.\<close>
lemma get_anti_sequence_Past_set_above_cong:
  assumes "{g \<in> set gaps1. s < g} = {g \<in> set gaps2. s < g}"
  shows "get_anti_sequence Temporal.Past gaps1 s e = get_anti_sequence Temporal.Past gaps2 s e"
proof -
  have s12: "set (filter (\<lambda>g. s < g) gaps1) = set (filter (\<lambda>g. s < g) gaps2)"
    using assms by auto
  hence e12: "(filter (\<lambda>g. s < g) gaps1 = []) = (filter (\<lambda>g. s < g) gaps2 = [])"
    by (metis set_empty)
  show ?thesis unfolding get_anti_sequence_def Let_def using s12 e12 by simp
qed

text \<open>For a live anchor \<open>s\<close>, a live-filtered pseq has the SAME above-\<open>s\<close> content as the full set:
  every \<open>\<alpha>\<close>-point above the live \<open>s\<close> is itself live (\<open>live_tp_upward\<close>), so the live filter drops
  nothing above \<open>s\<close>.  Hence the absence-run from \<open>s\<close> is GC-invariant.\<close>
lemma live_pseq_above_eq:
  assumes wfobs: "wf_obs_seq obs" and lives: "live_tp m I obs s"
      and pl: "set pseq = {k. P k \<and> live_tp m I obs k}"
  shows "{g \<in> set pseq. s < g} = {g. P g \<and> s < g}"
  unfolding pl using live_tp_upward[OF wfobs _ lives] less_imp_le by auto

lemma get_anti_sequence_live_anchor_eq:
  assumes wfobs: "wf_obs_seq obs" and lives: "live_tp m I obs s"
      and pl: "set pseq = {k. P k \<and> live_tp m I obs k}" and pf: "set pseq_full = {k. P k}"
  shows "get_anti_sequence Temporal.Past pseq s e = get_anti_sequence Temporal.Past pseq_full s e"
  by (rule get_anti_sequence_Past_set_above_cong)
     (simp add: live_pseq_above_eq[OF wfobs lives pl] pf)

text \<open>\<open>neg_comp_res\<close>'s only pseq-dependence is via \<open>get_anti_sequence\<close> from each sat's anchor
  (\<open>highest_tp\<close> for active, \<open>beta_tp\<close> for parked).  So two pseqs agreeing above every anchor give
  the same recompute.  Combined with \<open>live_pseq_above_eq\<close> (anchors live \<Rightarrow> live=full above them),
  the recompute is GC-invariant.\<close>
lemma anti_pseq_fn_sat_cong:
  assumes "{g \<in> set pseq1. highest_tp s < g} = {g \<in> set pseq2. highest_tp s < g}"
  shows "anti_pseq_fn_sat Temporal.Past s pseq1 \<alpha>f = anti_pseq_fn_sat Temporal.Past s pseq2 \<alpha>f"
  using get_anti_sequence_Past_set_above_cong[OF assms] by (simp add: anti_pseq_fn_sat_def Let_def)

lemma anti_pseq_fn_seq_cong:
  assumes "{g \<in> set pseq1. beta_tp sv < g} = {g \<in> set pseq2. beta_tp sv < g}"
  shows "anti_pseq_fn_seq Temporal.Past sv pseq1 \<alpha>f = anti_pseq_fn_seq Temporal.Past sv pseq2 \<alpha>f"
  using get_anti_sequence_Past_set_above_cong[OF assms] by (simp add: anti_pseq_fn_seq_def)

lemma neg_comp_res_pseq_cong:
  assumes "\<forall>s\<in>set (active sats). {g \<in> set pseq1. highest_tp s < g} = {g \<in> set pseq2. highest_tp s < g}"
      and "\<forall>sv\<in>set (parked sats). {g \<in> set pseq1. beta_tp sv < g} = {g \<in> set pseq2. beta_tp sv < g}"
  shows "neg_comp_res Temporal.Past tp sats obs I pseq1 \<alpha>f = neg_comp_res Temporal.Past tp sats obs I pseq2 \<alpha>f"
proof -
  have P: "map (\<lambda>sat. anti_pseq_fn_seq Temporal.Past sat pseq1 \<alpha>f) (parked sats)
      = map (\<lambda>sat. anti_pseq_fn_seq Temporal.Past sat pseq2 \<alpha>f) (parked sats)"
    by (rule map_cong[OF refl]) (rule anti_pseq_fn_seq_cong, simp add: assms(2))
  have A: "map (\<lambda>sat. anti_pseq_fn_sat Temporal.Past sat pseq1 \<alpha>f) (active sats)
      = map (\<lambda>sat. anti_pseq_fn_sat Temporal.Past sat pseq2 \<alpha>f) (active sats)"
    by (rule map_cong[OF refl]) (rule anti_pseq_fn_sat_cong, simp add: assms(1))
  show ?thesis by (simp add: neg_comp_res_def Let_def A P)
qed

text \<open>\<open>absent_below\<close> is INSENSITIVE to verdicts at/above the \<alpha>-watermark (it only looks below
  \<open>wm_\<alpha>\<close>): inserting an \<alpha>-point at \<open>i \<ge> wm_\<alpha>\<close> leaves it unchanged.  This is why NegSince's
  \<open>insert_neg_alpha\<close> trivially preserves \<open>wf_Sats_live\<close> (unlike positive Since's \<open>insert_alpha\<close>,
  which recomputes the inner sats).\<close>
lemma absent_below_insert_ge:
  "wmi \<le> i \<Longrightarrow> absent_below wmi (insert (v, i) A) = absent_below wmi A"
  by (auto simp: absent_below_def)

lemma back_index_all_\<beta>_add_\<alpha>_ne:
  "a \<noteq> v \<Longrightarrow> back_index_all_\<beta> a (back_index_add_\<alpha> v back_index) = back_index_all_\<beta> a back_index"
  by (cases "find (\<lambda>(val, _). val = v) back_index") (auto simp: back_index_add_\<alpha>_def back_index_all_\<beta>_def)

lemma back_index_all_\<beta>_add_\<alpha>_eq:
  "back_index_all_\<beta> v (back_index_add_\<alpha> v back_index) = back_index_all_\<beta> v back_index"
  by (cases "find (\<lambda>(val, _). val = v) back_index") (auto simp: back_index_add_\<alpha>_def back_index_all_\<beta>_def)

text \<open>Producer re-proof 1/3: \<open>insert_neg_alpha\<close> preserves \<open>wf_negi_gc\<close> at the SAME frontier.
  Mirror of \<open>wf_sincei'_insert_alpha\<close>, but the inner sats and \<open>absent_below\<close> are both unchanged
  so the \<open>wf_Sats_live\<close> block carries over verbatim (no \<open>update_alpha_sats\<close>).\<close>
lemma wf_negi_gc_insert_neg_alpha:
  assumes wf: "wf_negi_gc Temporal.Past m wm_\<alpha> wm_\<beta> ooov_\<alpha> ooov_\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
      and mle: "m \<le> wm_\<alpha>" and wmi: "wm_\<alpha> \<le> i"
  shows "wf_negi_gc Temporal.Past m wm_\<alpha> wm_\<beta> (insert (v, i) ooov_\<alpha>) ooov_\<beta> \<alpha> \<beta> f proj I obs attrs
           (back_index_add_\<alpha> v back_index) (insert_neg_alpha v i obs I (back_index_add_\<alpha> v back_index) sats_seqs)"
proof -
  let ?\<alpha>' = "insert (v, i) ooov_\<alpha>"
  let ?bi' = "back_index_add_\<alpha> v back_index"
  let ?ss' = "insert_neg_alpha v i obs I ?bi' sats_seqs"
  from wf[unfolded wf_negi_gc_def] have S1: "f 1 = wm_\<alpha>" and S2: "f 2 = wm_\<beta>"
    and S3: "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)" and Sobs: "wf_obs_seq obs"
    and S5: "attrs 1 = fv_tra \<alpha>" and S6: "attrs 2 = fv_tra \<beta>" and S7: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>"
    and S8: "length (attrs 1) \<le> length (attrs 2)" and S9: "distinct (attrs 1)" and S10: "distinct (attrs 2)"
    and BI1: "\<forall>(a, bs)\<in>set back_index. \<forall>b\<in>set bs. a = proj b"
    and DBA: "distinct (back_index_all_\<alpha> back_index)" by blast+
  have mi: "m \<le> i" using mle wmi by simp
  have aivi: "live_tp m I obs i" using mi by (rule live_tp_ge)
  have abseq: "absent_below wm_\<alpha> ?\<alpha>' = absent_below wm_\<alpha> ooov_\<alpha>" using wmi by (rule absent_below_insert_ge)
  from wf[unfolded wf_negi_gc_def] have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov_\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
          wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov_\<alpha>) ooov_\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov_\<alpha> \<and> live_tp m I obs i})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov_\<alpha> \<and> live_tp m I obs i} = {}"
    by meson
  have BI1': "\<forall>(a, bs)\<in>set ?bi'. \<forall>b\<in>set bs. a = proj b" by (rule back_index_add_\<alpha>_proj[OF BI1])
  have DBA': "distinct (back_index_all_\<alpha> ?bi')" by (rule back_index_add_\<alpha>_distinct_all_\<alpha>[OF DBA])
  have vbi': "v \<in> fst ` set ?bi'" by (simp add: back_index_add_\<alpha>_dom)
  have PK': "\<forall>\<alpha>_key \<beta>_key. case ?ss' \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov_\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
          wf_Sats_live m proj I obs (absent_below wm_\<alpha> ?\<alpha>') ooov_\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set ?bi'
        \<and> set (back_index_all_\<beta> \<alpha>_key ?bi') = dom inner \<and> (set pseq = {k. (\<alpha>_key, k) \<in> ?\<alpha>' \<and> live_tp m I obs k})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set ?bi' \<and> {k. (\<alpha>_key, k) \<in> ?\<alpha>' \<and> live_tp m I obs k} = {}"
  proof (intro allI)
    fix \<alpha>_key \<beta>_key
    show "case ?ss' \<alpha>_key of
        Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
          Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov_\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
            wf_Sats_live m proj I obs (absent_below wm_\<alpha> ?\<alpha>') ooov_\<beta> \<beta>_key sats
        | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set ?bi'
          \<and> set (back_index_all_\<beta> \<alpha>_key ?bi') = dom inner \<and> (set pseq = {k. (\<alpha>_key, k) \<in> ?\<alpha>' \<and> live_tp m I obs k})
      | None \<Rightarrow> \<alpha>_key \<notin> fst ` set ?bi' \<and> {k. (\<alpha>_key, k) \<in> ?\<alpha>' \<and> live_tp m I obs k} = {}"
      unfolding abseq
    proof (cases "\<alpha>_key = v")
      case False
      have ss'_eq: "?ss' \<alpha>_key = sats_seqs \<alpha>_key"
        using False by (auto simp: insert_neg_alpha_def Let_def case_prod_beta split: option.splits)
      have bieq: "(\<alpha>_key \<in> fst ` set ?bi') = (\<alpha>_key \<in> fst ` set back_index)"
        using False by (simp add: back_index_add_\<alpha>_dom)
      have b\<beta>eq: "back_index_all_\<beta> \<alpha>_key ?bi' = back_index_all_\<beta> \<alpha>_key back_index"
        by (rule back_index_all_\<beta>_add_\<alpha>_ne[OF False])
      have \<alpha>eq: "{k. (\<alpha>_key, k) \<in> ?\<alpha>' \<and> live_tp m I obs k} = {k. (\<alpha>_key, k) \<in> ooov_\<alpha> \<and> live_tp m I obs k}"
        using False by auto
      show "case ?ss' \<alpha>_key of
          Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
            Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov_\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
              wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov_\<alpha>) ooov_\<beta> \<beta>_key sats
          | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set ?bi'
            \<and> set (back_index_all_\<beta> \<alpha>_key ?bi') = dom inner \<and> (set pseq = {k. (\<alpha>_key, k) \<in> ?\<alpha>' \<and> live_tp m I obs k})
        | None \<Rightarrow> \<alpha>_key \<notin> fst ` set ?bi' \<and> {k. (\<alpha>_key, k) \<in> ?\<alpha>' \<and> live_tp m I obs k} = {}"
        using PKin[rule_format, of \<alpha>_key \<beta>_key] ss'_eq bieq b\<beta>eq \<alpha>eq
        by (auto split: option.splits prod.splits)
    next
      case True
      show "case ?ss' \<alpha>_key of
          Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
            Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov_\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
              wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov_\<alpha>) ooov_\<beta> \<beta>_key sats
          | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set ?bi'
            \<and> set (back_index_all_\<beta> \<alpha>_key ?bi') = dom inner \<and> (set pseq = {k. (\<alpha>_key, k) \<in> ?\<alpha>' \<and> live_tp m I obs k})
        | None \<Rightarrow> \<alpha>_key \<notin> fst ` set ?bi' \<and> {k. (\<alpha>_key, k) \<in> ?\<alpha>' \<and> live_tp m I obs k} = {}"
      proof (cases "sats_seqs v")
        case None
        have ss'v: "?ss' v = Some (Map.empty, [i])" using None by (simp add: insert_neg_alpha_def Let_def)
        have vnbi: "v \<notin> fst ` set back_index" and empty\<alpha>: "{k. (v, k) \<in> ooov_\<alpha> \<and> live_tp m I obs k} = {}"
          using PKin[rule_format, of v \<beta>_key] None by auto
        have setpseq: "set [i] = {k. (v, k) \<in> ?\<alpha>' \<and> live_tp m I obs k}" using empty\<alpha> aivi by auto
        have all\<beta>: "back_index_all_\<beta> v back_index = []"
        proof -
          have "find (\<lambda>(val, _). val = v) back_index = None"
            using vnbi by (auto simp: find_None_iff case_prod_beta image_iff)
          thus ?thesis by (simp add: back_index_all_\<beta>_def)
        qed
        have g1: "set (back_index_all_\<beta> v ?bi') = {}"
          using all\<beta> by (simp add: back_index_all_\<beta>_add_\<alpha>_eq)
        show ?thesis using True ss'v setpseq vbi' g1 by simp
      next
        case (Some a)
        obtain inner_map pseq where sq: "sats_seqs v = Some (inner_map, pseq)" using Some by (cases a) auto
        have ss'v: "?ss' v = Some (inner_map, List.insert i pseq)"
          using sq by (simp add: insert_neg_alpha_def Let_def case_prod_beta)
        have vkey: "distinct pseq \<and> (case inner_map \<beta>_key of
            Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov_\<beta> \<and> v = proj \<beta>_key \<and>
              wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov_\<alpha>) ooov_\<beta> \<beta>_key sats
          | None \<Rightarrow> True) \<and> v \<in> fst ` set back_index
            \<and> set (back_index_all_\<beta> v back_index) = dom inner_map \<and> (set pseq = {k. (v, k) \<in> ooov_\<alpha> \<and> live_tp m I obs k})"
          using PKin[rule_format, of v \<beta>_key] sq by simp
        have dpseq: "distinct (List.insert i pseq)" using vkey by simp
        have setpseq: "set (List.insert i pseq) = {k. (v, k) \<in> ?\<alpha>' \<and> live_tp m I obs k}"
          using vkey aivi by auto
        have b\<beta>eq: "back_index_all_\<beta> v ?bi' = back_index_all_\<beta> v back_index"
          by (rule back_index_all_\<beta>_add_\<alpha>_eq)
        show ?thesis using True ss'v vkey dpseq setpseq vbi' b\<beta>eq by (simp split: option.splits)
      qed
    qed
  qed
  have OLDdt: "\<forall>b j. (b, j) \<in> ooov_\<beta> \<and> live_tp m I obs j \<longrightarrow>
       (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats)"
    using wf[unfolded wf_negi_gc_def] by auto
  have NEW': "\<forall>b j. (b, j) \<in> ooov_\<beta> \<and> (if Temporal.Past = Temporal.Future then m \<le> j else live_tp m I obs j) \<longrightarrow>
       (\<exists>inner pseq sats. ?ss' (proj b) = Some (inner, pseq) \<and> inner b = Some sats)"
  proof (intro allI impI, elim conjE)
    fix b j assume bj: "(b, j) \<in> ooov_\<beta>" and aj0: "(if Temporal.Past = Temporal.Future then m \<le> j else live_tp m I obs j)"
    have aj: "live_tp m I obs j" using aj0 by simp
    from OLDdt bj aj obtain inner_b pseq_b sats_b where
      sqb: "sats_seqs (proj b) = Some (inner_b, pseq_b)" and innb: "inner_b b = Some sats_b" by blast
    show "\<exists>inner pseq sats. ?ss' (proj b) = Some (inner, pseq) \<and> inner b = Some sats"
    proof (cases "proj b = v")
      case False
      have "?ss' (proj b) = sats_seqs (proj b)"
        using False by (auto simp: insert_neg_alpha_def Let_def case_prod_beta split: option.splits)
      thus ?thesis using sqb innb by auto
    next
      case True
      have sqv: "sats_seqs v = Some (inner_b, pseq_b)" using sqb True by simp
      have "?ss' v = Some (inner_b, List.insert i pseq_b)"
        using sqv by (simp add: insert_neg_alpha_def Let_def case_prod_beta)
      thus ?thesis using innb True by auto
    qed
  qed
  show ?thesis unfolding wf_negi_gc_def
    using S1 S2 S3 Sobs S5 S6 S7 S8 S9 S10 BI1' DBA' PK' NEW' by meson
qed

definition "wf_negsince \<pi> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs \<longleftrightarrow>
  wf_negi Temporal.Past (wm \<pi> \<alpha>) (wm \<pi> \<beta>) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)
          \<alpha> \<beta> f proj I obs attrs back_index sats_seqs \<and>
  (\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow>
      (\<forall>s\<in>set (active sats). (proj \<beta>_key, seq s + 1) \<notin> absent_below (wm \<pi> \<alpha>) (oooverdicts \<pi> \<alpha>))
    \<and> (\<forall>s\<in>set (parked sats). beta_tp s \<le> sequence s \<and> (proj \<beta>_key, sequence s + 1) \<notin> absent_below (wm \<pi> \<alpha>) (oooverdicts \<pi> \<alpha>))) \<and>
  (\<forall>k t. ooo\<tau> \<pi> k = Some t \<longrightarrow> find (inside_tp k) obs = Some (Literal k t)) \<and>
  (\<forall>k t. find (inside_tp k) obs = Some (Literal k t) \<longrightarrow> ooo\<tau> \<pi> k = Some t) \<and>
  (\<forall>k. approximate_ts k obs = oooTsInterval \<pi> k)"

definition "wf_neguntil \<pi> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs \<longleftrightarrow>
  wf_negi Temporal.Future (wm \<pi> \<alpha>) (wm \<pi> \<beta>) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)
          \<alpha> \<beta> f proj I obs attrs back_index sats_seqs \<and>
  (\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow>
      (\<forall>s\<in>set (active sats). seq s = 0 \<or> (proj \<beta>_key, seq s - 1) \<notin> absent_below (wm \<pi> \<alpha>) (oooverdicts \<pi> \<alpha>))
    \<and> (\<forall>s\<in>set (parked sats). sequence s \<le> beta_tp s \<and> (sequence s = 0 \<or> (proj \<beta>_key, sequence s - 1) \<notin> absent_below (wm \<pi> \<alpha>) (oooverdicts \<pi> \<alpha>)))) \<and>
  (\<forall>k t. ooo\<tau> \<pi> k = Some t \<longrightarrow> find (inside_tp k) obs = Some (Literal k t)) \<and>
  (\<forall>k t. find (inside_tp k) obs = Some (Literal k t) \<longrightarrow> ooo\<tau> \<pi> k = Some t) \<and>
  (\<forall>k. approximate_ts k obs = oooTsInterval \<pi> k)"

end