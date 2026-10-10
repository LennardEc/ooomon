(*  Since on the range wire.

    The STEP LOGIC is the prefix track's Since state machine.  It lives in PART I of this
    theory, absorbed when the prefix wire was deleted.  The insert_alpha / insert_beta /
    insert_time plumbing and the clean_up_temporal garbage collector are parametric in two
    liveness predicates, one on witnesses and one on alpha time-points, and read time only
    through approximate_ts on the observation sequence, never a watermark and never an Adv event.

    PART II is the range operator.  Its channel carrier is the pair of completed sets
    `dn :: 2 => tpset`, and it collects by CLOSED PAIRS, the notion settledness is defined by:
    a stored verdict is kept while some candidate pair through it is open, that is, not yet made
    of settled time-points only (since_LA, since_LB).  The operator reads this liveness off its
    own state (op_LA, op_LB); the two readings agree (op_live_eq).  It collects after every
    timestamp and every claim, and stores an arriving verdict only if it is live.
*)

theory Since
  imports TemporalCommon
begin

section \<open>PART I: the Since state machine\<close>

text \<open>The buffers, the satisfaction records and their invariants, verbatim from the
  prefix-track development that this theory absorbed.  Nothing here mentions a wire: the
  machinery is frontier-parametric, it reads time only through \<^const>\<open>approximate_ts\<close>
  on the observation sequence, and it is what the range operator below calls.\<close>

definition SINCE :: "Interval.\<I> \<Rightarrow> obs_seq \<Rightarrow> (2 \<Rightarrow> nat list) \<Rightarrow>  ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set" where
"SINCE I obs attrs A B = 
  {(v, i). 
    \<exists>j \<le> i. (v, j) \<in> B \<and> 
    (\<forall>k \<in> {j + 1 ..< i + 1}. (perm_tuple (attrs 2) (attrs 1) v, k) \<in> A) \<and> 
    tp_qualifies I obs j i}"


lemma back_index_add_\<alpha>_dom:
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

lemma since_delta_via_seq:
  assumes pj: "perm_tuple (attrs 2) (attrs 1) = proj"
  shows "SINCE I obs attrs ooov\<alpha> (insert (v, i) ooov\<beta>) - SINCE I obs attrs ooov\<alpha> ooov\<beta>
       = (\<lambda>m. (v, m)) ` {m. (v, m, i) \<in> SEQ proj ooov\<alpha> (insert (v, i) ooov\<beta>)
                  \<and> tp_qualifies I obs i m
                  \<and> (v, m) \<notin> SINCE I obs attrs ooov\<alpha> ooov\<beta>}"
proof -
  have since_seq: "\<And>w m B. ((w, m) \<in> SINCE I obs attrs ooov\<alpha> B)
        = (\<exists>j. (w, m, j) \<in> SEQ proj ooov\<alpha> B \<and> tp_qualifies I obs j m)"
    by (auto simp: SINCE_def SEQ_def pj)
  show ?thesis
  proof (rule set_eqI, rule iffI)
    fix p assume "p \<in> SINCE I obs attrs ooov\<alpha> (insert (v, i) ooov\<beta>) - SINCE I obs attrs ooov\<alpha> ooov\<beta>"
    then obtain w m where pwm: "p = (w, m)"
      and pin: "(w, m) \<in> SINCE I obs attrs ooov\<alpha> (insert (v, i) ooov\<beta>)"
      and pout: "(w, m) \<notin> SINCE I obs attrs ooov\<alpha> ooov\<beta>" by (cases p) auto
    from pin obtain j where seq: "(w, m, j) \<in> SEQ proj ooov\<alpha> (insert (v, i) ooov\<beta>)"
      and ir: "tp_qualifies I obs j m" using since_seq by blast
    have wj: "(w, j) \<in> insert (v, i) ooov\<beta>" using seq by (simp add: SEQ_def)
    have "(w, j) = (v, i)"
    proof (rule ccontr)
      assume "(w, j) \<noteq> (v, i)"
      with wj have "(w, j) \<in> ooov\<beta>" by auto
      hence "(w, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta>" using seq by (auto simp: SEQ_def)
      hence "(w, m) \<in> SINCE I obs attrs ooov\<alpha> ooov\<beta>" using ir since_seq by blast
      with pout show False ..
    qed
    hence wv: "w = v" and ji: "j = i" by auto
    have "(v, m, i) \<in> SEQ proj ooov\<alpha> (insert (v, i) ooov\<beta>)" using seq wv ji by simp
    moreover have "tp_qualifies I obs i m" using ir ji by simp
    ultimately show "p \<in> (\<lambda>m. (v, m)) ` {m. (v, m, i) \<in> SEQ proj ooov\<alpha> (insert (v, i) ooov\<beta>)
                  \<and> tp_qualifies I obs i m
                  \<and> (v, m) \<notin> SINCE I obs attrs ooov\<alpha> ooov\<beta>}"
      using pwm wv pout by (simp add: image_iff)
  next
    fix p assume "p \<in> (\<lambda>m. (v, m)) ` {m. (v, m, i) \<in> SEQ proj ooov\<alpha> (insert (v, i) ooov\<beta>)
                  \<and> tp_qualifies I obs i m
                  \<and> (v, m) \<notin> SINCE I obs attrs ooov\<alpha> ooov\<beta>}"
    then obtain m where pwm: "p = (v, m)"
      and seq: "(v, m, i) \<in> SEQ proj ooov\<alpha> (insert (v, i) ooov\<beta>)"
      and ir: "tp_qualifies I obs i m"
      and notin: "(v, m) \<notin> SINCE I obs attrs ooov\<alpha> ooov\<beta>" by auto
    have "(v, m) \<in> SINCE I obs attrs ooov\<alpha> (insert (v, i) ooov\<beta>)" using seq ir since_seq by blast
    thus "p \<in> SINCE I obs attrs ooov\<alpha> (insert (v, i) ooov\<beta>) - SINCE I obs attrs ooov\<alpha> ooov\<beta>"
      using pwm notin by simp
  qed
qed

lemma fires_imp_active:
  assumes inv':  "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>'}"
      and bj:    "(v, beta_tp s) \<in> ooov\<beta>"
      and seqr:  "sequence s = up (get_pseq Temporal.Past (beta_tp s) pseq')"
      and cs:    "compute_sat Temporal.Past (beta_tp s) I obs [beta_tp s ..< Suc (sequence s)] = (Inr sat_val, ov)"
  shows "active_beta proj ooov\<alpha>' ooov\<beta> I obs v (beta_tp s)"
proof -
  let ?b = "beta_tp s"
  have bseq: "?b \<le> sequence s" using seqr up_get_pseq_Past_ge[of ?b pseq'] by simp
  have gp: "get_pseq Temporal.Past ?b [?b ..< Suc (sequence s)] = Range ?b (sequence s)" by (rule get_pseq_upt[OF bseq])
  have ne: "qual_band I obs ?b (get_pseq Temporal.Past ?b [?b ..< Suc (sequence s)]) \<noteq> Empty"
    using cs by (auto simp: compute_sat_def Let_def split: if_splits)
  then obtain lo hi where qb: "qual_band I obs ?b (Ranges.Range ?b (sequence s)) = Ranges.Range lo hi"
    unfolding gp by (cases "qual_band I obs ?b (Ranges.Range ?b (sequence s))") auto
  let ?Q = "{i \<in> {?b..sequence s}. tp_qualifies I obs ?b i}"
  have fin: "finite ?Q" by auto
  have Qne: "?Q \<noteq> {}" and lo_eq: "lo = Min ?Q"
    using qb by (auto simp: qual_band_def Let_def split: if_splits)
  have loQ: "lo \<in> ?Q" using lo_eq Min_in[OF fin Qne] by simp
  hence blo: "?b \<le> lo" "lo \<le> sequence s" and tq: "tp_qualifies I obs ?b lo" by auto
  have run: "\<forall>m\<in>{?b+1..<lo+1}. (proj v, m) \<in> ooov\<alpha>'"
  proof
    fix m assume "m \<in> {?b+1..<lo+1}"
    hence m: "?b < m" "m \<le> lo" by auto
    have "m \<le> up (get_pseq Temporal.Past ?b pseq')" using m(2) blo(2) seqr by simp
    thus "(proj v, m) \<in> ooov\<alpha>'" using get_pseq_run_alpha[where proj=proj and v=v, OF inv'] m(1) by blast
  qed
  have "(v, lo, ?b) \<in> SEQ proj ooov\<alpha>' ooov\<beta>"
    unfolding SEQ_def using blo(1) bj run by auto
  thus ?thesis using tq by (auto simp: active_beta_def)
qed

lemma merge_sat_into_active_run_covered:
  assumes a: "\<forall>k\<in>{lowest_tp sat + 1 .. lowest_out sat}. (proj v, k) \<in> ooov\<alpha>"
      and b: "\<forall>s\<in>set sats. \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>"
  shows "\<forall>s\<in>set (fst (merge_sat_into_active mode sat connects sats)). \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>"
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
  have live_mid: "\<forall>s\<in>set ?mid. \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>" using b mid_sub by blast
  have live_cc: "\<forall>k\<in>{lowest_tp (fst (chain_merge mode sat ?mid [])) + 1 .. lowest_out (fst (chain_merge mode sat ?mid []))}. (proj v, k) \<in> ooov\<alpha>"
    by (rule chain_merge_run_covered[where proj=proj and v=v, OF a live_mid])
  show ?thesis unfolding meq using b live_cc pre_sub post_sub by auto
qed

lemma insert_into_active_inner_run_covered:
  assumes a: "\<forall>k\<in>{lowest_tp sat + 1 .. lowest_out sat}. (proj v, k) \<in> ooov\<alpha>"
      and b: "\<forall>s\<in>set A. \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>"
  shows "\<forall>s\<in>set (fst (insert_into_active_inner mode A sat f)). \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>"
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
  thus ?thesis using merge_sat_into_active_run_covered[where proj=proj and v=v, OF a b] by simp
qed

lemma apply_updates_list_run_covered:
  assumes A: "\<forall>s\<in>set As. \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>"
      and U: "\<forall>x\<in>set updates. \<forall>k\<in>{lowest_tp x + 1 .. lowest_out x}. (proj v, k) \<in> ooov\<alpha>"
  shows "\<forall>s\<in>set (fst (apply_updates_list mode As updates res)). \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>"
proof -
  have "\<forall>s\<in>set (foldl (\<lambda>A x. fst (insert_into_active_inner mode A x False)) As updates). \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>"
    using A U
  proof (induct updates arbitrary: As)
    case Nil thus ?case by simp
  next
    case (Cons x xs)
    have xlive: "\<forall>k\<in>{lowest_tp x + 1 .. lowest_out x}. (proj v, k) \<in> ooov\<alpha>" using Cons.prems(2) by simp
    have step: "\<forall>s\<in>set (fst (insert_into_active_inner mode As x False)). \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>"
      by (rule insert_into_active_inner_run_covered[where proj=proj and v=v, OF xlive Cons.prems(1)])
    have xslive: "\<forall>x'\<in>set xs. \<forall>k\<in>{lowest_tp x' + 1 .. lowest_out x'}. (proj v, k) \<in> ooov\<alpha>" using Cons.prems(2) by simp
    have "foldl (\<lambda>A x. fst (insert_into_active_inner mode A x False)) As (x # xs)
        = foldl (\<lambda>A x. fst (insert_into_active_inner mode A x False)) (fst (insert_into_active_inner mode As x False)) xs" by simp
    thus ?case using Cons.hyps[OF step xslive] by simp
  qed
  thus ?thesis by (simp add: apply_updates_list_fst)
qed

lemma update_sat_reach_eq:
  assumes "lowest_tp sat \<le> lowest_out sat" and "lowest_out sat \<le> highest_out sat" and "highest_out sat \<le> seq sat"
  shows "{lowest_out (fst (update_sat Temporal.Past sat prev_r curr_r)) .. highest_out (fst (update_sat Temporal.Past sat prev_r curr_r))}
       = {lowest_out sat .. highest_out sat} \<union> set (snd (update_sat Temporal.Past sat prev_r curr_r))"
  using assms by (auto simp: update_sat_def Let_def split: Ranges.split)

lemma split_active_upd_reach:
  "\<forall>s\<in>set xs. lowest_tp s \<le> lowest_out s \<and> lowest_out s \<le> highest_out s \<and> highest_out s \<le> seq s \<Longrightarrow>
   (\<Union>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Past xs old new acc obs I))). {lowest_out s..highest_out s})
   \<subseteq> (\<Union>s\<in>set new. {lowest_out s..highest_out s}) \<union> (\<Union>s\<in>set xs. {lowest_out s..highest_out s})
     \<union> set (snd (snd (split_on_opt_time_active Temporal.Past xs old new acc obs I)))"
proof (induction xs arbitrary: old new acc)
  case Nil thus ?case by simp
next
  case (Cons sat xs)
  let ?pa = "qual_band I obs (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))"
  let ?ca = "qual_band I obs (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))"
  have bnd: "lowest_tp sat \<le> lowest_out sat \<and> lowest_out sat \<le> highest_out sat \<and> highest_out sat \<le> seq sat"
    using Cons.prems by simp
  have bnds_xs: "\<forall>s\<in>set xs. lowest_tp s \<le> lowest_out s \<and> lowest_out s \<le> highest_out s \<and> highest_out s \<le> seq s"
    using Cons.prems by simp
  show ?case
  proof (cases "new_output sat ?pa \<or> new_output sat ?ca")
    case True
    obtain sat' out where us: "update_sat Temporal.Past sat ?pa ?ca = (sat', out)" by (cases "update_sat Temporal.Past sat ?pa ?ca") auto
    have rec: "split_on_opt_time_active Temporal.Past (sat#xs) old new acc obs I
        = split_on_opt_time_active Temporal.Past xs old (sat'#new) (List.remdups (out @ acc)) obs I"
      using True us by (simp add: Let_def)
    have sat'_reach: "{lowest_out sat'..highest_out sat'} = {lowest_out sat..highest_out sat} \<union> set out"
      using update_sat_reach_eq[of sat ?pa ?ca] bnd us by simp
    have outsub: "set out \<subseteq> set (snd (snd (split_on_opt_time_active Temporal.Past xs old (sat'#new) (List.remdups (out @ acc)) obs I)))"
      using split_active_acc_mono[of "List.remdups (out @ acc)" Temporal.Past xs old "sat'#new" obs I] by auto
    show ?thesis unfolding rec using Cons.IH[OF bnds_xs, of old "sat'#new" "List.remdups (out @ acc)"] sat'_reach outsub by auto
  next
    case False
    have rec: "split_on_opt_time_active Temporal.Past (sat#xs) old new acc obs I
        = split_on_opt_time_active Temporal.Past xs (old @ [sat]) new acc obs I"
      using False by (simp add: Let_def)
    show ?thesis unfolding rec using Cons.IH[OF bnds_xs, of "old @ [sat]" new acc] by auto
  qed
qed

text \<open>\<^bold>\<open>What a parked record promises.\<close>  Its witness has no qualifying verdict along the
  alpha verdicts of its key yet (\<open>parked_nq\<close>); and, at a timestamp, no verdict from it newly
  qualifies beyond its run (\<open>parked_ts_bound\<close>).  The operator discharges the latter from the
  cover property of PART 4.\<close>

definition parked_nq :: "('a list \<Rightarrow> 'b list) \<Rightarrow> ('b list \<times> tp) set \<Rightarrow> \<I> \<Rightarrow> obs_seq \<Rightarrow> 'a list \<Rightarrow> Sats \<Rightarrow> bool" where
  "parked_nq proj ooov\<alpha> I obs v sats \<longleftrightarrow> (\<forall>s \<in> set (parked sats). beta_tp s \<le> sequence s \<and>
     (\<forall>q. beta_tp s \<le> q \<longrightarrow> (\<forall>k \<in> {beta_tp s + 1 .. q}. (proj v, k) \<in> ooov\<alpha>) \<longrightarrow> \<not> tp_qualifies I obs (beta_tp s) q))"

definition parked_ts_bound :: "('a list \<Rightarrow> 'b list) \<Rightarrow> ('b list \<times> tp) set \<Rightarrow> \<I> \<Rightarrow> obs_seq \<Rightarrow> 'a list \<Rightarrow> Sats \<Rightarrow> bool" where
  "parked_ts_bound proj ooov\<alpha> I obs' v sats \<longleftrightarrow> (\<forall>s \<in> set (parked sats). beta_tp s \<le> sequence s \<and>
     (\<forall>q. beta_tp s \<le> q \<longrightarrow> (\<forall>k \<in> {beta_tp s + 1 .. q}. (proj v, k) \<in> ooov\<alpha>) \<longrightarrow> tp_qualifies I obs' (beta_tp s) q \<longrightarrow>
          q \<le> sequence s))"
lemma qual_band_obs_insert_mono:
  assumes wf:     "wf_obs_seq obs"
    and notlit:   "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
    and tslo:     "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
    and tshi:     "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
    and r:        "qual_band I obs j (Ranges.Range lo hi) = Range a b"
    and r':       "qual_band I (insert_into_obsseq tp ts obs) j (Ranges.Range lo hi) = Range a' b'"
  shows "a' \<le> a \<and> b \<le> b'"
proof -
  have wf': "wf_obs_seq (insert_into_obsseq tp ts obs)"
    by (rule wf_obs_seq_insert_into_obsseq[OF wf notlit tslo tshi])
  have am: "in_range a (qual_band I obs j (Ranges.Range lo hi))"
    using r qual_band_le[OF r] by (simp add: in_range_def)
  have aq: "tp_qualifies I obs j a" and ar: "in_range a (Ranges.Range lo hi)" and aj: "j \<le> a"
    using qual_band_in_range[OF wf] am by auto
  have aq': "tp_qualifies I (insert_into_obsseq tp ts obs) j a"
    by (rule approximation_obs_mono[OF wf notlit tslo tshi aq])
  have "in_range a (qual_band I (insert_into_obsseq tp ts obs) j (Ranges.Range lo hi))"
    using qual_band_in_range[OF wf'] aq' ar aj by auto
  hence A: "a' \<le> a" using r' by (simp add: in_range_def)
  have bm: "in_range b (qual_band I obs j (Ranges.Range lo hi))"
    using r qual_band_le[OF r] by (simp add: in_range_def)
  have bq: "tp_qualifies I obs j b" and br: "in_range b (Ranges.Range lo hi)" and bj: "j \<le> b"
    using qual_band_in_range[OF wf] bm by auto
  have bq': "tp_qualifies I (insert_into_obsseq tp ts obs) j b"
    by (rule approximation_obs_mono[OF wf notlit tslo tshi bq])
  have "in_range b (qual_band I (insert_into_obsseq tp ts obs) j (Ranges.Range lo hi))"
    using qual_band_in_range[OF wf'] bq' br bj by auto
  hence B: "b \<le> b'" using r' by (simp add: in_range_def)
  show ?thesis using A B by simp
qed

text \<open>\<^bold>\<open>Frozen beyond the run.\<close>  A timestamp can make a pair of a record qualify only if
  the pair could still change: beyond the record's stored run every such pair passes a dead
  time-point (relative maximality), so it is closed, hence decided, and qualified already.\<close>

definition ts_frozen :: "('a list \<Rightarrow> 'b list) \<Rightarrow> \<I> \<Rightarrow> obs_seq \<Rightarrow> obs_seq \<Rightarrow> ('b list \<times> tp) set \<Rightarrow> 'a list \<Rightarrow> Sat \<Rightarrow> bool" where
  "ts_frozen proj I obs obs' ooov\<alpha> v sat \<longleftrightarrow>
     (\<forall>j q. lowest_tp sat \<le> j \<longrightarrow> j \<le> highest_tp sat \<longrightarrow> seq sat < q \<longrightarrow> (\<forall>k\<in>{j+1..q}. (proj v, k) \<in> ooov\<alpha>) \<longrightarrow>
            tp_qualifies I obs' j q \<longrightarrow> tp_qualifies I obs j q)"

lemma update_sat_time_wf:
  assumes wfobs:  "wf_obs_seq obs"
      and old:    "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sat"
      and eok:    "sat_endpoints_ok Temporal.Past I obs sat"
      and live:   "\<forall>k\<in>{lowest_tp sat + 1 .. lowest_out sat}. (proj v, k) \<in> ooov\<alpha>"
      and seqmax: "ts_frozen proj I obs obs' ooov\<alpha> v sat"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
  shows "wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v
           (fst (update_sat Temporal.Past sat (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))
                                              (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))))"
proof -
  obtain a1 b1 a2 b2 where
        apl: "qual_band I obs (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)) = Range a1 b1"
    and aph: "qual_band I obs (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)) = Range a2 b2"
    and lo_pl: "lowest_out sat = a1"
    and ho_pl: "highest_out sat = b2"
    using eok  by (auto simp: sat_endpoints_ok_Past_def)
  have lo_eq: "lowest_out sat = max a1 (lowest_tp sat)"
    using qual_band_bounds(1)[OF apl] lo_pl by simp
  have ho_eq: "highest_out sat = min b2 (seq sat)"
    using qual_band_bounds(3)[OF aph] ho_pl by simp
  have a2ho: "a2 \<le> highest_out sat"
    using qual_band_le[OF aph] ho_pl by simp
  from old have preo: "wf_Sat_pre Temporal.Past proj ooov\<alpha> ooov\<beta> v sat"
    and outo: "{lowest_out sat..highest_out sat} = {q. \<exists>j. (v,q,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> lowest_tp sat \<le> j \<and> j \<le> highest_tp sat \<and> tp_qualifies I obs j q}"
    and rso: "region_subsumes proj I obs ooov\<alpha> v sat"
    by (auto simp: wf_Sat_def)
  from preo have ltht: "lowest_tp sat \<le> highest_tp sat"
    and loho: "lowest_out sat \<le> highest_out sat"
    and lolt: "lowest_tp sat \<le> lowest_out sat"
    and htho: "highest_tp sat \<le> highest_out sat"
    and hoseq: "highest_out sat \<le> seq sat"
    and ltseq: "lowest_tp sat \<le> seq sat"
    and blt\<beta>: "(v, lowest_tp sat) \<in> ooov\<beta>"
    and bht\<beta>: "(v, highest_tp sat) \<in> ooov\<beta>"
    and ptop: "\<forall>i\<in>{highest_tp sat + 1 .. seq sat}. (proj v, i) \<in> ooov\<alpha>"
    by (auto simp: wf_Sat_pre_Past_unfold)
  have Sobs': "wf_obs_seq obs'" unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  have ab1: "a1 \<le> b1" using qual_band_le[OF apl] .
  have ab2: "a2 \<le> b2" using qual_band_le[OF aph] .
  have a1m: "in_range a1 (qual_band I obs (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using apl ab1 by (simp add: in_range_def)
  have a1q: "tp_qualifies I obs (lowest_tp sat) a1" and a1r: "in_range a1 (Ranges.Range (lowest_tp sat) (seq sat))" and a1j: "lowest_tp sat \<le> a1"
    using qual_band_in_range[OF wfobs] a1m by auto
  have ial: "tp_qualifies I obs' (lowest_tp sat) a1"
    unfolding obs' by (rule approximation_obs_mono[OF wfobs notlit tslo tshi a1q])
  have a1m': "in_range a1 (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using qual_band_in_range[OF Sobs'] ial a1r a1j by auto
  obtain a1' b1' where apl': "qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)) = Range a1' b1'"
    using a1m' by (cases "qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))") (auto simp: in_range_def)
  have a2m: "in_range a2 (qual_band I obs (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using aph ab2 by (simp add: in_range_def)
  have a2q: "tp_qualifies I obs (highest_tp sat) a2" and a2r: "in_range a2 (Ranges.Range (lowest_tp sat) (seq sat))" and a2j: "highest_tp sat \<le> a2"
    using qual_band_in_range[OF wfobs] a2m by auto
  have iah: "tp_qualifies I obs' (highest_tp sat) a2"
    unfolding obs' by (rule approximation_obs_mono[OF wfobs notlit tslo tshi a2q])
  have a2m': "in_range a2 (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using qual_band_in_range[OF Sobs'] iah a2r a2j by auto
  obtain a2' b2' where aph': "qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)) = Range a2' b2'"
    using a2m' by (cases "qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))") (auto simp: in_range_def)
  have gl: "a1' \<le> a1 \<and> b1 \<le> b1'"
    by (rule qual_band_obs_insert_mono[OF wfobs notlit tslo tshi apl apl'[unfolded obs']])
  have gh: "a2' \<le> a2 \<and> b2 \<le> b2'"
    by (rule qual_band_obs_insert_mono[OF wfobs notlit tslo tshi aph aph'[unfolded obs']])
  have a1lo: "a1' \<le> lowest_out sat" using gl lo_eq by (simp add: max.coboundedI1)
  have b2ho: "highest_out sat \<le> b2'" using gh ho_eq by (simp add: min.coboundedI1)
  have res_eq: "fst (update_sat Temporal.Past sat (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))) (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))))
              = Sat (lowest_tp sat) (highest_tp sat) (seq sat) (max a1' (lowest_tp sat)) (min b2' (seq sat))"
    unfolding apl' aph' using a1lo b2ho by (simp add: update_sat_def Let_def min_def max_def)
  have Sobs': "wf_obs_seq obs'" unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  have flt: "find (inside_tp (lowest_tp sat)) obs' = Some (obs_cover (lowest_tp sat) obs')" by (rule wf_obs_seq_find[OF Sobs'])
  have fht: "find (inside_tp (highest_tp sat)) obs' = Some (obs_cover (highest_tp sat) obs')" by (rule wf_obs_seq_find[OF Sobs'])
  have bound: "\<And>j q. lowest_tp sat \<le> j \<Longrightarrow> j \<le> highest_tp sat \<Longrightarrow> j \<le> q \<Longrightarrow> (\<forall>k\<in>{j+1..q}. (proj v,k) \<in> ooov\<alpha>)
                 \<Longrightarrow> tp_qualifies I obs' j q \<Longrightarrow> q \<in> {max a1' (lowest_tp sat) .. min b2' (seq sat)}"
  proof -
    fix j q assume ltj: "lowest_tp sat \<le> j" and jht: "j \<le> highest_tp sat"
      and jq: "j \<le> q" and runj: "\<forall>k\<in>{j+1..q}. (proj v,k) \<in> ooov\<alpha>" and irq: "tp_qualifies I obs' j q"
    have qseq: "q \<le> seq sat"
    proof (rule ccontr)
      assume "\<not> q \<le> seq sat" hence sq: "seq sat < q" by simp
      have irq0: "tp_qualifies I obs j q"
        using seqmax ltj jht sq runj irq unfolding ts_frozen_def by blast
      have "q \<le> highest_out sat"
        using rso ltj jht jq irq0 runj unfolding region_subsumes_def by fastforce
      thus False using sq hoseq by simp
    qed
    have qmem: "in_range q (qual_band I obs' j (Ranges.Range (lowest_tp sat) (seq sat)))"
      using qual_band_in_range[OF Sobs'] irq ltj jq qseq by (auto simp: in_range_def)
    then obtain aj bj where apj: "qual_band I obs' j (Ranges.Range (lowest_tp sat) (seq sat)) = Range aj bj"
      by (cases "qual_band I obs' j (Ranges.Range (lowest_tp sat) (seq sat))") (auto simp: in_range_def)
    have qaj: "aj \<le> q" and qbj: "q \<le> bj" using qmem apj by (auto simp: in_range_def)
    have el: "a1' \<le> aj" by (rule qual_band_min_anchor_mono[OF Sobs' ltj apl' apj])
    have eh: "bj \<le> b2'" by (rule qual_band_max_anchor_mono[OF Sobs' jht apj aph'])
    have "a1' \<le> q" using el qaj by simp
    hence ql: "max a1' (lowest_tp sat) \<le> q" using ltj jq by simp
    have "q \<le> b2'" using eh qbj by simp
    hence "q \<le> min b2' (seq sat)" using qseq by simp
    with ql show "q \<in> {max a1' (lowest_tp sat) .. min b2' (seq sat)}" by simp
  qed
  have reach': "{max a1' (lowest_tp sat) .. min b2' (seq sat)} = {q. \<exists>j. (v,q,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> lowest_tp sat \<le> j \<and> j \<le> highest_tp sat \<and> tp_qualifies I obs' j q}"
  proof (rule equalityI; rule subsetI)
    fix q assume qin: "q \<in> {max a1' (lowest_tp sat) .. min b2' (seq sat)}"
    have qlt: "lowest_tp sat \<le> q" and qa1': "a1' \<le> q" and qseq: "q \<le> seq sat" and qb2': "q \<le> b2'" using qin by auto
    consider (mid) "lowest_out sat \<le> q \<and> q \<le> highest_out sat" | (low) "q < lowest_out sat" | (high) "highest_out sat < q" by linarith
    then show "q \<in> {q. \<exists>j. (v,q,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> lowest_tp sat \<le> j \<and> j \<le> highest_tp sat \<and> tp_qualifies I obs' j q}"
    proof cases
      case mid
      hence "q \<in> {lowest_out sat .. highest_out sat}" by simp
      with outo obtain j where j: "(v,q,j) \<in> SEQ proj ooov\<alpha> ooov\<beta>" "lowest_tp sat \<le> j" "j \<le> highest_tp sat" "tp_qualifies I obs j q" by blast
      have "tp_qualifies I obs' j q" using j(4) unfolding obs' by (rule approximation_obs_mono[OF wfobs notlit tslo tshi])
      with j(1,2,3) show ?thesis by blast
    next
      case low
      have lolt: "lowest_tp sat < lowest_out sat" using qlt low by simp
      have loa1: "lowest_out sat = a1" using lo_eq lolt by (simp add: max_def split: if_splits)
      have qb1: "q \<le> b1'" using low loa1 ab1 conjunct2[OF gl] by simp
      have runlt: "\<forall>k\<in>{lowest_tp sat+1..q}. (proj v,k) \<in> ooov\<alpha>" using live low by auto
      have "(v,q,lowest_tp sat) \<in> SEQ proj ooov\<alpha> ooov\<beta>" using qlt blt\<beta> runlt by (auto simp: SEQ_def)
      moreover have "tp_qualifies I obs' (lowest_tp sat) q"
      proof -
        have "in_range q (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
          using qa1' qb1 apl' by (simp add: in_range_def)
        thus ?thesis using qual_band_in_range[OF Sobs'] by auto
      qed
      ultimately show ?thesis using ltht by blast
    next
      case high
      have qa2': "a2' \<le> q" using high a2ho conjunct1[OF gh] by simp
      have runht: "\<forall>k\<in>{highest_tp sat+1..q}. (proj v,k) \<in> ooov\<alpha>" using ptop qseq by auto
      have "(v,q,highest_tp sat) \<in> SEQ proj ooov\<alpha> ooov\<beta>" using high htho bht\<beta> runht by (auto simp: SEQ_def)
      moreover have "tp_qualifies I obs' (highest_tp sat) q"
      proof -
        have "in_range q (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
          using qa2' qb2' aph' by (simp add: in_range_def)
        thus ?thesis using qual_band_in_range[OF Sobs'] by auto
      qed
      ultimately show ?thesis using ltht by blast
    qed
  next
    fix q assume "q \<in> {q. \<exists>j. (v,q,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> lowest_tp sat \<le> j \<and> j \<le> highest_tp sat \<and> tp_qualifies I obs' j q}"
    then obtain j where jb1: "lowest_tp sat \<le> j" and jb2: "j \<le> highest_tp sat" and sqj: "(v,q,j) \<in> SEQ proj ooov\<alpha> ooov\<beta>" and irj: "tp_qualifies I obs' j q" by blast
    have jq: "j \<le> q" and rj: "\<forall>k\<in>{j+1..q}. (proj v,k) \<in> ooov\<alpha>" using sqj by (auto simp: SEQ_def)
    show "q \<in> {max a1' (lowest_tp sat) .. min b2' (seq sat)}" by (rule bound[OF jb1 jb2 jq rj irj])
  qed
  have loslo: "max a1' (lowest_tp sat) \<le> lowest_out sat" using conjunct1[OF gl] lo_eq by (metis max.mono order_refl)
  have hosho: "highest_out sat \<le> min b2' (seq sat)" using conjunct2[OF gh] ho_eq by (metis min.mono order_refl)
  have lo'ho': "max a1' (lowest_tp sat) \<le> min b2' (seq sat)" using loslo hosho loho by linarith
  have rs': "region_subsumes proj I obs' ooov\<alpha> v (Sat (lowest_tp sat) (highest_tp sat) (seq sat) (max a1' (lowest_tp sat)) (min b2' (seq sat)))"
    unfolding region_subsumes_def Sat.sel
  proof (intro allI impI, elim conjE)
    fix tp i assume tlt: "lowest_tp sat \<le> tp" and tht: "tp \<le> highest_tp sat" and ti: "tp \<le> i"
      and iri: "tp_qualifies I obs' tp i" and runi: "\<forall>k\<in>{tp+1..<i+1}. (proj v,k) \<in> ooov\<alpha>"
    have run': "\<forall>k\<in>{tp+1..i}. (proj v,k) \<in> ooov\<alpha>" using runi by auto
    have "i \<in> {max a1' (lowest_tp sat) .. min b2' (seq sat)}" by (rule bound[OF tlt tht ti run' iri])
    thus "max a1' (lowest_tp sat) \<le> i \<and> i \<le> min b2' (seq sat)" by simp
  qed
  have pre': "wf_Sat_pre Temporal.Past proj ooov\<alpha> ooov\<beta> v (Sat (lowest_tp sat) (highest_tp sat) (seq sat) (max a1' (lowest_tp sat)) (min b2' (seq sat)))"
    using preo lo'ho' htho hosho by (auto simp: wf_Sat_pre_Past_unfold)
  show ?thesis unfolding res_eq using pre' reach' rs' by (simp add: wf_Sat_def)
qed

lemma update_sat_time_step_wf:
  assumes wfobs:  "wf_obs_seq obs"
      and old:    "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sat"
      and eok:    "sat_endpoints_ok Temporal.Past I obs sat"
      and live:   "\<forall>k\<in>{lowest_tp sat + 1 .. lowest_out sat}. (proj v, k) \<in> ooov\<alpha>"
      and seqmax: "ts_frozen proj I obs obs' ooov\<alpha> v sat"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
  shows "wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v
           (if new_output sat (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))
               \<or> new_output sat (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))
            then fst (update_sat Temporal.Past sat (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))
                                                   (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))))
            else sat)"
proof (cases "new_output sat (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))
               \<or> new_output sat (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))")
  case True
  thus ?thesis using update_sat_time_wf[OF wfobs old eok live seqmax obs' notlit tslo tshi] by simp
next
  case False
  hence ncurr: "\<not> new_output sat (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))" by simp
  obtain a1 b1 a2 b2 where
        apl: "qual_band I obs (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)) = Range a1 b1"
    and aph: "qual_band I obs (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)) = Range a2 b2"
    and lo_pl: "lowest_out sat = a1"
    and ho_pl: "highest_out sat = b2"
    using eok by (auto simp: sat_endpoints_ok_Past_def)
  have lo_eq: "lowest_out sat = max a1 (lowest_tp sat)"
    using qual_band_bounds(1)[OF apl] lo_pl by simp
  have ho_eq: "highest_out sat = min b2 (seq sat)"
    using qual_band_bounds(3)[OF aph] ho_pl by simp
  have a2ho: "a2 \<le> highest_out sat"
    using qual_band_le[OF aph] ho_pl by simp
  have Sobs': "wf_obs_seq obs'" unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  from old have loho: "lowest_out sat \<le> highest_out sat" and hoseq: "highest_out sat \<le> seq sat"
    and ltlo: "lowest_tp sat \<le> lowest_out sat"
    by (auto simp: wf_Sat_Past_unfold)
  have ab1: "a1 \<le> b1" using qual_band_le[OF apl] .
  have ab2: "a2 \<le> b2" using qual_band_le[OF aph] .
  have a1m: "in_range a1 (qual_band I obs (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using apl ab1 by (simp add: in_range_def)
  have a1q: "tp_qualifies I obs (lowest_tp sat) a1" and a1r: "in_range a1 (Ranges.Range (lowest_tp sat) (seq sat))" and a1j: "lowest_tp sat \<le> a1"
    using qual_band_in_range[OF wfobs] a1m by auto
  have ial: "tp_qualifies I obs' (lowest_tp sat) a1"
    unfolding obs' by (rule approximation_obs_mono[OF wfobs notlit tslo tshi a1q])
  have a1m': "in_range a1 (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using qual_band_in_range[OF Sobs'] ial a1r a1j by auto
  obtain a1' b1' where apl': "qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)) = Range a1' b1'"
    using a1m' by (cases "qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))") (auto simp: in_range_def)
  have a2m: "in_range a2 (qual_band I obs (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using aph ab2 by (simp add: in_range_def)
  have a2q: "tp_qualifies I obs (highest_tp sat) a2" and a2r: "in_range a2 (Ranges.Range (lowest_tp sat) (seq sat))" and a2j: "highest_tp sat \<le> a2"
    using qual_band_in_range[OF wfobs] a2m by auto
  have iah: "tp_qualifies I obs' (highest_tp sat) a2"
    unfolding obs' by (rule approximation_obs_mono[OF wfobs notlit tslo tshi a2q])
  have a2m': "in_range a2 (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using qual_band_in_range[OF Sobs'] iah a2r a2j by auto
  obtain a2' b2' where aph': "qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)) = Range a2' b2'"
    using a2m' by (cases "qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))") (auto simp: in_range_def)
  have a2'mem: "in_range a2' (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using aph' qual_band_le[OF aph'] by (simp add: in_range_def)
  have b2'mem: "in_range b2' (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using aph' qual_band_le[OF aph'] by (simp add: in_range_def)
  have a2'lt: "lowest_tp sat \<le> a2'"
    using qual_band_in_range[OF Sobs'] a2'mem by (auto simp: in_range_def)
  have b2'seq: "b2' \<le> seq sat"
    using qual_band_in_range[OF Sobs'] b2'mem by (auto simp: in_range_def)
  have ovc: "overlapping (Ranges.Range a2' b2') (Ranges.Range (lowest_tp sat) (seq sat)) = Ranges.Range a2' b2'"
    using a2'lt b2'seq qual_band_le[OF aph']
    by (simp add: overlapping_def Let_def is_empty_def
                  Min_atLeastAtMost_nat Max_atLeastAtMost_nat)
  have nb: "b2' \<le> highest_out sat"
    using ncurr by (simp add: new_output_def aph' ovc)
  have nprev: "\<not> new_output sat (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using False by simp
  have a1'memP: "in_range a1' (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using apl' qual_band_le[OF apl'] by (simp add: in_range_def)
  have b1'memP: "in_range b1' (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using apl' qual_band_le[OF apl'] by (simp add: in_range_def)
  have a1'ltP: "lowest_tp sat \<le> a1'"
    using qual_band_in_range[OF Sobs'] a1'memP by (auto simp: in_range_def)
  have b1'seqP: "b1' \<le> seq sat"
    using qual_band_in_range[OF Sobs'] b1'memP by (auto simp: in_range_def)
  have ovcP: "overlapping (Ranges.Range a1' b1') (Ranges.Range (lowest_tp sat) (seq sat)) = Ranges.Range a1' b1'"
    using a1'ltP b1'seqP qual_band_le[OF apl']
    by (simp add: overlapping_def Let_def is_empty_def
                  Min_atLeastAtMost_nat Max_atLeastAtMost_nat)
  have na: "lowest_out sat \<le> a1'"
    using nprev by (simp add: new_output_def apl' ovcP)
  have gl: "a1' \<le> a1 \<and> b1 \<le> b1'"
    by (rule qual_band_obs_insert_mono[OF wfobs notlit tslo tshi apl apl'[unfolded obs']])
  have a1lo: "a1' \<le> lowest_out sat" using gl lo_eq by (simp add: max.coboundedI1)
  have a1'lo_eq: "a1' = lowest_out sat" using a1lo na by simp
  have e1: "max (min a1' (lowest_out sat)) (lowest_tp sat) = lowest_out sat"
    using a1'lo_eq ltlo by simp
  have e2: "min (max b2' (highest_out sat)) (seq sat) = highest_out sat"
    using nb hoseq by simp
  have rid: "fst (update_sat Temporal.Past sat (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))
                                               (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))) = sat"
    unfolding apl' aph' using e1 e2
    by (cases sat) (simp add: update_sat_def Let_def)
  have "wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v
          (fst (update_sat Temporal.Past sat (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))
                                             (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))))"
    by (rule update_sat_time_wf[OF wfobs old eok live seqmax obs' notlit tslo tshi])
  hence "wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v sat" using rid by simp
  thus ?thesis using False by simp
qed

lemma update_sat_time_eok:
  assumes wfobs:  "wf_obs_seq obs"
      and old:    "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sat"
      and eok:    "sat_endpoints_ok Temporal.Past I obs sat"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
  shows "sat_endpoints_ok Temporal.Past I obs'
           (fst (update_sat Temporal.Past sat (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))
                                              (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))))"
proof -
  obtain a1 b1 a2 b2 where
        apl: "qual_band I obs (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)) = Range a1 b1"
    and aph: "qual_band I obs (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)) = Range a2 b2"
    and lo_pl: "lowest_out sat = a1"
    and ho_pl: "highest_out sat = b2"
    using eok by (auto simp: sat_endpoints_ok_Past_def)
  have lo_eq: "lowest_out sat = max a1 (lowest_tp sat)"
    using qual_band_bounds(1)[OF apl] lo_pl by simp
  have ho_eq: "highest_out sat = min b2 (seq sat)"
    using qual_band_bounds(3)[OF aph] ho_pl by simp
  have a2ho: "a2 \<le> highest_out sat"
    using qual_band_le[OF aph] ho_pl by simp
  from old have preo: "wf_Sat_pre Temporal.Past proj ooov\<alpha> ooov\<beta> v sat" by (rule wf_Sat_imp_pre)
  from preo have loho: "lowest_out sat \<le> highest_out sat" and hoseq: "highest_out sat \<le> seq sat"
    by (auto simp: wf_Sat_pre_Past_unfold)
  have Sobs': "wf_obs_seq obs'" unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  have ab1: "a1 \<le> b1" using qual_band_le[OF apl] .
  have ab2: "a2 \<le> b2" using qual_band_le[OF aph] .
  have a1m: "in_range a1 (qual_band I obs (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using apl ab1 by (simp add: in_range_def)
  have a1q: "tp_qualifies I obs (lowest_tp sat) a1" and a1r: "in_range a1 (Ranges.Range (lowest_tp sat) (seq sat))" and a1j: "lowest_tp sat \<le> a1"
    using qual_band_in_range[OF wfobs] a1m by auto
  have ial: "tp_qualifies I obs' (lowest_tp sat) a1"
    unfolding obs' by (rule approximation_obs_mono[OF wfobs notlit tslo tshi a1q])
  have a1m': "in_range a1 (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using qual_band_in_range[OF Sobs'] ial a1r a1j by auto
  obtain a1' b1' where apl': "qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)) = Range a1' b1'"
    using a1m' by (cases "qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))") (auto simp: in_range_def)
  have a2m: "in_range a2 (qual_band I obs (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using aph ab2 by (simp add: in_range_def)
  have a2q: "tp_qualifies I obs (highest_tp sat) a2" and a2r: "in_range a2 (Ranges.Range (lowest_tp sat) (seq sat))" and a2j: "highest_tp sat \<le> a2"
    using qual_band_in_range[OF wfobs] a2m by auto
  have iah: "tp_qualifies I obs' (highest_tp sat) a2"
    unfolding obs' by (rule approximation_obs_mono[OF wfobs notlit tslo tshi a2q])
  have a2m': "in_range a2 (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using qual_band_in_range[OF Sobs'] iah a2r a2j by auto
  obtain a2' b2' where aph': "qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)) = Range a2' b2'"
    using a2m' by (cases "qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))") (auto simp: in_range_def)
  have gl: "a1' \<le> a1 \<and> b1 \<le> b1'"
    by (rule qual_band_obs_insert_mono[OF wfobs notlit tslo tshi apl apl'[unfolded obs']])
  have gh: "a2' \<le> a2 \<and> b2 \<le> b2'"
    by (rule qual_band_obs_insert_mono[OF wfobs notlit tslo tshi aph aph'[unfolded obs']])
  have a1lo: "a1' \<le> lowest_out sat" using gl lo_eq by (simp add: max.coboundedI1)
  have b2ho: "highest_out sat \<le> b2'" using gh ho_eq by (simp add: min.coboundedI1)
  have res_eq: "fst (update_sat Temporal.Past sat (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))) (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))))
              = Sat (lowest_tp sat) (highest_tp sat) (seq sat) (max a1' (lowest_tp sat)) (min b2' (seq sat))"
    unfolding apl' aph' using a1lo b2ho by (simp add: update_sat_def Let_def min_def max_def)
  have hosho: "highest_out sat \<le> min b2' (seq sat)" using conjunct2[OF gh] ho_eq by (metis min.mono order_refl)
  have a2'ho': "a2' \<le> min b2' (seq sat)" using conjunct1[OF gh] a2ho hosho by simp
  have mxa1': "max a1' (lowest_tp sat) = a1'"
    by (rule max.absorb1[OF qual_band_bounds(1)[OF apl']])
  have mnb2': "min b2' (seq sat) = b2'"
    by (rule min.absorb1[OF qual_band_bounds(3)[OF aph']])
  show ?thesis unfolding res_eq sat_endpoints_ok_Past_def Sat.sel mxa1' mnb2' using apl' aph' by auto
qed

lemma update_sat_time_step_eok:
  assumes wfobs:  "wf_obs_seq obs"
      and old:    "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sat"
      and eok:    "sat_endpoints_ok Temporal.Past I obs sat"
      and live:   "\<forall>k\<in>{lowest_tp sat + 1 .. lowest_out sat}. (proj v, k) \<in> ooov\<alpha>"
      and seqmax: "ts_frozen proj I obs obs' ooov\<alpha> v sat"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
  shows "sat_endpoints_ok Temporal.Past I obs'
           (if new_output sat (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))
               \<or> new_output sat (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))
            then fst (update_sat Temporal.Past sat (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))
                                                   (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))))
            else sat)"
proof (cases "new_output sat (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))
               \<or> new_output sat (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))")
  case True
  thus ?thesis
    using update_sat_time_eok[OF wfobs old eok obs' notlit tslo tshi] by simp
next
  case False
  hence ncurr: "\<not> new_output sat (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))" by simp
  obtain a1 b1 a2 b2 where
        apl: "qual_band I obs (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)) = Range a1 b1"
    and aph: "qual_band I obs (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)) = Range a2 b2"
    and lo_pl: "lowest_out sat = a1"
    and ho_pl: "highest_out sat = b2"
    using eok by (auto simp: sat_endpoints_ok_Past_def)
  have lo_eq: "lowest_out sat = max a1 (lowest_tp sat)"
    using qual_band_bounds(1)[OF apl] lo_pl by simp
  have ho_eq: "highest_out sat = min b2 (seq sat)"
    using qual_band_bounds(3)[OF aph] ho_pl by simp
  have a2ho: "a2 \<le> highest_out sat"
    using qual_band_le[OF aph] ho_pl by simp
  have Sobs': "wf_obs_seq obs'" unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  have ab2: "a2 \<le> b2" using qual_band_le[OF aph] .
  have a2m: "in_range a2 (qual_band I obs (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using aph ab2 by (simp add: in_range_def)
  have a2q: "tp_qualifies I obs (highest_tp sat) a2" and a2r: "in_range a2 (Ranges.Range (lowest_tp sat) (seq sat))" and a2j: "highest_tp sat \<le> a2"
    using qual_band_in_range[OF wfobs] a2m by auto
  have iah: "tp_qualifies I obs' (highest_tp sat) a2"
    unfolding obs' by (rule approximation_obs_mono[OF wfobs notlit tslo tshi a2q])
  have a2m': "in_range a2 (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using qual_band_in_range[OF Sobs'] iah a2r a2j by auto
  obtain a2' b2' where aph': "qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)) = Range a2' b2'"
    using a2m' by (cases "qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))") (auto simp: in_range_def)  have a2'mem: "in_range a2' (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using aph' qual_band_le[OF aph'] by (simp add: in_range_def)
  have b2'mem: "in_range b2' (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using aph' qual_band_le[OF aph'] by (simp add: in_range_def)
  have a2'lt: "lowest_tp sat \<le> a2'"
    using qual_band_in_range[OF Sobs'] a2'mem by (auto simp: in_range_def)
  have b2'seq: "b2' \<le> seq sat"
    using qual_band_in_range[OF Sobs'] b2'mem by (auto simp: in_range_def)
  have ovc: "overlapping (Ranges.Range a2' b2') (Ranges.Range (lowest_tp sat) (seq sat)) = Ranges.Range a2' b2'"
    using a2'lt b2'seq qual_band_le[OF aph']
    by (simp add: overlapping_def Let_def is_empty_def
                  Min_atLeastAtMost_nat Max_atLeastAtMost_nat)
  have nb: "b2' \<le> highest_out sat"
    using ncurr by (simp add: new_output_def aph' ovc)
  have gh: "a2' \<le> a2 \<and> b2 \<le> b2'"
    by (rule qual_band_obs_insert_mono[OF wfobs notlit tslo tshi aph aph'[unfolded obs']])
  have hob2': "highest_out sat \<le> b2'" using conjunct2[OF gh] ho_eq
    by (metis min.coboundedI1)
  have "sat_endpoints_ok Temporal.Past I obs'
          (fst (update_sat Temporal.Past sat (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))
                                             (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))))"
    by (rule update_sat_time_eok[OF wfobs old eok obs' notlit tslo tshi])
  moreover have rid: "fst (update_sat Temporal.Past sat (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))
                                             (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))) = sat"
  proof -
    from old have loho: "lowest_out sat \<le> highest_out sat" and hoseq: "highest_out sat \<le> seq sat"
      and ltlo: "lowest_tp sat \<le> lowest_out sat"
      by (auto simp: wf_Sat_Past_unfold)
    have a1lt: "a1 \<le> b1" using qual_band_le[OF apl] .
    have a1m: "in_range a1 (qual_band I obs (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
      using apl a1lt by (simp add: in_range_def)
    have a1q: "tp_qualifies I obs (lowest_tp sat) a1" and a1r: "in_range a1 (Ranges.Range (lowest_tp sat) (seq sat))" and a1j: "lowest_tp sat \<le> a1"
      using qual_band_in_range[OF wfobs] a1m by auto
    have ial: "tp_qualifies I obs' (lowest_tp sat) a1"
      unfolding obs' by (rule approximation_obs_mono[OF wfobs notlit tslo tshi a1q])
    have a1m': "in_range a1 (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
      using qual_band_in_range[OF Sobs'] ial a1r a1j by auto
    obtain a1' b1' where apl': "qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)) = Range a1' b1'"
      using a1m' by (cases "qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))") (auto simp: in_range_def)
    have gl: "a1' \<le> a1 \<and> b1 \<le> b1'"
      by (rule qual_band_obs_insert_mono[OF wfobs notlit tslo tshi apl apl'[unfolded obs']])
    have a1lo: "a1' \<le> lowest_out sat" using gl lo_eq by (simp add: max.coboundedI1)
    have nprev: "\<not> new_output sat (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
      using False by simp
    have a1'memP: "in_range a1' (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
      using apl' qual_band_le[OF apl'] by (simp add: in_range_def)
    have b1'memP: "in_range b1' (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
      using apl' qual_band_le[OF apl'] by (simp add: in_range_def)
    have a1'ltP: "lowest_tp sat \<le> a1'"
      using qual_band_in_range[OF Sobs'] a1'memP by (auto simp: in_range_def)
    have b1'seqP: "b1' \<le> seq sat"
      using qual_band_in_range[OF Sobs'] b1'memP by (auto simp: in_range_def)
    have ovcP: "overlapping (Ranges.Range a1' b1') (Ranges.Range (lowest_tp sat) (seq sat)) = Ranges.Range a1' b1'"
      using a1'ltP b1'seqP qual_band_le[OF apl']
      by (simp add: overlapping_def Let_def is_empty_def
                    Min_atLeastAtMost_nat Max_atLeastAtMost_nat)
    have na: "lowest_out sat \<le> a1'"
      using nprev by (simp add: new_output_def apl' ovcP)
    have a1'lo_eq: "a1' = lowest_out sat" using a1lo na by simp
    have e1: "max (min a1' (lowest_out sat)) (lowest_tp sat) = lowest_out sat"
      using a1'lo_eq ltlo by simp
    have e2: "min (max b2' (highest_out sat)) (seq sat) = highest_out sat"
      using nb hoseq by simp
    show ?thesis unfolding apl' aph' using e1 e2
      by (cases sat) (simp add: update_sat_def Let_def)
  qed
  ultimately have "sat_endpoints_ok Temporal.Past I obs' sat" by simp
  thus ?thesis using False by simp
qed

lemma split_active_time_wf:
  assumes wfobs: "wf_obs_seq obs"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and sats0wf: "\<forall>s\<in>set sats0. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s \<and> sat_endpoints_ok Temporal.Past I obs s
                      \<and> (\<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>) \<and> ts_frozen proj I obs obs' ooov\<alpha> v s"
      and keptwf: "\<forall>s\<in>set kept. wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v s"
      and updwf:  "\<forall>s\<in>set upd.  wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v s"
  shows "\<forall>s \<in> set (fst (split_on_opt_time_active Temporal.Past sats0 kept upd acc obs' I))
              \<union> set (fst (snd (split_on_opt_time_active Temporal.Past sats0 kept upd acc obs' I))).
         wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v s"
proof
  fix s
  assume "s \<in> set (fst (split_on_opt_time_active Temporal.Past sats0 kept upd acc obs' I))
              \<union> set (fst (snd (split_on_opt_time_active Temporal.Past sats0 kept upd acc obs' I)))"
  hence "s \<in> (\<lambda>e. if new_output e (qual_band I obs' (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                      \<or> new_output e (qual_band I obs' (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                  then fst (update_sat Temporal.Past e (qual_band I obs' (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                                                      (qual_band I obs' (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))
                  else e) ` set sats0 \<union> set kept \<union> set upd"
    using split_active_set by blast
  thus "wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v s"
  proof (elim UnE)
    assume "s \<in> (\<lambda>e. if new_output e (qual_band I obs' (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                         \<or> new_output e (qual_band I obs' (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                     then fst (update_sat Temporal.Past e (qual_band I obs' (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                                                         (qual_band I obs' (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))
                     else e) ` set sats0"
    then obtain s0 where s0in: "s0 \<in> set sats0"
      and seq: "s = (if new_output s0 (qual_band I obs' (lowest_tp s0) (Ranges.Range (lowest_tp s0) (seq s0)))
                          \<or> new_output s0 (qual_band I obs' (highest_tp s0) (Ranges.Range (lowest_tp s0) (seq s0)))
                      then fst (update_sat Temporal.Past s0 (qual_band I obs' (lowest_tp s0) (Ranges.Range (lowest_tp s0) (seq s0)))
                                                          (qual_band I obs' (highest_tp s0) (Ranges.Range (lowest_tp s0) (seq s0))))
                      else s0)" by auto
    have sw: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s0"
     and se: "sat_endpoints_ok Temporal.Past I obs s0"
     and sl: "\<forall>k\<in>{lowest_tp s0 + 1 .. lowest_out s0}. (proj v, k) \<in> ooov\<alpha>"
     and sm: "ts_frozen proj I obs obs' ooov\<alpha> v s0" using sats0wf s0in by auto
    show "wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v s"
      unfolding seq by (rule update_sat_time_step_wf[OF wfobs sw se sl sm obs' notlit tslo tshi])
  next
    assume "s \<in> set kept" thus ?thesis using keptwf by blast
  next
    assume "s \<in> set upd" thus ?thesis using updwf by blast
  qed
qed

lemma split_active_time_eok:
  assumes wfobs: "wf_obs_seq obs"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and sats0wf: "\<forall>s\<in>set sats0. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s \<and> sat_endpoints_ok Temporal.Past I obs s
                      \<and> (\<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>) \<and> ts_frozen proj I obs obs' ooov\<alpha> v s"
      and kepteok: "\<forall>s\<in>set kept. sat_endpoints_ok Temporal.Past I obs' s"
      and updeok:  "\<forall>s\<in>set upd.  sat_endpoints_ok Temporal.Past I obs' s"
  shows "\<forall>s \<in> set (fst (split_on_opt_time_active Temporal.Past sats0 kept upd acc obs' I))
              \<union> set (fst (snd (split_on_opt_time_active Temporal.Past sats0 kept upd acc obs' I))).
         sat_endpoints_ok Temporal.Past I obs' s"
proof
  fix s
  assume "s \<in> set (fst (split_on_opt_time_active Temporal.Past sats0 kept upd acc obs' I))
              \<union> set (fst (snd (split_on_opt_time_active Temporal.Past sats0 kept upd acc obs' I)))"
  hence "s \<in> (\<lambda>e. if new_output e (qual_band I obs' (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                      \<or> new_output e (qual_band I obs' (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                  then fst (update_sat Temporal.Past e (qual_band I obs' (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                                                      (qual_band I obs' (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))
                  else e) ` set sats0 \<union> set kept \<union> set upd"
    using split_active_set by auto
  thus "sat_endpoints_ok Temporal.Past I obs' s"
  proof (elim UnE)
    assume "s \<in> (\<lambda>e. if new_output e (qual_band I obs' (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                         \<or> new_output e (qual_band I obs' (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                     then fst (update_sat Temporal.Past e (qual_band I obs' (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                                                         (qual_band I obs' (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))
                     else e) ` set sats0"
    then obtain s0 where s0in: "s0 \<in> set sats0"
      and seq: "s = (if new_output s0 (qual_band I obs' (lowest_tp s0) (Ranges.Range (lowest_tp s0) (seq s0)))
                          \<or> new_output s0 (qual_band I obs' (highest_tp s0) (Ranges.Range (lowest_tp s0) (seq s0)))
                      then fst (update_sat Temporal.Past s0 (qual_band I obs' (lowest_tp s0) (Ranges.Range (lowest_tp s0) (seq s0)))
                                                          (qual_band I obs' (highest_tp s0) (Ranges.Range (lowest_tp s0) (seq s0))))
                      else s0)" by auto
    have sw: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s0"
     and se: "sat_endpoints_ok Temporal.Past I obs s0"
     and sl: "\<forall>k\<in>{lowest_tp s0 + 1 .. lowest_out s0}. (proj v, k) \<in> ooov\<alpha>"
     and sm: "ts_frozen proj I obs obs' ooov\<alpha> v s0" using sats0wf s0in by auto
    show "sat_endpoints_ok Temporal.Past I obs' s"
      unfolding seq by (rule update_sat_time_step_eok[OF wfobs sw se sl sm obs' notlit tslo tshi])
  next
    assume "s \<in> set kept" thus ?thesis using kepteok by blast
  next
    assume "s \<in> set upd" thus ?thesis using updeok by blast
  qed
qed

lemma clean_up_sats_drop_dead:
  assumes wfobs: "wf_obs_seq obs"
      and drop:  "enat (fst (approximate_ts tp obs)) + right I < enat (fst (approximate_ts f_tp obs))"
      and jge:   "f_tp \<le> j"
  shows "\<not> tp_qualifies I obs tp j"
proof -
  have m: "enat (fst (approximate_ts f_tp obs)) \<le> enat (fst (approximate_ts j obs))"
    using approximate_ts_mono_wf[OF wfobs jge] by simp
  have lohi: "enat (fst (approximate_ts j obs)) \<le> snd (approximate_ts j obs)"
    by (rule approximate_ts_lo_le_hi[OF wfobs])
  have strict: "enat (fst (approximate_ts tp obs)) + right I < snd (approximate_ts j obs)"
    using drop m lohi by (meson less_le_trans order_trans)
  show ?thesis
  proof
    assume q: "tp_qualifies I obs tp j"
    show False
    proof (cases "j = tp \<and> mem 0 I")
      case True
      have "enat (fst (approximate_ts tp obs)) + right I < enat (fst (approximate_ts tp obs))"
        using drop m True by (metis less_le_trans)
      moreover have "enat (fst (approximate_ts tp obs)) \<le> enat (fst (approximate_ts tp obs)) + right I"
        by (cases "right I") auto
      ultimately show False by simp
    next
      case False
      with q have "snd (approximate_ts j obs) \<le> enat (fst (approximate_ts tp obs)) + right I"
        unfolding tp_qualifies_def by blast
      thus False using strict by simp
    qed
  qed
qed

text \<open>\<^bold>\<open>Run completeness, relative to liveness.\<close>  The stored alpha time-points of a key are its
  live ones, so a run of alpha verdicts above \<open>tp\<close> is visible in \<open>pseq\<close> exactly as far as its
  time-points are live.  Callers supply that liveness for the stretch they need; it comes from the
  closed-pair criterion (TemporalCommon): every chain that an event can still turn into a verdict
  passes through the event, hence is open, hence all its time-points are live.\<close>

lemma wf_Sat_range_reachable:
  "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s \<Longrightarrow> q \<in> {lowest_out s..highest_out s} \<Longrightarrow>
   \<exists>j. (v, q, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s \<and> tp_qualifies I obs j q"
  by (auto simp: wf_Sat_def)

lemma get_pseq_run_complete_live:
  assumes inv: "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> LA k}"
      and dist: "distinct pseq"
      and run: "\<forall>k. tp < k \<and> k \<le> j \<longrightarrow> (proj v, k) \<in> ooov\<alpha>"
      and lv: "\<forall>k. tp < k \<and> k \<le> j \<longrightarrow> LA k"
  shows "j \<le> up (get_pseq Temporal.Past tp pseq)"
proof -
  let ?xs = "filter (\<lambda>i. i > tp) (sort pseq)"
  have "sorted ?xs" by (simp add: sorted_filter)
  moreover have "distinct ?xs" using dist by simp
  moreover have "\<forall>x\<in>set ?xs. tp < x" by auto
  moreover have "\<forall>k. tp < k \<and> k \<le> j \<longrightarrow> k \<in> set ?xs"
    using run lv inv by auto
  ultimately have "j \<le> tp + length (collect_seq Temporal.Past tp ?xs (\<lambda>i y. i + 1 = y) [])"
    by (rule cs_run_complete)
  thus ?thesis by (simp add: get_pseq_def)
qed

lemma get_pseq_run_alpha_live:
  assumes "set pseq = {j. (proj v, j) \<in> ooov\<alpha> \<and> LA j}"
      and "tp < j" and "j \<le> up (get_pseq Temporal.Past tp pseq)"
  shows "(proj v, j) \<in> ooov\<alpha>"
proof -
  have "j \<le> tp + length (collect_seq Temporal.Past tp (filter (\<lambda>i. i > tp) (sort pseq)) (\<lambda>i y. i + 1 = y) [])"
    using assms(3) by (simp add: get_pseq_def)
  from cs_index_mem[OF assms(2) this] have "j \<in> set (filter (\<lambda>i. i > tp) (sort pseq))" .
  then have "j \<in> set pseq" by auto
  with assms(1) show ?thesis by auto
qed

lemma get_pseq_run_mem:
  assumes "tp < j" and "j \<le> up (get_pseq Temporal.Past tp pseq)"
  shows "j \<in> set pseq"
proof -
  have "j \<le> tp + length (collect_seq Temporal.Past tp (filter (\<lambda>i. i > tp) (sort pseq)) (\<lambda>i y. i + 1 = y) [])"
    using assms(2) by (simp add: get_pseq_def)
  from cs_index_mem[OF assms(1) this] show ?thesis by auto
qed

text \<open>The stored run of a key stops right before a time-point that is not stored: one without an
  alpha verdict, or a dead one.\<close>

lemma get_pseq_run_maximal_live:
  assumes inv: "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> LA k}"
      and dist: "distinct pseq"
      and mem: "(proj v, up (get_pseq Temporal.Past tp pseq) + 1) \<in> ooov\<alpha>"
  shows "\<not> LA (up (get_pseq Temporal.Past tp pseq) + 1)"
proof
  let ?R = "up (get_pseq Temporal.Past tp pseq)"
  assume la: "LA (?R + 1)"
  have inR: "\<forall>k. tp < k \<and> k \<le> ?R + 1 \<longrightarrow> (proj v, k) \<in> ooov\<alpha> \<and> LA k"
  proof (intro allI impI, elim conjE)
    fix k assume tk: "tp < k" and kR: "k \<le> ?R + 1"
    show "(proj v, k) \<in> ooov\<alpha> \<and> LA k"
    proof (cases "k \<le> ?R")
      case True
      have "k \<in> set pseq" by (rule get_pseq_run_mem[OF tk True])
      thus ?thesis using inv by blast
    next
      case False
      hence "k = ?R + 1" using kR by simp
      thus ?thesis using mem la by simp
    qed
  qed
  have "?R + 1 \<le> ?R"
    by (rule get_pseq_run_complete_live[where proj=proj and v=v, OF inv dist]) (use inR in blast)+
  thus False by simp
qed

text \<open>A parked witness whose interval is met fires, provided its stored run reaches the qualifying
  time-point.  The reach is the caller's obligation: a pair that qualifies NOW but did not before
  goes through the event, so its chain is live and visible in the stored run.\<close>

lemma active_beta_imp_fires_live:
  assumes cov: "\<And>i'. (v, i', beta_tp s) \<in> SEQ proj ooov\<alpha>' ooov\<beta> \<Longrightarrow> tp_qualifies I obs (beta_tp s) i' \<Longrightarrow>
                      i' \<le> sequence s"
      and act:  "active_beta proj ooov\<alpha>' ooov\<beta> I obs v (beta_tp s)"
      and wfobs: "wf_obs_seq obs"
  shows "\<exists>sat_val ov. compute_sat Temporal.Past (beta_tp s) I obs [beta_tp s ..< Suc (sequence s)] = (Inr sat_val, ov)"
proof -
  let ?b = "beta_tp s"
  from act obtain i' where seqt: "(v, i', ?b) \<in> SEQ proj ooov\<alpha>' ooov\<beta>"
    and inr': "tp_qualifies I obs ?b i'" by (auto simp: active_beta_def)
  from seqt have bi': "?b \<le> i'" by (auto simp: SEQ_def)
  have i'seq: "i' \<le> sequence s" by (rule cov[OF seqt inr'])
  have bseq: "?b \<le> sequence s" using bi' i'seq by simp
  have gp: "get_pseq Temporal.Past ?b [?b ..< Suc (sequence s)] = Range ?b (sequence s)" by (rule get_pseq_upt[OF bseq])
  have "in_range i' (qual_band I obs ?b (get_pseq Temporal.Past ?b [?b ..< Suc (sequence s)]))"
    unfolding gp using qual_band_in_range[OF wfobs] inr' bi' i'seq by (auto simp: in_range_def)
  hence ne: "qual_band I obs ?b (get_pseq Temporal.Past ?b [?b ..< Suc (sequence s)]) \<noteq> Empty"
    by (cases "qual_band I obs ?b (get_pseq Temporal.Past ?b [?b ..< Suc (sequence s)])") (auto simp: in_range_def)
  thus ?thesis by (auto simp: compute_sat_def Let_def)
qed


lemma update_sat_alpha_wf_alive:
  assumes wfobs: "wf_obs_seq obs"
      and old:  "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sat"
      and eok:  "sat_endpoints_ok Temporal.Past I obs sat"
      and inv': "set pseq' = {j. (proj v, j) \<in> ooov\<alpha>' \<and> LA j}"
      and newlive: "\<And>tp q. tp \<le> q \<Longrightarrow> \<not> tp_fails I obs tp q \<Longrightarrow>
                       (\<forall>k\<in>{tp+1..<q+1}. (proj v,k) \<in> ooov\<alpha>') \<Longrightarrow> \<not> (\<forall>k\<in>{tp+1..<q+1}. (proj v,k) \<in> ooov\<alpha>) \<Longrightarrow>
                       \<forall>k. tp < k \<and> k \<le> q \<longrightarrow> LA k"
      and dist': "distinct pseq'"
      and sub:  "ooov\<alpha> \<subseteq> ooov\<alpha>'"
  shows "wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v
           (fst (update_sat Temporal.Past (pseq_fn_sat Temporal.Past sat pseq')
                   (qual_band I obs (lowest_tp sat)
                      (Ranges.Range (lowest_tp sat) (seq (pseq_fn_sat Temporal.Past sat pseq'))))
                   (qual_band I obs (highest_tp sat)
                      (Ranges.Range (lowest_tp sat) (seq (pseq_fn_sat Temporal.Past sat pseq'))))))"
proof -
  let ?lt = "lowest_tp sat" let ?ht = "highest_tp sat"
  from eok obtain a1 b1 a2 b2 where
       apl: "qual_band I obs ?lt (Ranges.Range ?lt (seq sat)) = Ranges.Range a1 b1"
   and aph: "qual_band I obs ?ht (Ranges.Range ?lt (seq sat)) = Ranges.Range a2 b2"
   and lo_pl: "lowest_out sat = a1"
   and ho_pl: "highest_out sat = b2"
    by (auto simp: sat_endpoints_ok_Past_def)
  have lo_eq: "lowest_out sat = max a1 ?lt"
    using qual_band_bounds(1)[OF apl] lo_pl by simp
  have ho_eq: "highest_out sat = min b2 (seq sat)"
    using qual_band_bounds(3)[OF aph] ho_pl by simp
  have a2ho: "a2 \<le> highest_out sat"
    using qual_band_le[OF aph] ho_pl by simp
  define R0 where "R0 \<equiv> up (get_pseq Temporal.Past ?ht pseq')"
  define R where "R \<equiv> max (seq sat) R0"
  have a1lo: "a1 \<le> lowest_out sat" using lo_eq by simp
  have preo: "wf_Sat_pre Temporal.Past proj ooov\<alpha> ooov\<beta> v sat" using old by (rule wf_Sat_imp_pre)
  from preo have P:
      "?lt \<le> ?ht" "lowest_out sat \<le> highest_out sat"
      "?lt \<le> seq sat" "?lt \<le> lowest_out sat" "?ht \<le> highest_out sat" "highest_out sat \<le> seq sat"
      "(v, ?lt) \<in> ooov\<beta>" "(v, ?ht) \<in> ooov\<beta>"
      "\<forall>k\<in>{?ht + 1 .. seq sat}. (proj v, k) \<in> ooov\<alpha>"
    by (auto simp: wf_Sat_pre_Past_unfold)
  have outo: "\<And>q. q \<in> {lowest_out sat .. highest_out sat} \<Longrightarrow>
      (\<exists>j. (v,q,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> ?lt \<le> j \<and> j \<le> ?ht \<and> tp_qualifies I obs j q)"
    using wf_Sat_range_reachable old by blast
  have rso: "region_subsumes proj I obs ooov\<alpha> v sat" using old by (simp add: wf_Sat_def)
  have seqR: "seq sat \<le> R" unfolding R_def by simp
  have extR: "\<And>k. ?ht < k \<Longrightarrow> k \<le> R \<Longrightarrow> (proj v, k) \<in> ooov\<alpha>'"
  proof -
    fix k assume hk: "?ht < k" and kR: "k \<le> R"
    show "(proj v, k) \<in> ooov\<alpha>'"
    proof (cases "k \<le> seq sat")
      case True thus ?thesis using P(9) sub hk by auto
    next
      case False
      hence "k \<le> R0" using kR unfolding R_def by simp
      thus ?thesis unfolding R0_def using get_pseq_run_alpha_live[where proj=proj and v=v, OF inv' hk] by blast
    qed
  qed
  have s'eq: "pseq_fn_sat Temporal.Past sat pseq' = Sat ?lt ?ht R (lowest_out sat) (highest_out sat)"
    by (simp add: pseq_fn_sat_def Let_def R0_def[symmetric] R_def)
  let ?prevB = "qual_band I obs ?lt (Ranges.Range ?lt R)"
  let ?currB = "qual_band I obs ?ht (Ranges.Range ?lt R)"
  from qual_band_extend_up[OF apl seqR] obtain b1' where
    apl': "?prevB = Ranges.Range a1 b1'" by blast
  from qual_band_extend_up[OF aph seqR] obtain b2' where
    aph': "?currB = Ranges.Range a2 b2'" and b2b2': "b2 \<le> b2'" by blast
  have hob2': "highest_out sat \<le> b2'" using ho_eq b2b2' by simp
  have b2'mem: "in_range b2' ?currB" using aph' qual_band_le[OF aph'] by (simp add: in_range_def)
  have b2'q: "tp_qualifies I obs ?ht b2'" and b2'R: "b2' \<le> R"
    using qual_band_in_range[OF wfobs] b2'mem by (auto simp: in_range_def)
  have a2mem: "in_range a2 ?currB" using aph' qual_band_le[OF aph'] by (simp add: in_range_def)
  have a2q: "tp_qualifies I obs ?ht a2" using qual_band_in_range[OF wfobs] a2mem by auto
  note mwf = approximate_ts_mono_wf[OF wfobs]
  let ?res = "Sat ?lt ?ht R (lowest_out sat) b2'"
  have res_eq: "fst (update_sat Temporal.Past (pseq_fn_sat Temporal.Past sat pseq') ?prevB ?currB) = ?res"
  proof -
    have e1: "max (min a1 (lowest_out sat)) ?lt = lowest_out sat"
      using a1lo lo_eq by simp
    have e2: "min (max b2' (highest_out sat)) R = b2'"
      using hob2' b2'R by simp
    show ?thesis by (simp add: update_sat_def Let_def s'eq apl' aph' e1 e2)
  qed
  have bound: "\<And>q tp. ?lt \<le> tp \<Longrightarrow> tp \<le> ?ht \<Longrightarrow> tp \<le> q \<Longrightarrow>
                 tp_qualifies I obs tp q \<Longrightarrow>
                 (\<forall>k\<in>{tp+1..<q+1}. (proj v,k) \<in> ooov\<alpha>') \<Longrightarrow>
                 lowest_out sat \<le> q \<and> q \<le> b2'"
  proof -
    fix q tp assume jlt: "?lt \<le> tp" and jht: "tp \<le> ?ht" and jq: "tp \<le> q"
       and irj: "tp_qualifies I obs tp q"
       and runq: "\<forall>k\<in>{tp+1..<q+1}. (proj v,k) \<in> ooov\<alpha>'"
    have qR: "q \<le> R"
    proof (cases "q \<le> ?ht")
      case True
      thus ?thesis using P(5) P(6) seqR by simp
    next
      case False
      show ?thesis
      proof (cases "\<forall>k\<in>{tp+1..<q+1}. (proj v,k) \<in> ooov\<alpha>")
        case True
        have "q \<le> highest_out sat"
          using rso jlt jht jq irj True unfolding region_subsumes_def by blast
        thus ?thesis using P(6) seqR by simp
      next
        case nold: False
        have lvq: "\<forall>k. ?ht < k \<and> k \<le> q \<longrightarrow> LA k" using newlive[OF jq tp_qualifies_not_fails[OF wfobs irj] runq nold] jht by auto
        have "\<forall>k. ?ht < k \<and> k \<le> q \<longrightarrow> (proj v,k) \<in> ooov\<alpha>'"
        proof (intro allI impI, elim conjE)
          fix k assume hk: "?ht < k" and kq: "k \<le> q"
          have "tp < k" using hk jht by simp
          thus "(proj v,k) \<in> ooov\<alpha>'" using kq runq by auto
        qed
        hence "q \<le> R0" unfolding R0_def by (rule get_pseq_run_complete_live[where proj=proj and v=v, OF inv' dist' _ lvq])
        thus ?thesis unfolding R_def by simp
      qed
    qed
    have qmem: "in_range q (qual_band I obs tp (Ranges.Range ?lt R))"
      using qual_band_in_range[OF wfobs] irj jlt jq qR by (auto simp: in_range_def)
    then obtain atp btp where qtp: "qual_band I obs tp (Ranges.Range ?lt R) = Ranges.Range atp btp"
      by (cases "qual_band I obs tp (Ranges.Range ?lt R)") (auto simp: in_range_def)
    have qbnd: "atp \<le> q" "q \<le> btp" using qmem qtp by (auto simp: in_range_def)
    have qge: "lowest_out sat \<le> q"
    proof -
      have "a1 \<le> atp" using qual_band_min_anchor_mono[OF wfobs jlt apl' qtp] .
      hence "a1 \<le> q" using qbnd(1) by simp
      moreover have "?lt \<le> q" using jlt jq by simp
      ultimately show ?thesis using lo_eq by simp
    qed
    have qle: "q \<le> b2'"
    proof -
      have "btp \<le> b2'" using qual_band_max_anchor_mono[OF wfobs jht qtp aph'] .
      thus ?thesis using qbnd(2) by simp
    qed
    from qge qle show "lowest_out sat \<le> q \<and> q \<le> b2'" by simp
  qed
  have outeq: "{lowest_out ?res .. highest_out ?res} =
      {q. \<exists>j. (v,q,j) \<in> SEQ proj ooov\<alpha>' ooov\<beta> \<and> ?lt \<le> j \<and> j \<le> ?ht \<and> tp_qualifies I obs j q}"
      (is "?L = ?Rt")
  proof (rule set_eqI, rule iffI)
    fix q assume "q \<in> ?L"
    hence ql: "lowest_out sat \<le> q" "q \<le> b2'" by simp_all
    show "q \<in> ?Rt"
    proof (cases "q \<le> highest_out sat")
      case True
      hence "q \<in> {lowest_out sat .. highest_out sat}" using ql(1) by simp
      then obtain j where "(v,q,j) \<in> SEQ proj ooov\<alpha> ooov\<beta>" "?lt \<le> j" "j \<le> ?ht"
        "tp_qualifies I obs j q" using outo by blast
      thus ?thesis using SEQ_mono_alpha[OF sub] by blast
    next
      case False
      hence qgt: "highest_out sat < q" by simp
      have "(v,q,?ht) \<in> SEQ proj ooov\<alpha>' ooov\<beta>"
      proof -
        have "?ht \<le> q" using qgt P(5) by simp
        moreover have "\<forall>k\<in>{?ht+1..<q+1}. (proj v,k) \<in> ooov\<alpha>'"
        proof
          fix k assume "k \<in> {?ht+1..<q+1}"
          hence k: "?ht < k" "k \<le> q" by auto
          show "(proj v,k) \<in> ooov\<alpha>'"
          proof (cases "k \<le> seq sat")
            case True thus ?thesis using P(9) sub k(1) by auto
          next
            case False thus ?thesis using extR k ql(2) b2'R by simp
          qed
        qed
        ultimately show ?thesis using P(8) by (auto simp: SEQ_def)
      qed
      moreover have "tp_qualifies I obs ?ht q"
      proof (cases "b2' = ?ht \<and> mem 0 I")
        case True
        have "?ht \<le> q" using qgt P(5) by simp
        with True ql(2) have "q = ?ht" by simp
        thus ?thesis using True unfolding tp_qualifies_def by blast
      next
        case nd: False
        have up: "snd (approximate_ts q obs) \<le> enat (fst (approximate_ts ?ht obs)) + right I"
        proof -
          have "snd (approximate_ts q obs) \<le> snd (approximate_ts b2' obs)"
            using mwf[of q b2'] ql(2) by auto
          moreover have "snd (approximate_ts b2' obs) \<le> enat (fst (approximate_ts ?ht obs)) + right I"
            using b2'q nd unfolding tp_qualifies_def by auto
          ultimately show ?thesis by (meson order_trans)
        qed
        have low: "left I = 0 \<or> snd (approximate_ts ?ht obs) + enat (left I) \<le> enat (fst (approximate_ts q obs))"
        proof (cases "left I = 0")
          case True thus ?thesis by simp
        next
          case False
          have "snd (approximate_ts ?ht obs) + enat (left I) \<le> enat (fst (approximate_ts a2 obs))"
            using a2q False unfolding tp_qualifies_def by auto
          moreover have "enat (fst (approximate_ts a2 obs)) \<le> enat (fst (approximate_ts q obs))"
            using mwf[of a2 q] a2ho qgt by auto
          ultimately show ?thesis by (meson order_trans)
        qed
        show ?thesis unfolding tp_qualifies_def using low up by simp
      qed
      ultimately show ?thesis using P(1) by auto
    qed
  next
    fix q assume "q \<in> ?Rt"
    then obtain j where sq: "(v,q,j) \<in> SEQ proj ooov\<alpha>' ooov\<beta>" and jl: "?lt \<le> j" and jh: "j \<le> ?ht"
       and ir: "tp_qualifies I obs j q" by blast
    have "j \<le> q" "\<forall>k\<in>{j+1..<q+1}. (proj v,k) \<in> ooov\<alpha>'" using sq by (auto simp: SEQ_def)
    thus "q \<in> ?L" using bound[OF jl jh] ir by auto
  qed
  have rs: "region_subsumes proj I obs ooov\<alpha>' v ?res"
    unfolding region_subsumes_def Sat.sel
  proof (intro allI impI, elim conjE)
    fix tp q assume t1: "?lt \<le> tp" and t2: "tp \<le> ?ht" and t3: "tp \<le> q"
       and ir: "tp_qualifies I obs tp q"
       and run: "\<forall>k\<in>{tp + 1..<q + 1}. (proj v, k) \<in> ooov\<alpha>'"
    show "lowest_out sat \<le> q \<and> q \<le> b2'"
      using bound[OF t1 t2 t3 ir run] by simp
  qed
  have pre': "wf_Sat_pre Temporal.Past proj ooov\<alpha>' ooov\<beta> v ?res"
    unfolding wf_Sat_pre_Past_unfold Sat.sel
  proof (intro conjI)
    show "?lt \<le> ?ht" by (rule P(1))
    show "lowest_out sat \<le> b2'" using P(2) hob2' by simp
    show "?lt \<le> R" using P(3) seqR by simp
    show "?lt \<le> lowest_out sat" by (rule P(4))
    show "?ht \<le> b2'" using P(5) hob2' by simp
    show "b2' \<le> R" by (rule b2'R)
    show "(v, ?lt) \<in> ooov\<beta>" by (rule P(7))
    show "(v, ?ht) \<in> ooov\<beta>" by (rule P(8))
    show "\<forall>k\<in>{?ht + 1 .. R}. (proj v, k) \<in> ooov\<alpha>'" using extR by auto
  qed
  have "wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v ?res"
    using pre' outeq rs by (simp add: wf_Sat_def)
  thus ?thesis using res_eq s'eq by simp
qed

lemma update_sat_alpha_step_wf_alive:
  assumes wfobs: "wf_obs_seq obs"
      and old:  "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sat"
      and eok:  "sat_endpoints_ok Temporal.Past I obs sat"
      and inv': "set pseq' = {j. (proj v, j) \<in> ooov\<alpha>' \<and> LA j}"
      and newlive: "\<And>tp q. tp \<le> q \<Longrightarrow> \<not> tp_fails I obs tp q \<Longrightarrow>
                       (\<forall>k\<in>{tp+1..<q+1}. (proj v,k) \<in> ooov\<alpha>') \<Longrightarrow> \<not> (\<forall>k\<in>{tp+1..<q+1}. (proj v,k) \<in> ooov\<alpha>) \<Longrightarrow>
                       \<forall>k. tp < k \<and> k \<le> q \<longrightarrow> LA k"
      and dist': "distinct pseq'"
      and sub:  "ooov\<alpha> \<subseteq> ooov\<alpha>'"
  shows "wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v
           (let s' = pseq_fn_sat Temporal.Past sat pseq';
                prev = qual_band I obs (lowest_tp s') (Ranges.Range (lowest_tp s') (seq s'));
                curr = qual_band I obs (highest_tp s') (Ranges.Range (lowest_tp s') (seq s'))
            in if new_output s' prev \<or> new_output s' curr
               then fst (update_sat Temporal.Past s' prev curr) else s')"
proof -
  let ?lt = "lowest_tp sat" and ?ht = "highest_tp sat"
  let ?s' = "pseq_fn_sat Temporal.Past sat pseq'"
  from eok obtain a1 b1 a2 b2 where
       apl: "qual_band I obs ?lt (Ranges.Range ?lt (seq sat)) = Ranges.Range a1 b1"
   and aph: "qual_band I obs ?ht (Ranges.Range ?lt (seq sat)) = Ranges.Range a2 b2"
   and lo_pl: "lowest_out sat = a1"
   and ho_pl: "highest_out sat = b2"
    by (auto simp: sat_endpoints_ok_Past_def)
  have lo_eq: "lowest_out sat = max a1 ?lt"
    using qual_band_bounds(1)[OF apl] lo_pl by simp
  have ho_eq: "highest_out sat = min b2 (seq sat)"
    using qual_band_bounds(3)[OF aph] ho_pl by simp
  have a2ho: "a2 \<le> highest_out sat"
    using qual_band_le[OF aph] ho_pl by simp
  define R0 where "R0 \<equiv> up (get_pseq Temporal.Past ?ht pseq')"
  define R where "R \<equiv> max (seq sat) R0"
  have a1lo: "a1 \<le> lowest_out sat" using lo_eq by simp
  have preo: "wf_Sat_pre Temporal.Past proj ooov\<alpha> ooov\<beta> v sat" using old by (rule wf_Sat_imp_pre)
  from preo have P:
      "?lt \<le> ?ht" "?lt \<le> lowest_out sat" "lowest_out sat \<le> highest_out sat" "highest_out sat \<le> seq sat"
      "\<forall>k\<in>{?ht + 1 .. seq sat}. (proj v, k) \<in> ooov\<alpha>"
    by (auto simp: wf_Sat_pre_Past_unfold)
  have seqR: "seq sat \<le> R" unfolding R_def by simp
  have s'eq: "?s' = Sat ?lt ?ht R (lowest_out sat) (highest_out sat)"
    by (simp add: pseq_fn_sat_def Let_def R0_def[symmetric] R_def)
  have sR: "seq ?s' = R" by (simp add: s'eq)
  let ?prevB = "qual_band I obs ?lt (Ranges.Range ?lt R)"
  let ?currB = "qual_band I obs ?ht (Ranges.Range ?lt R)"
  have key': "wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v (fst (update_sat Temporal.Past ?s' ?prevB ?currB))"
    by (rule update_sat_alpha_wf_alive[OF wfobs old eok inv' _ dist' sub, unfolded sR]) (fact newlive)
  from qual_band_extend_up[OF apl seqR] obtain b1' where
    apl': "?prevB = Ranges.Range a1 b1'" by blast
  from qual_band_extend_up[OF aph seqR] obtain b2' where
    aph': "?currB = Ranges.Range a2 b2'" by blast
  have lets: "(let s' = ?s';
                prev = qual_band I obs (lowest_tp s') (Ranges.Range (lowest_tp s') (seq s'));
                curr = qual_band I obs (highest_tp s') (Ranges.Range (lowest_tp s') (seq s'))
            in if new_output s' prev \<or> new_output s' curr
               then fst (update_sat Temporal.Past s' prev curr) else s')
          = (if new_output ?s' ?prevB \<or> new_output ?s' ?currB
             then fst (update_sat Temporal.Past ?s' ?prevB ?currB) else ?s')"
    by (simp add: Let_def s'eq)
  show ?thesis
  proof (cases "new_output ?s' ?prevB \<or> new_output ?s' ?currB")
    case True
    show ?thesis unfolding lets if_P[OF True] by (rule key')
  next
    case False
    hence ncurr: "\<not> new_output ?s' ?currB" by simp
    have a2mem: "in_range a2 ?currB" using aph' qual_band_le[OF aph'] by (simp add: in_range_def)
    have a2lt: "?lt \<le> a2" using qual_band_in_range[OF wfobs] a2mem by (auto simp: in_range_def)
    have b2'mem: "in_range b2' ?currB" using aph' qual_band_le[OF aph'] by (simp add: in_range_def)
    have b2'R: "b2' \<le> R" using qual_band_in_range[OF wfobs] b2'mem by (auto simp: in_range_def)
    have ovc: "overlapping (Ranges.Range a2 b2') (Ranges.Range ?lt R) = Ranges.Range a2 b2'"
      using a2lt b2'R qual_band_le[OF aph']
      by (simp add: overlapping_def Let_def Min_atLeastAtMost_nat Max_atLeastAtMost_nat)
    have nb: "b2' \<le> highest_out sat"
      using ncurr by (simp add: new_output_def s'eq aph' ovc)
    have hoR: "highest_out sat \<le> R" using P(4) seqR by simp
    have res_id: "fst (update_sat Temporal.Past ?s' ?prevB ?currB) = ?s'"
    proof -
      have e1: "max (min a1 (lowest_out sat)) ?lt = lowest_out sat"
        using a1lo lo_eq by simp
      have e2: "min (max b2' (highest_out sat)) R = highest_out sat"
        using nb hoR by simp
      show ?thesis using s'eq apl' aph' e1 e2 by (simp add: update_sat_def Let_def)
    qed
    have wfs': "wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v ?s'"
      using key' by (simp only: res_id)
    show ?thesis unfolding lets using False wfs' by simp
  qed
qed

lemma split_active_alpha_wf_alive:
  assumes wfobs: "wf_obs_seq obs"
      and inv': "set pseq' = {j. (proj v, j) \<in> ooov\<alpha>' \<and> LA j}"
      and dist': "distinct pseq'"
      and sub: "ooov\<alpha> \<subseteq> ooov\<alpha>'"
      and newlive: "\<And>tp q. tp \<le> q \<Longrightarrow> \<not> tp_fails I obs tp q \<Longrightarrow>
                       (\<forall>k\<in>{tp+1..<q+1}. (proj v,k) \<in> ooov\<alpha>') \<Longrightarrow> \<not> (\<forall>k\<in>{tp+1..<q+1}. (proj v,k) \<in> ooov\<alpha>) \<Longrightarrow>
                       \<forall>k. tp < k \<and> k \<le> q \<longrightarrow> LA k"
      and sats0wf: "\<forall>s\<in>set sats0. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s \<and> sat_endpoints_ok Temporal.Past I obs s"
      and keptwf: "\<forall>s\<in>set kept. wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v s"
      and updwf:  "\<forall>s\<in>set upd.  wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v s"
  shows "\<forall>s \<in> set (fst (split_on_opt_time_active Temporal.Past
                          (map (\<lambda>s. pseq_fn_sat Temporal.Past s pseq') sats0) kept upd acc obs I))
              \<union> set (fst (snd (split_on_opt_time_active Temporal.Past
                          (map (\<lambda>s. pseq_fn_sat Temporal.Past s pseq') sats0) kept upd acc obs I))).
         wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v s"
proof
  fix s
  assume "s \<in> set (fst (split_on_opt_time_active Temporal.Past
                          (map (\<lambda>s. pseq_fn_sat Temporal.Past s pseq') sats0) kept upd acc obs I))
              \<union> set (fst (snd (split_on_opt_time_active Temporal.Past
                          (map (\<lambda>s. pseq_fn_sat Temporal.Past s pseq') sats0) kept upd acc obs I)))"
  hence "s \<in> (\<lambda>e. if new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                      \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                  then fst (update_sat Temporal.Past e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                                                      (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))
                  else e) ` set (map (\<lambda>s. pseq_fn_sat Temporal.Past s pseq') sats0) \<union> set kept \<union> set upd"
    using split_active_set by blast
  thus "wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v s"
  proof (elim UnE)
    assume "s \<in> (\<lambda>e. if new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                         \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                     then fst (update_sat Temporal.Past e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                                                         (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))
                     else e) ` set (map (\<lambda>s. pseq_fn_sat Temporal.Past s pseq') sats0)"
    then obtain s0 where s0in: "s0 \<in> set sats0"
      and seq: "s = (\<lambda>e. if new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                             \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                         then fst (update_sat Temporal.Past e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                                                             (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))
                         else e) (pseq_fn_sat Temporal.Past s0 pseq')"
      by auto
    have sw: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s0"
     and se: "sat_endpoints_ok Temporal.Past I obs s0" using sats0wf s0in by auto
    have s_eq: "s = (let s' = pseq_fn_sat Temporal.Past s0 pseq';
                         prev = qual_band I obs (lowest_tp s') (Ranges.Range (lowest_tp s') (seq s'));
                         curr = qual_band I obs (highest_tp s') (Ranges.Range (lowest_tp s') (seq s'))
                     in if new_output s' prev \<or> new_output s' curr
                        then fst (update_sat Temporal.Past s' prev curr) else s')"
      using seq by (simp add: Let_def)
    show "wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v s"
      unfolding s_eq by (rule update_sat_alpha_step_wf_alive[OF wfobs sw se inv' newlive dist' sub])
  next
    assume "s \<in> set kept" thus ?thesis using keptwf by blast
  next
    assume "s \<in> set upd" thus ?thesis using updwf by blast
  qed
qed

lemma update_sat_alpha_eok_alive:
  assumes wfobs: "wf_obs_seq obs"
      and old:  "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sat"
      and eok:  "sat_endpoints_ok Temporal.Past I obs sat"
  shows "sat_endpoints_ok Temporal.Past I obs
           (fst (update_sat Temporal.Past (pseq_fn_sat Temporal.Past sat pseq')
                   (qual_band I obs (lowest_tp sat)
                      (Ranges.Range (lowest_tp sat) (seq (pseq_fn_sat Temporal.Past sat pseq'))))
                   (qual_band I obs (highest_tp sat)
                      (Ranges.Range (lowest_tp sat) (seq (pseq_fn_sat Temporal.Past sat pseq'))))))"
proof -
  let ?lt = "lowest_tp sat" let ?ht = "highest_tp sat"
  from eok obtain a1 b1 a2 b2 where
       apl: "qual_band I obs ?lt (Ranges.Range ?lt (seq sat)) = Ranges.Range a1 b1"
   and aph: "qual_band I obs ?ht (Ranges.Range ?lt (seq sat)) = Ranges.Range a2 b2"
   and lo_pl: "lowest_out sat = a1"
   and ho_pl: "highest_out sat = b2"
    by (auto simp: sat_endpoints_ok_Past_def)
  have lo_eq: "lowest_out sat = max a1 ?lt"
    using qual_band_bounds(1)[OF apl] lo_pl by simp
  have ho_eq: "highest_out sat = min b2 (seq sat)"
    using qual_band_bounds(3)[OF aph] ho_pl by simp
  have a2ho: "a2 \<le> highest_out sat"
    using qual_band_le[OF aph] ho_pl by simp
  define R0 where "R0 \<equiv> up (get_pseq Temporal.Past ?ht pseq')"
  define R where "R \<equiv> max (seq sat) R0"
  have a1lo: "a1 \<le> lowest_out sat" using lo_eq by simp
  have preo: "wf_Sat_pre Temporal.Past proj ooov\<alpha> ooov\<beta> v sat" using old by (rule wf_Sat_imp_pre)
  from preo have P:
      "?lt \<le> ?ht" "?lt \<le> lowest_out sat" "lowest_out sat \<le> highest_out sat" "highest_out sat \<le> seq sat"
      "\<forall>k\<in>{?ht + 1 .. seq sat}. (proj v, k) \<in> ooov\<alpha>"
    by (auto simp: wf_Sat_pre_Past_unfold)
  have seqR: "seq sat \<le> R" unfolding R_def by simp
  have s'eq: "pseq_fn_sat Temporal.Past sat pseq' = Sat ?lt ?ht R (lowest_out sat) (highest_out sat)"
    by (simp add: pseq_fn_sat_def Let_def R0_def[symmetric] R_def)
  let ?prevB = "qual_band I obs ?lt (Ranges.Range ?lt R)"
  let ?currB = "qual_band I obs ?ht (Ranges.Range ?lt R)"
  from qual_band_extend_up[OF apl seqR] obtain b1' where
    apl': "?prevB = Ranges.Range a1 b1'" by blast
  from qual_band_extend_up[OF aph seqR] obtain b2' where
    aph': "?currB = Ranges.Range a2 b2'" and b2b2': "b2 \<le> b2'" by blast
  have hob2': "highest_out sat \<le> b2'" using ho_eq b2b2' by simp
  have b2'mem: "in_range b2' ?currB" using aph' qual_band_le[OF aph'] by (simp add: in_range_def)
  have b2'R: "b2' \<le> R"
    using qual_band_in_range[OF wfobs] b2'mem by (auto simp: in_range_def)
  have res_eq: "fst (update_sat Temporal.Past (pseq_fn_sat Temporal.Past sat pseq') ?prevB ?currB)
                = Sat ?lt ?ht R (lowest_out sat) b2'"
  proof -
    have e1: "max (min a1 (lowest_out sat)) ?lt = lowest_out sat"
      using a1lo lo_eq by simp
    have e2: "min (max b2' (highest_out sat)) R = b2'"
      using hob2' b2'R by simp
    show ?thesis by (simp add: update_sat_def Let_def s'eq apl' aph' e1 e2)
  qed
  have a2le: "a2 \<le> b2'" using a2ho hob2' by simp
  have minb2': "min b2' R = b2'" using b2'R by simp
  show ?thesis
    using res_eq s'eq apl' aph' lo_pl a2le minb2'
    unfolding sat_endpoints_ok_Past_def
    by auto
qed

lemma update_sat_alpha_step_eok_alive:
  assumes wfobs: "wf_obs_seq obs"
      and old:  "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sat"
      and eok:  "sat_endpoints_ok Temporal.Past I obs sat"
  shows "sat_endpoints_ok Temporal.Past I obs
           (let s' = pseq_fn_sat Temporal.Past sat pseq';
                prev = qual_band I obs (lowest_tp s') (Ranges.Range (lowest_tp s') (seq s'));
                curr = qual_band I obs (highest_tp s') (Ranges.Range (lowest_tp s') (seq s'))
            in if new_output s' prev \<or> new_output s' curr
               then fst (update_sat Temporal.Past s' prev curr) else s')"
proof -
  let ?lt = "lowest_tp sat" and ?ht = "highest_tp sat"
  let ?s' = "pseq_fn_sat Temporal.Past sat pseq'"
  note keyeok = update_sat_alpha_eok_alive[OF wfobs old eok, of pseq']
  from eok obtain a1 b1 a2 b2 where
       apl: "qual_band I obs ?lt (Ranges.Range ?lt (seq sat)) = Ranges.Range a1 b1"
   and aph: "qual_band I obs ?ht (Ranges.Range ?lt (seq sat)) = Ranges.Range a2 b2"
   and lo_pl: "lowest_out sat = a1"
   and ho_pl: "highest_out sat = b2"
    by (auto simp: sat_endpoints_ok_Past_def)
  have lo_eq: "lowest_out sat = max a1 ?lt"
    using qual_band_bounds(1)[OF apl] lo_pl by simp
  have ho_eq: "highest_out sat = min b2 (seq sat)"
    using qual_band_bounds(3)[OF aph] ho_pl by simp
  have a2ho: "a2 \<le> highest_out sat"
    using qual_band_le[OF aph] ho_pl by simp
  define R0 where "R0 \<equiv> up (get_pseq Temporal.Past ?ht pseq')"
  define R where "R \<equiv> max (seq sat) R0"
  have a1lo: "a1 \<le> lowest_out sat" using lo_eq by simp
  have preo: "wf_Sat_pre Temporal.Past proj ooov\<alpha> ooov\<beta> v sat" using old by (rule wf_Sat_imp_pre)
  from preo have P:
      "?lt \<le> ?ht" "?lt \<le> lowest_out sat" "lowest_out sat \<le> highest_out sat" "highest_out sat \<le> seq sat"
      "\<forall>k\<in>{?ht + 1 .. seq sat}. (proj v, k) \<in> ooov\<alpha>"
    by (auto simp: wf_Sat_pre_Past_unfold)
  have seqR: "seq sat \<le> R" unfolding R_def by simp
  have s'eq: "?s' = Sat ?lt ?ht R (lowest_out sat) (highest_out sat)"
    by (simp add: pseq_fn_sat_def Let_def R0_def[symmetric] R_def)
  let ?prevB = "qual_band I obs ?lt (Ranges.Range ?lt R)"
  let ?currB = "qual_band I obs ?ht (Ranges.Range ?lt R)"
  from qual_band_extend_up[OF apl seqR] obtain b1' where
    apl': "?prevB = Ranges.Range a1 b1'" by blast
  from qual_band_extend_up[OF aph seqR] obtain b2' where
    aph': "?currB = Ranges.Range a2 b2'" and b2b2': "b2 \<le> b2'" by blast
  have hob2': "highest_out sat \<le> b2'" using ho_eq b2b2' by simp
  have b2'mem: "in_range b2' ?currB" using aph' qual_band_le[OF aph'] by (simp add: in_range_def)
  have b2'R: "b2' \<le> R"
    using qual_band_in_range[OF wfobs] b2'mem by (auto simp: in_range_def)
  have lets: "(let s' = ?s';
                prev = qual_band I obs (lowest_tp s') (Ranges.Range (lowest_tp s') (seq s'));
                curr = qual_band I obs (highest_tp s') (Ranges.Range (lowest_tp s') (seq s'))
            in if new_output s' prev \<or> new_output s' curr
               then fst (update_sat Temporal.Past s' prev curr) else s')
          = (if new_output ?s' ?prevB \<or> new_output ?s' ?currB
             then fst (update_sat Temporal.Past ?s' ?prevB ?currB) else ?s')"
    by (simp add: Let_def s'eq)
  show ?thesis
  proof (cases "new_output ?s' ?prevB \<or> new_output ?s' ?currB")
    case True
    show ?thesis unfolding lets using True keyeok by (simp add: s'eq)
  next
    case False
    hence ncurr: "\<not> new_output ?s' ?currB" by simp
    have a2mem: "in_range a2 ?currB" using aph' qual_band_le[OF aph'] by (simp add: in_range_def)
    have a2lt: "?lt \<le> a2" using qual_band_in_range[OF wfobs] a2mem by (auto simp: in_range_def)
    have ovc: "overlapping (Ranges.Range a2 b2') (Ranges.Range ?lt R) = Ranges.Range a2 b2'"
      using a2lt b2'R qual_band_le[OF aph']
      by (simp add: overlapping_def Let_def Min_atLeastAtMost_nat Max_atLeastAtMost_nat)
    have nb: "b2' \<le> highest_out sat"
      using ncurr by (simp add: new_output_def s'eq aph' ovc)
    have hoeq': "highest_out sat = b2'" using nb hob2' by simp
    have minb2': "min b2' R = b2'" using b2'R by simp
    have "sat_endpoints_ok Temporal.Past I obs ?s'"
      unfolding sat_endpoints_ok_Past_def s'eq Sat.sel
      using apl' aph' lo_pl hoeq' minb2' a2ho by auto
    thus ?thesis unfolding lets using False by simp
  qed
qed









lemma output_gap_from_ordered':
  assumes "\<forall>x\<in>set xs. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x"
      and "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) xs"
      and "\<not> overlap xs Temporal.Past"
      and "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) xs"
  shows "sorted_wrt (\<lambda>x y. Suc (highest_out x) < lowest_out y) xs"
  using assms
proof (induct xs rule: induct_list012)
  case 1 thus ?case by simp
next
  case (2 x) thus ?case by simp
next
  case (3 x y rest)
  have wfx: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x" using "3.prems"(1) by simp
  have wfy: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v y" using "3.prems"(1) by simp
  have nc: "\<not> is_connected Temporal.Past x y" using "3.prems"(3) by simp
  have hoxloy: "highest_out x < lowest_out y" using "3.prems"(4) by simp
  have wfxlo: "lowest_out x \<le> highest_out x" using wfx by (auto simp: wf_Sat_def wf_Sat_pre_def)
  have wfylo: "lowest_out y \<le> highest_out y" using wfy by (auto simp: wf_Sat_def wf_Sat_pre_def)
  have prx: "lowest_tp x \<le> lowest_out x" "highest_out x \<le> seq x" "lowest_tp x \<le> seq x" "lowest_out x \<le> highest_out x"
    using wfx by (auto simp: wf_Sat_def wf_Sat_pre_def)
  have pry: "lowest_tp y \<le> lowest_out y" "highest_out y \<le> seq y" "lowest_tp y \<le> seq y" "lowest_out y \<le> highest_out y"
    using wfy by (auto simp: wf_Sat_def wf_Sat_pre_def)
  have e: "is_connected Temporal.Past x y = (lowest_out x \<le> highest_out y \<and> lowest_out y \<le> highest_out x + 1)"
    by (rule is_connected_eq_output_overlap_pre[OF prx(1) prx(2) prx(3) prx(4) pry(1) pry(2) pry(3) pry(4)])
  have gap2: "Suc (highest_out x) < lowest_out y"
  proof -
    from nc e have nco: "\<not> (lowest_out x \<le> highest_out y \<and> lowest_out y \<le> highest_out x + 1)" by simp
    have loxhoy: "lowest_out x \<le> highest_out y" using wfxlo hoxloy wfylo by linarith
    from nco loxhoy have "\<not> (lowest_out y \<le> highest_out x + 1)" by blast
    thus ?thesis by simp
  qed
  have ih: "sorted_wrt (\<lambda>x y. Suc (highest_out x) < lowest_out y) (y # rest)"
  proof (rule "3.hyps")
    show "\<forall>x\<in>set (y#rest). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x" using "3.prems"(1) by simp
    show "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (y#rest)" using "3.prems"(2) by simp
    show "\<not> overlap (y#rest) Temporal.Past" using "3.prems"(3) by simp
    show "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) (y#rest)" using "3.prems"(4) by simp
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

lemma no_overlap_kept_active':
  assumes wfa:    "\<forall>x\<in>set acts. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x"
      and srt:    "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) acts"
      and nov:    "\<not> overlap acts Temporal.Past"
      and wfobs:  "wf_obs_seq obs"
      and keptwf: "\<forall>x\<in>set (fst (split_on_opt_time_active Temporal.Past
                       (map (\<lambda>s. pseq_fn_sat Temporal.Past s p) acts) [] [] [] obs I)).
                   wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v x"
  shows "\<not> overlap (fst (split_on_opt_time_active Temporal.Past
                     (map (\<lambda>s. pseq_fn_sat Temporal.Past s p) acts) [] [] [] obs I)) Temporal.Past"
proof -
  let ?Q = "\<lambda>e. \<not> (new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                   \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))"
  have keq: "fst (split_on_opt_time_active Temporal.Past
               (map (\<lambda>s. pseq_fn_sat Temporal.Past s p) acts) [] [] [] obs I)
           = filter ?Q (map (\<lambda>s. pseq_fn_sat Temporal.Past s p) acts)"
    by (rule split_active_kept_sublist)
  have ga: "sorted_wrt (\<lambda>a b. highest_out a + 1 < lowest_out b) acts"
    using active_output_gap[OF wfa srt nov wfobs] by simp
  have gm: "sorted_wrt (\<lambda>a b. highest_out a + 1 < lowest_out b) (map (\<lambda>s. pseq_fn_sat Temporal.Past s p) acts)"
    using ga by (simp add: sorted_wrt_map pseq_fn_sat_geom)
  have gf: "sorted_wrt (\<lambda>a b. highest_out a + 1 < lowest_out b)
              (filter ?Q (map (\<lambda>s. pseq_fn_sat Temporal.Past s p) acts))"
    by (rule sorted_wrt_filter[OF gm])
  show ?thesis unfolding keq
    by (rule out_gap_imp_no_overlap[OF keptwf[unfolded keq] gf])
qed


lemma split_active_alpha_eok_alive:
  assumes wfobs: "wf_obs_seq obs"
      and sats0wf: "\<forall>s\<in>set sats0. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s \<and> sat_endpoints_ok Temporal.Past I obs s"
      and kept_eok: "\<forall>s\<in>set kept. sat_endpoints_ok Temporal.Past I obs s"
      and upd_eok:  "\<forall>s\<in>set upd.  sat_endpoints_ok Temporal.Past I obs s"
  shows "\<forall>s \<in> set (fst (split_on_opt_time_active Temporal.Past
                          (map (\<lambda>s. pseq_fn_sat Temporal.Past s pseq') sats0) kept upd acc obs I))
              \<union> set (fst (snd (split_on_opt_time_active Temporal.Past
                          (map (\<lambda>s. pseq_fn_sat Temporal.Past s pseq') sats0) kept upd acc obs I))).
         sat_endpoints_ok Temporal.Past I obs s"
proof
  fix s
  assume "s \<in> set (fst (split_on_opt_time_active Temporal.Past
                          (map (\<lambda>s. pseq_fn_sat Temporal.Past s pseq') sats0) kept upd acc obs I))
              \<union> set (fst (snd (split_on_opt_time_active Temporal.Past
                          (map (\<lambda>s. pseq_fn_sat Temporal.Past s pseq') sats0) kept upd acc obs I)))"
  hence "s \<in> (\<lambda>e. if new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                      \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                  then fst (update_sat Temporal.Past e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                                                      (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))
                  else e) ` set (map (\<lambda>s. pseq_fn_sat Temporal.Past s pseq') sats0) \<union> set kept \<union> set upd"
    using split_active_set by blast
  thus "sat_endpoints_ok Temporal.Past I obs s"
  proof (elim UnE)
    assume "s \<in> (\<lambda>e. if new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                         \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                     then fst (update_sat Temporal.Past e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                                                         (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))
                     else e) ` set (map (\<lambda>s. pseq_fn_sat Temporal.Past s pseq') sats0)"
    then obtain s0 where s0in: "s0 \<in> set sats0"
      and seq: "s = (\<lambda>e. if new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                             \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                         then fst (update_sat Temporal.Past e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                                                             (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))
                         else e) (pseq_fn_sat Temporal.Past s0 pseq')"
      by auto
    have sw: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s0"
     and se: "sat_endpoints_ok Temporal.Past I obs s0" using sats0wf s0in by auto
    have s_eq: "s = (let s' = pseq_fn_sat Temporal.Past s0 pseq';
                         prev = qual_band I obs (lowest_tp s') (Ranges.Range (lowest_tp s') (seq s'));
                         curr = qual_band I obs (highest_tp s') (Ranges.Range (lowest_tp s') (seq s'))
                     in if new_output s' prev \<or> new_output s' curr
                        then fst (update_sat Temporal.Past s' prev curr) else s')"
      using seq by (simp add: Let_def)
    show "sat_endpoints_ok Temporal.Past I obs s"
      unfolding s_eq by (rule update_sat_alpha_step_eok_alive[OF wfobs sw se])
  next
    assume "s \<in> set kept" thus ?thesis using kept_eok by blast
  next
    assume "s \<in> set upd" thus ?thesis using upd_eok by blast
  qed
qed



text \<open>A fresh witness \<open>i\<close> can only start chains through itself, so every qualifying alpha run from
  it is an open pair; the caller supplies that its time-points are live (\<open>reach\<close>).\<close>

lemma compute_sat_Inr_wf_Sat_core:
  assumes cs:   "compute_sat Temporal.Past i I obs pseq = (Inr lone, ov)"
      and wfobs: "wf_obs_seq obs"
      and alpha: "\<And>k. i < k \<Longrightarrow> k \<le> up (get_pseq Temporal.Past i pseq) \<Longrightarrow> (proj v, k) \<in> ooov\<alpha>"
      and complete: "\<And>q. i \<le> q \<Longrightarrow> tp_qualifies I obs i q \<Longrightarrow> (\<forall>k\<in>{i+1..q}. (proj v, k) \<in> ooov\<alpha>) \<Longrightarrow>
                         q \<le> up (get_pseq Temporal.Past i pseq)"
  shows "wf_Sat Temporal.Past proj I obs ooov\<alpha> (insert (v,i) ooov\<beta>) v lone"
proof -
  let ?S  = "up (get_pseq Temporal.Past i pseq)"
  from compute_sat_Inr_shape[OF cs]
  have lone_eq: "lone = Sat i i ?S (low ov) (up ov)"
   and ov_eq:   "ov = qual_band I obs i (get_pseq Temporal.Past i pseq)"
   and lohi:    "low ov \<le> up ov" by auto
  have iS: "i \<le> ?S" by (rule up_get_pseq_Past_ge)
  have gp: "get_pseq Temporal.Past i pseq = Range i ?S" by (simp add: get_pseq_def)
  have ne: "ov \<noteq> Empty" using cs by (auto simp: compute_sat_def Let_def split: if_splits)
  obtain lo hi where ov_R: "ov = Range lo hi" using ne by (cases ov) auto
  have low_ov: "low ov = lo" and up_ov: "up ov = hi" using ov_R by simp_all
  have memiff: "\<And>q. in_range q ov \<longleftrightarrow> (i \<le> q \<and> q \<le> ?S \<and> tp_qualifies I obs i q)"
    by (metis Ranges.simps(5) gp in_range_def ov_eq qual_band_in_range wfobs)
  have lo_mem: "in_range lo ov" and hi_mem: "in_range hi ov"
    using ov_R lohi low_ov up_ov by (simp_all add: in_range_def)
  have ilo: "i \<le> low ov" using memiff[of lo] lo_mem low_ov by simp
  have ihi: "i \<le> up ov" using ilo lohi by simp
  have hiS: "up ov \<le> ?S" using memiff[of hi] hi_mem up_ov by simp
  have ext: "\<forall>k\<in>{i+1..?S}. (proj v, k) \<in> ooov\<alpha>" using alpha by auto
  have pre: "wf_Sat_pre Temporal.Past proj ooov\<alpha> (insert (v,i) ooov\<beta>) v lone"
    unfolding lone_eq wf_Sat_pre_Past_unfold Sat.sel
    using iS lohi ilo ihi hiS ext by auto
  have out: "{lowest_out lone .. highest_out lone} =
      {q. \<exists>j. (v,q,j) \<in> SEQ proj ooov\<alpha> (insert (v,i) ooov\<beta>) \<and> lowest_tp lone \<le> j \<and> j \<le> highest_tp lone
              \<and> tp_qualifies I obs j q}"
  proof (rule set_eqI)
    fix q
    have sl: "lowest_out lone = low ov" "highest_out lone = up ov"
             "lowest_tp lone = i" "highest_tp lone = i" by (simp_all add: lone_eq)
    show "(q \<in> {lowest_out lone .. highest_out lone})
        = (q \<in> {q. \<exists>j. (v,q,j) \<in> SEQ proj ooov\<alpha> (insert (v,i) ooov\<beta>) \<and> lowest_tp lone \<le> j \<and> j \<le> highest_tp lone
                       \<and> tp_qualifies I obs j q})"
    proof
      assume "q \<in> {lowest_out lone .. highest_out lone}"
      hence "in_range q ov" using sl low_ov up_ov ov_R by (simp add: in_range_def)
      hence iq: "i \<le> q" and qS: "q \<le> ?S" and tq: "tp_qualifies I obs i q" using memiff by auto
      have "(v,q,i) \<in> SEQ proj ooov\<alpha> (insert (v,i) ooov\<beta>)"
        using iq qS alpha by (auto simp: SEQ_def)
      thus "q \<in> {q. \<exists>j. (v,q,j) \<in> SEQ proj ooov\<alpha> (insert (v,i) ooov\<beta>) \<and> lowest_tp lone \<le> j \<and> j \<le> highest_tp lone
                       \<and> tp_qualifies I obs j q}" using sl tq by auto
    next
      assume "q \<in> {q. \<exists>j. (v,q,j) \<in> SEQ proj ooov\<alpha> (insert (v,i) ooov\<beta>) \<and> lowest_tp lone \<le> j \<and> j \<le> highest_tp lone
                       \<and> tp_qualifies I obs j q}"
      then obtain j where seq: "(v,q,j) \<in> SEQ proj ooov\<alpha> (insert (v,i) ooov\<beta>)"
        and ji: "j = i" and tq: "tp_qualifies I obs i q" using sl by auto
      from seq ji have iq: "i \<le> q" and run: "\<forall>k\<in>{i+1..q}. (proj v, k) \<in> ooov\<alpha>"
        by (auto simp: SEQ_def)
      have qS: "q \<le> ?S" using iq tq run by (rule complete)
      have "in_range q ov" using memiff iq qS tq by auto
      thus "q \<in> {lowest_out lone .. highest_out lone}" using sl ov_R low_ov up_ov by (simp add: in_range_def)
    qed
  qed
  have rs: "region_subsumes proj I obs ooov\<alpha> v lone"
    unfolding region_subsumes_def lone_eq Sat.sel
  proof (intro allI impI, elim conjE)
    fix tp q
    assume tlo: "i \<le> tp" and thi: "tp \<le> i" and tq: "tp \<le> q"
       and ir: "tp_qualifies I obs tp q"
       and run: "\<forall>k\<in>{tp+1..<q+1}. (proj v, k) \<in> ooov\<alpha>"
    have tpi: "tp = i" using tlo thi by simp
    have iq: "i \<le> q" using tq tpi by simp
    have run': "\<forall>k\<in>{i+1..q}. (proj v, k) \<in> ooov\<alpha>" using run tpi by auto
    have qS: "q \<le> ?S" using iq ir[unfolded tpi] run' by (rule complete)
    have "in_range q ov" using memiff iq qS ir tpi by auto
    thus "low ov \<le> q \<and> q \<le> up ov" using ov_R low_ov up_ov by (simp add: in_range_def)
  qed
  show ?thesis using pre out rs by (rule wf_Sat_pre_imp_wf)
qed

lemma compute_sat_Inr_wf_Sat_alive:
  assumes cs:   "compute_sat Temporal.Past i I obs pseq = (Inr lone, ov)"
      and wfobs: "wf_obs_seq obs"
      and inv:  "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> LA k}"
      and dist: "distinct pseq"
      and reach: "\<And>q. i \<le> q \<Longrightarrow> tp_qualifies I obs i q \<Longrightarrow> \<forall>k. i < k \<and> k \<le> q \<longrightarrow> (proj v, k) \<in> ooov\<alpha> \<Longrightarrow>
                     \<forall>k. i < k \<and> k \<le> q \<longrightarrow> LA k"
  shows "wf_Sat Temporal.Past proj I obs ooov\<alpha> (insert (v,i) ooov\<beta>) v lone"
proof (rule compute_sat_Inr_wf_Sat_core[OF cs wfobs])
  show "\<And>k. i < k \<Longrightarrow> k \<le> up (get_pseq Temporal.Past i pseq) \<Longrightarrow> (proj v, k) \<in> ooov\<alpha>"
    using inv by (rule get_pseq_run_alpha_live)
  fix q assume iq: "i \<le> q" and tq: "tp_qualifies I obs i q" and run: "\<forall>k\<in>{i+1..q}. (proj v, k) \<in> ooov\<alpha>"
  have run': "\<forall>k. i < k \<and> k \<le> q \<longrightarrow> (proj v, k) \<in> ooov\<alpha>" using run by auto
  show "q \<le> up (get_pseq Temporal.Past i pseq)"
    by (rule get_pseq_run_complete_live[where proj=proj and v=v, OF inv dist run' reach[OF iq tq run']])
qed

text \<open>The same for a parked witness re-checked against its stored run \<open>[b ..< Suc S]\<close>: the run
  must carry alpha verdicts and reach every qualifying time-point.\<close>

lemma compute_sat_Inr_wf_Sat_upt:
  assumes cs:   "compute_sat Temporal.Past b I obs [b ..< Suc S] = (Inr lone, ov)"
      and wfobs: "wf_obs_seq obs"
      and bS:   "b \<le> S"
      and run:  "\<forall>k\<in>{b+1..S}. (proj v, k) \<in> ooov\<alpha>"
      and cmpl: "\<And>q. b \<le> q \<Longrightarrow> tp_qualifies I obs b q \<Longrightarrow> (\<forall>k\<in>{b+1..q}. (proj v, k) \<in> ooov\<alpha>) \<Longrightarrow> q \<le> S"
      and mem:  "(v, b) \<in> ooov\<beta>"
  shows "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v lone"
proof -
  have up: "up (get_pseq Temporal.Past b [b ..< Suc S]) = S" by (simp add: get_pseq_upt[OF bS] del: upt_Suc)
  have "wf_Sat Temporal.Past proj I obs ooov\<alpha> (insert (v,b) ooov\<beta>) v lone"
    by (rule compute_sat_Inr_wf_Sat_core[OF cs wfobs]) (use run cmpl in \<open>auto simp: up simp del: upt_Suc\<close>)
  moreover have "insert (v, b) ooov\<beta> = ooov\<beta>" using mem by blast
  ultimately show ?thesis by simp
qed

lemma compute_sat_Inl_upt_no_out:
  assumes cs:   "compute_sat Temporal.Past b I obs [b ..< Suc S] = (Inl sq, ov)"
      and wfobs: "wf_obs_seq obs"
      and bS:   "b \<le> S"
      and cmpl: "\<And>q. b \<le> q \<Longrightarrow> tp_qualifies I obs b q \<Longrightarrow> (\<forall>k\<in>{b+1..q}. (proj v, k) \<in> ooov\<alpha>) \<Longrightarrow> q \<le> S"
  shows "\<not> (\<exists>q. (v,q,b) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs b q)"
proof
  assume "\<exists>q. (v,q,b) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs b q"
  then obtain q where sq: "(v,q,b) \<in> SEQ proj ooov\<alpha> ooov\<beta>" and tq: "tp_qualifies I obs b q" by blast
  from sq have bq: "b \<le> q" and run: "\<forall>k\<in>{b+1..q}. (proj v, k) \<in> ooov\<alpha>" by (auto simp: SEQ_def)
  have qS: "q \<le> S" by (rule cmpl[OF bq tq run])
  have gp: "get_pseq Temporal.Past b [b ..< Suc S] = Range b S" by (rule get_pseq_upt[OF bS])
  have ov_emp: "qual_band I obs b (get_pseq Temporal.Past b [b ..< Suc S]) = Empty"
    using cs by (auto simp: compute_sat_def Let_def split: if_splits)
  have "in_range q (qual_band I obs b (get_pseq Temporal.Past b [b ..< Suc S]))"
    using qual_band_in_range[OF wfobs] unfolding gp using bq qS tq by (auto simp: in_range_def)
  thus False using ov_emp by (simp add: in_range_def)
qed

lemma compute_sat_Inr_wf_Sat_mem_alive:
  assumes cs:   "compute_sat Temporal.Past i I obs pseq = (Inr lone, ov)"
      and wfobs: "wf_obs_seq obs"
      and inv:  "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> LA k}"
      and dist: "distinct pseq"
      and reach: "\<And>q. i \<le> q \<Longrightarrow> tp_qualifies I obs i q \<Longrightarrow> \<forall>k. i < k \<and> k \<le> q \<longrightarrow> (proj v, k) \<in> ooov\<alpha> \<Longrightarrow>
                     \<forall>k. i < k \<and> k \<le> q \<longrightarrow> LA k"
      and mem:  "(v, i) \<in> ooov\<beta>"
  shows "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v lone"
proof -
  have e: "insert (v, i) ooov\<beta> = ooov\<beta>" using mem by blast
  have "wf_Sat Temporal.Past proj I obs ooov\<alpha> (insert (v, i) ooov\<beta>) v lone"
    using cs wfobs inv dist reach by (rule compute_sat_Inr_wf_Sat_alive)
  thus ?thesis using e by simp
qed

lemma compute_sat_Inl_no_out_alive:
  assumes cs:   "compute_sat Temporal.Past i I obs pseq = (Inl sq, ov)"
      and wfobs: "wf_obs_seq obs"
      and inv:  "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> LA k}"
      and dist: "distinct pseq"
      and reach: "\<And>q. i \<le> q \<Longrightarrow> tp_qualifies I obs i q \<Longrightarrow> \<forall>k. i < k \<and> k \<le> q \<longrightarrow> (proj v, k) \<in> ooov\<alpha> \<Longrightarrow>
                     \<forall>k. i < k \<and> k \<le> q \<longrightarrow> LA k"
  shows "\<not> (\<exists>k. (v,k,i) \<in> SEQ proj ooov\<alpha> (insert (v,i) ooov\<beta>) \<and> tp_qualifies I obs i k)"
proof
  let ?S = "up (get_pseq Temporal.Past i pseq)"
  assume "\<exists>k. (v,k,i) \<in> SEQ proj ooov\<alpha> (insert (v,i) ooov\<beta>) \<and> tp_qualifies I obs i k"
  then obtain k where seqk: "(v,k,i) \<in> SEQ proj ooov\<alpha> (insert (v,i) ooov\<beta>)"
    and tqk: "tp_qualifies I obs i k" by blast
  from seqk have ik: "i \<le> k" and run: "\<forall>m\<in>{i+1..<k+1}. (proj v,m) \<in> ooov\<alpha>"
    by (auto simp: SEQ_def)
  have kS: "k \<le> ?S"
  proof -
    have run': "\<forall>m. i < m \<and> m \<le> k \<longrightarrow> (proj v,m) \<in> ooov\<alpha>" using run by auto
    thus "k \<le> ?S" by (rule get_pseq_run_complete_live[where proj=proj and v=v, OF inv dist _ reach[OF ik tqk run']])
  qed
  have gp: "get_pseq Temporal.Past i pseq = Range i ?S" by (simp add: get_pseq_def)
  have ov_emp: "qual_band I obs i (get_pseq Temporal.Past i pseq) = Empty"
    using cs by (auto simp: compute_sat_def Let_def split: if_splits)
  have "in_range k (qual_band I obs i (get_pseq Temporal.Past i pseq))"
    by (metis Ranges.simps(5) gp ik in_range_def kS qual_band_in_range tqk wfobs)
  thus False using ov_emp by (simp add: in_range_def)
qed

text \<open>A stored run \<open>[b ..< Suc S]\<close> of a parked witness is sound and reaches every time-point the
  witness can still qualify for.\<close>

definition run_bound :: "('a list \<Rightarrow> 'b list) \<Rightarrow> \<I> \<Rightarrow> obs_seq \<Rightarrow> ('b list \<times> tp) set \<Rightarrow> 'a list \<Rightarrow> tp \<Rightarrow> tp \<Rightarrow> bool" where
  "run_bound proj I obs ooov\<alpha> v b S \<longleftrightarrow> b \<le> S \<and> (\<forall>k\<in>{b+1..S}. (proj v, k) \<in> ooov\<alpha>) \<and>
     (\<forall>q. b \<le> q \<longrightarrow> tp_qualifies I obs b q \<longrightarrow> (\<forall>k\<in>{b+1..q}. (proj v, k) \<in> ooov\<alpha>) \<longrightarrow> q \<le> S)"

lemma split_passive_new_wf_upt:
  assumes wfobs: "wf_obs_seq obs"
  shows "(\<forall>s\<in>set xs. (v, beta_tp s) \<in> ooov\<beta> \<and> run_bound proj I obs ooov\<alpha> v (beta_tp s) (sequence s)) \<Longrightarrow>
         (\<forall>s\<in>set new. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s) \<Longrightarrow>
         (\<forall>s \<in> set (fst (snd (split_on_opt_time_passive Temporal.Past xs old new acc obs I))).
            wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s)"
proof (induction xs arbitrary: old new acc)
  case Nil thus ?case by simp
next
  case (Cons s xs)
  from Cons.prems(1) have beta\<beta>: "(v, beta_tp s) \<in> ooov\<beta>"
    and rb: "run_bound proj I obs ooov\<alpha> v (beta_tp s) (sequence s)" by auto
  from Cons.prems(1) have restinv: "\<forall>s'\<in>set xs. (v, beta_tp s') \<in> ooov\<beta>
            \<and> run_bound proj I obs ooov\<alpha> v (beta_tp s') (sequence s')" by auto
  from rb have bS: "beta_tp s \<le> sequence s"
    and run: "\<forall>k\<in>{beta_tp s+1..sequence s}. (proj v, k) \<in> ooov\<alpha>"
    and cmpl: "\<And>q. beta_tp s \<le> q \<Longrightarrow> tp_qualifies I obs (beta_tp s) q \<Longrightarrow>
                 (\<forall>k\<in>{beta_tp s+1..q}. (proj v, k) \<in> ooov\<alpha>) \<Longrightarrow> q \<le> sequence s"
    by (auto simp: run_bound_def)
  obtain seq_sat out where cs: "compute_sat Temporal.Past (beta_tp s) I obs [beta_tp s ..< Suc (sequence s)] = (seq_sat, out)"
    by (cases "compute_sat Temporal.Past (beta_tp s) I obs [beta_tp s ..< Suc (sequence s)]") auto
  show ?case
  proof (cases seq_sat)
    case (Inr sat_val)
    have wfval: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sat_val"
      by (rule compute_sat_Inr_wf_Sat_upt[where proj=proj and v=v, OF cs[unfolded Inr] wfobs bS run cmpl beta\<beta>])
    have new': "\<forall>s\<in>set (sat_val # new). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s"
      using wfval Cons.prems(2) by auto
    show ?thesis using Cons.IH[OF restinv new'] cs Inr by (simp add: Let_def del: upt_Suc)
  next
    case (Inl seq_val)
    show ?thesis using Cons.IH[OF restinv Cons.prems(2)] cs Inl by (simp add: Let_def del: upt_Suc)
  qed
qed

lemma pseq_fn_seq_run_alive:
  assumes inv': "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>' \<and> LA k}"
      and sub: "ooov\<alpha> \<subseteq> ooov\<alpha>'"
      and s0run: "\<forall>k\<in>{beta_tp s0 + 1 .. sequence s0}. (proj v, k) \<in> ooov\<alpha>"
  shows "\<forall>k\<in>{beta_tp (pseq_fn_seq Temporal.Past s0 pseq') + 1 .. sequence (pseq_fn_seq Temporal.Past s0 pseq')}.
           (proj v, k) \<in> ooov\<alpha>'"
proof -
  let ?b = "beta_tp s0"
  let ?R = "up (get_pseq Temporal.Past ?b pseq')"
  have seq_eq: "pseq_fn_seq Temporal.Past s0 pseq' = Seq ?b (max (sequence s0) ?R)"
    by (simp add: pseq_fn_seq_def Let_def)
  show ?thesis
    unfolding seq_eq Seq.sel
  proof (intro ballI)
    fix k assume k: "k \<in> {?b + 1 .. max (sequence s0) ?R}"
    hence kb: "?b < k" and kmax: "k \<le> max (sequence s0) ?R" by auto
    show "(proj v, k) \<in> ooov\<alpha>'"
    proof (cases "k \<le> sequence s0")
      case True
      hence "k \<in> {?b + 1 .. sequence s0}" using kb by auto
      thus ?thesis using s0run sub by blast
    next
      case False
      hence kR: "k \<le> ?R" using kmax by simp
      show ?thesis by (rule get_pseq_run_alpha_live[where proj=proj and v=v, OF inv' kb kR])
    qed
  qed
qed

lemma fires_imp_active_alive:
  assumes inv':  "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>' \<and> LA k}"
      and bj:    "(v, beta_tp s) \<in> ooov\<beta>"
      and seqr:  "sequence s = up (get_pseq Temporal.Past (beta_tp s) pseq')"
      and cs:    "compute_sat Temporal.Past (beta_tp s) I obs' [beta_tp s ..< Suc (sequence s)] = (Inr sat_val, ov)"
  shows "active_beta proj ooov\<alpha>' ooov\<beta> I obs' v (beta_tp s)"
proof -
  let ?b = "beta_tp s"
  have bseq: "?b \<le> sequence s" using seqr up_get_pseq_Past_ge[of ?b pseq'] by simp
  have gp: "get_pseq Temporal.Past ?b [?b ..< Suc (sequence s)] = Range ?b (sequence s)" by (rule get_pseq_upt[OF bseq])
  have ne: "qual_band I obs' ?b (get_pseq Temporal.Past ?b [?b ..< Suc (sequence s)]) \<noteq> Empty"
    using cs by (auto simp: compute_sat_def Let_def split: if_splits)
  then obtain lo hi where qb: "qual_band I obs' ?b (Ranges.Range ?b (sequence s)) = Ranges.Range lo hi"
    unfolding gp by (cases "qual_band I obs' ?b (Ranges.Range ?b (sequence s))") auto
  let ?Q = "{i \<in> {?b..sequence s}. tp_qualifies I obs' ?b i}"
  have fin: "finite ?Q" by auto
  have Qne: "?Q \<noteq> {}" and lo_eq: "lo = Min ?Q"
    using qb by (auto simp: qual_band_def Let_def split: if_splits)
  have loQ: "lo \<in> ?Q" using lo_eq Min_in[OF fin Qne] by simp
  hence blo: "?b \<le> lo" "lo \<le> sequence s" and tq: "tp_qualifies I obs' ?b lo" by auto
  have run: "\<forall>m\<in>{?b+1..<lo+1}. (proj v, m) \<in> ooov\<alpha>'"
  proof
    fix m assume "m \<in> {?b+1..<lo+1}"
    hence m: "?b < m" "m \<le> lo" by auto
    have "m \<le> up (get_pseq Temporal.Past ?b pseq')" using m(2) blo(2) seqr by simp
    thus "(proj v, m) \<in> ooov\<alpha>'" using get_pseq_run_alpha_live[where proj=proj and v=v, OF inv'] m(1) by blast
  qed
  have "(v, lo, ?b) \<in> SEQ proj ooov\<alpha>' ooov\<beta>"
    unfolding SEQ_def using blo(1) bj run by auto
  thus ?thesis using tq by (auto simp: active_beta_def)
qed

lemma fires_imp_active_upt:
  assumes bj:  "(v, b) \<in> ooov\<beta>"
      and bS:  "b \<le> S"
      and run: "\<forall>k\<in>{b+1..S}. (proj v, k) \<in> ooov\<alpha>"
      and cs:  "compute_sat Temporal.Past b I obs [b ..< Suc S] = (Inr sat_val, ov)"
  shows "active_beta proj ooov\<alpha> ooov\<beta> I obs v b"
proof -
  have gp: "get_pseq Temporal.Past b [b ..< Suc S] = Range b S" by (rule get_pseq_upt[OF bS])
  have ne: "qual_band I obs b (get_pseq Temporal.Past b [b ..< Suc S]) \<noteq> Empty"
    using cs by (auto simp: compute_sat_def Let_def split: if_splits)
  then obtain lo hi where qb: "qual_band I obs b (Ranges.Range b S) = Ranges.Range lo hi"
    unfolding gp by (cases "qual_band I obs b (Ranges.Range b S)") auto
  let ?Q = "{i \<in> {b..S}. tp_qualifies I obs b i}"
  have fin: "finite ?Q" by auto
  have Qne: "?Q \<noteq> {}" and lo_eq: "lo = Min ?Q"
    using qb by (auto simp: qual_band_def Let_def split: if_splits)
  have loQ: "lo \<in> ?Q" using lo_eq Min_in[OF fin Qne] by simp
  hence blo: "b \<le> lo" "lo \<le> S" and tq: "tp_qualifies I obs b lo" by auto
  have "(v, lo, b) \<in> SEQ proj ooov\<alpha> ooov\<beta>"
    unfolding SEQ_def using blo bj run by auto
  thus ?thesis using tq by (auto simp: active_beta_def)
qed




text \<open>The guarded reading of the record invariant at \<open>Temporal.Past\<close>: filtering the
  beta-verdicts by liveness is the same as guarding the classification premise.  This is the
  shape the range development's proofs speak, so they can keep speaking it.\<close>

lemma wf_Sats_Past_iff_guarded:
  "wf_Sats Temporal.Past L proj I obs ooov\<alpha> ooov\<beta> v sats \<longleftrightarrow>
  (\<forall>s \<in> set (active sats). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s) \<and>
  sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (active sats) \<and>
  \<not> overlap (active sats) Temporal.Past \<and>
  (\<forall>s \<in> set (active sats). sat_endpoints_ok Temporal.Past I obs s) \<and>
  (\<forall>s \<in> set (parked sats). \<forall>k \<in> {beta_tp s + 1 .. sequence s}. (proj v, k) \<in> ooov\<alpha>) \<and>
  (\<forall>s \<in> set (parked sats). (v, beta_tp s) \<in> ooov\<beta>) \<and>
  (\<forall>i j. (v, i, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<longrightarrow> L j \<longrightarrow>
    (if \<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j i'
     then \<exists>s \<in> set (active sats). j \<in> {lowest_tp s..highest_tp s}
     else \<exists>s \<in> set (parked sats). beta_tp s = j)) \<and>
  (\<forall>s \<in> set (active sats). \<forall>k \<in> {lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>) \<and>
  (\<forall>s \<in> set (active sats). alive_act L s) \<and>
  (\<forall>s \<in> set (parked sats). alive_park L s)"
proof -
  have cls: "(\<forall>i j. (v, i, j) \<in> SEQ proj ooov\<alpha> (live_verdicts L ooov\<beta>) \<longrightarrow>
    (if \<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> (live_verdicts L ooov\<beta>) \<and> tp_qualifies I obs j i'
     then \<exists>s \<in> set (active sats). j \<in> {lowest_tp s..highest_tp s}
     else \<exists>s \<in> set (parked sats). beta_tp s = j)) =
   (\<forall>i j. (v, i, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<longrightarrow> L j \<longrightarrow>
    (if \<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j i'
     then \<exists>s \<in> set (active sats). j \<in> {lowest_tp s..highest_tp s}
     else \<exists>s \<in> set (parked sats). beta_tp s = j))" (is "?Lc = ?Gc")
  proof
    assume Lc: ?Lc
    show ?Gc
    proof (intro allI impI)
      fix i j
      assume S: "(v, i, j) \<in> SEQ proj ooov\<alpha> ooov\<beta>" and lv: "L j"
      have S': "(v, i, j) \<in> SEQ proj ooov\<alpha> (live_verdicts L ooov\<beta>)"
        using S lv by (auto simp: SEQ_def live_verdicts_def)
      have br: "(\<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> (live_verdicts L ooov\<beta>) \<and> tp_qualifies I obs j i')
              = (\<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j i')"
        using lv by (auto simp: SEQ_def live_verdicts_def)
      from Lc S' show "if \<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j i'
         then \<exists>s \<in> set (active sats). j \<in> {lowest_tp s..highest_tp s}
         else \<exists>s \<in> set (parked sats). beta_tp s = j"
        unfolding br[symmetric] by blast
    qed
  next
    assume Gc: ?Gc
    show ?Lc
    proof (intro allI impI)
      fix i j
      assume S': "(v, i, j) \<in> SEQ proj ooov\<alpha> (live_verdicts L ooov\<beta>)"
      have lv: "L j" by (rule SEQ_live_anchor[OF S'])
      have S: "(v, i, j) \<in> SEQ proj ooov\<alpha> ooov\<beta>" using S' by (auto simp: SEQ_def live_verdicts_def)
      have br: "(\<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> (live_verdicts L ooov\<beta>) \<and> tp_qualifies I obs j i')
              = (\<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j i')"
        using lv by (auto simp: SEQ_def live_verdicts_def)
      from Gc S lv show "if \<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> (live_verdicts L ooov\<beta>) \<and> tp_qualifies I obs j i'
         then \<exists>s \<in> set (active sats). j \<in> {lowest_tp s..highest_tp s}
         else \<exists>s \<in> set (parked sats). beta_tp s = j"
        unfolding br by blast
    qed
  qed
  show ?thesis unfolding wf_Sats_Past_def cls by (rule refl)
qed

text \<open>Output-sortedness of the actives is DERIVED, not carried: the record exactness, the span
  order and the non-overlap discipline force it, via \<open>sorted_wrt_output_ordered\<close>.\<close>

lemma wf_Sats_output_ordered:
  assumes wf: "wf_Sats Temporal.Past L proj I obs ooov\<alpha> ooov\<beta> v sats"
      and wfobs: "wf_obs_seq obs"
  shows "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) (active sats)"
proof -
  note wfd = wf[unfolded wf_Sats_Past_iff_guarded]
  show ?thesis
  proof (rule sorted_wrt_output_ordered)
    show "\<forall>x\<in>set (active sats). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x" using wfd by blast
    show "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (active sats)" using wfd by blast
    show "\<not> overlap (active sats) Temporal.Past" using wfd by blast
    show "wf_obs_seq obs" by (rule wfobs)
  qed
qed

lemma wf_Sats_empty_no_alive_beta:
  assumes "\<forall>j. (v, j) \<in> ooov\<beta> \<longrightarrow> \<not> L j"
  shows "wf_Sats Temporal.Past L proj I obs ooov\<alpha> ooov\<beta> v (Sats [] [])"
  unfolding wf_Sats_Past_iff_guarded using assms by (auto simp: SEQ_def)

text \<open>\<^bold>\<open>The alpha step, record by record.\<close>  All lemmas below share the hypotheses of one
  alpha arrival: the records were well formed for the old alpha verdicts; the stored alpha
  time-points are the live ones (\<open>inv'\<close>); and every chain that the arrival creates is open, hence
  live along its stretch (\<open>newlive\<close>).\<close>

lemma update_alpha_sats_kept_wf':
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats Temporal.Past L proj I obs ooov\<alpha> ooov\<beta> v sats"
      and inv':  "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>' \<and> LA k}"
      and dist': "distinct pseq'"
      and sub:   "ooov\<alpha> \<subseteq> ooov\<alpha>'"
      and newlive: "\<And>tp q. tp \<le> q \<Longrightarrow> \<not> tp_fails I obs tp q \<Longrightarrow>
                       (\<forall>k\<in>{tp+1..<q+1}. (proj v,k) \<in> ooov\<alpha>') \<Longrightarrow> \<not> (\<forall>k\<in>{tp+1..<q+1}. (proj v,k) \<in> ooov\<alpha>) \<Longrightarrow>
                       \<forall>k. tp < k \<and> k \<le> q \<longrightarrow> LA k"
  defines active'_def: "active' \<equiv> map (\<lambda>sat. pseq_fn_sat Temporal.Past sat pseq') (active sats)"
  shows "(\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Past active' [] [] [] obs I)). wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v s)
       \<and> sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (fst (split_on_opt_time_active Temporal.Past active' [] [] [] obs I))
       \<and> \<not> overlap (fst (split_on_opt_time_active Temporal.Past active' [] [] [] obs I)) Temporal.Past
       \<and> (\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Past active' [] [] [] obs I)). sat_endpoints_ok Temporal.Past I obs s)"
proof -
  have aC1: "\<forall>s\<in>set (active sats). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s" using wf by (simp add: wf_Sats_Past_iff_guarded)
  have aC2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (active sats)" using wf by (simp add: wf_Sats_Past_iff_guarded)
  have aC4: "\<not> overlap (active sats) Temporal.Past" using wf by (simp add: wf_Sats_Past_iff_guarded)
  have aC6: "\<forall>s\<in>set (active sats). sat_endpoints_ok Temporal.Past I obs s" using wf by (simp add: wf_Sats_Past_iff_guarded)
  have sats0wf: "\<forall>s\<in>set (active sats). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s \<and> sat_endpoints_ok Temporal.Past I obs s"
    using aC1 aC6 by blast
  have keptupd_wf: "\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Past active' [] [] [] obs I)) \<union> set (fst (snd (split_on_opt_time_active Temporal.Past active' [] [] [] obs I))). wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v s"
    unfolding active'_def
    by (rule split_active_alpha_wf_alive[where proj=proj and v=v, OF wfobs inv' dist' sub newlive sats0wf]) auto
  have kept_wf: "\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Past active' [] [] [] obs I)). wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v s"
    using keptupd_wf by blast
  have keptupd_eok: "\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Past active' [] [] [] obs I)) \<union> set (fst (snd (split_on_opt_time_active Temporal.Past active' [] [] [] obs I))). sat_endpoints_ok Temporal.Past I obs s"
    unfolding active'_def
    by (rule split_active_alpha_eok_alive[where proj=proj and v=v, OF wfobs sats0wf]) auto
  have kept_eok: "\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Past active' [] [] [] obs I)). sat_endpoints_ok Temporal.Past I obs s"
    using keptupd_eok by blast
  have kept_sorted: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (fst (split_on_opt_time_active Temporal.Past active' [] [] [] obs I))"
    unfolding active'_def by (rule sorted_kept_active[OF aC2])
  have kept_nov: "\<not> overlap (fst (split_on_opt_time_active Temporal.Past active' [] [] [] obs I)) Temporal.Past"
    unfolding active'_def by (rule no_overlap_kept_active'[OF aC1 aC2 aC4 wfobs]) (rule kept_wf[unfolded active'_def])
  show ?thesis using kept_wf kept_sorted kept_nov kept_eok by blast
qed

text \<open>A parked record after the alpha arrival: its stored run is the longer of the old one and the
  live run now stored.  It reaches every time-point the witness qualifies for: an old chain by the
  parked maximality, a new one because it is live.\<close>

lemma update_alpha_parked'_bound:
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats Temporal.Past L proj I obs ooov\<alpha> ooov\<beta> v sats"
      and pmax:  "parked_nq proj ooov\<alpha> I obs v sats"
      and inv':  "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>' \<and> LA k}"
      and dist': "distinct pseq'"
      and sub:   "ooov\<alpha> \<subseteq> ooov\<alpha>'"
      and newlive: "\<And>tp q. tp \<le> q \<Longrightarrow> \<not> tp_fails I obs tp q \<Longrightarrow>
                       (\<forall>k\<in>{tp+1..<q+1}. (proj v,k) \<in> ooov\<alpha>') \<Longrightarrow> \<not> (\<forall>k\<in>{tp+1..<q+1}. (proj v,k) \<in> ooov\<alpha>) \<Longrightarrow>
                       \<forall>k. tp < k \<and> k \<le> q \<longrightarrow> LA k"
  shows "\<forall>s\<in>set (map (\<lambda>sat. pseq_fn_seq Temporal.Past sat pseq') (parked sats)).
           (v, beta_tp s) \<in> ooov\<beta> \<and> run_bound proj I obs ooov\<alpha>' v (beta_tp s) (sequence s)"
proof
  fix s assume "s \<in> set (map (\<lambda>sat. pseq_fn_seq Temporal.Past sat pseq') (parked sats))"
  then obtain s0 where s0: "s0 \<in> set (parked sats)"
    and s_eq: "s = pseq_fn_seq Temporal.Past s0 pseq'" by auto
  let ?b = "beta_tp s0"
  let ?R = "up (get_pseq Temporal.Past ?b pseq')"
  have seq_eq: "s = Seq ?b (max (sequence s0) ?R)" using s_eq by (simp add: pseq_fn_seq_def Let_def)
  have mem: "(v, ?b) \<in> ooov\<beta>" using wf s0 by (simp add: wf_Sats_Past_iff_guarded)
  have run0: "\<forall>k\<in>{?b + 1 .. sequence s0}. (proj v, k) \<in> ooov\<alpha>" using wf s0 by (simp add: wf_Sats_Past_iff_guarded)
  have pm: "?b \<le> sequence s0"
    and nq: "\<And>q. ?b \<le> q \<Longrightarrow> (\<forall>k \<in> {?b + 1 .. q}. (proj v, k) \<in> ooov\<alpha>) \<Longrightarrow> \<not> tp_qualifies I obs ?b q"
    using pmax s0 unfolding parked_nq_def by blast+
  have run': "\<forall>k\<in>{?b + 1 .. max (sequence s0) ?R}. (proj v, k) \<in> ooov\<alpha>'"
    using pseq_fn_seq_run_alive[where proj=proj and v=v, OF inv' sub run0]
    by (simp add: pseq_fn_seq_def Let_def)
  have cmpl: "\<forall>q. ?b \<le> q \<longrightarrow> tp_qualifies I obs ?b q \<longrightarrow> (\<forall>k\<in>{?b+1..q}. (proj v, k) \<in> ooov\<alpha>') \<longrightarrow> q \<le> max (sequence s0) ?R"
  proof (intro allI impI)
    fix q assume bq: "?b \<le> q" and tq: "tp_qualifies I obs ?b q" and rq: "\<forall>k\<in>{?b+1..q}. (proj v, k) \<in> ooov\<alpha>'"
    have nf: "\<not> tp_fails I obs ?b q" by (rule tp_qualifies_not_fails[OF wfobs tq])
    show "q \<le> max (sequence s0) ?R"
    proof (cases "\<forall>k\<in>{?b+1..q}. (proj v, k) \<in> ooov\<alpha>")
      case True thus ?thesis using nq[OF bq True] tq by simp
    next
      case False
      have rq': "\<forall>k\<in>{?b+1..<q+1}. (proj v,k) \<in> ooov\<alpha>'" using rq by auto
      have nold: "\<not> (\<forall>k\<in>{?b+1..<q+1}. (proj v,k) \<in> ooov\<alpha>)" using False by auto
      have lv: "\<forall>k. ?b < k \<and> k \<le> q \<longrightarrow> LA k" by (rule newlive[OF bq nf rq' nold])
      have "\<forall>k. ?b < k \<and> k \<le> q \<longrightarrow> (proj v, k) \<in> ooov\<alpha>'" using rq by auto
      hence "q \<le> ?R" by (rule get_pseq_run_complete_live[where proj=proj and v=v, OF inv' dist' _ lv])
      thus ?thesis by simp
    qed
  qed
  show "(v, beta_tp s) \<in> ooov\<beta> \<and> run_bound proj I obs ooov\<alpha>' v (beta_tp s) (sequence s)"
    unfolding run_bound_def seq_eq Seq.sel using mem pm run' cmpl by auto
qed

lemma update_alpha_sats_parked_wf':
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats Temporal.Past L proj I obs ooov\<alpha> ooov\<beta> v sats"
      and pmax:  "parked_nq proj ooov\<alpha> I obs v sats"
      and inv':  "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>' \<and> LA k}"
      and dist': "distinct pseq'"
      and sub:   "ooov\<alpha> \<subseteq> ooov\<alpha>'"
      and newlive: "\<And>tp q. tp \<le> q \<Longrightarrow> \<not> tp_fails I obs tp q \<Longrightarrow>
                       (\<forall>k\<in>{tp+1..<q+1}. (proj v,k) \<in> ooov\<alpha>') \<Longrightarrow> \<not> (\<forall>k\<in>{tp+1..<q+1}. (proj v,k) \<in> ooov\<alpha>) \<Longrightarrow>
                       \<forall>k. tp < k \<and> k \<le> q \<longrightarrow> LA k"
  defines parked'_def: "parked' \<equiv> map (\<lambda>sat. pseq_fn_seq Temporal.Past sat pseq') (parked sats)"
  shows "(\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Past parked' [] [] [] obs I)). \<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> ooov\<alpha>')
       \<and> (\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Past parked' [] [] [] obs I)). (v, beta_tp s) \<in> ooov\<beta>)"
proof -
  have bnd: "\<forall>s\<in>set parked'. (v, beta_tp s) \<in> ooov\<beta> \<and> run_bound proj I obs ooov\<alpha>' v (beta_tp s) (sequence s)"
    unfolding parked'_def by (rule update_alpha_parked'_bound[OF wfobs wf pmax inv' dist' sub newlive])
  have parked'_ready: "\<forall>s\<in>set parked'. beta_tp s \<le> sequence s \<and> (\<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> ooov\<alpha>')"
    using bnd by (auto simp: run_bound_def)
  have C7: "\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Past parked' [] [] [] obs I)). \<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> ooov\<alpha>'"
    by (rule split_passive_old_run) (simp_all add: parked'_ready)
  have parked'_beta: "\<forall>s\<in>set parked'. (v, beta_tp s) \<in> ooov\<beta>" using bnd by blast
  have C8: "\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Past parked' [] [] [] obs I)). (v, beta_tp s) \<in> ooov\<beta>"
    by (rule split_passive_old_beta\<beta>) (simp_all add: parked'_beta)
  show ?thesis using C7 C8 by blast
qed

lemma update_alpha_sats_updates_wf':
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats Temporal.Past L proj I obs ooov\<alpha> ooov\<beta> v sats"
      and pmax:  "parked_nq proj ooov\<alpha> I obs v sats"
      and inv':  "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>' \<and> LA k}"
      and dist': "distinct pseq'"
      and sub:   "ooov\<alpha> \<subseteq> ooov\<alpha>'"
      and newlive: "\<And>tp q. tp \<le> q \<Longrightarrow> \<not> tp_fails I obs tp q \<Longrightarrow>
                       (\<forall>k\<in>{tp+1..<q+1}. (proj v,k) \<in> ooov\<alpha>') \<Longrightarrow> \<not> (\<forall>k\<in>{tp+1..<q+1}. (proj v,k) \<in> ooov\<alpha>) \<Longrightarrow>
                       \<forall>k. tp < k \<and> k \<le> q \<longrightarrow> LA k"
  defines active'_def: "active' \<equiv> map (\<lambda>sat. pseq_fn_sat Temporal.Past sat pseq') (active sats)"
      and parked'_def: "parked' \<equiv> map (\<lambda>sat. pseq_fn_seq Temporal.Past sat pseq') (parked sats)"
  shows "\<forall>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Past parked' [] [] [] obs I))
               @ fst (snd (split_on_opt_time_active Temporal.Past active' [] [] [] obs I))).
           wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v s \<and> sat_endpoints_ok Temporal.Past I obs s"
proof -
  have aC1: "\<forall>s\<in>set (active sats). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s" using wf by (simp add: wf_Sats_Past_iff_guarded)
  have aC6: "\<forall>s\<in>set (active sats). sat_endpoints_ok Temporal.Past I obs s" using wf by (simp add: wf_Sats_Past_iff_guarded)
  have sats0wf: "\<forall>s\<in>set (active sats). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s \<and> sat_endpoints_ok Temporal.Past I obs s"
    using aC1 aC6 by blast
  have updated_wf: "\<forall>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Past active' [] [] [] obs I))). wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v s"
  proof -
    have "\<forall>s \<in> set (fst (split_on_opt_time_active Temporal.Past active' [] [] [] obs I))
              \<union> set (fst (snd (split_on_opt_time_active Temporal.Past active' [] [] [] obs I))).
            wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v s"
      unfolding active'_def
      by (rule split_active_alpha_wf_alive[where proj=proj and v=v, OF wfobs inv' dist' sub newlive sats0wf]) simp_all
    thus ?thesis by blast
  qed
  have updated_eok: "\<forall>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Past active' [] [] [] obs I))). sat_endpoints_ok Temporal.Past I obs s"
    unfolding active'_def
    using split_active_alpha_eok_alive[where proj=proj and v=v and pseq'=pseq', OF wfobs sats0wf, of "[]" "[]" "[]"] by auto
  have bnd: "\<forall>s\<in>set parked'. (v, beta_tp s) \<in> ooov\<beta> \<and> run_bound proj I obs ooov\<alpha>' v (beta_tp s) (sequence s)"
    unfolding parked'_def by (rule update_alpha_parked'_bound[OF wfobs wf pmax inv' dist' sub newlive])
  have unparked_wf: "\<forall>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Past parked' [] [] [] obs I))). wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v s"
    by (rule split_passive_new_wf_upt[OF wfobs bnd]) simp
  have unparked_eok: "\<forall>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Past parked' [] [] [] obs I))). sat_endpoints_ok Temporal.Past I obs s"
    by (rule split_passive_new_eok) simp
  show ?thesis using updated_wf updated_eok unparked_wf unparked_eok by auto
qed

text \<open>A parked record across a timestamp: its stored run reaches every time-point it can now
  qualify for, since such a pair could already pass the interval test before.\<close>

lemma update_time_parked_bound:
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats Temporal.Past L proj I obs ooov\<alpha> ooov\<beta> v sats"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and pmax:  "parked_ts_bound proj ooov\<alpha> I obs' v sats"
  shows "\<forall>s\<in>set (parked sats). (v, beta_tp s) \<in> ooov\<beta> \<and> run_bound proj I obs' ooov\<alpha> v (beta_tp s) (sequence s)"
proof
  fix s assume sin: "s \<in> set (parked sats)"
  have Sobs': "wf_obs_seq obs'" unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  have narrow: "\<And>p. fst (approximate_ts p obs) \<le> fst (approximate_ts p obs')
                    \<and> snd (approximate_ts p obs') \<le> snd (approximate_ts p obs)"
    unfolding obs' by (rule approximate_ts_insert_narrow[OF wfobs notlit tslo tshi])
  have b: "(v, beta_tp s) \<in> ooov\<beta>" using wf sin by (simp add: wf_Sats_Past_iff_guarded)
  have run: "\<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> ooov\<alpha>" using wf sin by (simp add: wf_Sats_Past_iff_guarded)
  have tpS: "beta_tp s \<le> sequence s"
    and cp: "\<And>q. beta_tp s \<le> q \<Longrightarrow> (\<forall>k \<in> {beta_tp s + 1 .. q}. (proj v, k) \<in> ooov\<alpha>) \<Longrightarrow> tp_qualifies I obs' (beta_tp s) q \<Longrightarrow>
               q \<le> sequence s"
    using pmax sin unfolding parked_ts_bound_def by blast+
  have cmpl: "\<forall>q. beta_tp s \<le> q \<longrightarrow> tp_qualifies I obs' (beta_tp s) q \<longrightarrow> (\<forall>k\<in>{beta_tp s+1..q}. (proj v, k) \<in> ooov\<alpha>) \<longrightarrow> q \<le> sequence s"
  proof (intro allI impI)
    fix q assume bq: "beta_tp s \<le> q" and tq: "tp_qualifies I obs' (beta_tp s) q"
      and rq: "\<forall>k\<in>{beta_tp s+1..q}. (proj v, k) \<in> ooov\<alpha>"
    show "q \<le> sequence s" by (rule cp[OF bq rq tq])
  qed
  show "(v, beta_tp s) \<in> ooov\<beta> \<and> run_bound proj I obs' ooov\<alpha> v (beta_tp s) (sequence s)"
    unfolding run_bound_def using b tpS run cmpl by blast
qed

lemma update_alpha_union_cover':
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats Temporal.Past L proj I obs ooov\<alpha> ooov\<beta> v sats"
      and pmax:  "parked_nq proj ooov\<alpha> I obs v sats"
      and inv':  "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>' \<and> LA k}"
      and dist': "distinct pseq'"
      and sub:   "ooov\<alpha> \<subseteq> ooov\<alpha>'"
      and newlive: "\<And>tp q. tp \<le> q \<Longrightarrow> \<not> tp_fails I obs tp q \<Longrightarrow>
                       (\<forall>k\<in>{tp+1..<q+1}. (proj v,k) \<in> ooov\<alpha>') \<Longrightarrow> \<not> (\<forall>k\<in>{tp+1..<q+1}. (proj v,k) \<in> ooov\<alpha>) \<Longrightarrow>
                       \<forall>k. tp < k \<and> k \<le> q \<longrightarrow> LA k"
  defines active'_def: "active' \<equiv> map (\<lambda>sat. pseq_fn_sat Temporal.Past sat pseq') (active sats)"
      and parked'_def: "parked' \<equiv> map (\<lambda>sat. pseq_fn_seq Temporal.Past sat pseq') (parked sats)"
  shows "\<forall>j q. (v, q, j) \<in> SEQ proj ooov\<alpha>' ooov\<beta> \<longrightarrow> L j \<longrightarrow> tp_qualifies I obs j q \<longrightarrow>
           (\<exists>e \<in> set (fst (split_on_opt_time_active Temporal.Past active' [] [] [] obs I))
                 \<union> set (fst (snd (split_on_opt_time_passive Temporal.Past parked' [] [] [] obs I)))
                 \<union> set (fst (snd (split_on_opt_time_active Temporal.Past active' [] [] [] obs I))).
                lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
proof (intro allI impI)
  fix j q assume seq: "(v, q, j) \<in> SEQ proj ooov\<alpha>' ooov\<beta>"
    and aj: "L j" and ir: "tp_qualifies I obs j q"
  let ?kept = "fst (split_on_opt_time_active Temporal.Past active' [] [] [] obs I)"
  let ?updated = "fst (snd (split_on_opt_time_active Temporal.Past active' [] [] [] obs I))"
  let ?unparked = "fst (snd (split_on_opt_time_passive Temporal.Past parked' [] [] [] obs I))"
  have actj: "active_beta proj ooov\<alpha>' ooov\<beta> I obs v j" using seq ir by (auto simp: active_beta_def)
  have bj: "(v, j) \<in> ooov\<beta>" using seq by (auto simp: SEQ_def)
  have triv: "(v, j, j) \<in> SEQ proj ooov\<alpha> ooov\<beta>" using bj by (auto simp: SEQ_def)
  from wf[unfolded wf_Sats_Past_iff_guarded] have C5: "\<forall>i' j'. (v, i', j') \<in> SEQ proj ooov\<alpha> ooov\<beta> \<longrightarrow> L j' \<longrightarrow>
      (if \<exists>i''. (v, i'', j') \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j' i''
       then \<exists>s\<in>set (active sats). j' \<in> {lowest_tp s..highest_tp s}
       else \<exists>s\<in>set (parked sats). beta_tp s = j')" by blast
  show "\<exists>e \<in> set ?kept \<union> set ?unparked \<union> set ?updated. lowest_tp e \<le> j \<and> j \<le> highest_tp e"
  proof (cases "\<exists>i''. (v, i'', j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j i''")
    case True
    have "\<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}" using C5[rule_format, OF triv aj] True by simp
    then obtain s where s: "s \<in> set (active sats)" and js: "j \<in> {lowest_tp s..highest_tp s}" by blast
    let ?s' = "pseq_fn_sat Temporal.Past s pseq'"
    have s'in: "?s' \<in> set active'" using s by (simp add: active'_def)
    have reg: "lowest_tp ?s' = lowest_tp s \<and> highest_tp ?s' = highest_tp s" by (simp add: pseq_fn_sat_geom)
    let ?img = "(\<lambda>e. if new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e))) \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                     then fst (update_sat Temporal.Past e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e))) (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))) else e)"
    have imgin: "?img ?s' \<in> set ?kept \<union> set ?updated"
      using s'in split_active_set[of active' "[]" "[]" "[]" obs I] by auto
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
    let ?s0' = "pseq_fn_seq Temporal.Past s0 pseq'"
    have s0'in: "?s0' \<in> set parked'" using s0 by (simp add: parked'_def)
    have bt': "beta_tp ?s0' = j" using bt by (simp add: pseq_fn_seq_beta_tp)
    have bnd: "run_bound proj I obs ooov\<alpha>' v (beta_tp ?s0') (sequence ?s0')"
      using update_alpha_parked'_bound[OF wfobs wf pmax inv' dist' sub newlive] s0'in
      unfolding parked'_def by blast
    have cov: "\<And>i'. (v, i', beta_tp ?s0') \<in> SEQ proj ooov\<alpha>' ooov\<beta> \<Longrightarrow> tp_qualifies I obs (beta_tp ?s0') i' \<Longrightarrow>
                     i' \<le> sequence ?s0'"
      using bnd unfolding run_bound_def SEQ_def by auto
    have actj': "active_beta proj ooov\<alpha>' ooov\<beta> I obs v (beta_tp ?s0')" using actj bt' by simp
    from active_beta_imp_fires_live[where proj=proj and v=v, OF cov actj' wfobs] obtain sat_val ov
      where fires: "compute_sat Temporal.Past (beta_tp ?s0') I obs [beta_tp ?s0' ..< Suc (sequence ?s0')] = (Inr sat_val, ov)" by blast
    have covin: "sat_val \<in> set ?unparked" by (rule split_passive_new_covers[OF s0'in fires])
    have satreg: "lowest_tp sat_val = j \<and> highest_tp sat_val = j"
      using compute_sat_Inr_shape[OF fires] bt' by simp
    show ?thesis using covin satreg by auto
  qed
qed

lemma update_time_union_cover':
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats Temporal.Past L proj I obs ooov\<alpha> ooov\<beta> v sats"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and pmax:  "parked_ts_bound proj ooov\<alpha> I obs' v sats"
  shows "\<forall>j q. (v, q, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<longrightarrow> L j \<longrightarrow> tp_qualifies I obs' j q \<longrightarrow>
           (\<exists>e \<in> set (fst (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I))
                 \<union> set (fst (snd (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I)))
                 \<union> set (fst (snd (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I))).
                lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
proof (intro allI impI)
  fix j q assume seq: "(v, q, j) \<in> SEQ proj ooov\<alpha> ooov\<beta>"
    and aj: "L j" and ir: "tp_qualifies I obs' j q"
  let ?kept = "fst (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I)"
  let ?updated = "fst (snd (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I))"
  let ?unparked = "fst (snd (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I))"
  have wfobs': "wf_obs_seq obs'"
    unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  have actj: "active_beta proj ooov\<alpha> ooov\<beta> I obs' v j" using seq ir by (auto simp: active_beta_def)
  have bj: "(v, j) \<in> ooov\<beta>" using seq by (auto simp: SEQ_def)
  have triv: "(v, j, j) \<in> SEQ proj ooov\<alpha> ooov\<beta>" using bj by (auto simp: SEQ_def)
  from wf[unfolded wf_Sats_Past_iff_guarded] have C5: "\<forall>i' j'. (v, i', j') \<in> SEQ proj ooov\<alpha> ooov\<beta> \<longrightarrow> L j' \<longrightarrow>
      (if \<exists>i''. (v, i'', j') \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j' i''
       then \<exists>s\<in>set (active sats). j' \<in> {lowest_tp s..highest_tp s}
       else \<exists>s\<in>set (parked sats). beta_tp s = j')" by blast
  show "\<exists>e \<in> set ?kept \<union> set ?unparked \<union> set ?updated. lowest_tp e \<le> j \<and> j \<le> highest_tp e"
  proof (cases "\<exists>i''. (v, i'', j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j i''")
    case True
    have "\<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}" using C5[rule_format, OF triv aj] True by simp
    then obtain s where s: "s \<in> set (active sats)" and js: "j \<in> {lowest_tp s..highest_tp s}" by blast
    let ?img = "(\<lambda>e. if new_output e (qual_band I obs' (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e))) \<or> new_output e (qual_band I obs' (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                     then fst (update_sat Temporal.Past e (qual_band I obs' (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e))) (qual_band I obs' (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))) else e)"
    have imgin: "?img s \<in> set ?kept \<union> set ?updated"
      using s split_active_set[of "active sats" "[]" "[]" "[]" obs' I] by auto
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
    have bnd: "run_bound proj I obs' ooov\<alpha> v (beta_tp s0) (sequence s0)"
      using update_time_parked_bound[OF wfobs wf obs' notlit tslo tshi pmax] s0 by blast
    have cov: "\<And>i'. (v, i', beta_tp s0) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<Longrightarrow> tp_qualifies I obs' (beta_tp s0) i' \<Longrightarrow>
                     i' \<le> sequence s0"
      using bnd unfolding run_bound_def SEQ_def by auto
    have actj': "active_beta proj ooov\<alpha> ooov\<beta> I obs' v (beta_tp s0)" using actj bt by simp
    from active_beta_imp_fires_live[where proj=proj and v=v, OF cov actj' wfobs'] obtain sat_val ov
      where fires: "compute_sat Temporal.Past (beta_tp s0) I obs' [beta_tp s0 ..< Suc (sequence s0)] = (Inr sat_val, ov)" by blast
    have covin: "sat_val \<in> set ?unparked" by (rule split_passive_new_covers[OF s0 fires])
    have satreg: "lowest_tp sat_val = j \<and> highest_tp sat_val = j"
      using compute_sat_Inr_shape[OF fires] bt by simp
    show ?thesis using covin satreg by auto
  qed
qed

lemma update_time_sats_parked_wf_live:
  assumes wf:    "wf_Sats Temporal.Past L proj I obs ooov\<alpha> ooov\<beta> v sats"
      and pmax:  "parked_ts_bound proj ooov\<alpha> I obs' v sats"
  shows "(\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I)). \<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> ooov\<alpha>)
       \<and> (\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I)). (v, beta_tp s) \<in> ooov\<beta>)"
proof -
  have pC8: "\<forall>s\<in>set (parked sats). (v, beta_tp s) \<in> ooov\<beta>" using wf by (simp add: wf_Sats_Past_iff_guarded)
  have ready: "\<forall>s\<in>set (parked sats). beta_tp s \<le> sequence s \<and> (\<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> ooov\<alpha>)"
  proof
    fix s assume sin: "s \<in> set (parked sats)"
    have "\<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> ooov\<alpha>" using wf sin by (simp add: wf_Sats_Past_iff_guarded)
    moreover have "beta_tp s \<le> sequence s" using pmax sin unfolding parked_ts_bound_def by blast
    ultimately show "beta_tp s \<le> sequence s \<and> (\<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> ooov\<alpha>)" by blast
  qed
  have C7: "\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I)). \<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> ooov\<alpha>"
    by (rule split_passive_old_run) (simp_all add: ready)
  have C8: "\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I)). (v, beta_tp s) \<in> ooov\<beta>"
    by (rule split_passive_old_beta\<beta>) (simp_all add: pC8)
  show ?thesis using C7 C8 by blast
qed

lemma update_time_sats_kept_wf_live:
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats Temporal.Past L proj I obs ooov\<alpha> ooov\<beta> v sats"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and afroz: "\<forall>s\<in>set (active sats). ts_frozen proj I obs obs' ooov\<alpha> v s"
  shows "(\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I)). wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v s)
       \<and> sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (fst (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I))
       \<and> \<not> overlap (fst (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I)) Temporal.Past
       \<and> (\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I)). sat_endpoints_ok Temporal.Past I obs' s)"
proof -
  have aC1: "\<forall>s\<in>set (active sats). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s" using wf by (simp add: wf_Sats_Past_iff_guarded)
  have aC2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (active sats)" using wf by (simp add: wf_Sats_Past_iff_guarded)
  have aC4: "\<not> overlap (active sats) Temporal.Past" using wf by (simp add: wf_Sats_Past_iff_guarded)
  have aC6: "\<forall>s\<in>set (active sats). sat_endpoints_ok Temporal.Past I obs s" using wf by (simp add: wf_Sats_Past_iff_guarded)
  have aC9: "\<forall>s\<in>set (active sats). \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>" using wf by (simp add: wf_Sats_Past_iff_guarded)
  have aC_ord: "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) (active sats)"
    by (rule wf_Sats_output_ordered[OF wf wfobs])
  have sats0wf: "\<forall>s\<in>set (active sats). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s \<and> sat_endpoints_ok Temporal.Past I obs s
                  \<and> (\<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>) \<and> ts_frozen proj I obs obs' ooov\<alpha> v s"
    using aC1 aC6 aC9 afroz by blast
  have keptupd_wf: "\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I)) \<union> set (fst (snd (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I))). wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v s"
    by (rule split_active_time_wf[where proj=proj and v=v, OF wfobs obs' notlit tslo tshi sats0wf]) auto
  have kept_wf: "\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I)). wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v s"
    using keptupd_wf by blast
  have keptupd_eok: "\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I)) \<union> set (fst (snd (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I))). sat_endpoints_ok Temporal.Past I obs' s"
    by (rule split_active_time_eok[where proj=proj and v=v, OF wfobs obs' notlit tslo tshi sats0wf]) auto
  have kept_eok: "\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I)). sat_endpoints_ok Temporal.Past I obs' s"
    using keptupd_eok by blast
  have keq: "fst (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I)
             = filter (\<lambda>e. \<not> (new_output e (qual_band I obs' (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                              \<or> new_output e (qual_band I obs' (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))) (active sats)"
    by (rule split_active_kept_sublist)
  have kept_sorted: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (fst (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I))"
    unfolding keq by (rule sorted_wrt_filter[OF aC2])
  have ga: "sorted_wrt (\<lambda>a b. highest_out a + 1 < lowest_out b) (active sats)"
    using output_gap_from_ordered'[OF aC1 aC2 aC4 aC_ord] by simp
  have gf: "sorted_wrt (\<lambda>a b. highest_out a + 1 < lowest_out b)
              (filter (\<lambda>e. \<not> (new_output e (qual_band I obs' (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                              \<or> new_output e (qual_band I obs' (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))) (active sats))"
    by (rule sorted_wrt_filter[OF ga])
  have kept_nov: "\<not> overlap (fst (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I)) Temporal.Past"
    unfolding keq by (rule out_gap_imp_no_overlap[OF kept_wf[unfolded keq] gf])
  show ?thesis using kept_wf kept_sorted kept_nov kept_eok by blast
qed

lemma update_time_sats_updates_wf':
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats Temporal.Past L proj I obs ooov\<alpha> ooov\<beta> v sats"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and afroz: "\<forall>s\<in>set (active sats). ts_frozen proj I obs obs' ooov\<alpha> v s"
      and pmax:  "parked_ts_bound proj ooov\<alpha> I obs' v sats"
  shows "\<forall>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I))
               @ fst (snd (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I))).
           wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v s \<and> sat_endpoints_ok Temporal.Past I obs' s"
proof -
  have aC1: "\<forall>s\<in>set (active sats). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s" using wf by (simp add: wf_Sats_Past_iff_guarded)
  have aC6: "\<forall>s\<in>set (active sats). sat_endpoints_ok Temporal.Past I obs s" using wf by (simp add: wf_Sats_Past_iff_guarded)
  have aC9: "\<forall>s\<in>set (active sats). \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>" using wf by (simp add: wf_Sats_Past_iff_guarded)
  have sats0wf: "\<forall>s\<in>set (active sats). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s \<and> sat_endpoints_ok Temporal.Past I obs s
                  \<and> (\<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>) \<and> ts_frozen proj I obs obs' ooov\<alpha> v s"
    using aC1 aC6 aC9 afroz by blast
  have updated_wf: "\<forall>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I))). wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v s"
    using split_active_time_wf[where proj=proj and v=v, OF wfobs obs' notlit tslo tshi sats0wf, of "[]" "[]" "[]"] by auto
  have updated_eok: "\<forall>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I))). sat_endpoints_ok Temporal.Past I obs' s"
    using split_active_time_eok[where proj=proj and v=v, OF wfobs obs' notlit tslo tshi sats0wf, of "[]" "[]" "[]"] by auto
  have Sobs': "wf_obs_seq obs'" unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  have bnd: "\<forall>s\<in>set (parked sats). (v, beta_tp s) \<in> ooov\<beta> \<and> run_bound proj I obs' ooov\<alpha> v (beta_tp s) (sequence s)"
    by (rule update_time_parked_bound[OF wfobs wf obs' notlit tslo tshi pmax])
  have unparked_wf: "\<forall>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I))). wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v s"
    by (rule split_passive_new_wf_upt[OF Sobs' bnd]) simp
  have unparked_eok: "\<forall>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I))). sat_endpoints_ok Temporal.Past I obs' s"
    by (rule split_passive_new_eok) simp
  show ?thesis using updated_wf updated_eok unparked_wf unparked_eok by auto
qed


text \<open>A record produced by inserting into the actives spans the span of one of its sources, so it
  is kept while that source would be.\<close>

lemma insert_into_active_inner_span_source:
  assumes "e \<in> set (fst (insert_into_active_inner Temporal.Past A new f))"
  shows "\<exists>e'\<in>insert new (set A). lowest_tp e \<le> lowest_tp e' \<and> highest_tp e' \<le> highest_tp e"
proof -
  let ?conn = "map (\<lambda>sa. is_connected Temporal.Past new sa \<or> is_connected Temporal.Past sa new) A"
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
    let ?cc   = "fst (chain_merge Temporal.Past new ?mid [])"
    have meq: "fst (insert_into_active_inner Temporal.Past A new f) = ?pre @ [?cc] @ ?post"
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

lemma alive_act_widen:
  "alive_act L e' \<Longrightarrow> lowest_tp e \<le> lowest_tp e' \<Longrightarrow> highest_tp e' \<le> highest_tp e \<Longrightarrow> alive_act L e"
  unfolding alive_act_def by (meson atLeastAtMost_iff order_trans)

lemma foldl_insert_active_alive:
  assumes "\<forall>s\<in>set A. alive_act L s" and "\<forall>x\<in>set xs. alive_act L x"
  shows "\<forall>s\<in>set (foldl (\<lambda>A x. fst (insert_into_active_inner Temporal.Past A x False)) A xs). alive_act L s"
  using assms
proof (induction xs arbitrary: A)
  case Nil thus ?case by simp
next
  case (Cons x xs)
  have step: "\<forall>s\<in>set (fst (insert_into_active_inner Temporal.Past A x False)). alive_act L s"
  proof
    fix s assume sin: "s \<in> set (fst (insert_into_active_inner Temporal.Past A x False))"
    then obtain e' where e': "e' \<in> insert x (set A)" and sp: "lowest_tp s \<le> lowest_tp e' \<and> highest_tp e' \<le> highest_tp s"
      using insert_into_active_inner_span_source[OF sin] by blast
    from e' have "alive_act L e'" using Cons.prems by auto
    thus "alive_act L s" using sp alive_act_widen by blast
  qed
  from Cons.prems(2) have "\<forall>x\<in>set xs. alive_act L x" by simp
  with Cons.IH[OF step] show ?case by simp
qed

lemma wf_Sats_update_alpha_sats:
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats Temporal.Past L proj I obs ooov\<alpha> ooov\<beta> v sats"
      and pmax:  "parked_nq proj ooov\<alpha> I obs v sats"
      and inv':  "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>' \<and> LA k}"
      and dist': "distinct pseq'"
      and sub:   "ooov\<alpha> \<subseteq> ooov\<alpha>'"
      and newlive: "\<And>tp q. tp \<le> q \<Longrightarrow> \<not> tp_fails I obs tp q \<Longrightarrow>
                       (\<forall>k\<in>{tp+1..<q+1}. (proj v,k) \<in> ooov\<alpha>') \<Longrightarrow> \<not> (\<forall>k\<in>{tp+1..<q+1}. (proj v,k) \<in> ooov\<alpha>) \<Longrightarrow>
                       \<forall>k. tp < k \<and> k \<le> q \<longrightarrow> LA k"
  shows "wf_Sats Temporal.Past L proj I obs ooov\<alpha>' ooov\<beta> v (fst (update_alpha_sats Temporal.Past sats pseq' obs I))"
proof -
  define active' where "active' = map (\<lambda>sat. pseq_fn_sat Temporal.Past sat pseq') (active sats)"
  define parked' where "parked' = map (\<lambda>sat. pseq_fn_seq Temporal.Past sat pseq') (parked sats)"
  let ?kept = "fst (split_on_opt_time_active Temporal.Past active' [] [] [] obs I)"
  let ?updated = "fst (snd (split_on_opt_time_active Temporal.Past active' [] [] [] obs I))"
  let ?unparked = "fst (snd (split_on_opt_time_passive Temporal.Past parked' [] [] [] obs I))"
  let ?stillparked = "fst (split_on_opt_time_passive Temporal.Past parked' [] [] [] obs I)"
  let ?new_active = "fst (apply_updates_list Temporal.Past ?kept (?unparked @ ?updated) [])"
  have result_eq: "fst (update_alpha_sats Temporal.Past sats pseq' obs I) = Sats ?new_active ?stillparked"
    by (simp add: update_alpha_sats_def update_sats_time_def active'_def parked'_def Let_def split: prod.split)
  have nae: "?new_active = foldl (\<lambda>A x. fst (insert_into_active_inner Temporal.Past A x False)) ?kept (?unparked @ ?updated)"
    by (rule apply_updates_list_fst)
  have p7: "\<forall>s\<in>set ?stillparked. \<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> ooov\<alpha>'"
    and p8: "\<forall>s\<in>set ?stillparked. (v, beta_tp s) \<in> ooov\<beta>"
    using update_alpha_sats_parked_wf'[OF wfobs wf pmax inv' dist' sub newlive] unfolding parked'_def by blast+
  have kc1: "\<forall>s\<in>set ?kept. wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v s"
    and kc2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) ?kept"
    and kc4: "\<not> overlap ?kept Temporal.Past"
    and kc6: "\<forall>s\<in>set ?kept. sat_endpoints_ok Temporal.Past I obs s"
    using update_alpha_sats_kept_wf'[OF wfobs wf inv' dist' sub newlive] unfolding active'_def by blast+
  have uwf: "\<forall>s\<in>set (?unparked @ ?updated). wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v s \<and> sat_endpoints_ok Temporal.Past I obs s"
    using update_alpha_sats_updates_wf'[OF wfobs wf pmax inv' dist' sub newlive] unfolding active'_def parked'_def by blast
  have bnd: "\<forall>s\<in>set parked'. (v, beta_tp s) \<in> ooov\<beta> \<and> run_bound proj I obs ooov\<alpha>' v (beta_tp s) (sequence s)"
    unfolding parked'_def by (rule update_alpha_parked'_bound[OF wfobs wf pmax inv' dist' sub newlive])
  have src_sorted: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) active'"
    using wf unfolding active'_def by (simp add: sorted_map_pseq_fn_sat wf_Sats_Past_iff_guarded)
  have ku_reg: "\<forall>s\<in>set ?kept \<union> set ?updated. \<exists>a\<in>set active'. lowest_tp s = lowest_tp a \<and> highest_tp s = highest_tp a"
  proof
    fix s assume "s \<in> set ?kept \<union> set ?updated"
    then obtain a where a: "a \<in> set active'"
      and seq: "s = (if new_output a (qual_band I obs (lowest_tp a) (Ranges.Range (lowest_tp a) (seq a))) \<or> new_output a (qual_band I obs (highest_tp a) (Ranges.Range (lowest_tp a) (seq a)))
                     then fst (update_sat Temporal.Past a (qual_band I obs (lowest_tp a) (Ranges.Range (lowest_tp a) (seq a))) (qual_band I obs (highest_tp a) (Ranges.Range (lowest_tp a) (seq a)))) else a)"
      using split_active_set[of active' "[]" "[]" "[]" obs I] by auto
    show "\<exists>a\<in>set active'. lowest_tp s = lowest_tp a \<and> highest_tp s = highest_tp a"
      using a seq by (auto simp: update_sat_geom split: if_splits)
  qed
  have unp_pts: "\<forall>s\<in>set ?unparked. lowest_tp s = highest_tp s"
    by (rule split_passive_new_points) simp
  have wf_lh: "\<forall>s\<in>set ?kept \<union> set ?updated \<union> set ?unparked. lowest_tp s \<le> highest_tp s"
    using kc1 uwf by (auto simp: wf_Sat_Past_unfold)
  have nopart: "\<forall>a\<in>set ?kept \<union> set (?unparked @ ?updated). \<forall>b\<in>set ?kept \<union> set (?unparked @ ?updated).
       highest_tp a < lowest_tp b \<or> highest_tp b < lowest_tp a
     \<or> (lowest_tp a \<le> lowest_tp b \<and> highest_tp b \<le> highest_tp a)
     \<or> (lowest_tp b \<le> lowest_tp a \<and> highest_tp a \<le> highest_tp b)"
    by (rule nopart_from_pieces[OF ku_reg src_sorted unp_pts wf_lh])
  have ucov: "\<forall>j q. (v, q, j) \<in> SEQ proj ooov\<alpha>' ooov\<beta> \<longrightarrow> L j \<longrightarrow> tp_qualifies I obs j q \<longrightarrow>
       (\<exists>e\<in>set ?kept \<union> set ?unparked \<union> set ?updated. lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
    using update_alpha_union_cover'[OF wfobs wf pmax inv' dist' sub newlive] unfolding active'_def parked'_def by blast
  have act_alive: "\<forall>s\<in>set (active sats). alive_act L s" using wf by (simp add: wf_Sats_Past_iff_guarded)
  have prk_alive: "\<forall>s\<in>set (parked sats). alive_park L s" using wf by (simp add: wf_Sats_Past_iff_guarded)
  have active'_alive: "\<forall>s\<in>set active'. alive_act L s"
  proof
    fix s assume "s \<in> set active'"
    then obtain a0 where a0: "a0 \<in> set (active sats)" and s_eq: "s = pseq_fn_sat Temporal.Past a0 pseq'"
      unfolding active'_def by auto
    have "lowest_tp s = lowest_tp a0 \<and> highest_tp s = highest_tp a0" using s_eq by (simp add: pseq_fn_sat_geom)
    thus "alive_act L s" using a0 act_alive by (simp add: alive_act_def)
  qed
  have parked'_alive: "\<forall>s\<in>set parked'. alive_park L s"
  proof
    fix s assume "s \<in> set parked'"
    then obtain p0 where p0: "p0 \<in> set (parked sats)" and s_eq: "s = pseq_fn_seq Temporal.Past p0 pseq'"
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
        and cs: "compute_sat Temporal.Past (beta_tp s0) I obs [beta_tp s0 ..< Suc (sequence s0)] = (Inr s, ov)"
        using split_passive_new_set[of parked' "[]" "[]" "[]"] by auto
      have sp: "lowest_tp s = beta_tp s0" "highest_tp s = beta_tp s0" using compute_sat_Inr_shape[OF cs] by auto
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
  have a1: "\<forall>s\<in>set ?new_active. wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v s"
    and a2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) ?new_active"
    and a4: "\<not> overlap ?new_active Temporal.Past"
    and a6: "\<forall>s\<in>set ?new_active. sat_endpoints_ok Temporal.Past I obs s"
    using fold_preserves_active_wf[where ooov\<alpha> = ooov\<alpha>', OF wfobs kc1 kc2 kc4 kc6 uwf nopart] by blast+
  have C5: "\<forall>i j. (v, i, j) \<in> SEQ proj ooov\<alpha>' ooov\<beta> \<longrightarrow> L j \<longrightarrow>
      (if \<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha>' ooov\<beta> \<and> tp_qualifies I obs j i'
       then \<exists>s\<in>set ?new_active. j \<in> {lowest_tp s..highest_tp s}
       else \<exists>s\<in>set ?stillparked. beta_tp s = j)"
  proof (intro allI impI)
    fix i j assume seq: "(v, i, j) \<in> SEQ proj ooov\<alpha>' ooov\<beta>" and aj: "L j"
    from wf[unfolded wf_Sats_Past_iff_guarded] have C5in: "\<forall>i j. (v, i, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<longrightarrow> L j \<longrightarrow>
        (if \<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j i'
         then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
         else \<exists>s\<in>set (parked sats). beta_tp s = j)" by blast
    show "if \<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha>' ooov\<beta> \<and> tp_qualifies I obs j i'
          then \<exists>s\<in>set ?new_active. j \<in> {lowest_tp s..highest_tp s}
          else \<exists>s\<in>set ?stillparked. beta_tp s = j"
    proof (cases "\<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha>' ooov\<beta> \<and> tp_qualifies I obs j i'")
      case True
      then obtain i' where i': "(v, i', j) \<in> SEQ proj ooov\<alpha>' ooov\<beta>" "tp_qualifies I obs j i'" by blast
      from ucov[rule_format, OF i'(1) aj i'(2)] obtain e where e: "e \<in> set ?kept \<union> set ?unparked \<union> set ?updated"
        and ej: "lowest_tp e \<le> j \<and> j \<le> highest_tp e" by blast
      have eku: "e \<in> set ?kept \<union> set (?unparked @ ?updated)" using e by auto
      have jset: "j \<in> {lowest_tp e .. highest_tp e}" using ej by simp
      from apply_updates_list_covers[OF eku jset]
      obtain e' where "e' \<in> set (foldl (\<lambda>A x. fst (insert_into_active_inner Temporal.Past A x False)) ?kept (?unparked @ ?updated))"
        and "j \<in> {lowest_tp e' .. highest_tp e'}" by blast
      hence "\<exists>s\<in>set ?new_active. j \<in> {lowest_tp s..highest_tp s}" using nae by auto
      thus ?thesis using True by simp
    next
      case False
      have bj: "(v, j) \<in> ooov\<beta>" using seq by (auto simp: SEQ_def)
      have triv: "(v, j, j) \<in> SEQ proj ooov\<alpha> ooov\<beta>" using bj by (auto simp: SEQ_def)
      have nact': "\<not> active_beta proj ooov\<alpha>' ooov\<beta> I obs v j" using False by (auto simp: active_beta_def)
      hence nact: "\<not> active_beta proj ooov\<alpha> ooov\<beta> I obs v j" using active_beta_mono[OF sub] by blast
      have noi: "\<not> (\<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j i')"
        using nact by (auto simp: active_beta_def)
      have "\<exists>s\<in>set (parked sats). beta_tp s = j" using C5in[rule_format, OF triv aj] noi by simp
      then obtain s0 where s0: "s0 \<in> set (parked sats)" and bt: "beta_tp s0 = j" by blast
      let ?s0' = "pseq_fn_seq Temporal.Past s0 pseq'"
      have s0'in: "?s0' \<in> set parked'" using s0 by (simp add: parked'_def)
      have bt': "beta_tp ?s0' = j" using bt by (simp add: pseq_fn_seq_beta_tp)
      have rb: "(v, beta_tp ?s0') \<in> ooov\<beta> \<and> run_bound proj I obs ooov\<alpha>' v (beta_tp ?s0') (sequence ?s0')"
        using bnd s0'in by blast
      have notfire: "\<not> (\<exists>sat_val ov. compute_sat Temporal.Past (beta_tp ?s0') I obs [beta_tp ?s0' ..< Suc (sequence ?s0')] = (Inr sat_val, ov))"
      proof
        assume "\<exists>sat_val ov. compute_sat Temporal.Past (beta_tp ?s0') I obs [beta_tp ?s0' ..< Suc (sequence ?s0')] = (Inr sat_val, ov)"
        then obtain sat_val ov where csInr: "compute_sat Temporal.Past (beta_tp ?s0') I obs [beta_tp ?s0' ..< Suc (sequence ?s0')] = (Inr sat_val, ov)" by blast
        have "active_beta proj ooov\<alpha>' ooov\<beta> I obs v (beta_tp ?s0')"
          by (rule fires_imp_active_upt[where proj = proj and v = v, OF _ _ _ csInr]) (use rb in \<open>auto simp: run_bound_def\<close>)
        thus False using nact' bt' by simp
      qed
      have isl: "isl (fst (compute_sat Temporal.Past (beta_tp ?s0') I obs [beta_tp ?s0' ..< Suc (sequence ?s0')]))"
      proof (rule ccontr)
        assume "\<not> isl (fst (compute_sat Temporal.Past (beta_tp ?s0') I obs [beta_tp ?s0' ..< Suc (sequence ?s0')]))"
        then obtain b where "fst (compute_sat Temporal.Past (beta_tp ?s0') I obs [beta_tp ?s0' ..< Suc (sequence ?s0')]) = Inr b"
          by (cases "fst (compute_sat Temporal.Past (beta_tp ?s0') I obs [beta_tp ?s0' ..< Suc (sequence ?s0')])") auto
        hence "compute_sat Temporal.Past (beta_tp ?s0') I obs [beta_tp ?s0' ..< Suc (sequence ?s0')] = (Inr b, snd (compute_sat Temporal.Past (beta_tp ?s0') I obs [beta_tp ?s0' ..< Suc (sequence ?s0')]))"
          by (metis prod.collapse)
        thus False using notfire by blast
      qed
      have "j \<in> set (map beta_tp ?stillparked)"
        unfolding split_passive_old_beta using s0'in isl bt' by auto
      hence "\<exists>s\<in>set ?stillparked. beta_tp s = j" by auto
      thus ?thesis by (simp only: if_not_P[OF False])
    qed
  qed
  have act_live: "\<forall>s\<in>set (active sats). \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>"
    using wf by (simp add: wf_Sats_Past_iff_guarded)
  have active'_wf: "\<forall>s\<in>set active'. lowest_tp s \<le> lowest_out s"
    using wf unfolding active'_def by (auto simp: wf_Sats_Past_iff_guarded wf_Sat_def wf_Sat_pre_def pseq_fn_sat_def)
  have active'_live: "\<forall>s\<in>set active'. \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>'"
  proof
    fix s assume "s \<in> set active'"
    then obtain a where a: "a \<in> set (active sats)" and s_eq: "s = pseq_fn_sat Temporal.Past a pseq'"
      unfolding active'_def by auto
    have "lowest_tp s = lowest_tp a \<and> lowest_out s = lowest_out a" using s_eq by (simp add: pseq_fn_sat_def)
    thus "\<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>'" using a act_live sub by auto
  qed
  have ku_live: "\<forall>s\<in>set ?kept \<union> set ?updated. \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>'"
  proof
    fix s assume "s \<in> set ?kept \<union> set ?updated"
    then obtain a where a: "a \<in> set active'"
      and seq: "s = (if new_output a (qual_band I obs (lowest_tp a) (Ranges.Range (lowest_tp a) (seq a))) \<or> new_output a (qual_band I obs (highest_tp a) (Ranges.Range (lowest_tp a) (seq a)))
                     then fst (update_sat Temporal.Past a (qual_band I obs (lowest_tp a) (Ranges.Range (lowest_tp a) (seq a))) (qual_band I obs (highest_tp a) (Ranges.Range (lowest_tp a) (seq a)))) else a)"
      using split_active_set[of active' "[]" "[]" "[]" obs I] by auto
    have alt: "lowest_tp a \<le> lowest_out a" using active'_wf a by blast
    have "lowest_tp s = lowest_tp a \<and> lowest_out s \<le> lowest_out a"
      using seq alt by (auto simp: update_sat_def Let_def split: if_splits prod.split Ranges.split)
    thus "\<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>'" using a active'_live by force
  qed
  have unp_live: "\<forall>s\<in>set ?unparked. \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>'"
  proof
    fix s assume sin: "s \<in> set ?unparked"
    have wfs: "wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v s" using uwf sin by auto
    have pt: "lowest_tp s = highest_tp s" using unp_pts sin by auto
    have reach: "{lowest_out s..highest_out s} = {q. \<exists>j. (v,q,j) \<in> SEQ proj ooov\<alpha>' ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s \<and> tp_qualifies I obs j q}"
      using wfs by (simp add: wf_Sat_def)
    have lohi: "lowest_out s \<le> highest_out s" using wfs by (simp add: wf_Sat_def wf_Sat_pre_def)
    hence "lowest_out s \<in> {lowest_out s..highest_out s}" by simp
    with reach obtain j where seqj: "(v, lowest_out s, j) \<in> SEQ proj ooov\<alpha>' ooov\<beta>" and jb: "lowest_tp s \<le> j" "j \<le> highest_tp s" by blast
    from jb pt have "j = lowest_tp s" by simp
    with seqj have "(v, lowest_out s, lowest_tp s) \<in> SEQ proj ooov\<alpha>' ooov\<beta>" by simp
    thus "\<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>'" by (auto simp: SEQ_def)
  qed
  have kept_live: "\<forall>s\<in>set ?kept. \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>'" using ku_live by auto
  have upd_live: "\<forall>x\<in>set (?unparked @ ?updated). \<forall>k\<in>{lowest_tp x + 1 .. lowest_out x}. (proj v, k) \<in> ooov\<alpha>'"
    using ku_live unp_live by auto
  have a9: "\<forall>s\<in>set ?new_active. \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>'"
    using apply_updates_list_run_covered[where proj=proj and v=v and ooov\<alpha>=ooov\<alpha>', OF kept_live upd_live] by simp
  have kept_al: "\<forall>s\<in>set ?kept. alive_act L s" using ku_alive by auto
  have upd_al: "\<forall>x\<in>set (?unparked @ ?updated). alive_act L x" using ku_alive by auto
  have alive_new: "\<forall>s\<in>set ?new_active. alive_act L s"
    unfolding nae by (rule foldl_insert_active_alive[OF kept_al upd_al])
  have alive_stillp: "\<forall>s\<in>set ?stillparked. alive_park L s"
  proof
    fix s assume "s \<in> set ?stillparked"
    hence "beta_tp s \<in> set (map beta_tp ?stillparked)" by simp
    also have "set (map beta_tp ?stillparked) \<subseteq> beta_tp ` set parked'"
      unfolding split_passive_old_beta by auto
    finally have "beta_tp s \<in> beta_tp ` set parked'" .
    then obtain p where p: "p \<in> set parked'" and bt: "beta_tp p = beta_tp s" by auto
    have "alive_park L p" using parked'_alive p by simp
    thus "alive_park L s" using bt by (simp add: alive_park_def)
  qed
  have a1': "\<forall>s\<in>set ?new_active. wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v s" using a1 by blast
  show ?thesis unfolding result_eq
    by (simp only: wf_Sats_Past_iff_guarded Sats.sel)
       (intro conjI; (rule a1' | rule a2 | rule a4 | rule a6 | rule p7 | rule p8 | rule C5 | rule a9 | rule alive_new | rule alive_stillp))
qed

lemma wf_Sats_update_sats_time:
  assumes wf:     "wf_Sats Temporal.Past L proj I obs ooov\<alpha> ooov\<beta> v sats"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and wfobs:  "wf_obs_seq obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and afroz:  "\<forall>s\<in>set (active sats). ts_frozen proj I obs obs' ooov\<alpha> v s"
      and pseqmax: "parked_ts_bound proj ooov\<alpha> I obs' v sats"
  shows "wf_Sats Temporal.Past L proj I obs' ooov\<alpha> ooov\<beta> v (fst (update_sats_time Temporal.Past sats obs' I))"
proof -
  let ?kept = "fst (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I)"
  let ?updated = "fst (snd (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I))"
  let ?unparked = "fst (snd (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I))"
  let ?stillparked = "fst (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I)"
  let ?new_active = "fst (apply_updates_list Temporal.Past ?kept (?unparked @ ?updated) [])"
  have Sobs': "wf_obs_seq obs'" unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  have act_alive: "\<forall>s\<in>set (active sats). alive_act L s" using wf by (simp add: wf_Sats_Past_iff_guarded)
  have prk_alive: "\<forall>s\<in>set (parked sats). alive_park L s" using wf by (simp add: wf_Sats_Past_iff_guarded)
  have result_eq: "fst (update_sats_time Temporal.Past sats obs' I) = Sats ?new_active ?stillparked"
    by (simp add: update_sats_time_def Let_def split: prod.split)
  have nae: "?new_active = foldl (\<lambda>A x. fst (insert_into_active_inner Temporal.Past A x False)) ?kept (?unparked @ ?updated)"
    by (rule apply_updates_list_fst)
  have p7: "\<forall>s\<in>set ?stillparked. \<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> ooov\<alpha>"
    and p8: "\<forall>s\<in>set ?stillparked. (v, beta_tp s) \<in> ooov\<beta>"
    using update_time_sats_parked_wf_live[OF wf pseqmax] by blast+
  have kc1: "\<forall>s\<in>set ?kept. wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v s"
    and kc2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) ?kept"
    and kc4: "\<not> overlap ?kept Temporal.Past"
    and kc6: "\<forall>s\<in>set ?kept. sat_endpoints_ok Temporal.Past I obs' s"
    using update_time_sats_kept_wf_live[OF wfobs wf obs' notlit tslo tshi afroz] by blast+
  have uwf: "\<forall>s\<in>set (?unparked @ ?updated). wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v s \<and> sat_endpoints_ok Temporal.Past I obs' s"
    using update_time_sats_updates_wf'[OF wfobs wf obs' notlit tslo tshi afroz pseqmax] by blast
  have bnd: "\<forall>s\<in>set (parked sats). (v, beta_tp s) \<in> ooov\<beta> \<and> run_bound proj I obs' ooov\<alpha> v (beta_tp s) (sequence s)"
    by (rule update_time_parked_bound[OF wfobs wf obs' notlit tslo tshi pseqmax])
  have src_sorted: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (active sats)"
    using wf by (simp add: wf_Sats_Past_iff_guarded)
  have ku_reg: "\<forall>s\<in>set ?kept \<union> set ?updated. \<exists>a\<in>set (active sats). lowest_tp s = lowest_tp a \<and> highest_tp s = highest_tp a"
  proof
    fix s assume "s \<in> set ?kept \<union> set ?updated"
    then obtain a where a: "a \<in> set (active sats)"
      and seqe: "s = (if new_output a (qual_band I obs' (lowest_tp a) (Ranges.Range (lowest_tp a) (seq a))) \<or> new_output a (qual_band I obs' (highest_tp a) (Ranges.Range (lowest_tp a) (seq a)))
                     then fst (update_sat Temporal.Past a (qual_band I obs' (lowest_tp a) (Ranges.Range (lowest_tp a) (seq a))) (qual_band I obs' (highest_tp a) (Ranges.Range (lowest_tp a) (seq a)))) else a)"
      using split_active_set[of "active sats" "[]" "[]" "[]" obs' I] by auto
    show "\<exists>a\<in>set (active sats). lowest_tp s = lowest_tp a \<and> highest_tp s = highest_tp a"
      using a seqe by (auto simp: update_sat_geom split: if_splits)
  qed
  have unp_pts: "\<forall>s\<in>set ?unparked. lowest_tp s = highest_tp s"
    by (rule split_passive_new_points) simp
  have ku_alive: "\<forall>s\<in>set ?kept \<union> set (?unparked @ ?updated). alive_act L s"
  proof
    fix s assume sin: "s \<in> set ?kept \<union> set (?unparked @ ?updated)"
    show "alive_act L s"
    proof (cases "s \<in> set ?unparked")
      case True
      then obtain s0 ov where s0: "s0 \<in> set (parked sats)"
        and cs: "compute_sat Temporal.Past (beta_tp s0) I obs' [beta_tp s0 ..< Suc (sequence s0)] = (Inr s, ov)"
        using split_passive_new_set[of "parked sats" "[]" "[]" "[]"] by auto
      have sp: "lowest_tp s = beta_tp s0" "highest_tp s = beta_tp s0" using compute_sat_Inr_shape[OF cs] by auto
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
    using kc1 uwf by (auto simp: wf_Sat_Past_unfold)
  have nopart: "\<forall>a\<in>set ?kept \<union> set (?unparked @ ?updated). \<forall>b\<in>set ?kept \<union> set (?unparked @ ?updated).
       highest_tp a < lowest_tp b \<or> highest_tp b < lowest_tp a
     \<or> (lowest_tp a \<le> lowest_tp b \<and> highest_tp b \<le> highest_tp a)
     \<or> (lowest_tp b \<le> lowest_tp a \<and> highest_tp a \<le> highest_tp b)"
    by (rule nopart_from_pieces[OF ku_reg src_sorted unp_pts wf_lh])
  have ucov: "\<forall>j q. (v, q, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<longrightarrow> L j \<longrightarrow> tp_qualifies I obs' j q \<longrightarrow>
       (\<exists>e\<in>set ?kept \<union> set ?unparked \<union> set ?updated. lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
    using update_time_union_cover'[OF wfobs wf obs' notlit tslo tshi pseqmax] by blast
  have a1: "\<forall>s\<in>set ?new_active. wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v s"
    and a2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) ?new_active"
    and a4: "\<not> overlap ?new_active Temporal.Past"
    and a6: "\<forall>s\<in>set ?new_active. sat_endpoints_ok Temporal.Past I obs' s"
    using fold_preserves_active_wf[where ooov\<alpha> = ooov\<alpha>, OF Sobs' kc1 kc2 kc4 kc6 uwf nopart] by blast+
  from wf[unfolded wf_Sats_Past_iff_guarded] have C5in: "\<forall>i j. (v, i, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<longrightarrow> L j \<longrightarrow>
      (if \<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j i'
       then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
       else \<exists>s\<in>set (parked sats). beta_tp s = j)" by blast
  have C5: "\<forall>i j. (v, i, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<longrightarrow> L j \<longrightarrow>
      (if \<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs' j i'
       then \<exists>s\<in>set ?new_active. j \<in> {lowest_tp s..highest_tp s}
       else \<exists>s\<in>set ?stillparked. beta_tp s = j)"
  proof (intro allI impI)
    fix i j assume seqij: "(v, i, j) \<in> SEQ proj ooov\<alpha> ooov\<beta>" and aj: "L j"
    show "if \<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs' j i'
          then \<exists>s\<in>set ?new_active. j \<in> {lowest_tp s..highest_tp s}
          else \<exists>s\<in>set ?stillparked. beta_tp s = j"
    proof (cases "\<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs' j i'")
      case True
      then obtain i' where i': "(v, i', j) \<in> SEQ proj ooov\<alpha> ooov\<beta>" "tp_qualifies I obs' j i'" by blast
      from ucov i' aj obtain e where e: "e \<in> set ?kept \<union> set ?unparked \<union> set ?updated"
        and ej: "lowest_tp e \<le> j \<and> j \<le> highest_tp e" by blast
      have eku: "e \<in> set ?kept \<union> set (?unparked @ ?updated)" using e by auto
      have jset: "j \<in> {lowest_tp e .. highest_tp e}" using ej by simp
      from apply_updates_list_covers[OF eku jset]
      obtain e' where "e' \<in> set (foldl (\<lambda>A x. fst (insert_into_active_inner Temporal.Past A x False)) ?kept (?unparked @ ?updated))"
        and "j \<in> {lowest_tp e' .. highest_tp e'}" by blast
      hence "\<exists>s\<in>set ?new_active. j \<in> {lowest_tp s..highest_tp s}" using nae by auto
      thus ?thesis using True by simp
    next
      case False
      have bj: "(v, j) \<in> ooov\<beta>" using seqij by (auto simp: SEQ_def)
      have triv: "(v, j, j) \<in> SEQ proj ooov\<alpha> ooov\<beta>" using bj by (auto simp: SEQ_def)
      have noi: "\<not> (\<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j i')"
      proof
        assume "\<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j i'"
        then obtain i' where si: "(v, i', j) \<in> SEQ proj ooov\<alpha> ooov\<beta>" and iri: "tp_qualifies I obs j i'" by blast
        have "tp_qualifies I obs' j i'" using iri unfolding obs' by (rule approximation_obs_mono[OF wfobs notlit tslo tshi])
        with si False show False by blast
      qed
      have "\<exists>s\<in>set (parked sats). beta_tp s = j" using C5in[rule_format, OF triv aj] noi by simp
      then obtain s0 where s0: "s0 \<in> set (parked sats)" and bt: "beta_tp s0 = j" by blast
      have rb: "(v, beta_tp s0) \<in> ooov\<beta> \<and> run_bound proj I obs' ooov\<alpha> v (beta_tp s0) (sequence s0)"
        using bnd s0 by blast
      have notfire: "\<not> (\<exists>sat_val ov. compute_sat Temporal.Past (beta_tp s0) I obs' [beta_tp s0 ..< Suc (sequence s0)] = (Inr sat_val, ov))"
      proof
        assume "\<exists>sat_val ov. compute_sat Temporal.Past (beta_tp s0) I obs' [beta_tp s0 ..< Suc (sequence s0)] = (Inr sat_val, ov)"
        then obtain sat_val ov where csInr: "compute_sat Temporal.Past (beta_tp s0) I obs' [beta_tp s0 ..< Suc (sequence s0)] = (Inr sat_val, ov)" by blast
        have "active_beta proj ooov\<alpha> ooov\<beta> I obs' v (beta_tp s0)"
          by (rule fires_imp_active_upt[where proj = proj and v = v, OF _ _ _ csInr]) (use rb in \<open>auto simp: run_bound_def\<close>)
        hence "\<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs' j i'" using bt by (auto simp: active_beta_def)
        thus False using False by simp
      qed
      have isl: "isl (fst (compute_sat Temporal.Past (beta_tp s0) I obs' [beta_tp s0 ..< Suc (sequence s0)]))"
      proof (rule ccontr)
        assume "\<not> isl (fst (compute_sat Temporal.Past (beta_tp s0) I obs' [beta_tp s0 ..< Suc (sequence s0)]))"
        then obtain b where "fst (compute_sat Temporal.Past (beta_tp s0) I obs' [beta_tp s0 ..< Suc (sequence s0)]) = Inr b"
          by (cases "fst (compute_sat Temporal.Past (beta_tp s0) I obs' [beta_tp s0 ..< Suc (sequence s0)])") auto
        hence "compute_sat Temporal.Past (beta_tp s0) I obs' [beta_tp s0 ..< Suc (sequence s0)] = (Inr b, snd (compute_sat Temporal.Past (beta_tp s0) I obs' [beta_tp s0 ..< Suc (sequence s0)]))"
          by (metis prod.collapse)
        thus False using notfire by blast
      qed
      have "j \<in> set (map beta_tp ?stillparked)"
        unfolding split_passive_old_beta using s0 isl bt by auto
      hence "\<exists>s\<in>set ?stillparked. beta_tp s = j" by auto
      thus ?thesis by (simp only: if_not_P[OF False])
    qed
  qed
  have act_live: "\<forall>s\<in>set (active sats). \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>"
    using wf by (simp add: wf_Sats_Past_iff_guarded)
  have ku_live: "\<forall>s\<in>set ?kept \<union> set ?updated. \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>"
  proof
    fix s assume "s \<in> set ?kept \<union> set ?updated"
    then obtain a where a: "a \<in> set (active sats)"
      and seqe: "s = (if new_output a (qual_band I obs' (lowest_tp a) (Ranges.Range (lowest_tp a) (seq a))) \<or> new_output a (qual_band I obs' (highest_tp a) (Ranges.Range (lowest_tp a) (seq a)))
                     then fst (update_sat Temporal.Past a (qual_band I obs' (lowest_tp a) (Ranges.Range (lowest_tp a) (seq a))) (qual_band I obs' (highest_tp a) (Ranges.Range (lowest_tp a) (seq a)))) else a)"
      using split_active_set[of "active sats" "[]" "[]" "[]" obs' I] by auto
    have alt: "lowest_tp a \<le> lowest_out a" using a wf by (auto simp: wf_Sats_Past_iff_guarded wf_Sat_def wf_Sat_pre_def)
    have "lowest_tp s = lowest_tp a \<and> lowest_out s \<le> lowest_out a"
      using seqe alt by (auto simp: update_sat_def Let_def split: if_splits prod.split Ranges.split)
    thus "\<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>" using a act_live by force
  qed
  have unp_live: "\<forall>s\<in>set ?unparked. \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>"
  proof
    fix s assume sin: "s \<in> set ?unparked"
    have wfs: "wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v s" using uwf sin by auto
    have pt: "lowest_tp s = highest_tp s" using unp_pts sin by auto
    have reach: "{lowest_out s..highest_out s} = {q. \<exists>j. (v,q,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s \<and> tp_qualifies I obs' j q}"
      using wfs by (simp add: wf_Sat_def)
    have lohi: "lowest_out s \<le> highest_out s" using wfs by (simp add: wf_Sat_def wf_Sat_pre_def)
    hence "lowest_out s \<in> {lowest_out s..highest_out s}" by simp
    with reach obtain j where seqj: "(v, lowest_out s, j) \<in> SEQ proj ooov\<alpha> ooov\<beta>" and jb: "lowest_tp s \<le> j" "j \<le> highest_tp s" by blast
    from jb pt have "j = lowest_tp s" by simp
    with seqj have "(v, lowest_out s, lowest_tp s) \<in> SEQ proj ooov\<alpha> ooov\<beta>" by simp
    thus "\<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>" by (auto simp: SEQ_def)
  qed
  have kept_live: "\<forall>s\<in>set ?kept. \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>" using ku_live by auto
  have upd_live: "\<forall>x\<in>set (?unparked @ ?updated). \<forall>k\<in>{lowest_tp x + 1 .. lowest_out x}. (proj v, k) \<in> ooov\<alpha>"
    using ku_live unp_live by auto
  have a9: "\<forall>s\<in>set ?new_active. \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>"
    using apply_updates_list_run_covered[where proj=proj and v=v and ooov\<alpha>=ooov\<alpha>, OF kept_live upd_live] by simp
  have kept_al: "\<forall>s\<in>set ?kept. alive_act L s" using ku_alive by auto
  have upd_al: "\<forall>x\<in>set (?unparked @ ?updated). alive_act L x" using ku_alive by auto
  have alive_new: "\<forall>s\<in>set ?new_active. alive_act L s"
    unfolding nae by (rule foldl_insert_active_alive[OF kept_al upd_al])
  have alive_stillp: "\<forall>s\<in>set ?stillparked. alive_park L s"
  proof
    fix s assume "s \<in> set ?stillparked"
    hence "beta_tp s \<in> set (map beta_tp ?stillparked)" by simp
    also have "set (map beta_tp ?stillparked) \<subseteq> beta_tp ` set (parked sats)"
      unfolding split_passive_old_beta by auto
    finally have "beta_tp s \<in> beta_tp ` set (parked sats)" .
    then obtain p where p: "p \<in> set (parked sats)" and bt: "beta_tp p = beta_tp s" by auto
    have "alive_park L p" using prk_alive p by simp
    thus "alive_park L s" using bt by (simp add: alive_park_def)
  qed
  have a1': "\<forall>s\<in>set ?new_active. wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v s" using a1 by blast
  show ?thesis unfolding result_eq
    by (simp only: wf_Sats_Past_iff_guarded Sats.sel)
       (intro conjI; (rule a1' | rule a2 | rule a4 | rule a6 | rule p7 | rule p8 | rule C5 | rule a9 | rule alive_new | rule alive_stillp))
qed

lemma back_index_add_\<alpha>_proj:
  assumes "\<forall>(a, bs)\<in>set back_index. \<forall>b\<in>set bs. a = proj b"
  shows "\<forall>(a, bs)\<in>set (back_index_add_\<alpha> v back_index). \<forall>b\<in>set bs. a = proj b"
  using assms by (cases "find (\<lambda>(val, _). val = v) back_index") (auto simp: back_index_add_\<alpha>_def)

lemma back_index_add_\<beta>_proj:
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

lemma back_index_add_\<beta>_distinct_all_\<alpha>:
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

lemma back_index_all_\<beta>_add_\<beta>_other:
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

lemma back_index_all_\<beta>_add_\<beta>_same:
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

lemma back_index_add_\<alpha>_distinct_all_\<alpha>:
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

lemma wf_temporal_gc_PastI:
  "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) \<Longrightarrow>
   attrs (1 :: 2) = fv_tra \<alpha> \<Longrightarrow> attrs (2 :: 2) = fv_tra \<beta> \<Longrightarrow>
   (\<forall>(a, bs) \<in> set back_index. \<forall>b \<in> set bs. a = proj b) \<Longrightarrow>
   distinct (back_index_all_\<alpha> back_index) \<Longrightarrow>
   (\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
     Some ((inner, pseq)) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
         Some (sats) \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key
                     \<and> wf_Sats Temporal.Past (LB \<alpha>_key) proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
       | None \<Rightarrow> True)
       \<and> \<alpha>_key \<in> fst ` set back_index \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> LA \<alpha>_key i})
   | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> LA \<alpha>_key i} = {}) \<Longrightarrow>
   (\<forall>b j. (b, j) \<in> ooov\<beta> \<and> LB (proj b) j \<longrightarrow>
      (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats)) \<Longrightarrow>
   wf_temporal_gc Temporal.Past LB LA ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs back_index sats_seqs"
  by (auto simp add: wf_temporal_gc_Past_unfold)

lemma wf_Sats_insert_beta_in_sats:
  assumes wf:       "wf_Sats Temporal.Past L proj I obs ooov\<alpha> ooov\<beta> v sats"
      and pseq_inv: "set pseq = {j. (proj v, j) \<in> ooov\<alpha> \<and> LA j}"
      and pseq_dst: "distinct pseq"
      and wfobs:    "wf_obs_seq obs"
      and aivi:     "L i"
      and reach:    "\<And>q. i \<le> q \<Longrightarrow> tp_qualifies I obs i q \<Longrightarrow> \<forall>k. i < k \<and> k \<le> q \<longrightarrow> (proj v, k) \<in> ooov\<alpha> \<Longrightarrow>
                       \<forall>k. i < k \<and> k \<le> q \<longrightarrow> LA k"
  shows "wf_Sats Temporal.Past L proj I obs ooov\<alpha> (insert (v, i) ooov\<beta>) v
           (fst (insert_beta_in_sats sats Temporal.Past i I obs pseq))"
proof -
  let ?\<beta>' = "insert (v, i) ooov\<beta>"
  obtain res ov where cs: "compute_sat Temporal.Past i I obs pseq = (res, ov)"
    by (cases "compute_sat Temporal.Past i I obs pseq") auto
  have wf_act: "\<forall>s\<in>set (active sats). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s"
    using wf by (simp add: wf_Sats_Past_iff_guarded)
  have sorted_tp: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (active sats)" using wf by (simp add: wf_Sats_Past_iff_guarded)
  have nov: "\<not> overlap (active sats) Temporal.Past" using wf by (simp add: wf_Sats_Past_iff_guarded)
  have park_beta\<beta>_base: "\<forall>s\<in>set (parked sats). (v, beta_tp s) \<in> ooov\<beta>" using wf by (simp add: wf_Sats_Past_iff_guarded)
  have park_beta\<beta>': "\<forall>s\<in>set (parked sats). (v, beta_tp s) \<in> ?\<beta>'" using park_beta\<beta>_base by blast
  have eok_act': "\<forall>s\<in>set (active sats). sat_endpoints_ok Temporal.Past I obs s" using wf by (simp add: wf_Sats_Past_iff_guarded)
  have run_park': "\<forall>s\<in>set (parked sats). \<forall>k\<in>{beta_tp s + 1..sequence s}. (proj v, k) \<in> ooov\<alpha>" using wf by (simp add: wf_Sats_Past_iff_guarded)
  have c9_act: "\<forall>s\<in>set (active sats). \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>" using wf by (simp add: wf_Sats_Past_iff_guarded)
  have alive_act_base: "\<forall>s\<in>set (active sats). alive_act L s" using wf by (simp add: wf_Sats_Past_iff_guarded)
  have alive_park_base: "\<forall>s\<in>set (parked sats). alive_park L s" using wf by (simp add: wf_Sats_Past_iff_guarded)
  have c6_base': "\<forall>i' j. (v,i',j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<longrightarrow> L j \<longrightarrow>
       (if \<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j k
        then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
        else \<exists>s\<in>set (parked sats). beta_tp s = j)"
    using wf[unfolded wf_Sats_Past_iff_guarded] by blast
  have wf_act': "\<forall>s\<in>set (active sats). wf_Sat Temporal.Past proj I obs ooov\<alpha> ?\<beta>' v s"
    using wf_act wf_Sat_insert_beta_any by blast
  have seq_eq_off: "\<And>i' j. j \<noteq> i \<Longrightarrow>
      ((v,i',j) \<in> SEQ proj ooov\<alpha> ?\<beta>') = ((v,i',j) \<in> SEQ proj ooov\<alpha> ooov\<beta>)"
    by (auto simp: SEQ_def)
  show ?thesis
  proof (cases res)
    case (Inl seq_val)
    have ov_empty: "ov = Empty" using cs Inl by (auto simp: compute_sat_def Let_def split: if_splits)
    have seq_eq: "seq_val = Seq i (up (get_pseq Temporal.Past i pseq))"
      using cs Inl by (auto simp: compute_sat_def Let_def split: if_splits)
    have beta_seq: "beta_tp seq_val = i" using seq_eq by simp
    let ?parked' = "sort_key beta_tp (parked sats @ [seq_val])"
    show ?thesis
    proof (cases "list_ex (\<lambda>s. beta_tp s = beta_tp seq_val) (parked sats)")
      case True
      then obtain s0 where s0: "s0 \<in> set (parked sats)" "beta_tp s0 = beta_tp seq_val"
        by (auto simp: list_ex_iff)
      have in\<beta>: "(v, i) \<in> ooov\<beta>" using park_beta\<beta>_base s0 beta_seq by metis
      have skip: "fst (insert_beta_in_sats sats Temporal.Past i I obs pseq) = sats"
        using cs Inl True by (simp add: insert_beta_in_sats_def insert_into_parked_def Let_def split: prod.split)
      show ?thesis unfolding skip insert_absorb[OF in\<beta>] by (rule wf)
    next
      case False
      have nd0: "\<not> list_ex (\<lambda>s. beta_tp s = beta_tp seq_val) (parked sats)" using False by simp
    have result_eq: "fst (insert_beta_in_sats sats Temporal.Past i I obs pseq) = Sats (active sats) ?parked'"
      using cs Inl by (simp add: insert_beta_in_sats_def insert_into_parked_def nd0 Let_def split: prod.split)
    have fresh': "\<forall>s\<in>set (parked sats). beta_tp s \<noteq> beta_tp seq_val" using nd0 by (auto simp: list_ex_iff)
    let ?ys = "parked sats @ [seq_val]"
    have set_parked'_eq: "set ?parked' = insert seq_val (set (parked sats))" by simp
    have cs_Inl: "compute_sat Temporal.Past i I obs pseq = (Inl seq_val, ov)" using cs Inl by simp
    have no_out_i: "\<not> (\<exists>k. (v,k,i) \<in> SEQ proj ooov\<alpha> ?\<beta>' \<and> tp_qualifies I obs i k)"
      by (rule compute_sat_Inl_no_out_alive[where proj=proj and v=v, OF cs_Inl wfobs pseq_inv pseq_dst reach])
    have c6': "\<forall>i' j. (v,i',j) \<in> SEQ proj ooov\<alpha> ?\<beta>' \<longrightarrow> L j \<longrightarrow>
                (if \<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ?\<beta>' \<and> tp_qualifies I obs j k
                 then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
                 else \<exists>s\<in>set ?parked'. beta_tp s = j)"
    proof (intro allI impI)
      fix i' j assume seqj: "(v,i',j) \<in> SEQ proj ooov\<alpha> ?\<beta>'" and aj: "L j"
      show "(if \<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ?\<beta>' \<and> tp_qualifies I obs j k
             then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
             else \<exists>s\<in>set ?parked'. beta_tp s = j)"
      proof (cases "j = i")
        case True
        have nocond: "\<not> (\<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ?\<beta>' \<and> tp_qualifies I obs j k)"
          using no_out_i True by simp
        have "seq_val \<in> set ?parked' \<and> beta_tp seq_val = j" using set_parked'_eq beta_seq True by simp
        hence "\<exists>s\<in>set ?parked'. beta_tp s = j" by blast
        thus ?thesis by (simp add: if_not_P[OF nocond])
      next
        case False
        have eq_tuple: "(v,i',j) \<in> SEQ proj ooov\<alpha> ooov\<beta>" using seqj seq_eq_off[OF False] by simp
        have cond_eq: "(\<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ?\<beta>' \<and> tp_qualifies I obs j k)
                     = (\<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j k)"
          using seq_eq_off[OF False] by blast
        from c6_base' eq_tuple aj
        have base: "(if \<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j k
                     then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
                     else \<exists>s\<in>set (parked sats). beta_tp s = j)" by blast
        show ?thesis
        proof (cases "\<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j k")
          case True
          with base have "\<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}" by simp
          thus ?thesis using True cond_eq by simp
        next
          case False
          with base have "\<exists>s\<in>set (parked sats). beta_tp s = j" by simp
          hence wpark': "\<exists>s\<in>set ?parked'. beta_tp s = j" using set_parked'_eq by auto
          have ncond': "\<not> (\<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ?\<beta>' \<and> tp_qualifies I obs j k)"
            using False cond_eq by simp
          from wpark' show ?thesis by (simp add: if_not_P[OF ncond'])
        qed
      qed
    qed
    have run_seqval: "\<forall>k\<in>{beta_tp seq_val + 1..sequence seq_val}. (proj v, k) \<in> ooov\<alpha>"
    proof -
      have sq: "seq_val = Seq i (up (get_pseq Temporal.Past i pseq))"
        using cs_Inl by (auto simp: compute_sat_def Let_def split: if_splits)
      show ?thesis unfolding sq Seq.sel using get_pseq_run_alpha_live[where proj=proj and v=v, OF pseq_inv]
        by (auto simp: Suc_le_eq)
    qed
    have c_run: "\<forall>s\<in>set ?parked'. \<forall>k\<in>{beta_tp s + 1..sequence s}. (proj v, k) \<in> ooov\<alpha>"
      using run_park' run_seqval set_parked'_eq by auto
    have c8_inl: "\<forall>s\<in>set ?parked'. (v, beta_tp s) \<in> ?\<beta>'"
      using park_beta\<beta>' set_parked'_eq beta_seq by auto
    have alive_park_res: "\<forall>s\<in>set ?parked'. alive_park L s"
    proof -
      have "alive_park L seq_val" using aivi beta_seq by (simp add: alive_park_def)
      thus ?thesis using alive_park_base set_parked'_eq by auto
    qed
    have ord_act: "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) (active sats)"
      by (rule sorted_wrt_output_ordered[OF wf_act' sorted_tp nov wfobs])
    show ?thesis
      unfolding result_eq wf_Sats_Past_iff_guarded Sats.sel
      using wf_act' sorted_tp nov eok_act' c_run c8_inl c6' c9_act alive_act_base alive_park_res ord_act by blast
    qed
  next
    case (Inr lone)
    have cs_Inr: "compute_sat Temporal.Past i I obs pseq = (Inr lone, ov)" using cs Inr by simp
    have wf_lone': "wf_Sat Temporal.Past proj I obs ooov\<alpha> ?\<beta>' v lone"
      by (rule compute_sat_Inr_wf_Sat_alive[where proj=proj and v=v, OF cs_Inr wfobs pseq_inv pseq_dst reach])
    have wf_lone'_pr: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ?\<beta>' v lone"
      by (rule wf_lone')
    from compute_sat_Inr_shape[OF cs_Inr]
    have lone_shape: "lone = Sat i i (up (get_pseq Temporal.Past i pseq)) (low ov) (up ov)" by simp
    have lone_lt: "lowest_tp lone = i" and lone_ht: "highest_tp lone = i" by (simp_all add: lone_shape)
    have single': "highest_tp lone = lowest_tp lone" using lone_lt lone_ht by simp
    have ah_lone: "alive_act L lone" using aivi lone_lt lone_ht by (simp add: alive_act_def)
    have eok_lone: "sat_endpoints_ok Temporal.Past I obs lone"
    proof -
      let ?S = "up (get_pseq Temporal.Past i pseq)"
      from compute_sat_Inr_shape[OF cs_Inr]
      have ov_eq: "ov = qual_band I obs i (get_pseq Temporal.Past i pseq)" and lohi: "low ov \<le> up ov" by auto
      have gp: "get_pseq Temporal.Past i pseq = Range i ?S" by (simp add: get_pseq_def)
      have ne: "ov \<noteq> Empty" using cs_Inr by (auto simp: compute_sat_def Let_def split: if_splits)
      obtain lo hi where ov_R: "ov = Range lo hi" using ne by (cases ov) auto
      have qb: "qual_band I obs i (Ranges.Range i ?S) = Ranges.Range lo hi" using ov_eq gp ov_R by simp
      have lomem: "in_range lo (qual_band I obs i (Ranges.Range i ?S))"
        using qb qual_band_le[OF qb] by (simp add: in_range_def)
      have himem: "in_range hi (qual_band I obs i (Ranges.Range i ?S))"
        using qb qual_band_le[OF qb] by (simp add: in_range_def)
      have loi: "i \<le> lo" and hiS: "hi \<le> ?S"
        using qual_band_in_range[OF wfobs] lomem himem by (auto simp: in_range_def)
      show ?thesis unfolding sat_endpoints_ok_Past_def lone_shape Sat.sel using qb ov_R loi hiS lohi by auto
    qed
    have live_lone: "\<forall>k\<in>{lowest_tp lone + 1 .. lowest_out lone}. (proj v, k) \<in> ooov\<alpha>"
    proof -
      have ho_seq: "lowest_out lone \<le> up (get_pseq Temporal.Past i pseq)"
        using wf_lone' lone_shape by (auto simp: wf_Sat_def wf_Sat_pre_def)
      show ?thesis using lone_lt ho_seq get_pseq_run_alpha_live[where proj=proj and v=v, OF pseq_inv] by (auto simp: Suc_le_eq)
    qed
    have lone_out: "{lowest_out lone..highest_out lone}
          = {q. \<exists>j'. (v,q,j') \<in> SEQ proj ooov\<alpha> ?\<beta>' \<and> lowest_tp lone \<le> j' \<and> j' \<le> highest_tp lone \<and> tp_qualifies I obs j' q}"
      using wf_lone' by (simp add: wf_Sat_def)
    have lone_lohi: "lowest_out lone \<le> highest_out lone"
      using wf_lone' by (simp add: wf_Sat_def wf_Sat_pre_def)
    have cond_i: "\<exists>k. (v,k,i) \<in> SEQ proj ooov\<alpha> ?\<beta>' \<and> tp_qualifies I obs i k"
    proof -
      have "lowest_out lone \<in> {lowest_out lone..highest_out lone}" using lone_lohi by simp
      with lone_out obtain j' where
        H: "(v, lowest_out lone, j') \<in> SEQ proj ooov\<alpha> ?\<beta>' \<and> lowest_tp lone \<le> j' \<and> j' \<le> highest_tp lone \<and> tp_qualifies I obs j' (lowest_out lone)" by blast
      have "j' = i" using H lone_lt lone_ht by simp
      with H show ?thesis by auto
    qed
    have result_eq: "fst (insert_beta_in_sats sats Temporal.Past i I obs pseq)
                   = Sats (fst (insert_into_active_inner Temporal.Past (active sats) lone True)) (parked sats)"
      using cs_Inr by (simp add: insert_beta_in_sats_def insert_into_active_def Let_def split: prod.split)
    let ?conn = "map (\<lambda>sa. is_connected Temporal.Past lone sa \<or> is_connected Temporal.Past sa lone) (active sats)"
    show ?thesis
    proof (cases "list_all Not ?conn")
      case True
      have no_conn: "\<forall>s\<in>set (active sats). \<not> is_connected Temporal.Past lone s \<and> \<not> is_connected Temporal.Past s lone"
        using True by (auto simp: list_all_iff)
      have inner_eq: "fst (insert_into_active_inner Temporal.Past (active sats) lone True)
                    = sort_key highest_tp (active sats @ [lone])"
        using True by (simp add: insert_into_active_inner_def Let_def)
      have set_act'_eq: "set (sort_key highest_tp (active sats @ [lone])) = insert lone (set (active sats))" by simp
      have dr': "\<forall>s\<in>set (active sats). highest_tp lone < lowest_tp s \<or> highest_tp s < lowest_tp lone"
      proof
        fix s assume s_in: "s \<in> set (active sats)"
        have wfs': "wf_Sat Temporal.Past proj I obs ooov\<alpha> ?\<beta>' v s" using wf_act' s_in by blast
        have eoks: "sat_endpoints_ok Temporal.Past I obs s" using eok_act' s_in by blast
        have nc: "\<not> is_connected Temporal.Past lone s \<and> \<not> is_connected Temporal.Past s lone" using no_conn s_in by blast
        show "highest_tp lone < lowest_tp s \<or> highest_tp s < lowest_tp lone"
        proof (rule ccontr)
          assume "\<not> (highest_tp lone < lowest_tp s \<or> highest_tp s < lowest_tp lone)"
          hence reg: "\<not> (highest_tp lone < lowest_tp s \<or> highest_tp s < lowest_tp lone)" by simp
          from wf_Sat_region_overlap_imp_connected[OF wf_lone'_pr wfs' eok_lone eoks reg wfobs]
          have "is_connected Temporal.Past lone s \<or> is_connected Temporal.Past s lone" .
          with nc show False by blast
        qed
      qed
      from wf_Sats_insert_into_active_no_overlap_struct[OF wf_act' sorted_tp nov wf_lone'_pr no_conn dr']
      have c1: "\<forall>s\<in>set (sort_key highest_tp (active sats @ [lone])). wf_Sat Temporal.Past proj I obs ooov\<alpha> ?\<beta>' v s"
        and c2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (sort_key highest_tp (active sats @ [lone]))"
        and c4: "\<not> overlap (sort_key highest_tp (active sats @ [lone])) Temporal.Past" by auto
      have c6': "\<forall>i' j. (v,i',j) \<in> SEQ proj ooov\<alpha> ?\<beta>' \<longrightarrow> L j \<longrightarrow>
                  (if \<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ?\<beta>' \<and> tp_qualifies I obs j k
                   then \<exists>s\<in>set (sort_key highest_tp (active sats @ [lone])). j \<in> {lowest_tp s..highest_tp s}
                   else \<exists>s\<in>set (parked sats). beta_tp s = j)"
      proof (intro allI impI)
        fix i' j assume seqj: "(v,i',j) \<in> SEQ proj ooov\<alpha> ?\<beta>'" and aj: "L j"
        show "(if \<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ?\<beta>' \<and> tp_qualifies I obs j k
               then \<exists>s\<in>set (sort_key highest_tp (active sats @ [lone])). j \<in> {lowest_tp s..highest_tp s}
               else \<exists>s\<in>set (parked sats). beta_tp s = j)"
        proof (cases "j = i")
          case True
          have condj: "\<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ?\<beta>' \<and> tp_qualifies I obs j k" using cond_i True by simp
          have "lone \<in> set (sort_key highest_tp (active sats @ [lone])) \<and> j \<in> {lowest_tp lone..highest_tp lone}"
            using set_act'_eq lone_lt lone_ht True by simp
          hence "\<exists>s\<in>set (sort_key highest_tp (active sats @ [lone])). j \<in> {lowest_tp s..highest_tp s}" by blast
          thus ?thesis using condj by simp
        next
          case False
          have eq_tuple: "(v,i',j) \<in> SEQ proj ooov\<alpha> ooov\<beta>" using seqj seq_eq_off[OF False] by simp
          have cond_eq: "(\<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ?\<beta>' \<and> tp_qualifies I obs j k)
                       = (\<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j k)"
            using seq_eq_off[OF False] by blast
          from c6_base' eq_tuple aj
          have base: "(if \<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j k
                       then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
                       else \<exists>s\<in>set (parked sats). beta_tp s = j)" by blast
          show ?thesis
          proof (cases "\<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j k")
            case True
            with base have "\<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}" by simp
            hence "\<exists>s\<in>set (sort_key highest_tp (active sats @ [lone])). j \<in> {lowest_tp s..highest_tp s}"
              using set_act'_eq by auto
            thus ?thesis using True cond_eq by simp
          next
            case False
            with base have wpark: "\<exists>s\<in>set (parked sats). beta_tp s = j" by simp
            have ncond': "\<not> (\<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ?\<beta>' \<and> tp_qualifies I obs j k)"
              using False cond_eq by simp
            from wpark show ?thesis by (simp add: if_not_P[OF ncond'])
          qed
        qed
      qed
      have c_eok: "\<forall>s\<in>set (sort_key highest_tp (active sats @ [lone])). sat_endpoints_ok Temporal.Past I obs s"
        using eok_act' eok_lone set_act'_eq by auto
      have c9no: "\<forall>s\<in>set (sort_key highest_tp (active sats @ [lone])). \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>"
        using c9_act live_lone set_act'_eq by auto
      have alive_act_res: "\<forall>s\<in>set (sort_key highest_tp (active sats @ [lone])). alive_act L s"
      proof -
        have "alive_act L lone" by (rule ah_lone)
        thus ?thesis using alive_act_base set_act'_eq by auto
      qed
      have ord_act: "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) (sort_key highest_tp (active sats @ [lone]))"
        by (rule sorted_wrt_output_ordered[OF c1 c2 c4 wfobs])
      show ?thesis
        unfolding result_eq inner_eq wf_Sats_Past_iff_guarded Sats.sel
        using c1 c2 c4 c_eok run_park' park_beta\<beta>' c6' c9no alive_act_res alive_park_base ord_act by blast
    next
      case False
      have conn_ex: "\<exists>s\<in>set (active sats). is_connected Temporal.Past lone s \<or> is_connected Temporal.Past s lone"
        using False by (auto simp: list_all_iff)
      have inner_eq: "fst (insert_into_active_inner Temporal.Past (active sats) lone True)
                    = fst (merge_sat_into_active Temporal.Past lone ?conn (active sats))"
        using False by (simp add: insert_into_active_inner_def Let_def)
      let ?mid = "map snd (takeWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats))))"
      have mid_sub: "set ?mid \<subseteq> set (active sats)"
      proof
        fix m assume "m \<in> set ?mid"
        then obtain b where "(b,m) \<in> set (takeWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats))))" by auto
        hence "(b,m) \<in> set (zip ?conn (active sats))" by (meson set_dropWhileD set_takeWhileD)
        thus "m \<in> set (active sats)" by (rule set_zip_rightD)
      qed
      have wf_mid': "\<forall>x\<in>set ?mid. wf_Sat Temporal.Past proj I obs ooov\<alpha> ?\<beta>' v x" using wf_act' mid_sub by blast
      have conn_mid: "\<forall>x\<in>set ?mid. is_connected Temporal.Past lone x \<or> is_connected Temporal.Past x lone"
      proof
        fix m assume "m \<in> set ?mid"
        then obtain b where bm: "(b,m) \<in> set (takeWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats))))" by auto
        from set_takeWhileD[OF bm] have bt: "b" and ind: "(b,m) \<in> set (dropWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats)))" by auto
        from ind set_dropWhile_subset have "(b,m) \<in> set (zip ?conn (active sats))" by fast
        then have "b = (is_connected Temporal.Past lone m \<or> is_connected Temporal.Past m lone)" by (rule in_zip_map_self)
        with bt show "is_connected Temporal.Past lone m \<or> is_connected Temporal.Past m lone" by simp
      qed
      have cc_wf: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ?\<beta>' v (fst (chain_merge Temporal.Past lone ?mid []))"
        by (rule chain_merge_wf[OF wf_lone'_pr wf_mid' conn_mid wfobs])
      from wf_Sats_insert_into_active_merge_struct[OF wf_act' sorted_tp nov cc_wf wf_lone'_pr wfobs conn_ex eok_lone eok_act']
      have c1: "\<forall>s\<in>set (fst (merge_sat_into_active Temporal.Past lone ?conn (active sats))). wf_Sat Temporal.Past proj I obs ooov\<alpha> ?\<beta>' v s"
        and c2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (fst (merge_sat_into_active Temporal.Past lone ?conn (active sats)))"
        and c4: "\<not> overlap (fst (merge_sat_into_active Temporal.Past lone ?conn (active sats))) Temporal.Past" by auto
      let ?res = "fst (merge_sat_into_active Temporal.Past lone ?conn (active sats))"
      let ?cc = "fst (chain_merge Temporal.Past lone ?mid [])"
      have meq: "?res = (map snd (takeWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats))))
                        @ [?cc]
                        @ (map snd (dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats)))))"
        by (simp add: merge_sat_into_active_def Let_def split: prod.split)
      let ?cc = "fst (chain_merge Temporal.Past lone ?mid [])"
      have meq: "?res = (map snd (takeWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats))))
                        @ [?cc]
                        @ (map snd (dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats)))))"
        by (simp add: merge_sat_into_active_def Let_def split: prod.split)
      have split3: "(map snd (takeWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats)))) @ ?mid
                  @ (map snd (dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats))))) = active sats"
        using active_split3[of ?conn "active sats"] by simp
      have cc_lt: "lowest_tp ?cc = fold min (map lowest_tp ?mid) (lowest_tp lone)" by (rule chain_merge_lowest_tp)
      have cc_ht: "highest_tp ?cc = fold max (map highest_tp ?mid) (highest_tp lone)" by (rule chain_merge_highest_tp)
      have alive_cc_ht: "alive_act L ?cc"
      proof (rule alive_act_widen[OF ah_lone])
        show "lowest_tp ?cc \<le> lowest_tp lone" using cc_lt fold_min_le_base[of "map lowest_tp ?mid" "lowest_tp lone"] by simp
        show "highest_tp lone \<le> highest_tp ?cc" using cc_ht fold_max_ge_base[of "highest_tp lone" "map highest_tp ?mid"] by simp
      qed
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
      have c6': "\<forall>i' j. (v,i',j) \<in> SEQ proj ooov\<alpha> ?\<beta>' \<longrightarrow> L j \<longrightarrow>
                  (if \<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ?\<beta>' \<and> tp_qualifies I obs j k
                   then \<exists>s\<in>set ?res. j \<in> {lowest_tp s..highest_tp s}
                   else \<exists>s\<in>set (parked sats). beta_tp s = j)"
      proof (intro allI impI)
        fix i' j assume seqj: "(v,i',j) \<in> SEQ proj ooov\<alpha> ?\<beta>'" and aj: "L j"
        show "(if \<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ?\<beta>' \<and> tp_qualifies I obs j k
               then \<exists>s\<in>set ?res. j \<in> {lowest_tp s..highest_tp s}
               else \<exists>s\<in>set (parked sats). beta_tp s = j)"
        proof (cases "j = i")
          case True
          have condj: "\<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ?\<beta>' \<and> tp_qualifies I obs j k" using cond_i True by simp
          have "\<exists>s\<in>set ?res. j \<in> {lowest_tp s..highest_tp s}" using reg_lift True by blast
          thus ?thesis using condj by simp
        next
          case False
          have eq_tuple: "(v,i',j) \<in> SEQ proj ooov\<alpha> ooov\<beta>" using seqj seq_eq_off[OF False] by simp
          have cond_eq: "(\<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ?\<beta>' \<and> tp_qualifies I obs j k)
                       = (\<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j k)"
            using seq_eq_off[OF False] by blast
          from c6_base' eq_tuple aj
          have base: "(if \<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j k
                       then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
                       else \<exists>s\<in>set (parked sats). beta_tp s = j)" by blast
          show ?thesis
          proof (cases "\<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j k")
            case True
            with base have "\<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}" by simp
            hence "\<exists>s\<in>set ?res. j \<in> {lowest_tp s..highest_tp s}" using reg_lift by auto
            thus ?thesis using True cond_eq by simp
          next
            case False
            with base have wpark: "\<exists>s\<in>set (parked sats). beta_tp s = j" by simp
            have ncond': "\<not> (\<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ?\<beta>' \<and> tp_qualifies I obs j k)"
              using False cond_eq by simp
            from wpark show ?thesis by (simp add: if_not_P[OF ncond'])
          qed
        qed
      qed
      have eok_mid: "\<forall>e\<in>insert lone (set ?mid). sat_endpoints_ok Temporal.Past I obs e"
        using eok_lone eok_act' mid_sub by auto
      have eok_cc: "sat_endpoints_ok Temporal.Past I obs ?cc"
        by (rule chain_merge_endpoints[OF wfobs cc_wf eok_mid])
      have c_eok: "\<forall>s\<in>set ?res. sat_endpoints_ok Temporal.Past I obs s"
        unfolding meq using eok_act' eok_cc
        by (auto dest!: set_zip_rightD set_takeWhileD set_dropWhile_subset[THEN subsetD])
      have c9mrg: "\<forall>s\<in>set (fst (merge_sat_into_active Temporal.Past lone ?conn (active sats))). \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>"
      proof -
        let ?preM = "map snd (takeWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats)))"
        let ?postM = "map snd (dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats))))"
        have meq_h: "fst (merge_sat_into_active Temporal.Past lone ?conn (active sats)) = ?preM @ [fst (chain_merge Temporal.Past lone ?mid [])] @ ?postM"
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
        have live_mid: "\<forall>s\<in>set ?mid. \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>" using c9_act mid_sub by blast
        have live_cc: "\<forall>k\<in>{lowest_tp (fst (chain_merge Temporal.Past lone ?mid [])) + 1 .. lowest_out (fst (chain_merge Temporal.Past lone ?mid []))}. (proj v, k) \<in> ooov\<alpha>"
          by (rule chain_merge_run_covered[where proj=proj and v=v, OF live_lone live_mid])
        show ?thesis unfolding meq_h using c9_act live_cc pre_sub post_sub by auto
      qed
      have alive_act_res: "\<forall>s\<in>set ?res. alive_act L s"
      proof -
        have alive_cc: "alive_act L ?cc" by (rule alive_cc_ht)
        let ?preM = "map snd (takeWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats)))"
        let ?postM = "map snd (dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats))))"
        have sp: "?preM @ ?mid @ ?postM = active sats" using active_split3[of ?conn "active sats"] by simp
        have pre_sub: "set ?preM \<subseteq> set (active sats)" using sp
          by (metis map_snd_takeWhile_zip_neg_id set_takeWhileD subsetI)
        have post_sub: "set ?postM \<subseteq> set (active sats)" using sp
          by (metis (no_types, lifting) Un_iff set_append subsetI)
        show ?thesis unfolding meq using alive_act_base alive_cc pre_sub post_sub by auto
      qed
      have ord_act: "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) ?res"
        by (rule sorted_wrt_output_ordered[OF c1 c2 c4 wfobs])
      show ?thesis
        unfolding result_eq inner_eq wf_Sats_Past_iff_guarded Sats.sel
        using c1 c2 c4 c_eok run_park' park_beta\<beta>' c6' c9mrg alive_act_res alive_park_base ord_act by blast
    qed
  qed
qed

lemma wf_temporal_gc_Past_insert_alpha:
  assumes wf: "wf_temporal_gc Temporal.Past LB LA ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs back_index sats_seqs"
      and aivi: "LA v i"
      and Sobs: "wf_obs_seq obs"
      and pmax: "\<And>inner pseq b sats. sats_seqs v = Some (inner, pseq) \<Longrightarrow> inner b = Some sats \<Longrightarrow>
                   parked_nq proj ooov\<alpha> I obs b sats"
      and newlive: "\<And>b tp q. proj b = v \<Longrightarrow> tp \<le> q \<Longrightarrow> \<not> tp_fails I obs tp q \<Longrightarrow>
                       (\<forall>k\<in>{tp+1..<q+1}. (proj b,k) \<in> insert (v, i) ooov\<alpha>) \<Longrightarrow> \<not> (\<forall>k\<in>{tp+1..<q+1}. (proj b,k) \<in> ooov\<alpha>) \<Longrightarrow>
                       \<forall>k. tp < k \<and> k \<le> q \<longrightarrow> LA v k"
  shows "wf_temporal_gc Temporal.Past LB LA (insert (v, i) ooov\<alpha>) ooov\<beta> \<alpha> \<beta> proj I obs attrs (back_index_add_\<alpha> v back_index)
           (fst (insert_alpha Temporal.Past v i obs I (back_index_add_\<alpha> v back_index) sats_seqs))"
proof -
  let ?\<alpha>' = "insert (v, i) ooov\<alpha>"
  let ?bi' = "back_index_add_\<alpha> v back_index"
  let ?ss' = "fst (insert_alpha Temporal.Past v i obs I ?bi' sats_seqs)"
  from wf[unfolded wf_temporal_gc_Past_unfold] have S3: "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)"
    and S5: "attrs 1 = fv_tra \<alpha>" and S6: "attrs 2 = fv_tra \<beta>"
    and BI1: "\<forall>(a, bs)\<in>set back_index. \<forall>b\<in>set bs. a = proj b"
    and DBA: "distinct (back_index_all_\<alpha> back_index)" by auto+
  from wf[unfolded wf_temporal_gc_Past_unfold] have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Past (LB \<alpha>_key) proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> LA \<alpha>_key i})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> LA \<alpha>_key i} = {}" by auto
  have BI1': "\<forall>(a, bs)\<in>set ?bi'. \<forall>b\<in>set bs. a = proj b" by (rule back_index_add_\<alpha>_proj[OF BI1])
  have DBA': "distinct (back_index_all_\<alpha> ?bi')" by (rule back_index_add_\<alpha>_distinct_all_\<alpha>[OF DBA])
  have vbi': "v \<in> fst ` set ?bi'" by (simp add: back_index_add_\<alpha>_dom)
  have PK': "\<forall>\<alpha>_key \<beta>_key. case ?ss' \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Past (LB \<alpha>_key) proj I obs?\<alpha>' ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set ?bi'
        \<and> set (back_index_all_\<beta> \<alpha>_key ?bi') = dom inner \<and> (set pseq = {k. (\<alpha>_key, k) \<in> ?\<alpha>' \<and> LA \<alpha>_key k})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set ?bi' \<and> {k. (\<alpha>_key, k) \<in> ?\<alpha>' \<and> LA \<alpha>_key k} = {}"
  proof (intro allI)
    fix \<alpha>_key \<beta>_key
    show "case ?ss' \<alpha>_key of
        Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
          Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Past (LB \<alpha>_key) proj I obs?\<alpha>' ooov\<beta> \<beta>_key sats
        | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set ?bi'
          \<and> set (back_index_all_\<beta> \<alpha>_key ?bi') = dom inner \<and> (set pseq = {k. (\<alpha>_key, k) \<in> ?\<alpha>' \<and> LA \<alpha>_key k})
      | None \<Rightarrow> \<alpha>_key \<notin> fst ` set ?bi' \<and> {k. (\<alpha>_key, k) \<in> ?\<alpha>' \<and> LA \<alpha>_key k} = {}"
    proof (cases "\<alpha>_key = v")
      case False
      have ss'_eq: "?ss' \<alpha>_key = sats_seqs \<alpha>_key"
        using False by (auto simp: insert_alpha_def Let_def case_prod_beta split: option.splits)
      have bieq: "(\<alpha>_key \<in> fst ` set ?bi') = (\<alpha>_key \<in> fst ` set back_index)"
        using False by (simp add: back_index_add_\<alpha>_dom)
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
            Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Past (LB \<alpha>_key) proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
          | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
            \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> LA \<alpha>_key i})"
          using PKin[rule_format, of \<alpha>_key \<beta>_key] sq by simp
        have ic': "case inner \<beta>_key of
            Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Past (LB \<alpha>_key) proj I obs?\<alpha>' ooov\<beta> \<beta>_key sats
          | None \<Rightarrow> True"
        proof (cases "inner \<beta>_key")
          case None thus ?thesis by simp
        next
          case (Some sats)
          have base: "\<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Past (LB \<alpha>_key) proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats"
            using key Some by (auto split: option.splits)
          have "wf_Sats Temporal.Past (LB \<alpha>_key) proj I obs?\<alpha>' ooov\<beta> \<beta>_key sats = wf_Sats Temporal.Past (LB \<alpha>_key) proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats"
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
        define g where "g = (\<lambda>\<beta>. fst (update_alpha_sats Temporal.Past (case inner_map \<beta> of None \<Rightarrow> Sats [] [] | Some x \<Rightarrow> x) (List.insert i pseq) obs I))"
        have ss'v: "?ss' v = Some (map_of (map (\<lambda>\<beta>. (\<beta>, g \<beta>)) (back_index_all_\<beta> v back_index)), List.insert i pseq)"
          using sq by (simp add: insert_alpha_def Let_def case_prod_beta g_def comp_def)
        have vkey: "distinct pseq \<and> (case inner_map \<beta>_key of
            Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> v = proj \<beta>_key \<and> wf_Sats Temporal.Past (LB v) proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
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
            Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> v = proj \<beta>_key \<and> wf_Sats Temporal.Past (LB v) proj I obs?\<alpha>' ooov\<beta> \<beta>_key sats
          | None \<Rightarrow> True"
        proof (cases "\<beta>_key \<in> set (back_index_all_\<beta> v back_index)")
          case True
          hence "\<beta>_key \<in> dom inner_map" using dompk by simp
          then obtain sats where ims: "inner_map \<beta>_key = Some sats" by auto
          have base: "\<beta>_key \<in> fst ` ooov\<beta> \<and> v = proj \<beta>_key \<and> wf_Sats Temporal.Past (LB v) proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats"
            using vkey ims by (auto split: option.splits)
          have p\<beta>: "v = proj \<beta>_key" using base by simp
          have wfs: "wf_Sats Temporal.Past (LB v) proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats" using base by blast
          have invv: "set (List.insert i pseq) = {k. (proj \<beta>_key, k) \<in> ?\<alpha>' \<and> LA v k}"
            using setpseq p\<beta> by simp
          have gval: "g \<beta>_key = fst (update_alpha_sats Temporal.Past sats (List.insert i pseq) obs I)"
            using ims by (simp add: g_def)
          have "wf_Sats Temporal.Past (LB v) proj I obs?\<alpha>' ooov\<beta> \<beta>_key (g \<beta>_key)"
            unfolding gval by (rule wf_Sats_update_alpha_sats[OF Sobs wfs pmax[OF sq ims] invv dpseq subset_insertI newlive[OF p\<beta>[symmetric]]])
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
    using wf[unfolded wf_temporal_gc_Past_unfold] by blast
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
      define g where "g = (\<lambda>\<beta>. fst (update_alpha_sats Temporal.Past (case inner_b \<beta> of None \<Rightarrow> Sats [] [] | Some x \<Rightarrow> x) (List.insert i pseq_b) obs I))"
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
    by (rule wf_temporal_gc_PastI[OF S3 S5 S6 BI1' DBA' PK' NEW'])
qed

lemma wf_temporal_gc_Past_insert_beta:
  assumes wf: "wf_temporal_gc Temporal.Past LB LA ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs back_index sats_seqs"
      and aivi: "LB (proj v) i"
      and Sobs: "wf_obs_seq obs"
      and reach: "\<And>q. i \<le> q \<Longrightarrow> tp_qualifies I obs i q \<Longrightarrow> \<forall>k. i < k \<and> k \<le> q \<longrightarrow> (proj v, k) \<in> ooov\<alpha> \<Longrightarrow>
                    \<forall>k. i < k \<and> k \<le> q \<longrightarrow> LA (proj v) k"
  shows "wf_temporal_gc Temporal.Past LB LA ooov\<alpha> (insert (v, i) ooov\<beta>) \<alpha> \<beta> proj I obs attrs (back_index_add_\<beta> (proj v) v back_index)
           (fst (insert_beta Temporal.Past (proj v) v i I obs sats_seqs))"
proof -
  let ?\<beta>' = "insert (v, i) ooov\<beta>"
  let ?bi' = "back_index_add_\<beta> (proj v) v back_index"
  let ?ss' = "fst (insert_beta Temporal.Past (proj v) v i I obs sats_seqs)"
  from wf[unfolded wf_temporal_gc_Past_unfold] have S3: "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)"
    and S5: "attrs 1 = fv_tra \<alpha>" and S6: "attrs 2 = fv_tra \<beta>"
    and BI1: "\<forall>(a, bs)\<in>set back_index. \<forall>b\<in>set bs. a = proj b"
    and DBA: "distinct (back_index_all_\<alpha> back_index)" by auto+
  from wf[unfolded wf_temporal_gc_Past_unfold] have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Past (LB \<alpha>_key) proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> LA \<alpha>_key i})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> LA \<alpha>_key i} = {}" by auto
  have GLB: "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> LB (proj b) j \<longrightarrow>
       (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats)"
    using wf[unfolded wf_temporal_gc_Past_unfold] by blast
  have BI1': "\<forall>(a, bs)\<in>set ?bi'. \<forall>b\<in>set bs. a = proj b" by (rule back_index_add_\<beta>_proj[OF BI1 refl])
  have DBA': "distinct (back_index_all_\<alpha> ?bi')" by (rule back_index_add_\<beta>_distinct_all_\<alpha>[OF DBA])
  have vbi': "proj v \<in> fst ` set ?bi'" by (simp add: fst_set_back_index_add_\<beta>)
  have PK': "\<forall>\<alpha>_key \<beta>_key. case ?ss' \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ?\<beta>' \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Past (LB \<alpha>_key) proj I obs ooov\<alpha> ?\<beta>' \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set ?bi'
        \<and> set (back_index_all_\<beta> \<alpha>_key ?bi') = dom inner \<and> (set pseq = {k. (\<alpha>_key, k) \<in> ooov\<alpha> \<and> LA \<alpha>_key k})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set ?bi' \<and> {k. (\<alpha>_key, k) \<in> ooov\<alpha> \<and> LA \<alpha>_key k} = {}"
  proof (intro allI)
    fix \<alpha>_key \<beta>_key
    show "case ?ss' \<alpha>_key of
        Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
          Some sats \<Rightarrow> \<beta>_key \<in> fst ` ?\<beta>' \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Past (LB \<alpha>_key) proj I obs ooov\<alpha> ?\<beta>' \<beta>_key sats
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
        using False by (rule back_index_all_\<beta>_add_\<beta>_other)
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
            Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Past (LB \<alpha>_key) proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
          | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
            \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> LA \<alpha>_key i})"
          using PKin[rule_format, of \<alpha>_key \<beta>_key] sq by simp
        have ic': "case inner \<beta>_key of
            Some sats \<Rightarrow> \<beta>_key \<in> fst ` ?\<beta>' \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Past (LB \<alpha>_key) proj I obs ooov\<alpha> ?\<beta>' \<beta>_key sats
          | None \<Rightarrow> True"
        proof (cases "inner \<beta>_key")
          case None thus ?thesis by simp
        next
          case (Some sats)
          have base: "\<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Past (LB \<alpha>_key) proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats"
            using key Some by (auto split: option.splits)
          have bne: "\<beta>_key \<noteq> v" using base False by auto
          have "wf_Sats Temporal.Past (LB \<alpha>_key) proj I obs ooov\<alpha> ?\<beta>' \<beta>_key sats = wf_Sats Temporal.Past (LB \<alpha>_key) proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats"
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
            with GLB \<open>(v, j) \<in> ooov\<beta>\<close> obtain inn ps st where "sats_seqs (proj v) = Some (inn, ps)" by blast
            thus False using None by simp
          qed
        qed
        have wfbase: "wf_Sats Temporal.Past (LB (proj v)) proj I obs ooov\<alpha> ooov\<beta> v (Sats [] [])"
          by (rule wf_Sats_empty_no_alive_beta[OF nob])
        have empty\<alpha>: "{k. (proj v, k) \<in> ooov\<alpha> \<and> LA (proj v) k} = {}"
          using PKin[rule_format, of "proj v" v] None by auto
        have pinv: "set [] = {j. (proj v, j) \<in> ooov\<alpha> \<and> LA (proj v) j}" using empty\<alpha> by simp
        let ?sats' = "fst (insert_beta_in_sats (Sats [] []) Temporal.Past i I obs [])"
        have heart: "wf_Sats Temporal.Past (LB (proj v)) proj I obs ooov\<alpha> ?\<beta>' v ?sats'"
          by (rule wf_Sats_insert_beta_in_sats[OF wfbase pinv _ Sobs aivi reach]) simp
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
          using back_index_all_\<beta>_add_\<beta>_same[of "proj v" v back_index] all\<beta> by simp
        have setp: "set [] = {k. (proj v, k) \<in> ooov\<alpha> \<and> LA (proj v) k}" using empty\<alpha> by simp
        have innerc: "case ((Map.empty)(v \<mapsto> ?sats')) \<beta>_key of
            Some sats \<Rightarrow> \<beta>_key \<in> fst ` ?\<beta>' \<and> proj v = proj \<beta>_key \<and> wf_Sats Temporal.Past (LB (proj v)) proj I obs ooov\<alpha> ?\<beta>' \<beta>_key sats
          | None \<Rightarrow> True"
        proof (cases "\<beta>_key = v")
          case True
          have "wf_Sats Temporal.Past (LB (proj v)) proj I obs ooov\<alpha> ?\<beta>' v ?sats'" by (rule heart)
          thus ?thesis using True by simp
        next
          case False thus ?thesis by simp
        qed
        show ?thesis unfolding \<alpha>v ss'v option.case prod.case using setp innerc vbi' g1 by simp
      next
        case (Some a)
        obtain inner_map pseq where sq: "sats_seqs (proj v) = Some (inner_map, pseq)" using Some by (cases a) auto
        have vkey: "distinct pseq \<and> (case inner_map v of
            Some sats \<Rightarrow> v \<in> fst ` ooov\<beta> \<and> proj v = proj v \<and> wf_Sats Temporal.Past (LB (proj v)) proj I obs ooov\<alpha> ooov\<beta> v sats
          | None \<Rightarrow> True) \<and> proj v \<in> fst ` set back_index
            \<and> set (back_index_all_\<beta> (proj v) back_index) = dom inner_map \<and> (set pseq = {i. (proj v, i) \<in> ooov\<alpha> \<and> LA (proj v) i})"
          using PKin[rule_format, of "proj v" v] sq by simp
        have dpseq: "distinct pseq" using vkey by simp
        have dompk: "set (back_index_all_\<beta> (proj v) back_index) = dom inner_map" using vkey by simp
        have pinv: "set pseq = {j. (proj v, j) \<in> ooov\<alpha> \<and> LA (proj v) j}" using vkey by simp
        let ?base = "case inner_map v of Some s \<Rightarrow> s | None \<Rightarrow> Sats [] []"
        let ?sats' = "fst (insert_beta_in_sats ?base Temporal.Past i I obs pseq)"
        have wfbase: "wf_Sats Temporal.Past (LB (proj v)) proj I obs ooov\<alpha> ooov\<beta> v ?base"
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
          hence "wf_Sats Temporal.Past (LB (proj v)) proj I obs ooov\<alpha> ooov\<beta> v (Sats [] [])"
            by (rule wf_Sats_empty_no_alive_beta)
          thus ?thesis using None by simp
        next
          case (Some s)
          have "wf_Sats Temporal.Past (LB (proj v)) proj I obs ooov\<alpha> ooov\<beta> v s" using vkey Some by (auto split: option.splits)
          thus ?thesis using Some by simp
        qed
        have heart: "wf_Sats Temporal.Past (LB (proj v)) proj I obs ooov\<alpha> ?\<beta>' v ?sats'"
          by (rule wf_Sats_insert_beta_in_sats[OF wfbase pinv dpseq Sobs aivi reach])
        have ss'v: "?ss' (proj v) = Some (inner_map(v \<mapsto> ?sats'), pseq)"
          using sq by (simp add: insert_beta_def Let_def case_prod_beta)
        have g1: "set (back_index_all_\<beta> (proj v) ?bi') = dom (inner_map(v \<mapsto> ?sats'))"
        proof -
          have "set (back_index_all_\<beta> (proj v) ?bi') = insert v (set (back_index_all_\<beta> (proj v) back_index))"
            by (rule back_index_all_\<beta>_add_\<beta>_same)
          also have "\<dots> = insert v (dom inner_map)" using dompk by simp
          also have "\<dots> = dom (inner_map(v \<mapsto> ?sats'))" by simp
          finally show ?thesis .
        qed
        have innerc: "case (inner_map(v \<mapsto> ?sats')) \<beta>_key of
            Some sats \<Rightarrow> \<beta>_key \<in> fst ` ?\<beta>' \<and> proj v = proj \<beta>_key \<and> wf_Sats Temporal.Past (LB (proj v)) proj I obs ooov\<alpha> ?\<beta>' \<beta>_key sats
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
            have base: "\<beta>_key \<in> fst ` ooov\<beta> \<and> proj v = proj \<beta>_key \<and> wf_Sats Temporal.Past (LB (proj v)) proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats"
              using PKin[rule_format, of "proj v" \<beta>_key] sq Some by (auto split: option.splits)
            have "wf_Sats Temporal.Past (LB (proj v)) proj I obs ooov\<alpha> ?\<beta>' \<beta>_key sats = wf_Sats Temporal.Past (LB (proj v)) proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats"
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
        have ss'v: "?ss' (proj v) = Some (inner_map(v \<mapsto> fst (insert_beta_in_sats (case inner_map v of Some s \<Rightarrow> s | None \<Rightarrow> Sats [] []) Temporal.Past i I obs pseq)), pseq)"
          using sqv by (simp add: insert_beta_def Let_def case_prod_beta)
        have "(inner_map(v \<mapsto> fst (insert_beta_in_sats (case inner_map v of Some s \<Rightarrow> s | None \<Rightarrow> Sats [] []) Temporal.Past i I obs pseq))) b \<noteq> None"
          using innb iev by (cases "b = v") auto
        thus ?thesis using ss'v True by auto
      qed
    qed
  qed
  show ?thesis
    by (rule wf_temporal_gc_PastI[OF S3 S5 S6 BI1' DBA' PK' GLB'])
qed

lemma wf_temporal_gc_Past_insert_time:
  assumes wf:     "wf_temporal_gc Temporal.Past LB LA ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs back_index sats_seqs"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and afroz:  "\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow>
                     (\<forall>s\<in>set (active sats). ts_frozen proj I obs obs' ooov\<alpha> \<beta>_key s)"
      and pseqmax: "\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow>
                     parked_ts_bound proj ooov\<alpha> I obs' \<beta>_key sats"
      and Sobs:   "wf_obs_seq obs"
  shows "wf_temporal_gc Temporal.Past LB LA ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs' attrs back_index
           (fst (insert_time Temporal.Past tp obs' I back_index sats_seqs))"
proof -
  let ?ss' = "fst (insert_time Temporal.Past tp obs' I back_index sats_seqs)"
  from wf[unfolded wf_temporal_gc_Past_unfold] have S3: "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)"
    and S5: "attrs 1 = fv_tra \<alpha>" and S6: "attrs 2 = fv_tra \<beta>"
    and BI1: "\<forall>(a, bs)\<in>set back_index. \<forall>b\<in>set bs. a = proj b"
    and DBA: "distinct (back_index_all_\<alpha> back_index)" by auto+
  from wf[unfolded wf_temporal_gc_Past_unfold] have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Past (LB \<alpha>_key) proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> LA \<alpha>_key i})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> LA \<alpha>_key i} = {}" by auto
  have Sobs': "wf_obs_seq obs'" unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF Sobs notlit tslo tshi])
  have PK': "\<forall>\<alpha>_key \<beta>_key. case ?ss' \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Past (LB \<alpha>_key) proj I obs' ooov\<alpha> ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> LA \<alpha>_key i})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> LA \<alpha>_key i} = {}"
  proof (intro allI)
    fix \<alpha>_key \<beta>_key
    show "case ?ss' \<alpha>_key of
        Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
          Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Past (LB \<alpha>_key) proj I obs' ooov\<alpha> ooov\<beta> \<beta>_key sats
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
          Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Past (LB \<alpha>_key) proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
        | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
          \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> LA \<alpha>_key i})"
        using PKin[rule_format, of \<alpha>_key \<beta>_key] sq by simp
      have m\<alpha>: "\<alpha>_key \<in> fst ` set back_index" using key by simp
      have dompk: "set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner" using key by simp
      define inn where "inn = map_of (zip (back_index_all_\<beta> \<alpha>_key back_index)
              (map (\<lambda>\<beta>. fst (case inner \<beta> of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Past sats obs' I))
                   (back_index_all_\<beta> \<alpha>_key back_index)))"
      have look: "?ss' \<alpha>_key = Some (inn, pseq)"
        unfolding inn_def by (rule insert_time_lookup[where sats_seqs=sats_seqs and \<alpha>_key=\<alpha>_key, OF sq m\<alpha>])
      have domnew: "set (back_index_all_\<beta> \<alpha>_key back_index) = dom inn"
        unfolding inn_def by (simp add: dom_map_of_zip)
      have innerc: "case inn \<beta>_key of
          Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Past (LB \<alpha>_key) proj I obs' ooov\<alpha> ooov\<beta> \<beta>_key sats
        | None \<Rightarrow> True"
      proof (cases "\<beta>_key \<in> set (back_index_all_\<beta> \<alpha>_key back_index)")
        case True
        have iv: "inn \<beta>_key = Some (fst (case inner \<beta>_key of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Past sats obs' I))"
          unfolding inn_def using True by (simp add: map_of_zip_map)
        have "\<beta>_key \<in> dom inner" using True dompk by simp
        then obtain sats where ims: "inner \<beta>_key = Some sats" by auto
        have base: "\<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Past (LB \<alpha>_key) proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats"
          using key ims by (auto split: option.splits)
        have wfs: "wf_Sats Temporal.Past (LB \<alpha>_key) proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats" using base by blast
        have afz: "\<forall>s\<in>set (active sats). ts_frozen proj I obs obs' ooov\<alpha> \<beta>_key s" using afroz sq ims by blast
        have pm: "parked_ts_bound proj ooov\<alpha> I obs' \<beta>_key sats" by (rule pseqmax[rule_format, OF sq ims])
        have wfnew: "wf_Sats Temporal.Past (LB \<alpha>_key) proj I obs' ooov\<alpha> ooov\<beta> \<beta>_key (fst (update_sats_time Temporal.Past sats obs' I))"
          by (rule wf_Sats_update_sats_time[OF wfs obs' Sobs notlit tslo tshi afz pm])
        have iv2: "inn \<beta>_key = Some (fst (update_sats_time Temporal.Past sats obs' I))" using iv ims by simp
        show ?thesis using iv2 base wfnew by simp
      next
        case False
        have "inn \<beta>_key = None" unfolding inn_def using False by (simp add: map_of_zip_map)
        thus ?thesis by simp
      qed
      have "distinct pseq \<and> (case inn \<beta>_key of
          Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Past (LB \<alpha>_key) proj I obs' ooov\<alpha> ooov\<beta> \<beta>_key sats
        | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
          \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inn \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> LA \<alpha>_key i})"
        using key innerc m\<alpha> domnew by blast
      thus ?thesis unfolding look by simp
    qed
  qed
  have OLDdt: "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> LB (proj b) j \<longrightarrow>
       (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats)"
    using wf[unfolded wf_temporal_gc_Past_unfold] by blast
  have NEW': "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> LB (proj b) j \<longrightarrow>
       (\<exists>inner pseq sats. ?ss' (proj b) = Some (inner, pseq) \<and> inner b = Some sats)"
  proof (intro allI impI, elim conjE)
    fix b j assume bj: "(b, j) \<in> ooov\<beta>" and aj: "LB (proj b) j"
    from OLDdt bj aj obtain inner_b pseq_b sats_b where
      sqb: "sats_seqs (proj b) = Some (inner_b, pseq_b)" and innb: "inner_b b = Some sats_b" by blast
    have m\<alpha>b: "proj b \<in> fst ` set back_index" using PKin[rule_format, of "proj b" b] sqb by simp
    have dompk: "set (back_index_all_\<beta> (proj b) back_index) = dom inner_b" using PKin[rule_format, of "proj b" b] sqb by simp
    define inn where "inn = map_of (zip (back_index_all_\<beta> (proj b) back_index)
            (map (\<lambda>\<beta>. fst (case inner_b \<beta> of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Past sats obs' I))
                 (back_index_all_\<beta> (proj b) back_index)))"
    have look: "?ss' (proj b) = Some (inn, pseq_b)"
      unfolding inn_def by (rule insert_time_lookup[where sats_seqs=sats_seqs and \<alpha>_key="proj b", OF sqb m\<alpha>b])
    have "b \<in> dom inner_b" using innb by auto
    hence bin: "b \<in> set (back_index_all_\<beta> (proj b) back_index)" using dompk by simp
    have "inn b = Some (fst (case inner_b b of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Past sats obs' I))"
      unfolding inn_def using bin by (simp add: map_of_zip_map)
    hence "inn b = Some (fst (update_sats_time Temporal.Past sats_b obs' I))" using innb by simp
    thus "\<exists>inner pseq sats. ?ss' (proj b) = Some (inner, pseq) \<and> inner b = Some sats" using look by auto
  qed
  show ?thesis
    by (rule wf_temporal_gc_PastI[OF S3 S5 S6 BI1 DBA PK' NEW'])
qed

lemma active_out_imp_seq_gc:
  \<comment> \<open>\<Longrightarrow> direction from the live tier (uses only the FULL range\<subseteq>reachable conjunct of wf_Sat, via wf_Sat_range_reachable).\<close>
  assumes wf: "wf_Sats Temporal.Past L proj I obs ooov\<alpha> ooov\<beta> v sats"
      and s:  "s \<in> set (active sats)"
      and m1: "lowest_out s \<le> m" and m2: "m \<le> highest_out s"
  shows "\<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j m"
proof -
  have wfs: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s" using wf s by (simp add: wf_Sats_Past_iff_guarded)
  have "m \<in> {lowest_out s..highest_out s}" using m1 m2 by simp
  from wf_Sat_range_reachable[OF wfs this] show ?thesis by blast
qed

text \<open>A verdict of a live witness is among the outputs of an active record.\<close>

lemma seq_imp_active_out':
  assumes wf:  "wf_Sats Temporal.Past L proj I obs ooov\<alpha> ooov\<beta> v sats"
      and seq: "(v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta>"
      and ir:  "tp_qualifies I obs j m"
      and aj:  "L j"
  shows "\<exists>s\<in>set (active sats). lowest_out s \<le> m \<and> m \<le> highest_out s"
proof -
  from wf[unfolded wf_Sats_Past_iff_guarded]
  have cov: "\<forall>i j. (v, i, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<longrightarrow> L j \<longrightarrow>
      (if \<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j i'
       then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
       else \<exists>s\<in>set (parked sats). beta_tp s = j)" by blast
  have act: "\<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j i'" using seq ir by blast
  have "\<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}"
    using cov[rule_format, OF seq aj] act by simp
  then obtain s where s: "s \<in> set (active sats)" and jin: "j \<in> {lowest_tp s..highest_tp s}" by blast
  have wfs: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s" using wf s by (simp add: wf_Sats_Past_iff_guarded)
  have cov2: "\<forall>q j'. (v, q, j') \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> lowest_tp s \<le> j' \<and> j' \<le> highest_tp s \<and> tp_qualifies I obs j' q \<longrightarrow> q \<in> {lowest_out s..highest_out s}"
    using wfs by (auto simp add: wf_Sat_def)
  have jb: "lowest_tp s \<le> j \<and> j \<le> highest_tp s" using jin by simp
  have "m \<in> {lowest_out s..highest_out s}" using cov2 seq jb ir by blast
  thus ?thesis using s by auto
qed
lemma compute_sat_Inr_out_ge:
  assumes wfobs: "wf_obs_seq obs"
      and cs:    "compute_sat Temporal.Past tp I obs pseq = (Inr lone, ov)"
  shows "tp \<le> lowest_out lone"
proof -
  from compute_sat_Inr_shape[OF cs]
  have lone: "lone = Sat tp tp (up (get_pseq Temporal.Past tp pseq)) (low ov) (up ov)"
    and rov:  "ov = qual_band I obs tp (get_pseq Temporal.Past tp pseq)"
    and leo:  "low ov \<le> up ov" by auto
  have lo: "lowest_out lone = low ov" using lone by simp
  have ne: "ov \<noteq> Empty" using cs by (auto simp: compute_sat_def Let_def split: if_splits)
  have inov: "in_range (low ov) ov"
  proof (cases ov)
    case Empty thus ?thesis using ne by simp
  next
    case (Range l u) thus ?thesis using leo by (simp add: in_range_def)
  qed
  have inrun: "in_range (low ov) (get_pseq Temporal.Past tp pseq)"
    using inov unfolding rov by (simp add: qual_band_in_range[OF wfobs])
  obtain Y where gp: "get_pseq Temporal.Past tp pseq = Ranges.Range tp Y"
    by (auto simp: get_pseq_def Let_def)
  have "tp \<le> low ov" using inrun gp by (simp add: in_range_def)
  thus ?thesis using lo by simp
qed

lemma compute_sat_Inr_lonef:
  assumes wfobs: "wf_obs_seq obs"
      and cs:    "compute_sat Temporal.Past tp I obs pseq = (Inr lone, ov)"
  shows "lowest_tp lone \<le> lowest_out lone \<and> lowest_out lone \<le> highest_out lone \<and> highest_out lone \<le> seq lone"
proof -
  from compute_sat_Inr_shape[OF cs]
  have lone: "lone = Sat tp tp (up (get_pseq Temporal.Past tp pseq)) (low ov) (up ov)"
    and rov:  "ov = qual_band I obs tp (get_pseq Temporal.Past tp pseq)"
    and leo:  "low ov \<le> up ov" by auto
  have lt: "lowest_tp lone = tp" and so: "seq lone = up (get_pseq Temporal.Past tp pseq)"
    and lo: "lowest_out lone = low ov" and ho: "highest_out lone = up ov"
    using lone by simp_all
  have ge: "tp \<le> lowest_out lone" by (rule compute_sat_Inr_out_ge[OF wfobs cs])
  have ne: "ov \<noteq> Empty" using cs by (auto simp: compute_sat_def Let_def split: if_splits)
  have inov_up: "in_range (up ov) ov"
  proof (cases ov)
    case Empty thus ?thesis using ne by simp
  next
    case (Range l u) thus ?thesis using leo by (simp add: in_range_def)
  qed
  have inrun_up: "in_range (up ov) (get_pseq Temporal.Past tp pseq)"
    using inov_up unfolding rov by (simp add: qual_band_in_range[OF wfobs])
  obtain Y where gp: "get_pseq Temporal.Past tp pseq = Ranges.Range tp Y"
    by (auto simp: get_pseq_def Let_def)
  have upY: "up ov \<le> Y" using inrun_up gp by (simp add: in_range_def)
  have c1: "lowest_tp lone \<le> lowest_out lone" using lt ge by simp
  have c2: "lowest_out lone \<le> highest_out lone" using lo ho leo by simp
  have c3: "highest_out lone \<le> seq lone" using ho so gp upY by simp
  show ?thesis using c1 c2 c3 by simp
qed

lemma insert_into_active_inner_snd_is_filter_false:
  shows "\<exists>Q. snd (insert_into_active_inner Temporal.Past xs lone False)
           = filter Q [lowest_out lone ..< highest_out lone + 1]"
proof -
  define conn where "conn = (\<lambda>sa. is_connected Temporal.Past lone sa \<or> is_connected Temporal.Past sa lone)"
  show ?thesis
  proof (cases "list_all Not (map conn xs)")
    case True
    have base: "snd (insert_into_active_inner Temporal.Past xs lone False) = []"
      using True by (simp add: insert_into_active_inner_def Let_def conn_def)
    show ?thesis by (rule exI[where x="\<lambda>_. False"]) (simp add: base)
  next
    case False
    have "snd (insert_into_active_inner Temporal.Past xs lone False)
        = snd (merge_sat_into_active Temporal.Past lone (map conn xs) xs)"
      using False by (simp add: insert_into_active_inner_def Let_def conn_def)
    also have "\<dots> = novel_output [lowest_out lone ..< highest_out lone + 1]
            (snd (chain_merge Temporal.Past lone
                 (map snd (takeWhile (\<lambda>(b, s). b) (dropWhile (\<lambda>(b, s). \<not> b) (zip (map conn xs) xs)))) []))"
      by (simp add: merge_sat_into_active_def Let_def case_prod_beta)
    finally have eq: "snd (insert_into_active_inner Temporal.Past xs lone False)
        = filter (\<lambda>i. i \<notin> set (snd (chain_merge Temporal.Past lone
             (map snd (takeWhile (\<lambda>(b, s). b) (dropWhile (\<lambda>(b, s). \<not> b) (zip (map conn xs) xs)))) [])))
            [lowest_out lone ..< highest_out lone + 1]"
      by (simp add: novel_output_def)
    from eq show ?thesis by blast
  qed
qed

lemma apply_updates_list_out_in_updates:
  "set (snd (apply_updates_list Temporal.Past base U res))
   \<subseteq> set res \<union> (\<Union>u\<in>set U. {lowest_out u .. highest_out u})"
proof (induction U arbitrary: base res)
  case Nil thus ?case by simp
next
  case (Cons u us)
  obtain b' o' where step: "insert_into_active_inner Temporal.Past base u False = (b', o')" by fastforce
  have o'sub: "set o' \<subseteq> {lowest_out u .. highest_out u}"
  proof -
    from insert_into_active_inner_snd_is_filter_false obtain Q
      where "snd (insert_into_active_inner Temporal.Past base u False) = filter Q [lowest_out u ..< highest_out u + 1]" by blast
    hence "o' = filter Q [lowest_out u ..< highest_out u + 1]" using step by simp
    thus ?thesis by auto
  qed
  have rec: "snd (apply_updates_list Temporal.Past base (u # us) res) = snd (apply_updates_list Temporal.Past b' us (res @ o'))"
    by (simp add: step case_prod_beta)
  have "set (snd (apply_updates_list Temporal.Past b' us (res @ o')))
        \<subseteq> set (res @ o') \<union> (\<Union>x\<in>set us. {lowest_out x .. highest_out x})"
    by (rule Cons.IH)
  also have "\<dots> \<subseteq> set res \<union> (\<Union>x\<in>set (u # us). {lowest_out x .. highest_out x})"
    using o'sub by auto
  finally show ?case using rec by simp
qed


lemma update_sats_time_out''_absorb:
  assumes bnd: "\<forall>s\<in>set aas. lowest_tp s \<le> lowest_out s \<and> lowest_out s \<le> highest_out s \<and> highest_out s \<le> seq s"
      and sp:  "split_on_opt_time_passive Temporal.Past pas [] [] [] obs I = (parked', unparked, out)"
      and sa:  "split_on_opt_time_active Temporal.Past aas [] [] [] obs I = (active', updated, out')"
      and au:  "apply_updates_list Temporal.Past active' (unparked @ updated) [] = (new_active, out'')"
  shows "set out'' \<subseteq> set out \<union> set out' \<union> (\<Union>s\<in>set aas. {lowest_out s..highest_out s})"
proof -
  have unp: "(\<Union>s\<in>set unparked. {lowest_out s..highest_out s}) = set out"
  proof -
    have "set (snd (snd (split_on_opt_time_passive Temporal.Past pas [] [] [] obs I)))
        = (\<Union>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Past pas [] [] [] obs I))). {lowest_out s..highest_out s})"
      by (rule split_passive_out_unparked_gen) simp
    thus ?thesis using sp by simp
  qed
  have upd: "(\<Union>s\<in>set updated. {lowest_out s..highest_out s})
           \<subseteq> (\<Union>s\<in>set aas. {lowest_out s..highest_out s}) \<union> set out'"
  proof -
    have "(\<Union>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Past aas [] [] [] obs I))). {lowest_out s..highest_out s})
        \<subseteq> (\<Union>s\<in>set []. {lowest_out s..highest_out s}) \<union> (\<Union>s\<in>set aas. {lowest_out s..highest_out s})
          \<union> set (snd (snd (split_on_opt_time_active Temporal.Past aas [] [] [] obs I)))"
      by (rule split_active_upd_reach[OF bnd])
    thus ?thesis using sa by simp
  qed
  have "set out'' \<subseteq> (\<Union>s\<in>set (unparked @ updated). {lowest_out s..highest_out s})"
    using apply_updates_list_out_in_updates[of active' "unparked @ updated" "[]"] au by simp
  also have "\<dots> = (\<Union>s\<in>set unparked. {lowest_out s..highest_out s}) \<union> (\<Union>s\<in>set updated. {lowest_out s..highest_out s})" by auto
  also have "\<dots> \<subseteq> set out \<union> set out' \<union> (\<Union>s\<in>set aas. {lowest_out s..highest_out s})"
    using unp upd by auto
  finally show ?thesis .
qed

lemma SINCE_mono:
  assumes "ooov\<alpha> \<subseteq> ooov\<alpha>'" and "ooov\<beta> \<subseteq> ooov\<beta>'"
  shows "SINCE I obs attrs ooov\<alpha> ooov\<beta> \<subseteq> SINCE I obs attrs ooov\<alpha>' ooov\<beta>'"
  using assms by (fastforce simp: SINCE_def)

lemma SINCE_obs_mono:
  assumes wfobs:  "wf_obs_seq obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
  shows "SINCE I obs attrs ooov\<alpha> ooov\<beta> \<subseteq> SINCE I (insert_into_obsseq tp ts obs) attrs ooov\<alpha> ooov\<beta>"
proof
  fix x assume "x \<in> SINCE I obs attrs ooov\<alpha> ooov\<beta>"
  then obtain v i j where x: "x = (v, i)" and j: "j \<le> i" "(v, j) \<in> ooov\<beta>"
      "\<forall>k\<in>{j+1..<i+1}. (perm_tuple (attrs 2) (attrs 1) v, k) \<in> ooov\<alpha>"
      "tp_qualifies I obs j i"
    by (auto simp: SINCE_def)
  have "tp_qualifies I (insert_into_obsseq tp ts obs) j i"
    using j(4) by (rule approximation_obs_mono[OF wfobs notlit tslo tshi])
  thus "x \<in> SINCE I (insert_into_obsseq tp ts obs) attrs ooov\<alpha> ooov\<beta>"
    using x j by (auto simp: SINCE_def)
qed

lemma get_pseq_run_maximal:
  assumes inv: "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and dist: "distinct pseq"
  shows "(proj v, up (get_pseq Temporal.Past tp pseq) + 1) \<notin> ooov\<alpha>"
proof
  assume mem: "(proj v, up (get_pseq Temporal.Past tp pseq) + 1) \<in> ooov\<alpha>"
  have run: "\<forall>k. tp < k \<and> k \<le> up (get_pseq Temporal.Past tp pseq) + 1 \<longrightarrow> (proj v, k) \<in> ooov\<alpha>"
  proof (intro allI impI, elim conjE)
    fix k assume tk: "tp < k" and ks: "k \<le> up (get_pseq Temporal.Past tp pseq) + 1"
    show "(proj v, k) \<in> ooov\<alpha>"
    proof (cases "k \<le> up (get_pseq Temporal.Past tp pseq)")
      case True show ?thesis by (rule get_pseq_run_alpha[where proj=proj and v=v, OF inv tk True])
    next
      case False with ks have "k = up (get_pseq Temporal.Past tp pseq) + 1" by simp
      with mem show ?thesis by simp
    qed
  qed
  have "up (get_pseq Temporal.Past tp pseq) + 1 \<le> up (get_pseq Temporal.Past tp pseq)"
    by (rule get_pseq_run_complete[where proj=proj and v=v, OF inv dist run])
  thus False by simp
qed

text \<open>A property \<open>C (highest_tp s) (seq s)\<close> of a record that only gets easier as the run end grows is
  closed under merging: the merged record's highest witness is that of one of the parts, and its run
  end is the longest.\<close>

lemma merge_sat_seqmax:
  assumes mono: "\<And>h a b. C h a \<Longrightarrow> a \<le> b \<Longrightarrow> C h b"
      and ca: "C (highest_tp a) (seq a)" and cb: "C (highest_tp b) (seq b)"
  shows "C (highest_tp (fst (merge_sat Temporal.Past a b))) (seq (fst (merge_sat Temporal.Past a b)))"
proof -
  have ha: "C (highest_tp a) (max (seq a) (seq b))" by (rule mono[OF ca]) simp
  have hb: "C (highest_tp b) (max (seq a) (seq b))" by (rule mono[OF cb]) simp
  have "highest_tp (fst (merge_sat Temporal.Past a b)) = highest_tp a \<or> highest_tp (fst (merge_sat Temporal.Past a b)) = highest_tp b"
    by (simp add: merge_sat_def Let_def max_def)
  moreover have "seq (fst (merge_sat Temporal.Past a b)) = max (seq a) (seq b)"
    by (simp add: merge_sat_def Let_def)
  ultimately show ?thesis using ha hb by auto
qed

lemma chain_merge_seqmax:
  assumes mono: "\<And>h a b. C h a \<Longrightarrow> a \<le> b \<Longrightarrow> C h b"
      and "C (highest_tp sat) (seq sat)"
      and "\<forall>s\<in>set xs. C (highest_tp s) (seq s)"
  shows "C (highest_tp (fst (chain_merge Temporal.Past sat xs acc))) (seq (fst (chain_merge Temporal.Past sat xs acc)))"
  using assms(2,3)
proof (induct xs arbitrary: sat acc)
  case Nil thus ?case by simp
next
  case (Cons x xs)
  let ?sat' = "fst (merge_sat Temporal.Past sat x)"
  have xm: "C (highest_tp x) (seq x)" using Cons.prems(2) by simp
  have cov': "C (highest_tp ?sat') (seq ?sat')" by (rule merge_sat_seqmax[OF mono Cons.prems(1) xm])
  have eq: "fst (chain_merge Temporal.Past sat (x # xs) acc) = fst (chain_merge Temporal.Past ?sat' xs (List.union (snd (merge_sat Temporal.Past sat x)) acc))"
    by (simp add: case_prod_beta)
  have xsm: "\<forall>s\<in>set xs. C (highest_tp s) (seq s)" using Cons.prems(2) by simp
  show ?case unfolding eq by (rule Cons.hyps[OF cov' xsm])
qed

lemma merge_sat_into_active_seqmax:
  assumes mono: "\<And>h a b. C h a \<Longrightarrow> a \<le> b \<Longrightarrow> C h b"
      and sats: "\<forall>s\<in>set sats. C (highest_tp s) (seq s)"
      and sat: "C (highest_tp sat) (seq sat)"
  shows "\<forall>s\<in>set (fst (merge_sat_into_active Temporal.Past sat connects sats)). C (highest_tp s) (seq s)"
proof -
  have sub: "\<And>P. set (map snd (takeWhile P (zip connects sats))) \<subseteq> set sats"
    by (auto dest!: set_takeWhileD simp: set_zip)
  have subd: "\<And>P Q. set (map snd (takeWhile P (dropWhile Q (zip connects sats)))) \<subseteq> set sats"
    by (auto dest!: set_takeWhileD set_dropWhileD simp: set_zip)
  have subp: "\<And>P Q. set (map snd (dropWhile P (dropWhile Q (zip connects sats)))) \<subseteq> set sats"
    by (auto dest!: set_dropWhileD simp: set_zip)
  let ?connects' = "map snd (takeWhile fst (dropWhile (\<lambda>p. \<not> fst p) (zip connects sats)))"
  have cm: "C (highest_tp (fst (chain_merge Temporal.Past sat ?connects' []))) (seq (fst (chain_merge Temporal.Past sat ?connects' [])))"
  proof (rule chain_merge_seqmax[where C=C, OF mono sat])
    show "\<forall>s\<in>set ?connects'. C (highest_tp s) (seq s)"
    proof
      fix s assume "s \<in> set ?connects'"
      hence "s \<in> set sats" using subd[of fst "\<lambda>p. \<not> fst p"] by blast
      thus "C (highest_tp s) (seq s)" using assms(2) by blast
    qed
  qed
  show ?thesis
  proof (intro ballI)
    fix s assume sin: "s \<in> set (fst (merge_sat_into_active Temporal.Past sat connects sats))"
    from sin[unfolded merge_sat_into_active_def Let_def case_prod_beta fst_conv]
    have "s \<in> set (map snd (takeWhile (\<lambda>p. \<not> fst p) (zip connects sats))) \<or> s = fst (chain_merge Temporal.Past sat ?connects' []) \<or> s \<in> set (map snd (dropWhile fst (dropWhile (\<lambda>p. \<not> fst p) (zip connects sats))))"
      by auto
    then consider "s \<in> set sats" | "s = fst (chain_merge Temporal.Past sat ?connects' [])"
      using sub[of "\<lambda>p. \<not> fst p"] subp[of "fst" "\<lambda>p. \<not> fst p"] by blast
    then show "C (highest_tp s) (seq s)"
    proof cases
      case 1 thus ?thesis using sats by simp
    next
      case 2 thus ?thesis using cm by simp
    qed
  qed
qed

lemma insert_into_active_inner_seqmax:
  assumes mono: "\<And>h a b. C h a \<Longrightarrow> a \<le> b \<Longrightarrow> C h b"
      and sats: "\<forall>s\<in>set sats. C (highest_tp s) (seq s)"
      and sat: "C (highest_tp sat) (seq sat)"
  shows "\<forall>s\<in>set (fst (insert_into_active_inner Temporal.Past sats sat f)). C (highest_tp s) (seq s)"
proof (cases "list_all Not (map (\<lambda>sa. is_connected Temporal.Past sat sa \<or> is_connected Temporal.Past sa sat) sats)")
  case True
  thus ?thesis unfolding insert_into_active_inner_def Let_def using sats sat by auto
next
  case False
  thus ?thesis unfolding insert_into_active_inner_def Let_def
    using merge_sat_into_active_seqmax[OF mono sats sat] by auto
qed

lemma apply_updates_list_seqmax:
  assumes mono: "\<And>h a b. C h a \<Longrightarrow> a \<le> b \<Longrightarrow> C h b"
      and "\<forall>s\<in>set sats. C (highest_tp s) (seq s)"
      and "\<forall>s\<in>set updates. C (highest_tp s) (seq s)"
  shows "\<forall>s\<in>set (fst (apply_updates_list Temporal.Past sats updates res)). C (highest_tp s) (seq s)"
  using assms(2,3)
proof (induct updates arbitrary: sats res)
  case Nil thus ?case by simp
next
  case (Cons x xs)
  obtain sats' res' where ii: "insert_into_active_inner Temporal.Past sats x False = (sats', res')" by fastforce
  have sx: "C (highest_tp x) (seq x)" using Cons.prems(2) by simp
  have sats': "\<forall>s\<in>set sats'. C (highest_tp s) (seq s)"
    using insert_into_active_inner_seqmax[where f=False, OF mono Cons.prems(1) sx] ii by simp
  have xs: "\<forall>s\<in>set xs. C (highest_tp s) (seq s)" using Cons.prems(2) by simp
  have eq: "fst (apply_updates_list Temporal.Past sats (x # xs) res) = fst (apply_updates_list Temporal.Past sats' xs (res @ res'))"
    using ii by (simp add: case_prod_beta)
  show ?case unfolding eq by (rule Cons.hyps[OF sats' xs])
qed

lemma split_active_time_seqmax:
  assumes "\<forall>s\<in>set sats. C (highest_tp s) (seq s)"
      and "\<forall>s\<in>set old. C (highest_tp s) (seq s)"
      and "\<forall>s\<in>set new. C (highest_tp s) (seq s)"
  shows "(\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Past sats old new acc obs' I)). C (highest_tp s) (seq s))
       \<and> (\<forall>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Past sats old new acc obs' I))). C (highest_tp s) (seq s))"
  using assms
proof (induct sats arbitrary: old new acc)
  case Nil thus ?case by simp
next
  case (Cons sat xs)
  let ?prev = "qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))"
  let ?curr = "qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))"
  have p1: "\<forall>s\<in>set xs. C (highest_tp s) (seq s)" using Cons.prems(1) by simp
  show ?case
  proof (cases "new_output sat ?prev \<or> new_output sat ?curr")
    case True
    obtain sat' out where us: "update_sat Temporal.Past sat ?prev ?curr = (sat', out)" by fastforce
    have ss: "seq sat' = seq sat" using us update_sat_seq[of Temporal.Past sat ?prev ?curr] by simp
    have hs: "highest_tp sat' = highest_tp sat" using us update_sat_geom(2)[of Temporal.Past sat ?prev ?curr] by simp
    have seq': "C (highest_tp sat') (seq sat')" using ss hs Cons.prems(1) by simp
    have p3: "\<forall>s\<in>set (sat' # new). C (highest_tp s) (seq s)" using Cons.prems(3) seq' by simp
    have eq: "split_on_opt_time_active Temporal.Past (sat # xs) old new acc obs' I = split_on_opt_time_active Temporal.Past xs old (sat' # new) (List.remdups (out @ acc)) obs' I"
      using True us by (simp add: Let_def case_prod_beta)
    show ?thesis unfolding eq by (rule Cons.hyps[OF p1 Cons.prems(2) p3])
  next
    case False
    have p2: "\<forall>s\<in>set (old @ [sat]). C (highest_tp s) (seq s)" using Cons.prems(1,2) by simp
    have eq: "split_on_opt_time_active Temporal.Past (sat # xs) old new acc obs' I = split_on_opt_time_active Temporal.Past xs (old @ [sat]) new acc obs' I"
      using False by (simp add: Let_def)
    show ?thesis unfolding eq by (rule Cons.hyps[OF p1 p2 Cons.prems(3)])
  qed
qed

lemma compute_sat_Inl_seq:
  assumes "compute_sat Temporal.Past i I obs pseq = (Inl seq_val, r)"
  shows "seq_val = Seq i (up (get_pseq Temporal.Past i pseq))"
  using assms by (auto simp: compute_sat_def Let_def split: if_splits)

lemma split_passive_time_seqmax:
  shows "(\<forall>s\<in>set xs. beta_tp s \<le> sequence s \<and> Q s \<and> C (beta_tp s) (sequence s)) \<Longrightarrow>
         (\<forall>s\<in>set new. C (highest_tp s) (seq s)) \<Longrightarrow>
         (\<forall>s\<in>set old. beta_tp s \<le> sequence s \<and> Q s \<and> C (beta_tp s) (sequence s)) \<Longrightarrow>
         (\<forall>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Past xs old new acc obs I))). C (highest_tp s) (seq s))
       \<and> (\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Past xs old new acc obs I)). beta_tp s \<le> sequence s \<and> Q s \<and> C (beta_tp s) (sequence s))"
proof (induction xs arbitrary: old new acc)
  case Nil thus ?case by simp
next
  case (Cons s xs)
  from Cons.prems(1) have bS: "beta_tp s \<le> sequence s" and qs: "Q s" and rs: "C (beta_tp s) (sequence s)"
    and rest: "\<forall>s'\<in>set xs. beta_tp s' \<le> sequence s' \<and> Q s' \<and> C (beta_tp s') (sequence s')" by auto
  have upS: "up (get_pseq Temporal.Past (beta_tp s) [beta_tp s ..< Suc (sequence s)]) = sequence s"
    by (simp add: get_pseq_upt[OF bS] del: upt_Suc)
  obtain seq_sat out where cs: "compute_sat Temporal.Past (beta_tp s) I obs [beta_tp s ..< Suc (sequence s)] = (seq_sat, out)"
    by (cases "compute_sat Temporal.Past (beta_tp s) I obs [beta_tp s ..< Suc (sequence s)]") auto
  show ?case
  proof (cases seq_sat)
    case (Inr sat_val)
    have sh: "sat_val = Sat (beta_tp s) (beta_tp s) (sequence s) (low out) (up out)"
      using compute_sat_Inr_shape[OF cs[unfolded Inr]] upS by simp
    have svmax: "C (highest_tp sat_val) (seq sat_val)" using sh rs by simp
    have new': "\<forall>s\<in>set (sat_val # new). C (highest_tp s) (seq s)" using svmax Cons.prems(2) by auto
    show ?thesis using Cons.IH[OF rest new' Cons.prems(3)] cs Inr by (simp add: Let_def del: upt_Suc)
  next
    case (Inl seq_val)
    have sv: "seq_val = s"
      using compute_sat_Inl_seq[OF cs[unfolded Inl]] upS by (cases s) simp
    have old': "\<forall>s\<in>set (old @ [seq_val]). beta_tp s \<le> sequence s \<and> Q s \<and> C (beta_tp s) (sequence s)"
      using sv bS qs rs Cons.prems(3) by auto
    show ?thesis using Cons.IH[OF rest Cons.prems(2) old'] cs Inl by (simp add: Let_def del: upt_Suc)
  qed
qed

text \<open>\<^bold>\<open>The cover.\<close>  A record may only be asked about the time-points of its region, so every
  open pair that can still become one of its verdicts must end there.  Stated for the chains that
  pass the record's last witness, which are the ones that can leave its region; \<open>OP\<close> is the
  openness of a pair (in the operator, \<^const>\<open>pair_open\<close>).\<close>

definition covers :: "('a list \<Rightarrow> 'b list) \<Rightarrow> ('b list \<times> tp) set \<Rightarrow> (tp \<Rightarrow> tp \<Rightarrow> bool) \<Rightarrow> 'a list \<Rightarrow> tp \<Rightarrow> tp \<Rightarrow> bool" where
  "covers proj ooov\<alpha> OP v h sq \<longleftrightarrow>
     (\<forall>j i. j \<le> h \<longrightarrow> h \<le> i \<longrightarrow> (\<forall>k \<in> {j + 1 .. i}. (proj v, k) \<in> ooov\<alpha>) \<longrightarrow> OP j i \<longrightarrow> i \<le> sq)"

lemma covers_mono: "covers proj A OP v h sq \<Longrightarrow> sq \<le> sq' \<Longrightarrow> covers proj A OP v h sq'"
  unfolding covers_def by (meson le_trans)

lemma covers_anti: "covers proj A OP v h sq \<Longrightarrow> (\<And>j i. OP' j i \<Longrightarrow> OP j i) \<Longrightarrow> covers proj A OP' v h sq"
  unfolding covers_def by blast

lemma covers_grow:
  "covers proj A OP v h sq \<Longrightarrow>
   (\<And>j i. OP j i \<Longrightarrow> (\<forall>k \<in> {j + 1 .. i}. (proj v, k) \<in> A') \<Longrightarrow> \<forall>k \<in> {j + 1 .. i}. (proj v, k) \<in> A) \<Longrightarrow>
   covers proj A' OP v h sq"
  unfolding covers_def by blast

text \<open>A run end that reaches the stored run covers: the chain of an open pair is live, hence stored.\<close>

lemma covers_run:
  assumes inv: "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> LA k}"
      and dist: "distinct pseq"
      and opl: "\<And>j i. OP j i \<Longrightarrow> \<forall>k. j < k \<and> k \<le> i \<longrightarrow> LA k"
      and R: "up (get_pseq Temporal.Past h pseq) \<le> sq"
  shows "covers proj ooov\<alpha> OP v h sq"
  unfolding covers_def
proof (intro allI impI)
  fix j i assume jh: "j \<le> h" and hi: "h \<le> i" and run: "\<forall>k \<in> {j + 1 .. i}. (proj v, k) \<in> ooov\<alpha>"
    and op: "OP j i"
  have rn: "\<forall>k. h < k \<and> k \<le> i \<longrightarrow> (proj v, k) \<in> ooov\<alpha>" using run jh by auto
  have lv: "\<forall>k. h < k \<and> k \<le> i \<longrightarrow> LA k" using opl[OF op] jh by auto
  have "i \<le> up (get_pseq Temporal.Past h pseq)"
    by (rule get_pseq_run_complete_live[where proj=proj and v=v, OF inv dist rn lv])
  thus "i \<le> sq" using R by simp
qed

definition sats_covered :: "('a list \<Rightarrow> 'b list) \<Rightarrow> ('b list \<times> tp) set \<Rightarrow> (tp \<Rightarrow> tp \<Rightarrow> bool) \<Rightarrow> 'a list \<Rightarrow> Sats \<Rightarrow> bool" where
  "sats_covered proj ooov\<alpha> OP v sats \<longleftrightarrow>
     (\<forall>s \<in> set (active sats). covers proj ooov\<alpha> OP v (highest_tp s) (seq s)) \<and>
     (\<forall>s \<in> set (parked sats). covers proj ooov\<alpha> OP v (beta_tp s) (sequence s))"

definition sats_cover :: "('a list \<Rightarrow> 'a list) \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> \<I> \<Rightarrow> obs_seq \<Rightarrow> ('a list \<Rightarrow> tp \<Rightarrow> tp \<Rightarrow> bool) \<Rightarrow> ('a list \<Rightarrow> ((('a list) \<Rightarrow> Sats option) \<times> nat list) option) \<Rightarrow> bool" where
  "sats_cover proj ooov\<alpha> I obs OP sats_seqs \<longleftrightarrow>
    (\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow>
        sats_covered proj ooov\<alpha> (OP \<alpha>_key) \<beta>_key sats \<and> parked_nq proj ooov\<alpha> I obs \<beta>_key sats)"

subsection \<open>The cover survives the collector\<close>

text \<open>The collector keeps a subset of the records, and openness only shrinks.\<close>

lemma sats_cover_clean:
  assumes sm: "sats_cover proj ooov\<alpha> I obs OP sats_seqs"
      and cu: "clean_up_temporal LB LA back_index sats_seqs = (back_index', sats_seqs')"
      and anti: "\<And>a j i. OP' a j i \<Longrightarrow> OP a j i"
  shows "sats_cover proj ooov\<alpha> I obs OP' sats_seqs'"
  unfolding sats_cover_def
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
  have sc: "sats_covered proj ooov\<alpha> (OP \<alpha>_key) \<beta>_key sats" and pn: "parked_nq proj ooov\<alpha> I obs \<beta>_key sats"
    using sm[unfolded sats_cover_def, rule_format, OF mp ib] by blast+
  have sc': "sats_covered proj ooov\<alpha> (OP' \<alpha>_key) \<beta>_key sats'"
    unfolding sats_covered_def
  proof (intro conjI ballI)
    fix s assume "s \<in> set (active sats')"
    hence "covers proj ooov\<alpha> (OP \<alpha>_key) \<beta>_key (highest_tp s) (seq s)"
      using sc Asub unfolding sats_covered_def by blast
    thus "covers proj ooov\<alpha> (OP' \<alpha>_key) \<beta>_key (highest_tp s) (seq s)" by (rule covers_anti) (rule anti)
  next
    fix s assume "s \<in> set (parked sats')"
    hence "covers proj ooov\<alpha> (OP \<alpha>_key) \<beta>_key (beta_tp s) (sequence s)"
      using sc Psub unfolding sats_covered_def by blast
    thus "covers proj ooov\<alpha> (OP' \<alpha>_key) \<beta>_key (beta_tp s) (sequence s)" by (rule covers_anti) (rule anti)
  qed
  have pn': "parked_nq proj ooov\<alpha> I obs \<beta>_key sats'"
    using pn Psub unfolding parked_nq_def by blast
  show "sats_covered proj ooov\<alpha> (OP' \<alpha>_key) \<beta>_key sats' \<and> parked_nq proj ooov\<alpha> I obs \<beta>_key sats'"
    using sc' pn' by blast
qed

section \<open>PART 0: helpers\<close>

lemma seq_imp_active_out_gc:
  assumes wf:  "wf_Sats Temporal.Past L proj I obs ooov\<alpha> ooov\<beta> v sats"
      and seq: "(v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta>"
      and ir:  "tp_qualifies I obs j m"
      and aj:  "L j"
  shows "\<exists>s\<in>set (active sats). lowest_out s \<le> m \<and> m \<le> highest_out s"
  by (rule seq_imp_active_out'[OF wf seq ir aj])

lemma update_sat_out_cases:
  assumes m: "m \<in> set (snd (update_sat Temporal.Past sat pr cr))"
  shows "((\<exists>aa bb. pr = Ranges.Range aa bb \<and> aa \<le> m \<and> m < lowest_out sat)
        \<or> (\<exists>cc dd. cr = Ranges.Range cc dd \<and> highest_out sat < m \<and> m \<le> dd))
        \<and> lowest_tp sat \<le> m \<and> m \<le> seq sat"
  using m by (cases pr; cases cr) (auto simp: update_sat_def Let_def)

lemma split_active_out_trace:
  "m \<in> set (snd (snd (split_on_opt_time_active Temporal.Past xs old new acc obs I))) \<Longrightarrow>
   m \<in> set acc \<or> (\<exists>a\<in>set xs. m \<in> set (snd (update_sat Temporal.Past a
        (qual_band I obs (lowest_tp a) (Ranges.Range (lowest_tp a) (seq a)))
        (qual_band I obs (highest_tp a) (Ranges.Range (lowest_tp a) (seq a))))))"
proof (induction xs arbitrary: old new acc)
  case Nil thus ?case by simp
next
  case (Cons sat xs)
  let ?pa = "qual_band I obs (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))"
  let ?ca = "qual_band I obs (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))"
  show ?case
  proof (cases "new_output sat ?pa \<or> new_output sat ?ca")
    case True
    obtain sat' out where us: "update_sat Temporal.Past sat ?pa ?ca = (sat', out)"
      by (cases "update_sat Temporal.Past sat ?pa ?ca") auto
    have rec: "split_on_opt_time_active Temporal.Past (sat#xs) old new acc obs I
        = split_on_opt_time_active Temporal.Past xs old (sat'#new) (List.remdups (out @ acc)) obs I"
      using True us by (simp add: Let_def)
    have p': "m \<in> set (snd (snd (split_on_opt_time_active Temporal.Past xs old (sat'#new) (List.remdups (out @ acc)) obs I)))"
      using Cons.prems rec by simp
    have "m \<in> set (List.remdups (out @ acc)) \<or> (\<exists>a\<in>set xs. m \<in> set (snd (update_sat Temporal.Past a
          (qual_band I obs (lowest_tp a) (Ranges.Range (lowest_tp a) (seq a)))
          (qual_band I obs (highest_tp a) (Ranges.Range (lowest_tp a) (seq a))))))"
      by (rule Cons.IH[OF p'])
    thus ?thesis using us by auto
  next
    case False
    have rec: "split_on_opt_time_active Temporal.Past (sat#xs) old new acc obs I
        = split_on_opt_time_active Temporal.Past xs (old @ [sat]) new acc obs I"
      using False by (simp add: Let_def)
    show ?thesis using Cons.IH Cons.prems rec by auto
  qed
qed

section \<open>PART 1: \<beta>-input OUT leg\<close>
lemma compute_sat_Inr_newreach_alive:
  assumes cs:   "compute_sat Temporal.Past i I obs pseq = (Inr lone, ov)"
      and wfobs: "wf_obs_seq obs"
      and inv:  "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> LA k}"
      and dist: "distinct pseq"
      and reach: "\<And>q. i \<le> q \<Longrightarrow> tp_qualifies I obs i q \<Longrightarrow> \<forall>k. i < k \<and> k \<le> q \<longrightarrow> (proj v, k) \<in> ooov\<alpha> \<Longrightarrow>
                     \<forall>k. i < k \<and> k \<le> q \<longrightarrow> LA k"
  shows "{lowest_out lone .. highest_out lone} =
         {m. (v, m, i) \<in> SEQ proj ooov\<alpha> (insert (v, i) ooov\<beta>)
             \<and> tp_qualifies I obs i m}"
proof -
  have wfl: "wf_Sat Temporal.Past proj I obs ooov\<alpha> (insert (v, i) ooov\<beta>) v lone"
    by (rule compute_sat_Inr_wf_Sat_alive[where proj=proj and v=v, OF cs wfobs inv dist reach])
  have lt: "lowest_tp lone = i" and ht: "highest_tp lone = i"
    using lone_output_bounds(1)[OF cs] lone_output_bounds(2)[OF cs] by simp_all
  have "{lowest_out lone..highest_out lone} =
        {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> (insert (v, i) ooov\<beta>) \<and> lowest_tp lone \<le> j \<and> j \<le> highest_tp lone
                \<and> tp_qualifies I obs j m}"
    using wfl by (simp add: wf_Sat_def)
  also have "\<dots> = {m. (v, m, i) \<in> SEQ proj ooov\<alpha> (insert (v, i) ooov\<beta>)
                     \<and> tp_qualifies I obs i m}"
    using lt ht by auto
  finally show ?thesis .
qed

text \<open>\<^bold>\<open>No verdict twice.\<close>  A verdict the new witness produces may already be a verdict of an old
  witness; the old witness is then still live (\<open>dedup\<close>), because the new pair ending at the same
  time-point is open, so the old witness's record still holds the verdict among its outputs.\<close>

lemma insert_beta_in_sats_out_gc:
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats Temporal.Past L proj I obs ooov\<alpha> ooov\<beta> v sats"
      and inv:   "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> LA k}"
      and dist:  "distinct pseq"
      and reach: "\<And>q. i \<le> q \<Longrightarrow> tp_qualifies I obs i q \<Longrightarrow> \<forall>k. i < k \<and> k \<le> q \<longrightarrow> (proj v, k) \<in> ooov\<alpha> \<Longrightarrow>
                     \<forall>k. i < k \<and> k \<le> q \<longrightarrow> LA k"
      and dedup: "\<And>j m. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<Longrightarrow> tp_qualifies I obs j m \<Longrightarrow>
                     (v, m, i) \<in> SEQ proj ooov\<alpha> (insert (v, i) ooov\<beta>) \<Longrightarrow> tp_qualifies I obs i m \<Longrightarrow> L j"
  shows "set (snd (insert_beta_in_sats sats Temporal.Past i I obs pseq))
       = {m. (v, m, i) \<in> SEQ proj ooov\<alpha> (insert (v, i) ooov\<beta>)
             \<and> tp_qualifies I obs i m
             \<and> \<not> (\<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j m)}"
  (is "_ = ?D")
proof -
  obtain result ov where cs: "compute_sat Temporal.Past i I obs pseq = (result, ov)" by fastforce
  show ?thesis
  proof (cases result)
    case (Inl sq)
    have csInl: "compute_sat Temporal.Past i I obs pseq = (Inl sq, ov)" using cs Inl by simp
    have noout: "\<not> (\<exists>k. (v, k, i) \<in> SEQ proj ooov\<alpha> (insert (v, i) ooov\<beta>)
                       \<and> tp_qualifies I obs i k)"
      by (rule compute_sat_Inl_no_out_alive[where proj = proj and v = v, OF csInl wfobs inv dist reach])
    have out0: "snd (insert_beta_in_sats sats Temporal.Past i I obs pseq) = []"
      using csInl by (simp add: insert_beta_in_sats_def insert_into_parked_def Let_def split: prod.split)
    have "?D = {}" using noout by blast
    thus ?thesis using out0 by simp
  next
    case (Inr lone)
    have csInr: "compute_sat Temporal.Past i I obs pseq = (Inr lone, ov)" using cs Inr by simp
    have out_eq: "snd (insert_beta_in_sats sats Temporal.Past i I obs pseq)
        = snd (insert_into_active_inner Temporal.Past (active sats) lone True)"
      using csInr by (simp add: insert_beta_in_sats_def insert_into_active_def Let_def split: prod.split)
    have lonef: "lowest_tp lone \<le> lowest_out lone \<and> lowest_out lone \<le> highest_out lone \<and> highest_out lone \<le> seq lone"
      by (rule compute_sat_Inr_lonef[OF wfobs csInr])
    from wf[unfolded wf_Sats_Past_iff_guarded]
    have wfa: "\<forall>s\<in>set (active sats). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s"
      and srt: "sorted_wrt (\<lambda>a b. highest_tp a < lowest_tp b) (active sats)"
      and nov: "\<not> overlap (active sats) Temporal.Past" by blast+
    have ord: "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) (active sats)"
      by (rule wf_Sats_output_ordered[OF wf wfobs])
    have fsats: "\<And>s. s \<in> set (active sats) \<Longrightarrow>
        lowest_tp s \<le> lowest_out s \<and> lowest_out s \<le> highest_out s \<and> highest_out s \<le> seq s"
      using wfa by (auto simp: wf_Sat_def wf_Sat_pre_def)
    have gap: "sorted_wrt (\<lambda>x y. Suc (highest_out x) < lowest_out y) (active sats)"
      by (rule output_gap_from_ordered'[OF wfa srt nov ord])
    have uo: "set (snd (insert_into_active_inner Temporal.Past (active sats) lone True))
        = {lowest_out lone..highest_out lone} - (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
      by (rule insert_into_active_inner_out_geom[OF fsats[folded sat_ordered_Past_def] gap lonef[folded sat_ordered_Past_def]])
    have nr: "{lowest_out lone..highest_out lone}
        = {m. (v, m, i) \<in> SEQ proj ooov\<alpha> (insert (v, i) ooov\<beta>) \<and> tp_qualifies I obs i m}"
      by (rule compute_sat_Inr_newreach_alive[where proj = proj and v = v and ooov\<beta> = ooov\<beta>,
            OF csInr wfobs inv dist reach])
    have seteq: "{lowest_out lone..highest_out lone} - (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s}) = ?D"
    proof (rule set_eqI, rule iffI)
      fix m assume "m \<in> {lowest_out lone..highest_out lone} - (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
      hence mr: "m \<in> {lowest_out lone..highest_out lone}"
        and mn: "m \<notin> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})" by auto
      have mNEW: "(v, m, i) \<in> SEQ proj ooov\<alpha> (insert (v, i) ooov\<beta>) \<and> tp_qualifies I obs i m"
        using mr nr by auto
      have nold: "\<not> (\<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j m)"
      proof
        assume "\<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j m"
        then obtain j where seqj: "(v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta>"
          and tqj: "tp_qualifies I obs j m" by blast
        have aj: "L j" using dedup[OF seqj tqj] mNEW by blast
        from seq_imp_active_out_gc[OF wf seqj tqj aj]
        obtain s where "s \<in> set (active sats)" and "lowest_out s \<le> m \<and> m \<le> highest_out s" by blast
        thus False using mn by auto
      qed
      show "m \<in> ?D" using mNEW nold by blast
    next
      fix m assume "m \<in> ?D"
      hence mNEW: "(v, m, i) \<in> SEQ proj ooov\<alpha> (insert (v, i) ooov\<beta>)"
        and mq: "tp_qualifies I obs i m"
        and nold: "\<not> (\<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j m)" by blast+
      have mr: "m \<in> {lowest_out lone..highest_out lone}" using mNEW mq nr by auto
      have mn: "m \<notin> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
      proof
        assume "m \<in> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
        then obtain s where s: "s \<in> set (active sats)"
          and m1: "lowest_out s \<le> m" and m2: "m \<le> highest_out s" by auto
        from active_out_imp_seq_gc[OF wf s m1 m2] nold show False by blast
      qed
      show "m \<in> {lowest_out lone..highest_out lone} - (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
        using mr mn by blast
    qed
    show ?thesis using out_eq uo seteq by simp
  qed
qed

lemma insert_beta_out_gc:
  assumes wf: "wf_temporal_gc Temporal.Past LB LA ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs back_index sats_seqs"
      and wfobs: "wf_obs_seq obs"
      and reach: "\<And>q. i \<le> q \<Longrightarrow> tp_qualifies I obs i q \<Longrightarrow> \<forall>k. i < k \<and> k \<le> q \<longrightarrow> (proj v, k) \<in> ooov\<alpha> \<Longrightarrow>
                     \<forall>k. i < k \<and> k \<le> q \<longrightarrow> LA (proj v) k"
      and dedup: "\<And>j m. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<Longrightarrow> tp_qualifies I obs j m \<Longrightarrow>
                     (v, m, i) \<in> SEQ proj ooov\<alpha> (insert (v, i) ooov\<beta>) \<Longrightarrow> tp_qualifies I obs i m \<Longrightarrow> LB (proj v) j"
  shows "set (snd (insert_beta Temporal.Past (proj v) v i I obs sats_seqs))
       = {m. (v, m, i) \<in> SEQ proj ooov\<alpha> (insert (v, i) ooov\<beta>)
             \<and> tp_qualifies I obs i m
             \<and> \<not> (\<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j m)}"
  (is "_ = ?D")
proof -
  from wf[unfolded wf_temporal_gc_Past_unfold] have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key
                    \<and> wf_Sats Temporal.Past (LB \<alpha>_key) proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
        \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> LA \<alpha>_key i})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> LA \<alpha>_key i} = {}"
    by auto
  from wf[unfolded wf_temporal_gc_Past_unfold] have GLB: "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> LB (proj b) j \<longrightarrow>
      (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats)" by blast
  show ?thesis
  proof (cases "sats_seqs (proj v)")
    case None
    have empt: "{k. (proj v, k) \<in> ooov\<alpha> \<and> LA (proj v) k} = {}"
      using PKin[rule_format, of "proj v" v] None by simp
    have nvb: "\<forall>j. (v, j) \<in> ooov\<beta> \<longrightarrow> \<not> LB (proj v) j"
    proof (intro allI impI notI)
      fix j assume "(v, j) \<in> ooov\<beta>" and "LB (proj v) j"
      then obtain inner pseq sats where "sats_seqs (proj v) = Some (inner, pseq)"
        using GLB by blast
      thus False using None by simp
    qed
    have out_eq: "snd (insert_beta Temporal.Past (proj v) v i I obs sats_seqs)
        = snd (insert_beta_in_sats (Sats [] []) Temporal.Past i I obs [])"
      using None by (simp add: insert_beta_def Let_def split: prod.split)
    have wfe: "wf_Sats Temporal.Past (LB (proj v)) proj I obs ooov\<alpha> ooov\<beta> v (Sats [] [])"
      by (rule wf_Sats_empty_no_alive_beta) (use nvb in blast)
    have inv0: "set ([] :: nat list) = {k. (proj v, k) \<in> ooov\<alpha> \<and> LA (proj v) k}"
      using empt by simp
    have dist0: "distinct ([] :: nat list)" by simp
    show ?thesis
      unfolding out_eq by (rule insert_beta_in_sats_out_gc[OF wfobs wfe inv0 dist0 reach dedup])
  next
    case (Some a)
    obtain inner pseq where sq: "sats_seqs (proj v) = Some (inner, pseq)" using Some by (cases a) auto
    have key: "distinct pseq \<and> (case inner v of
        Some sats \<Rightarrow> v \<in> fst ` ooov\<beta> \<and> proj v = proj v
                    \<and> wf_Sats Temporal.Past (LB (proj v)) proj I obs ooov\<alpha> ooov\<beta> v sats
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
      have out_eq: "snd (insert_beta Temporal.Past (proj v) v i I obs sats_seqs)
          = snd (insert_beta_in_sats (Sats [] []) Temporal.Past i I obs pseq)"
        using sq None by (simp add: insert_beta_def Let_def split: prod.split)
      have wfe: "wf_Sats Temporal.Past (LB (proj v)) proj I obs ooov\<alpha> ooov\<beta> v (Sats [] [])"
        by (rule wf_Sats_empty_no_alive_beta) (use nvb in blast)
      show ?thesis unfolding out_eq by (rule insert_beta_in_sats_out_gc[OF wfobs wfe invp dpseq reach dedup])
    next
      case (Some sats0)
      have wfsats: "wf_Sats Temporal.Past (LB (proj v)) proj I obs ooov\<alpha> ooov\<beta> v sats0"
        using key Some by (auto split: option.splits)
      have out_eq: "snd (insert_beta Temporal.Past (proj v) v i I obs sats_seqs)
          = snd (insert_beta_in_sats sats0 Temporal.Past i I obs pseq)"
        using sq Some by (simp add: insert_beta_def Let_def split: prod.split)
      show ?thesis unfolding out_eq by (rule insert_beta_in_sats_out_gc[OF wfobs wfsats invp dpseq reach dedup])
    qed
  qed
qed

section \<open>PART 2: \<alpha>-input OUT leg\<close>
lemma update_alpha_emit_anchored:
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats Temporal.Past L proj I obs ooov\<alpha> ooov\<beta> v sats"
      and pmax:  "parked_nq proj ooov\<alpha> I obs v sats"
      and inv':  "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>' \<and> LA k}"
      and dist': "distinct pseq'"
      and sub:   "ooov\<alpha> \<subseteq> ooov\<alpha>'"
      and newlive: "\<And>tp q. tp \<le> q \<Longrightarrow> \<not> tp_fails I obs tp q \<Longrightarrow>
                       (\<forall>k\<in>{tp+1..<q+1}. (proj v,k) \<in> ooov\<alpha>') \<Longrightarrow> \<not> (\<forall>k\<in>{tp+1..<q+1}. (proj v,k) \<in> ooov\<alpha>) \<Longrightarrow>
                       \<forall>k. tp < k \<and> k \<le> q \<longrightarrow> LA k"
      and newwit: "\<And>j m. (v, m, j) \<in> SEQ proj ooov\<alpha>' ooov\<beta> \<Longrightarrow> tp_qualifies I obs j m \<Longrightarrow>
                       (v, m, j) \<notin> SEQ proj ooov\<alpha> ooov\<beta> \<Longrightarrow> L j"
      and m:     "m \<in> set (snd (update_alpha_sats Temporal.Past sats pseq' obs I))"
  shows "\<exists>a. (v, m, a) \<in> SEQ proj ooov\<alpha>' ooov\<beta> \<and> tp_qualifies I obs a m \<and> L a"
proof -
  define active' where "active' = map (\<lambda>sat. pseq_fn_sat Temporal.Past sat pseq') (active sats)"
  define parked' where "parked' = map (\<lambda>sat. pseq_fn_seq Temporal.Past sat pseq') (parked sats)"
  have ua: "update_alpha_sats Temporal.Past sats pseq' obs I = update_sats_time Temporal.Past (Sats active' parked') obs I"
    by (simp add: update_alpha_sats_def Let_def active'_def parked'_def)
  obtain prk unp out where sp: "split_on_opt_time_passive Temporal.Past parked' [] [] [] obs I = (prk, unp, out)"
    by (cases "split_on_opt_time_passive Temporal.Past parked' [] [] [] obs I") auto
  obtain kept upd out' where sa: "split_on_opt_time_active Temporal.Past active' [] [] [] obs I = (kept, upd, out')"
    by (cases "split_on_opt_time_active Temporal.Past active' [] [] [] obs I") auto
  obtain nact out'' where au: "apply_updates_list Temporal.Past kept (unp @ upd) [] = (nact, out'')"
    by (cases "apply_updates_list Temporal.Past kept (unp @ upd) []") auto
  have snd_eq: "snd (update_alpha_sats Temporal.Past sats pseq' obs I)
      = filter (\<lambda>q. q \<notin> set (concat (map (\<lambda>s. [lowest_out s ..< highest_out s + 1]) active'))) (List.remdups (out @ out' @ out''))"
    using ua sp sa au by (simp add: update_sats_time_def Let_def)
  have wfa: "\<forall>s\<in>set (active sats). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s"
    using wf by (simp add: wf_Sats_Past_iff_guarded)
  have act'_bounds: "\<forall>s\<in>set active'. lowest_tp s \<le> lowest_out s \<and> lowest_out s \<le> highest_out s \<and> highest_out s \<le> seq s"
  proof
    fix s assume "s \<in> set active'"
    then obtain s0 where s0: "s0 \<in> set (active sats)" and se: "s = pseq_fn_sat Temporal.Past s0 pseq'"
      unfolding active'_def by auto
    have "lowest_tp s0 \<le> lowest_out s0 \<and> lowest_out s0 \<le> highest_out s0 \<and> highest_out s0 \<le> seq s0"
      using wfa s0 by (auto simp: wf_Sat_def wf_Sat_pre_def)
    thus "lowest_tp s \<le> lowest_out s \<and> lowest_out s \<le> highest_out s \<and> highest_out s \<le> seq s"
      using se by (auto simp: pseq_fn_sat_def Let_def)
  qed
  have mem: "m \<in> set (out @ out' @ out'')"
    and notold: "m \<notin> (\<Union>s\<in>set active'. {lowest_out s..highest_out s})"
    using m unfolding snd_eq by auto
  have out''_abs: "set out'' \<subseteq> set out \<union> set out' \<union> (\<Union>s\<in>set active'. {lowest_out s..highest_out s})"
    by (rule update_sats_time_out''_absorb[OF act'_bounds sp sa au])
  have mem2: "m \<in> set out \<or> m \<in> set out'"
  proof -
    from mem have m3: "m \<in> set out \<or> m \<in> set out' \<or> m \<in> set out''"
      by (simp only: set_append Un_iff)
    show ?thesis
    proof (cases "m \<in> set out''")
      case True
      from True out''_abs have "m \<in> set out \<union> set out' \<union> (\<Union>s\<in>set active'. {lowest_out s..highest_out s})"
        by (rule rev_subsetD)
      hence "m \<in> set out \<or> m \<in> set out' \<or> m \<in> (\<Union>s\<in>set active'. {lowest_out s..highest_out s})"
        by blast
      thus ?thesis using notold by blast
    next
      case False
      thus ?thesis using m3 by blast
    qed
  qed
  show ?thesis
  proof (cases "m \<in> set out")
    case True
    have unp_out: "set out = (\<Union>s\<in>set unp. {lowest_out s..highest_out s})"
    proof -
      have "set (snd (snd (split_on_opt_time_passive Temporal.Past parked' [] [] [] obs I)))
          = (\<Union>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Past parked' [] [] [] obs I))). {lowest_out s..highest_out s})"
        by (rule split_passive_out_unparked_gen) simp
      thus ?thesis using sp by simp
    qed
    from True unp_out obtain u where u: "u \<in> set unp"
      and mu: "lowest_out u \<le> m" "m \<le> highest_out u" by auto
    have "set unp = set ([] :: Sat list) \<union> {sv. \<exists>s\<in>set parked'. \<exists>ov. compute_sat Temporal.Past (beta_tp s) I obs
             [beta_tp s ..< Suc (sequence s)] = (Inr sv, ov)}"
      using split_passive_new_set[of parked' "[]" "[]" "[]" obs I] sp by simp
    with u obtain s0 ov where s0: "s0 \<in> set parked'"
      and cs: "compute_sat Temporal.Past (beta_tp s0) I obs [beta_tp s0 ..< Suc (sequence s0)] = (Inr u, ov)"
      by auto
    have bnd: "(v, beta_tp s0) \<in> ooov\<beta> \<and> run_bound proj I obs ooov\<alpha>' v (beta_tp s0) (sequence s0)"
      using update_alpha_parked'_bound[OF wfobs wf pmax inv' dist' sub newlive] s0
      unfolding parked'_def by blast
    have memb: "(v, beta_tp s0) \<in> ooov\<beta>" using bnd by blast
    have aliveb: "L (beta_tp s0)"
    proof -
      from s0 obtain p0 where p0: "p0 \<in> set (parked sats)" and se: "s0 = pseq_fn_seq Temporal.Past p0 pseq'"
        unfolding parked'_def by auto
      have "alive_park L p0" using wf p0 by (simp add: wf_Sats_Past_iff_guarded)
      thus ?thesis using se by (simp add: alive_park_def pseq_fn_seq_beta_tp)
    qed
    have wfu: "wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v u"
      by (rule compute_sat_Inr_wf_Sat_upt[where proj=proj and v=v, OF cs wfobs]) (use bnd in \<open>auto simp: run_bound_def\<close>)
    have lt: "lowest_tp u = beta_tp s0" and ht: "highest_tp u = beta_tp s0"
      using compute_sat_Inr_shape[OF cs] by simp_all
    have setu: "{lowest_out u..highest_out u} =
        {q. \<exists>j. (v, q, j) \<in> SEQ proj ooov\<alpha>' ooov\<beta> \<and> lowest_tp u \<le> j \<and> j \<le> highest_tp u
                \<and> tp_qualifies I obs j q}"
      using wfu by (simp add: wf_Sat_def)
    have mIn: "m \<in> {lowest_out u..highest_out u}" using mu by simp
    from mIn[unfolded setu] obtain j where seqj: "(v, m, j) \<in> SEQ proj ooov\<alpha>' ooov\<beta>"
      and jb: "lowest_tp u \<le> j" "j \<le> highest_tp u" and tqj: "tp_qualifies I obs j m" by auto
    have jeq: "j = beta_tp s0" using jb lt ht by simp
    show ?thesis using seqj tqj aliveb jeq by auto
  next
    case False
    have mo': "m \<in> set out'" using mem2 False by simp
    have "m \<in> set ([] :: nat list) \<or> (\<exists>a\<in>set active'. m \<in> set (snd (update_sat Temporal.Past a
        (qual_band I obs (lowest_tp a) (Ranges.Range (lowest_tp a) (seq a)))
        (qual_band I obs (highest_tp a) (Ranges.Range (lowest_tp a) (seq a))))))"
      using split_active_out_trace[of m active' "[]" "[]" "[]" obs I] mo' sa by simp
    then obtain a' where a': "a' \<in> set active'"
      and ma': "m \<in> set (snd (update_sat Temporal.Past a'
          (qual_band I obs (lowest_tp a') (Ranges.Range (lowest_tp a') (seq a')))
          (qual_band I obs (highest_tp a') (Ranges.Range (lowest_tp a') (seq a')))))"
      by auto
    from a' obtain s0 where s0: "s0 \<in> set (active sats)"
      and ae: "a' = pseq_fn_sat Temporal.Past s0 pseq'" unfolding active'_def by auto
    have geom: "lowest_tp a' = lowest_tp s0 \<and> highest_tp a' = highest_tp s0"
      using ae by (simp add: pseq_fn_sat_geom)
    have outg: "lowest_out a' = lowest_out s0 \<and> highest_out a' = highest_out s0"
      using ae by (simp add: pseq_fn_sat_out)
    have seqfm: "seq a' = max (seq s0) (up (get_pseq Temporal.Past (highest_tp s0) pseq'))"
      using ae by (simp add: pseq_fn_sat_def Let_def)
    have seqle: "seq s0 \<le> seq a'" using seqfm by simp
    have wfs0: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s0" using wfa s0 by blast
    have pre0: "wf_Sat_pre Temporal.Past proj ooov\<alpha> ooov\<beta> v s0" by (rule wf_Sat_imp_pre[OF wfs0])
    have htho: "highest_tp s0 \<le> highest_out s0" and hoseq: "highest_out s0 \<le> seq s0"
      and beta_ht: "(v, highest_tp s0) \<in> ooov\<beta>"
      and run_pre: "\<forall>k\<in>{highest_tp s0 + 1..seq s0}. (proj v, k) \<in> ooov\<alpha>"
      using pre0 by (auto simp: wf_Sat_pre_Past_unfold)
    have eok: "sat_endpoints_ok Temporal.Past I obs s0"
      using wf s0 by (simp add: wf_Sats_Past_iff_guarded)
    from eok obtain a1 b1 a2 b2 where
      pa0: "qual_band I obs (lowest_tp s0) (Ranges.Range (lowest_tp s0) (seq s0)) = Ranges.Range a1 b1"
      and ca0: "qual_band I obs (highest_tp s0) (Ranges.Range (lowest_tp s0) (seq s0)) = Ranges.Range a2 b2"
      and lo_pl: "lowest_out s0 = a1"
      and ho_pl: "highest_out s0 = b2"
      by (auto simp: sat_endpoints_ok_Past_def)
    have lo_eq: "lowest_out s0 = max a1 (lowest_tp s0)"
      using qual_band_bounds(1)[OF pa0] lo_pl by simp
    have ho_eq: "highest_out s0 = min b2 (seq s0)"
      using qual_band_bounds(3)[OF ca0] ho_pl by simp
    have a2ho: "a2 \<le> highest_out s0"
      using qual_band_le[OF ca0] ho_pl by simp
    from update_sat_out_cases[OF ma']
    have cases: "(\<exists>aa bb. qual_band I obs (lowest_tp a') (Ranges.Range (lowest_tp a') (seq a')) = Ranges.Range aa bb
                    \<and> aa \<le> m \<and> m < lowest_out a')
        \<or> (\<exists>cc dd. qual_band I obs (highest_tp a') (Ranges.Range (lowest_tp a') (seq a')) = Ranges.Range cc dd
                    \<and> highest_out a' < m \<and> m \<le> dd)"
      and mfrm: "lowest_tp a' \<le> m" and mseq: "m \<le> seq a'" by blast+
    show ?thesis
      using cases
    proof (elim disjE exE conjE)
      fix aa bb assume prE: "qual_band I obs (lowest_tp a') (Ranges.Range (lowest_tp a') (seq a')) = Ranges.Range aa bb"
        and aam: "aa \<le> m" and mlo: "m < lowest_out a'"
      from qual_band_extend_up[OF pa0 seqle] obtain b1' where
        prE': "qual_band I obs (lowest_tp s0) (Ranges.Range (lowest_tp s0) (seq a')) = Ranges.Range a1 b1'"
        by blast
      have aaeq: "aa = a1" using prE prE' geom by simp
      have "max a1 (lowest_tp s0) \<le> m" using aam aaeq mfrm geom by simp
      hence "lowest_out a' \<le> m" using lo_eq outg by simp
      with mlo have False by simp
      thus ?thesis ..
    next
      fix cc dd assume crE: "qual_band I obs (highest_tp a') (Ranges.Range (lowest_tp a') (seq a')) = Ranges.Range cc dd"
        and hom: "highest_out a' < m" and mdd: "m \<le> dd"
      from qual_band_extend_up[OF ca0 seqle] obtain b2' where
        crE': "qual_band I obs (highest_tp s0) (Ranges.Range (lowest_tp s0) (seq a')) = Ranges.Range a2 b2'"
        by blast
      have cceq: "cc = a2" and ddeq: "dd = b2'" using crE crE' geom by simp_all
      have a2m: "a2 \<le> m" using a2ho hom outg by simp
      have inb: "in_range m (qual_band I obs (highest_tp s0) (Ranges.Range (lowest_tp s0) (seq a')))"
        using crE' a2m mdd ddeq by (simp add: in_range_def)
      have qm: "tp_qualifies I obs (highest_tp s0) m"
        and inr: "in_range m (Ranges.Range (lowest_tp s0) (seq a'))"
        using qual_band_in_range[OF wfobs] inb by blast+
      have run: "\<forall>k\<in>{highest_tp s0 + 1..<m + 1}. (proj v, k) \<in> ooov\<alpha>'"
      proof
        fix k assume k: "k \<in> {highest_tp s0 + 1..<m + 1}"
        hence htk: "highest_tp s0 < k" and km: "k \<le> m" by auto
        show "(proj v, k) \<in> ooov\<alpha>'"
        proof (cases "k \<le> seq s0")
          case True
          have "(proj v, k) \<in> ooov\<alpha>" using run_pre htk True by auto
          thus ?thesis using sub by blast
        next
          case False
          have kW: "k \<le> up (get_pseq Temporal.Past (highest_tp s0) pseq')"
          proof -
            have "seq s0 < m" using False km by simp
            hence "seq a' = up (get_pseq Temporal.Past (highest_tp s0) pseq')"
              using seqfm mseq by (auto simp: max_def split: if_splits)
            thus ?thesis using km mseq by simp
          qed
          show ?thesis
            by (rule get_pseq_run_alpha_live[where proj=proj and v=v, OF inv' htk kW])
        qed
      qed
      have htm: "highest_tp s0 \<le> m" using htho hom outg by simp
      have seqm: "(v, m, highest_tp s0) \<in> SEQ proj ooov\<alpha>' ooov\<beta>"
        using htm beta_ht run by (auto simp: SEQ_def)
      have notold: "(v, m, highest_tp s0) \<notin> SEQ proj ooov\<alpha> ooov\<beta>"
      proof
        assume "(v, m, highest_tp s0) \<in> SEQ proj ooov\<alpha> ooov\<beta>"
        hence runo: "\<forall>k\<in>{highest_tp s0 + 1..<m + 1}. (proj v, k) \<in> ooov\<alpha>" by (auto simp: SEQ_def)
        have rso: "region_subsumes proj I obs ooov\<alpha> v s0" using wfs0 by (simp add: wf_Sat_def)
        have "m \<le> highest_out s0"
          using rso pre0 htm qm runo unfolding region_subsumes_def by (fastforce simp: wf_Sat_pre_Past_unfold)
        thus False using hom outg by simp
      qed
      have aht: "L (highest_tp s0)" by (rule newwit[OF seqm qm notold])
      show ?thesis using seqm qm aht by blast
    qed
  qed
qed

lemma update_alpha_out_gc:
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats Temporal.Past L proj I obs ooov\<alpha> ooov\<beta> v sats"
      and pmax:  "parked_nq proj ooov\<alpha> I obs v sats"
      and inv':  "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>' \<and> LA k}"
      and dist': "distinct pseq'"
      and sub:   "ooov\<alpha> \<subseteq> ooov\<alpha>'"
      and newlive: "\<And>tp q. tp \<le> q \<Longrightarrow> \<not> tp_fails I obs tp q \<Longrightarrow>
                       (\<forall>k\<in>{tp+1..<q+1}. (proj v,k) \<in> ooov\<alpha>') \<Longrightarrow> \<not> (\<forall>k\<in>{tp+1..<q+1}. (proj v,k) \<in> ooov\<alpha>) \<Longrightarrow>
                       \<forall>k. tp < k \<and> k \<le> q \<longrightarrow> LA k"
      and newwit: "\<And>j m. (v, m, j) \<in> SEQ proj ooov\<alpha>' ooov\<beta> \<Longrightarrow> tp_qualifies I obs j m \<Longrightarrow>
                       (v, m, j) \<notin> SEQ proj ooov\<alpha> ooov\<beta> \<Longrightarrow> L j"
      and dedup: "\<And>j m a. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<Longrightarrow> tp_qualifies I obs j m \<Longrightarrow>
                       (v, m, a) \<in> SEQ proj ooov\<alpha>' ooov\<beta> \<Longrightarrow> tp_qualifies I obs a m \<Longrightarrow>
                       (v, m, a) \<notin> SEQ proj ooov\<alpha> ooov\<beta> \<Longrightarrow> L j"
  shows "set (snd (update_alpha_sats Temporal.Past sats pseq' obs I))
       = {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha>' ooov\<beta> \<and> tp_qualifies I obs j m}
         - {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j m}"
proof -
  have wf'': "wf_Sats Temporal.Past L proj I obs ooov\<alpha>' ooov\<beta> v
                (fst (update_alpha_sats Temporal.Past sats pseq' obs I))"
    by (rule wf_Sats_update_alpha_sats[OF wfobs wf pmax inv' dist' sub newlive])
  define active' where "active' = map (\<lambda>sat. pseq_fn_sat Temporal.Past sat pseq') (active sats)"
  define parked' where "parked' = map (\<lambda>sat. pseq_fn_seq Temporal.Past sat pseq') (parked sats)"
  have ua: "update_alpha_sats Temporal.Past sats pseq' obs I = update_sats_time Temporal.Past (Sats active' parked') obs I"
    by (simp add: update_alpha_sats_def Let_def active'_def parked'_def)
  obtain prk unp out where sp: "split_on_opt_time_passive Temporal.Past parked' [] [] [] obs I = (prk, unp, out)"
    by (cases "split_on_opt_time_passive Temporal.Past parked' [] [] [] obs I") auto
  obtain kept upd out' where sa: "split_on_opt_time_active Temporal.Past active' [] [] [] obs I = (kept, upd, out')"
    by (cases "split_on_opt_time_active Temporal.Past active' [] [] [] obs I") auto
  obtain nact out'' where au: "apply_updates_list Temporal.Past kept (unp @ upd) [] = (nact, out'')"
    by (cases "apply_updates_list Temporal.Past kept (unp @ upd) []") auto
  have snd_eq: "snd (update_alpha_sats Temporal.Past sats pseq' obs I)
      = filter (\<lambda>q. q \<notin> set (concat (map (\<lambda>s. [lowest_out s ..< highest_out s + 1]) active'))) (List.remdups (out @ out' @ out''))"
    using ua sp sa au by (simp add: update_sats_time_def Let_def)
  have nact_eq: "active (fst (update_alpha_sats Temporal.Past sats pseq' obs I)) = nact"
    using ua sp sa au by (simp add: update_sats_time_def Let_def)
  have av'_out: "(\<Union>s\<in>set active'. {lowest_out s..highest_out s}) = (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
    by (auto simp: active'_def pseq_fn_sat_out)
  show ?thesis
  proof (rule set_eqI, rule iffI)
    fix m assume mo: "m \<in> set (snd (update_alpha_sats Temporal.Past sats pseq' obs I))"
    have "\<exists>a. (v, m, a) \<in> SEQ proj ooov\<alpha>' ooov\<beta> \<and> tp_qualifies I obs a m \<and> L a"
      by (rule update_alpha_emit_anchored[OF wfobs wf pmax inv' dist' sub newlive newwit mo])
    then obtain a where seqa: "(v, m, a) \<in> SEQ proj ooov\<alpha>' ooov\<beta>"
      and tqa: "tp_qualifies I obs a m" and aa: "L a" by blast
    have mnc: "m \<notin> set (concat (map (\<lambda>s. [lowest_out s ..< highest_out s + 1]) active'))"
      using mo unfolding snd_eq by simp
    have notold: "m \<notin> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
      using mnc av'_out by fastforce
    have mNEW: "m \<in> {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha>' ooov\<beta> \<and> tp_qualifies I obs j m}"
      using seqa tqa by blast
    have mNOTOLD: "m \<notin> {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j m}"
    proof
      assume "m \<in> {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j m}"
      then obtain j where seqj: "(v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta>"
        and tqj: "tp_qualifies I obs j m" by blast
      show False
      proof (cases "\<forall>k\<in>{a + 1..<m + 1}. (proj v, k) \<in> ooov\<alpha>")
        case True
        have am: "a \<le> m" and abeta: "(v, a) \<in> ooov\<beta>" using seqa by (auto simp: SEQ_def)
        have seqa_old: "(v, m, a) \<in> SEQ proj ooov\<alpha> ooov\<beta>" using am abeta True by (auto simp: SEQ_def)
        from seq_imp_active_out_gc[OF wf seqa_old tqa aa]
        obtain s where "s \<in> set (active sats)" and "lowest_out s \<le> m \<and> m \<le> highest_out s" by blast
        thus False using notold by auto
      next
        case False
        then obtain k where kr: "k \<in> {a + 1..<m + 1}" and knot: "(proj v, k) \<notin> ooov\<alpha>" by blast
        have newa: "(v, m, a) \<notin> SEQ proj ooov\<alpha> ooov\<beta>" using kr knot by (auto simp: SEQ_def)
        have aj: "L j" by (rule dedup[OF seqj tqj seqa tqa newa])
        from seq_imp_active_out_gc[OF wf seqj tqj aj]
        obtain s where "s \<in> set (active sats)" and "lowest_out s \<le> m \<and> m \<le> highest_out s" by blast
        thus False using notold by auto
      qed
    qed
    show "m \<in> {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha>' ooov\<beta> \<and> tp_qualifies I obs j m}
             - {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j m}"
      using mNEW mNOTOLD by blast
  next
    fix m assume "m \<in> {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha>' ooov\<beta> \<and> tp_qualifies I obs j m}
             - {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j m}"
    then obtain j where seqj: "(v, m, j) \<in> SEQ proj ooov\<alpha>' ooov\<beta>"
      and tqj: "tp_qualifies I obs j m"
      and mold: "m \<notin> {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j m}" by blast
    have newch: "(v, m, j) \<notin> SEQ proj ooov\<alpha> ooov\<beta>" using tqj mold by blast
    have aj: "L j" by (rule newwit[OF seqj tqj newch])
    have mnew_cov: "m \<in> (\<Union>s\<in>set nact. {lowest_out s..highest_out s})"
      using seq_imp_active_out_gc[OF wf'' seqj tqj aj] nact_eq by auto
    have mold_cov: "m \<notin> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
    proof
      assume "m \<in> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
      then obtain s where s: "s \<in> set (active sats)"
        and m1: "lowest_out s \<le> m" and m2: "m \<le> highest_out s" by auto
      from active_out_imp_seq_gc[OF wf s m1 m2] mold show False by blast
    qed
    \<comment> \<open>claimA: new reach \<subseteq> old reach \<union> emitted, via the ' kept/updates machinery\<close>
    have kc: "\<forall>a\<in>set kept. wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v a"
     and kc2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) kept"
     and kc4: "\<not> overlap kept Temporal.Past"
     and kc6: "\<forall>a\<in>set kept. sat_endpoints_ok Temporal.Past I obs a"
    proof -
      have "(\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Past active' [] [] [] obs I)). wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v s)
          \<and> sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (fst (split_on_opt_time_active Temporal.Past active' [] [] [] obs I))
          \<and> \<not> overlap (fst (split_on_opt_time_active Temporal.Past active' [] [] [] obs I)) Temporal.Past
          \<and> (\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Past active' [] [] [] obs I)). sat_endpoints_ok Temporal.Past I obs s)"
        unfolding active'_def by (rule update_alpha_sats_kept_wf'[OF wfobs wf inv' dist' sub newlive])
      thus "\<forall>a\<in>set kept. wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v a"
        "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) kept"
        "\<not> overlap kept Temporal.Past"
        "\<forall>a\<in>set kept. sat_endpoints_ok Temporal.Past I obs a"
        using sa by simp_all
    qed
    have uwf: "\<forall>x\<in>set (unp @ upd). wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v x \<and> sat_endpoints_ok Temporal.Past I obs x"
    proof -
      have "\<forall>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Past parked' [] [] [] obs I))
               @ fst (snd (split_on_opt_time_active Temporal.Past active' [] [] [] obs I))).
            wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v s \<and> sat_endpoints_ok Temporal.Past I obs s"
        unfolding active'_def parked'_def by (rule update_alpha_sats_updates_wf'[OF wfobs wf pmax inv' dist' sub newlive])
      thus ?thesis using sp sa by simp
    qed
    have aul_sub: "(\<Union>s\<in>set nact. {lowest_out s..highest_out s})
        \<subseteq> (\<Union>s\<in>set kept. {lowest_out s..highest_out s}) \<union> (\<Union>s\<in>set (unp @ upd). {lowest_out s..highest_out s})"
      using apply_updates_list_reach_subset[OF wfobs kc kc2 kc4 kc6 uwf] au by simp
    have kept_sub: "set kept \<subseteq> set active'"
      using split_active_old_subset[of Temporal.Past active' "[]" "[]" "[]" obs I] sa by simp
    have unp_out: "(\<Union>s\<in>set unp. {lowest_out s..highest_out s}) = set out"
    proof -
      have "set (snd (snd (split_on_opt_time_passive Temporal.Past parked' [] [] [] obs I)))
          = (\<Union>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Past parked' [] [] [] obs I))). {lowest_out s..highest_out s})"
        by (rule split_passive_out_unparked_gen) simp
      thus ?thesis using sp by auto
    qed
    have act'_bounds: "\<forall>s\<in>set active'. lowest_tp s \<le> lowest_out s \<and> lowest_out s \<le> highest_out s \<and> highest_out s \<le> seq s"
    proof
      fix s assume "s \<in> set active'"
      then obtain s0 where s0: "s0 \<in> set (active sats)" and se: "s = pseq_fn_sat Temporal.Past s0 pseq'"
        unfolding active'_def by auto
      have "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s0" using wf s0 by (simp add: wf_Sats_Past_iff_guarded)
      hence "lowest_tp s0 \<le> lowest_out s0 \<and> lowest_out s0 \<le> highest_out s0 \<and> highest_out s0 \<le> seq s0"
        by (auto simp: wf_Sat_def wf_Sat_pre_def)
      thus "lowest_tp s \<le> lowest_out s \<and> lowest_out s \<le> highest_out s \<and> highest_out s \<le> seq s"
        using se by (auto simp: pseq_fn_sat_def Let_def)
    qed
    have upd_sub: "(\<Union>s\<in>set upd. {lowest_out s..highest_out s}) \<subseteq> (\<Union>s\<in>set active'. {lowest_out s..highest_out s}) \<union> set out'"
    proof -
      have "(\<Union>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Past active' [] [] [] obs I))). {lowest_out s..highest_out s})
          \<subseteq> (\<Union>s\<in>set ([]::Sat list). {lowest_out s..highest_out s}) \<union> (\<Union>s\<in>set active'. {lowest_out s..highest_out s})
            \<union> set (snd (snd (split_on_opt_time_active Temporal.Past active' [] [] [] obs I)))"
        by (rule split_active_upd_reach[OF act'_bounds])
      thus ?thesis using sa by simp
    qed
    have memout: "m \<in> set (out @ out' @ out'')"
    proof -
      from mnew_cov aul_sub have "m \<in> (\<Union>s\<in>set kept. {lowest_out s..highest_out s})
          \<or> m \<in> (\<Union>s\<in>set unp. {lowest_out s..highest_out s}) \<or> m \<in> (\<Union>s\<in>set upd. {lowest_out s..highest_out s})"
      proof -
        from mnew_cov aul_sub have "m \<in> (\<Union>s\<in>set kept. {lowest_out s..highest_out s})
            \<union> (\<Union>s\<in>set (unp @ upd). {lowest_out s..highest_out s})" by (rule rev_subsetD)
        thus ?thesis by (simp only: set_append UN_Un Un_iff)
      qed
      then show ?thesis
      proof (elim disjE)
        assume "m \<in> (\<Union>s\<in>set kept. {lowest_out s..highest_out s})"
        hence "m \<in> (\<Union>s\<in>set active'. {lowest_out s..highest_out s})" using kept_sub by auto
        hence False using av'_out mold_cov by auto
        thus ?thesis ..
      next
        assume "m \<in> (\<Union>s\<in>set unp. {lowest_out s..highest_out s})"
        thus ?thesis using unp_out by auto
      next
        assume mu2: "m \<in> (\<Union>s\<in>set upd. {lowest_out s..highest_out s})"
        from mu2 upd_sub
        have "m \<in> (\<Union>s\<in>set active'. {lowest_out s..highest_out s}) \<union> set out'" by (rule rev_subsetD)
        hence "m \<in> (\<Union>s\<in>set active'. {lowest_out s..highest_out s}) \<or> m \<in> set out'" by (simp only: Un_iff)
        thus ?thesis using av'_out mold_cov by auto
      qed
    qed
    have notoldc: "m \<notin> set (concat (map (\<lambda>s. [lowest_out s ..< highest_out s + 1]) active'))"
      using mold_cov av'_out by fastforce
    show "m \<in> set (snd (update_alpha_sats Temporal.Past sats pseq' obs I))"
      unfolding snd_eq using memout notoldc by auto
  qed
qed

lemma insert_alpha_out_gc:
  assumes wf: "wf_temporal_gc Temporal.Past LB LA ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs back_index sats_seqs"
      and aivi: "LA v i"
      and pmax: "\<And>inner pseq b sats. sats_seqs v = Some (inner, pseq) \<Longrightarrow> inner b = Some sats \<Longrightarrow>
                   parked_nq proj ooov\<alpha> I obs b sats"
      and newlive: "\<And>b tp q. proj b = v \<Longrightarrow> tp \<le> q \<Longrightarrow> \<not> tp_fails I obs tp q \<Longrightarrow>
                       (\<forall>k\<in>{tp+1..<q+1}. (proj b,k) \<in> insert (v, i) ooov\<alpha>) \<Longrightarrow> \<not> (\<forall>k\<in>{tp+1..<q+1}. (proj b,k) \<in> ooov\<alpha>) \<Longrightarrow>
                       \<forall>k. tp < k \<and> k \<le> q \<longrightarrow> LA v k"
      and newwit: "\<And>b j m. proj b = v \<Longrightarrow> (b, m, j) \<in> SEQ proj (insert (v, i) ooov\<alpha>) ooov\<beta> \<Longrightarrow> tp_qualifies I obs j m \<Longrightarrow>
                       (b, m, j) \<notin> SEQ proj ooov\<alpha> ooov\<beta> \<Longrightarrow> LB v j"
      and dedup: "\<And>b j m a. proj b = v \<Longrightarrow> (b, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<Longrightarrow> tp_qualifies I obs j m \<Longrightarrow>
                       (b, m, a) \<in> SEQ proj (insert (v, i) ooov\<alpha>) ooov\<beta> \<Longrightarrow> tp_qualifies I obs a m \<Longrightarrow>
                       (b, m, a) \<notin> SEQ proj ooov\<alpha> ooov\<beta> \<Longrightarrow> LB v j"
      and Sobs: "wf_obs_seq obs"
  shows "{(w, m). \<exists>is. (w, is) \<in> set (snd (insert_alpha Temporal.Past v i obs I (back_index_add_\<alpha> v back_index) sats_seqs))
                       \<and> m \<in> set is}
       = SINCE I obs attrs (insert (v, i) ooov\<alpha>) ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>"
proof -
  let ?\<alpha>' = "insert (v, i) ooov\<alpha>"
  let ?bi' = "back_index_add_\<alpha> v back_index"
  have to_maps: "{(w, m). \<exists>is. (w, is) \<in> set (snd (insert_alpha Temporal.Past v i obs I ?bi' sats_seqs))
                               \<and> m \<in> set is}
      = set (List.maps (\<lambda>(w, is). map (\<lambda>m. (w, m)) is)
              (snd (insert_alpha Temporal.Past v i obs I ?bi' sats_seqs)))"
    by (rule maps_pair_set[symmetric])
  from wf[unfolded wf_temporal_gc_Past_unfold] have S3: "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)"
    and S5: "attrs (1 :: 2) = fv_tra \<alpha>" and S6: "attrs (2 :: 2) = fv_tra \<beta>" by auto
  from wf[unfolded wf_temporal_gc_Past_unfold] have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key
                    \<and> wf_Sats Temporal.Past (LB \<alpha>_key) proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
        \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> LA \<alpha>_key i})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> LA \<alpha>_key i} = {}"
    by auto
  from wf[unfolded wf_temporal_gc_Past_unfold] have GLB: "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> LB (proj b) j \<longrightarrow>
      (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats)" by blast
  have pj: "perm_tuple (attrs 2) (attrs 1) = proj" using S3 S5 S6 by simp
  have since_seq: "\<And>w m A. ((w, m) \<in> SINCE I obs attrs A ooov\<beta>)
        = (\<exists>j. (w, m, j) \<in> SEQ proj A ooov\<beta> \<and> tp_qualifies I obs j m)"
    by (auto simp: SINCE_def SEQ_def pj)
  define D where "D = (\<lambda>w. {m. \<exists>j. (w, m, j) \<in> SEQ proj ?\<alpha>' ooov\<beta> \<and> tp_qualifies I obs j m}
                          - {m. \<exists>j. (w, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j m})"
  have Dchar: "\<And>w. D w = {m. (w, m) \<in> SINCE I obs attrs ?\<alpha>' ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>}"
    unfolding D_def using since_seq by auto
  \<comment> \<open>every novel pair's \<beta>-key has a stored cell — the GC replacement of the base's cov\<close>
  have novelcell: "\<And>w m. (w, m) \<in> SINCE I obs attrs ?\<alpha>' ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>
      \<Longrightarrow> proj w = v \<and> (\<exists>inner pseq sats. sats_seqs v = Some (inner, pseq) \<and> inner w = Some sats)"
  proof -
    fix w m assume mem: "(w, m) \<in> SINCE I obs attrs ?\<alpha>' ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>"
    have pin: "(w, m) \<in> SINCE I obs attrs ?\<alpha>' ooov\<beta>"
      and pout: "(w, m) \<notin> SINCE I obs attrs ooov\<alpha> ooov\<beta>" using mem by auto
    from pin obtain j where seqw: "(w, m, j) \<in> SEQ proj ?\<alpha>' ooov\<beta>"
      and tq: "tp_qualifies I obs j m" using since_seq by blast
    have jm: "j \<le> m" and bj: "(w, j) \<in> ooov\<beta>"
      and chain: "\<forall>k\<in>{j + 1..<m + 1}. (proj w, k) \<in> ?\<alpha>'"
      using seqw by (auto simp: SEQ_def)
    have "\<not> (\<forall>k\<in>{j + 1..<m + 1}. (proj w, k) \<in> ooov\<alpha>)"
    proof
      assume "\<forall>k\<in>{j + 1..<m + 1}. (proj w, k) \<in> ooov\<alpha>"
      hence "(w, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta>" using jm bj by (auto simp: SEQ_def)
      hence "(w, m) \<in> SINCE I obs attrs ooov\<alpha> ooov\<beta>" using tq since_seq by blast
      thus False using pout by simp
    qed
    then obtain k where kb: "k \<in> {j + 1..<m + 1}" and knot: "(proj w, k) \<notin> ooov\<alpha>" by blast
    have kin: "(proj w, k) \<in> ?\<alpha>'" using chain kb by blast
    have kvi: "(proj w, k) = (v, i)" using kin knot by auto
    have pwv: "proj w = v" and ki: "k = i" using kvi by auto
    have newch: "(w, m, j) \<notin> SEQ proj ooov\<alpha> ooov\<beta>" using kb knot by (auto simp: SEQ_def)
    have aj: "LB (proj w) j" using newwit[OF pwv seqw tq newch] pwv by simp
    from GLB bj aj obtain inner pseq sats where
      cell: "sats_seqs (proj w) = Some (inner, pseq)" and innw: "inner w = Some sats" by blast
    show "proj w = v \<and> (\<exists>inner pseq sats. sats_seqs v = Some (inner, pseq) \<and> inner w = Some sats)"
      using pwv cell innw by auto
  qed
  show ?thesis
  proof (cases "sats_seqs v")
    case None
    have lhs0: "snd (insert_alpha Temporal.Past v i obs I ?bi' sats_seqs) = []"
      using None by (simp add: insert_alpha_def)
    have delta0: "SINCE I obs attrs ?\<alpha>' ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta> = {}"
    proof (rule ccontr)
      assume "SINCE I obs attrs ?\<alpha>' ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta> \<noteq> {}"
      then obtain p where "p \<in> SINCE I obs attrs ?\<alpha>' ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>" by auto
      then obtain w m where "(w, m) \<in> SINCE I obs attrs ?\<alpha>' ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>"
        by (cases p) auto
      from novelcell[OF this] obtain inner pseq sats where "sats_seqs v = Some (inner, pseq)" by blast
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
    have cov: "\<And>w m. (w, m) \<in> SINCE I obs attrs ?\<alpha>' ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>
                  \<Longrightarrow> w \<in> set (back_index_all_\<beta> v back_index)"
    proof -
      fix w m assume mem: "(w, m) \<in> SINCE I obs attrs ?\<alpha>' ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>"
      from novelcell[OF mem] obtain inner pseq0 sats where
        c1: "sats_seqs v = Some (inner, pseq0)" and c2: "inner w = Some sats" by blast
      have "inner = inner_map" using c1 sq by simp
      hence "w \<in> dom inner_map" using c2 by auto
      thus "w \<in> set (back_index_all_\<beta> v back_index)" using dom\<beta> by simp
    qed
    have RHS_eq: "SINCE I obs attrs ?\<alpha>' ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>
        = (\<Union>w\<in>set (back_index_all_\<beta> v back_index). (\<lambda>m. (w, m)) ` (D w))"
    proof (rule set_eqI, rule iffI)
      fix x assume pin: "x \<in> SINCE I obs attrs ?\<alpha>' ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>"
      obtain w m where pwm: "x = (w, m)" by (cases x)
      have d: "(w, m) \<in> SINCE I obs attrs ?\<alpha>' ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>"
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
      have dm: "(w, m) \<in> SINCE I obs attrs ?\<alpha>' ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>"
        using mD by (simp add: Dchar)
      thus "x \<in> SINCE I obs attrs ?\<alpha>' ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>"
        using xwm by simp
    qed
    have outp_eq: "snd (insert_alpha Temporal.Past v i obs I ?bi' sats_seqs)
        = map (\<lambda>w. (w, snd (update_alpha_sats Temporal.Past
              (case inner_map w of None \<Rightarrow> Sats [] [] | Some x \<Rightarrow> x) (List.insert i pseq) obs I)))
            (back_index_all_\<beta> v back_index)"
      using sq by (simp add: insert_alpha_def Let_def case_prod_beta comp_def)
    have perw: "\<And>w. w \<in> set (back_index_all_\<beta> v back_index) \<Longrightarrow>
        set (snd (update_alpha_sats Temporal.Past
              (case inner_map w of None \<Rightarrow> Sats [] [] | Some x \<Rightarrow> x) (List.insert i pseq) obs I)) = D w"
    proof -
      fix w assume w: "w \<in> set (back_index_all_\<beta> v back_index)"
      have "w \<in> dom inner_map" using w dom\<beta> by simp
      then obtain sats0 where iw: "inner_map w = Some sats0" by auto
      have keyw: "w \<in> fst ` ooov\<beta> \<and> v = proj w
          \<and> wf_Sats Temporal.Past (LB v) proj I obs ooov\<alpha> ooov\<beta> w sats0"
        using PKin[rule_format, of v w] sq iw by (auto split: option.splits)
      have p\<beta>: "v = proj w" and wfw: "wf_Sats Temporal.Past (LB v) proj I obs ooov\<alpha> ooov\<beta> w sats0"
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
      show "set (snd (update_alpha_sats Temporal.Past
              (case inner_map w of None \<Rightarrow> Sats [] [] | Some x \<Rightarrow> x) (List.insert i pseq) obs I)) = D w"
        unfolding D_def ce
        by (rule update_alpha_out_gc[OF Sobs wfw pmax[OF sq iw] inv'' dpseq subset_insertI
              newlive[OF p\<beta>[symmetric]] newwit[OF p\<beta>[symmetric]] dedup[OF p\<beta>[symmetric]]])
    qed
    have lhsS: "set (List.maps (\<lambda>(w, is). map (\<lambda>m. (w, m)) is)
                  (snd (insert_alpha Temporal.Past v i obs I ?bi' sats_seqs)))
        = (\<Union>w\<in>set (back_index_all_\<beta> v back_index). (\<lambda>m. (w, m)) ` set (snd (update_alpha_sats Temporal.Past
              (case inner_map w of None \<Rightarrow> Sats [] [] | Some x \<Rightarrow> x) (List.insert i pseq) obs I)))"
      unfolding outp_eq by (auto simp: case_prod_beta)
    have lhsD: "(\<Union>w\<in>set (back_index_all_\<beta> v back_index). (\<lambda>m. (w, m)) ` set (snd (update_alpha_sats Temporal.Past
              (case inner_map w of None \<Rightarrow> Sats [] [] | Some x \<Rightarrow> x) (List.insert i pseq) obs I)))
        = (\<Union>w\<in>set (back_index_all_\<beta> v back_index). (\<lambda>m. (w, m)) ` (D w))"
    proof (rule SUP_cong[OF refl])
      fix w assume w: "w \<in> set (back_index_all_\<beta> v back_index)"
      show "(\<lambda>m. (w, m)) ` set (snd (update_alpha_sats Temporal.Past
              (case inner_map w of None \<Rightarrow> Sats [] [] | Some x \<Rightarrow> x) (List.insert i pseq) obs I))
          = (\<lambda>m. (w, m)) ` (D w)"
        using perw[OF w] by simp
    qed
    show ?thesis unfolding to_maps lhsS lhsD by (rule RHS_eq[symmetric])
  qed
qed

section \<open>PART 3: TS-input OUT leg\<close>
lemma update_time_emit_anchored:
  assumes wfobs:  "wf_obs_seq obs"
      and wf:     "wf_Sats Temporal.Past L proj I obs ooov\<alpha> ooov\<beta> v sats"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and pmax:   "parked_ts_bound proj ooov\<alpha> I obs' v sats"
      and newts:  "\<And>j m. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<Longrightarrow> tp_qualifies I obs' j m \<Longrightarrow>
                     \<not> tp_qualifies I obs j m \<Longrightarrow> L j"
      and m:      "m \<in> set (snd (update_sats_time Temporal.Past sats obs' I))"
  shows "\<exists>a. (v, m, a) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs' a m \<and> L a"
proof -
  have Sobs': "wf_obs_seq obs'" unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  obtain prk unp out where sp: "split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I = (prk, unp, out)"
    by (cases "split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I") auto
  obtain kept upd out' where sa: "split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I = (kept, upd, out')"
    by (cases "split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I") auto
  obtain nact out'' where au: "apply_updates_list Temporal.Past kept (unp @ upd) [] = (nact, out'')"
    by (cases "apply_updates_list Temporal.Past kept (unp @ upd) []") auto
  have snd_eq: "snd (update_sats_time Temporal.Past sats obs' I)
      = filter (\<lambda>q. q \<notin> set (concat (map (\<lambda>s. [lowest_out s ..< highest_out s + 1]) (active sats)))) (List.remdups (out @ out' @ out''))"
    using sp sa au by (simp add: update_sats_time_def Let_def)
  have wfa: "\<forall>s\<in>set (active sats). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s"
    using wf by (simp add: wf_Sats_Past_iff_guarded)
  have act_bounds: "\<forall>s\<in>set (active sats). lowest_tp s \<le> lowest_out s \<and> lowest_out s \<le> highest_out s \<and> highest_out s \<le> seq s"
    using wfa by (auto simp: wf_Sat_def wf_Sat_pre_def)
  have mem: "m \<in> set (out @ out' @ out'')"
    and notold: "m \<notin> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
    using m unfolding snd_eq by auto
  have out''_abs: "set out'' \<subseteq> set out \<union> set out' \<union> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
    by (rule update_sats_time_out''_absorb[OF act_bounds sp sa au])
  have mem2: "m \<in> set out \<or> m \<in> set out'"
  proof -
    from mem have m3: "m \<in> set out \<or> m \<in> set out' \<or> m \<in> set out''"
      by (simp only: set_append Un_iff)
    show ?thesis
    proof (cases "m \<in> set out''")
      case True
      from True out''_abs have "m \<in> set out \<union> set out' \<union> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
        by (rule rev_subsetD)
      hence "m \<in> set out \<or> m \<in> set out' \<or> m \<in> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
        by blast
      thus ?thesis using notold by blast
    next
      case False
      thus ?thesis using m3 by blast
    qed
  qed
  show ?thesis
  proof (cases "m \<in> set out")
    case True
    have unp_out: "set out = (\<Union>s\<in>set unp. {lowest_out s..highest_out s})"
    proof -
      have "set (snd (snd (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I)))
          = (\<Union>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I))). {lowest_out s..highest_out s})"
        by (rule split_passive_out_unparked_gen) simp
      thus ?thesis using sp by simp
    qed
    from True unp_out obtain u where u: "u \<in> set unp"
      and mu: "lowest_out u \<le> m" "m \<le> highest_out u" by auto
    have "set unp = set ([] :: Sat list) \<union> {sv. \<exists>s\<in>set (parked sats). \<exists>ov. compute_sat Temporal.Past (beta_tp s) I obs'
             [beta_tp s ..< Suc (sequence s)] = (Inr sv, ov)}"
      using split_passive_new_set[of "parked sats" "[]" "[]" "[]" obs' I] sp by simp
    with u obtain s0 ov where s0: "s0 \<in> set (parked sats)"
      and cs: "compute_sat Temporal.Past (beta_tp s0) I obs' [beta_tp s0 ..< Suc (sequence s0)] = (Inr u, ov)"
      by auto
    have bnd: "(v, beta_tp s0) \<in> ooov\<beta> \<and> run_bound proj I obs' ooov\<alpha> v (beta_tp s0) (sequence s0)"
      using update_time_parked_bound[OF wfobs wf obs' notlit tslo tshi pmax] s0 by blast
    have memb: "(v, beta_tp s0) \<in> ooov\<beta>" using bnd by blast
    have aliveb: "L (beta_tp s0)"
      using wf s0 by (simp add: wf_Sats_Past_iff_guarded alive_park_def)
    have wfu: "wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v u"
      by (rule compute_sat_Inr_wf_Sat_upt[where proj=proj and v=v, OF cs Sobs']) (use bnd in \<open>auto simp: run_bound_def\<close>)
    have lt: "lowest_tp u = beta_tp s0" and ht: "highest_tp u = beta_tp s0"
      using compute_sat_Inr_shape[OF cs] by simp_all
    have setu: "{lowest_out u..highest_out u} =
        {q. \<exists>j. (v, q, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> lowest_tp u \<le> j \<and> j \<le> highest_tp u
                \<and> tp_qualifies I obs' j q}"
      using wfu by (simp add: wf_Sat_def)
    have mIn: "m \<in> {lowest_out u..highest_out u}" using mu by simp
    from mIn[unfolded setu] obtain j where seqj: "(v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta>"
      and jb: "lowest_tp u \<le> j" "j \<le> highest_tp u" and tqj: "tp_qualifies I obs' j m" by auto
    have jeq: "j = beta_tp s0" using jb lt ht by simp
    show ?thesis using seqj tqj aliveb jeq by auto
  next
    case False
    have mo': "m \<in> set out'" using mem2 False by simp
    have "m \<in> set ([] :: nat list) \<or> (\<exists>a\<in>set (active sats). m \<in> set (snd (update_sat Temporal.Past a
        (qual_band I obs' (lowest_tp a) (Ranges.Range (lowest_tp a) (seq a)))
        (qual_band I obs' (highest_tp a) (Ranges.Range (lowest_tp a) (seq a))))))"
      using split_active_out_trace[of m "active sats" "[]" "[]" "[]" obs' I] mo' sa by simp
    then obtain s0 where s0: "s0 \<in> set (active sats)"
      and ms0: "m \<in> set (snd (update_sat Temporal.Past s0
          (qual_band I obs' (lowest_tp s0) (Ranges.Range (lowest_tp s0) (seq s0)))
          (qual_band I obs' (highest_tp s0) (Ranges.Range (lowest_tp s0) (seq s0)))))"
      by auto
    have wfs0: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s0" using wfa s0 by blast
    have pre0: "wf_Sat_pre Temporal.Past proj ooov\<alpha> ooov\<beta> v s0" by (rule wf_Sat_imp_pre[OF wfs0])
    have htho: "highest_tp s0 \<le> highest_out s0" and hoseq: "highest_out s0 \<le> seq s0"
      and beta_ht: "(v, highest_tp s0) \<in> ooov\<beta>" and beta_lt: "(v, lowest_tp s0) \<in> ooov\<beta>"
      and run_pre: "\<forall>k\<in>{highest_tp s0 + 1..seq s0}. (proj v, k) \<in> ooov\<alpha>"
      using pre0 by (auto simp: wf_Sat_pre_Past_unfold)
    have eok: "sat_endpoints_ok Temporal.Past I obs s0"
      using wf s0 by (simp add: wf_Sats_Past_iff_guarded)
    from eok obtain a1 b1 a2 b2 where
      pa0: "qual_band I obs (lowest_tp s0) (Ranges.Range (lowest_tp s0) (seq s0)) = Ranges.Range a1 b1"
      and ca0: "qual_band I obs (highest_tp s0) (Ranges.Range (lowest_tp s0) (seq s0)) = Ranges.Range a2 b2"
      and lo_pl: "lowest_out s0 = a1"
      and ho_pl: "highest_out s0 = b2"
      by (auto simp: sat_endpoints_ok_Past_def)
    have lo_eq: "lowest_out s0 = max a1 (lowest_tp s0)"
      using qual_band_bounds(1)[OF pa0] lo_pl by simp
    have ho_eq: "highest_out s0 = min b2 (seq s0)"
      using qual_band_bounds(3)[OF ca0] ho_pl by simp
    have a2ho: "a2 \<le> highest_out s0"
      using qual_band_le[OF ca0] ho_pl by simp
    have a1b1: "a1 \<le> b1"
    proof -
      let ?Q = "{q \<in> {lowest_tp s0..seq s0}. tp_qualifies I obs (lowest_tp s0) q}"
      have finQ: "finite ?Q" by simp
      have Qne: "?Q \<noteq> {}" and aMin: "a1 = Min ?Q" and bMax: "b1 = Max ?Q"
        using pa0 by (auto simp: qual_band_def Let_def split: if_splits)
      have "Min ?Q \<le> Max ?Q" by (rule Min_le[OF finQ Max_in[OF finQ Qne]])
      thus ?thesis using aMin bMax by simp
    qed
    have C9: "\<forall>k\<in>{lowest_tp s0 + 1..lowest_out s0}. (proj v, k) \<in> ooov\<alpha>"
      using wf s0 by (simp add: wf_Sats_Past_iff_guarded)
    from update_sat_out_cases[OF ms0]
    have cases: "(\<exists>aa bb. qual_band I obs' (lowest_tp s0) (Ranges.Range (lowest_tp s0) (seq s0)) = Ranges.Range aa bb
                    \<and> aa \<le> m \<and> m < lowest_out s0)
        \<or> (\<exists>cc dd. qual_band I obs' (highest_tp s0) (Ranges.Range (lowest_tp s0) (seq s0)) = Ranges.Range cc dd
                    \<and> highest_out s0 < m \<and> m \<le> dd)"
      and mfrm: "lowest_tp s0 \<le> m" and mseq: "m \<le> seq s0" by blast+
    show ?thesis
      using cases
    proof (elim disjE exE conjE)
      \<comment> \<open>LOWER side: anchored at lowest_tp s0; its deadness is excluded by the freeze.\<close>
      fix aa bb assume prE: "qual_band I obs' (lowest_tp s0) (Ranges.Range (lowest_tp s0) (seq s0)) = Ranges.Range aa bb"
        and aam: "aa \<le> m" and mlo: "m < lowest_out s0"
      have bandmono: "aa \<le> a1 \<and> b1 \<le> bb"
        by (rule qual_band_obs_insert_mono[OF wfobs notlit tslo tshi pa0 prE[unfolded obs']])
      have ma1: "m < a1" using mlo mfrm lo_eq by (auto simp: max_def split: if_splits)
      have mbb: "m \<le> bb" using ma1 a1b1 bandmono by simp
      have inb: "in_range m (qual_band I obs' (lowest_tp s0) (Ranges.Range (lowest_tp s0) (seq s0)))"
        using prE aam mbb by (simp add: in_range_def)
      have qm': "tp_qualifies I obs' (lowest_tp s0) m"
        using qual_band_in_range[OF Sobs'] inb by blast
      have run: "\<forall>k\<in>{lowest_tp s0 + 1..<m + 1}. (proj v, k) \<in> ooov\<alpha>"
      proof
        fix k assume "k \<in> {lowest_tp s0 + 1..<m + 1}"
        hence "k \<in> {lowest_tp s0 + 1..lowest_out s0}" using mlo by auto
        thus "(proj v, k) \<in> ooov\<alpha>" using C9 by blast
      qed
      have seqm: "(v, m, lowest_tp s0) \<in> SEQ proj ooov\<alpha> ooov\<beta>"
        using mfrm beta_lt run by (auto simp: SEQ_def)
      have nq: "\<not> tp_qualifies I obs (lowest_tp s0) m"
      proof
        assume qold: "tp_qualifies I obs (lowest_tp s0) m"
        have "in_range m (qual_band I obs (lowest_tp s0) (Ranges.Range (lowest_tp s0) (seq s0)))"
          using qual_band_in_range[OF wfobs] qold mfrm mseq by (auto simp: in_range_def)
        hence "a1 \<le> m" using pa0 by (simp add: in_range_def)
        thus False using ma1 by simp
      qed
      have alt: "L (lowest_tp s0)" by (rule newts[OF seqm qm' nq])
      show ?thesis using seqm qm' alt by blast
    next
      \<comment> \<open>UPPER side: anchored at the alive highest_tp s0.\<close>
      fix cc dd assume crE: "qual_band I obs' (highest_tp s0) (Ranges.Range (lowest_tp s0) (seq s0)) = Ranges.Range cc dd"
        and hom: "highest_out s0 < m" and mdd: "m \<le> dd"
      have bandmono: "cc \<le> a2 \<and> b2 \<le> dd"
        by (rule qual_band_obs_insert_mono[OF wfobs notlit tslo tshi ca0 crE[unfolded obs']])
      have ccm: "cc \<le> m" using bandmono a2ho hom by simp
      have inb: "in_range m (qual_band I obs' (highest_tp s0) (Ranges.Range (lowest_tp s0) (seq s0)))"
        using crE ccm mdd by (simp add: in_range_def)
      have qm': "tp_qualifies I obs' (highest_tp s0) m"
        using qual_band_in_range[OF Sobs'] inb by blast
      have run: "\<forall>k\<in>{highest_tp s0 + 1..<m + 1}. (proj v, k) \<in> ooov\<alpha>"
      proof
        fix k assume "k \<in> {highest_tp s0 + 1..<m + 1}"
        hence "k \<in> {highest_tp s0 + 1..seq s0}" using mseq by auto
        thus "(proj v, k) \<in> ooov\<alpha>" using run_pre by blast
      qed
      have htm: "highest_tp s0 \<le> m" using htho hom by simp
      have seqm: "(v, m, highest_tp s0) \<in> SEQ proj ooov\<alpha> ooov\<beta>"
        using htm beta_ht run by (auto simp: SEQ_def)
      have nq2: "\<not> tp_qualifies I obs (highest_tp s0) m"
      proof
        assume qold: "tp_qualifies I obs (highest_tp s0) m"
        have rso: "region_subsumes proj I obs ooov\<alpha> v s0" using wfs0 by (simp add: wf_Sat_def)
        have "m \<le> highest_out s0"
          using rso pre0 htm qold run unfolding region_subsumes_def by (fastforce simp: wf_Sat_pre_Past_unfold)
        thus False using hom by simp
      qed
      have aht: "L (highest_tp s0)" by (rule newts[OF seqm qm' nq2])
      show ?thesis using seqm qm' aht by blast
    qed
  qed
qed

lemma update_time_out_gc:
  assumes wfobs:  "wf_obs_seq obs"
      and wf:     "wf_Sats Temporal.Past L proj I obs ooov\<alpha> ooov\<beta> v sats"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and afroz:  "\<forall>s\<in>set (active sats). ts_frozen proj I obs obs' ooov\<alpha> v s"
      and pmax:   "parked_ts_bound proj ooov\<alpha> I obs' v sats"
      and newts:  "\<And>j m. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<Longrightarrow> tp_qualifies I obs' j m \<Longrightarrow>
                     \<not> tp_qualifies I obs j m \<Longrightarrow> L j"
      and dedup:  "\<And>j m a. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<Longrightarrow> tp_qualifies I obs j m \<Longrightarrow>
                     (v, m, a) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<Longrightarrow> tp_qualifies I obs' a m \<Longrightarrow>
                     \<not> tp_qualifies I obs a m \<Longrightarrow> L j"
  shows "set (snd (update_sats_time Temporal.Past sats obs' I))
       = {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs' j m}
         - {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j m}"
proof -
  have Sobs': "wf_obs_seq obs'" unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  have wf'': "wf_Sats Temporal.Past L proj I obs' ooov\<alpha> ooov\<beta> v (fst (update_sats_time Temporal.Past sats obs' I))"
    by (rule wf_Sats_update_sats_time[OF wf obs' wfobs notlit tslo tshi afroz pmax])
  obtain prk unp out where sp: "split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I = (prk, unp, out)"
    by (cases "split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I") auto
  obtain kept upd out' where sa: "split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I = (kept, upd, out')"
    by (cases "split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I") auto
  obtain nact out'' where au: "apply_updates_list Temporal.Past kept (unp @ upd) [] = (nact, out'')"
    by (cases "apply_updates_list Temporal.Past kept (unp @ upd) []") auto
  have snd_eq: "snd (update_sats_time Temporal.Past sats obs' I)
      = filter (\<lambda>q. q \<notin> set (concat (map (\<lambda>s. [lowest_out s ..< highest_out s + 1]) (active sats)))) (List.remdups (out @ out' @ out''))"
    using sp sa au by (simp add: update_sats_time_def Let_def)
  have nact_eq: "active (fst (update_sats_time Temporal.Past sats obs' I)) = nact"
    using sp sa au by (simp add: update_sats_time_def Let_def)
  show ?thesis
  proof (rule set_eqI, rule iffI)
    fix m assume mo: "m \<in> set (snd (update_sats_time Temporal.Past sats obs' I))"
    have "\<exists>a. (v, m, a) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs' a m \<and> L a"
      by (rule update_time_emit_anchored[OF wfobs wf obs' notlit tslo tshi pmax newts mo])
    then obtain a where seqa: "(v, m, a) \<in> SEQ proj ooov\<alpha> ooov\<beta>"
      and tqa: "tp_qualifies I obs' a m" and aa: "L a" by blast
    have notold: "m \<notin> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
      using mo unfolding snd_eq by auto
    have mNEW: "m \<in> {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs' j m}"
      using seqa tqa by blast
    have mNOTOLD: "m \<notin> {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j m}"
    proof
      assume "m \<in> {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j m}"
      then obtain j where seqj: "(v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta>"
        and tqj: "tp_qualifies I obs j m" by blast
      show False
      proof (cases "tp_qualifies I obs a m")
        case True
        from seq_imp_active_out_gc[OF wf seqa True aa]
        obtain s where "s \<in> set (active sats)" and "lowest_out s \<le> m \<and> m \<le> highest_out s" by blast
        thus False using notold by auto
      next
        case False
        have aj: "L j" by (rule dedup[OF seqj tqj seqa tqa False])
        from seq_imp_active_out_gc[OF wf seqj tqj aj]
        obtain s where "s \<in> set (active sats)" and "lowest_out s \<le> m \<and> m \<le> highest_out s" by blast
        thus False using notold by auto
      qed
    qed
    show "m \<in> {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs' j m}
             - {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j m}"
      using mNEW mNOTOLD by blast
  next
    fix m assume "m \<in> {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs' j m}
             - {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j m}"
    then obtain j where seqj: "(v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta>"
      and tqj: "tp_qualifies I obs' j m"
      and mold: "m \<notin> {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j m}" by blast
    have nq: "\<not> tp_qualifies I obs j m" using seqj mold by blast
    have aj: "L j" by (rule newts[OF seqj tqj nq])
    have mnew_cov: "m \<in> (\<Union>s\<in>set nact. {lowest_out s..highest_out s})"
      using seq_imp_active_out_gc[OF wf'' seqj tqj aj] nact_eq by auto
    have mold_cov: "m \<notin> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
    proof
      assume "m \<in> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
      then obtain s where s: "s \<in> set (active sats)"
        and m1: "lowest_out s \<le> m" and m2: "m \<le> highest_out s" by auto
      from active_out_imp_seq_gc[OF wf s m1 m2] mold show False by blast
    qed
    have kc: "\<forall>a\<in>set kept. wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v a"
     and kc2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) kept"
     and kc4: "\<not> overlap kept Temporal.Past"
     and kc6: "\<forall>a\<in>set kept. sat_endpoints_ok Temporal.Past I obs' a"
      using update_time_sats_kept_wf_live[OF wfobs wf obs' notlit tslo tshi afroz] sa by auto
    have uwf: "\<forall>x\<in>set (unp @ upd). wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v x \<and> sat_endpoints_ok Temporal.Past I obs' x"
      using update_time_sats_updates_wf'[OF wfobs wf obs' notlit tslo tshi afroz pmax] sp sa by simp
    have aul_sub: "(\<Union>s\<in>set nact. {lowest_out s..highest_out s})
        \<subseteq> (\<Union>s\<in>set kept. {lowest_out s..highest_out s}) \<union> (\<Union>s\<in>set (unp @ upd). {lowest_out s..highest_out s})"
      using apply_updates_list_reach_subset[OF Sobs' kc kc2 kc4 kc6 uwf] au by simp
    have kept_sub: "set kept \<subseteq> set (active sats)"
      using split_active_old_subset[of Temporal.Past "active sats" "[]" "[]" "[]" obs' I] sa by simp
    have unp_out: "(\<Union>s\<in>set unp. {lowest_out s..highest_out s}) = set out"
    proof -
      have "set (snd (snd (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I)))
          = (\<Union>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I))). {lowest_out s..highest_out s})"
        by (rule split_passive_out_unparked_gen) simp
      thus ?thesis using sp by auto
    qed
    have act_bounds: "\<forall>s\<in>set (active sats). lowest_tp s \<le> lowest_out s \<and> lowest_out s \<le> highest_out s \<and> highest_out s \<le> seq s"
      using wf by (auto simp: wf_Sats_Past_iff_guarded wf_Sat_def wf_Sat_pre_def)
    have upd_sub: "(\<Union>s\<in>set upd. {lowest_out s..highest_out s}) \<subseteq> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s}) \<union> set out'"
    proof -
      have "(\<Union>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I))). {lowest_out s..highest_out s})
          \<subseteq> (\<Union>s\<in>set ([]::Sat list). {lowest_out s..highest_out s}) \<union> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})
            \<union> set (snd (snd (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I)))"
        by (rule split_active_upd_reach[OF act_bounds])
      thus ?thesis using sa by simp
    qed
    have memout: "m \<in> set (out @ out' @ out'')"
    proof -
      from mnew_cov aul_sub have "m \<in> (\<Union>s\<in>set kept. {lowest_out s..highest_out s})
          \<or> m \<in> (\<Union>s\<in>set unp. {lowest_out s..highest_out s}) \<or> m \<in> (\<Union>s\<in>set upd. {lowest_out s..highest_out s})"
      proof -
        from mnew_cov aul_sub have "m \<in> (\<Union>s\<in>set kept. {lowest_out s..highest_out s})
            \<union> (\<Union>s\<in>set (unp @ upd). {lowest_out s..highest_out s})" by (rule rev_subsetD)
        thus ?thesis by (simp only: set_append UN_Un Un_iff)
      qed
      then show ?thesis
      proof (elim disjE)
        assume "m \<in> (\<Union>s\<in>set kept. {lowest_out s..highest_out s})"
        hence "m \<in> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})" using kept_sub by auto
        hence False using mold_cov by auto
        thus ?thesis ..
      next
        assume "m \<in> (\<Union>s\<in>set unp. {lowest_out s..highest_out s})"
        thus ?thesis using unp_out by auto
      next
        assume mu2: "m \<in> (\<Union>s\<in>set upd. {lowest_out s..highest_out s})"
        from mu2 upd_sub
        have "m \<in> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s}) \<union> set out'" by (rule rev_subsetD)
        hence "m \<in> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s}) \<or> m \<in> set out'" by (simp only: Un_iff)
        thus ?thesis using mold_cov by auto
      qed
    qed
    have notoldc: "m \<notin> set (concat (map (\<lambda>s. [lowest_out s ..< highest_out s + 1]) (active sats)))"
      using mold_cov by fastforce
    show "m \<in> set (snd (update_sats_time Temporal.Past sats obs' I))"
      unfolding snd_eq using memout notoldc by auto
  qed
qed

lemma insert_time_out_gc:
  assumes wf:     "wf_temporal_gc Temporal.Past LB LA ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs back_index sats_seqs"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and afroz:  "\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow>
                     (\<forall>s\<in>set (active sats). ts_frozen proj I obs obs' ooov\<alpha> \<beta>_key s)"
      and pseqmax: "\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow>
                     parked_ts_bound proj ooov\<alpha> I obs' \<beta>_key sats"
      and newts:  "\<And>b j m. (b, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<Longrightarrow> tp_qualifies I obs' j m \<Longrightarrow>
                     \<not> tp_qualifies I obs j m \<Longrightarrow> LB (proj b) j"
      and dedup:  "\<And>b j m a. (b, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<Longrightarrow> tp_qualifies I obs j m \<Longrightarrow>
                     (b, m, a) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<Longrightarrow> tp_qualifies I obs' a m \<Longrightarrow>
                     \<not> tp_qualifies I obs a m \<Longrightarrow> LB (proj b) j"
      and Sobs:   "wf_obs_seq obs"
  shows "{(w, m). \<exists>is. (w, is) \<in> set (snd (insert_time Temporal.Past tp obs' I back_index sats_seqs)) \<and> m \<in> set is}
       = SINCE I obs' attrs ooov\<alpha> ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>"
proof -
  have to_maps: "{(w, m). \<exists>is. (w, is) \<in> set (snd (insert_time Temporal.Past tp obs' I back_index sats_seqs)) \<and> m \<in> set is}
      = set (List.maps (\<lambda>(w, is). map (\<lambda>m. (w, m)) is) (snd (insert_time Temporal.Past tp obs' I back_index sats_seqs)))"
    by (rule maps_pair_set[symmetric])
  from wf[unfolded wf_temporal_gc_Past_unfold] have S3: "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)"
    and S5: "attrs (1 :: 2) = fv_tra \<alpha>" and S6: "attrs (2 :: 2) = fv_tra \<beta>" by auto
  from wf[unfolded wf_temporal_gc_Past_unfold] have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key
                    \<and> wf_Sats Temporal.Past (LB \<alpha>_key) proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
        \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> LA \<alpha>_key i})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> LA \<alpha>_key i} = {}"
    by auto
  from wf[unfolded wf_temporal_gc_Past_unfold] have GLB: "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> LB (proj b) j \<longrightarrow>
      (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats)" by blast
  have pj: "perm_tuple (attrs 2) (attrs 1) = proj" using S3 S5 S6 by simp
  have Sobs': "wf_obs_seq obs'" unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF Sobs notlit tslo tshi])
  have since_seq: "\<And>w m obs0. ((w, m) \<in> SINCE I obs0 attrs ooov\<alpha> ooov\<beta>)
        = (\<exists>j. (w, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs0 j m)"
    by (auto simp: SINCE_def SEQ_def pj)
  define D where "D = (\<lambda>w. {m. \<exists>j. (w, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs' j m}
                          - {m. \<exists>j. (w, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j m})"
  have Dchar: "\<And>w m. (m \<in> D w) = ((w, m) \<in> SINCE I obs' attrs ooov\<alpha> ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>)"
    unfolding D_def using since_seq by auto
  have deltacell: "\<And>w m. (w, m) \<in> SINCE I obs' attrs ooov\<alpha> ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>
      \<Longrightarrow> \<exists>inner pseq sats. sats_seqs (proj w) = Some (inner, pseq) \<and> inner w = Some sats"
  proof -
    fix w m assume mem: "(w, m) \<in> SINCE I obs' attrs ooov\<alpha> ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>"
    have pin: "(w, m) \<in> SINCE I obs' attrs ooov\<alpha> ooov\<beta>"
      and pout: "(w, m) \<notin> SINCE I obs attrs ooov\<alpha> ooov\<beta>" using mem by auto
    from pin obtain j where seqw: "(w, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta>"
      and tq: "tp_qualifies I obs' j m" using since_seq by blast
    have jm: "j \<le> m" and bj: "(w, j) \<in> ooov\<beta>" using seqw by (auto simp: SEQ_def)
    have nq: "\<not> tp_qualifies I obs j m" using seqw pout since_seq by blast
    have aj: "LB (proj w) j" by (rule newts[OF seqw tq nq])
    from GLB bj aj show "\<exists>inner pseq sats. sats_seqs (proj w) = Some (inner, pseq) \<and> inner w = Some sats"
      by blast
  qed
  have covb: "\<And>w m. (w, m) \<in> SINCE I obs' attrs ooov\<alpha> ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta> \<Longrightarrow> w \<in> fst ` ooov\<beta>"
  proof -
    fix w m assume "(w, m) \<in> SINCE I obs' attrs ooov\<alpha> ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>"
    hence "(w, m) \<in> SINCE I obs' attrs ooov\<alpha> ooov\<beta>" by auto
    then obtain j where "(w, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta>" using since_seq by blast
    thus "w \<in> fst ` ooov\<beta>" by (force simp: SEQ_def image_iff)
  qed
  have RHS_eq: "SINCE I obs' attrs ooov\<alpha> ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>
      = (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>m. (w, m)) ` (D w))"
  proof (rule set_eqI, rule iffI)
    fix x assume xin: "x \<in> SINCE I obs' attrs ooov\<alpha> ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>"
    obtain w m where xwm: "x = (w, m)" by (cases x)
    have d: "(w, m) \<in> SINCE I obs' attrs ooov\<alpha> ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>"
      using xin xwm by simp
    have "w \<in> fst ` ooov\<beta>" using d covb by blast
    moreover have "m \<in> D w" using d by (simp add: Dchar)
    ultimately show "x \<in> (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>m. (w, m)) ` (D w))" using xwm by auto
  next
    fix x assume "x \<in> (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>m. (w, m)) ` (D w))"
    then obtain w m where mD: "m \<in> D w" and xwm: "x = (w, m)" by blast
    hence "(w, m) \<in> SINCE I obs' attrs ooov\<alpha> ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>" by (simp add: Dchar)
    thus "x \<in> SINCE I obs' attrs ooov\<alpha> ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>" using xwm by auto
  qed
  have nn: "\<And>\<alpha>k. \<alpha>k \<in> set (back_index_all_\<alpha> back_index) \<Longrightarrow> \<exists>inner pseq. sats_seqs \<alpha>k = Some (inner, pseq)"
  proof -
    fix \<alpha>k assume "\<alpha>k \<in> set (back_index_all_\<alpha> back_index)"
    hence "\<alpha>k \<in> fst ` set back_index" by (simp add: set_back_index_all_\<alpha>)
    hence "sats_seqs \<alpha>k \<noteq> None" using PKin[rule_format, of \<alpha>k undefined] by (cases "sats_seqs \<alpha>k") auto
    thus "\<exists>inner pseq. sats_seqs \<alpha>k = Some (inner, pseq)" by auto
  qed
  have outp_eq: "snd (insert_time Temporal.Past tp obs' I back_index sats_seqs)
      = concat (map (\<lambda>\<alpha>k. case sats_seqs \<alpha>k of None \<Rightarrow> [] | Some (inner, pseq) \<Rightarrow>
                  zip (back_index_all_\<beta> \<alpha>k back_index)
                      (map (\<lambda>\<beta>k. snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Past sats obs' I))
                           (back_index_all_\<beta> \<alpha>k back_index)))
            (back_index_all_\<alpha> back_index))"
    unfolding insert_time_def Let_def prod.sel map_map
    by (smt (verit) case_prod_conv comp_def map_eq_conv nn option.simps(5) snd_conv)
  have perw: "\<And>\<alpha>k \<beta>k inner pseq sats. sats_seqs \<alpha>k = Some (inner, pseq) \<Longrightarrow> inner \<beta>k = Some sats \<Longrightarrow>
        set (snd (update_sats_time Temporal.Past sats obs' I)) = D \<beta>k"
  proof -
    fix \<alpha>k \<beta>k inner pseq sats assume sq: "sats_seqs \<alpha>k = Some (inner, pseq)" and bs: "inner \<beta>k = Some sats"
    have vkey: "distinct pseq \<and> (case inner \<beta>k of
        Some sats \<Rightarrow> \<beta>k \<in> fst ` ooov\<beta> \<and> \<alpha>k = proj \<beta>k
                    \<and> wf_Sats Temporal.Past (LB \<alpha>k) proj I obs ooov\<alpha> ooov\<beta> \<beta>k sats
      | None \<Rightarrow> True) \<and> \<alpha>k \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>k back_index) = dom inner
        \<and> (set pseq = {i. (\<alpha>k, i) \<in> ooov\<alpha> \<and> LA \<alpha>k i})"
      using PKin[rule_format, of \<alpha>k \<beta>k] sq by simp
    have wfs: "wf_Sats Temporal.Past (LB \<alpha>k) proj I obs ooov\<alpha> ooov\<beta> \<beta>k sats"
      using vkey bs by (auto split: option.splits)
    have p\<beta>: "\<alpha>k = proj \<beta>k" using vkey bs by (auto split: option.splits)
    have afz: "\<forall>s\<in>set (active sats). ts_frozen proj I obs obs' ooov\<alpha> \<beta>k s" using afroz sq bs by blast
    have pm: "parked_ts_bound proj ooov\<alpha> I obs' \<beta>k sats" by (rule pseqmax[rule_format, OF sq bs])
    have nt: "\<And>j m. (\<beta>k, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<Longrightarrow> tp_qualifies I obs' j m \<Longrightarrow>
                     \<not> tp_qualifies I obs j m \<Longrightarrow> LB \<alpha>k j"
      using newts p\<beta> by blast
    have dd: "\<And>j m a. (\<beta>k, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<Longrightarrow> tp_qualifies I obs j m \<Longrightarrow>
                     (\<beta>k, m, a) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<Longrightarrow> tp_qualifies I obs' a m \<Longrightarrow>
                     \<not> tp_qualifies I obs a m \<Longrightarrow> LB \<alpha>k j"
      using dedup p\<beta> by blast
    show "set (snd (update_sats_time Temporal.Past sats obs' I)) = D \<beta>k"
      unfolding D_def
      by (rule update_time_out_gc[OF Sobs wfs obs' notlit tslo tshi afz pm nt dd])
  qed
  have lhs_eq: "set (List.maps (\<lambda>(w, is). map (\<lambda>m. (w, m)) is) (snd (insert_time Temporal.Past tp obs' I back_index sats_seqs)))
      = (\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index). \<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index).
           (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>m. (\<beta>k, m)) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Past sats obs' I)) | None \<Rightarrow> {}))"
  proof -
    have "set (List.maps (\<lambda>(w, is). map (\<lambda>m. (w, m)) is) (snd (insert_time Temporal.Past tp obs' I back_index sats_seqs)))
        = (\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index). set (List.maps (\<lambda>(w, is). map (\<lambda>m. (w, m)) is) (case sats_seqs \<alpha>k of None \<Rightarrow> [] | Some (inner, pseq) \<Rightarrow> zip (back_index_all_\<beta> \<alpha>k back_index) (map (\<lambda>\<beta>k. snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Past sats obs' I)) (back_index_all_\<beta> \<alpha>k back_index)))))"
      unfolding outp_eq maps_concat by (simp add: image_image)
    also have "... = (\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index). \<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index). (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>m. (\<beta>k, m)) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Past sats obs' I)) | None \<Rightarrow> {}))"
    proof (rule SUP_cong[OF refl])
      fix \<alpha>k assume "\<alpha>k \<in> set (back_index_all_\<alpha> back_index)"
      show "set (List.maps (\<lambda>(w, is). map (\<lambda>m. (w, m)) is) (case sats_seqs \<alpha>k of None \<Rightarrow> [] | Some (inner, pseq) \<Rightarrow> zip (back_index_all_\<beta> \<alpha>k back_index) (map (\<lambda>\<beta>k. snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Past sats obs' I)) (back_index_all_\<beta> \<alpha>k back_index))))
          = (\<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index). (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>m. (\<beta>k, m)) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Past sats obs' I)) | None \<Rightarrow> {}))"
      proof (cases "sats_seqs \<alpha>k")
        case None thus ?thesis by simp
      next
        case (Some ip)
        obtain inner pseq where ip: "ip = (inner, pseq)" by fastforce
        have "set (List.maps (\<lambda>(w, is). map (\<lambda>m. (w, m)) is) (zip (back_index_all_\<beta> \<alpha>k back_index) (map (\<lambda>\<beta>k. snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Past sats obs' I)) (back_index_all_\<beta> \<alpha>k back_index))))
            = (\<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index). (\<lambda>m. (\<beta>k, m)) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Past sats obs' I)))"
          by (rule set_maps_zip_map[where g=\<open>\<lambda>w m. (w, m)\<close> and h=\<open>\<lambda>\<beta>k. snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Past sats obs' I)\<close>])
        thus ?thesis unfolding Some ip by simp
      qed
    qed
    finally show ?thesis .
  qed
  have lhsD: "(\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index). \<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index).
           (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>m. (\<beta>k, m)) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Past sats obs' I)) | None \<Rightarrow> {}))
      = (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>m. (w, m)) ` (D w))"
  proof (rule set_eqI, rule iffI)
    fix x assume "x \<in> (\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index). \<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index).
           (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>m. (\<beta>k, m)) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Past sats obs' I)) | None \<Rightarrow> {}))"
    then obtain \<alpha>k \<beta>k where ak: "\<alpha>k \<in> set (back_index_all_\<alpha> back_index)" and bk: "\<beta>k \<in> set (back_index_all_\<beta> \<alpha>k back_index)"
      and xin: "x \<in> (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>m. (\<beta>k, m)) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Past sats obs' I)) | None \<Rightarrow> {})" by blast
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
    have dm: "(w, m) \<in> SINCE I obs' attrs ooov\<alpha> ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>"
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
    have xup: "x \<in> (\<lambda>m. (w, m)) ` set (snd (update_sats_time Temporal.Past sats obs' I))"
      using mD xwm perw[OF sq bs] by simp
    have xcase: "x \<in> (case sats_seqs (proj w) of Some (inner, pseq) \<Rightarrow> (\<lambda>m. (w, m)) ` set (snd (case inner w of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Past sats obs' I)) | None \<Rightarrow> {})"
      using xup sq bs by simp
    show "x \<in> (\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index). \<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index).
           (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>m. (\<beta>k, m)) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Past sats obs' I)) | None \<Rightarrow> {}))"
      using akbi wbk xcase by blast
  qed
  show ?thesis unfolding to_maps lhs_eq lhsD by (rule RHS_eq[symmetric])
qed

section \<open>PART 4: the cover, event by event\<close>

text \<open>The cover of a record only gets easier as its run end grows, so it is closed under every
  reshaping of the actives; firing a parked record keeps its run end, and a record that stays parked
  is unchanged.  A record that stays parked moreover still has no qualifying verdict: it was checked
  up to its run end, and the run bound covers the rest.\<close>

lemma update_sats_time_cover_core:
  assumes mono: "\<And>h a b. C h a \<Longrightarrow> a \<le> b \<Longrightarrow> C h b"
      and aM: "\<forall>s\<in>set (active sats). C (highest_tp s) (seq s)"
      and pM: "\<forall>s\<in>set (parked sats). beta_tp s \<le> sequence s \<and> C (beta_tp s) (sequence s)"
  shows "(\<forall>s\<in>set (active (fst (update_sats_time Temporal.Past sats obs' I))). C (highest_tp s) (seq s))
       \<and> (\<forall>s\<in>set (parked (fst (update_sats_time Temporal.Past sats obs' I))). C (beta_tp s) (sequence s))"
proof -
  have pM': "\<forall>s\<in>set (parked sats). beta_tp s \<le> sequence s \<and> True \<and> C (beta_tp s) (sequence s)" using pM by simp
  have act: "(\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I)). C (highest_tp s) (seq s))
           \<and> (\<forall>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I))). C (highest_tp s) (seq s))"
    by (rule split_active_time_seqmax[OF aM]) auto
  have pass: "(\<forall>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I))). C (highest_tp s) (seq s))
            \<and> (\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I)).
                 beta_tp s \<le> sequence s \<and> True \<and> C (beta_tp s) (sequence s))"
    by (rule split_passive_time_seqmax[OF pM']) auto
  obtain parked' unparked outp where sp: "split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I = (parked', unparked, outp)"
    by (cases "split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I") auto
  obtain kept updated outa where sa: "split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I = (kept, updated, outa)"
    by (cases "split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I") auto
  obtain nact outaa where au: "apply_updates_list Temporal.Past kept (unparked @ updated) [] = (nact, outaa)"
    by (cases "apply_updates_list Temporal.Past kept (unparked @ updated) []") auto
  have keptM: "\<forall>s\<in>set kept. C (highest_tp s) (seq s)" using act sa by simp
  have updsM: "\<forall>s\<in>set (unparked @ updated). C (highest_tp s) (seq s)" using act pass sa sp by auto
  have nactM: "\<forall>s\<in>set nact. C (highest_tp s) (seq s)"
    using apply_updates_list_seqmax[where res="[]", OF mono keptM updsM] au by simp
  have parkedM: "\<forall>s\<in>set parked'. C (beta_tp s) (sequence s)" using pass sp by simp
  have res: "fst (update_sats_time Temporal.Past sats obs' I) = Sats nact parked'"
    using sp sa au by (simp add: update_sats_time_def Let_def case_prod_beta)
  show ?thesis using nactM parkedM unfolding res by simp
qed

lemma update_sats_time_parked:
  "parked (fst (update_sats_time Temporal.Past sats obs' I))
     = fst (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I)"
  by (simp add: update_sats_time_def Let_def case_prod_beta)

lemma split_passive_nq:
  fixes proj :: "'a list \<Rightarrow> 'a list"
  assumes wfobs: "wf_obs_seq obs"
  shows "(\<forall>s\<in>set xs. run_bound proj I obs ooov\<alpha> v (beta_tp s) (sequence s)) \<Longrightarrow>
         (\<forall>s\<in>set old. beta_tp s \<le> sequence s \<and>
            (\<forall>q. beta_tp s \<le> q \<longrightarrow> (\<forall>k \<in> {beta_tp s + 1 .. q}. (proj v, k) \<in> ooov\<alpha>) \<longrightarrow> \<not> tp_qualifies I obs (beta_tp s) q)) \<Longrightarrow>
         (\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Past xs old new acc obs I)). beta_tp s \<le> sequence s \<and>
            (\<forall>q. beta_tp s \<le> q \<longrightarrow> (\<forall>k \<in> {beta_tp s + 1 .. q}. (proj v, k) \<in> ooov\<alpha>) \<longrightarrow> \<not> tp_qualifies I obs (beta_tp s) q))"
proof (induction xs arbitrary: old new acc)
  case Nil thus ?case by simp
next
  case (Cons s xs)
  from Cons.prems(1) have rb: "run_bound proj I obs ooov\<alpha> v (beta_tp s) (sequence s)"
    and rest: "\<forall>s'\<in>set xs. run_bound proj I obs ooov\<alpha> v (beta_tp s') (sequence s')" by auto
  have bS: "beta_tp s \<le> sequence s"
    and cmpl: "\<And>q. beta_tp s \<le> q \<Longrightarrow> tp_qualifies I obs (beta_tp s) q \<Longrightarrow> (\<forall>k\<in>{beta_tp s+1..q}. (proj v, k) \<in> ooov\<alpha>) \<Longrightarrow> q \<le> sequence s"
    using rb unfolding run_bound_def by blast+
  have upS: "up (get_pseq Temporal.Past (beta_tp s) [beta_tp s ..< Suc (sequence s)]) = sequence s"
    by (simp add: get_pseq_upt[OF bS] del: upt_Suc)
  obtain seq_sat out where cs: "compute_sat Temporal.Past (beta_tp s) I obs [beta_tp s ..< Suc (sequence s)] = (seq_sat, out)"
    by (cases "compute_sat Temporal.Past (beta_tp s) I obs [beta_tp s ..< Suc (sequence s)]") auto
  show ?case
  proof (cases seq_sat)
    case (Inr sat_val)
    show ?thesis using Cons.IH[OF rest Cons.prems(2)] cs Inr by (simp add: Let_def del: upt_Suc)
  next
    case (Inl seq_val)
    have sv: "seq_val = s"
      using compute_sat_Inl_seq[OF cs[unfolded Inl]] upS by (cases s) simp
    have none: "\<not> (\<exists>q. (v, q, beta_tp s) \<in> SEQ proj ooov\<alpha> {(v, beta_tp s)} \<and> tp_qualifies I obs (beta_tp s) q)"
      by (rule compute_sat_Inl_upt_no_out[OF cs[unfolded Inl] wfobs bS cmpl])
    have nq: "\<forall>q. beta_tp s \<le> q \<longrightarrow> (\<forall>k \<in> {beta_tp s + 1 .. q}. (proj v, k) \<in> ooov\<alpha>) \<longrightarrow> \<not> tp_qualifies I obs (beta_tp s) q"
    proof (intro allI impI notI)
      fix q assume bq: "beta_tp s \<le> q" and run: "\<forall>k \<in> {beta_tp s + 1 .. q}. (proj v, k) \<in> ooov\<alpha>"
        and tq: "tp_qualifies I obs (beta_tp s) q"
      have "(v, q, beta_tp s) \<in> SEQ proj ooov\<alpha> {(v, beta_tp s)}" using bq run by (auto simp: SEQ_def)
      thus False using none tq by blast
    qed
    have old': "\<forall>s'\<in>set (old @ [seq_val]). beta_tp s' \<le> sequence s' \<and>
        (\<forall>q. beta_tp s' \<le> q \<longrightarrow> (\<forall>k \<in> {beta_tp s' + 1 .. q}. (proj v, k) \<in> ooov\<alpha>) \<longrightarrow> \<not> tp_qualifies I obs (beta_tp s') q)"
      using sv bS nq Cons.prems(2) by auto
    show ?thesis using Cons.IH[OF rest old'] cs Inl by (simp add: Let_def del: upt_Suc)
  qed
qed

lemma covers_mono': "\<And>h a b. covers proj A OP v h a \<Longrightarrow> a \<le> b \<Longrightarrow> covers proj A OP v h b"
  by (rule covers_mono)

lemma insert_beta_in_sats_cover:
  fixes proj :: "'a list \<Rightarrow> 'a list"
  assumes wfobs: "wf_obs_seq obs"
      and inv: "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> LA k}"
      and dist: "distinct pseq"
      and opl: "\<And>j q. OP j q \<Longrightarrow> \<forall>k. j < k \<and> k \<le> q \<longrightarrow> LA k"
      and reach: "\<And>q. i \<le> q \<Longrightarrow> tp_qualifies I obs i q \<Longrightarrow> \<forall>k. i < k \<and> k \<le> q \<longrightarrow> (proj v, k) \<in> ooov\<alpha> \<Longrightarrow>
                     \<forall>k. i < k \<and> k \<le> q \<longrightarrow> LA k"
      and sc: "sats_covered proj ooov\<alpha> OP v sats"
      and pn: "parked_nq proj ooov\<alpha> I obs v sats"
  shows "sats_covered proj ooov\<alpha> OP v (fst (insert_beta_in_sats sats Temporal.Past i I obs pseq))
       \<and> parked_nq proj ooov\<alpha> I obs v (fst (insert_beta_in_sats sats Temporal.Past i I obs pseq))"
proof -
  let ?R = "up (get_pseq Temporal.Past i pseq)"
  have covR: "covers proj ooov\<alpha> OP v i ?R" by (rule covers_run[where OP=OP and proj=proj and v=v, OF inv dist opl order_refl])
  have aC: "\<forall>s\<in>set (active sats). covers proj ooov\<alpha> OP v (highest_tp s) (seq s)"
    and pC: "\<forall>s\<in>set (parked sats). covers proj ooov\<alpha> OP v (beta_tp s) (sequence s)"
    using sc unfolding sats_covered_def by blast+
  obtain res r where cs: "compute_sat Temporal.Past i I obs pseq = (res, r)" by fastforce
  show ?thesis
  proof (cases res)
    case (Inr sat_val)
    have sh: "sat_val = Sat i i ?R (low r) (up r)" using compute_sat_Inr_shape[OF cs[unfolded Inr]] by simp
    have satC: "covers proj ooov\<alpha> OP v (highest_tp sat_val) (seq sat_val)" using sh covR by simp
    have eq: "insert_beta_in_sats sats Temporal.Past i I obs pseq = insert_into_active Temporal.Past sats sat_val True"
      using cs Inr by (simp add: insert_beta_in_sats_def Let_def case_prod_beta)
    have actC: "\<forall>s\<in>set (active (fst (insert_into_active Temporal.Past sats sat_val True))). covers proj ooov\<alpha> OP v (highest_tp s) (seq s)"
      using insert_into_active_inner_seqmax[where C="covers proj ooov\<alpha> OP v", OF covers_mono' aC satC]
      by (simp add: insert_into_active_def case_prod_beta)
    have parkeq: "parked (fst (insert_into_active Temporal.Past sats sat_val True)) = parked sats"
      by (simp add: insert_into_active_def case_prod_beta)
    show ?thesis using eq actC parkeq pC pn by (simp add: sats_covered_def parked_nq_def)
  next
    case (Inl seq_val)
    have sv: "seq_val = Seq i ?R" by (rule compute_sat_Inl_seq[OF cs[unfolded Inl]])
    have b1: "i \<le> ?R" by (rule up_get_pseq_Past_ge)
    have none: "\<not> (\<exists>k. (v, k, i) \<in> SEQ proj ooov\<alpha> (insert (v, i) {}) \<and> tp_qualifies I obs i k)"
      by (rule compute_sat_Inl_no_out_alive[where proj=proj and v=v, OF cs[unfolded Inl] wfobs inv dist reach])
    have nq: "\<forall>q. i \<le> q \<longrightarrow> (\<forall>k \<in> {i + 1 .. q}. (proj v, k) \<in> ooov\<alpha>) \<longrightarrow> \<not> tp_qualifies I obs i q"
    proof (intro allI impI notI)
      fix q assume iq: "i \<le> q" and run: "\<forall>k \<in> {i + 1 .. q}. (proj v, k) \<in> ooov\<alpha>" and tq: "tp_qualifies I obs i q"
      have "(v, q, i) \<in> SEQ proj ooov\<alpha> (insert (v, i) {})" using iq run by (auto simp: SEQ_def)
      thus False using none tq by blast
    qed
    have eq: "insert_beta_in_sats sats Temporal.Past i I obs pseq = insert_into_parked sats seq_val"
      using cs Inl by (simp add: insert_beta_in_sats_def Let_def case_prod_beta)
    have acteq: "active (fst (insert_into_parked sats seq_val)) = active sats"
      by (simp add: insert_into_parked_def Let_def split: if_splits)
    have parksub: "set (parked (fst (insert_into_parked sats seq_val))) \<subseteq> insert seq_val (set (parked sats))"
      by (auto simp: insert_into_parked_def Let_def split: if_splits)
    have newC: "covers proj ooov\<alpha> OP v (beta_tp seq_val) (sequence seq_val)" using sv covR by simp
    have newN: "beta_tp seq_val \<le> sequence seq_val \<and>
        (\<forall>q. beta_tp seq_val \<le> q \<longrightarrow> (\<forall>k \<in> {beta_tp seq_val + 1 .. q}. (proj v, k) \<in> ooov\<alpha>) \<longrightarrow> \<not> tp_qualifies I obs (beta_tp seq_val) q)"
      using sv b1 nq by simp
    have pC': "\<forall>s\<in>set (parked (fst (insert_into_parked sats seq_val))). covers proj ooov\<alpha> OP v (beta_tp s) (sequence s)"
      using pC newC parksub by blast
    have pN': "parked_nq proj ooov\<alpha> I obs v (fst (insert_into_parked sats seq_val))"
      using pn newN parksub unfolding parked_nq_def by blast
    show ?thesis using eq acteq aC pC' pN' by (simp add: sats_covered_def)
  qed
qed

lemma update_alpha_sats_cover:
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats Temporal.Past L proj I obs ooov\<alpha> ooov\<beta> v sats"
      and pn:    "parked_nq proj ooov\<alpha> I obs v sats"
      and inv':  "set pseq' = {j. (proj v, j) \<in> ooov\<alpha>' \<and> LA j}"
      and dist': "distinct pseq'"
      and sub:   "ooov\<alpha> \<subseteq> ooov\<alpha>'"
      and newlive: "\<And>tp q. tp \<le> q \<Longrightarrow> \<not> tp_fails I obs tp q \<Longrightarrow>
                       (\<forall>k\<in>{tp+1..<q+1}. (proj v,k) \<in> ooov\<alpha>') \<Longrightarrow> \<not> (\<forall>k\<in>{tp+1..<q+1}. (proj v,k) \<in> ooov\<alpha>) \<Longrightarrow>
                       \<forall>k. tp < k \<and> k \<le> q \<longrightarrow> LA k"
      and opl: "\<And>j q. OP j q \<Longrightarrow> \<forall>k. j < k \<and> k \<le> q \<longrightarrow> LA k"
  shows "sats_covered proj ooov\<alpha>' OP v (fst (update_alpha_sats Temporal.Past sats pseq' obs I))
       \<and> parked_nq proj ooov\<alpha>' I obs v (fst (update_alpha_sats Temporal.Past sats pseq' obs I))"
proof -
  let ?C = "covers proj ooov\<alpha>' OP v"
  define active' where "active' = map (\<lambda>sat. pseq_fn_sat Temporal.Past sat pseq') (active sats)"
  define parked' where "parked' = map (\<lambda>sat. pseq_fn_seq Temporal.Past sat pseq') (parked sats)"
  have aM': "\<forall>s\<in>set active'. ?C (highest_tp s) (seq s)"
  proof
    fix s assume "s \<in> set active'"
    then obtain s0 where se: "s = pseq_fn_sat Temporal.Past s0 pseq'" unfolding active'_def by auto
    have r: "up (get_pseq Temporal.Past (highest_tp s) pseq') \<le> seq s" using se by (simp add: pseq_fn_sat_def Let_def)
    show "?C (highest_tp s) (seq s)" by (rule covers_run[where OP=OP and proj=proj and v=v, OF inv' dist' opl r])
  qed
  have pM': "\<forall>s\<in>set parked'. beta_tp s \<le> sequence s \<and> ?C (beta_tp s) (sequence s)"
  proof
    fix s assume "s \<in> set parked'"
    then obtain s0 where s0: "s0 \<in> set (parked sats)" and se: "s = pseq_fn_seq Temporal.Past s0 pseq'"
      unfolding parked'_def by auto
    have b0: "beta_tp s0 \<le> sequence s0" using pn s0 unfolding parked_nq_def by blast
    have r: "up (get_pseq Temporal.Past (beta_tp s) pseq') \<le> sequence s" using se by (simp add: pseq_fn_seq_def Let_def)
    have "?C (beta_tp s) (sequence s)" by (rule covers_run[where OP=OP and proj=proj and v=v, OF inv' dist' opl r])
    moreover have "beta_tp s \<le> sequence s" using se b0 by (simp add: pseq_fn_seq_def Let_def)
    ultimately show "beta_tp s \<le> sequence s \<and> ?C (beta_tp s) (sequence s)" by blast
  qed
  have res: "fst (update_alpha_sats Temporal.Past sats pseq' obs I) = fst (update_sats_time Temporal.Past (Sats active' parked') obs I)"
    unfolding active'_def parked'_def by (simp add: update_alpha_sats_def Let_def)
  have core: "(\<forall>s\<in>set (active (fst (update_sats_time Temporal.Past (Sats active' parked') obs I))). ?C (highest_tp s) (seq s))
       \<and> (\<forall>s\<in>set (parked (fst (update_sats_time Temporal.Past (Sats active' parked') obs I))). ?C (beta_tp s) (sequence s))"
    by (rule update_sats_time_cover_core[OF covers_mono']) (use aM' pM' in simp_all)
  have rb: "\<forall>s\<in>set parked'. (v, beta_tp s) \<in> ooov\<beta> \<and> run_bound proj I obs ooov\<alpha>' v (beta_tp s) (sequence s)"
    unfolding parked'_def by (rule update_alpha_parked'_bound[OF wfobs wf pn inv' dist' sub newlive])
  have nq: "\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Past parked' [] [] [] obs I)). beta_tp s \<le> sequence s \<and>
            (\<forall>q. beta_tp s \<le> q \<longrightarrow> (\<forall>k \<in> {beta_tp s + 1 .. q}. (proj v, k) \<in> ooov\<alpha>') \<longrightarrow> \<not> tp_qualifies I obs (beta_tp s) q)"
    by (rule split_passive_nq[OF wfobs]) (use rb in auto)
  have pN: "parked_nq proj ooov\<alpha>' I obs v (fst (update_sats_time Temporal.Past (Sats active' parked') obs I))"
    unfolding parked_nq_def update_sats_time_parked using nq by simp
  show ?thesis unfolding res sats_covered_def using core pN by blast
qed

lemma update_sats_time_cover:
  assumes wfobs:  "wf_obs_seq obs"
      and wf:     "wf_Sats Temporal.Past L proj I obs ooov\<alpha> ooov\<beta> v sats"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and sc:     "sats_covered proj ooov\<alpha> OP v sats"
      and anti:   "\<And>j q. OP' j q \<Longrightarrow> OP j q"
      and pts:    "parked_ts_bound proj ooov\<alpha> I obs' v sats"
  shows "sats_covered proj ooov\<alpha> OP' v (fst (update_sats_time Temporal.Past sats obs' I))
       \<and> parked_nq proj ooov\<alpha> I obs' v (fst (update_sats_time Temporal.Past sats obs' I))"
proof -
  let ?C = "covers proj ooov\<alpha> OP' v"
  have wfobs': "wf_obs_seq obs'" unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  have ant: "covers proj ooov\<alpha> OP v h sq \<Longrightarrow> ?C h sq" for h sq
    using covers_anti[where OP=OP and OP'=OP'] anti by blast
  have aM: "\<forall>s\<in>set (active sats). ?C (highest_tp s) (seq s)"
    using sc ant unfolding sats_covered_def by blast
  have pM: "\<forall>s\<in>set (parked sats). beta_tp s \<le> sequence s \<and> ?C (beta_tp s) (sequence s)"
    using sc ant pts unfolding sats_covered_def parked_ts_bound_def by blast
  have core: "(\<forall>s\<in>set (active (fst (update_sats_time Temporal.Past sats obs' I))). ?C (highest_tp s) (seq s))
       \<and> (\<forall>s\<in>set (parked (fst (update_sats_time Temporal.Past sats obs' I))). ?C (beta_tp s) (sequence s))"
    by (rule update_sats_time_cover_core[OF covers_mono' aM pM])
  have rb: "\<forall>s\<in>set (parked sats). (v, beta_tp s) \<in> ooov\<beta> \<and> run_bound proj I obs' ooov\<alpha> v (beta_tp s) (sequence s)"
    by (rule update_time_parked_bound[OF wfobs wf obs' notlit tslo tshi pts])
  have nq: "\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I)). beta_tp s \<le> sequence s \<and>
            (\<forall>q. beta_tp s \<le> q \<longrightarrow> (\<forall>k \<in> {beta_tp s + 1 .. q}. (proj v, k) \<in> ooov\<alpha>) \<longrightarrow> \<not> tp_qualifies I obs' (beta_tp s) q)"
    by (rule split_passive_nq[OF wfobs']) (use rb in auto)
  have pN: "parked_nq proj ooov\<alpha> I obs' v (fst (update_sats_time Temporal.Past sats obs' I))"
    unfolding parked_nq_def update_sats_time_parked using nq by simp
  show ?thesis unfolding sats_covered_def using core pN by blast
qed

lemma insert_beta_cover:
  fixes proj :: "'a list \<Rightarrow> 'a list"
  assumes wf: "wf_temporal_gc Temporal.Past LB LA ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs back_index sats_seqs"
      and sm: "sats_cover proj ooov\<alpha> I obs OP sats_seqs"
      and wfobs: "wf_obs_seq obs"
      and opl: "\<And>j q. OP (proj v) j q \<Longrightarrow> \<forall>k. j < k \<and> k \<le> q \<longrightarrow> LA (proj v) k"
      and reach: "\<And>q. i \<le> q \<Longrightarrow> tp_qualifies I obs i q \<Longrightarrow> \<forall>k. i < k \<and> k \<le> q \<longrightarrow> (proj v, k) \<in> ooov\<alpha> \<Longrightarrow>
                     \<forall>k. i < k \<and> k \<le> q \<longrightarrow> LA (proj v) k"
  shows "sats_cover proj ooov\<alpha> I obs OP (fst (insert_beta Temporal.Past (proj v) v i I obs sats_seqs))"
proof -
  from wf[unfolded wf_temporal_gc_Past_unfold] have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key
                    \<and> wf_Sats Temporal.Past (LB \<alpha>_key) proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
        \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> LA \<alpha>_key i})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> LA \<alpha>_key i} = {}"
    by auto
  define s0 where "s0 = (case sats_seqs (proj v) of None \<Rightarrow> Sats [] [] | Some (inner0, _) \<Rightarrow> (case inner0 v of None \<Rightarrow> Sats [] [] | Some s \<Rightarrow> s))"
  define pseq0 where "pseq0 = (case sats_seqs (proj v) of None \<Rightarrow> [] | Some (_, p) \<Rightarrow> p)"
  have inv: "set pseq0 = {k. (proj v, k) \<in> ooov\<alpha> \<and> LA (proj v) k}" and dist: "distinct pseq0"
    using PKin[rule_format, of "proj v" v] unfolding pseq0_def by (auto split: option.splits)
  have s0c: "sats_covered proj ooov\<alpha> (OP (proj v)) v s0 \<and> parked_nq proj ooov\<alpha> I obs v s0"
    using sm unfolding s0_def sats_cover_def
    by (auto simp: sats_covered_def parked_nq_def split: option.splits)
  obtain s' outp where ibs: "insert_beta_in_sats s0 Temporal.Past i I obs pseq0 = (s', outp)" by fastforce
  have s'c: "sats_covered proj ooov\<alpha> (OP (proj v)) v s' \<and> parked_nq proj ooov\<alpha> I obs v s'"
  proof -
    have "sats_covered proj ooov\<alpha> (OP (proj v)) v (fst (insert_beta_in_sats s0 Temporal.Past i I obs pseq0))
        \<and> parked_nq proj ooov\<alpha> I obs v (fst (insert_beta_in_sats s0 Temporal.Past i I obs pseq0))"
      by (rule insert_beta_in_sats_cover[where proj=proj and v=v and OP="OP (proj v)", OF wfobs inv dist opl reach])
         (use s0c in blast)+
    thus ?thesis using ibs by simp
  qed
  have res: "fst (insert_beta Temporal.Past (proj v) v i I obs sats_seqs)
      = sats_seqs(proj v \<mapsto> ((case sats_seqs (proj v) of None \<Rightarrow> Map.empty | Some (inner0, _) \<Rightarrow> inner0)(v \<mapsto> s'), pseq0))"
    using ibs unfolding s0_def pseq0_def
    by (cases "sats_seqs (proj v)") (auto simp: insert_beta_def Let_def case_prod_beta split: option.splits)
  show ?thesis unfolding res sats_cover_def
  proof (intro allI impI)
    fix \<alpha>k inn pq \<beta>k sts
    assume a: "(sats_seqs(proj v \<mapsto> ((case sats_seqs (proj v) of None \<Rightarrow> Map.empty | Some (inner0, _) \<Rightarrow> inner0)(v \<mapsto> s'), pseq0))) \<alpha>k = Some (inn, pq)"
      and b: "inn \<beta>k = Some sts"
    show "sats_covered proj ooov\<alpha> (OP \<alpha>k) \<beta>k sts \<and> parked_nq proj ooov\<alpha> I obs \<beta>k sts"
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
        thus ?thesis using sm \<open>\<alpha>k = proj v\<close> unfolding sats_cover_def by blast
      qed
    next
      case False
      hence "sats_seqs \<alpha>k = Some (inn, pq)" using a by simp
      thus ?thesis using sm b unfolding sats_cover_def by blast
    qed
  qed
qed

lemma insert_alpha_cover:
  assumes wf: "wf_temporal_gc Temporal.Past LB LA ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs back_index sats_seqs"
      and sm: "sats_cover proj ooov\<alpha> I obs OP sats_seqs"
      and wfobs: "wf_obs_seq obs"
      and aivi: "LA v i"
      and newlive: "\<And>b tp q. proj b = v \<Longrightarrow> tp \<le> q \<Longrightarrow> \<not> tp_fails I obs tp q \<Longrightarrow>
                       (\<forall>k\<in>{tp+1..<q+1}. (proj b,k) \<in> insert (v, i) ooov\<alpha>) \<Longrightarrow> \<not> (\<forall>k\<in>{tp+1..<q+1}. (proj b,k) \<in> ooov\<alpha>) \<Longrightarrow>
                       \<forall>k. tp < k \<and> k \<le> q \<longrightarrow> LA v k"
      and opl: "\<And>j q. OP v j q \<Longrightarrow> \<forall>k. j < k \<and> k \<le> q \<longrightarrow> LA v k"
  shows "sats_cover proj (insert (v, i) ooov\<alpha>) I obs OP (fst (insert_alpha Temporal.Past v i obs I (back_index_add_\<alpha> v back_index) sats_seqs))"
proof -
  let ?\<alpha>' = "insert (v, i) ooov\<alpha>"
  let ?bi' = "back_index_add_\<alpha> v back_index"
  let ?ss' = "fst (insert_alpha Temporal.Past v i obs I ?bi' sats_seqs)"
  from wf[unfolded wf_temporal_gc_Past_unfold] have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key
                    \<and> wf_Sats Temporal.Past (LB \<alpha>_key) proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
        \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> LA \<alpha>_key i})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> LA \<alpha>_key i} = {}"
    by auto
  show ?thesis unfolding sats_cover_def
  proof (intro allI impI)
    fix \<alpha>_key inner pseq \<beta>_key sats
    assume look: "?ss' \<alpha>_key = Some (inner, pseq)" and inn: "inner \<beta>_key = Some sats"
    show "sats_covered proj ?\<alpha>' (OP \<alpha>_key) \<beta>_key sats \<and> parked_nq proj ?\<alpha>' I obs \<beta>_key sats"
    proof (cases "\<alpha>_key = v")
      case False
      have ss'_eq: "?ss' \<alpha>_key = sats_seqs \<alpha>_key"
        using False by (auto simp: insert_alpha_def Let_def case_prod_beta split: option.splits)
      hence sq: "sats_seqs \<alpha>_key = Some (inner, pseq)" using look by simp
      have base: "sats_covered proj ooov\<alpha> (OP \<alpha>_key) \<beta>_key sats \<and> parked_nq proj ooov\<alpha> I obs \<beta>_key sats"
        using sm sq inn unfolding sats_cover_def by blast
      have p\<beta>: "\<alpha>_key = proj \<beta>_key" using PKin[rule_format, of \<alpha>_key \<beta>_key] sq inn by (auto split: option.splits)
      hence nv: "proj \<beta>_key \<noteq> v" using False by simp
      have runeq: "\<And>k. ((proj \<beta>_key, k) \<in> ?\<alpha>') = ((proj \<beta>_key, k) \<in> ooov\<alpha>)" using nv by auto
      show ?thesis using base unfolding sats_covered_def parked_nq_def covers_def runeq by blast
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
        define g where "g = (\<lambda>\<beta>. fst (update_alpha_sats Temporal.Past (case inner_map \<beta> of None \<Rightarrow> Sats [] [] | Some x \<Rightarrow> x) (List.insert i pseq0) obs I))"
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
        have keyw: "v = proj \<beta>_key \<and> wf_Sats Temporal.Past (LB v) proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats1"
          using PKin[rule_format, of v \<beta>_key] sq iw by (auto split: option.splits)
        have p\<beta>: "v = proj \<beta>_key"
          and wfw: "wf_Sats Temporal.Past (LB v) proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats1" using keyw by blast+
        have pn1: "parked_nq proj ooov\<alpha> I obs \<beta>_key sats1"
          using sm sq iw unfolding sats_cover_def by blast
        have dpseq: "distinct (List.insert i pseq0)" using keyv by simp
        have inv'': "set (List.insert i pseq0) = {k. (proj \<beta>_key, k) \<in> ?\<alpha>' \<and> LA v k}"
        proof -
          have "set (List.insert i pseq0) = insert i (set pseq0)" by auto
          also have "\<dots> = insert i {k. (v, k) \<in> ooov\<alpha> \<and> LA v k}" using keyv by simp
          also have "\<dots> = {k. (v, k) \<in> ?\<alpha>' \<and> LA v k}" using aivi by auto
          finally show ?thesis using p\<beta> by simp
        qed
        have ce: "(case inner_map \<beta>_key of None \<Rightarrow> Sats [] [] | Some x \<Rightarrow> x) = sats1" using iw by simp
        have "sats_covered proj ?\<alpha>' (OP v) \<beta>_key (g \<beta>_key) \<and> parked_nq proj ?\<alpha>' I obs \<beta>_key (g \<beta>_key)"
          unfolding g_def ce
          by (rule update_alpha_sats_cover[OF wfobs wfw pn1 inv'' dpseq subset_insertI newlive[OF p\<beta>[symmetric]] opl])
        thus ?thesis using satg True by simp
      qed
    qed
  qed
qed

lemma insert_time_cover:
  assumes wf:     "wf_temporal_gc Temporal.Past LB LA ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs back_index sats_seqs"
      and sm:     "sats_cover proj ooov\<alpha> I obs OP sats_seqs"
      and wfobs:  "wf_obs_seq obs"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and anti:   "\<And>a j q. OP' a j q \<Longrightarrow> OP a j q"
      and pts:    "\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow>
                     parked_ts_bound proj ooov\<alpha> I obs' \<beta>_key sats"
  shows "sats_cover proj ooov\<alpha> I obs' OP' (fst (insert_time Temporal.Past tp obs' I back_index sats_seqs))"
proof -
  let ?ss' = "fst (insert_time Temporal.Past tp obs' I back_index sats_seqs)"
  from wf[unfolded wf_temporal_gc_Past_unfold] have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key
                    \<and> wf_Sats Temporal.Past (LB \<alpha>_key) proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
        \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> LA \<alpha>_key i})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> LA \<alpha>_key i} = {}"
    by auto
  show ?thesis unfolding sats_cover_def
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
            (map (\<lambda>\<beta>. fst (case old_inner \<beta> of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Past sats obs' I))
                 (back_index_all_\<beta> \<alpha>_key back_index)))"
    have look: "?ss' \<alpha>_key = Some (inn, opseq)"
      unfolding inn_def by (rule insert_time_lookup[where sats_seqs=sats_seqs and \<alpha>_key=\<alpha>_key, OF sq m\<alpha>])
    have inneq: "inner = inn" using look look' by simp
    have b_in: "\<beta>_key \<in> set (back_index_all_\<beta> \<alpha>_key back_index)"
    proof -
      have "inn \<beta>_key = Some sats" using inn' inneq by simp
      thus ?thesis unfolding inn_def by (metis map_of_SomeD set_zip_leftD)
    qed
    have inn_b: "inn \<beta>_key = Some (fst (case old_inner \<beta>_key of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Past sats obs' I))"
      unfolding inn_def using b_in by (simp add: map_of_zip_map)
    have sats_eq: "sats = fst (case old_inner \<beta>_key of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Past sats obs' I)"
      using inn' inneq inn_b by simp
    show "sats_covered proj ooov\<alpha> (OP' \<alpha>_key) \<beta>_key sats \<and> parked_nq proj ooov\<alpha> I obs' \<beta>_key sats"
    proof (cases "old_inner \<beta>_key")
      case None thus ?thesis using sats_eq by (simp add: sats_covered_def parked_nq_def)
    next
      case (Some os)
      have scos: "sats_covered proj ooov\<alpha> (OP \<alpha>_key) \<beta>_key os"
        using sm sq Some unfolding sats_cover_def by blast
      have ptos: "parked_ts_bound proj ooov\<alpha> I obs' \<beta>_key os" using pts sq Some by blast
      have wfos: "wf_Sats Temporal.Past (LB \<alpha>_key) proj I obs ooov\<alpha> ooov\<beta> \<beta>_key os"
        using PKin[rule_format, of \<alpha>_key \<beta>_key] sq Some by auto
      have se: "sats = fst (update_sats_time Temporal.Past os obs' I)" using sats_eq Some by simp
      show ?thesis unfolding se
        by (rule update_sats_time_cover[OF wfobs wfos obs' notlit tslo tshi scos anti ptos])
    qed
  qed
qed


section \<open>PART II: the range operator\<close>

section \<open>The completed set this operator can announce\<close>

text \<open>\<^bold>\<open>The operator-side transcription of the \<^const>\<open>Since\<close> clause of
  \<^const>\<open>compl_set\<close>.\<close>  Two ingredients, and both are read off state this operator
  already carries: the two channels' completed sets, through \<^const>\<open>covered\<close>, and the
  observation sequence, through the determined-to-FAIL interval test below.  There is deliberately
  no new carrier: a stored \<open>dnout\<close> would assert an equality between a value in the state
  and a value COMPUTABLE from the rest of the state, buying a preservation obligation at every
  branch and a desynchronisation failure mode for nothing.  \<^const>\<open>special_ok\<close>
  (PrevNext) is the same decision one operator earlier.

  \<open>tp_fails\<close> is the mirror of \<^const>\<open>tp_qualifies\<close>, and it is stated in
  the BOUNDS form rather than in a closed endpoint form on purpose: in that shape the bridge to
  the failure test \<^const>\<open>all_gaps\<close> is a rewrite by \<^const>\<open>obs_reflects\<close>'s third clause, and
  monotonicity under a narrowing observation sequence is the monotonicity of a universal
  quantifier over a shrinking box.  Both would be endpoint arithmetic in the closed form.\<close>

definition since_ok :: "(2 \<Rightarrow> tpset) \<Rightarrow> obs_seq \<Rightarrow> \<I> \<Rightarrow> tp \<Rightarrow> bool" where
  "since_ok dn obs I i \<longleftrightarrow>
     (covered (dn 1) i \<or> covered (dn 2) i) \<and>
     (\<forall>j\<le>i. \<not> tp_fails I obs j i \<longrightarrow>
        covered (dn 2) j \<and> (\<forall>k \<in> {j <.. i}. covered (dn 1) k))"

definition since_set :: "(2 \<Rightarrow> tpset) \<Rightarrow> obs_seq \<Rightarrow> \<I> \<Rightarrow> nat set" where
  "since_set dn obs I = {i. since_ok dn obs I i}"

text \<open>The delta between two states of the channel map and the observation sequence.  Both move
  the set, and in the same direction: a claim ADDS covered time-points, a timestamp NARROWS the
  boxes and so RETIRES obligations, and either can newly decide a time-point.\<close>

definition newly_since ::
  "(2 \<Rightarrow> tpset) \<Rightarrow> obs_seq \<Rightarrow> (2 \<Rightarrow> tpset) \<Rightarrow> obs_seq \<Rightarrow> \<I> \<Rightarrow> nat set" where
  "newly_since dn obs dn' obs' I = since_set dn' obs' I - since_set dn obs I"

text \<open>\<^bold>\<open>The ANCHOR conjunct is what makes the announcement expressible at all.\<close>  It
  bounds the completed set by the two channels' sets, which are finite because a
  \<^typ>\<open>tpset\<close> is a list; a batch of tokens can only ever announce a finite set.  Note
  the contrast with \<open>newly_special\<close> (PrevNext), which is bounded ABOVE by the incoming
  claim: here a claim that fills a hole in \<open>\<alpha>\<close> can decide a time-point arbitrarily
  far above the claimed range, so that bound is unavailable and this one is the only one.\<close>

lemma since_set_subset: "since_set dn obs I \<subseteq> set_of (dn 1) \<union> set_of (dn 2)"
  unfolding since_set_def since_ok_def covered_def by blast

lemma since_set_finite [simp]: "finite (since_set dn obs I)"
  using since_set_subset[of dn obs I] finite_set_of finite_Un finite_subset by metis

lemma newly_since_finite [simp]: "finite (newly_since dn obs dn' obs' I)"
  unfolding newly_since_def by simp

section \<open>How the two events move the completed set\<close>

text \<open>A claim only ever ADDS to a channel's set, and every occurrence of
  \<^const>\<open>covered\<close> in \<^const>\<open>since_ok\<close> is positive, so the completed set only
  grows.\<close>


lemma since_ok_mono_obs:
  assumes narrow: "\<And>p. fst (approximate_ts p obs) \<le> fst (approximate_ts p obs')
                      \<and> snd (approximate_ts p obs') \<le> snd (approximate_ts p obs)"
      and ok: "since_ok dn obs I i"
  shows "since_ok dn obs' I i"
proof -
  have anchor: "covered (dn 1) i \<or> covered (dn 2) i" using ok unfolding since_ok_def by blast
  have wnd: "covered (dn 2) j \<and> (\<forall>k \<in> {j <.. i}. covered (dn 1) k)"
    if ji: "j \<le> i" and nf': "\<not> tp_fails I obs' j i" for j
  proof -
    have nf: "\<not> tp_fails I obs j i" using nf' tp_fails_mono_obs[OF narrow] by blast
    show ?thesis using ok ji nf unfolding since_ok_def by blast
  qed
  show ?thesis unfolding since_ok_def using anchor wnd by blast
qed

text \<open>The three set-level forms the batch theorem consumes: the delta is exactly the difference,
  so announcing it and adding it to the old set reproduces the new one.\<close>

lemma since_set_mono_dn:
  assumes s1: "set_of (dn 1) \<subseteq> set_of (dn' 1)"
      and s2: "set_of (dn 2) \<subseteq> set_of (dn' 2)"
  shows "since_set dn obs I \<subseteq> since_set dn' obs I"
  using s1 s2 unfolding since_set_def since_ok_def covered_def by blast

lemma since_set_mono_obs:
  assumes "\<And>p. fst (approximate_ts p obs) \<le> fst (approximate_ts p obs')
              \<and> snd (approximate_ts p obs') \<le> snd (approximate_ts p obs)"
  shows "since_set dn obs I \<subseteq> since_set dn obs' I"
  unfolding since_set_def using since_ok_mono_obs[OF assms] by blast

lemma newly_since_union:
  assumes "since_set dn obs I \<subseteq> since_set dn' obs' I"
  shows "newly_since dn obs dn' obs' I \<union> since_set dn obs I = since_set dn' obs' I"
  using assms unfolding newly_since_def by blast

lemma newly_since_fresh: "newly_since dn obs dn' obs' I \<inter> since_set dn obs I = {}"
  unfolding newly_since_def by blast

section \<open>Freezing a completed time-point against the batch's verdicts\<close>

text \<open>\<^bold>\<open>The freshness leg of \<^const>\<open>valid_outputs\<close>, and it is load-bearing,
  not hygiene.\<close>  A batch threads its announced set, so a verdict emitted at a time-point this
  batch has already claimed is ILLEGAL.  The three lemmas below say the situation cannot arise: at
  a time-point the operator's own completed set already contains, no NEW cell of the abstract
  \<^const>\<open>SINCE\<close> set exists, whichever of the three events produced it.

  The two fact cases run off \<^const>\<open>valid_inputs\<close>: a new cell must USE the arriving
  tuple, either at its witness (beta) or inside its window (alpha), and both positions are
  \<^const>\<open>covered\<close> at a completed time-point, whereas a legal
  \<^const>\<open>Val\<close> lands only where the channel is UNCOVERED.  Note the actual witness of the
  new cell is used, so no minimum over the live set and no contiguity argument is needed -- this is
  cheaper than the corresponding spec-level argument, not a transcription of it.

  The timestamp case runs off PINNEDNESS instead: at a completed time-point both the point and
  every live candidate are dated, so the interval test was already decided and the cell was already
  there.\<close>

lemma since_ok_frozen_alpha:
  assumes wfobs: "wf_obs_seq obs"
      and ok:    "since_ok dn obs I m"
      and nc:    "\<not> covered (dn 1) i"
      and new:   "(w, m) \<in> SINCE I obs attrs (insert (v, i) A) B"
      and nold:  "(w, m) \<notin> SINCE I obs attrs A B"
  shows False
proof -
  from new obtain j where ji: "j \<le> m" and jb: "(w, j) \<in> B"
    and win: "\<forall>l \<in> {j + 1 ..< m + 1}. (perm_tuple (attrs 2) (attrs 1) w, l) \<in> insert (v, i) A"
    and q: "tp_qualifies I obs j m" unfolding SINCE_def by auto
  have nf: "\<not> tp_fails I obs j m" by (rule tp_qualifies_not_fails[OF wfobs q])
  have covw: "\<forall>l \<in> {j <.. m}. covered (dn 1) l" using ok ji nf unfolding since_ok_def by blast
  have "\<exists>l \<in> {j + 1 ..< m + 1}. (perm_tuple (attrs 2) (attrs 1) w, l) \<notin> A"
  proof (rule ccontr)
    assume "\<not> (\<exists>l \<in> {j + 1 ..< m + 1}. (perm_tuple (attrs 2) (attrs 1) w, l) \<notin> A)"
    hence "\<forall>l \<in> {j + 1 ..< m + 1}. (perm_tuple (attrs 2) (attrs 1) w, l) \<in> A" by blast
    hence "(w, m) \<in> SINCE I obs attrs A B" unfolding SINCE_def using ji jb q by blast
    thus False using nold by simp
  qed
  then obtain l where lr: "l \<in> {j + 1 ..< m + 1}"
    and lnot: "(perm_tuple (attrs 2) (attrs 1) w, l) \<notin> A" by blast
  have "(perm_tuple (attrs 2) (attrs 1) w, l) = (v, i)" using win lr lnot by blast
  hence leq: "l = i" by simp
  have "l \<in> {j <.. m}" using lr by auto
  hence "covered (dn 1) i" using covw leq by blast
  thus False using nc by simp
qed

lemma since_ok_frozen_beta:
  assumes ok:   "since_ok dn obs I m"
      and wfobs: "wf_obs_seq obs"
      and nc:   "\<not> covered (dn 2) i"
      and new:  "(w, m) \<in> SINCE I obs attrs A (insert (v, i) B)"
      and nold: "(w, m) \<notin> SINCE I obs attrs A B"
  shows False
proof -
  from new obtain j where ji: "j \<le> m" and jb: "(w, j) \<in> insert (v, i) B"
    and win: "\<forall>l \<in> {j + 1 ..< m + 1}. (perm_tuple (attrs 2) (attrs 1) w, l) \<in> A"
    and q: "tp_qualifies I obs j m" unfolding SINCE_def by auto
  have jnb: "(w, j) \<notin> B"
  proof
    assume "(w, j) \<in> B"
    hence "(w, m) \<in> SINCE I obs attrs A B" unfolding SINCE_def using ji win q by blast
    thus False using nold by simp
  qed
  have jeq: "j = i" using jb jnb by blast
  have nf: "\<not> tp_fails I obs j m" by (rule tp_qualifies_not_fails[OF wfobs q])
  have "covered (dn 2) j" using ok ji nf unfolding since_ok_def by blast
  thus False using nc jeq by simp
qed

lemma since_ok_frozen_TS:
  assumes wfobs': "wf_obs_seq obs'"
      and narrow: "\<And>p. fst (approximate_ts p obs) \<le> fst (approximate_ts p obs')
                      \<and> snd (approximate_ts p obs') \<le> snd (approximate_ts p obs)"
      and pin:    "pinned_dn dn obs"
      and ok:     "since_ok dn obs I m"
      and new:    "(w, m) \<in> SINCE I obs' attrs A B"
      and nold:   "(w, m) \<notin> SINCE I obs attrs A B"
  shows False
proof -
  from new obtain j where ji: "j \<le> m" and jb: "(w, j) \<in> B"
    and win: "\<forall>l \<in> {j + 1 ..< m + 1}. (perm_tuple (attrs 2) (attrs 1) w, l) \<in> A"
    and q': "tp_qualifies I obs' j m" unfolding SINCE_def by auto
  have nf': "\<not> tp_fails I obs' j m" by (rule tp_qualifies_not_fails[OF wfobs' q'])
  have nf: "\<not> tp_fails I obs j m" using nf' tp_fails_mono_obs[OF narrow] by blast
  have cov2: "covered (dn 2) j" using ok ji nf unfolding since_ok_def by blast
  have anch: "covered (dn 1) m \<or> covered (dn 2) m" using ok unfolding since_ok_def by blast
  have pm: "pinned obs m" using anch pin unfolding pinned_dn_def covered_def by blast
  have pj: "pinned obs j" using cov2 pin unfolding pinned_dn_def covered_def by blast
  have q: "tp_qualifies I obs j m" by (rule tp_pinned_decided[OF pj pm nf])
  have "(w, m) \<in> SINCE I obs attrs A B" unfolding SINCE_def using ji jb win q by blast
  thus False using nold by simp
qed

section \<open>What the operator keeps\<close>

text \<open>\<^bold>\<open>Liveness by closed pairs.\<close>  A pair is read with the completed sets of the two
  children as the settled time-points.  The breakers of an alpha key are its settled holes.  An
  alpha verdict is kept while some open pair passes through it (\<^const>\<open>live_pt\<close>), a beta verdict
  while it is the witness of an open pair or of a candidate pair ending at a verdict that is still
  open (\<^const>\<open>keep_wit\<close>).\<close>

definition since_LA :: "\<I> \<Rightarrow> (2 \<Rightarrow> tpset) \<Rightarrow> obs_seq \<Rightarrow> ('a list \<times> tp) set \<Rightarrow> 'a list \<Rightarrow> tp \<Rightarrow> bool" where
  "since_LA I dn obs A a =
     live_pt Temporal.Past I obs (set_of (dn 1)) (set_of (dn 2)) (holes (set_of (dn 1)) A a)"

definition since_LB :: "\<I> \<Rightarrow> (2 \<Rightarrow> tpset) \<Rightarrow> obs_seq \<Rightarrow> ('a list \<times> tp) set \<Rightarrow> 'a list \<Rightarrow> tp \<Rightarrow> bool" where
  "since_LB I dn obs A a =
     keep_wit Temporal.Past I obs (set_of (dn 1)) (set_of (dn 2)) (holes (set_of (dn 1)) A a)"

text \<open>The openness of a pair, read for an alpha key, and the cover of the records stated with it.\<close>

definition since_OP :: "\<I> \<Rightarrow> (2 \<Rightarrow> tpset) \<Rightarrow> obs_seq \<Rightarrow> ('a list \<times> tp) set \<Rightarrow> 'a list \<Rightarrow> tp \<Rightarrow> tp \<Rightarrow> bool" where
  "since_OP I dn obs A a =
     pair_open Temporal.Past I obs (set_of (dn 1)) (set_of (dn 2)) (holes (set_of (dn 1)) A a)"

definition since_cover :: "('a list \<Rightarrow> 'a list) \<Rightarrow> \<I> \<Rightarrow> (2 \<Rightarrow> tpset) \<Rightarrow> obs_seq \<Rightarrow> ('a list \<times> tp) set \<Rightarrow>
    ('a list \<Rightarrow> ((('a list) \<Rightarrow> Sats option) \<times> nat list) option) \<Rightarrow> bool" where
  "since_cover proj I dn obs A sats_seqs \<longleftrightarrow> sats_cover proj A I obs (since_OP I dn obs A) sats_seqs"

text \<open>The operator reads the breakers of a key off its own state (\<^const>\<open>stored_alphas\<close>).\<close>

definition op_LA :: "\<I> \<Rightarrow> (2 \<Rightarrow> tpset) \<Rightarrow> obs_seq \<Rightarrow> 'a \<alpha>_\<beta>_mapping \<Rightarrow> 'a list \<Rightarrow> tp \<Rightarrow> bool" where
  "op_LA I dn obs sats a =
     live_pt Temporal.Past I obs (set_of (dn 1)) (set_of (dn 2)) (set_of (dn 1) - stored_alphas sats a)"

definition op_LB :: "\<I> \<Rightarrow> (2 \<Rightarrow> tpset) \<Rightarrow> obs_seq \<Rightarrow> 'a \<alpha>_\<beta>_mapping \<Rightarrow> 'a list \<Rightarrow> tp \<Rightarrow> bool" where
  "op_LB I dn obs sats a =
     keep_wit Temporal.Past I obs (set_of (dn 1)) (set_of (dn 2)) (set_of (dn 1) - stored_alphas sats a)"

text \<open>\<^bold>\<open>The two readings agree.\<close>  The state holds the alpha verdicts that were live, and
  liveness only shrinks, so the extra breakers the operator sees are dead and change no pair.\<close>

lemma op_live_eq:
  assumes wf: "wf_temporal_gc Temporal.Past LB LA ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs0 attrs back_index sats_seqs"
      and mono: "\<And>a k. since_LA I dn obs ooov\<alpha> a k \<Longrightarrow> LA a k"
  shows "op_LA I dn obs sats_seqs = since_LA I dn obs ooov\<alpha>"
    and "op_LB I dn obs sats_seqs = since_LB I dn obs ooov\<alpha>"
proof -
  let ?S1 = "set_of (dn 1)" and ?S2 = "set_of (dn 2)"
  have st: "stored_alphas sats_seqs a = {k. (a, k) \<in> ooov\<alpha> \<and> LA a k}" for a
    by (rule stored_alphas_inv[OF wf])
  have sub: "holes ?S1 ooov\<alpha> a \<subseteq> ?S1 - stored_alphas sats_seqs a" for a
    using st by (auto simp: holes_def)
  have dead: "\<forall>k \<in> (?S1 - stored_alphas sats_seqs a) - holes ?S1 ooov\<alpha> a.
                \<not> live_pt Temporal.Past I obs ?S1 ?S2 (holes ?S1 ooov\<alpha> a) k" for a
    using st mono unfolding since_LA_def holes_def by auto
  show "op_LA I dn obs sats_seqs = since_LA I dn obs ooov\<alpha>"
    by (intro ext) (simp add: op_LA_def since_LA_def live_extra_breakers(1)[OF sub dead])
  show "op_LB I dn obs sats_seqs = since_LB I dn obs ooov\<alpha>"
    by (intro ext) (simp add: op_LB_def since_LB_def live_extra_breakers(3)[OF sub dead])
qed

text \<open>\<^bold>\<open>An arriving verdict changes no liveness.\<close>  It lands at an unsettled time-point,
  which is no hole.\<close>

lemma since_live_insert_alpha:
  assumes "\<not> covered (dn 1) i"
  shows "since_LA I dn obs (insert (v, i) A) = since_LA I dn obs A"
    and "since_LB I dn obs (insert (v, i) A) = since_LB I dn obs A"
  using assms unfolding since_LA_def since_LB_def covered_def
  by (simp_all add: holes_insert_unsettled)

text \<open>\<^bold>\<open>Dead stays dead.\<close>\<close>

lemma since_live_mono:
  assumes nar: "\<And>p. fst (approximate_ts p obs) \<le> fst (approximate_ts p obs')
                    \<and> snd (approximate_ts p obs') \<le> snd (approximate_ts p obs)"
      and s1: "set_of (dn 1) \<subseteq> set_of (dn' 1)" and s2: "set_of (dn 2) \<subseteq> set_of (dn' 2)"
  shows "since_LA I dn' obs' A a k \<Longrightarrow> since_LA I dn obs A a k"
    and "since_LB I dn' obs' A a k \<Longrightarrow> since_LB I dn obs A a k"
proof -
  have hs: "holes (set_of (dn 1)) A a \<subseteq> holes (set_of (dn' 1)) A a" using s1 by (auto simp: holes_def)
  show "since_LA I dn' obs' A a k \<Longrightarrow> since_LA I dn obs A a k"
    unfolding since_LA_def by (rule live_pt_mono[OF nar s1 s2 hs])
  show "since_LB I dn' obs' A a k \<Longrightarrow> since_LB I dn obs A a k"
    unfolding since_LB_def by (rule keep_wit_mono[OF nar s1 s2 hs])
qed

text \<open>\<^bold>\<open>A candidate pair along a run through a fresh time-point is open.\<close>  Its chain lies in
  the alpha verdicts of the key, so it meets no hole; the fresh time-point keeps it from being
  closed.\<close>

lemma since_pair_open:
  assumes jm: "j \<le> m" and nf: "\<not> tp_fails I obs j m"
      and run: "\<forall>k\<in>{j+1..<m+1}. (a, k) \<in> A"
      and fresh: "(\<exists>i\<in>{j<..m}. \<not> covered (dn 1) i) \<or> \<not> covered (dn 2) j \<or> \<not> pair_closed Temporal.Past (set_of (dn 1)) (set_of (dn 2)) j m"
  shows "pair_open Temporal.Past I obs (set_of (dn 1)) (set_of (dn 2)) (holes (set_of (dn 1)) A a) j m"
proof -
  have cd: "pair_cand Temporal.Past I obs j m" using jm nf unfolding pair_cand_def by simp
  have ub: "pair_chain Temporal.Past j m \<inter> holes (set_of (dn 1)) A a = {}"
    using run unfolding pair_chain_def holes_def by auto
  have ncl: "\<not> pair_closed Temporal.Past (set_of (dn 1)) (set_of (dn 2)) j m"
    using fresh unfolding pair_closed_def pair_chain_def covered_def by auto
  show ?thesis using cd ub ncl unfolding pair_open_def by blast
qed

lemma since_open_LA:
  assumes "pair_open Temporal.Past I obs (set_of (dn 1)) (set_of (dn 2)) (holes (set_of (dn 1)) A a) j m"
  shows "\<forall>k. j < k \<and> k \<le> m \<longrightarrow> since_LA I dn obs A a k"
  using pair_open_live_pt[OF assms] unfolding since_LA_def pair_chain_def by auto

lemma since_open_LB:
  assumes "pair_open Temporal.Past I obs (set_of (dn 1)) (set_of (dn 2)) (holes (set_of (dn 1)) A a) j m"
  shows "since_LB I dn obs A a j"
  using pair_open_keep_wit[OF assms] unfolding since_LB_def by simp

lemma since_dedup_LB:
  assumes op: "pair_open Temporal.Past I obs (set_of (dn 1)) (set_of (dn 2)) (holes (set_of (dn 1)) A a) j' m"
      and jm: "j \<le> m" and nf: "\<not> tp_fails I obs j m"
  shows "since_LB I dn obs A a j"
proof -
  have "pair_cand Temporal.Past I obs j m" using jm nf unfolding pair_cand_def by simp
  thus ?thesis using live_out_keep_wit pair_open_live_out[OF op] unfolding since_LB_def by blast
qed

text \<open>\<^bold>\<open>A pair a timestamp newly qualifies was open.\<close>  A closed pair involves only settled,
  hence dated, time-points, so its interval test was already decided.\<close>

lemma since_pair_open_TS:
  assumes pin: "pinned_dn dn obs"
      and wfobs': "wf_obs_seq obs'"
      and nar: "\<And>p. fst (approximate_ts p obs) \<le> fst (approximate_ts p obs')
                    \<and> snd (approximate_ts p obs') \<le> snd (approximate_ts p obs)"
      and jm: "j \<le> m" and q': "tp_qualifies I obs' j m" and nq: "\<not> tp_qualifies I obs j m"
      and run: "\<forall>k\<in>{j+1..<m+1}. (a, k) \<in> A"
  shows "pair_open Temporal.Past I obs (set_of (dn 1)) (set_of (dn 2)) (holes (set_of (dn 1)) A a) j m"
proof -
  have nf': "\<not> tp_fails I obs' j m" by (rule tp_qualifies_not_fails[OF wfobs' q'])
  have nf: "\<not> tp_fails I obs j m" using nf' tp_fails_mono_obs[OF nar] by blast
  have ncl: "\<not> pair_closed Temporal.Past (set_of (dn 1)) (set_of (dn 2)) j m"
  proof
    assume cl: "pair_closed Temporal.Past (set_of (dn 1)) (set_of (dn 2)) j m"
    have pins: "\<forall>p \<in> set_of (dn 1) \<union> set_of (dn 2). pinned obs p" using pin unfolding pinned_dn_def .
    have cd: "pair_cand Temporal.Past I obs j m" using jm nf unfolding pair_cand_def by simp
    have "tp_qualifies I obs j m" using pair_closed_decided[OF pins cl cd] by simp
    thus False using nq by simp
  qed
  show ?thesis by (rule since_pair_open[OF jm nf run]) (use ncl in blast)
qed

text \<open>\<^bold>\<open>A dead arrival changes nothing.\<close>  Verdicts that let no new pair qualify leave every
  record as it is: the records speak only about qualifying pairs and about the verdicts they hold.\<close>

lemma wf_Sats_grow_noqual:
  assumes wf: "wf_Sats Temporal.Past L proj I obs A B v sats"
      and subA: "A \<subseteq> A'" and subB: "B \<subseteq> B'"
      and newB: "\<And>j. (v, j) \<in> B' \<Longrightarrow> (v, j) \<notin> B \<Longrightarrow> \<not> L j"
      and nq: "\<And>j m. j \<le> m \<Longrightarrow> \<forall>k\<in>{j+1..<m+1}. (proj v, k) \<in> A' \<Longrightarrow> tp_qualifies I obs j m \<Longrightarrow>
                 \<forall>k\<in>{j+1..<m+1}. (proj v, k) \<in> A"
      and nqB: "\<And>j m. (v, j) \<in> B' \<Longrightarrow> (v, j) \<notin> B \<Longrightarrow> j \<le> m \<Longrightarrow> \<forall>k\<in>{j+1..<m+1}. (proj v, k) \<in> A \<Longrightarrow>
                 \<not> tp_qualifies I obs j m"
  shows "wf_Sats Temporal.Past L proj I obs A' B' v sats"
proof -
  note W = wf[unfolded wf_Sats_Past_def]
  have seqq: "(v, i, j) \<in> SEQ proj A B" if s: "(v, i, j) \<in> SEQ proj A' B'" and q: "tp_qualifies I obs j i" for i j
  proof -
    have ji: "j \<le> i" and bj: "(v, j) \<in> B'" and run: "\<forall>k\<in>{j+1..<i+1}. (proj v, k) \<in> A'"
      using s by (auto simp: SEQ_def)
    have runA: "\<forall>k\<in>{j+1..<i+1}. (proj v, k) \<in> A" by (rule nq[OF ji run q])
    have "(v, j) \<in> B" using nqB[OF bj _ ji runA] q by blast
    thus ?thesis using ji runA by (simp add: SEQ_def)
  qed
  have seqm: "SEQ proj A B \<subseteq> SEQ proj A' B'" using subA subB by (auto simp: SEQ_def)
  have wfsat: "\<forall>s\<in>set (active sats). wf_Sat Temporal.Past proj I obs A' B' v s"
  proof
    fix s assume sa: "s \<in> set (active sats)"
    have ws: "wf_Sat Temporal.Past proj I obs A B v s" using W sa by blast
    have pre: "wf_Sat_pre Temporal.Past proj A' B' v s"
      using ws subA subB unfolding wf_Sat_def wf_Sat_pre_Past_unfold by auto
    have "{lowest_out s .. highest_out s} =
        {i. \<exists>j. (v, i, j) \<in> SEQ proj A B \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s \<and> tp_qualifies I obs j i}"
      using ws by (simp add: wf_Sat_def)
    also have "\<dots> = {i. \<exists>j. (v, i, j) \<in> SEQ proj A' B' \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s \<and> tp_qualifies I obs j i}"
      using seqq seqm by blast
    finally have outeq: "{lowest_out s .. highest_out s} =
        {i. \<exists>j. (v, i, j) \<in> SEQ proj A' B' \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s \<and> tp_qualifies I obs j i}" .
    have rs0: "region_subsumes proj I obs A v s" using ws by (simp add: wf_Sat_def)
    have rs: "region_subsumes proj I obs A' v s"
      unfolding region_subsumes_def
    proof (intro allI impI)
      fix tp i
      assume h: "lowest_tp s \<le> tp \<and> tp \<le> highest_tp s \<and> tp \<le> i \<and> tp_qualifies I obs tp i
                 \<and> (\<forall>k\<in>{tp + 1..<i + 1}. (proj v, k) \<in> A')"
      have "\<forall>k\<in>{tp + 1..<i + 1}. (proj v, k) \<in> A" using nq h by blast
      thus "lowest_out s \<le> i \<and> i \<le> highest_out s" using rs0 h unfolding region_subsumes_def by blast
    qed
    show "wf_Sat Temporal.Past proj I obs A' B' v s" using pre outeq rs by (simp add: wf_Sat_def)
  qed
  have lveq: "((v, j) \<in> live_verdicts L B') = ((v, j) \<in> live_verdicts L B)" for j
    using newB subB by (auto simp: live_verdicts_def)
  have cond: "(\<exists>i'. (v, i', j) \<in> SEQ proj A' (live_verdicts L B') \<and> tp_qualifies I obs j i')
            = (\<exists>i'. (v, i', j) \<in> SEQ proj A (live_verdicts L B) \<and> tp_qualifies I obs j i')" for j
  proof
    assume "\<exists>i'. (v, i', j) \<in> SEQ proj A' (live_verdicts L B') \<and> tp_qualifies I obs j i'"
    then obtain i' where s: "(v, i', j) \<in> SEQ proj A' (live_verdicts L B')" and q: "tp_qualifies I obs j i'" by blast
    have ji: "j \<le> i'" and lj: "(v, j) \<in> live_verdicts L B'" and run: "\<forall>k\<in>{j+1..<i'+1}. (proj v, k) \<in> A'"
      using s by (auto simp: SEQ_def)
    have "\<forall>k\<in>{j+1..<i'+1}. (proj v, k) \<in> A" by (rule nq[OF ji run q])
    thus "\<exists>i'. (v, i', j) \<in> SEQ proj A (live_verdicts L B) \<and> tp_qualifies I obs j i'"
      using ji lj lveq q by (auto simp: SEQ_def)
  next
    assume "\<exists>i'. (v, i', j) \<in> SEQ proj A (live_verdicts L B) \<and> tp_qualifies I obs j i'"
    thus "\<exists>i'. (v, i', j) \<in> SEQ proj A' (live_verdicts L B') \<and> tp_qualifies I obs j i'"
      using subA lveq by (auto simp: SEQ_def)
  qed
  have seqcl: "\<forall>i j. (v, i, j) \<in> SEQ proj A' (live_verdicts L B') \<longrightarrow>
    (if \<exists>i'. (v, i', j) \<in> SEQ proj A' (live_verdicts L B') \<and> tp_qualifies I obs j i'
     then \<exists>s \<in> set (active sats). j \<in> {lowest_tp s..highest_tp s}
     else \<exists>s \<in> set (parked sats). beta_tp s = j)"
  proof (intro allI impI)
    fix i j assume "(v, i, j) \<in> SEQ proj A' (live_verdicts L B')"
    hence "(v, j) \<in> live_verdicts L B" using lveq by (auto simp: SEQ_def)
    hence jj: "(v, j, j) \<in> SEQ proj A (live_verdicts L B)" by (simp add: SEQ_def)
    have old: "if \<exists>i'. (v, i', j) \<in> SEQ proj A (live_verdicts L B) \<and> tp_qualifies I obs j i'
       then \<exists>s \<in> set (active sats). j \<in> {lowest_tp s..highest_tp s}
       else \<exists>s \<in> set (parked sats). beta_tp s = j"
      using W jj by blast
    show "if \<exists>i'. (v, i', j) \<in> SEQ proj A' (live_verdicts L B') \<and> tp_qualifies I obs j i'
       then \<exists>s \<in> set (active sats). j \<in> {lowest_tp s..highest_tp s}
       else \<exists>s \<in> set (parked sats). beta_tp s = j"
      unfolding cond by (rule old)
  qed
  have pr: "\<forall>s \<in> set (parked sats). \<forall>k \<in> {beta_tp s + 1 .. sequence s}. (proj v, k) \<in> A'"
    using W subA by blast
  have pb: "\<forall>s \<in> set (parked sats). (v, beta_tp s) \<in> B'" using W subB by blast
  have ar: "\<forall>s \<in> set (active sats). \<forall>k \<in> {lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> A'"
    using W subA by blast
  show ?thesis unfolding wf_Sats_Past_def using W wfsat seqcl pr pb ar by blast
qed

lemma wf_temporal_gc_grow_noqual:
  assumes wf: "wf_temporal_gc Temporal.Past LB LA A B \<alpha> \<beta> proj I obs attrs back_index sats_seqs"
      and subA: "A \<subseteq> A'" and subB: "B \<subseteq> B'"
      and newB: "\<And>b j. (b, j) \<in> B' \<Longrightarrow> (b, j) \<notin> B \<Longrightarrow> \<not> LB (proj b) j"
      and nq: "\<And>b j m. j \<le> m \<Longrightarrow> \<forall>k\<in>{j+1..<m+1}. (proj b, k) \<in> A' \<Longrightarrow> tp_qualifies I obs j m \<Longrightarrow>
                 \<forall>k\<in>{j+1..<m+1}. (proj b, k) \<in> A"
      and nqB: "\<And>b j m. (b, j) \<in> B' \<Longrightarrow> (b, j) \<notin> B \<Longrightarrow> j \<le> m \<Longrightarrow> \<forall>k\<in>{j+1..<m+1}. (proj b, k) \<in> A \<Longrightarrow>
                 \<not> tp_qualifies I obs j m"
      and pse: "\<And>a. {k. (a, k) \<in> A' \<and> LA a k} = {k. (a, k) \<in> A \<and> LA a k}"
  shows "wf_temporal_gc Temporal.Past LB LA A' B' \<alpha> \<beta> proj I obs attrs back_index sats_seqs"
proof -
  note W = wf[unfolded wf_temporal_gc_Past_unfold]
  have C: "\<forall>a b. case sats_seqs a of
      Some ((inner, pseq)) \<Rightarrow> distinct pseq \<and> (case inner b of
          Some (sats) \<Rightarrow> b \<in> fst ` B' \<and> wf_Sats Temporal.Past (LB a) proj I obs A' B' b sats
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
                    \<and> wf_Sats Temporal.Past (LB a) proj I obs A B b sats
      | None \<Rightarrow> True) \<and> a \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> a back_index) = dom inner
        \<and> (set pseq = {i. (a, i) \<in> A \<and> LA a i})
    | None \<Rightarrow> a \<notin> fst ` set back_index \<and> {i. (a, i) \<in> A \<and> LA a i} = {}"
      using W by blast
    show "case sats_seqs a of
      Some ((inner, pseq)) \<Rightarrow> distinct pseq \<and> (case inner b of
          Some (sats) \<Rightarrow> b \<in> fst ` B' \<and> wf_Sats Temporal.Past (LB a) proj I obs A' B' b sats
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
        Some sats \<Rightarrow> b \<in> fst ` B \<and> a = proj b \<and> wf_Sats Temporal.Past (LB a) proj I obs A B b sats
      | None \<Rightarrow> True) \<and> a \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> a back_index) = dom inner
        \<and> (set pseq = {i. (a, i) \<in> A \<and> LA a i})" using PK ip by simp
      have cell: "case inner b of
          Some (sats) \<Rightarrow> b \<in> fst ` B' \<and> wf_Sats Temporal.Past (LB a) proj I obs A' B' b sats
        | None \<Rightarrow> True"
      proof (cases "inner b")
        case None thus ?thesis by simp
      next
        case (Some sats)
        have bB: "b \<in> fst ` B" and ab: "a = proj b"
          and ws: "wf_Sats Temporal.Past (LB a) proj I obs A B b sats" using pk Some by auto
        have "wf_Sats Temporal.Past (LB a) proj I obs A' B' b sats"
        proof (rule wf_Sats_grow_noqual[OF ws subA subB])
          show "\<And>j. (b, j) \<in> B' \<Longrightarrow> (b, j) \<notin> B \<Longrightarrow> \<not> LB a j" using newB ab by blast
          show "\<And>j m. j \<le> m \<Longrightarrow> \<forall>k\<in>{j+1..<m+1}. (proj b, k) \<in> A' \<Longrightarrow> tp_qualifies I obs j m \<Longrightarrow>
                 \<forall>k\<in>{j+1..<m+1}. (proj b, k) \<in> A" by (rule nq)
          show "\<And>j m. (b, j) \<in> B' \<Longrightarrow> (b, j) \<notin> B \<Longrightarrow> j \<le> m \<Longrightarrow> \<forall>k\<in>{j+1..<m+1}. (proj b, k) \<in> A \<Longrightarrow>
                 \<not> tp_qualifies I obs j m" by (rule nqB)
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

lemma sats_cover_grow_alpha:
  assumes sm: "sats_cover proj A I obs OP ss"
      and wfobs: "wf_obs_seq obs"
      and opnf: "\<And>a j i. OP a j i \<Longrightarrow> j \<le> i \<and> \<not> tp_fails I obs j i"
      and nq: "\<And>b j m. j \<le> m \<Longrightarrow> \<not> tp_fails I obs j m \<Longrightarrow> \<forall>k\<in>{j+1..<m+1}. (proj b, k) \<in> A' \<Longrightarrow>
                 \<forall>k\<in>{j+1..<m+1}. (proj b, k) \<in> A"
  shows "sats_cover proj A' I obs OP ss"
  unfolding sats_cover_def
proof (intro allI impI conjI)
  fix a inner pseq b sats
  assume a: "ss a = Some (inner, pseq)" and b: "inner b = Some sats"
  have sc: "sats_covered proj A (OP a) b sats" and pn: "parked_nq proj A I obs b sats"
    using sm a b unfolding sats_cover_def by blast+
  have bk: "\<forall>k \<in> {j + 1 .. i}. (proj b, k) \<in> A"
    if "OP a j i" and "\<forall>k \<in> {j + 1 .. i}. (proj b, k) \<in> A'" for j i
  proof -
    have "j \<le> i" and "\<not> tp_fails I obs j i" using opnf[OF that(1)] by blast+
    hence "\<forall>k\<in>{j+1..<i+1}. (proj b, k) \<in> A" using nq that(2) by auto
    thus ?thesis by auto
  qed
  show "sats_covered proj A' (OP a) b sats"
    using sc covers_grow[where OP="OP a" and A=A and A'=A' and proj=proj and v=b] bk
    unfolding sats_covered_def by blast
  show "parked_nq proj A' I obs b sats"
    unfolding parked_nq_def
  proof (intro ballI conjI allI impI notI)
    fix s assume s: "s \<in> set (parked sats)"
    show "beta_tp s \<le> sequence s" using pn s unfolding parked_nq_def by blast
    fix q assume bq: "beta_tp s \<le> q" and run: "\<forall>k\<in>{beta_tp s + 1..q}. (proj b, k) \<in> A'"
      and tq: "tp_qualifies I obs (beta_tp s) q"
    have nf: "\<not> tp_fails I obs (beta_tp s) q" by (rule tp_qualifies_not_fails[OF wfobs tq])
    have "\<forall>k\<in>{beta_tp s + 1..<q + 1}. (proj b, k) \<in> A" using nq[OF bq nf] run by auto
    hence "\<forall>k\<in>{beta_tp s + 1..q}. (proj b, k) \<in> A" by auto
    thus False using pn s bq tq unfolding parked_nq_def by blast
  qed
qed

lemma since_OP_insert_alpha:
  "\<not> covered (dn 1) i \<Longrightarrow> since_OP I dn obs (insert (v, i) A) = since_OP I dn obs A"
  unfolding since_OP_def covered_def by (simp add: holes_insert_unsettled)

lemma since_OP_mono:
  assumes nar: "\<And>p. fst (approximate_ts p obs) \<le> fst (approximate_ts p obs')
                    \<and> snd (approximate_ts p obs') \<le> snd (approximate_ts p obs)"
      and s1: "set_of (dn 1) \<subseteq> set_of (dn' 1)" and s2: "set_of (dn 2) \<subseteq> set_of (dn' 2)"
      and op: "since_OP I dn' obs' A a j i"
  shows "since_OP I dn obs A a j i"
proof -
  have hs: "holes (set_of (dn 1)) A a \<subseteq> holes (set_of (dn' 1)) A a" using s1 by (auto simp: holes_def)
  show ?thesis using pair_open_mono[OF nar s1 s2 hs] op unfolding since_OP_def by blast
qed

lemma since_OP_cand: "since_OP I dn obs A a j i \<Longrightarrow> j \<le> i \<and> \<not> tp_fails I obs j i"
  unfolding since_OP_def pair_open_def pair_cand_def by simp

lemma since_OP_LA: "since_OP I dn obs A a j q \<Longrightarrow> \<forall>k. j < k \<and> k \<le> q \<longrightarrow> since_LA I dn obs A a k"
  unfolding since_OP_def by (rule since_open_LA)


lemma since_dead_alpha:
  assumes wf: "wf_temporal_gc Temporal.Past (since_LB I dn obs A) (since_LA I dn obs A) A B \<alpha> \<beta> proj I obs attrs back_index sats_seqs"
      and sm: "since_cover proj I dn obs A sats_seqs"
      and nc: "\<not> covered (dn 1) i"
      and dead: "\<not> since_LA I dn obs A v i"
      and wfobs: "wf_obs_seq obs"
  shows "wf_temporal_gc Temporal.Past (since_LB I dn obs A) (since_LA I dn obs A) (insert (v, i) A) B \<alpha> \<beta> proj I obs attrs back_index sats_seqs"
    and "since_cover proj I dn obs (insert (v, i) A) sats_seqs"
proof -
  have nqf: "\<forall>k\<in>{j+1..<m+1}. (proj b, k) \<in> A"
    if jm: "j \<le> m" and nf: "\<not> tp_fails I obs j m" and run: "\<forall>k\<in>{j+1..<m+1}. (proj b, k) \<in> insert (v, i) A" for b j m
  proof (rule ccontr)
    assume "\<not> (\<forall>k\<in>{j+1..<m+1}. (proj b, k) \<in> A)"
    then obtain k where kr: "k \<in> {j+1..<m+1}" and kn: "(proj b, k) \<notin> A" by blast
    have ki: "proj b = v \<and> k = i" using run kr kn by blast
    have op: "pair_open Temporal.Past I obs (set_of (dn 1)) (set_of (dn 2)) (holes (set_of (dn 1)) (insert (v, i) A) v) j m"
      by (rule since_pair_open[OF jm nf]) (use run ki kr nc in auto)
    have "since_LA I dn obs (insert (v, i) A) v i" using since_open_LA[OF op] ki kr by auto
    thus False using dead since_live_insert_alpha(1)[where I=I and obs=obs and v=v and A=A and dn=dn and i=i, OF nc] by simp
  qed
  show "wf_temporal_gc Temporal.Past (since_LB I dn obs A) (since_LA I dn obs A) (insert (v, i) A) B \<alpha> \<beta> proj I obs attrs back_index sats_seqs"
  proof (rule wf_temporal_gc_grow_noqual[OF wf])
    show "A \<subseteq> insert (v, i) A" by blast
    show "B \<subseteq> B" by blast
    show "\<And>b j. (b, j) \<in> B \<Longrightarrow> (b, j) \<notin> B \<Longrightarrow> \<not> since_LB I dn obs A (proj b) j" by blast
    show "\<And>b j m. j \<le> m \<Longrightarrow> \<forall>k\<in>{j+1..<m+1}. (proj b, k) \<in> insert (v, i) A \<Longrightarrow> tp_qualifies I obs j m \<Longrightarrow>
                 \<forall>k\<in>{j+1..<m+1}. (proj b, k) \<in> A"
      using nqf tp_qualifies_not_fails[OF wfobs] by blast
    show "\<And>b j m. (b, j) \<in> B \<Longrightarrow> (b, j) \<notin> B \<Longrightarrow> j \<le> m \<Longrightarrow> \<forall>k\<in>{j+1..<m+1}. (proj b, k) \<in> A \<Longrightarrow>
                 \<not> tp_qualifies I obs j m" by blast
    show "\<And>a. {k. (a, k) \<in> insert (v, i) A \<and> since_LA I dn obs A a k} = {k. (a, k) \<in> A \<and> since_LA I dn obs A a k}"
      using dead by auto
  qed
  show "since_cover proj I dn obs (insert (v, i) A) sats_seqs"
    unfolding since_cover_def since_OP_insert_alpha[where dn=dn and i=i and I=I and obs=obs and v=v and A=A, OF nc]
    by (rule sats_cover_grow_alpha[OF sm[unfolded since_cover_def] wfobs]) (erule since_OP_cand, rule nqf)
qed

lemma since_dead_beta:
  assumes wf: "wf_temporal_gc Temporal.Past (since_LB I dn obs A) LA A B \<alpha> \<beta> proj I obs attrs back_index sats_seqs"
      and nc: "\<not> covered (dn 2) i"
      and dead: "\<not> since_LB I dn obs A (proj v) i"
      and wfobs: "wf_obs_seq obs"
  shows "wf_temporal_gc Temporal.Past (since_LB I dn obs A) LA A (insert (v, i) B) \<alpha> \<beta> proj I obs attrs back_index sats_seqs"
proof (rule wf_temporal_gc_grow_noqual[OF wf])
  show "A \<subseteq> A" by blast
  show "B \<subseteq> insert (v, i) B" by blast
  show "\<And>b j. (b, j) \<in> insert (v, i) B \<Longrightarrow> (b, j) \<notin> B \<Longrightarrow> \<not> since_LB I dn obs A (proj b) j" using dead by blast
  show "\<And>b j m. j \<le> m \<Longrightarrow> \<forall>k\<in>{j+1..<m+1}. (proj b, k) \<in> A \<Longrightarrow> tp_qualifies I obs j m \<Longrightarrow>
                 \<forall>k\<in>{j+1..<m+1}. (proj b, k) \<in> A" by blast
  show "\<not> tp_qualifies I obs j m"
    if bj: "(b, j) \<in> insert (v, i) B" and nb: "(b, j) \<notin> B" and jm: "j \<le> m"
      and run: "\<forall>k\<in>{j+1..<m+1}. (proj b, k) \<in> A" for b j m
  proof
    assume q: "tp_qualifies I obs j m"
    have bv: "b = v" and ji: "j = i" using bj nb by auto
    have op: "pair_open Temporal.Past I obs (set_of (dn 1)) (set_of (dn 2)) (holes (set_of (dn 1)) A (proj v)) j m"
      by (rule since_pair_open[OF jm tp_qualifies_not_fails[OF wfobs q]]) (use run bv ji nc in auto)
    show False using since_open_LB[OF op] dead ji by simp
  qed
  show "\<And>a. {k. (a, k) \<in> A \<and> LA a k} = {k. (a, k) \<in> A \<and> LA a k}" by simp
qed

text \<open>\<^bold>\<open>The obligations of the events, discharged.\<close>  Each says that some verdict is live, and
  each holds because a new pair passes through the event, so it is open.\<close>

lemma run_through_new:
  fixes j m i :: tp
  assumes "\<forall>k\<in>{j+1..<m+1}. (a, k) \<in> insert (v, i) A" and "\<not> (\<forall>k\<in>{j+1..<m+1}. (a, k) \<in> A)"
  shows "a = v \<and> i \<in> {j<..m}"
proof -
  from assms(2) obtain k where kr: "k \<in> {j+1..<m+1}" and kn: "(a, k) \<notin> A" by blast
  have "(a, k) = (v, i)" using assms(1) kr kn by blast
  thus ?thesis using kr by auto
qed

lemma since_open_new_alpha:
  assumes nc: "\<not> covered (dn 1) i"
      and jm: "j \<le> m" and nf: "\<not> tp_fails I obs j m"
      and run': "\<forall>k\<in>{j+1..<m+1}. (a, k) \<in> insert (v, i) A" and nrun: "\<not> (\<forall>k\<in>{j+1..<m+1}. (a, k) \<in> A)"
  shows "a = v \<and> pair_open Temporal.Past I obs (set_of (dn 1)) (set_of (dn 2)) (holes (set_of (dn 1)) A v) j m"
proof -
  have av: "a = v" and ii: "i \<in> {j<..m}" using run_through_new[OF run' nrun] by blast+
  have "pair_open Temporal.Past I obs (set_of (dn 1)) (set_of (dn 2)) (holes (set_of (dn 1)) (insert (v, i) A) v) j m"
    by (rule since_pair_open[OF jm nf]) (use run' av ii nc in auto)
  thus ?thesis using av nc by (simp add: holes_insert_unsettled covered_def)
qed

lemma since_alpha_newlive:
  assumes nc: "\<not> covered (dn 1) i"
  shows "\<And>b tp q. proj b = v \<Longrightarrow> tp \<le> q \<Longrightarrow> \<not> tp_fails I obs tp q \<Longrightarrow>
           (\<forall>k\<in>{tp+1..<q+1}. (proj b,k) \<in> insert (v, i) A) \<Longrightarrow> \<not> (\<forall>k\<in>{tp+1..<q+1}. (proj b,k) \<in> A) \<Longrightarrow>
           \<forall>k. tp < k \<and> k \<le> q \<longrightarrow> since_LA I dn obs A v k"
proof -
  fix b tp q assume pb: "proj b = v" and tq: "tp \<le> q" and nf: "\<not> tp_fails I obs tp q"
    and run': "\<forall>k\<in>{tp+1..<q+1}. (proj b,k) \<in> insert (v, i) A" and nrun: "\<not> (\<forall>k\<in>{tp+1..<q+1}. (proj b,k) \<in> A)"
  have "pair_open Temporal.Past I obs (set_of (dn 1)) (set_of (dn 2)) (holes (set_of (dn 1)) A v) tp q"
    using since_open_new_alpha[where dn=dn, OF nc tq nf run' nrun] by blast
  thus "\<forall>k. tp < k \<and> k \<le> q \<longrightarrow> since_LA I dn obs A v k" by (rule since_open_LA)
qed

lemma since_alpha_newwit:
  assumes nc: "\<not> covered (dn 1) i" and wfobs: "wf_obs_seq obs"
  shows "\<And>b j m. proj b = v \<Longrightarrow> (b, m, j) \<in> SEQ proj (insert (v, i) A) B \<Longrightarrow> tp_qualifies I obs j m \<Longrightarrow>
           (b, m, j) \<notin> SEQ proj A B \<Longrightarrow> since_LB I dn obs A v j"
proof -
  fix b j m assume pb: "proj b = v" and s': "(b, m, j) \<in> SEQ proj (insert (v, i) A) B"
    and q: "tp_qualifies I obs j m" and ns: "(b, m, j) \<notin> SEQ proj A B"
  have jm: "j \<le> m" and run': "\<forall>k\<in>{j+1..<m+1}. (proj b, k) \<in> insert (v, i) A" and bj: "(b, j) \<in> B"
    using s' by (auto simp: SEQ_def)
  have nrun: "\<not> (\<forall>k\<in>{j+1..<m+1}. (proj b, k) \<in> A)" using ns jm bj by (auto simp: SEQ_def)
  have "pair_open Temporal.Past I obs (set_of (dn 1)) (set_of (dn 2)) (holes (set_of (dn 1)) A v) j m"
    using since_open_new_alpha[where dn=dn, OF nc jm tp_qualifies_not_fails[OF wfobs q] run' nrun] by blast
  thus "since_LB I dn obs A v j" by (rule since_open_LB)
qed

lemma since_alpha_dedup:
  assumes nc: "\<not> covered (dn 1) i" and wfobs: "wf_obs_seq obs"
  shows "\<And>b j m a. proj b = v \<Longrightarrow> (b, m, j) \<in> SEQ proj A B \<Longrightarrow> tp_qualifies I obs j m \<Longrightarrow>
           (b, m, a) \<in> SEQ proj (insert (v, i) A) B \<Longrightarrow> tp_qualifies I obs a m \<Longrightarrow>
           (b, m, a) \<notin> SEQ proj A B \<Longrightarrow> since_LB I dn obs A v j"
proof -
  fix b j m a assume pb: "proj b = v" and sj: "(b, m, j) \<in> SEQ proj A B" and qj: "tp_qualifies I obs j m"
    and sa: "(b, m, a) \<in> SEQ proj (insert (v, i) A) B" and qa: "tp_qualifies I obs a m"
    and ns: "(b, m, a) \<notin> SEQ proj A B"
  have am: "a \<le> m" and run': "\<forall>k\<in>{a+1..<m+1}. (proj b, k) \<in> insert (v, i) A" and ba: "(b, a) \<in> B"
    using sa by (auto simp: SEQ_def)
  have nrun: "\<not> (\<forall>k\<in>{a+1..<m+1}. (proj b, k) \<in> A)" using ns am ba by (auto simp: SEQ_def)
  have op: "pair_open Temporal.Past I obs (set_of (dn 1)) (set_of (dn 2)) (holes (set_of (dn 1)) A v) a m"
    using since_open_new_alpha[where dn=dn, OF nc am tp_qualifies_not_fails[OF wfobs qa] run' nrun] by blast
  have jm: "j \<le> m" using sj by (auto simp: SEQ_def)
  show "since_LB I dn obs A v j" by (rule since_dedup_LB[OF op jm tp_qualifies_not_fails[OF wfobs qj]])
qed

lemma since_beta_open:
  assumes nc: "\<not> covered (dn 2) i"
      and iq: "i \<le> q" and nf: "\<not> tp_fails I obs i q" and run: "\<forall>k. i < k \<and> k \<le> q \<longrightarrow> (a, k) \<in> A"
  shows "pair_open Temporal.Past I obs (set_of (dn 1)) (set_of (dn 2)) (holes (set_of (dn 1)) A a) i q"
  by (rule since_pair_open[OF iq nf]) (use run nc in auto)

lemma since_beta_reachc:
  assumes nc: "\<not> covered (dn 2) i"
  shows "\<And>q. i \<le> q \<Longrightarrow> \<not> tp_fails I obs i q \<Longrightarrow> \<forall>k. i < k \<and> k \<le> q \<longrightarrow> (proj v, k) \<in> A \<Longrightarrow>
           \<forall>k. i < k \<and> k \<le> q \<longrightarrow> since_LA I dn obs A (proj v) k"
proof -
  fix q assume iq: "i \<le> q" and nf: "\<not> tp_fails I obs i q" and run: "\<forall>k. i < k \<and> k \<le> q \<longrightarrow> (proj v, k) \<in> A"
  show "\<forall>k. i < k \<and> k \<le> q \<longrightarrow> since_LA I dn obs A (proj v) k"
    by (rule since_open_LA[OF since_beta_open[where dn=dn, OF nc iq nf run]])
qed

lemma since_beta_reach:
  assumes nc: "\<not> covered (dn 2) i" and wfobs: "wf_obs_seq obs"
  shows "\<And>q. i \<le> q \<Longrightarrow> tp_qualifies I obs i q \<Longrightarrow> \<forall>k. i < k \<and> k \<le> q \<longrightarrow> (proj v, k) \<in> A \<Longrightarrow>
           \<forall>k. i < k \<and> k \<le> q \<longrightarrow> since_LA I dn obs A (proj v) k"
proof -
  fix q assume iq: "i \<le> q" and q: "tp_qualifies I obs i q" and run: "\<forall>k. i < k \<and> k \<le> q \<longrightarrow> (proj v, k) \<in> A"
  show "\<forall>k. i < k \<and> k \<le> q \<longrightarrow> since_LA I dn obs A (proj v) k"
    by (rule since_beta_reachc[where dn=dn and proj=proj and v=v, OF nc iq tp_qualifies_not_fails[OF wfobs q] run])
qed

lemma since_beta_dedup:
  assumes nc: "\<not> covered (dn 2) i" and wfobs: "wf_obs_seq obs"
  shows "\<And>j m. (v, m, j) \<in> SEQ proj A B \<Longrightarrow> tp_qualifies I obs j m \<Longrightarrow>
           (v, m, i) \<in> SEQ proj A (insert (v, i) B) \<Longrightarrow> tp_qualifies I obs i m \<Longrightarrow> since_LB I dn obs A (proj v) j"
proof -
  fix j m assume sj: "(v, m, j) \<in> SEQ proj A B" and qj: "tp_qualifies I obs j m"
    and si: "(v, m, i) \<in> SEQ proj A (insert (v, i) B)" and qi: "tp_qualifies I obs i m"
  have im: "i \<le> m" and run: "\<forall>k. i < k \<and> k \<le> m \<longrightarrow> (proj v, k) \<in> A" using si by (auto simp: SEQ_def)
  have op: "pair_open Temporal.Past I obs (set_of (dn 1)) (set_of (dn 2)) (holes (set_of (dn 1)) A (proj v)) i m"
    by (rule since_beta_open[where dn=dn, OF nc im tp_qualifies_not_fails[OF wfobs qi] run])
  have jm: "j \<le> m" using sj by (auto simp: SEQ_def)
  show "since_LB I dn obs A (proj v) j" by (rule since_dedup_LB[OF op jm tp_qualifies_not_fails[OF wfobs qj]])
qed

text \<open>\<^bold>\<open>A timestamp releases no verdict beyond a record's region.\<close>  Such a pair would be
  open, and the cover puts every open pair inside the region.\<close>

lemma since_ts_afroz:
  assumes wf: "wf_temporal_gc Temporal.Past (since_LB I dn obs A) LA A B \<alpha> \<beta> proj I obs attrs back_index sats_seqs"
      and sm: "since_cover proj I dn obs A sats_seqs"
      and pin: "pinned_dn dn obs"
      and wfobs': "wf_obs_seq obs'"
      and nar: "\<And>p. fst (approximate_ts p obs) \<le> fst (approximate_ts p obs')
                    \<and> snd (approximate_ts p obs') \<le> snd (approximate_ts p obs)"
  shows "\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow>
           (\<forall>s\<in>set (active sats). ts_frozen proj I obs obs' A \<beta>_key s)"
proof (intro allI impI ballI)
  fix a inner pseq b sats s
  assume sq: "sats_seqs a = Some (inner, pseq)" and ib: "inner b = Some sats" and s: "s \<in> set (active sats)"
  from wf[unfolded wf_temporal_gc_Past_unfold] have PK: "case sats_seqs a of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner b of
        Some sats \<Rightarrow> b \<in> fst ` B \<and> a = proj b
                    \<and> wf_Sats Temporal.Past (since_LB I dn obs A a) proj I obs A B b sats
      | None \<Rightarrow> True) \<and> a \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> a back_index) = dom inner
        \<and> (set pseq = {i. (a, i) \<in> A \<and> LA a i})
    | None \<Rightarrow> a \<notin> fst ` set back_index \<and> {i. (a, i) \<in> A \<and> LA a i} = {}"
    by blast
  have ab: "a = proj b"
    and wfs: "wf_Sats Temporal.Past (since_LB I dn obs A a) proj I obs A B b sats"
    using PK sq ib by auto
  have ws: "wf_Sat Temporal.Past proj I obs A B b s" using wfs s by (simp add: wf_Sats_Past_def)
  have hseq: "highest_tp s \<le> seq s" using ws by (simp add: wf_Sat_def wf_Sat_pre_Past_unfold)
  have cv: "covers proj A (since_OP I dn obs A a) b (highest_tp s) (seq s)"
    using sm sq ib s unfolding since_cover_def sats_cover_def sats_covered_def by blast
  show "ts_frozen proj I obs obs' A b s"
    unfolding ts_frozen_def
  proof (intro allI impI)
    fix j q
    assume lj: "lowest_tp s \<le> j" and jh: "j \<le> highest_tp s" and sq': "seq s < q"
      and run: "\<forall>k\<in>{j+1..q}. (proj b, k) \<in> A" and q': "tp_qualifies I obs' j q"
    show "tp_qualifies I obs j q"
    proof (rule ccontr)
      assume nq: "\<not> tp_qualifies I obs j q"
      have jq: "j \<le> q" using jh hseq sq' by linarith
      have run': "\<forall>k\<in>{j+1..<q+1}. (proj b, k) \<in> A" using run by auto
      have op: "since_OP I dn obs A a j q"
        unfolding since_OP_def ab by (rule since_pair_open_TS[OF pin wfobs' nar jq q' nq run'])
      have "q \<le> seq s" using cv jh hseq sq' run op unfolding covers_def by fastforce
      thus False using sq' by linarith
    qed
  qed
qed

text \<open>And a parked record has no qualifying verdict, while a verdict that a timestamp newly
  qualifies comes from an open pair, which the cover puts inside its region.\<close>

lemma since_ts_pts:
  assumes sm: "since_cover proj I dn obs A sats_seqs"
      and wf: "wf_temporal_gc Temporal.Past (since_LB I dn obs A) LA A B \<alpha> \<beta> proj I obs attrs back_index sats_seqs"
      and pin: "pinned_dn dn obs"
      and wfobs': "wf_obs_seq obs'"
      and nar: "\<And>p. fst (approximate_ts p obs) \<le> fst (approximate_ts p obs')
                    \<and> snd (approximate_ts p obs') \<le> snd (approximate_ts p obs)"
  shows "\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow>
           parked_ts_bound proj A I obs' \<beta>_key sats"
proof (intro allI impI)
  fix a inner pseq b sats
  assume sq: "sats_seqs a = Some (inner, pseq)" and ib: "inner b = Some sats"
  have ab: "a = proj b"
    using wf[unfolded wf_temporal_gc_Past_unfold] sq ib by (auto dest!: spec[of _ a] spec[of _ b] split: option.splits)
  have sc: "sats_covered proj A (since_OP I dn obs A a) b sats" and pn: "parked_nq proj A I obs b sats"
    using sm sq ib unfolding since_cover_def sats_cover_def by blast+
  show "parked_ts_bound proj A I obs' b sats"
    unfolding parked_ts_bound_def
  proof (intro ballI conjI allI impI)
    fix s assume s: "s \<in> set (parked sats)"
    show bS: "beta_tp s \<le> sequence s" using pn s unfolding parked_nq_def by blast
    fix q assume bq: "beta_tp s \<le> q" and run: "\<forall>k \<in> {beta_tp s + 1 .. q}. (proj b, k) \<in> A"
      and q': "tp_qualifies I obs' (beta_tp s) q"
    have nq: "\<not> tp_qualifies I obs (beta_tp s) q" using pn s bq run unfolding parked_nq_def by blast
    have run': "\<forall>k\<in>{beta_tp s+1..<q+1}. (proj b, k) \<in> A" using run by auto
    have op: "since_OP I dn obs A a (beta_tp s) q"
      unfolding since_OP_def ab by (rule since_pair_open_TS[OF pin wfobs' nar bq q' nq run'])
    have cv: "covers proj A (since_OP I dn obs A a) b (beta_tp s) (sequence s)"
      using sc s unfolding sats_covered_def by blast
    show "q \<le> sequence s" using cv bq run op unfolding covers_def by blast
  qed
qed

lemma since_ts_newts:
  assumes pin: "pinned_dn dn obs" and wfobs': "wf_obs_seq obs'"
      and nar: "\<And>p. fst (approximate_ts p obs) \<le> fst (approximate_ts p obs')
                    \<and> snd (approximate_ts p obs') \<le> snd (approximate_ts p obs)"
  shows "\<And>b j m. (b, m, j) \<in> SEQ proj A B \<Longrightarrow> tp_qualifies I obs' j m \<Longrightarrow>
           \<not> tp_qualifies I obs j m \<Longrightarrow> since_LB I dn obs A (proj b) j"
proof -
  fix b j m assume s: "(b, m, j) \<in> SEQ proj A B" and q': "tp_qualifies I obs' j m" and nq: "\<not> tp_qualifies I obs j m"
  have jm: "j \<le> m" and run: "\<forall>k\<in>{j+1..<m+1}. (proj b, k) \<in> A" using s by (auto simp: SEQ_def)
  show "since_LB I dn obs A (proj b) j"
    by (rule since_open_LB[OF since_pair_open_TS[OF pin wfobs' nar jm q' nq run]])
qed

lemma since_ts_dedup:
  assumes pin: "pinned_dn dn obs" and wfobs': "wf_obs_seq obs'" and wfobs: "wf_obs_seq obs"
      and nar: "\<And>p. fst (approximate_ts p obs) \<le> fst (approximate_ts p obs')
                    \<and> snd (approximate_ts p obs') \<le> snd (approximate_ts p obs)"
  shows "\<And>b j m a. (b, m, j) \<in> SEQ proj A B \<Longrightarrow> tp_qualifies I obs j m \<Longrightarrow>
           (b, m, a) \<in> SEQ proj A B \<Longrightarrow> tp_qualifies I obs' a m \<Longrightarrow>
           \<not> tp_qualifies I obs a m \<Longrightarrow> since_LB I dn obs A (proj b) j"
proof -
  fix b j m a assume sj: "(b, m, j) \<in> SEQ proj A B" and qj: "tp_qualifies I obs j m"
    and sa: "(b, m, a) \<in> SEQ proj A B" and qa': "tp_qualifies I obs' a m" and nqa: "\<not> tp_qualifies I obs a m"
  have am: "a \<le> m" and run: "\<forall>k\<in>{a+1..<m+1}. (proj b, k) \<in> A" using sa by (auto simp: SEQ_def)
  have op: "pair_open Temporal.Past I obs (set_of (dn 1)) (set_of (dn 2)) (holes (set_of (dn 1)) A (proj b)) a m"
    by (rule since_pair_open_TS[OF pin wfobs' nar am qa' nqa run])
  have jm: "j \<le> m" using sj by (auto simp: SEQ_def)
  show "since_LB I dn obs A (proj b) j" by (rule since_dedup_LB[OF op jm tp_qualifies_not_fails[OF wfobs qj]])
qed

section \<open>The operator\<close>

text \<open>The state is the prefix operator's, with the watermark map replaced by the completed-set
  map: the projection \<open>proj\<close> from beta-tuples to alpha-keys, the interval, the observation
  sequence, the attribute lists, the back-index from alpha-keys to the beta-tuples that mention
  them, and the satisfaction mapping itself.\<close>

primcorec since_op ::
  "(2 \<Rightarrow> tpset) \<Rightarrow> ('a list \<Rightarrow> 'a list) \<Rightarrow> \<I> \<Rightarrow> obs_seq \<Rightarrow> (2 \<Rightarrow> nat list) \<Rightarrow>
   ('a list \<times> 'a list list) list \<Rightarrow> 'a \<alpha>_\<beta>_mapping \<Rightarrow> 'a binary_op" where
  "since_op dn proj I obs attrs back_index sats = Op (\<lambda>ev. case ev of
     Val k i v \<Rightarrow>
       (if k = 1
        then (if op_LA I dn obs sats v i
              then (let bi = back_index_add_\<alpha> v back_index;
                        (sats', out) = insert_alpha Temporal.Past v i obs I bi sats
                    in (List.maps (\<lambda>(w, is). map (\<lambda>j. oVal j
                            (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)) is) out,
                        since_op dn proj I obs attrs bi sats'))
              else ([], since_op dn proj I obs attrs back_index sats))
        else (if op_LB I dn obs sats (proj v) i
              then (let ak = proj v;
                        bi = back_index_add_\<beta> ak v back_index;
                        (sats', out) = insert_beta Temporal.Past ak v i I obs sats
                    in (map (\<lambda>j. oVal j
                            (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) out,
                        since_op dn proj I obs attrs bi sats'))
              else ([], since_op dn proj I obs attrs back_index sats)))
   | TS i t \<Rightarrow>
       (let obs' = insert_into_obsseq i t obs;
            (sats', out) = insert_time Temporal.Past i obs' I back_index sats;
            (bi', sats'') = clean_up_temporal (op_LB I dn obs' sats') (op_LA I dn obs' sats') back_index sats'
        in (List.maps (\<lambda>(w, is). map (\<lambda>j. oVal j
                (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)) is) out
              @ settle (newly_since dn obs dn obs' I),
            since_op dn proj I obs' attrs bi' sats''))
   | Stl k c \<Rightarrow>
       (let dn' = dn(k := tps_insert c (dn k));
            (bi', sats') = clean_up_temporal (op_LB I dn' obs sats) (op_LA I dn' obs sats) back_index sats
        in (settle (newly_since dn obs dn' obs I),
            since_op dn' proj I obs attrs bi' sats')))"

section \<open>Step equations\<close>

text \<open>Named so that later proofs never unfold the \<open>primcorec\<close> body.  \<^bold>\<open>Two
  branches emit a completion claim, and exactly two.\<close>  A \<^const>\<open>Stl\<close> grows one
  channel's completed set and so DISCHARGES window obligations; a \<^const>\<open>TS\<close> narrows the
  admissible boxes and so RETIRES live candidates.  A \<^const>\<open>Val\<close> touches neither
  \<open>dn\<close> nor \<open>obs\<close> -- it is threaded through both recursive calls unchanged -- so
  \<^const>\<open>since_ok\<close> is literally the same function before and after, and the branch
  announces nothing.  The split is forced by the state threading, not chosen.

  On the timestamp the verdicts come FIRST and the claim last.  That order is load-bearing: one
  timestamp can simultaneously release a verdict at a time-point (by making a pair
  \<^const>\<open>tp_qualifies\<close>) and complete it (by making a competing candidate
  \<^const>\<open>tp_fails\<close>), and \<^const>\<open>valid_outputs\<close> threads the announced set
  through the batch, so a claim in front of its own verdict would be illegal.

  The two branches that move \<open>dn\<close> or \<open>obs\<close> are the ones that can kill stored verdicts, and they
  collect after the step.  A \<^const>\<open>Val\<close> kills nothing; it stores the arriving verdict only if
  it is live.\<close>

lemma since_op_Stl:
  "step (since_op dn proj I obs attrs back_index sats) (Stl k c) =
     (settle (newly_since dn obs (dn(k := tps_insert c (dn k))) obs I),
      let dn' = dn(k := tps_insert c (dn k));
          (bi', sats') = clean_up_temporal (op_LB I dn' obs sats) (op_LA I dn' obs sats) back_index sats
      in since_op dn' proj I obs attrs bi' sats')"
  by (simp add: Let_def split_beta)

lemma since_op_TS:
  "step (since_op dn proj I obs attrs back_index sats) (TS i t) =
     (let obs' = insert_into_obsseq i t obs;
          (sats', out) = insert_time Temporal.Past i obs' I back_index sats;
          (bi', sats'') = clean_up_temporal (op_LB I dn obs' sats') (op_LA I dn obs' sats') back_index sats'
      in (List.maps (\<lambda>(w, is). map (\<lambda>j. oVal j
              (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)) is) out
            @ settle (newly_since dn obs dn obs' I),
          since_op dn proj I obs' attrs bi' sats''))"
  by (simp add: Let_def split_beta)

section \<open>The invariant\<close>

text \<open>\<^bold>\<open>The shared invariant at the closed-pair liveness.\<close>
  \<^const>\<open>wf_temporal_gc\<close> (TemporalCommon.thy) is parametric in the two liveness predicates and
  takes no channel map at all.  Instantiating it with \<^const>\<open>since_LB\<close> and \<^const>\<open>since_LA\<close>
  says that the state is exactly the live part of the children's verdicts, live in the sense of
  the completed sets of the two children.

  On top of it sit the range-specific conjuncts: the two channel couplings that tie the completed
  sets to the children's specifications, and the observation-sequence coupling.\<close>

definition wf_since ::
  "(Formula.name \<times> event_data list) rtrace \<Rightarrow> tra \<Rightarrow> tra \<Rightarrow> (2 \<Rightarrow> tpset) \<Rightarrow>
   (event_data list \<Rightarrow> event_data list) \<Rightarrow> \<I> \<Rightarrow> obs_seq \<Rightarrow> (2 \<Rightarrow> nat list) \<Rightarrow>
   (event_data list \<times> event_data list list) list \<Rightarrow> event_data \<alpha>_\<beta>_mapping \<Rightarrow> bool" where
  "wf_since \<pi> \<alpha> \<beta> dn proj I obs attrs back_index sats \<longleftrightarrow>
     wf_temporal_gc Temporal.Past (since_LB I dn obs (oooverdicts \<pi> \<alpha>)) (since_LA I dn obs (oooverdicts \<pi> \<alpha>))
                (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>) \<alpha> \<beta>
                proj I obs attrs back_index sats \<and>
     wf_temporal_shape \<pi> \<alpha> \<beta> dn obs \<and>
     since_cover proj I dn obs (oooverdicts \<pi> \<alpha>) sats"

lemma wf_sinceD_core:
  "wf_since \<pi> \<alpha> \<beta> dn proj I obs attrs back_index sats \<Longrightarrow>
   wf_temporal_gc Temporal.Past (since_LB I dn obs (oooverdicts \<pi> \<alpha>)) (since_LA I dn obs (oooverdicts \<pi> \<alpha>))
              (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>) \<alpha> \<beta>
              proj I obs attrs back_index sats"
  unfolding wf_since_def by simp

lemma wf_sinceD_shape:
  "wf_since \<pi> \<alpha> \<beta> dn proj I obs attrs back_index sats \<Longrightarrow>
     wf_temporal_shape \<pi> \<alpha> \<beta> dn obs"
  unfolding wf_since_def by blast

text \<open>\<^bold>\<open>The cover conjunct.\<close>  Every open pair from a record's witnesses ends inside the record's
  region, and a parked witness has no qualifying verdict yet.  It has to live here: \<open>wf_state\<close>
  carries \<^const>\<open>wf_since\<close> as a SINGLE hypothesis, so anything the step obligation consumes must
  be derivable from it.\<close>

lemma wf_sinceD_sats:
  "wf_since \<pi> \<alpha> \<beta> dn proj I obs attrs back_index sats \<Longrightarrow>
     since_cover proj I dn obs (oooverdicts \<pi> \<alpha>) sats"
  unfolding wf_since_def by simp

subsection \<open>The record conditions as the paper states them\<close>

text \<open>\<^bold>\<open>The order of a record's fields is implied.\<close>  A record's output ends are the first and
  last qualifying verdicts of its lowest and highest witness within its region, so they lie between
  the witnesses and the run end; and its first verdict is one of its verdicts.\<close>

lemma wf_Sat_Past_short_iff:
  assumes wfobs: "wf_obs_seq obs"
  shows "(wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s \<and> sat_endpoints_ok Temporal.Past I obs s \<and>
          (\<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>))
     \<longleftrightarrow> (lowest_tp s \<le> highest_tp s \<and> (v, lowest_tp s) \<in> ooov\<beta> \<and> (v, highest_tp s) \<in> ooov\<beta> \<and>
          (\<forall>i\<in>{highest_tp s + 1 .. seq s}. (proj v, i) \<in> ooov\<alpha>) \<and>
          {lowest_out s .. highest_out s} =
            {i. \<exists>j. (v, i, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s \<and> tp_qualifies I obs j i} \<and>
          region_subsumes proj I obs ooov\<alpha> v s \<and> sat_endpoints_ok Temporal.Past I obs s \<and>
          (\<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>))"
    (is "?L \<longleftrightarrow> ?R")
proof
  assume ?L thus ?R by (simp add: wf_Sat_Past_unfold)
next
  assume r: ?R
  have lh: "lowest_tp s \<le> highest_tp s" and bl: "(v, lowest_tp s) \<in> ooov\<beta>"
    and out: "{lowest_out s .. highest_out s} =
            {i. \<exists>j. (v, i, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s \<and> tp_qualifies I obs j i}"
    and eok: "sat_endpoints_ok Temporal.Past I obs s"
    and G: "\<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>"
    using r by blast+
  from eok obtain b1 a2 where
    q1: "qual_band I obs (lowest_tp s) (Ranges.Range (lowest_tp s) (seq s)) = Ranges.Range (lowest_out s) b1"
    and q2: "qual_band I obs (highest_tp s) (Ranges.Range (lowest_tp s) (seq s)) = Ranges.Range a2 (highest_out s)"
    unfolding sat_endpoints_ok_Past_def by blast
  have l1: "lowest_tp s \<le> lowest_out s" using qual_band_bounds(1)[OF q1] .
  have u1: "b1 \<le> seq s" using qual_band_bounds(3)[OF q1] .
  have lo1: "lowest_out s \<le> b1" using qual_band_le[OF q1] .
  have h2: "highest_tp s \<le> a2" using qual_band_bounds(1)[OF q2] .
  have lo2: "a2 \<le> highest_out s" using qual_band_le[OF q2] .
  have u2: "highest_out s \<le> seq s" using qual_band_bounds(3)[OF q2] .
  have "in_range (lowest_out s) (qual_band I obs (lowest_tp s) (Ranges.Range (lowest_tp s) (seq s)))"
    unfolding q1 using lo1 by (simp add: in_range_def)
  hence tq: "tp_qualifies I obs (lowest_tp s) (lowest_out s)"
    using qual_band_in_range[OF wfobs] by blast
  have "(v, lowest_out s, lowest_tp s) \<in> SEQ proj ooov\<alpha> ooov\<beta>"
    using l1 bl G by (auto simp: SEQ_def)
  hence "lowest_out s \<in> {lowest_out s .. highest_out s}" using out tq lh by blast
  hence "lowest_out s \<le> highest_out s" by simp
  thus ?L using r l1 u1 lo1 h2 lo2 u2 by (auto simp: wf_Sat_Past_unfold)
qed

text \<open>\<^bold>\<open>A record's output ends are witnessed by its own ends.\<close>  The output ends need not be
  computed: the first output is reached from the lowest witness and the last from the highest,
  and the outputs lie in the record's region.  Being the first and the last qualifying verdict
  (\<^const>\<open>sat_endpoints_ok\<close>) then follows from the record covering every verdict its witnesses
  reach (\<^const>\<open>region_subsumes\<close>).\<close>

definition reaches_past ::
  "('a list \<Rightarrow> 'a list) \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> \<I> \<Rightarrow> obs_seq \<Rightarrow> 'a list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "reaches_past proj A I obs v j i \<longleftrightarrow>
     j \<le> i \<and> (\<forall>k\<in>{j + 1 .. i}. (proj v, k) \<in> A) \<and> tp_qualifies I obs j i"

lemma wf_Sat_Past_paper_iff:
  assumes wfobs: "wf_obs_seq obs"
  shows "(wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s \<and> sat_endpoints_ok Temporal.Past I obs s \<and>
          (\<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>))
     \<longleftrightarrow> (lowest_tp s \<le> highest_tp s \<and> (v, lowest_tp s) \<in> ooov\<beta> \<and> (v, highest_tp s) \<in> ooov\<beta> \<and>
          (\<forall>i\<in>{highest_tp s + 1 .. seq s}. (proj v, i) \<in> ooov\<alpha>) \<and>
          {lowest_out s .. highest_out s} \<subseteq> {lowest_tp s .. seq s} \<and>
          reaches_past proj ooov\<alpha> I obs v (lowest_tp s) (lowest_out s) \<and>
          reaches_past proj ooov\<alpha> I obs v (highest_tp s) (highest_out s) \<and>
          {lowest_out s .. highest_out s} =
            {i. \<exists>j. (v, i, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s \<and> tp_qualifies I obs j i} \<and>
          region_subsumes proj I obs ooov\<alpha> v s)"
    (is "?L \<longleftrightarrow> ?R")
proof
  assume l: ?L
  hence r: "lowest_tp s \<le> highest_tp s \<and> (v, lowest_tp s) \<in> ooov\<beta> \<and> (v, highest_tp s) \<in> ooov\<beta> \<and>
          (\<forall>i\<in>{highest_tp s + 1 .. seq s}. (proj v, i) \<in> ooov\<alpha>) \<and>
          {lowest_out s .. highest_out s} =
            {i. \<exists>j. (v, i, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s \<and> tp_qualifies I obs j i} \<and>
          region_subsumes proj I obs ooov\<alpha> v s \<and> sat_endpoints_ok Temporal.Past I obs s \<and>
          (\<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>)"
    using wf_Sat_Past_short_iff[OF wfobs] by blast
  have ord: "lowest_tp s \<le> lowest_out s" "highest_tp s \<le> highest_out s" "highest_out s \<le> seq s"
    using l by (auto simp: wf_Sat_Past_unfold)
  from r obtain b1 a2 where
    q1: "qual_band I obs (lowest_tp s) (Ranges.Range (lowest_tp s) (seq s)) = Ranges.Range (lowest_out s) b1"
    and q2: "qual_band I obs (highest_tp s) (Ranges.Range (lowest_tp s) (seq s)) = Ranges.Range a2 (highest_out s)"
    unfolding sat_endpoints_ok_Past_def by blast
  have "in_range (lowest_out s) (qual_band I obs (lowest_tp s) (Ranges.Range (lowest_tp s) (seq s)))"
    unfolding q1 using qual_band_le[OF q1] by (simp add: in_range_def)
  hence t1: "tp_qualifies I obs (lowest_tp s) (lowest_out s)"
    using qual_band_in_range[OF wfobs] by blast
  have "in_range (highest_out s) (qual_band I obs (highest_tp s) (Ranges.Range (lowest_tp s) (seq s)))"
    unfolding q2 using qual_band_le[OF q2] by (simp add: in_range_def)
  hence t2: "tp_qualifies I obs (highest_tp s) (highest_out s)"
    using qual_band_in_range[OF wfobs] by blast
  have sub: "{lowest_out s .. highest_out s} \<subseteq> {lowest_tp s .. seq s}" using ord by auto
  have r1: "reaches_past proj ooov\<alpha> I obs v (lowest_tp s) (lowest_out s)"
    using r ord t1 by (simp add: reaches_past_def)
  have r2: "reaches_past proj ooov\<alpha> I obs v (highest_tp s) (highest_out s)"
    using r ord t2 by (auto simp: reaches_past_def)
  show ?R using r sub r1 r2 by blast
next
  assume r: ?R
  have lh: "lowest_tp s \<le> highest_tp s" and bl: "(v, lowest_tp s) \<in> ooov\<beta>"
    and run: "\<forall>i\<in>{highest_tp s + 1 .. seq s}. (proj v, i) \<in> ooov\<alpha>"
    and sub: "{lowest_out s .. highest_out s} \<subseteq> {lowest_tp s .. seq s}"
    and rl: "reaches_past proj ooov\<alpha> I obs v (lowest_tp s) (lowest_out s)"
    and rh: "reaches_past proj ooov\<alpha> I obs v (highest_tp s) (highest_out s)"
    and out: "{lowest_out s .. highest_out s} =
            {i. \<exists>j. (v, i, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s \<and> tp_qualifies I obs j i}"
    and reg: "region_subsumes proj I obs ooov\<alpha> v s"
    using r by blast+
  have G: "\<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>"
    and l1: "lowest_tp s \<le> lowest_out s" and t1: "tp_qualifies I obs (lowest_tp s) (lowest_out s)"
    using rl by (auto simp: reaches_past_def)
  have h2: "highest_tp s \<le> highest_out s" and t2: "tp_qualifies I obs (highest_tp s) (highest_out s)"
    using rh by (auto simp: reaches_past_def)
  have "(v, lowest_out s, lowest_tp s) \<in> SEQ proj ooov\<alpha> ooov\<beta>"
    using l1 bl G by (auto simp: SEQ_def)
  hence lo_in: "lowest_out s \<in> {lowest_out s .. highest_out s}" using out t1 lh by blast
  hence u2: "highest_out s \<le> seq s" using sub by auto
  have u1: "lowest_out s \<le> seq s" using lo_in u2 by simp
  have regD: "lowest_out s \<le> i \<and> i \<le> highest_out s"
    if "lowest_tp s \<le> tp" "tp \<le> highest_tp s" "tp \<le> i" "tp_qualifies I obs tp i"
       "\<forall>k\<in>{tp + 1 .. i}. (proj v, k) \<in> ooov\<alpha>" for tp i
    using reg that unfolding region_subsumes_def by (metis atLeastLessThanSuc_atLeastAtMost Suc_eq_plus1)
  let ?Q1 = "{i \<in> {lowest_tp s..seq s}. tp_qualifies I obs (lowest_tp s) i}"
  let ?Q2 = "{i \<in> {highest_tp s..seq s}. tp_qualifies I obs (highest_tp s) i}"
  have f1: "finite ?Q1" and f2: "finite ?Q2" by simp_all
  have i1: "lowest_out s \<in> ?Q1" using l1 t1 u1 by auto
  have i2: "highest_out s \<in> ?Q2" using h2 t2 u2 by auto
  have m1: "Min ?Q1 = lowest_out s"
  proof (rule antisym)
    show "Min ?Q1 \<le> lowest_out s" by (rule Min_le[OF f1 i1])
    have "Min ?Q1 \<in> ?Q1" using Min_in[OF f1] i1 by blast
    hence a: "lowest_tp s \<le> Min ?Q1" "tp_qualifies I obs (lowest_tp s) (Min ?Q1)" by auto
    have "\<forall>k\<in>{lowest_tp s + 1 .. Min ?Q1}. (proj v, k) \<in> ooov\<alpha>"
      using G Min_le[OF f1 i1] by auto
    thus "lowest_out s \<le> Min ?Q1" using regD[OF order_refl lh a] by blast
  qed
  have m2: "Max ?Q2 = highest_out s"
  proof (rule antisym)
    show "highest_out s \<le> Max ?Q2" by (rule Max_ge[OF f2 i2])
    have "Max ?Q2 \<in> ?Q2" using Max_in[OF f2] i2 by blast
    hence a: "highest_tp s \<le> Max ?Q2" "Max ?Q2 \<le> seq s" "tp_qualifies I obs (highest_tp s) (Max ?Q2)" by auto
    have "\<forall>k\<in>{highest_tp s + 1 .. Max ?Q2}. (proj v, k) \<in> ooov\<alpha>"
      using run a(2) by auto
    thus "Max ?Q2 \<le> highest_out s" using regD[OF lh order_refl a(1) a(3)] by blast
  qed
  have e1: "qual_band I obs (lowest_tp s) (Ranges.Range (lowest_tp s) (seq s)) = Ranges.Range (Min ?Q1) (Max ?Q1)"
    using i1 by (auto simp: qual_band_def Let_def)
  have e2: "qual_band I obs (highest_tp s) (Ranges.Range (lowest_tp s) (seq s)) = Ranges.Range (Min ?Q2) (Max ?Q2)"
    using i2 lh by (auto simp: qual_band_def Let_def max_absorb2)
  have eok: "sat_endpoints_ok Temporal.Past I obs s"
    unfolding sat_endpoints_ok_Past_def e1 e2 m1 m2 by blast
  show ?L using wf_Sat_Past_short_iff[OF wfobs] r eok G u2 by blast
qed

text \<open>\<^bold>\<open>The parked records are the kept witnesses without a verdict.\<close>\<close>

lemma parked_records_iff:
  "((\<forall>s\<in>set (parked sats). (v, beta_tp s) \<in> ooov\<beta>) \<and> (\<forall>s\<in>set (parked sats). L (beta_tp s)) \<and>
    (\<forall>i j. (v, i, j) \<in> SEQ proj ooov\<alpha> (live_verdicts L ooov\<beta>) \<longrightarrow>
      (if \<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> (live_verdicts L ooov\<beta>) \<and> tp_qualifies I obs j i'
       then \<exists>s \<in> set (active sats). j \<in> {lowest_tp s..highest_tp s}
       else \<exists>s \<in> set (parked sats). beta_tp s = j)) \<and>
    parked_nq proj ooov\<alpha> I obs v sats)
   \<longleftrightarrow> (beta_tp ` set (parked sats) =
        {j. (v, j) \<in> ooov\<beta> \<and> L j \<and> \<not> (\<exists>i. j \<le> i \<and> (\<forall>k\<in>{j+1..i}. (proj v, k) \<in> ooov\<alpha>) \<and> tp_qualifies I obs j i)} \<and>
      {j. (v, j) \<in> ooov\<beta> \<and> L j \<and> (\<exists>i. j \<le> i \<and> (\<forall>k\<in>{j+1..i}. (proj v, k) \<in> ooov\<alpha>) \<and> tp_qualifies I obs j i)}
        \<subseteq> (\<Union>s\<in>set (active sats). {lowest_tp s..highest_tp s}) \<and>
      (\<forall>s\<in>set (parked sats). beta_tp s \<le> sequence s))"
proof -
  have seq: "((v, i, j) \<in> SEQ proj ooov\<alpha> (live_verdicts L ooov\<beta>)) \<longleftrightarrow>
      (j \<le> i \<and> (v, j) \<in> ooov\<beta> \<and> L j \<and> (\<forall>k\<in>{j+1..i}. (proj v, k) \<in> ooov\<alpha>))" for i j
    by (auto simp: SEQ_def live_verdicts_def)
  let ?R = "\<lambda>j. \<exists>i. j \<le> i \<and> (\<forall>k\<in>{j+1..i}. (proj v, k) \<in> ooov\<alpha>) \<and> tp_qualifies I obs j i"
  have cond: "(\<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> (live_verdicts L ooov\<beta>) \<and> tp_qualifies I obs j i')
              \<longleftrightarrow> (v, j) \<in> ooov\<beta> \<and> L j \<and> ?R j" for j
    unfolding seq by blast
  have jj: "(v, j, j) \<in> SEQ proj ooov\<alpha> (live_verdicts L ooov\<beta>) \<longleftrightarrow> (v, j) \<in> ooov\<beta> \<and> L j" for j
    unfolding seq by simp
  show ?thesis
  proof
    assume l: "(\<forall>s\<in>set (parked sats). (v, beta_tp s) \<in> ooov\<beta>) \<and> (\<forall>s\<in>set (parked sats). L (beta_tp s)) \<and>
      (\<forall>i j. (v, i, j) \<in> SEQ proj ooov\<alpha> (live_verdicts L ooov\<beta>) \<longrightarrow>
        (if \<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> (live_verdicts L ooov\<beta>) \<and> tp_qualifies I obs j i'
         then \<exists>s \<in> set (active sats). j \<in> {lowest_tp s..highest_tp s}
         else \<exists>s \<in> set (parked sats). beta_tp s = j)) \<and>
      parked_nq proj ooov\<alpha> I obs v sats"
    hence pb: "\<forall>s\<in>set (parked sats). (v, beta_tp s) \<in> ooov\<beta>" and pl: "\<forall>s\<in>set (parked sats). L (beta_tp s)"
      and cl: "\<forall>i j. (v, i, j) \<in> SEQ proj ooov\<alpha> (live_verdicts L ooov\<beta>) \<longrightarrow>
        (if \<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> (live_verdicts L ooov\<beta>) \<and> tp_qualifies I obs j i'
         then \<exists>s \<in> set (active sats). j \<in> {lowest_tp s..highest_tp s}
         else \<exists>s \<in> set (parked sats). beta_tp s = j)"
      and pn: "parked_nq proj ooov\<alpha> I obs v sats" by blast+
    have cl': "(v, j) \<in> ooov\<beta> \<Longrightarrow> L j \<Longrightarrow>
        (if (v, j) \<in> ooov\<beta> \<and> L j \<and> ?R j then \<exists>s \<in> set (active sats). j \<in> {lowest_tp s..highest_tp s}
         else \<exists>s \<in> set (parked sats). beta_tp s = j)" for j
      using cl[rule_format, of j j] jj[of j] cond[of j] by simp
    have e1: "beta_tp ` set (parked sats) = {j. (v, j) \<in> ooov\<beta> \<and> L j \<and> \<not> ?R j}"
    proof
      show "beta_tp ` set (parked sats) \<subseteq> {j. (v, j) \<in> ooov\<beta> \<and> L j \<and> \<not> ?R j}"
        using pb pl pn unfolding parked_nq_def by blast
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
    have e3: "\<forall>s\<in>set (parked sats). beta_tp s \<le> sequence s" using pn unfolding parked_nq_def by blast
    show "beta_tp ` set (parked sats) = {j. (v, j) \<in> ooov\<beta> \<and> L j \<and> \<not> ?R j} \<and>
          {j. (v, j) \<in> ooov\<beta> \<and> L j \<and> ?R j} \<subseteq> (\<Union>s\<in>set (active sats). {lowest_tp s..highest_tp s}) \<and>
          (\<forall>s\<in>set (parked sats). beta_tp s \<le> sequence s)"
      using e1 e2 e3 by blast
  next
    assume r: "beta_tp ` set (parked sats) = {j. (v, j) \<in> ooov\<beta> \<and> L j \<and> \<not> ?R j} \<and>
          {j. (v, j) \<in> ooov\<beta> \<and> L j \<and> ?R j} \<subseteq> (\<Union>s\<in>set (active sats). {lowest_tp s..highest_tp s}) \<and>
          (\<forall>s\<in>set (parked sats). beta_tp s \<le> sequence s)"
    hence e1: "beta_tp ` set (parked sats) = {j. (v, j) \<in> ooov\<beta> \<and> L j \<and> \<not> ?R j}"
      and e2: "{j. (v, j) \<in> ooov\<beta> \<and> L j \<and> ?R j} \<subseteq> (\<Union>s\<in>set (active sats). {lowest_tp s..highest_tp s})"
      and e3: "\<forall>s\<in>set (parked sats). beta_tp s \<le> sequence s" by blast+
    have pk: "s \<in> set (parked sats) \<Longrightarrow> (v, beta_tp s) \<in> ooov\<beta> \<and> L (beta_tp s) \<and> \<not> ?R (beta_tp s)" for s
      using e1 by blast
    have pn: "parked_nq proj ooov\<alpha> I obs v sats"
      unfolding parked_nq_def using pk e3 by blast
    have cl: "\<forall>i j. (v, i, j) \<in> SEQ proj ooov\<alpha> (live_verdicts L ooov\<beta>) \<longrightarrow>
        (if \<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> (live_verdicts L ooov\<beta>) \<and> tp_qualifies I obs j i'
         then \<exists>s \<in> set (active sats). j \<in> {lowest_tp s..highest_tp s}
         else \<exists>s \<in> set (parked sats). beta_tp s = j)"
    proof (intro allI impI)
      fix i j assume "(v, i, j) \<in> SEQ proj ooov\<alpha> (live_verdicts L ooov\<beta>)"
      hence bj: "(v, j) \<in> ooov\<beta>" and lj: "L j" unfolding seq by blast+
      show "if \<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> (live_verdicts L ooov\<beta>) \<and> tp_qualifies I obs j i'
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
      (\<forall>i j. (v, i, j) \<in> SEQ proj ooov\<alpha> (live_verdicts L ooov\<beta>) \<longrightarrow>
        (if \<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> (live_verdicts L ooov\<beta>) \<and> tp_qualifies I obs j i'
         then \<exists>s \<in> set (active sats). j \<in> {lowest_tp s..highest_tp s}
         else \<exists>s \<in> set (parked sats). beta_tp s = j)) \<and>
      parked_nq proj ooov\<alpha> I obs v sats"
      using pk cl pn by blast
  qed
qed

section \<open>The spec bridge: the abstract SINCE set IS the range specification\<close>

text \<open>\<open>SINCE\<close> (Since.thy) is the ABSTRACT set the operator's batch theorem speaks in: it
  is phrased on two verdict sets, an interval, an \<open>obs_seq\<close> and the attribute lists, and it
  tests the window with \<^const>\<open>tp_qualifies\<close>, i.e. on \<^const>\<open>approximate_ts\<close>
  BOUNDS.  \<^const>\<open>ooomon\<close> tests it with the \<^const>\<open>lower\<close>/\<^const>\<open>upper\<close>
  bounds of the trace.  \<open>tp_qualifies_window\<close> (PrevNext) is exactly that conversion,
  and it is stated for ARBITRARY time-points, so it applies to a window pair \<open>j \<le> i\<close>
  and not only to the neighbour pairs Prev/Next use it for.

  The statement is the range twin of \<open>oooverdicts_Since_SINCE\<close> and takes the same three
  side conditions: the observation sequence must reflect the trace (here
  \<^const>\<open>obs_reflects\<close> rather than \<open>obs_reflects_trace\<close>, which is the same
  predicate with the two \<^const>\<open>Literal\<close> clauses read off \<^const>\<open>r\<tau>\<close>), the
  free variables of \<open>\<alpha>\<close> must be covered by those of \<open>\<beta>\<close> -- a
  \<open>wf_tra\<close> consequence, needed because a \<^const>\<open>Since\<close> verdict is stored as a
  \<open>\<beta>\<close>-shaped tuple and read back at \<open>\<alpha>\<close> arity -- and the two attribute
  lists must be the children's variable lists.\<close>

lemma oooverdicts_Since_qualifies:
  assumes refl: "obs_reflects \<pi> obs"
      and fv: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>"
  shows "oooverdicts \<pi> (Since \<alpha> I \<beta>)
       = (\<lambda>(v, i). (perm_tuple (fv_tra \<beta>) (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) v, i)) `
         {(v, i). \<exists>j\<le>i. (v, j) \<in> oooverdicts \<pi> \<beta>
            \<and> (\<forall>k\<in>{j+1..<i+1}. (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<in> oooverdicts \<pi> \<alpha>)
            \<and> tp_qualifies I obs j i}"
proof -
  have setsu: "set (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) = set (fv_tra \<beta>)"
    using fv by (auto simp: sane_union_def)
  have set\<alpha>\<beta>: "set (fv_tra \<alpha>) \<subseteq> set (fv_tra \<beta>)" using fv by simp
  have subsu: "set (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) \<subseteq> set (fv_tra \<beta>)" using setsu by simp
  have fvS: "fv_tra (Since \<alpha> I \<beta>) = sane_union (fv_tra \<alpha>) (fv_tra \<beta>)" by (simp add: fv_tra_def)
  show ?thesis
  proof (intro equalityI subsetI)
    fix x assume "x \<in> oooverdicts \<pi> (Since \<alpha> I \<beta>)"
    then obtain w i where xeq: "x = (map (nth w) (fv_tra (Since \<alpha> I \<beta>)), i)"
      and ooomon: "ooomon \<pi> w i (Since \<alpha> I \<beta>)"
      unfolding oooverdicts_def by blast
    from ooomon obtain j where ji: "j \<le> i"
      and win: "all_gaps \<pi> i j (\<lambda>d. mem d I)"
      and mon\<beta>: "ooomon \<pi> w j \<beta>" and chain: "\<forall>k \<in> {j <.. i}. ooomon \<pi> w k \<alpha>" by auto
    define v where "v = map (nth w) (fv_tra \<beta>)"
    have v\<beta>: "(v, j) \<in> oooverdicts \<pi> \<beta>" unfolding oooverdicts_def v_def using mon\<beta> by blast
    have permv: "perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v = map (nth w) (fv_tra \<alpha>)"
      unfolding v_def by (rule perm_tuple_restrict[OF set\<alpha>\<beta>])
    have chain': "\<forall>k\<in>{j+1..<i+1}. (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<in> oooverdicts \<pi> \<alpha>"
    proof (intro ballI)
      fix k assume "k \<in> {j+1..<i+1}"
      hence "ooomon \<pi> w k \<alpha>" using chain by auto
      thus "(perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<in> oooverdicts \<pi> \<alpha>"
        unfolding permv oooverdicts_def by blast
    qed
    have q: "tp_qualifies I obs j i" using tp_qualifies_window[OF refl] win by blast
    have permu: "perm_tuple (fv_tra \<beta>) (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) v
               = map (nth w) (fv_tra (Since \<alpha> I \<beta>))"
      unfolding v_def fvS by (rule perm_tuple_restrict[OF subsu])
    show "x \<in> (\<lambda>(v, i). (perm_tuple (fv_tra \<beta>) (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) v, i)) `
         {(v, i). \<exists>j\<le>i. (v, j) \<in> oooverdicts \<pi> \<beta>
            \<and> (\<forall>k\<in>{j+1..<i+1}. (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<in> oooverdicts \<pi> \<alpha>)
            \<and> tp_qualifies I obs j i}"
      unfolding xeq using ji v\<beta> chain' q permu by (auto intro!: image_eqI[of _ _ "(v, i)"])
  next
    fix x assume "x \<in> (\<lambda>(v, i). (perm_tuple (fv_tra \<beta>) (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) v, i)) `
         {(v, i). \<exists>j\<le>i. (v, j) \<in> oooverdicts \<pi> \<beta>
            \<and> (\<forall>k\<in>{j+1..<i+1}. (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<in> oooverdicts \<pi> \<alpha>)
            \<and> tp_qualifies I obs j i}"
    then obtain v i j where xeq: "x = (perm_tuple (fv_tra \<beta>) (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) v, i)"
      and ji: "j \<le> i" and v\<beta>: "(v, j) \<in> oooverdicts \<pi> \<beta>"
      and chain: "\<forall>k\<in>{j+1..<i+1}. (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<in> oooverdicts \<pi> \<alpha>"
      and q: "tp_qualifies I obs j i" by auto
    from v\<beta> obtain w' where veq: "v = map (nth w') (fv_tra \<beta>)"
      and mon\<beta>: "ooomon \<pi> w' j \<beta>"
      unfolding oooverdicts_def by blast
    have permv: "perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v = map (nth w') (fv_tra \<alpha>)"
      unfolding veq by (rule perm_tuple_restrict[OF set\<alpha>\<beta>])
    have chainw: "\<forall>k \<in> {j <.. i}. ooomon \<pi> w' k \<alpha>"
    proof (intro ballI)
      fix k assume "k \<in> {j <.. i}"
      hence "(map (nth w') (fv_tra \<alpha>), k) \<in> oooverdicts \<pi> \<alpha>" using chain permv by auto
      then obtain wk where tup: "map (nth wk) (fv_tra \<alpha>) = map (nth w') (fv_tra \<alpha>)"
        and monk: "ooomon \<pi> wk k \<alpha>"
        unfolding oooverdicts_def by force
      have agree: "\<forall>y \<in> FV_tra \<alpha>. wk ! y = w' ! y"
        using tup by simp
      show "ooomon \<pi> w' k \<alpha>" using monk ooomon_cong[OF agree] by blast
    qed
    have win: "all_gaps \<pi> i j (\<lambda>d. mem d I)"
      using tp_qualifies_window[OF refl] q by blast
    have ooomon: "ooomon \<pi> w' i (Since \<alpha> I \<beta>)" using ji win mon\<beta> chainw by auto
    have permu: "perm_tuple (fv_tra \<beta>) (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) v
               = map (nth w') (fv_tra (Since \<alpha> I \<beta>))"
      unfolding veq fvS by (rule perm_tuple_restrict[OF subsu])
    show "x \<in> oooverdicts \<pi> (Since \<alpha> I \<beta>)"
      unfolding xeq permu oooverdicts_def using ooomon by blast
  qed
qed

text \<open>And the same statement folded back into \<^const>\<open>SINCE\<close>, which is the form every
  operator lemma below consumes.\<close>

lemma oooverdicts_Since_SINCE:
  assumes refl: "obs_reflects \<pi> obs"
      and fv: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>"
      and a1: "attrs 1 = fv_tra \<alpha>" and a2: "attrs 2 = fv_tra \<beta>"
  shows "oooverdicts \<pi> (Since \<alpha> I \<beta>)
       = (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) `
         SINCE I obs attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)"
  unfolding oooverdicts_Since_qualifies[OF refl fv] SINCE_def a1 a2 ..


section \<open>The three per-event step lemmas\<close>

text \<open>Each is the prefix lemma of the same name with the token constructors swapped and the
  channel carrier changed.  The STATE arguments are untouched, so every fact about
  \<open>insert_alpha\<close> / \<open>insert_beta\<close> / \<open>insert_time\<close> /
  \<open>clean_up_temporal\<close> is cited directly from \<open>Since.thy\<close>; nothing about the
  operator's bookkeeping is re-derived here.\<close>

text \<open>\<^bold>\<open>What an insertion emits.\<close>  The two \<open>_gc\<close> lemmas above state it as a
  raw set of emitted (valuation, time-point) pairs, which is exactly the carrier the range
  track speaks; there is no wire tag to strip.\<close>

lemma wf_temporal_gc_distinct:
  assumes wf: "wf_temporal_gc mode LB LA A B \<alpha> \<beta> proj I obs attrs back_index ss"
      and lk: "ss a = Some (inner, pseq)"
  shows "distinct pseq"
  using wf unfolding wf_temporal_gc_def
  apply (elim conjE)
  apply (drule spec[of _ a], drule spec[of _ undefined])
  using lk by simp

lemma since_op_step_Val:
  assumes wf:   "wf_temporal_gc Temporal.Past (since_LB I dn obs A) (since_LA I dn obs A) A B \<alpha> \<beta> proj I obs attrs back_index sats_seqs"
      and sm:   "since_cover proj I dn obs A sats_seqs"
      and nc:   "\<not> covered (dn k) i"
      and st:   "step (since_op dn proj I obs attrs back_index sats_seqs) (Val k i v) = (out, M)"
      and wfobs: "wf_obs_seq obs"
  shows "\<exists>back_index' sats_seqs'. M = since_op dn proj I obs attrs back_index' sats_seqs' \<and>
     wf_temporal_gc Temporal.Past (since_LB I dn obs (if k = 1 then insert (v, i) A else A))
       (since_LA I dn obs (if k = 1 then insert (v, i) A else A))
       (if k = 1 then insert (v, i) A else A) (if k \<noteq> 1 then insert (v, i) B else B)
       \<alpha> \<beta> proj I obs attrs back_index' sats_seqs' \<and>
     since_cover proj I dn obs (if k = 1 then insert (v, i) A else A) sats_seqs' \<and>
     set out = (\<lambda>(v, i). oVal i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) `
       (if k = 1 then SINCE I obs attrs (insert (v, i) A) B - SINCE I obs attrs A B
        else SINCE I obs attrs A (insert (v, i) B) - SINCE I obs attrs A B)"
proof -
  from wf[unfolded wf_temporal_gc_Past_unfold] have S3: "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)"
    and S5: "attrs 1 = fv_tra \<alpha>" and S6: "attrs 2 = fv_tra \<beta>" by blast+
  have pj: "perm_tuple (attrs 2) (attrs 1) = proj" using S3 S5 S6 by simp
  have since_seq: "\<And>A' B' w m. ((w, m) \<in> SINCE I obs attrs A' B')
      = (\<exists>j. (w, m, j) \<in> SEQ proj A' B' \<and> tp_qualifies I obs j m)"
    by (auto simp: SINCE_def SEQ_def pj)
  have eqLA: "op_LA I dn obs sats_seqs = since_LA I dn obs A"
    by (rule op_live_eq(1)[OF wf]) assumption
  have eqLB: "op_LB I dn obs sats_seqs = since_LB I dn obs A"
    by (rule op_live_eq(2)[OF wf]) assumption
  show ?thesis
  proof (cases "k = 1")
    case True
    have nc1: "\<not> covered (dn 1) i" using nc True by simp
    have eqA: "since_LA I dn obs (insert (v, i) A) = since_LA I dn obs A"
      by (rule since_live_insert_alpha(1)[where dn=dn, OF nc1])
    have eqB: "since_LB I dn obs (insert (v, i) A) = since_LB I dn obs A"
      by (rule since_live_insert_alpha(2)[where dn=dn, OF nc1])
    show ?thesis
    proof (cases "since_LA I dn obs A v i")
      case live: True
      obtain ss' outp where ia: "insert_alpha Temporal.Past v i obs I (back_index_add_\<alpha> v back_index) sats_seqs = (ss', outp)"
        by fastforce
      have stu: "step (since_op dn proj I obs attrs back_index sats_seqs) (Val k i v)
          = (List.maps (\<lambda>(w, is). map (\<lambda>j. oVal j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)) is) outp,
             since_op dn proj I obs attrs (back_index_add_\<alpha> v back_index) ss')"
        using True live ia eqLA by (simp add: Let_def case_prod_beta)
      have outeq: "out = List.maps (\<lambda>(w, is). map (\<lambda>j. oVal j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)) is) outp"
        and Meq: "M = since_op dn proj I obs attrs (back_index_add_\<alpha> v back_index) ss'"
        using st stu by auto
      have e: "ss' = fst (insert_alpha Temporal.Past v i obs I (back_index_add_\<alpha> v back_index) sats_seqs)" using ia by simp
      have op: "outp = snd (insert_alpha Temporal.Past v i obs I (back_index_add_\<alpha> v back_index) sats_seqs)" using ia by simp
      have pmax: "\<And>inner pseq b sats. sats_seqs v = Some (inner, pseq) \<Longrightarrow> inner b = Some sats \<Longrightarrow>
                    parked_nq proj A I obs b sats"
        using sm unfolding since_cover_def sats_cover_def by blast
      note newlive = since_alpha_newlive[where dn=dn and I=I and obs=obs and A=A and v=v, OF nc1]
      note newwit = since_alpha_newwit[where dn=dn and I=I and obs=obs and A=A and v=v and B=B and proj=proj, OF nc1 wfobs]
      note dedup = since_alpha_dedup[where dn=dn and I=I and obs=obs and A=A and v=v and B=B and proj=proj, OF nc1 wfobs]
      have wf0: "wf_temporal_gc Temporal.Past (since_LB I dn obs A) (since_LA I dn obs A) (insert (v, i) A) B \<alpha> \<beta>
                   proj I obs attrs (back_index_add_\<alpha> v back_index) ss'"
        unfolding e by (rule wf_temporal_gc_Past_insert_alpha[OF wf live wfobs pmax newlive])
      have max': "since_cover proj I dn obs (insert (v, i) A) ss'"
        unfolding e since_cover_def since_OP_insert_alpha[where dn=dn and i=i and I=I and obs=obs and v=v and A=A, OF nc1]
        by (rule insert_alpha_cover[OF wf sm[unfolded since_cover_def] wfobs live newlive since_OP_LA])
      have PD: "{(w, m). \<exists>is. (w, is) \<in> set outp \<and> m \<in> set is}
               = SINCE I obs attrs (insert (v, i) A) B - SINCE I obs attrs A B"
        unfolding op by (rule insert_alpha_out_gc[OF wf live pmax newlive newwit dedup wfobs])
      have outeq': "set out = (\<lambda>(v, i). oVal i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) `
          (SINCE I obs attrs (insert (v, i) A) B - SINCE I obs attrs A B)"
        unfolding outeq maps_oVal_set PD ..
      show ?thesis using Meq wf0 max' outeq' True eqA eqB
        by (auto intro!: exI[where x="back_index_add_\<alpha> v back_index"] exI[where x=ss'])
    next
      case dead: False
      have stu: "step (since_op dn proj I obs attrs back_index sats_seqs) (Val k i v)
          = ([], since_op dn proj I obs attrs back_index sats_seqs)"
        using True dead eqLA by simp
      have outeq: "out = []" and Meq: "M = since_op dn proj I obs attrs back_index sats_seqs"
        using st stu by auto
      have wf0: "wf_temporal_gc Temporal.Past (since_LB I dn obs A) (since_LA I dn obs A) (insert (v, i) A) B \<alpha> \<beta>
                   proj I obs attrs back_index sats_seqs"
        by (rule since_dead_alpha(1)[OF wf sm nc1 dead wfobs])
      have max': "since_cover proj I dn obs (insert (v, i) A) sats_seqs"
        by (rule since_dead_alpha(2)[OF wf sm nc1 dead wfobs])
      have empty: "SINCE I obs attrs (insert (v, i) A) B - SINCE I obs attrs A B = {}"
      proof (rule ccontr)
        assume "SINCE I obs attrs (insert (v, i) A) B - SINCE I obs attrs A B \<noteq> {}"
        then obtain w m where n1: "(w, m) \<in> SINCE I obs attrs (insert (v, i) A) B"
          and n2: "(w, m) \<notin> SINCE I obs attrs A B" by auto
        from n1 obtain j where s: "(w, m, j) \<in> SEQ proj (insert (v, i) A) B" and q: "tp_qualifies I obs j m"
          using since_seq by blast
        have ns: "(w, m, j) \<notin> SEQ proj A B" using n2 q since_seq by blast
        have jm: "j \<le> m" and run': "\<forall>k\<in>{j+1..<m+1}. (proj w, k) \<in> insert (v, i) A" and bj: "(w, j) \<in> B"
          using s by (auto simp: SEQ_def)
        have nrun: "\<not> (\<forall>k\<in>{j+1..<m+1}. (proj w, k) \<in> A)" using ns jm bj by (auto simp: SEQ_def)
        have ii: "proj w = v \<and> i \<in> {j<..m}" by (rule run_through_new[OF run' nrun])
        have opn: "pair_open Temporal.Past I obs (set_of (dn 1)) (set_of (dn 2)) (holes (set_of (dn 1)) A v) j m"
          using since_open_new_alpha[where dn=dn, OF nc1 jm tp_qualifies_not_fails[OF wfobs q] run' nrun] by blast
        have "since_LA I dn obs A v i" using since_open_LA[OF opn] ii by auto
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
    proof (cases "since_LB I dn obs A (proj v) i")
      case live: True
      obtain ss' outp where ib: "insert_beta Temporal.Past (proj v) v i I obs sats_seqs = (ss', outp)"
        by fastforce
      have stu: "step (since_op dn proj I obs attrs back_index sats_seqs) (Val k i v)
                 = (map (\<lambda>i. oVal i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) outp,
                    since_op dn proj I obs attrs (back_index_add_\<beta> (proj v) v back_index) ss')"
        using False live ib eqLB by (simp add: Let_def case_prod_beta)
      have outeq: "out = map (\<lambda>i. oVal i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) outp"
        and Meq: "M = since_op dn proj I obs attrs (back_index_add_\<beta> (proj v) v back_index) ss'"
        using st stu by auto
      have e: "ss' = fst (insert_beta Temporal.Past (proj v) v i I obs sats_seqs)" using ib by simp
      have op: "outp = snd (insert_beta Temporal.Past (proj v) v i I obs sats_seqs)" using ib by simp
      note reach = since_beta_reach[where dn=dn and I=I and obs=obs and A=A and proj=proj and v=v, OF nc2 wfobs]
      note reachc = since_beta_reachc[where dn=dn and I=I and obs=obs and A=A and proj=proj and v=v, OF nc2]
      note dedup = since_beta_dedup[where dn=dn and I=I and obs=obs and A=A and B=B and proj=proj and v=v, OF nc2 wfobs]
      have wf0: "wf_temporal_gc Temporal.Past (since_LB I dn obs A) (since_LA I dn obs A) A (insert (v, i) B) \<alpha> \<beta>
                   proj I obs attrs (back_index_add_\<beta> (proj v) v back_index) ss'"
        unfolding e by (rule wf_temporal_gc_Past_insert_beta[OF wf live wfobs reach])
      have max': "since_cover proj I dn obs A ss'"
        unfolding e since_cover_def
        by (rule insert_beta_cover[OF wf sm[unfolded since_cover_def] wfobs since_OP_LA reach])
      have so: "set outp = {m. (v, m, i) \<in> SEQ proj A (insert (v, i) B)
                  \<and> tp_qualifies I obs i m
                  \<and> \<not> (\<exists>j. (v, m, j) \<in> SEQ proj A B \<and> tp_qualifies I obs j m)}"
        unfolding op by (rule insert_beta_out_gc[OF wf wfobs reach dedup])
      have eqD: "{m. (v, m, i) \<in> SEQ proj A (insert (v, i) B)
                  \<and> tp_qualifies I obs i m
                  \<and> \<not> (\<exists>j. (v, m, j) \<in> SEQ proj A B \<and> tp_qualifies I obs j m)}
              = {m. (v, m, i) \<in> SEQ proj A (insert (v, i) B)
                  \<and> tp_qualifies I obs i m
                  \<and> (v, m) \<notin> SINCE I obs attrs A B}"
        using since_seq by auto
      have sd: "SINCE I obs attrs A (insert (v, i) B) - SINCE I obs attrs A B
          = (\<lambda>m. (v, m)) ` {m. (v, m, i) \<in> SEQ proj A (insert (v, i) B)
                  \<and> tp_qualifies I obs i m
                  \<and> (v, m) \<notin> SINCE I obs attrs A B}"
        by (rule since_delta_via_seq[OF pj])
      have "set out = (\<lambda>i. oVal i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) ` set outp"
        using outeq by simp
      also have "\<dots> = (\<lambda>i. oVal i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) `
                  {m. (v, m, i) \<in> SEQ proj A (insert (v, i) B)
                      \<and> tp_qualifies I obs i m
                      \<and> (v, m) \<notin> SINCE I obs attrs A B}"
        using so eqD by simp
      also have "\<dots> = (\<lambda>(v, i). oVal i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) `
                  (SINCE I obs attrs A (insert (v, i) B) - SINCE I obs attrs A B)"
        unfolding sd by (simp add: image_image)
      finally have outeq': "set out = (\<lambda>(v, i). oVal i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) `
                  (SINCE I obs attrs A (insert (v, i) B) - SINCE I obs attrs A B)" .
      show ?thesis using Meq wf0 max' outeq' False
        by (auto intro!: exI[where x="back_index_add_\<beta> (proj v) v back_index"] exI[where x=ss'])
    next
      case dead: False
      have stu: "step (since_op dn proj I obs attrs back_index sats_seqs) (Val k i v)
          = ([], since_op dn proj I obs attrs back_index sats_seqs)"
        using False dead eqLB by simp
      have outeq: "out = []" and Meq: "M = since_op dn proj I obs attrs back_index sats_seqs"
        using st stu by auto
      have wf0: "wf_temporal_gc Temporal.Past (since_LB I dn obs A) (since_LA I dn obs A) A (insert (v, i) B) \<alpha> \<beta>
                   proj I obs attrs back_index sats_seqs"
        by (rule since_dead_beta[OF wf nc2 dead wfobs])
      have empty: "SINCE I obs attrs A (insert (v, i) B) - SINCE I obs attrs A B = {}"
      proof (rule ccontr)
        assume "SINCE I obs attrs A (insert (v, i) B) - SINCE I obs attrs A B \<noteq> {}"
        then obtain w m where n1: "(w, m) \<in> SINCE I obs attrs A (insert (v, i) B)"
          and n2: "(w, m) \<notin> SINCE I obs attrs A B" by auto
        from n1 obtain j where s: "(w, m, j) \<in> SEQ proj A (insert (v, i) B)" and q: "tp_qualifies I obs j m"
          using since_seq by blast
        have ns: "(w, m, j) \<notin> SEQ proj A B" using n2 q since_seq by blast
        have jm: "j \<le> m" and run: "\<forall>k. j < k \<and> k \<le> m \<longrightarrow> (proj w, k) \<in> A" and bj: "(w, j) \<in> insert (v, i) B"
          using s by (auto simp: SEQ_def)
        have wj: "w = v \<and> j = i" using ns jm run bj by (auto simp: SEQ_def)
        have opn: "pair_open Temporal.Past I obs (set_of (dn 1)) (set_of (dn 2)) (holes (set_of (dn 1)) A (proj w)) j m"
          by (rule since_beta_open[where dn=dn]) (use nc2 wj jm tp_qualifies_not_fails[OF wfobs q] run in auto)
        have "since_LB I dn obs A (proj v) i" using since_open_LB[OF opn] wj by simp
        thus False using dead by simp
      qed
      show ?thesis using Meq wf0 sm outeq empty False
        by (auto intro!: exI[where x=back_index] exI[where x=sats_seqs])
    qed
  qed
qed

lemma since_op_step_TS:
  assumes wf:     "wf_temporal_gc Temporal.Past (since_LB I dn obs A) (since_LA I dn obs A) A B \<alpha> \<beta> proj I obs attrs back_index sats_seqs"
      and sm:     "since_cover proj I dn obs A sats_seqs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and pin:    "pinned_dn dn obs"
      and st:     "step (since_op dn proj I obs attrs back_index sats_seqs) (TS tp ts) = (out, M)"
      and wfobs:  "wf_obs_seq obs"
  shows "\<exists>bi' ss' vals. M = since_op dn proj I (insert_into_obsseq tp ts obs) attrs bi' ss' \<and>
     wf_temporal_gc Temporal.Past (since_LB I dn (insert_into_obsseq tp ts obs) A)
       (since_LA I dn (insert_into_obsseq tp ts obs) A) A B \<alpha> \<beta> proj I (insert_into_obsseq tp ts obs) attrs bi' ss' \<and>
     since_cover proj I dn (insert_into_obsseq tp ts obs) A ss' \<and>
     out = vals @ settle (newly_since dn obs dn (insert_into_obsseq tp ts obs) I) \<and>
     set vals = (\<lambda>(v, i). oVal i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) `
       (SINCE I (insert_into_obsseq tp ts obs) attrs A B - SINCE I obs attrs A B)"
proof -
  define obs' where "obs' = insert_into_obsseq tp ts obs"
  have nar: "\<And>p. fst (approximate_ts p obs) \<le> fst (approximate_ts p obs')
                  \<and> snd (approximate_ts p obs') \<le> snd (approximate_ts p obs)"
    unfolding obs'_def by (rule approximate_ts_insert_narrow[OF wfobs notlit tslo tshi])
  have wfobs': "wf_obs_seq obs'"
    unfolding obs'_def by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  have afroz: "\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow>
                 (\<forall>s\<in>set (active sats). ts_frozen proj I obs obs' A \<beta>_key s)"
    by (rule since_ts_afroz[OF wf sm pin wfobs' nar])
  have pseqmax: "\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow>
                   parked_ts_bound proj A I obs' \<beta>_key sats"
    by (rule since_ts_pts[OF sm wf pin wfobs' nar])
  note newts = since_ts_newts[where dn=dn and I=I and A=A and B=B and proj=proj, OF pin wfobs' nar]
  note dedup = since_ts_dedup[where dn=dn and I=I and A=A and B=B and proj=proj, OF pin wfobs' wfobs nar]
  obtain ss_t outp where it: "insert_time Temporal.Past tp obs' I back_index sats_seqs = (ss_t, outp)"
    by fastforce
  obtain bi' ss' where cu: "clean_up_temporal (op_LB I dn obs' ss_t) (op_LA I dn obs' ss_t) back_index ss_t = (bi', ss')"
    by fastforce
  have stu: "step (since_op dn proj I obs attrs back_index sats_seqs) (TS tp ts)
             = (List.maps (\<lambda>(v, is). map (\<lambda>i. oVal i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) outp
                  @ settle (newly_since dn obs dn obs' I),
                since_op dn proj I obs' attrs bi' ss')"
    using it cu unfolding since_op_TS obs'_def[symmetric] by (simp add: Let_def case_prod_beta)
  have outeq: "out = List.maps (\<lambda>(v, is). map (\<lambda>i. oVal i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) outp
                       @ settle (newly_since dn obs dn obs' I)"
    and Meq: "M = since_op dn proj I obs' attrs bi' ss'"
    using st stu by auto
  have e: "ss_t = fst (insert_time Temporal.Past tp obs' I back_index sats_seqs)" using it by simp
  have op: "outp = snd (insert_time Temporal.Past tp obs' I back_index sats_seqs)" using it by simp
  have wft: "wf_temporal_gc Temporal.Past (since_LB I dn obs A) (since_LA I dn obs A) A B \<alpha> \<beta> proj I obs' attrs back_index ss_t"
    unfolding e by (rule wf_temporal_gc_Past_insert_time[OF wf obs'_def notlit tslo tshi afroz pseqmax wfobs])
  have anti: "\<And>a j q. since_OP I dn obs' A a j q \<Longrightarrow> since_OP I dn obs A a j q"
    by (rule since_OP_mono[OF nar order_refl order_refl])
  have smt: "sats_cover proj A I obs' (since_OP I dn obs' A) ss_t"
    unfolding e by (rule insert_time_cover[OF wf sm[unfolded since_cover_def] wfobs obs'_def notlit tslo tshi anti pseqmax])
  have monoA: "\<And>a k. since_LA I dn obs' A a k \<Longrightarrow> since_LA I dn obs A a k"
    by (rule since_live_mono(1)[OF nar order_refl order_refl])
  have monoB: "\<And>a k. since_LB I dn obs' A a k \<Longrightarrow> since_LB I dn obs A a k"
    by (rule since_live_mono(2)[OF nar order_refl order_refl])
  have eqA: "op_LA I dn obs' ss_t = since_LA I dn obs' A" by (rule op_live_eq(1)[OF wft monoA])
  have eqB: "op_LB I dn obs' ss_t = since_LB I dn obs' A" by (rule op_live_eq(2)[OF wft monoA])
  have cu': "clean_up_temporal (since_LB I dn obs' A) (since_LA I dn obs' A) back_index ss_t = (bi', ss')"
    using cu unfolding eqA eqB .
  have wf': "wf_temporal_gc Temporal.Past (since_LB I dn obs' A) (since_LA I dn obs' A) A B \<alpha> \<beta> proj I obs' attrs bi' ss'"
    by (rule clean_up_temporal_preserves_wf_temporal_gc[OF wft cu'[symmetric] monoB monoA wfobs'])
  have sm': "since_cover proj I dn obs' A ss'"
    unfolding since_cover_def by (rule sats_cover_clean[OF smt cu']) simp
  have PD: "{(w, m). \<exists>is. (w, is) \<in> set outp \<and> m \<in> set is}
           = SINCE I obs' attrs A B - SINCE I obs attrs A B"
    unfolding op by (rule insert_time_out_gc[OF wf obs'_def notlit tslo tshi afroz pseqmax newts dedup wfobs])
  have outeq': "set (List.maps (\<lambda>(v, is). map (\<lambda>i. oVal i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) outp)
      = (\<lambda>(v, i). oVal i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) `
      (SINCE I obs' attrs A B - SINCE I obs attrs A B)"
    unfolding maps_oVal_set PD ..
  show ?thesis unfolding obs'_def[symmetric]
    by (intro exI[where x = bi'] exI[where x = ss'] exI[where x = "List.maps (\<lambda>(v, is). map (\<lambda>i. oVal i
            (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) outp"] conjI)
       (rule Meq, rule wf', rule sm', rule outeq, rule outeq')
qed

lemma since_op_step_Stl:
  assumes wf:   "wf_temporal_gc Temporal.Past (since_LB I dn obs A) (since_LA I dn obs A) A B \<alpha> \<beta>
                    proj I obs attrs back_index sats_seqs"
      and sm:   "since_cover proj I dn obs A sats_seqs"
      and dnd:  "dn' = dn(k := tps_insert c (dn k))"
      and st:   "step (since_op dn proj I obs attrs back_index sats_seqs) (Stl k c) = (out, M)"
      and wfobs: "wf_obs_seq obs"
  shows "\<exists>bi' ss'. M = since_op dn' proj I obs attrs bi' ss' \<and>
     wf_temporal_gc Temporal.Past (since_LB I dn' obs A) (since_LA I dn' obs A)
       A B \<alpha> \<beta> proj I obs attrs bi' ss' \<and>
     since_cover proj I dn' obs A ss' \<and> out = settle (newly_since dn obs dn' obs I)"
proof -
  obtain bi' ss' where cu: "clean_up_temporal (op_LB I dn' obs sats_seqs) (op_LA I dn' obs sats_seqs) back_index sats_seqs = (bi', ss')"
    by fastforce
  have stu: "step (since_op dn proj I obs attrs back_index sats_seqs) (Stl k c)
           = (settle (newly_since dn obs dn' obs I), since_op dn' proj I obs attrs bi' ss')"
    using cu unfolding dnd by (simp add: since_op_Stl Let_def case_prod_beta)
  have outeq: "out = settle (newly_since dn obs dn' obs I)"
    and Meq: "M = since_op dn' proj I obs attrs bi' ss'"
    using st stu by auto
  text \<open>A claim only adds time-points to one channel's completed set, so liveness only shrinks.\<close>
  have sub: "set_of (dn k') \<subseteq> set_of (dn' k')" for k' :: 2
    unfolding dnd by (cases "k' = k") auto
  have nar: "\<And>p. fst (approximate_ts p obs) \<le> fst (approximate_ts p obs)
                  \<and> snd (approximate_ts p obs) \<le> snd (approximate_ts p obs)" by simp
  have monoA: "\<And>a k. since_LA I dn' obs A a k \<Longrightarrow> since_LA I dn obs A a k"
    by (rule since_live_mono(1)[OF nar sub sub])
  have monoB: "\<And>a k. since_LB I dn' obs A a k \<Longrightarrow> since_LB I dn obs A a k"
    by (rule since_live_mono(2)[OF nar sub sub])
  have eqA: "op_LA I dn' obs sats_seqs = since_LA I dn' obs A" by (rule op_live_eq(1)[OF wf monoA])
  have eqB: "op_LB I dn' obs sats_seqs = since_LB I dn' obs A" by (rule op_live_eq(2)[OF wf monoA])
  have cu': "clean_up_temporal (since_LB I dn' obs A) (since_LA I dn' obs A) back_index sats_seqs = (bi', ss')"
    using cu unfolding eqA eqB .
  have wf': "wf_temporal_gc Temporal.Past (since_LB I dn' obs A) (since_LA I dn' obs A) A B \<alpha> \<beta> proj I obs attrs bi' ss'"
    by (rule clean_up_temporal_preserves_wf_temporal_gc[OF wf cu'[symmetric] monoB monoA wfobs])
  have sm': "since_cover proj I dn' obs A ss'"
    unfolding since_cover_def
    by (rule sats_cover_clean[OF sm[unfolded since_cover_def] cu']) (rule since_OP_mono[OF nar sub sub])
  show ?thesis using Meq wf' sm' outeq by blast
qed

section \<open>The batch theorem\<close>

text \<open>The range twin of \<open>since_op_steps\<close> (Since.thy).  Three differences to the
  template, all forced by the wire:

  \<^item> the channel carrier is threaded by \<^const>\<open>final_dn\<close> instead of by a
    \<open>Max\<close> over the \<open>Adv\<close> indices, and the collector reads liveness off the completed sets;
  \<^item> the observation sequence a batch ends with is \<^const>\<open>obs_after\<close>, the same fold
    as \<open>obs_after\<close> restricted to \<^const>\<open>TS\<close>;
  \<^item> the \<open>valid_Adv\<close> conjunct is GONE, replaced by the two halves of the output
    contract stated directly: the ANNOUNCED set of the batch is exactly the delta of
    \<^const>\<open>since_set\<close> across it, and the batch is a legal token stream against the
    completed set it starts from.  The emission SHAPE that used to stand in for both dies with the
    completion channel, since the operator now really does emit \<^const>\<open>oStl\<close>.

  \<^bold>\<open>The one new hypothesis is \<^const>\<open>pinned_ins\<close>\<close>, and it is a
  strengthening, not a convenience: without it a completed time-point could be undated, its window
  test would still be open, and a timestamp could release a verdict INSIDE the set the operator has
  already announced.  That configuration is unreachable in the real system -- a completed
  time-point lies in \<^const>\<open>dset\<close> and is therefore dated -- but nothing in
  \<^const>\<open>valid_inputs\<close> or \<^const>\<open>valid_ts\<close> excludes it, because a claim may
  land above a gap and \<^const>\<open>valid_ts\<close> only demands literals below the floor the claim
  produces.  It is discharged at the single call site by \<open>pinned_ins_no_TS\<close>, whose
  hypotheses are exactly those of \<open>valid_ts_no_TS\<close>, already established there.\<close>

lemma since_op_steps:
  "wf_temporal_gc Temporal.Past (since_LB I dn obs ooov\<alpha>) (since_LA I dn obs ooov\<alpha>)
      ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs back_index sats_seqs
   \<and> since_cover proj I dn obs ooov\<alpha> sats_seqs \<Longrightarrow>
   valid_inputs dn attrs is \<Longrightarrow>
   valid_ts obs is \<Longrightarrow>
   steps (since_op dn proj I obs attrs back_index sats_seqs) is = (out, M) \<Longrightarrow>
   pinned_ins dn obs is \<Longrightarrow>
   wf_obs_seq obs \<Longrightarrow>
   announced out \<union> since_set dn obs I
     = since_set (final_dn dn is) (obs_after obs is) I \<and>
   valid_outputs (since_set dn obs I) (length (sane_union (attrs 1) (attrs 2))) out \<and>
   (\<exists>back_index' sats_seqs'.
      M = since_op (final_dn dn is) proj I (obs_after obs is) attrs back_index' sats_seqs' \<and>
      wf_temporal_gc Temporal.Past
        (since_LB I (final_dn dn is) (obs_after obs is) (ooov\<alpha> \<union> {(v, i). Val 1 i v \<in> set is}))
        (since_LA I (final_dn dn is) (obs_after obs is) (ooov\<alpha> \<union> {(v, i). Val 1 i v \<in> set is}))
        (ooov\<alpha> \<union> {(v, i). Val 1 i v \<in> set is}) (ooov\<beta> \<union> {(v, i). Val 2 i v \<in> set is})
        \<alpha> \<beta> proj I (obs_after obs is)
        attrs back_index' sats_seqs' \<and>
      {(v, i). oVal i v \<in> set out}
        = (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) `
          (SINCE I (obs_after obs is) attrs (ooov\<alpha> \<union> {(v, i). Val 1 i v \<in> set is})
                                             (ooov\<beta> \<union> {(v, i). Val 2 i v \<in> set is})
           - SINCE I obs attrs ooov\<alpha> ooov\<beta>) \<and>
      SINCE I obs attrs ooov\<alpha> ooov\<beta>
        \<subseteq> SINCE I (obs_after obs is) attrs (ooov\<alpha> \<union> {(v, i). Val 1 i v \<in> set is})
                                              (ooov\<beta> \<union> {(v, i). Val 2 i v \<in> set is}) \<and>
      since_cover proj I (final_dn dn is) (obs_after obs is) (ooov\<alpha> \<union> {(v, i). Val 1 i v \<in> set is}) sats_seqs')"
proof (induct dn attrs "is" arbitrary: out M ooov\<alpha> ooov\<beta> obs back_index sats_seqs
       rule: valid_inputs.induct)
  case (1 dn attrs)
  from "1.prems"(4) have o: "out = []" "M = since_op dn proj I obs attrs back_index sats_seqs" by auto
  show ?case using o "1.prems"(1)
    by (auto intro!: exI[where x=back_index] exI[where x=sats_seqs])
next
  case (2 dn attrs k i v "is")
  have wfs2: "wf_temporal_gc Temporal.Past (since_LB I dn obs ooov\<alpha>) (since_LA I dn obs ooov\<alpha>)
      ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs back_index sats_seqs"
    using "2.prems"(1) by simp
  have sm2: "since_cover proj I dn obs ooov\<alpha> sats_seqs" using "2.prems"(1) by simp
  from "2.prems"(2) have nc: "\<not> covered (dn k) i" and vis: "valid_inputs dn attrs is" by auto
  obtain out_v M_v where sv: "step (since_op dn proj I obs attrs back_index sats_seqs) (Val k i v) = (out_v, M_v)"
    by fastforce
  obtain bi' ss' where Mv: "M_v = since_op dn proj I obs attrs bi' ss'"
    and wf': "wf_temporal_gc Temporal.Past
        (since_LB I dn obs (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>))
        (since_LA I dn obs (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>))
        (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>)
        \<alpha> \<beta> proj I obs attrs bi' ss'"
    and max': "since_cover proj I dn obs (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) ss'"
    and outv: "set out_v = (\<lambda>(v, i). oVal i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) `
        (if k = 1 then SINCE I obs attrs (insert (v, i) ooov\<alpha>) ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>
         else SINCE I obs attrs ooov\<alpha> (insert (v, i) ooov\<beta>) - SINCE I obs attrs ooov\<alpha> ooov\<beta>)"
    using since_op_step_Val[OF wfs2 sm2 nc sv "2.prems"(6)] by blast
  obtain o_r M_r where sr: "steps (since_op dn proj I obs attrs bi' ss') is = (o_r, M_r)" by fastforce
  have outM: "out = out_v @ o_r" "M = M_r"
    using "2.prems"(4) sv Mv sr unfolding steps_Cons by (auto simp: split_beta)
  have vts: "valid_ts obs is" using "2.prems"(3) by simp
  have pint: "pinned_ins dn obs is" using "2.prems"(5) by simp
  note IH = 2(1)[OF conjI[OF wf' max'] vis vts sr pint "2.prems"(6)]
  from IH have ann_r: "announced o_r \<union> since_set dn obs I
      = since_set (final_dn dn is) (obs_after obs is) I" by blast
  from IH have leg_r: "valid_outputs (since_set dn obs I)
      (length (sane_union (attrs 1) (attrs 2))) o_r" by blast
  from IH obtain bi'' ss'' where Mr_eq: "M_r = since_op (final_dn dn is) proj I (obs_after obs is) attrs bi'' ss''"
    and wf_i: "wf_temporal_gc Temporal.Past
        (since_LB I (final_dn dn is) (obs_after obs is) ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is}))
        (since_LA I (final_dn dn is) (obs_after obs is) ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is}))
        ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is})
        ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). Val 2 m w \<in> set is})
        \<alpha> \<beta> proj I (obs_after obs is)
        attrs bi'' ss''"
    and val_i: "{(w, m). oVal m w \<in> set o_r}
        = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) `
          (SINCE I (obs_after obs is) attrs
             ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is})
             ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). Val 2 m w \<in> set is})
           - SINCE I obs attrs (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
                               (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>))"
    and mono_i: "SINCE I obs attrs (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
                                   (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>)
        \<subseteq> SINCE I (obs_after obs is) attrs
             ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is})
             ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). Val 2 m w \<in> set is})"
    and sm_i: "since_cover proj I (final_dn dn is) (obs_after obs is) ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is}) ss''"
    by blast
  have union\<alpha>: "ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set (Val k i v # is)}
              = (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is}"
    by (cases "k = 1") auto
  have union\<beta>: "ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set (Val k i v # is)}
              = (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). Val 2 m w \<in> set is}"
    by (cases "k = 1") (auto dest!: not1_2_eq_2)
  have sub\<alpha>: "ooov\<alpha> \<subseteq> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)" by auto
  have sub\<beta>: "ooov\<beta> \<subseteq> (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>)" by auto
  have BsubA: "SINCE I obs attrs ooov\<alpha> ooov\<beta>
             \<subseteq> SINCE I obs attrs (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
                                    (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>)"
    by (rule SINCE_mono[OF sub\<alpha> sub\<beta>])
  have deltaeq: "(if k = 1 then SINCE I obs attrs (insert (v, i) ooov\<alpha>) ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>
                  else SINCE I obs attrs ooov\<alpha> (insert (v, i) ooov\<beta>) - SINCE I obs attrs ooov\<alpha> ooov\<beta>)
                = SINCE I obs attrs (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
                                    (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>)
                  - SINCE I obs attrs ooov\<alpha> ooov\<beta>"
    by (cases "k = 1") auto
  have valout_v: "{(w, m). oVal m w \<in> set out_v}
      = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) `
        (SINCE I obs attrs (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
                           (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>)
         - SINCE I obs attrs ooov\<alpha> ooov\<beta>)"
    unfolding outv deltaeq by (fastforce simp: image_iff split: prod.splits)
  have allv_v: "\<forall>x \<in> set out_v. \<exists>j w. x = oVal j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)"
    using outv by (auto simp: image_iff split: prod.splits)
  have telescope: "{(w, m). oVal m w \<in> set out}
      = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) `
        (SINCE I (obs_after obs is) attrs
           ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is})
           ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). Val 2 m w \<in> set is})
         - SINCE I obs attrs ooov\<alpha> ooov\<beta>)"
  proof -
    have un: "(SINCE I obs attrs (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
                                 (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>)
               - SINCE I obs attrs ooov\<alpha> ooov\<beta>)
            \<union> (SINCE I (obs_after obs is) attrs
                 ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is})
                 ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). Val 2 m w \<in> set is})
               - SINCE I obs attrs (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
                                   (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>))
            = SINCE I (obs_after obs is) attrs
                 ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is})
                 ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). Val 2 m w \<in> set is})
              - SINCE I obs attrs ooov\<alpha> ooov\<beta>"
      using BsubA mono_i by blast
    have "{(w, m). oVal m w \<in> set out}
        = {(w, m). oVal m w \<in> set out_v} \<union> {(w, m). oVal m w \<in> set o_r}"
      unfolding outM(1) by auto
    also have "\<dots> = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) `
        ((SINCE I obs attrs (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
                            (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>)
          - SINCE I obs attrs ooov\<alpha> ooov\<beta>)
         \<union> (SINCE I (obs_after obs is) attrs
              ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is})
              ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). Val 2 m w \<in> set is})
            - SINCE I obs attrs (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
                                (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>)))"
      by (simp only: valout_v val_i image_Un)
    finally show ?thesis unfolding un .
  qed
  text \<open>The \<^bold>\<open>only\<close> place this proof may not use \<open>simp\<close>.  The verdict sets here
    still carry the channel test \<open>if k = 1 then \<dots> else \<dots>\<close> in FOUR argument
    positions of \<^const>\<open>SINCE\<close> and \<open>wf_temporal_gc Temporal.Past\<close>; the simplifier splits every one
    of them, duplicating the whole term each time, and does not come back.  The cure is not a
    better tactic but removing the search: reduce the goal ONCE with the two union equations, and
    then hand over facts that already match it exactly, by \<open>rule\<close>.\<close>
  have dnfin: "final_dn dn (Val k i v # is) = final_dn dn is" by simp
  have obsaf: "obs_after obs (Val k i v # is) = obs_after obs is" by simp
  text \<open>\<^bold>\<open>The fact branch announces nothing and freezes nothing out.\<close>  Neither
    \<open>dn\<close> nor \<open>obs\<close> moves, so \<^const>\<open>since_set\<close> is unchanged and the
    whole completion obligation is the tail's.  What the branch does owe is FRESHNESS: a verdict it
    releases may not land inside the set already announced.  It cannot, because a new
    \<^const>\<open>SINCE\<close> cell must use the arriving tuple at its witness or inside its window,
    and both positions are \<^const>\<open>covered\<close> at a completed time-point while a legal
    \<^const>\<open>Val\<close> lands only where the channel is uncovered.\<close>
  have wfobs2: "wf_obs_seq obs" by (rule "2.prems"(6))
  have annv: "announced out_v = {}" by (rule announced_oVal_shape[OF allv_v])
  have freshv: "j \<notin> since_set dn obs I" if oj: "oVal j u \<in> set out_v" for j u
  proof
    assume "j \<in> since_set dn obs I"
    hence ok: "since_ok dn obs I j" unfolding since_set_def by simp
    from oj outv obtain w where
      wD: "(w, j) \<in> (if k = 1
              then SINCE I obs attrs (insert (v, i) ooov\<alpha>) ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>
              else SINCE I obs attrs ooov\<alpha> (insert (v, i) ooov\<beta>) - SINCE I obs attrs ooov\<alpha> ooov\<beta>)"
      by (auto simp: image_iff split: prod.splits)
    show False
    proof (cases "k = 1")
      case True
      have nc1: "\<not> covered (dn 1) i" using nc True by simp
      have n1: "(w, j) \<in> SINCE I obs attrs (insert (v, i) ooov\<alpha>) ooov\<beta>" using wD True by simp
      have n2: "(w, j) \<notin> SINCE I obs attrs ooov\<alpha> ooov\<beta>" using wD True by simp
      show ?thesis by (rule since_ok_frozen_alpha[OF wfobs2 ok nc1 n1 n2])
    next
      case False
      hence k2: "k = 2" by (rule not1_2_eq_2)
      have nc2: "\<not> covered (dn 2) i" using nc k2 by simp
      have n1: "(w, j) \<in> SINCE I obs attrs ooov\<alpha> (insert (v, i) ooov\<beta>)" using wD False by simp
      have n2: "(w, j) \<notin> SINCE I obs attrs ooov\<alpha> ooov\<beta>" using wD False by simp
      show ?thesis by (rule since_ok_frozen_beta[OF ok wfobs2 nc2 n1 n2])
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
      j \<notin> since_set dn obs I \<and> length u = length (sane_union (attrs 1) (attrs 2))"
    using freshv lenv by blast
  show ?case
    unfolding union\<alpha> union\<beta> dnfin obsaf
  proof (intro conjI)
    have annout: "announced out = announced o_r" unfolding outM(1) using annv by simp
    show "announced out \<union> since_set dn obs I = since_set (final_dn dn is) (obs_after obs is) I"
      unfolding annout by (rule ann_r)
    show "valid_outputs (since_set dn obs I) (length (sane_union (attrs 1) (attrs 2))) out"
      unfolding outM(1) by (rule valid_outputs_Val_block[OF leg_r valsc novs])
    show "\<exists>back_index' sats_seqs'.
       M = since_op (final_dn dn is) proj I (obs_after obs is) attrs back_index' sats_seqs' \<and>
       wf_temporal_gc Temporal.Past
         (since_LB I (final_dn dn is) (obs_after obs is) ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is}))
         (since_LA I (final_dn dn is) (obs_after obs is) ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is}))
         ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is})
         ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). Val 2 m w \<in> set is})
         \<alpha> \<beta> proj I
         (obs_after obs is) attrs back_index' sats_seqs' \<and>
       {(w, m). oVal m w \<in> set out}
         = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) `
           (SINCE I (obs_after obs is) attrs
              ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is})
              ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). Val 2 m w \<in> set is})
            - SINCE I obs attrs ooov\<alpha> ooov\<beta>) \<and>
       SINCE I obs attrs ooov\<alpha> ooov\<beta>
         \<subseteq> SINCE I (obs_after obs is) attrs
              ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is})
              ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). Val 2 m w \<in> set is}) \<and>
       since_cover proj I (final_dn dn is) (obs_after obs is)
         ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is}) sats_seqs'"
    proof (intro exI[where x=bi''] exI[where x=ss''] conjI)
      show "M = since_op (final_dn dn is) proj I (obs_after obs is) attrs bi'' ss''"
        unfolding outM(2) by (rule Mr_eq)
      show "wf_temporal_gc Temporal.Past
         (since_LB I (final_dn dn is) (obs_after obs is) ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is}))
         (since_LA I (final_dn dn is) (obs_after obs is) ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is}))
         ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is})
         ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). Val 2 m w \<in> set is})
         \<alpha> \<beta> proj I
         (obs_after obs is) attrs bi'' ss''"
        by (rule wf_i)
      show "{(w, m). oVal m w \<in> set out}
         = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) `
           (SINCE I (obs_after obs is) attrs
              ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is})
              ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). Val 2 m w \<in> set is})
            - SINCE I obs attrs ooov\<alpha> ooov\<beta>)"
        by (rule telescope)
      show "SINCE I obs attrs ooov\<alpha> ooov\<beta>
         \<subseteq> SINCE I (obs_after obs is) attrs
              ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is})
              ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). Val 2 m w \<in> set is})"
        by (rule subset_trans[OF BsubA mono_i])
      show "since_cover proj I (final_dn dn is) (obs_after obs is)
         ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is}) ss''"
        by (rule sm_i)
    qed
  qed
next
  case (3 dn attrs tp t "is")
  define obs' where "obs' = insert_into_obsseq tp t obs"
  have wfs3: "wf_temporal_gc Temporal.Past (since_LB I dn obs ooov\<alpha>) (since_LA I dn obs ooov\<alpha>)
      ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs back_index sats_seqs"
    using "3.prems"(1) by simp
  have sm3: "since_cover proj I dn obs ooov\<alpha> sats_seqs" using "3.prems"(1) by simp
  have wfobs: "wf_obs_seq obs" by (rule "3.prems"(6))
  from "3.prems"(2) have vis: "valid_inputs dn attrs is" by simp
  from "3.prems"(3) have notlit: "\<And>u. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp u"
    and tslo: "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> t"
    and tshi: "enat t \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
    and vts': "valid_ts obs' is" by (simp_all add: obs'_def)
  have pinh: "pinned_dn dn obs" and pint: "pinned_ins dn obs' is"
    using "3.prems"(5) by (simp_all add: obs'_def)
  obtain out_t M_t where sv: "step (since_op dn proj I obs attrs back_index sats_seqs) (TS tp t) = (out_t, M_t)"
    by fastforce
  from since_op_step_TS[OF wfs3 sm3 notlit tslo tshi pinh sv wfobs, folded obs'_def]
  obtain bi_t ss_t vals_t where Mt: "M_t = since_op dn proj I obs' attrs bi_t ss_t"
    and wf': "wf_temporal_gc Temporal.Past (since_LB I dn obs' ooov\<alpha>) (since_LA I dn obs' ooov\<alpha>)
        ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs' attrs bi_t ss_t"
    and sm_t: "since_cover proj I dn obs' ooov\<alpha> ss_t"
    and outdec: "out_t = vals_t @ settle (newly_since dn obs dn obs' I)"
    and outt: "set vals_t = (\<lambda>(v, j). oVal j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) `
        (SINCE I obs' attrs ooov\<alpha> ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>)"
    by blast
  obtain o_r M_r where sr: "steps (since_op dn proj I obs' attrs bi_t ss_t) is = (o_r, M_r)" by fastforce
  have outM: "out = out_t @ o_r" "M = M_r"
    using "3.prems"(4) sv Mt sr unfolding steps_Cons by (auto simp: split_beta)
  have wfobs': "wf_obs_seq obs'"
    unfolding obs'_def by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  note IH = 3(1)[OF conjI[OF wf' sm_t] vis vts' sr pint wfobs']
  from IH have ann_r: "announced o_r \<union> since_set dn obs' I
      = since_set (final_dn dn is) (obs_after obs' is) I" by blast
  from IH have leg_r: "valid_outputs (since_set dn obs' I)
      (length (sane_union (attrs 1) (attrs 2))) o_r" by blast
  from IH obtain bi'' ss'' where Mr_eq: "M_r = since_op (final_dn dn is) proj I (obs_after obs' is) attrs bi'' ss''"
    and wf_i: "wf_temporal_gc Temporal.Past
        (since_LB I (final_dn dn is) (obs_after obs' is) (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is}))
        (since_LA I (final_dn dn is) (obs_after obs' is) (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is}))
        (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is}) (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})
        \<alpha> \<beta> proj I (obs_after obs' is)
        attrs bi'' ss''"
    and val_i: "{(w, m). oVal m w \<in> set o_r}
        = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) `
          (SINCE I (obs_after obs' is) attrs (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is})
                                              (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})
           - SINCE I obs' attrs ooov\<alpha> ooov\<beta>)"
    and mono_i: "SINCE I obs' attrs ooov\<alpha> ooov\<beta>
        \<subseteq> SINCE I (obs_after obs' is) attrs (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is})
                                                (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})"
    and sm_i: "since_cover proj I (final_dn dn is) (obs_after obs' is) (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is}) ss''"
    by blast
  have BsubA: "SINCE I obs attrs ooov\<alpha> ooov\<beta> \<subseteq> SINCE I obs' attrs ooov\<alpha> ooov\<beta>"
    unfolding obs'_def by (rule SINCE_obs_mono[OF wfobs notlit tslo tshi])
  have valset: "{(w, m). Val 1 m w \<in> set (TS tp t # is)} = {(w, m). Val 1 m w \<in> set is}"
               "{(w, m). Val 2 m w \<in> set (TS tp t # is)} = {(w, m). Val 2 m w \<in> set is}" by auto
  have obsafter: "obs_after obs (TS tp t # is) = obs_after obs' is" by (simp add: obs'_def)
  have oval_t: "{(w, m). oVal m w \<in> set out_t} = {(w, m). oVal m w \<in> set vals_t}"
    unfolding outdec using no_oVal_settle by auto
  have valout_t: "{(w, m). oVal m w \<in> set out_t}
      = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) `
        (SINCE I obs' attrs ooov\<alpha> ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>)"
    unfolding oval_t outt by (fastforce simp: image_iff split: prod.splits)
  have allv_t: "\<forall>x \<in> set vals_t. \<exists>j w. x = oVal j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)"
    using outt by (auto simp: image_iff split: prod.splits)
  have telescope: "{(w, m). oVal m w \<in> set out}
      = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) `
        (SINCE I (obs_after obs' is) attrs (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is})
                                            (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})
         - SINCE I obs attrs ooov\<alpha> ooov\<beta>)"
  proof -
    have un: "(SINCE I obs' attrs ooov\<alpha> ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>)
            \<union> (SINCE I (obs_after obs' is) attrs (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is})
                                                     (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})
               - SINCE I obs' attrs ooov\<alpha> ooov\<beta>)
            = SINCE I (obs_after obs' is) attrs (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is})
                                                 (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})
              - SINCE I obs attrs ooov\<alpha> ooov\<beta>"
      using BsubA mono_i by blast
    have "{(w, m). oVal m w \<in> set out}
        = {(w, m). oVal m w \<in> set out_t} \<union> {(w, m). oVal m w \<in> set o_r}"
      unfolding outM(1) by auto
    also have "\<dots> = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) `
        ((SINCE I obs' attrs ooov\<alpha> ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>)
         \<union> (SINCE I (obs_after obs' is) attrs (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is})
                                                  (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})
            - SINCE I obs' attrs ooov\<alpha> ooov\<beta>))"
      by (simp only: valout_t val_i image_Un)
    finally show ?thesis unfolding un .
  qed
  text \<open>\<^bold>\<open>A timestamp is a COMPLETION event.\<close>  It narrows every admissible box, so
    \<^const>\<open>tp_fails\<close> can only become more true, live candidates are retired and the
    completed set grows.  The verdicts it releases go out FIRST and the claim last, and the
    freshness of those verdicts against the OLD completed set is the pinnedness argument: at an
    already completed time-point both the point and each of its live candidates are dated, so the
    window test was decided before the timestamp arrived and the cell was already there.\<close>
  have narrow: "\<And>p. fst (approximate_ts p obs) \<le> fst (approximate_ts p obs')
                   \<and> snd (approximate_ts p obs') \<le> snd (approximate_ts p obs)"
    unfolding obs'_def by (rule approximate_ts_insert_narrow[OF wfobs notlit tslo tshi])
  have wfobs': "wf_obs_seq obs'"
    unfolding obs'_def by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  have monoS: "since_set dn obs I \<subseteq> since_set dn obs' I" by (rule since_set_mono_obs[OF narrow])
  have annt: "announced out_t = newly_since dn obs dn obs' I"
    unfolding outdec announced_append announced_oVal_shape[OF allv_t]
      announced_settle[OF newly_since_finite] by simp
  have step1: "announced out_t \<union> since_set dn obs I = since_set dn obs' I"
    unfolding annt by (rule newly_since_union[OF monoS])
  have fresht: "j \<notin> since_set dn obs I" if oj: "oVal j u \<in> set vals_t" for j u
  proof
    assume "j \<in> since_set dn obs I"
    hence ok: "since_ok dn obs I j" unfolding since_set_def by simp
    from oj outt obtain w where
      wD: "(w, j) \<in> SINCE I obs' attrs ooov\<alpha> ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>"
      by (auto simp: image_iff split: prod.splits)
    have n1: "(w, j) \<in> SINCE I obs' attrs ooov\<alpha> ooov\<beta>" using wD by simp
    have n2: "(w, j) \<notin> SINCE I obs attrs ooov\<alpha> ooov\<beta>" using wD by simp
    show False by (rule since_ok_frozen_TS[OF wfobs' narrow pinh ok n1 n2])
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
      j \<notin> since_set dn obs I \<and> length u = length (sane_union (attrs 1) (attrs 2))"
    using fresht lent by blast
  show ?case
  proof (intro conjI)
    show "announced out \<union> since_set dn obs I
        = since_set (final_dn dn (TS tp t # is)) (obs_after obs (TS tp t # is)) I"
    proof -
      have "announced out \<union> since_set dn obs I
          = announced o_r \<union> (announced out_t \<union> since_set dn obs I)"
        unfolding outM(1) by auto
      also have "\<dots> = announced o_r \<union> since_set dn obs' I" unfolding step1 ..
      also have "\<dots> = since_set (final_dn dn is) (obs_after obs' is) I" by (rule ann_r)
      finally have res: "announced out \<union> since_set dn obs I
          = since_set (final_dn dn is) (obs_after obs' is) I" .
      show ?thesis using res unfolding obsafter by simp
    qed
    show "valid_outputs (since_set dn obs I) (length (sane_union (attrs 1) (attrs 2))) out"
    proof -
      have eqU: "since_set dn obs I \<union> newly_since dn obs dn obs' I = since_set dn obs' I"
        using newly_since_union[OF monoS] by blast
      have r1: "valid_outputs (since_set dn obs I \<union> newly_since dn obs dn obs' I)
                  (length (sane_union (attrs 1) (attrs 2))) o_r"
        unfolding eqU by (rule leg_r)
      have r2: "valid_outputs (since_set dn obs I) (length (sane_union (attrs 1) (attrs 2)))
                  (settle (newly_since dn obs dn obs' I) @ o_r)"
        by (rule settle_legal[OF newly_since_finite newly_since_fresh r1])
      have "valid_outputs (since_set dn obs I) (length (sane_union (attrs 1) (attrs 2)))
              (vals_t @ (settle (newly_since dn obs dn obs' I) @ o_r))"
        by (rule valid_outputs_Val_block[OF r2 valsct novt])
      thus ?thesis unfolding outM(1) outdec by simp
    qed
    show "\<exists>back_index' sats_seqs'.
       M = since_op (final_dn dn (TS tp t # is)) proj I (obs_after obs (TS tp t # is)) attrs back_index' sats_seqs' \<and>
       wf_temporal_gc Temporal.Past
         (since_LB I (final_dn dn (TS tp t # is)) (obs_after obs (TS tp t # is)) (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set (TS tp t # is)}))
         (since_LA I (final_dn dn (TS tp t # is)) (obs_after obs (TS tp t # is)) (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set (TS tp t # is)}))
         (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set (TS tp t # is)})
         (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set (TS tp t # is)})
         \<alpha> \<beta> proj I
         (obs_after obs (TS tp t # is)) attrs back_index' sats_seqs' \<and>
       {(w, m). oVal m w \<in> set out}
         = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) `
           (SINCE I (obs_after obs (TS tp t # is)) attrs
              (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set (TS tp t # is)})
              (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set (TS tp t # is)})
            - SINCE I obs attrs ooov\<alpha> ooov\<beta>) \<and>
       SINCE I obs attrs ooov\<alpha> ooov\<beta>
         \<subseteq> SINCE I (obs_after obs (TS tp t # is)) attrs
              (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set (TS tp t # is)})
              (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set (TS tp t # is)}) \<and>
       since_cover proj I (final_dn dn (TS tp t # is)) (obs_after obs (TS tp t # is)) (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set (TS tp t # is)}) sats_seqs'"
    proof (intro exI[where x=bi''] exI[where x=ss''] conjI)
      show "M = since_op (final_dn dn (TS tp t # is)) proj I (obs_after obs (TS tp t # is)) attrs bi'' ss''"
        using outM(2) Mr_eq unfolding obsafter by simp
      show "wf_temporal_gc Temporal.Past
         (since_LB I (final_dn dn (TS tp t # is)) (obs_after obs (TS tp t # is)) (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set (TS tp t # is)}))
         (since_LA I (final_dn dn (TS tp t # is)) (obs_after obs (TS tp t # is)) (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set (TS tp t # is)}))
         (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set (TS tp t # is)})
         (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set (TS tp t # is)})
         \<alpha> \<beta> proj I
         (obs_after obs (TS tp t # is)) attrs bi'' ss''"
        using wf_i unfolding valset obsafter by simp
      show "{(w, m). oVal m w \<in> set out}
         = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) `
           (SINCE I (obs_after obs (TS tp t # is)) attrs
              (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set (TS tp t # is)})
              (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set (TS tp t # is)})
            - SINCE I obs attrs ooov\<alpha> ooov\<beta>)"
        using telescope unfolding valset obsafter by simp
      show "SINCE I obs attrs ooov\<alpha> ooov\<beta>
         \<subseteq> SINCE I (obs_after obs (TS tp t # is)) attrs
              (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set (TS tp t # is)})
              (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set (TS tp t # is)})"
        using BsubA mono_i unfolding valset obsafter by blast
      show "since_cover proj I (final_dn dn (TS tp t # is)) (obs_after obs (TS tp t # is)) (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set (TS tp t # is)}) ss''"
        using sm_i unfolding valset obsafter by simp
    qed
  qed
next
  case (4 dn attrs k c "is")
  let ?dn2 = "dn(k := tps_insert c (dn k))"
  have wfs4: "wf_temporal_gc Temporal.Past (since_LB I dn obs ooov\<alpha>) (since_LA I dn obs ooov\<alpha>)
      ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs back_index sats_seqs"
    using "4.prems"(1) by simp
  have sm4: "since_cover proj I dn obs ooov\<alpha> sats_seqs" using "4.prems"(1) by simp
  from "4.prems"(2) have vis: "valid_inputs ?dn2 attrs is" by simp
  from "4.prems"(3) have vts': "valid_ts obs is" by simp
  obtain out_c M_c where sc: "step (since_op dn proj I obs attrs back_index sats_seqs) (Stl k c) = (out_c, M_c)"
    by fastforce
  from since_op_step_Stl[OF wfs4 sm4 refl sc "4.prems"(6)]
  obtain bi_c ss_c where Mc: "M_c = since_op ?dn2 proj I obs attrs bi_c ss_c"
    and wfc: "wf_temporal_gc Temporal.Past (since_LB I ?dn2 obs ooov\<alpha>) (since_LA I ?dn2 obs ooov\<alpha>)
        ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs bi_c ss_c"
    and smc: "since_cover proj I ?dn2 obs ooov\<alpha> ss_c"
    and outc: "out_c = settle (newly_since dn obs ?dn2 obs I)" by blast
  obtain o_r M_r where sr: "steps (since_op ?dn2 proj I obs attrs bi_c ss_c) is = (o_r, M_r)" by fastforce
  have outM: "out = out_c @ o_r" "M = M_r"
    using "4.prems"(4) sc Mc sr unfolding steps_Cons by (auto simp: split_beta)
  have pint: "pinned_ins ?dn2 obs is" using "4.prems"(5) by simp
  note IH = 4(1)[OF conjI[OF wfc smc] vis vts' sr pint "4.prems"(6)]
  from IH have ann_r: "announced o_r \<union> since_set ?dn2 obs I
      = since_set (final_dn ?dn2 is) (obs_after obs is) I" by blast
  from IH have leg_r: "valid_outputs (since_set ?dn2 obs I)
      (length (sane_union (attrs 1) (attrs 2))) o_r" by blast
  have dnfin: "final_dn dn (Stl k c # is) = final_dn ?dn2 is" by simp
  have valset: "{(w, m). Val 1 m w \<in> set (Stl k c # is)} = {(w, m). Val 1 m w \<in> set is}"
               "{(w, m). Val 2 m w \<in> set (Stl k c # is)} = {(w, m). Val 2 m w \<in> set is}" by auto
  have obsafter: "obs_after obs (Stl k c # is) = obs_after obs is" by simp
  text \<open>\<^bold>\<open>The claim branch emits a claim and no verdict.\<close>  A \<^const>\<open>Since\<close>
    verdict has no completion gate in its \<open>ooomon\<close> clause, so a child's claim never creates
    one; what it does is DISCHARGE window obligations, which is a pure growth of the completed set
    and hence a pure announcement.\<close>
  have monoS: "since_set dn obs I \<subseteq> since_set ?dn2 obs I"
    by (rule since_set_mono_dn[OF set_of_fun_upd_mono set_of_fun_upd_mono])
  have annc: "announced out_c = newly_since dn obs ?dn2 obs I"
    unfolding outc by (rule announced_settle[OF newly_since_finite])
  have step1: "announced out_c \<union> since_set dn obs I = since_set ?dn2 obs I"
    unfolding annc by (rule newly_since_union[OF monoS])
  have newconj: "announced out \<union> since_set dn obs I
      = since_set (final_dn dn (Stl k c # is)) (obs_after obs (Stl k c # is)) I"
  proof -
    have "announced out \<union> since_set dn obs I
        = announced o_r \<union> (announced out_c \<union> since_set dn obs I)"
      unfolding outM(1) by auto
    also have "\<dots> = announced o_r \<union> since_set ?dn2 obs I" unfolding step1 ..
    also have "\<dots> = since_set (final_dn ?dn2 is) (obs_after obs is) I" by (rule ann_r)
    finally show ?thesis unfolding dnfin obsafter .
  qed
  have legconj: "valid_outputs (since_set dn obs I) (length (sane_union (attrs 1) (attrs 2))) out"
  proof -
    have eqU: "since_set dn obs I \<union> newly_since dn obs ?dn2 obs I = since_set ?dn2 obs I"
      using newly_since_union[OF monoS] by blast
    have r1: "valid_outputs (since_set dn obs I \<union> newly_since dn obs ?dn2 obs I)
                (length (sane_union (attrs 1) (attrs 2))) o_r"
      unfolding eqU by (rule leg_r)
    show ?thesis unfolding outM(1) outc
      by (rule settle_legal[OF newly_since_finite newly_since_fresh r1])
  qed
  show ?case
  proof (intro conjI)
    show "announced out \<union> since_set dn obs I
        = since_set (final_dn dn (Stl k c # is)) (obs_after obs (Stl k c # is)) I"
      by (rule newconj)
    show "valid_outputs (since_set dn obs I) (length (sane_union (attrs 1) (attrs 2))) out"
      by (rule legconj)
    show "\<exists>back_index' sats_seqs'.
       M = since_op (final_dn dn (Stl k c # is)) proj I (obs_after obs (Stl k c # is)) attrs back_index' sats_seqs' \<and>
       wf_temporal_gc Temporal.Past
         (since_LB I (final_dn dn (Stl k c # is)) (obs_after obs (Stl k c # is)) (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set (Stl k c # is)}))
         (since_LA I (final_dn dn (Stl k c # is)) (obs_after obs (Stl k c # is)) (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set (Stl k c # is)}))
         (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set (Stl k c # is)})
         (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set (Stl k c # is)})
         \<alpha> \<beta> proj I
         (obs_after obs (Stl k c # is)) attrs back_index' sats_seqs' \<and>
       {(w, m). oVal m w \<in> set out}
         = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) `
           (SINCE I (obs_after obs (Stl k c # is)) attrs
              (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set (Stl k c # is)})
              (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set (Stl k c # is)})
            - SINCE I obs attrs ooov\<alpha> ooov\<beta>) \<and>
       SINCE I obs attrs ooov\<alpha> ooov\<beta>
         \<subseteq> SINCE I (obs_after obs (Stl k c # is)) attrs
              (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set (Stl k c # is)})
              (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set (Stl k c # is)}) \<and>
       since_cover proj I (final_dn dn (Stl k c # is)) (obs_after obs (Stl k c # is)) (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set (Stl k c # is)}) sats_seqs'"
    proof -
      have ovaleq: "{(w, m). oVal m w \<in> set out} = {(w, m). oVal m w \<in> set o_r}"
        unfolding outM(1) outc using no_oVal_settle by auto
      show ?thesis using IH unfolding ovaleq dnfin valset obsafter outM(2) by blast
    qed
  qed
qed

section \<open>The \<open>step_ok\<close> obligation\<close>

text \<open>The completed set is computed exactly: the failure guard of the operator is the one of the
  specification, by \<open>tp_fails_all_gaps\<close> (TemporalCommon).\<close>

lemma since_ok_compl_set:
  assumes refl: "obs_reflects \<pi> obs"
      and d1: "set_of (dn 1) = compl_set \<pi> \<alpha>"
      and d2: "set_of (dn 2) = compl_set \<pi> \<beta>"
  shows "since_set dn obs I = compl_set \<pi> (Since \<alpha> I \<beta>)"
  unfolding since_set_def since_ok_def covered_def tp_fails_all_gaps[OF refl] d1 d2 by auto
text \<open>Every tuple a \<^const>\<open>SINCE\<close> cell carries comes from the BETA set, so the output
  permutation is only ever applied at beta arity -- which is what makes it invertible
  (\<open>perm_tuple_cancel\<close>) and hence the image faithful.  Without that the verdict conjunct of
  \<open>step_ok\<close> would not follow: the batch theorem produces the image of a set DIFFERENCE, and
  the specification is a difference of IMAGES, and those agree only under injectivity.\<close>

lemma SINCE_fst_in_B: "(w, m) \<in> SINCE I obs attrs A B \<Longrightarrow> \<exists>j. (w, j) \<in> B"
  by (auto simp: SINCE_def)

text \<open>\<^bold>\<open>The obligation, with all three conjuncts carrying content.\<close>  The verdict
  conjunct is unchanged: the batch gives the image of a difference of \<^const>\<open>SINCE\<close>
  sets, the spec bridge turns each into a \<^const>\<open>oooverdicts\<close> set, and injectivity of the
  output permutation moves the image inside the difference.  \<^const>\<open>announced\<close> tokens do
  not disturb it, since a claim carries no \<^const>\<open>oVal\<close>.

  The other two are the completion channel.  Both read \<^const>\<open>since_set\<close> as the
  operator-side name of \<^const>\<open>compl_set\<close>, at \<open>\<pi>\<close> through the invariant's
  channel couplings and at \<open>\<pi>'\<close> through \<open>chann1\<close>/\<open>chann2\<close>.

  \<^bold>\<open>Two hypotheses are new and both are honest additions, not weakenings.\<close>
  \<open>chann1\<close>/\<open>chann2\<close> are needed because \<open>merge1\<close>/\<open>merge2\<close>
  speak only about VERDICTS: nothing in \<^const>\<open>valid_inputs\<close> relates an incoming claim
  range to a child's specification, so where the children's completed sets ended up has to be said.
  \<^const>\<open>pinned_ins\<close> is the datedness of the decided time-points, discussed at the batch
  theorem.  Both are already established at the single call site, the former as the
  \<open>fin1\<close>/\<open>fin2\<close> pair that rebuilds the invariant at \<open>\<pi>'\<close>, the
  latter by \<open>pinned_ins_no_TS\<close> from the same facts \<open>valid_ts_no_TS\<close> consumes.

  The merged-stream side conditions are the same two every binary range operator takes
  (\<open>merge1\<close>/\<open>merge2\<close>), plus child monotonicity, exactly as
  \<open>join_op_step_ok\<close>.  \<open>refl'\<close> is the temporal addition: the spec at
  \<open>\<pi>'\<close> is read on the observation sequence the batch ENDS with, so that sequence has to
  reflect \<open>\<pi>'\<close> -- which it does, because the wire hands this operator an
  \<^const>\<open>TS\<close> for exactly the timestamps the trace records.\<close>

theorem since_op_step_ok:
  assumes wf:      "wf_since \<pi> \<alpha> \<beta> dn proj I obs attrs back_index sats"
      and steps:   "steps (since_op dn proj I obs attrs back_index sats) is = (out, M)"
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
  shows "step_ok \<pi> \<pi>' out (Since \<alpha> I \<beta>)"
proof -
  note core = wf_sinceD_core[OF wf]
  note sm = wf_sinceD_sats[OF wf]
  from core[unfolded wf_temporal_gc_Past_unfold] have a1: "attrs (1 :: 2) = fv_tra \<alpha>"
    and a2: "attrs (2 :: 2) = fv_tra \<beta>" by blast+
  have fvS: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>" by (rule wf_temporal_shapeD_fv[OF wf_sinceD_shape[OF wf]])
  have d2: "distinct (attrs (2 :: 2))" using a2 by simp
  have refl: "obs_reflects \<pi> obs" using wf_temporal_shapeD_obs[OF wf_sinceD_shape[OF wf]] by blast
  have dn1: "set_of (dn 1) = compl_set \<pi> \<alpha>" and dn2: "set_of (dn 2) = compl_set \<pi> \<beta>"
    using wf_temporal_shapeD_dn[OF wf_sinceD_shape[OF wf]] by blast+
  let ?P = "\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)"
  let ?obs' = "obs_after obs is"
  have wfobs: "wf_obs_seq obs" using wf_temporal_shapeD_obs[OF wf_sinceD_shape[OF wf]] by blast
  note batch = since_op_steps[OF conjI[OF core sm] legal legalts steps pin wfobs]
  have unio: "announced out \<union> since_set dn obs I
            = since_set (final_dn dn is) ?obs' I" using batch by blast
  have legb: "valid_outputs (since_set dn obs I)
                (length (sane_union (attrs 1) (attrs 2))) out" using batch by blast
  from batch obtain bi' ss' where
        vd: "{(v, i). oVal i v \<in> set out}
           = ?P ` (SINCE I ?obs' attrs (oooverdicts \<pi> \<alpha> \<union> {(v, i). Val 1 i v \<in> set is})
                                       (oooverdicts \<pi> \<beta> \<union> {(v, i). Val 2 i v \<in> set is})
                  - SINCE I obs attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>))"
    and sub: "SINCE I obs attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)
            \<subseteq> SINCE I ?obs' attrs (oooverdicts \<pi> \<alpha> \<union> {(v, i). Val 1 i v \<in> set is})
                                     (oooverdicts \<pi> \<beta> \<union> {(v, i). Val 2 i v \<in> set is})"
    by blast
  text \<open>The two channels' incoming batches complete the children's verdict sets, which is what
    turns the operator-level \<^const>\<open>SINCE\<close> arguments into specification sets.\<close>
  have A: "oooverdicts \<pi> \<alpha> \<union> {(v, i). Val (1 :: 2) i v \<in> set is} = oooverdicts \<pi>' \<alpha>"
    unfolding merge1 using mono1 by blast
  have B: "oooverdicts \<pi> \<beta> \<union> {(v, i). Val (2 :: 2) i v \<in> set is} = oooverdicts \<pi>' \<beta>"
    unfolding merge2 using mono2 by blast
  have vd': "{(v, i). oVal i v \<in> set out}
           = ?P ` (SINCE I ?obs' attrs (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>)
                  - SINCE I obs attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>))"
    using vd unfolding A B .
  have sub': "SINCE I obs attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)
            \<subseteq> SINCE I ?obs' attrs (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>)"
    using sub unfolding A B .
  have setsu: "set (sane_union (attrs 1) (attrs 2)) = set (attrs 2)"
    using fvS a1 a2 by auto
  have subattr: "set (attrs 2) \<subseteq> set (sane_union (attrs 1) (attrs 2))" using setsu by simp
  have lenS: "length w = length (attrs 2)"
    if mem: "(w, m) \<in> SINCE I ?obs' attrs (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>)" for w m
  proof -
    obtain j where j: "(w, j) \<in> oooverdicts \<pi>' \<beta>" using SINCE_fst_in_B[OF mem] by blast
    have "length w = length (fv_tra \<beta>)" by (rule oooverdicts_length[OF j])
    thus ?thesis unfolding a2 .
  qed
  have injP: "inj_on ?P (SINCE I ?obs' attrs (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>))"
    by (rule inj_on_perm_pair[OF d2 subattr lenS])
  have imdiff: "?P ` (SINCE I ?obs' attrs (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>)
                     - SINCE I obs attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>))
              = ?P ` SINCE I ?obs' attrs (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>)
              - ?P ` SINCE I obs attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)"
    by (rule inj_on_image_set_diff[OF injP _ sub']) blast
  have spec: "oooverdicts \<pi>' (Since \<alpha> I \<beta>)
            = ?P ` SINCE I ?obs' attrs (oooverdicts \<pi>' \<alpha>) (oooverdicts \<pi>' \<beta>)"
    by (rule oooverdicts_Since_SINCE[OF refl' fvS a1 a2])
  have spec0: "oooverdicts \<pi> (Since \<alpha> I \<beta>)
             = ?P ` SINCE I obs attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)"
    by (rule oooverdicts_Since_SINCE[OF refl fvS a1 a2])
  have fvSince: "fv_tra (Since \<alpha> I \<beta>) = sane_union (attrs 1) (attrs 2)"
    unfolding a1 a2 by (simp add: fv_tra_def)
  text \<open>\<^bold>\<open>The completion half, now with content.\<close>  The two ends of the step are read
    through the same bridge: at \<open>\<pi>\<close> from the invariant's channel couplings, at
    \<open>\<pi>'\<close> from \<open>chann1\<close>/\<open>chann2\<close>, which is what those two hypotheses
    exist for -- the merge hypotheses speak only about VERDICTS and say nothing about where the
    children's completed sets ended up.  The batch delivers the UNION equation; legality delivers
    the disjointness that turns a union into a difference, so it has to be in hand first.\<close>
  have S0: "since_set dn obs I = compl_set \<pi> (Since \<alpha> I \<beta>)"
    by (rule since_ok_compl_set[OF refl dn1 dn2])
  have S1: "since_set (final_dn dn is) ?obs' I = compl_set \<pi>' (Since \<alpha> I \<beta>)"
    by (rule since_ok_compl_set[OF refl' chann1 chann2])
  have legal': "valid_outputs (compl_set \<pi> (Since \<alpha> I \<beta>)) (length (fv_tra (Since \<alpha> I \<beta>))) out"
    using legb unfolding S0 fvSince .
  have disj: "announced out \<inter> compl_set \<pi> (Since \<alpha> I \<beta>) = {}"
    using announced_fresh[OF legal'] .
  show ?thesis unfolding step_ok_def
  proof (intro conjI)
    show "{(v, i). oVal i v \<in> set out} = oooverdicts \<pi>' (Since \<alpha> I \<beta>) - oooverdicts \<pi> (Since \<alpha> I \<beta>)"
      unfolding vd' imdiff spec spec0 ..
    show "announced out = compl_set \<pi>' (Since \<alpha> I \<beta>) - compl_set \<pi> (Since \<alpha> I \<beta>)"
      using unio disj unfolding S0 S1 by blast
    show "valid_outputs (compl_set \<pi> (Since \<alpha> I \<beta>)) (length (fv_tra (Since \<alpha> I \<beta>))) out"
      by (rule legal')
  qed
qed

end
