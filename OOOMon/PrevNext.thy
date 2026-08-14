(*  Prev and Next as ONE mode-parametric operator.

    They differ only in which neighbour they read: Prev at i reads i-1, Next at i reads i+1.  So a
    verdict arriving at time-point tp is destined for tp+1 (Prev) or tp-1 (Next), and everything
    else -- the pending list, the interval test, the garbage collection -- is shared.  The prefix
    development made the same choice (a single special_op) and splitting them here
    would duplicate every lemma for nothing.

    GC IS LOAD-BEARING, not an optimisation.  A pending verdict fires only when both timestamps are
    known AND the interval test holds; one whose test FAILS never fires.  Without the collection on
    Cmp every such verdict would sit in the pending list forever.  This is exactly the collection
    the prefix operator does on Adv, retriggered on Cmp and driven by the child's completed set
    instead of a watermark.
*)

theory PrevNext
  imports OpsCommon Temporal
begin

section \<open>Where a verdict is destined, and when it is decidable\<close>

text \<open>\<open>past\<close> selects the operator: True is \<^const>\<open>Prev\<close>, False is \<^const>\<open>Next\<close>.
  A \<open>Next\<close> verdict at time-point 0 has no destination and is discarded.\<close>

definition tgt :: "bool \<Rightarrow> tp \<Rightarrow> tp" where
  "tgt past tp = (if past then Suc tp else tp - 1)"

text \<open>The two time-points whose timestamps the interval test reads, in order.  For \<open>Prev\<close>
  the destination is the later one; for \<open>Next\<close> it is the earlier one.\<close>

definition tlo :: "bool \<Rightarrow> tp \<Rightarrow> tp" where "tlo past tp = (if past then tp else tp - 1)"
definition thi :: "bool \<Rightarrow> tp \<Rightarrow> tp" where "thi past tp = (if past then Suc tp else tp)"

text \<open>The interval test is the PROVEN one: \<^const>\<open>tp_qualifies\<close> over an
  \<open>obs_seq\<close>, which is what the prefix operator uses.  It is stated on
  \<^const>\<open>approximate_ts\<close> BOUNDS, so it says the test is DETERMINED by what is known, not
  that two exact timestamps happen to satisfy it.

  Carrying an \<open>obs_seq\<close> rather than a plain \<open>tp \<rightharpoonup> nat\<close> map is
  what makes this well behaved: \<^const>\<open>insert_into_obsseq\<close> SPLITS an interval at the
  inserted point instead of overwriting a map entry, and \<open>insert_into_obsseq_refines\<close>
  says the ts bounds only ever narrow.  Note that \<open>approximate_ts_mono\<close> is a DIFFERENT
  statement -- monotonicity in the time-point index, not under insertion -- and does not give this.

  The refinement lemma carries hypotheses (the sequence well formed, the point not already a
  \<open>Literal\<close>, the timestamp inside the current bounds), so a decision is stable only for
  CONSISTENT insertions.  The batch statements below sidestep this entirely rather than assuming it:
  the wire hands this operator at most ONE timestamp per event and hands it FIRST
  (\<open>ii\<close> yields \<open>[TS i t]\<close> or \<open>[]\<close>, and \<open>oi\<close> never yields a
  TS at all), so the relayed batch that follows carries a CONSTANT observation sequence.\<close>

definition qualifies :: "bool \<Rightarrow> \<I> \<Rightarrow> obs_seq \<Rightarrow> tp \<Rightarrow> bool" where
  "qualifies past I obs tp = tp_qualifies I obs (tlo past tp) (thi past tp)"

section \<open>The operator's observation sequence against the trace\<close>

text \<open>The operator tests intervals on its own \<open>obs_seq\<close>; the specification tests them on
  the trace's \<^const>\<open>lower\<close> and \<^const>\<open>upper\<close>.  This is the clause that ties the
  two together, and it is the range analogue of \<open>obs_reflects_trace\<close>
  (\<open>Temporal.thy\<close>) with the two \<^const>\<open>Literal\<close> clauses dropped: the bridge below
  reads only the bounds.

  It is stated as an EQUALITY rather than the containment the bridge strictly needs, because it IS
  an equality: the wire relays an \<open>TS\<close> for exactly the timestamps the trace records
  (\<open>ii (pTS i t) = [TS i t]\<close>), so the operator's observation sequence knows neither more
  nor less than the trace does.  The \<open>< rlength\<close> restriction in
  \<^const>\<open>upper\<close> removes nothing, since a time-point beyond the recorded prefix has no
  timestamp to contribute.\<close>

definition obs_reflects :: "'a rtrace \<Rightarrow> obs_seq \<Rightarrow> bool" where
  "obs_reflects \<pi> obs \<longleftrightarrow>
     (\<forall>k t. r\<tau> \<pi> k = Some t \<longrightarrow> find (inside_tp k) obs = Some (Literal k t)) \<and>
     (\<forall>k t. find (inside_tp k) obs = Some (Literal k t) \<longrightarrow> r\<tau> \<pi> k = Some t) \<and>
     (\<forall>k. approximate_ts k obs = (lower \<pi> k, upper \<pi> k))"

text \<open>The bridge, an IFF.  Transferred from \<open>tp_qualifies_window\<close>
  (\<open>Temporal.thy\<close>), whose proof reads only two things: that
  \<^const>\<open>approximate_ts\<close> IS the bound pair, and that the bounds are non-empty
  (\<open>lower_le_upper\<close>).  Both hold here, so the argument carries over unchanged.

  Left to right is what SOUNDNESS of the operator needs -- an emitted verdict really does satisfy
  the specification's condition.  Right to left is what COMPLETENESS needs -- a time-point the
  specification decides is one the operator does fire on, rather than leaving pending forever.\<close>

lemma tp_qualifies_window:
  assumes refl: "obs_reflects \<pi> obs"
  shows "tp_qualifies I obs j i \<longleftrightarrow>
         (i = j \<and> mem 0 I) \<or>
         (\<forall>t t'. lower \<pi> i \<le> t \<longrightarrow> enat t \<le> upper \<pi> i \<longrightarrow>
                 lower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> j \<longrightarrow> mem (t - t') I)"
proof -
  have ats: "\<And>k. approximate_ts k obs = (lower \<pi> k, upper \<pi> k)"
    using refl unfolding obs_reflects_def by simp
  have q_alt: "tp_qualifies I obs j i \<longleftrightarrow>
     (i = j \<and> mem 0 I) \<or>
     ((left I = 0 \<or> upper \<pi> j + enat (left I) \<le> enat (lower \<pi> i))
      \<and> upper \<pi> i \<le> enat (lower \<pi> j) + right I)"
    unfolding tp_qualifies_def ats by simp
  have nei: "enat (lower \<pi> i) \<le> upper \<pi> i" by (rule lower_le_upper)
  have nej: "enat (lower \<pi> j) \<le> upper \<pi> j" by (rule lower_le_upper)
  show ?thesis
  proof
    assume q: "tp_qualifies I obs j i"
    from q q_alt consider (diag) "i = j" "mem 0 I"
      | (box) "left I = 0 \<or> upper \<pi> j + enat (left I) \<le> enat (lower \<pi> i)"
              "upper \<pi> i \<le> enat (lower \<pi> j) + right I" by blast
    thus "(i = j \<and> mem 0 I) \<or>
          (\<forall>t t'. lower \<pi> i \<le> t \<longrightarrow> enat t \<le> upper \<pi> i \<longrightarrow>
                  lower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> j \<longrightarrow> mem (t - t') I)"
    proof cases
      case diag thus ?thesis by blast
    next
      case box
    have "\<forall>t t'. lower \<pi> i \<le> t \<longrightarrow> enat t \<le> upper \<pi> i \<longrightarrow>
                 lower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> j \<longrightarrow> mem (t - t') I"
    proof (intro allI impI)
      fix t t' assume ti: "lower \<pi> i \<le> t" and tiu: "enat t \<le> upper \<pi> i"
        and tj: "lower \<pi> j \<le> t'" and tju: "enat t' \<le> upper \<pi> j"
      have R: "enat (t - t') \<le> right I"
      proof -
        have "enat t \<le> enat (lower \<pi> j) + right I" using tiu box(2) by (meson order_trans)
        hence "enat (t - lower \<pi> j) \<le> right I" by (cases "right I") auto
        moreover have "t - t' \<le> t - lower \<pi> j" using tj by (simp add: diff_le_mono2)
        ultimately show ?thesis by (meson enat_ord_simps(1) order_trans)
      qed
      have L: "left I \<le> t - t'"
      proof (cases "left I = 0")
        case True thus ?thesis by simp
      next
        case False
        hence "upper \<pi> j + enat (left I) \<le> enat (lower \<pi> i)" using box(1) by auto
        then obtain u where uj: "upper \<pi> j = enat u" and ul: "u + left I \<le> lower \<pi> i"
          by (cases "upper \<pi> j") auto
        have "t' \<le> u" using tju uj by simp
        thus ?thesis using ul ti by simp
      qed
      show "mem (t - t') I" using L R by simp
    qed
    thus ?thesis by blast
    qed
  next
    assume W0: "(i = j \<and> mem 0 I) \<or>
         (\<forall>t t'. lower \<pi> i \<le> t \<longrightarrow> enat t \<le> upper \<pi> i \<longrightarrow>
                 lower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> j \<longrightarrow> mem (t - t') I)"
    show "tp_qualifies I obs j i"
    proof (cases "i = j \<and> mem 0 I")
      case True thus ?thesis unfolding tp_qualifies_def by blast
    next
      case ndiag: False
    with W0 have W: "\<forall>t t'. lower \<pi> i \<le> t \<longrightarrow> enat t \<le> upper \<pi> i \<longrightarrow>
                 lower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> j \<longrightarrow> mem (t - t') I" by blast
    have R: "upper \<pi> i \<le> enat (lower \<pi> j) + right I"
    proof (rule ccontr)
      assume nr: "\<not> upper \<pi> i \<le> enat (lower \<pi> j) + right I"
      then obtain r where rI: "right I = enat r" by (cases "right I") auto
      have "\<exists>t. lower \<pi> i \<le> t \<and> enat t \<le> upper \<pi> i \<and> lower \<pi> j + r < t"
      proof (cases "upper \<pi> i")
        case (enat u)
        have "lower \<pi> j + r < u" using nr rI enat by simp
        moreover have "lower \<pi> i \<le> u" using nei enat by simp
        ultimately show ?thesis using enat by (intro exI[of _ u]) simp
      next
        case infinity
        show ?thesis
          by (intro exI[of _ "max (lower \<pi> i) (lower \<pi> j + r + 1)"]) (simp add: infinity)
      qed
      then obtain t where t1: "lower \<pi> i \<le> t" and t2: "enat t \<le> upper \<pi> i"
        and t3: "lower \<pi> j + r < t" by blast
      have "mem (t - lower \<pi> j) I" using W[rule_format, OF t1 t2 order_refl nej] .
      hence "t - lower \<pi> j \<le> r" using rI by simp
      thus False using t3 by simp
    qed
    have L: "left I = 0 \<or> upper \<pi> j + enat (left I) \<le> enat (lower \<pi> i)"
    proof (cases "left I = 0")
      case True thus ?thesis by simp
    next
      case False
      have "upper \<pi> j + enat (left I) \<le> enat (lower \<pi> i)"
      proof (cases "upper \<pi> j")
        case infinity
        let ?t = "max (lower \<pi> j) (lower \<pi> i)"
        have "mem (lower \<pi> i - ?t) I"
          using W[rule_format, OF order_refl nei, of ?t] by (simp add: infinity)
        hence "left I \<le> lower \<pi> i - ?t" by simp
        hence "left I = 0" by simp
        thus ?thesis using False by simp
      next
        case (enat u)
        have lju: "lower \<pi> j \<le> u" using nej enat by simp
        have "mem (lower \<pi> i - u) I"
          using W[rule_format, OF order_refl nei lju] enat by simp
        hence "left I \<le> lower \<pi> i - u" by simp
        hence "u + left I \<le> lower \<pi> i" using False by simp
        thus ?thesis using enat by simp
      qed
      thus ?thesis by simp
    qed
    show ?thesis using L R q_alt by simp
    qed
  qed
qed

text \<open>Preservation across a timestamp, PORTED VERBATIM from
  \<open>the prefix development,296\<close> rather than re-proved.  That development already
  states this over \<^const>\<open>lower\<close>/\<^const>\<open>upper\<close> on the same
  \<open>'a rtrace\<close>, so only the hypothesis plumbing changes: where it reads the bounds and the
  freshness off its own \<open>extend_rt\<close>, this reads them off the
  \<^const>\<open>r\<tau>\<close> equation, \<open>lower_add_ts\<close>/\<open>upper_add_ts\<close> and
  \<open>new_ts_within_bounds\<close>.

  This is why \<^const>\<open>obs_reflects\<close> keeps the two \<^const>\<open>Literal\<close> clauses
  above even though the interval bridge reads only the third: the \<open>notlit\<close> side condition
  of the insertion lemmas is derived FROM them.  Dropping them would make this unprovable.\<close>

lemma obs_reflects_TS_conditions:
  assumes refl: "obs_reflects \<pi> obs" and wfobs: "wf_obs_seq obs"
      and tau: "\<And>j. r\<tau> \<pi>' j = (if j = tp then Some t else r\<tau> \<pi> j)"
      and vnone: "r\<tau> \<pi> tp = None"
      and len: "rlength \<pi> \<le> rlength \<pi>'"
  shows "(\<forall>u. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp u)
       \<and> fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> t
       \<and> enat t \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
proof -
  have B: "\<And>k u. find (inside_tp k) obs = Some (Literal k u) \<Longrightarrow> r\<tau> \<pi> k = Some u"
    and C: "\<And>k. approximate_ts k obs = (lower \<pi> k, upper \<pi> k)"
    using refl unfolding obs_reflects_def by blast+
  have vlo: "lower \<pi> tp \<le> t" and vhi: "enat t \<le> upper \<pi> tp"
    using new_ts_within_bounds[OF tau vnone len] by simp_all
  have idx: "obs ! (find_index_obs tp compare_tp obs) = obs_cover tp obs"
    by (rule find_index_obs_cover[OF wfobs])
  have cvm: "obs_cover tp obs \<in> set obs" and cvi: "inside_tp tp (obs_cover tp obs)"
    using obs_cover_mem_inside[OF wfobs] by auto
  have cvr: "to_ts_range (obs_cover tp obs) = (lower \<pi> tp, upper \<pi> tp)"
    using approximate_ts_cover[OF wfobs cvi cvm] C[of tp] by simp
  have notlit: "\<forall>u. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp u"
  proof (intro allI notI)
    fix u assume "obs ! (find_index_obs tp compare_tp obs) = Literal tp u"
    hence "obs_cover tp obs = Literal tp u" using idx by simp
    hence "find (inside_tp tp) obs = Some (Literal tp u)" using wf_obs_seq_find[OF wfobs] by simp
    hence "r\<tau> \<pi> tp = Some u" by (rule B)
    thus False using vnone by simp
  qed
  have tslo: "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> t"
    using idx cvr vlo by simp
  have tshi: "enat t \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
    using idx cvr vhi by simp
  show ?thesis using notlit tslo tshi by blast
qed

lemma obs_reflects_TS:
  assumes refl: "obs_reflects \<pi> obs" and wfobs: "wf_obs_seq obs"
      and tau: "\<And>j. r\<tau> \<pi>' j = (if j = tp then Some t else r\<tau> \<pi> j)"
      and vnone: "r\<tau> \<pi> tp = None"
      and len: "rlength \<pi> \<le> rlength \<pi>'"
  shows "obs_reflects \<pi>' (insert_into_obsseq tp t obs)"
proof -
  let ?cv = "obs_cover tp obs"
  let ?obs' = "insert_into_obsseq tp t obs"
  have A: "\<And>k u. r\<tau> \<pi> k = Some u \<Longrightarrow> find (inside_tp k) obs = Some (Literal k u)"
    and B: "\<And>k u. find (inside_tp k) obs = Some (Literal k u) \<Longrightarrow> r\<tau> \<pi> k = Some u"
    and C: "\<And>k. approximate_ts k obs = (lower \<pi> k, upper \<pi> k)"
    using refl unfolding obs_reflects_def by blast+
  have vlo: "lower \<pi> tp \<le> t" and vhi: "enat t \<le> upper \<pi> tp"
    using new_ts_within_bounds[OF tau vnone len] by simp_all
  have nl: "\<And>u. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp u"
    and lo: "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> t"
    and hi: "enat t \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
    using obs_reflects_TS_conditions[OF refl wfobs tau vnone len] by blast+
  have idx: "obs ! (find_index_obs tp compare_tp obs) = ?cv" by (rule find_index_obs_cover[OF wfobs])
  have cvm: "?cv \<in> set obs" and cvi: "inside_tp tp ?cv" using obs_cover_mem_inside[OF wfobs] by auto
  have cvr: "to_ts_range ?cv = (lower \<pi> tp, upper \<pi> tp)"
    using approximate_ts_cover[OF wfobs cvi cvm] C[of tp] by simp

  have wlo: "\<And>m. lower \<pi>' m = (if tp \<le> m then max (lower \<pi> m) t else lower \<pi> m)"
    using lower_add_ts[OF tau vnone] .
  have wup: "\<And>m. upper \<pi>' m = (if m \<le> tp then min (upper \<pi> m) (enat t) else upper \<pi> m)"
    using upper_add_ts[OF tau vnone len] .
  have A': "\<And>k u. r\<tau> \<pi>' k = Some u \<Longrightarrow> find (inside_tp k) ?obs' = Some (Literal k u)"
  proof -
    fix k u assume ku: "r\<tau> \<pi>' k = Some u"
    show "find (inside_tp k) ?obs' = Some (Literal k u)"
    proof (cases "k = tp")
      case True
      have "u = t" using ku tau True by simp
      thus ?thesis using insert_cover_at[OF wfobs nl lo hi] True by simp
    next
      case False
      have old: "r\<tau> \<pi> k = Some u" using ku tau False by simp
      have fk: "find (inside_tp k) obs = Some (Literal k u)" by (rule A[OF old])
      have memk: "Literal k u \<in> set obs" using fk by (metis find_Some_iff nth_mem)
      have nik: "\<not> inside_tp k ?cv"
      proof
        assume "inside_tp k ?cv"
        hence "Literal k u = ?cv" by (intro cover_entry_unique[OF wfobs memk cvm]) simp_all
        hence "inside_tp tp (Literal k u)" using cvi by simp
        thus False using False by simp
      qed
      show ?thesis using insert_cover_preserve[OF wfobs nl lo hi nik] fk by simp
    qed
  qed
  have B': "\<And>k u. find (inside_tp k) ?obs' = Some (Literal k u) \<Longrightarrow> r\<tau> \<pi>' k = Some u"
  proof -
    fix k u assume F: "find (inside_tp k) ?obs' = Some (Literal k u)"
    show "r\<tau> \<pi>' k = Some u"
    proof (cases "k = tp")
      case True
      have "Some (Literal tp t) = Some (Literal k u)"
        using insert_cover_at[OF wfobs nl lo hi] F True by simp
      thus ?thesis using tau True by simp
    next
      case False
      show ?thesis
      proof (cases "inside_tp k ?cv")
        case ik: True
        show ?thesis
        proof (cases "k < tp")
          case True
          have "find (inside_tp k) ?obs' = Some (Interval (obs_start ?cv) (fst (to_ts_range ?cv)) (tp - 1) t)"
            by (rule insert_cover_inside_lt[OF wfobs nl lo hi ik True])
          thus ?thesis using F by simp
        next
          case fls: False
          have kgt: "tp < k" using fls False by simp
          have "\<forall>u'. find (inside_tp k) ?obs' \<noteq> Some (Literal k u')"
            using insert_cover_inside_gt[OF wfobs nl lo hi ik kgt] by blast
          thus ?thesis using F by blast
        qed
      next
        case nik: False
        have "find (inside_tp k) obs = Some (Literal k u)"
          using insert_cover_preserve[OF wfobs nl lo hi nik] F by simp
        hence "r\<tau> \<pi> k = Some u" by (rule B)
        thus ?thesis using tau False by simp
      qed
    qed
  qed
  have C': "\<And>k. approximate_ts k ?obs' = (lower \<pi>' k, upper \<pi>' k)"
  proof -
    fix k
    show "approximate_ts k ?obs' = (lower \<pi>' k, upper \<pi>' k)"
    proof (cases "k = tp")
      case True
      have "find (inside_tp tp) ?obs' = Some (Literal tp t)" by (rule insert_cover_at[OF wfobs nl lo hi])
      hence l: "approximate_ts tp ?obs' = (t, enat t)"
        by (simp add: approximate_ts_def del: inside_tp.simps)
      have ilo: "lower \<pi>' tp = t" using wlo[of tp] vlo by (simp add: max_absorb2)
      have rup: "upper \<pi>' tp = enat t" using wup[of tp] vhi by (simp add: min_absorb2)
      show ?thesis using l ilo rup True by simp
    next
      case kne: False
      show ?thesis
      proof (cases "inside_tp k ?cv")
        case ik: True
        have samewin: "lower \<pi> k = lower \<pi> tp \<and> upper \<pi> k = upper \<pi> tp"
          using approximate_ts_cover[OF wfobs ik cvm] C[of k] cvr by simp
        show ?thesis
        proof (cases "k < tp")
          case True
          have "find (inside_tp k) ?obs' = Some (Interval (obs_start ?cv) (fst (to_ts_range ?cv)) (tp - 1) t)"
            by (rule insert_cover_inside_lt[OF wfobs nl lo hi ik True])
          hence l: "approximate_ts k ?obs' = (fst (to_ts_range ?cv), enat t)"
            by (simp add: approximate_ts_def del: inside_tp.simps)
          have lo'': "lower \<pi>' k = lower \<pi> k" using wlo True by simp
          have kle: "k \<le> tp" using True by simp
          have up'': "upper \<pi>' k = enat t"
            using wup[of k] kle samewin vhi by (simp add: min_absorb2)
          show ?thesis using l lo'' up'' samewin cvr by simp
        next
          case fls: False
          have kgt: "tp < k" using fls kne by simp
          have l: "approximate_ts k ?obs' = (t, snd (to_ts_range ?cv))"
            using insert_cover_inside_gt[OF wfobs nl lo hi ik kgt] by blast
          have kge: "tp \<le> k" using kgt by simp
          have lo'': "lower \<pi>' k = t"
            using wlo[of k] kge samewin vlo by (simp add: max_absorb2)
          have up'': "upper \<pi>' k = upper \<pi> k" using wup kgt by simp
          show ?thesis using l lo'' up'' samewin cvr by simp
        qed
      next
        case nik: False
        have same: "approximate_ts k ?obs' = approximate_ts k obs"
          using insert_cover_preserve[OF wfobs nl lo hi nik]
          by (simp add: approximate_ts_def del: inside_tp.simps)
        let ?ck = "obs_cover k obs"
        have ckm: "?ck \<in> set obs" and cki: "inside_tp k ?ck" using obs_cover_mem_inside[OF wfobs] by auto
        have ckr: "to_ts_range ?ck = (lower \<pi> k, upper \<pi> k)"
          using approximate_ts_cover[OF wfobs cki ckm] C[of k] by simp
        have nitp: "\<not> inside_tp tp ?ck"
        proof
          assume "inside_tp tp ?ck"
          hence "?ck = ?cv" by (intro cover_entry_unique[OF wfobs ckm cvm _ cvi])
          thus False using nik cki by simp
        qed
        from nik consider (before) "k < obs_start ?cv" | (after) "\<not> is_Inf ?cv \<and> obs_end ?cv < k"
          by (cases "obs_cover tp obs") (auto simp: nat_neq_iff)
        thus "approximate_ts k ?obs' = (lower \<pi>' k, upper \<pi>' k)"
        proof cases
          case before
          have klt: "k < tp" using before cvi by (cases "obs_cover tp obs") auto
          have ord: "snd (to_ts_range ?ck) \<le> enat (fst (to_ts_range ?cv))"
            by (rule cover_order[OF wfobs klt nitp])
          have uple: "upper \<pi> k \<le> enat t" using ord ckr cvr vlo
            by simp (metis enat_ord_simps(1) order_trans)
          have kle2: "k \<le> tp" using klt by simp
          have up'': "upper \<pi>' k = upper \<pi> k"
            using wup[of k] kle2 uple by (simp add: min_absorb1)
          have lo'': "lower \<pi>' k = lower \<pi> k" using wlo klt by simp
          show ?thesis using same C[of k] lo'' up'' by simp
        next
          case after
          have kgt: "tp < k" using after cvi by (cases "obs_cover tp obs") auto
          have ord: "snd (to_ts_range ?cv) \<le> enat (fst (to_ts_range ?ck))"
            by (rule cover_order[OF wfobs kgt nik])
          have tge: "t \<le> lower \<pi> k" using ord ckr cvr vhi
            by simp (metis enat_ord_simps(1) order_trans)
          have kge2: "tp \<le> k" using kgt by simp
          have lo'': "lower \<pi>' k = lower \<pi> k"
            using wlo[of k] kge2 tge by (simp add: max_absorb1)
          have up'': "upper \<pi>' k = upper \<pi> k" using wup kgt by simp
          show ?thesis using same C[of k] lo'' up'' by simp
        qed
      qed
    qed
  qed
  show ?thesis unfolding obs_reflects_def using A' B' C' by blast
qed

text \<open>Well-formedness of the observation sequence is preserved by the same insertion, and by
  the same three side conditions -- \<open>wf_obs_seq_insert_into_obsseq\<close> asks for exactly the
  \<open>notlit\<close>/\<open>tslo\<close>/\<open>tshi\<close> triple that
  \<open>obs_reflects_TS_conditions\<close> already produces.  So carrying \<^const>\<open>wf_obs_seq\<close>
  in the invariant costs nothing beyond this reuse.\<close>

lemma wf_obs_seq_TS:
  assumes refl: "obs_reflects \<pi> obs" and wfobs: "wf_obs_seq obs"
      and tau: "\<And>j. r\<tau> \<pi>' j = (if j = tp then Some t else r\<tau> \<pi> j)"
      and vnone: "r\<tau> \<pi> tp = None"
      and len: "rlength \<pi> \<le> rlength \<pi>'"
  shows "wf_obs_seq (insert_into_obsseq tp t obs)"
proof -
  have nl: "\<And>u. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp u"
    and lo: "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> t"
    and hi: "enat t \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
    using obs_reflects_TS_conditions[OF refl wfobs tau vnone len] by blast+
  show ?thesis by (rule wf_obs_seq_insert_into_obsseq[OF wfobs nl lo hi])
qed

section \<open>The completed set this operator can announce\<close>

text \<open>Read off the CHILD's completed set alone -- an internal operator never sees the trace's own
  completion, only timestamps and its children's claims.  \<open>Prev\<close> is decided at \<open>i\<close>
  once the child has decided \<open>i\<close> and \<open>i-1\<close>; \<open>Next\<close> once it has decided
  \<open>i\<close> and \<open>Suc i\<close>.  This mirrors \<^const>\<open>compl_set\<close> exactly.\<close>

definition special_ok :: "bool \<Rightarrow> tpset \<Rightarrow> tp \<Rightarrow> bool" where
  "special_ok past t i =
     (covered t i \<and> (if past then i = 0 \<or> covered t (i - 1) else covered t (Suc i)))"

definition newly_special :: "bool \<Rightarrow> tp \<Rightarrow> tp \<Rightarrow> tpset \<Rightarrow> nat set" where
  "newly_special past lo hi t =
     {i. special_ok past (tps_insert_range lo hi t) i \<and> \<not> special_ok past t i}"

text \<open>A claim can only move a time-point adjacent to the claimed range, which is what makes the
  announcement finite and hence expressible as a batch of range tokens.\<close>

lemma newly_special_bound: "newly_special past lo hi t \<subseteq> {lo - 1 ..< Suc hi}"
  unfolding newly_special_def special_ok_def covered_def by (auto split: if_splits)

lemma newly_special_finite: "finite (newly_special past lo hi t)"
  using newly_special_bound finite_subset
  by (metis finite_subset newly_special_bound finite_atLeastLessThan)

section \<open>The operator\<close>

primcorec special_op ::
  "bool \<Rightarrow> \<I> \<Rightarrow> tpset \<Rightarrow> obs_seq \<Rightarrow> ('a list \<times> tp) list \<Rightarrow> 'a unary_op" where
  "special_op past I dnc obs pend = Op (\<lambda>ev. case ev of
     Val k tp v \<Rightarrow>
       (if \<not> past \<and> tp = 0 then ([], special_op past I dnc obs pend)
        else if qualifies past I obs tp
        then ([oVal (tgt past tp) v], special_op past I dnc obs pend)
        else ([], special_op past I dnc obs (pend @ [(v, tp)])))
   | TS i t \<Rightarrow>
       (let obs' = insert_into_obsseq i t obs;
            (fired, pend') = List.partition (\<lambda>(v, tp). qualifies past I obs' tp) pend
        in (map (\<lambda>(v, tp). oVal (tgt past tp) v) fired,
            special_op past I dnc obs' pend'))
   | Cmp k lo hi \<Rightarrow>
       (let dnc' = tps_insert_range lo hi dnc;
            newly = newly_special past lo hi dnc;
            pend' = [x \<leftarrow> pend. \<not> special_ok past dnc' (tgt past (snd x))]
        in (joint_claim newly lo hi, special_op past I dnc' obs pend')))"

section \<open>Basic step equations\<close>

lemma special_op_Val_fires:
  assumes "past \<or> tp \<noteq> 0" and "qualifies past I obs tp"
  shows "step (special_op past I dnc obs pend) (Val k tp v) =
     ([oVal (tgt past tp) v], special_op past I dnc obs pend)"
  using assms by auto

lemma special_op_Val_pending:
  assumes "past \<or> tp \<noteq> 0" and "\<not> qualifies past I obs tp"
  shows "step (special_op past I dnc obs pend) (Val k tp v) =
     ([], special_op past I dnc obs (pend @ [(v, tp)]))"
  using assms by auto

lemma special_op_Val_Next_zero:
  assumes "\<not> past"
  shows "step (special_op past I dnc obs pend) (Val k 0 v) =
     ([], special_op past I dnc obs pend)"
  using assms by simp

text \<open>The timestamp branch, which had no step equation of its own even though it is the only
  branch that can FIRE a pending entry.  \<^const>\<open>List.partition\<close> splits the pending list on
  the test evaluated at the UPDATED observation sequence: what passes is emitted, retargeted, and
  what fails stays pending.\<close>

lemma special_op_TS:
  "step (special_op past I dnc obs pend) (TS i t) =
     (map (\<lambda>(v, tp). oVal (tgt past tp) v)
        (filter (\<lambda>(v, tp). qualifies past I (insert_into_obsseq i t obs) tp) pend),
      special_op past I dnc (insert_into_obsseq i t obs)
        (filter (\<lambda>x. \<not> qualifies past I (insert_into_obsseq i t obs) (snd x)) pend))"
  by (simp add: Let_def split_beta o_def)

text \<open>So the verdicts a timestamp releases are exactly the pending entries the new observation
  sequence now decides, at their destinations.  This is the emission set the \<^const>\<open>pTS\<close>
  case of the step obligation has to account for, alongside the child's own new verdicts.\<close>

lemma special_op_TS_verdicts:
  "{(u, j). oVal j u \<in> set (fst (step (special_op past I dnc obs pend) (TS i t)))}
     = {(u, tgt past tp) | u tp. (u, tp) \<in> set pend
           \<and> qualifies past I (insert_into_obsseq i t obs) tp}"
  unfolding special_op_TS by (force simp: image_iff)

text \<open>A timestamp TOKEN announces no completion: it carries no claim.  This is a fact about the
  token alone and says nothing about the BATCH a timestamp event produces, which continues with the
  child's relay and so may announce.\<close>

lemma special_op_TS_announced:
  "announced (fst (step (special_op past I dnc obs pend) (TS i t))) = {}"
  unfolding special_op_TS by (induct pend) auto

lemma special_op_Cmp:
  "step (special_op past I dnc obs pend) (Cmp k lo hi) =
     (joint_claim (newly_special past lo hi dnc) lo hi,
      special_op past I (tps_insert_range lo hi dnc) obs
        [x \<leftarrow> pend. \<not> special_ok past (tps_insert_range lo hi dnc) (tgt past (snd x))])"
  by (simp add: Let_def)

text \<open>With the interval test back in its \<^const>\<open>tp_qualifies\<close> form the collection on
  \<^const>\<open>Cmp\<close> is LOAD-BEARING again, exactly as in the prefix operator: an entry fires only
  when the test is determined to HOLD, so one determined to FAIL never fires and is removed only
  here.  My earlier splitting of the test into "both timestamps known" and "and the test holds"
  made the collection redundant, but it did so by inventing a construct that admits arbitrary
  timestamp overwrites.  The proven shape is the one that needs the collection.\<close>

lemma special_op_gc_subset:
  "set [x \<leftarrow> pend. \<not> special_ok past t (tgt past (snd x))] \<subseteq> set pend"
  by auto

section \<open>How a claim moves the completed set\<close>

lemma special_ok_mono:
  "set_of t \<subseteq> set_of t' \<Longrightarrow> special_ok past t i \<Longrightarrow> special_ok past t' i"
  unfolding special_ok_def covered_def by (auto split: if_splits)

lemma special_ok_step:
  "{i. special_ok past (tps_insert_range lo hi t) i}
     = {i. special_ok past t i} \<union> newly_special past lo hi t"
  unfolding newly_special_def using special_ok_mono[of t "tps_insert_range lo hi t"] by auto

lemma newly_special_fresh:
  "newly_special past lo hi t \<inter> {i. special_ok past t i} = {}"
  unfolding newly_special_def by blast

text \<open>\<^bold>\<open>The DEGENERATE claim, and why it has to be accounted for.\<close>  A legal output
  batch may carry \<open>oCmp lo lo\<close>: \<^const>\<open>valid_outputs\<close> demands only
  \<open>lo \<le> hi\<close>, and an empty range announces nothing, so the token is legal at ANY point of
  any batch.  A child may therefore relay a claim token on an event whose completion delta is empty,
  and the syntactic hypothesis "no \<^const>\<open>Cmp\<close> in the batch" that the timestamp and fact
  lemmas below used to carry is \<^bold>\<open>not derivable\<close> from the child's contract -- nothing
  in \<^const>\<open>step_ok\<close> forbids the token.  What IS derivable from
  \<open>announced outs = {}\<close> is that every claim relayed is degenerate, and that is the
  hypothesis used from here on.  Under it the claim branch of the operator does nothing at all: the
  completed set does not move and the emitted list is empty.\<close>

lemma tps_insert_range_id: "hi \<le> lo \<Longrightarrow> tps_insert_range lo hi t = t"
  unfolding tps_insert_range_def by simp

lemma newly_special_id: "hi \<le> lo \<Longrightarrow> newly_special past lo hi t = {}"
  unfolding newly_special_def by (simp add: tps_insert_range_id)

lemma joint_claim_id:
  "hi \<le> lo \<Longrightarrow> joint_claim (newly_special past lo hi t) lo hi = []"
  by (simp add: newly_special_id joint_claim_def)

section \<open>What a batch leaves behind\<close>

text \<open>The unary analogues of \<^const>\<open>final_dn\<close>: the completed set and the observation
  sequence the batch ends with.\<close>

primrec final_dnc :: "tpset \<Rightarrow> ('k, 'a) input list \<Rightarrow> tpset" where
  "final_dnc t [] = t"
| "final_dnc t (x # xs) =
     (case x of Cmp k lo hi \<Rightarrow> final_dnc (tps_insert_range lo hi t) xs | _ \<Rightarrow> final_dnc t xs)"

primrec final_obs :: "obs_seq \<Rightarrow> ('k, 'a) input list \<Rightarrow> obs_seq" where
  "final_obs obs [] = obs"
| "final_obs obs (x # xs) =
     (case x of TS i t \<Rightarrow> final_obs (insert_into_obsseq i t obs) xs | _ \<Rightarrow> final_obs obs xs)"

lemma final_dnc_mono: "set_of t \<subseteq> set_of (final_dnc t xs)"
proof (induct xs arbitrary: t)
  case Nil thus ?case by simp
next
  case (Cons x xs)
  show ?case
  proof (cases x)
    case (Cmp k lo hi)
    have "set_of t \<subseteq> set_of (tps_insert_range lo hi t)" by (rule tps_insert_range_mono)
    also have "\<dots> \<subseteq> set_of (final_dnc (tps_insert_range lo hi t) xs)" by (rule Cons.hyps)
    finally show ?thesis unfolding Cmp by simp
  qed (simp_all add: Cons.hyps)
qed

text \<open>A batch whose claims are all degenerate leaves the completed set exactly where it found
  it, and not merely up to \<^const>\<open>set_of\<close>: \<open>[lo ..< hi]\<close> is the empty list, so
  \<^const>\<open>tps_insert_range\<close> is the identity on the nose.  That is what lets the timestamp
  and fact preservation lemmas keep reading their conclusion off \<open>dnc\<close>.\<close>

lemma final_dnc_degen:
  "(\<forall>k lo hi. Cmp k lo hi \<in> set ins \<longrightarrow> hi \<le> lo) \<Longrightarrow>
   final_dnc dnc ins = dnc"
proof (induct ins arbitrary: dnc)
  case Nil thus ?case by simp
next
  case (Cons a ins)
  have IH: "\<forall>k lo hi. Cmp k lo hi \<in> set ins \<longrightarrow> hi \<le> lo"
    using Cons.prems by auto
  show ?case
  proof (cases a)
    case (Cmp k lo hi)
    have le: "hi \<le> lo" using Cons.prems unfolding Cmp by auto
    show ?thesis unfolding Cmp
      by (simp add: tps_insert_range_id[OF le] Cons.hyps[OF IH])
  qed (simp_all add: Cons.hyps[OF IH])
qed

text \<open>And the form the caller has the hypothesis in: the child's completion delta is empty on a
  timestamp and on a fact, so every claim token it relays covers an empty range.\<close>

lemma announced_oCmp_sub: "oCmp lo hi \<in> set os \<Longrightarrow> {lo ..< hi} \<subseteq> announced os"
  by (induct os rule: announced.induct) auto

lemma oi_Cmp_degen:
  assumes a: "announced outs = {}"
  shows "\<forall>k' lo hi. Cmp k' lo hi \<in> set (map (oi k) outs) \<longrightarrow> hi \<le> lo"
proof (intro allI impI)
  fix k' lo hi assume m: "Cmp k' lo hi \<in> set (map (oi k) outs)"
  from m obtain y where y: "y \<in> set outs" and r: "oi k y = Cmp k' lo hi" by auto
  obtain lo' hi' where yc: "y = oCmp lo' hi'" using r by (cases y) auto
  have "lo' = lo" and "hi' = hi" using r unfolding yc by simp_all
  hence "oCmp lo hi \<in> set outs" using y unfolding yc by simp
  hence "{lo ..< hi} \<subseteq> announced outs" by (rule announced_oCmp_sub)
  hence "{lo ..< hi} = {}" using a by simp
  thus "hi \<le> lo" by simp
qed

section \<open>The invariant\<close>

text \<open>The pending list holds exactly the child verdicts that are neither decided by the interval
  test nor already collected.  The third conjunct is what makes the collection on
  \<^const>\<open>Cmp\<close> LOAD-BEARING: an entry whose test is determined to FAIL never fires, so it
  leaves the list only by being collected.\<close>

definition pend_ok :: "bool \<Rightarrow> tp \<Rightarrow> bool" where
  "pend_ok past tp = (past \<or> tp \<noteq> 0)"

definition wf_special ::
  "(Formula.name \<times> event_data list) rtrace \<Rightarrow> bool \<Rightarrow> \<I> \<Rightarrow> tra \<Rightarrow> tpset \<Rightarrow> obs_seq \<Rightarrow>
   (event_data list \<times> tp) list \<Rightarrow> bool" where
  "wf_special \<pi> past I \<beta> dnc obs pend \<longleftrightarrow>
     set_of dnc = compl_set \<pi> \<beta> \<and>
     obs_reflects \<pi> obs \<and> wf_obs_seq obs \<and>
     set pend = {(v, tp) \<in> oooverdicts \<pi> \<beta>. pend_ok past tp \<and>
                    \<not> qualifies past I obs tp \<and> \<not> special_ok past dnc (tgt past tp)}"

lemma wf_specialD_dnc:
  "wf_special \<pi> past I \<beta> dnc obs pend \<Longrightarrow> set_of dnc = compl_set \<pi> \<beta>"
  unfolding wf_special_def by simp

lemma wf_specialD_obs:
  "wf_special \<pi> past I \<beta> dnc obs pend \<Longrightarrow> obs_reflects \<pi> obs"
  unfolding wf_special_def by simp

lemma wf_specialD_wf:
  "wf_special \<pi> past I \<beta> dnc obs pend \<Longrightarrow> wf_obs_seq obs"
  unfolding wf_special_def by simp

text \<open>With the bridge in hand the operator's test and the specification's condition are
  interchangeable under the invariant.  This is the form the verdict and legality obligations use:
  \<^const>\<open>qualifies\<close> is what the operator branches on, the right-hand side is what
  \<^const>\<open>ooomon\<close> requires.\<close>

lemma wf_special_qualifies:
  assumes wf: "wf_special \<pi> past I \<beta> dnc obs pend"
  shows "qualifies past I obs tp \<longleftrightarrow>
         (thi past tp = tlo past tp \<and> mem 0 I) \<or>
         (\<forall>t t'. lower \<pi> (thi past tp) \<le> t \<longrightarrow> enat t \<le> upper \<pi> (thi past tp) \<longrightarrow>
                 lower \<pi> (tlo past tp) \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> (tlo past tp) \<longrightarrow>
                 mem (t - t') I)"
  unfolding qualifies_def by (rule tp_qualifies_window[OF wf_specialD_obs[OF wf]])

lemma wf_specialD_pend:
  assumes wf: "wf_special \<pi> past I \<beta> dnc obs pend" and mem: "(v, tp) \<in> set pend"
  shows "(v, tp) \<in> oooverdicts \<pi> \<beta>" and "pend_ok past tp"
    and "\<not> qualifies past I obs tp" and "\<not> special_ok past dnc (tgt past tp)"
proof -
  have eq: "set pend = {(v, tp) \<in> oooverdicts \<pi> \<beta>. pend_ok past tp \<and>
                 \<not> qualifies past I obs tp \<and> \<not> special_ok past dnc (tgt past tp)}"
    using wf unfolding wf_special_def by simp
  have "(v, tp) \<in> {(v, tp) \<in> oooverdicts \<pi> \<beta>. pend_ok past tp \<and>
             \<not> qualifies past I obs tp \<and> \<not> special_ok past dnc (tgt past tp)}"
    using mem unfolding eq[symmetric] .
  thus "(v, tp) \<in> oooverdicts \<pi> \<beta>" and "pend_ok past tp"
    and "\<not> qualifies past I obs tp" and "\<not> special_ok past dnc (tgt past tp)"
    by simp_all
qed

section \<open>The state a batch leaves behind\<close>

lemma special_op_state_steps:
  "steps (special_op past I dnc obs pend) ins = (out, M) \<Longrightarrow>
   (\<exists>pend'. M = special_op past I (final_dnc dnc ins) (final_obs obs ins) pend' \<and>
      set pend' \<subseteq> set pend \<union> {(v, tp). \<exists>k. Val k tp v \<in> set ins})"
proof (induct ins arbitrary: dnc obs pend out M)
  case Nil
  from Nil.prems have M: "M = special_op past I dnc obs pend" by simp
  show ?case unfolding M by (intro exI[of _ pend]) simp
next
  case (Cons a ins)
  obtain o1 M1 where s1: "step (special_op past I dnc obs pend) a = (o1, M1)" by fastforce
  obtain o2 M2 where s2: "steps M1 ins = (o2, M2)" by fastforce
  from Cons.prems s1 s2 have MM: "M = M2" by (simp add: steps_Cons)
  show ?case
  proof (cases a)
    case (Val k tp v)
    obtain pend1 where M1: "M1 = special_op past I dnc obs pend1"
      and sub1: "set pend1 \<subseteq> set pend \<union> {(v, tp). \<exists>k. Val k tp v \<in> set (a # ins)}"
      using s1 unfolding Val by (cases "\<not> past \<and> tp = 0";
          cases "qualifies past I obs tp") (auto split: if_splits)
    from Cons.hyps[OF s2[unfolded M1]] obtain pend' where
      B: "M2 = special_op past I (final_dnc dnc ins) (final_obs obs ins) pend'"
      and sub: "set pend' \<subseteq> set pend1 \<union> {(v, tp). \<exists>k. Val k tp v \<in> set ins}" by blast
    show ?thesis unfolding MM Val
      using B sub sub1 unfolding Val by (auto simp del: special_op.simps)
  next
    case (TS i t)
    define pend1 where
      "pend1 = filter (Not \<circ> (\<lambda>(v, tp). qualifies past I (insert_into_obsseq i t obs) tp)) pend"
    have M1: "M1 = special_op past I dnc (insert_into_obsseq i t obs) pend1"
      using s1 unfolding TS pend1_def by (simp add: Let_def split_beta)
    have sub1: "set pend1 \<subseteq> set pend" unfolding pend1_def by auto
    from Cons.hyps[OF s2[unfolded M1]] obtain pend' where
      B: "M2 = special_op past I (final_dnc dnc ins)
                 (final_obs (insert_into_obsseq i t obs) ins) pend'"
      and sub: "set pend' \<subseteq> set pend1 \<union> {(v, tp). \<exists>k. Val k tp v \<in> set ins}" by blast
    show ?thesis unfolding MM TS using B sub sub1 by auto
  next
    case (Cmp k lo hi)
    have M1: "M1 = special_op past I (tps_insert_range lo hi dnc) obs
                     [x \<leftarrow> pend. \<not> special_ok past (tps_insert_range lo hi dnc)
                        (tgt past (snd x))]"
      using s1 unfolding Cmp by (simp add: Let_def)
    from Cons.hyps[OF s2[unfolded M1]] obtain pend' where
      B: "M2 = special_op past I (final_dnc (tps_insert_range lo hi dnc) ins)
                 (final_obs obs ins) pend'"
      and sub: "set pend'
              \<subseteq> set [x \<leftarrow> pend. \<not> special_ok past (tps_insert_range lo hi dnc)
                        (tgt past (snd x))]
                \<union> {(v, tp). \<exists>k. Val k tp v \<in> set ins}" by blast
    show ?thesis unfolding MM Cmp using B sub by auto
  qed
qed

section \<open>Completion over a whole batch\<close>

lemma announced_no_Cmp:
  "(\<forall>x \<in> set os. \<exists>i v. x = oVal i v) \<Longrightarrow> announced os = {}"
  by (induct os rule: announced.induct) auto

lemma special_op_announced_steps:
  "steps (special_op past I dnc obs pend) ins = (out, M) \<Longrightarrow>
   announced out \<union> {i. special_ok past dnc i} = {i. special_ok past (final_dnc dnc ins) i}"
proof (induct ins arbitrary: dnc obs pend out M)
  case Nil thus ?case by simp
next
  case (Cons a ins)
  obtain o1 M1 where s1: "step (special_op past I dnc obs pend) a = (o1, M1)" by fastforce
  obtain o2 M2 where s2: "steps M1 ins = (o2, M2)" by fastforce
  from Cons.prems s1 s2 have outM: "out = o1 @ o2" by (simp add: steps_Cons)
  show ?case
  proof (cases a)
    case (Val k tp v)
    have o1: "announced o1 = {}"
      using s1 unfolding Val by (cases "\<not> past \<and> tp = 0";
          cases "qualifies past I obs tp") (auto split: if_splits)
    obtain obs1 pend1 where M1: "M1 = special_op past I dnc obs1 pend1"
      using s1 unfolding Val by (cases "\<not> past \<and> tp = 0";
          cases "qualifies past I obs tp") (auto split: if_splits)
    from Cons.hyps[OF s2[unfolded M1]] show ?thesis unfolding outM Val using o1 by simp
  next
    case (TS i t)
    define pend1 where
      "pend1 = filter (Not \<circ> (\<lambda>(v, tp). qualifies past I (insert_into_obsseq i t obs) tp)) pend"
    have M1: "M1 = special_op past I dnc (insert_into_obsseq i t obs) pend1"
      using s1 unfolding TS pend1_def by (simp add: Let_def split_beta)
    have o1: "announced o1 = {}"
    proof (rule announced_no_Cmp)
      show "\<forall>x \<in> set o1. \<exists>i v. x = oVal i v"
        using s1 unfolding TS by (auto simp: Let_def split_beta)
    qed
    from Cons.hyps[OF s2[unfolded M1]] show ?thesis unfolding outM TS using o1 by simp
  next
    case (Cmp k lo hi)
    have o1e: "o1 = joint_claim (newly_special past lo hi dnc) lo hi"
      using s1 unfolding Cmp by (simp add: Let_def)
    have o1: "announced o1 = newly_special past lo hi dnc"
      unfolding o1e by (rule announced_joint_claim[OF newly_special_finite])
    have M1: "M1 = special_op past I (tps_insert_range lo hi dnc) obs
                     [x \<leftarrow> pend. \<not> special_ok past (tps_insert_range lo hi dnc)
                        (tgt past (snd x))]"
      using s1 unfolding Cmp by (simp add: Let_def)
    from Cons.hyps[OF s2[unfolded M1]]
    have ih: "announced o2 \<union> {i. special_ok past (tps_insert_range lo hi dnc) i}
            = {i. special_ok past (final_dnc (tps_insert_range lo hi dnc) ins) i}" .
    show ?thesis unfolding outM Cmp
      using ih o1 special_ok_step[of past lo hi dnc] by auto
  qed
qed

section \<open>Legality of what a batch emits\<close>

text \<open>\<^bold>\<open>DEFECT: the lemma below is UNUSABLE as stated, and both sentences of its
  former justification were false.\<close>  Recorded here rather than silently patched, because the
  same reasoning error would recur.

  It claimed \<^const>\<open>valid_inputs\<close> was "typed to the BINARY channel, so a unary operator
  cannot use it".  Its body never mentions anything binary -- \<open>k\<close> is only an index -- and it
  is now typed \<open>('k \<Rightarrow> tpset) \<Rightarrow> ...\<close> (Base.thy).  Widening it
  broke nothing.

  It then claimed freshness had to be stated against the completed set the batch ENDS with, since
  "the final form implies the initial one throughout".  That implication is real but it points the
  wrong way: it makes the FINAL form the STRONGER assumption, hence the lemma weaker.  Concretely,
  hypothesis (1) demands \<open>\<not> covered (final_dnc dnc ins) tp\<close> for every arriving
  tuple, and the batch \<open>[oVal 5 v, oCmp 5 6]\<close> -- which \<open>antijoin_op\<close>
  really does emit -- makes \<open>covered\<close> TRUE at 5, so the hypothesis is FALSE for a batch a
  legal child produces.  Nothing downstream can ever discharge it.  The child's contract yields
  freshness against the set current AT THAT POINT in the batch, not against the final one.

  The fix is the THREADED form every other operator already uses: \<^const>\<open>valid_outputs\<close>
  threads \<open>D\<close> through its \<open>oCmp\<close> clause and \<^const>\<open>valid_inputs\<close>
  threads \<open>dn\<close> through its \<^const>\<open>Cmp\<close> clause, in each case updating it exactly as
  this operator updates \<open>dnc\<close>.  So the induction still goes through, with the flat per-token
  hypothesis replaced by \<open>valid_inputs (\<lambda>_::1. dnc) (\<lambda>_::1. attrs) ins\<close>,
  which also subsumes the \<^const>\<open>Cmp\<close> hypothesis (3) and correctly skips the
  \<^const>\<open>TS\<close> tokens the wire broadcasts.\<close>

lemma special_ok_tgt_fresh:
  assumes "\<not> covered t tp" and "pend_ok past tp"
  shows "\<not> special_ok past t (tgt past tp)"
  using assms unfolding special_ok_def tgt_def pend_ok_def by (cases past) auto

text \<open>At the unary index type a function update collapses, which is what lets the threaded
  \<^const>\<open>valid_inputs\<close> be read as a plain running \<open>dnc\<close>.\<close>

lemma fun_upd_num1 [simp]: "(f :: 1 \<Rightarrow> 'x)(k := v) = (\<lambda>_. v)"
  by (rule ext) (simp add: num1_eq_iff)

lemma special_op_legal_steps:
  "valid_inputs (\<lambda>_::1. dnc) (\<lambda>_::1. attrs) ins \<Longrightarrow>
   length attrs = n \<Longrightarrow>
   (\<And>v tp. (v, tp) \<in> set pend \<Longrightarrow>
      length v = n \<and> pend_ok past tp \<and> \<not> special_ok past dnc (tgt past tp)) \<Longrightarrow>
   steps (special_op past I dnc obs pend) ins = (out, M) \<Longrightarrow>
   valid_outputs {i. special_ok past dnc i} n out"
proof (induct ins arbitrary: dnc obs pend out M)
  case Nil thus ?case by simp
next
  case (Cons a ins)
  obtain o1 M1 where s1: "step (special_op past I dnc obs pend) a = (o1, M1)" by fastforce
  obtain o2 M2 where s2: "steps M1 ins = (o2, M2)" by fastforce
  from Cons.prems(4) s1 s2 have outM: "out = o1 @ o2" by (simp add: steps_Cons)
  note LA = Cons.prems(2)
  note P = Cons.prems(3)
  show ?case
  proof (cases a)
    case (Val k tp v)
    text \<open>Freshness now arrives DIRECTLY from the threaded contract, at the \<open>dnc\<close> current
      at this point in the batch.  The old statement had to walk it back from the batch's final set
      through \<open>final_dnc_mono\<close>, which is exactly the step that made it unusable.\<close>
    from Cons.prems(1) Val LA have fr: "\<not> covered dnc tp" and lv: "length v = n"
      and tail: "valid_inputs (\<lambda>_::1. dnc) (\<lambda>_::1. attrs) ins" by simp_all
    show ?thesis
    proof (cases "\<not> past \<and> tp = 0")
      case True
      hence o1: "o1 = []" and M1: "M1 = special_op past I dnc obs pend"
        using s1 unfolding Val by simp_all
      from Cons.hyps[OF tail LA P s2[unfolded M1]] show ?thesis unfolding outM o1 by simp
    next
      case notz: False
      hence pk: "pend_ok past tp" unfolding pend_ok_def by auto
      have nok: "\<not> special_ok past dnc (tgt past tp)" by (rule special_ok_tgt_fresh[OF fr pk])
      show ?thesis
      proof (cases "qualifies past I obs tp")
        case True
        hence o1: "o1 = [oVal (tgt past tp) v]" and M1: "M1 = special_op past I dnc obs pend"
          using s1 unfolding Val using notz by simp_all
        from Cons.hyps[OF tail LA P s2[unfolded M1]]
        have ih: "valid_outputs {i. special_ok past dnc i} n o2" .
        show ?thesis unfolding outM o1
          by (rule valid_outputs_Val_block[OF ih]) (use nok lv in auto)
      next
        case False
        hence o1: "o1 = []" and M1: "M1 = special_op past I dnc obs (pend @ [(v, tp)])"
          using s1 unfolding Val using notz by simp_all
        have P': "\<And>w tq. (w, tq) \<in> set (pend @ [(v, tp)]) \<Longrightarrow>
             length w = n \<and> pend_ok past tq \<and> \<not> special_ok past dnc (tgt past tq)"
          using P lv pk nok by auto
        from Cons.hyps[OF tail LA P' s2[unfolded M1]] show ?thesis unfolding outM o1 by simp
      qed
    qed
  next
    case (TS i t)
    text \<open>\<^const>\<open>valid_inputs\<close> skips a timestamp token, which is right: the wire broadcasts
      it and it carries no completion claim, so \<open>dnc\<close> is unchanged across it.\<close>
    from Cons.prems(1) TS have tail: "valid_inputs (\<lambda>_::1. dnc) (\<lambda>_::1. attrs) ins"
      by simp
    define pend1 where
      "pend1 = filter (Not \<circ> (\<lambda>(v, tp). qualifies past I (insert_into_obsseq i t obs) tp)) pend"
    have M1: "M1 = special_op past I dnc (insert_into_obsseq i t obs) pend1"
      using s1 unfolding TS pend1_def by (simp add: Let_def split_beta)
    have P': "\<And>w tq. (w, tq) \<in> set pend1 \<Longrightarrow>
         length w = n \<and> pend_ok past tq \<and> \<not> special_ok past dnc (tgt past tq)"
      using P unfolding pend1_def by auto
    from Cons.hyps[OF tail LA P' s2[unfolded M1]]
    have ih: "valid_outputs {i. special_ok past dnc i} n o2" .
    text \<open>Everything a timestamp releases came out of the pending list, so the hypothesis on that
      list already says its destination is undeclared.\<close>
    have vals: "\<And>j u. oVal j u \<in> set o1 \<Longrightarrow> j \<notin> {i. special_ok past dnc i} \<and> length u = n"
    proof -
      fix j u assume "oVal j u \<in> set o1"
      then obtain w tq where mem: "(w, tq) \<in> set pend" and ju: "j = tgt past tq" "u = w"
        using s1 unfolding TS by (auto simp: Let_def split_beta)
      show "j \<notin> {i. special_ok past dnc i} \<and> length u = n" using P[OF mem] ju by simp
    qed
    have novs: "\<And>lo hi. oCmp lo hi \<notin> set o1"
      using s1 unfolding TS by (auto simp: Let_def split_beta)
    show ?thesis unfolding outM by (rule valid_outputs_Val_block[OF ih vals novs])
  next
    case (Cmp k lo hi)
    text \<open>The threaded contract updates \<open>dnc\<close> across a claim in exactly the way the
      operator does, so the induction hypothesis lands at the grown set with nothing to reconcile.
      \<open>lo \<le> hi\<close> comes from the same clause, so the separate hypothesis it used to need is
      subsumed.\<close>
    from Cons.prems(1) Cmp have le: "lo \<le> hi"
      and tail: "valid_inputs (\<lambda>_::1. tps_insert_range lo hi dnc) (\<lambda>_::1. attrs) ins"
      by simp_all
    have o1e: "o1 = joint_claim (newly_special past lo hi dnc) lo hi"
      using s1 unfolding Cmp by (simp add: Let_def)
    have M1: "M1 = special_op past I (tps_insert_range lo hi dnc) obs
                     [x \<leftarrow> pend. \<not> special_ok past (tps_insert_range lo hi dnc)
                        (tgt past (snd x))]"
      using s1 unfolding Cmp by (simp add: Let_def)
    have P': "\<And>w tq. (w, tq) \<in> set [x \<leftarrow> pend. \<not> special_ok past
                 (tps_insert_range lo hi dnc) (tgt past (snd x))] \<Longrightarrow>
         length w = n \<and> pend_ok past tq \<and>
         \<not> special_ok past (tps_insert_range lo hi dnc) (tgt past tq)"
      using P by auto
    from Cons.hyps[OF tail LA P' s2[unfolded M1]]
    have ih: "valid_outputs {i. special_ok past (tps_insert_range lo hi dnc) i} n o2" .
    have grow: "{i. special_ok past (tps_insert_range lo hi dnc) i}
              = {i. special_ok past dnc i} \<union> newly_special past lo hi dnc"
      by (rule special_ok_step)
    show ?thesis unfolding outM o1e
      by (rule joint_claim_legal[OF newly_special_finite newly_special_fresh le
            ih[unfolded grow]])
  qed
qed

section \<open>The verdicts a relayed batch emits\<close>

text \<open>Stated for a batch with no TS token, which is exactly what the wire relays after the
  broadcast: \<^const>\<open>oi\<close> maps a child verdict to \<open>Val\<close> and a child claim to
  \<open>Cmp\<close>, never to a TS.  The observation sequence is therefore fixed throughout, so the
  test is evaluated against one and the same sequence for every tuple and no monotonicity argument
  is needed.

  With no timestamp arriving, a PENDING entry cannot fire -- the pending list is only ever consulted
  on a TS.  So the emitted verdicts are exactly the arriving tuples whose test already holds.\<close>

lemma special_op_verdict_steps:
  "(\<And>i t. TS i t \<notin> set ins) \<Longrightarrow>
   steps (special_op past I dnc obs pend) ins = (out, M) \<Longrightarrow>
   {(u, j). oVal j u \<in> set out}
     = {(u, j). \<exists>k tp. Val k tp u \<in> set ins \<and> pend_ok past tp \<and>
                  qualifies past I obs tp \<and> j = tgt past tp}"
proof (induct ins arbitrary: dnc pend out M)
  case Nil thus ?case by simp
next
  case (Cons a ins)
  obtain o1 M1 where s1: "step (special_op past I dnc obs pend) a = (o1, M1)" by fastforce
  obtain o2 M2 where s2: "steps M1 ins = (o2, M2)" by fastforce
  from Cons.prems(2) s1 s2 have outM: "out = o1 @ o2" by (simp add: steps_Cons)
  have split: "{(u, j). oVal j u \<in> set out}
             = {(u, j). oVal j u \<in> set o1} \<union> {(u, j). oVal j u \<in> set o2}"
    unfolding outM by auto
  have nts: "\<And>i t. TS i t \<notin> set ins" using Cons.prems(1) by simp
  show ?case
  proof (cases a)
    case (Val k tp v)
    show ?thesis
    proof (cases "\<not> past \<and> tp = 0")
      case True
      hence o1: "{(u, j). oVal j u \<in> set o1} = {}"
        and M1: "M1 = special_op past I dnc obs pend"
        using s1 unfolding Val by simp_all
      from Cons.hyps[OF nts s2[unfolded M1]] show ?thesis
        unfolding split o1 Val using True by (auto simp: pend_ok_def)
    next
      case notz: False
      hence pk: "pend_ok past tp" unfolding pend_ok_def by auto
      show ?thesis
      proof (cases "qualifies past I obs tp")
        case True
        hence o1e: "o1 = [oVal (tgt past tp) v]"
          and M1: "M1 = special_op past I dnc obs pend"
          using s1 unfolding Val using notz by simp_all
        have o1: "{(u, j). oVal j u \<in> set o1} = {(v, tgt past tp)}"
          unfolding o1e by auto
        from Cons.hyps[OF nts s2[unfolded M1]] show ?thesis
          unfolding split o1 Val using True pk by auto
      next
        case False
        hence o1: "{(u, j). oVal j u \<in> set o1} = {}"
          and M1: "M1 = special_op past I dnc obs (pend @ [(v, tp)])"
          using s1 unfolding Val using notz by simp_all
        from Cons.hyps[OF nts s2[unfolded M1]] show ?thesis
          unfolding split o1 Val using False by auto
      qed
    qed
  next
    case (TS i t)
    text \<open>Excluded by hypothesis: this batch carries no timestamp.\<close>
    have "TS i t \<in> set (a # ins)" unfolding TS by simp
    with Cons.prems(1) show ?thesis by blast
  next
    case (Cmp k lo hi)
    have o1e: "o1 = joint_claim (newly_special past lo hi dnc) lo hi"
      using s1 unfolding Cmp by (simp add: Let_def)
    have o1: "{(u, j). oVal j u \<in> set o1} = {}"
      unfolding o1e by (rule no_oVal_joint_claim)
    have M1: "M1 = special_op past I (tps_insert_range lo hi dnc) obs
                     [x \<leftarrow> pend. \<not> special_ok past (tps_insert_range lo hi dnc)
                        (tgt past (snd x))]"
      using s1 unfolding Cmp by (simp add: Let_def)
    from Cons.hyps[OF nts s2[unfolded M1]] show ?thesis
      unfolding split o1 Cmp by auto
  qed
qed


section \<open>Re-establishing the invariant across a timestamp\<close>

text \<open>The two observation-sequence conjuncts of \<^const>\<open>wf_special\<close> travel together and
  need the same hypotheses, so package them once.  These two say nothing about the completed set,
  which a timestamp event does move: the relay segment carries the child's own claim, so the first
  conjunct of \<^const>\<open>wf_special\<close> has to be re-established at
  \<^const>\<open>final_dnc\<close> and is handled separately by \<open>wf_special_step_dnc\<close>.\<close>

lemma wf_special_obs_TS:
  assumes wf: "wf_special \<pi> past I \<beta> dnc obs pend"
      and tau: "\<And>j. r\<tau> \<pi>' j = (if j = i then Some t else r\<tau> \<pi> j)"
      and vnone: "r\<tau> \<pi> i = None"
      and len: "rlength \<pi> \<le> rlength \<pi>'"
  shows "obs_reflects \<pi>' (insert_into_obsseq i t obs)"
    and "wf_obs_seq (insert_into_obsseq i t obs)"
  using obs_reflects_TS[OF wf_specialD_obs[OF wf] wf_specialD_wf[OF wf] tau vnone len]
        wf_obs_seq_TS[OF wf_specialD_obs[OF wf] wf_specialD_wf[OF wf] tau vnone len]
  by simp_all

section \<open>The two segments of a timestamp event, composed\<close>

text \<open>\<open>comp_op\<close> feeds the operator \<open>ii ev\<close> FIRST and the child's relayed
  outputs SECOND, so on an \<open>pTS\<close> event the batch is \<open>TS i t # ins\<close> with
  \<open>ins\<close> timestamp-free.  The halves emit for different reasons: the leading timestamp releases
  PENDING entries whose bounds have just narrowed, the relay carries the child's genuinely NEW
  verdicts.  \<^bold>\<open>The relay is evaluated at the UPDATED observation sequence\<close>, not the one
  the invariant names, which is the trap in composing these.

  Stated with the leading segment left as \<open>fst (step ...)\<close> so that this lemma does only the
  composition; \<open>special_op_TS_verdicts\<close> resolves that half separately.\<close>

lemma special_op_TS_batch_verdicts:
  assumes nts: "\<And>j u. TS j u \<notin> set ins"
      and st: "steps (special_op past I dnc obs pend) (TS i t # ins) = (out, M)"
  shows "{(u, j). oVal j u \<in> set out}
       = {(u, j). oVal j u \<in> set (fst (step (special_op past I dnc obs pend) (TS i t)))}
       \<union> {(u, j). \<exists>k tp. Val k tp u \<in> set ins \<and> pend_ok past tp
             \<and> qualifies past I (insert_into_obsseq i t obs) tp \<and> j = tgt past tp}"
proof -
  obtain o1 M1 where s1: "step (special_op past I dnc obs pend) (TS i t) = (o1, M1)"
    by fastforce
  obtain o2 M2 where s2: "steps M1 ins = (o2, M2)" by fastforce
  from st s1 s2 have outM: "out = o1 @ o2" by (simp add: steps_Cons)
  have o1eq: "o1 = fst (step (special_op past I dnc obs pend) (TS i t))" using s1 by simp
  have M1eq: "M1 = special_op past I dnc (insert_into_obsseq i t obs)
       (filter (\<lambda>x. \<not> qualifies past I (insert_into_obsseq i t obs) (snd x)) pend)"
    using s1 by (simp add: special_op_TS o_def case_prod_beta)
  have V2: "{(u, j). oVal j u \<in> set o2}
          = {(u, j). \<exists>k tp. Val k tp u \<in> set ins \<and> pend_ok past tp
                \<and> qualifies past I (insert_into_obsseq i t obs) tp \<and> j = tgt past tp}"
    by (rule special_op_verdict_steps[OF nts s2[unfolded M1eq]])
  show ?thesis unfolding outM o1eq[symmetric] using V2 by auto
qed

section \<open>Spec-level verdict law\<close>

text \<open>\<^const>\<open>Prev\<close> and \<^const>\<open>Next\<close> bind no variables, so the free-variable
  list passes straight through.  These are missing from \<open>fv_tra_simps\<close> (Base.thy), which
  covers only the spatial constructors and the window operators.\<close>

lemma fv_tra_Prev [simp]: "fv_tra (Prev I \<beta>) = fv_tra \<beta>"
  and fv_tra_Next [simp]: "fv_tra (Next I \<beta>) = fv_tra \<beta>"
  by (simp_all add: fv_tra_def)

lemma FV_tra_Prev [simp]: "FV_tra (Prev I \<beta>) = FV_tra \<beta>"
  and FV_tra_Next [simp]: "FV_tra (Next I \<beta>) = FV_tra \<beta>"
  by simp_all

text \<open>The specification's interval condition, named, in the mode-parametric shape the operator
  branches on.  \<open>wf_special_qualifies\<close> says the operator's \<^const>\<open>qualifies\<close>
  test and this are the same thing under the invariant, so the verdict obligation can be discharged
  entirely on the specification side.\<close>

definition bnd :: "'a rtrace \<Rightarrow> \<I> \<Rightarrow> bool \<Rightarrow> tp \<Rightarrow> bool" where
  "bnd \<pi> I past tp =
     ((thi past tp = tlo past tp \<and> mem 0 I) \<or>
      (\<forall>t t'. lower \<pi> (thi past tp) \<le> t \<longrightarrow> enat t \<le> upper \<pi> (thi past tp) \<longrightarrow>
              lower \<pi> (tlo past tp) \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> (tlo past tp) \<longrightarrow>
              mem (t - t') I))"

lemma wf_special_qualifies_bnd:
  assumes wf: "wf_special \<pi> past I \<beta> dnc obs pend"
  shows "qualifies past I obs tp \<longleftrightarrow> bnd \<pi> I past tp"
  unfolding bnd_def by (rule wf_special_qualifies[OF wf])

text \<open>A verdict of the parent is a verdict of the child, RETARGETED to the neighbouring
  time-point, exactly when the interval test is determined to hold there.  This is the same
  \<^const>\<open>tgt\<close> and the same \<^const>\<open>pend_ok\<close> the operator uses, which is what makes
  the two comparable at all.\<close>

lemma oooverdicts_Prev:
  "oooverdicts \<pi> (Prev I \<beta>)
     = {(u, tgt True tp) | u tp. (u, tp) \<in> oooverdicts \<pi> \<beta> \<and> pend_ok True tp
                                 \<and> bnd \<pi> I True tp}"
proof (intro set_eqI iffI)
  fix x assume "x \<in> oooverdicts \<pi> (Prev I \<beta>)"
  then obtain v i where x: "x = (map (the \<circ> v) (fv_tra \<beta>), i)"
    and ooomon: "ooomon \<pi> v i (Prev I \<beta>)" and dom: "FV_tra \<beta> \<subseteq> dom v"
    unfolding oooverdicts_def by auto
  from ooomon obtain j where ij: "i = Suc j" by (cases i) auto
  from ooomon[unfolded ij] have bnd: "bnd \<pi> I True j" and mb: "ooomon \<pi> v j \<beta>"
    unfolding bnd_def tlo_def thi_def by auto
  have "(map (the \<circ> v) (fv_tra \<beta>), j) \<in> oooverdicts \<pi> \<beta>"
    unfolding oooverdicts_def using mb dom by blast
  thus "x \<in> {(u, tgt True tp) | u tp. (u, tp) \<in> oooverdicts \<pi> \<beta> \<and> pend_ok True tp
                                      \<and> bnd \<pi> I True tp}"
    unfolding x ij using bnd by (auto simp: tgt_def pend_ok_def)
next
  fix x assume "x \<in> {(u, tgt True tp) | u tp. (u, tp) \<in> oooverdicts \<pi> \<beta> \<and> pend_ok True tp
                                              \<and> bnd \<pi> I True tp}"
  then obtain u tp where x: "x = (u, tgt True tp)" and mem: "(u, tp) \<in> oooverdicts \<pi> \<beta>"
    and bnd: "bnd \<pi> I True tp" by blast
  from mem obtain v where u: "u = map (the \<circ> v) (fv_tra \<beta>)" and mb: "ooomon \<pi> v tp \<beta>"
    and dom: "FV_tra \<beta> \<subseteq> dom v" unfolding oooverdicts_def by auto
  have "ooomon \<pi> v (Suc tp) (Prev I \<beta>)"
    using bnd mb unfolding bnd_def tlo_def thi_def by simp
  thus "x \<in> oooverdicts \<pi> (Prev I \<beta>)"
    unfolding x u oooverdicts_def using dom by (auto simp: tgt_def)
qed

lemma oooverdicts_Next:
  "oooverdicts \<pi> (Next I \<beta>)
     = {(u, i). (u, Suc i) \<in> oooverdicts \<pi> \<beta> \<and> bnd \<pi> I False (Suc i)}"
proof (intro set_eqI iffI)
  fix x assume "x \<in> oooverdicts \<pi> (Next I \<beta>)"
  then obtain v i where x: "x = (map (the \<circ> v) (fv_tra \<beta>), i)"
    and ooomon: "ooomon \<pi> v i (Next I \<beta>)" and dom: "FV_tra \<beta> \<subseteq> dom v"
    unfolding oooverdicts_def by auto
  from ooomon have bnd: "bnd \<pi> I False (Suc i)" and mb: "ooomon \<pi> v (Suc i) \<beta>"
    unfolding bnd_def tlo_def thi_def by auto
  have "(map (the \<circ> v) (fv_tra \<beta>), Suc i) \<in> oooverdicts \<pi> \<beta>"
    unfolding oooverdicts_def using mb dom by blast
  thus "x \<in> {(u, i). (u, Suc i) \<in> oooverdicts \<pi> \<beta> \<and> bnd \<pi> I False (Suc i)}"
    unfolding x using bnd by simp
next
  fix x assume "x \<in> {(u, i). (u, Suc i) \<in> oooverdicts \<pi> \<beta> \<and> bnd \<pi> I False (Suc i)}"
  then obtain u i where x: "x = (u, i)" and mem: "(u, Suc i) \<in> oooverdicts \<pi> \<beta>"
    and bnd: "bnd \<pi> I False (Suc i)" by auto
  from mem obtain v where u: "u = map (the \<circ> v) (fv_tra \<beta>)" and mb: "ooomon \<pi> v (Suc i) \<beta>"
    and dom: "FV_tra \<beta> \<subseteq> dom v" unfolding oooverdicts_def by auto
  have "ooomon \<pi> v i (Next I \<beta>)"
    using bnd mb unfolding bnd_def tlo_def thi_def by simp
  thus "x \<in> oooverdicts \<pi> (Next I \<beta>)"
    unfolding x u oooverdicts_def using dom by auto
qed


section \<open>The set the operator announces IS the specification's completed set\<close>

text \<open>\<^const>\<open>special_ok\<close> and the \<^const>\<open>Prev\<close>/\<^const>\<open>Next\<close> clauses
  of \<^const>\<open>compl_set\<close> were written to say the same thing; this records that they do.
  It is what turns \<open>special_op_announced_steps\<close>, which speaks of
  \<^const>\<open>special_ok\<close>, into the completion-delta half of \<open>step_ok\<close>.\<close>

lemma special_ok_compl_set_Prev:
  assumes "set_of dnc = compl_set \<pi> \<beta>"
  shows "{i. special_ok True dnc i} = compl_set \<pi> (Prev I \<beta>)"
  using assms unfolding special_ok_def covered_def by auto

lemma special_ok_compl_set_Next:
  assumes "set_of dnc = compl_set \<pi> \<beta>"
  shows "{i. special_ok False dnc i} = compl_set \<pi> (Next I \<beta>)"
  using assms unfolding special_ok_def covered_def by auto

section \<open>Collecting a pending entry loses nothing\<close>

text \<open>The GC drops a pending entry once its DESTINATION is decided.  That is only sound if such
  an entry can never fire afterwards, and \<^const>\<open>bnd\<close> is NOT antitone -- the bounds
  narrow as the trace grows, so an interval test can become true later.  The justification is
  therefore not monotonicity but FROZENNESS: a decided destination means the child has completed
  both neighbouring time-points, so both timestamps are known, so the bounds are already pinched to
  points and the test cannot change value again.

  This is the same fact the converse half of \<open>ooomon_mono_rev\<close> rests on, reused here at the
  operator level.\<close>

lemma special_ok_covers_both:
  assumes ok: "special_ok past t (tgt past tp)" and pk: "pend_ok past tp"
  shows "covered t (thi past tp)" and "covered t (tlo past tp)"
  using ok pk unfolding special_ok_def tgt_def thi_def tlo_def pend_ok_def
  by (cases past; auto)+

lemma bnd_collapse_known:
  assumes a: "r\<tau> \<pi> (thi past tp) = Some s" and b: "r\<tau> \<pi> (tlo past tp) = Some u"
  shows "bnd \<pi> I past tp = mem (s - u) I"
proof (cases "thi past tp = tlo past tp")
  case True
  hence "s = u" using a b by auto
  thus ?thesis
    unfolding bnd_def
    using True bounds_collapse[where P = "\<lambda>x y. mem (x - y) I", OF a b] by auto
next
  case False
  thus ?thesis
    unfolding bnd_def
    using bounds_collapse[where P = "\<lambda>x y. mem (x - y) I", OF a b] by auto
qed

text \<open>So the interval test is unchanged by any event that records no timestamp.  Together with
  \<open>compl_set_pVal\<close> this makes BOTH deltas of a Prev/Next step reduce to the child's own
  delta whenever the event is not a timestamp.\<close>

lemma bnd_cong:
  assumes tau: "\<And>j. r\<tau> \<pi>' j = r\<tau> \<pi> j" and len: "rlength \<pi> \<le> rlength \<pi>'"
  shows "bnd \<pi>' I past tp = bnd \<pi> I past tp"
  unfolding bnd_def lower_tau_cong[OF tau] upper_tau_cong[OF tau len] by simp

lemma bnd_pVal:
  "extends (pVal p i v) \<pi> \<pi>' \<Longrightarrow> bnd \<pi>' I past tp = bnd \<pi> I past tp"
  unfolding extends_def by (intro bnd_cong) simp_all

lemma bnd_pCmp:
  "extends (pCmp lo hi) \<pi> \<pi>' \<Longrightarrow> bnd \<pi>' I past tp = bnd \<pi> I past tp"
  unfolding extends_def by (intro bnd_cong) simp_all

lemma bnd_frozen:
  assumes ext: "extends ev \<pi> \<pi>'"
      and ok: "special_ok past dnc (tgt past tp)" and pk: "pend_ok past tp"
      and dn: "set_of dnc = compl_set \<pi> \<beta>"
  shows "bnd \<pi>' I past tp = bnd \<pi> I past tp"
proof -
  have c1: "covered dnc (thi past tp)" and c2: "covered dnc (tlo past tp)"
    using special_ok_covers_both[OF ok pk] by simp_all
  have d1: "thi past tp \<in> dset \<pi>" and d2: "tlo past tp \<in> dset \<pi>"
    using c1 c2 dn compl_set_subset_dset unfolding covered_def by blast+
  obtain s where s: "r\<tau> \<pi> (thi past tp) = Some s"
    using d1 dset_complete_has_ts by fastforce
  obtain u where u: "r\<tau> \<pi> (tlo past tp) = Some u"
    using d2 dset_complete_has_ts by fastforce
  have s': "r\<tau> \<pi>' (thi past tp) = Some s" and u': "r\<tau> \<pi>' (tlo past tp) = Some u"
    using extends_r\<tau>_mono[OF ext] s u by auto
  show ?thesis
    unfolding bnd_collapse_known[OF s u] bnd_collapse_known[OF s' u'] by simp
qed

text \<open>And the interval test the operator will apply after the insertion is exactly the
  specification's condition at the EXTENDED trace.  This is \<open>wf_special_qualifies_bnd\<close>
  moved across the timestamp, and it is what lets the verdict delta be stated purely in terms of
  \<^const>\<open>bnd\<close> at \<open>\<pi>'\<close>.\<close>

lemma qualifies_TS_bnd:
  assumes wf: "wf_special \<pi> past I \<beta> dnc obs pend"
      and tau: "\<And>j. r\<tau> \<pi>' j = (if j = i then Some t else r\<tau> \<pi> j)"
      and vnone: "r\<tau> \<pi> i = None"
      and len: "rlength \<pi> \<le> rlength \<pi>'"
  shows "qualifies past I (insert_into_obsseq i t obs) tp = bnd \<pi>' I past tp"
  unfolding qualifies_def bnd_def
  by (rule tp_qualifies_window[OF wf_special_obs_TS(1)[OF wf tau vnone len]])



text \<open>The batch's emission set, now stated ENTIRELY on the specification side: both halves are
  gated by \<^const>\<open>bnd\<close> at the extended trace rather than by the operator's
  \<^const>\<open>qualifies\<close> against its observation sequence.  This is the form the verdict
  conjunct of \<open>step_ok\<close> needs -- what is left is to identify the two halves with
  \<open>oooverdicts \<pi>' \<phi> - oooverdicts \<pi> \<phi>\<close>, using the invariant's characterisation of
  the pending list for the first and the child's own step delta for the second.\<close>

lemma special_op_TS_batch_verdicts_spec:
  assumes wf: "wf_special \<pi> past I \<beta> dnc obs pend"
      and tau: "\<And>j. r\<tau> \<pi>' j = (if j = i then Some t else r\<tau> \<pi> j)"
      and vnone: "r\<tau> \<pi> i = None"
      and len: "rlength \<pi> \<le> rlength \<pi>'"
      and nts: "\<And>j u. TS j u \<notin> set ins"
      and st: "steps (special_op past I dnc obs pend) (TS i t # ins) = (out, M)"
  shows "{(u, j). oVal j u \<in> set out}
       = {(u, tgt past tp) | u tp. (u, tp) \<in> set pend \<and> bnd \<pi>' I past tp}
       \<union> {(u, j). \<exists>k tp. Val k tp u \<in> set ins \<and> pend_ok past tp
             \<and> bnd \<pi>' I past tp \<and> j = tgt past tp}"
proof -
  have q: "\<And>tq. qualifies past I (insert_into_obsseq i t obs) tq = bnd \<pi>' I past tq"
    by (rule qualifies_TS_bnd[OF wf tau vnone len])
  show ?thesis
    unfolding special_op_TS_batch_verdicts[OF nts st] special_op_TS_verdicts q by simp
qed


text \<open>Both verdict laws have the same shape: take the child's verdicts, keep those the interval
  test decides, and move each to its destination.  Naming that makes the remaining set algebra
  uniform in the mode, which matters because \<^const>\<open>special_op\<close> is itself
  mode-parametric -- otherwise every step of the assembly would be duplicated.\<close>

definition retarget :: "bool \<Rightarrow> (Formula.name \<times> event_data list) rtrace \<Rightarrow> \<I>
                        \<Rightarrow> (event_data list \<times> tp) set \<Rightarrow> (event_data list \<times> tp) set" where
  "retarget past \<pi> I V =
     {(u, tgt past tp) | u tp. (u, tp) \<in> V \<and> pend_ok past tp \<and> bnd \<pi> I past tp}"

lemma oooverdicts_Prev_retarget:
  "oooverdicts \<pi> (Prev I \<beta>) = retarget True \<pi> I (oooverdicts \<pi> \<beta>)"
  unfolding retarget_def by (rule oooverdicts_Prev)

lemma oooverdicts_Next_retarget:
  "oooverdicts \<pi> (Next I \<beta>) = retarget False \<pi> I (oooverdicts \<pi> \<beta>)"
proof -
  have "retarget False \<pi> I (oooverdicts \<pi> \<beta>)
      = {(u, i). (u, Suc i) \<in> oooverdicts \<pi> \<beta> \<and> bnd \<pi> I False (Suc i)}"
  proof (intro set_eqI iffI)
    fix x assume "x \<in> retarget False \<pi> I (oooverdicts \<pi> \<beta>)"
    then obtain u tp where x: "x = (u, tgt False tp)" and m: "(u, tp) \<in> oooverdicts \<pi> \<beta>"
      and pk: "pend_ok False tp" and b: "bnd \<pi> I False tp"
      unfolding retarget_def by blast
    from pk obtain i where tpi: "tp = Suc i" unfolding pend_ok_def by (cases tp) auto
    show "x \<in> {(u, i). (u, Suc i) \<in> oooverdicts \<pi> \<beta> \<and> bnd \<pi> I False (Suc i)}"
      unfolding x tpi using m b unfolding tpi by (simp add: tgt_def)
  next
    fix x assume "x \<in> {(u, i). (u, Suc i) \<in> oooverdicts \<pi> \<beta> \<and> bnd \<pi> I False (Suc i)}"
    then obtain u i where x: "x = (u, i)" and m: "(u, Suc i) \<in> oooverdicts \<pi> \<beta>"
      and b: "bnd \<pi> I False (Suc i)" by auto
    have xt: "x = (u, tgt False (Suc i))" unfolding x by (simp add: tgt_def)
    show "x \<in> retarget False \<pi> I (oooverdicts \<pi> \<beta>)"
      unfolding retarget_def xt using m b by (auto simp: pend_ok_def)
  qed
  thus ?thesis unfolding oooverdicts_Next by simp
qed

text \<open>\<^const>\<open>tgt\<close> is injective where \<^const>\<open>pend_ok\<close> holds -- successor for
  \<open>Prev\<close>, predecessor off zero for \<open>Next\<close> -- so retargeting does not merge distinct
  verdicts.  That is what lets the emission set be compared with a set DIFFERENCE rather than only
  with a union.\<close>

lemma tgt_inj:
  assumes "pend_ok past a" and "pend_ok past b" and "tgt past a = tgt past b"
  shows "a = b"
  using assms unfolding tgt_def pend_ok_def by (cases past) auto



text \<open>The delta identity, as PURE set algebra: \<^const>\<open>bnd\<close> is opaque here and no
  operator appears.  An emitted verdict is new for exactly one of two reasons -- its time-point is a
  child verdict that was already present but whose interval test was UNDECIDED before and is decided
  now, or it is a child verdict that has only just arrived.  The first family is what the pending
  list exists to hold.

  \<open>tgt_inj\<close> is what makes this a DIFFERENCE rather than merely a union: without it two
  distinct source time-points could collide on one destination and an old verdict could mask a new
  one.\<close>

lemma retarget_delta:
  assumes sub: "V \<subseteq> V'"
  shows "retarget past \<pi>' I V' - retarget past \<pi> I V
       = {(u, tgt past tp) | u tp. (u, tp) \<in> V \<and> pend_ok past tp
             \<and> bnd \<pi>' I past tp \<and> \<not> bnd \<pi> I past tp}
       \<union> {(u, tgt past tp) | u tp. (u, tp) \<in> V' - V \<and> pend_ok past tp
             \<and> bnd \<pi>' I past tp}"
proof (intro set_eqI iffI)
  fix x assume "x \<in> retarget past \<pi>' I V' - retarget past \<pi> I V"
  hence inn: "x \<in> retarget past \<pi>' I V'" and outt: "x \<notin> retarget past \<pi> I V" by auto
  from inn obtain u tp where x: "x = (u, tgt past tp)" and m: "(u, tp) \<in> V'"
    and pk: "pend_ok past tp" and b': "bnd \<pi>' I past tp"
    unfolding retarget_def by blast
  have nold: "\<not> ((u, tp) \<in> V \<and> bnd \<pi> I past tp)"
  proof
    assume A: "(u, tp) \<in> V \<and> bnd \<pi> I past tp"
    have "x \<in> retarget past \<pi> I V" unfolding retarget_def x using A pk by blast
    thus False using outt by simp
  qed
  show "x \<in> {(u, tgt past tp) | u tp. (u, tp) \<in> V \<and> pend_ok past tp
                \<and> bnd \<pi>' I past tp \<and> \<not> bnd \<pi> I past tp}
          \<union> {(u, tgt past tp) | u tp. (u, tp) \<in> V' - V \<and> pend_ok past tp
                \<and> bnd \<pi>' I past tp}"
  proof (cases "(u, tp) \<in> V")
    case True
    hence "\<not> bnd \<pi> I past tp" using nold by simp
    thus ?thesis unfolding x using True pk b' by blast
  next
    case False
    hence "(u, tp) \<in> V' - V" using m by simp
    thus ?thesis unfolding x using pk b' by blast
  qed
next
  fix x assume "x \<in> {(u, tgt past tp) | u tp. (u, tp) \<in> V \<and> pend_ok past tp
                        \<and> bnd \<pi>' I past tp \<and> \<not> bnd \<pi> I past tp}
                  \<union> {(u, tgt past tp) | u tp. (u, tp) \<in> V' - V \<and> pend_ok past tp
                        \<and> bnd \<pi>' I past tp}"
  then obtain u tp where x: "x = (u, tgt past tp)" and m': "(u, tp) \<in> V'"
    and pk: "pend_ok past tp" and b': "bnd \<pi>' I past tp"
    and nold: "\<not> ((u, tp) \<in> V \<and> bnd \<pi> I past tp)"
    using sub by blast
  have inn: "x \<in> retarget past \<pi>' I V'"
    unfolding retarget_def x using m' pk b' by blast
  have outt: "x \<notin> retarget past \<pi> I V"
  proof
    assume "x \<in> retarget past \<pi> I V"
    then obtain w tq where xw: "x = (w, tgt past tq)" and mq: "(w, tq) \<in> V"
      and pq: "pend_ok past tq" and bq: "bnd \<pi> I past tq"
      unfolding retarget_def by blast
    have uw: "u = w" and tt: "tgt past tp = tgt past tq" using x xw by auto
    have "tp = tq" by (rule tgt_inj[OF pk pq tt])
    thus False using nold mq bq uw by simp
  qed
  show "x \<in> retarget past \<pi>' I V' - retarget past \<pi> I V" using inn outt by simp
qed


text \<open>\<^bold>\<open>Why the garbage collection is compatible with COMPLETENESS.\<close>  The pending
  list deliberately drops entries whose destination the child has decided, so those entries can never
  fire afterwards.  That would lose verdicts if such an entry could still be NEW -- but it cannot:
  by \<open>bnd_frozen\<close> its interval test is already frozen, so if the test holds at the extended
  trace it held before, and the verdict was therefore emitted at the earlier step.  A collected entry
  is thus never part of the delta, which is exactly what the reconciliation needs.\<close>


text \<open>Contrapositive, in the form the delta uses it: nothing the collection dropped appears in
  the difference.\<close>



text \<open>\<^bold>\<open>The pending list IS the delta's old-verdict source.\<close>  This is where the
  invariant earns its keep, and it closes the verdict conjunct: the entries the operator holds
  pending, once the interval test decides them, are exactly the already-known child verdicts that
  become parent verdicts now and were not parent verdicts before.

  The forward inclusion is the invariant read off directly.  The converse is where the GC could have
  lost something: an old child verdict newly decided must be FOUND in the pending list, and the only
  way it could be missing is if it had been collected -- which \<open>bnd_frozen\<close> rules out,
  since a collected entry has a frozen test and so cannot go from undecided to decided.\<close>

lemma pend_is_delta_source:
  assumes wf: "wf_special \<pi> past I \<beta> dnc obs pend"
      and ext: "extends ev \<pi> \<pi>'"
  shows "{(u, tgt past tp) | u tp. (u, tp) \<in> set pend \<and> bnd \<pi>' I past tp}
       = {(u, tgt past tp) | u tp. (u, tp) \<in> oooverdicts \<pi> \<beta> \<and> pend_ok past tp
             \<and> bnd \<pi>' I past tp \<and> \<not> bnd \<pi> I past tp}"
proof -
  have dn: "set_of dnc = compl_set \<pi> \<beta>" by (rule wf_specialD_dnc[OF wf])
  have pe: "set pend = {(v, tp) \<in> oooverdicts \<pi> \<beta>. pend_ok past tp \<and>
                 \<not> qualifies past I obs tp \<and> \<not> special_ok past dnc (tgt past tp)}"
    using wf unfolding wf_special_def by simp
  have q: "\<And>tq. qualifies past I obs tq = bnd \<pi> I past tq"
    by (rule wf_special_qualifies_bnd[OF wf])
  show ?thesis
  proof (intro set_eqI iffI)
    fix x assume "x \<in> {(u, tgt past tp) | u tp. (u, tp) \<in> set pend \<and> bnd \<pi>' I past tp}"
    then obtain u tp where x: "x = (u, tgt past tp)" and mp: "(u, tp) \<in> set pend"
      and b': "bnd \<pi>' I past tp" by blast
    have mv: "(u, tp) \<in> oooverdicts \<pi> \<beta>" and pk: "pend_ok past tp"
      and nq: "\<not> qualifies past I obs tp"
      using mp unfolding pe by auto
    have nb: "\<not> bnd \<pi> I past tp" using nq q by simp
    show "x \<in> {(u, tgt past tp) | u tp. (u, tp) \<in> oooverdicts \<pi> \<beta> \<and> pend_ok past tp
             \<and> bnd \<pi>' I past tp \<and> \<not> bnd \<pi> I past tp}"
      unfolding x using mv pk b' nb by blast
  next
    fix x assume "x \<in> {(u, tgt past tp) | u tp. (u, tp) \<in> oooverdicts \<pi> \<beta> \<and> pend_ok past tp
             \<and> bnd \<pi>' I past tp \<and> \<not> bnd \<pi> I past tp}"
    then obtain u tp where x: "x = (u, tgt past tp)" and mv: "(u, tp) \<in> oooverdicts \<pi> \<beta>"
      and pk: "pend_ok past tp" and b': "bnd \<pi>' I past tp" and nb: "\<not> bnd \<pi> I past tp"
      by blast
    have nok: "\<not> special_ok past dnc (tgt past tp)"
    proof
      assume ok: "special_ok past dnc (tgt past tp)"
      have "bnd \<pi>' I past tp = bnd \<pi> I past tp" by (rule bnd_frozen[OF ext ok pk dn])
      thus False using b' nb by simp
    qed
    have "(u, tp) \<in> set pend" unfolding pe using mv pk nb nok q by simp
    thus "x \<in> {(u, tgt past tp) | u tp. (u, tp) \<in> set pend \<and> bnd \<pi>' I past tp}"
      unfolding x using b' by blast
  qed
qed


text \<open>\<^bold>\<open>The verdict conjunct of the step obligation, for a timestamp event.\<close>  Every
  piece is now in place and the proof is a chain of four rewrites: the operator's batch splits into
  its two segments and moves to the specification side; the pending half is identified with the
  old-verdicts-newly-decided family; the relayed half is the child's own delta; and the
  specification side decomposes the same way by \<open>retarget_delta\<close>.

  \<open>vnone\<close> is what \<open>valid (pTS i t)\<close> supplies -- a timestamp may only be recorded
  where none is -- and is taken as a hypothesis here rather than unfolded, so this lemma does not
  depend on the shape of the input contract.\<close>

lemma special_op_TS_verdict_delta_Prev:
  assumes wf: "wf_special \<pi> True I \<beta> dnc obs pend"
      and ext: "extends (pTS i t) \<pi> \<pi>'"
      and vnone: "r\<tau> \<pi> i = None"
      and nts: "\<And>j u. TS j u \<notin> set ins"
      and st: "steps (special_op True I dnc obs pend) (TS i t # ins) = (out, M)"
      and child: "{(u, tp). \<exists>k. Val k tp u \<in> set ins}
                  = oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>"
  shows "{(u, j). oVal j u \<in> set out}
       = oooverdicts \<pi>' (Prev I \<beta>) - oooverdicts \<pi> (Prev I \<beta>)"
proof -
  have tau: "\<And>j. r\<tau> \<pi>' j = (if j = i then Some t else r\<tau> \<pi> j)"
    using ext unfolding extends_def by simp
  have len: "rlength \<pi> \<le> rlength \<pi>'" using ext unfolding extends_def by simp
  have sub: "oooverdicts \<pi> \<beta> \<subseteq> oooverdicts \<pi>' \<beta>" by (rule oooverdicts_mono[OF ext])
  have L: "{(u, j). oVal j u \<in> set out}
         = {(u, tgt True tp) | u tp. (u, tp) \<in> set pend \<and> bnd \<pi>' I True tp}
         \<union> {(u, j). \<exists>k tp. Val k tp u \<in> set ins \<and> pend_ok True tp
               \<and> bnd \<pi>' I True tp \<and> j = tgt True tp}"
    by (rule special_op_TS_batch_verdicts_spec[OF wf tau vnone len nts st])
  have L2: "{(u, j). \<exists>k tp. Val k tp u \<in> set ins \<and> pend_ok True tp
               \<and> bnd \<pi>' I True tp \<and> j = tgt True tp}
          = {(u, tgt True tp) | u tp. (u, tp) \<in> oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>
               \<and> pend_ok True tp \<and> bnd \<pi>' I True tp}"
    using child by blast
  have P: "{(u, tgt True tp) | u tp. (u, tp) \<in> set pend \<and> bnd \<pi>' I True tp}
         = {(u, tgt True tp) | u tp. (u, tp) \<in> oooverdicts \<pi> \<beta> \<and> pend_ok True tp
               \<and> bnd \<pi>' I True tp \<and> \<not> bnd \<pi> I True tp}"
    by (rule pend_is_delta_source[OF wf ext])
  have R: "oooverdicts \<pi>' (Prev I \<beta>) - oooverdicts \<pi> (Prev I \<beta>)
         = {(u, tgt True tp) | u tp. (u, tp) \<in> oooverdicts \<pi> \<beta> \<and> pend_ok True tp
               \<and> bnd \<pi>' I True tp \<and> \<not> bnd \<pi> I True tp}
         \<union> {(u, tgt True tp) | u tp. (u, tp) \<in> oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>
               \<and> pend_ok True tp \<and> bnd \<pi>' I True tp}"
    unfolding oooverdicts_Prev_retarget by (rule retarget_delta[OF sub])
  show ?thesis unfolding L L2 P R by simp
qed


lemma announced_append: "announced (xs @ ys) = announced xs \<union> announced ys"
  by (induct xs rule: announced.induct) auto

text \<open>A batch carrying no claim announces nothing: the operator emits an
  \<^const>\<open>oCmp\<close> only on the \<^const>\<open>Cmp\<close> branch.  This serves the FACT path:
  on a fact event the child's completion delta is empty by \<open>compl_set_pVal\<close>, so no
  \<^const>\<open>Cmp\<close> reaches this operator and the whole batch is claim-free.  It does NOT
  serve the timestamp path, where the relay may carry a genuine claim.\<close>

lemma special_op_no_claim_steps:
  "(\<forall>k lo hi. Cmp k lo hi \<in> set ins \<longrightarrow> hi \<le> lo) \<Longrightarrow>
   steps (special_op past I dnc obs pend) ins = (out, M) \<Longrightarrow>
   announced out = {}"
proof (induct ins arbitrary: dnc obs pend out M)
  case Nil thus ?case by simp
next
  case (Cons a ins)
  obtain o1 M1 where s1: "step (special_op past I dnc obs pend) a = (o1, M1)" by fastforce
  obtain o2 M2 where s2: "steps M1 ins = (o2, M2)" by fastforce
  from Cons.prems(2) s1 s2 have outM: "out = o1 @ o2" by (simp add: steps_Cons)
  have C: "\<forall>k lo hi. Cmp k lo hi \<in> set ins \<longrightarrow> hi \<le> lo"
    using Cons.prems(1) by auto
  text \<open>The claim branch is no longer a contradiction but a computation: a degenerate range makes
    \<^const>\<open>newly_special\<close> empty, and \<^const>\<open>joint_claim\<close> of the empty set is the
    empty list, so this branch emits nothing either.\<close>
  have A1: "announced o1 = {}"
  proof (cases a)
    case (Val k tp v)
    have "\<forall>x \<in> set o1. \<exists>j w. x = oVal j w"
      using s1 unfolding Val by (auto split: if_splits)
    thus ?thesis by (rule announced_no_Cmp)
  next
    case (TS j u)
    have "o1 = map (\<lambda>(v, tp). oVal (tgt past tp) v)
            (filter (\<lambda>(v, tp). qualifies past I (insert_into_obsseq j u obs) tp) pend)"
      using s1 unfolding TS by (simp add: special_op_TS)
    hence "\<forall>x \<in> set o1. \<exists>j w. x = oVal j w" by auto
    thus ?thesis by (rule announced_no_Cmp)
  next
    case (Cmp k lo hi)
    have le: "hi \<le> lo" using Cons.prems(1) unfolding Cmp by auto
    have "o1 = joint_claim (newly_special past lo hi dnc) lo hi"
      using s1 unfolding Cmp by (simp add: Let_def)
    thus ?thesis by (simp add: joint_claim_id[OF le])
  qed
  have M1e: "\<exists>dnc' obs' pend'. M1 = special_op past I dnc' obs' pend'"
    using s1 by (cases a) (auto simp: special_op_TS Let_def split: if_splits)
  then obtain dnc' obs' pend' where M1: "M1 = special_op past I dnc' obs' pend'" by blast
  have A2: "announced o2 = {}" by (rule Cons.hyps[OF C s2[unfolded M1]])
  show ?case unfolding outM announced_append A1 A2 by simp
qed


text \<open>Relaying a child's batch grows this operator's completed set by exactly what the child
  announced: \<^const>\<open>oi\<close> turns each \<^const>\<open>oCmp\<close> into an
  \<^const>\<open>Cmp\<close> and \<^const>\<open>final_dnc\<close> absorbs it, while verdicts pass through
  untouched.  The unary analogue of the binary \<open>set_of_final_dn_map_oi_same\<close>.\<close>

lemma set_of_final_dnc_map_oi:
  "set_of (final_dnc dnc (map (oi k) outs)) = set_of dnc \<union> announced outs"
proof (induct outs arbitrary: dnc)
  case Nil thus ?case by simp
next
  case (Cons y outs)
  show ?case
  proof (cases y)
    case (oVal j v) thus ?thesis using Cons.hyps by simp
  next
    case (oCmp lo hi)
    have "set_of (final_dnc dnc (map (oi k) (y # outs)))
        = set_of (final_dnc (tps_insert_range lo hi dnc) (map (oi k) outs))"
      unfolding oCmp by simp
    also have "\<dots> = set_of (tps_insert_range lo hi dnc) \<union> announced outs"
      by (rule Cons.hyps)
    also have "\<dots> = set_of dnc \<union> ({lo ..< hi} \<union> announced outs)" by auto
    finally show ?thesis unfolding oCmp by simp
  qed
qed

text \<open>A legal output batch never re-announces: what it claims is disjoint from what was already
  announced.  This is what turns a UNION equation into a DIFFERENCE.\<close>

lemma valid_outputs_announced_disjoint:
  "valid_outputs D n os \<Longrightarrow> announced os \<inter> D = {}"
proof (induct os arbitrary: D)
  case Nil thus ?case by simp
next
  case (Cons y os)
  show ?case
  proof (cases y)
    case (oVal j v) thus ?thesis using Cons by simp
  next
    case (oCmp lo hi)
    from Cons.prems oCmp have d: "{lo ..< hi} \<inter> D = {}"
      and r: "valid_outputs (D \<union> {lo ..< hi}) n os" by simp_all
    have "announced os \<inter> (D \<union> {lo ..< hi}) = {}" by (rule Cons.hyps[OF r])
    thus ?thesis unfolding oCmp using d by auto
  qed
qed

text \<open>The \<open>dnc\<close> conjunct of invariant preservation, standalone.  The timestamp TOKEN
  contributes nothing to the completed set, so the batch's effect is entirely the relay's -- but the
  relay is NOT claim-free: on a timestamp event the wire feeds the timestamp first and the child's
  relay after, and that relay carries whatever the child announced.  So the set the batch ends with
  is \<open>dnc\<close> grown by the child's announcement, which by the child's own step obligation is
  the specification's new completed set.\<close>

lemma wf_special_step_dnc:
  assumes wf: "wf_special \<pi> past I \<beta> dnc obs pend"
      and chann: "announced outs = compl_set \<pi>' \<beta> - compl_set \<pi> \<beta>"
      and mono: "compl_set \<pi> \<beta> \<subseteq> compl_set \<pi>' \<beta>"
  shows "set_of (final_dnc dnc (TS i t # map (oi k) outs)) = compl_set \<pi>' \<beta>"
proof -
  have dn: "set_of dnc = compl_set \<pi> \<beta>" by (rule wf_specialD_dnc[OF wf])
  have "final_dnc dnc (TS i t # map (oi k) outs) = final_dnc dnc (map (oi k) outs)"
    by simp
  hence "set_of (final_dnc dnc (TS i t # map (oi k) outs))
       = set_of dnc \<union> announced outs"
    by (simp add: set_of_final_dnc_map_oi)
  also have "\<dots> = compl_set \<pi> \<beta> \<union> (compl_set \<pi>' \<beta> - compl_set \<pi> \<beta>)"
    unfolding dn chann ..
  also have "\<dots> = compl_set \<pi>' \<beta>" using mono by blast
  finally show ?thesis .
qed


text \<open>\<^bold>\<open>The completion conjunct for a timestamp event.\<close>  It is NOT vacuous.  The
  timestamp token announces nothing of its own, but the batch is \<open>TS i t # relay\<close> and the
  relay may carry a genuine claim, which the operator processes through its ordinary
  \<^const>\<open>Cmp\<close> branch.  So this is the SAME computation as on a claim event, run over a
  batch with a timestamp in front: \<^const>\<open>final_dnc\<close> steps over the timestamp, what the
  batch ends with is the child's announcement absorbed into \<open>dnc\<close>, and legality supplies
  the disjointness that turns the union into a difference.  Nothing here appeals to a timestamp
  leaving the specification's completed set unmoved, so the argument survives a completion set that
  a timestamp CAN move.  The price is that the statement is now per-constructor: the old vacuous
  form could be stated for an arbitrary \<open>\<phi>\<close> only because both sides were empty.\<close>

lemma special_op_TS_completion_delta_Prev:
  assumes wf: "wf_special \<pi> True I \<beta> dnc obs pend"
      and st: "steps (special_op True I dnc obs pend)
                 (TS i t # map (oi k) outs) = (out, M)"
      and chann: "announced outs = compl_set \<pi>' \<beta> - compl_set \<pi> \<beta>"
      and mono: "compl_set \<pi> \<beta> \<subseteq> compl_set \<pi>' \<beta>"
      and leg: "valid_outputs {j. special_ok True dnc j} n out"
  shows "announced out = compl_set \<pi>' (Prev I \<beta>) - compl_set \<pi> (Prev I \<beta>)"
proof -
  have dn: "set_of dnc = compl_set \<pi> \<beta>" by (rule wf_specialD_dnc[OF wf])
  have fin: "set_of (final_dnc dnc (TS i t # map (oi k) outs)) = compl_set \<pi>' \<beta>"
    by (rule wf_special_step_dnc[OF wf chann mono])
  have A: "announced out \<union> {j. special_ok True dnc j}
         = {j. special_ok True (final_dnc dnc (TS i t # map (oi k) outs)) j}"
    by (rule special_op_announced_steps[OF st])
  have S0: "{j. special_ok True dnc j} = compl_set \<pi> (Prev I \<beta>)"
    by (rule special_ok_compl_set_Prev[OF dn])
  have S1: "{j. special_ok True (final_dnc dnc (TS i t # map (oi k) outs)) j}
          = compl_set \<pi>' (Prev I \<beta>)"
    by (rule special_ok_compl_set_Prev[OF fin])
  have U: "announced out \<union> compl_set \<pi> (Prev I \<beta>) = compl_set \<pi>' (Prev I \<beta>)"
    using A unfolding S0 S1 .
  have D: "announced out \<inter> compl_set \<pi> (Prev I \<beta>) = {}"
    using valid_outputs_announced_disjoint[OF leg] unfolding S0 .
  show ?thesis using U D by blast
qed

lemma special_op_TS_completion_delta_Next:
  assumes wf: "wf_special \<pi> False I \<beta> dnc obs pend"
      and st: "steps (special_op False I dnc obs pend)
                 (TS i t # map (oi k) outs) = (out, M)"
      and chann: "announced outs = compl_set \<pi>' \<beta> - compl_set \<pi> \<beta>"
      and mono: "compl_set \<pi> \<beta> \<subseteq> compl_set \<pi>' \<beta>"
      and leg: "valid_outputs {j. special_ok False dnc j} n out"
  shows "announced out = compl_set \<pi>' (Next I \<beta>) - compl_set \<pi> (Next I \<beta>)"
proof -
  have dn: "set_of dnc = compl_set \<pi> \<beta>" by (rule wf_specialD_dnc[OF wf])
  have fin: "set_of (final_dnc dnc (TS i t # map (oi k) outs)) = compl_set \<pi>' \<beta>"
    by (rule wf_special_step_dnc[OF wf chann mono])
  have A: "announced out \<union> {j. special_ok False dnc j}
         = {j. special_ok False (final_dnc dnc (TS i t # map (oi k) outs)) j}"
    by (rule special_op_announced_steps[OF st])
  have S0: "{j. special_ok False dnc j} = compl_set \<pi> (Next I \<beta>)"
    by (rule special_ok_compl_set_Next[OF dn])
  have S1: "{j. special_ok False (final_dnc dnc (TS i t # map (oi k) outs)) j}
          = compl_set \<pi>' (Next I \<beta>)"
    by (rule special_ok_compl_set_Next[OF fin])
  have U: "announced out \<union> compl_set \<pi> (Next I \<beta>) = compl_set \<pi>' (Next I \<beta>)"
    using A unfolding S0 S1 .
  have D: "announced out \<inter> compl_set \<pi> (Next I \<beta>) = {}"
    using valid_outputs_announced_disjoint[OF leg] unfolding S0 .
  show ?thesis using U D by blast
qed


text \<open>\<^bold>\<open>The step obligation itself, for a timestamp event and the Prev mode.\<close>  All
  three conjuncts of \<^const>\<open>step_ok\<close> at once.  The arity side conditions the legality
  lemma needs are not assumed: they follow from the invariant, since a pending entry is a child
  verdict and \<^const>\<open>oooverdicts\<close> fixes tuple length.

  Legality is computed BEFORE the completion conjunct, because the latter consumes it: disjointness
  of what is announced from what was already announced is exactly the freshness half of
  \<^const>\<open>valid_outputs\<close>.  This is the same order the claim-event twin uses.\<close>

lemma special_op_TS_step_ok_Prev:
  assumes wf: "wf_special \<pi> True I \<beta> dnc obs pend"
      and ext: "extends (pTS i t) \<pi> \<pi>'"
      and vnone: "r\<tau> \<pi> i = None"
      and nts: "\<And>j u. TS j u \<notin> set (map (oi k) outs)"
      and st: "steps (special_op True I dnc obs pend)
                 (TS i t # map (oi k) outs) = (out, M)"
      and child: "{(u, tp). \<exists>k'. Val k' tp u \<in> set (map (oi k) outs)}
                  = oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>"
      and chann: "announced outs = compl_set \<pi>' \<beta> - compl_set \<pi> \<beta>"
      and mono: "compl_set \<pi> \<beta> \<subseteq> compl_set \<pi>' \<beta>"
      and leg: "valid_inputs (\<lambda>_::1. dnc) (\<lambda>_::1. attrs) (TS i t # map (oi k) outs)"
      and la: "length attrs = length (fv_tra \<beta>)"
  shows "step_ok \<pi> \<pi>' out (Prev I \<beta>)"
proof -
  have dn: "set_of dnc = compl_set \<pi> \<beta>" by (rule wf_specialD_dnc[OF wf])
  have P: "\<And>v tp. (v, tp) \<in> set pend \<Longrightarrow>
      length v = length (fv_tra \<beta>) \<and> pend_ok True tp
      \<and> \<not> special_ok True dnc (tgt True tp)"
  proof -
    fix v tp assume m: "(v, tp) \<in> set pend"
    have mv: "(v, tp) \<in> oooverdicts \<pi> \<beta>" by (rule wf_specialD_pend(1)[OF wf m])
    have lv: "length v = length (fv_tra \<beta>)" by (rule oooverdicts_length[OF mv])
    show "length v = length (fv_tra \<beta>) \<and> pend_ok True tp
          \<and> \<not> special_ok True dnc (tgt True tp)"
      using lv wf_specialD_pend(2)[OF wf m] wf_specialD_pend(4)[OF wf m] by simp
  qed
  have L: "valid_outputs {j. special_ok True dnc j} (length (fv_tra \<beta>)) out"
    by (rule special_op_legal_steps[OF leg la P st])
  have V: "{(u, j). oVal j u \<in> set out}
         = oooverdicts \<pi>' (Prev I \<beta>) - oooverdicts \<pi> (Prev I \<beta>)"
    by (rule special_op_TS_verdict_delta_Prev[OF wf ext vnone nts st child])
  have A: "announced out = compl_set \<pi>' (Prev I \<beta>) - compl_set \<pi> (Prev I \<beta>)"
    by (rule special_op_TS_completion_delta_Prev[OF wf st chann mono L])
  have S: "{j. special_ok True dnc j} = compl_set \<pi> (Prev I \<beta>)"
    by (rule special_ok_compl_set_Prev[OF dn])
  show ?thesis unfolding step_ok_def using V A L[unfolded S] by simp
qed


text \<open>The \<^const>\<open>Next\<close> twin.  Everything the \<open>Prev\<close> versions rest on is
  either mode-parametric or constructor-generic, so only the two statements themselves change: the
  mode flag, and which of the two \<open>retarget\<close> verdict laws is used.\<close>

lemma special_op_TS_verdict_delta_Next:
  assumes wf: "wf_special \<pi> False I \<beta> dnc obs pend"
      and ext: "extends (pTS i t) \<pi> \<pi>'"
      and vnone: "r\<tau> \<pi> i = None"
      and nts: "\<And>j u. TS j u \<notin> set ins"
      and st: "steps (special_op False I dnc obs pend) (TS i t # ins) = (out, M)"
      and child: "{(u, tp). \<exists>k. Val k tp u \<in> set ins}
                  = oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>"
  shows "{(u, j). oVal j u \<in> set out}
       = oooverdicts \<pi>' (Next I \<beta>) - oooverdicts \<pi> (Next I \<beta>)"
proof -
  have tau: "\<And>j. r\<tau> \<pi>' j = (if j = i then Some t else r\<tau> \<pi> j)"
    using ext unfolding extends_def by simp
  have len: "rlength \<pi> \<le> rlength \<pi>'" using ext unfolding extends_def by simp
  have sub: "oooverdicts \<pi> \<beta> \<subseteq> oooverdicts \<pi>' \<beta>" by (rule oooverdicts_mono[OF ext])
  have L: "{(u, j). oVal j u \<in> set out}
         = {(u, tgt False tp) | u tp. (u, tp) \<in> set pend \<and> bnd \<pi>' I False tp}
         \<union> {(u, j). \<exists>k tp. Val k tp u \<in> set ins \<and> pend_ok False tp
               \<and> bnd \<pi>' I False tp \<and> j = tgt False tp}"
    by (rule special_op_TS_batch_verdicts_spec[OF wf tau vnone len nts st])
  have L2: "{(u, j). \<exists>k tp. Val k tp u \<in> set ins \<and> pend_ok False tp
               \<and> bnd \<pi>' I False tp \<and> j = tgt False tp}
          = {(u, tgt False tp) | u tp. (u, tp) \<in> oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>
               \<and> pend_ok False tp \<and> bnd \<pi>' I False tp}"
    using child by blast
  have P: "{(u, tgt False tp) | u tp. (u, tp) \<in> set pend \<and> bnd \<pi>' I False tp}
         = {(u, tgt False tp) | u tp. (u, tp) \<in> oooverdicts \<pi> \<beta> \<and> pend_ok False tp
               \<and> bnd \<pi>' I False tp \<and> \<not> bnd \<pi> I False tp}"
    by (rule pend_is_delta_source[OF wf ext])
  have R: "oooverdicts \<pi>' (Next I \<beta>) - oooverdicts \<pi> (Next I \<beta>)
         = {(u, tgt False tp) | u tp. (u, tp) \<in> oooverdicts \<pi> \<beta> \<and> pend_ok False tp
               \<and> bnd \<pi>' I False tp \<and> \<not> bnd \<pi> I False tp}
         \<union> {(u, tgt False tp) | u tp. (u, tp) \<in> oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>
               \<and> pend_ok False tp \<and> bnd \<pi>' I False tp}"
    unfolding oooverdicts_Next_retarget by (rule retarget_delta[OF sub])
  show ?thesis unfolding L L2 P R by simp
qed


lemma special_op_TS_step_ok_Next:
  assumes wf: "wf_special \<pi> False I \<beta> dnc obs pend"
      and ext: "extends (pTS i t) \<pi> \<pi>'"
      and vnone: "r\<tau> \<pi> i = None"
      and nts: "\<And>j u. TS j u \<notin> set (map (oi k) outs)"
      and st: "steps (special_op False I dnc obs pend)
                 (TS i t # map (oi k) outs) = (out, M)"
      and child: "{(u, tp). \<exists>k'. Val k' tp u \<in> set (map (oi k) outs)}
                  = oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>"
      and chann: "announced outs = compl_set \<pi>' \<beta> - compl_set \<pi> \<beta>"
      and mono: "compl_set \<pi> \<beta> \<subseteq> compl_set \<pi>' \<beta>"
      and leg: "valid_inputs (\<lambda>_::1. dnc) (\<lambda>_::1. attrs) (TS i t # map (oi k) outs)"
      and la: "length attrs = length (fv_tra \<beta>)"
  shows "step_ok \<pi> \<pi>' out (Next I \<beta>)"
proof -
  have dn: "set_of dnc = compl_set \<pi> \<beta>" by (rule wf_specialD_dnc[OF wf])
  have P: "\<And>v tp. (v, tp) \<in> set pend \<Longrightarrow>
      length v = length (fv_tra \<beta>) \<and> pend_ok False tp
      \<and> \<not> special_ok False dnc (tgt False tp)"
  proof -
    fix v tp assume m: "(v, tp) \<in> set pend"
    have mv: "(v, tp) \<in> oooverdicts \<pi> \<beta>" by (rule wf_specialD_pend(1)[OF wf m])
    have lv: "length v = length (fv_tra \<beta>)" by (rule oooverdicts_length[OF mv])
    show "length v = length (fv_tra \<beta>) \<and> pend_ok False tp
          \<and> \<not> special_ok False dnc (tgt False tp)"
      using lv wf_specialD_pend(2)[OF wf m] wf_specialD_pend(4)[OF wf m] by simp
  qed
  have L: "valid_outputs {j. special_ok False dnc j} (length (fv_tra \<beta>)) out"
    by (rule special_op_legal_steps[OF leg la P st])
  have V: "{(u, j). oVal j u \<in> set out}
         = oooverdicts \<pi>' (Next I \<beta>) - oooverdicts \<pi> (Next I \<beta>)"
    by (rule special_op_TS_verdict_delta_Next[OF wf ext vnone nts st child])
  have A: "announced out = compl_set \<pi>' (Next I \<beta>) - compl_set \<pi> (Next I \<beta>)"
    by (rule special_op_TS_completion_delta_Next[OF wf st chann mono L])
  have S: "{j. special_ok False dnc j} = compl_set \<pi> (Next I \<beta>)"
    by (rule special_ok_compl_set_Next[OF dn])
  show ?thesis unfolding step_ok_def using V A L[unfolded S] by simp
qed



text \<open>\<^bold>\<open>The verdict conjunct for a FACT event.\<close>  Here \<open>ii ev = []\<close>, so the
  batch is just the child's relay and carries no timestamp; the observation sequence never moves and
  no pending entry can fire.  Correspondingly the first family of \<open>retarget_delta\<close> --
  old verdicts newly decided -- is EMPTY, because \<open>bnd_pVal\<close> says the interval test cannot
  change value.  So the whole delta is the child's own new verdicts, filtered by the test.\<close>

lemma special_op_Val_verdict_delta_Prev:
  assumes wf: "wf_special \<pi> True I \<beta> dnc obs pend"
      and ext: "extends (pVal p j0 w) \<pi> \<pi>'"
      and nts: "\<And>j u. TS j u \<notin> set ins"
      and st: "steps (special_op True I dnc obs pend) ins = (out, M)"
      and child: "{(u, tp). \<exists>k. Val k tp u \<in> set ins}
                  = oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>"
  shows "{(u, j). oVal j u \<in> set out}
       = oooverdicts \<pi>' (Prev I \<beta>) - oooverdicts \<pi> (Prev I \<beta>)"
proof -
  have b: "\<And>tp. bnd \<pi>' I True tp = bnd \<pi> I True tp" by (rule bnd_pVal[OF ext])
  have q: "\<And>tp. qualifies True I obs tp = bnd \<pi> I True tp"
    by (rule wf_special_qualifies_bnd[OF wf])
  have sub: "oooverdicts \<pi> \<beta> \<subseteq> oooverdicts \<pi>' \<beta>" by (rule oooverdicts_mono[OF ext])
  have L: "{(u, j). oVal j u \<in> set out}
         = {(u, j). \<exists>k tp. Val k tp u \<in> set ins \<and> pend_ok True tp
               \<and> qualifies True I obs tp \<and> j = tgt True tp}"
    by (rule special_op_verdict_steps[OF nts st])
  have L2: "{(u, j). \<exists>k tp. Val k tp u \<in> set ins \<and> pend_ok True tp
               \<and> qualifies True I obs tp \<and> j = tgt True tp}
          = {(u, tgt True tp) | u tp. (u, tp) \<in> oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>
               \<and> pend_ok True tp \<and> bnd \<pi>' I True tp}"
    using child q b by blast
  have E: "{(u, tgt True tp) | u tp. (u, tp) \<in> oooverdicts \<pi> \<beta> \<and> pend_ok True tp
               \<and> bnd \<pi>' I True tp \<and> \<not> bnd \<pi> I True tp} = {}"
    using b by blast
  have R: "oooverdicts \<pi>' (Prev I \<beta>) - oooverdicts \<pi> (Prev I \<beta>)
         = {(u, tgt True tp) | u tp. (u, tp) \<in> oooverdicts \<pi> \<beta> \<and> pend_ok True tp
               \<and> bnd \<pi>' I True tp \<and> \<not> bnd \<pi> I True tp}
         \<union> {(u, tgt True tp) | u tp. (u, tp) \<in> oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>
               \<and> pend_ok True tp \<and> bnd \<pi>' I True tp}"
    unfolding oooverdicts_Prev_retarget by (rule retarget_delta[OF sub])
  show ?thesis unfolding L L2 R E by simp
qed


text \<open>\<^bold>\<open>The step obligation for a FACT event.\<close>  Shorter than the timestamp case:
  no insertion, no pending entry fires, and both completion sides are empty -- the operator emits no
  claim because none reached it, and \<open>compl_set_pVal\<close> says a fact cannot move any
  completed set.\<close>

lemma special_op_Val_step_ok_Prev:
  assumes wf: "wf_special \<pi> True I \<beta> dnc obs pend"
      and ext: "extends (pVal p j0 w) \<pi> \<pi>'"
      and nts: "\<And>j u. TS j u \<notin> set ins"
      and ncmp: "\<forall>k lo hi. Cmp k lo hi \<in> set ins \<longrightarrow> hi \<le> lo"
      and st: "steps (special_op True I dnc obs pend) ins = (out, M)"
      and child: "{(u, tp). \<exists>k. Val k tp u \<in> set ins}
                  = oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>"
      and leg: "valid_inputs (\<lambda>_::1. dnc) (\<lambda>_::1. attrs) ins"
      and la: "length attrs = length (fv_tra \<beta>)"
  shows "step_ok \<pi> \<pi>' out (Prev I \<beta>)"
proof -
  have dn: "set_of dnc = compl_set \<pi> \<beta>" by (rule wf_specialD_dnc[OF wf])
  have V: "{(u, j). oVal j u \<in> set out}
         = oooverdicts \<pi>' (Prev I \<beta>) - oooverdicts \<pi> (Prev I \<beta>)"
    by (rule special_op_Val_verdict_delta_Prev[OF wf ext nts st child])
  have A0: "announced out = {}" by (rule special_op_no_claim_steps[OF ncmp st])
  have A1: "compl_set \<pi>' (Prev I \<beta>) = compl_set \<pi> (Prev I \<beta>)"
    by (rule compl_set_pVal[OF ext])
  have A: "announced out = compl_set \<pi>' (Prev I \<beta>) - compl_set \<pi> (Prev I \<beta>)"
    unfolding A0 A1 by simp
  have P: "\<And>v tp. (v, tp) \<in> set pend \<Longrightarrow>
      length v = length (fv_tra \<beta>) \<and> pend_ok True tp
      \<and> \<not> special_ok True dnc (tgt True tp)"
  proof -
    fix v tp assume m: "(v, tp) \<in> set pend"
    have mv: "(v, tp) \<in> oooverdicts \<pi> \<beta>" by (rule wf_specialD_pend(1)[OF wf m])
    have lv: "length v = length (fv_tra \<beta>)" by (rule oooverdicts_length[OF mv])
    show "length v = length (fv_tra \<beta>) \<and> pend_ok True tp
          \<and> \<not> special_ok True dnc (tgt True tp)"
      using lv wf_specialD_pend(2)[OF wf m] wf_specialD_pend(4)[OF wf m] by simp
  qed
  have L: "valid_outputs {j. special_ok True dnc j} (length (fv_tra \<beta>)) out"
    by (rule special_op_legal_steps[OF leg la P st])
  have S: "{j. special_ok True dnc j} = compl_set \<pi> (Prev I \<beta>)"
    by (rule special_ok_compl_set_Prev[OF dn])
  show ?thesis unfolding step_ok_def using V A L[unfolded S] by simp
qed

text \<open>The \<^const>\<open>Next\<close> twins of the two fact-event lemmas, by the same
  substitution.\<close>

text \<open>\<^bold>\<open>The verdict conjunct for a FACT event.\<close>  Here \<open>ii ev = []\<close>, so the
  batch is just the child's relay and carries no timestamp; the observation sequence never moves and
  no pending entry can fire.  Correspondingly the first family of \<open>retarget_delta\<close> --
  old verdicts newly decided -- is EMPTY, because \<open>bnd_pVal\<close> says the interval test cannot
  change value.  So the whole delta is the child's own new verdicts, filtered by the test.\<close>

lemma special_op_Val_verdict_delta_Next:
  assumes wf: "wf_special \<pi> False I \<beta> dnc obs pend"
      and ext: "extends (pVal p j0 w) \<pi> \<pi>'"
      and nts: "\<And>j u. TS j u \<notin> set ins"
      and st: "steps (special_op False I dnc obs pend) ins = (out, M)"
      and child: "{(u, tp). \<exists>k. Val k tp u \<in> set ins}
                  = oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>"
  shows "{(u, j). oVal j u \<in> set out}
       = oooverdicts \<pi>' (Next I \<beta>) - oooverdicts \<pi> (Next I \<beta>)"
proof -
  have b: "\<And>tp. bnd \<pi>' I False tp = bnd \<pi> I False tp" by (rule bnd_pVal[OF ext])
  have q: "\<And>tp. qualifies False I obs tp = bnd \<pi> I False tp"
    by (rule wf_special_qualifies_bnd[OF wf])
  have sub: "oooverdicts \<pi> \<beta> \<subseteq> oooverdicts \<pi>' \<beta>" by (rule oooverdicts_mono[OF ext])
  have L: "{(u, j). oVal j u \<in> set out}
         = {(u, j). \<exists>k tp. Val k tp u \<in> set ins \<and> pend_ok False tp
               \<and> qualifies False I obs tp \<and> j = tgt False tp}"
    by (rule special_op_verdict_steps[OF nts st])
  have L2: "{(u, j). \<exists>k tp. Val k tp u \<in> set ins \<and> pend_ok False tp
               \<and> qualifies False I obs tp \<and> j = tgt False tp}
          = {(u, tgt False tp) | u tp. (u, tp) \<in> oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>
               \<and> pend_ok False tp \<and> bnd \<pi>' I False tp}"
    using child q b by blast
  have E: "{(u, tgt False tp) | u tp. (u, tp) \<in> oooverdicts \<pi> \<beta> \<and> pend_ok False tp
               \<and> bnd \<pi>' I False tp \<and> \<not> bnd \<pi> I False tp} = {}"
    using b by blast
  have R: "oooverdicts \<pi>' (Next I \<beta>) - oooverdicts \<pi> (Next I \<beta>)
         = {(u, tgt False tp) | u tp. (u, tp) \<in> oooverdicts \<pi> \<beta> \<and> pend_ok False tp
               \<and> bnd \<pi>' I False tp \<and> \<not> bnd \<pi> I False tp}
         \<union> {(u, tgt False tp) | u tp. (u, tp) \<in> oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>
               \<and> pend_ok False tp \<and> bnd \<pi>' I False tp}"
    unfolding oooverdicts_Next_retarget by (rule retarget_delta[OF sub])
  show ?thesis unfolding L L2 R E by simp
qed


text \<open>\<^bold>\<open>The step obligation for a FACT event.\<close>  Shorter than the timestamp case:
  no insertion, no pending entry fires, and both completion sides are empty -- the operator emits no
  claim because none reached it, and \<open>compl_set_pVal\<close> says a fact cannot move any
  completed set.\<close>

lemma special_op_Val_step_ok_Next:
  assumes wf: "wf_special \<pi> False I \<beta> dnc obs pend"
      and ext: "extends (pVal p j0 w) \<pi> \<pi>'"
      and nts: "\<And>j u. TS j u \<notin> set ins"
      and ncmp: "\<forall>k lo hi. Cmp k lo hi \<in> set ins \<longrightarrow> hi \<le> lo"
      and st: "steps (special_op False I dnc obs pend) ins = (out, M)"
      and child: "{(u, tp). \<exists>k. Val k tp u \<in> set ins}
                  = oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>"
      and leg: "valid_inputs (\<lambda>_::1. dnc) (\<lambda>_::1. attrs) ins"
      and la: "length attrs = length (fv_tra \<beta>)"
  shows "step_ok \<pi> \<pi>' out (Next I \<beta>)"
proof -
  have dn: "set_of dnc = compl_set \<pi> \<beta>" by (rule wf_specialD_dnc[OF wf])
  have V: "{(u, j). oVal j u \<in> set out}
         = oooverdicts \<pi>' (Next I \<beta>) - oooverdicts \<pi> (Next I \<beta>)"
    by (rule special_op_Val_verdict_delta_Next[OF wf ext nts st child])
  have A0: "announced out = {}" by (rule special_op_no_claim_steps[OF ncmp st])
  have A1: "compl_set \<pi>' (Next I \<beta>) = compl_set \<pi> (Next I \<beta>)"
    by (rule compl_set_pVal[OF ext])
  have A: "announced out = compl_set \<pi>' (Next I \<beta>) - compl_set \<pi> (Next I \<beta>)"
    unfolding A0 A1 by simp
  have P: "\<And>v tp. (v, tp) \<in> set pend \<Longrightarrow>
      length v = length (fv_tra \<beta>) \<and> pend_ok False tp
      \<and> \<not> special_ok False dnc (tgt False tp)"
  proof -
    fix v tp assume m: "(v, tp) \<in> set pend"
    have mv: "(v, tp) \<in> oooverdicts \<pi> \<beta>" by (rule wf_specialD_pend(1)[OF wf m])
    have lv: "length v = length (fv_tra \<beta>)" by (rule oooverdicts_length[OF mv])
    show "length v = length (fv_tra \<beta>) \<and> pend_ok False tp
          \<and> \<not> special_ok False dnc (tgt False tp)"
      using lv wf_specialD_pend(2)[OF wf m] wf_specialD_pend(4)[OF wf m] by simp
  qed
  have L: "valid_outputs {j. special_ok False dnc j} (length (fv_tra \<beta>)) out"
    by (rule special_op_legal_steps[OF leg la P st])
  have S: "{j. special_ok False dnc j} = compl_set \<pi> (Next I \<beta>)"
    by (rule special_ok_compl_set_Next[OF dn])
  show ?thesis unfolding step_ok_def using V A L[unfolded S] by simp
qed

text \<open>\<^bold>\<open>The verdict conjunct for a CLAIM event.\<close>  Structurally identical to
  the fact case: a claim carries no timestamp either, so the observation sequence is again fixed and
  the interval test is again frozen (\<open>bnd_pCmp\<close>).  Only the COMPLETION conjunct differs
  for claims, since there the child really does announce and the operator relays real
  \<^const>\<open>oCmp\<close> tokens.\<close>

lemma special_op_Cmp_verdict_delta_Prev:
  assumes wf: "wf_special \<pi> True I \<beta> dnc obs pend"
      and ext: "extends (pCmp lo hi) \<pi> \<pi>'"
      and nts: "\<And>j u. TS j u \<notin> set ins"
      and st: "steps (special_op True I dnc obs pend) ins = (out, M)"
      and child: "{(u, tp). \<exists>k. Val k tp u \<in> set ins}
                  = oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>"
  shows "{(u, j). oVal j u \<in> set out}
       = oooverdicts \<pi>' (Prev I \<beta>) - oooverdicts \<pi> (Prev I \<beta>)"
proof -
  have b: "\<And>tp. bnd \<pi>' I True tp = bnd \<pi> I True tp" by (rule bnd_pCmp[OF ext])
  have q: "\<And>tp. qualifies True I obs tp = bnd \<pi> I True tp"
    by (rule wf_special_qualifies_bnd[OF wf])
  have sub: "oooverdicts \<pi> \<beta> \<subseteq> oooverdicts \<pi>' \<beta>" by (rule oooverdicts_mono[OF ext])
  have L: "{(u, j). oVal j u \<in> set out}
         = {(u, j). \<exists>k tp. Val k tp u \<in> set ins \<and> pend_ok True tp
               \<and> qualifies True I obs tp \<and> j = tgt True tp}"
    by (rule special_op_verdict_steps[OF nts st])
  have L2: "{(u, j). \<exists>k tp. Val k tp u \<in> set ins \<and> pend_ok True tp
               \<and> qualifies True I obs tp \<and> j = tgt True tp}
          = {(u, tgt True tp) | u tp. (u, tp) \<in> oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>
               \<and> pend_ok True tp \<and> bnd \<pi>' I True tp}"
    using child q b by blast
  have E: "{(u, tgt True tp) | u tp. (u, tp) \<in> oooverdicts \<pi> \<beta> \<and> pend_ok True tp
               \<and> bnd \<pi>' I True tp \<and> \<not> bnd \<pi> I True tp} = {}"
    using b by blast
  have R: "oooverdicts \<pi>' (Prev I \<beta>) - oooverdicts \<pi> (Prev I \<beta>)
         = {(u, tgt True tp) | u tp. (u, tp) \<in> oooverdicts \<pi> \<beta> \<and> pend_ok True tp
               \<and> bnd \<pi>' I True tp \<and> \<not> bnd \<pi> I True tp}
         \<union> {(u, tgt True tp) | u tp. (u, tp) \<in> oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>
               \<and> pend_ok True tp \<and> bnd \<pi>' I True tp}"
    unfolding oooverdicts_Prev_retarget by (rule retarget_delta[OF sub])
  show ?thesis unfolding L L2 R E by simp
qed

lemma special_op_Cmp_verdict_delta_Next:
  assumes wf: "wf_special \<pi> False I \<beta> dnc obs pend"
      and ext: "extends (pCmp lo hi) \<pi> \<pi>'"
      and nts: "\<And>j u. TS j u \<notin> set ins"
      and st: "steps (special_op False I dnc obs pend) ins = (out, M)"
      and child: "{(u, tp). \<exists>k. Val k tp u \<in> set ins}
                  = oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>"
  shows "{(u, j). oVal j u \<in> set out}
       = oooverdicts \<pi>' (Next I \<beta>) - oooverdicts \<pi> (Next I \<beta>)"
proof -
  have b: "\<And>tp. bnd \<pi>' I False tp = bnd \<pi> I False tp" by (rule bnd_pCmp[OF ext])
  have q: "\<And>tp. qualifies False I obs tp = bnd \<pi> I False tp"
    by (rule wf_special_qualifies_bnd[OF wf])
  have sub: "oooverdicts \<pi> \<beta> \<subseteq> oooverdicts \<pi>' \<beta>" by (rule oooverdicts_mono[OF ext])
  have L: "{(u, j). oVal j u \<in> set out}
         = {(u, j). \<exists>k tp. Val k tp u \<in> set ins \<and> pend_ok False tp
               \<and> qualifies False I obs tp \<and> j = tgt False tp}"
    by (rule special_op_verdict_steps[OF nts st])
  have L2: "{(u, j). \<exists>k tp. Val k tp u \<in> set ins \<and> pend_ok False tp
               \<and> qualifies False I obs tp \<and> j = tgt False tp}
          = {(u, tgt False tp) | u tp. (u, tp) \<in> oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>
               \<and> pend_ok False tp \<and> bnd \<pi>' I False tp}"
    using child q b by blast
  have E: "{(u, tgt False tp) | u tp. (u, tp) \<in> oooverdicts \<pi> \<beta> \<and> pend_ok False tp
               \<and> bnd \<pi>' I False tp \<and> \<not> bnd \<pi> I False tp} = {}"
    using b by blast
  have R: "oooverdicts \<pi>' (Next I \<beta>) - oooverdicts \<pi> (Next I \<beta>)
         = {(u, tgt False tp) | u tp. (u, tp) \<in> oooverdicts \<pi> \<beta> \<and> pend_ok False tp
               \<and> bnd \<pi>' I False tp \<and> \<not> bnd \<pi> I False tp}
         \<union> {(u, tgt False tp) | u tp. (u, tp) \<in> oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>
               \<and> pend_ok False tp \<and> bnd \<pi>' I False tp}"
    unfolding oooverdicts_Next_retarget by (rule retarget_delta[OF sub])
  show ?thesis unfolding L L2 R E by simp
qed


text \<open>Four small facts the claim case needs, each proved on its own.  Monotonicity of the
  completed set in the child's is stated per constructor rather than left to a simplifier: unfolding
  the \<^const>\<open>Prev\<close> clause produces a set comprehension with a side condition, and turning
  \<open>auto\<close> loose on that does not terminate.\<close>



text \<open>\<^bold>\<open>The completion conjunct for a CLAIM event\<close> -- the only event where the
  completed set actually moves.  What the operator announces is exactly the specification's
  completion delta, because the child's announcement drives both sides: it grows \<open>dnc\<close>
  through the relay, and it grows \<open>compl_set \<pi> \<beta>\<close> by the child's own step
  obligation.  Disjointness is what turns the resulting UNION equation into a DIFFERENCE, and it
  comes from legality -- a legal batch never re-announces.\<close>

lemma special_op_Cmp_completion_delta_Prev:
  assumes wf: "wf_special \<pi> True I \<beta> dnc obs pend"
      and st: "steps (special_op True I dnc obs pend) (map (oi k) outs) = (out, M)"
      and chann: "announced outs = compl_set \<pi>' \<beta> - compl_set \<pi> \<beta>"
      and mono: "compl_set \<pi> \<beta> \<subseteq> compl_set \<pi>' \<beta>"
      and leg: "valid_outputs {j. special_ok True dnc j} n out"
  shows "announced out = compl_set \<pi>' (Prev I \<beta>) - compl_set \<pi> (Prev I \<beta>)"
proof -
  have dn: "set_of dnc = compl_set \<pi> \<beta>" by (rule wf_specialD_dnc[OF wf])
  have fin: "set_of (final_dnc dnc (map (oi k) outs)) = compl_set \<pi>' \<beta>"
  proof -
    have "set_of (final_dnc dnc (map (oi k) outs)) = set_of dnc \<union> announced outs"
      by (rule set_of_final_dnc_map_oi)
    also have "\<dots> = compl_set \<pi> \<beta> \<union> (compl_set \<pi>' \<beta> - compl_set \<pi> \<beta>)"
      unfolding dn chann ..
    also have "\<dots> = compl_set \<pi>' \<beta>" using mono by blast
    finally show ?thesis .
  qed
  have A: "announced out \<union> {j. special_ok True dnc j}
         = {j. special_ok True (final_dnc dnc (map (oi k) outs)) j}"
    by (rule special_op_announced_steps[OF st])
  have S0: "{j. special_ok True dnc j} = compl_set \<pi> (Prev I \<beta>)"
    by (rule special_ok_compl_set_Prev[OF dn])
  have S1: "{j. special_ok True (final_dnc dnc (map (oi k) outs)) j}
          = compl_set \<pi>' (Prev I \<beta>)"
    by (rule special_ok_compl_set_Prev[OF fin])
  have U: "announced out \<union> compl_set \<pi> (Prev I \<beta>) = compl_set \<pi>' (Prev I \<beta>)"
    using A unfolding S0 S1 .
  have D: "announced out \<inter> compl_set \<pi> (Prev I \<beta>) = {}"
    using valid_outputs_announced_disjoint[OF leg] unfolding S0 .
  show ?thesis using U D by blast
qed


text \<open>\<^bold>\<open>The step obligation for a CLAIM event\<close>, completing the operator's step
  obligation across all three event kinds.  Legality is computed first, because the completion
  conjunct consumes it: disjointness of what is announced from what was already announced is exactly
  the freshness half of \<^const>\<open>valid_outputs\<close>.\<close>

lemma special_op_Cmp_step_ok_Prev:
  assumes wf: "wf_special \<pi> True I \<beta> dnc obs pend"
      and ext: "extends (pCmp lo hi) \<pi> \<pi>'"
      and nts: "\<And>j u. TS j u \<notin> set (map (oi k) outs)"
      and st: "steps (special_op True I dnc obs pend) (map (oi k) outs) = (out, M)"
      and child: "{(u, tp). \<exists>k'. Val k' tp u \<in> set (map (oi k) outs)}
                  = oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>"
      and chann: "announced outs = compl_set \<pi>' \<beta> - compl_set \<pi> \<beta>"
      and mono: "compl_set \<pi> \<beta> \<subseteq> compl_set \<pi>' \<beta>"
      and leg: "valid_inputs (\<lambda>_::1. dnc) (\<lambda>_::1. attrs) (map (oi k) outs)"
      and la: "length attrs = length (fv_tra \<beta>)"
  shows "step_ok \<pi> \<pi>' out (Prev I \<beta>)"
proof -
  have dn: "set_of dnc = compl_set \<pi> \<beta>" by (rule wf_specialD_dnc[OF wf])
  have P: "\<And>v tp. (v, tp) \<in> set pend \<Longrightarrow>
      length v = length (fv_tra \<beta>) \<and> pend_ok True tp
      \<and> \<not> special_ok True dnc (tgt True tp)"
  proof -
    fix v tp assume m: "(v, tp) \<in> set pend"
    have mv: "(v, tp) \<in> oooverdicts \<pi> \<beta>" by (rule wf_specialD_pend(1)[OF wf m])
    have lv: "length v = length (fv_tra \<beta>)" by (rule oooverdicts_length[OF mv])
    show "length v = length (fv_tra \<beta>) \<and> pend_ok True tp
          \<and> \<not> special_ok True dnc (tgt True tp)"
      using lv wf_specialD_pend(2)[OF wf m] wf_specialD_pend(4)[OF wf m] by simp
  qed
  have L: "valid_outputs {j. special_ok True dnc j} (length (fv_tra \<beta>)) out"
    by (rule special_op_legal_steps[OF leg la P st])
  have V: "{(u, j). oVal j u \<in> set out}
         = oooverdicts \<pi>' (Prev I \<beta>) - oooverdicts \<pi> (Prev I \<beta>)"
    by (rule special_op_Cmp_verdict_delta_Prev[OF wf ext nts st child])
  have A: "announced out = compl_set \<pi>' (Prev I \<beta>) - compl_set \<pi> (Prev I \<beta>)"
    by (rule special_op_Cmp_completion_delta_Prev[OF wf st chann mono L])
  have S: "{j. special_ok True dnc j} = compl_set \<pi> (Prev I \<beta>)"
    by (rule special_ok_compl_set_Prev[OF dn])
  show ?thesis unfolding step_ok_def using V A L[unfolded S] by simp
qed

text \<open>The \<^const>\<open>Next\<close> twins of the claim-event pair, by the same substitution.
  With these the step obligation is discharged for every event kind in both modes.\<close>

text \<open>\<^bold>\<open>The completion conjunct for a CLAIM event\<close> -- the only event where the
  completed set actually moves.  What the operator announces is exactly the specification's
  completion delta, because the child's announcement drives both sides: it grows \<open>dnc\<close>
  through the relay, and it grows \<open>compl_set \<pi> \<beta>\<close> by the child's own step
  obligation.  Disjointness is what turns the resulting UNION equation into a DIFFERENCE, and it
  comes from legality -- a legal batch never re-announces.\<close>

lemma special_op_Cmp_completion_delta_Next:
  assumes wf: "wf_special \<pi> False I \<beta> dnc obs pend"
      and st: "steps (special_op False I dnc obs pend) (map (oi k) outs) = (out, M)"
      and chann: "announced outs = compl_set \<pi>' \<beta> - compl_set \<pi> \<beta>"
      and mono: "compl_set \<pi> \<beta> \<subseteq> compl_set \<pi>' \<beta>"
      and leg: "valid_outputs {j. special_ok False dnc j} n out"
  shows "announced out = compl_set \<pi>' (Next I \<beta>) - compl_set \<pi> (Next I \<beta>)"
proof -
  have dn: "set_of dnc = compl_set \<pi> \<beta>" by (rule wf_specialD_dnc[OF wf])
  have fin: "set_of (final_dnc dnc (map (oi k) outs)) = compl_set \<pi>' \<beta>"
  proof -
    have "set_of (final_dnc dnc (map (oi k) outs)) = set_of dnc \<union> announced outs"
      by (rule set_of_final_dnc_map_oi)
    also have "\<dots> = compl_set \<pi> \<beta> \<union> (compl_set \<pi>' \<beta> - compl_set \<pi> \<beta>)"
      unfolding dn chann ..
    also have "\<dots> = compl_set \<pi>' \<beta>" using mono by blast
    finally show ?thesis .
  qed
  have A: "announced out \<union> {j. special_ok False dnc j}
         = {j. special_ok False (final_dnc dnc (map (oi k) outs)) j}"
    by (rule special_op_announced_steps[OF st])
  have S0: "{j. special_ok False dnc j} = compl_set \<pi> (Next I \<beta>)"
    by (rule special_ok_compl_set_Next[OF dn])
  have S1: "{j. special_ok False (final_dnc dnc (map (oi k) outs)) j}
          = compl_set \<pi>' (Next I \<beta>)"
    by (rule special_ok_compl_set_Next[OF fin])
  have U: "announced out \<union> compl_set \<pi> (Next I \<beta>) = compl_set \<pi>' (Next I \<beta>)"
    using A unfolding S0 S1 .
  have D: "announced out \<inter> compl_set \<pi> (Next I \<beta>) = {}"
    using valid_outputs_announced_disjoint[OF leg] unfolding S0 .
  show ?thesis using U D by blast
qed


text \<open>\<^bold>\<open>The step obligation for a CLAIM event\<close>, completing the operator's step
  obligation across all three event kinds.  Legality is computed first, because the completion
  conjunct consumes it: disjointness of what is announced from what was already announced is exactly
  the freshness half of \<^const>\<open>valid_outputs\<close>.\<close>

lemma special_op_Cmp_step_ok_Next:
  assumes wf: "wf_special \<pi> False I \<beta> dnc obs pend"
      and ext: "extends (pCmp lo hi) \<pi> \<pi>'"
      and nts: "\<And>j u. TS j u \<notin> set (map (oi k) outs)"
      and st: "steps (special_op False I dnc obs pend) (map (oi k) outs) = (out, M)"
      and child: "{(u, tp). \<exists>k'. Val k' tp u \<in> set (map (oi k) outs)}
                  = oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>"
      and chann: "announced outs = compl_set \<pi>' \<beta> - compl_set \<pi> \<beta>"
      and mono: "compl_set \<pi> \<beta> \<subseteq> compl_set \<pi>' \<beta>"
      and leg: "valid_inputs (\<lambda>_::1. dnc) (\<lambda>_::1. attrs) (map (oi k) outs)"
      and la: "length attrs = length (fv_tra \<beta>)"
  shows "step_ok \<pi> \<pi>' out (Next I \<beta>)"
proof -
  have dn: "set_of dnc = compl_set \<pi> \<beta>" by (rule wf_specialD_dnc[OF wf])
  have P: "\<And>v tp. (v, tp) \<in> set pend \<Longrightarrow>
      length v = length (fv_tra \<beta>) \<and> pend_ok False tp
      \<and> \<not> special_ok False dnc (tgt False tp)"
  proof -
    fix v tp assume m: "(v, tp) \<in> set pend"
    have mv: "(v, tp) \<in> oooverdicts \<pi> \<beta>" by (rule wf_specialD_pend(1)[OF wf m])
    have lv: "length v = length (fv_tra \<beta>)" by (rule oooverdicts_length[OF mv])
    show "length v = length (fv_tra \<beta>) \<and> pend_ok False tp
          \<and> \<not> special_ok False dnc (tgt False tp)"
      using lv wf_specialD_pend(2)[OF wf m] wf_specialD_pend(4)[OF wf m] by simp
  qed
  have L: "valid_outputs {j. special_ok False dnc j} (length (fv_tra \<beta>)) out"
    by (rule special_op_legal_steps[OF leg la P st])
  have V: "{(u, j). oVal j u \<in> set out}
         = oooverdicts \<pi>' (Next I \<beta>) - oooverdicts \<pi> (Next I \<beta>)"
    by (rule special_op_Cmp_verdict_delta_Next[OF wf ext nts st child])
  have A: "announced out = compl_set \<pi>' (Next I \<beta>) - compl_set \<pi> (Next I \<beta>)"
    by (rule special_op_Cmp_completion_delta_Next[OF wf st chann mono L])
  have S: "{j. special_ok False dnc j} = compl_set \<pi> (Next I \<beta>)"
    by (rule special_ok_compl_set_Next[OF dn])
  show ?thesis unfolding step_ok_def using V A L[unfolded S] by simp
qed


text \<open>\<^bold>\<open>The interval test is MONOTONE along the trace.\<close>  Bounds only narrow as the
  trace grows, so a condition holding for every admissible pair keeps holding for the fewer that
  remain.  This is the same narrowing argument as the forward half of \<open>ooomon_mono_rev\<close>,
  extracted for the operator layer.

  It is what lets the pending list be re-characterised after an insertion WITHOUT
  \<open>approximation_obs_mono\<close> and its four side conditions: composed with
  \<open>wf_special_qualifies_bnd\<close> and \<open>qualifies_TS_bnd\<close> it says
  \<open>qualifies obs tp \<longrightarrow> qualifies obs' tp\<close> directly.\<close>

lemma bnd_mono:
  assumes ext: "extends ev \<pi> \<pi>'" and b: "bnd \<pi> I past tp"
  shows "bnd \<pi>' I past tp"
proof (cases "thi past tp = tlo past tp \<and> mem 0 I")
  case True thus ?thesis unfolding bnd_def by blast
next
  case ndiag: False
  have "\<forall>t t'. lower \<pi>' (thi past tp) \<le> t \<longrightarrow> enat t \<le> upper \<pi>' (thi past tp) \<longrightarrow>
              lower \<pi>' (tlo past tp) \<le> t' \<longrightarrow> enat t' \<le> upper \<pi>' (tlo past tp) \<longrightarrow>
              mem (t - t') I"
proof (intro allI impI)
  fix t t'
  assume a: "lower \<pi>' (thi past tp) \<le> t" and c: "enat t \<le> upper \<pi>' (thi past tp)"
    and d: "lower \<pi>' (tlo past tp) \<le> t'" and e: "enat t' \<le> upper \<pi>' (tlo past tp)"
  have "lower \<pi> (thi past tp) \<le> t"
    using a extends_lower_mono[OF ext] by (meson order_trans)
  moreover have "enat t \<le> upper \<pi> (thi past tp)"
    using c extends_upper_mono[OF ext] by (meson order_trans)
  moreover have "lower \<pi> (tlo past tp) \<le> t'"
    using d extends_lower_mono[OF ext] by (meson order_trans)
  moreover have "enat t' \<le> upper \<pi> (tlo past tp)"
    using e extends_upper_mono[OF ext] by (meson order_trans)
  ultimately show "mem (t - t') I" using b ndiag unfolding bnd_def by blast
qed
  thus ?thesis unfolding bnd_def by blast
qed

text \<open>Hence, under the invariant, an entry the operator was holding pending cannot have been
  decidable before the insertion if it is still undecidable after it.\<close>

lemma qualifies_mono_TS:
  assumes wf: "wf_special \<pi> past I \<beta> dnc obs pend"
      and ext: "extends (pTS i t) \<pi> \<pi>'"
      and vnone: "r\<tau> \<pi> i = None"
      and q: "qualifies past I obs tq"
  shows "qualifies past I (insert_into_obsseq i t obs) tq"
proof -
  have tau: "\<And>j. r\<tau> \<pi>' j = (if j = i then Some t else r\<tau> \<pi> j)"
    using ext unfolding extends_def by simp
  have len: "rlength \<pi> \<le> rlength \<pi>'" using ext unfolding extends_def by simp
  have "bnd \<pi> I past tq" using q wf_special_qualifies_bnd[OF wf] by simp
  hence "bnd \<pi>' I past tq" by (rule bnd_mono[OF ext])
  thus ?thesis using qualifies_TS_bnd[OF wf tau vnone len] by simp
qed


text \<open>What the relay segment does to the pending list.  With no timestamp and no claim in the
  batch the observation sequence and the completed set are both fixed, so each arriving tuple either
  FIRES (its test already holds), is DISCARDED (a \<open>Next\<close> verdict at time-point 0 has no
  destination), or JOINS the list -- and the three cases partition exactly along the two conditions
  that define membership.\<close>

lemma special_op_pend_vals:
  "(\<And>j u. TS j u \<notin> set ins) \<Longrightarrow> (\<And>k lo hi. Cmp k lo hi \<notin> set ins) \<Longrightarrow>
   steps (special_op past I dnc obs pend) ins = (out, M) \<Longrightarrow>
   \<exists>pend'. M = special_op past I dnc obs pend' \<and>
     set pend' = set pend \<union> {(v, tp). (\<exists>k. Val k tp v \<in> set ins) \<and> pend_ok past tp
                                          \<and> \<not> qualifies past I obs tp}"
proof (induct ins arbitrary: pend out M)
  case Nil
  from Nil.prems(3) have "M = special_op past I dnc obs pend" by simp
  thus ?case by (intro exI[of _ pend]) simp
next
  case (Cons a ins)
  obtain o1 M1 where s1: "step (special_op past I dnc obs pend) a = (o1, M1)" by fastforce
  obtain o2 M2 where s2: "steps M1 ins = (o2, M2)" by fastforce
  from Cons.prems(3) s1 s2 have outM: "M = M2" by (simp add: steps_Cons)
  have T: "\<And>j u. TS j u \<notin> set ins" using Cons.prems(1) by simp
  have C: "\<And>k lo hi. Cmp k lo hi \<notin> set ins" using Cons.prems(2) by simp
  show ?case
  proof (cases a)
    case (Val k tp v)
    show ?thesis
    proof (cases "\<not> past \<and> tp = 0")
      case True
      hence M1: "M1 = special_op past I dnc obs pend" using s1 unfolding Val by simp
      from Cons.hyps[OF T C s2[unfolded M1]] obtain pend' where
        m: "M2 = special_op past I dnc obs pend'" and
        e: "set pend' = set pend \<union> {(v, tp). (\<exists>k. Val k tp v \<in> set ins)
              \<and> pend_ok past tp \<and> \<not> qualifies past I obs tp}" by blast
      have "{(w, tq). (\<exists>k'. Val k' tq w \<in> set (a # ins)) \<and> pend_ok past tq
              \<and> \<not> qualifies past I obs tq}
          = {(w, tq). (\<exists>k'. Val k' tq w \<in> set ins) \<and> pend_ok past tq
              \<and> \<not> qualifies past I obs tq}"
        unfolding Val using True by (auto simp: pend_ok_def)
      thus ?thesis using m e unfolding outM by auto
    next
      case notz: False
      hence pk: "pend_ok past tp" unfolding pend_ok_def by auto
      show ?thesis
      proof (cases "qualifies past I obs tp")
        case True
        hence M1: "M1 = special_op past I dnc obs pend"
          using s1 unfolding Val using notz by simp
        from Cons.hyps[OF T C s2[unfolded M1]] obtain pend' where
          m: "M2 = special_op past I dnc obs pend'" and
          e: "set pend' = set pend \<union> {(v, tp). (\<exists>k. Val k tp v \<in> set ins)
                \<and> pend_ok past tp \<and> \<not> qualifies past I obs tp}" by blast
        have "{(w, tq). (\<exists>k'. Val k' tq w \<in> set (a # ins)) \<and> pend_ok past tq
                \<and> \<not> qualifies past I obs tq}
            = {(w, tq). (\<exists>k'. Val k' tq w \<in> set ins) \<and> pend_ok past tq
                \<and> \<not> qualifies past I obs tq}"
          unfolding Val using True by auto
        thus ?thesis using m e unfolding outM by auto
      next
        case False
        hence M1: "M1 = special_op past I dnc obs (pend @ [(v, tp)])"
          using s1 unfolding Val using notz by simp
        from Cons.hyps[OF T C s2[unfolded M1]] obtain pend' where
          m: "M2 = special_op past I dnc obs pend'" and
          e: "set pend' = set (pend @ [(v, tp)]) \<union> {(v, tp). (\<exists>k. Val k tp v \<in> set ins)
                \<and> pend_ok past tp \<and> \<not> qualifies past I obs tp}" by blast
        have "set pend' = set pend \<union> {(w, tq). (\<exists>k'. Val k' tq w \<in> set (a # ins))
                \<and> pend_ok past tq \<and> \<not> qualifies past I obs tq}"
          unfolding e Val using pk False by auto
        thus ?thesis using m unfolding outM by blast
      qed
    qed
  next
    case (TS j u)
    have "TS j u \<in> set (a # ins)" unfolding TS by simp
    thus ?thesis using Cons.prems(1) by blast
  next
    case (Cmp k lo hi)
    have "Cmp k lo hi \<in> set (a # ins)" unfolding Cmp by simp
    thus ?thesis using Cons.prems(2) by blast
  qed
qed


text \<open>\<^bold>\<open>What a relayed batch leaves in the pending list when it may carry claims.\<close>
  The companion of \<open>special_op_pend_vals\<close> for the CLAIM event, where the relay is
  \<open>map (oi k) outs\<close> and so may contain \<^const>\<open>Cmp\<close> tokens.  Two things change
  relative to that lemma: the completed set MOVES, from \<open>dnc\<close> to
  \<^const>\<open>final_dnc\<close>, and each claim COLLECTS entries whose destination it decides.

  The characterisation is nevertheless readable off the FINAL completed set alone.  An arriving
  tuple is fresh against the set current AT ITS ARRIVAL -- that is the threaded
  \<^const>\<open>valid_inputs\<close> contract -- so its destination is not yet decided when it joins.
  Any claim that decides that destination therefore comes LATER in the batch, and so does collect
  it.  Nothing slips through by arriving after the claim that would have removed it.\<close>

lemma special_op_pend_batch:
  "(\<And>j u. TS j u \<notin> set ins) \<Longrightarrow>
   valid_inputs (\<lambda>_::1. dnc) (\<lambda>_::1. attrs) ins \<Longrightarrow>
   (\<And>x. x \<in> set pend \<Longrightarrow> pend_ok past (snd x) \<and> \<not> qualifies past I obs (snd x)
        \<and> \<not> special_ok past dnc (tgt past (snd x))) \<Longrightarrow>
   steps (special_op past I dnc obs pend) ins = (out, M) \<Longrightarrow>
   \<exists>pend'. M = special_op past I (final_dnc dnc ins) obs pend' \<and>
     set pend' = {(v, tp). ((v, tp) \<in> set pend \<or> (\<exists>k. Val k tp v \<in> set ins))
        \<and> pend_ok past tp \<and> \<not> qualifies past I obs tp
        \<and> \<not> special_ok past (final_dnc dnc ins) (tgt past tp)}"
proof (induct ins arbitrary: dnc pend out M)
  case Nil
  from Nil.prems(4) have M: "M = special_op past I dnc obs pend" by simp
  have E: "set pend = {(w, tq). ((w, tq) \<in> set pend \<or> (\<exists>k'. Val k' tq w \<in> set []))
             \<and> pend_ok past tq \<and> \<not> qualifies past I obs tq
             \<and> \<not> special_ok past (final_dnc dnc []) (tgt past tq)}"
    using Nil.prems(3) by force
  show ?case unfolding M using E by (intro exI[of _ pend]) simp
next
  case (Cons a ins)
  obtain o1 M1 where s1: "step (special_op past I dnc obs pend) a = (o1, M1)" by fastforce
  obtain o2 M2 where s2: "steps M1 ins = (o2, M2)" by fastforce
  from Cons.prems(4) s1 s2 have MM: "M = M2" by (simp add: steps_Cons)
  have T: "\<And>j u. TS j u \<notin> set ins" using Cons.prems(1) by simp
  note P = Cons.prems(3)
  show ?case
  proof (cases a)
    case (Val k tp v)
    text \<open>Freshness at the CURRENT set is what makes the new entry survivable at the final one:
      it is undecided now, so whatever decides it is still ahead in the batch.\<close>
    from Cons.prems(2) Val have fr: "\<not> covered dnc tp"
      and tail: "valid_inputs (\<lambda>_::1. dnc) (\<lambda>_::1. attrs) ins" by simp_all
    show ?thesis
    proof (cases "\<not> past \<and> tp = 0")
      case zero: True
      hence M1: "M1 = special_op past I dnc obs pend" using s1 unfolding Val by simp
      from Cons.hyps[OF T tail P s2[unfolded M1]] obtain pend' where
        m: "M2 = special_op past I (final_dnc dnc ins) obs pend'" and
        e: "set pend' = {(w, tq). ((w, tq) \<in> set pend \<or> (\<exists>k'. Val k' tq w \<in> set ins))
              \<and> pend_ok past tq \<and> \<not> qualifies past I obs tq
              \<and> \<not> special_ok past (final_dnc dnc ins) (tgt past tq)}" by blast
      text \<open>A \<^const>\<open>Next\<close> verdict at time-point 0 has no destination, so it is dropped by
        the operator and excluded from the target by \<^const>\<open>pend_ok\<close>.\<close>
      have E: "set pend'
             = {(w, tq). ((w, tq) \<in> set pend
                   \<or> (\<exists>k'. Val k' tq w \<in> set (Val k tp v # ins)))
                 \<and> pend_ok past tq \<and> \<not> qualifies past I obs tq
                 \<and> \<not> special_ok past (final_dnc dnc (Val k tp v # ins)) (tgt past tq)}"
        unfolding e using zero by (auto simp: pend_ok_def)
      show ?thesis unfolding Val using MM m E by (intro exI[of _ pend']) simp
    next
      case notz: False
      hence pk: "pend_ok past tp" unfolding pend_ok_def by auto
      have nok: "\<not> special_ok past dnc (tgt past tp)" by (rule special_ok_tgt_fresh[OF fr pk])
      show ?thesis
      proof (cases "qualifies past I obs tp")
        case q: True
        hence M1: "M1 = special_op past I dnc obs pend"
          using s1 notz unfolding Val by simp
        from Cons.hyps[OF T tail P s2[unfolded M1]] obtain pend' where
          m: "M2 = special_op past I (final_dnc dnc ins) obs pend'" and
          e: "set pend' = {(w, tq). ((w, tq) \<in> set pend \<or> (\<exists>k'. Val k' tq w \<in> set ins))
                \<and> pend_ok past tq \<and> \<not> qualifies past I obs tq
                \<and> \<not> special_ok past (final_dnc dnc ins) (tgt past tq)}" by blast
        text \<open>A tuple whose test already holds FIRES, and the target excludes it by the very
          same test.\<close>
        have E: "set pend'
               = {(w, tq). ((w, tq) \<in> set pend
                     \<or> (\<exists>k'. Val k' tq w \<in> set (Val k tp v # ins)))
                   \<and> pend_ok past tq \<and> \<not> qualifies past I obs tq
                   \<and> \<not> special_ok past (final_dnc dnc (Val k tp v # ins)) (tgt past tq)}"
          unfolding e using q by auto
        show ?thesis unfolding Val using MM m E by (intro exI[of _ pend']) simp
      next
        case nq: False
        hence M1: "M1 = special_op past I dnc obs (pend @ [(v, tp)])"
          using s1 notz unfolding Val by simp
        have P': "\<And>x. x \<in> set (pend @ [(v, tp)]) \<Longrightarrow>
             pend_ok past (snd x) \<and> \<not> qualifies past I obs (snd x)
             \<and> \<not> special_ok past dnc (tgt past (snd x))"
          using P pk nq nok by auto
        from Cons.hyps[OF T tail P' s2[unfolded M1]] obtain pend' where
          m: "M2 = special_op past I (final_dnc dnc ins) obs pend'" and
          e: "set pend' = {(w, tq). ((w, tq) \<in> set (pend @ [(v, tp)])
                    \<or> (\<exists>k'. Val k' tq w \<in> set ins))
                \<and> pend_ok past tq \<and> \<not> qualifies past I obs tq
                \<and> \<not> special_ok past (final_dnc dnc ins) (tgt past tq)}" by blast
        text \<open>The entry the operator appended and the token that carried it are the SAME
          element of the target's first disjunct, reached through the two different clauses.\<close>
        have arr: "\<And>w tq. ((w, tq) \<in> set (pend @ [(v, tp)])
                         \<or> (\<exists>k'. Val k' tq w \<in> set ins))
                       = ((w, tq) \<in> set pend
                         \<or> (\<exists>k'. Val k' tq w \<in> set (Val k tp v # ins)))"
          by auto
        have E: "set pend'
               = {(w, tq). ((w, tq) \<in> set pend
                     \<or> (\<exists>k'. Val k' tq w \<in> set (Val k tp v # ins)))
                   \<and> pend_ok past tq \<and> \<not> qualifies past I obs tq
                   \<and> \<not> special_ok past (final_dnc dnc (Val k tp v # ins)) (tgt past tq)}"
          unfolding e arr by simp
        show ?thesis unfolding Val using MM m E by (intro exI[of _ pend']) simp
      qed
    qed
  next
    case (TS j u)
    have "TS j u \<in> set (a # ins)" unfolding TS by simp
    thus ?thesis using Cons.prems(1) by blast
  next
    case (Cmp k lo hi)
    let ?dnc' = "tps_insert_range lo hi dnc"
    let ?p1 = "[x \<leftarrow> pend. \<not> special_ok past ?dnc' (tgt past (snd x))]"
    from Cons.prems(2) Cmp have tail:
      "valid_inputs (\<lambda>_::1. ?dnc') (\<lambda>_::1. attrs) ins" by simp
    have M1: "M1 = special_op past I ?dnc' obs ?p1"
      using s1 unfolding Cmp by (simp add: Let_def)
    have P': "\<And>x. x \<in> set ?p1 \<Longrightarrow>
         pend_ok past (snd x) \<and> \<not> qualifies past I obs (snd x)
         \<and> \<not> special_ok past ?dnc' (tgt past (snd x))"
      using P by auto
    from Cons.hyps[OF T tail P' s2[unfolded M1]] obtain pend' where
      m: "M2 = special_op past I (final_dnc ?dnc' ins) obs pend'" and
      e: "set pend' = {(w, tq). ((w, tq) \<in> set ?p1 \<or> (\<exists>k'. Val k' tq w \<in> set ins))
            \<and> pend_ok past tq \<and> \<not> qualifies past I obs tq
            \<and> \<not> special_ok past (final_dnc ?dnc' ins) (tgt past tq)}" by blast
    text \<open>The one step that does not follow by unfolding: an entry the collection dropped at the
      INTERMEDIATE set must also be excluded at the FINAL one.  The set only grows across the rest
      of the batch (\<open>final_dnc_mono\<close>), and \<^const>\<open>special_ok\<close> is monotone in it,
      so a destination decided here stays decided.  Supplied explicitly: leaving \<open>auto\<close> to
      rediscover the composition does not work.\<close>
    have grow: "set_of ?dnc' \<subseteq> set_of (final_dnc ?dnc' ins)" by (rule final_dnc_mono)
    have drop_excl: "\<And>tq. special_ok past ?dnc' (tgt past tq)
                       \<Longrightarrow> special_ok past (final_dnc ?dnc' ins) (tgt past tq)"
      by (rule special_ok_mono[OF grow])
    have E: "set pend'
           = {(w, tq). ((w, tq) \<in> set pend
                 \<or> (\<exists>k'. Val k' tq w \<in> set (Cmp k lo hi # ins)))
               \<and> pend_ok past tq \<and> \<not> qualifies past I obs tq
               \<and> \<not> special_ok past (final_dnc dnc (Cmp k lo hi # ins)) (tgt past tq)}"
      unfolding e using drop_excl by auto
    show ?thesis unfolding Cmp using MM m E by (intro exI[of _ pend']) simp
  qed
qed


text \<open>The form the two preservation lemmas below actually use: with every claim in the batch
  degenerate the completed set does not move, so the characterisation can be read at \<open>dnc\<close>
  itself rather than at the batch's final set.  This REPLACES the old
  \<open>special_op_pend_vals\<close> in both, and it is a strictly better fit: its third conjunct is
  one of the invariant's own, which the union-shaped conclusion had to re-derive.\<close>

lemma special_op_pend_degen:
  assumes nts: "\<And>j u. TS j u \<notin> set ins"
      and degen: "\<forall>k lo hi. Cmp k lo hi \<in> set ins \<longrightarrow> hi \<le> lo"
      and leg: "valid_inputs (\<lambda>_::1. dnc) (\<lambda>_::1. attrs) ins"
      and P: "\<And>x. x \<in> set pend \<Longrightarrow> pend_ok past (snd x)
                \<and> \<not> qualifies past I obs (snd x)
                \<and> \<not> special_ok past dnc (tgt past (snd x))"
      and st: "steps (special_op past I dnc obs pend) ins = (out, M)"
  shows "\<exists>pend'. M = special_op past I dnc obs pend' \<and>
     set pend' = {(v, tp). ((v, tp) \<in> set pend \<or> (\<exists>k. Val k tp v \<in> set ins))
        \<and> pend_ok past tp \<and> \<not> qualifies past I obs tp
        \<and> \<not> special_ok past dnc (tgt past tp)}"
proof -
  have eq: "final_dnc dnc ins = dnc" by (rule final_dnc_degen[OF degen])
  show ?thesis using special_op_pend_batch[OF nts leg P st, unfolded eq] .
qed


section \<open>The invariant survives a step\<close>

text \<open>\<^bold>\<open>Invariant preservation across a timestamp event.\<close>  The batch is
  \<open>TS i t # map (oi k) outs\<close>: the wire hands over the timestamp FIRST and the child's
  relay after, and that relay is NOT claim-free -- whatever the child announced arrives here as a
  \<^const>\<open>Cmp\<close> and is processed by the operator's ordinary claim branch.  So the completed
  set MOVES, from \<open>dnc\<close> to \<^const>\<open>final_dnc\<close>, exactly as on a claim event, and
  the invariant is re-established there rather than at \<open>dnc\<close>.

  The pending conjunct is the whole content.  Three things change at once and each lands on one
  clause of the target: the timestamp FIRES the entries whose test it decides -- and those leave by
  exactly the filter \<open>\<not> qualifies obs'\<close>; the relay's new tuples JOIN under the same
  filter; and an arriving claim COLLECTS the entries whose destination it decides.  Two non-formal
  steps: a surviving entry's OLD undecidedness is implied by its new one, which is
  \<open>qualifies_mono_TS\<close> -- the bounds only narrow, so a test once decided stays decided;
  and an entry still uncollected at the FINAL completed set was uncollected at the initial one,
  which is \<open>special_ok_mono\<close> along \<open>final_dnc_mono\<close>.\<close>

lemma wf_special_step:
  assumes wf: "wf_special \<pi> past I \<beta> dnc obs pend"
      and ext: "extends (pTS i t) \<pi> \<pi>'"
      and vnone: "r\<tau> \<pi> i = None"
      and nts: "\<And>j u. TS j u \<notin> set (map (oi k) outs)"
      and leg: "valid_inputs (\<lambda>_::1. dnc) (\<lambda>_::1. attrs) (map (oi k) outs)"
      and st: "steps (special_op past I dnc obs pend)
                 (TS i t # map (oi k) outs) = (out, M)"
      and child: "{(u, tp). \<exists>k'. Val k' tp u \<in> set (map (oi k) outs)}
                  = oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>"
      and chann: "announced outs = compl_set \<pi>' \<beta> - compl_set \<pi> \<beta>"
      and mono: "compl_set \<pi> \<beta> \<subseteq> compl_set \<pi>' \<beta>"
  shows "\<exists>pend'. M = special_op past I (final_dnc dnc (map (oi k) outs))
                        (insert_into_obsseq i t obs) pend'
                 \<and> wf_special \<pi>' past I \<beta> (final_dnc dnc (map (oi k) outs))
                        (insert_into_obsseq i t obs) pend'"
proof -
  let ?ins = "map (oi k) outs"
  let ?dnf = "final_dnc dnc ?ins"
  let ?obs' = "insert_into_obsseq i t obs"
  let ?p1 = "filter (\<lambda>x. \<not> qualifies past I ?obs' (snd x)) pend"
  have tau: "\<And>j. r\<tau> \<pi>' j = (if j = i then Some t else r\<tau> \<pi> j)"
    using ext unfolding extends_def by simp
  have len: "rlength \<pi> \<le> rlength \<pi>'" using ext unfolding extends_def by simp
  have s1: "step (special_op past I dnc obs pend) (TS i t)
          = (fst (step (special_op past I dnc obs pend) (TS i t)),
             special_op past I dnc ?obs' ?p1)"
    using special_op_TS by (metis prod.collapse snd_conv)
  obtain o2 M2 where s2: "steps (special_op past I dnc ?obs' ?p1) ?ins = (o2, M2)"
    by fastforce
  from st s1 s2 have MM: "M = M2" by (simp add: steps_Cons)
  have po: "set pend = {(v, tp) \<in> oooverdicts \<pi> \<beta>. pend_ok past tp \<and>
                 \<not> qualifies past I obs tp \<and> \<not> special_ok past dnc (tgt past tp)}"
    using wf unfolding wf_special_def by simp
  text \<open>What the timestamp segment leaves behind is already a legitimate starting list for the
    relay segment: it is a sublist of the old one, so two of the three per-entry conditions carry
    over unchanged, and the filter supplies the third at the NEW observation sequence.\<close>
  have P1: "\<And>x. x \<in> set ?p1 \<Longrightarrow> pend_ok past (snd x)
        \<and> \<not> qualifies past I ?obs' (snd x)
        \<and> \<not> special_ok past dnc (tgt past (snd x))"
  proof -
    fix x assume m0: "x \<in> set ?p1"
    hence m1: "x \<in> set pend" and nq1: "\<not> qualifies past I ?obs' (snd x)" by auto
    obtain w tq where xw: "x = (w, tq)" by (cases x)
    have "(w, tq) \<in> set pend" using m1 unfolding xw .
    thus "pend_ok past (snd x) \<and> \<not> qualifies past I ?obs' (snd x)
          \<and> \<not> special_ok past dnc (tgt past (snd x))"
      using po nq1 unfolding xw by simp
  qed
  from special_op_pend_batch[OF nts leg P1 s2] obtain pend' where
    Mf: "M2 = special_op past I ?dnf ?obs' pend'" and
    pe: "set pend' = {(v, tp). ((v, tp) \<in> set ?p1 \<or> (\<exists>k'. Val k' tp v \<in> set ?ins))
            \<and> pend_ok past tp \<and> \<not> qualifies past I ?obs' tp
            \<and> \<not> special_ok past ?dnf (tgt past tp)}" by blast
  text \<open>The four invariant conjuncts.  The completed one is now the same computation as on a
    claim event: the timestamp token contributes nothing to \<^const>\<open>final_dnc\<close>, and what
    the relay contributes is the child's announcement, which by the child's own step obligation is
    the specification's completion delta.  No appeal to a timestamp leaving
    \<^const>\<open>compl_set\<close> unmoved.\<close>
  have c1: "set_of ?dnf = compl_set \<pi>' \<beta>"
  proof -
    have "set_of (final_dnc dnc (TS i t # ?ins)) = compl_set \<pi>' \<beta>"
      by (rule wf_special_step_dnc[OF wf chann mono])
    thus ?thesis by simp
  qed
  have grow: "set_of dnc \<subseteq> set_of ?dnf" by (rule final_dnc_mono)
  have c2: "obs_reflects \<pi>' ?obs'" by (rule wf_special_obs_TS(1)[OF wf tau vnone len])
  have c3: "wf_obs_seq ?obs'" by (rule wf_special_obs_TS(2)[OF wf tau vnone len])
  have c4: "set pend' = {(v, tp) \<in> oooverdicts \<pi>' \<beta>. pend_ok past tp \<and>
                 \<not> qualifies past I ?obs' tp \<and> \<not> special_ok past ?dnf (tgt past tp)}"
  proof (intro set_eqI iffI)
    fix x assume mem: "x \<in> set pend'"
    obtain v tp where x: "x = (v, tp)" by (cases x)
    from mem[unfolded x pe]
    have d: "(v, tp) \<in> set ?p1 \<or> (\<exists>k'. Val k' tp v \<in> set ?ins)"
      and pk: "pend_ok past tp" and nq: "\<not> qualifies past I ?obs' tp"
      and nok: "\<not> special_ok past ?dnf (tgt past tp)" by auto
    have "(v, tp) \<in> oooverdicts \<pi>' \<beta>"
    proof (cases "(v, tp) \<in> set ?p1")
      case True
      hence "(v, tp) \<in> set pend" by simp
      hence "(v, tp) \<in> oooverdicts \<pi> \<beta>" using po by simp
      thus ?thesis using oooverdicts_mono[OF ext] by blast
    next
      case False
      hence "\<exists>k'. Val k' tp v \<in> set ?ins" using d by blast
      thus ?thesis using child by blast
    qed
    thus "x \<in> {(v, tp) \<in> oooverdicts \<pi>' \<beta>. pend_ok past tp \<and>
                 \<not> qualifies past I ?obs' tp \<and> \<not> special_ok past ?dnf (tgt past tp)}"
      unfolding x using pk nq nok by simp
  next
    fix x assume "x \<in> {(v, tp) \<in> oooverdicts \<pi>' \<beta>. pend_ok past tp \<and>
                 \<not> qualifies past I ?obs' tp \<and> \<not> special_ok past ?dnf (tgt past tp)}"
    then obtain v tp where x: "x = (v, tp)" and m: "(v, tp) \<in> oooverdicts \<pi>' \<beta>"
      and pk: "pend_ok past tp" and nq: "\<not> qualifies past I ?obs' tp"
      and nok: "\<not> special_ok past ?dnf (tgt past tp)" by (cases x) auto
    have d: "(v, tp) \<in> set ?p1 \<or> (\<exists>k'. Val k' tp v \<in> set ?ins)"
    proof (cases "(v, tp) \<in> oooverdicts \<pi> \<beta>")
      case True
      have "\<not> qualifies past I obs tp"
        using nq qualifies_mono_TS[OF wf ext vnone] by blast
      moreover have "\<not> special_ok past dnc (tgt past tp)"
        using nok special_ok_mono[OF grow] by blast
      ultimately have "(v, tp) \<in> set pend" using True pk po by simp
      thus ?thesis using nq by simp
    next
      case False
      hence "(v, tp) \<in> oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>" using m by simp
      thus ?thesis using child by blast
    qed
    show "x \<in> set pend'" unfolding x pe using d pk nq nok by simp
  qed
  have "wf_special \<pi>' past I \<beta> ?dnf ?obs' pend'"
    unfolding wf_special_def using c1 c2 c3 c4 by simp
  thus ?thesis using MM Mf by blast
qed


text \<open>Invariant preservation across a FACT event.  Simpler than the timestamp case: the wire
  relays nothing of its own (\<open>ii ev = []\<close>), so the observation sequence never moves, no
  pending entry fires, and no claim arrives to collect.  The pending list only GROWS, by exactly the
  arrivals whose test does not already hold.\<close>

lemma wf_special_step_Val:
  assumes wf: "wf_special \<pi> past I \<beta> dnc obs pend"
      and ext: "extends (pVal p j0 w) \<pi> \<pi>'"
      and nts: "\<And>j u. TS j u \<notin> set ins"
      and ncmp: "\<forall>k lo hi. Cmp k lo hi \<in> set ins \<longrightarrow> hi \<le> lo"
      and leg: "valid_inputs (\<lambda>_::1. dnc) (\<lambda>_::1. attrs) ins"
      and st: "steps (special_op past I dnc obs pend) ins = (out, M)"
      and child: "{(u, tp). \<exists>k. Val k tp u \<in> set ins}
                  = oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>"
  shows "\<exists>pend'. M = special_op past I dnc obs pend'
                 \<and> wf_special \<pi>' past I \<beta> dnc obs pend'"
proof -
  have tauc: "\<And>j. r\<tau> \<pi>' j = r\<tau> \<pi> j" using ext unfolding extends_def by simp
  have len: "rlength \<pi> \<le> rlength \<pi>'" using ext unfolding extends_def by simp
  have po: "set pend = {(v, tp) \<in> oooverdicts \<pi> \<beta>. pend_ok past tp \<and>
                 \<not> qualifies past I obs tp \<and> \<not> special_ok past dnc (tgt past tp)}"
    using wf unfolding wf_special_def by simp
  have P: "\<And>x. x \<in> set pend \<Longrightarrow> pend_ok past (snd x)
        \<and> \<not> qualifies past I obs (snd x)
        \<and> \<not> special_ok past dnc (tgt past (snd x))"
  proof -
    fix x assume m0: "x \<in> set pend"
    obtain u tq where xw: "x = (u, tq)" by (cases x)
    have "(u, tq) \<in> set pend" using m0 unfolding xw .
    thus "pend_ok past (snd x) \<and> \<not> qualifies past I obs (snd x)
          \<and> \<not> special_ok past dnc (tgt past (snd x))"
      using po unfolding xw by simp
  qed
  from special_op_pend_degen[OF nts ncmp leg P st] obtain pend' where
    Mf: "M = special_op past I dnc obs pend'" and
    pe: "set pend' = {(v, tp). ((v, tp) \<in> set pend \<or> (\<exists>k. Val k tp v \<in> set ins))
            \<and> pend_ok past tp \<and> \<not> qualifies past I obs tp
            \<and> \<not> special_ok past dnc (tgt past tp)}" by blast
  have c1: "set_of dnc = compl_set \<pi>' \<beta>"
    using wf_specialD_dnc[OF wf] compl_set_pVal[OF ext] by simp
  text \<open>The observation sequence is untouched, and the bounds it must track are untouched too,
    because a fact records no timestamp.\<close>
  have c2: "obs_reflects \<pi>' obs"
    using wf_specialD_obs[OF wf]
    unfolding obs_reflects_def tauc lower_tau_cong[OF tauc] upper_tau_cong[OF tauc len] .
  have c3: "wf_obs_seq obs" by (rule wf_specialD_wf[OF wf])
  have c4: "set pend' = {(v, tp) \<in> oooverdicts \<pi>' \<beta>. pend_ok past tp \<and>
                 \<not> qualifies past I obs tp \<and> \<not> special_ok past dnc (tgt past tp)}"
  proof (intro set_eqI iffI)
    fix x assume mem: "x \<in> set pend'"
    obtain v tp where x: "x = (v, tp)" by (cases x)
    from mem[unfolded x pe]
    have d: "(v, tp) \<in> set pend \<or> (\<exists>k. Val k tp v \<in> set ins)"
      and pk: "pend_ok past tp" and nq: "\<not> qualifies past I obs tp"
      and nok: "\<not> special_ok past dnc (tgt past tp)" by simp_all
    have "(v, tp) \<in> oooverdicts \<pi>' \<beta>"
    proof (cases "(v, tp) \<in> set pend")
      case True
      hence "(v, tp) \<in> oooverdicts \<pi> \<beta>" using po by simp
      thus ?thesis using oooverdicts_mono[OF ext] by blast
    next
      case False
      hence "\<exists>k. Val k tp v \<in> set ins" using d by blast
      thus ?thesis using child by blast
    qed
    thus "x \<in> {(v, tp) \<in> oooverdicts \<pi>' \<beta>. pend_ok past tp \<and>
                 \<not> qualifies past I obs tp \<and> \<not> special_ok past dnc (tgt past tp)}"
      unfolding x using pk nq nok by simp
  next
    fix x assume "x \<in> {(v, tp) \<in> oooverdicts \<pi>' \<beta>. pend_ok past tp \<and>
                 \<not> qualifies past I obs tp \<and> \<not> special_ok past dnc (tgt past tp)}"
    then obtain v tp where x: "x = (v, tp)" and m: "(v, tp) \<in> oooverdicts \<pi>' \<beta>"
      and pk: "pend_ok past tp" and nq: "\<not> qualifies past I obs tp"
      and nok: "\<not> special_ok past dnc (tgt past tp)" by (cases x) auto
    have d: "(v, tp) \<in> set pend \<or> (\<exists>k. Val k tp v \<in> set ins)"
    proof (cases "(v, tp) \<in> oooverdicts \<pi> \<beta>")
      case True
      hence "(v, tp) \<in> set pend" using pk nq nok po by simp
      thus ?thesis by simp
    next
      case False
      hence "(v, tp) \<in> oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>" using m by simp
      thus ?thesis using child by blast
    qed
    show "x \<in> set pend'" unfolding x pe using d pk nq nok by simp
  qed
  have "wf_special \<pi>' past I \<beta> dnc obs pend'"
    unfolding wf_special_def using c1 c2 c3 c4 by simp
  thus ?thesis using Mf by blast
qed


text \<open>Invariant preservation across a CLAIM event.  The mirror of
  \<open>wf_special_step_Val\<close>, but at the completed set the batch ENDS with rather than the one
  it starts from: a claim is the only event that moves that set.  The observation sequence is still
  fixed -- a claim records no timestamp -- so no monotonicity argument on the interval test is
  needed, and the whole content is again the pending conjunct, now supplied by
  \<open>special_op_pend_batch\<close>.\<close>

lemma wf_special_step_Cmp:
  assumes wf: "wf_special \<pi> past I \<beta> dnc obs pend"
      and ext: "extends (pCmp lo hi) \<pi> \<pi>'"
      and nts: "\<And>j u. TS j u \<notin> set (map (oi k) outs)"
      and st: "steps (special_op past I dnc obs pend) (map (oi k) outs) = (out, M)"
      and child: "{(u, tp). \<exists>k'. Val k' tp u \<in> set (map (oi k) outs)}
                  = oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>"
      and chann: "announced outs = compl_set \<pi>' \<beta> - compl_set \<pi> \<beta>"
      and mono: "compl_set \<pi> \<beta> \<subseteq> compl_set \<pi>' \<beta>"
      and leg: "valid_inputs (\<lambda>_::1. dnc) (\<lambda>_::1. attrs) (map (oi k) outs)"
  shows "\<exists>pend'. M = special_op past I (final_dnc dnc (map (oi k) outs)) obs pend'
           \<and> wf_special \<pi>' past I \<beta> (final_dnc dnc (map (oi k) outs)) obs pend'"
proof -
  let ?ins = "map (oi k) outs"
  let ?dnf = "final_dnc dnc ?ins"
  have tauc: "\<And>j. r\<tau> \<pi>' j = r\<tau> \<pi> j" using ext unfolding extends_def by simp
  have len: "rlength \<pi> \<le> rlength \<pi>'" using ext unfolding extends_def by simp
  have dn: "set_of dnc = compl_set \<pi> \<beta>" by (rule wf_specialD_dnc[OF wf])
  text \<open>The completed set the batch ends with is exactly the specification's new one, because the
    child's announcement drives both sides.\<close>
  have fin: "set_of ?dnf = compl_set \<pi>' \<beta>"
  proof -
    have "set_of ?dnf = set_of dnc \<union> announced outs" by (rule set_of_final_dnc_map_oi)
    also have "\<dots> = compl_set \<pi> \<beta> \<union> (compl_set \<pi>' \<beta> - compl_set \<pi> \<beta>)"
      unfolding dn chann ..
    also have "\<dots> = compl_set \<pi>' \<beta>" using mono by blast
    finally show ?thesis .
  qed
  have grow: "set_of dnc \<subseteq> set_of ?dnf" by (rule final_dnc_mono)
  have P: "\<And>x. x \<in> set pend \<Longrightarrow> pend_ok past (snd x)
        \<and> \<not> qualifies past I obs (snd x)
        \<and> \<not> special_ok past dnc (tgt past (snd x))"
  proof -
    fix x assume m0: "x \<in> set pend"
    obtain w tq where x: "x = (w, tq)" by (cases x)
    have m: "(w, tq) \<in> set pend" using m0 unfolding x .
    show "pend_ok past (snd x) \<and> \<not> qualifies past I obs (snd x)
          \<and> \<not> special_ok past dnc (tgt past (snd x))"
      unfolding x using wf_specialD_pend(2)[OF wf m] wf_specialD_pend(3)[OF wf m]
        wf_specialD_pend(4)[OF wf m] by simp
  qed
  from special_op_pend_batch[OF nts leg P st] obtain pend' where
    Mf: "M = special_op past I ?dnf obs pend'" and
    pe: "set pend' = {(v, tp). ((v, tp) \<in> set pend \<or> (\<exists>k'. Val k' tp v \<in> set ?ins))
          \<and> pend_ok past tp \<and> \<not> qualifies past I obs tp
          \<and> \<not> special_ok past ?dnf (tgt past tp)}" by blast
  text \<open>A claim records no timestamp, so the bounds the observation sequence must track are
    untouched.\<close>
  have c2: "obs_reflects \<pi>' obs"
    using wf_specialD_obs[OF wf]
    unfolding obs_reflects_def tauc lower_tau_cong[OF tauc] upper_tau_cong[OF tauc len] .
  have c3: "wf_obs_seq obs" by (rule wf_specialD_wf[OF wf])
  have po: "set pend = {(v, tp) \<in> oooverdicts \<pi> \<beta>. pend_ok past tp \<and>
                 \<not> qualifies past I obs tp \<and> \<not> special_ok past dnc (tgt past tp)}"
    using wf unfolding wf_special_def by simp
  have c4: "set pend' = {(v, tp) \<in> oooverdicts \<pi>' \<beta>. pend_ok past tp \<and>
                 \<not> qualifies past I obs tp \<and> \<not> special_ok past ?dnf (tgt past tp)}"
  proof (intro set_eqI iffI)
    text \<open>The pair split must NOT be chained off the membership: with \<open>x \<in> set pend'\<close>
      offered as its major premise, \<open>cases\<close> takes the rule for a list membership rather than
      the one for a product and the split never happens.\<close>
    fix x assume mem: "x \<in> set pend'"
    obtain v tp where x: "x = (v, tp)" by (cases x)
    from mem[unfolded x pe]
    have d: "(v, tp) \<in> set pend \<or> (\<exists>k'. Val k' tp v \<in> set ?ins)"
      and pk: "pend_ok past tp" and nq: "\<not> qualifies past I obs tp"
      and nok: "\<not> special_ok past ?dnf (tgt past tp)" by simp_all
    have "(v, tp) \<in> oooverdicts \<pi>' \<beta>"
    proof (cases "(v, tp) \<in> set pend")
      case True
      have "(v, tp) \<in> oooverdicts \<pi> \<beta>" by (rule wf_specialD_pend(1)[OF wf True])
      thus ?thesis using oooverdicts_mono[OF ext] by blast
    next
      case False
      hence "\<exists>k'. Val k' tp v \<in> set ?ins" using d by blast
      thus ?thesis using child by blast
    qed
    thus "x \<in> {(v, tp) \<in> oooverdicts \<pi>' \<beta>. pend_ok past tp \<and>
                 \<not> qualifies past I obs tp \<and> \<not> special_ok past ?dnf (tgt past tp)}"
      unfolding x using pk nq nok by simp
  next
    fix x assume "x \<in> {(v, tp) \<in> oooverdicts \<pi>' \<beta>. pend_ok past tp \<and>
                 \<not> qualifies past I obs tp \<and> \<not> special_ok past ?dnf (tgt past tp)}"
    then obtain v tp where x: "x = (v, tp)" and m: "(v, tp) \<in> oooverdicts \<pi>' \<beta>"
      and pk: "pend_ok past tp" and nq: "\<not> qualifies past I obs tp"
      and nok: "\<not> special_ok past ?dnf (tgt past tp)" by (cases x) auto
    text \<open>An entry still undecided at the FINAL set was undecided at the initial one, which is
      what puts an OLD verdict back into the pending list rather than dropping it.\<close>
    have d: "(v, tp) \<in> set pend \<or> (\<exists>k'. Val k' tp v \<in> set ?ins)"
    proof (cases "(v, tp) \<in> oooverdicts \<pi> \<beta>")
      case True
      have "\<not> special_ok past dnc (tgt past tp)"
        using nok special_ok_mono[OF grow] by blast
      thus ?thesis using True pk nq po by simp
    next
      case False
      hence "(v, tp) \<in> oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>" using m by simp
      thus ?thesis using child by blast
    qed
    show "x \<in> set pend'" unfolding x pe using d pk nq nok by simp
  qed
  have "wf_special \<pi>' past I \<beta> ?dnf obs pend'"
    unfolding wf_special_def using fin c2 c3 c4 by simp
  thus ?thesis using Mf by blast
qed

end
