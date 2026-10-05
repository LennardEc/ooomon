theory TemporalRefined
  imports BaseRefined ObsToolkit
begin

section \<open>W-T0 — the timestamp substrate for the temporal operators\<close>

text \<open>The temporal operators are the first refined operators to ACT on a @{const rinput.TS}
  token rather than pass it through.  Each maintains a per-operator timestamp map
  @{term "tm :: tp \<rightharpoonup> nat"}, kept equal to @{term "r\<tau> \<pi>"} by the TS protocol (every TS pin
  reaches the inner operator through @{const rii}).  From @{term tm} it recomputes the trace's
  timestamp bounds: crucially, @{const rupper}'s \<open>x < rlength\<close> cut is redundant because
  @{term "r\<tau> \<pi> x = None"} beyond the length, so both bounds depend only on @{const r\<tau>} and are
  therefore reconstructible operator-side.\<close>

subsection \<open>Operator-side bounds and their agreement with the trace bounds\<close>

definition tlower :: "(tp \<rightharpoonup> nat) \<Rightarrow> tp \<Rightarrow> nat" where
  "tlower tm i = Max (insert 0 (Option.these (tm ` {x. x \<le> i})))"

definition tupper :: "(tp \<rightharpoonup> nat) \<Rightarrow> tp \<Rightarrow> enat" where
  "tupper tm i = Min (insert \<infinity> (enat ` Option.these (tm ` {x. i \<le> x})))"

lemma r\<tau>_none_beyond: "rlength \<pi> \<le> i \<Longrightarrow> r\<tau> \<pi> i = None"
  by transfer auto

lemma tlower_rt: "tlower (r\<tau> \<pi>) i = rlower \<pi> i"
  by (simp add: tlower_def rlower_def)

lemma these_upper_restrict:
  "Option.these (r\<tau> \<pi> ` {x. i \<le> x}) = Option.these (r\<tau> \<pi> ` {x. i \<le> x \<and> x < rlength \<pi>})"
  by (smt (verit) Collect_cong Option.these_def image_iff mem_Collect_eq r\<tau>_rlength)

lemma tupper_rt: "tupper (r\<tau> \<pi>) i = rupper \<pi> i"
  by (simp add: tupper_def rupper_def these_upper_restrict)

subsection \<open>Monotonicity of the known timestamps\<close>

lemma r\<tau>_Some_mono:
  assumes "r\<tau> \<pi> i = Some \<tau>1" and "r\<tau> \<pi> j = Some \<tau>2" and "i \<le> j"
  shows "\<tau>1 \<le> \<tau>2"
  using assms
proof (transfer fixing: i j, goal_cases)
  case (1 \<pi> \<tau>1 \<tau>2)
  obtain tps st where cd: "\<pi> = (tps, st)" by fastforce
  from 1(1) cd have S: "sorted (map (the \<circ> snd) (filter (\<lambda>x. snd x \<noteq> None) tps))" by simp
  from 1(2) cd have hi: "(if i < length tps then snd (tps ! i) else None) = Some \<tau>1" by simp
  from 1(3) cd have hj: "(if j < length tps then snd (tps ! j) else None) = Some \<tau>2" by simp
  from 1(4) have ij: "i \<le> j" .
  have il: "i < length tps" and it: "snd (tps ! i) = Some \<tau>1" using hi by (auto split: if_splits)
  have jl: "j < length tps" and jt: "snd (tps ! j) = Some \<tau>2" using hj by (auto split: if_splits)
  let ?P = "\<lambda>x. snd x \<noteq> None"
  have Pi: "?P (tps ! i)" and Pj: "?P (tps ! j)" using it jt by auto
  have r_le: "reindex ?P tps i \<le> reindex ?P tps j" by (rule reindex_mono[OF jl Pi Pj ij])
  have r_len: "reindex ?P tps j < length (filter ?P tps)" by (simp add: jl jt reindex_le_length)
  have e1: "map (the \<circ> snd) (filter ?P tps) ! reindex ?P tps i = \<tau>1"
    by (simp add: filter_reindex il it reindex_le_length)
  have e2: "map (the \<circ> snd) (filter ?P tps) ! reindex ?P tps j = \<tau>2"
    by (simp add: filter_reindex jl jt reindex_le_length)
  from S r_le r_len e1 e2 show ?case by (metis length_map sorted_nth_mono)
qed

subsection \<open>How the trace bounds move under a \<open>TS\<close> pin\<close>

lemma extend_rt_TS_r\<tau>_upd:
  assumes ext: "extend_rt (rpin.TS i t) \<pi> = Some \<pi>'"
  shows "r\<tau> \<pi>' = (r\<tau> \<pi>)(i \<mapsto> t)"
  by (rule HOL.ext) (simp add: extend_rt_TS_facts(1)[OF ext])

lemma extend_rt_TS_rlower:
  assumes ext: "extend_rt (rpin.TS i t) \<pi> = Some \<pi>'"
  shows "rlower \<pi>' m = (if i \<le> m then max (rlower \<pi> m) t else rlower \<pi> m)"
proof -
  have tau: "\<And>k. r\<tau> \<pi>' k = (if k = i then Some t else r\<tau> \<pi> k)"
    using extend_rt_TS_facts(1)[OF ext] .
  have tn: "r\<tau> \<pi> i = None" using extend_rt_Some_valid[OF ext] by simp
  show ?thesis
  proof (cases "i \<le> m")
    case False
    then have "r\<tau> \<pi>' ` {x. x \<le> m} = r\<tau> \<pi> ` {x. x \<le> m}"
      by (intro image_cong refl) (auto simp: tau)
    then show ?thesis using False by (simp add: rlower_def)
  next
    case True
    have fin: "finite (Option.these (r\<tau> \<pi> ` {x. x \<le> m}))"
      by (simp add: Option.these_def)
    have img: "Option.these (r\<tau> \<pi>' ` {x. x \<le> m}) = insert t (Option.these (r\<tau> \<pi> ` {x. x \<le> m}))"
    proof
      show "Option.these (r\<tau> \<pi>' ` {x. x \<le> m}) \<subseteq> insert t (Option.these (r\<tau> \<pi> ` {x. x \<le> m}))"
        by (auto simp: tau Option.these_def image_iff split: if_splits)
      show "insert t (Option.these (r\<tau> \<pi> ` {x. x \<le> m})) \<subseteq> Option.these (r\<tau> \<pi>' ` {x. x \<le> m})"
      proof
        fix u assume "u \<in> insert t (Option.these (r\<tau> \<pi> ` {x. x \<le> m}))"
        then consider "u = t" | x where "x \<le> m" "r\<tau> \<pi> x = Some u"
          by (auto simp: Option.these_def image_iff) (metis option.sel)
        then show "u \<in> Option.these (r\<tau> \<pi>' ` {x. x \<le> m})"
        proof cases
          case 1
          then show ?thesis using True by (force simp: tau Option.these_def image_iff)
        next
          case (2 x)
          then have "x \<noteq> i" using tn by auto
          then have "r\<tau> \<pi>' x = Some u" using 2 by (simp add: tau)
          then show ?thesis using 2 by (force simp: Option.these_def image_iff)
        qed
      qed
    qed
    have "rlower \<pi>' m = Max (insert t (insert 0 (Option.these (r\<tau> \<pi> ` {x. x \<le> m}))))"
      by (simp add: rlower_def img insert_commute)
    also have "\<dots> = max t (Max (insert 0 (Option.these (r\<tau> \<pi> ` {x. x \<le> m}))))"
      using fin by simp
    finally show ?thesis using True by (simp add: rlower_def max.commute)
  qed
qed

lemma extend_rt_TS_rupper:
  assumes ext: "extend_rt (rpin.TS i t) \<pi> = Some \<pi>'"
  shows "rupper \<pi>' m = (if m \<le> i then min (rupper \<pi> m) (enat t) else rupper \<pi> m)"
proof -
  have tau: "\<And>k. r\<tau> \<pi>' k = (if k = i then Some t else r\<tau> \<pi> k)"
    using extend_rt_TS_facts(1)[OF ext] .
  have tn: "r\<tau> \<pi> i = None" using extend_rt_Some_valid[OF ext] by simp
  have fin: "finite (Option.these (r\<tau> \<pi> ` {x. m \<le> x}))"
    unfolding these_upper_restrict by (simp add: Option.these_def)
  show ?thesis
  proof (cases "m \<le> i")
    case False
    then have "r\<tau> \<pi>' ` {x. m \<le> x} = r\<tau> \<pi> ` {x. m \<le> x}"
      by (intro image_cong refl) (auto simp: tau)
    then show ?thesis using False
      by (simp add: rupper_def[folded tupper_rt[unfolded tupper_def]] tupper_def tupper_rt[symmetric])
  next
    case True
    have img: "Option.these (r\<tau> \<pi>' ` {x. m \<le> x}) = insert t (Option.these (r\<tau> \<pi> ` {x. m \<le> x}))"
    proof
      show "Option.these (r\<tau> \<pi>' ` {x. m \<le> x}) \<subseteq> insert t (Option.these (r\<tau> \<pi> ` {x. m \<le> x}))"
        by (auto simp: tau Option.these_def image_iff split: if_splits)
      show "insert t (Option.these (r\<tau> \<pi> ` {x. m \<le> x})) \<subseteq> Option.these (r\<tau> \<pi>' ` {x. m \<le> x})"
      proof
        fix u assume "u \<in> insert t (Option.these (r\<tau> \<pi> ` {x. m \<le> x}))"
        then consider "u = t" | x where "m \<le> x" "r\<tau> \<pi> x = Some u"
          by (auto simp: Option.these_def image_iff) (metis option.sel)
        then show "u \<in> Option.these (r\<tau> \<pi>' ` {x. m \<le> x})"
        proof cases
          case 1
          then show ?thesis using True by (force simp: tau Option.these_def image_iff)
        next
          case (2 x)
          then have "x \<noteq> i" using tn by auto
          then have "r\<tau> \<pi>' x = Some u" using 2 by (simp add: tau)
          then show ?thesis using 2 by (force simp: Option.these_def image_iff)
        qed
      qed
    qed
    have "tupper (r\<tau> \<pi>') m = Min (insert (enat t) (insert \<infinity> (enat ` Option.these (r\<tau> \<pi> ` {x. m \<le> x}))))"
      by (simp add: tupper_def img insert_commute image_insert)
    also have "\<dots> = min (enat t) (Min (insert \<infinity> (enat ` Option.these (r\<tau> \<pi> ` {x. m \<le> x}))))"
      by (rule Min_insert) (use fin in auto)
    finally show ?thesis using True
      by (simp add: tupper_rt[symmetric] tupper_def min.commute)
  qed
qed

subsection \<open>Compatibility of the two bounds\<close>

lemma rlower_le_rupper: "enat (rlower \<pi> i) \<le> rupper \<pi> i"
proof -
  have finlo: "finite (insert 0 (Option.these (r\<tau> \<pi> ` {x. x \<le> i})))"
    by (simp add: Option.these_def)
  have finup: "finite (insert \<infinity> (enat ` Option.these (r\<tau> \<pi> ` {x. i \<le> x})))"
    unfolding these_upper_restrict by (simp add: Option.these_def)
  have main: "enat (rlower \<pi> i) \<le> b"
    if b: "b \<in> insert \<infinity> (enat ` Option.these (r\<tau> \<pi> ` {x. i \<le> x}))" for b
  proof -
    from b consider "b = \<infinity>" | u y where "b = enat u" "i \<le> y" "r\<tau> \<pi> y = Some u"
      by (auto simp: Option.these_def image_iff) (metis option.sel)
    then show ?thesis
    proof cases
      case 1 then show ?thesis by simp
    next
      case (2 u y)
      have au: "a \<le> u" if a: "a \<in> insert 0 (Option.these (r\<tau> \<pi> ` {x. x \<le> i}))" for a
      proof -
        from a consider "a = 0" | x where "x \<le> i" "r\<tau> \<pi> x = Some a"
          by (auto simp: Option.these_def image_iff) (metis option.sel)
        then show ?thesis
        proof cases
          case 1 then show ?thesis by simp
        next
          case (2 x)
          then show ?thesis
            using r\<tau>_Some_mono[OF 2(2) \<open>r\<tau> \<pi> y = Some u\<close>] \<open>x \<le> i\<close> \<open>i \<le> y\<close> by simp
        qed
      qed
      have "rlower \<pi> i \<le> u"
        unfolding rlower_def using finlo au by (subst Max_le_iff) auto
      then show ?thesis using 2 by simp
    qed
  qed
  have "enat (rlower \<pi> i) \<le> Min (insert \<infinity> (enat ` Option.these (r\<tau> \<pi> ` {x. i \<le> x})))"
    using finup main by (subst Min_ge_iff) auto
  then show ?thesis unfolding tupper_rt[symmetric] tupper_def .
qed

subsection \<open>The conservative interval-window certainty test\<close>

text \<open>The declarative interval test is a universal quantification over all timestamps
  consistent with the current bounds — TRUE once the bounds are tight enough to force interval
  membership.  These are the operator-side readings; @{thm [source] tlower_rt}/@{thm [source]
  tupper_rt} make them agree with the semantics' @{const rlower}/@{const rupper} form.\<close>

definition prev_qual :: "\<I> \<Rightarrow> (tp \<rightharpoonup> nat) \<Rightarrow> tp \<Rightarrow> bool" where
  "prev_qual I tm i = (\<forall>\<tau> \<tau>'. tlower tm i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> tupper tm i \<longrightarrow>
      tlower tm (i - 1) \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> tupper tm (i - 1) \<longrightarrow> mem (\<tau> - \<tau>') I)"

definition next_qual :: "\<I> \<Rightarrow> (tp \<rightharpoonup> nat) \<Rightarrow> tp \<Rightarrow> bool" where
  "next_qual I tm i = (\<forall>\<tau> \<tau>'. tlower tm i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> tupper tm i \<longrightarrow>
      tlower tm (Suc i) \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> tupper tm (Suc i) \<longrightarrow> mem (\<tau>' - \<tau>) I)"

lemma ooomon_rt_Prev_qual:
  "ooomon_rt S \<pi> v (Suc j) (Prev I \<beta>) = (prev_qual I (r\<tau> \<pi>) (Suc j) \<and> ooomon_rt S \<pi> v j \<beta>)"
  by (simp add: prev_qual_def tlower_rt tupper_rt)

lemma ooomon_rt_Prev_zero: "ooomon_rt S \<pi> v 0 (Prev I \<beta>) = False"
  by simp

lemma ooomon_rt_Next_qual:
  "ooomon_rt S \<pi> v i (Next I \<beta>) = (next_qual I (r\<tau> \<pi>) i \<and> ooomon_rt S \<pi> v (Suc i) \<beta>)"
  by (simp add: next_qual_def tlower_rt tupper_rt)

section \<open>The observation sequence as the operator-side timestamp carrier\<close>

text \<open>The temporal operators do not carry the raw map @{term "r\<tau> \<pi>"}: they carry an observation
  sequence.  A learned timestamp is its own witness — inserting @{term "Literal tp ts"} bounds
  every earlier point above by \<open>ts\<close> and every later point below by \<open>ts\<close> through the split
  interval entries, with no watermark anywhere — and the protocol's assumption that every
  timestamp eventually arrives is what closes the gaps.  The coupling below mirrors the frozen
  \<open>obs_reflects_trace\<close>: known timestamps are exactly the \<open>Literal\<close> covers, and the approximate
  ranges are exactly the trace bounds.\<close>

definition robs_reflects :: "'a rtrace \<Rightarrow> obs_seq \<Rightarrow> bool" where
  "robs_reflects \<pi> obs \<longleftrightarrow>
     (\<forall>k t. r\<tau> \<pi> k = Some t \<longrightarrow> find (inside_tp k) obs = Some (Literal k t)) \<and>
     (\<forall>k t. find (inside_tp k) obs = Some (Literal k t) \<longrightarrow> r\<tau> \<pi> k = Some t) \<and>
     (\<forall>k. approximate_ts k obs = (rlower \<pi> k, rupper \<pi> k))"

lemma robs_reflects_cong:
  assumes refl: "robs_reflects \<pi> obs" and tau: "r\<tau> \<pi>' = r\<tau> \<pi>"
  shows "robs_reflects \<pi>' obs"
proof -
  have lo: "rlower \<pi>' = rlower \<pi>" by (rule HOL.ext) (metis tau tlower_rt)
  have up: "rupper \<pi>' = rupper \<pi>" by (rule HOL.ext) (metis tau tupper_rt)
  show ?thesis using refl unfolding robs_reflects_def tau lo up .
qed

lemma robs_reflects_Val:
  "robs_reflects \<pi> obs \<Longrightarrow> extend_rt (rpin.Val p i v) \<pi> = Some \<pi>' \<Longrightarrow> robs_reflects \<pi>' obs"
  using extend_rt_Val_facts(2) robs_reflects_cong by blast

lemma robs_reflects_Adv:
  "robs_reflects \<pi> obs \<Longrightarrow> extend_rt (rpin.Adv A) \<pi> = Some \<pi>' \<Longrightarrow> robs_reflects \<pi>' obs"
  using extend_rt_Adv_facts(2) robs_reflects_cong by blast

lemma robs_reflects_TS_conditions:
  assumes refl: "robs_reflects \<pi> obs" and wfobs: "wf_obs_seq obs"
      and ext: "extend_rt (rpin.TS tp t) \<pi> = Some \<pi>'"
  shows "(\<forall>u. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp u)
       \<and> fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> t
       \<and> enat t \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
proof -
  have B: "\<And>k u. find (inside_tp k) obs = Some (Literal k u) \<Longrightarrow> r\<tau> \<pi> k = Some u"
    and C: "\<And>k. approximate_ts k obs = (rlower \<pi> k, rupper \<pi> k)"
    using refl unfolding robs_reflects_def by blast+
  have vnone: "r\<tau> \<pi> tp = None" and vlo: "rlower \<pi> tp \<le> t" and vhi: "enat t \<le> rupper \<pi> tp"
    using extend_rt_Some_valid[OF ext] by simp_all
  have idx: "obs ! (find_index_obs tp compare_tp obs) = obs_cover tp obs"
    by (rule find_index_obs_cover[OF wfobs])
  have cvm: "obs_cover tp obs \<in> set obs" and cvi: "inside_tp tp (obs_cover tp obs)"
    using obs_cover_mem_inside[OF wfobs] by auto
  have cvr: "to_ts_range (obs_cover tp obs) = (rlower \<pi> tp, rupper \<pi> tp)"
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

lemma robs_reflects_TS:
  assumes refl: "robs_reflects \<pi> obs" and wfobs: "wf_obs_seq obs"
      and ext: "extend_rt (rpin.TS tp t) \<pi> = Some \<pi>'"
  shows "robs_reflects \<pi>' (insert_into_obsseq tp t obs)"
proof -
  let ?cv = "obs_cover tp obs"
  let ?obs' = "insert_into_obsseq tp t obs"
  have A: "\<And>k u. r\<tau> \<pi> k = Some u \<Longrightarrow> find (inside_tp k) obs = Some (Literal k u)"
    and B: "\<And>k u. find (inside_tp k) obs = Some (Literal k u) \<Longrightarrow> r\<tau> \<pi> k = Some u"
    and C: "\<And>k. approximate_ts k obs = (rlower \<pi> k, rupper \<pi> k)"
    using refl unfolding robs_reflects_def by blast+
  have vnone: "r\<tau> \<pi> tp = None" and vlo: "rlower \<pi> tp \<le> t" and vhi: "enat t \<le> rupper \<pi> tp"
    using extend_rt_Some_valid[OF ext] by simp_all
  have nl: "\<And>u. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp u"
    and lo: "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> t"
    and hi: "enat t \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
    using robs_reflects_TS_conditions[OF refl wfobs ext] by blast+
  have idx: "obs ! (find_index_obs tp compare_tp obs) = ?cv" by (rule find_index_obs_cover[OF wfobs])
  have cvm: "?cv \<in> set obs" and cvi: "inside_tp tp ?cv" using obs_cover_mem_inside[OF wfobs] by auto
  have cvr: "to_ts_range ?cv = (rlower \<pi> tp, rupper \<pi> tp)"
    using approximate_ts_cover[OF wfobs cvi cvm] C[of tp] by simp
  have tau: "\<And>m. r\<tau> \<pi>' m = (if m = tp then Some t else r\<tau> \<pi> m)"
    using extend_rt_TS_facts(1)[OF ext] .
  have wlo: "\<And>m. rlower \<pi>' m = (if tp \<le> m then max (rlower \<pi> m) t else rlower \<pi> m)"
    using extend_rt_TS_rlower[OF ext] .
  have wup: "\<And>m. rupper \<pi>' m = (if m \<le> tp then min (rupper \<pi> m) (enat t) else rupper \<pi> m)"
    using extend_rt_TS_rupper[OF ext] .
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
  have C': "\<And>k. approximate_ts k ?obs' = (rlower \<pi>' k, rupper \<pi>' k)"
  proof -
    fix k
    show "approximate_ts k ?obs' = (rlower \<pi>' k, rupper \<pi>' k)"
    proof (cases "k = tp")
      case True
      have "find (inside_tp tp) ?obs' = Some (Literal tp t)" by (rule insert_cover_at[OF wfobs nl lo hi])
      hence l: "approximate_ts tp ?obs' = (t, enat t)"
        by (simp add: approximate_ts_def del: inside_tp.simps)
      have rlo: "rlower \<pi>' tp = t" using wlo[of tp] vlo by (simp add: max_absorb2)
      have rup: "rupper \<pi>' tp = enat t" using wup[of tp] vhi by (simp add: min_absorb2)
      show ?thesis using l rlo rup True by simp
    next
      case kne: False
      show ?thesis
      proof (cases "inside_tp k ?cv")
        case ik: True
        have samewin: "rlower \<pi> k = rlower \<pi> tp \<and> rupper \<pi> k = rupper \<pi> tp"
          using approximate_ts_cover[OF wfobs ik cvm] C[of k] cvr by simp
        show ?thesis
        proof (cases "k < tp")
          case True
          have "find (inside_tp k) ?obs' = Some (Interval (obs_start ?cv) (fst (to_ts_range ?cv)) (tp - 1) t)"
            by (rule insert_cover_inside_lt[OF wfobs nl lo hi ik True])
          hence l: "approximate_ts k ?obs' = (fst (to_ts_range ?cv), enat t)"
            by (simp add: approximate_ts_def del: inside_tp.simps)
          have lo'': "rlower \<pi>' k = rlower \<pi> k" using wlo True by simp
          have kle: "k \<le> tp" using True by simp
          have up'': "rupper \<pi>' k = enat t"
            using wup[of k] kle samewin vhi by (simp add: min_absorb2)
          show ?thesis using l lo'' up'' samewin cvr by simp
        next
          case fls: False
          have kgt: "tp < k" using fls kne by simp
          have l: "approximate_ts k ?obs' = (t, snd (to_ts_range ?cv))"
            using insert_cover_inside_gt[OF wfobs nl lo hi ik kgt] by blast
          have kge: "tp \<le> k" using kgt by simp
          have lo'': "rlower \<pi>' k = t"
            using wlo[of k] kge samewin vlo by (simp add: max_absorb2)
          have up'': "rupper \<pi>' k = rupper \<pi> k" using wup kgt by simp
          show ?thesis using l lo'' up'' samewin cvr by simp
        qed
      next
        case nik: False
        have same: "approximate_ts k ?obs' = approximate_ts k obs"
          using insert_cover_preserve[OF wfobs nl lo hi nik]
          by (simp add: approximate_ts_def del: inside_tp.simps)
        let ?ck = "obs_cover k obs"
        have ckm: "?ck \<in> set obs" and cki: "inside_tp k ?ck" using obs_cover_mem_inside[OF wfobs] by auto
        have ckr: "to_ts_range ?ck = (rlower \<pi> k, rupper \<pi> k)"
          using approximate_ts_cover[OF wfobs cki ckm] C[of k] by simp
        have nitp: "\<not> inside_tp tp ?ck"
        proof
          assume "inside_tp tp ?ck"
          hence "?ck = ?cv" by (intro cover_entry_unique[OF wfobs ckm cvm _ cvi])
          thus False using nik cki by simp
        qed
        from nik consider (before) "k < obs_start ?cv" | (after) "\<not> is_Inf ?cv \<and> obs_end ?cv < k"
          by (cases "obs_cover tp obs") (auto simp: nat_neq_iff)
        thus "approximate_ts k ?obs' = (rlower \<pi>' k, rupper \<pi>' k)"
        proof cases
          case before
          have klt: "k < tp" using before cvi by (cases "obs_cover tp obs") auto
          have ord: "snd (to_ts_range ?ck) \<le> enat (fst (to_ts_range ?cv))"
            by (rule cover_order[OF wfobs klt nitp])
          have uple: "rupper \<pi> k \<le> enat t" using ord ckr cvr vlo
            by simp (metis enat_ord_simps(1) order_trans)
          have kle2: "k \<le> tp" using klt by simp
          have up'': "rupper \<pi>' k = rupper \<pi> k"
            using wup[of k] kle2 uple by (simp add: min_absorb1)
          have lo'': "rlower \<pi>' k = rlower \<pi> k" using wlo klt by simp
          show ?thesis using same C[of k] lo'' up'' by simp
        next
          case after
          have kgt: "tp < k" using after cvi by (cases "obs_cover tp obs") auto
          have ord: "snd (to_ts_range ?cv) \<le> enat (fst (to_ts_range ?ck))"
            by (rule cover_order[OF wfobs kgt nik])
          have tge: "t \<le> rlower \<pi> k" using ord ckr cvr vhi
            by simp (metis enat_ord_simps(1) order_trans)
          have kge2: "tp \<le> k" using kgt by simp
          have lo'': "rlower \<pi>' k = rlower \<pi> k"
            using wlo[of k] kge2 tge by (simp add: max_absorb1)
          have up'': "rupper \<pi>' k = rupper \<pi> k" using wup kgt by simp
          show ?thesis using same C[of k] lo'' up'' by simp
        qed
      qed
    qed
  qed
  show ?thesis unfolding robs_reflects_def using A' B' C' by blast
qed

subsection \<open>The executable certainty test agrees with the semantic window\<close>

text \<open>The two-sided failure tests in operator vocabulary: the timestamp-map twins of
  the failure test @{const all_gaps}, and the observation-sequence twins through the
  approximated boxes.  All agree with the trace form under the couplings, the future twins with
  the two time-points swapped, so every fact about @{const nreach_past} and @{const nreach} is
  available on either side of the wall.\<close>

definition tfail :: "\<I> \<Rightarrow> (tp \<rightharpoonup> nat) \<Rightarrow> tp \<Rightarrow> tp \<Rightarrow> bool" where
  "tfail I tm i j \<longleftrightarrow> (i = j \<and> \<not> mem 0 I) \<or>
     (\<forall>\<tau> \<tau>'. tlower tm i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> tupper tm i \<longrightarrow>
             tlower tm j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> tupper tm j \<longrightarrow> \<not> mem (\<tau> - \<tau>') I)"

definition tufail :: "\<I> \<Rightarrow> (tp \<rightharpoonup> nat) \<Rightarrow> tp \<Rightarrow> tp \<Rightarrow> bool" where
  "tufail I tm i j \<longleftrightarrow> (i = j \<and> \<not> mem 0 I) \<or>
     (\<forall>\<tau> \<tau>'. tlower tm i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> tupper tm i \<longrightarrow>
             tlower tm j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> tupper tm j \<longrightarrow> \<not> mem (\<tau>' - \<tau>) I)"

lemma tfail_rt: "tfail I (r\<tau> \<pi>) i j = all_gaps \<pi> i j (\<lambda>d. \<not> mem d I)"
  unfolding tfail_def all_gaps_def tlower_rt tupper_rt ..

lemma tufail_rt: "tufail I (r\<tau> \<pi>) i j = all_gaps \<pi> j i (\<lambda>d. \<not> mem d I)"
  unfolding tufail_def all_gaps_def tlower_rt tupper_rt by auto

lemma nreach_past_tfail: "j \<in> nreach_past \<pi> I i \<longleftrightarrow> j \<le> i \<and> \<not> tfail I (r\<tau> \<pi>) i j"
  unfolding nreach_past_def tfail_rt by simp

lemma nreach_tufail: "j \<in> nreach \<pi> I i \<longleftrightarrow> i \<le> j \<and> \<not> tufail I (r\<tau> \<pi>) i j"
  unfolding nreach_def tufail_rt by simp

definition ofail :: "\<I> \<Rightarrow> obs_seq \<Rightarrow> tp \<Rightarrow> tp \<Rightarrow> bool" where
  "ofail I obs i j \<longleftrightarrow> (i = j \<and> \<not> mem 0 I) \<or>
     (\<forall>\<tau> \<tau>'. fst (approximate_ts i obs) \<le> \<tau> \<longrightarrow> enat \<tau> \<le> snd (approximate_ts i obs) \<longrightarrow>
             fst (approximate_ts j obs) \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> snd (approximate_ts j obs) \<longrightarrow>
             \<not> mem (\<tau> - \<tau>') I)"

definition oufail :: "\<I> \<Rightarrow> obs_seq \<Rightarrow> tp \<Rightarrow> tp \<Rightarrow> bool" where
  "oufail I obs i j \<longleftrightarrow> (i = j \<and> \<not> mem 0 I) \<or>
     (\<forall>\<tau> \<tau>'. fst (approximate_ts i obs) \<le> \<tau> \<longrightarrow> enat \<tau> \<le> snd (approximate_ts i obs) \<longrightarrow>
             fst (approximate_ts j obs) \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> snd (approximate_ts j obs) \<longrightarrow>
             \<not> mem (\<tau>' - \<tau>) I)"

lemma ofail_rt:
  assumes refl: "robs_reflects \<pi> obs"
  shows "ofail I obs i j = all_gaps \<pi> i j (\<lambda>d. \<not> mem d I)"
proof -
  have ats: "\<And>k. approximate_ts k obs = (rlower \<pi> k, rupper \<pi> k)"
    using refl unfolding robs_reflects_def by blast
  show ?thesis unfolding ofail_def all_gaps_def ats by simp
qed

lemma oufail_rt:
  assumes refl: "robs_reflects \<pi> obs"
  shows "oufail I obs i j = all_gaps \<pi> j i (\<lambda>d. \<not> mem d I)"
proof -
  have ats: "\<And>k. approximate_ts k obs = (rlower \<pi> k, rupper \<pi> k)"
    using refl unfolding robs_reflects_def by blast
  show ?thesis unfolding oufail_def all_gaps_def ats by auto
qed
lemma tp_qualifies_window_rt:
  assumes refl: "robs_reflects \<pi> obs"
  shows "tp_qualifies I obs j i \<longleftrightarrow>
         (\<forall>\<tau> \<tau>'. rlower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> rupper \<pi> i \<longrightarrow>
                 rlower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> rupper \<pi> j \<longrightarrow> mem (\<tau> - \<tau>') I)"
proof -
  have ats: "\<And>k. approximate_ts k obs = (rlower \<pi> k, rupper \<pi> k)"
    using refl unfolding robs_reflects_def by blast
  have q_alt: "tp_qualifies I obs j i \<longleftrightarrow>
     (left I = 0 \<or> rupper \<pi> j + enat (left I) \<le> enat (rlower \<pi> i))
     \<and> rupper \<pi> i \<le> enat (rlower \<pi> j) + right I"
    unfolding tp_qualifies_def ats by simp
  have nei: "enat (rlower \<pi> i) \<le> rupper \<pi> i" by (rule rlower_le_rupper)
  have nej: "enat (rlower \<pi> j) \<le> rupper \<pi> j" by (rule rlower_le_rupper)
  show ?thesis
  proof
    assume q: "tp_qualifies I obs j i"
    show "\<forall>\<tau> \<tau>'. rlower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> rupper \<pi> i \<longrightarrow>
                 rlower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> rupper \<pi> j \<longrightarrow> mem (\<tau> - \<tau>') I"
    proof (intro allI impI)
      fix \<tau> \<tau>' assume ti: "rlower \<pi> i \<le> \<tau>" and tiu: "enat \<tau> \<le> rupper \<pi> i"
        and tj: "rlower \<pi> j \<le> \<tau>'" and tju: "enat \<tau>' \<le> rupper \<pi> j"
      have R: "enat (\<tau> - \<tau>') \<le> right I"
      proof -
        have "enat \<tau> \<le> enat (rlower \<pi> j) + right I" using tiu q q_alt by auto
        hence "enat (\<tau> - rlower \<pi> j) \<le> right I" by (cases "right I") auto
        moreover have "\<tau> - \<tau>' \<le> \<tau> - rlower \<pi> j" using tj by (simp add: diff_le_mono2)
        ultimately show ?thesis by (meson enat_ord_simps(1) order_trans)
      qed
      have L: "left I \<le> \<tau> - \<tau>'"
      proof (cases "left I = 0")
        case True thus ?thesis by simp
      next
        case False
        hence "rupper \<pi> j + enat (left I) \<le> enat (rlower \<pi> i)" using q q_alt by auto
        then obtain u where uj: "rupper \<pi> j = enat u" and ul: "u + left I \<le> rlower \<pi> i"
          by (cases "rupper \<pi> j") auto
        have "\<tau>' \<le> u" using tju uj by simp
        thus ?thesis using ul ti by simp
      qed
      show "mem (\<tau> - \<tau>') I" using L R by simp
    qed
  next
    assume W: "\<forall>\<tau> \<tau>'. rlower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> rupper \<pi> i \<longrightarrow>
                 rlower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> rupper \<pi> j \<longrightarrow> mem (\<tau> - \<tau>') I"
    have R: "rupper \<pi> i \<le> enat (rlower \<pi> j) + right I"
    proof (rule ccontr)
      assume nr: "\<not> rupper \<pi> i \<le> enat (rlower \<pi> j) + right I"
      then obtain r where rI: "right I = enat r" by (cases "right I") auto
      have "\<exists>\<tau>. rlower \<pi> i \<le> \<tau> \<and> enat \<tau> \<le> rupper \<pi> i \<and> rlower \<pi> j + r < \<tau>"
      proof (cases "rupper \<pi> i")
        case (enat u)
        have "rlower \<pi> j + r < u" using nr rI enat by simp
        moreover have "rlower \<pi> i \<le> u" using nei enat by simp
        ultimately show ?thesis using enat by (intro exI[of _ u]) simp
      next
        case infinity
        show ?thesis
          by (intro exI[of _ "max (rlower \<pi> i) (rlower \<pi> j + r + 1)"]) (simp add: infinity)
      qed
      then obtain \<tau> where t1: "rlower \<pi> i \<le> \<tau>" and t2: "enat \<tau> \<le> rupper \<pi> i"
        and t3: "rlower \<pi> j + r < \<tau>" by blast
      have "mem (\<tau> - rlower \<pi> j) I" using W[rule_format, OF t1 t2 order_refl nej] .
      hence "\<tau> - rlower \<pi> j \<le> r" using rI by simp
      thus False using t3 by simp
    qed
    have L: "left I = 0 \<or> rupper \<pi> j + enat (left I) \<le> enat (rlower \<pi> i)"
    proof (cases "left I = 0")
      case True thus ?thesis by simp
    next
      case False
      have "rupper \<pi> j + enat (left I) \<le> enat (rlower \<pi> i)"
      proof (cases "rupper \<pi> j")
        case infinity
        let ?t = "max (rlower \<pi> j) (rlower \<pi> i)"
        have "mem (rlower \<pi> i - ?t) I"
          using W[rule_format, OF order_refl nei, of ?t] by (simp add: infinity)
        hence "left I \<le> rlower \<pi> i - ?t" by simp
        hence "left I = 0" by simp
        thus ?thesis using False by simp
      next
        case (enat u)
        have lju: "rlower \<pi> j \<le> u" using nej enat by simp
        have "mem (rlower \<pi> i - u) I"
          using W[rule_format, OF order_refl nei lju] enat by simp
        hence "left I \<le> rlower \<pi> i - u" by simp
        hence "u + left I \<le> rlower \<pi> i" using False by simp
        thus ?thesis using enat by simp
      qed
      thus ?thesis by simp
    qed
    show "tp_qualifies I obs j i" using L R q_alt by simp
  qed
qed

lemma tp_qualifies_not_ofail:
  assumes refl: "robs_reflects \<pi> obs" and q: "tp_qualifies I obs j i"
  shows "\<not> ofail I obs i j"
proof
  assume f: "ofail I obs i j"
  have qi: "\<forall>\<tau> \<tau>'. rlower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> rupper \<pi> i \<longrightarrow>
      rlower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> rupper \<pi> j \<longrightarrow> mem (\<tau> - \<tau>') I"
    using q unfolding tp_qualifies_window_rt[OF refl] .
  have m: "mem (rlower \<pi> i - rlower \<pi> j) I"
    using qi rlower_le_rupper by blast
  have fi: "all_gaps \<pi> i j (\<lambda>d. \<not> mem d I)" using f by (simp add: ofail_rt[OF refl])
  then show False
    unfolding all_gaps_def
  proof (elim disjE conjE)
    assume "i = j" "\<not> mem 0 I"
    then show False using m by simp
  next
    assume "\<forall>\<tau> \<tau>'. rlower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> rupper \<pi> i \<longrightarrow>
        rlower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> rupper \<pi> j \<longrightarrow> \<not> mem (\<tau> - \<tau>') I"
    then show False using m rlower_le_rupper by blast
  qed
qed

lemma tp_qualifies_TS_not_ofail:
  assumes refl: "robs_reflects \<pi> obs" and wfobs: "wf_obs_seq obs"
      and ext: "extend_rt (rpin.TS i0 t) \<pi> = Some \<pi>'"
      and q': "tp_qualifies I (insert_into_obsseq i0 t obs) j k"
  shows "\<not> ofail I obs k j"
proof
  assume f: "ofail I obs k j"
  have refl': "robs_reflects \<pi>' (insert_into_obsseq i0 t obs)"
    by (rule robs_reflects_TS[OF refl wfobs ext])
  have e: "rextends \<pi>' \<pi>" by (rule extend_rt_rextends[OF ext])
  have fi: "all_gaps \<pi> k j (\<lambda>d. \<not> mem d I)" using f by (simp add: ofail_rt[OF refl])
  have fi': "all_gaps \<pi>' k j (\<lambda>d. \<not> mem d I)" by (rule all_gaps_rextends[OF e fi])
  have "\<not> ofail I (insert_into_obsseq i0 t obs) k j"
    by (rule tp_qualifies_not_ofail[OF refl' q'])
  then show False using fi' by (simp add: ofail_rt[OF refl'])
qed

lemma tp_qualifies_not_oufail:
  assumes refl: "robs_reflects \<pi> obs" and q: "tp_qualifies I obs i j"
  shows "\<not> oufail I obs i j"
proof
  assume f: "oufail I obs i j"
  have qi: "\<forall>\<tau> \<tau>'. rlower \<pi> j \<le> \<tau> \<longrightarrow> enat \<tau> \<le> rupper \<pi> j \<longrightarrow>
      rlower \<pi> i \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> rupper \<pi> i \<longrightarrow> mem (\<tau> - \<tau>') I"
    using q unfolding tp_qualifies_window_rt[OF refl] .
  have m: "mem (rlower \<pi> j - rlower \<pi> i) I"
    using qi rlower_le_rupper by blast
  have fi: "all_gaps \<pi> j i (\<lambda>d. \<not> mem d I)" using f by (simp add: oufail_rt[OF refl])
  then show False
    unfolding all_gaps_def
  proof (elim disjE conjE)
    assume "j = i" "\<not> mem 0 I"
    then show False using m by simp
  next
    assume "\<forall>t t'. rlower \<pi> j \<le> t \<longrightarrow> enat t \<le> rupper \<pi> j \<longrightarrow>
        rlower \<pi> i \<le> t' \<longrightarrow> enat t' \<le> rupper \<pi> i \<longrightarrow> \<not> mem (t - t') I"
    then show False using m rlower_le_rupper by blast
  qed
qed

lemma tp_qualifies_TS_not_oufail:
  assumes refl: "robs_reflects \<pi> obs" and wfobs: "wf_obs_seq obs"
      and ext: "extend_rt (rpin.TS i0 t) \<pi> = Some \<pi>'"
      and q': "tp_qualifies I (insert_into_obsseq i0 t obs) i j"
  shows "\<not> oufail I obs i j"
proof
  assume f: "oufail I obs i j"
  have refl': "robs_reflects \<pi>' (insert_into_obsseq i0 t obs)"
    by (rule robs_reflects_TS[OF refl wfobs ext])
  have e: "rextends \<pi>' \<pi>" by (rule extend_rt_rextends[OF ext])
  have fi: "all_gaps \<pi> j i (\<lambda>d. \<not> mem d I)" using f by (simp add: oufail_rt[OF refl])
  have fi': "all_gaps \<pi>' j i (\<lambda>d. \<not> mem d I)" by (rule all_gaps_rextends[OF e fi])
  have "\<not> oufail I (insert_into_obsseq i0 t obs) i j"
    by (rule tp_qualifies_not_oufail[OF refl' q'])
  then show False using fi' by (simp add: oufail_rt[OF refl'])
qed

lemma special_certain_rt_Past:
  assumes refl: "robs_reflects \<pi> obs"
  shows "special_certain Temporal.Past I obs j = prev_qual I (r\<tau> \<pi>) (Suc j)"
  unfolding special_certain_def prev_qual_def
  using tp_qualifies_window_rt[OF refl, of I j "j + 1"]
  by (simp add: tlower_rt tupper_rt)

lemma special_certain_rt_Future:
  assumes refl: "robs_reflects \<pi> obs"
  shows "special_certain Temporal.Future I obs (Suc i) = next_qual I (r\<tau> \<pi>) i"
  unfolding special_certain_def next_qual_def
  using tp_qualifies_window_rt[OF refl, of I i "Suc i"]
  by (simp add: tlower_rt tupper_rt) blast

subsection \<open>Shared operator-side utilities\<close>

lemma val_set_append:
  "{(w, j). routput.Val j w \<in> set (a @ b)}
     = {(w, j). routput.Val j w \<in> set a} \<union> {(w, j). routput.Val j w \<in> set b}"
  by auto

definition obs_known :: "obs_seq \<Rightarrow> tp \<Rightarrow> bool" where
  "obs_known obs i \<longleftrightarrow> (\<exists>t. find (inside_tp i) obs = Some (Literal i t))"

lemma obs_known_rt:
  assumes refl: "robs_reflects \<pi> obs"
  shows "obs_known obs i \<longleftrightarrow> r\<tau> \<pi> i \<noteq> None"
proof
  assume "obs_known obs i"
  then obtain t where "find (inside_tp i) obs = Some (Literal i t)"
    unfolding obs_known_def by blast
  then have "r\<tau> \<pi> i = Some t" using refl unfolding robs_reflects_def by blast
  then show "r\<tau> \<pi> i \<noteq> None" by simp
next
  assume "r\<tau> \<pi> i \<noteq> None"
  then obtain t where "r\<tau> \<pi> i = Some t" by blast
  then have "find (inside_tp i) obs = Some (Literal i t)"
    using refl unfolding robs_reflects_def by blast
  then show "obs_known obs i" unfolding obs_known_def by blast
qed

lemma obs_known_exact:
  assumes "obs_known obs k"
  shows "snd (approximate_ts k obs) = enat (fst (approximate_ts k obs))"
proof -
  from assms obtain t where "find (inside_tp k) obs = Some (Literal k t)"
    unfolding obs_known_def by blast
  then show ?thesis by (simp add: approximate_ts_def del: inside_tp.simps)
qed

lemma extend_rt_TS_r\<tau>_le:
  assumes ext: "extend_rt (rpin.TS i t) \<pi> = Some \<pi>'"
  shows "r\<tau> \<pi> \<subseteq>\<^sub>m r\<tau> \<pi>'"
proof -
  have tn: "r\<tau> \<pi> i = None" using extend_rt_Some_valid[OF ext] by simp
  show ?thesis
    unfolding extend_rt_TS_r\<tau>_upd[OF ext] map_le_def using tn by (auto simp: dom_def)
qed

lemma tp_qualifies_TS_mono:
  assumes refl: "robs_reflects \<pi> obs" and wfobs: "wf_obs_seq obs"
      and ext: "extend_rt (rpin.TS i t) \<pi> = Some \<pi>'"
      and q: "tp_qualifies I obs j k"
  shows "tp_qualifies I (insert_into_obsseq i t obs) j k"
proof -
  have nl: "\<And>u. obs ! (find_index_obs i compare_tp obs) \<noteq> Literal i u"
    and lo: "fst (to_ts_range (obs ! (find_index_obs i compare_tp obs))) \<le> t"
    and hi: "enat t \<le> snd (to_ts_range (obs ! (find_index_obs i compare_tp obs)))"
    using robs_reflects_TS_conditions[OF refl wfobs ext] by blast+
  show ?thesis by (rule approximation_obs_mono[OF wfobs nl lo hi q])
qed

lemma tp_qualifies_TS_det:
  assumes refl: "robs_reflects \<pi> obs" and wfobs: "wf_obs_seq obs"
      and ext: "extend_rt (rpin.TS i t) \<pi> = Some \<pi>'"
      and kj: "obs_known obs j" and kk: "obs_known obs k"
  shows "tp_qualifies I (insert_into_obsseq i t obs) j k = tp_qualifies I obs j k"
proof -
  have nl: "\<And>u. obs ! (find_index_obs i compare_tp obs) \<noteq> Literal i u"
    and lo: "fst (to_ts_range (obs ! (find_index_obs i compare_tp obs))) \<le> t"
    and hi: "enat t \<le> snd (to_ts_range (obs ! (find_index_obs i compare_tp obs)))"
    using robs_reflects_TS_conditions[OF refl wfobs ext] by blast+
  have e1: "approximate_ts j (insert_into_obsseq i t obs) = approximate_ts j obs"
    by (rule approximate_ts_insert_exact[OF wfobs nl lo hi obs_known_exact[OF kj]])
  have e2: "approximate_ts k (insert_into_obsseq i t obs) = approximate_ts k obs"
    by (rule approximate_ts_insert_exact[OF wfobs nl lo hi obs_known_exact[OF kk]])
  show ?thesis unfolding tp_qualifies_def using e1 e2 by simp
qed

end
