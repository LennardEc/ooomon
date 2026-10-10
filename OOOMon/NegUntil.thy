(*  NegUntil on the range wire.

    The operator is Until over the absent set of its alpha child (NegTemporal), and so is
    everything proved here: its records are Until records over absent (set_of (dn 1)) A, its
    liveness is until_LA / until_LB at that set, and its cover is until_cover.  Each event is cited
    from Until.thy at that set.  The one event Until does not have is the alpha child settling a
    time-point: it adds an absent point for every key at once, and each key's records take it as
    Until takes an arriving alpha verdict.  The file is NegSince.thy with the pairs read forward.
*)

theory NegUntil
  imports NegTemporal
begin

section \<open>The liveness at the absent set\<close>

text \<open>The holes of the absent set are the settled alpha verdicts, so settling a time-point the
  liveness is read before does not change them.\<close>

lemma until_live_absent_settle:
  assumes S1: "set_of (dn 1) \<subseteq> D"
  shows "until_LA I dn obs (absent D A) = until_LA I dn obs (absent (set_of (dn 1)) A)"
    and "until_LB I dn obs (absent D A) = until_LB I dn obs (absent (set_of (dn 1)) A)"
    and "until_OP I dn obs (absent D A) = until_OP I dn obs (absent (set_of (dn 1)) A)"
  unfolding until_LA_def until_LB_def until_OP_def holes_absent_sub[OF S1] holes_absent_sub[OF order_refl]
  by simp_all

text \<open>The operator's witness test and run list are the ones of Until at the absent set.\<close>

lemma op_LB_neg_until:
  assumes wf: "wf_neg_gc Temporal.Future LB LP (set_of (dn 1)) A B \<alpha> \<beta> proj I obs0 attrs back_index sats"
      and mono: "\<And>k. neg_LP Temporal.Future I dn obs k \<Longrightarrow> LP k"
  shows "op_LB_neg Temporal.Future I dn obs sats = until_LB I dn obs (absent (set_of (dn 1)) A)"
  by (intro ext) (simp add: op_LB_neg_eq[where dn=dn, OF wf mono] until_LB_def)

lemma neg_run_until:
  assumes P: "set P = {k. (a, k) \<in> A \<and> LP k}"
      and mono: "\<And>k. neg_LP Temporal.Future I dn obs k \<Longrightarrow> LP k"
      and S1: "set_of (dn 1) \<subseteq> set_of t"
  shows "set (neg_run Temporal.Future I dn obs P t)
       = {k. (a, k) \<in> absent (set_of t) A \<and> until_LA I dn obs (absent (set_of t) A) a k}"
  using neg_run_set[where dn=dn, OF P mono S1] unfolding until_LA_def .

section \<open>What settling an alpha time-point opens\<close>

text \<open>A run along the absent set that only exists once \<open>c\<close> is settled passes \<open>c\<close>, which
  the liveness still reads as unsettled, so its pair is open.\<close>

lemma until_open_settle:
  assumes nc: "c \<notin> set_of (dn 1)"
      and mj: "m \<le> j" and nf: "\<not> tp_fails I obs m j"
      and run': "\<forall>k\<in>{m..<j}. (a, k) \<in> absent (insert c (set_of (dn 1))) A"
      and nrun: "\<not> (\<forall>k\<in>{m..<j}. (a, k) \<in> absent (set_of (dn 1)) A)"
  shows "pair_open Temporal.Future I obs (set_of (dn 1)) (set_of (dn 2))
           (holes (set_of (dn 1)) (absent (insert c (set_of (dn 1))) A) a) j m"
proof -
  from nrun obtain k where kr: "k \<in> {m..<j}" and kn: "(a, k) \<notin> absent (set_of (dn 1)) A" by blast
  have kc: "k = c" using run' kr kn by auto
  show ?thesis by (rule until_pair_open[OF mj nf run']) (use kr kc nc in \<open>auto simp: covered_def\<close>)
qed

lemma until_settle_newlive:
  assumes nc: "c \<notin> set_of (dn 1)"
  shows "\<And>q tp. q \<le> tp \<Longrightarrow> \<not> tp_fails I obs q tp \<Longrightarrow>
           (\<forall>k\<in>{q..<tp}. (a, k) \<in> absent (insert c (set_of (dn 1))) A) \<Longrightarrow>
           \<not> (\<forall>k\<in>{q..<tp}. (a, k) \<in> absent (set_of (dn 1)) A) \<Longrightarrow>
           \<forall>k. q \<le> k \<and> k < tp \<longrightarrow> until_LA I dn obs (absent (insert c (set_of (dn 1))) A) a k"
  by (rule until_open_LA, rule until_open_settle[where dn=dn and c=c, OF nc]) assumption+

lemma until_settle_newwit:
  assumes nc: "c \<notin> set_of (dn 1)" and wfobs: "wf_obs_seq obs"
  shows "\<And>j m. (v, m, j) \<in> SEQ_fut proj (absent (insert c (set_of (dn 1))) A) B \<Longrightarrow> tp_qualifies I obs m j \<Longrightarrow>
           (v, m, j) \<notin> SEQ_fut proj (absent (set_of (dn 1)) A) B \<Longrightarrow>
           until_LB I dn obs (absent (insert c (set_of (dn 1))) A) (proj v) j"
proof -
  fix j m
  assume s': "(v, m, j) \<in> SEQ_fut proj (absent (insert c (set_of (dn 1))) A) B" and q: "tp_qualifies I obs m j"
    and ns: "(v, m, j) \<notin> SEQ_fut proj (absent (set_of (dn 1)) A) B"
  have mj: "m \<le> j" and run': "\<forall>k\<in>{m..<j}. (proj v, k) \<in> absent (insert c (set_of (dn 1))) A"
    and bj: "(v, j) \<in> B" using s' by (auto simp: SEQ_fut_def)
  have nrun: "\<not> (\<forall>k\<in>{m..<j}. (proj v, k) \<in> absent (set_of (dn 1)) A)" using ns mj bj by (auto simp: SEQ_fut_def)
  show "until_LB I dn obs (absent (insert c (set_of (dn 1))) A) (proj v) j"
    by (rule until_open_LB[OF until_open_settle[where dn=dn and c=c, OF nc mj tp_qualifies_not_fails[OF wfobs q] run' nrun]])
qed

lemma until_settle_dedup:
  assumes nc: "c \<notin> set_of (dn 1)" and wfobs: "wf_obs_seq obs"
  shows "\<And>j m a. (v, m, j) \<in> SEQ_fut proj (absent (set_of (dn 1)) A) B \<Longrightarrow> tp_qualifies I obs m j \<Longrightarrow>
           (v, m, a) \<in> SEQ_fut proj (absent (insert c (set_of (dn 1))) A) B \<Longrightarrow> tp_qualifies I obs m a \<Longrightarrow>
           (v, m, a) \<notin> SEQ_fut proj (absent (set_of (dn 1)) A) B \<Longrightarrow>
           until_LB I dn obs (absent (insert c (set_of (dn 1))) A) (proj v) j"
proof -
  fix j m a
  assume sj: "(v, m, j) \<in> SEQ_fut proj (absent (set_of (dn 1)) A) B" and qj: "tp_qualifies I obs m j"
    and sa: "(v, m, a) \<in> SEQ_fut proj (absent (insert c (set_of (dn 1))) A) B" and qa: "tp_qualifies I obs m a"
    and ns: "(v, m, a) \<notin> SEQ_fut proj (absent (set_of (dn 1)) A) B"
  have ma: "m \<le> a" and run': "\<forall>k\<in>{m..<a}. (proj v, k) \<in> absent (insert c (set_of (dn 1))) A"
    and ba: "(v, a) \<in> B" using sa by (auto simp: SEQ_fut_def)
  have nrun: "\<not> (\<forall>k\<in>{m..<a}. (proj v, k) \<in> absent (set_of (dn 1)) A)" using ns ma ba by (auto simp: SEQ_fut_def)
  have op: "pair_open Temporal.Future I obs (set_of (dn 1)) (set_of (dn 2))
      (holes (set_of (dn 1)) (absent (insert c (set_of (dn 1))) A) (proj v)) a m"
    by (rule until_open_settle[where dn=dn and c=c, OF nc ma tp_qualifies_not_fails[OF wfobs qa] run' nrun])
  have mj: "m \<le> j" using sj by (auto simp: SEQ_fut_def)
  show "until_LB I dn obs (absent (insert c (set_of (dn 1))) A) (proj v) j"
    by (rule until_dedup_LB[OF op mj tp_qualifies_not_fails[OF wfobs qj]])
qed

section \<open>A beta verdict\<close>

text \<open>A live beta verdict is inserted as by the positive operator, at the run list read off the
  key's breakers.  A key with no entry is first given an empty one, which changes neither the
  insertion nor the back index it ends with; then the event is Until's, through the view.\<close>

lemma neg_until_insert_beta:
  assumes wf: "wf_neg_gc Temporal.Future (until_LB I dn obs (absent (set_of (dn 1)) A)) (neg_LP Temporal.Future I dn obs)
                 (set_of (dn 1)) A B \<alpha> \<beta> proj I obs attrs back_index sats"
      and sm: "until_cover proj I dn obs (absent (set_of (dn 1)) A) sats"
      and nc2: "\<not> covered (dn 2) i"
      and live: "until_LB I dn obs (absent (set_of (dn 1)) A) (proj v) i"
      and wfobs: "wf_obs_seq obs"
  defines "ins \<equiv> insert_neg_beta Temporal.Future (proj v) v i I obs
                   (neg_run Temporal.Future I dn obs (neg_stored sats (proj v)) (dn 1)) sats"
  shows "wf_neg_gc Temporal.Future (until_LB I dn obs (absent (set_of (dn 1)) A)) (neg_LP Temporal.Future I dn obs)
           (set_of (dn 1)) A (insert (v, i) B) \<alpha> \<beta> proj I obs attrs (back_index_add_\<beta> (proj v) v back_index) (fst ins)"
    and "until_cover proj I dn obs (absent (set_of (dn 1)) A) (fst ins)"
    and "set (snd ins) = {m. (v, m, i) \<in> SEQ_fut proj (absent (set_of (dn 1)) A) (insert (v, i) B)
             \<and> tp_qualifies I obs m i
             \<and> \<not> (\<exists>j. (v, m, j) \<in> SEQ_fut proj (absent (set_of (dn 1)) A) B \<and> tp_qualifies I obs m j)}"
proof -
  let ?A = "absent (set_of (dn 1)) A"
  let ?LB = "until_LB I dn obs ?A"
  let ?LP = "neg_LP Temporal.Future I dn obs"
  let ?ak = "proj v"
  let ?ps = "neg_run Temporal.Future I dn obs (neg_stored sats ?ak) (dn 1)"
  obtain bi0 sats0 inner0 P0 where
        wf0: "wf_neg_gc Temporal.Future ?LB ?LP (set_of (dn 1)) A B \<alpha> \<beta> proj I obs attrs bi0 sats0"
    and sm0: "until_cover proj I dn obs ?A sats0"
    and s0: "sats0 ?ak = Some (inner0, P0)"
    and ps: "?ps = neg_run Temporal.Future I dn obs P0 (dn 1)"
    and bi: "back_index_add_\<beta> ?ak v bi0 = back_index_add_\<beta> ?ak v back_index"
    and ie: "ins = insert_neg_beta Temporal.Future ?ak v i I obs ?ps sats0"
  proof (cases "sats ?ak")
    case None
    have nk: "?ak \<notin> fst ` set back_index" by (rule wf_neg_gc_None[OF wf None])
    show thesis
    proof (rule that[of "back_index_add_\<alpha> ?ak back_index" "sats(?ak \<mapsto> (Map.empty, []))" Map.empty "[]"])
      show "wf_neg_gc Temporal.Future ?LB ?LP (set_of (dn 1)) A B \<alpha> \<beta> proj I obs attrs
              (back_index_add_\<alpha> ?ak back_index) (sats(?ak \<mapsto> (Map.empty, [])))"
        by (rule wf_neg_gc_add_key[OF wf None])
      show "until_cover proj I dn obs ?A (sats(?ak \<mapsto> (Map.empty, [])))"
        using sm unfolding until_cover_def sats_cover_fut_def by auto
      show "?ps = neg_run Temporal.Future I dn obs [] (dn 1)" using None by (simp add: neg_stored_def)
      show "back_index_add_\<beta> ?ak v (back_index_add_\<alpha> ?ak back_index) = back_index_add_\<beta> ?ak v back_index"
        by (rule back_index_add_\<beta>_fresh[OF nk])
      show "ins = insert_neg_beta Temporal.Future ?ak v i I obs ?ps (sats(?ak \<mapsto> (Map.empty, [])))"
        unfolding ins_def by (rule insert_neg_beta_fresh) (fact None)
    qed simp
  next
    case (Some x)
    obtain inner P where sa: "sats ?ak = Some (inner, P)" using Some by (cases x) auto
    show thesis
      by (rule that[OF wf sm sa]) (simp_all add: neg_stored_def sa ins_def)
  qed
  let ?LAv = "\<lambda>a k. sats0 a \<noteq> None \<and> live_pt Temporal.Future I obs (set_of (dn 1)) (set_of (dn 2)) (holes (set_of (dn 1)) ?A a) k"
  have V: "wf_temporal_gc Temporal.Future ?LB ?LAv ?A B \<alpha> \<beta> proj I obs attrs bi0 (neg_view Temporal.Future I dn obs (dn 1) sats0)"
    by (rule wf_neg_gc_view[where dn=dn, OF wf0 _ order_refl])
  have reach: "\<forall>k. q \<le> k \<and> k < i \<longrightarrow> ?LAv ?ak k"
    if "q \<le> i" "tp_qualifies I obs q i" "\<forall>k. q \<le> k \<and> k < i \<longrightarrow> (?ak, k) \<in> ?A" for q
    using until_beta_reach[where dn=dn and I=I and obs=obs and A="?A" and proj=proj and v=v, OF nc2 wfobs that] s0
    unfolding until_LA_def by simp
  have opl: "\<forall>k. q \<le> k \<and> k < j \<longrightarrow> ?LAv ?ak k" if "until_OP I dn obs ?A ?ak j q" for j q
    using until_OP_LA[OF that] s0 unfolding until_LA_def by simp
  have dedup: "until_LB I dn obs ?A ?ak j"
    if "(v, m, j) \<in> SEQ_fut proj ?A B" "tp_qualifies I obs m j"
       "(v, m, i) \<in> SEQ_fut proj ?A (insert (v, i) B)" "tp_qualifies I obs m i" for j m
    by (rule until_beta_dedup[where dn=dn and I=I and obs=obs and A="?A" and B=B and proj=proj and v=v, OF nc2 wfobs that])
  have ib: "insert_beta Temporal.Future ?ak v i I obs (neg_view Temporal.Future I dn obs (dn 1) sats0)
          = (neg_view Temporal.Future I dn obs (dn 1) (fst ins), snd ins)"
    unfolding ie ps by (rule insert_beta_neg_view) (fact s0)
  have wfv: "wf_temporal_gc Temporal.Future ?LB ?LAv ?A (insert (v, i) B) \<alpha> \<beta> proj I obs attrs
      (back_index_add_\<beta> ?ak v back_index) (neg_view Temporal.Future I dn obs (dn 1) (fst ins))"
    using wf_temporal_gc_Future_insert_beta[OF V live wfobs reach] unfolding ib bi by simp
  have same: "map_option snd (fst ins a) = map_option snd (sats0 a)" for a
    unfolding ie using s0 by (simp add: insert_neg_beta_def Let_def case_prod_beta)
  show "wf_neg_gc Temporal.Future ?LB ?LP (set_of (dn 1)) A (insert (v, i) B) \<alpha> \<beta> proj I obs attrs
          (back_index_add_\<beta> ?ak v back_index) (fst ins)"
    by (rule wf_neg_gc_of_view[OF wfv wf_neg_gc_P[OF wf0 same]])
  have smv: "sats_cover_fut proj ?A I obs (until_OP I dn obs ?A) (neg_view Temporal.Future I dn obs (dn 1) sats0)"
    using sm0 unfolding until_cover_def sats_cover_fut_neg_view .
  have "sats_cover_fut proj ?A I obs (until_OP I dn obs ?A) (neg_view Temporal.Future I dn obs (dn 1) (fst ins))"
    using insert_beta_cover_fut[OF V smv wfobs opl reach] unfolding ib by simp
  thus "until_cover proj I dn obs ?A (fst ins)" unfolding until_cover_def sats_cover_fut_neg_view .
  show "set (snd ins) = {m. (v, m, i) \<in> SEQ_fut proj ?A (insert (v, i) B)
             \<and> tp_qualifies I obs m i \<and> \<not> (\<exists>j. (v, m, j) \<in> SEQ_fut proj ?A B \<and> tp_qualifies I obs m j)}"
    using insert_beta_out_gc_fut[OF V wfobs reach dedup] unfolding ib by simp
qed

text \<open>A beta verdict that is not live is dropped; no record is missing for it.\<close>

lemma neg_until_dead_beta:
  assumes wf: "wf_neg_gc Temporal.Future (until_LB I dn obs (absent (set_of (dn 1)) A)) (neg_LP Temporal.Future I dn obs)
                 (set_of (dn 1)) A B \<alpha> \<beta> proj I obs attrs back_index sats"
      and nc2: "\<not> covered (dn 2) i"
      and dead: "\<not> until_LB I dn obs (absent (set_of (dn 1)) A) (proj v) i"
      and wfobs: "wf_obs_seq obs"
  shows "wf_neg_gc Temporal.Future (until_LB I dn obs (absent (set_of (dn 1)) A)) (neg_LP Temporal.Future I dn obs)
           (set_of (dn 1)) A (insert (v, i) B) \<alpha> \<beta> proj I obs attrs back_index sats"
proof -
  let ?A = "absent (set_of (dn 1)) A"
  let ?LAv = "\<lambda>a k. sats a \<noteq> None \<and> live_pt Temporal.Future I obs (set_of (dn 1)) (set_of (dn 2)) (holes (set_of (dn 1)) ?A a) k"
  have V: "wf_temporal_gc Temporal.Future (until_LB I dn obs ?A) ?LAv ?A B \<alpha> \<beta> proj I obs attrs back_index
      (neg_view Temporal.Future I dn obs (dn 1) sats)"
    by (rule wf_neg_gc_view[where dn=dn, OF wf _ order_refl])
  show ?thesis
    by (rule wf_neg_gc_of_view[OF until_dead_beta[OF V nc2 dead wfobs] wf_neg_gc_P[OF wf refl]])
qed

section \<open>A timestamp\<close>

text \<open>A timestamp moves the records as the positive operator's do and leaves the breakers alone,
  so it is Until's event through the view.\<close>

lemma neg_until_insert_time:
  assumes wf: "wf_neg_gc Temporal.Future (until_LB I dn obs (absent (set_of (dn 1)) A)) (neg_LP Temporal.Future I dn obs)
                 (set_of (dn 1)) A B \<alpha> \<beta> proj I obs attrs back_index sats"
      and sm: "until_cover proj I dn obs (absent (set_of (dn 1)) A) sats"
      and obs': "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo: "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi: "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and pin: "pinned_dn dn obs"
      and wfobs: "wf_obs_seq obs"
  defines "it \<equiv> insert_time Temporal.Future tp obs' I back_index sats"
  shows "wf_neg_gc Temporal.Future (until_LB I dn obs (absent (set_of (dn 1)) A)) (neg_LP Temporal.Future I dn obs)
           (set_of (dn 1)) A B \<alpha> \<beta> proj I obs' attrs back_index (fst it)"
    and "until_cover proj I dn obs' (absent (set_of (dn 1)) A) (fst it)"
    and "{(w, m). \<exists>is. (w, is) \<in> set (snd it) \<and> m \<in> set is}
       = UNTIL I obs' attrs (absent (set_of (dn 1)) A) B - UNTIL I obs attrs (absent (set_of (dn 1)) A) B"
proof -
  let ?A = "absent (set_of (dn 1)) A"
  let ?LAv = "\<lambda>a k. sats a \<noteq> None \<and> live_pt Temporal.Future I obs (set_of (dn 1)) (set_of (dn 2)) (holes (set_of (dn 1)) ?A a) k"
  let ?view = "neg_view Temporal.Future I dn obs (dn 1)"
  have nar: "\<And>p. fst (approximate_ts p obs) \<le> fst (approximate_ts p obs')
                  \<and> snd (approximate_ts p obs') \<le> snd (approximate_ts p obs)"
    unfolding obs' by (rule approximate_ts_insert_narrow[OF wfobs notlit tslo tshi])
  have wfobs': "wf_obs_seq obs'"
    unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  have V: "wf_temporal_gc Temporal.Future (until_LB I dn obs ?A) ?LAv ?A B \<alpha> \<beta> proj I obs attrs back_index (?view sats)"
    by (rule wf_neg_gc_view[where dn=dn, OF wf _ order_refl])
  have smv: "until_cover proj I dn obs ?A (?view sats)"
    using sm unfolding until_cover_def sats_cover_fut_neg_view .
  have keys: "sats a \<noteq> None" if "a \<in> fst ` set back_index" for a
    using wf_neg_gc_None[OF wf] that by blast
  have it1: "fst (insert_time Temporal.Future tp obs' I back_index (?view sats)) = ?view (fst it)"
    unfolding it_def by (rule insert_time_neg_view(1)[OF keys])
  have it2: "snd (insert_time Temporal.Future tp obs' I back_index (?view sats)) = snd it"
    unfolding it_def by (rule insert_time_neg_view(2)[OF keys])
  note afroz = until_ts_afroz[OF V smv pin wfobs' nar]
  note pts = until_ts_pts[OF smv V pin wfobs' nar]
  have same: "map_option snd (fst it a) = map_option snd (sats a)" for a
  proof (cases "a \<in> fst ` set back_index")
    case False thus ?thesis using wf_neg_gc_dom[OF wf, of a] unfolding it_def by (simp add: insert_time_dom)
  next
    case True
    obtain inner P where sa: "sats a = Some (inner, P)" using keys[OF True] by auto
    show ?thesis
      unfolding it_def insert_time_lookup[where mode=Temporal.Future and tp=tp and obs'=obs' and I=I and \<alpha>_key=a
        and sats_seqs=sats, OF sa True] using sa by simp
  qed
  have wfv: "wf_temporal_gc Temporal.Future (until_LB I dn obs ?A) ?LAv ?A B \<alpha> \<beta> proj I obs' attrs back_index (?view (fst it))"
    using wf_temporal_gc_Future_insert_time[OF V obs' notlit tslo tshi afroz pts wfobs] unfolding it1 .
  show "wf_neg_gc Temporal.Future (until_LB I dn obs ?A) (neg_LP Temporal.Future I dn obs)
          (set_of (dn 1)) A B \<alpha> \<beta> proj I obs' attrs back_index (fst it)"
    by (rule wf_neg_gc_of_view[OF wfv wf_neg_gc_P[OF wf same]])
  have anti: "\<And>a j q. until_OP I dn obs' ?A a j q \<Longrightarrow> until_OP I dn obs ?A a j q"
    by (rule until_OP_mono[OF nar order_refl order_refl])
  have "sats_cover_fut proj ?A I obs' (until_OP I dn obs' ?A) (?view (fst it))"
    using insert_time_cover_fut[OF V smv[unfolded until_cover_def] wfobs obs' notlit tslo tshi anti pts] unfolding it1 .
  thus "until_cover proj I dn obs' ?A (fst it)" unfolding until_cover_def sats_cover_fut_neg_view .
  note newts = until_ts_newts[where dn=dn and I=I and A="?A" and B=B and proj=proj, OF pin wfobs' nar]
  note dedup = until_ts_dedup[where dn=dn and I=I and A="?A" and B=B and proj=proj, OF pin wfobs' wfobs nar]
  show "{(w, m). \<exists>is. (w, is) \<in> set (snd it) \<and> m \<in> set is}
      = UNTIL I obs' attrs ?A B - UNTIL I obs attrs ?A B"
    using insert_time_out_gc_fut[OF V obs' notlit tslo tshi afroz pts newts dedup wfobs] unfolding it2 .
qed

section \<open>A settled alpha time-point\<close>

text \<open>Each record takes the new absent point as Until's records take an arriving alpha verdict,
  at the run list read off its key's breakers with the point included.  The witness liveness does not
  move: the holes are the settled alpha verdicts, and the point carries none.\<close>

lemma neg_until_settle_alpha:
  assumes wf: "wf_neg_gc Temporal.Future (until_LB I dn obs (absent (set_of (dn 1)) A)) (neg_LP Temporal.Future I dn obs)
                 (set_of (dn 1)) A B \<alpha> \<beta> proj I obs attrs back_index sats"
      and sm: "until_cover proj I dn obs (absent (set_of (dn 1)) A) sats"
      and nc: "c \<notin> set_of (dn 1)"
      and wfobs: "wf_obs_seq obs"
  defines "st \<equiv> neg_settle_alpha Temporal.Future I dn obs c back_index sats"
  shows "wf_neg_gc Temporal.Future (until_LB I dn obs (absent (insert c (set_of (dn 1))) A)) (neg_LP Temporal.Future I dn obs)
           (insert c (set_of (dn 1))) A B \<alpha> \<beta> proj I obs attrs back_index (fst st)"
    and "until_cover proj I dn obs (absent (insert c (set_of (dn 1))) A) (fst st)"
    and "{(w, m). \<exists>is. (w, is) \<in> set (snd st) \<and> m \<in> set is}
       = UNTIL I obs attrs (absent (insert c (set_of (dn 1))) A) B - UNTIL I obs attrs (absent (set_of (dn 1)) A) B"
proof -
  let ?A = "absent (set_of (dn 1)) A" and ?A' = "absent (insert c (set_of (dn 1))) A"
  let ?LB = "until_LB I dn obs ?A"
  let ?f = "\<lambda>(a :: 'a list) P s. update_alpha_sats Temporal.Future s
              (neg_run Temporal.Future I dn obs P (tps_insert c (dn 1))) obs I"
  have eqLB: "until_LB I dn obs ?A' = ?LB"
    by (rule until_live_absent_settle(2)) auto
  have sub: "?A \<subseteq> ?A'" unfolding absent_def by auto
  have recs: "fst st a = map_option (\<lambda>(inner, P). (\<lambda>b. map_option (\<lambda>s. fst (?f a P s)) (inner b), P)) (sats a)" for a
    unfolding st_def by (rule neg_settle_alpha_records[OF wf])
  have inv': "set (neg_run Temporal.Future I dn obs P (tps_insert c (dn 1)))
            = {k. (a, k) \<in> ?A' \<and> until_LA I dn obs ?A' a k}"
    if "sats a = Some (inner, P)" for a inner P
    using neg_run_until[where dn=dn and t="tps_insert c (dn 1)", OF _ _ tps_insert_mono]
      stored_alphas_neg(1)[OF wf, of a] that by simp
  have R: "a = proj b \<and> wf_Sats Temporal.Future (?LB a) proj I obs ?A B b s \<and> parked_nq_fut proj ?A I obs b s"
    if "sats a = Some (inner, P)" "inner b = Some s" for a inner P b s
    using wf_neg_gc_rec[OF wf that] sm that unfolding until_cover_def sats_cover_fut_def by blast
  note newlive = until_settle_newlive[where dn=dn and I=I and obs=obs and A=A, OF nc]
  have wfr: "wf_Sats Temporal.Future (?LB a) proj I obs ?A' B b (fst (?f a P s))"
    if "sats a = Some (inner, P)" "inner b = Some s" for a inner P b s
    using wf_Sats_Future_update_alpha_sats[OF wfobs conjunct1[OF conjunct2[OF R[OF that]]]
      conjunct2[OF conjunct2[OF R[OF that]]] _ distinct_neg_run sub newlive]
      inv'[OF that(1)] conjunct1[OF R[OF that]] by simp
  show "wf_neg_gc Temporal.Future (until_LB I dn obs ?A') (neg_LP Temporal.Future I dn obs)
          (insert c (set_of (dn 1))) A B \<alpha> \<beta> proj I obs attrs back_index (fst st)"
    unfolding eqLB
  proof (rule wf_neg_gc_map_records[OF wf recs])
    fix a inner P b s assume "sats a = Some (inner, P)" "inner b = Some s"
    thus "wf_Sats Temporal.Future (?LB a) proj I obs ?A' B b (fst (?f a P s))" by (rule wfr)
  qed simp
  have cvr: "sats_covered_fut proj ?A' (until_OP I dn obs ?A' a) b (fst (?f a P s))
           \<and> parked_nq_fut proj ?A' I obs b (fst (?f a P s))"
    if "sats a = Some (inner, P)" "inner b = Some s" for a inner P b s
    using update_alpha_sats_cover_fut[OF wfobs conjunct1[OF conjunct2[OF R[OF that]]]
      conjunct2[OF conjunct2[OF R[OF that]]] _ distinct_neg_run sub newlive until_OP_LA]
      inv'[OF that(1)] conjunct1[OF R[OF that]] by simp
  show "until_cover proj I dn obs ?A' (fst st)"
    unfolding until_cover_def sats_cover_fut_def recs using cvr by fastforce
  from wf[unfolded wf_neg_gc_def] have S3: "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)"
    and S5: "attrs 1 = fv_tra \<alpha>" and S6: "attrs 2 = fv_tra \<beta>" by blast+
  have pj: "perm_tuple (attrs 2) (attrs 1) = proj" using S3 S5 S6 by simp
  have until_seq: "\<And>A0 w m. ((w, m) \<in> UNTIL I obs attrs A0 B)
      = (\<exists>j. (w, m, j) \<in> SEQ_fut proj A0 B \<and> tp_qualifies I obs m j)"
    by (auto simp: UNTIL_def SEQ_fut_def pj)
  define Dv where "Dv = (\<lambda>w. {m. \<exists>j. (w, m, j) \<in> SEQ_fut proj ?A' B \<and> tp_qualifies I obs m j}
                           - {m. \<exists>j. (w, m, j) \<in> SEQ_fut proj ?A B \<and> tp_qualifies I obs m j})"
  note newwit = until_settle_newwit[where dn=dn and I=I and obs=obs and A=A and B=B and proj=proj, OF nc wfobs]
  note dedup = until_settle_dedup[where dn=dn and I=I and obs=obs and A=A and B=B and proj=proj, OF nc wfobs]
  have per: "set (snd (?f a P s)) = Dv b" if "sats a = Some (inner, P)" "inner b = Some s" for a inner P b s
  proof -
    have ab: "a = proj b" using R[OF that] by blast
    show ?thesis
      unfolding Dv_def
      by (rule update_alpha_out_gc_fut[OF wfobs conjunct1[OF conjunct2[OF R[OF that]]]
          conjunct2[OF conjunct2[OF R[OF that]]] _ distinct_neg_run sub newlive])
         (use inv'[OF that(1)] ab newwit[of b] dedup[of b] eqLB in auto)
  qed
  have cell: "\<exists>inner P s. sats (proj b) = Some (inner, P) \<and> inner b = Some s" if "m \<in> Dv b" for b m
  proof -
    from that obtain j where s': "(b, m, j) \<in> SEQ_fut proj ?A' B" and q: "tp_qualifies I obs m j"
      and ns: "(b, m, j) \<notin> SEQ_fut proj ?A B" unfolding Dv_def by blast
    have lj: "?LB (proj b) j" using newwit[OF s' q ns] eqLB by simp
    have bj: "(b, j) \<in> B" using s' by (auto simp: SEQ_fut_def)
    show ?thesis using wf[unfolded wf_neg_gc_def] bj lj by blast
  qed
  have "{(w, m). \<exists>is. (w, is) \<in> set (snd st) \<and> m \<in> set is} = {(w, m). m \<in> Dv w}"
    by (rule neg_records_out[OF wf _ per cell]) (simp add: st_def neg_settle_alpha_out[OF wf])
  also have "\<dots> = UNTIL I obs attrs ?A' B - UNTIL I obs attrs ?A B"
    unfolding Dv_def using until_seq by auto
  finally show "{(w, m). \<exists>is. (w, is) \<in> set (snd st) \<and> m \<in> set is}
      = UNTIL I obs attrs ?A' B - UNTIL I obs attrs ?A B" .
qed

section \<open>The operator\<close>

text \<open>The state is the positive operator's.  A key stores its live alpha verdicts instead of its
  live alpha points, and the run list of a beta verdict or of a settled alpha time-point is read off
  them (\<^const>\<open>neg_run\<close>).  An alpha verdict is stored if it is live and emits nothing: its
  time-point is not settled, so it is not absent.  A settled alpha time-point is absent for every key
  without a verdict there, and the records are extended over it before the claim is announced.\<close>

primcorec neg_until_op ::
  "(2 \<Rightarrow> tpset) \<Rightarrow> ('a list \<Rightarrow> 'a list) \<Rightarrow> \<I> \<Rightarrow> obs_seq \<Rightarrow> (2 \<Rightarrow> nat list) \<Rightarrow>
   ('a list \<times> 'a list list) list \<Rightarrow> 'a \<alpha>_\<beta>_mapping \<Rightarrow> 'a binary_op" where
  "neg_until_op dn proj I obs attrs back_index sats = Op (\<lambda>ev. case ev of
     Val k i v \<Rightarrow>
       (if k = 1
        then (if neg_LP Temporal.Future I dn obs i
              then (let bi = back_index_add_\<alpha> v back_index
                    in ([], neg_until_op dn proj I obs attrs bi (insert_neg_alpha v i obs I bi sats)))
              else ([], neg_until_op dn proj I obs attrs back_index sats))
        else (if op_LB_neg Temporal.Future I dn obs sats (proj v) i
              then (let ak = proj v;
                        bi = back_index_add_\<beta> ak v back_index;
                        (sats', out) = insert_neg_beta Temporal.Future ak v i I obs
                                         (neg_run Temporal.Future I dn obs (neg_stored sats ak) (dn 1)) sats
                    in (map (\<lambda>j. oVal j
                            (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) out,
                        neg_until_op dn proj I obs attrs bi sats'))
              else ([], neg_until_op dn proj I obs attrs back_index sats)))
   | TS i t \<Rightarrow>
       (let obs' = insert_into_obsseq i t obs;
            (sats', out) = insert_time Temporal.Future i obs' I back_index sats;
            (bi', sats'') = clean_up_temporal (op_LB_neg Temporal.Future I dn obs' sats')
                              (\<lambda>_. neg_LP Temporal.Future I dn obs') back_index sats'
        in (List.maps (\<lambda>(w, is). map (\<lambda>j. oVal j
                (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)) is) out
              @ settle (newly_until dn obs dn obs' I),
            neg_until_op dn proj I obs' attrs bi' sats''))
   | Stl k c \<Rightarrow>
       (let dn' = dn(k := tps_insert c (dn k));
            (sats', out) = (if k = 1 then neg_settle_alpha Temporal.Future I dn obs c back_index sats
                            else (sats, []));
            (bi', sats'') = clean_up_temporal (op_LB_neg Temporal.Future I dn' obs sats')
                              (\<lambda>_. neg_LP Temporal.Future I dn' obs) back_index sats'
        in (List.maps (\<lambda>(w, is). map (\<lambda>j. oVal j
                (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)) is) out
              @ settle (newly_until dn obs dn' obs I),
            neg_until_op dn' proj I obs attrs bi' sats'')))"

section \<open>Step equations\<close>

text \<open>Named so that later proofs never unfold the \<open>primcorec\<close> body.  On both emitting
  branches the verdicts come before the claim: one event can release a verdict at a time-point and
  complete that time-point.\<close>

lemma neg_until_op_TS:
  "step (neg_until_op dn proj I obs attrs back_index sats) (TS i t) =
     (let obs' = insert_into_obsseq i t obs;
          (sats', out) = insert_time Temporal.Future i obs' I back_index sats;
          (bi', sats'') = clean_up_temporal (op_LB_neg Temporal.Future I dn obs' sats')
                            (\<lambda>_. neg_LP Temporal.Future I dn obs') back_index sats'
      in (List.maps (\<lambda>(w, is). map (\<lambda>j. oVal j
              (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)) is) out
            @ settle (newly_until dn obs dn obs' I),
          neg_until_op dn proj I obs' attrs bi' sats''))"
  by (simp add: Let_def split_beta)

lemma neg_until_op_Stl:
  "step (neg_until_op dn proj I obs attrs back_index sats) (Stl k c) =
     (let dn' = dn(k := tps_insert c (dn k));
          (sats', out) = (if k = 1 then neg_settle_alpha Temporal.Future I dn obs c back_index sats
                          else (sats, []));
          (bi', sats'') = clean_up_temporal (op_LB_neg Temporal.Future I dn' obs sats')
                            (\<lambda>_. neg_LP Temporal.Future I dn' obs) back_index sats'
      in (List.maps (\<lambda>(w, is). map (\<lambda>j. oVal j
              (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)) is) out
            @ settle (newly_until dn obs dn' obs I),
          neg_until_op dn' proj I obs attrs bi' sats''))"
  by (simp add: Let_def split_beta)

section \<open>The per-event step lemmas\<close>

text \<open>The operator's state moves as the four mapping-level lemmas above say, and what it emits is
  the growth of \<^const>\<open>UNTIL\<close> at the absent set.  An alpha verdict lands at an unsettled
  time-point, which is not absent, so it changes no verdict.\<close>

lemma neg_until_op_step_Val:
  assumes wf: "wf_neg_gc Temporal.Future (until_LB I dn obs (absent (set_of (dn 1)) A)) (neg_LP Temporal.Future I dn obs)
                 (set_of (dn 1)) A B \<alpha> \<beta> proj I obs attrs back_index sats"
      and sm: "until_cover proj I dn obs (absent (set_of (dn 1)) A) sats"
      and nc: "\<not> covered (dn k) i"
      and st: "step (neg_until_op dn proj I obs attrs back_index sats) (Val k i v) = (out, M)"
      and wfobs: "wf_obs_seq obs"
  defines "A' \<equiv> if k = 1 then insert (v, i) A else A"
      and "B' \<equiv> if k \<noteq> 1 then insert (v, i) B else B"
  shows "\<exists>bi' ss'. M = neg_until_op dn proj I obs attrs bi' ss' \<and>
     wf_neg_gc Temporal.Future (until_LB I dn obs (absent (set_of (dn 1)) A')) (neg_LP Temporal.Future I dn obs)
       (set_of (dn 1)) A' B' \<alpha> \<beta> proj I obs attrs bi' ss' \<and>
     until_cover proj I dn obs (absent (set_of (dn 1)) A') ss' \<and>
     set out = (\<lambda>(v, i). oVal i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) `
       (UNTIL I obs attrs (absent (set_of (dn 1)) A') B' - UNTIL I obs attrs (absent (set_of (dn 1)) A) B)"
proof -
  let ?A = "absent (set_of (dn 1)) A"
  let ?oV = "\<lambda>(v, i). oVal i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)"
  have ab: "absent (set_of (dn 1)) A' = ?A"
    using nc unfolding A'_def covered_def by (auto intro: absent_insert_unsettled)
  from wf[unfolded wf_neg_gc_def] have S3: "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)"
    and S5: "attrs 1 = fv_tra \<alpha>" and S6: "attrs 2 = fv_tra \<beta>" by blast+
  have pj: "perm_tuple (attrs 2) (attrs 1) = proj" using S3 S5 S6 by simp
  have until_seq: "\<And>B0 w m. ((w, m) \<in> UNTIL I obs attrs ?A B0)
      = (\<exists>j. (w, m, j) \<in> SEQ_fut proj ?A B0 \<and> tp_qualifies I obs m j)"
    by (auto simp: UNTIL_def SEQ_fut_def pj)
  have main: "\<exists>bi' ss'. M = neg_until_op dn proj I obs attrs bi' ss' \<and>
     wf_neg_gc Temporal.Future (until_LB I dn obs ?A) (neg_LP Temporal.Future I dn obs)
       (set_of (dn 1)) A' B' \<alpha> \<beta> proj I obs attrs bi' ss' \<and>
     until_cover proj I dn obs ?A ss' \<and>
     set out = ?oV ` (UNTIL I obs attrs ?A B' - UNTIL I obs attrs ?A B)"
  proof (cases "k = 1")
    case k1: True
    have nc1: "i \<notin> set_of (dn 1)" using nc k1 unfolding covered_def by simp
    have AB: "A' = insert (v, i) A" "B' = B" unfolding A'_def B'_def using k1 by simp_all
    show ?thesis
    proof (cases "neg_LP Temporal.Future I dn obs i")
      case live: True
      let ?bi = "back_index_add_\<alpha> v back_index"
      have Mo: "M = neg_until_op dn proj I obs attrs ?bi (insert_neg_alpha v i obs I ?bi sats)" "out = []"
        using st k1 live by (simp_all add: Let_def)
      have "wf_neg_gc Temporal.Future (until_LB I dn obs ?A) (neg_LP Temporal.Future I dn obs)
          (set_of (dn 1)) (insert (v, i) A) B \<alpha> \<beta> proj I obs attrs ?bi (insert_neg_alpha v i obs I ?bi sats)"
        by (rule wf_neg_gc_insert_alpha_live[OF wf nc1 live])
      moreover have "until_cover proj I dn obs ?A (insert_neg_alpha v i obs I ?bi sats)"
        using sm unfolding until_cover_def by (rule sats_cover_fut_insert_neg_alpha)
      ultimately show ?thesis unfolding AB using Mo by auto
    next
      case dead: False
      have Mo: "M = neg_until_op dn proj I obs attrs back_index sats" "out = []"
        using st k1 dead by simp_all
      have "wf_neg_gc Temporal.Future (until_LB I dn obs ?A) (neg_LP Temporal.Future I dn obs)
          (set_of (dn 1)) (insert (v, i) A) B \<alpha> \<beta> proj I obs attrs back_index sats"
        by (rule wf_neg_gc_insert_alpha_dead[OF wf nc1 dead])
      thus ?thesis unfolding AB using Mo sm by auto
    qed
  next
    case k1: False
    have k2: "k = 2" using k1 by (rule not1_2_eq_2)
    have nc2: "\<not> covered (dn 2) i" using nc k2 by simp
    have AB: "A' = A" "B' = insert (v, i) B" unfolding A'_def B'_def using k1 by simp_all
    have eqLB: "op_LB_neg Temporal.Future I dn obs sats = until_LB I dn obs ?A"
      by (rule op_LB_neg_until[where dn=dn, OF wf]) assumption
    show ?thesis
    proof (cases "until_LB I dn obs ?A (proj v) i")
      case live: True
      let ?ins = "insert_neg_beta Temporal.Future (proj v) v i I obs
                    (neg_run Temporal.Future I dn obs (neg_stored sats (proj v)) (dn 1)) sats"
      have Mo: "M = neg_until_op dn proj I obs attrs (back_index_add_\<beta> (proj v) v back_index) (fst ?ins)"
        "out = map (\<lambda>j. oVal j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) (snd ?ins)"
        using st k1 live eqLB by (simp_all add: Let_def case_prod_beta)
      note ib = neg_until_insert_beta[OF wf sm nc2 live wfobs]
      have sd: "UNTIL I obs attrs ?A (insert (v, i) B) - UNTIL I obs attrs ?A B
          = (\<lambda>m. (v, m)) ` {m. (v, m, i) \<in> SEQ_fut proj ?A (insert (v, i) B)
                  \<and> tp_qualifies I obs m i \<and> (v, m) \<notin> UNTIL I obs attrs ?A B}"
        by (rule until_delta_via_seq[OF pj])
      have eqD: "{m. (v, m, i) \<in> SEQ_fut proj ?A (insert (v, i) B) \<and> tp_qualifies I obs m i
                  \<and> \<not> (\<exists>j. (v, m, j) \<in> SEQ_fut proj ?A B \<and> tp_qualifies I obs m j)}
              = {m. (v, m, i) \<in> SEQ_fut proj ?A (insert (v, i) B) \<and> tp_qualifies I obs m i
                  \<and> (v, m) \<notin> UNTIL I obs attrs ?A B}"
        using until_seq by auto
      have "set out = ?oV ` (UNTIL I obs attrs ?A (insert (v, i) B) - UNTIL I obs attrs ?A B)"
        unfolding Mo(2) sd set_map ib(3) eqD by (simp add: image_image)
      thus ?thesis unfolding AB using Mo(1) ib(1,2) by blast
    next
      case dead: False
      have Mo: "M = neg_until_op dn proj I obs attrs back_index sats" "out = []"
        using st k1 dead eqLB by simp_all
      have empty: "UNTIL I obs attrs ?A (insert (v, i) B) - UNTIL I obs attrs ?A B = {}"
      proof (rule ccontr)
        assume "UNTIL I obs attrs ?A (insert (v, i) B) - UNTIL I obs attrs ?A B \<noteq> {}"
        then obtain w m where n1: "(w, m) \<in> UNTIL I obs attrs ?A (insert (v, i) B)"
          and n2: "(w, m) \<notin> UNTIL I obs attrs ?A B" by auto
        from n1 obtain j where s: "(w, m, j) \<in> SEQ_fut proj ?A (insert (v, i) B)" and q: "tp_qualifies I obs m j"
          using until_seq by blast
        have ns: "(w, m, j) \<notin> SEQ_fut proj ?A B" using n2 q until_seq by blast
        have mj: "m \<le> j" and run: "\<forall>k. m \<le> k \<and> k < j \<longrightarrow> (proj w, k) \<in> ?A" and bj: "(w, j) \<in> insert (v, i) B"
          using s by (auto simp: SEQ_fut_def)
        have wj: "w = v \<and> j = i" using ns mj run bj by (auto simp: SEQ_fut_def)
        have opn: "pair_open Temporal.Future I obs (set_of (dn 1)) (set_of (dn 2)) (holes (set_of (dn 1)) ?A (proj w)) j m"
          by (rule until_beta_open[where dn=dn]) (use nc2 wj mj tp_qualifies_not_fails[OF wfobs q] run in auto)
        have "until_LB I dn obs ?A (proj v) i" using until_open_LB[OF opn] wj by simp
        thus False using dead by simp
      qed
      show ?thesis unfolding AB using Mo empty neg_until_dead_beta[OF wf nc2 dead wfobs] sm by auto
    qed
  qed
  show ?thesis unfolding ab by (rule main)
qed

text \<open>A timestamp: Until's timestamp at the absent set, then the collector at the narrowed
  observations.\<close>

lemma neg_until_op_step_TS:
  assumes wf: "wf_neg_gc Temporal.Future (until_LB I dn obs (absent (set_of (dn 1)) A)) (neg_LP Temporal.Future I dn obs)
                 (set_of (dn 1)) A B \<alpha> \<beta> proj I obs attrs back_index sats"
      and sm: "until_cover proj I dn obs (absent (set_of (dn 1)) A) sats"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo: "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi: "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and pin: "pinned_dn dn obs"
      and st: "step (neg_until_op dn proj I obs attrs back_index sats) (TS tp ts) = (out, M)"
      and wfobs: "wf_obs_seq obs"
  defines "obs' \<equiv> insert_into_obsseq tp ts obs"
  shows "\<exists>bi' ss' vals. M = neg_until_op dn proj I obs' attrs bi' ss' \<and>
     wf_neg_gc Temporal.Future (until_LB I dn obs' (absent (set_of (dn 1)) A)) (neg_LP Temporal.Future I dn obs')
       (set_of (dn 1)) A B \<alpha> \<beta> proj I obs' attrs bi' ss' \<and>
     until_cover proj I dn obs' (absent (set_of (dn 1)) A) ss' \<and>
     out = vals @ settle (newly_until dn obs dn obs' I) \<and>
     set vals = (\<lambda>(v, i). oVal i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) `
       (UNTIL I obs' attrs (absent (set_of (dn 1)) A) B - UNTIL I obs attrs (absent (set_of (dn 1)) A) B)"
proof -
  let ?A = "absent (set_of (dn 1)) A"
  have nar: "\<And>p. fst (approximate_ts p obs) \<le> fst (approximate_ts p obs')
                  \<and> snd (approximate_ts p obs') \<le> snd (approximate_ts p obs)"
    unfolding obs'_def by (rule approximate_ts_insert_narrow[OF wfobs notlit tslo tshi])
  have wfobs': "wf_obs_seq obs'"
    unfolding obs'_def by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  note T = neg_until_insert_time[OF wf sm obs'_def[THEN meta_eq_to_obj_eq] notlit tslo tshi pin wfobs]
  obtain ss_t outp where it: "insert_time Temporal.Future tp obs' I back_index sats = (ss_t, outp)"
    by fastforce
  obtain bi' ss' where cu: "clean_up_temporal (op_LB_neg Temporal.Future I dn obs' ss_t)
      (\<lambda>_. neg_LP Temporal.Future I dn obs') back_index ss_t = (bi', ss')"
    by fastforce
  have Mo: "M = neg_until_op dn proj I obs' attrs bi' ss'"
    "out = List.maps (\<lambda>(v, is). map (\<lambda>i. oVal i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) outp
             @ settle (newly_until dn obs dn obs' I)"
    using st it cu unfolding neg_until_op_TS obs'_def[symmetric] by (simp_all add: Let_def case_prod_beta)
  have wft: "wf_neg_gc Temporal.Future (until_LB I dn obs ?A) (neg_LP Temporal.Future I dn obs)
      (set_of (dn 1)) A B \<alpha> \<beta> proj I obs' attrs back_index ss_t"
    using T(1) it by simp
  have monoP: "\<And>k. neg_LP Temporal.Future I dn obs' k \<Longrightarrow> neg_LP Temporal.Future I dn obs k"
    unfolding neg_LP_def by (rule live_pt_mono[OF nar order_refl order_refl order_refl])
  have monoB: "\<And>a j. until_LB I dn obs' ?A a j \<Longrightarrow> until_LB I dn obs ?A a j"
    by (rule until_live_mono(2)[OF nar order_refl order_refl])
  have eqB: "op_LB_neg Temporal.Future I dn obs' ss_t = until_LB I dn obs' ?A"
    by (rule op_LB_neg_until[where dn=dn and obs=obs', OF wft monoP])
  have cu': "(bi', ss') = clean_up_temporal (until_LB I dn obs' ?A) (\<lambda>_. neg_LP Temporal.Future I dn obs') back_index ss_t"
    using cu unfolding eqB by simp
  have "wf_neg_gc Temporal.Future (until_LB I dn obs' ?A) (neg_LP Temporal.Future I dn obs')
      (set_of (dn 1)) A B \<alpha> \<beta> proj I obs' attrs bi' ss'"
    by (rule clean_up_temporal_preserves_wf_neg_gc[OF wft cu' monoB monoP wfobs'])
  moreover have "until_cover proj I dn obs' ?A ss'"
  proof -
    have "sats_cover_fut proj ?A I obs' (until_OP I dn obs' ?A) ss_t"
      using T(2) it unfolding until_cover_def by simp
    thus ?thesis unfolding until_cover_def by (rule sats_cover_fut_clean[OF _ cu'[symmetric]])
  qed
  moreover have "set (List.maps (\<lambda>(v, is). map (\<lambda>i. oVal i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) outp)
      = (\<lambda>(v, i). oVal i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) `
        (UNTIL I obs' attrs ?A B - UNTIL I obs attrs ?A B)"
    unfolding maps_oVal_set using T(3) it by simp
  ultimately show ?thesis using Mo by blast
qed

text \<open>A claim: on the alpha channel, the settled time-point is absent for every key without a
  verdict there and the records are extended over it; on either channel the collector runs at the
  widened completed sets.\<close>

lemma neg_until_op_step_Stl:
  assumes wf: "wf_neg_gc Temporal.Future (until_LB I dn obs (absent (set_of (dn 1)) A)) (neg_LP Temporal.Future I dn obs)
                 (set_of (dn 1)) A B \<alpha> \<beta> proj I obs attrs back_index sats"
      and sm: "until_cover proj I dn obs (absent (set_of (dn 1)) A) sats"
      and nc: "c \<notin> set_of (dn k)"
      and st: "step (neg_until_op dn proj I obs attrs back_index sats) (Stl k c) = (out, M)"
      and wfobs: "wf_obs_seq obs"
  defines "dn' \<equiv> dn(k := tps_insert c (dn k))"
  shows "\<exists>bi' ss' vals. M = neg_until_op dn' proj I obs attrs bi' ss' \<and>
     wf_neg_gc Temporal.Future (until_LB I dn' obs (absent (set_of (dn' 1)) A)) (neg_LP Temporal.Future I dn' obs)
       (set_of (dn' 1)) A B \<alpha> \<beta> proj I obs attrs bi' ss' \<and>
     until_cover proj I dn' obs (absent (set_of (dn' 1)) A) ss' \<and>
     out = vals @ settle (newly_until dn obs dn' obs I) \<and>
     set vals = (\<lambda>(v, i). oVal i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) `
       (UNTIL I obs attrs (absent (set_of (dn' 1)) A) B - UNTIL I obs attrs (absent (set_of (dn 1)) A) B)"
proof -
  let ?A' = "absent (set_of (dn' 1)) A"
  have sub: "set_of (dn k') \<subseteq> set_of (dn' k')" for k' :: 2
    unfolding dn'_def by (cases "k' = k") auto
  have nar: "\<And>p. fst (approximate_ts p obs) \<le> fst (approximate_ts p obs)
                  \<and> snd (approximate_ts p obs) \<le> snd (approximate_ts p obs)" by simp
  obtain sats1 outs where s1: "(if k = 1 then neg_settle_alpha Temporal.Future I dn obs c back_index sats
                                else (sats, [])) = (sats1, outs)" by fastforce
  have W1: "wf_neg_gc Temporal.Future (until_LB I dn obs ?A') (neg_LP Temporal.Future I dn obs)
              (set_of (dn' 1)) A B \<alpha> \<beta> proj I obs attrs back_index sats1
          \<and> until_cover proj I dn obs ?A' sats1
          \<and> {(w, m). \<exists>is. (w, is) \<in> set outs \<and> m \<in> set is}
           = UNTIL I obs attrs ?A' B - UNTIL I obs attrs (absent (set_of (dn 1)) A) B"
  proof (cases "k = 1")
    case True
    have d1: "set_of (dn' 1) = insert c (set_of (dn 1))" unfolding dn'_def using True by simp
    have nc1: "c \<notin> set_of (dn 1)" using nc True by simp
    note S = neg_until_settle_alpha[OF wf sm nc1 wfobs]
    show ?thesis using S s1 True unfolding d1 by auto
  next
    case False
    have d1: "set_of (dn' 1) = set_of (dn 1)" unfolding dn'_def using False by simp
    show ?thesis using wf sm s1 False unfolding d1 by auto
  qed
  obtain bi' ss' where cu: "clean_up_temporal (op_LB_neg Temporal.Future I dn' obs sats1)
      (\<lambda>_. neg_LP Temporal.Future I dn' obs) back_index sats1 = (bi', ss')"
    by fastforce
  have Mo: "M = neg_until_op dn' proj I obs attrs bi' ss'"
    "out = List.maps (\<lambda>(v, is). map (\<lambda>i. oVal i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) outs
             @ settle (newly_until dn obs dn' obs I)"
    using st s1 cu unfolding neg_until_op_Stl dn'_def[symmetric] by (simp_all add: Let_def case_prod_beta)
  have monoP: "\<And>k. neg_LP Temporal.Future I dn' obs k \<Longrightarrow> neg_LP Temporal.Future I dn obs k"
    unfolding neg_LP_def by (rule live_pt_mono[OF nar sub sub order_refl])
  have monoB: "\<And>a j. until_LB I dn' obs ?A' a j \<Longrightarrow> until_LB I dn obs ?A' a j"
    by (rule until_live_mono(2)[OF nar sub sub])
  have eqB: "op_LB_neg Temporal.Future I dn' obs sats1 = until_LB I dn' obs ?A'"
    by (rule op_LB_neg_until[where dn=dn', OF conjunct1[OF W1] monoP])
  have cu': "(bi', ss') = clean_up_temporal (until_LB I dn' obs ?A') (\<lambda>_. neg_LP Temporal.Future I dn' obs) back_index sats1"
    using cu unfolding eqB by simp
  have "wf_neg_gc Temporal.Future (until_LB I dn' obs ?A') (neg_LP Temporal.Future I dn' obs)
      (set_of (dn' 1)) A B \<alpha> \<beta> proj I obs attrs bi' ss'"
    by (rule clean_up_temporal_preserves_wf_neg_gc[OF conjunct1[OF W1] cu' monoB monoP wfobs])
  moreover have "until_cover proj I dn' obs ?A' ss'"
    unfolding until_cover_def
    by (rule sats_cover_fut_clean[OF conjunct1[OF conjunct2[OF W1], unfolded until_cover_def] cu'[symmetric]])
       (rule until_OP_mono[OF nar sub sub])
  moreover have "set (List.maps (\<lambda>(v, is). map (\<lambda>i. oVal i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) outs)
      = (\<lambda>(v, i). oVal i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) `
        (UNTIL I obs attrs ?A' B - UNTIL I obs attrs (absent (set_of (dn 1)) A) B)"
    unfolding maps_oVal_set conjunct2[OF conjunct2[OF W1]] ..
  ultimately show ?thesis using Mo by blast
qed

section \<open>Freezing a completed time-point against a settled alpha time-point\<close>

text \<open>The positive operator emits no verdict on a claim; this one does, because settling an alpha
  time-point widens the absent set.  At a completed time-point every window point is settled on the
  alpha channel, and there the two absent sets agree.\<close>

lemma until_ok_frozen_alpha_agree:
  assumes wfobs: "wf_obs_seq obs"
      and ok:    "until_ok dn obs I m"
      and down:  "\<And>u l. covered (dn 1) l \<Longrightarrow> (u, l) \<in> A2 \<Longrightarrow> (u, l) \<in> A"
      and new:   "(w, m) \<in> UNTIL I obs attrs A2 B"
      and nold:  "(w, m) \<notin> UNTIL I obs attrs A B"
  shows False
proof -
  from new obtain j where mj: "m \<le> j" and jb: "(w, j) \<in> B"
    and win: "\<forall>l \<in> {m ..< j}. (perm_tuple (attrs 2) (attrs 1) w, l) \<in> A2"
    and q: "tp_qualifies I obs m j" unfolding UNTIL_def by auto
  have nf: "\<not> tp_fails I obs m j" by (rule tp_qualifies_not_fails[OF wfobs q])
  have covw: "\<forall>l \<in> {m ..< j}. covered (dn 1) l" using ok mj nf unfolding until_ok_def by blast
  have winA: "\<forall>l \<in> {m ..< j}. (perm_tuple (attrs 2) (attrs 1) w, l) \<in> A"
  proof (intro ballI)
    fix l assume l: "l \<in> {m ..< j}"
    have c: "covered (dn 1) l" using covw l by auto
    have m2: "(perm_tuple (attrs 2) (attrs 1) w, l) \<in> A2" using win l by blast
    show "(perm_tuple (attrs 2) (attrs 1) w, l) \<in> A" by (rule down[OF c m2])
  qed
  have "(w, m) \<in> UNTIL I obs attrs A B" unfolding UNTIL_def using mj jb winA q by blast
  thus False using nold by simp
qed

section \<open>The batch theorem\<close>

text \<open>The state invariant the batch threads: the operator's invariant and the cover, both at the
  absent set of the alpha child's completed set.\<close>

definition neg_until_inv where
  "neg_until_inv I dn obs A B \<alpha> \<beta> proj attrs back_index sats \<longleftrightarrow>
     wf_neg_gc Temporal.Future (until_LB I dn obs (absent (set_of (dn 1)) A)) (neg_LP Temporal.Future I dn obs)
       (set_of (dn 1)) A B \<alpha> \<beta> proj I obs attrs back_index sats \<and>
     until_cover proj I dn obs (absent (set_of (dn 1)) A) sats"

text \<open>The twin of \<open>until_op_steps\<close> (Until.thy) at the absent set.  The verdict set now moves
  with the alpha child's completed set too, so a claim on the alpha channel emits verdicts before
  its announcement, as a timestamp does.\<close>

lemma neg_until_op_steps:
  "neg_until_inv I dn obs A B \<alpha> \<beta> proj attrs back_index sats \<Longrightarrow>
   valid_inputs dn attrs is \<Longrightarrow>
   valid_ts obs is \<Longrightarrow>
   steps (neg_until_op dn proj I obs attrs back_index sats) is = (out, M) \<Longrightarrow>
   pinned_ins dn obs is \<Longrightarrow>
   wf_obs_seq obs \<Longrightarrow>
   announced out \<union> until_set dn obs I
     = until_set (final_dn dn is) (obs_after obs is) I \<and>
   valid_outputs (until_set dn obs I) (length (sane_union (attrs 1) (attrs 2))) out \<and>
   (\<exists>back_index' sats'.
      M = neg_until_op (final_dn dn is) proj I (obs_after obs is) attrs back_index' sats' \<and>
      neg_until_inv I (final_dn dn is) (obs_after obs is)
        (A \<union> {(v, i). Val 1 i v \<in> set is}) (B \<union> {(v, i). Val 2 i v \<in> set is})
        \<alpha> \<beta> proj attrs back_index' sats' \<and>
      {(v, i). oVal i v \<in> set out}
        = (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) `
          (RNEGUNTIL I (obs_after obs is) attrs (set_of (final_dn dn is 1))
             (A \<union> {(v, i). Val 1 i v \<in> set is}) (B \<union> {(v, i). Val 2 i v \<in> set is})
           - RNEGUNTIL I obs attrs (set_of (dn 1)) A B) \<and>
      RNEGUNTIL I obs attrs (set_of (dn 1)) A B
        \<subseteq> RNEGUNTIL I (obs_after obs is) attrs (set_of (final_dn dn is 1))
             (A \<union> {(v, i). Val 1 i v \<in> set is}) (B \<union> {(v, i). Val 2 i v \<in> set is}))"
proof (induct dn attrs "is" arbitrary: out M A B obs back_index sats rule: valid_inputs.induct)
  case (1 dn attrs)
  from "1.prems"(4) have o: "out = []" "M = neg_until_op dn proj I obs attrs back_index sats" by auto
  show ?case using o "1.prems"(1)
    by (auto intro!: exI[where x=back_index] exI[where x=sats])
next
  case (2 dn attrs k i v "is")
  let ?A' = "if k = 1 then insert (v, i) A else A"
  let ?B' = "if k \<noteq> 1 then insert (v, i) B else B"
  let ?P = "\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)"
  let ?R = "\<lambda>A0 B0. RNEGUNTIL I obs attrs (set_of (dn 1)) A0 B0"
  let ?R' = "RNEGUNTIL I (obs_after obs is) attrs (set_of (final_dn dn is 1))
               (?A' \<union> {(w, m). Val 1 m w \<in> set is}) (?B' \<union> {(w, m). Val 2 m w \<in> set is})"
  have wf2: "wf_neg_gc Temporal.Future (until_LB I dn obs (absent (set_of (dn 1)) A)) (neg_LP Temporal.Future I dn obs)
      (set_of (dn 1)) A B \<alpha> \<beta> proj I obs attrs back_index sats"
    and sm2: "until_cover proj I dn obs (absent (set_of (dn 1)) A) sats"
    using "2.prems"(1) unfolding neg_until_inv_def by blast+
  have wfobs2: "wf_obs_seq obs" by (rule "2.prems"(6))
  from "2.prems"(2) have nc: "\<not> covered (dn k) i" and vis: "valid_inputs dn attrs is" by auto
  obtain out_v M_v where sv: "step (neg_until_op dn proj I obs attrs back_index sats) (Val k i v) = (out_v, M_v)"
    by fastforce
  obtain bi' ss' where Mv: "M_v = neg_until_op dn proj I obs attrs bi' ss'"
    and inv': "neg_until_inv I dn obs ?A' ?B' \<alpha> \<beta> proj attrs bi' ss'"
    and outv: "set out_v = (\<lambda>(v, i). oVal i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) `
        (?R ?A' ?B' - ?R A B)"
    using neg_until_op_step_Val[OF wf2 sm2 nc sv wfobs2] unfolding neg_until_inv_def RNEGUNTIL_eq_UNTIL by blast
  obtain o_r M_r where sr: "steps (neg_until_op dn proj I obs attrs bi' ss') is = (o_r, M_r)" by fastforce
  have outM: "out = out_v @ o_r" "M = M_r"
    using "2.prems"(4) sv Mv sr unfolding steps_Cons by (auto simp: split_beta)
  have vts: "valid_ts obs is" using "2.prems"(3) by simp
  have pint: "pinned_ins dn obs is" using "2.prems"(5) by simp
  note IH = 2(1)[OF inv' vis vts sr pint wfobs2]
  from IH have ann_r: "announced o_r \<union> until_set dn obs I
      = until_set (final_dn dn is) (obs_after obs is) I" by blast
  from IH have leg_r: "valid_outputs (until_set dn obs I)
      (length (sane_union (attrs 1) (attrs 2))) o_r" by blast
  from IH obtain bi'' ss'' where Mr_eq: "M_r = neg_until_op (final_dn dn is) proj I (obs_after obs is) attrs bi'' ss''"
    and inv_i: "neg_until_inv I (final_dn dn is) (obs_after obs is)
        (?A' \<union> {(w, m). Val 1 m w \<in> set is}) (?B' \<union> {(w, m). Val 2 m w \<in> set is}) \<alpha> \<beta> proj attrs bi'' ss''"
    and val_i: "{(w, m). oVal m w \<in> set o_r} = ?P ` (?R' - ?R ?A' ?B')"
    and mono_i: "?R ?A' ?B' \<subseteq> ?R'"
    by blast
  have union\<alpha>: "A \<union> {(w, m). Val 1 m w \<in> set (Val k i v # is)} = ?A' \<union> {(w, m). Val 1 m w \<in> set is}"
    by (cases "k = 1") auto
  have union\<beta>: "B \<union> {(w, m). Val 2 m w \<in> set (Val k i v # is)} = ?B' \<union> {(w, m). Val 2 m w \<in> set is}"
    by (cases "k = 1") (auto dest!: not1_2_eq_2)
  have BsubA: "?R A B \<subseteq> ?R ?A' ?B'"
  proof (cases "k = 1")
    case True
    have "i \<notin> set_of (dn 1)" using nc True unfolding covered_def by simp
    thus ?thesis using True by (simp add: RNEGUNTIL_alpha_fresh_eq)
  next
    case False thus ?thesis by (simp add: RNEGUNTIL_mono_B subset_insertI)
  qed
  have valout_v: "{(w, m). oVal m w \<in> set out_v} = ?P ` (?R ?A' ?B' - ?R A B)"
    unfolding outv by (fastforce simp: image_iff split: prod.splits)
  have allv_v: "\<forall>x \<in> set out_v. \<exists>j w. x = oVal j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)"
    using outv by (auto simp: image_iff split: prod.splits)
  have telescope: "{(w, m). oVal m w \<in> set out} = ?P ` (?R' - ?R A B)"
  proof -
    have un: "(?R ?A' ?B' - ?R A B) \<union> (?R' - ?R ?A' ?B') = ?R' - ?R A B"
      using BsubA mono_i by blast
    have "{(w, m). oVal m w \<in> set out}
        = {(w, m). oVal m w \<in> set out_v} \<union> {(w, m). oVal m w \<in> set o_r}"
      unfolding outM(1) by auto
    also have "\<dots> = ?P ` ((?R ?A' ?B' - ?R A B) \<union> (?R' - ?R ?A' ?B'))"
      by (simp only: valout_v val_i image_Un)
    finally show ?thesis unfolding un .
  qed
  have dnfin: "final_dn dn (Val k i v # is) = final_dn dn is" by simp
  have obsaf: "obs_after obs (Val k i v # is) = obs_after obs is" by simp
  have annv: "announced out_v = {}" by (rule announced_oVal_shape[OF allv_v])
  have freshv: "j \<notin> until_set dn obs I" if oj: "oVal j u \<in> set out_v" for j u
  proof
    assume "j \<in> until_set dn obs I"
    hence ok: "until_ok dn obs I j" unfolding until_set_def by simp
    from oj outv obtain w where wD: "(w, j) \<in> ?R ?A' ?B' - ?R A B"
      by (auto simp: image_iff split: prod.splits)
    show False
    proof (cases "k = 1")
      case True
      have "i \<notin> set_of (dn 1)" using nc True unfolding covered_def by simp
      thus ?thesis using wD True by (simp add: RNEGUNTIL_alpha_fresh_eq)
    next
      case False
      hence k2: "k = 2" by (rule not1_2_eq_2)
      have nc2: "\<not> covered (dn 2) i" using nc k2 by simp
      have n1: "(w, j) \<in> UNTIL I obs attrs (absent (set_of (dn 1)) A) (insert (v, i) B)"
        using wD False by (simp add: RNEGUNTIL_eq_UNTIL)
      have n2: "(w, j) \<notin> UNTIL I obs attrs (absent (set_of (dn 1)) A) B"
        using wD False by (simp add: RNEGUNTIL_eq_UNTIL)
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
  have novs: "oStl c' \<notin> set out_v" for c' using allv_v by force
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
    show "\<exists>back_index' sats'.
       M = neg_until_op (final_dn dn is) proj I (obs_after obs is) attrs back_index' sats' \<and>
       neg_until_inv I (final_dn dn is) (obs_after obs is)
         (?A' \<union> {(w, m). Val 1 m w \<in> set is}) (?B' \<union> {(w, m). Val 2 m w \<in> set is}) \<alpha> \<beta> proj attrs back_index' sats' \<and>
       {(w, m). oVal m w \<in> set out} = ?P ` (?R' - ?R A B) \<and>
       ?R A B \<subseteq> ?R'"
    proof (intro exI[where x=bi''] exI[where x=ss''] conjI)
      show "M = neg_until_op (final_dn dn is) proj I (obs_after obs is) attrs bi'' ss''"
        unfolding outM(2) by (rule Mr_eq)
      show "neg_until_inv I (final_dn dn is) (obs_after obs is)
         (?A' \<union> {(w, m). Val 1 m w \<in> set is}) (?B' \<union> {(w, m). Val 2 m w \<in> set is}) \<alpha> \<beta> proj attrs bi'' ss''"
        by (rule inv_i)
      show "{(w, m). oVal m w \<in> set out} = ?P ` (?R' - ?R A B)" by (rule telescope)
      show "?R A B \<subseteq> ?R'" by (rule subset_trans[OF BsubA mono_i])
    qed
  qed
next
  case (3 dn attrs tp t "is")
  define obs' where "obs' = insert_into_obsseq tp t obs"
  let ?P = "\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)"
  let ?R' = "RNEGUNTIL I (obs_after obs' is) attrs (set_of (final_dn dn is 1))
               (A \<union> {(w, m). Val 1 m w \<in> set is}) (B \<union> {(w, m). Val 2 m w \<in> set is})"
  have wf3: "wf_neg_gc Temporal.Future (until_LB I dn obs (absent (set_of (dn 1)) A)) (neg_LP Temporal.Future I dn obs)
      (set_of (dn 1)) A B \<alpha> \<beta> proj I obs attrs back_index sats"
    and sm3: "until_cover proj I dn obs (absent (set_of (dn 1)) A) sats"
    using "3.prems"(1) unfolding neg_until_inv_def by blast+
  have wfobs: "wf_obs_seq obs" by (rule "3.prems"(6))
  from "3.prems"(2) have vis: "valid_inputs dn attrs is" by simp
  from "3.prems"(3) have notlit: "\<And>u. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp u"
    and tslo: "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> t"
    and tshi: "enat t \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
    and vts': "valid_ts obs' is" by (simp_all add: obs'_def)
  have pinh: "pinned_dn dn obs" and pint: "pinned_ins dn obs' is"
    using "3.prems"(5) by (simp_all add: obs'_def)
  obtain out_t M_t where sv: "step (neg_until_op dn proj I obs attrs back_index sats) (TS tp t) = (out_t, M_t)"
    by fastforce
  obtain bi_t ss_t vals_t where Mt: "M_t = neg_until_op dn proj I obs' attrs bi_t ss_t"
    and inv': "neg_until_inv I dn obs' A B \<alpha> \<beta> proj attrs bi_t ss_t"
    and outdec: "out_t = vals_t @ settle (newly_until dn obs dn obs' I)"
    and outt: "set vals_t = (\<lambda>(v, j). oVal j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) `
        (RNEGUNTIL I obs' attrs (set_of (dn 1)) A B - RNEGUNTIL I obs attrs (set_of (dn 1)) A B)"
    using neg_until_op_step_TS[OF wf3 sm3 notlit tslo tshi pinh sv wfobs, folded obs'_def]
    unfolding neg_until_inv_def RNEGUNTIL_eq_UNTIL by blast
  obtain o_r M_r where sr: "steps (neg_until_op dn proj I obs' attrs bi_t ss_t) is = (o_r, M_r)" by fastforce
  have outM: "out = out_t @ o_r" "M = M_r"
    using "3.prems"(4) sv Mt sr unfolding steps_Cons by (auto simp: split_beta obs'_def)
  have wfobs': "wf_obs_seq obs'"
    unfolding obs'_def by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  note IH = 3(1)[OF inv' vis vts' sr pint wfobs']
  from IH have ann_r: "announced o_r \<union> until_set dn obs' I
      = until_set (final_dn dn is) (obs_after obs' is) I" by blast
  from IH have leg_r: "valid_outputs (until_set dn obs' I)
      (length (sane_union (attrs 1) (attrs 2))) o_r" by blast
  from IH obtain bi'' ss'' where Mr_eq: "M_r = neg_until_op (final_dn dn is) proj I (obs_after obs' is) attrs bi'' ss''"
    and inv_i: "neg_until_inv I (final_dn dn is) (obs_after obs' is)
        (A \<union> {(w, m). Val 1 m w \<in> set is}) (B \<union> {(w, m). Val 2 m w \<in> set is}) \<alpha> \<beta> proj attrs bi'' ss''"
    and val_i: "{(w, m). oVal m w \<in> set o_r} = ?P ` (?R' - RNEGUNTIL I obs' attrs (set_of (dn 1)) A B)"
    and mono_i: "RNEGUNTIL I obs' attrs (set_of (dn 1)) A B \<subseteq> ?R'"
    by blast
  have BsubA: "RNEGUNTIL I obs attrs (set_of (dn 1)) A B \<subseteq> RNEGUNTIL I obs' attrs (set_of (dn 1)) A B"
    unfolding obs'_def RNEGUNTIL_eq_UNTIL by (rule UNTIL_obs_mono[OF wfobs notlit tslo tshi])
  have valset: "{(w, m). Val 1 m w \<in> set (TS tp t # is)} = {(w, m). Val 1 m w \<in> set is}"
               "{(w, m). Val 2 m w \<in> set (TS tp t # is)} = {(w, m). Val 2 m w \<in> set is}" by auto
  have obsafter: "obs_after obs (TS tp t # is) = obs_after obs' is" by (simp add: obs'_def)
  have dnfin: "final_dn dn (TS tp t # is) = final_dn dn is" by simp
  have oval_t: "{(w, m). oVal m w \<in> set out_t} = {(w, m). oVal m w \<in> set vals_t}"
    unfolding outdec using no_oVal_settle by auto
  have valout_t: "{(w, m). oVal m w \<in> set out_t}
      = ?P ` (RNEGUNTIL I obs' attrs (set_of (dn 1)) A B - RNEGUNTIL I obs attrs (set_of (dn 1)) A B)"
    unfolding oval_t outt by (fastforce simp: image_iff split: prod.splits)
  have allv_t: "\<forall>x \<in> set vals_t. \<exists>j w. x = oVal j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)"
    using outt by (auto simp: image_iff split: prod.splits)
  have telescope: "{(w, m). oVal m w \<in> set out} = ?P ` (?R' - RNEGUNTIL I obs attrs (set_of (dn 1)) A B)"
  proof -
    have un: "(RNEGUNTIL I obs' attrs (set_of (dn 1)) A B - RNEGUNTIL I obs attrs (set_of (dn 1)) A B)
            \<union> (?R' - RNEGUNTIL I obs' attrs (set_of (dn 1)) A B)
            = ?R' - RNEGUNTIL I obs attrs (set_of (dn 1)) A B"
      using BsubA mono_i by blast
    have "{(w, m). oVal m w \<in> set out}
        = {(w, m). oVal m w \<in> set out_t} \<union> {(w, m). oVal m w \<in> set o_r}"
      unfolding outM(1) by auto
    also have "\<dots> = ?P ` ((RNEGUNTIL I obs' attrs (set_of (dn 1)) A B - RNEGUNTIL I obs attrs (set_of (dn 1)) A B)
         \<union> (?R' - RNEGUNTIL I obs' attrs (set_of (dn 1)) A B))"
      by (simp only: valout_t val_i image_Un)
    finally show ?thesis unfolding un .
  qed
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
      wD: "(w, j) \<in> RNEGUNTIL I obs' attrs (set_of (dn 1)) A B - RNEGUNTIL I obs attrs (set_of (dn 1)) A B"
      by (auto simp: image_iff split: prod.splits)
    have n1: "(w, j) \<in> UNTIL I obs' attrs (absent (set_of (dn 1)) A) B" using wD by (simp add: RNEGUNTIL_eq_UNTIL)
    have n2: "(w, j) \<notin> UNTIL I obs attrs (absent (set_of (dn 1)) A) B" using wD by (simp add: RNEGUNTIL_eq_UNTIL)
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
    unfolding valset obsafter dnfin
  proof (intro conjI)
    show "announced out \<union> until_set dn obs I = until_set (final_dn dn is) (obs_after obs' is) I"
    proof -
      have "announced out \<union> until_set dn obs I
          = announced o_r \<union> (announced out_t \<union> until_set dn obs I)"
        unfolding outM(1) by auto
      also have "\<dots> = announced o_r \<union> until_set dn obs' I" unfolding step1 ..
      also have "\<dots> = until_set (final_dn dn is) (obs_after obs' is) I" by (rule ann_r)
      finally show ?thesis .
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
    show "\<exists>back_index' sats'.
       M = neg_until_op (final_dn dn is) proj I (obs_after obs' is) attrs back_index' sats' \<and>
       neg_until_inv I (final_dn dn is) (obs_after obs' is)
         (A \<union> {(w, m). Val 1 m w \<in> set is}) (B \<union> {(w, m). Val 2 m w \<in> set is}) \<alpha> \<beta> proj attrs back_index' sats' \<and>
       {(w, m). oVal m w \<in> set out} = ?P ` (?R' - RNEGUNTIL I obs attrs (set_of (dn 1)) A B) \<and>
       RNEGUNTIL I obs attrs (set_of (dn 1)) A B \<subseteq> ?R'"
      using outM(2) Mr_eq inv_i telescope BsubA mono_i by blast
  qed
next
  case (4 dn attrs k c "is")
  let ?dn2 = "dn(k := tps_insert c (dn k))"
  let ?P = "\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)"
  let ?R' = "RNEGUNTIL I (obs_after obs is) attrs (set_of (final_dn ?dn2 is 1))
               (A \<union> {(w, m). Val 1 m w \<in> set is}) (B \<union> {(w, m). Val 2 m w \<in> set is})"
  have wf4: "wf_neg_gc Temporal.Future (until_LB I dn obs (absent (set_of (dn 1)) A)) (neg_LP Temporal.Future I dn obs)
      (set_of (dn 1)) A B \<alpha> \<beta> proj I obs attrs back_index sats"
    and sm4: "until_cover proj I dn obs (absent (set_of (dn 1)) A) sats"
    using "4.prems"(1) unfolding neg_until_inv_def by blast+
  have wfobs4: "wf_obs_seq obs" by (rule "4.prems"(6))
  from "4.prems"(2) have nc: "c \<notin> set_of (dn k)" and vis: "valid_inputs ?dn2 attrs is" by simp_all
  from "4.prems"(3) have vts': "valid_ts obs is" by simp
  obtain out_c M_c where sc: "step (neg_until_op dn proj I obs attrs back_index sats) (Stl k c) = (out_c, M_c)"
    by fastforce
  obtain bi_c ss_c vals_c where Mc: "M_c = neg_until_op ?dn2 proj I obs attrs bi_c ss_c"
    and inv': "neg_until_inv I ?dn2 obs A B \<alpha> \<beta> proj attrs bi_c ss_c"
    and outdec: "out_c = vals_c @ settle (newly_until dn obs ?dn2 obs I)"
    and outc: "set vals_c = (\<lambda>(v, j). oVal j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) `
        (RNEGUNTIL I obs attrs (set_of (?dn2 1)) A B - RNEGUNTIL I obs attrs (set_of (dn 1)) A B)"
    using neg_until_op_step_Stl[OF wf4 sm4 nc sc wfobs4]
    unfolding neg_until_inv_def RNEGUNTIL_eq_UNTIL by blast
  obtain o_r M_r where sr: "steps (neg_until_op ?dn2 proj I obs attrs bi_c ss_c) is = (o_r, M_r)" by fastforce
  have outM: "out = out_c @ o_r" "M = M_r"
    using "4.prems"(4) sc Mc sr unfolding steps_Cons by (auto simp: split_beta)
  have pint: "pinned_ins ?dn2 obs is" using "4.prems"(5) by simp
  note IH = 4(1)[OF inv' vis vts' sr pint wfobs4]
  from IH have ann_r: "announced o_r \<union> until_set ?dn2 obs I
      = until_set (final_dn ?dn2 is) (obs_after obs is) I" by blast
  from IH have leg_r: "valid_outputs (until_set ?dn2 obs I)
      (length (sane_union (attrs 1) (attrs 2))) o_r" by blast
  from IH obtain bi'' ss'' where Mr_eq: "M_r = neg_until_op (final_dn ?dn2 is) proj I (obs_after obs is) attrs bi'' ss''"
    and inv_i: "neg_until_inv I (final_dn ?dn2 is) (obs_after obs is)
        (A \<union> {(w, m). Val 1 m w \<in> set is}) (B \<union> {(w, m). Val 2 m w \<in> set is}) \<alpha> \<beta> proj attrs bi'' ss''"
    and val_i: "{(w, m). oVal m w \<in> set o_r} = ?P ` (?R' - RNEGUNTIL I obs attrs (set_of (?dn2 1)) A B)"
    and mono_i: "RNEGUNTIL I obs attrs (set_of (?dn2 1)) A B \<subseteq> ?R'"
    by blast
  have dnfin: "final_dn dn (Stl k c # is) = final_dn ?dn2 is" by simp
  have valset: "{(w, m). Val 1 m w \<in> set (Stl k c # is)} = {(w, m). Val 1 m w \<in> set is}"
               "{(w, m). Val 2 m w \<in> set (Stl k c # is)} = {(w, m). Val 2 m w \<in> set is}" by auto
  have obsafter: "obs_after obs (Stl k c # is) = obs_after obs is" by simp
  have sub: "set_of (dn 1) \<subseteq> set_of (?dn2 1)" by (cases "k = 1") auto
  have BsubA: "RNEGUNTIL I obs attrs (set_of (dn 1)) A B \<subseteq> RNEGUNTIL I obs attrs (set_of (?dn2 1)) A B"
    by (rule RNEGUNTIL_mono_D[OF sub])
  have oval_c: "{(w, m). oVal m w \<in> set out_c} = {(w, m). oVal m w \<in> set vals_c}"
    unfolding outdec using no_oVal_settle by auto
  have valout_c: "{(w, m). oVal m w \<in> set out_c}
      = ?P ` (RNEGUNTIL I obs attrs (set_of (?dn2 1)) A B - RNEGUNTIL I obs attrs (set_of (dn 1)) A B)"
    unfolding oval_c outc by (fastforce simp: image_iff split: prod.splits)
  have allv_c: "\<forall>x \<in> set vals_c. \<exists>j w. x = oVal j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)"
    using outc by (auto simp: image_iff split: prod.splits)
  have telescope: "{(w, m). oVal m w \<in> set out} = ?P ` (?R' - RNEGUNTIL I obs attrs (set_of (dn 1)) A B)"
  proof -
    have un: "(RNEGUNTIL I obs attrs (set_of (?dn2 1)) A B - RNEGUNTIL I obs attrs (set_of (dn 1)) A B)
            \<union> (?R' - RNEGUNTIL I obs attrs (set_of (?dn2 1)) A B)
            = ?R' - RNEGUNTIL I obs attrs (set_of (dn 1)) A B"
      using BsubA mono_i by blast
    have "{(w, m). oVal m w \<in> set out}
        = {(w, m). oVal m w \<in> set out_c} \<union> {(w, m). oVal m w \<in> set o_r}"
      unfolding outM(1) by auto
    also have "\<dots> = ?P ` ((RNEGUNTIL I obs attrs (set_of (?dn2 1)) A B - RNEGUNTIL I obs attrs (set_of (dn 1)) A B)
         \<union> (?R' - RNEGUNTIL I obs attrs (set_of (?dn2 1)) A B))"
      by (simp only: valout_c val_i image_Un)
    finally show ?thesis unfolding un .
  qed
  have monoS: "until_set dn obs I \<subseteq> until_set ?dn2 obs I"
    by (rule until_set_mono_dn[OF set_of_fun_upd_mono set_of_fun_upd_mono])
  have eqU: "until_set dn obs I \<union> newly_until dn obs ?dn2 obs I = until_set ?dn2 obs I"
    using newly_until_union[OF monoS] by blast
  have down: "(u, l) \<in> absent (set_of (dn 1)) A"
    if "covered (dn 1) l" "(u, l) \<in> absent (set_of (?dn2 1)) A" for u l
    using that unfolding covered_def by simp
  have freshc: "j \<notin> until_set dn obs I" if oj: "oVal j u \<in> set vals_c" for j u
  proof
    assume "j \<in> until_set dn obs I"
    hence ok: "until_ok dn obs I j" unfolding until_set_def by simp
    from oj outc obtain w where
      wD: "(w, j) \<in> RNEGUNTIL I obs attrs (set_of (?dn2 1)) A B - RNEGUNTIL I obs attrs (set_of (dn 1)) A B"
      by (auto simp: image_iff split: prod.splits)
    have n1: "(w, j) \<in> UNTIL I obs attrs (absent (set_of (?dn2 1)) A) B" using wD by (simp add: RNEGUNTIL_eq_UNTIL)
    have n2: "(w, j) \<notin> UNTIL I obs attrs (absent (set_of (dn 1)) A) B" using wD by (simp add: RNEGUNTIL_eq_UNTIL)
    show False by (rule until_ok_frozen_alpha_agree[OF wfobs4 ok down n1 n2])
  qed
  have lenc: "length u = length (sane_union (attrs 1) (attrs 2))"
    if oj: "oVal j u \<in> set vals_c" for j u
  proof -
    obtain j' w where "oVal j u = oVal j' (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)"
      using allv_c oj by blast
    thus ?thesis by simp
  qed
  have novc: "oStl c' \<notin> set vals_c" for c' using allv_c by force
  have valscc: "\<And>j u. oVal j u \<in> set vals_c \<Longrightarrow>
      j \<notin> until_set dn obs I \<and> length u = length (sane_union (attrs 1) (attrs 2))"
    using freshc lenc by blast
  have annc: "announced out_c = newly_until dn obs ?dn2 obs I"
    unfolding outdec announced_append announced_oVal_shape[OF allv_c]
      announced_settle[OF newly_until_finite] by simp
  have step1: "announced out_c \<union> until_set dn obs I = until_set ?dn2 obs I"
    unfolding annc by (rule newly_until_union[OF monoS])
  show ?case
    unfolding valset dnfin obsafter
  proof (intro conjI)
    show "announced out \<union> until_set dn obs I = until_set (final_dn ?dn2 is) (obs_after obs is) I"
    proof -
      have "announced out \<union> until_set dn obs I
          = announced o_r \<union> (announced out_c \<union> until_set dn obs I)"
        unfolding outM(1) by auto
      also have "\<dots> = announced o_r \<union> until_set ?dn2 obs I" unfolding step1 ..
      also have "\<dots> = until_set (final_dn ?dn2 is) (obs_after obs is) I" by (rule ann_r)
      finally show ?thesis .
    qed
    show "valid_outputs (until_set dn obs I) (length (sane_union (attrs 1) (attrs 2))) out"
    proof -
      have r1: "valid_outputs (until_set dn obs I \<union> newly_until dn obs ?dn2 obs I)
                  (length (sane_union (attrs 1) (attrs 2))) o_r"
        unfolding eqU by (rule leg_r)
      have r2: "valid_outputs (until_set dn obs I) (length (sane_union (attrs 1) (attrs 2)))
                  (settle (newly_until dn obs ?dn2 obs I) @ o_r)"
        by (rule settle_legal[OF newly_until_finite newly_until_fresh r1])
      have "valid_outputs (until_set dn obs I) (length (sane_union (attrs 1) (attrs 2)))
              (vals_c @ (settle (newly_until dn obs ?dn2 obs I) @ o_r))"
        by (rule valid_outputs_Val_block[OF r2 valscc novc])
      thus ?thesis unfolding outM(1) outdec by simp
    qed
    show "\<exists>back_index' sats'.
       M = neg_until_op (final_dn ?dn2 is) proj I (obs_after obs is) attrs back_index' sats' \<and>
       neg_until_inv I (final_dn ?dn2 is) (obs_after obs is)
         (A \<union> {(w, m). Val 1 m w \<in> set is}) (B \<union> {(w, m). Val 2 m w \<in> set is}) \<alpha> \<beta> proj attrs back_index' sats' \<and>
       {(w, m). oVal m w \<in> set out} = ?P ` (?R' - RNEGUNTIL I obs attrs (set_of (dn 1)) A B) \<and>
       RNEGUNTIL I obs attrs (set_of (dn 1)) A B \<subseteq> ?R'"
      using outM(2) Mr_eq inv_i telescope BsubA mono_i by blast
  qed
qed

section \<open>The invariant\<close>

text \<open>The twin of \<open>wf_until\<close> (Until.thy) at the absent set: the operator's invariant at the
  trace's verdict sets, the shape conjuncts, and the cover.\<close>

definition wf_NegUntil ::
  "(Formula.name \<times> event_data list) rtrace \<Rightarrow> tra \<Rightarrow> tra \<Rightarrow> (2 \<Rightarrow> tpset) \<Rightarrow>
   (event_data list \<Rightarrow> event_data list) \<Rightarrow> \<I> \<Rightarrow> obs_seq \<Rightarrow> (2 \<Rightarrow> nat list) \<Rightarrow>
   (event_data list \<times> event_data list list) list \<Rightarrow> event_data \<alpha>_\<beta>_mapping \<Rightarrow> bool" where
  "wf_NegUntil \<pi> \<alpha> \<beta> dn proj I obs attrs back_index sats \<longleftrightarrow>
     wf_neg_gc Temporal.Future (until_LB I dn obs (absent (set_of (dn 1)) (oooverdicts \<pi> \<alpha>)))
       (neg_LP Temporal.Future I dn obs) (set_of (dn 1)) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>) \<alpha> \<beta>
       proj I obs attrs back_index sats \<and>
     wf_temporal_shape \<pi> \<alpha> \<beta> dn obs \<and>
     until_cover proj I dn obs (absent (set_of (dn 1)) (oooverdicts \<pi> \<alpha>)) sats"

lemma wf_NegUntilD_core:
  "wf_NegUntil \<pi> \<alpha> \<beta> dn proj I obs attrs back_index sats \<Longrightarrow>
   wf_neg_gc Temporal.Future (until_LB I dn obs (absent (set_of (dn 1)) (oooverdicts \<pi> \<alpha>)))
     (neg_LP Temporal.Future I dn obs) (set_of (dn 1)) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>) \<alpha> \<beta>
     proj I obs attrs back_index sats"
  unfolding wf_NegUntil_def by blast

lemma wf_NegUntilD_shape:
  "wf_NegUntil \<pi> \<alpha> \<beta> dn proj I obs attrs back_index sats \<Longrightarrow> wf_temporal_shape \<pi> \<alpha> \<beta> dn obs"
  unfolding wf_NegUntil_def by blast

lemma wf_NegUntilD_sats:
  "wf_NegUntil \<pi> \<alpha> \<beta> dn proj I obs attrs back_index sats \<Longrightarrow>
     until_cover proj I dn obs (absent (set_of (dn 1)) (oooverdicts \<pi> \<alpha>)) sats"
  unfolding wf_NegUntil_def by blast

lemma wf_NegUntil_inv:
  "wf_NegUntil \<pi> \<alpha> \<beta> dn proj I obs attrs back_index sats \<Longrightarrow>
     neg_until_inv I dn obs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>) \<alpha> \<beta> proj attrs back_index sats"
  unfolding wf_NegUntil_def neg_until_inv_def by blast

text \<open>The completed set is \<open>until_set\<close>, as for Until: the \<^const>\<open>NegUntil\<close> clause of
  \<^const>\<open>compl_set\<close> is the \<^const>\<open>Until\<close> clause.\<close>

lemma until_set_compl_set_NegUntil:
  assumes refl: "obs_reflects \<pi> obs"
      and d1: "set_of (dn 1) = compl_set \<pi> \<alpha>"
      and d2: "set_of (dn 2) = compl_set \<pi> \<beta>"
  shows "until_set dn obs I = compl_set \<pi> (NegUntil \<alpha> I \<beta>)"
  unfolding until_set_def until_ok_def covered_def tp_fails_all_gaps[OF refl] d1 d2 by auto

section \<open>The \<open>step_ok\<close> obligation\<close>

text \<open>One hypothesis more than \<open>until_op_step_ok\<close> needs: the specification of a negated
  operator reads the alpha child's completed set, so the batch's claims must bring it up to
  \<open>compl_set \<pi>' \<alpha>\<close> (\<open>mergeC\<close>).\<close>

theorem neg_until_op_step_ok:
  assumes wf:      "wf_NegUntil \<pi> \<alpha> \<beta> dn proj I obs attrs back_index sats"
      and steps:   "steps (neg_until_op dn proj I obs attrs back_index sats) is = (out, M)"
      and legal:   "valid_inputs dn attrs is"
      and legalts: "valid_ts obs is"
      and merge1:  "{(v, i). Val (1 :: 2) i v \<in> set is} = oooverdicts \<pi>' \<alpha> - oooverdicts \<pi> \<alpha>"
      and merge2:  "{(v, i). Val (2 :: 2) i v \<in> set is} = oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>"
      and mono1:   "oooverdicts \<pi> \<alpha> \<subseteq> oooverdicts \<pi>' \<alpha>"
      and mono2:   "oooverdicts \<pi> \<beta> \<subseteq> oooverdicts \<pi>' \<beta>"
      and pin:     "pinned_ins dn obs is"
      and mergeC:  "set_of (final_dn dn is 1) = compl_set \<pi>' \<alpha>"
      and chann2:  "set_of (final_dn dn is 2) = compl_set \<pi>' \<beta>"
      and refl':   "obs_reflects \<pi>' (obs_after obs is)"
  shows "step_ok \<pi> \<pi>' out (NegUntil \<alpha> I \<beta>)"
proof -
  note core = wf_NegUntilD_core[OF wf]
  from core[unfolded wf_neg_gc_def] have a1: "attrs (1 :: 2) = fv_tra \<alpha>"
    and a2: "attrs (2 :: 2) = fv_tra \<beta>" by blast+
  have fvS: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>" by (rule wf_temporal_shapeD_fv[OF wf_NegUntilD_shape[OF wf]])
  have d2: "distinct (attrs (2 :: 2))" using a2 by simp
  have refl: "obs_reflects \<pi> obs" using wf_temporal_shapeD_obs[OF wf_NegUntilD_shape[OF wf]] by blast
  have d1: "set_of (dn 1) = compl_set \<pi> \<alpha>" and dn2: "set_of (dn 2) = compl_set \<pi> \<beta>"
    using wf_temporal_shapeD_dn[OF wf_NegUntilD_shape[OF wf]] by blast+
  let ?P = "\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)"
  let ?obs' = "obs_after obs is"
  have wfobs: "wf_obs_seq obs" using wf_temporal_shapeD_obs[OF wf_NegUntilD_shape[OF wf]] by blast
  note batch = neg_until_op_steps[OF wf_NegUntil_inv[OF wf] legal legalts steps pin wfobs]
  have unio: "announced out \<union> until_set dn obs I = until_set (final_dn dn is) ?obs' I" using batch by blast
  have legb: "valid_outputs (until_set dn obs I) (length (sane_union (attrs 1) (attrs 2))) out"
    using batch by blast
  from batch have
        vd: "{(v, i). oVal i v \<in> set out}
           = ?P ` (RNEGUNTIL I ?obs' attrs (set_of (final_dn dn is 1))
                     (oooverdicts \<pi> \<alpha> \<union> {(v, i). Val 1 i v \<in> set is})
                     (oooverdicts \<pi> \<beta> \<union> {(v, i). Val 2 i v \<in> set is})
                  - RNEGUNTIL I obs attrs (set_of (dn 1)) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>))"
    and sub: "RNEGUNTIL I obs attrs (set_of (dn 1)) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)
            \<subseteq> RNEGUNTIL I ?obs' attrs (set_of (final_dn dn is 1))
                 (oooverdicts \<pi> \<alpha> \<union> {(v, i). Val 1 i v \<in> set is})
                 (oooverdicts \<pi> \<beta> \<union> {(v, i). Val 2 i v \<in> set is})"
    by blast+
  have A: "oooverdicts \<pi> \<alpha> \<union> {(v, i). Val (1 :: 2) i v \<in> set is} = oooverdicts \<pi>' \<alpha>"
    unfolding merge1 using mono1 by blast
  have B: "oooverdicts \<pi> \<beta> \<union> {(v, i). Val (2 :: 2) i v \<in> set is} = oooverdicts \<pi>' \<beta>"
    unfolding merge2 using mono2 by blast
  have vd': "{(v, i). oVal i v \<in> set out}
           = ?P ` (UNTIL I ?obs' attrs (absent (compl_set \<pi>' \<alpha>) (oooverdicts \<pi>' \<alpha>)) (oooverdicts \<pi>' \<beta>)
                  - UNTIL I obs attrs (absent (compl_set \<pi> \<alpha>) (oooverdicts \<pi> \<alpha>)) (oooverdicts \<pi> \<beta>))"
    using vd unfolding A B mergeC d1 RNEGUNTIL_eq_UNTIL .
  have sub': "UNTIL I obs attrs (absent (compl_set \<pi> \<alpha>) (oooverdicts \<pi> \<alpha>)) (oooverdicts \<pi> \<beta>)
            \<subseteq> UNTIL I ?obs' attrs (absent (compl_set \<pi>' \<alpha>) (oooverdicts \<pi>' \<alpha>)) (oooverdicts \<pi>' \<beta>)"
    using sub unfolding A B mergeC d1 RNEGUNTIL_eq_UNTIL .
  have setsu: "set (sane_union (attrs 1) (attrs 2)) = set (attrs 2)" using fvS a1 a2 by auto
  have subattr: "set (attrs 2) \<subseteq> set (sane_union (attrs 1) (attrs 2))" using setsu by simp
  have lenS: "length w = length (attrs 2)"
    if mem: "(w, m) \<in> UNTIL I ?obs' attrs (absent (compl_set \<pi>' \<alpha>) (oooverdicts \<pi>' \<alpha>)) (oooverdicts \<pi>' \<beta>)" for w m
  proof -
    obtain j where j: "(w, j) \<in> oooverdicts \<pi>' \<beta>" using UNTIL_fst_in_B[OF mem] by blast
    have "length w = length (fv_tra \<beta>)" by (rule oooverdicts_length[OF j])
    thus ?thesis unfolding a2 .
  qed
  have injP: "inj_on ?P (UNTIL I ?obs' attrs (absent (compl_set \<pi>' \<alpha>) (oooverdicts \<pi>' \<alpha>)) (oooverdicts \<pi>' \<beta>))"
    by (rule inj_on_perm_pair[OF d2 subattr lenS])
  have imdiff: "?P ` (UNTIL I ?obs' attrs (absent (compl_set \<pi>' \<alpha>) (oooverdicts \<pi>' \<alpha>)) (oooverdicts \<pi>' \<beta>)
                     - UNTIL I obs attrs (absent (compl_set \<pi> \<alpha>) (oooverdicts \<pi> \<alpha>)) (oooverdicts \<pi> \<beta>))
              = ?P ` UNTIL I ?obs' attrs (absent (compl_set \<pi>' \<alpha>) (oooverdicts \<pi>' \<alpha>)) (oooverdicts \<pi>' \<beta>)
              - ?P ` UNTIL I obs attrs (absent (compl_set \<pi> \<alpha>) (oooverdicts \<pi> \<alpha>)) (oooverdicts \<pi> \<beta>)"
    by (rule inj_on_image_set_diff[OF injP _ sub']) blast
  have spec: "oooverdicts \<pi>' (NegUntil \<alpha> I \<beta>)
            = ?P ` UNTIL I ?obs' attrs (absent (compl_set \<pi>' \<alpha>) (oooverdicts \<pi>' \<alpha>)) (oooverdicts \<pi>' \<beta>)"
    by (rule oooverdicts_NegUntil_UNTIL_absent[OF refl' fvS a1 a2])
  have spec0: "oooverdicts \<pi> (NegUntil \<alpha> I \<beta>)
             = ?P ` UNTIL I obs attrs (absent (compl_set \<pi> \<alpha>) (oooverdicts \<pi> \<alpha>)) (oooverdicts \<pi> \<beta>)"
    by (rule oooverdicts_NegUntil_UNTIL_absent[OF refl fvS a1 a2])
  have fvNegUntil: "fv_tra (NegUntil \<alpha> I \<beta>) = sane_union (attrs 1) (attrs 2)"
    unfolding a1 a2 by (simp add: fv_tra_def)
  have S0: "until_set dn obs I = compl_set \<pi> (NegUntil \<alpha> I \<beta>)"
    by (rule until_set_compl_set_NegUntil[OF refl d1 dn2])
  have S1: "until_set (final_dn dn is) ?obs' I = compl_set \<pi>' (NegUntil \<alpha> I \<beta>)"
    by (rule until_set_compl_set_NegUntil[OF refl' mergeC chann2])
  have legal': "valid_outputs (compl_set \<pi> (NegUntil \<alpha> I \<beta>)) (length (fv_tra (NegUntil \<alpha> I \<beta>))) out"
    using legb unfolding S0 fvNegUntil .
  have disj: "announced out \<inter> compl_set \<pi> (NegUntil \<alpha> I \<beta>) = {}"
    using announced_fresh[OF legal'] .
  show ?thesis unfolding step_ok_def
  proof (intro conjI)
    show "{(v, i). oVal i v \<in> set out} = oooverdicts \<pi>' (NegUntil \<alpha> I \<beta>) - oooverdicts \<pi> (NegUntil \<alpha> I \<beta>)"
      unfolding vd' imdiff spec spec0 ..
    show "announced out = compl_set \<pi>' (NegUntil \<alpha> I \<beta>) - compl_set \<pi> (NegUntil \<alpha> I \<beta>)"
      using unio disj unfolding S0 S1 by blast
    show "valid_outputs (compl_set \<pi> (NegUntil \<alpha> I \<beta>)) (length (fv_tra (NegUntil \<alpha> I \<beta>))) out"
      by (rule legal')
  qed
qed

end
