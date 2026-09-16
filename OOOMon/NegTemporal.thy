(*  The negated temporal operators on the range wire: the SPECIFICATION layer.

    This theory carries the two facts an operator for NegSince / NegUntil has to be built
    against, and one fact about why it cannot be the prefix operator at a hull floor.

    1. THE SET-GATED ABSTRACT SETS.  The prefix development abstracts a NegSince verdict as
       NEGSINCE I obs attrs \<alpha>f A B (PART II below), whose window test is

         \<forall>k \<in> {j+1 ..< i+1}. k < \<alpha>f \<and> (proj v, k) \<notin> A,

       i.e. absence of an alpha verdict counts as falsity only BELOW A SCALAR FRONTIER.  The
       range specification (Spec.ooomon) gates the same conjunct on MEMBERSHIP in the
       child's completed set.  RNEGSINCE / RNEGUNTIL below are that abstract set, and
       NEGSINCE / NEGUNTIL are exactly their {..< \<alpha>f} instances.

    2. THE SPEC BRIDGES.  oooverdicts_NegSince_RNEGSINCE and its Until twin relate the range
       semantics to those abstract sets, the way oooverdicts_Since_SINCE (Since) and
       oooverdicts_Until_UNTIL (Until) do for the positive operators.  They take the same
       three side conditions and no more.

    3. THE OBSTACLE, MADE PRECISE.  Since and Until were tractable because their range
       invariant could be stated AS the prefix invariant with the channel map instantiated at
       the prefix floors \<lambda>k. hull_of (dn k): the specification of a positive temporal
       operator does not mention the completed set at all, so a floor loses nothing.  That
       route is CLOSED here.  A hull-floor instantiation of the prefix operator computes
       NEGSINCE I obs attrs (hull_of (dn 1)) A B, which by the reduction below is the
       RNEGSINCE instance at {..< hull_of (dn 1)} and NOT at set_of (dn 1); the two differ as
       soon as the completed set has a hole, and step_ok demands the verdict delta EXACTLY.
       NEGSINCE_hull_ne_RNEGSINCE is that gap, machine-checked.
*)

theory NegTemporal
  imports Since Until
begin

section \<open>PART I: the shared negated-temporal state machine\<close>

text \<open>The absence bookkeeping both negated operators run on, verbatim from the prefix-track
  development this theory absorbed.  Frontier-parametric: it reads time only through
  \<^const>\<open>approximate_ts\<close> on the observation sequence, never a watermark.\<close>

definition absent_below :: "nat \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set" where
  "absent_below wmi A = {(a, k). k < wmi \<and> (a, k) \<notin> A}"

lemma clean_up_pseq_eq_live:
  "set (clean_up_pseq f_tp I obs pseq) = {i \<in> set pseq. live_tp f_tp I obs i}"
  by (auto simp: clean_up_pseq_def live_tp_def)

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

lemma clean_up_sats_preserves_wf_Sats_Past:
  assumes wf: "wf_obs_seq obs" and le: "m \<le> m'"
      and wfS: "wf_Sats Temporal.Past m proj I obs ooov\<alpha> ooov\<beta> v sats"
      and cu: "clean_up_sats Temporal.Past m' I obs v sats = Some (v, sats')"
  shows "wf_Sats Temporal.Past m' proj I obs ooov\<alpha> ooov\<beta> v sats'"
proof -
  have c1: "\<forall>s\<in>set (active sats). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s"
   and c2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (active sats)"
   and c3: "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) (parked sats)"
   and c4: "\<not> overlap (active sats) Temporal.Past"
   and c5: "\<forall>s\<in>set (active sats). sat_endpoints_ok I obs s"
   and c6: "\<forall>s\<in>set (parked sats). \<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> ooov\<alpha>"
   and c7: "\<forall>s\<in>set (parked sats). (v, beta_tp s) \<in> ooov\<beta>"
   and c9: "\<forall>s\<in>set (active sats). \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>"
    using wfS unfolding wf_Sats_Past_def by simp_all
  have c8: "\<forall>i j. (v, i, j) \<in> SEQ proj ooov\<alpha> (live_verdicts m I obs ooov\<beta>) \<longrightarrow>
     (if \<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> (live_verdicts m I obs ooov\<beta>) \<and> tp_qualifies I obs j i'
      then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
      else \<exists>s\<in>set (parked sats). beta_tp s = j)"
    by (rule wfS[unfolded wf_Sats_Past_def, THEN conjunct2, THEN conjunct2, THEN conjunct2,
                 THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1])
  have actL: "active sats' = filter (\<lambda>s. live_tp m' I obs (highest_tp s)) (active sats)"
    by (rule clean_up_sats_Past_active_list[OF cu])
  have parkL: "parked sats' = filter (\<lambda>s. live_tp m' I obs (beta_tp s)) (parked sats)"
    by (rule clean_up_sats_Past_parked_list[OF cu])
  show ?thesis unfolding wf_Sats_Past_def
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

lemma clean_up_inner_mapping_preserves_live:
  assumes cu: "clean_up_inner_mapping Temporal.Past m' I obs \<beta>s mapping = (\<beta>s', inner')"
      and wf: "\<And>b sats. mapping b = Some sats \<Longrightarrow> wf_Sats Temporal.Past m proj I obs ooov\<alpha> ooov\<beta> b sats"
      and le: "m \<le> m'" and wfobs: "wf_obs_seq obs"
      and lk: "inner' b' = Some sats'"
  shows "wf_Sats Temporal.Past m' proj I obs ooov\<alpha> ooov\<beta> b' sats'"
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
    hence wfold: "wf_Sats Temporal.Past m proj I obs ooov\<alpha> ooov\<beta> b' sats" by (rule wf)
    from bb cus have cus': "clean_up_sats Temporal.Past m' I obs b' sats = Some (b', sats')" by simp
    show ?thesis by (rule clean_up_sats_preserves_wf_Sats_Past[OF wfobs le wfold cus'])
  qed
qed

lemma clean_up_temporal_preserves_wf_Sats_Past:
  assumes cu: "clean_up_temporal Temporal.Past m' I obs back_index sats_seqs = (back_index', sats_seqs')"
      and wf: "\<And>\<alpha> inner pseq b sats. sats_seqs \<alpha> = Some (inner, pseq) \<Longrightarrow> inner b = Some sats
                  \<Longrightarrow> wf_Sats Temporal.Past m proj I obs ooov\<alpha> ooov\<beta> b sats"
      and le: "m \<le> m'" and wfobs: "wf_obs_seq obs"
      and lk: "sats_seqs' \<alpha> = Some (inner', pseq')" and lkb: "inner' b' = Some sats'"
  shows "wf_Sats Temporal.Past m' proj I obs ooov\<alpha> ooov\<beta> b' sats'"
proof -
  from clean_up_temporal_mapping_lookup[OF cu lk] obtain inner pseq \<beta>s' where
    mp: "sats_seqs \<alpha> = Some (inner, pseq)"
    and ci: "(\<beta>s', inner') = clean_up_inner_mapping Temporal.Past m' I obs (back_index_all_\<beta> \<alpha> back_index) inner"
    by blast
  have wfinner: "\<And>b sats. inner b = Some sats \<Longrightarrow> wf_Sats Temporal.Past m proj I obs ooov\<alpha> ooov\<beta> b sats"
    using wf mp by blast
  show ?thesis
    by (rule clean_up_inner_mapping_preserves_live[OF ci[symmetric] wfinner le wfobs lkb])
qed

definition clean_up_temporal_fut_reach :: "tp \<Rightarrow> Interval.\<I> \<Rightarrow> obs_seq \<Rightarrow> ('a list \<times> 'a list list) list \<Rightarrow> 'a \<alpha>_\<beta>_mapping \<Rightarrow> (('a list \<times> 'a list list) list \<times> 'a \<alpha>_\<beta>_mapping)" where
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

lemma clean_up_temporal_preserves_wf_Sats_Future:
  assumes cu: "clean_up_temporal_fut_reach m' I obs back_index sats_seqs = (back_index', sats_seqs')"
      and wf: "\<And>\<alpha> inner pseq b sats. sats_seqs \<alpha> = Some (inner, pseq) \<Longrightarrow> inner b = Some sats
                  \<Longrightarrow> wf_Sats Temporal.Future m proj I obs ooov\<alpha> ooov\<beta> b sats"
      and le: "m \<le> m'" and wfobs: "wf_obs_seq obs"
      and lk: "sats_seqs' \<alpha> = Some (inner', pseq')" and lkb: "inner' b' = Some sats'"
  shows "wf_Sats Temporal.Future m' proj I obs ooov\<alpha> ooov\<beta> b' sats'"
proof -
  from clean_up_temporal_mapping_lookup_fut[OF cu lk] obtain inner pseq \<beta>s' where
    mp: "sats_seqs \<alpha> = Some (inner, pseq)"
    and ci: "(\<beta>s', inner') = clean_up_inner_mapping Temporal.Future m' I obs (back_index_all_\<beta> \<alpha> back_index) inner"
    by blast
  have wfinner: "\<And>b sats. inner b = Some sats \<Longrightarrow> wf_Sats Temporal.Future m proj I obs ooov\<alpha> ooov\<beta> b sats"
    using wf mp by blast
  show ?thesis
    by (rule clean_up_inner_mapping_preserves_wf_Sats_Future[OF ci[symmetric] wfinner le wfobs lkb])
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
    using inSome by (rule the_filter_Some_mem)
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

lemma live_tp_mono_obs:
  assumes wfobs:  "wf_obs_seq obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and exJ:    "\<And>j. j < fr \<Longrightarrow> snd (approximate_ts j obs) = enat (fst (approximate_ts j obs))"
      and exFr:   "0 < fr \<Longrightarrow> snd (approximate_ts fr obs) = enat (fst (approximate_ts fr obs))"
      and alive:  "live_tp fr I obs j"
  shows "live_tp fr I (insert_into_obsseq tp ts obs) j"
proof (cases "j < fr")
  case False thus ?thesis unfolding live_tp_def by simp
next
  case True
  have frpos: "0 < fr" using True by simp
  let ?obs' = "insert_into_obsseq tp ts obs"
  have fj: "approximate_ts j ?obs' = approximate_ts j obs"
    by (rule approximate_ts_insert_exact[OF wfobs notlit tslo tshi exJ[OF True]])
  have ffr: "approximate_ts fr ?obs' = approximate_ts fr obs"
    by (rule approximate_ts_insert_exact[OF wfobs notlit tslo tshi exFr[OF frpos]])
  from alive True have "enat (fst (approximate_ts fr obs)) \<le> enat (fst (approximate_ts j obs)) + right I"
    unfolding live_tp_def by simp
  thus ?thesis unfolding live_tp_def using True fj ffr by simp
qed

lemma live_tp_obs_insert_eq:
  assumes wfobs:  "wf_obs_seq obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and exJ:    "\<And>j. j < fr \<Longrightarrow> snd (approximate_ts j obs) = enat (fst (approximate_ts j obs))"
      and exFr:   "0 < fr \<Longrightarrow> snd (approximate_ts fr obs) = enat (fst (approximate_ts fr obs))"
  shows "live_tp fr I (insert_into_obsseq tp ts obs) j = live_tp fr I obs j"
proof
  assume A: "live_tp fr I (insert_into_obsseq tp ts obs) j"
  have "live_tp fr I obs j"
    by (rule live_tp_antimono_obs[OF wfobs notlit tslo tshi exJ A])
  thus "live_tp fr I obs j" by simp
next
  assume A: "live_tp fr I obs j"
  have "live_tp fr I (insert_into_obsseq tp ts obs) j"
    by (rule live_tp_mono_obs[OF wfobs notlit tslo tshi exJ exFr A])
  thus "live_tp fr I (insert_into_obsseq tp ts obs) j" by simp
qed

section \<open>PART II: the NegSince state machine\<close>

text \<open>The Past half, verbatim from the absorbed prefix track.\<close>

definition NEGSINCE :: "Interval.\<I> \<Rightarrow> obs_seq \<Rightarrow> (2 \<Rightarrow> nat list) \<Rightarrow> nat \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set" where
  "NEGSINCE I obs attrs \<alpha>f A B =
    {(v, i).
      \<exists>j \<le> i. (v, j) \<in> B \<and>
      (\<forall>k \<in> {j + 1 ..< i + 1}. k < \<alpha>f \<and> (perm_tuple (attrs 2) (attrs 1) v, k) \<notin> A) \<and>
      tp_qualifies I obs j i}"

lemma get_anti_sequence_Past_le:
  "get_anti_sequence Temporal.Past gaps s e \<le> max s e"
  by (auto simp: get_anti_sequence_def Let_def max_def)

lemma get_anti_sequence_Past_floor:
  "s \<le> get_anti_sequence Temporal.Past gaps s e"
  by (simp add: get_anti_sequence_def Let_def)

lemma get_anti_sequence_Past_no_break:
  assumes "s < k" and "k \<le> get_anti_sequence Temporal.Past gaps s (e::nat)"
  shows "k \<notin> set gaps"
proof
  assume kg: "k \<in> set gaps"
  let ?ab = "filter (\<lambda>g. s < g) gaps"
  from kg assms(1) have kab: "k \<in> set ?ab" by simp
  have ne: "?ab \<noteq> []" using kab by (auto simp: filter_empty_conv)
  have nes: "set ?ab \<noteq> {}" using kab by auto
  have mins: "Min (set ?ab) \<in> set ?ab" by (rule Min_in[OF finite_set nes])
  hence smin: "s < Min (set ?ab)" by simp
  have mink: "Min (set ?ab) \<le> k" using kab by simp
  have gas: "get_anti_sequence Temporal.Past gaps s e = max s (min e (Min (set ?ab) - 1))"
    using ne by (simp add: get_anti_sequence_def Let_def)
  have klem: "k \<le> Min (set ?ab) - 1" using assms(1,2) by (simp add: gas max_def split: if_splits)
  show False using smin mink klem by linarith
qed

lemma get_anti_sequence_Past_complete:
  assumes nb: "\<And>k. s < k \<Longrightarrow> k \<le> q \<Longrightarrow> k \<notin> set gaps"
      and qe: "q \<le> (e::nat)"
  shows "q \<le> get_anti_sequence Temporal.Past gaps s e"
proof (cases "filter (\<lambda>g. s < g) gaps = []")
  case True
  thus ?thesis using qe by (auto simp: get_anti_sequence_def Let_def max.coboundedI2)
next
  case False
  let ?ab = "filter (\<lambda>g. s < g) gaps"
  from False have gas: "get_anti_sequence Temporal.Past gaps s e = max s (min e (Min (set ?ab) - 1))"
    by (simp add: get_anti_sequence_def Let_def)
  have ne: "set ?ab \<noteq> {}" using False by (cases ?ab) auto
  have Min_ab: "Min (set ?ab) \<in> set ?ab" by (rule Min_in[OF finite_set ne])
  hence sLt: "s < Min (set ?ab)" by auto
  have qlt: "q < Min (set ?ab)"
  proof (rule ccontr)
    assume "\<not> q < Min (set ?ab)"
    hence le: "Min (set ?ab) \<le> q" by simp
    have "Min (set ?ab) \<notin> set gaps" using nb[OF sLt le] .
    moreover have "Min (set ?ab) \<in> set gaps" using Min_ab by auto
    ultimately show False by simp
  qed
  have qle1: "q \<le> Min (set ?ab) - 1"
  proof -
    from qlt have "Suc q \<le> Min (set ?ab)" by (rule Suc_leI)
    hence "Suc q - 1 \<le> Min (set ?ab) - 1" by (rule diff_le_mono)
    thus ?thesis by simp
  qed
  show ?thesis unfolding gas using min.boundedI[OF qe qle1] by (rule max.coboundedI2)
qed

lemma get_anti_sequence_Past_maximal:
  "e \<le> get_anti_sequence Temporal.Past gaps s (e::nat) \<or> get_anti_sequence Temporal.Past gaps s e + 1 \<in> set gaps"
proof (cases "e \<le> get_anti_sequence Temporal.Past gaps s e")
  case True thus ?thesis by simp
next
  case False
  hence gle: "get_anti_sequence Temporal.Past gaps s e < e" by simp
  let ?ab = "filter (\<lambda>g. s < g) gaps"
  have neab: "?ab \<noteq> []"
  proof (rule ccontr)
    assume "\<not> ?ab \<noteq> []"
    hence "get_anti_sequence Temporal.Past gaps s e = max s e" by (simp add: get_anti_sequence_def Let_def)
    thus False using gle by (metis leD max.cobounded2)
  qed
  have ne: "set ?ab \<noteq> {}" using neab by (cases ?ab) auto
  have Min_ab: "Min (set ?ab) \<in> set ?ab" by (rule Min_in[OF finite_set ne])
  hence Min_gaps: "Min (set ?ab) \<in> set gaps" by auto
  have sLt: "s < Min (set ?ab)" using Min_ab by auto
  have gas: "get_anti_sequence Temporal.Past gaps s e = max s (min e (Min (set ?ab) - 1))"
    using neab by (simp add: get_anti_sequence_def Let_def)
  have mlt: "min e (Min (set ?ab) - 1) < e" using gas gle by simp
  have m1: "min e (Min (set ?ab) - 1) = Min (set ?ab) - 1" using mlt by (auto simp: min_def)
  have s1: "s \<le> Min (set ?ab) - 1"
  proof -
    from sLt have "Suc s \<le> Min (set ?ab)" by (rule Suc_leI)
    hence "Suc s - 1 \<le> Min (set ?ab) - 1" by (rule diff_le_mono)
    thus ?thesis by simp
  qed
  have geq: "get_anti_sequence Temporal.Past gaps s e = Min (set ?ab) - 1"
  proof -
    have "get_anti_sequence Temporal.Past gaps s e = max s (Min (set ?ab) - 1)" using gas m1 by simp
    thus ?thesis using s1 by simp
  qed
  have Mpos: "0 < Min (set ?ab)" using sLt by linarith
  have "get_anti_sequence Temporal.Past gaps s e + 1 = Min (set ?ab)"
    using geq Mpos by linarith
  thus ?thesis using Min_gaps by simp
qed

lemma anti_pseq_fn_sat_idem:
  assumes wfs: "wf_Sat Temporal.Past proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v s"
      and sm:  "(proj v, seq s + 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>"
      and inv: "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
  shows "anti_pseq_fn_sat Temporal.Past s pseq (wm_\<alpha> - 1) = s"
proof -
  have htp_le: "highest_tp s \<le> seq s" using wfs by (auto simp: wf_Sat_def wf_Sat_pre_def)
  let ?gas = "get_anti_sequence Temporal.Past pseq (highest_tp s) (wm_\<alpha> - 1)"
  have gle: "?gas \<le> seq s"
  proof (rule ccontr)
    assume "\<not> ?gas \<le> seq s"
    hence g: "seq s + 1 \<le> ?gas" by simp
    have hlt: "highest_tp s < seq s + 1" using htp_le by simp
    have "seq s + 1 \<notin> set pseq" by (rule get_anti_sequence_Past_no_break[OF hlt g])
    hence nA: "(proj v, seq s + 1) \<notin> ooov\<alpha>" using inv by simp
    have ge: "wm_\<alpha> \<le> seq s + 1" using sm nA by (auto simp: absent_below_def)
    have "?gas \<le> max (highest_tp s) (wm_\<alpha> - 1)" by (rule get_anti_sequence_Past_le)
    also have "... \<le> seq s" using htp_le ge by simp
    finally show False using g by simp
  qed
  show ?thesis using gle by (cases s) (simp add: anti_pseq_fn_sat_def Let_def)
qed

lemma anti_pseq_fn_seq_idem:
  assumes run: "\<forall>k\<in>{beta_tp sv + 1 .. sequence sv}. (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>"
      and bm:  "beta_tp sv \<le> sequence sv"
      and sm:  "(proj v, sequence sv + 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>"
      and inv: "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
  shows "anti_pseq_fn_seq Temporal.Past sv pseq (wm_\<alpha> - 1) = sv"
proof -
  let ?gas = "get_anti_sequence Temporal.Past pseq (beta_tp sv) (wm_\<alpha> - 1)"
  have gle: "?gas \<le> sequence sv"
  proof (rule ccontr)
    assume "\<not> ?gas \<le> sequence sv"
    hence g: "sequence sv + 1 \<le> ?gas" by simp
    have blt: "beta_tp sv < sequence sv + 1" using bm by simp
    have "sequence sv + 1 \<notin> set pseq" by (rule get_anti_sequence_Past_no_break[OF blt g])
    hence nA: "(proj v, sequence sv + 1) \<notin> ooov\<alpha>" using inv by simp
    have ge: "wm_\<alpha> \<le> sequence sv + 1" using sm nA by (auto simp: absent_below_def)
    have "?gas \<le> max (beta_tp sv) (wm_\<alpha> - 1)" by (rule get_anti_sequence_Past_le)
    also have "... \<le> sequence sv" using bm ge by simp
    finally show False using g by simp
  qed
  have gge: "sequence sv \<le> ?gas"
  proof (cases "sequence sv = beta_tp sv")
    case True thus ?thesis using get_anti_sequence_Past_floor by metis
  next
    case False
    hence gt: "beta_tp sv < sequence sv" using bm by simp
    have nb: "\<And>k. beta_tp sv < k \<Longrightarrow> k \<le> sequence sv \<Longrightarrow> k \<notin> set pseq"
    proof -
      fix k assume a: "beta_tp sv < k" and b: "k \<le> sequence sv"
      have "(proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>" using run a b by auto
      thus "k \<notin> set pseq" using inv by (auto simp: absent_below_def)
    qed
    have qle: "sequence sv \<le> wm_\<alpha> - 1"
    proof -
      have "(proj v, sequence sv) \<in> absent_below wm_\<alpha> ooov\<alpha>" using run gt by auto
      hence "sequence sv < wm_\<alpha>" by (simp add: absent_below_def)
      thus ?thesis by linarith
    qed
    show ?thesis by (rule get_anti_sequence_Past_complete[OF nb qle])
  qed
  have "?gas = sequence sv" using gle gge by simp
  thus ?thesis by (cases sv) (simp add: anti_pseq_fn_seq_def)
qed

lemma update_time_parked_wf_pre:
  assumes psort: "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) ps"
      and pready: "\<forall>s\<in>set ps. beta_tp s \<le> sequence s \<and> (\<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> ooov\<alpha>)"
      and pbeta:  "\<forall>s\<in>set ps. (v, beta_tp s) \<in> ooov\<beta>"
  shows "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) (fst (split_on_opt_time_passive Temporal.Past ps [] [] [] obs I))
       \<and> (\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Past ps [] [] [] obs I)). \<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> ooov\<alpha>)
       \<and> (\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Past ps [] [] [] obs I)). (v, beta_tp s) \<in> ooov\<beta>)"
proof -
  have C3: "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) (fst (split_on_opt_time_passive Temporal.Past ps [] [] [] obs I))"
    by (rule sorted_parked_still[OF psort])
  have C7: "\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Past ps [] [] [] obs I)). \<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> ooov\<alpha>"
    by (rule split_passive_old_run) (simp_all add: pready)
  have C8: "\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Past ps [] [] [] obs I)). (v, beta_tp s) \<in> ooov\<beta>"
    by (rule split_passive_old_beta\<beta>) (simp_all add: pbeta)
  show ?thesis using C3 C7 C8 by blast
qed

lemma update_sat_no_fire_Range:
  assumes p:  "\<not> new_output sat (Ranges.Range pa pb)"
      and c:  "\<not> new_output sat (Ranges.Range ca cb)"
      and g1: "lowest_tp sat \<le> lowest_out sat"
      and g3: "highest_out sat \<le> seq sat"
      and pr: "lowest_tp sat \<le> pa" "pa \<le> pb" "pb \<le> seq sat"
      and cr: "lowest_tp sat \<le> ca" "ca \<le> cb" "cb \<le> seq sat"
  shows "fst (update_sat Temporal.Past sat (Ranges.Range pa pb) (Ranges.Range ca cb)) = sat"
proof -
  have ovp: "overlapping (Ranges.Range pa pb) (Ranges.Range (lowest_tp sat) (seq sat)) = Ranges.Range pa pb"
    using pr by (auto simp: overlapping_def is_empty_def Min_atLeastAtMost_nat Max_atLeastAtMost_nat)
  have ovc: "overlapping (Ranges.Range ca cb) (Ranges.Range (lowest_tp sat) (seq sat)) = Ranges.Range ca cb"
    using cr by (auto simp: overlapping_def is_empty_def Min_atLeastAtMost_nat Max_atLeastAtMost_nat)
  have plo: "lowest_out sat \<le> pa" using p ovp by (auto simp: new_output_def)
  have chi: "cb \<le> highest_out sat" using c ovc by (auto simp: new_output_def)
  show ?thesis using plo chi g1 g3 pr cr by (cases sat) (simp add: update_sat_def Let_def min_def max_def)
qed

lemma update_time_parked_ready_live:
  assumes wf:    "wf_Sats Temporal.Past m proj I obs ooov\<alpha> ooov\<beta> v sats"
      and inv':  "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>}"
      and dist': "distinct pseq'"
      and pmax:  "parked_seq_maximal proj ooov\<alpha> v sats"
  shows "\<forall>s\<in>set (parked sats). (v, beta_tp s) \<in> ooov\<beta> \<and> sequence s = up (get_pseq Temporal.Past (beta_tp s) pseq')"
proof
  fix s assume sin: "s \<in> set (parked sats)"
  have b: "(v, beta_tp s) \<in> ooov\<beta>" using wf sin by (simp add: wf_Sats_Past_def)
  have run: "\<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> ooov\<alpha>" using wf sin by (simp add: wf_Sats_Past_def)
  have tpS: "beta_tp s \<le> sequence s" and mx: "(proj v, sequence s + 1) \<notin> ooov\<alpha>"
    using pmax sin by (simp_all add: parked_seq_maximal_def)
  have run': "\<forall>k. beta_tp s < k \<and> k \<le> sequence s \<longrightarrow> (proj v, k) \<in> ooov\<alpha>" using run by auto
  have lower: "sequence s \<le> up (get_pseq Temporal.Past (beta_tp s) pseq')"
    by (rule get_pseq_run_complete[where proj=proj and v=v, OF inv' dist' run'])
  have upper: "up (get_pseq Temporal.Past (beta_tp s) pseq') \<le> sequence s"
  proof (rule ccontr)
    assume "\<not> up (get_pseq Temporal.Past (beta_tp s) pseq') \<le> sequence s"
    hence ge: "sequence s + 1 \<le> up (get_pseq Temporal.Past (beta_tp s) pseq')" by simp
    have "beta_tp s < sequence s + 1" using tpS by simp
    from get_pseq_run_alpha[where proj=proj and v=v, OF inv' this ge] have "(proj v, sequence s + 1) \<in> ooov\<alpha>" .
    thus False using mx by simp
  qed
  show "(v, beta_tp s) \<in> ooov\<beta> \<and> sequence s = up (get_pseq Temporal.Past (beta_tp s) pseq')"
    using b lower upper by simp
qed

lemma update_time_sats_parked_wf_live:
  assumes wf:    "wf_Sats Temporal.Past m proj I obs ooov\<alpha> ooov\<beta> v sats"
      and pmax:  "parked_seq_maximal proj ooov\<alpha> v sats"
  shows "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) (fst (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I))
       \<and> (\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I)). \<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> ooov\<alpha>)
       \<and> (\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I)). (v, beta_tp s) \<in> ooov\<beta>)"
proof -
  have pC3: "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) (parked sats)" using wf by (simp add: wf_Sats_Past_def)
  have pC8: "\<forall>s\<in>set (parked sats). (v, beta_tp s) \<in> ooov\<beta>" using wf by (simp add: wf_Sats_Past_def)
  have C3: "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) (fst (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I))"
    by (rule sorted_parked_still[OF pC3])
  have ready: "\<forall>s\<in>set (parked sats). beta_tp s \<le> sequence s \<and> (\<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> ooov\<alpha>)"
  proof
    fix s assume sin: "s \<in> set (parked sats)"
    have "\<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> ooov\<alpha>" using wf sin by (simp add: wf_Sats_Past_def)
    moreover have "beta_tp s \<le> sequence s" using pmax sin by (simp add: parked_seq_maximal_def)
    ultimately show "beta_tp s \<le> sequence s \<and> (\<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> ooov\<alpha>)" by blast
  qed
  have C7: "\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I)). \<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> ooov\<alpha>"
    by (rule split_passive_old_run) (simp_all add: ready)
  have C8: "\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I)). (v, beta_tp s) \<in> ooov\<beta>"
    by (rule split_passive_old_beta\<beta>) (simp_all add: pC8)
  show ?thesis using C3 C7 C8 by blast
qed

lemma update_time_sats_kept_wf_live:
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats Temporal.Past m proj I obs ooov\<alpha> ooov\<beta> v sats"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and amax:  "active_seq_maximal proj ooov\<alpha> v sats"
  shows "(\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I)). wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v s)
       \<and> sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (fst (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I))
       \<and> \<not> overlap (fst (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I)) Temporal.Past
       \<and> (\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I)). sat_endpoints_ok I obs' s)"
proof -
  have aC1: "\<forall>s\<in>set (active sats). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s" using wf by (simp add: wf_Sats_Past_def)
  have aC2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (active sats)" using wf by (simp add: wf_Sats_Past_def)
  have aC4: "\<not> overlap (active sats) Temporal.Past" using wf by (simp add: wf_Sats_Past_def)
  have aC6: "\<forall>s\<in>set (active sats). sat_endpoints_ok I obs s" using wf by (simp add: wf_Sats_Past_def)
  have aC9: "\<forall>s\<in>set (active sats). \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>" using wf by (simp add: wf_Sats_Past_def)
  have aSM: "\<forall>s\<in>set (active sats). (proj v, seq s + 1) \<notin> ooov\<alpha>" using amax by (simp add: active_seq_maximal_def)
  have sats0wf: "\<forall>s\<in>set (active sats). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s \<and> sat_endpoints_ok I obs s
                  \<and> (\<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>) \<and> (proj v, seq s + 1) \<notin> ooov\<alpha>"
    using aC1 aC6 aC9 aSM by blast
  have keptupd_wf: "\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I)) \<union> set (fst (snd (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I))). wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v s"
    by (rule split_active_time_wf[where proj=proj and v=v, OF wfobs obs' notlit tslo tshi sats0wf]) auto
  have kept_wf: "\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I)). wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v s"
    using keptupd_wf by blast
  have keptupd_eok: "\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I)) \<union> set (fst (snd (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I))). sat_endpoints_ok I obs' s"
    by (rule split_active_time_eok[where proj=proj and v=v, OF wfobs obs' notlit tslo tshi sats0wf]) auto
  have kept_eok: "\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I)). sat_endpoints_ok I obs' s"
    using keptupd_eok by blast
  have keq: "fst (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I)
             = filter (\<lambda>e. \<not> (new_output e (qual_band I obs' (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                              \<or> new_output e (qual_band I obs' (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))) (active sats)"
    by (rule split_active_kept_sublist)
  have kept_sorted: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (fst (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I))"
    unfolding keq by (rule sorted_wrt_filter_keep[OF aC2])
  have ga: "sorted_wrt (\<lambda>a b. highest_out a + 1 < lowest_out b) (active sats)"
    by (rule out_gap_sorted[OF aC1 aC2 aC4 wfobs])
  have gf: "sorted_wrt (\<lambda>a b. highest_out a + 1 < lowest_out b)
              (filter (\<lambda>e. \<not> (new_output e (qual_band I obs' (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                              \<or> new_output e (qual_band I obs' (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))) (active sats))"
    by (rule sorted_wrt_filter_keep[OF ga])
  have kept_nov: "\<not> overlap (fst (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I)) Temporal.Past"
    unfolding keq by (rule out_gap_imp_no_overlap[OF kept_wf[unfolded keq] gf])
  show ?thesis using kept_wf kept_sorted kept_nov kept_eok by blast
qed

lemma update_time_sats_updates_wf_live:
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats Temporal.Past m proj I obs ooov\<alpha> ooov\<beta> v sats"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and amax:  "active_seq_maximal proj ooov\<alpha> v sats"
      and pmax:  "parked_seq_maximal proj ooov\<alpha> v sats"
      and inv':  "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>}"
      and dist': "distinct pseq'"
  shows "\<forall>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I))
               @ fst (snd (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I))).
           wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v s \<and> sat_endpoints_ok I obs' s"
proof -
  have aC1: "\<forall>s\<in>set (active sats). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s" using wf by (simp add: wf_Sats_Past_def)
  have aC6: "\<forall>s\<in>set (active sats). sat_endpoints_ok I obs s" using wf by (simp add: wf_Sats_Past_def)
  have aC9: "\<forall>s\<in>set (active sats). \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>" using wf by (simp add: wf_Sats_Past_def)
  have aSM: "\<forall>s\<in>set (active sats). (proj v, seq s + 1) \<notin> ooov\<alpha>" using amax by (simp add: active_seq_maximal_def)
  have sats0wf: "\<forall>s\<in>set (active sats). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s \<and> sat_endpoints_ok I obs s
                  \<and> (\<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>) \<and> (proj v, seq s + 1) \<notin> ooov\<alpha>"
    using aC1 aC6 aC9 aSM by blast
  have updated_wf: "\<forall>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I))). wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v s"
    using split_active_time_wf[where proj=proj and v=v, OF wfobs obs' notlit tslo tshi sats0wf, of "[]" "[]" "[]"] by auto
  have updated_eok: "\<forall>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I))). sat_endpoints_ok I obs' s"
    using split_active_time_eok[where proj=proj and v=v, OF wfobs obs' notlit tslo tshi sats0wf, of "[]" "[]" "[]"] by auto
  have Sobs': "wf_obs_seq obs'" unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  have ready': "\<forall>s\<in>set (parked sats). (v, beta_tp s) \<in> ooov\<beta> \<and> sequence s = up (get_pseq Temporal.Past (beta_tp s) pseq')"
    by (rule update_time_parked_ready_live[OF wf inv' dist' pmax])
  have unparked_wf: "\<forall>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I))). wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v s"
    by (rule split_passive_new_wf[where proj=proj and v=v, OF Sobs' inv' dist' ready']) simp
  have unparked_eok: "\<forall>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I))). sat_endpoints_ok I obs' s"
    by (rule split_passive_new_eok) simp
  show ?thesis using updated_wf updated_eok unparked_wf unparked_eok by auto
qed

lemma dead_tp_within_cluster_sat:
  assumes wfobs: "wf_obs_seq obs"
      and fin: "finite S" and ne: "S \<noteq> {}"
      and alive: "\<forall>e\<in>S. live_tp m I obs (highest_tp e)"
      and jlo: "Min (lowest_tp ` S) \<le> j"
      and jdead: "\<not> live_tp m I obs j"
  shows "\<exists>e\<in>S. lowest_tp e \<le> j \<and> j \<le> highest_tp e"
proof -
  have "Min (lowest_tp ` S) \<in> lowest_tp ` S" using fin ne by simp
  then obtain e where e: "e \<in> S" and elo: "lowest_tp e = Min (lowest_tp ` S)" by auto
  have aelive: "live_tp m I obs (highest_tp e)" using alive e by simp
  have jle: "j \<le> highest_tp e"
  proof (rule ccontr)
    assume "\<not> j \<le> highest_tp e"
    hence hle: "highest_tp e \<le> j" by simp
    have "live_tp m I obs j" by (rule live_tp_upward[OF wfobs hle aelive])
    thus False using jdead by simp
  qed
  have "lowest_tp e \<le> j" using elo jlo by simp
  thus ?thesis using e jle by blast
qed

lemma update_time_union_cover_live:
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats Temporal.Past m proj I obs ooov\<alpha> ooov\<beta> v sats"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and pmax:  "parked_seq_maximal proj ooov\<alpha> v sats"
      and inv':  "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>}"
      and dist': "distinct pseq'"
  shows "\<forall>j q. (v, q, j) \<in> SEQ proj ooov\<alpha> (live_verdicts m I obs ooov\<beta>) \<longrightarrow> tp_qualifies I obs' j q \<longrightarrow>
           (\<exists>e \<in> set (fst (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I))
                 \<union> set (fst (snd (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I)))
                 \<union> set (fst (snd (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I))).
                lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
proof (intro allI impI)
  fix j q assume seqL: "(v, q, j) \<in> SEQ proj ooov\<alpha> (live_verdicts m I obs ooov\<beta>)"
    and ir: "tp_qualifies I obs' j q"
  let ?kept = "fst (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I)"
  let ?updated = "fst (snd (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I))"
  let ?unparked = "fst (snd (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I))"
  have livej: "live_tp m I obs j" using seqL by (auto simp: SEQ_def live_verdicts_def)
  have bj: "(v, j) \<in> ooov\<beta>" using seqL by (auto simp: SEQ_def live_verdicts_def)
  have actj: "active_beta proj ooov\<alpha> ooov\<beta> I obs' v j" using seqL ir by (auto simp: active_beta_def SEQ_def live_verdicts_def)
  have wfobs': "wf_obs_seq obs'"
    unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  have triv: "(v, j, j) \<in> SEQ proj ooov\<alpha> (live_verdicts m I obs ooov\<beta>)" using bj livej by (auto simp: SEQ_def live_verdicts_def)
  from wf[unfolded wf_Sats_Past_def] have C5: "\<forall>i' j'. (v, i', j') \<in> SEQ proj ooov\<alpha> (live_verdicts m I obs ooov\<beta>) \<longrightarrow>
      (if \<exists>i''. (v, i'', j') \<in> SEQ proj ooov\<alpha> (live_verdicts m I obs ooov\<beta>) \<and> tp_qualifies I obs j' i''
       then \<exists>s\<in>set (active sats). j' \<in> {lowest_tp s..highest_tp s}
       else \<exists>s\<in>set (parked sats). beta_tp s = j')" by blast
  show "\<exists>e \<in> set ?kept \<union> set ?unparked \<union> set ?updated. lowest_tp e \<le> j \<and> j \<le> highest_tp e"
  proof (cases "\<exists>i''. (v, i'', j) \<in> SEQ proj ooov\<alpha> (live_verdicts m I obs ooov\<beta>) \<and> tp_qualifies I obs j i''")
    case True
    have "\<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}" using C5[rule_format, OF triv] True by simp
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
    have "\<exists>s\<in>set (parked sats). beta_tp s = j" using C5[rule_format, OF triv] False by simp
    then obtain s0 where s0: "s0 \<in> set (parked sats)" and bt: "beta_tp s0 = j" by blast
    have rdy: "(v, beta_tp s0) \<in> ooov\<beta> \<and> sequence s0 = up (get_pseq Temporal.Past (beta_tp s0) pseq')"
      using update_time_parked_ready_live[OF wf inv' dist' pmax] s0 by blast
    have seqr: "sequence s0 = up (get_pseq Temporal.Past (beta_tp s0) pseq')" using rdy by simp
    have actj': "active_beta proj ooov\<alpha> ooov\<beta> I obs' v (beta_tp s0)" using actj bt by simp
    from active_beta_imp_fires[where proj=proj and v=v, OF inv' dist' seqr actj' wfobs'] obtain sat_val ov
      where fires: "compute_sat Temporal.Past (beta_tp s0) I obs' [beta_tp s0 ..< Suc (sequence s0)] = (Inr sat_val, ov)" by blast
    have covin: "sat_val \<in> set ?unparked" by (rule split_passive_new_covers[OF s0 fires])
    have satreg: "lowest_tp sat_val = j \<and> highest_tp sat_val = j"
      using compute_sat_Inr_shape[OF fires] bt by simp
    show ?thesis using covin satreg by auto
  qed
qed

lemma update_sats_time_all_alive:
  assumes aalive: "\<forall>s\<in>set (active sats). alive_act fr I obs_ref s"
      and palive: "\<forall>s\<in>set (parked sats). alive_park fr I obs_ref s"
  shows "(\<forall>s\<in>set (active (fst (update_sats_time Temporal.Past sats obs' I))). alive_act fr I obs_ref s)
       \<and> (\<forall>s\<in>set (parked (fst (update_sats_time Temporal.Past sats obs' I))). alive_park fr I obs_ref s)"
proof -
  let ?kept = "fst (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I)"
  let ?updated = "fst (snd (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I))"
  let ?unparked = "fst (snd (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I))"
  let ?stillparked = "fst (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I)"
  let ?new_active = "fst (apply_updates_list Temporal.Past ?kept (?unparked @ ?updated) [])"
  have result_eq: "fst (update_sats_time Temporal.Past sats obs' I) = Sats ?new_active ?stillparked"
    by (simp add: update_sats_time_def Let_def split: prod.split)
  have nae: "?new_active = foldl (\<lambda>A x. fst (insert_into_active_inner Temporal.Past A x False)) ?kept (?unparked @ ?updated)"
    by (rule apply_updates_list_fst)
  have ku_reg: "\<forall>s\<in>set ?kept \<union> set ?updated. \<exists>a\<in>set (active sats). highest_tp s = highest_tp a"
  proof
    fix s assume "s \<in> set ?kept \<union> set ?updated"
    then obtain a where a: "a \<in> set (active sats)"
      and seqe: "s = (if new_output a (qual_band I obs' (lowest_tp a) (Ranges.Range (lowest_tp a) (seq a))) \<or> new_output a (qual_band I obs' (highest_tp a) (Ranges.Range (lowest_tp a) (seq a)))
                     then fst (update_sat Temporal.Past a (qual_band I obs' (lowest_tp a) (Ranges.Range (lowest_tp a) (seq a))) (qual_band I obs' (highest_tp a) (Ranges.Range (lowest_tp a) (seq a)))) else a)"
      using split_active_set[of "active sats" "[]" "[]" "[]" obs' I] by auto
    show "\<exists>a\<in>set (active sats). highest_tp s = highest_tp a"
      using a seqe by (auto simp: update_sat_geom split: if_splits)
  qed
  have ku_alive: "\<forall>s\<in>set ?kept \<union> set (?unparked @ ?updated). alive_act fr I obs_ref s"
  proof
    fix s assume sin: "s \<in> set ?kept \<union> set (?unparked @ ?updated)"
    show "alive_act fr I obs_ref s"
    proof (cases "s \<in> set ?unparked")
      case True
      then obtain s0 ov where s0: "s0 \<in> set (parked sats)"
        and cs: "compute_sat Temporal.Past (beta_tp s0) I obs' [beta_tp s0 ..< Suc (sequence s0)] = (Inr s, ov)"
        using split_passive_new_set[of "parked sats" "[]" "[]" "[]"] by auto
      have ht: "highest_tp s = beta_tp s0" using compute_sat_Inr_shape[OF cs] by auto
      have "alive_park fr I obs_ref s0" using palive s0 by simp
      thus ?thesis using ht by (simp add: alive_act_def alive_park_def)
    next
      case False
      with sin have "s \<in> set ?kept \<union> set ?updated" by auto
      then obtain a where a: "a \<in> set (active sats)" and reg: "highest_tp s = highest_tp a"
        using ku_reg by blast
      have "alive_act fr I obs_ref a" using aalive a by simp
      thus ?thesis using reg by (simp add: alive_act_def)
    qed
  qed
  have kept_al: "\<forall>s\<in>set ?kept. alive_act fr I obs_ref s" using ku_alive by auto
  have upd_al: "\<forall>x\<in>set (?unparked @ ?updated). alive_act fr I obs_ref x" using ku_alive by auto
  have alive_new: "\<forall>s\<in>set ?new_active. alive_act fr I obs_ref s"
    unfolding nae by (rule foldl_insert_active_alive[OF kept_al upd_al])
  have alive_stillp: "\<forall>s\<in>set ?stillparked. alive_park fr I obs_ref s"
  proof
    fix s assume "s \<in> set ?stillparked"
    hence "beta_tp s \<in> set (map beta_tp ?stillparked)" by simp
    also have "set (map beta_tp ?stillparked) \<subseteq> beta_tp ` set (parked sats)"
      unfolding split_passive_old_beta by auto
    finally have "beta_tp s \<in> beta_tp ` set (parked sats)" .
    then obtain p where p: "p \<in> set (parked sats)" and bt: "beta_tp p = beta_tp s" by auto
    have "alive_park fr I obs_ref p" using palive p by simp
    thus "alive_park fr I obs_ref s" using bt by (simp add: alive_park_def)
  qed
  show ?thesis using result_eq alive_new alive_stillp by simp
qed

lemma update_sats_time_pieces_alive:
  assumes aalive: "\<forall>s\<in>set (active sats). alive_act fr I obs_ref s"
      and palive: "\<forall>s\<in>set (parked sats). alive_park fr I obs_ref s"
  shows "\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I))
            \<union> set (fst (snd (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I))
                @ fst (snd (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I))). alive_act fr I obs_ref s"
proof -
  let ?kept = "fst (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I)"
  let ?updated = "fst (snd (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I))"
  let ?unparked = "fst (snd (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I))"
  have ku_reg: "\<forall>s\<in>set ?kept \<union> set ?updated. \<exists>a\<in>set (active sats). highest_tp s = highest_tp a"
  proof
    fix s assume "s \<in> set ?kept \<union> set ?updated"
    then obtain a where a: "a \<in> set (active sats)"
      and seqe: "s = (if new_output a (qual_band I obs' (lowest_tp a) (Ranges.Range (lowest_tp a) (seq a))) \<or> new_output a (qual_band I obs' (highest_tp a) (Ranges.Range (lowest_tp a) (seq a)))
                     then fst (update_sat Temporal.Past a (qual_band I obs' (lowest_tp a) (Ranges.Range (lowest_tp a) (seq a))) (qual_band I obs' (highest_tp a) (Ranges.Range (lowest_tp a) (seq a)))) else a)"
      using split_active_set[of "active sats" "[]" "[]" "[]" obs' I] by auto
    show "\<exists>a\<in>set (active sats). highest_tp s = highest_tp a"
      using a seqe by (auto simp: update_sat_geom split: if_splits)
  qed
  show "\<forall>s\<in>set ?kept \<union> set (?unparked @ ?updated). alive_act fr I obs_ref s"
  proof
    fix s assume sin: "s \<in> set ?kept \<union> set (?unparked @ ?updated)"
    show "alive_act fr I obs_ref s"
    proof (cases "s \<in> set ?unparked")
      case True
      then obtain s0 ov where s0: "s0 \<in> set (parked sats)"
        and cs: "compute_sat Temporal.Past (beta_tp s0) I obs' [beta_tp s0 ..< Suc (sequence s0)] = (Inr s, ov)"
        using split_passive_new_set[of "parked sats" "[]" "[]" "[]"] by auto
      have ht: "highest_tp s = beta_tp s0" using compute_sat_Inr_shape[OF cs] by auto
      have "alive_park fr I obs_ref s0" using palive s0 by simp
      thus ?thesis using ht by (simp add: alive_act_def alive_park_def)
    next
      case False
      with sin have "s \<in> set ?kept \<union> set ?updated" by auto
      then obtain a where a: "a \<in> set (active sats)" and reg: "highest_tp s = highest_tp a"
        using ku_reg by blast
      have "alive_act fr I obs_ref a" using aalive a by simp
      thus ?thesis using reg by (simp add: alive_act_def)
    qed
  qed
qed

lemma wf_Sats_update_sats_time_live:
  assumes wf:     "wf_Sats Temporal.Past m proj I obs ooov\<alpha> ooov\<beta> v sats"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and wfobs:  "wf_obs_seq obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and seqmax: "active_seq_maximal proj ooov\<alpha> v sats"
      and pseqmax: "parked_seq_maximal proj ooov\<alpha> v sats"
      and inv':   "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>}"
      and dist':  "distinct pseq'"
      and exJ:    "\<And>j. j < m \<Longrightarrow> snd (approximate_ts j obs) = enat (fst (approximate_ts j obs))"
      and exFr:   "0 < m \<Longrightarrow> snd (approximate_ts m obs) = enat (fst (approximate_ts m obs))"
  shows "wf_Sats Temporal.Past m proj I obs' ooov\<alpha> ooov\<beta> v (fst (update_sats_time Temporal.Past sats obs' I))"
proof -
  let ?kept = "fst (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I)"
  let ?updated = "fst (snd (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I))"
  let ?unparked = "fst (snd (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I))"
  let ?stillparked = "fst (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I)"
  let ?new_active = "fst (apply_updates_list Temporal.Past ?kept (?unparked @ ?updated) [])"
  have Sobs': "wf_obs_seq obs'" unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  have result_eq: "fst (update_sats_time Temporal.Past sats obs' I) = Sats ?new_active ?stillparked"
    by (simp add: update_sats_time_def Let_def split: prod.split)
  have nae: "?new_active = foldl (\<lambda>A x. fst (insert_into_active_inner Temporal.Past A x False)) ?kept (?unparked @ ?updated)"
    by (rule apply_updates_list_fst)
  have lvbridge: "live_verdicts m I obs' ooov\<beta> = live_verdicts m I obs ooov\<beta>"
    unfolding obs' live_verdicts_def using live_tp_obs_insert_eq[OF wfobs notlit tslo tshi exJ exFr] by auto
  have p3: "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) ?stillparked"
    and p7: "\<forall>s\<in>set ?stillparked. \<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> ooov\<alpha>"
    and p8: "\<forall>s\<in>set ?stillparked. (v, beta_tp s) \<in> ooov\<beta>"
    using update_time_sats_parked_wf_live[OF wf pseqmax] by blast+
  have kc1: "\<forall>s\<in>set ?kept. wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v s"
    and kc2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) ?kept"
    and kc4: "\<not> overlap ?kept Temporal.Past"
    and kc6: "\<forall>s\<in>set ?kept. sat_endpoints_ok I obs' s"
    using update_time_sats_kept_wf_live[OF wfobs wf obs' notlit tslo tshi seqmax] by blast+
  have uwf: "\<forall>s\<in>set (?unparked @ ?updated). wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v s \<and> sat_endpoints_ok I obs' s"
    using update_time_sats_updates_wf_live[OF wfobs wf obs' notlit tslo tshi seqmax pseqmax inv' dist'] by blast
  have src_sorted: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (active sats)"
    using wf by (simp add: wf_Sats_Past_def)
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
  have wf_lh: "\<forall>s\<in>set ?kept \<union> set ?updated \<union> set ?unparked. lowest_tp s \<le> highest_tp s"
    using kc1 uwf by (auto simp: wf_Sat_Past_unfold)
  have nopart: "\<forall>a\<in>set ?kept \<union> set (?unparked @ ?updated). \<forall>b\<in>set ?kept \<union> set (?unparked @ ?updated).
       highest_tp a < lowest_tp b \<or> highest_tp b < lowest_tp a
     \<or> (lowest_tp a \<le> lowest_tp b \<and> highest_tp b \<le> highest_tp a)
     \<or> (lowest_tp b \<le> lowest_tp a \<and> highest_tp a \<le> highest_tp b)"
    by (rule nopart_from_pieces[OF ku_reg src_sorted unp_pts wf_lh])
  have ucovL: "\<forall>j q. (v, q, j) \<in> SEQ proj ooov\<alpha> (live_verdicts m I obs ooov\<beta>) \<longrightarrow> tp_qualifies I obs' j q \<longrightarrow>
       (\<exists>e\<in>set ?kept \<union> set ?unparked \<union> set ?updated. lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
    using update_time_union_cover_live[OF wfobs wf obs' notlit tslo tshi pseqmax inv' dist'] by blast
  have aaliveIn: "\<forall>s\<in>set (active sats). alive_act m I obs s"
    using wf by (simp add: wf_Sats_Past_def alive_act_def)
  have paliveIn: "\<forall>s\<in>set (parked sats). alive_park m I obs s"
    using wf by (simp add: wf_Sats_Past_def alive_park_def)
  have pieces_alive: "\<forall>s\<in>set ?kept \<union> set (?unparked @ ?updated). live_tp m I obs (highest_tp s)"
    using update_sats_time_pieces_alive[OF aaliveIn paliveIn] by (simp add: alive_act_def)
  have coverH: "\<And>Css'. cl_inv proj I obs' ooov\<alpha> ooov\<beta> v Css' \<Longrightarrow> \<Union> (set Css') = set ?kept \<union> set (?unparked @ ?updated) \<Longrightarrow>
       (\<forall>S\<in>set Css'. \<forall>j q. Min (lowest_tp ` S) \<le> j \<longrightarrow> j \<le> Max (highest_tp ` S) \<longrightarrow> (v,q,j) \<in> SEQ proj ooov\<alpha> ooov\<beta>
           \<longrightarrow> tp_qualifies I obs' j q \<longrightarrow> (\<exists>e\<in>S. lowest_tp e \<le> j \<and> j \<le> highest_tp e))"
  proof -
    fix Css' assume clinv: "cl_inv proj I obs' ooov\<alpha> ooov\<beta> v Css'"
      and un: "\<Union> (set Css') = set ?kept \<union> set (?unparked @ ?updated)"
    show "\<forall>S\<in>set Css'. \<forall>j q. Min (lowest_tp ` S) \<le> j \<longrightarrow> j \<le> Max (highest_tp ` S) \<longrightarrow> (v,q,j) \<in> SEQ proj ooov\<alpha> ooov\<beta>
           \<longrightarrow> tp_qualifies I obs' j q \<longrightarrow> (\<exists>e\<in>S. lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
    proof (intro ballI allI impI)
      fix S j q assume S: "S \<in> set Css'" and jlo: "Min (lowest_tp ` S) \<le> j" and jhi: "j \<le> Max (highest_tp ` S)"
        and sq: "(v,q,j) \<in> SEQ proj ooov\<alpha> ooov\<beta>" and ir: "tp_qualifies I obs' j q"
      show "\<exists>e\<in>S. lowest_tp e \<le> j \<and> j \<le> highest_tp e"
      proof (cases "live_tp m I obs j")
        case True
        have sqL: "(v,q,j) \<in> SEQ proj ooov\<alpha> (live_verdicts m I obs ooov\<beta>)" using sq True by (simp add: SEQ_live_iff)
        from ucovL sqL ir obtain e where eU: "e \<in> set ?kept \<union> set ?unparked \<union> set ?updated"
          and je: "lowest_tp e \<le> j \<and> j \<le> highest_tp e" by blast
        have eUC: "e \<in> \<Union> (set Css')" using eU un by auto
        from eUC obtain S' where S': "S' \<in> set Css'" and eS': "e \<in> S'" by blast
        have finS': "finite S'" using clinv S' by (auto simp: cl_inv_def)
        have jlo': "Min (lowest_tp ` S') \<le> j" using eS' finS' je by (meson Min_le finite_imageI imageI le_trans)
        have jhi': "j \<le> Max (highest_tp ` S')" using eS' finS' je by (meson Max_ge finite_imageI imageI le_trans)
        have tpsep: "\<forall>a b. a < b \<longrightarrow> b < length Css' \<longrightarrow> Max (highest_tp`(Css'!a)) < Min (lowest_tp`(Css'!b))"
          using clinv unfolding cl_inv_def by blast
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
        thus ?thesis using eS' je by blast
      next
        case False
        have finS: "finite S" using clinv S by (auto simp: cl_inv_def)
        have neS: "S \<noteq> {}" using clinv S by (auto simp: cl_inv_def)
        have aliveS: "\<forall>e\<in>S. live_tp m I obs (highest_tp e)"
        proof
          fix e assume "e \<in> S"
          hence "e \<in> set ?kept \<union> set (?unparked @ ?updated)" using S un by auto
          thus "live_tp m I obs (highest_tp e)" using pieces_alive by auto
        qed
        show ?thesis by (rule dead_tp_within_cluster_sat[OF wfobs finS neS aliveS jlo False])
      qed
    qed
  qed
  have a1: "\<forall>s\<in>set ?new_active. wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v s"
    and a2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) ?new_active"
    and a4: "\<not> overlap ?new_active Temporal.Past"
    and a6: "\<forall>s\<in>set ?new_active. sat_endpoints_ok I obs' s"
    using fold_preserves_active_wf[where ooov\<alpha> = ooov\<alpha>, OF Sobs' kc1 kc2 kc4 kc6 uwf nopart coverH] by blast+
  from wf[unfolded wf_Sats_Past_def] have C5in: "\<forall>i j. (v, i, j) \<in> SEQ proj ooov\<alpha> (live_verdicts m I obs ooov\<beta>) \<longrightarrow>
      (if \<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> (live_verdicts m I obs ooov\<beta>) \<and> tp_qualifies I obs j i'
       then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
       else \<exists>s\<in>set (parked sats). beta_tp s = j)" by blast
  have C5: "\<forall>i j. (v, i, j) \<in> SEQ proj ooov\<alpha> (live_verdicts m I obs ooov\<beta>) \<longrightarrow>
      (if \<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> (live_verdicts m I obs ooov\<beta>) \<and> tp_qualifies I obs' j i'
       then \<exists>s\<in>set ?new_active. j \<in> {lowest_tp s..highest_tp s}
       else \<exists>s\<in>set ?stillparked. beta_tp s = j)"
  proof (intro allI impI)
    fix i j assume seqij: "(v, i, j) \<in> SEQ proj ooov\<alpha> (live_verdicts m I obs ooov\<beta>)"
    have livej: "live_tp m I obs j" using seqij by (auto simp: SEQ_def live_verdicts_def)
    have bjL: "(v, j) \<in> live_verdicts m I obs ooov\<beta>" using seqij by (auto simp: SEQ_def)
    have triv: "(v, j, j) \<in> SEQ proj ooov\<alpha> (live_verdicts m I obs ooov\<beta>)" using bjL by (auto simp: SEQ_def)
    show "if \<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> (live_verdicts m I obs ooov\<beta>) \<and> tp_qualifies I obs' j i'
          then \<exists>s\<in>set ?new_active. j \<in> {lowest_tp s..highest_tp s}
          else \<exists>s\<in>set ?stillparked. beta_tp s = j"
    proof (cases "\<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> (live_verdicts m I obs ooov\<beta>) \<and> tp_qualifies I obs' j i'")
      case True
      then obtain i' where i': "(v, i', j) \<in> SEQ proj ooov\<alpha> (live_verdicts m I obs ooov\<beta>)" "tp_qualifies I obs' j i'" by blast
      from ucovL i' obtain e where e: "e \<in> set ?kept \<union> set ?unparked \<union> set ?updated"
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
      have noi: "\<not> (\<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> (live_verdicts m I obs ooov\<beta>) \<and> tp_qualifies I obs j i')"
      proof
        assume "\<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> (live_verdicts m I obs ooov\<beta>) \<and> tp_qualifies I obs j i'"
        then obtain i' where si: "(v, i', j) \<in> SEQ proj ooov\<alpha> (live_verdicts m I obs ooov\<beta>)" and iri: "tp_qualifies I obs j i'" by blast
        have "tp_qualifies I obs' j i'" using iri unfolding obs' by (rule approximation_obs_mono[OF wfobs notlit tslo tshi])
        with si False show False by blast
      qed
      have "\<exists>s\<in>set (parked sats). beta_tp s = j" using C5in[rule_format, OF triv] noi by simp
      then obtain s0 where s0: "s0 \<in> set (parked sats)" and bt: "beta_tp s0 = j" by blast
      have rdy: "(v, beta_tp s0) \<in> ooov\<beta> \<and> sequence s0 = up (get_pseq Temporal.Past (beta_tp s0) pseq')"
        using update_time_parked_ready_live[OF wf inv' dist' pseqmax] s0 by blast
      have bj0: "(v, beta_tp s0) \<in> ooov\<beta>" and seqr: "sequence s0 = up (get_pseq Temporal.Past (beta_tp s0) pseq')" using rdy by simp_all
      have notfire: "\<not> (\<exists>sat_val ov. compute_sat Temporal.Past (beta_tp s0) I obs' [beta_tp s0 ..< Suc (sequence s0)] = (Inr sat_val, ov))"
      proof
        assume "\<exists>sat_val ov. compute_sat Temporal.Past (beta_tp s0) I obs' [beta_tp s0 ..< Suc (sequence s0)] = (Inr sat_val, ov)"
        then obtain sat_val ov where csInr: "compute_sat Temporal.Past (beta_tp s0) I obs' [beta_tp s0 ..< Suc (sequence s0)] = (Inr sat_val, ov)" by blast
        have ab: "active_beta proj ooov\<alpha> ooov\<beta> I obs' v (beta_tp s0)"
          by (rule fires_imp_active[where proj = proj and v = v, OF inv' bj0 seqr csInr])
        from ab obtain i'' where "(v, i'', beta_tp s0) \<in> SEQ proj ooov\<alpha> ooov\<beta>" and "tp_qualifies I obs' (beta_tp s0) i''"
          by (auto simp: active_beta_def)
        hence "(v, i'', j) \<in> SEQ proj ooov\<alpha> (live_verdicts m I obs ooov\<beta>) \<and> tp_qualifies I obs' j i''"
          using bt livej by (auto simp: SEQ_def live_verdicts_def)
        thus False using False by blast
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
    using wf by (simp add: wf_Sats_Past_def)
  have ku_live: "\<forall>s\<in>set ?kept \<union> set ?updated. \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>"
  proof
    fix s assume "s \<in> set ?kept \<union> set ?updated"
    then obtain a where a: "a \<in> set (active sats)"
      and seqe: "s = (if new_output a (qual_band I obs' (lowest_tp a) (Ranges.Range (lowest_tp a) (seq a))) \<or> new_output a (qual_band I obs' (highest_tp a) (Ranges.Range (lowest_tp a) (seq a)))
                     then fst (update_sat Temporal.Past a (qual_band I obs' (lowest_tp a) (Ranges.Range (lowest_tp a) (seq a))) (qual_band I obs' (highest_tp a) (Ranges.Range (lowest_tp a) (seq a)))) else a)"
      using split_active_set[of "active sats" "[]" "[]" "[]" obs' I] by auto
    have alt: "lowest_tp a \<le> lowest_out a" using a wf by (auto simp: wf_Sats_Past_def wf_Sat_def wf_Sat_pre_def)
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
  have outalive: "(\<forall>s\<in>set (active (fst (update_sats_time Temporal.Past sats obs' I))). alive_act m I obs s)
       \<and> (\<forall>s\<in>set (parked (fst (update_sats_time Temporal.Past sats obs' I))). alive_park m I obs s)"
    by (rule update_sats_time_all_alive[OF aaliveIn paliveIn])
  have a10: "\<forall>s\<in>set ?new_active. live_tp m I obs' (highest_tp s)"
  proof
    fix s assume "s \<in> set ?new_active"
    hence "alive_act m I obs s" using outalive result_eq by simp
    hence "live_tp m I obs (highest_tp s)" by (simp add: alive_act_def)
    thus "live_tp m I obs' (highest_tp s)" unfolding obs' using live_tp_obs_insert_eq[OF wfobs notlit tslo tshi exJ exFr] by simp
  qed
  have a11: "\<forall>s\<in>set ?stillparked. live_tp m I obs' (beta_tp s)"
  proof
    fix s assume "s \<in> set ?stillparked"
    hence "alive_park m I obs s" using outalive result_eq by simp
    hence "live_tp m I obs (beta_tp s)" by (simp add: alive_park_def)
    thus "live_tp m I obs' (beta_tp s)" unfolding obs' using live_tp_obs_insert_eq[OF wfobs notlit tslo tshi exJ exFr] by simp
  qed
  show ?thesis unfolding result_eq
    by (simp only: wf_Sats_Past_def Sats.sel lvbridge)
       (intro conjI; (rule a1 | rule a2 | rule p3 | rule a4 | rule a6 | rule p7 | rule p8 | rule C5 | rule a9 | rule a10 | rule a11))
qed

lemma neg_reanti_idem_live:
  assumes wf:   "wf_Sats Temporal.Past m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v sats"
      and amax: "active_seq_maximal proj (absent_below wm_\<alpha> ooov\<alpha>) v sats"
      and pmax: "parked_seq_maximal proj (absent_below wm_\<alpha> ooov\<alpha>) v sats"
      and inv:  "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
  shows "Sats (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (wm_\<alpha> - 1)) (active sats))
              (map (\<lambda>sv. anti_pseq_fn_seq Temporal.Past sv pseq (wm_\<alpha> - 1)) (parked sats)) = sats"
proof -
  have A: "map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (wm_\<alpha> - 1)) (active sats) = active sats"
  proof (rule map_idI)
    fix s assume s: "s \<in> set (active sats)"
    have wfs: "wf_Sat Temporal.Past proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v s" using wf s unfolding wf_Sats_Past_def by blast
    have sm: "(proj v, seq s + 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>" using amax s unfolding active_seq_maximal_def by blast
    show "anti_pseq_fn_sat Temporal.Past s pseq (wm_\<alpha> - 1) = s" by (rule anti_pseq_fn_sat_idem[OF wfs sm inv])
  qed
  have P: "map (\<lambda>sv. anti_pseq_fn_seq Temporal.Past sv pseq (wm_\<alpha> - 1)) (parked sats) = parked sats"
  proof (rule map_idI)
    fix sv assume sv: "sv \<in> set (parked sats)"
    have run: "\<forall>k\<in>{beta_tp sv + 1 .. sequence sv}. (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>" using wf sv unfolding wf_Sats_Past_def by blast
    have bm: "beta_tp sv \<le> sequence sv" using pmax sv unfolding parked_seq_maximal_def by blast
    have sm: "(proj v, sequence sv + 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>" using pmax sv unfolding parked_seq_maximal_def by blast
    show "anti_pseq_fn_seq Temporal.Past sv pseq (wm_\<alpha> - 1) = sv" by (rule anti_pseq_fn_seq_idem[where proj=proj and v=v and wm_\<alpha>=wm_\<alpha> and ooov\<alpha>=ooov\<alpha>, OF run bm sm inv])
  qed
  show ?thesis using A P by (cases sats) simp
qed

lemma wf_Sats_Past_neg_comp_res:
  assumes wf:     "wf_Sats Temporal.Past m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v sats"
      and amax:   "active_seq_maximal proj (absent_below wm_\<alpha> ooov\<alpha>) v sats"
      and pmax:   "parked_seq_maximal proj (absent_below wm_\<alpha> ooov\<alpha>) v sats"
      and inv:    "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and wfobs:  "wf_obs_seq obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and exJ:    "\<And>j. j < m \<Longrightarrow> snd (approximate_ts j obs) = enat (fst (approximate_ts j obs))"
      and exFr:   "0 < m \<Longrightarrow> snd (approximate_ts m obs) = enat (fst (approximate_ts m obs))"
  shows "wf_Sats Temporal.Past m proj I obs' (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v
           (fst (neg_comp_res Temporal.Past tp sats obs' I pseq (wm_\<alpha> - 1)))"
proof -
  have nc: "neg_comp_res Temporal.Past tp sats obs' I pseq (wm_\<alpha> - 1) = update_sats_time Temporal.Past sats obs' I"
    using amax inv wf neg_reanti_idem_live pmax
    by (simp add: neg_comp_res_def Let_def neg_reanti_idem_live[OF wf amax pmax inv]) fastforce
  define pseq' where "pseq' = filter (\<lambda>k. (proj v, k) \<notin> ooov\<alpha>) [0..<wm_\<alpha>]"
  have inv': "set pseq' = {k. (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>}"
    by (auto simp: pseq'_def absent_below_def)
  have dist': "distinct pseq'" by (simp add: pseq'_def)
  show ?thesis
    unfolding nc by (rule wf_Sats_update_sats_time_live[OF wf obs' wfobs notlit tslo tshi amax pmax inv' dist' exJ exFr])
qed

lemma neg_comp_res_live_eq_update:
 assumes wf:     "wf_Sats Temporal.Past m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v sats"
      and amax:   "active_seq_maximal proj (absent_below wm_\<alpha> ooov\<alpha>) v sats"
      and pmax:   "parked_seq_maximal proj (absent_below wm_\<alpha> ooov\<alpha>) v sats"
      and invlive: "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> live_tp m I obs k}"
      and aalive: "\<forall>s\<in>set (active sats). live_tp m I obs (highest_tp s)"
      and palive: "\<forall>s\<in>set (parked sats). live_tp m I obs (beta_tp s)"
      and wfobs:  "wf_obs_seq obs"
  shows "neg_comp_res Temporal.Past tp sats obs' I pseq (wm_\<alpha> - 1) = update_sats_time Temporal.Past sats obs' I"
proof -
  define pseq_full where "pseq_full = sorted_list_of_set {k. (proj v, k) \<in> ooov\<alpha>}"
  have fin: "finite {k. (proj v, k) \<in> ooov\<alpha>}"
  proof (rule finite_subset[of _ "set pseq \<union> {0..<m}"])
    show "{k. (proj v, k) \<in> ooov\<alpha>} \<subseteq> set pseq \<union> {0..<m}"
      using invlive by (simp add: live_tp_def) fastforce
  qed simp
  have setf: "set pseq_full = {k. (proj v, k) \<in> ooov\<alpha>}"
    unfolding pseq_full_def using fin by simp
  have eq: "neg_comp_res Temporal.Past tp sats obs' I pseq (wm_\<alpha> - 1)
          = neg_comp_res Temporal.Past tp sats obs' I pseq_full (wm_\<alpha> - 1)"
  proof (rule neg_comp_res_pseq_cong)
    show "\<forall>s\<in>set (active sats). {g \<in> set pseq. highest_tp s < g} = {g \<in> set pseq_full. highest_tp s < g}"
    proof
      fix s assume "s \<in> set (active sats)"
      hence "{g \<in> set pseq. highest_tp s < g} = {g. (proj v, g) \<in> ooov\<alpha> \<and> highest_tp s < g}"
        using aalive by (intro live_pseq_above_eq[OF wfobs _ invlive]) blast
      thus "{g \<in> set pseq. highest_tp s < g} = {g \<in> set pseq_full. highest_tp s < g}" using setf by auto
    qed
    show "\<forall>sv\<in>set (parked sats). {g \<in> set pseq. beta_tp sv < g} = {g \<in> set pseq_full. beta_tp sv < g}"
    proof
      fix sv assume "sv \<in> set (parked sats)"
      hence "{g \<in> set pseq. beta_tp sv < g} = {g. (proj v, g) \<in> ooov\<alpha> \<and> beta_tp sv < g}"
        using palive by (intro live_pseq_above_eq[OF wfobs _ invlive]) blast
      thus "{g \<in> set pseq. beta_tp sv < g} = {g \<in> set pseq_full. beta_tp sv < g}" using setf by auto
    qed
  qed
  have nc_full: "neg_comp_res Temporal.Past tp sats obs' I pseq_full (wm_\<alpha> - 1) = update_sats_time Temporal.Past sats obs' I"
    unfolding neg_comp_res_def Let_def neg_reanti_idem_live[OF wf amax pmax setf] by (rule refl)
  show ?thesis using eq nc_full by simp
qed

lemma split_passive_unparked_beta:
  "\<forall>u\<in>set (fst (snd (split_on_opt_time_passive Temporal.Past xs old new acc obs I))).
      (\<exists>s\<in>set xs. lowest_tp u = beta_tp s) \<or> u \<in> set new"
proof (induction xs arbitrary: old new acc)
  case Nil
  thus ?case by simp
next
  case (Cons sat xs)
  obtain seq_sat out where cs: "compute_sat Temporal.Past (beta_tp sat) I obs [beta_tp sat ..< sequence sat + 1] = (seq_sat, out)"
    by (cases "compute_sat Temporal.Past (beta_tp sat) I obs [beta_tp sat ..< sequence sat + 1]") auto
  show ?case
  proof (cases seq_sat)
    case (Inr sat_val)
    have ltp: "lowest_tp sat_val = beta_tp sat"
      using compute_sat_Inr_shape[OF cs[unfolded Inr]] by simp
    define acc' where "acc' = List.remdups ((if out = Empty then [] else [low out ..< up out + 1]) @ acc)"
    have rec: "fst (snd (split_on_opt_time_passive Temporal.Past (sat # xs) old new acc obs I))
             = fst (snd (split_on_opt_time_passive Temporal.Past xs old (sat_val # new) acc' obs I))"
      using cs Inr by (simp add: Let_def acc'_def)
    show ?thesis
    proof
      fix u assume "u \<in> set (fst (snd (split_on_opt_time_passive Temporal.Past (sat # xs) old new acc obs I)))"
      hence "u \<in> set (fst (snd (split_on_opt_time_passive Temporal.Past xs old (sat_val # new) acc' obs I)))"
        using rec by simp
      with Cons.IH[of old "sat_val # new" acc'] have "(\<exists>s\<in>set xs. lowest_tp u = beta_tp s) \<or> u \<in> set (sat_val # new)" by blast
      thus "(\<exists>s\<in>set (sat # xs). lowest_tp u = beta_tp s) \<or> u \<in> set new" using ltp by auto
    qed
  next
    case (Inl seq_val)
    have rec: "fst (snd (split_on_opt_time_passive Temporal.Past (sat # xs) old new acc obs I))
             = fst (snd (split_on_opt_time_passive Temporal.Past xs (old @ [seq_val]) new acc obs I))"
      using cs Inl by (simp add: Let_def)
    show ?thesis
    proof
      fix u assume "u \<in> set (fst (snd (split_on_opt_time_passive Temporal.Past (sat # xs) old new acc obs I)))"
      hence "u \<in> set (fst (snd (split_on_opt_time_passive Temporal.Past xs (old @ [seq_val]) new acc obs I)))"
        using rec by simp
      with Cons.IH[of "old @ [seq_val]" new acc] have "(\<exists>s\<in>set xs. lowest_tp u = beta_tp s) \<or> u \<in> set new" by blast
      thus "(\<exists>s\<in>set (sat # xs). lowest_tp u = beta_tp s) \<or> u \<in> set new" by auto
    qed
  qed
qed

lemma qual_anchor_live:
  assumes wfobs:  "wf_obs_seq obs"
      and exFr:   "0 < fr \<Longrightarrow> snd (approximate_ts fr obs) = enat (fst (approximate_ts fr obs))"
      and qual:   "tp_qualifies I obs j mm"
      and mfr:    "fr \<le> mm"
  shows "live_tp fr I obs j"
proof (cases "j < fr")
  case False thus ?thesis by (simp add: live_tp_def)
next
  case True
  have frpos: "0 < fr" using True by simp
  have nmj: "mm \<noteq> j" using True mfr by linarith
  have q2: "snd (approximate_ts mm obs) \<le> enat (fst (approximate_ts j obs)) + right I"
    using qual nmj by (auto simp: tp_qualifies_def)
  have mono: "snd (approximate_ts fr obs) \<le> snd (approximate_ts mm obs)"
    using approximate_ts_mono[OF wfobs mfr] by simp
  have "snd (approximate_ts fr obs) \<le> enat (fst (approximate_ts j obs)) + right I" using mono q2 by simp
  hence "enat (fst (approximate_ts fr obs)) \<le> enat (fst (approximate_ts j obs)) + right I" using exFr[OF frpos] by simp
  thus ?thesis using True by (simp add: live_tp_def)
qed

lemma recent_qual_anchor_live:
 assumes wfobs:  "wf_obs_seq obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and exJ:    "\<And>p. p < fr \<Longrightarrow> snd (approximate_ts p obs) = enat (fst (approximate_ts p obs))"
      and exFr:   "0 < fr \<Longrightarrow> snd (approximate_ts fr obs) = enat (fst (approximate_ts fr obs))"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and qual:   "tp_qualifies I obs' j m"
      and mfr:    "fr \<le> m"
  shows "live_tp fr I obs j"
proof (cases "j < fr")
  case False thus ?thesis by (simp add: live_tp_def)
next
  case True
  have frpos: "0 < fr" using True by simp
  have Sobs': "wf_obs_seq obs'" unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  have ffr: "approximate_ts fr obs' = approximate_ts fr obs"
    unfolding obs' by (rule approximate_ts_insert_exact[OF wfobs notlit tslo tshi exFr[OF frpos]])
  have fj: "approximate_ts j obs' = approximate_ts j obs"
    unfolding obs' by (rule approximate_ts_insert_exact[OF wfobs notlit tslo tshi exJ[OF True]])
  have nmj: "m \<noteq> j" using True mfr by linarith
  have q2: "snd (approximate_ts m obs') \<le> enat (fst (approximate_ts j obs')) + right I"
    using qual nmj by (auto simp: tp_qualifies_def)
  have mono: "snd (approximate_ts fr obs') \<le> snd (approximate_ts m obs')"
    using approximate_ts_mono[OF Sobs' mfr] by simp
  have "snd (approximate_ts fr obs') \<le> enat (fst (approximate_ts j obs')) + right I" using mono q2 by simp
  hence "enat (fst (approximate_ts fr obs)) \<le> enat (fst (approximate_ts j obs)) + right I"
    using ffr fj exFr[OF frpos] by simp
  thus ?thesis using True by (simp add: live_tp_def)
qed

lemma negsince_full_below_fr_eq:
  assumes wfobs:  "wf_obs_seq obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and exJ:    "\<And>p. p < fr \<Longrightarrow> snd (approximate_ts p obs) = enat (fst (approximate_ts p obs))"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and mfr:    "mm < fr"
  shows "(\<exists>j. (v, mm, j) \<in> SEQ proj A B \<and> tp_qualifies I obs' j mm)
       = (\<exists>j. (v, mm, j) \<in> SEQ proj A B \<and> tp_qualifies I obs j mm)"
proof -
  have "\<And>j. (v, mm, j) \<in> SEQ proj A B \<Longrightarrow> tp_qualifies I obs' j mm = tp_qualifies I obs j mm"
  proof -
    fix j assume "(v, mm, j) \<in> SEQ proj A B"
    hence "j \<le> mm" by (simp add: SEQ_def)
    hence jf: "j < fr" using mfr by simp
    show "tp_qualifies I obs' j mm = tp_qualifies I obs j mm"
      unfolding obs' by (rule tp_qualifies_insert_det[OF wfobs notlit tslo tshi exJ[OF jf] exJ[OF mfr]])
  qed
  thus ?thesis by blast
qed

lemma active_out_imp_seq_gc:
  assumes wf: "wf_Sats Temporal.Past m proj I obs ooov\<alpha> ooov\<beta> v sats"
      and s:  "s \<in> set (active sats)"
      and m1: "lowest_out s \<le> mm" and m2: "mm \<le> highest_out s"
  shows "\<exists>j. (v, mm, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j mm"
proof -
  from wf[unfolded wf_Sats_Past_def] s have wfs: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s" by blast
  have "{lowest_out s..highest_out s} =
        {i. \<exists>j. (v, i, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s \<and> tp_qualifies I obs j i}"
    using wfs by (simp add: wf_Sat_def)
  with m1 m2 show ?thesis by auto
qed

lemma seq_imp_active_out_gc:
  assumes wf:  "wf_Sats Temporal.Past m proj I obs ooov\<alpha> ooov\<beta> v sats"
      and seq: "(v, mm, j) \<in> SEQ proj ooov\<alpha> (live_verdicts m I obs ooov\<beta>)"
      and ir:  "tp_qualifies I obs j mm"
  shows "\<exists>s\<in>set (active sats). lowest_out s \<le> mm \<and> mm \<le> highest_out s"
proof -
  from wf[unfolded wf_Sats_Past_def]
  have cov: "\<forall>i j. (v, i, j) \<in> SEQ proj ooov\<alpha> (live_verdicts m I obs ooov\<beta>) \<longrightarrow>
      (if \<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> (live_verdicts m I obs ooov\<beta>) \<and> tp_qualifies I obs j i'
       then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
       else \<exists>s\<in>set (parked sats). beta_tp s = j)" by blast
  have act: "\<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> (live_verdicts m I obs ooov\<beta>) \<and> tp_qualifies I obs j i'"
    using seq ir by blast
  have "\<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}"
    using cov[rule_format, OF seq] act by simp
  then obtain s where s: "s \<in> set (active sats)" and jin: "j \<in> {lowest_tp s..highest_tp s}" by blast
  from wf[unfolded wf_Sats_Past_def] s have wfs: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s" by blast
  have seqf: "(v, mm, j) \<in> SEQ proj ooov\<alpha> ooov\<beta>" using seq by (auto simp: SEQ_def live_verdicts_def)
  have outeq: "{lowest_out s..highest_out s} =
        {i. \<exists>j'. (v, i, j') \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> lowest_tp s \<le> j' \<and> j' \<le> highest_tp s \<and> tp_qualifies I obs j' i}"
    using wfs by (simp add: wf_Sat_def)
  have "mm \<in> {i. \<exists>j'. (v, i, j') \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> lowest_tp s \<le> j' \<and> j' \<le> highest_tp s \<and> tp_qualifies I obs j' i}"
    using seqf ir jin by auto
  with outeq have "mm \<in> {lowest_out s..highest_out s}" by blast
  thus ?thesis using s by auto
qed

lemma update_sats_time_snd_lb:
 assumes wf:     "wf_Sats Temporal.Past m proj I obs ooov\<alpha> ooov\<beta> v sats"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and wfobs:  "wf_obs_seq obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and seqmax: "active_seq_maximal proj ooov\<alpha> v sats"
      and pseqmax: "parked_seq_maximal proj ooov\<alpha> v sats"
      and inv':   "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>}"
      and dist':  "distinct pseq'"
      and exJ:    "\<And>j. j < m \<Longrightarrow> snd (approximate_ts j obs) = enat (fst (approximate_ts j obs))"
      and mm:     "mm \<in> set (snd (update_sats_time Temporal.Past sats obs' I))"
  shows "m \<le> mm"
proof (rule ccontr)
  assume "\<not> m \<le> mm"
  hence mmlt: "mm < m" by simp
  have Sobs': "wf_obs_seq obs'" unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  obtain prk unp out where sp: "split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I = (prk, unp, out)"
    by (cases "split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I") auto
  obtain kept upd out' where sa: "split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I = (kept, upd, out')"
    by (cases "split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I") auto
  obtain nact out'' where au: "apply_updates_list Temporal.Past kept (unp @ upd) [] = (nact, out'')"
    by (cases "apply_updates_list Temporal.Past kept (unp @ upd) []") auto
  have snd_eq: "snd (update_sats_time Temporal.Past sats obs' I)
      = filter (\<lambda>m. m \<notin> set (concat (map (\<lambda>s. [lowest_out s ..< highest_out s + 1]) (active sats)))) (List.remdups (out @ out' @ out''))"
    using sp sa au by (simp add: update_sats_time_def Let_def)
  have nact_eq: "active (fst (update_sats_time Temporal.Past sats obs' I)) = nact"
    using sp sa au by (simp add: update_sats_time_def Let_def)
  have mm_notold: "mm \<notin> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
  proof -
    have "mm \<notin> set (concat (map (\<lambda>s. [lowest_out s ..< highest_out s + 1]) (active sats)))"
      using mm unfolding snd_eq by auto
    thus ?thesis by fastforce
  qed
  have mm_new: "mm \<in> (\<Union>s\<in>set nact. {lowest_out s..highest_out s})"
    using mm update_sats_time_out_sound[of Temporal.Past sats obs' I] nact_eq by blast
  have kc1: "\<forall>s\<in>set kept. wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v s"
   and kc2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) kept"
   and kc4: "\<not> overlap kept Temporal.Past"
   and kc6: "\<forall>s\<in>set kept. sat_endpoints_ok I obs' s"
    using update_time_sats_kept_wf_live[OF wfobs wf obs' notlit tslo tshi seqmax] sa by auto
  have uwf: "\<forall>s\<in>set (unp @ upd). wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v s \<and> sat_endpoints_ok I obs' s"
    using update_time_sats_updates_wf_live[OF wfobs wf obs' notlit tslo tshi seqmax pseqmax inv' dist'] sp sa by simp
  have aul_sub: "(\<Union>s\<in>set nact. {lowest_out s..highest_out s})
      \<subseteq> (\<Union>s\<in>set kept. {lowest_out s..highest_out s}) \<union> (\<Union>s\<in>set (unp @ upd). {lowest_out s..highest_out s})"
    using apply_updates_list_reach_subset[OF Sobs' kc1 kc2 kc4 kc6 uwf] au by simp
  have kept_sub: "set kept \<subseteq> set (active sats)"
    using split_active_old_subset[of Temporal.Past "active sats" "[]" "[]" "[]" obs' I] sa by simp
  have ku_reg: "\<forall>s\<in>set upd. \<exists>a\<in>set (active sats). lowest_tp s = lowest_tp a \<and> highest_tp s = highest_tp a"
  proof
    fix s assume "s \<in> set upd"
    hence "s \<in> set (fst (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I)) \<union> set (fst (snd (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I)))"
      using sa by simp
    then obtain a where a: "a \<in> set (active sats)"
      and seq: "s = (if new_output a (qual_band I obs' (lowest_tp a) (Ranges.Range (lowest_tp a) (seq a))) \<or> new_output a (qual_band I obs' (highest_tp a) (Ranges.Range (lowest_tp a) (seq a)))
                     then fst (update_sat Temporal.Past a (qual_band I obs' (lowest_tp a) (Ranges.Range (lowest_tp a) (seq a))) (qual_band I obs' (highest_tp a) (Ranges.Range (lowest_tp a) (seq a)))) else a)"
      using split_active_set[of "active sats" "[]" "[]" "[]" obs' I] by auto
    show "\<exists>a\<in>set (active sats). lowest_tp s = lowest_tp a \<and> highest_tp s = highest_tp a"
      using a seq by (auto simp: update_sat_geom split: if_splits)
  qed
  have unp_pts: "\<forall>s\<in>set unp. lowest_tp s = highest_tp s"
    using split_passive_new_points[of "[]" "parked sats" "[]" "[]" obs' I] sp by simp
  from mm_new aul_sub have "mm \<in> (\<Union>s\<in>set kept. {lowest_out s..highest_out s}) \<union> (\<Union>s\<in>set (unp @ upd). {lowest_out s..highest_out s})" by blast
  hence "mm \<in> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
  proof
    assume "mm \<in> (\<Union>s\<in>set kept. {lowest_out s..highest_out s})"
    then obtain s where s: "s \<in> set kept" and mms: "mm \<in> {lowest_out s..highest_out s}" by blast
    show ?thesis using s kept_sub mms by blast
  next
    assume "mm \<in> (\<Union>s\<in>set (unp @ upd). {lowest_out s..highest_out s})"
    then obtain s where s: "s \<in> set (unp @ upd)" and mms: "mm \<in> {lowest_out s..highest_out s}" by blast
    have wfs': "wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v s" using s uwf by simp
    have reg': "{lowest_out s..highest_out s} = {i. \<exists>j. (v, i, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s \<and> tp_qualifies I obs' j i}"
      using wfs' by (simp add: wf_Sat_def)
    from mms reg' obtain j where jseq: "(v, mm, j) \<in> SEQ proj ooov\<alpha> ooov\<beta>"
      and jlo: "lowest_tp s \<le> j" and jhi: "j \<le> highest_tp s" and jqual': "tp_qualifies I obs' j mm" by auto
    have jmm: "j \<le> mm" using jseq by (simp add: SEQ_def)
    hence jm: "j < m" using mmlt by simp
    have jqual: "tp_qualifies I obs j mm"
      using jqual' unfolding obs' by (subst (asm) tp_qualifies_insert_det[OF wfobs notlit tslo tshi exJ[OF jm] exJ[OF mmlt]])
    from s have "s \<in> set unp \<or> s \<in> set upd" by auto
    thus ?thesis
    proof
      assume "s \<in> set upd"
      with ku_reg obtain a where a: "a \<in> set (active sats)" and alo: "lowest_tp s = lowest_tp a" and ahi: "highest_tp s = highest_tp a" by blast
      have wfa: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v a" using a wf by (simp add: wf_Sats_Past_def)
      have rega: "{lowest_out a..highest_out a} = {i. \<exists>j. (v, i, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> lowest_tp a \<le> j \<and> j \<le> highest_tp a \<and> tp_qualifies I obs j i}"
        using wfa by (simp add: wf_Sat_def)
      have "mm \<in> {lowest_out a..highest_out a}" using jseq jlo jhi jqual rega alo ahi by auto
      thus ?thesis using a by blast
    next
      assume sU: "s \<in> set unp"
      hence pt: "lowest_tp s = highest_tp s" using unp_pts by simp
      have jeq: "j = lowest_tp s" using jlo jhi pt by simp
      obtain p where p: "p \<in> set (parked sats)" and pb: "lowest_tp s = beta_tp p"
        using sU split_passive_unparked_beta[of "parked sats" "[]" "[]" "[]" obs' I] sp by auto
      have plive: "live_tp m I obs (beta_tp p)" using p wf by (simp add: wf_Sats_Past_def)
      have pbeta: "(v, beta_tp p) \<in> ooov\<beta>" using p wf by (simp add: wf_Sats_Past_def)
      have jlive': "(v, j) \<in> live_verdicts m I obs ooov\<beta>" using plive pbeta jeq pb by (simp add: live_verdicts_def)
      have jseqlive: "(v, mm, j) \<in> SEQ proj ooov\<alpha> (live_verdicts m I obs ooov\<beta>)"
        using jseq jlive' by (auto simp: SEQ_def live_verdicts_def)
      show ?thesis using seq_imp_active_out_gc[OF wf jseqlive jqual] 
        by simp
    qed
  qed
  with mm_notold show False by blast
qed

lemma update_time_out_gc:
  assumes wf:     "wf_Sats Temporal.Past m proj I obs ooov\<alpha> ooov\<beta> v sats"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and wfobs:  "wf_obs_seq obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and seqmax: "active_seq_maximal proj ooov\<alpha> v sats"
      and pseqmax: "parked_seq_maximal proj ooov\<alpha> v sats"
      and inv':   "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>}"
      and dist':  "distinct pseq'"
      and exJ:    "\<And>j. j < m \<Longrightarrow> snd (approximate_ts j obs) = enat (fst (approximate_ts j obs))"
      and exFr:   "0 < m \<Longrightarrow> snd (approximate_ts m obs) = enat (fst (approximate_ts m obs))"
  shows "set (snd (update_sats_time Temporal.Past sats obs' I))
       = {mm. \<exists>j. (v, mm, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs' j mm}
         - {mm. \<exists>j. (v, mm, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j mm}"
proof -
  have Sobs': "wf_obs_seq obs'" unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  have wf': "wf_Sats Temporal.Past m proj I obs' ooov\<alpha> ooov\<beta> v (fst (update_sats_time Temporal.Past sats obs' I))"
    by (rule wf_Sats_update_sats_time_live[OF wf obs' wfobs notlit tslo tshi seqmax pseqmax inv' dist' exJ exFr])
  have lvbridge: "live_verdicts m I obs' ooov\<beta> = live_verdicts m I obs ooov\<beta>"
    unfolding obs' live_verdicts_def using live_tp_obs_insert_eq[OF wfobs notlit tslo tshi exJ exFr] by auto
  obtain prk unp out where sp: "split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I = (prk, unp, out)"
    by (cases "split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I") auto
  obtain kept upd out' where sa: "split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I = (kept, upd, out')"
    by (cases "split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I") auto
  obtain nact out'' where au: "apply_updates_list Temporal.Past kept (unp @ upd) [] = (nact, out'')"
    by (cases "apply_updates_list Temporal.Past kept (unp @ upd) []") auto
  have snd_eq: "snd (update_sats_time Temporal.Past sats obs' I)
      = filter (\<lambda>m. m \<notin> set (concat (map (\<lambda>s. [lowest_out s ..< highest_out s + 1]) (active sats)))) (List.remdups (out @ out' @ out''))"
    using sp sa au by (simp add: update_sats_time_def Let_def)
  have nact_eq: "active (fst (update_sats_time Temporal.Past sats obs' I)) = nact"
    using sp sa au by (simp add: update_sats_time_def Let_def)
  have kc1: "\<forall>s\<in>set kept. wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v s"
   and kc2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) kept"
   and kc4: "\<not> overlap kept Temporal.Past"
   and kc6: "\<forall>s\<in>set kept. sat_endpoints_ok I obs' s"
    using update_time_sats_kept_wf_live[OF wfobs wf obs' notlit tslo tshi seqmax] sa by auto
  have uwf: "\<forall>s\<in>set (unp @ upd). wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v s \<and> sat_endpoints_ok I obs' s"
    using update_time_sats_updates_wf_live[OF wfobs wf obs' notlit tslo tshi seqmax pseqmax inv' dist'] sp sa by simp
  have aul_sub: "(\<Union>s\<in>set nact. {lowest_out s..highest_out s})
      \<subseteq> (\<Union>s\<in>set kept. {lowest_out s..highest_out s}) \<union> (\<Union>s\<in>set (unp @ upd). {lowest_out s..highest_out s})"
    using apply_updates_list_reach_subset[OF Sobs' kc1 kc2 kc4 kc6 uwf] au by simp
  have kept_sub: "set kept \<subseteq> set (active sats)"
    using split_active_old_subset[of Temporal.Past "active sats" "[]" "[]" "[]" obs' I] sa by simp
  have unp_out: "(\<Union>s\<in>set unp. {lowest_out s..highest_out s}) = set out"
  proof -
    have "set (snd (snd (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I)))
        = (\<Union>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I))). {lowest_out s..highest_out s})"
      by (rule split_passive_out_unparked_gen) simp
    thus ?thesis using sp by simp
  qed
  have act_bounds: "\<forall>s\<in>set (active sats). lowest_tp s \<le> lowest_out s \<and> lowest_out s \<le> highest_out s \<and> highest_out s \<le> seq s"
  proof
    fix s assume "s \<in> set (active sats)"
    hence "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s" using wf by (simp add: wf_Sats_Past_def)
    thus "lowest_tp s \<le> lowest_out s \<and> lowest_out s \<le> highest_out s \<and> highest_out s \<le> seq s" by (auto simp: wf_Sat_Past_unfold)
  qed
  have upd_sub: "(\<Union>s\<in>set upd. {lowest_out s..highest_out s}) \<subseteq> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s}) \<union> set out'"
  proof -
    have "(\<Union>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I))). {lowest_out s..highest_out s})
        \<subseteq> (\<Union>s\<in>set ([]::Sat list). {lowest_out s..highest_out s}) \<union> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})
          \<union> set (snd (snd (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I)))"
      by (rule split_active_upd_reach[OF act_bounds])
    thus ?thesis using sa by simp
  qed
  have claimA: "(\<Union>s\<in>set nact. {lowest_out s..highest_out s})
      \<subseteq> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s}) \<union> set (out @ out' @ out'')"
    using aul_sub kept_sub unp_out upd_sub by auto fastforce
  show ?thesis
  proof (rule equalityI)
    show "set (snd (update_sats_time Temporal.Past sats obs' I))
        \<subseteq> {mm. \<exists>j. (v, mm, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs' j mm}
          - {mm. \<exists>j. (v, mm, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j mm}"
    proof
      fix mm assume mm: "mm \<in> set (snd (update_sats_time Temporal.Past sats obs' I))"
      have mge: "m \<le> mm" by (rule update_sats_time_snd_lb[OF wf obs' wfobs notlit tslo tshi seqmax pseqmax inv' dist' exJ mm])
      have "mm \<in> (\<Union>s\<in>set (active (fst (update_sats_time Temporal.Past sats obs' I))). {lowest_out s..highest_out s})"
        using mm update_sats_time_out_sound[of Temporal.Past sats obs' I] by blast
      then obtain s where s: "s \<in> set (active (fst (update_sats_time Temporal.Past sats obs' I)))" and mms: "mm \<in> {lowest_out s..highest_out s}" by blast
      have mm_newfull: "\<exists>j. (v, mm, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs' j mm"
        using active_out_imp_seq_gc[OF wf' s] mms by auto
      have mm_notoldregion: "mm \<notin> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
      proof -
        have "mm \<notin> set (concat (map (\<lambda>s. [lowest_out s ..< highest_out s + 1]) (active sats)))"
          using mm unfolding snd_eq by auto
        thus ?thesis by fastforce
      qed
      have mm_notoldfull: "\<not> (\<exists>j. (v, mm, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j mm)"
      proof
        assume "\<exists>j. (v, mm, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j mm"
        then obtain j where jseq: "(v, mm, j) \<in> SEQ proj ooov\<alpha> ooov\<beta>" and jqual: "tp_qualifies I obs j mm" by blast
        have jlive: "live_tp m I obs j" by (rule qual_anchor_live[OF wfobs exFr jqual mge])
        have "(v, j) \<in> ooov\<beta>" using jseq by (simp add: SEQ_def)
        hence jlv: "(v, j) \<in> live_verdicts m I obs ooov\<beta>" using jlive by (simp add: live_verdicts_def)
        have jseqlive: "(v, mm, j) \<in> SEQ proj ooov\<alpha> (live_verdicts m I obs ooov\<beta>)" using jseq jlv by (auto simp: SEQ_def live_verdicts_def)
        have "mm \<in> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
          using seq_imp_active_out_gc[OF wf jseqlive jqual] by auto
        with mm_notoldregion show False by blast
      qed
      show "mm \<in> {mm. \<exists>j. (v, mm, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs' j mm}
                - {mm. \<exists>j. (v, mm, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j mm}"
        using mm_newfull mm_notoldfull by blast
    qed
  next
    show "{mm. \<exists>j. (v, mm, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs' j mm}
          - {mm. \<exists>j. (v, mm, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j mm}
        \<subseteq> set (snd (update_sats_time Temporal.Past sats obs' I))"
    proof
      fix mm assume "mm \<in> {mm. \<exists>j. (v, mm, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs' j mm}
                          - {mm. \<exists>j. (v, mm, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j mm}"
      hence mmnew: "\<exists>j. (v, mm, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs' j mm"
        and mmnotold: "\<not> (\<exists>j. (v, mm, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j mm)" by auto
      have mge: "m \<le> mm"
      proof (rule ccontr)
        assume "\<not> m \<le> mm" hence mmlt: "mm < m" by simp
        have "(\<exists>j. (v, mm, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs' j mm)
            = (\<exists>j. (v, mm, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j mm)"
          by (rule negsince_full_below_fr_eq[OF wfobs notlit tslo tshi exJ obs' mmlt])
        thus False using mmnew mmnotold by blast
      qed
      from mmnew obtain j where jseq: "(v, mm, j) \<in> SEQ proj ooov\<alpha> ooov\<beta>" and jqual': "tp_qualifies I obs' j mm" by blast
      have jlive: "live_tp m I obs j" by (rule recent_qual_anchor_live[OF wfobs notlit tslo tshi exJ exFr obs' jqual' mge])
      have "(v, j) \<in> ooov\<beta>" using jseq by (simp add: SEQ_def)
      hence jlv: "(v, j) \<in> live_verdicts m I obs' ooov\<beta>" using jlive lvbridge by (simp add: live_verdicts_def)
      have jseqlive: "(v, mm, j) \<in> SEQ proj ooov\<alpha> (live_verdicts m I obs' ooov\<beta>)" using jseq jlv by (auto simp: SEQ_def live_verdicts_def)
      have mm_newregion: "mm \<in> (\<Union>s\<in>set nact. {lowest_out s..highest_out s})"
        using seq_imp_active_out_gc[OF wf' jseqlive jqual'] nact_eq by auto
      have mm_notoldregion: "mm \<notin> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
      proof
        assume "mm \<in> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
        then obtain s where s: "s \<in> set (active sats)" and mms: "mm \<in> {lowest_out s..highest_out s}" by blast
        have "\<exists>j. (v, mm, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j mm"
          using active_out_imp_seq_gc[OF wf s] mms by auto
        with mmnotold show False by blast
      qed
      have "mm \<in> set (out @ out' @ out'')" using mm_newregion claimA mm_notoldregion by blast
      moreover have "mm \<notin> set (concat (map (\<lambda>s. [lowest_out s ..< highest_out s + 1]) (active sats)))"
        using mm_notoldregion by fastforce
      ultimately show "mm \<in> set (snd (update_sats_time Temporal.Past sats obs' I))" using snd_eq by auto
    qed
  qed
qed

lemma update_sats_time_seqmax_core:
  assumes amax: "active_seq_maximal proj ooov\<alpha> v sats"
      and inv': "set pseq' = {j. (proj v, j) \<in> ooov\<alpha>}"
      and dist': "distinct pseq'"
      and seqr: "\<forall>s\<in>set (parked sats). sequence s = up (get_pseq Temporal.Past (beta_tp s) pseq')"
  shows "active_seq_maximal proj ooov\<alpha> v (fst (update_sats_time Temporal.Past sats obs' I))
       \<and> parked_seq_maximal proj ooov\<alpha> v (fst (update_sats_time Temporal.Past sats obs' I))"
proof -
  have aM: "\<forall>s\<in>set (active sats). (proj v, seq s + 1) \<notin> ooov\<alpha>" using amax by (simp add: active_seq_maximal_def)
  have act: "(\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I)). (proj v, seq s + 1) \<notin> ooov\<alpha>)
           \<and> (\<forall>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I))). (proj v, seq s + 1) \<notin> ooov\<alpha>)"
    by (rule split_active_time_seqmax[where proj=proj and v=v, OF aM]) auto
  have pass: "(\<forall>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I))). (proj v, seq s + 1) \<notin> ooov\<alpha>)
            \<and> (\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I)). beta_tp s \<le> sequence s \<and> (proj v, sequence s + 1) \<notin> ooov\<alpha>)"
    by (rule split_passive_time_seqmax[where proj=proj and v=v, OF inv' dist' seqr]) auto
  obtain parked' unparked outp where sp: "split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I = (parked', unparked, outp)"
    by (cases "split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I") auto
  obtain kept updated outa where sa: "split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I = (kept, updated, outa)"
    by (cases "split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I") auto
  obtain nact outaa where au: "apply_updates_list Temporal.Past kept (unparked @ updated) [] = (nact, outaa)"
    by (cases "apply_updates_list Temporal.Past kept (unparked @ updated) []") auto
  have keptM: "\<forall>s\<in>set kept. (proj v, seq s + 1) \<notin> ooov\<alpha>" using act sa by simp
  have updsM: "\<forall>s\<in>set (unparked @ updated). (proj v, seq s + 1) \<notin> ooov\<alpha>" using act pass sa sp by auto
  have nactM: "\<forall>s\<in>set nact. (proj v, seq s + 1) \<notin> ooov\<alpha>"
    using apply_updates_list_seqmax[where proj=proj and v=v and res="[]", OF keptM updsM] au by simp
  have parkedM: "\<forall>s\<in>set parked'. beta_tp s \<le> sequence s \<and> (proj v, sequence s + 1) \<notin> ooov\<alpha>" using pass sp by simp
  have res: "fst (update_sats_time Temporal.Past sats obs' I) = Sats nact parked'"
    using sp sa au by (simp add: update_sats_time_def Let_def case_prod_beta)
  show ?thesis using nactM parkedM unfolding res by (simp add: active_seq_maximal_def parked_seq_maximal_def)
qed

lemma compute_neg_sat_Inr_shape:
  assumes "compute_neg_sat Temporal.Past i I obs send = (Inr sat, r)"
  shows "sat = Sat i i send (low r) (up r) \<and> r = qual_band I obs i (Range i send) \<and> low r \<le> up r"
proof -
  from assms
  have rov: "r = qual_band I obs i (Range i send)"
    and sat: "sat = Sat i i send (low r) (up r)"
    and ne:  "r \<noteq> Empty"
    by (auto simp: compute_neg_sat_def Let_def split: if_splits)
  have "low r \<le> up r"
  proof (cases r)
    case Empty thus ?thesis using ne by simp
  next
    case (Range l u)
    hence "qual_band I obs i (Range i send) = Ranges.Range l u" using rov by simp
    thus ?thesis using Range qual_band_le by fastforce
  qed
  with rov sat show ?thesis by blast
qed

lemma compute_neg_sat_Inr_wf_Sat:
  assumes cs:    "compute_neg_sat Temporal.Past i I obs (get_anti_sequence Temporal.Past pseq i (wm_\<alpha> - 1)) = (Inr lone, ov)"
      and wfobs: "wf_obs_seq obs"
      and inv:   "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
  shows "wf_Sat Temporal.Past proj I obs (absent_below wm_\<alpha> ooov\<alpha>) (insert (v,i) ooov\<beta>) v lone"
proof -
  let ?send = "get_anti_sequence Temporal.Past pseq i (wm_\<alpha> - 1)"
  from compute_neg_sat_Inr_shape[OF cs]
  have lone_eq: "lone = Sat i i ?send (low ov) (up ov)"
   and ov_eq:   "ov = qual_band I obs i (Range i ?send)"
   and lohi:    "low ov \<le> up ov" by auto
  have ne: "ov \<noteq> Empty" using cs by (auto simp: compute_neg_sat_def Let_def split: if_splits)
  have iS: "i \<le> ?send" by (rule get_anti_sequence_Past_floor)
  have sle: "?send \<le> max i (wm_\<alpha> - 1)" by (rule get_anti_sequence_Past_le)
  obtain lo hi where ov_R: "ov = Range lo hi" using ne by (cases ov) auto
  have low_ov: "low ov = lo" and up_ov: "up ov = hi" using ov_R by simp_all
  have memiff: "\<And>q. in_range q ov \<longleftrightarrow> (i \<le> q \<and> q \<le> ?send \<and> tp_qualifies I obs i q)"
  proof -
    fix q
    have "in_range q ov = (in_range q (Range i ?send) \<and> i \<le> q \<and> tp_qualifies I obs i q)"
      unfolding ov_eq by (rule qual_band_in_range[OF wfobs])
    thus "in_range q ov = (i \<le> q \<and> q \<le> ?send \<and> tp_qualifies I obs i q)"
      by (auto simp: in_range_def)
  qed
  have lo_mem: "in_range lo ov" and hi_mem: "in_range hi ov"
    using ov_R lohi low_ov up_ov by (simp_all add: in_range_def)
  have ilo: "i \<le> low ov" using memiff[of lo] lo_mem low_ov by simp
  have ihi: "i \<le> up ov" using ilo lohi by simp
  have hiS: "up ov \<le> ?send" using memiff[of hi] hi_mem up_ov by simp
  have alpha: "\<And>k. i < k \<Longrightarrow> k \<le> ?send \<Longrightarrow> (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>"
  proof -
    fix k assume ik: "i < k" and ks: "k \<le> ?send"
    have "k \<notin> set pseq" by (rule get_anti_sequence_Past_no_break[OF ik ks])
    hence kna: "(proj v, k) \<notin> ooov\<alpha>" using inv by auto
    have kwm: "k < wm_\<alpha>"
    proof -
      have "k \<le> max i (wm_\<alpha> - 1)" using ks sle by (rule order_trans)
      hence "k \<le> wm_\<alpha> - 1" using ik by (simp add: max_def split: if_splits)
      thus ?thesis using ik by linarith
    qed
    show "(proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>" using kna kwm by (simp add: absent_below_def)
  qed
  have complete: "\<And>q. i \<le> q \<Longrightarrow> (\<forall>k\<in>{i+1..q}. (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>) \<Longrightarrow> q \<le> ?send"
  proof -
    fix q assume iq: "i \<le> q" and run: "\<forall>k\<in>{i+1..q}. (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>"
    have nb: "\<And>k. i < k \<Longrightarrow> k \<le> q \<Longrightarrow> k \<notin> set pseq"
    proof -
      fix k assume "i < k" and "k \<le> q"
      hence "(proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>" using run by auto
      hence "(proj v, k) \<notin> ooov\<alpha>" by (simp add: absent_below_def)
      thus "k \<notin> set pseq" using inv by auto
    qed
    show "q \<le> ?send"
    proof (cases "i < q")
      case True
      have "(proj v, q) \<in> absent_below wm_\<alpha> ooov\<alpha>" using run True by auto
      hence qwm: "q < wm_\<alpha>" by (simp add: absent_below_def)
      have qe: "q \<le> wm_\<alpha> - 1"
      proof -
        from qwm have "Suc q \<le> wm_\<alpha>" by (rule Suc_leI)
        hence "Suc q - 1 \<le> wm_\<alpha> - 1" by (rule diff_le_mono)
        thus ?thesis by simp
      qed
      show ?thesis by (rule get_anti_sequence_Past_complete[OF nb qe])
    next
      case False
      hence "q \<le> i" by simp
      thus ?thesis using iS by (meson order_trans)
    qed
  qed
  have ext: "\<forall>k\<in>{i+1..?send}. (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>" using alpha by auto
  have pre: "wf_Sat_pre Temporal.Past proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v,i) ooov\<beta>) v lone"
    unfolding lone_eq wf_Sat_pre_Past_unfold Sat.sel
    using iS lohi ilo ihi hiS ext by auto
  have out: "{lowest_out lone .. highest_out lone} =
      {q. \<exists>j. (v,q,j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v,i) ooov\<beta>) \<and> lowest_tp lone \<le> j \<and> j \<le> highest_tp lone
              \<and> tp_qualifies I obs j q}"
  proof (rule set_eqI)
    fix q
    have sl: "lowest_out lone = low ov" "highest_out lone = up ov"
             "lowest_tp lone = i" "highest_tp lone = i" by (simp_all add: lone_eq)
    show "(q \<in> {lowest_out lone .. highest_out lone})
        = (q \<in> {q. \<exists>j. (v,q,j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v,i) ooov\<beta>) \<and> lowest_tp lone \<le> j \<and> j \<le> highest_tp lone
                       \<and> tp_qualifies I obs j q})"
    proof
      assume "q \<in> {lowest_out lone .. highest_out lone}"
      hence "in_range q ov" using sl low_ov up_ov ov_R by (simp add: in_range_def)
      hence iq: "i \<le> q" and qS: "q \<le> ?send" and tq: "tp_qualifies I obs i q" using memiff by auto
      have "(v,q,i) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v,i) ooov\<beta>)"
        using iq qS alpha by (auto simp: SEQ_def)
      thus "q \<in> {q. \<exists>j. (v,q,j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v,i) ooov\<beta>) \<and> lowest_tp lone \<le> j \<and> j \<le> highest_tp lone
                       \<and> tp_qualifies I obs j q}" using sl tq by auto
    next
      assume "q \<in> {q. \<exists>j. (v,q,j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v,i) ooov\<beta>) \<and> lowest_tp lone \<le> j \<and> j \<le> highest_tp lone
                       \<and> tp_qualifies I obs j q}"
      then obtain j where seq: "(v,q,j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v,i) ooov\<beta>)"
        and ji: "j = i" and tq: "tp_qualifies I obs i q" using sl by auto
      from seq ji have iq: "i \<le> q" and run: "\<forall>k\<in>{i+1..q}. (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>"
        by (auto simp: SEQ_def)
      have qS: "q \<le> ?send" using iq run by (rule complete)
      have "in_range q ov" using memiff iq qS tq by auto
      thus "q \<in> {lowest_out lone .. highest_out lone}" using sl ov_R low_ov up_ov by (simp add: in_range_def)
    qed
  qed
  have rs: "region_subsumes proj I obs (absent_below wm_\<alpha> ooov\<alpha>) v lone"
    unfolding region_subsumes_def lone_eq Sat.sel
  proof (intro allI impI, elim conjE)
    fix tp q
    assume tlo: "i \<le> tp" and thi: "tp \<le> i" and tqle: "tp \<le> q"
       and ir: "tp_qualifies I obs tp q"
       and run: "\<forall>k\<in>{tp+1..<q+1}. (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>"
    have tpi: "tp = i" using tlo thi by simp
    have iq: "i \<le> q" using tqle tpi by simp
    have run': "\<forall>k\<in>{i+1..q}. (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>" using run tpi by auto
    have qS: "q \<le> ?send" using iq run' by (rule complete)
    have "in_range q ov" using memiff iq qS ir tpi by auto
    thus "low ov \<le> q \<and> q \<le> up ov" using ov_R low_ov up_ov by (simp add: in_range_def)
  qed
  show ?thesis using pre out rs by (rule wf_Sat_pre_imp_wf)
qed

lemma compute_neg_sat_Inl_no_out:
  assumes cs:    "compute_neg_sat Temporal.Past i I obs (get_anti_sequence Temporal.Past pseq i (wm_\<alpha> - 1)) = (Inl sq, ov)"
      and wfobs: "wf_obs_seq obs"
      and inv:   "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
  shows "\<not> (\<exists>k. (v,k,i) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v,i) ooov\<beta>) \<and> tp_qualifies I obs i k)"
proof
  let ?send = "get_anti_sequence Temporal.Past pseq i (wm_\<alpha> - 1)"
  assume "\<exists>k. (v,k,i) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v,i) ooov\<beta>) \<and> tp_qualifies I obs i k"
  then obtain k where seqk: "(v,k,i) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v,i) ooov\<beta>)"
    and tqk: "tp_qualifies I obs i k" by blast
  from seqk have ik: "i \<le> k" and run: "\<forall>m\<in>{i+1..k}. (proj v,m) \<in> absent_below wm_\<alpha> ooov\<alpha>"
    by (auto simp: SEQ_def)
  have kS: "k \<le> ?send"
  proof (cases "i < k")
    case True
    have nb: "\<And>m. i < m \<Longrightarrow> m \<le> k \<Longrightarrow> m \<notin> set pseq"
    proof -
      fix m assume "i < m" "m \<le> k"
      hence "(proj v, m) \<in> absent_below wm_\<alpha> ooov\<alpha>" using run by auto
      hence "(proj v, m) \<notin> ooov\<alpha>" by (simp add: absent_below_def)
      thus "m \<notin> set pseq" using inv by auto
    qed
    have kwm: "k < wm_\<alpha>" using run True by (auto simp: absent_below_def)
    have qe: "k \<le> wm_\<alpha> - 1"
    proof -
      from kwm have "Suc k \<le> wm_\<alpha>" by (rule Suc_leI)
      hence "Suc k - 1 \<le> wm_\<alpha> - 1" by (rule diff_le_mono)
      thus ?thesis by simp
    qed
    show ?thesis by (rule get_anti_sequence_Past_complete[OF nb qe])
  next
    case False
    hence "k \<le> i" by simp
    thus ?thesis using get_anti_sequence_Past_floor[of i pseq "wm_\<alpha> - 1"] by (meson order_trans)
  qed
  have ov_emp: "qual_band I obs i (Range i ?send) = Empty"
    using cs by (auto simp: compute_neg_sat_def Let_def split: if_splits)
  have "in_range k (qual_band I obs i (Range i ?send))"
    using qual_band_in_range[OF wfobs] ik kS tqk by (simp add: in_range_def)
  thus False using ov_emp by (simp add: in_range_def)
qed

lemma wf_Sats_Past_insert_neg_beta_in_sats:
  assumes wf:       "wf_Sats Temporal.Past m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v sats"
      and pseq_inv: "set pseq = {j. (proj v, j) \<in> ooov\<alpha>}"
      and pseq_dst: "distinct pseq"
      and wfobs:    "wf_obs_seq obs"
      and livei:    "live_tp m I obs i"
  shows "wf_Sats Temporal.Past m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) (insert (v, i) ooov\<beta>) v
           (fst (insert_neg_beta_in_sats sats Temporal.Past i I obs (get_anti_sequence Temporal.Past pseq i (wm_\<alpha> - 1))))"
proof -
  let ?\<beta>' = "insert (v, i) ooov\<beta>"
  let ?send = "get_anti_sequence Temporal.Past pseq i (wm_\<alpha> - 1)"
  obtain res ov where cs: "compute_neg_sat Temporal.Past i I obs ?send = (res, ov)"
    by (cases "compute_neg_sat Temporal.Past i I obs ?send") auto
  have wf_act: "\<forall>s\<in>set (active sats). wf_Sat Temporal.Past proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v s"
    using wf by (simp add: wf_Sats_Past_def)
  have sorted_tp: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (active sats)" using wf by (simp add: wf_Sats_Past_def)
  have sorted_p: "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) (parked sats)" using wf by (simp add: wf_Sats_Past_def)
  have nov: "\<not> overlap (active sats) Temporal.Past" using wf by (simp add: wf_Sats_Past_def)
  have park_beta\<beta>_base: "\<forall>s\<in>set (parked sats). (v, beta_tp s) \<in> ooov\<beta>" using wf by (simp add: wf_Sats_Past_def)
  have park_beta\<beta>': "\<forall>s\<in>set (parked sats). (v, beta_tp s) \<in> ?\<beta>'" using park_beta\<beta>_base by blast
  have aalive: "\<forall>s\<in>set (active sats). live_tp m I obs (highest_tp s)" using wf by (simp add: wf_Sats_Past_def)
  have palive: "\<forall>s\<in>set (parked sats). live_tp m I obs (beta_tp s)" using wf by (simp add: wf_Sats_Past_def)
  have c6_base: "\<forall>i' j. (v,i',j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (live_verdicts m I obs ooov\<beta>) \<longrightarrow>
       (if \<exists>k. (v,k,j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (live_verdicts m I obs ooov\<beta>) \<and> tp_qualifies I obs j k
        then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
        else \<exists>s\<in>set (parked sats). beta_tp s = j)"
    using wf by (simp add: wf_Sats_Past_def) (metis atLeastAtMost_iff)
  have lvins: "live_verdicts m I obs ?\<beta>' = insert (v,i) (live_verdicts m I obs ooov\<beta>)"
    using livei by (auto simp: live_verdicts_def)
  have wf_act': "\<forall>s\<in>set (active sats). wf_Sat Temporal.Past proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ?\<beta>' v s"
    using wf_act wf_Sat_insert_beta_any by blast
  have seq_eq_off: "\<And>i' j. j \<noteq> i \<Longrightarrow>
      ((v,i',j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (live_verdicts m I obs ?\<beta>')) = ((v,i',j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (live_verdicts m I obs ooov\<beta>))"
    unfolding lvins by (auto simp: SEQ_def)
  have alpha_run: "\<forall>k\<in>{i+1..?send}. (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>"
  proof safe
    fix k assume k: "k \<in> {i+1..?send}"
    hence ik: "i < k" and ks: "k \<le> ?send" by auto
    have "k \<notin> set pseq" by (rule get_anti_sequence_Past_no_break[OF ik ks])
    hence kna: "(proj v, k) \<notin> ooov\<alpha>" using pseq_inv by auto
    have "k \<le> max i (wm_\<alpha> - 1)" using ks get_anti_sequence_Past_le by (rule order_trans)
    hence "k \<le> wm_\<alpha> - 1" using ik by (simp add: max_def split: if_splits)
    hence "k < wm_\<alpha>" using ik by linarith
    thus "(proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>" using kna by (simp add: absent_below_def)
  qed
  show ?thesis
  proof (cases res)
    case (Inl seq_val)
    have seq_eq: "seq_val = Seq i ?send" using cs Inl by (auto simp: compute_neg_sat_def Let_def split: if_splits)
    have beta_seq: "beta_tp seq_val = i" using seq_eq by simp
    let ?parked' = "sort_key beta_tp (parked sats @ [seq_val])"
    have cs_Inl: "compute_neg_sat Temporal.Past i I obs ?send = (Inl seq_val, ov)" using cs Inl by simp
    show ?thesis
    proof (cases "list_ex (\<lambda>s. beta_tp s = beta_tp seq_val) (parked sats)")
      case True
      then obtain s0 where s0: "s0 \<in> set (parked sats)" "beta_tp s0 = beta_tp seq_val" by (auto simp: list_ex_iff)
      have in\<beta>: "(v, i) \<in> ooov\<beta>" using park_beta\<beta>_base s0 beta_seq by metis
      have skip: "fst (insert_neg_beta_in_sats sats Temporal.Past i I obs ?send) = sats"
        using cs_Inl True by (simp add: insert_neg_beta_in_sats_def insert_into_parked_def Let_def split: prod.split)
      show ?thesis unfolding skip insert_absorb[OF in\<beta>] by (rule wf)
    next
      case False
      have nd0: "\<not> list_ex (\<lambda>s. beta_tp s = beta_tp seq_val) (parked sats)" using False by simp
      have result_eq: "fst (insert_neg_beta_in_sats sats Temporal.Past i I obs ?send) = Sats (active sats) ?parked'"
        using cs_Inl by (simp add: insert_neg_beta_in_sats_def insert_into_parked_def nd0 Let_def split: prod.split)
      have fresh': "\<forall>s\<in>set (parked sats). beta_tp s \<noteq> beta_tp seq_val" using nd0 by (auto simp: list_ex_iff)
      have d_p: "distinct (map beta_tp (parked sats))"
        using sorted_p sorted_wrt_map strict_sorted_iff by blast
      let ?ys = "parked sats @ [seq_val]"
      have d_y: "distinct (map beta_tp ?ys)" using d_p fresh' by auto
      have d_z: "distinct (map beta_tp ?parked')"
        by (metis (no_types, lifting) d_y length_map length_sort set_sort card_distinct distinct_card set_map)
      have s_z: "sorted (map beta_tp ?parked')" by (rule sorted_sort_key)
      have c3: "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) ?parked'"
        using sorted_distinct_imp_strict_by_key[OF s_z d_z] .
      have set_parked'_eq: "set ?parked' = insert seq_val (set (parked sats))" by simp
      have no_out_i: "\<not> (\<exists>k. (v,k,i) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (live_verdicts m I obs ?\<beta>') \<and> tp_qualifies I obs i k)"
      proof
        assume "\<exists>k. (v,k,i) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (live_verdicts m I obs ?\<beta>') \<and> tp_qualifies I obs i k"
        then obtain k where "(v,k,i) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (live_verdicts m I obs ?\<beta>')" "tp_qualifies I obs i k" by blast
        hence "\<exists>k. (v,k,i) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) ?\<beta>' \<and> tp_qualifies I obs i k"
          by (auto simp: SEQ_def live_verdicts_def)
        thus False using compute_neg_sat_Inl_no_out[where proj=proj and v=v, OF cs_Inl wfobs pseq_inv] by simp
      qed
      have c6: "\<forall>i' j. (v,i',j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (live_verdicts m I obs ?\<beta>') \<longrightarrow>
                  (if \<exists>k. (v,k,j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (live_verdicts m I obs ?\<beta>') \<and> tp_qualifies I obs j k
                   then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
                   else \<exists>s\<in>set ?parked'. beta_tp s = j)"
      proof (intro allI impI)
        fix i' j assume seqj: "(v,i',j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (live_verdicts m I obs ?\<beta>')"
        show "(if \<exists>k. (v,k,j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (live_verdicts m I obs ?\<beta>') \<and> tp_qualifies I obs j k
               then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
               else \<exists>s\<in>set ?parked'. beta_tp s = j)"
        proof (cases "j = i")
          case True
          have nocond: "\<not> (\<exists>k. (v,k,j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (live_verdicts m I obs ?\<beta>') \<and> tp_qualifies I obs j k)"
            using no_out_i True by simp
          have "seq_val \<in> set ?parked' \<and> beta_tp seq_val = j" using set_parked'_eq beta_seq True by simp
          hence "\<exists>s\<in>set ?parked'. beta_tp s = j" by blast
          thus ?thesis by (simp add: if_not_P[OF nocond])
        next
          case False
          have eq_tuple: "(v,i',j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (live_verdicts m I obs ooov\<beta>)" using seqj seq_eq_off[OF False] by simp
          have cond_eq: "(\<exists>k. (v,k,j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (live_verdicts m I obs ?\<beta>') \<and> tp_qualifies I obs j k)
                       = (\<exists>k. (v,k,j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (live_verdicts m I obs ooov\<beta>) \<and> tp_qualifies I obs j k)"
            using seq_eq_off[OF False] by blast
          from c6_base eq_tuple
          have base: "(if \<exists>k. (v,k,j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (live_verdicts m I obs ooov\<beta>) \<and> tp_qualifies I obs j k
                       then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
                       else \<exists>s\<in>set (parked sats). beta_tp s = j)" by blast
          show ?thesis
          proof (cases "\<exists>k. (v,k,j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (live_verdicts m I obs ooov\<beta>) \<and> tp_qualifies I obs j k")
            case True
            with base have "\<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}" by simp
            thus ?thesis using True cond_eq by simp
          next
            case False
            with base have "\<exists>s\<in>set (parked sats). beta_tp s = j" by simp
            hence wpark': "\<exists>s\<in>set ?parked'. beta_tp s = j" using set_parked'_eq by auto
            have ncond': "\<not> (\<exists>k. (v,k,j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (live_verdicts m I obs ?\<beta>') \<and> tp_qualifies I obs j k)"
              using False cond_eq by simp
            from wpark' show ?thesis by (simp add: if_not_P[OF ncond'])
          qed
        qed
      qed
      have eok_act': "\<forall>s\<in>set (active sats). sat_endpoints_ok I obs s" using wf by (simp add: wf_Sats_Past_def)
      have run_park': "\<forall>s\<in>set (parked sats). \<forall>k\<in>{beta_tp s + 1..sequence s}. (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>"
        using wf by (simp add: wf_Sats_Past_def)
      have run_seqval: "\<forall>k\<in>{beta_tp seq_val + 1..sequence seq_val}. (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>"
        using alpha_run by (simp add: seq_eq)
      have c_run: "\<forall>s\<in>set ?parked'. \<forall>k\<in>{beta_tp s + 1..sequence s}. (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>"
        using run_park' run_seqval set_parked'_eq by auto
      have c8_inl: "\<forall>s\<in>set ?parked'. (v, beta_tp s) \<in> ?\<beta>'"
        using park_beta\<beta>' set_parked'_eq beta_seq by auto
      have c9inl: "\<forall>s\<in>set (active sats). \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>"
        using wf by (simp add: wf_Sats_Past_def)
      have palive': "\<forall>s\<in>set ?parked'. live_tp m I obs (beta_tp s)"
        using palive livei beta_seq set_parked'_eq by auto
      show ?thesis
        unfolding result_eq wf_Sats_Past_def Sats.sel
        using wf_act' sorted_tp c3 nov eok_act' c_run c8_inl c6 c9inl aalive palive' by blast
    qed
  next
    case (Inr lone)
    have cs_Inr: "compute_neg_sat Temporal.Past i I obs ?send = (Inr lone, ov)" using cs Inr by simp
    have wf_lone': "wf_Sat Temporal.Past proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ?\<beta>' v lone"
      using compute_neg_sat_Inr_wf_Sat[where proj=proj and v=v, OF cs_Inr wfobs pseq_inv] by simp
    from compute_neg_sat_Inr_shape[OF cs_Inr]
    have lone_shape: "lone = Sat i i ?send (low ov) (up ov)" by simp
    have lone_lt: "lowest_tp lone = i" and lone_ht: "highest_tp lone = i" by (simp_all add: lone_shape)
    have single': "highest_tp lone = lowest_tp lone" using lone_lt lone_ht by simp
    have eok_lone: "sat_endpoints_ok I obs lone"
    proof -
      from compute_neg_sat_Inr_shape[OF cs_Inr] have ov_eq: "ov = qual_band I obs i (Range i ?send)" and lohi: "low ov \<le> up ov" by auto
      have ne: "ov \<noteq> Empty" using cs_Inr by (auto simp: compute_neg_sat_def Let_def split: if_splits)
      obtain lo hi where ov_R: "ov = Range lo hi" using ne by (cases ov) auto
      have qb: "qual_band I obs i (Range i ?send) = Range lo hi" using ov_eq ov_R by simp
      have lomem: "in_range lo (qual_band I obs i (Range i ?send))" using qb qual_band_le[OF qb] by (simp add: in_range_def)
      have himem: "in_range hi (qual_band I obs i (Range i ?send))" using qb qual_band_le[OF qb] by (simp add: in_range_def)
      have loi: "i \<le> lo" and hiS: "hi \<le> ?send" using qual_band_in_range[OF wfobs] lomem himem by (auto simp: in_range_def)
      show ?thesis unfolding sat_endpoints_ok_def lone_shape Sat.sel using qb ov_R loi hiS lohi by auto
    qed
    have eok_act'': "\<forall>s\<in>set (active sats). sat_endpoints_ok I obs s" using wf by (simp add: wf_Sats_Past_def)
    have run_park'': "\<forall>s\<in>set (parked sats). \<forall>k\<in>{beta_tp s + 1..sequence s}. (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>" using wf by (simp add: wf_Sats_Past_def)
    have live_act: "\<forall>s\<in>set (active sats). \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>" using wf by (simp add: wf_Sats_Past_def)
    have live_lone: "\<forall>k\<in>{lowest_tp lone + 1 .. lowest_out lone}. (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>"
    proof -
      have ho_seq: "lowest_out lone \<le> ?send" using wf_lone' lone_shape by (auto simp: wf_Sat_def wf_Sat_pre_def)
      show ?thesis using lone_lt ho_seq alpha_run by auto
    qed
    have lone_out: "{lowest_out lone..highest_out lone}
          = {q. \<exists>j'. (v,q,j') \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) ?\<beta>' \<and> lowest_tp lone \<le> j' \<and> j' \<le> highest_tp lone \<and> tp_qualifies I obs j' q}"
      using wf_lone' by (simp add: wf_Sat_def)
    have lone_lohi: "lowest_out lone \<le> highest_out lone" using wf_lone' by (simp add: wf_Sat_def wf_Sat_pre_def)
    have cond_i: "\<exists>k. (v,k,i) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (live_verdicts m I obs ?\<beta>') \<and> tp_qualifies I obs i k"
    proof -
      have "lowest_out lone \<in> {lowest_out lone..highest_out lone}" using lone_lohi by simp
      with lone_out obtain j' where
        H: "(v, lowest_out lone, j') \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) ?\<beta>' \<and> lowest_tp lone \<le> j' \<and> j' \<le> highest_tp lone \<and> tp_qualifies I obs j' (lowest_out lone)" by blast
      have ji: "j' = i" using H lone_lt lone_ht by simp
      have "(v, lowest_out lone, i) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (live_verdicts m I obs ?\<beta>')"
        using H ji livei by (auto simp: SEQ_def lvins)
      with H ji show ?thesis by auto
    qed
    have result_eq: "fst (insert_neg_beta_in_sats sats Temporal.Past i I obs ?send)
                   = Sats (fst (insert_into_active_inner Temporal.Past (active sats) lone True)) (parked sats)"
      using cs_Inr by (simp add: insert_neg_beta_in_sats_def insert_into_active_def Let_def split: prod.split)
    let ?conn = "map (\<lambda>sa. is_connected Temporal.Past lone sa \<or> is_connected Temporal.Past sa lone) (active sats)"
    show ?thesis
    proof (cases "list_all Not ?conn")
      case True
      have no_conn: "\<forall>s\<in>set (active sats). \<not> is_connected Temporal.Past lone s \<and> \<not> is_connected Temporal.Past s lone"
        using True by (auto simp: list_all_iff)
      have inner_eq: "fst (insert_into_active_inner Temporal.Past (active sats) lone True) = sort_key highest_tp (active sats @ [lone])"
        using True by (simp add: insert_into_active_inner_def Let_def)
      have set_act'_eq: "set (sort_key highest_tp (active sats @ [lone])) = insert lone (set (active sats))" by simp
      have dr': "\<forall>s\<in>set (active sats). highest_tp lone < lowest_tp s \<or> highest_tp s < lowest_tp lone"
      proof
        fix s assume s_in: "s \<in> set (active sats)"
        have wfs': "wf_Sat Temporal.Past proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ?\<beta>' v s" using wf_act' s_in by blast
        have nc: "\<not> is_connected Temporal.Past lone s" using no_conn s_in by blast
        show "highest_tp lone < lowest_tp s \<or> highest_tp s < lowest_tp lone"
          by (rule no_conn_single_imp_off_region[OF wfs' wf_lone' single' nc])
      qed
      from wf_Sats_insert_into_active_no_overlap_struct[OF wf_act' sorted_tp nov wf_lone' no_conn dr']
      have c1: "\<forall>s\<in>set (sort_key highest_tp (active sats @ [lone])). wf_Sat Temporal.Past proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ?\<beta>' v s"
        and c2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (sort_key highest_tp (active sats @ [lone]))"
        and c4: "\<not> overlap (sort_key highest_tp (active sats @ [lone])) Temporal.Past" by auto
      have c6: "\<forall>i' j. (v,i',j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (live_verdicts m I obs ?\<beta>') \<longrightarrow>
                  (if \<exists>k. (v,k,j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (live_verdicts m I obs ?\<beta>') \<and> tp_qualifies I obs j k
                   then \<exists>s\<in>set (sort_key highest_tp (active sats @ [lone])). j \<in> {lowest_tp s..highest_tp s}
                   else \<exists>s\<in>set (parked sats). beta_tp s = j)"
      proof (intro allI impI)
        fix i' j assume seqj: "(v,i',j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (live_verdicts m I obs ?\<beta>')"
        show "(if \<exists>k. (v,k,j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (live_verdicts m I obs ?\<beta>') \<and> tp_qualifies I obs j k
               then \<exists>s\<in>set (sort_key highest_tp (active sats @ [lone])). j \<in> {lowest_tp s..highest_tp s}
               else \<exists>s\<in>set (parked sats). beta_tp s = j)"
        proof (cases "j = i")
          case True
          have condj: "\<exists>k. (v,k,j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (live_verdicts m I obs ?\<beta>') \<and> tp_qualifies I obs j k"
            using cond_i True by simp
          have "lone \<in> set (sort_key highest_tp (active sats @ [lone])) \<and> j \<in> {lowest_tp lone..highest_tp lone}"
            using set_act'_eq lone_lt lone_ht True by simp
          hence "\<exists>s\<in>set (sort_key highest_tp (active sats @ [lone])). j \<in> {lowest_tp s..highest_tp s}" by blast
          thus ?thesis using condj by simp
        next
          case False
          have eq_tuple: "(v,i',j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (live_verdicts m I obs ooov\<beta>)" using seqj seq_eq_off[OF False] by simp
          have cond_eq: "(\<exists>k. (v,k,j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (live_verdicts m I obs ?\<beta>') \<and> tp_qualifies I obs j k)
                       = (\<exists>k. (v,k,j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (live_verdicts m I obs ooov\<beta>) \<and> tp_qualifies I obs j k)"
            using seq_eq_off[OF False] by blast
          from c6_base eq_tuple
          have base: "(if \<exists>k. (v,k,j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (live_verdicts m I obs ooov\<beta>) \<and> tp_qualifies I obs j k
                       then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
                       else \<exists>s\<in>set (parked sats). beta_tp s = j)" by blast
          show ?thesis
          proof (cases "\<exists>k. (v,k,j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (live_verdicts m I obs ooov\<beta>) \<and> tp_qualifies I obs j k")
            case True
            with base have "\<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}" by simp
            hence "\<exists>s\<in>set (sort_key highest_tp (active sats @ [lone])). j \<in> {lowest_tp s..highest_tp s}"
              using set_act'_eq by auto
            thus ?thesis using True cond_eq by simp
          next
            case False
            with base have wpark: "\<exists>s\<in>set (parked sats). beta_tp s = j" by simp
            have ncond': "\<not> (\<exists>k. (v,k,j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (live_verdicts m I obs ?\<beta>') \<and> tp_qualifies I obs j k)"
              using False cond_eq by simp
            from wpark show ?thesis by (simp add: if_not_P[OF ncond'])
          qed
        qed
      qed
      have c_eok: "\<forall>s\<in>set (sort_key highest_tp (active sats @ [lone])). sat_endpoints_ok I obs s"
        using eok_act'' eok_lone set_act'_eq by auto
      have c9no: "\<forall>s\<in>set (sort_key highest_tp (active sats @ [lone])). \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>"
        using live_act live_lone set_act'_eq by auto
      have aalive': "\<forall>s\<in>set (sort_key highest_tp (active sats @ [lone])). live_tp m I obs (highest_tp s)"
        using aalive livei lone_ht set_act'_eq by auto
      show ?thesis
        unfolding result_eq inner_eq wf_Sats_Past_def Sats.sel
        using c1 c2 sorted_p c4 c_eok run_park'' park_beta\<beta>' c6 c9no aalive' palive by blast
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
        fix m' assume "m' \<in> set ?mid"
        then obtain b where "(b,m') \<in> set (takeWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats))))" by auto
        hence "(b,m') \<in> set (zip ?conn (active sats))" by (meson set_dropWhileD set_takeWhileD)
        thus "m' \<in> set (active sats)" by (rule set_zip_rightD)
      qed
      have wf_mid': "\<forall>x\<in>set ?mid. wf_Sat Temporal.Past proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ?\<beta>' v x"
        using wf_act' mid_sub by blast
      have conn_mid: "\<forall>x\<in>set ?mid. is_connected Temporal.Past lone x \<or> is_connected Temporal.Past x lone"
      proof
        fix m' assume "m' \<in> set ?mid"
        then obtain b where bm: "(b,m') \<in> set (takeWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats))))" by auto
        from set_takeWhileD[OF bm] have bt: "b" and ind: "(b,m') \<in> set (dropWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats)))" by auto
        from ind set_dropWhile_subset have "(b,m') \<in> set (zip ?conn (active sats))" by fast
        then have "b = (is_connected Temporal.Past lone m' \<or> is_connected Temporal.Past m' lone)" by (rule in_zip_map_self)
        with bt show "is_connected Temporal.Past lone m' \<or> is_connected Temporal.Past m' lone" by simp
      qed
      have block_alive: "\<forall>e\<in>insert lone (set ?mid). live_tp m I obs (highest_tp e)"
        using aalive mid_sub livei lone_ht by auto
      have cover': "\<forall>j q. fold min (map lowest_tp ?mid) (lowest_tp lone) \<le> j
                          \<and> j \<le> fold max (map highest_tp ?mid) (highest_tp lone)
                          \<and> (v,q,j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) ?\<beta>' \<and> tp_qualifies I obs j q
                        \<longrightarrow> (\<exists>e\<in>insert lone (set ?mid). lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
      proof (intro allI impI, elim conjE)
        fix j q
        assume jL: "fold min (map lowest_tp ?mid) (lowest_tp lone) \<le> j"
           and jH: "j \<le> fold max (map highest_tp ?mid) (highest_tp lone)"
           and seqj: "(v,q,j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) ?\<beta>'"
           and irq: "tp_qualifies I obs j q"
        show "\<exists>e\<in>insert lone (set ?mid). lowest_tp e \<le> j \<and> j \<le> highest_tp e"
        proof (cases "j = i")
          case True
          have "lowest_tp lone \<le> j \<and> j \<le> highest_tp lone" using lone_lt lone_ht True by simp
          thus ?thesis by blast
        next
          case Fji: False
          show ?thesis
          proof (cases "live_tp m I obs j")
            case True
            have seqL\<beta>: "(v,q,j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (live_verdicts m I obs ?\<beta>')"
              using seqj True by (auto simp: SEQ_def live_verdicts_def)
            have seqLb: "(v,q,j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (live_verdicts m I obs ooov\<beta>)"
              using seqL\<beta> seq_eq_off[OF Fji] by simp
            have cond: "\<exists>k. (v,k,j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (live_verdicts m I obs ooov\<beta>) \<and> tp_qualifies I obs j k" using seqLb irq by blast
            have "\<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}"
            proof -
              from c6_base seqLb
              have "if \<exists>k. (v,k,j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (live_verdicts m I obs ooov\<beta>) \<and> tp_qualifies I obs j k
                    then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
                    else \<exists>s\<in>set (parked sats). beta_tp s = j" by blast
              thus ?thesis using cond by simp
            qed
            then obtain s where sin: "s\<in>set (active sats)" and sj1: "lowest_tp s \<le> j" and sj2: "j \<le> highest_tp s" by auto
            have sep: "(\<forall>x\<in>set (map snd (takeWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats)))).
                          highest_tp x < lowest_tp (fst (chain_merge Temporal.Past lone ?mid [])))
                     \<and> (\<forall>y\<in>set (map snd (dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats))))).
                          highest_tp (fst (chain_merge Temporal.Past lone ?mid [])) < lowest_tp y)"
              by (rule merge_block_region_sep[OF wf_act' sorted_tp nov wf_lone' wfobs conn_ex eok_lone eok_act''])
            have cclt: "lowest_tp (fst (chain_merge Temporal.Past lone ?mid [])) = fold min (map lowest_tp ?mid) (lowest_tp lone)"
              by (rule chain_merge_lowest_tp)
            have ccht: "highest_tp (fst (chain_merge Temporal.Past lone ?mid [])) = fold max (map highest_tp ?mid) (highest_tp lone)"
              by (rule chain_merge_highest_tp)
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
                hence "highest_tp s < lowest_tp (fst (chain_merge Temporal.Past lone ?mid []))" using sep by blast
                with cclt jL sj2 show False by linarith
              qed
              moreover have "s \<notin> set (map snd (dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats)))))"
              proof
                assume "s \<in> set (map snd (dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats)))))"
                hence "highest_tp (fst (chain_merge Temporal.Past lone ?mid [])) < lowest_tp s" using sep by blast
                with ccht jH sj1 show False by linarith
              qed
              ultimately show ?thesis by blast
            qed
            thus ?thesis using sj1 sj2 by blast
          next
            case False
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
            show ?thesis by (rule dead_tp_within_cluster_sat[OF wfobs finB neB block_alive jlo False])
          qed
        qed
      qed
      have cc_wf: "wf_Sat Temporal.Past proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ?\<beta>' v (fst (chain_merge Temporal.Past lone ?mid []))"
        by (rule chain_merge_wf_cov[OF wf_lone' wf_mid' conn_mid cover' wfobs])
      from wf_Sats_insert_into_active_merge_struct[OF wf_act' sorted_tp nov cc_wf wf_lone' wfobs conn_ex eok_lone eok_act'']
      have c1: "\<forall>s\<in>set (fst (merge_sat_into_active Temporal.Past lone ?conn (active sats))). wf_Sat Temporal.Past proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ?\<beta>' v s"
        and c2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (fst (merge_sat_into_active Temporal.Past lone ?conn (active sats)))"
        and c4: "\<not> overlap (fst (merge_sat_into_active Temporal.Past lone ?conn (active sats))) Temporal.Past" by auto
      let ?res = "fst (merge_sat_into_active Temporal.Past lone ?conn (active sats))"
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
            have "lowest_tp ?cc \<le> lowest_tp s" using cc_lt fold_min_le_elem[OF smid, of lowest_tp "lowest_tp lone"] by simp
            moreover have "highest_tp s \<le> highest_tp ?cc" using cc_ht fold_max_ge_elem[OF smid, of highest_tp "highest_tp lone"] by simp
            ultimately have "j \<in> {lowest_tp ?cc..highest_tp ?cc}" using sj by simp
            thus ?thesis using cc_in by blast
          next
            assume "s \<in> set (map snd (dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats)))))"
            hence "s \<in> set ?res" using meq by simp
            thus ?thesis using sj by auto
          qed
        next
          assume "j = i"
          have "lowest_tp ?cc \<le> i" using cc_lt lone_lt fold_min_le_base[of "map lowest_tp ?mid" "lowest_tp lone"] by simp
          moreover have "i \<le> highest_tp ?cc" using cc_ht lone_ht fold_max_ge_base[of "highest_tp lone" "map highest_tp ?mid"] by simp
          ultimately have "j \<in> {lowest_tp ?cc..highest_tp ?cc}" using \<open>j = i\<close> by simp
          thus ?thesis using cc_in by blast
        qed
      qed
      have c6: "\<forall>i' j. (v,i',j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (live_verdicts m I obs ?\<beta>') \<longrightarrow>
                  (if \<exists>k. (v,k,j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (live_verdicts m I obs ?\<beta>') \<and> tp_qualifies I obs j k
                   then \<exists>s\<in>set ?res. j \<in> {lowest_tp s..highest_tp s}
                   else \<exists>s\<in>set (parked sats). beta_tp s = j)"
      proof (intro allI impI)
        fix i' j assume seqj: "(v,i',j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (live_verdicts m I obs ?\<beta>')"
        show "(if \<exists>k. (v,k,j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (live_verdicts m I obs ?\<beta>') \<and> tp_qualifies I obs j k
               then \<exists>s\<in>set ?res. j \<in> {lowest_tp s..highest_tp s}
               else \<exists>s\<in>set (parked sats). beta_tp s = j)"
        proof (cases "j = i")
          case True
          have condj: "\<exists>k. (v,k,j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (live_verdicts m I obs ?\<beta>') \<and> tp_qualifies I obs j k" using cond_i True by simp
          have "\<exists>s\<in>set ?res. j \<in> {lowest_tp s..highest_tp s}" using reg_lift True by blast
          thus ?thesis using condj by simp
        next
          case False
          have eq_tuple: "(v,i',j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (live_verdicts m I obs ooov\<beta>)" using seqj seq_eq_off[OF False] by simp
          have cond_eq: "(\<exists>k. (v,k,j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (live_verdicts m I obs ?\<beta>') \<and> tp_qualifies I obs j k)
                       = (\<exists>k. (v,k,j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (live_verdicts m I obs ooov\<beta>) \<and> tp_qualifies I obs j k)"
            using seq_eq_off[OF False] by blast
          from c6_base eq_tuple
          have base: "(if \<exists>k. (v,k,j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (live_verdicts m I obs ooov\<beta>) \<and> tp_qualifies I obs j k
                       then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
                       else \<exists>s\<in>set (parked sats). beta_tp s = j)" by blast
          show ?thesis
          proof (cases "\<exists>k. (v,k,j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (live_verdicts m I obs ooov\<beta>) \<and> tp_qualifies I obs j k")
            case True
            with base have "\<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}" by simp
            hence "\<exists>s\<in>set ?res. j \<in> {lowest_tp s..highest_tp s}" using reg_lift by auto
            thus ?thesis using True cond_eq by simp
          next
            case False
            with base have wpark: "\<exists>s\<in>set (parked sats). beta_tp s = j" by simp
            have ncond': "\<not> (\<exists>k. (v,k,j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (live_verdicts m I obs ?\<beta>') \<and> tp_qualifies I obs j k)"
              using False cond_eq by simp
            from wpark show ?thesis by (simp add: if_not_P[OF ncond'])
          qed
        qed
      qed
      have eok_mid: "\<forall>e\<in>insert lone (set ?mid). sat_endpoints_ok I obs e"
        using eok_lone eok_act'' mid_sub by auto
      have eok_cc: "sat_endpoints_ok I obs ?cc"
        by (rule chain_merge_endpoints[OF wfobs cc_wf eok_mid])
      have c_eok: "\<forall>s\<in>set ?res. sat_endpoints_ok I obs s"
        unfolding meq using eok_act'' eok_cc
        by (auto dest!: set_zip_rightD set_takeWhileD set_dropWhile_subset[THEN subsetD])
      have c9mrg: "\<forall>s\<in>set (fst (merge_sat_into_active Temporal.Past lone ?conn (active sats))). \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>"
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
        have live_mid: "\<forall>s\<in>set ?mid. \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>" using live_act mid_sub by blast
        have live_cc: "\<forall>k\<in>{lowest_tp (fst (chain_merge Temporal.Past lone ?mid [])) + 1 .. lowest_out (fst (chain_merge Temporal.Past lone ?mid []))}. (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>"
          by (rule chain_merge_run_covered[where proj=proj and v=v, OF live_lone live_mid])
        show ?thesis unfolding meq_h using live_act live_cc pre_sub post_sub by auto
      qed
      have aalive'': "\<forall>s\<in>set ?res. live_tp m I obs (highest_tp s)"
      proof -
        have le: "highest_tp lone \<le> highest_tp ?cc"
          using cc_ht fold_max_ge_base[of "highest_tp lone" "map highest_tp ?mid"] by simp
        have cc_alive: "live_tp m I obs (highest_tp ?cc)"
          using live_tp_upward[OF wfobs le] livei lone_ht by simp
        show ?thesis unfolding meq using aalive cc_alive
          by (auto dest!: set_zip_rightD set_takeWhileD set_dropWhile_subset[THEN subsetD])
      qed
      show ?thesis
        unfolding result_eq inner_eq wf_Sats_Past_def Sats.sel
        using c1 c2 sorted_p c4 c_eok run_park'' park_beta\<beta>' c6 c9mrg aalive'' palive by blast
    qed
  qed
qed

lemma wf_Sats_Past_cong:
  assumes a: "\<forall>j. ((proj v, j) \<in> ooov\<alpha>') = ((proj v, j) \<in> ooov\<alpha>)"
      and b: "\<forall>j. ((v, j) \<in> ooov\<beta>') = ((v, j) \<in> ooov\<beta>)"
  shows "wf_Sats Temporal.Past m proj I obs ooov\<alpha>' ooov\<beta>' v sats = wf_Sats Temporal.Past m proj I obs ooov\<alpha> ooov\<beta> v sats"
  using a b by (simp add: wf_Sats_Past_def wf_Sat_pre_def wf_Sat_def active_beta_def SEQ_def region_subsumes_def live_verdicts_def)

lemma compute_neg_sat_Inr_newreach:
  assumes cs: "compute_neg_sat Temporal.Past i I obs (get_anti_sequence Temporal.Past pseq i (wm_\<alpha> - 1)) = (Inr lone, ov)"
      and wfobs: "wf_obs_seq obs"
      and inv: "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
  shows "{lowest_out lone .. highest_out lone}
       = {m. (v, m, i) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v, i) ooov\<beta>) \<and> tp_qualifies I obs i m}"
proof -
  have wfl: "wf_Sat Temporal.Past proj I obs (absent_below wm_\<alpha> ooov\<alpha>) (insert (v, i) ooov\<beta>) v lone"
    by (rule compute_neg_sat_Inr_wf_Sat[where proj=proj and v=v, OF cs wfobs inv])
  from compute_neg_sat_Inr_shape[OF cs]
  have shp: "lone = Sat i i (get_anti_sequence Temporal.Past pseq i (wm_\<alpha> - 1)) (low ov) (up ov)" by simp
  have lt: "lowest_tp lone = i" and ht: "highest_tp lone = i" by (simp_all add: shp)
  have "{lowest_out lone .. highest_out lone}
      = {m. \<exists>j. (v, m, j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v, i) ooov\<beta>) \<and> lowest_tp lone \<le> j \<and> j \<le> highest_tp lone \<and> tp_qualifies I obs j m}"
    using wfl by (simp add: wf_Sat_Past_unfold)
  also have "... = {m. (v, m, i) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v, i) ooov\<beta>) \<and> tp_qualifies I obs i m}"
    using lt ht by auto
  finally show ?thesis .
qed

lemma insert_neg_beta_in_sats_out_gc:
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats Temporal.Past m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v sats"
      and invlive: "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> live_tp m I obs k}"
      and dist:  "distinct pseq"
      and exFr:  "0 < m \<Longrightarrow> snd (approximate_ts m obs) = enat (fst (approximate_ts m obs))"
      and imle:  "m \<le> i"
  shows "set (snd (insert_neg_beta_in_sats sats Temporal.Past i I obs (get_anti_sequence Temporal.Past pseq i (wm_\<alpha> - 1))))
       = {mm. (v, mm, i) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v, i) ooov\<beta>) \<and> tp_qualifies I obs i mm
             \<and> \<not> (\<exists>j. (v, mm, j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs j mm)}"
  (is "_ = ?D")
proof -
  have ilive: "live_tp m I obs i" using imle by (simp add: live_tp_def)
  define pseq_full where "pseq_full = sorted_list_of_set {k. (proj v, k) \<in> ooov\<alpha>}"
  have fin: "finite {k. (proj v, k) \<in> ooov\<alpha>}"
  proof (rule finite_subset[of _ "set pseq \<union> {0..<m}"])
    show "{k. (proj v, k) \<in> ooov\<alpha>} \<subseteq> set pseq \<union> {0..<m}" using invlive by (simp add: live_tp_def) fastforce
  qed simp
  have setf: "set pseq_full = {k. (proj v, k) \<in> ooov\<alpha>}" unfolding pseq_full_def using fin by simp
  have send_eq: "get_anti_sequence Temporal.Past pseq i (wm_\<alpha> - 1) = get_anti_sequence Temporal.Past pseq_full i (wm_\<alpha> - 1)"
    by (rule get_anti_sequence_live_anchor_eq[OF wfobs ilive invlive setf])
  let ?send = "get_anti_sequence Temporal.Past pseq_full i (wm_\<alpha> - 1)"
  obtain result ov where cs: "compute_neg_sat Temporal.Past i I obs ?send = (result, ov)" by fastforce
  show ?thesis unfolding send_eq
  proof (cases result)
    case (Inl sq)
    have csInl: "compute_neg_sat Temporal.Past i I obs ?send = (Inl sq, ov)" using cs Inl by simp
    have noout: "\<not> (\<exists>k. (v, k, i) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v, i) ooov\<beta>) \<and> tp_qualifies I obs i k)"
      using compute_neg_sat_Inl_no_out[where proj = proj and v = v, OF csInl wfobs setf] by simp
    have out0: "snd (insert_neg_beta_in_sats sats Temporal.Past i I obs ?send) = []"
      using csInl by (simp add: insert_neg_beta_in_sats_def insert_into_parked_def Let_def split: prod.split)
    have "?D = {}" using noout by blast
    thus "set (snd (insert_neg_beta_in_sats sats Temporal.Past i I obs ?send)) = ?D" using out0 by simp
  next
    case (Inr lone)
    have csInr: "compute_neg_sat Temporal.Past i I obs ?send = (Inr lone, ov)" using cs Inr by simp
    have out_eq: "snd (insert_neg_beta_in_sats sats Temporal.Past i I obs ?send)
        = snd (insert_into_active_inner Temporal.Past (active sats) lone True)"
      using csInr by (simp add: insert_neg_beta_in_sats_def insert_into_active_def Let_def split: prod.split)
    have wfl: "wf_Sat Temporal.Past proj I obs (absent_below wm_\<alpha> ooov\<alpha>) (insert (v, i) ooov\<beta>) v lone"
      by (rule compute_neg_sat_Inr_wf_Sat[where proj = proj and v = v, OF csInr wfobs setf])
    have lonef: "lowest_tp lone \<le> lowest_out lone \<and> lowest_out lone \<le> highest_out lone \<and> highest_out lone \<le> seq lone"
      using wfl by (auto simp: wf_Sat_Past_unfold)
    from wf[unfolded wf_Sats_Past_def]
    have wfa: "\<forall>s\<in>set (active sats). wf_Sat Temporal.Past proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v s"
      and srt: "sorted_wrt (\<lambda>a b. highest_tp a < lowest_tp b) (active sats)"
      and nov: "\<not> overlap (active sats) Temporal.Past" by blast+
    have uo: "set (snd (insert_into_active_inner Temporal.Past (active sats) lone True))
        = {lowest_out lone..highest_out lone} - (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
      by (rule insert_into_active_inner_out[OF wfobs wfa srt nov lonef])
    have nr: "{lowest_out lone..highest_out lone}
        = {mm. (v, mm, i) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v, i) ooov\<beta>) \<and> tp_qualifies I obs i mm}"
      by (rule compute_neg_sat_Inr_newreach[where proj = proj and v = v and ooov\<beta> = ooov\<beta>, OF csInr wfobs setf])
    have oar_eq: "{mm. mm \<in> {lowest_out lone..highest_out lone} \<and> mm \<in> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})}
        = {mm. mm \<in> {lowest_out lone..highest_out lone} \<and> (\<exists>j. (v, mm, j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs j mm)}"
    proof (rule set_eqI, simp only: mem_Collect_eq, rule iffI)
      fix mm assume "mm \<in> {lowest_out lone..highest_out lone} \<and> mm \<in> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
      hence mn: "mm \<in> {lowest_out lone..highest_out lone}" and ma: "mm \<in> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})" by auto
      from ma obtain s where s: "s \<in> set (active sats)" and mms: "mm \<in> {lowest_out s..highest_out s}" by blast
      have "\<exists>j. (v, mm, j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs j mm"
        using active_out_imp_seq_gc[OF wf s] mms by auto
      thus "mm \<in> {lowest_out lone..highest_out lone} \<and> (\<exists>j. (v, mm, j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs j mm)" using mn by auto
    next
      fix mm assume "mm \<in> {lowest_out lone..highest_out lone} \<and> (\<exists>j. (v, mm, j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs j mm)"
      hence mn: "mm \<in> {lowest_out lone..highest_out lone}" and mfull: "\<exists>j. (v, mm, j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs j mm" by auto
      have "(v, mm, i) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v, i) ooov\<beta>)" using mn nr by auto
      hence "i \<le> mm" by (simp add: SEQ_def)
      hence mge: "m \<le> mm" using imle by simp
      from mfull obtain j where jseq: "(v, mm, j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta>" and jqual: "tp_qualifies I obs j mm" by blast
      have jlive: "live_tp m I obs j" by (rule qual_anchor_live[OF wfobs exFr jqual mge])
      have "(v, j) \<in> ooov\<beta>" using jseq by (simp add: SEQ_def)
      hence "(v, j) \<in> live_verdicts m I obs ooov\<beta>" using jlive by (simp add: live_verdicts_def)
      hence jseqlive: "(v, mm, j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (live_verdicts m I obs ooov\<beta>)" using jseq by (auto simp: SEQ_def live_verdicts_def)
      have "mm \<in> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
        using seq_imp_active_out_gc[OF wf jseqlive jqual] by auto
      thus "mm \<in> {lowest_out lone..highest_out lone} \<and> mm \<in> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})" using mn by auto
    qed
    have "set (snd (insert_neg_beta_in_sats sats Temporal.Past i I obs ?send))
        = {lowest_out lone..highest_out lone} - (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
      using out_eq uo by simp
    also have "... = {lowest_out lone..highest_out lone} - {mm. \<exists>j. (v, mm, j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs j mm}"
      using oar_eq[unfolded set_eq_iff mem_Collect_eq] by blast
    also have "... = ?D" using nr by auto
    finally show "set (snd (insert_neg_beta_in_sats sats Temporal.Past i I obs ?send)) = ?D" .
  qed
qed

lemma negbeta_delta_eq:
  assumes pe: "perm_tuple (attrs 2) (attrs 1) = proj"
  shows "NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> (insert (v, i) ooov\<beta>) - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>
       = (\<lambda>m. (v, m)) ` {m. (v, m, i) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v, i) ooov\<beta>) \<and> tp_qualifies I obs i m
                          \<and> \<not> (\<exists>j. (v, m, j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs j m)}"
proof -
  define D where "D = {m. (v, m, i) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v, i) ooov\<beta>) \<and> tp_qualifies I obs i m
                          \<and> \<not> (\<exists>j. (v, m, j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs j m)}"
  have NSeq: "\<And>C. NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> C = {(w, m). \<exists>j. (w, m, j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) C \<and> tp_qualifies I obs j m}"
    by (auto simp: NEGSINCE_def SEQ_def absent_below_def pe)
  have seqoff: "\<And>w m j. (w, j) \<in> ooov\<beta> \<Longrightarrow> (w, m, j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v, i) ooov\<beta>) \<Longrightarrow> (w, m, j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta>"
    by (auto simp: SEQ_def)
  have eq: "NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> (insert (v, i) ooov\<beta>) - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta> = (\<lambda>m. (v, m)) ` D"
  proof (rule set_eqI, rule iffI)
    fix wm assume "wm \<in> NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> (insert (v, i) ooov\<beta>) - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>"
    then obtain w m where wm: "wm = (w, m)" and inN: "(w, m) \<in> NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> (insert (v, i) ooov\<beta>)"
      and ninN: "(w, m) \<notin> NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>" by (cases wm) auto
    from inN NSeq obtain j where seqj: "(w, m, j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v, i) ooov\<beta>)" and tqj: "tp_qualifies I obs j m" by auto
    have wjB: "(w, j) \<in> insert (v, i) ooov\<beta>" using seqj by (auto simp: SEQ_def)
    have wvi: "w = v \<and> j = i"
    proof (rule ccontr)
      assume "\<not> (w = v \<and> j = i)"
      hence "(w, j) \<in> ooov\<beta>" using wjB by auto
      hence "(w, m, j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta>" using seqj seqoff by blast
      hence "(w, m) \<in> NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>" using NSeq tqj by auto
      thus False using ninN by simp
    qed
    hence wv: "w = v" and ji: "j = i" by auto
    have "(v, m, i) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v, i) ooov\<beta>)" using seqj wv ji by simp
    moreover have "tp_qualifies I obs i m" using tqj ji by simp
    moreover have "\<not> (\<exists>j. (v, m, j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs j m)"
      using ninN NSeq wv by auto
    ultimately have "m \<in> D" by (simp add: D_def)
    thus "wm \<in> (\<lambda>m. (v, m)) ` D" using wm wv by auto
  next
    fix wm assume "wm \<in> (\<lambda>m. (v, m)) ` D"
    then obtain m where wm: "wm = (v, m)" and mD: "m \<in> D" by auto
    from mD have seqi: "(v, m, i) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v, i) ooov\<beta>)"
      and tqi: "tp_qualifies I obs i m"
      and nold: "\<not> (\<exists>j. (v, m, j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs j m)" by (auto simp: D_def)
    have "(v, m) \<in> NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> (insert (v, i) ooov\<beta>)" using seqi tqi NSeq by auto
    moreover have "(v, m) \<notin> NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>" using nold NSeq by auto
    ultimately show "wm \<in> NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> (insert (v, i) ooov\<beta>) - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>"
      using wm by simp
  qed
  thus ?thesis by (simp only: D_def)
qed

lemma wf_Sats_Past_empty_no_liveb:
  assumes "\<not> (\<exists>j. (v, j) \<in> ooov\<beta> \<and> live_tp m I obs j)"
  shows "wf_Sats Temporal.Past m proj I obs ooov\<alpha> ooov\<beta> v (Sats [] [])"
proof -
  have noseq: "\<not> (\<exists>i j. (v, i, j) \<in> SEQ proj ooov\<alpha> (live_verdicts m I obs ooov\<beta>))"
  proof (rule notI)
    assume "\<exists>i j. (v, i, j) \<in> SEQ proj ooov\<alpha> (live_verdicts m I obs ooov\<beta>)"
    then obtain i j where ij: "(v, i, j) \<in> SEQ proj ooov\<alpha> (live_verdicts m I obs ooov\<beta>)" by blast
    have "live_tp m I obs j" using ij by (rule SEQ_live_anchor)
    moreover have "(v, j) \<in> ooov\<beta>" using ij by (auto simp: SEQ_def live_verdicts_def)
    ultimately show False using assms by blast
  qed
  show ?thesis using noseq by (auto simp: wf_Sats_Past_def)
qed

lemma compute_neg_sat_Inr_seqmax:
  assumes cs:  "compute_neg_sat Temporal.Past i I obs (get_anti_sequence Temporal.Past pseq i (wm_\<alpha> - 1)) = (Inr sat, r)"
      and inv: "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
  shows "(proj v, seq sat + 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>"
proof -
  have seqs: "seq sat = get_anti_sequence Temporal.Past pseq i (wm_\<alpha> - 1)" using compute_neg_sat_Inr_shape[OF cs] by simp
  have "wm_\<alpha> - 1 \<le> get_anti_sequence Temporal.Past pseq i (wm_\<alpha> - 1) \<or> get_anti_sequence Temporal.Past pseq i (wm_\<alpha> - 1) + 1 \<in> set pseq"
    by (rule get_anti_sequence_Past_maximal)
  thus ?thesis
  proof
    assume "wm_\<alpha> - 1 \<le> get_anti_sequence Temporal.Past pseq i (wm_\<alpha> - 1)"
    hence "wm_\<alpha> \<le> seq sat + 1" using seqs by linarith
    thus ?thesis by (simp add: absent_below_def)
  next
    assume "get_anti_sequence Temporal.Past pseq i (wm_\<alpha> - 1) + 1 \<in> set pseq"
    hence "(proj v, seq sat + 1) \<in> ooov\<alpha>" using seqs inv by simp
    thus ?thesis by (simp add: absent_below_def)
  qed
qed

lemma compute_neg_sat_Inl_seqmax:
  assumes cs:  "compute_neg_sat Temporal.Past i I obs (get_anti_sequence Temporal.Past pseq i (wm_\<alpha> - 1)) = (Inl seq_val, r)"
      and inv: "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
  shows "beta_tp seq_val \<le> sequence seq_val \<and> (proj v, sequence seq_val + 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>"
proof -
  have shape: "seq_val = Seq i (get_anti_sequence Temporal.Past pseq i (wm_\<alpha> - 1))"
    using cs by (auto simp: compute_neg_sat_def Let_def split: if_splits)
  hence sequ: "sequence seq_val = get_anti_sequence Temporal.Past pseq i (wm_\<alpha> - 1)" and btp: "beta_tp seq_val = i" by simp_all
  have bm: "beta_tp seq_val \<le> sequence seq_val" using btp sequ get_anti_sequence_Past_floor by metis
  have "wm_\<alpha> - 1 \<le> get_anti_sequence Temporal.Past pseq i (wm_\<alpha> - 1) \<or> get_anti_sequence Temporal.Past pseq i (wm_\<alpha> - 1) + 1 \<in> set pseq"
    by (rule get_anti_sequence_Past_maximal)
  hence "(proj v, sequence seq_val + 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>"
  proof
    assume "wm_\<alpha> - 1 \<le> get_anti_sequence Temporal.Past pseq i (wm_\<alpha> - 1)"
    hence "wm_\<alpha> \<le> sequence seq_val + 1" using sequ by linarith
    thus ?thesis by (simp add: absent_below_def)
  next
    assume "get_anti_sequence Temporal.Past pseq i (wm_\<alpha> - 1) + 1 \<in> set pseq"
    hence "(proj v, sequence seq_val + 1) \<in> ooov\<alpha>" using sequ inv by simp
    thus ?thesis by (simp add: absent_below_def)
  qed
  thus ?thesis using bm by simp
qed

lemma insert_neg_beta_in_sats_seqmax:
  assumes inv: "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
    and amax: "\<forall>s\<in>set (active sats). (proj v, seq s + 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>"
    and pmax: "\<forall>s\<in>set (parked sats). beta_tp s \<le> sequence s \<and> (proj v, sequence s + 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>"
  shows "(\<forall>s\<in>set (active (fst (insert_neg_beta_in_sats sats Temporal.Past i I obs (get_anti_sequence Temporal.Past pseq i (wm_\<alpha> - 1))))). (proj v, seq s + 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>)
       \<and> (\<forall>s\<in>set (parked (fst (insert_neg_beta_in_sats sats Temporal.Past i I obs (get_anti_sequence Temporal.Past pseq i (wm_\<alpha> - 1))))). beta_tp s \<le> sequence s \<and> (proj v, sequence s + 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>)"
proof -
  obtain res r where cs: "compute_neg_sat Temporal.Past i I obs (get_anti_sequence Temporal.Past pseq i (wm_\<alpha> - 1)) = (res, r)" by fastforce
  show ?thesis
  proof (cases res)
    case (Inr sat_val)
    have satmax: "(proj v, seq sat_val + 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>" by (rule compute_neg_sat_Inr_seqmax[where proj=proj and v=v, OF cs[unfolded Inr] inv])
    have eq: "insert_neg_beta_in_sats sats Temporal.Past i I obs (get_anti_sequence Temporal.Past pseq i (wm_\<alpha> - 1)) = insert_into_active Temporal.Past sats sat_val True"
      using cs Inr by (simp add: insert_neg_beta_in_sats_def Let_def case_prod_beta)
    have actmax: "\<forall>s\<in>set (active (fst (insert_into_active Temporal.Past sats sat_val True))). (proj v, seq s + 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>"
      using insert_into_active_inner_seqmax[where proj=proj and v=v, OF amax satmax] by (simp add: insert_into_active_def case_prod_beta)
    have parkeq: "parked (fst (insert_into_active Temporal.Past sats sat_val True)) = parked sats"
      by (simp add: insert_into_active_def case_prod_beta)
    show ?thesis using eq actmax parkeq pmax by simp
  next
    case (Inl seq_val)
    have svmax: "beta_tp seq_val \<le> sequence seq_val \<and> (proj v, sequence seq_val + 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>" by (rule compute_neg_sat_Inl_seqmax[where proj=proj and v=v, OF cs[unfolded Inl] inv])
    have eq: "insert_neg_beta_in_sats sats Temporal.Past i I obs (get_anti_sequence Temporal.Past pseq i (wm_\<alpha> - 1)) = insert_into_parked sats seq_val"
      using cs Inl by (simp add: insert_neg_beta_in_sats_def Let_def case_prod_beta)
    have acteq: "active (fst (insert_into_parked sats seq_val)) = active sats"
      by (simp add: insert_into_parked_def Let_def split: if_splits)
    have parksub: "set (parked (fst (insert_into_parked sats seq_val))) \<subseteq> insert seq_val (set (parked sats))"
      by (auto simp: insert_into_parked_def Let_def split: if_splits)
    show ?thesis using eq acteq parksub pmax svmax amax by auto
  qed
qed

lemma insert_neg_beta_in_sats_seqmax_gc:
  assumes invlive: "set pseq = {j. (proj v, j) \<in> ooov\<alpha> \<and> live_tp m I obs j}"
    and amax: "\<forall>s\<in>set (active sats). (proj v, seq s + 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>"
    and pmax: "\<forall>s\<in>set (parked sats). beta_tp s \<le> sequence s \<and> (proj v, sequence s + 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>"
    and wfobs: "wf_obs_seq obs"
    and livei: "live_tp m I obs i"
  shows "(\<forall>s\<in>set (active (fst (insert_neg_beta_in_sats sats Temporal.Past i I obs (get_anti_sequence Temporal.Past pseq i (wm_\<alpha> - 1))))). (proj v, seq s + 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>)
       \<and> (\<forall>s\<in>set (parked (fst (insert_neg_beta_in_sats sats Temporal.Past i I obs (get_anti_sequence Temporal.Past pseq i (wm_\<alpha> - 1))))). beta_tp s \<le> sequence s \<and> (proj v, sequence s + 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>)"
proof -
  define pseq_full where "pseq_full = sorted_list_of_set {j. (proj v, j) \<in> ooov\<alpha>}"
  have fin: "finite {j. (proj v, j) \<in> ooov\<alpha>}"
  proof (rule finite_subset[of _ "set pseq \<union> {0..<m}"])
    show "{j. (proj v, j) \<in> ooov\<alpha>} \<subseteq> set pseq \<union> {0..<m}" using invlive by (simp add: live_tp_def) fastforce
  qed simp
  have setf: "set pseq_full = {j. (proj v, j) \<in> ooov\<alpha>}" unfolding pseq_full_def using fin by simp
  have sendeq: "get_anti_sequence Temporal.Past pseq i (wm_\<alpha> - 1) = get_anti_sequence Temporal.Past pseq_full i (wm_\<alpha> - 1)"
    by (rule get_anti_sequence_live_anchor_eq[OF wfobs livei invlive setf])
  show ?thesis
    unfolding sendeq by (rule insert_neg_beta_in_sats_seqmax[where proj=proj and v=v and ooov\<alpha>=ooov\<alpha>, OF setf amax pmax])
qed

lemma insert_neg_alpha_seqmax:
  assumes sm: "sats_maximal proj A sats_seqs"
  shows "sats_maximal proj A (insert_neg_alpha vk i obs I back_index sats_seqs)"
unfolding sats_maximal_def
proof (intro allI impI)
  fix \<alpha>k inn pq \<beta>k sts
  assume a: "insert_neg_alpha vk i obs I back_index sats_seqs \<alpha>k = Some (inn, pq)" and b: "inn \<beta>k = Some sts"
  show "active_seq_maximal proj A \<beta>k sts \<and> parked_seq_maximal proj A \<beta>k sts"
  proof (cases "sats_seqs vk")
    case None
    show ?thesis
    proof (cases "\<alpha>k = vk")
      case True
      hence "inn = Map.empty" using a None by (simp add: insert_neg_alpha_def)
      thus ?thesis using b by simp
    next
      case False
      hence "sats_seqs \<alpha>k = Some (inn, pq)" using a None by (simp add: insert_neg_alpha_def)
      thus ?thesis using sm b by (auto simp: sats_maximal_def)
    qed
  next
    case (Some ipv)
    obtain innv pv where ipv: "ipv = (innv, pv)" by (cases ipv)
    show ?thesis
    proof (cases "\<alpha>k = vk")
      case True
      hence "inn = innv" using a Some ipv by (simp add: insert_neg_alpha_def)
      hence "innv \<beta>k = Some sts" using b by simp
      thus ?thesis using sm Some ipv by (auto simp: sats_maximal_def)
    next
      case False
      hence "sats_seqs \<alpha>k = Some (inn, pq)" using a Some ipv by (simp add: insert_neg_alpha_def)
      thus ?thesis using sm b by (auto simp: sats_maximal_def)
    qed
  qed
qed

lemma clean_up_inner_mapping_lookup_some:
  assumes cu: "clean_up_inner_mapping Temporal.Past f_tp I obs \<beta>s mapping = (\<beta>s', inner')"
      and lk: "inner' b' = Some sats'"
  shows "\<exists>sat0. mapping b' = Some sat0 \<and> clean_up_sats Temporal.Past f_tp I obs b' sat0 = Some (b', sats')"
proof -
  have inner'_eq: "inner' = map_of (map the (filter (\<lambda>i. i \<noteq> None) (map (\<lambda>b. case mapping b of None \<Rightarrow> None | Some sats \<Rightarrow> clean_up_sats Temporal.Past f_tp I obs b sats) \<beta>s)))"
    using cu by (simp add: clean_up_inner_mapping_def Let_def)
  from lk inner'_eq have "map_of (map the (filter (\<lambda>i. i \<noteq> None) (map (\<lambda>b. case mapping b of None \<Rightarrow> None | Some sats \<Rightarrow> clean_up_sats Temporal.Past f_tp I obs b sats) \<beta>s))) b' = Some sats'" by simp
  from map_of_clean_lookup[OF this] obtain b where
    someb: "(case mapping b of None \<Rightarrow> None | Some sats \<Rightarrow> clean_up_sats Temporal.Past f_tp I obs b sats) = Some (b', sats')" by auto
  show ?thesis
  proof (cases "mapping b")
    case None with someb show ?thesis by simp
  next
    case (Some sats)
    with someb have cs: "clean_up_sats Temporal.Past f_tp I obs b sats = Some (b', sats')" by simp
    have bb: "b' = b" using clean_up_sats_subset[OF cs] by simp
    show ?thesis using Some cs bb by auto
  qed
qed

lemma clean_up_temporal_preserves_sats_maximal:
  assumes cu: "clean_up_temporal Temporal.Past fr I obs back_index mapping = (back_index', sats_seqs')"
      and sm: "sats_maximal proj ooov\<alpha> mapping"
  shows "sats_maximal proj ooov\<alpha> sats_seqs'"
  unfolding sats_maximal_def
proof (intro allI impI)
  fix \<alpha> inner' pseq' b' sats'
  assume lk: "sats_seqs' \<alpha> = Some (inner', pseq')" and lkb: "inner' b' = Some sats'"
  from clean_up_temporal_mapping_lookup[OF cu lk] obtain inner pseq \<beta>s' where
    mp: "mapping \<alpha> = Some (inner, pseq)"
    and ci: "(\<beta>s', inner') = clean_up_inner_mapping Temporal.Past fr I obs (back_index_all_\<beta> \<alpha> back_index) inner" by blast
  from clean_up_inner_mapping_lookup_some[OF ci[symmetric] lkb] obtain sat0 where
    i0: "inner b' = Some sat0" and cs: "clean_up_sats Temporal.Past fr I obs b' sat0 = Some (b', sats')" by blast
  have sub: "set (active sats') \<subseteq> set (active sat0) \<and> set (parked sats') \<subseteq> set (parked sat0)"
    using clean_up_sats_subset[OF cs] by simp
  have m0: "active_seq_maximal proj ooov\<alpha> b' sat0 \<and> parked_seq_maximal proj ooov\<alpha> b' sat0"
    using sm mp i0 by (auto simp: sats_maximal_def)
  show "active_seq_maximal proj ooov\<alpha> b' sats' \<and> parked_seq_maximal proj ooov\<alpha> b' sats'"
    using m0 sub by (auto simp: active_seq_maximal_def parked_seq_maximal_def)
qed

section \<open>PART III: the NegUntil state machine\<close>

text \<open>The Future half, verbatim from the absorbed prefix track.\<close>

definition anti_pseq_fn_sat_fut :: "nat \<Rightarrow> nat \<Rightarrow> Sat \<Rightarrow> nat list \<Rightarrow> Sat" where
  "anti_pseq_fn_sat_fut mval wmi sat pseq = Sat (lowest_tp sat) (highest_tp sat)
     (if lowest_tp sat < mval \<or> wmi < lowest_tp sat then seq sat
      else get_anti_sequence Temporal.Future pseq (lowest_tp sat) (wmi - 1))
     (lowest_out sat) (highest_out sat)"

definition anti_pseq_fn_seq_fut :: "nat \<Rightarrow> Seq \<Rightarrow> nat list \<Rightarrow> Seq" where
  "anti_pseq_fn_seq_fut wmi sv pseq = Seq (beta_tp sv) (if wmi < beta_tp sv then beta_tp sv else get_anti_sequence Temporal.Future pseq (beta_tp sv) (wmi - 1))"

definition neg_comp_res_fut :: "nat \<Rightarrow> nat \<Rightarrow> tp \<Rightarrow> Sats \<Rightarrow> obs_seq \<Rightarrow> Interval.\<I> \<Rightarrow> nat list \<Rightarrow> (Sats \<times> nat list)" where
 "neg_comp_res_fut mval wmi tp sats obs I pseq = (
    let 
      parked' = map (\<lambda>sat. anti_pseq_fn_seq_fut wmi sat pseq) (parked sats);
      active' = map (\<lambda>sat. anti_pseq_fn_sat_fut mval wmi sat pseq) (active sats);
      sats' = Sats active' parked'
   in update_sats_time Temporal.Future sats' obs I)"

definition NEGUNTIL :: "Interval.\<I> \<Rightarrow> obs_seq \<Rightarrow> (2 \<Rightarrow> nat list) \<Rightarrow> nat \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set" where
  "NEGUNTIL I obs attrs \<alpha>f A B =
    {(v, i).
      \<exists>j \<ge> i. (v, j) \<in> B \<and>
      (\<forall>k \<in> {i ..< j}. k < \<alpha>f \<and> (perm_tuple (attrs 2) (attrs 1) v, k) \<notin> A) \<and>
      tp_qualifies I obs i j}"

lemma insert_neg_alpha_seqmax_fut:
  assumes sm: "sats_maximal_fut proj A sats_seqs"
  shows "sats_maximal_fut proj A (insert_neg_alpha vk i obs I back_index sats_seqs)"
unfolding sats_maximal_fut_def
proof (intro allI impI)
  fix \<alpha>k inn pq \<beta>k sts
  assume a: "insert_neg_alpha vk i obs I back_index sats_seqs \<alpha>k = Some (inn, pq)" and b: "inn \<beta>k = Some sts"
  show "active_seq_maximal_fut proj A \<beta>k sts \<and> parked_seq_maximal_fut proj A \<beta>k sts"
  proof (cases "sats_seqs vk")
    case None
    show ?thesis
    proof (cases "\<alpha>k = vk")
      case True
      hence "inn = Map.empty" using a None by (simp add: insert_neg_alpha_def)
      thus ?thesis using b by simp
    next
      case False
      hence "sats_seqs \<alpha>k = Some (inn, pq)" using a None by (simp add: insert_neg_alpha_def)
      thus ?thesis using sm b by (auto simp: sats_maximal_fut_def)
    qed
  next
    case (Some ipv)
    obtain innv pv where ipv: "ipv = (innv, pv)" by (cases ipv)
    show ?thesis
    proof (cases "\<alpha>k = vk")
      case True
      hence "inn = innv" using a Some ipv by (simp add: insert_neg_alpha_def)
      hence "innv \<beta>k = Some sts" using b by simp
      thus ?thesis using sm Some ipv by (auto simp: sats_maximal_fut_def)
    next
      case False
      hence "sats_seqs \<alpha>k = Some (inn, pq)" using a Some ipv by (simp add: insert_neg_alpha_def)
      thus ?thesis using sm b by (auto simp: sats_maximal_fut_def)
    qed
  qed
qed

lemma compute_neg_sat_Inr_shape_fut:
  assumes "compute_neg_sat Temporal.Future i I obs send = (Inr sat, r)"
  shows "sat = Sat i i send (low r) (up r) \<and> r = qual_band_fut I obs i (Range send i) \<and> low r \<le> up r"
proof -
  from assms
  have rov: "r = qual_band_fut I obs i (Range send i)"
    and sat: "sat = Sat i i send (low r) (up r)"
    and ne:  "r \<noteq> Empty"
    by (auto simp: compute_neg_sat_def Let_def split: if_splits)
  have "low r \<le> up r"
  proof (cases r)
    case Empty thus ?thesis using ne by simp
  next
    case (Range l u)
    hence "qual_band_fut I obs i (Range send i) = Ranges.Range l u" using rov by simp
    thus ?thesis using Range qual_band_fut_le by fastforce
  qed
  thus ?thesis using rov sat by simp
qed

lemma wf_Sats_Future_cong:
  assumes a: "\<forall>j. ((proj v, j) \<in> ooov\<alpha>') = ((proj v, j) \<in> ooov\<alpha>)"
      and b: "\<forall>j. ((v, j) \<in> ooov\<beta>') = ((v, j) \<in> ooov\<beta>)"
  shows "wf_Sats Temporal.Future m proj I obs ooov\<alpha>' ooov\<beta>' v sats = wf_Sats Temporal.Future m proj I obs ooov\<alpha> ooov\<beta> v sats"
  using a b by (simp add: wf_Sats_Future_def wf_Sat_pre_def wf_Sat_Future_def SEQ_fut_def region_subsumes_fut_def)

lemma compute_neg_sat_Inr_endpoints_fut:
  assumes cs: "compute_neg_sat Temporal.Future i I obs send = (Inr lone, ov)"
  shows "sat_endpoints_ok_fut I obs lone"
proof -
  from compute_neg_sat_Inr_shape_fut[OF cs]
  have lone_eq: "lone = Sat i i send (low ov) (up ov)"
   and ov_eq:   "ov = qual_band_fut I obs i (Ranges.Range send i)"
   and lohi:    "low ov \<le> up ov" by auto
  have ne: "ov \<noteq> Empty" using cs by (auto simp: compute_neg_sat_def Let_def split: if_splits)
  obtain lo hi where ov_R: "ov = Range lo hi" using ne by (cases ov) auto
  have qb: "qual_band_fut I obs i (Ranges.Range send i) = Ranges.Range lo hi" using ov_eq ov_R by simp
  let ?Q = "{k \<in> {send..i}. tp_qualifies I obs k i}"
  have fin: "finite ?Q" by auto
  have Qne: "?Q \<noteq> {}" and lo_eq2: "lo = Min ?Q" and hi_eq2: "hi = Max ?Q"
    using qb by (auto simp: qual_band_fut_def Let_def split: if_splits)
  have loQ: "lo \<in> ?Q" using lo_eq2 Min_in[OF fin Qne] by simp
  have hiQ: "hi \<in> ?Q" using hi_eq2 Max_in[OF fin Qne] by simp
  have Slo: "send \<le> lo" and hii: "hi \<le> i" using loQ hiQ by auto
  show ?thesis
    unfolding sat_endpoints_ok_fut_def lone_eq Sat.sel
    using qb ov_R Slo hii lohi by auto
qed

lemma neg_new_sat_wf_fut:
  assumes wfobs: "wf_obs_seq obs"
      and cs: "compute_neg_sat Temporal.Future i I obs send = (Inr lone, ov)"
      and run_abs: "\<forall>k\<in>{send..<i}. (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>"
      and send_lb: "\<And>mm. (v, mm, i) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v, i) ooov\<beta>) \<Longrightarrow> tp_qualifies I obs mm i \<Longrightarrow> send \<le> mm"
      and send_i: "send \<le> i"
  shows "wf_Sat Temporal.Future proj I obs (absent_below wm_\<alpha> ooov\<alpha>) (insert (v, i) ooov\<beta>) v lone"
proof -
  from compute_neg_sat_Inr_shape_fut[OF cs]
  have lone_eq: "lone = Sat i i send (low ov) (up ov)" and ov_eq: "ov = qual_band_fut I obs i (Range send i)" and lohi: "low ov \<le> up ov" by auto
  have ne: "ov \<noteq> Empty" using cs by (auto simp: compute_neg_sat_def Let_def split: if_splits)
  obtain lo hi where ov_R: "ov = Range lo hi" using ne by (cases ov) auto
  have memiff: "\<And>q. in_range q ov = (send \<le> q \<and> q \<le> i \<and> tp_qualifies I obs q i)"
  proof -
    fix q
    have "in_range q ov = (in_range q (Range send i) \<and> q \<le> i \<and> tp_qualifies I obs q i)"
      unfolding ov_eq by (rule qual_band_fut_in_range[OF wfobs])
    thus "in_range q ov = (send \<le> q \<and> q \<le> i \<and> tp_qualifies I obs q i)" by (simp add: in_range_def)
  qed
  have lo_mem: "in_range lo ov" and hi_mem: "in_range hi ov" using ov_R lohi by (simp_all add: in_range_def)
  have Slo: "send \<le> low ov" and loi: "low ov \<le> i" using memiff[of lo] lo_mem ov_R by (auto simp: in_range_def)
  have Shi: "send \<le> up ov" and hii: "up ov \<le> i" using memiff[of hi] hi_mem ov_R by (auto simp: in_range_def)
  have alpha: "\<And>k. send \<le> k \<Longrightarrow> k < i \<Longrightarrow> (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>" using run_abs by auto
  have ext: "\<forall>k\<in>{send..<i}. (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>" using run_abs by simp
  have pre: "wf_Sat_pre Temporal.Future proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v,i) ooov\<beta>) v lone"
    unfolding lone_eq wf_Sat_pre_Future_unfold Sat.sel
    using send_i lohi Slo loi Shi hii ext by auto
  have out: "{lowest_out lone .. highest_out lone} =
      {q. \<exists>j. (v,q,j) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v,i) ooov\<beta>) \<and> lowest_tp lone \<le> j \<and> j \<le> highest_tp lone \<and> tp_qualifies I obs q j}"
  proof (rule set_eqI)
    fix q
    have sl: "lowest_out lone = low ov" "highest_out lone = up ov" "lowest_tp lone = i" "highest_tp lone = i" by (simp_all add: lone_eq)
    show "(q \<in> {lowest_out lone .. highest_out lone})
        = (q \<in> {q. \<exists>j. (v,q,j) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v,i) ooov\<beta>) \<and> lowest_tp lone \<le> j \<and> j \<le> highest_tp lone \<and> tp_qualifies I obs q j})"
    proof
      assume "q \<in> {lowest_out lone .. highest_out lone}"
      hence "in_range q ov" using sl ov_R by (simp add: in_range_def)
      hence Sq: "send \<le> q" and qi: "q \<le> i" and tq: "tp_qualifies I obs q i" using memiff by auto
      have "(v,q,i) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v,i) ooov\<beta>)"
        using qi Sq alpha by (auto simp: SEQ_fut_def)
      thus "q \<in> {q. \<exists>j. (v,q,j) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v,i) ooov\<beta>) \<and> lowest_tp lone \<le> j \<and> j \<le> highest_tp lone \<and> tp_qualifies I obs q j}" using sl tq by auto
    next
      assume "q \<in> {q. \<exists>j. (v,q,j) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v,i) ooov\<beta>) \<and> lowest_tp lone \<le> j \<and> j \<le> highest_tp lone \<and> tp_qualifies I obs q j}"
      then obtain j where seq: "(v,q,j) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v,i) ooov\<beta>)" and ji: "j = i" and tq: "tp_qualifies I obs q i" using sl by auto
      have qi: "q \<le> i" using seq ji by (auto simp: SEQ_fut_def)
      have Sq: "send \<le> q" using send_lb[of q] seq ji tq by simp
      have "in_range q ov" using memiff Sq qi tq by auto
      thus "q \<in> {lowest_out lone .. highest_out lone}" using sl ov_R by (simp add: in_range_def)
    qed
  qed
  have rs: "region_subsumes_fut proj I obs (absent_below wm_\<alpha> ooov\<alpha>) v lone"
    unfolding region_subsumes_fut_def lone_eq Sat.sel
  proof (intro allI impI, elim conjE)
    fix tp q assume tlo: "i \<le> tp" and thi: "tp \<le> i" and tqle: "q \<le> tp" and ir: "tp_qualifies I obs q tp" and run: "\<forall>k\<in>{q..<tp}. (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>"
    have tpi: "tp = i" using tlo thi by simp
    have qi: "q \<le> i" using tqle tpi by simp
    have sqf: "(v,q,i) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v,i) ooov\<beta>)" using qi run tpi by (auto simp: SEQ_fut_def)
    have Sq: "send \<le> q" using send_lb[OF sqf] ir tpi by simp
    have "in_range q ov" using memiff Sq qi ir tpi by auto
    thus "low ov \<le> q \<and> q \<le> up ov" using ov_R by (simp add: in_range_def)
  qed
  show ?thesis using pre out rs by (rule wf_Sat_pre_imp_wf_fut)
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

lemma wf_Sats_Future_insert_neg_beta_in_sats:
  assumes wf: "wf_Sats Temporal.Future m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v sats"
      and wfobs: "wf_obs_seq obs"
      and mi: "m \<le> i"
      and run_abs: "\<forall>k\<in>{send..<i}. (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>"
      and send_i: "send \<le> i"
      and send_lb: "\<And>mm. (v, mm, i) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v, i) ooov\<beta>) \<Longrightarrow> tp_qualifies I obs mm i \<Longrightarrow> send \<le> mm"
  shows "wf_Sats Temporal.Future m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) (insert (v, i) ooov\<beta>) v
           (fst (insert_neg_beta_in_sats sats Temporal.Future i I obs send))"
proof -
  let ?\<beta>' = "insert (v, i) ooov\<beta>"
  let ?A = "absent_below wm_\<alpha> ooov\<alpha>"
  let ?B = "{(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j}"
  let ?B' = "{(b, j). (b, j) \<in> ?\<beta>' \<and> m \<le> j}"
  obtain res ov where cs: "compute_neg_sat Temporal.Future i I obs send = (res, ov)"
    by (cases "compute_neg_sat Temporal.Future i I obs send") auto
  have wf_act: "\<forall>s\<in>set (active sats). wf_Sat Temporal.Future proj I obs ?A ooov\<beta> v s" using wf by (simp add: wf_Sats_Future_def)
  have sorted_tp: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (active sats)" using wf by (simp add: wf_Sats_Future_def)
  have sorted_p: "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) (parked sats)" using wf by (simp add: wf_Sats_Future_def)
  have nov: "\<not> overlap (active sats) Temporal.Future" using wf by (simp add: wf_Sats_Future_def)
  have eok_act: "\<forall>s\<in>set (active sats). sat_endpoints_ok_fut I obs s" using wf by (simp add: wf_Sats_Future_def)
  have run_park: "\<forall>s\<in>set (parked sats). \<forall>k\<in>{sequence s ..< beta_tp s}. (proj v, k) \<in> ?A" using wf by (simp add: wf_Sats_Future_def)
  have park_beta: "\<forall>s\<in>set (parked sats). (v, beta_tp s) \<in> ooov\<beta>" using wf by (simp add: wf_Sats_Future_def)
  have park_beta': "\<forall>s\<in>set (parked sats). (v, beta_tp s) \<in> ?\<beta>'" using park_beta by blast
  have c9: "\<forall>s\<in>set (active sats). \<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> ?A" using wf by (simp add: wf_Sats_Future_def)
  have hact: "\<forall>s\<in>set (active sats). m \<le> highest_tp s" using wf by (simp add: wf_Sats_Future_def)
  have bpark: "\<forall>s\<in>set (parked sats). m \<le> beta_tp s" using wf by (simp add: wf_Sats_Future_def)
  have c6_base: "\<forall>i' j. (v,i',j) \<in> SEQ_fut proj ?A ?B \<longrightarrow>
       (if \<exists>k. (v,k,j) \<in> SEQ_fut proj ?A ?B \<and> tp_qualifies I obs k j
        then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
        else \<exists>s\<in>set (parked sats). beta_tp s = j)"
    using wf by (simp add: wf_Sats_Future_def) (meson atLeastAtMost_iff)
  have wf_act': "\<forall>s\<in>set (active sats). wf_Sat Temporal.Future proj I obs ?A ?\<beta>' v s"
    using wf_act wf_Sat_insert_beta_any_fut by blast
  have seq_eq_off: "\<And>i' j. j \<noteq> i \<Longrightarrow> ((v,i',j) \<in> SEQ_fut proj ?A ?B') = ((v,i',j) \<in> SEQ_fut proj ?A ?B)"
    by (auto simp: SEQ_fut_def)
  have ov_qb: "ov = qual_band_fut I obs i (Range send i)" using cs by (simp add: compute_neg_sat_def Let_def)
  show ?thesis
  proof (cases res)
    case (Inl seq_val)
    have ov_empty: "ov = Empty" using cs Inl by (auto simp: compute_neg_sat_def Let_def split: if_splits)
    have seq_eq: "seq_val = Seq i send" using cs Inl by (auto simp: compute_neg_sat_def Let_def split: if_splits)
    have beta_seq: "beta_tp seq_val = i" and seq_seq: "sequence seq_val = send" using seq_eq by simp_all
    have no_out_i: "\<not> (\<exists>k. (v,k,i) \<in> SEQ_fut proj ?A ?\<beta>' \<and> tp_qualifies I obs k i)"
    proof (rule notI)
      assume "\<exists>k. (v,k,i) \<in> SEQ_fut proj ?A ?\<beta>' \<and> tp_qualifies I obs k i"
      then obtain k where sk: "(v,k,i) \<in> SEQ_fut proj ?A ?\<beta>'" and qk: "tp_qualifies I obs k i" by blast
      have le: "send \<le> k" by (rule send_lb[OF sk qk])
      have ki: "k \<le> i" using sk by (simp add: SEQ_fut_def)
      have "in_range k (Range send i)" using le ki by (simp add: in_range_def)
      hence "in_range k (qual_band_fut I obs i (Range send i))"
        by (simp add: qk ki qual_band_fut_in_range wfobs)
      thus False using ov_empty ov_qb by (simp add: in_range_def)
    qed
    let ?parked' = "sort_key beta_tp (parked sats @ [seq_val])"
    show ?thesis
    proof (cases "list_ex (\<lambda>s. beta_tp s = beta_tp seq_val) (parked sats)")
      case True
      then obtain s0 where s0: "s0 \<in> set (parked sats)" "beta_tp s0 = beta_tp seq_val" by (auto simp: list_ex_iff)
      have in\<beta>: "(v, i) \<in> ooov\<beta>" using park_beta s0 beta_seq by metis
      have skip: "fst (insert_neg_beta_in_sats sats Temporal.Future i I obs send) = sats"
        using cs Inl True by (simp add: insert_neg_beta_in_sats_def insert_into_parked_def Let_def split: prod.split)
      show ?thesis unfolding skip insert_absorb[OF in\<beta>] by (rule wf)
    next
      case False
      have nd0: "\<not> list_ex (\<lambda>s. beta_tp s = beta_tp seq_val) (parked sats)" using False by simp
      have result_eq: "fst (insert_neg_beta_in_sats sats Temporal.Future i I obs send) = Sats (active sats) ?parked'"
        using cs Inl by (simp add: insert_neg_beta_in_sats_def insert_into_parked_def nd0 Let_def split: prod.split)
      have fresh': "\<forall>s\<in>set (parked sats). beta_tp s \<noteq> beta_tp seq_val" using nd0 by (auto simp: list_ex_iff)
      have d_p: "distinct (map beta_tp (parked sats))"
        using sorted_p sorted_wrt_map_mono strict_sorted_iff by blast
      have d_y: "distinct (map beta_tp (parked sats @ [seq_val]))" using d_p fresh' by auto
      have d_z: "distinct (map beta_tp ?parked')"
        by (metis (no_types, lifting) d_y length_map length_sort set_sort card_distinct distinct_card set_map)
      have s_z: "sorted (map beta_tp ?parked')" by (rule sorted_sort_key)
      have c3: "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) ?parked'"
        using sorted_distinct_imp_strict_by_key[OF s_z d_z] .
      have set_parked'_eq: "set ?parked' = insert seq_val (set (parked sats))" by simp
      have c6: "\<forall>i' j. (v,i',j) \<in> SEQ_fut proj ?A ?B' \<longrightarrow>
                  (if \<exists>k. (v,k,j) \<in> SEQ_fut proj ?A ?B' \<and> tp_qualifies I obs k j
                   then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
                   else \<exists>s\<in>set ?parked'. beta_tp s = j)"
      proof (intro allI impI)
        fix i' j assume seqj: "(v,i',j) \<in> SEQ_fut proj ?A ?B'"
        show "(if \<exists>k. (v,k,j) \<in> SEQ_fut proj ?A ?B' \<and> tp_qualifies I obs k j
               then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
               else \<exists>s\<in>set ?parked'. beta_tp s = j)"
        proof (cases "j = i")
          case True
          have nocond: "\<not> (\<exists>k. (v,k,j) \<in> SEQ_fut proj ?A ?B' \<and> tp_qualifies I obs k j)"
          proof (rule notI)
            assume "\<exists>k. (v,k,j) \<in> SEQ_fut proj ?A ?B' \<and> tp_qualifies I obs k j"
            then obtain k where kk: "(v,k,j) \<in> SEQ_fut proj ?A ?B'" and qk: "tp_qualifies I obs k j" by blast
            have "(v,k,i) \<in> SEQ_fut proj ?A ?\<beta>'" using kk True by (auto simp: SEQ_fut_def)
            thus False using no_out_i qk True by auto
          qed
          have "seq_val \<in> set ?parked' \<and> beta_tp seq_val = j" using set_parked'_eq beta_seq True by simp
          hence "\<exists>s\<in>set ?parked'. beta_tp s = j" by blast
          thus ?thesis using nocond by argo
        next
          case False
          have eq_tuple: "(v,i',j) \<in> SEQ_fut proj ?A ?B" using seqj seq_eq_off[OF False] by simp
          have cond_eq: "(\<exists>k. (v,k,j) \<in> SEQ_fut proj ?A ?B' \<and> tp_qualifies I obs k j)
                       = (\<exists>k. (v,k,j) \<in> SEQ_fut proj ?A ?B \<and> tp_qualifies I obs k j)"
            using seq_eq_off[OF False] by blast
          from c6_base eq_tuple
          have base: "(if \<exists>k. (v,k,j) \<in> SEQ_fut proj ?A ?B \<and> tp_qualifies I obs k j
                       then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
                       else \<exists>s\<in>set (parked sats). beta_tp s = j)" by blast
          show ?thesis
          proof (cases "\<exists>k. (v,k,j) \<in> SEQ_fut proj ?A ?B \<and> tp_qualifies I obs k j")
            case True
            with base have "\<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}" by simp
            thus ?thesis using True cond_eq by simp
          next
            case False
            with base have "\<exists>s\<in>set (parked sats). beta_tp s = j" by simp
            hence wpark': "\<exists>s\<in>set ?parked'. beta_tp s = j" using set_parked'_eq by auto
            have ncond': "\<not> (\<exists>k. (v,k,j) \<in> SEQ_fut proj ?A ?B' \<and> tp_qualifies I obs k j)" using False cond_eq by simp
            from wpark' show ?thesis  using ncond' by argo
          qed
        qed
      qed
      have run_seqval: "\<forall>k\<in>{sequence seq_val ..< beta_tp seq_val}. (proj v, k) \<in> ?A"
        using run_abs seq_seq beta_seq by simp
      have c_run: "\<forall>s\<in>set ?parked'. \<forall>k\<in>{sequence s ..< beta_tp s}. (proj v, k) \<in> ?A"
        using run_park run_seqval set_parked'_eq by auto
      have c8_inl: "\<forall>s\<in>set ?parked'. (v, beta_tp s) \<in> ?\<beta>'"
        using park_beta' set_parked'_eq beta_seq by auto
      have c11: "\<forall>s\<in>set ?parked'. m \<le> beta_tp s"
        using bpark set_parked'_eq beta_seq mi by auto
      show ?thesis
        unfolding result_eq wf_Sats_Future_def Sats.sel
        using wf_act' sorted_tp c3 nov eok_act c_run c8_inl c6 c9 hact c11 by blast
    qed
  next
    case (Inr lone)
    have cs_Inr: "compute_neg_sat Temporal.Future i I obs send = (Inr lone, ov)" using cs Inr by simp
    have wf_lone': "wf_Sat Temporal.Future proj I obs ?A ?\<beta>' v lone"
      using cs_Inr neg_new_sat_wf_fut run_abs send_i send_lb wfobs by blast
    from compute_neg_sat_Inr_shape_fut[OF cs_Inr]
    have lone_shape: "lone = Sat i i send (low ov) (up ov)" by simp
    have lone_lt: "lowest_tp lone = i" and lone_ht: "highest_tp lone = i" by (simp_all add: lone_shape)
    have single': "highest_tp lone = lowest_tp lone" using lone_lt lone_ht by simp
    have eok_lone: "sat_endpoints_ok_fut I obs lone" by (rule compute_neg_sat_Inr_endpoints_fut[OF cs_Inr])
    have live_lone: "\<forall>k\<in>{highest_out lone ..< highest_tp lone}. (proj v, k) \<in> ?A"
    proof -
      have run: "\<forall>k\<in>{seq lone ..< lowest_tp lone}. (proj v, k) \<in> ?A"
        using wf_lone' by (auto simp: wf_Sat_Future_def wf_Sat_pre_def)
      have b1: "seq lone \<le> lowest_out lone" and b2: "lowest_out lone \<le> highest_out lone"
        using wf_lone' by (auto simp: wf_Sat_Future_def wf_Sat_pre_def)
      have slo: "seq lone \<le> highest_out lone" using b1 b2 by linarith
      show ?thesis using run slo lone_lt lone_ht by force
    qed
    have lone_out: "{lowest_out lone..highest_out lone}
          = {q. \<exists>j'. (v,q,j') \<in> SEQ_fut proj ?A ?\<beta>' \<and> lowest_tp lone \<le> j' \<and> j' \<le> highest_tp lone
                     \<and> tp_qualifies I obs q j'}"
      using wf_lone' by (simp add: wf_Sat_Future_def)
    have lone_lohi: "lowest_out lone \<le> highest_out lone"
      using wf_lone' by (simp add: wf_Sat_Future_def wf_Sat_pre_def)
    have cond_i: "\<exists>k. (v,k,i) \<in> SEQ_fut proj ?A ?\<beta>' \<and> tp_qualifies I obs k i"
    proof -
      have "lowest_out lone \<in> {lowest_out lone..highest_out lone}" using lone_lohi by simp
      with lone_out obtain j' where
        H: "(v, lowest_out lone, j') \<in> SEQ_fut proj ?A ?\<beta>' \<and> lowest_tp lone \<le> j' \<and> j' \<le> highest_tp lone
            \<and> tp_qualifies I obs (lowest_out lone) j'" by blast
      have "j' = i" using H lone_lt lone_ht by simp
      with H show ?thesis by auto
    qed
    have result_eq: "fst (insert_neg_beta_in_sats sats Temporal.Future i I obs send)
                   = Sats (fst (insert_into_active_inner Temporal.Future (active sats) lone True)) (parked sats)"
      using cs_Inr by (simp add: insert_neg_beta_in_sats_def insert_into_active_def Let_def split: prod.split)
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
        have wfs': "wf_Sat Temporal.Future proj I obs ?A ?\<beta>' v s" using wf_act' s_in by blast
        have nc: "\<not> is_connected Temporal.Future lone s" using no_conn s_in by blast
        show "highest_tp lone < lowest_tp s \<or> highest_tp s < lowest_tp lone"
          by (rule no_conn_single_imp_off_region_fut[OF wfs' wf_lone' single' nc])
      qed
      from wf_Sats_insert_into_active_no_overlap_struct_fut[OF wf_act' sorted_tp nov wf_lone' no_conn dr']
      have c1: "\<forall>s\<in>set (sort_key highest_tp (active sats @ [lone])). wf_Sat Temporal.Future proj I obs ?A ?\<beta>' v s"
        and c2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (sort_key highest_tp (active sats @ [lone]))"
        and c4: "\<not> overlap (sort_key highest_tp (active sats @ [lone])) Temporal.Future" by auto
      have cc8: "\<forall>i' j. (v,i',j) \<in> SEQ_fut proj ?A ?B' \<longrightarrow>
                  (if \<exists>k. (v,k,j) \<in> SEQ_fut proj ?A ?B' \<and> tp_qualifies I obs k j
                   then \<exists>s\<in>set (sort_key highest_tp (active sats @ [lone])). j \<in> {lowest_tp s..highest_tp s}
                   else \<exists>s\<in>set (parked sats). beta_tp s = j)"
      proof (intro allI impI)
        fix i' j assume seqj: "(v,i',j) \<in> SEQ_fut proj ?A ?B'"
        show "(if \<exists>k. (v,k,j) \<in> SEQ_fut proj ?A ?B' \<and> tp_qualifies I obs k j
               then \<exists>s\<in>set (sort_key highest_tp (active sats @ [lone])). j \<in> {lowest_tp s..highest_tp s}
               else \<exists>s\<in>set (parked sats). beta_tp s = j)"
        proof (cases "j = i")
          case True
          have condj: "\<exists>k. (v,k,j) \<in> SEQ_fut proj ?A ?B' \<and> tp_qualifies I obs k j"
          proof -
            from cond_i obtain k where H: "(v,k,i) \<in> SEQ_fut proj ?A ?\<beta>'" "tp_qualifies I obs k i" by blast
            have "m \<le> i" by (rule mi)
            hence "(v,k,i) \<in> SEQ_fut proj ?A ?B'" using H by (auto simp: SEQ_fut_def)
            thus ?thesis using H True by auto
          qed
          have "lone \<in> set (sort_key highest_tp (active sats @ [lone])) \<and> j \<in> {lowest_tp lone..highest_tp lone}"
            using set_act'_eq lone_lt lone_ht True by simp
          hence "\<exists>s\<in>set (sort_key highest_tp (active sats @ [lone])). j \<in> {lowest_tp s..highest_tp s}" by blast
          thus ?thesis using condj by simp
        next
          case False
          have eq_tuple: "(v,i',j) \<in> SEQ_fut proj ?A ?B" using seqj seq_eq_off[OF False] by simp
          have cond_eq: "(\<exists>k. (v,k,j) \<in> SEQ_fut proj ?A ?B' \<and> tp_qualifies I obs k j)
                       = (\<exists>k. (v,k,j) \<in> SEQ_fut proj ?A ?B \<and> tp_qualifies I obs k j)"
            using seq_eq_off[OF False] by blast
          from c6_base eq_tuple
          have base: "(if \<exists>k. (v,k,j) \<in> SEQ_fut proj ?A ?B \<and> tp_qualifies I obs k j
                       then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
                       else \<exists>s\<in>set (parked sats). beta_tp s = j)" by blast
          show ?thesis
          proof (cases "\<exists>k. (v,k,j) \<in> SEQ_fut proj ?A ?B \<and> tp_qualifies I obs k j")
            case True
            with base have "\<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}" by simp
            hence "\<exists>s\<in>set (sort_key highest_tp (active sats @ [lone])). j \<in> {lowest_tp s..highest_tp s}"
              using set_act'_eq by auto
            thus ?thesis using True cond_eq by simp
          next
            case False
            with base have wpark: "\<exists>s\<in>set (parked sats). beta_tp s = j" by simp
            have ncond': "\<not> (\<exists>k. (v,k,j) \<in> SEQ_fut proj ?A ?B' \<and> tp_qualifies I obs k j)"
              using False cond_eq by simp
            from wpark show ?thesis using ncond' by auto
          qed
        qed
      qed
      have c_eok: "\<forall>s\<in>set (sort_key highest_tp (active sats @ [lone])). sat_endpoints_ok_fut I obs s"
        using eok_act eok_lone set_act'_eq by auto
      have cc9: "\<forall>s\<in>set (sort_key highest_tp (active sats @ [lone])). \<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> ?A"
        using c9 live_lone set_act'_eq by auto
      have cc10: "\<forall>s\<in>set (sort_key highest_tp (active sats @ [lone])). m \<le> highest_tp s"
        using hact set_act'_eq lone_ht mi by auto
      show ?thesis
        unfolding result_eq inner_eq wf_Sats_Future_def Sats.sel
        using c1 c2 sorted_p c4 c_eok run_park park_beta' cc8 cc9 cc10 bpark by blast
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
        hence "(b,m') \<in> set (zip ?conn (active sats))" by (meson set_dropWhileD set_takeWhileD)
        thus "m' \<in> set (active sats)" by (rule set_zip_rightD)
      qed
      have wf_mid': "\<forall>x\<in>set ?mid. wf_Sat Temporal.Future proj I obs ?A ?\<beta>' v x" using wf_act' mid_sub by blast
      have conn_mid: "\<forall>x\<in>set ?mid. is_connected Temporal.Future lone x \<or> is_connected Temporal.Future x lone"
      proof
        fix m' assume "m' \<in> set ?mid"
        then obtain b where bm: "(b,m') \<in> set (takeWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats))))" by auto
        from set_takeWhileD[OF bm] have bt: "b" and ind: "(b,m') \<in> set (dropWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats)))" by auto
        from ind set_dropWhile_subset have "(b,m') \<in> set (zip ?conn (active sats))" by fast
        then have "b = (is_connected Temporal.Future lone m' \<or> is_connected Temporal.Future m' lone)" by (rule in_zip_map_self)
        with bt show "is_connected Temporal.Future lone m' \<or> is_connected Temporal.Future m' lone" by simp
      qed
      have block_alive: "\<forall>e\<in>insert lone (set ?mid). m \<le> highest_tp e"
        using hact mid_sub lone_ht mi by auto
      have cover': "\<forall>j q. fold min (map lowest_tp ?mid) (lowest_tp lone) \<le> j
                          \<and> j \<le> fold max (map highest_tp ?mid) (highest_tp lone)
                          \<and> (v,q,j) \<in> SEQ_fut proj ?A ?\<beta>' \<and> tp_qualifies I obs q j
                        \<longrightarrow> (\<exists>e\<in>insert lone (set ?mid). lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
      proof (intro allI impI, elim conjE)
        fix j q
        assume jL: "fold min (map lowest_tp ?mid) (lowest_tp lone) \<le> j"
           and jH: "j \<le> fold max (map highest_tp ?mid) (highest_tp lone)"
           and seqj: "(v,q,j) \<in> SEQ_fut proj ?A ?\<beta>'"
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
            have seqB': "(v,q,j) \<in> SEQ_fut proj ?A ?B'" using seqj True by (auto simp: SEQ_fut_def)
            have seqB: "(v,q,j) \<in> SEQ_fut proj ?A ?B" using seqB' seq_eq_off[OF Fji] by simp
            have cond: "\<exists>k. (v,k,j) \<in> SEQ_fut proj ?A ?B \<and> tp_qualifies I obs k j" using seqB irq by blast
            have "\<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}"
            proof -
              from c6_base seqB
              have "if \<exists>k. (v,k,j) \<in> SEQ_fut proj ?A ?B \<and> tp_qualifies I obs k j
                    then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
                    else \<exists>s\<in>set (parked sats). beta_tp s = j" by blast
              thus ?thesis using cond by simp
            qed
            then obtain s where sin: "s\<in>set (active sats)" and sj1: "lowest_tp s \<le> j" and sj2: "j \<le> highest_tp s" by auto
            have sep: "(\<forall>x\<in>set (map snd (takeWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats)))).
                          highest_tp x < lowest_tp (fst (chain_merge Temporal.Future lone ?mid [])))
                     \<and> (\<forall>y\<in>set (map snd (dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats))))).
                          highest_tp (fst (chain_merge Temporal.Future lone ?mid [])) < lowest_tp y)"
              by (rule merge_block_region_sep_fut[OF wf_act' sorted_tp nov wf_lone' wfobs conn_ex eok_lone eok_act])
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
            case False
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
            show ?thesis by (rule dead_tp_within_cluster_sat_fut[OF finB neB block_alive jlo False])
          qed
        qed
      qed
      have cc_wf: "wf_Sat Temporal.Future proj I obs ?A ?\<beta>' v (fst (chain_merge Temporal.Future lone ?mid []))"
        by (rule chain_merge_wf_cov_fut[OF wf_lone' wf_mid' conn_mid cover' wfobs])
      from wf_Sats_insert_into_active_merge_struct_fut[OF wf_act' sorted_tp nov cc_wf wf_lone' wfobs conn_ex eok_lone eok_act]
      have c1: "\<forall>s\<in>set (fst (merge_sat_into_active Temporal.Future lone ?conn (active sats))). wf_Sat Temporal.Future proj I obs ?A ?\<beta>' v s"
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
          ultimately have "j \<in> {lowest_tp ?cc..highest_tp ?cc}" using `j = i` by simp
          thus ?thesis using cc_in by blast
        qed
      qed
      have cc8: "\<forall>i' j. (v,i',j) \<in> SEQ_fut proj ?A ?B' \<longrightarrow>
                  (if \<exists>k. (v,k,j) \<in> SEQ_fut proj ?A ?B' \<and> tp_qualifies I obs k j
                   then \<exists>s\<in>set ?res. j \<in> {lowest_tp s..highest_tp s}
                   else \<exists>s\<in>set (parked sats). beta_tp s = j)"
      proof (intro allI impI)
        fix i' j assume seqj: "(v,i',j) \<in> SEQ_fut proj ?A ?B'"
        show "(if \<exists>k. (v,k,j) \<in> SEQ_fut proj ?A ?B' \<and> tp_qualifies I obs k j
               then \<exists>s\<in>set ?res. j \<in> {lowest_tp s..highest_tp s}
               else \<exists>s\<in>set (parked sats). beta_tp s = j)"
        proof (cases "j = i")
          case True
          have condj: "\<exists>k. (v,k,j) \<in> SEQ_fut proj ?A ?B' \<and> tp_qualifies I obs k j"
          proof -
            from cond_i obtain k where H: "(v,k,i) \<in> SEQ_fut proj ?A ?\<beta>'" "tp_qualifies I obs k i" by blast
            have "m \<le> i" by (rule mi)
            hence "(v,k,i) \<in> SEQ_fut proj ?A ?B'" using H by (auto simp: SEQ_fut_def)
            thus ?thesis using H True by auto
          qed
          have "\<exists>s\<in>set ?res. j \<in> {lowest_tp s..highest_tp s}" using reg_lift True by blast
          thus ?thesis using condj by simp
        next
          case False
          have eq_tuple: "(v,i',j) \<in> SEQ_fut proj ?A ?B" using seqj seq_eq_off[OF False] by simp
          have cond_eq: "(\<exists>k. (v,k,j) \<in> SEQ_fut proj ?A ?B' \<and> tp_qualifies I obs k j)
                       = (\<exists>k. (v,k,j) \<in> SEQ_fut proj ?A ?B \<and> tp_qualifies I obs k j)"
            using seq_eq_off[OF False] by blast
          from c6_base eq_tuple
          have base: "(if \<exists>k. (v,k,j) \<in> SEQ_fut proj ?A ?B \<and> tp_qualifies I obs k j
                       then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
                       else \<exists>s\<in>set (parked sats). beta_tp s = j)" by blast
          show ?thesis
          proof (cases "\<exists>k. (v,k,j) \<in> SEQ_fut proj ?A ?B \<and> tp_qualifies I obs k j")
            case True
            with base have "\<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}" by simp
            hence "\<exists>s\<in>set ?res. j \<in> {lowest_tp s..highest_tp s}" using reg_lift by auto
            thus ?thesis using True cond_eq by simp
          next
            case False
            with base have wpark: "\<exists>s\<in>set (parked sats). beta_tp s = j" by simp
            have ncond': "\<not> (\<exists>k. (v,k,j) \<in> SEQ_fut proj ?A ?B' \<and> tp_qualifies I obs k j)"
              using False cond_eq by simp
            from wpark show ?thesis using ncond' by auto
          qed
        qed
      qed
      have eok_mid: "\<forall>e\<in>insert lone (set ?mid). sat_endpoints_ok_fut I obs e"
        using eok_lone eok_act mid_sub by auto
      have eok_cc: "sat_endpoints_ok_fut I obs ?cc"
        by (rule chain_merge_endpoints_fut[OF wfobs cc_wf eok_mid])
      have c_eok: "\<forall>s\<in>set ?res. sat_endpoints_ok_fut I obs s"
        unfolding meq using eok_act eok_cc
        by (auto dest!: set_zip_rightD set_takeWhileD set_dropWhile_subset[THEN subsetD])
      have cc9: "\<forall>s\<in>set ?res. \<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> ?A"
      proof -
        let ?preM = "map snd (takeWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats)))"
        let ?postM = "map snd (dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats))))"
        have meq_h: "?res = ?preM @ [?cc] @ ?postM"
          by (simp add: merge_sat_into_active_def Let_def split: prod.split)
        have sp: "?preM @ ?mid @ ?postM = active sats" using active_split3[of ?conn "active sats"] by simp
        have pre_sub: "set ?preM \<subseteq> set (active sats)" using sp by (metis map_snd_takeWhile_zip_neg_id set_takeWhileD subsetI)
        have post_sub: "set ?postM \<subseteq> set (active sats)" using sp by (metis (no_types, lifting) Un_iff set_append subsetI)
        have live_mid: "\<forall>s\<in>set ?mid. \<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> ?A" using c9 mid_sub by blast
        have live_cc: "\<forall>k\<in>{highest_out ?cc ..< highest_tp ?cc}. (proj v, k) \<in> ?A"
          by (rule chain_merge_run_covered_upper_fut[where proj=proj and v=v, OF live_lone live_mid])
        show ?thesis unfolding meq_h using c9 live_cc pre_sub post_sub by auto
      qed
      have cc10: "\<forall>s\<in>set ?res. m \<le> highest_tp s"
      proof -
        have cc_ge: "m \<le> highest_tp ?cc"
          using cc_ht lone_ht mi fold_max_ge_base[of "highest_tp lone" "map highest_tp ?mid"] by simp
        show ?thesis unfolding meq using hact cc_ge
          by (auto dest!: set_zip_rightD set_takeWhileD set_dropWhile_subset[THEN subsetD])
      qed
      show ?thesis
        unfolding result_eq inner_eq wf_Sats_Future_def Sats.sel
        using c1 c2 sorted_p c4 c_eok run_park park_beta' cc8 cc9 cc10 bpark by blast
    qed
  qed
qed

lemma get_anti_sequence_Future_maximal:
  fixes s :: nat
  shows "get_anti_sequence Temporal.Future gaps s e = 0 \<or> get_anti_sequence Temporal.Future gaps s e - 1 \<in> set gaps \<or> Suc e < s"
proof (cases "Suc e < s")
  case True thus ?thesis by blast
next
  case sf: False
  show ?thesis
  proof (cases "filter (\<lambda>g. g < s) gaps = []")
    case True thus ?thesis using sf by (simp add: get_anti_sequence_def)
  next
    case False
    have ne: "set (filter (\<lambda>g. g < s) gaps) \<noteq> {}" using False by (cases "filter (\<lambda>g. g < s) gaps") auto
    have m: "Max (set (filter (\<lambda>g. g < s) gaps)) \<in> set gaps" using Max_in[OF finite_set ne] by auto
    have "get_anti_sequence Temporal.Future gaps s e - 1 \<in> set gaps"
      using m False sf by (simp add: get_anti_sequence_def Let_def)
    thus ?thesis by blast
  qed
qed

lemma get_anti_sequence_Future_le:
  fixes s :: nat
  shows "get_anti_sequence Temporal.Future gaps s e \<le> s"
proof (cases "Suc e < s")
  case True thus ?thesis by (simp add: get_anti_sequence_def)
next
  case sf: False
  show ?thesis
  proof (cases "filter (\<lambda>g. g < s) gaps = []")
    case True thus ?thesis using sf by (simp add: get_anti_sequence_def)
  next
    case False
    have ne: "set (filter (\<lambda>g. g < s) gaps) \<noteq> {}" using False by (cases "filter (\<lambda>g. g < s) gaps") auto
    have "Max (set (filter (\<lambda>g. g < s) gaps)) < s" using Max_in[OF finite_set ne] by auto
    thus ?thesis using False sf by (simp add: get_anti_sequence_def Let_def)
  qed
qed

lemma get_anti_sequence_Future_no_break:
  fixes s :: nat
  assumes le: "get_anti_sequence Temporal.Future gaps s e \<le> k" and ks: "k < s"
  shows "k \<notin> set gaps"
proof (cases "Suc e < s")
  case True
  hence "get_anti_sequence Temporal.Future gaps s e = s" by (simp add: get_anti_sequence_def)
  hence False using le ks by linarith
  thus ?thesis by simp
next
  case sf: False
  show ?thesis
  proof
    assume kg: "k \<in> set gaps"
    let ?bl = "filter (\<lambda>g. g < s) gaps"
    from kg ks have kbl: "k \<in> set ?bl" by simp
    have ne: "?bl \<noteq> []" using kbl by (auto simp: filter_empty_conv)
    have gas: "get_anti_sequence Temporal.Future gaps s e = Max (set ?bl) + 1"
      using ne sf by (simp add: get_anti_sequence_def Let_def)
    have kmax: "k \<le> Max (set ?bl)" using Max_ge[OF finite_set kbl] .
    show False using le gas kmax by linarith
  qed
qed

lemma get_anti_sequence_Future_complete:
  fixes s :: nat
  assumes sf: "\<not> Suc e < s"
      and nb: "\<And>k. q \<le> k \<Longrightarrow> k < s \<Longrightarrow> k \<notin> set gaps"
  shows "get_anti_sequence Temporal.Future gaps s e \<le> q"
proof (cases "filter (\<lambda>g. g < s) gaps = []")
  case True thus ?thesis using sf by (simp add: get_anti_sequence_def Let_def)
next
  case False
  let ?bl = "filter (\<lambda>g. g < s) gaps"
  have gas: "get_anti_sequence Temporal.Future gaps s e = Max (set ?bl) + 1"
    using False sf by (simp add: get_anti_sequence_def Let_def)
  have ne: "set ?bl \<noteq> {}" using False by (cases ?bl) auto
  have Mab: "Max (set ?bl) \<in> set ?bl" by (rule Max_in[OF finite_set ne])
  hence Mlt: "Max (set ?bl) < s" by simp
  have Mg: "Max (set ?bl) \<in> set gaps" using Mab by auto
  have "Max (set ?bl) < q"
  proof (rule ccontr)
    assume "\<not> Max (set ?bl) < q"
    hence "q \<le> Max (set ?bl)" by simp
    from nb[OF this Mlt] show False using Mg by simp
  qed
  thus ?thesis using gas by linarith
qed

lemma compute_neg_sat_Inr_seqmax_fut:
  assumes cs: "compute_neg_sat Temporal.Future i I obs (get_anti_sequence Temporal.Future pseq i (wm_\<alpha> - 1)) = (Inr sat, r)"
      and inv: "\<forall>k\<in>set pseq. (proj v, k) \<in> ooov\<alpha>"
  shows "seq sat = 0 \<or> (proj v, seq sat - 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>"
proof -
  have seqs: "seq sat = get_anti_sequence Temporal.Future pseq i (wm_\<alpha> - 1)" using cs by (auto simp: compute_neg_sat_def Let_def split: if_splits)
  have "get_anti_sequence Temporal.Future pseq i (wm_\<alpha> - 1) = 0 \<or> get_anti_sequence Temporal.Future pseq i (wm_\<alpha> - 1) - 1 \<in> set pseq \<or> Suc (wm_\<alpha> - 1) < i" by (rule get_anti_sequence_Future_maximal)
  thus ?thesis
  proof (elim disjE)
    assume "get_anti_sequence Temporal.Future pseq i (wm_\<alpha> - 1) = 0" thus ?thesis using seqs by simp
  next
    assume "get_anti_sequence Temporal.Future pseq i (wm_\<alpha> - 1) - 1 \<in> set pseq"
    hence "(proj v, get_anti_sequence Temporal.Future pseq i (wm_\<alpha> - 1) - 1) \<in> ooov\<alpha>" using inv by blast
    thus ?thesis using seqs by (simp add: absent_below_def)
  next
    assume g: "Suc (wm_\<alpha> - 1) < i"
    hence gi: "get_anti_sequence Temporal.Future pseq i (wm_\<alpha> - 1) = i" by (simp add: get_anti_sequence_def)
    have "wm_\<alpha> \<le> i - 1" using g by (cases wm_\<alpha>) auto
    hence "(proj v, i - 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>" by (auto simp: absent_below_def)
    thus ?thesis using seqs gi by simp
  qed
qed

lemma compute_neg_sat_Inl_seqmax_fut:
  assumes cs: "compute_neg_sat Temporal.Future i I obs (get_anti_sequence Temporal.Future pseq i (wm_\<alpha> - 1)) = (Inl seq_val, r)"
      and inv: "\<forall>k\<in>set pseq. (proj v, k) \<in> ooov\<alpha>"
  shows "sequence seq_val \<le> beta_tp seq_val \<and> (sequence seq_val = 0 \<or> (proj v, sequence seq_val - 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>)"
proof -
  have shape: "seq_val = Seq i (get_anti_sequence Temporal.Future pseq i (wm_\<alpha> - 1))" using cs by (auto simp: compute_neg_sat_def Let_def split: if_splits)
  have sequ: "sequence seq_val = get_anti_sequence Temporal.Future pseq i (wm_\<alpha> - 1)" and btp: "beta_tp seq_val = i" using shape by simp_all
  have le: "get_anti_sequence Temporal.Future pseq i (wm_\<alpha> - 1) \<le> i" by (rule get_anti_sequence_Future_le)
  have b1: "sequence seq_val \<le> beta_tp seq_val" using sequ btp le by simp
  have "get_anti_sequence Temporal.Future pseq i (wm_\<alpha> - 1) = 0 \<or> get_anti_sequence Temporal.Future pseq i (wm_\<alpha> - 1) - 1 \<in> set pseq \<or> Suc (wm_\<alpha> - 1) < i" by (rule get_anti_sequence_Future_maximal)
  hence "sequence seq_val = 0 \<or> (proj v, sequence seq_val - 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>"
  proof (elim disjE)
    assume "get_anti_sequence Temporal.Future pseq i (wm_\<alpha> - 1) = 0" thus ?thesis using sequ by simp
  next
    assume "get_anti_sequence Temporal.Future pseq i (wm_\<alpha> - 1) - 1 \<in> set pseq"
    hence "(proj v, get_anti_sequence Temporal.Future pseq i (wm_\<alpha> - 1) - 1) \<in> ooov\<alpha>" using inv by blast
    thus ?thesis using sequ by (simp add: absent_below_def)
  next
    assume g: "Suc (wm_\<alpha> - 1) < i"
    hence gi: "get_anti_sequence Temporal.Future pseq i (wm_\<alpha> - 1) = i" by (simp add: get_anti_sequence_def)
    have "wm_\<alpha> \<le> i - 1" using g by (cases wm_\<alpha>) auto
    hence "(proj v, i - 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>" by (auto simp: absent_below_def)
    thus ?thesis using sequ gi by simp
  qed
  thus ?thesis using b1 by simp
qed

lemma insert_neg_beta_in_sats_seqmax_gc_fut:
  assumes inv': "\<forall>k\<in>set pseq. (proj v, k) \<in> ooov\<alpha>"
    and amax: "\<forall>s\<in>set (active sats). seq s = 0 \<or> (proj v, seq s - 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>"
    and pmax: "\<forall>s\<in>set (parked sats). sequence s \<le> beta_tp s \<and> (sequence s = 0 \<or> (proj v, sequence s - 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>)"
    and wfobs: "wf_obs_seq obs"
    and livei: "live_tp m I obs i"
  shows "(\<forall>s\<in>set (active (fst (insert_neg_beta_in_sats sats Temporal.Future i I obs (get_anti_sequence Temporal.Future pseq i (wm_\<alpha> - 1))))). seq s = 0 \<or> (proj v, seq s - 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>)
       \<and> (\<forall>s\<in>set (parked (fst (insert_neg_beta_in_sats sats Temporal.Future i I obs (get_anti_sequence Temporal.Future pseq i (wm_\<alpha> - 1))))). sequence s \<le> beta_tp s \<and> (sequence s = 0 \<or> (proj v, sequence s - 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>))"
proof -
  obtain res r where cs: "compute_neg_sat Temporal.Future i I obs (get_anti_sequence Temporal.Future pseq i (wm_\<alpha> - 1)) = (res, r)" by fastforce
  show ?thesis
  proof (cases res)
    case (Inr sat_val)
    have satmax: "seq sat_val = 0 \<or> (proj v, seq sat_val - 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>"
      by (rule compute_neg_sat_Inr_seqmax_fut[where proj=proj and v=v, OF cs[unfolded Inr] inv'])
    have eq: "insert_neg_beta_in_sats sats Temporal.Future i I obs (get_anti_sequence Temporal.Future pseq i (wm_\<alpha> - 1)) = insert_into_active Temporal.Future sats sat_val True"
      using cs Inr by (simp add: insert_neg_beta_in_sats_def Let_def case_prod_beta)
    have actmax: "\<forall>s\<in>set (active (fst (insert_into_active Temporal.Future sats sat_val True))). seq s = 0 \<or> (proj v, seq s - 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>"
      using insert_into_active_inner_seqmax_fut[where proj=proj and v=v and ooov\<alpha>="absent_below wm_\<alpha> ooov\<alpha>", OF amax satmax] by (simp add: insert_into_active_def case_prod_beta)
    have parkeq: "parked (fst (insert_into_active Temporal.Future sats sat_val True)) = parked sats"
      by (simp add: insert_into_active_def case_prod_beta)
    show ?thesis using eq actmax parkeq pmax by simp
  next
    case (Inl seq_val)
    have svmax: "sequence seq_val \<le> beta_tp seq_val \<and> (sequence seq_val = 0 \<or> (proj v, sequence seq_val - 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>)"
      by (rule compute_neg_sat_Inl_seqmax_fut[where proj=proj and v=v, OF cs[unfolded Inl] inv'])
    have eq: "insert_neg_beta_in_sats sats Temporal.Future i I obs (get_anti_sequence Temporal.Future pseq i (wm_\<alpha> - 1)) = insert_into_parked sats seq_val"
      using cs Inl by (simp add: insert_neg_beta_in_sats_def Let_def case_prod_beta)
    have acteq: "active (fst (insert_into_parked sats seq_val)) = active sats"
      by (simp add: insert_into_parked_def Let_def split: if_splits)
    have parksub: "set (parked (fst (insert_into_parked sats seq_val))) \<subseteq> insert seq_val (set (parked sats))"
      by (auto simp: insert_into_parked_def Let_def split: if_splits)
    have "(\<forall>s\<in>set (active (fst (insert_into_parked sats seq_val))). seq s = 0 \<or> (proj v, seq s - 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>) \<and> (\<forall>s\<in>set (parked (fst (insert_into_parked sats seq_val))). sequence s \<le> beta_tp s \<and> (sequence s = 0 \<or> (proj v, sequence s - 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>))"
    proof (intro conjI)
      show "\<forall>s\<in>set (active (fst (insert_into_parked sats seq_val))). seq s = 0 \<or> (proj v, seq s - 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>"
        using acteq amax by simp
    next
      show "\<forall>s\<in>set (parked (fst (insert_into_parked sats seq_val))). sequence s \<le> beta_tp s \<and> (sequence s = 0 \<or> (proj v, sequence s - 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>)"
        using parksub svmax pmax by blast
    qed
    thus ?thesis using eq by simp
  qed
qed

lemma compute_neg_sat_Inr_wf_Sat_Future:
  assumes cs:    "compute_neg_sat Temporal.Future i I obs (get_anti_sequence Temporal.Future pseq i (wm_\<alpha> - 1)) = (Inr lone, ov)"
      and wfobs: "wf_obs_seq obs"
      and inv:   "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and wpos:  "0 < wm_\<alpha>"
  shows "wf_Sat Temporal.Future proj I obs (absent_below wm_\<alpha> ooov\<alpha>) (insert (v,i) ooov\<beta>) v lone"
proof -
  let ?send = "get_anti_sequence Temporal.Future pseq i (wm_\<alpha> - 1)"
  from compute_neg_sat_Inr_shape_fut[OF cs]
  have lone_eq: "lone = Sat i i ?send (low ov) (up ov)"
   and ov_eq:   "ov = qual_band_fut I obs i (Range ?send i)"
   and lohi:    "low ov \<le> up ov" by auto
  have Si: "?send \<le> i" by (rule get_anti_sequence_Future_le)
  have ne: "ov \<noteq> Empty" using cs by (auto simp: compute_neg_sat_def Let_def split: if_splits)
  obtain lo hi where ov_R: "ov = Range lo hi" using ne by (cases ov) auto
  have low_ov: "low ov = lo" and up_ov: "up ov = hi" using ov_R by simp_all
  have memiff: "\<And>q. in_range q ov \<longleftrightarrow> (?send \<le> q \<and> q \<le> i \<and> tp_qualifies I obs q i)"
  proof -
    fix q
    have "in_range q ov = (in_range q (Range ?send i) \<and> q \<le> i \<and> tp_qualifies I obs q i)"
      unfolding ov_eq by (rule qual_band_fut_in_range[OF wfobs])
    thus "in_range q ov = (?send \<le> q \<and> q \<le> i \<and> tp_qualifies I obs q i)"
      by (simp add: in_range_def)
  qed
  have lo_mem: "in_range lo ov" and hi_mem: "in_range hi ov"
    using ov_R lohi low_ov up_ov by (simp_all add: in_range_def)
  have Slo: "?send \<le> low ov" and loi: "low ov \<le> i" using memiff[of lo] lo_mem low_ov by simp_all
  have Shi: "?send \<le> up ov" and hii: "up ov \<le> i" using memiff[of hi] hi_mem up_ov by simp_all
  have alpha: "\<And>k. ?send \<le> k \<Longrightarrow> k < i \<Longrightarrow> (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>"
  proof -
    fix k assume sk: "?send \<le> k" and ki: "k < i"
    have "k \<notin> set pseq" by (rule get_anti_sequence_Future_no_break[OF sk ki])
    hence kna: "(proj v, k) \<notin> ooov\<alpha>" using inv by auto
    have kwm: "k < wm_\<alpha>"
    proof (cases "Suc (wm_\<alpha> - 1) < i")
      case True
      have "?send = i" using True by (simp add: get_anti_sequence_def)
      thus ?thesis using sk ki by linarith
    next
      case False
      hence "i \<le> Suc (wm_\<alpha> - 1)" by simp
      hence "i \<le> wm_\<alpha>" using wpos by (simp add: Suc_diff_1)
      thus ?thesis using ki by linarith
    qed
    show "(proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>" using kna kwm by (simp add: absent_below_def)
  qed
  have complete: "\<And>q. q \<le> i \<Longrightarrow> (\<forall>k\<in>{q..<i}. (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>) \<Longrightarrow> ?send \<le> q"
  proof -
    fix q assume qi: "q \<le> i" and run: "\<forall>k\<in>{q..<i}. (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>"
    show "?send \<le> q"
    proof (cases "q < i")
      case False
      hence "q = i" using qi by simp
      thus ?thesis using Si by simp
    next
      case True
      have nb: "\<And>k. q \<le> k \<Longrightarrow> k < i \<Longrightarrow> k \<notin> set pseq"
      proof -
        fix k assume qk: "q \<le> k" and ki: "k < i"
        have "(proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>" using run qk ki by auto
        hence "(proj v, k) \<notin> ooov\<alpha>" by (simp add: absent_below_def)
        thus "k \<notin> set pseq" using inv by auto
      qed
      have i1mem: "i - 1 \<in> {q..<i}" using True by auto
      have "(proj v, i - 1) \<in> absent_below wm_\<alpha> ooov\<alpha>" using run i1mem by blast
      hence i1w: "i - 1 < wm_\<alpha>" by (simp add: absent_below_def)
      hence sf: "\<not> Suc (wm_\<alpha> - 1) < i" using True by (cases wm_\<alpha>) auto
      show ?thesis by (rule get_anti_sequence_Future_complete[OF sf nb])
    qed
  qed
  have ext: "\<forall>k\<in>{?send..<i}. (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>" using alpha by auto
  have pre: "wf_Sat_pre Temporal.Future proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v,i) ooov\<beta>) v lone"
    unfolding lone_eq wf_Sat_pre_Future_unfold Sat.sel
    using Si lohi Slo loi Shi hii ext by auto
  have out: "{lowest_out lone .. highest_out lone} =
      {q. \<exists>j. (v,q,j) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v,i) ooov\<beta>) \<and> lowest_tp lone \<le> j \<and> j \<le> highest_tp lone
              \<and> tp_qualifies I obs q j}"
  proof (rule set_eqI)
    fix q
    have sl: "lowest_out lone = low ov" "highest_out lone = up ov"
             "lowest_tp lone = i" "highest_tp lone = i" by (simp_all add: lone_eq)
    show "(q \<in> {lowest_out lone .. highest_out lone})
        = (q \<in> {q. \<exists>j. (v,q,j) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v,i) ooov\<beta>) \<and> lowest_tp lone \<le> j \<and> j \<le> highest_tp lone
                       \<and> tp_qualifies I obs q j})"
    proof
      assume "q \<in> {lowest_out lone .. highest_out lone}"
      hence "in_range q ov" using sl low_ov up_ov ov_R by (simp add: in_range_def)
      hence Sq: "?send \<le> q" and qi: "q \<le> i" and tq: "tp_qualifies I obs q i" using memiff by auto
      have "(v,q,i) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v,i) ooov\<beta>)"
        using qi Sq alpha by (auto simp: SEQ_fut_def)
      thus "q \<in> {q. \<exists>j. (v,q,j) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v,i) ooov\<beta>) \<and> lowest_tp lone \<le> j \<and> j \<le> highest_tp lone
                       \<and> tp_qualifies I obs q j}" using sl tq by auto
    next
      assume "q \<in> {q. \<exists>j. (v,q,j) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v,i) ooov\<beta>) \<and> lowest_tp lone \<le> j \<and> j \<le> highest_tp lone
                       \<and> tp_qualifies I obs q j}"
      then obtain j where seq: "(v,q,j) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v,i) ooov\<beta>)"
        and ji: "j = i" and tq: "tp_qualifies I obs q i" using sl by auto
      from seq ji have qi: "q \<le> i" and run: "\<forall>k\<in>{q..<i}. (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>"
        by (auto simp: SEQ_fut_def)
      have Sq: "?send \<le> q" using qi run by (rule complete)
      have "in_range q ov" using memiff Sq qi tq by auto
      thus "q \<in> {lowest_out lone .. highest_out lone}" using sl ov_R low_ov up_ov by (simp add: in_range_def)
    qed
  qed
  have rs: "region_subsumes_fut proj I obs (absent_below wm_\<alpha> ooov\<alpha>) v lone"
    unfolding region_subsumes_fut_def lone_eq Sat.sel
  proof (intro allI impI, elim conjE)
    fix tp q
    assume tlo: "i \<le> tp" and thi: "tp \<le> i" and tqle: "q \<le> tp"
       and ir: "tp_qualifies I obs q tp"
       and run: "\<forall>k\<in>{q..<tp}. (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>"
    have tpi: "tp = i" using tlo thi by simp
    have qi: "q \<le> i" using tqle tpi by simp
    have run': "\<forall>k\<in>{q..<i}. (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>" using run tpi by auto
    have Sq: "?send \<le> q" using qi run' by (rule complete)
    have "in_range q ov" using memiff Sq qi ir tpi by auto
    thus "low ov \<le> q \<and> q \<le> up ov" using ov_R low_ov up_ov by (simp add: in_range_def)
  qed
  show ?thesis using pre out rs by (rule wf_Sat_pre_imp_wf_fut)
qed

lemma compute_neg_sat_Inl_no_out_fut:
  assumes cs:    "compute_neg_sat Temporal.Future i I obs (get_anti_sequence Temporal.Future pseq i (wm_\<alpha> - 1)) = (Inl sq, ov)"
      and wfobs: "wf_obs_seq obs"
      and inv:   "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and wpos:  "0 < wm_\<alpha>"
  shows "\<not> (\<exists>k. (v,k,i) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v,i) ooov\<beta>) \<and> tp_qualifies I obs k i)"
proof
  let ?send = "get_anti_sequence Temporal.Future pseq i (wm_\<alpha> - 1)"
  assume "\<exists>k. (v,k,i) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v,i) ooov\<beta>) \<and> tp_qualifies I obs k i"
  then obtain k where seqk: "(v,k,i) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v,i) ooov\<beta>)"
    and tqk: "tp_qualifies I obs k i" by blast
  from seqk have ik: "k \<le> i" and run: "\<forall>m\<in>{k..<i}. (proj v,m) \<in> absent_below wm_\<alpha> ooov\<alpha>"
    by (auto simp: SEQ_fut_def)
  have Sk: "?send \<le> k"
  proof (cases "k < i")
    case False
    hence "k = i" using ik by simp
    thus ?thesis using get_anti_sequence_Future_le[of pseq i "wm_\<alpha> - 1"] by simp
  next
    case True
    have nb: "\<And>m. k \<le> m \<Longrightarrow> m < i \<Longrightarrow> m \<notin> set pseq"
    proof -
      fix m assume "k \<le> m" and "m < i"
      hence "(proj v, m) \<in> absent_below wm_\<alpha> ooov\<alpha>" using run by auto
      hence "(proj v, m) \<notin> ooov\<alpha>" by (simp add: absent_below_def)
      thus "m \<notin> set pseq" using inv by auto
    qed
    have i1mem: "i - 1 \<in> {k..<i}" using True by auto
    have "(proj v, i - 1) \<in> absent_below wm_\<alpha> ooov\<alpha>" using run i1mem by blast
    hence "i - 1 < wm_\<alpha>" by (simp add: absent_below_def)
    hence sf: "\<not> Suc (wm_\<alpha> - 1) < i" using True by (cases wm_\<alpha>) auto
    show ?thesis by (rule get_anti_sequence_Future_complete[OF sf nb])
  qed
  have ov_emp: "qual_band_fut I obs i (Range ?send i) = Empty"
    using cs by (auto simp: compute_neg_sat_def Let_def split: if_splits)
  have "in_range k (qual_band_fut I obs i (Range ?send i)) = (in_range k (Range ?send i) \<and> k \<le> i \<and> tp_qualifies I obs k i)"
    by (rule qual_band_fut_in_range[OF wfobs])
  moreover have "in_range k (Range ?send i)" using Sk ik by (simp add: in_range_def)
  ultimately have "in_range k (qual_band_fut I obs i (Range ?send i))" using tqk ik by simp
  thus False using ov_emp by (simp add: in_range_def)
qed

lemma compute_neg_sat_Inr_newreach_fut:
  assumes cs: "compute_neg_sat Temporal.Future i I obs (get_anti_sequence Temporal.Future pseq i (wm_\<alpha> - 1)) = (Inr lone, ov)"
      and wfobs: "wf_obs_seq obs"
      and inv: "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and wpos: "0 < wm_\<alpha>"
  shows "{lowest_out lone .. highest_out lone}
       = {m. (v, m, i) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v, i) ooov\<beta>) \<and> tp_qualifies I obs m i}"
proof -
  have wfl: "wf_Sat Temporal.Future proj I obs (absent_below wm_\<alpha> ooov\<alpha>) (insert (v, i) ooov\<beta>) v lone"
    by (rule compute_neg_sat_Inr_wf_Sat_Future[where proj=proj and v=v, OF cs wfobs inv wpos])
  from compute_neg_sat_Inr_shape_fut[OF cs]
  have shp: "lone = Sat i i (get_anti_sequence Temporal.Future pseq i (wm_\<alpha> - 1)) (low ov) (up ov)" by simp
  have lt: "lowest_tp lone = i" and ht: "highest_tp lone = i" by (simp_all add: shp)
  have "{lowest_out lone .. highest_out lone}
      = {m. \<exists>j. (v, m, j) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v, i) ooov\<beta>) \<and> lowest_tp lone \<le> j \<and> j \<le> highest_tp lone \<and> tp_qualifies I obs m j}"
    using wfl by (simp add: wf_Sat_Future_def)
  also have "... = {m. (v, m, i) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v, i) ooov\<beta>) \<and> tp_qualifies I obs m i}"
    using lt ht by auto
  finally show ?thesis .
qed

lemma wf_Sats_Future_empty_no_liveb:
  assumes "\<not> (\<exists>j. (v, j) \<in> ooov\<beta> \<and> m \<le> j)"
  shows "wf_Sats Temporal.Future m proj I obs ooov\<alpha> ooov\<beta> v (Sats [] [])"
proof -
  have noseq: "\<not> (\<exists>i j. (v, i, j) \<in> SEQ_fut proj ooov\<alpha> {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j})"
  proof (rule notI)
    assume "\<exists>i j. (v, i, j) \<in> SEQ_fut proj ooov\<alpha> {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j}"
    then obtain i j where "(v, i, j) \<in> SEQ_fut proj ooov\<alpha> {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j}" by blast
    hence "(v, j) \<in> ooov\<beta> \<and> m \<le> j" by (auto simp: SEQ_fut_def)
    thus False using assms by blast
  qed
  show ?thesis using noseq by (auto simp: wf_Sats_Future_def)
qed

lemma negbeta_delta_eq_fut:
  assumes pe: "perm_tuple (attrs 2) (attrs 1) = proj"
  shows "NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> (insert (v, i) ooov\<beta>) - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>
       = (\<lambda>m. (v, m)) ` {m. (v, m, i) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v, i) ooov\<beta>) \<and> tp_qualifies I obs m i
                          \<and> \<not> (\<exists>j. (v, m, j) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs m j)}"
proof -
  define D where "D = {m. (v, m, i) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v, i) ooov\<beta>) \<and> tp_qualifies I obs m i
                          \<and> \<not> (\<exists>j. (v, m, j) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs m j)}"
  have NSeq: "\<And>C. NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> C = {(w, m). \<exists>j. (w, m, j) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) C \<and> tp_qualifies I obs m j}"
    by (auto simp: NEGUNTIL_def SEQ_fut_def absent_below_def pe)
  have seqoff: "\<And>w m j. (w, j) \<in> ooov\<beta> \<Longrightarrow> (w, m, j) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v, i) ooov\<beta>) \<Longrightarrow> (w, m, j) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta>"
    by (auto simp: SEQ_fut_def)
  have eq: "NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> (insert (v, i) ooov\<beta>) - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta> = (\<lambda>m. (v, m)) ` D"
  proof (rule set_eqI, rule iffI)
    fix wm assume "wm \<in> NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> (insert (v, i) ooov\<beta>) - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>"
    then obtain w m where wm: "wm = (w, m)" and inN: "(w, m) \<in> NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> (insert (v, i) ooov\<beta>)"
      and ninN: "(w, m) \<notin> NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>" by (cases wm) auto
    from inN NSeq obtain j where seqj: "(w, m, j) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v, i) ooov\<beta>)" and tqj: "tp_qualifies I obs m j" by auto
    have wjB: "(w, j) \<in> insert (v, i) ooov\<beta>" using seqj by (auto simp: SEQ_fut_def)
    have wvi: "w = v \<and> j = i"
    proof (rule ccontr)
      assume "\<not> (w = v \<and> j = i)"
      hence "(w, j) \<in> ooov\<beta>" using wjB by auto
      hence "(w, m, j) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta>" using seqj seqoff by blast
      hence "(w, m) \<in> NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>" using NSeq tqj by auto
      thus False using ninN by simp
    qed
    hence wv: "w = v" and ji: "j = i" by auto
    have "(v, m, i) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v, i) ooov\<beta>)" using seqj wv ji by simp
    moreover have "tp_qualifies I obs m i" using tqj ji by simp
    moreover have "\<not> (\<exists>j. (v, m, j) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs m j)"
      using ninN NSeq wv by auto
    ultimately have "m \<in> D" by (simp add: D_def)
    thus "wm \<in> (\<lambda>m. (v, m)) ` D" using wm wv by auto
  next
    fix wm assume "wm \<in> (\<lambda>m. (v, m)) ` D"
    then obtain m where wm: "wm = (v, m)" and mD: "m \<in> D" by auto
    from mD have seqi: "(v, m, i) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v, i) ooov\<beta>)"
      and tqi: "tp_qualifies I obs m i"
      and nold: "\<not> (\<exists>j. (v, m, j) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs m j)" by (auto simp: D_def)
    have "(v, m) \<in> NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> (insert (v, i) ooov\<beta>)" using seqi tqi NSeq by auto
    moreover have "(v, m) \<notin> NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>" using nold NSeq by auto
    ultimately show "wm \<in> NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> (insert (v, i) ooov\<beta>) - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>"
      using wm by simp
  qed
  thus ?thesis by (simp only: D_def)
qed

lemma frontier_le_verdict_fut:
  assumes wfobs: "wf_obs_seq obs"
      and imin:  "min_wm \<le> i"
      and qual:  "tp_qualifies I obs mm i"
  shows "wm_until_op I obs min_wm - 1 \<le> mm"
proof -
  have "mm + 1 \<in> {i'. \<forall>l < min_wm. enat (fst (approximate_ts l obs)) \<le> snd (approximate_ts i' obs) + right I}"
  proof (simp only: mem_Collect_eq, intro allI impI)
    fix l assume l: "l < min_wm"
    hence li: "l \<le> i" using imin by simp
    have "enat (fst (approximate_ts l obs)) \<le> enat (fst (approximate_ts i obs))"
      using approximate_ts_mono[OF wfobs li] by simp
    also have "... \<le> snd (approximate_ts i obs)" by (rule approximate_ts_lo_le_hi[OF wfobs])
    also have "... \<le> snd (approximate_ts mm obs) + right I"
    proof (cases "i = mm \<and> mem 0 I")
      case True thus ?thesis by (simp add: add_increasing2)
    next
      case False
      with qual have qr: "snd (approximate_ts i obs) \<le> enat (fst (approximate_ts mm obs)) + right I"
        by (auto simp: tp_qualifies_def)
      have "enat (fst (approximate_ts mm obs)) + right I \<le> snd (approximate_ts mm obs) + right I"
        using approximate_ts_lo_le_hi[OF wfobs] by (simp add: add_right_mono)
      thus ?thesis using qr by (meson order_trans)
    qed
    also have "... \<le> snd (approximate_ts (mm + 1) obs) + right I"
      using approximate_ts_mono[OF wfobs, of mm "mm + 1"] by (simp add: add_right_mono)
    finally show "enat (fst (approximate_ts l obs)) \<le> snd (approximate_ts (mm + 1) obs) + right I" .
  qed
  hence "Inf {i'. \<forall>l < min_wm. enat (fst (approximate_ts l obs)) \<le> snd (approximate_ts i' obs) + right I} \<le> mm + 1"
    by (rule wellorder_Inf_le1)
  hence "wm_until_op I obs min_wm \<le> mm + 1" by (simp add: wm_until_op_def)
  thus ?thesis by simp
qed

lemma active_out_imp_seq_gc_fut:
  assumes wf: "wf_Sats Temporal.Future m proj I obs ooov\<alpha> ooov\<beta> v sats"
      and s:  "s \<in> set (active sats)"
      and m1: "lowest_out s \<le> mm" and m2: "mm \<le> highest_out s"
  shows "\<exists>j. (v, mm, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs mm j"
proof -
  from wf[unfolded wf_Sats_Future_def] s have wfs: "wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v s" by blast
  have "{lowest_out s..highest_out s} =
        {i. \<exists>j. (v, i, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s
                \<and> tp_qualifies I obs i j}"
    using wfs by (simp add: wf_Sat_Future_def)
  with m1 m2 show ?thesis by auto
qed

lemma seq_imp_active_out_gc_fut:
  assumes wf:  "wf_Sats Temporal.Future m proj I obs ooov\<alpha> ooov\<beta> v sats"
      and seq: "(v, mm, j) \<in> SEQ_fut proj ooov\<alpha> {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j}"
      and ir:  "tp_qualifies I obs mm j"
  shows "\<exists>s\<in>set (active sats). lowest_out s \<le> mm \<and> mm \<le> highest_out s"
proof -
  from wf[unfolded wf_Sats_Future_def]
  have cov: "\<forall>i j. (v, i, j) \<in> SEQ_fut proj ooov\<alpha> {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j} \<longrightarrow>
      (if \<exists>i'. (v, i', j) \<in> SEQ_fut proj ooov\<alpha> {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j} \<and> tp_qualifies I obs i' j
       then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
       else \<exists>s\<in>set (parked sats). beta_tp s = j)" by blast
  have act: "\<exists>i'. (v, i', j) \<in> SEQ_fut proj ooov\<alpha> {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j} \<and> tp_qualifies I obs i' j"
    using seq ir by blast
  have "\<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}"
    using cov[rule_format, OF seq] act by simp
  then obtain s where s: "s \<in> set (active sats)" and jin: "j \<in> {lowest_tp s..highest_tp s}" by blast
  from wf[unfolded wf_Sats_Future_def] s have wfs: "wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v s" by blast
  have seqf: "(v, mm, j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta>" using seq by (auto simp: SEQ_fut_def)
  have outeq: "{lowest_out s..highest_out s} =
        {i. \<exists>j'. (v, i, j') \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> lowest_tp s \<le> j' \<and> j' \<le> highest_tp s
                 \<and> tp_qualifies I obs i j'}"
    using wfs by (simp add: wf_Sat_Future_def)
  have "mm \<in> {i. \<exists>j'. (v, i, j') \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> lowest_tp s \<le> j' \<and> j' \<le> highest_tp s
                 \<and> tp_qualifies I obs i j'}"
    using seqf ir jin by auto
  with outeq have "mm \<in> {lowest_out s..highest_out s}" by blast
  thus ?thesis using s by auto
qed

lemma neg_beta_run_absent_reachaware_fut:
  assumes inv: "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> (m \<le> k \<or> \<not>(\<exists>j. (proj v, j) \<in> ooov\<alpha> \<and> k < j \<and> j < m))}"
      and mi:  "m \<le> i"
      and sk:  "get_anti_sequence Temporal.Future pseq i (wm_\<alpha> - 1) \<le> k"
      and ki:  "k < i"
      and iwm: "i \<le> wm_\<alpha>"
  shows "(proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>"
proof -
  have kw: "k < wm_\<alpha>" using ki iwm by simp
  have "(proj v, k) \<notin> ooov\<alpha>"
  proof (rule ccontr)
    assume "\<not> (proj v, k) \<notin> ooov\<alpha>"
    hence ka: "(proj v, k) \<in> ooov\<alpha>" by simp
    show False
    proof (cases "m \<le> k")
      case True
      hence "k \<in> set pseq" using ka inv by auto
      moreover have "k \<notin> set pseq" by (rule get_anti_sequence_Future_no_break[OF sk ki])
      ultimately show False by simp
    next
      case False
      hence km: "k < m" by simp
      let ?B = "{j. (proj v, j) \<in> ooov\<alpha> \<and> j < m}"
      have finB: "finite ?B" by (rule finite_subset[of ?B "{..<m}"]) auto
      have kB: "k \<in> ?B" using ka km by auto
      hence Bne: "?B \<noteq> {}" by auto
      let ?t = "Max ?B"
      have tB: "?t \<in> ?B" by (rule Max_in[OF finB Bne])
      have tk: "k \<le> ?t" by (rule Max_ge[OF finB kB])
      have tnobreak: "\<not> (\<exists>j. (proj v, j) \<in> ooov\<alpha> \<and> ?t < j \<and> j < m)"
      proof (rule notI)
        assume "\<exists>j. (proj v, j) \<in> ooov\<alpha> \<and> ?t < j \<and> j < m"
        then obtain j where jj: "(proj v, j) \<in> ooov\<alpha>" "?t < j" "j < m" by blast
        hence "j \<in> ?B" by auto
        hence "j \<le> ?t" by (rule Max_ge[OF finB])
        thus False using jj by linarith
      qed
      have tps: "?t \<in> set pseq" using tB tnobreak inv by blast
      have ti: "?t < i" using tB mi by auto
      have twalk: "get_anti_sequence Temporal.Future pseq i (wm_\<alpha> - 1) \<le> ?t" using sk tk by simp
      have "?t \<notin> set pseq" by (rule get_anti_sequence_Future_no_break[OF twalk ti])
      thus False using tps by simp
    qed
  qed
  thus ?thesis using kw by (simp add: absent_below_def)
qed

lemma neg_beta_cell_wf_reachfut:
  assumes wfsats0: "wf_Sats Temporal.Future m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v sats0"
      and pinv: "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> (m \<le> k \<or> \<not>(\<exists>j. (proj v, j) \<in> ooov\<alpha> \<and> k < j \<and> j < m))}"
      and wfobs: "wf_obs_seq obs"
      and mi: "m \<le> i"
  shows "wf_Sats Temporal.Future m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) (insert (v,i) ooov\<beta>) v
           (fst (insert_neg_beta_in_sats sats0 Temporal.Future i I obs
                  (if wm_\<alpha> < i then i else get_anti_sequence Temporal.Future pseq i (wm_\<alpha> - 1))))"
proof -
  define walk where "walk = (if wm_\<alpha> < i then i else get_anti_sequence Temporal.Future pseq i (wm_\<alpha> - 1))"
  have walk_le: "walk \<le> i"
    unfolding walk_def using get_anti_sequence_Future_le[of pseq i "wm_\<alpha>-1"] by (cases "wm_\<alpha> < i") auto
  have run_abs: "\<forall>k\<in>{walk..<i}. (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>"
  proof (cases "wm_\<alpha> < i")
    case True
    hence "walk = i" unfolding walk_def by simp
    thus ?thesis by simp
  next
    case False
    hence iwm: "i \<le> wm_\<alpha>" by simp
    have wk: "walk = get_anti_sequence Temporal.Future pseq i (wm_\<alpha> - 1)" unfolding walk_def using False by simp
    show ?thesis
    proof
      fix k assume "k \<in> {walk..<i}"
      hence sk0: "walk \<le> k" and ki: "k < i" by auto
      have wlk: "get_anti_sequence Temporal.Future pseq i (wm_\<alpha> - 1) \<le> k" using sk0 wk by simp
      show "(proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>"
        by (rule neg_beta_run_absent_reachaware_fut[where proj=proj and v=v, OF pinv mi wlk ki iwm])
    qed
  qed
  have send_lb: "\<And>mm. (v, mm, i) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v, i) ooov\<beta>) \<Longrightarrow> tp_qualifies I obs mm i \<Longrightarrow> walk \<le> mm"
  proof -
    fix mm assume sq: "(v, mm, i) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v, i) ooov\<beta>)" and qm: "tp_qualifies I obs mm i"
    have mmi: "mm \<le> i" using sq by (simp add: SEQ_fut_def)
    have runabs: "\<forall>k\<in>{mm..<i}. (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>" using sq by (auto simp: SEQ_fut_def)
    show "walk \<le> mm"
    proof (cases "wm_\<alpha> < i")
      case True
      have "mm = i"
      proof (rule ccontr)
        assume "mm \<noteq> i"
        hence mmlt: "mm < i" using mmi by simp
        hence "(proj v, i - 1) \<in> absent_below wm_\<alpha> ooov\<alpha>" using runabs by auto
        hence "i - 1 < wm_\<alpha>" by (simp add: absent_below_def)
        thus False using True mmlt by simp
      qed
      thus ?thesis unfolding walk_def using True by simp
    next
      case False
      hence iwm: "i \<le> wm_\<alpha>" by simp
      have sf: "\<not> Suc (wm_\<alpha> - 1) < i" using iwm by (cases wm_\<alpha>) auto
      have nb: "\<And>k. mm \<le> k \<Longrightarrow> k < i \<Longrightarrow> k \<notin> set pseq"
      proof -
        fix k assume mk: "mm \<le> k" and ki: "k < i"
        have "(proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>" using runabs mk ki by auto
        hence "(proj v, k) \<notin> ooov\<alpha>" by (simp add: absent_below_def)
        thus "k \<notin> set pseq" using pinv by auto
      qed
      have "get_anti_sequence Temporal.Future pseq i (wm_\<alpha> - 1) \<le> mm"
        by (rule get_anti_sequence_Future_complete[OF sf nb])
      thus ?thesis unfolding walk_def using False by simp
    qed
  qed
  have "wf_Sats Temporal.Future m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) (insert (v,i) ooov\<beta>) v
          (fst (insert_neg_beta_in_sats sats0 Temporal.Future i I obs walk))"
    by (rule wf_Sats_Future_insert_neg_beta_in_sats[OF wfsats0 wfobs mi run_abs walk_le send_lb])
  thus ?thesis unfolding walk_def by simp
qed

lemma seq_fut_reachaware_imp_full_fut:
  assumes mi: "m \<le> i"
      and seqAr: "(v, mm, i) \<in> SEQ_fut proj (absent_below wm_\<alpha> {(w, k). (w, k) \<in> ooov\<alpha> \<and> (m \<le> k \<or> \<not> (\<exists>j. (w, j) \<in> ooov\<alpha> \<and> k < j \<and> j < m))}) B"
  shows "(v, mm, i) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) B"
proof -
  let ?Ar = "{(w, k). (w, k) \<in> ooov\<alpha> \<and> (m \<le> k \<or> \<not> (\<exists>j. (w, j) \<in> ooov\<alpha> \<and> k < j \<and> j < m))}"
  have mmi: "mm \<le> i" and vB: "(v, i) \<in> B" and run: "\<forall>k\<in>{mm..<i}. (proj v, k) \<in> absent_below wm_\<alpha> ?Ar"
    using seqAr by (auto simp: SEQ_fut_def)
  have runfull: "\<forall>k\<in>{mm..<i}. (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>"
  proof
    fix k assume kin: "k \<in> {mm..<i}"
    have kAr: "(proj v, k) \<in> absent_below wm_\<alpha> ?Ar" using run kin by blast
    hence kwm: "k < wm_\<alpha>" and knAr: "(proj v, k) \<notin> ?Ar" by (auto simp: absent_below_def)
    have "(proj v, k) \<notin> ooov\<alpha>"
    proof
      assume ka: "(proj v, k) \<in> ooov\<alpha>"
      have km: "k < m" and ex: "\<exists>j. (proj v, j) \<in> ooov\<alpha> \<and> k < j \<and> j < m" using knAr ka by auto
      define BB where "BB = {j. (proj v, j) \<in> ooov\<alpha> \<and> j < m}"
      have neBB: "BB \<noteq> {}" using ex by (auto simp: BB_def)
      have finBB: "finite BB" unfolding BB_def by (rule finite_subset[of _ "{..<m}"]) auto
      define h where "h = Max BB"
      have hBB: "h \<in> BB" unfolding h_def by (rule Max_in[OF finBB neBB])
      have h\<alpha>: "(proj v, h) \<in> ooov\<alpha>" and hm: "h < m" using hBB by (auto simp: BB_def)
      have notex: "\<not> (\<exists>j. (proj v, j) \<in> ooov\<alpha> \<and> h < j \<and> j < m)"
      proof
        assume "\<exists>j. (proj v, j) \<in> ooov\<alpha> \<and> h < j \<and> j < m"
        then obtain j where jBB: "j \<in> BB" and hj: "h < j" by (auto simp: BB_def)
        have "j \<le> h" unfolding h_def by (rule Max_ge[OF finBB jBB])
        thus False using hj by simp
      qed
      have hAr: "(proj v, h) \<in> ?Ar"
      proof -
        have "(proj v, h) \<in> ooov\<alpha> \<and> (m \<le> h \<or> \<not> (\<exists>j. (proj v, j) \<in> ooov\<alpha> \<and> h < j \<and> j < m))"
          using h\<alpha> notex by blast
        thus ?thesis by simp
      qed
      have kh: "k < h"
      proof -
        from ex obtain j where j\<alpha>: "(proj v, j) \<in> ooov\<alpha>" and kj: "k < j" and jm: "j < m" by blast
        have "j \<in> BB" using j\<alpha> jm by (auto simp: BB_def)
        hence "j \<le> h" unfolding h_def by (rule Max_ge[OF finBB])
        thus ?thesis using kj by simp
      qed
      have hi: "h < i" using hm mi by simp
      have hin: "h \<in> {mm..<i}" using kh kin hi by auto
      have "(proj v, h) \<in> absent_below wm_\<alpha> ?Ar" using run hin by blast
      hence "(proj v, h) \<notin> ?Ar" by (auto simp: absent_below_def)
      thus False using hAr by blast
    qed
    thus "(proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>" using kwm by (simp add: absent_below_def)
  qed
  show ?thesis using mmi vB runfull by (auto simp: SEQ_fut_def)
qed

lemma insert_neg_beta_in_sats_out_reachfut:
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats Temporal.Future m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v sats"
      and pinv:  "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> (m \<le> k \<or> \<not> (\<exists>j. (proj v, j) \<in> ooov\<alpha> \<and> k < j \<and> j < m))}"
      and dist:  "distinct pseq"
      and frontierP: "\<And>mm. tp_qualifies I obs mm i \<Longrightarrow> m \<le> mm"
      and imle:  "m \<le> i"
      and wpos:  "0 < wm_\<alpha>"
  shows "set (snd (insert_neg_beta_in_sats sats Temporal.Future i I obs (get_anti_sequence Temporal.Future pseq i (wm_\<alpha> - 1))))
       = {mm. (v, mm, i) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v, i) ooov\<beta>) \<and> tp_qualifies I obs mm i
             \<and> \<not> (\<exists>j. (v, mm, j) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs mm j)}"
  (is "_ = ?D")
proof -
  define Ar where "Ar = {(w, k). (w, k) \<in> ooov\<alpha> \<and> (m \<le> k \<or> \<not> (\<exists>j. (w, j) \<in> ooov\<alpha> \<and> k < j \<and> j < m))}"
  have invAr: "set pseq = {k. (proj v, k) \<in> Ar}" using pinv by (auto simp: Ar_def)
  let ?send = "get_anti_sequence Temporal.Future pseq i (wm_\<alpha> - 1)"
  obtain result ov where cs: "compute_neg_sat Temporal.Future i I obs ?send = (result, ov)" by fastforce
  show ?thesis
  proof (cases result)
    case (Inl sq)
    have csInl: "compute_neg_sat Temporal.Future i I obs ?send = (Inl sq, ov)" using cs Inl by simp
    have noout_Ar: "\<not> (\<exists>k. (v, k, i) \<in> SEQ_fut proj (absent_below wm_\<alpha> Ar) (insert (v, i) ooov\<beta>) \<and> tp_qualifies I obs k i)"
      using compute_neg_sat_Inl_no_out_fut[where proj=proj and v=v and ooov\<alpha>=Ar, OF csInl wfobs invAr wpos] .
    have out0: "snd (insert_neg_beta_in_sats sats Temporal.Future i I obs ?send) = []"
      using csInl by (simp add: insert_neg_beta_in_sats_def insert_into_parked_def Let_def split: prod.split)
    have "?D = {}"
    proof -
      { fix mm assume "mm \<in> ?D"
        hence seqfull: "(v, mm, i) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v, i) ooov\<beta>)"
          and q: "tp_qualifies I obs mm i" by auto
        have "(v, mm, i) \<in> SEQ_fut proj (absent_below wm_\<alpha> Ar) (insert (v, i) ooov\<beta>)"
          using seqfull by (auto simp: SEQ_fut_def Ar_def absent_below_def)
        with q noout_Ar have False by blast }
      thus ?thesis by blast
    qed
    thus "set (snd (insert_neg_beta_in_sats sats Temporal.Future i I obs ?send)) = ?D" using out0 by simp
  next
    case (Inr lone)
    have csInr: "compute_neg_sat Temporal.Future i I obs ?send = (Inr lone, ov)" using cs Inr by simp
    have out_eq: "snd (insert_neg_beta_in_sats sats Temporal.Future i I obs ?send)
        = snd (insert_into_active_inner Temporal.Future (active sats) lone True)"
      using csInr by (simp add: insert_neg_beta_in_sats_def insert_into_active_def Let_def split: prod.split)
    have wfl: "wf_Sat Temporal.Future proj I obs (absent_below wm_\<alpha> Ar) (insert (v, i) ooov\<beta>) v lone"
      by (rule compute_neg_sat_Inr_wf_Sat_Future[where proj=proj and v=v and ooov\<alpha>=Ar, OF csInr wfobs invAr wpos])
    have lonef: "seq lone \<le> lowest_out lone \<and> lowest_out lone \<le> highest_out lone \<and> highest_out lone \<le> highest_tp lone"
      using wfl by (auto simp: wf_Sat_Future_unfold)
    from wf[unfolded wf_Sats_Future_def]
    have wfa: "\<forall>s\<in>set (active sats). wf_Sat Temporal.Future proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v s"
      and srt: "sorted_wrt (\<lambda>a b. highest_tp a < lowest_tp b) (active sats)"
      and nov: "\<not> overlap (active sats) Temporal.Future" by blast+
    have uo: "set (snd (insert_into_active_inner Temporal.Future (active sats) lone True))
        = {lowest_out lone..highest_out lone} - (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
      by (rule insert_into_active_inner_out_fut[OF wfobs wfa srt nov lonef])
    have nrAr: "{lowest_out lone..highest_out lone}
        = {mm. (v, mm, i) \<in> SEQ_fut proj (absent_below wm_\<alpha> Ar) (insert (v, i) ooov\<beta>) \<and> tp_qualifies I obs mm i}"
      by (rule compute_neg_sat_Inr_newreach_fut[where proj=proj and v=v and ooov\<alpha>=Ar and ooov\<beta>=ooov\<beta>, OF csInr wfobs invAr wpos])
    have nr: "{lowest_out lone..highest_out lone}
        = {mm. (v, mm, i) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v, i) ooov\<beta>) \<and> tp_qualifies I obs mm i}"
    proof -
      have "\<And>mm. ((v, mm, i) \<in> SEQ_fut proj (absent_below wm_\<alpha> Ar) (insert (v, i) ooov\<beta>) \<and> tp_qualifies I obs mm i)
            = ((v, mm, i) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v, i) ooov\<beta>) \<and> tp_qualifies I obs mm i)"
      proof
        fix mm assume asm: "(v, mm, i) \<in> SEQ_fut proj (absent_below wm_\<alpha> Ar) (insert (v, i) ooov\<beta>) \<and> tp_qualifies I obs mm i"
        hence seqAr: "(v, mm, i) \<in> SEQ_fut proj (absent_below wm_\<alpha> {(w, k). (w, k) \<in> ooov\<alpha> \<and> (m \<le> k \<or> \<not> (\<exists>j. (w, j) \<in> ooov\<alpha> \<and> k < j \<and> j < m))}) (insert (v, i) ooov\<beta>)"
          and q: "tp_qualifies I obs mm i" by (auto simp: Ar_def)
        show "(v, mm, i) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v, i) ooov\<beta>) \<and> tp_qualifies I obs mm i"
          using seq_fut_reachaware_imp_full_fut[OF imle seqAr] q by blast
      next
        fix mm assume "(v, mm, i) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v, i) ooov\<beta>) \<and> tp_qualifies I obs mm i"
        thus "(v, mm, i) \<in> SEQ_fut proj (absent_below wm_\<alpha> Ar) (insert (v, i) ooov\<beta>) \<and> tp_qualifies I obs mm i"
          by (auto simp: SEQ_fut_def Ar_def absent_below_def)
      qed
      thus ?thesis using nrAr by simp
    qed
    have oar_eq: "{mm. mm \<in> {lowest_out lone..highest_out lone} \<and> mm \<in> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})}
        = {mm. mm \<in> {lowest_out lone..highest_out lone} \<and> (\<exists>j. (v, mm, j) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs mm j)}"
    proof (rule set_eqI, simp only: mem_Collect_eq, rule iffI)
      fix mm assume "mm \<in> {lowest_out lone..highest_out lone} \<and> mm \<in> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
      hence mn: "mm \<in> {lowest_out lone..highest_out lone}" and ma: "mm \<in> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})" by auto
      from ma obtain s where s: "s \<in> set (active sats)" and mms: "mm \<in> {lowest_out s..highest_out s}" by blast
      have "\<exists>j. (v, mm, j) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs mm j"
        using active_out_imp_seq_gc_fut[OF wf s] mms by auto
      thus "mm \<in> {lowest_out lone..highest_out lone} \<and> (\<exists>j. (v, mm, j) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs mm j)" using mn by auto
    next
      fix mm assume "mm \<in> {lowest_out lone..highest_out lone} \<and> (\<exists>j. (v, mm, j) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs mm j)"
      hence mn: "mm \<in> {lowest_out lone..highest_out lone}"
        and mfull: "\<exists>j. (v, mm, j) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs mm j" by auto
      have qmi: "tp_qualifies I obs mm i" using mn nr by auto
      have mge: "m \<le> mm" by (rule frontierP[OF qmi])
      from mfull obtain j where jseq: "(v, mm, j) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta>" and jqual: "tp_qualifies I obs mm j" by blast
      have mmj: "mm \<le> j" using jseq by (simp add: SEQ_fut_def)
      have mj: "m \<le> j" using mge mmj by simp
      have "(v, j) \<in> ooov\<beta>" using jseq by (simp add: SEQ_fut_def)
      hence jB: "(v, j) \<in> {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j}" using mj by simp
      have jseqB: "(v, mm, j) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j}"
        using jseq jB by (auto simp: SEQ_fut_def)
      have "\<exists>s\<in>set (active sats). lowest_out s \<le> mm \<and> mm \<le> highest_out s"
        by (rule seq_imp_active_out_gc_fut[OF wf jseqB jqual])
      thus "mm \<in> {lowest_out lone..highest_out lone} \<and> mm \<in> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})" using mn by auto
    qed
    have "set (snd (insert_neg_beta_in_sats sats Temporal.Future i I obs ?send))
        = {lowest_out lone..highest_out lone} - (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
      using out_eq uo by simp
    also have "... = {lowest_out lone..highest_out lone} - {mm. \<exists>j. (v, mm, j) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs mm j}"
      using oar_eq[unfolded set_eq_iff mem_Collect_eq] by blast
    also have "... = ?D" using nr by auto
    finally show "set (snd (insert_neg_beta_in_sats sats Temporal.Future i I obs ?send)) = ?D" .
  qed
qed

lemma clean_up_inner_mapping_lookup_some_fut:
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

lemma clean_up_temporal_preserves_sats_maximal_fut:
  assumes cu: "clean_up_temporal_fut_reach fr I obs back_index mapping = (back_index', sats_seqs')"
      and sm: "sats_maximal_fut proj ooov\<alpha> mapping"
  shows "sats_maximal_fut proj ooov\<alpha> sats_seqs'"
  unfolding sats_maximal_fut_def
proof (intro allI impI)
  fix \<alpha> inner' pseq' b' sats'
  assume lk: "sats_seqs' \<alpha> = Some (inner', pseq')" and lkb: "inner' b' = Some sats'"
  from clean_up_temporal_mapping_lookup_fut[OF cu lk] obtain inner pseq \<beta>s' where
    mp: "mapping \<alpha> = Some (inner, pseq)"
    and ci: "(\<beta>s', inner') = clean_up_inner_mapping Temporal.Future fr I obs (back_index_all_\<beta> \<alpha> back_index) inner" by blast
  from clean_up_inner_mapping_lookup_some_fut[OF ci[symmetric] lkb] obtain sat0 where
    i0: "inner b' = Some sat0" and cs: "clean_up_sats Temporal.Future fr I obs b' sat0 = Some (b', sats')" by blast
  have sub: "set (active sats') \<subseteq> set (active sat0) \<and> set (parked sats') \<subseteq> set (parked sat0)"
    using clean_up_sats_subset_fut[OF cs] by simp
  have m0: "active_seq_maximal_fut proj ooov\<alpha> b' sat0 \<and> parked_seq_maximal_fut proj ooov\<alpha> b' sat0"
    using sm mp i0 by (auto simp: sats_maximal_fut_def)
  show "active_seq_maximal_fut proj ooov\<alpha> b' sats' \<and> parked_seq_maximal_fut proj ooov\<alpha> b' sats'"
    using m0 sub by (simp add: active_seq_maximal_fut_def parked_seq_maximal_fut_def subset_code(1))
qed


lemma update_time_union_cover_fut_live:
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats Temporal.Future m proj I obs ooov\<alpha> ooov\<beta> v sats"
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
  from wf[unfolded wf_Sats_Future_def] have C5: "\<forall>i' j'. (v, i', j') \<in> SEQ_fut proj ooov\<alpha> {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j} \<longrightarrow>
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
      and wf:    "wf_Sats Temporal.Future m proj I obs ooov\<alpha> ooov\<beta> v sats"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and amax:  "active_seq_maximal_fut proj ooov\<alpha> v sats"
  shows "(\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I)). wf_Sat Temporal.Future proj I obs' ooov\<alpha> ooov\<beta> v s)
       \<and> sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (fst (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I))
       \<and> \<not> overlap (fst (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I)) Temporal.Future
       \<and> (\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I)). sat_endpoints_ok_fut I obs' s)"
proof -
  have aC1: "\<forall>s\<in>set (active sats). wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v s" using wf by (simp add: wf_Sats_Future_def)
  have aC2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (active sats)" using wf by (simp add: wf_Sats_Future_def)
  have aC4: "\<not> overlap (active sats) Temporal.Future" using wf by (simp add: wf_Sats_Future_def)
  have aC6: "\<forall>s\<in>set (active sats). sat_endpoints_ok_fut I obs s" using wf by (simp add: wf_Sats_Future_def)
  have aC9: "\<forall>s\<in>set (active sats). \<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> ooov\<alpha>" using wf by (simp add: wf_Sats_Future_def)
  have aSM: "\<forall>s\<in>set (active sats). seq s = 0 \<or> (proj v, seq s - 1) \<notin> ooov\<alpha>" using amax by (simp add: active_seq_maximal_fut_def)
  have sats0wf: "\<forall>s\<in>set (active sats). wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v s \<and> sat_endpoints_ok_fut I obs s
                  \<and> (\<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> ooov\<alpha>) \<and> (seq s = 0 \<or> (proj v, seq s - 1) \<notin> ooov\<alpha>)"
    using aC1 aC6 aC9 aSM by blast
  have keptupd_wf: "\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I)) \<union> set (fst (snd (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I))). wf_Sat Temporal.Future proj I obs' ooov\<alpha> ooov\<beta> v s"
    by (rule split_active_time_wf_fut[where proj=proj and v=v, OF wfobs obs' notlit tslo tshi sats0wf]) auto
  have kept_wf: "\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I)). wf_Sat Temporal.Future proj I obs' ooov\<alpha> ooov\<beta> v s"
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
      and wf:    "wf_Sats Temporal.Future m proj I obs ooov\<alpha> ooov\<beta> v sats"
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
           wf_Sat Temporal.Future proj I obs' ooov\<alpha> ooov\<beta> v s \<and> sat_endpoints_ok_fut I obs' s"
proof -
  have aC1: "\<forall>s\<in>set (active sats). wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v s" using wf by (simp add: wf_Sats_Future_def)
  have aC6: "\<forall>s\<in>set (active sats). sat_endpoints_ok_fut I obs s" using wf by (simp add: wf_Sats_Future_def)
  have aC9: "\<forall>s\<in>set (active sats). \<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> ooov\<alpha>" using wf by (simp add: wf_Sats_Future_def)
  have aSM: "\<forall>s\<in>set (active sats). seq s = 0 \<or> (proj v, seq s - 1) \<notin> ooov\<alpha>" using amax by (simp add: active_seq_maximal_fut_def)
  have sats0wf: "\<forall>s\<in>set (active sats). wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v s \<and> sat_endpoints_ok_fut I obs s
                  \<and> (\<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> ooov\<alpha>) \<and> (seq s = 0 \<or> (proj v, seq s - 1) \<notin> ooov\<alpha>)"
    using aC1 aC6 aC9 aSM by blast
  have updated_wf: "\<forall>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I))). wf_Sat Temporal.Future proj I obs' ooov\<alpha> ooov\<beta> v s"
    using split_active_time_wf_fut[where proj=proj and v=v, OF wfobs obs' notlit tslo tshi sats0wf, of "[]" "[]" "[]"] by auto
  have updated_eok: "\<forall>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Future (active sats) [] [] [] obs' I))). sat_endpoints_ok_fut I obs' s"
    using split_active_time_eok_fut[where proj=proj and v=v, OF wfobs obs' notlit tslo tshi sats0wf, of "[]" "[]" "[]"] by auto
  have Sobs': "wf_obs_seq obs'" unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  have ready': "\<forall>s\<in>set (parked sats). (v, beta_tp s) \<in> ooov\<beta> \<and> sequence s = low (get_pseq Temporal.Future (beta_tp s) pseq')"
    by (rule update_time_parked'_ready_live_fut[OF wf inv' dist' pmax])
  have unparked_wf: "\<forall>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Future (parked sats) [] [] [] obs' I))). wf_Sat Temporal.Future proj I obs' ooov\<alpha> ooov\<beta> v s"
    by (rule split_passive_new_wf_fut[where proj=proj and v=v, OF Sobs' inv' dist' ready']) simp
  have unparked_eok: "\<forall>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Future (parked sats) [] [] [] obs' I))). sat_endpoints_ok_fut I obs' s"
    by (rule split_passive_new_eok_fut) simp
  show ?thesis using updated_wf updated_eok unparked_wf unparked_eok by auto
qed

lemma foldl_insert_active_inner_htp_achieved_fut:
  assumes wfobs: "wf_obs_seq obs"
      and kc1: "\<forall>a\<in>set kept. wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v a"
      and kc2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) kept"
      and kc4: "\<not> overlap kept Temporal.Future"
      and kc6: "\<forall>a\<in>set kept. sat_endpoints_ok_fut I obs a"
      and uwf: "\<forall>x\<in>set updates. wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v x \<and> sat_endpoints_ok_fut I obs x"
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
      and wf:    "wf_Sats Temporal.Future m proj I obs ooov\<alpha> ooov\<beta> v sats"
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
  have kept: "(\<forall>s\<in>set ?kept. wf_Sat Temporal.Future proj I obs' ooov\<alpha> ooov\<beta> v s)
       \<and> sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) ?kept
       \<and> \<not> overlap ?kept Temporal.Future
       \<and> (\<forall>s\<in>set ?kept. sat_endpoints_ok_fut I obs' s)"
    by (rule update_time_sats_kept_wf_fut_live[OF wfobs wf obs' notlit tslo tshi amax])
  have uwf: "\<forall>s\<in>set (?unparked @ ?updated). wf_Sat Temporal.Future proj I obs' ooov\<alpha> ooov\<beta> v s \<and> sat_endpoints_ok_fut I obs' s"
    by (rule update_time_sats_updates_wf_fut_live[OF wfobs wf obs' notlit tslo tshi amax pmax inv' dist'])
  have Sobs': "wf_obs_seq obs'" unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  have htp: "\<forall>s\<in>set ?new_active. \<exists>a\<in>set ?kept \<union> set (?unparked @ ?updated). highest_tp s = highest_tp a"
  proof (rule foldl_insert_active_inner_htp_achieved_fut[OF Sobs'])
    show "\<forall>a\<in>set ?kept. wf_Sat Temporal.Future proj I obs' ooov\<alpha> ooov\<beta> v a" using kept by blast
    show "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) ?kept" using kept by blast
    show "\<not> overlap ?kept Temporal.Future" using kept by blast
    show "\<forall>a\<in>set ?kept. sat_endpoints_ok_fut I obs' a" using kept by blast
    show "\<forall>x\<in>set (?unparked @ ?updated). wf_Sat Temporal.Future proj I obs' ooov\<alpha> ooov\<beta> v x \<and> sat_endpoints_ok_fut I obs' x" using uwf by blast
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

lemma wf_Sats_Future_update_sats_time:
  assumes wf:     "wf_Sats Temporal.Future m proj I obs ooov\<alpha> ooov\<beta> v sats"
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
  shows "wf_Sats Temporal.Future m proj I obs' ooov\<alpha> ooov\<beta> v (fst (update_sats_time Temporal.Future sats obs' I))"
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
  have kc1: "\<forall>s\<in>set ?kept. wf_Sat Temporal.Future proj I obs' ooov\<alpha> ooov\<beta> v s"
    and kc2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) ?kept"
    and kc4: "\<not> overlap ?kept Temporal.Future"
    and kc6: "\<forall>s\<in>set ?kept. sat_endpoints_ok_fut I obs' s"
    using update_time_sats_kept_wf_fut_live[OF wfobs wf obs' notlit tslo tshi seqmax] by blast+
  have uwf: "\<forall>s\<in>set (?unparked @ ?updated). wf_Sat Temporal.Future proj I obs' ooov\<alpha> ooov\<beta> v s \<and> sat_endpoints_ok_fut I obs' s"
    using update_time_sats_updates_wf_fut_live[OF wfobs wf obs' notlit tslo tshi seqmax pseqmax inv' dist'] by blast
  have src_sorted: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (active sats)"
    using wf by (simp add: wf_Sats_Future_def)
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
    using kc1 uwf by (auto simp: wf_Sat_Future_unfold)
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
  have a1: "\<forall>s\<in>set ?new_active. wf_Sat Temporal.Future proj I obs' ooov\<alpha> ooov\<beta> v s"
    and a2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) ?new_active"
    and a4: "\<not> overlap ?new_active Temporal.Future"
    and a6: "\<forall>s\<in>set ?new_active. sat_endpoints_ok_fut I obs' s"
    using fold_preserves_active_wf_fut[where ooov\<alpha> = ooov\<alpha>, OF Sobs' kc1 kc2 kc4 kc6 uwf nopart coverH] by blast+
  from wf[unfolded wf_Sats_Future_def] have C5in: "\<forall>i j. (v, i, j) \<in> SEQ_fut proj ooov\<alpha> {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j} \<longrightarrow>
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
    using wf by (simp add: wf_Sats_Future_def)
  have ku_live: "\<forall>s\<in>set ?kept \<union> set ?updated. \<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> ooov\<alpha>"
  proof
    fix s assume "s \<in> set ?kept \<union> set ?updated"
    then obtain a where a: "a \<in> set (active sats)"
      and seqe: "s = (if new_output_fut a (qual_band_fut I obs' (lowest_tp a) (Ranges.Range (seq a) (highest_tp a))) \<or> new_output_fut a (qual_band_fut I obs' (highest_tp a) (Ranges.Range (seq a) (highest_tp a)))
                     then fst (update_sat Temporal.Future a (qual_band_fut I obs' (lowest_tp a) (Ranges.Range (seq a) (highest_tp a))) (qual_band_fut I obs' (highest_tp a) (Ranges.Range (seq a) (highest_tp a)))) else a)"
      using split_active_set_fut[of "active sats" "[]" "[]" "[]" obs' I] by auto
    have aho: "highest_out a \<le> highest_tp a" using a wf by (auto simp: wf_Sats_Future_def wf_Sat_Future_def wf_Sat_pre_def)
    have "highest_tp s = highest_tp a \<and> highest_out a \<le> highest_out s"
      using seqe aho by (auto simp: update_sat_def Let_def split: if_splits prod.split Ranges.split)
    thus "\<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> ooov\<alpha>" using a act_live by force
  qed
  have unp_live: "\<forall>s\<in>set ?unparked. \<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> ooov\<alpha>"
  proof
    fix s assume sin: "s \<in> set ?unparked"
    have wfs: "wf_Sat Temporal.Future proj I obs' ooov\<alpha> ooov\<beta> v s" using uwf sin by auto
    have pt: "lowest_tp s = highest_tp s" using unp_pts sin by auto
    have reach: "{lowest_out s..highest_out s} = {q. \<exists>j. (v,q,j) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s \<and> tp_qualifies I obs' q j}"
      using wfs by (simp add: wf_Sat_Future_def)
    have lohi: "lowest_out s \<le> highest_out s" using wfs by (simp add: wf_Sat_Future_def wf_Sat_pre_def)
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
    by (simp only: wf_Sats_Future_def Sats.sel)
       (intro conjI; (rule a1 | rule a2 | rule p3 | rule a4 | rule a6 | rule p7 | rule p8 | rule C5 | rule a9 | rule C10 | rule C11))
qed

lemma anti_pseq_fn_seq_idem_live_fut:
  assumes run: "\<forall>k\<in>{sequence sv ..< beta_tp sv}. (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>"
      and bm:  "sequence sv \<le> beta_tp sv"
      and sm:  "sequence sv = 0 \<or> (proj v, sequence sv - 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>"
      and rinv: "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> (m \<le> k \<or> \<not> (\<exists>j. (proj v, j) \<in> ooov\<alpha> \<and> k < j \<and> j < m))}"
      and manchor: "m \<le> beta_tp sv"
  shows "anti_pseq_fn_seq_fut wm_\<alpha> sv pseq = sv"
proof (cases "wm_\<alpha> < beta_tp sv")
  case True
  have "sequence sv = beta_tp sv"
  proof (rule ccontr)
    assume "sequence sv \<noteq> beta_tp sv"
    hence lt: "sequence sv < beta_tp sv" using bm by simp
    have "beta_tp sv - 1 \<in> {sequence sv ..< beta_tp sv}" using lt by auto
    hence "(proj v, beta_tp sv - 1) \<in> absent_below wm_\<alpha> ooov\<alpha>" using run by blast
    hence "beta_tp sv - 1 < wm_\<alpha>" by (simp add: absent_below_def)
    hence "beta_tp sv \<le> wm_\<alpha>" using lt by linarith
    thus False using True by simp
  qed
  thus ?thesis using True by (cases sv) (simp add: anti_pseq_fn_seq_fut_def)
next
  case gd: False
  hence ble: "beta_tp sv \<le> wm_\<alpha>" by simp
  let ?gas = "get_anti_sequence Temporal.Future pseq (beta_tp sv) (wm_\<alpha> - 1)"
  have sf: "\<not> Suc (wm_\<alpha> - 1) < beta_tp sv" using ble by (cases wm_\<alpha>) auto
  have gle: "?gas \<le> sequence sv"
  proof (rule get_anti_sequence_Future_complete[OF sf])
    fix k assume a: "sequence sv \<le> k" and b: "k < beta_tp sv"
    have "(proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>" using run a b by auto
    hence "(proj v, k) \<notin> ooov\<alpha>" by (simp add: absent_below_def)
    thus "k \<notin> set pseq" using rinv by auto
  qed
  have gge: "sequence sv \<le> ?gas"
  proof (cases "sequence sv = 0")
    case True thus ?thesis by simp
  next
    case False
    hence pos: "0 < sequence sv" by simp
    have s1lt: "sequence sv - 1 < wm_\<alpha>" using ble bm pos by linarith
    have brk: "(proj v, sequence sv - 1) \<in> ooov\<alpha>" using sm pos s1lt by (auto simp: absent_below_def)
    have inps: "sequence sv - 1 \<in> set pseq"
    proof (cases "m \<le> sequence sv - 1")
      case True thus ?thesis using brk rinv by auto
    next
      case mgt: False
      have noj: "\<not> (\<exists>j. (proj v, j) \<in> ooov\<alpha> \<and> sequence sv - 1 < j \<and> j < m)"
      proof
        assume "\<exists>j. (proj v, j) \<in> ooov\<alpha> \<and> sequence sv - 1 < j \<and> j < m"
        then obtain j where ja: "(proj v, j) \<in> ooov\<alpha>" and j1: "sequence sv - 1 < j" and jm: "j < m" by blast
        have "j \<in> {sequence sv ..< beta_tp sv}" using j1 jm manchor pos by auto
        hence "(proj v, j) \<in> absent_below wm_\<alpha> ooov\<alpha>" using run by blast
        thus False using ja by (simp add: absent_below_def)
      qed
      show ?thesis using brk noj rinv by auto
    qed
    have s1lb: "sequence sv - 1 < beta_tp sv" using pos bm by linarith
    have belowne: "sequence sv - 1 \<in> set (filter (\<lambda>g. g < beta_tp sv) pseq)" using inps s1lb by simp
    have finb: "finite (set (filter (\<lambda>g. g < beta_tp sv) pseq))" by simp
    have maxge: "sequence sv - 1 \<le> Max (set (filter (\<lambda>g. g < beta_tp sv) pseq))"
      by (rule Max_ge[OF finb belowne])
    have gasval: "?gas = Max (set (filter (\<lambda>g. g < beta_tp sv) pseq)) + 1"
      using sf belowne by (auto simp: get_anti_sequence_def Let_def filter_empty_conv)
    show ?thesis using maxge pos unfolding gasval by linarith
  qed
  have "?gas = sequence sv" using gle gge by simp
  thus ?thesis using gd by (cases sv) (simp add: anti_pseq_fn_seq_fut_def)
qed

lemma anti_pseq_fn_sat_idem_reach_fut:
  assumes run: "\<forall>k\<in>{seq s ..< lowest_tp s}. (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>"
      and bm:  "seq s \<le> lowest_tp s"
      and sm:  "seq s = 0 \<or> (proj v, seq s - 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>"
      and rinv: "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> (m \<le> k \<or> \<not> (\<exists>j. (proj v, j) \<in> ooov\<alpha> \<and> k < j \<and> j < m))}"
  shows "anti_pseq_fn_sat_fut m wm_\<alpha> s pseq = s"
proof (cases "lowest_tp s < m \<or> wm_\<alpha> < lowest_tp s")
  case True
  thus ?thesis by (cases s) (simp add: anti_pseq_fn_sat_fut_def)
next
  case gd: False
  hence manchor: "m \<le> lowest_tp s" and ble: "lowest_tp s \<le> wm_\<alpha>" by auto
  let ?gas = "get_anti_sequence Temporal.Future pseq (lowest_tp s) (wm_\<alpha> - 1)"
  have sf: "\<not> Suc (wm_\<alpha> - 1) < lowest_tp s" using ble by (cases wm_\<alpha>) auto
  have gle: "?gas \<le> seq s"
  proof (rule get_anti_sequence_Future_complete[OF sf])
    fix k assume a: "seq s \<le> k" and b: "k < lowest_tp s"
    have "(proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>" using run a b by auto
    hence "(proj v, k) \<notin> ooov\<alpha>" by (simp add: absent_below_def)
    thus "k \<notin> set pseq" using rinv by auto
  qed
  have gge: "seq s \<le> ?gas"
  proof (cases "seq s = 0")
    case True thus ?thesis by simp
  next
    case False
    hence pos: "0 < seq s" by simp
    have s1lt: "seq s - 1 < wm_\<alpha>" using ble bm pos by linarith
    have brk: "(proj v, seq s - 1) \<in> ooov\<alpha>" using sm pos s1lt by (auto simp: absent_below_def)
    have inps: "seq s - 1 \<in> set pseq"
    proof (cases "m \<le> seq s - 1")
      case True thus ?thesis using brk rinv by auto
    next
      case mgt: False
      have noj: "\<not> (\<exists>j. (proj v, j) \<in> ooov\<alpha> \<and> seq s - 1 < j \<and> j < m)"
      proof
        assume "\<exists>j. (proj v, j) \<in> ooov\<alpha> \<and> seq s - 1 < j \<and> j < m"
        then obtain j where ja: "(proj v, j) \<in> ooov\<alpha>" and j1: "seq s - 1 < j" and jm: "j < m" by blast
        have "j \<in> {seq s ..< lowest_tp s}" using j1 jm manchor pos by auto
        hence "(proj v, j) \<in> absent_below wm_\<alpha> ooov\<alpha>" using run by blast
        thus False using ja by (simp add: absent_below_def)
      qed
      show ?thesis using brk noj rinv by auto
    qed
    have s1lb: "seq s - 1 < lowest_tp s" using pos bm by linarith
    have belowne: "seq s - 1 \<in> set (filter (\<lambda>g. g < lowest_tp s) pseq)" using inps s1lb by simp
    have finb: "finite (set (filter (\<lambda>g. g < lowest_tp s) pseq))" by simp
    have maxge: "seq s - 1 \<le> Max (set (filter (\<lambda>g. g < lowest_tp s) pseq))"
      by (rule Max_ge[OF finb belowne])
    have gasval: "?gas = Max (set (filter (\<lambda>g. g < lowest_tp s) pseq)) + 1"
      using sf belowne by (auto simp: get_anti_sequence_def Let_def filter_empty_conv)
    show ?thesis using maxge pos unfolding gasval by linarith
  qed
  have "?gas = seq s" using gle gge by simp
  thus ?thesis using gd by (cases s) (simp add: anti_pseq_fn_sat_fut_def)
qed

lemma update_sat_no_fire_Range_fut:
  assumes p:  "\<not> new_output_fut sat (Ranges.Range pa pb)"
      and c:  "\<not> new_output_fut sat (Ranges.Range ca cb)"
      and g1: "seq sat \<le> lowest_out sat"
      and g3: "highest_out sat \<le> highest_tp sat"
      and pr: "seq sat \<le> pa" "pa \<le> pb" "pb \<le> highest_tp sat"
      and cr: "seq sat \<le> ca" "ca \<le> cb" "cb \<le> highest_tp sat"
  shows "fst (update_sat Temporal.Future sat (Ranges.Range pa pb) (Ranges.Range ca cb)) = sat"
proof -
  have ovp: "overlapping (Ranges.Range pa pb) (Ranges.Range (seq sat) (highest_tp sat)) = Ranges.Range pa pb"
    using pr by (auto simp: overlapping_def is_empty_def Min_atLeastAtMost_nat Max_atLeastAtMost_nat)
  have ovc: "overlapping (Ranges.Range ca cb) (Ranges.Range (seq sat) (highest_tp sat)) = Ranges.Range ca cb"
    using cr by (auto simp: overlapping_def is_empty_def Min_atLeastAtMost_nat Max_atLeastAtMost_nat)
  have plo: "lowest_out sat \<le> pa" using p ovp by (auto simp: new_output_fut_def)
  have chi: "cb \<le> highest_out sat" using c ovc by (auto simp: new_output_fut_def)
  show ?thesis using plo chi g1 g3 pr cr by (cases sat) (simp add: update_sat_def Let_def min_def max_def)
qed

lemma update_time_parked_wf_pre_fut:
  assumes psort: "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) ps"
      and pready: "\<forall>s\<in>set ps. sequence s \<le> beta_tp s \<and> (\<forall>k\<in>{sequence s ..< beta_tp s}. (proj v, k) \<in> ooov\<alpha>')"
      and pbeta:  "\<forall>s\<in>set ps. (v, beta_tp s) \<in> ooov\<beta>"
  shows "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) (fst (split_on_opt_time_passive Temporal.Future ps [] [] [] obs I))
       \<and> (\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Future ps [] [] [] obs I)). \<forall>k\<in>{sequence s ..< beta_tp s}. (proj v, k) \<in> ooov\<alpha>')
       \<and> (\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Future ps [] [] [] obs I)). (v, beta_tp s) \<in> ooov\<beta>)"
proof -
  have C3: "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) (fst (split_on_opt_time_passive Temporal.Future ps [] [] [] obs I))"
    by (rule sorted_parked_still_fut[OF psort])
  have C7: "\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Future ps [] [] [] obs I)). \<forall>k\<in>{sequence s ..< beta_tp s}. (proj v, k) \<in> ooov\<alpha>'"
    by (rule split_passive_old_run_fut) (simp_all add: pready)
  have C8: "\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Future ps [] [] [] obs I)). (v, beta_tp s) \<in> ooov\<beta>"
    by (rule split_passive_old_beta\<beta>_fut) (simp_all add: pbeta)
  show ?thesis using C3 C7 C8 by blast
qed

lemma neg_reanti_idem_live_opseq_fut:
  assumes wf:  "wf_Sats Temporal.Future m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v sats"
      and amax: "active_seq_maximal_fut proj (absent_below wm_\<alpha> ooov\<alpha>) v sats"
      and pmax: "parked_seq_maximal_fut proj (absent_below wm_\<alpha> ooov\<alpha>) v sats"
      and rinv: "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> (m \<le> k \<or> \<not> (\<exists>j. (proj v, j) \<in> ooov\<alpha> \<and> k < j \<and> j < m))}"
  shows "Sats (map (\<lambda>s. anti_pseq_fn_sat_fut m wm_\<alpha> s pseq) (active sats))
              (map (\<lambda>sv. anti_pseq_fn_seq_fut wm_\<alpha> sv pseq) (parked sats)) = sats"
proof -
  have inv: "set pseq \<subseteq> {k. (proj v, k) \<in> ooov\<alpha>}" using rinv by auto
  have A: "map (\<lambda>s. anti_pseq_fn_sat_fut m wm_\<alpha> s pseq) (active sats) = active sats"
  proof (rule map_idI)
    fix s assume s: "s \<in> set (active sats)"
    have wfs: "wf_Sat Temporal.Future proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v s" using wf s unfolding wf_Sats_Future_def by blast
    have pre: "wf_Sat_pre Temporal.Future proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v s" using wfs by (rule wf_Sat_Future_imp_pre)
    have run: "\<forall>k\<in>{seq s ..< lowest_tp s}. (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>" using pre by (simp add: wf_Sat_pre_def)
    have bm: "seq s \<le> lowest_tp s" using pre by (auto simp: wf_Sat_pre_def)
    have smx: "seq s = 0 \<or> (proj v, seq s - 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>" using amax s unfolding active_seq_maximal_fut_def by blast
    show "anti_pseq_fn_sat_fut m wm_\<alpha> s pseq = s" by (rule anti_pseq_fn_sat_idem_reach_fut[where proj=proj and v=v, OF run bm smx rinv])
  qed
  have P: "map (\<lambda>sv. anti_pseq_fn_seq_fut wm_\<alpha> sv pseq) (parked sats) = parked sats"
  proof (rule map_idI)
    fix sv assume sv: "sv \<in> set (parked sats)"
    have run: "\<forall>k\<in>{sequence sv ..< beta_tp sv}. (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>" using wf sv unfolding wf_Sats_Future_def by blast
    have bm: "sequence sv \<le> beta_tp sv" using pmax sv unfolding parked_seq_maximal_fut_def by blast
    have sm: "sequence sv = 0 \<or> (proj v, sequence sv - 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>" using pmax sv unfolding parked_seq_maximal_fut_def by blast
    have manchor: "m \<le> beta_tp sv" using wf sv unfolding wf_Sats_Future_def by blast
    show "anti_pseq_fn_seq_fut wm_\<alpha> sv pseq = sv" by (rule anti_pseq_fn_seq_idem_live_fut[where proj=proj and v=v, OF run bm sm rinv manchor])
  qed
  show ?thesis using A P by (cases sats) simp
qed



lemma update_time_out_gc_fut:
  assumes wf:     "wf_Sats Temporal.Future m proj I obs ooov\<alpha> ooov\<beta> v sats"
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
  have afr: "\<forall>s\<in>set (active sats). m \<le> highest_tp s" using wf by (simp add: wf_Sats_Future_def)
  have pfr: "\<forall>s\<in>set (parked sats). m \<le> beta_tp s" using wf by (simp add: wf_Sats_Future_def)
  have wf': "wf_Sats Temporal.Future m proj I obs' ooov\<alpha> ooov\<beta> v (fst (update_sats_time Temporal.Future sats obs' I))"
    by (rule wf_Sats_Future_update_sats_time[OF wf obs' wfobs notlit tslo tshi amax pmax inv' dist' afr pfr])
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
  have kc: "\<forall>a\<in>set kept. wf_Sat Temporal.Future proj I obs' ooov\<alpha> ooov\<beta> v a"
   and kc2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) kept"
   and kc4: "\<not> overlap kept Temporal.Future"
   and kc6: "\<forall>a\<in>set kept. sat_endpoints_ok_fut I obs' a"
    using update_time_sats_kept_wf_fut_live[OF wfobs wf obs' notlit tslo tshi amax] sa by auto
  have uwf: "\<forall>x\<in>set (unp @ upd). wf_Sat Temporal.Future proj I obs' ooov\<alpha> ooov\<beta> v x \<and> sat_endpoints_ok_fut I obs' x"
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
    hence "wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v s" using wf by (simp add: wf_Sats_Future_def)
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
            have wfs0: "wf_Sat Temporal.Future proj I obs' ooov\<alpha> ooov\<beta> v s0" using s0 uwf by simp
            have reg0: "{lowest_out s0..highest_out s0} =
                {i. \<exists>j'. (v, i, j') \<in> SEQ_fut proj ooov\<alpha> ooov\<beta> \<and> lowest_tp s0 \<le> j' \<and> j' \<le> highest_tp s0 \<and> tp_qualifies I obs' i j'}"
              using wfs0 by (simp add: wf_Sat_Future_def)
            from mms0 reg0 obtain j0 where j0seq: "(v, mm, j0) \<in> SEQ_fut proj ooov\<alpha> ooov\<beta>"
              and j0lo: "lowest_tp s0 \<le> j0" and j0hi: "j0 \<le> highest_tp s0" and j0q': "tp_qualifies I obs' mm j0" by auto
            have j0q: "tp_qualifies I obs mm j0"
            proof (cases "j0 = mm \<and> mem 0 I")
              case True thus ?thesis unfolding tp_qualifies_def by blast
            next
              case nd0: False
              show ?thesis
              proof -
              have mmex: "snd (approximate_ts mm obs) = enat (fst (approximate_ts mm obs))" using exJ[OF mmm] .
              have mmeq: "approximate_ts mm obs' = approximate_ts mm obs"
                unfolding obs' by (rule approximate_ts_insert_exact[OF wfobs notlit tslo tshi mmex])
              have q2: "snd (approximate_ts j0 obs') \<le> enat (fst (approximate_ts mm obs)) + right I"
                using j0q' nd0 mmeq by (auto simp: tp_qualifies_def)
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
              have wfa: "wf_Sat Temporal.Future proj I obs ooov\<alpha> ooov\<beta> v a" using a wf by (simp add: wf_Sats_Future_def)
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

section \<open>PART IV: the range specification layer\<close>

text \<open>The set-gated abstract sets and the invariants the range operators are built against.\<close>

section \<open>Absence gated by a completed SET\<close>

text \<open>The range twin of \<^const>\<open>absent_below\<close>.  The prefix predicate reads
  \<open>k < wmi\<close>; here the licence to call a time-point alpha-false is membership in the
  child's completed set, which is the \<^const>\<open>AntiJoin\<close> pattern applied pointwise
  inside a window.\<close>

definition absent :: "nat set \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set" where
  "absent D A = {(a, k). k \<in> D \<and> (a, k) \<notin> A}"

lemma absent_iff [simp]: "((a, k) \<in> absent D A) \<longleftrightarrow> (k \<in> D \<and> (a, k) \<notin> A)"
  unfolding absent_def by simp

text \<open>The prefix notion is the prefix instance, so nothing is lost by working with the set.\<close>

lemma absent_below_eq_absent: "absent_below wmi A = absent {..< wmi} A"
  unfolding absent_below_def absent_def by simp

lemma absent_mono_D: "D \<subseteq> D' \<Longrightarrow> absent D A \<subseteq> absent D' A"
  unfolding absent_def by blast


text \<open>\<^bold>\<open>The absent set does not shrink when an alpha verdict arrives.\<close>  A verdict may
  only land at a time-point its own channel has NOT declared complete
  (\<^const>\<open>valid_inputs\<close>), so the tuples \<^const>\<open>absent\<close> reads are exactly the
  ones the arriving verdict cannot touch.  This is what makes the set-gated absence MONOTONE
  along a run even though absence is an antitone notion, and it is the reason the range wire's
  freshness obligation is load-bearing rather than bookkeeping.

  \<^bold>\<open>Both hypotheses are needed, and the first is not decoration.\<close>  Freshness alone
  gives only the left-to-right inclusion: without \<open>A \<subseteq> A'\<close> a tuple could leave
  the verdict set at a settled time-point and re-open it.  Verdict sets only grow along a run, so
  the hypothesis is free where it is used, but it is a real side condition and stating the lemma
  without it makes it FALSE.\<close>

lemma absent_stable_fresh:
  assumes sub:   "A \<subseteq> A'"
      and fresh: "\<And>a k. (a, k) \<in> A' - A \<Longrightarrow> k \<notin> D"
  shows "absent D A = absent D A'"
  using sub fresh unfolding absent_def by blast



section \<open>The set-gated abstract sets\<close>

definition RNEGSINCE ::
  "Interval.\<I> \<Rightarrow> obs_seq \<Rightarrow> (2 \<Rightarrow> nat list) \<Rightarrow> nat set \<Rightarrow>
   ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set" where
  "RNEGSINCE I obs attrs D A B =
    {(v, i).
      \<exists>j \<le> i. (v, j) \<in> B \<and>
      (\<forall>k \<in> {j + 1 ..< i + 1}. k \<in> D \<and> (perm_tuple (attrs 2) (attrs 1) v, k) \<notin> A) \<and>
      tp_qualifies I obs j i}"

definition RNEGUNTIL ::
  "Interval.\<I> \<Rightarrow> obs_seq \<Rightarrow> (2 \<Rightarrow> nat list) \<Rightarrow> nat set \<Rightarrow>
   ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set" where
  "RNEGUNTIL I obs attrs D A B =
    {(v, i).
      \<exists>j \<ge> i. (v, j) \<in> B \<and>
      (\<forall>k \<in> {i ..< j}. k \<in> D \<and> (perm_tuple (attrs 2) (attrs 1) v, k) \<notin> A) \<and>
      tp_qualifies I obs i j}"

text \<open>\<^bold>\<open>The reduction that makes an implementation conceivable at all.\<close>  A negated
  operator is the POSITIVE operator run on the absent set: the window test of
  \<^const>\<open>SINCE\<close> is membership in its alpha argument, and the window test of
  \<^const>\<open>RNEGSINCE\<close> is membership in \<^const>\<open>absent\<close>.  So every fact the
  positive development proves about \<^const>\<open>SINCE\<close> as a function of its alpha argument
  transfers, and the whole difficulty of the negated operators is concentrated in ONE place:
  representing \<^const>\<open>absent\<close>, which is infinite in the tuple dimension and therefore
  cannot be fed to \<^const>\<open>since_op\<close> as a stream of verdicts.  That is what the prefix
  anti-sequence machinery (\<open>get_anti_sequence\<close>, Temporal.thy) exists to avoid, by
  storing maximal RUNS of absent time-points instead of the points themselves.\<close>

lemma RNEGSINCE_eq_SINCE: "RNEGSINCE I obs attrs D A B = SINCE I obs attrs (absent D A) B"
  unfolding RNEGSINCE_def SINCE_def absent_def by simp

lemma RNEGUNTIL_eq_UNTIL: "RNEGUNTIL I obs attrs D A B = UNTIL I obs attrs (absent D A) B"
  unfolding RNEGUNTIL_def UNTIL_def absent_def by simp

text \<open>And the prefix abstract sets are the prefix instances, which is the sense in which the
  range specification REFINES rather than replaces the prefix one.\<close>

lemma NEGSINCE_eq_RNEGSINCE: "NEGSINCE I obs attrs \<alpha>f A B = RNEGSINCE I obs attrs {..< \<alpha>f} A B"
  unfolding NEGSINCE_def RNEGSINCE_def by simp

lemma NEGUNTIL_eq_RNEGUNTIL: "NEGUNTIL I obs attrs \<alpha>f A B = RNEGUNTIL I obs attrs {..< \<alpha>f} A B"
  unfolding NEGUNTIL_def RNEGUNTIL_def by simp

lemma RNEGSINCE_mono_D: "D \<subseteq> D' \<Longrightarrow> RNEGSINCE I obs attrs D A B \<subseteq> RNEGSINCE I obs attrs D' A B"
  unfolding RNEGSINCE_def by blast

lemma RNEGUNTIL_mono_D: "D \<subseteq> D' \<Longrightarrow> RNEGUNTIL I obs attrs D A B \<subseteq> RNEGUNTIL I obs attrs D' A B"
  unfolding RNEGUNTIL_def by blast

lemma RNEGSINCE_mono_B: "B \<subseteq> B' \<Longrightarrow> RNEGSINCE I obs attrs D A B \<subseteq> RNEGSINCE I obs attrs D A B'"
  unfolding RNEGSINCE_def by blast

lemma RNEGUNTIL_mono_B: "B \<subseteq> B' \<Longrightarrow> RNEGUNTIL I obs attrs D A B \<subseteq> RNEGUNTIL I obs attrs D A B'"
  unfolding RNEGUNTIL_def by blast



text \<open>\<^bold>\<open>An alpha verdict at an UNDECIDED point leaves the verdict set alone, in BOTH modes.\<close>
  The Past pair sits in NegSince only because that is the round it was written in; the argument
  never mentions the mode, so both belong here beside the monotonicity lemmas.  The content is
  \<open>absent_stable_fresh\<close> pushed through the structural reduction: a verdict arriving at a
  point the completed set does not contain cannot change an absence set indexed by that completed
  set, whichever direction the window runs.

  Note which side condition this needs.  The prefix Future analogue
  (\<open>NEGUNTIL_insert_\<alpha>_frontier\<close>) asks for a point at or above a WATERMARK; this asks
  only that the point be undecided, which is exactly what \<^const>\<open>valid_inputs\<close> already
  guarantees.  That weakening is the same one the Past round found, and it is a property of the
  carrier rather than of the mode, which is the cleanest evidence yet that the settled-set design
  pays off identically in both directions.\<close>

lemma RNEGSINCE_alpha_fresh_eq:
  assumes nc: "i \<notin> D"
  shows "RNEGSINCE I obs attrs D (insert (a, i) A) B = RNEGSINCE I obs attrs D A B"
proof -
  have "absent D (insert (a, i) A) = absent D A"
  proof (rule absent_stable_fresh[symmetric])
    show "A \<subseteq> insert (a, i) A" by blast
    show "\<And>b k. (b, k) \<in> insert (a, i) A - A \<Longrightarrow> k \<notin> D" using nc by blast
  qed
  thus ?thesis unfolding RNEGSINCE_eq_SINCE by simp
qed

lemma RNEGSINCE_alpha_fresh_delta:
  assumes nc: "i \<notin> D"
  shows "RNEGSINCE I obs attrs D (insert (a, i) A) B - RNEGSINCE I obs attrs D A B = {}"
  unfolding RNEGSINCE_alpha_fresh_eq[OF nc] by simp

lemma RNEGUNTIL_alpha_fresh_eq:
  assumes nc: "i \<notin> D"
  shows "RNEGUNTIL I obs attrs D (insert (a, i) A) B = RNEGUNTIL I obs attrs D A B"
proof -
  have "absent D (insert (a, i) A) = absent D A"
  proof (rule absent_stable_fresh[symmetric])
    show "A \<subseteq> insert (a, i) A" by blast
    show "\<And>b k. (b, k) \<in> insert (a, i) A - A \<Longrightarrow> k \<notin> D" using nc by blast
  qed
  thus ?thesis unfolding RNEGUNTIL_eq_UNTIL by simp
qed

lemma RNEGUNTIL_alpha_fresh_delta:
  assumes nc: "i \<notin> D"
  shows "RNEGUNTIL I obs attrs D (insert (a, i) A) B - RNEGUNTIL I obs attrs D A B = {}"
  unfolding RNEGUNTIL_alpha_fresh_eq[OF nc] by simp


section \<open>Why the hull-floor instantiation does not serve\<close>

text \<open>The prefix floor of a completed set is contained in it, so a hull-floor operator is
  SOUND against the range specification.\<close>

lemma lessThan_hull_subset_set_of: "{..< hull_of t} \<subseteq> set_of t"
proof
  fix x assume "x \<in> {..< hull_of t}"
  hence "x < hull_of t" by simp
  hence "covered t x" by (rule covered_hull)
  thus "x \<in> set_of t" unfolding covered_def .
qed

lemma NEGSINCE_hull_subset_RNEGSINCE:
  "NEGSINCE I obs attrs (hull_of t) A B \<subseteq> RNEGSINCE I obs attrs (set_of t) A B"
  unfolding NEGSINCE_eq_RNEGSINCE by (rule RNEGSINCE_mono_D[OF lessThan_hull_subset_set_of])

lemma NEGUNTIL_hull_subset_RNEGUNTIL:
  "NEGUNTIL I obs attrs (hull_of t) A B \<subseteq> RNEGUNTIL I obs attrs (set_of t) A B"
  unfolding NEGUNTIL_eq_RNEGUNTIL by (rule RNEGUNTIL_mono_D[OF lessThan_hull_subset_set_of])

text \<open>\<^bold>\<open>But it is not COMPLETE, and the step obligation asks for equality.\<close>  One hole in
  the completed set is enough.  Take the alpha channel to have decided time-point 1 and not
  time-point 0 -- a perfectly legal range state, and the one the whole set-valued redesign
  exists to exploit -- so its prefix floor is 0.  A beta verdict at time-point 0 then makes the
  window \<open>{1}\<close> fully alpha-settled and alpha-false, so the specification records a
  verdict at time-point 1, while the frontier-gated set records nothing at all: its window test
  asks for \<open>1 < 0\<close>.

  The timestamp side condition is the only hypothesis, and it is satisfiable -- it holds for
  every observation sequence once the interval is \<open>[0, \<infinity>)\<close>.  The point of the
  lemma is the window gate, not the interval gate.\<close>

lemma NEGSINCE_hull_ne_RNEGSINCE:
  assumes q: "tp_qualifies I obs 0 (Suc 0)"
      and t: "set_of t = {Suc 0}"
  shows "NEGSINCE I obs attrs (hull_of t) {} {(v, 0)}
       \<noteq> RNEGSINCE I obs attrs (set_of t) {} {(v, 0)}"
proof -
  have h0: "hull_of t = 0"
  proof (rule ccontr)
    assume "hull_of t \<noteq> 0"
    hence "0 < hull_of t" by simp
    hence "covered t 0" by (rule covered_hull)
    hence "(0 :: nat) \<in> set_of t" unfolding covered_def .
    thus False using t by simp
  qed
  have body: "(0 :: nat) \<le> Suc 0 \<and> (v, 0 :: nat) \<in> {(v, 0 :: nat)} \<and>
      (\<forall>k \<in> {0 + 1 ..< Suc 0 + 1}.
          k \<in> {Suc 0} \<and> (perm_tuple (attrs 2) (attrs 1) v, k) \<notin> {}) \<and>
      tp_qualifies I obs 0 (Suc 0)"
    using q by auto
  have inR: "(v, Suc 0) \<in> RNEGSINCE I obs attrs (set_of t) {} {(v, 0)}"
    unfolding t RNEGSINCE_def mem_Collect_eq prod.case using body by blast
  have notN: "(v, Suc 0) \<notin> NEGSINCE I obs attrs (hull_of t) {} {(v, 0)}"
    unfolding h0 NEGSINCE_def by auto
  show ?thesis using inR notN by blast
qed


section \<open>The spec bridges\<close>

text \<open>The range twin of \<open>oooverdicts_NegSince_qualifies\<close>, proved exactly like
  \<open>oooverdicts_Since_qualifies\<close> (Since).  Two of the three conversions are shared:
  \<open>tp_qualifies_window\<close> (PrevNext) turns the
  \<^const>\<open>lower\<close>/\<^const>\<open>upper\<close> window test into
  \<^const>\<open>tp_qualifies\<close>, and \<open>perm_tuple_restrict\<close> reads a beta-shaped tuple
  back at alpha arity.

  The third is new and runs the OTHER way.  For \<^const>\<open>Since\<close> the window conjunct is
  a POSITIVE membership, so the forward direction is immediate and the backward direction needs
  \<open>ooomon_cong\<close> to move from an arbitrary witness valuation to the one at hand.  Here the
  conjunct is a NON-membership, so the two directions swap: it is the FORWARD direction that
  needs \<open>ooomon_cong\<close> (a tuple in the child's verdict set would have to come from some
  valuation, and congruence turns that valuation into this one, contradicting
  \<open>\<not> ooomon\<close>), and the backward direction is immediate.  The completed-set conjunct
  passes through untouched in both directions, being a statement about time-points only.\<close>

lemma oooverdicts_NegSince_qualifies:
  assumes refl: "obs_reflects \<pi> obs"
      and fv: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>"
  shows "oooverdicts \<pi> (NegSince \<alpha> I \<beta>)
       = (\<lambda>(v, i). (perm_tuple (fv_tra \<beta>) (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) v, i)) `
         {(v, i). \<exists>j\<le>i. (v, j) \<in> oooverdicts \<pi> \<beta>
            \<and> (\<forall>k\<in>{j+1..<i+1}. k \<in> compl_set \<pi> \<alpha>
                 \<and> (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<notin> oooverdicts \<pi> \<alpha>)
            \<and> tp_qualifies I obs j i}"
proof -
  have setsu: "set (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) = set (fv_tra \<beta>)"
    using fv by (auto simp: sane_union_def)
  have set\<alpha>\<beta>: "set (fv_tra \<alpha>) \<subseteq> set (fv_tra \<beta>)" using fv by simp
  have subsu: "set (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) \<subseteq> set (fv_tra \<beta>)" using setsu by simp
  have fvN: "fv_tra (NegSince \<alpha> I \<beta>) = sane_union (fv_tra \<alpha>) (fv_tra \<beta>)" by (simp add: fv_tra_def)
  show ?thesis
  proof (intro equalityI subsetI)
    fix x assume "x \<in> oooverdicts \<pi> (NegSince \<alpha> I \<beta>)"
    then obtain w i where xeq: "x = (map (the \<circ> w) (fv_tra (NegSince \<alpha> I \<beta>)), i)"
      and ooomon: "ooomon \<pi> w i (NegSince \<alpha> I \<beta>)" and dm: "FV_tra (NegSince \<alpha> I \<beta>) \<subseteq> dom w"
      unfolding oooverdicts_def by blast
    have dm\<beta>: "FV_tra \<beta> \<subseteq> dom w" and dm\<alpha>: "FV_tra \<alpha> \<subseteq> dom w" using dm fv by auto
    from ooomon obtain j where ji: "j \<le> i"
      and win: "(i = j \<and> mem 0 I) \<or>
        (\<forall>t t'. lower \<pi> i \<le> t \<longrightarrow> enat t \<le> upper \<pi> i \<longrightarrow>
                 lower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> j \<longrightarrow> mem (t - t') I)"
      and mon\<beta>: "ooomon \<pi> w j \<beta>"
      and chain: "\<forall>k \<in> {j <.. i}. k \<in> compl_set \<pi> \<alpha> \<and> \<not> ooomon \<pi> w k \<alpha>" by auto
    define v where "v = map (the \<circ> w) (fv_tra \<beta>)"
    have v\<beta>: "(v, j) \<in> oooverdicts \<pi> \<beta>" unfolding oooverdicts_def v_def using mon\<beta> dm\<beta> by blast
    have permv: "perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v = map (the \<circ> w) (fv_tra \<alpha>)"
      unfolding v_def by (rule perm_tuple_restrict[OF set\<alpha>\<beta>])
    have chain': "\<forall>k\<in>{j+1..<i+1}. k \<in> compl_set \<pi> \<alpha>
                    \<and> (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<notin> oooverdicts \<pi> \<alpha>"
    proof (intro ballI)
      fix k assume "k \<in> {j+1..<i+1}"
      hence kwin: "k \<in> {j <.. i}" by auto
      have kc: "k \<in> compl_set \<pi> \<alpha>" and nmon: "\<not> ooomon \<pi> w k \<alpha>" using chain kwin by auto
      have notin: "(perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<notin> oooverdicts \<pi> \<alpha>"
      proof
        assume "(perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<in> oooverdicts \<pi> \<alpha>"
        from this[unfolded permv] obtain wk
          where tup: "map (the \<circ> wk) (fv_tra \<alpha>) = map (the \<circ> w) (fv_tra \<alpha>)"
            and monk: "ooomon \<pi> wk k \<alpha>" and dmk: "FV_tra \<alpha> \<subseteq> dom wk"
          unfolding oooverdicts_def by force
        have agree: "\<forall>y \<in> FV_tra \<alpha>. wk y = w y"
        proof
          fix y assume yin: "y \<in> FV_tra \<alpha>"
          hence ymem: "y \<in> set (fv_tra \<alpha>)" by simp
          have "the (wk y) = the (w y)" using tup ymem by auto
          moreover obtain a where "wk y = Some a" using dmk yin by blast
          moreover obtain b where "w y = Some b" using dm\<alpha> yin by blast
          ultimately show "wk y = w y" by simp
        qed
        have "ooomon \<pi> w k \<alpha>" using monk ooomon_cong[OF agree] by blast
        thus False using nmon by blast
      qed
      show "k \<in> compl_set \<pi> \<alpha>
              \<and> (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<notin> oooverdicts \<pi> \<alpha>"
        using kc notin by blast
    qed
    have q: "tp_qualifies I obs j i" using tp_qualifies_window[OF refl] win by blast
    have permu: "perm_tuple (fv_tra \<beta>) (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) v
               = map (the \<circ> w) (fv_tra (NegSince \<alpha> I \<beta>))"
      unfolding v_def fvN by (rule perm_tuple_restrict[OF subsu])
    show "x \<in> (\<lambda>(v, i). (perm_tuple (fv_tra \<beta>) (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) v, i)) `
         {(v, i). \<exists>j\<le>i. (v, j) \<in> oooverdicts \<pi> \<beta>
            \<and> (\<forall>k\<in>{j+1..<i+1}. k \<in> compl_set \<pi> \<alpha>
                 \<and> (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<notin> oooverdicts \<pi> \<alpha>)
            \<and> tp_qualifies I obs j i}"
      unfolding xeq using ji v\<beta> chain' q permu by (auto intro!: image_eqI[of _ _ "(v, i)"])
  next
    fix x assume "x \<in> (\<lambda>(v, i). (perm_tuple (fv_tra \<beta>) (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) v, i)) `
         {(v, i). \<exists>j\<le>i. (v, j) \<in> oooverdicts \<pi> \<beta>
            \<and> (\<forall>k\<in>{j+1..<i+1}. k \<in> compl_set \<pi> \<alpha>
                 \<and> (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<notin> oooverdicts \<pi> \<alpha>)
            \<and> tp_qualifies I obs j i}"
    then obtain v i j where xeq: "x = (perm_tuple (fv_tra \<beta>) (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) v, i)"
      and ji: "j \<le> i" and v\<beta>: "(v, j) \<in> oooverdicts \<pi> \<beta>"
      and chain: "\<forall>k\<in>{j+1..<i+1}. k \<in> compl_set \<pi> \<alpha>
                    \<and> (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<notin> oooverdicts \<pi> \<alpha>"
      and q: "tp_qualifies I obs j i" by auto
    from v\<beta> obtain w' where veq: "v = map (the \<circ> w') (fv_tra \<beta>)"
      and mon\<beta>: "ooomon \<pi> w' j \<beta>" and dm\<beta>: "FV_tra \<beta> \<subseteq> dom w'"
      unfolding oooverdicts_def by blast
    have dm\<alpha>: "FV_tra \<alpha> \<subseteq> dom w'" using dm\<beta> fv by auto
    have permv: "perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v = map (the \<circ> w') (fv_tra \<alpha>)"
      unfolding veq by (rule perm_tuple_restrict[OF set\<alpha>\<beta>])
    have chainw: "\<forall>k \<in> {j <.. i}. k \<in> compl_set \<pi> \<alpha> \<and> \<not> ooomon \<pi> w' k \<alpha>"
    proof (intro ballI)
      fix k assume "k \<in> {j <.. i}"
      hence km: "k \<in> {j+1..<i+1}" by auto
      have kc: "k \<in> compl_set \<pi> \<alpha>" using chain km by blast
      have nv: "(perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<notin> oooverdicts \<pi> \<alpha>" using chain km by blast
      have nmon: "\<not> ooomon \<pi> w' k \<alpha>"
      proof
        assume "ooomon \<pi> w' k \<alpha>"
        hence "(map (the \<circ> w') (fv_tra \<alpha>), k) \<in> oooverdicts \<pi> \<alpha>"
          unfolding oooverdicts_def using dm\<alpha> by blast
        thus False using nv[unfolded permv] by blast
      qed
      show "k \<in> compl_set \<pi> \<alpha> \<and> \<not> ooomon \<pi> w' k \<alpha>" using kc nmon by blast
    qed
    have win: "(i = j \<and> mem 0 I) \<or>
        (\<forall>t t'. lower \<pi> i \<le> t \<longrightarrow> enat t \<le> upper \<pi> i \<longrightarrow>
                 lower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> j \<longrightarrow> mem (t - t') I)"
      using tp_qualifies_window[OF refl] q by blast
    have ooomon: "ooomon \<pi> w' i (NegSince \<alpha> I \<beta>)" using ji win mon\<beta> chainw by auto
    have dmN: "FV_tra (NegSince \<alpha> I \<beta>) \<subseteq> dom w'" using dm\<beta> fv by auto
    have permu: "perm_tuple (fv_tra \<beta>) (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) v
               = map (the \<circ> w') (fv_tra (NegSince \<alpha> I \<beta>))"
      unfolding veq fvN by (rule perm_tuple_restrict[OF subsu])
    show "x \<in> oooverdicts \<pi> (NegSince \<alpha> I \<beta>)"
      unfolding xeq permu oooverdicts_def using ooomon dmN by blast
  qed
qed

lemma oooverdicts_NegSince_RNEGSINCE:
  assumes refl: "obs_reflects \<pi> obs"
      and fv: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>"
      and a1: "attrs 1 = fv_tra \<alpha>" and a2: "attrs 2 = fv_tra \<beta>"
  shows "oooverdicts \<pi> (NegSince \<alpha> I \<beta>)
       = (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) `
         RNEGSINCE I obs attrs (compl_set \<pi> \<alpha>) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)"
  unfolding oooverdicts_NegSince_qualifies[OF refl fv] RNEGSINCE_def a1 a2 ..

text \<open>The \<^const>\<open>NegUntil\<close> twin.  Same proof with the window and the interval test read
  at the swapped argument positions; \<open>tp_qualifies_window\<close> serves both because those two
  swaps cancel, exactly as in \<open>oooverdicts_Until_qualifies\<close>.\<close>

lemma oooverdicts_NegUntil_qualifies:
  assumes refl: "obs_reflects \<pi> obs"
      and fv: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>"
  shows "oooverdicts \<pi> (NegUntil \<alpha> I \<beta>)
       = (\<lambda>(v, i). (perm_tuple (fv_tra \<beta>) (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) v, i)) `
         {(v, i). \<exists>j\<ge>i. (v, j) \<in> oooverdicts \<pi> \<beta>
            \<and> (\<forall>k\<in>{i ..< j}. k \<in> compl_set \<pi> \<alpha>
                 \<and> (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<notin> oooverdicts \<pi> \<alpha>)
            \<and> tp_qualifies I obs i j}"
proof -
  have setsu: "set (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) = set (fv_tra \<beta>)"
    using fv by (auto simp: sane_union_def)
  have set\<alpha>\<beta>: "set (fv_tra \<alpha>) \<subseteq> set (fv_tra \<beta>)" using fv by simp
  have subsu: "set (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) \<subseteq> set (fv_tra \<beta>)" using setsu by simp
  have fvN: "fv_tra (NegUntil \<alpha> I \<beta>) = sane_union (fv_tra \<alpha>) (fv_tra \<beta>)" by (simp add: fv_tra_def)
  show ?thesis
  proof (intro equalityI subsetI)
    fix x assume "x \<in> oooverdicts \<pi> (NegUntil \<alpha> I \<beta>)"
    then obtain w i where xeq: "x = (map (the \<circ> w) (fv_tra (NegUntil \<alpha> I \<beta>)), i)"
      and ooomon: "ooomon \<pi> w i (NegUntil \<alpha> I \<beta>)" and dm: "FV_tra (NegUntil \<alpha> I \<beta>) \<subseteq> dom w"
      unfolding oooverdicts_def by blast
    have dm\<beta>: "FV_tra \<beta> \<subseteq> dom w" and dm\<alpha>: "FV_tra \<alpha> \<subseteq> dom w" using dm fv by auto
    from ooomon obtain j where ij: "i \<le> j"
      and ut: "utest \<pi> i j I"
      and mon\<beta>: "ooomon \<pi> w j \<beta>"
      and chain: "\<forall>k \<in> {i ..< j}. k \<in> compl_set \<pi> \<alpha> \<and> \<not> ooomon \<pi> w k \<alpha>"
      unfolding ooomon_NegUntil_utest by blast
    have win: "(i = j \<and> mem 0 I) \<or>
        (\<forall>t t'. lower \<pi> i \<le> t \<longrightarrow> enat t \<le> upper \<pi> i \<longrightarrow>
                 lower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> j \<longrightarrow> mem (t' - t) I)"
      using ut unfolding utest_def .
    define v where "v = map (the \<circ> w) (fv_tra \<beta>)"
    have v\<beta>: "(v, j) \<in> oooverdicts \<pi> \<beta>" unfolding oooverdicts_def v_def using mon\<beta> dm\<beta> by blast
    have permv: "perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v = map (the \<circ> w) (fv_tra \<alpha>)"
      unfolding v_def by (rule perm_tuple_restrict[OF set\<alpha>\<beta>])
    have chain': "\<forall>k\<in>{i ..< j}. k \<in> compl_set \<pi> \<alpha>
                    \<and> (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<notin> oooverdicts \<pi> \<alpha>"
    proof (intro ballI)
      fix k assume kwin: "k \<in> {i ..< j}"
      have kc: "k \<in> compl_set \<pi> \<alpha>" and nmon: "\<not> ooomon \<pi> w k \<alpha>" using chain kwin by auto
      have notin: "(perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<notin> oooverdicts \<pi> \<alpha>"
      proof
        assume "(perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<in> oooverdicts \<pi> \<alpha>"
        from this[unfolded permv] obtain wk
          where tup: "map (the \<circ> wk) (fv_tra \<alpha>) = map (the \<circ> w) (fv_tra \<alpha>)"
            and monk: "ooomon \<pi> wk k \<alpha>" and dmk: "FV_tra \<alpha> \<subseteq> dom wk"
          unfolding oooverdicts_def by force
        have agree: "\<forall>y \<in> FV_tra \<alpha>. wk y = w y"
        proof
          fix y assume yin: "y \<in> FV_tra \<alpha>"
          hence ymem: "y \<in> set (fv_tra \<alpha>)" by simp
          have "the (wk y) = the (w y)" using tup ymem by auto
          moreover obtain a where "wk y = Some a" using dmk yin by blast
          moreover obtain b where "w y = Some b" using dm\<alpha> yin by blast
          ultimately show "wk y = w y" by simp
        qed
        have "ooomon \<pi> w k \<alpha>" using monk ooomon_cong[OF agree] by blast
        thus False using nmon by blast
      qed
      show "k \<in> compl_set \<pi> \<alpha>
              \<and> (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<notin> oooverdicts \<pi> \<alpha>"
        using kc notin by blast
    qed
    have q: "tp_qualifies I obs i j"
    proof -
      have "(j = i \<and> mem 0 I) \<or>
            (\<forall>t t'. lower \<pi> j \<le> t \<longrightarrow> enat t \<le> upper \<pi> j \<longrightarrow>
                    lower \<pi> i \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> i \<longrightarrow> mem (t - t') I)"
        using win
      proof
        assume "i = j \<and> mem 0 I"
        thus ?thesis by simp
      next
        assume W: "\<forall>t t'. lower \<pi> i \<le> t \<longrightarrow> enat t \<le> upper \<pi> i \<longrightarrow>
                 lower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> j \<longrightarrow> mem (t' - t) I"
        have "\<forall>t t'. lower \<pi> j \<le> t \<longrightarrow> enat t \<le> upper \<pi> j \<longrightarrow>
                    lower \<pi> i \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> i \<longrightarrow> mem (t - t') I"
        proof (intro allI impI)
          fix t t'
          assume h1: "lower \<pi> j \<le> t" and h2: "enat t \<le> upper \<pi> j"
            and h3: "lower \<pi> i \<le> t'" and h4: "enat t' \<le> upper \<pi> i"
          show "mem (t - t') I" using W[rule_format, OF h3 h4 h1 h2] .
        qed
        thus ?thesis by blast
      qed
      thus ?thesis using tp_qualifies_window[OF refl] by blast
    qed
    have permu: "perm_tuple (fv_tra \<beta>) (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) v
               = map (the \<circ> w) (fv_tra (NegUntil \<alpha> I \<beta>))"
      unfolding v_def fvN by (rule perm_tuple_restrict[OF subsu])
    show "x \<in> (\<lambda>(v, i). (perm_tuple (fv_tra \<beta>) (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) v, i)) `
         {(v, i). \<exists>j\<ge>i. (v, j) \<in> oooverdicts \<pi> \<beta>
            \<and> (\<forall>k\<in>{i ..< j}. k \<in> compl_set \<pi> \<alpha>
                 \<and> (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<notin> oooverdicts \<pi> \<alpha>)
            \<and> tp_qualifies I obs i j}"
      unfolding xeq using ij v\<beta> chain' q permu by (auto intro!: image_eqI[of _ _ "(v, i)"])
  next
    fix x assume "x \<in> (\<lambda>(v, i). (perm_tuple (fv_tra \<beta>) (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) v, i)) `
         {(v, i). \<exists>j\<ge>i. (v, j) \<in> oooverdicts \<pi> \<beta>
            \<and> (\<forall>k\<in>{i ..< j}. k \<in> compl_set \<pi> \<alpha>
                 \<and> (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<notin> oooverdicts \<pi> \<alpha>)
            \<and> tp_qualifies I obs i j}"
    then obtain v i j where xeq: "x = (perm_tuple (fv_tra \<beta>) (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) v, i)"
      and ij: "i \<le> j" and v\<beta>: "(v, j) \<in> oooverdicts \<pi> \<beta>"
      and chain: "\<forall>k\<in>{i ..< j}. k \<in> compl_set \<pi> \<alpha>
                    \<and> (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<notin> oooverdicts \<pi> \<alpha>"
      and q: "tp_qualifies I obs i j" by auto
    from v\<beta> obtain w' where veq: "v = map (the \<circ> w') (fv_tra \<beta>)"
      and mon\<beta>: "ooomon \<pi> w' j \<beta>" and dm\<beta>: "FV_tra \<beta> \<subseteq> dom w'"
      unfolding oooverdicts_def by blast
    have dm\<alpha>: "FV_tra \<alpha> \<subseteq> dom w'" using dm\<beta> fv by auto
    have permv: "perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v = map (the \<circ> w') (fv_tra \<alpha>)"
      unfolding veq by (rule perm_tuple_restrict[OF set\<alpha>\<beta>])
    have chainw: "\<forall>k \<in> {i ..< j}. k \<in> compl_set \<pi> \<alpha> \<and> \<not> ooomon \<pi> w' k \<alpha>"
    proof (intro ballI)
      fix k assume km: "k \<in> {i ..< j}"
      have kc: "k \<in> compl_set \<pi> \<alpha>" using chain km by blast
      have nv: "(perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<notin> oooverdicts \<pi> \<alpha>" using chain km by blast
      have nmon: "\<not> ooomon \<pi> w' k \<alpha>"
      proof
        assume "ooomon \<pi> w' k \<alpha>"
        hence "(map (the \<circ> w') (fv_tra \<alpha>), k) \<in> oooverdicts \<pi> \<alpha>"
          unfolding oooverdicts_def using dm\<alpha> by blast
        thus False using nv[unfolded permv] by blast
      qed
      show "k \<in> compl_set \<pi> \<alpha> \<and> \<not> ooomon \<pi> w' k \<alpha>" using kc nmon by blast
    qed
    have win: "(i = j \<and> mem 0 I) \<or>
        (\<forall>t t'. lower \<pi> i \<le> t \<longrightarrow> enat t \<le> upper \<pi> i \<longrightarrow>
                 lower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> j \<longrightarrow> mem (t' - t) I)"
    proof -
      from q tp_qualifies_window[OF refl]
      have D: "(j = i \<and> mem 0 I) \<or>
        (\<forall>t t'. lower \<pi> j \<le> t \<longrightarrow> enat t \<le> upper \<pi> j \<longrightarrow>
                 lower \<pi> i \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> i \<longrightarrow> mem (t - t') I)" by blast
      show ?thesis
      proof (rule disjE[OF D])
        assume "j = i \<and> mem 0 I" thus ?thesis by auto
      next
        assume A: "\<forall>t t'. lower \<pi> j \<le> t \<longrightarrow> enat t \<le> upper \<pi> j \<longrightarrow>
                 lower \<pi> i \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> i \<longrightarrow> mem (t - t') I"
        have "\<forall>t t'. lower \<pi> i \<le> t \<longrightarrow> enat t \<le> upper \<pi> i \<longrightarrow>
                 lower \<pi> j \<le> t' \<longrightarrow> enat t' \<le> upper \<pi> j \<longrightarrow> mem (t' - t) I"
        proof (intro allI impI)
          fix t t'
          assume h1: "lower \<pi> i \<le> t" and h2: "enat t \<le> upper \<pi> i"
            and h3: "lower \<pi> j \<le> t'" and h4: "enat t' \<le> upper \<pi> j"
          show "mem (t' - t) I" using A[rule_format, OF h3 h4 h1 h2] .
        qed
        thus ?thesis by blast
      qed
    qed
    have ooomon: "ooomon \<pi> w' i (NegUntil \<alpha> I \<beta>)" using ij win mon\<beta> chainw by auto
    have dmN: "FV_tra (NegUntil \<alpha> I \<beta>) \<subseteq> dom w'" using dm\<beta> fv by auto
    have permu: "perm_tuple (fv_tra \<beta>) (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) v
               = map (the \<circ> w') (fv_tra (NegUntil \<alpha> I \<beta>))"
      unfolding veq fvN by (rule perm_tuple_restrict[OF subsu])
    show "x \<in> oooverdicts \<pi> (NegUntil \<alpha> I \<beta>)"
      unfolding xeq permu oooverdicts_def using ooomon dmN by blast
  qed
qed

lemma oooverdicts_NegUntil_RNEGUNTIL:
  assumes refl: "obs_reflects \<pi> obs"
      and fv: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>"
      and a1: "attrs 1 = fv_tra \<alpha>" and a2: "attrs 2 = fv_tra \<beta>"
  shows "oooverdicts \<pi> (NegUntil \<alpha> I \<beta>)
       = (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) `
         RNEGUNTIL I obs attrs (compl_set \<pi> \<alpha>) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)"
  unfolding oooverdicts_NegUntil_qualifies[OF refl fv] RNEGUNTIL_def a1 a2 ..


section \<open>What an operator must produce\<close>

text \<open>Folding the two facts together: the specification a range operator for
  \<^const>\<open>NegSince\<close> has to meet is the POSITIVE \<^const>\<open>SINCE\<close> specification on the
  set-gated absent set of its alpha child, and dually for \<^const>\<open>NegUntil\<close>.  That is the
  statement the batch theorem of a future \<open>negsince_op\<close> should end in, and it says
  exactly which piece of the prefix development has to be redone: not the
  \<^const>\<open>SINCE\<close> layer, which is reusable as it stands, but the representation of
  \<^const>\<open>absent\<close> -- the anti-sequence machinery, whose
  \<open>get_anti_sequence\<close> reads a SCALAR bound and would have to read the completed set.\<close>

lemma oooverdicts_NegSince_SINCE_absent:
  assumes refl: "obs_reflects \<pi> obs"
      and fv: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>"
      and a1: "attrs 1 = fv_tra \<alpha>" and a2: "attrs 2 = fv_tra \<beta>"
  shows "oooverdicts \<pi> (NegSince \<alpha> I \<beta>)
       = (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) `
         SINCE I obs attrs (absent (compl_set \<pi> \<alpha>) (oooverdicts \<pi> \<alpha>)) (oooverdicts \<pi> \<beta>)"
  unfolding oooverdicts_NegSince_RNEGSINCE[OF refl fv a1 a2] RNEGSINCE_eq_SINCE ..

lemma oooverdicts_NegUntil_UNTIL_absent:
  assumes refl: "obs_reflects \<pi> obs"
      and fv: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>"
      and a1: "attrs 1 = fv_tra \<alpha>" and a2: "attrs 2 = fv_tra \<beta>"
  shows "oooverdicts \<pi> (NegUntil \<alpha> I \<beta>)
       = (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) `
         UNTIL I obs attrs (absent (compl_set \<pi> \<alpha>) (oooverdicts \<pi> \<alpha>)) (oooverdicts \<pi> \<beta>)"
  unfolding oooverdicts_NegUntil_RNEGUNTIL[OF refl fv a1 a2] RNEGUNTIL_eq_UNTIL ..


section \<open>The anti-sequence over a completed SET\<close>

text \<open>\<^bold>\<open>The first brick of the operator, and it costs no new recursion.\<close>  The prefix
  operator finds the maximal alpha-absent run above a beta anchor with
  \<open>get_anti_sequence\<close> (Temporal.thy), whose \<^const>\<open>Temporal.Past\<close> branch reads a
  list of BREAK points and a scalar ceiling and returns the last point before the first break at
  or below the ceiling.  A break on the range wire is one of two things -- an alpha verdict, or
  a time-point the alpha channel has not settled -- and the second kind is a FINITE list, because
  a completed set is a sorted list of time-points and therefore bounded.  So the set-gated
  anti-sequence is \<open>get_anti_sequence\<close> applied to the break list AUGMENTED with the
  holes of the completed set, at the ceiling that set's largest element.  Nothing is redefined.

  The four lemmas below are the range twins of \<open>get_anti_sequence_Past_floor\<close>,
  \<open>_no_break\<close>, \<open>_complete\<close> and \<open>_maximal\<close>, and together they say
  exactly what the run is: it starts at the anchor, every point strictly above the anchor and up
  to it is BOTH settled and alpha-absent, it is the longest such, and the point one past it
  breaks -- by carrying an alpha verdict or by not being settled.  A future
  \<open>negsince_op\<close> consumes them exactly where the prefix operator consumes the originals,
  and \<open>rget_no_break\<close> is the one that delivers the \<open>k \<in> compl_set \<pi> \<alpha>\<close>
  conjunct of the range specification.\<close>

definition tps_top :: "tpset \<Rightarrow> nat" where
  "tps_top t = (if set_of t = {} then 0 else Max (set_of t))"

lemma tps_top_ge:
  assumes "k \<in> set_of t"
  shows "k \<le> tps_top t"
proof -
  have ne: "set_of t \<noteq> {}" using assms by blast
  have "k \<le> Max (set_of t)" by (rule Max_ge[OF finite_set_of assms])
  thus ?thesis unfolding tps_top_def using ne by simp
qed

lemma above_tps_top:
  assumes "tps_top t < k"
  shows "k \<notin> set_of t"
proof
  assume "k \<in> set_of t"
  hence "k \<le> tps_top t" by (rule tps_top_ge)
  thus False using assms by simp
qed

text \<open>Monotonicity of the top, which the Future chain needs and the Past chain never did.  It is
  what makes the prefix side condition \<open>wm\<^sub>\<alpha> \<le> i\<close> FREE on the range track: the two
  ceilings there are \<open>Suc (tps_top ta)\<close> and \<open>Suc (tps_top ta')\<close>, and the chain's
  standing hypothesis is already \<open>set_of ta \<subseteq> set_of ta'\<close>.\<close>


definition tps_holes :: "tpset \<Rightarrow> nat list" where
  "tps_holes t = filter (\<lambda>k. k \<notin> set_of t) [0 ..< Suc (tps_top t)]"

text \<open>Proved by rewriting rather than by search: \<open>auto\<close> splits
  \<open>[0 ..< Suc n]\<close> into a prefix and its last element and then has to case-split the
  filter's guard at that element, which is not a shape it closes.  Removing the filter FIRST
  removes the case split with it.\<close>

lemma set_tps_holes: "set (tps_holes t) = {k. k \<le> tps_top t \<and> k \<notin> set_of t}"
proof -
  have "set (tps_holes t) = {k. k \<in> set [0 ..< Suc (tps_top t)] \<and> k \<notin> set_of t}"
    unfolding tps_holes_def by (simp only: set_filter)
  also have "\<dots> = {k. k < Suc (tps_top t) \<and> k \<notin> set_of t}"
    by (simp only: set_upt atLeastLessThan_iff) simp
  also have "\<dots> = {k. k \<le> tps_top t \<and> k \<notin> set_of t}"
    by (simp only: less_Suc_eq_le)
  finally show ?thesis .
qed

definition rget_anti_sequence :: "nat list \<Rightarrow> tpset \<Rightarrow> nat \<Rightarrow> nat" where
  "rget_anti_sequence gaps t s =
     get_anti_sequence Temporal.Past (gaps @ tps_holes t) s (tps_top t)"

text \<open>\<^bold>\<open>Why this is a FORK and not a re-parameterisation: the prefix function is UNSOUND at a
  gapped set.\<close>  One would like to reach the prefix helpers by widening the stored break lists and
  reading \<open>get_anti_sequence\<close> at the ceiling \<open>Suc (tps_top t)\<close>.  That works wherever a
  break list is actually present, but \<open>insert_neg_beta\<close> (Temporal.thy) hard-codes the EMPTY
  break list in its \<open>None\<close> branch -- the case where a beta verdict arrives for an alpha key with
  no stored sequence -- and no widening of the mapping can reach that branch, because a mapping
  undefined at the key stays undefined.

  The consequence is not a mismatch but a WRONG ANSWER.  Take \<open>set_of t = {0, 2}\<close>, so
  \<open>tps_top t = 2\<close> and \<open>tps_holes t = [1]\<close>, and anchor \<open>s = 0\<close>:

  \<^item> \<^const>\<open>rget_anti_sequence\<close> computes \<open>get_anti_sequence Past [1] 0 2 = 0\<close>: the
    run stops below the hole, which is correct, since time-point 1 is not settled and nothing may be
    called alpha-false there;
  \<^item> the prefix helper computes \<open>get_anti_sequence Past [] 0 2 = 2\<close>: the run CROSSES
    time-point 1 and reports alpha-absence at an undecided point.

  So the prefix helper is not merely differently shaped on a completed set with holes, it is unsound
  there, and forking it is forced rather than stylistic.  (Making the widening TOTAL -- sending
  \<open>None\<close> to \<open>Some (Map.empty, tps_holes t)\<close> -- does repair the equation, but the
  resulting mapping no longer has the domain \<open>rwf_negi_gc\<close> ties to the back-index, so
  it buys nothing.)  The citation route therefore lives one level DOWN, at the per-key helpers, where
  the alpha set is a free variable and \<open>absent_eq_absent_below_synth\<close> instantiates it;
  \<open>rinsert_neg_beta_in_sats_out_gc\<close> is that citation.\<close>

lemma rget_anti_sequence_floor: "s \<le> rget_anti_sequence gaps t s"
  unfolding rget_anti_sequence_def by (rule get_anti_sequence_Past_floor)

lemma rget_anti_sequence_le: "rget_anti_sequence gaps t s \<le> max s (tps_top t)"
  unfolding rget_anti_sequence_def by (rule get_anti_sequence_Past_le)

lemma rget_anti_sequence_no_break:
  assumes sk: "s < k" and kr: "k \<le> rget_anti_sequence gaps t s"
  shows "k \<notin> set gaps \<and> k \<in> set_of t"
proof -
  have kr': "k \<le> get_anti_sequence Temporal.Past (gaps @ tps_holes t) s (tps_top t)"
    using kr unfolding rget_anti_sequence_def .
  have nb: "k \<notin> set (gaps @ tps_holes t)"
    by (rule get_anti_sequence_Past_no_break[OF sk kr'])
  have g: "k \<notin> set gaps" and h: "k \<notin> set (tps_holes t)" using nb by simp_all
  have kmax: "k \<le> max s (tps_top t)"
  proof -
    have "rget_anti_sequence gaps t s \<le> max s (tps_top t)" by (rule rget_anti_sequence_le)
    thus ?thesis using kr by simp
  qed
  have ktop: "k \<le> tps_top t"
  proof (cases "s \<le> tps_top t")
    case True
    hence "max s (tps_top t) = tps_top t" by (simp add: max_def)
    thus ?thesis using kmax by simp
  next
    case False
    hence "max s (tps_top t) = s" by (simp add: max_def)
    hence "k \<le> s" using kmax by simp
    thus ?thesis using sk by linarith
  qed
  have "k \<in> set_of t" using h ktop unfolding set_tps_holes by simp
  thus ?thesis using g by blast
qed

lemma rget_anti_sequence_complete:
  assumes nb: "\<And>k. s < k \<Longrightarrow> k \<le> q \<Longrightarrow> k \<notin> set gaps \<and> k \<in> set_of t"
  shows "q \<le> rget_anti_sequence gaps t s"
proof (cases "q \<le> s")
  case True
  have "s \<le> rget_anti_sequence gaps t s" by (rule rget_anti_sequence_floor)
  thus ?thesis using True by simp
next
  case False
  hence sq: "s < q" by simp
  have qin: "q \<in> set_of t" using nb[OF sq order_refl] by blast
  have qe: "q \<le> tps_top t" by (rule tps_top_ge[OF qin])
  have nb': "k \<notin> set (gaps @ tps_holes t)" if a: "s < k" and b: "k \<le> q" for k
  proof -
    have g: "k \<notin> set gaps" and hin: "k \<in> set_of t" using nb[OF a b] by blast+
    have "k \<notin> set (tps_holes t)" using hin unfolding set_tps_holes by simp
    thus ?thesis using g by simp
  qed
  show ?thesis unfolding rget_anti_sequence_def
    by (rule get_anti_sequence_Past_complete[OF nb' qe])
qed

lemma rget_anti_sequence_maximal:
  "rget_anti_sequence gaps t s + 1 \<in> set gaps
   \<or> rget_anti_sequence gaps t s + 1 \<notin> set_of t"
proof -
  have disj: "tps_top t \<le> rget_anti_sequence gaps t s
            \<or> rget_anti_sequence gaps t s + 1 \<in> set (gaps @ tps_holes t)"
    unfolding rget_anti_sequence_def by (rule get_anti_sequence_Past_maximal)
  show ?thesis using disj
  proof
    assume A: "tps_top t \<le> rget_anti_sequence gaps t s"
    have "tps_top t < rget_anti_sequence gaps t s + 1" using A by simp
    hence "rget_anti_sequence gaps t s + 1 \<notin> set_of t" by (rule above_tps_top)
    thus ?thesis by blast
  next
    assume B: "rget_anti_sequence gaps t s + 1 \<in> set (gaps @ tps_holes t)"
    have "rget_anti_sequence gaps t s + 1 \<in> set gaps
        \<or> rget_anti_sequence gaps t s + 1 \<in> set (tps_holes t)" using B by simp
    thus ?thesis using set_tps_holes by auto
  qed
qed

text \<open>The characterisation, in the form the specification asks for: the run above an anchor is
  exactly the interval of time-points that are settled and carry no alpha verdict.  Read with
  \<open>gaps\<close> the stored alpha verdicts of one key and \<open>t\<close> the alpha channel's
  completed set, this is the window conjunct of \<^const>\<open>RNEGSINCE\<close>.\<close>



section \<open>The crux: a FINITE synthesised alpha stream suffices\<close>

text \<open>\<open>RNEGSINCE_eq_SINCE\<close> says a negated operator is the POSITIVE one run on
  \<^const>\<open>absent\<close>.  That is only useful if \<^const>\<open>absent\<close> can be handed to the
  positive operator as a stream of verdict tokens, and \<^const>\<open>absent\<close> is INFINITE in the
  tuple dimension: every tuple whatsoever is absent at every settled time-point.  The question this
  section settles is whether a FINITE part of it suffices, namely the part an operator could
  actually synthesise -- the alpha-keys some buffered beta tuple mentions.

  It does, and more sharply than "keys of \<open>B\<close>".  The membership test of
  \<^const>\<open>SINCE\<close> is at the pair \<open>(proj v, k)\<close> where \<open>v\<close> is the tuple of a
  beta verdict at some anchor \<open>j\<close> and \<open>k\<close> lies in that anchor's window.  So the
  set of pairs the specification can ever read off its alpha argument is the FOOTPRINT below, and
  the footprint knows about the anchor as well as the key.  That second half is what decides
  whether the synthesised stream is legal on the wire, and it is where
  \<^const>\<open>SINCE\<close> and \<^const>\<open>UNTIL\<close> part company: a \<^const>\<open>SINCE\<close>
  window lies strictly ABOVE its anchor, an \<^const>\<open>UNTIL\<close> window strictly BELOW it.\<close>

lemma SINCE_iff:
  "((v, i) \<in> SINCE I obs attrs A B)
     = (\<exists>j \<le> i. (v, j) \<in> B
          \<and> (\<forall>k \<in> {j + 1 ..< i + 1}. (perm_tuple (attrs 2) (attrs 1) v, k) \<in> A)
          \<and> tp_qualifies I obs j i)"
  unfolding SINCE_def by simp

lemma UNTIL_iff:
  "((v, i) \<in> UNTIL I obs attrs A B)
     = (\<exists>j \<ge> i. (v, j) \<in> B
          \<and> (\<forall>k \<in> {i ..< j}. (perm_tuple (attrs 2) (attrs 1) v, k) \<in> A)
          \<and> tp_qualifies I obs i j)"
  unfolding UNTIL_def by simp

definition since_footprint ::
  "(2 \<Rightarrow> nat list) \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set" where
  "since_footprint attrs B =
     {(a, k). \<exists>w j. (w, j) \<in> B \<and> a = perm_tuple (attrs 2) (attrs 1) w \<and> j < k}"

definition until_footprint ::
  "(2 \<Rightarrow> nat list) \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set" where
  "until_footprint attrs B =
     {(a, k). \<exists>w j. (w, j) \<in> B \<and> a = perm_tuple (attrs 2) (attrs 1) w \<and> k < j}"

lemma since_footprint_iff:
  "((a, k) \<in> since_footprint attrs B)
     = (\<exists>w j. (w, j) \<in> B \<and> a = perm_tuple (attrs 2) (attrs 1) w \<and> j < k)"
  unfolding since_footprint_def by simp

lemma until_footprint_iff:
  "((a, k) \<in> until_footprint attrs B)
     = (\<exists>w j. (w, j) \<in> B \<and> a = perm_tuple (attrs 2) (attrs 1) w \<and> k < j)"
  unfolding until_footprint_def by simp

text \<open>\<^bold>\<open>The reduction.\<close>  Restricting the alpha argument to the footprint changes
  nothing.  The forward direction is the observation that the window test only ever touches the
  anchor's own key at points above the anchor; the backward direction is monotonicity.\<close>

lemma SINCE_restrict_footprint:
  "SINCE I obs attrs A B = SINCE I obs attrs (A \<inter> since_footprint attrs B) B"
proof (rule equalityI)
  show "SINCE I obs attrs A B \<subseteq> SINCE I obs attrs (A \<inter> since_footprint attrs B) B"
  proof (rule subsetI)
    fix x assume xin: "x \<in> SINCE I obs attrs A B"
    obtain v i where xeq: "x = (v, i)" by (cases x)
    from xin[unfolded xeq SINCE_iff] obtain j
      where ji: "j \<le> i" and vjB: "(v, j) \<in> B"
        and win: "\<forall>k \<in> {j + 1 ..< i + 1}. (perm_tuple (attrs 2) (attrs 1) v, k) \<in> A"
        and q: "tp_qualifies I obs j i" by blast
    have win': "\<forall>k \<in> {j + 1 ..< i + 1}.
                   (perm_tuple (attrs 2) (attrs 1) v, k) \<in> A \<inter> since_footprint attrs B"
    proof
      fix k assume kw: "k \<in> {j + 1 ..< i + 1}"
      have kA: "(perm_tuple (attrs 2) (attrs 1) v, k) \<in> A" using win kw by blast
      have jk: "j < k" using kw by simp
      have "(perm_tuple (attrs 2) (attrs 1) v, k) \<in> since_footprint attrs B"
        unfolding since_footprint_iff using vjB jk by blast
      thus "(perm_tuple (attrs 2) (attrs 1) v, k) \<in> A \<inter> since_footprint attrs B"
        using kA by blast
    qed
    show "x \<in> SINCE I obs attrs (A \<inter> since_footprint attrs B) B"
      unfolding xeq SINCE_iff using ji vjB win' q by blast
  qed
next
  show "SINCE I obs attrs (A \<inter> since_footprint attrs B) B \<subseteq> SINCE I obs attrs A B"
    by (rule SINCE_mono[OF Int_lower1 subset_refl])
qed

lemma UNTIL_restrict_footprint:
  "UNTIL I obs attrs A B = UNTIL I obs attrs (A \<inter> until_footprint attrs B) B"
proof (rule equalityI)
  show "UNTIL I obs attrs A B \<subseteq> UNTIL I obs attrs (A \<inter> until_footprint attrs B) B"
  proof (rule subsetI)
    fix x assume xin: "x \<in> UNTIL I obs attrs A B"
    obtain v i where xeq: "x = (v, i)" by (cases x)
    from xin[unfolded xeq UNTIL_iff] obtain j
      where ij: "i \<le> j" and vjB: "(v, j) \<in> B"
        and win: "\<forall>k \<in> {i ..< j}. (perm_tuple (attrs 2) (attrs 1) v, k) \<in> A"
        and q: "tp_qualifies I obs i j" by blast
    have win': "\<forall>k \<in> {i ..< j}.
                   (perm_tuple (attrs 2) (attrs 1) v, k) \<in> A \<inter> until_footprint attrs B"
    proof
      fix k assume kw: "k \<in> {i ..< j}"
      have kA: "(perm_tuple (attrs 2) (attrs 1) v, k) \<in> A" using win kw by blast
      have kj: "k < j" using kw by simp
      have "(perm_tuple (attrs 2) (attrs 1) v, k) \<in> until_footprint attrs B"
        unfolding until_footprint_iff using vjB kj by blast
      thus "(perm_tuple (attrs 2) (attrs 1) v, k) \<in> A \<inter> until_footprint attrs B"
        using kA by blast
    qed
    show "x \<in> UNTIL I obs attrs (A \<inter> until_footprint attrs B) B"
      unfolding xeq UNTIL_iff using ij vjB win' q by blast
  qed
next
  show "UNTIL I obs attrs (A \<inter> until_footprint attrs B) B \<subseteq> UNTIL I obs attrs A B"
    by (rule UNTIL_mono[OF Int_lower1 subset_refl])
qed

text \<open>\<^bold>\<open>The crux, in the form the operator needs it.\<close>  The negated verdict set is the
  positive one over a FINITE alpha argument: the restricted absent set lives inside
  \<open>(keys of B) \<times> D\<close>, and both factors are finite at every point of a run -- \<open>D\<close>
  because a completed set is a finite list of time-points, the keys because only finitely
  many beta verdicts have arrived.  So the synthesis an operator would have to perform is a finite
  one, and the whole \<^const>\<open>SINCE\<close> layer above it is reusable as it stands.\<close>

lemma absent_since_footprint_sub:
  "absent D A \<inter> since_footprint attrs B
     \<subseteq> (perm_tuple (attrs 2) (attrs 1) ` fst ` B) \<times> D"
proof (rule subsetI)
  fix x assume x: "x \<in> absent D A \<inter> since_footprint attrs B"
  obtain a k where xeq: "x = (a, k)" by (cases x)
  note xin = x[unfolded xeq]
  have r: "(a, k) \<in> absent D A" using xin by blast
  have f: "(a, k) \<in> since_footprint attrs B" using xin by blast
  have kD: "k \<in> D" using r[unfolded absent_iff] by blast
  obtain w j where wjB: "(w, j) \<in> B" and aeq: "a = perm_tuple (attrs 2) (attrs 1) w"
    using f[unfolded since_footprint_iff] by blast
  have "w \<in> fst ` B" using wjB by force
  hence "a \<in> perm_tuple (attrs 2) (attrs 1) ` fst ` B" unfolding aeq by blast
  thus "x \<in> (perm_tuple (attrs 2) (attrs 1) ` fst ` B) \<times> D" unfolding xeq using kD by blast
qed

lemma absent_until_footprint_sub:
  "absent D A \<inter> until_footprint attrs B
     \<subseteq> (perm_tuple (attrs 2) (attrs 1) ` fst ` B) \<times> D"
proof (rule subsetI)
  fix x assume x: "x \<in> absent D A \<inter> until_footprint attrs B"
  obtain a k where xeq: "x = (a, k)" by (cases x)
  note xin = x[unfolded xeq]
  have r: "(a, k) \<in> absent D A" using xin by blast
  have f: "(a, k) \<in> until_footprint attrs B" using xin by blast
  have kD: "k \<in> D" using r[unfolded absent_iff] by blast
  obtain w j where wjB: "(w, j) \<in> B" and aeq: "a = perm_tuple (attrs 2) (attrs 1) w"
    using f[unfolded until_footprint_iff] by blast
  have "w \<in> fst ` B" using wjB by force
  hence "a \<in> perm_tuple (attrs 2) (attrs 1) ` fst ` B" unfolding aeq by blast
  thus "x \<in> (perm_tuple (attrs 2) (attrs 1) ` fst ` B) \<times> D" unfolding xeq using kD by blast
qed

lemma finite_since_synthesis:
  assumes D: "finite D" and B: "finite (fst ` B)"
  shows "finite (absent D A \<inter> since_footprint attrs B)"
proof (rule finite_subset[OF absent_since_footprint_sub])
  show "finite ((perm_tuple (attrs 2) (attrs 1) ` fst ` B) \<times> D)" using D B by simp
qed

lemma finite_until_synthesis:
  assumes D: "finite D" and B: "finite (fst ` B)"
  shows "finite (absent D A \<inter> until_footprint attrs B)"
proof (rule finite_subset[OF absent_until_footprint_sub])
  show "finite ((perm_tuple (attrs 2) (attrs 1) ` fst ` B) \<times> D)" using D B by simp
qed

theorem RNEGSINCE_finite_synthesis:
  "RNEGSINCE I obs attrs D A B
     = SINCE I obs attrs (absent D A \<inter> since_footprint attrs B) B"
  unfolding RNEGSINCE_eq_SINCE by (rule SINCE_restrict_footprint)

theorem RNEGUNTIL_finite_synthesis:
  "RNEGUNTIL I obs attrs D A B
     = UNTIL I obs attrs (absent D A \<inter> until_footprint attrs B) B"
  unfolding RNEGUNTIL_eq_UNTIL by (rule UNTIL_restrict_footprint)


section \<open>Where the two footprints sit, and what the wire will accept\<close>

text \<open>\<^bold>\<open>The reduction alone does not license the wrapper.\<close>  Feeding the synthesised
  set to \<^const>\<open>since_op\<close> as a derived alpha channel means emitting an
  \<^const>\<open>Val\<close> for each pair, and \<^const>\<open>valid_inputs\<close> admits an
  \<^const>\<open>Val\<close> only at an UNCOVERED time-point, hence -- by
  \<open>not_covered_ge_hull\<close> -- only at or above that channel's prefix floor.  The floor is
  also what \<^const>\<open>since_op\<close> collects below, so a derived channel whose floor is pinned at
  zero is a derived channel with no garbage collection.  The question is therefore not "is the
  synthesis finite" but "does it land above the floor", and the two footprints answer it
  differently.

  The delta of the synthesised set has exactly two sources, and they are the two lemmas below: a
  completion claim grows \<open>D\<close>, and a beta verdict grows \<open>B\<close>.  (An alpha verdict
  grows \<open>A\<close> and moves nothing, which is \<open>absent_stable_fresh\<close> above: a verdict
  may only land at a time-point its channel has not settled, so it cannot touch a pair
  \<^const>\<open>absent\<close> reads.)\<close>


lemma since_footprint_insert:
  "since_footprint attrs (insert (w, j) B)
     = since_footprint attrs B \<union> ({perm_tuple (attrs 2) (attrs 1) w} \<times> {k. j < k})"
  unfolding since_footprint_def by blast

lemma until_footprint_insert:
  "until_footprint attrs (insert (w, j) B)
     = until_footprint attrs B \<union> ({perm_tuple (attrs 2) (attrs 1) w} \<times> {k. k < j})"
  unfolding until_footprint_def by blast

text \<open>A claim's contribution sits inside the range it claims, on either operator.  Those
  time-points were UNCOVERED before the claim, so they are at or above the alpha channel's floor,
  and a derived channel may carry them.\<close>



text \<open>\<^bold>\<open>A beta verdict's contribution is where the two part company.\<close>  For
  \<^const>\<open>SINCE\<close> it sits STRICTLY ABOVE the anchor.  A beta verdict is admitted only at an
  uncovered time-point, so the anchor is at or above the beta channel's floor, and therefore the
  whole contribution is above the JOINT floor -- which is the floor
  \<^const>\<open>since_op\<close> collects below.  So a derived alpha channel pinned at the joint floor
  accepts every synthesised token, and the collector keeps working.\<close>


lemma since_footprint_above:
  assumes anchors: "\<And>w j. (w, j) \<in> B \<Longrightarrow> m \<le> j"
  shows "since_footprint attrs B \<subseteq> UNIV \<times> {k. m < k}"
proof (rule subsetI)
  fix x assume x: "x \<in> since_footprint attrs B"
  obtain a k where xeq: "x = (a, k)" by (cases x)
  obtain w j where wjB: "(w, j) \<in> B" and jk: "j < k"
    using x unfolding xeq since_footprint_iff by blast
  have "m \<le> j" by (rule anchors[OF wjB])
  hence "m < k" using jk by simp
  thus "x \<in> UNIV \<times> {k. m < k}" unfolding xeq by blast
qed

text \<open>The wire half of that sentence, isolated: a legal verdict token never lands below its own
  channel's prefix floor.\<close>


text \<open>\<^bold>\<open>And the refutation for \<^const>\<open>UNTIL\<close>.\<close>  Its window lies BELOW the
  anchor, so a beta verdict at an anchor the wire has just admitted demands absent witnesses at
  time-points ARBITRARILY FAR BELOW any positive floor -- in particular at time-point \<open>0\<close>,
  which every floor above zero has already collected.  The three side conditions are the honest
  ones and all satisfiable: the anchor is positive, time-point \<open>0\<close> is settled on the alpha
  channel, and the key is genuinely new (otherwise the witness is not new either).

  This is the second obstruction, independent of \<open>NEGSINCE_hull_ne_RNEGSINCE\<close> above.  That
  one says a hull-floor PREFIX operator computes the wrong set.  This one says the derived-channel
  wrapper -- which computes the RIGHT set -- cannot be fed on the range wire for
  \<^const>\<open>NegUntil\<close> without pinning the inner operator's floor, and hence its collector,
  at zero.\<close>

lemma until_delta_beta_reaches_zero:
  assumes j:     "0 < j"
      and D0:    "(0 :: nat) \<in> D"
      and fresh: "(perm_tuple (attrs 2) (attrs 1) w, 0) \<notin> A"
      and new:   "perm_tuple (attrs 2) (attrs 1) w \<notin> fst ` until_footprint attrs B"
  shows "(perm_tuple (attrs 2) (attrs 1) w, 0)
           \<in> absent D A \<inter> until_footprint attrs (insert (w, j) B)
             - absent D A \<inter> until_footprint attrs B"
proof -
  have inabs: "(perm_tuple (attrs 2) (attrs 1) w, 0) \<in> absent D A"
    unfolding absent_iff using D0 fresh by blast
  have innew: "(perm_tuple (attrs 2) (attrs 1) w, 0) \<in> until_footprint attrs (insert (w, j) B)"
    unfolding until_footprint_iff using j by blast
  have notold: "(perm_tuple (attrs 2) (attrs 1) w, 0) \<notin> until_footprint attrs B"
  proof
    assume "(perm_tuple (attrs 2) (attrs 1) w, 0) \<in> until_footprint attrs B"
    hence "perm_tuple (attrs 2) (attrs 1) w \<in> fst ` until_footprint attrs B" by force
    thus False using new by blast
  qed
  show ?thesis using inabs innew notold by blast
qed

lemma until_footprint_not_above:
  assumes j: "0 < j" and m: "0 < m"
  shows "\<not> until_footprint attrs (insert (w, j) B) \<subseteq> UNIV \<times> {k. m \<le> k}"
proof
  assume sub: "until_footprint attrs (insert (w, j) B) \<subseteq> UNIV \<times> {k. m \<le> k}"
  have "(perm_tuple (attrs 2) (attrs 1) w, 0) \<in> until_footprint attrs (insert (w, j) B)"
    unfolding until_footprint_iff using j by blast
  hence "(0 :: nat) \<in> {k. m \<le> k}" using sub by blast
  thus False using m by simp
qed

text \<open>That the witnesses really are consulted, and not merely present in the footprint: a
  \<^const>\<open>NegUntil\<close> verdict at time-point \<open>0\<close> anchored at time-point \<open>2\<close>
  holds exactly when the alpha argument carries the key at BOTH \<open>0\<close> and \<open>1\<close>.  So
  dropping the below-floor witnesses does not merely shrink a representation, it loses verdicts the
  specification demands.\<close>

lemma UNTIL_consults_below_anchor:
  assumes q: "tp_qualifies I obs 0 (Suc (Suc 0))"
  shows "((v, 0) \<in> UNTIL I obs attrs A {(v, Suc (Suc 0))})
       = ((perm_tuple (attrs 2) (attrs 1) v, 0) \<in> A
          \<and> (perm_tuple (attrs 2) (attrs 1) v, Suc 0) \<in> A)"
proof
  assume "(v, 0) \<in> UNTIL I obs attrs A {(v, Suc (Suc 0))}"
  then obtain j where jB: "(v, j) \<in> {(v, Suc (Suc 0))}"
    and win: "\<forall>k \<in> {0 ..< j}. (perm_tuple (attrs 2) (attrs 1) v, k) \<in> A"
    unfolding UNTIL_iff by blast
  have j2: "j = Suc (Suc 0)" using jB by simp
  have rng: "{0 ..< j} = {0, Suc 0}" unfolding j2 by auto
  show "(perm_tuple (attrs 2) (attrs 1) v, 0) \<in> A
        \<and> (perm_tuple (attrs 2) (attrs 1) v, Suc 0) \<in> A"
    using win unfolding rng by simp
next
  assume A2: "(perm_tuple (attrs 2) (attrs 1) v, 0) \<in> A
            \<and> (perm_tuple (attrs 2) (attrs 1) v, Suc 0) \<in> A"
  have win: "\<forall>k \<in> {0 ..< Suc (Suc 0)}. (perm_tuple (attrs 2) (attrs 1) v, k) \<in> A"
  proof
    fix k assume "k \<in> {(0 :: nat) ..< Suc (Suc 0)}"
    hence "k = 0 \<or> k = Suc 0" by auto
    thus "(perm_tuple (attrs 2) (attrs 1) v, k) \<in> A" using A2 by blast
  qed
  show "(v, 0) \<in> UNTIL I obs attrs A {(v, Suc (Suc 0))}"
    unfolding UNTIL_iff using win q by blast
qed


section \<open>The derived alpha channel, step by step\<close>

text \<open>The events of a run and what each contributes to the synthesised set.  Together these are
  the step table a wrapper operator would implement, and every contribution is a FINITE set of
  pairs -- one verdict token each.  An alpha VERDICT contributes nothing at all, which is the
  freshness argument of \<open>absent_stable_fresh\<close> read operationally; a claim contributes
  inside the range it claims; a beta verdict contributes at its own key only, above the anchor for
  \<^const>\<open>SINCE\<close> and below it for \<^const>\<open>UNTIL\<close>.\<close>



text \<open>A beta verdict adds the absent pairs of ITS OWN key, on the side of its anchor that the
  operator's window looks at.  Both are pure distributivity over the footprint decomposition, which
  is why the two operators differ in exactly one symbol.\<close>



text \<open>A claim adds the absent pairs at the time-points it claims, and nothing else.\<close>



text \<open>And each contribution is finite, so each is a real token batch: the absent set lives inside
  \<open>UNIV \<times> D\<close>, so restricting it to one key leaves at most one pair per settled
  time-point.\<close>

lemma absent_sub_Times: "absent D A \<subseteq> UNIV \<times> D"
  unfolding absent_def by auto

lemma finite_synth_key:
  assumes D: "finite D"
  shows "finite (absent D A \<inter> ({a} \<times> K))"
proof (rule finite_subset)
  show "absent D A \<inter> ({a} \<times> K) \<subseteq> {a} \<times> D" using absent_sub_Times by blast
  show "finite ({a} \<times> D)"
    by (rule finite_cartesian_product[OF finite.emptyI[THEN finite.insertI] D])
qed


section \<open>The invariant on a completed SET\<close>

text \<open>\<^bold>\<open>Plan B: the invariant re-parameterised on a \<open>tpset\<close>.\<close>  Both shortcuts are
  machine-checked dead above (\<open>NEGSINCE_hull_ne_RNEGSINCE\<close> kills reuse at a hull floor;
  \<open>until_delta_beta_reaches_zero\<close> kills the derived-alpha-channel wrapper), so the invariant
  itself has to move to a set.

  \<^bold>\<open>The feared tension is not there.\<close>  The retired watermark invariant mentioned
  \<open>absent_below wm_\<alpha> ooov_\<alpha>\<close> in exactly ONE place -- the alpha argument of
  \<open>wf_Sats\<close> (dispatching on the mode) -- while \<open>pseq\<close> is separately tied to
  \<open>{i. (\<alpha>_key, i) \<in> ooov_\<alpha>}\<close>, the REAL alpha verdicts.  So the ABSENCE view and
  the VERDICT view already live in different slots, and only the first one moves:
  \<open>rwf_negi_gc\<close> puts \<open>absent (set_of (dn 1)) ooov_\<alpha>\<close> there.  The
  shrinking-holes worry applied to a design that puts absent POINTS in \<open>pseq\<close>; this does
  not, and must not.

  The watermark parameters and their \<open>f\<close> pinning go away rather than being translated:
  \<open>wm_\<beta>\<close> was used nowhere in the old body except to be pinned, and
  \<open>wm_\<alpha>\<close> only through the absence argument.  The beta channel's progress re-enters
  only through the GC frontier.\<close>


text \<open>The GC'd variant.  Same single-slot swap, with the frontier now a PREFIX FLOOR over the
  two completed sets rather than a watermark minimum -- the shape \<open>wf_since\<close> and
  \<open>wf_until\<close> already use.  Note \<open>m\<close> stays an explicit parameter rather than being
  computed inside: the prefix development threads it that way and every collection lemma is stated
  against it, so keeping it explicit is what lets those lemmas be cited.\<close>

definition "rwf_negi_gc mode m dn ooov_\<alpha> ooov_\<beta> \<alpha> \<beta> proj I obs attrs back_index sats_seqs \<longleftrightarrow>
  proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) \<and>
  attrs (1 :: 2) = fv_tra \<alpha> \<and>
  attrs (2 :: 2) = fv_tra \<beta> \<and>
  (\<forall>(a, bs) \<in> set back_index. \<forall>b \<in> set bs. a = proj b) \<and>
  distinct (back_index_all_\<alpha> back_index) \<and>
  (\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
    Some ((inner, pseq)) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some (sats) \<Rightarrow> \<beta>_key \<in> fst ` ooov_\<beta> \<and>
                    wf_Sats mode m proj I obs (absent (set_of (dn (1 :: 2))) ooov_\<alpha>) ooov_\<beta> \<beta>_key sats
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

text \<open>The definition leaves out \<open>\<alpha>_key = proj \<beta>_key\<close> in each cell: it follows from the
  back index, since a stored beta key lies in its alpha key's slot, and every beta filed there projects
  to that key.  This lemma states the body with the conjunct, so proofs that read the invariant through
  it see every cell's projection as a fact.\<close>

lemma rwf_negi_gc_unfold:
  "rwf_negi_gc mode m dn ooov_\<alpha> ooov_\<beta> \<alpha> \<beta> proj I obs attrs back_index sats_seqs \<longleftrightarrow>
  proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) \<and>
  attrs (1 :: 2) = fv_tra \<alpha> \<and>
  attrs (2 :: 2) = fv_tra \<beta> \<and>
  (\<forall>(a, bs) \<in> set back_index. \<forall>b \<in> set bs. a = proj b) \<and>
  distinct (back_index_all_\<alpha> back_index) \<and>
  (\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
    Some ((inner, pseq)) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some (sats) \<Rightarrow> \<beta>_key \<in> fst ` ooov_\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
                    wf_Sats mode m proj I obs (absent (set_of (dn (1 :: 2))) ooov_\<alpha>) ooov_\<beta> \<beta>_key sats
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
proof -
  have cell: "(case sats_seqs \<alpha>_key of
    Some ((inner, pseq)) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some (sats) \<Rightarrow> \<beta>_key \<in> fst ` ooov_\<beta> \<and>
                    wf_Sats mode m proj I obs (absent (set_of (dn (1 :: 2))) ooov_\<alpha>) ooov_\<beta> \<beta>_key sats
      | None \<Rightarrow> True)
      \<and> \<alpha>_key \<in> fst ` set back_index
      \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
      \<and> (set pseq = (if mode = Temporal.Past
                       then {i. (\<alpha>_key, i) \<in> ooov_\<alpha> \<and> live_tp m I obs i}
                       else {i. (\<alpha>_key, i) \<in> ooov_\<alpha> \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov_\<alpha> \<and> i < j \<and> j < m))}))
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> (if mode = Temporal.Past
                       then {i. (\<alpha>_key, i) \<in> ooov_\<alpha> \<and> live_tp m I obs i}
                       else {i. (\<alpha>_key, i) \<in> ooov_\<alpha> \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov_\<alpha> \<and> i < j \<and> j < m))}) = {}) = (case sats_seqs \<alpha>_key of
    Some ((inner, pseq)) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some (sats) \<Rightarrow> \<beta>_key \<in> fst ` ooov_\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
                    wf_Sats mode m proj I obs (absent (set_of (dn (1 :: 2))) ooov_\<alpha>) ooov_\<beta> \<beta>_key sats
      | None \<Rightarrow> True)
      \<and> \<alpha>_key \<in> fst ` set back_index
      \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
      \<and> (set pseq = (if mode = Temporal.Past
                       then {i. (\<alpha>_key, i) \<in> ooov_\<alpha> \<and> live_tp m I obs i}
                       else {i. (\<alpha>_key, i) \<in> ooov_\<alpha> \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov_\<alpha> \<and> i < j \<and> j < m))}))
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> (if mode = Temporal.Past
                       then {i. (\<alpha>_key, i) \<in> ooov_\<alpha> \<and> live_tp m I obs i}
                       else {i. (\<alpha>_key, i) \<in> ooov_\<alpha> \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov_\<alpha> \<and> i < j \<and> j < m))}) = {})"
    if bi: "\<forall>(a, bs) \<in> set back_index. \<forall>b \<in> set bs. a = proj b" for \<alpha>_key \<beta>_key
  proof (cases "sats_seqs \<alpha>_key")
    case None
    thus ?thesis by (simp only: None option.case)
  next
    case (Some x)
    then obtain inner pseq where sq: "sats_seqs \<alpha>_key = Some (inner, pseq)" by (cases x) auto
    show ?thesis
    proof (cases "inner \<beta>_key")
      case None
      thus ?thesis by (simp only: sq None option.case prod.case)
    next
      case (Some sats)
      have pr: "set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner \<Longrightarrow> \<alpha>_key = proj \<beta>_key"
        by (rule back_index_cell_proj[where inner = inner and \<beta>_key = \<beta>_key, OF bi _ Some])
      show ?thesis by (simp only: sq Some option.case prod.case) (use pr in blast)
    qed
  qed
  have cells: "(\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
    Some ((inner, pseq)) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some (sats) \<Rightarrow> \<beta>_key \<in> fst ` ooov_\<beta> \<and>
                    wf_Sats mode m proj I obs (absent (set_of (dn (1 :: 2))) ooov_\<alpha>) ooov_\<beta> \<beta>_key sats
      | None \<Rightarrow> True)
      \<and> \<alpha>_key \<in> fst ` set back_index
      \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
      \<and> (set pseq = (if mode = Temporal.Past
                       then {i. (\<alpha>_key, i) \<in> ooov_\<alpha> \<and> live_tp m I obs i}
                       else {i. (\<alpha>_key, i) \<in> ooov_\<alpha> \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov_\<alpha> \<and> i < j \<and> j < m))}))
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> (if mode = Temporal.Past
                       then {i. (\<alpha>_key, i) \<in> ooov_\<alpha> \<and> live_tp m I obs i}
                       else {i. (\<alpha>_key, i) \<in> ooov_\<alpha> \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov_\<alpha> \<and> i < j \<and> j < m))}) = {}) = (\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
    Some ((inner, pseq)) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some (sats) \<Rightarrow> \<beta>_key \<in> fst ` ooov_\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
                    wf_Sats mode m proj I obs (absent (set_of (dn (1 :: 2))) ooov_\<alpha>) ooov_\<beta> \<beta>_key sats
      | None \<Rightarrow> True)
      \<and> \<alpha>_key \<in> fst ` set back_index
      \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
      \<and> (set pseq = (if mode = Temporal.Past
                       then {i. (\<alpha>_key, i) \<in> ooov_\<alpha> \<and> live_tp m I obs i}
                       else {i. (\<alpha>_key, i) \<in> ooov_\<alpha> \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov_\<alpha> \<and> i < j \<and> j < m))}))
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> (if mode = Temporal.Past
                       then {i. (\<alpha>_key, i) \<in> ooov_\<alpha> \<and> live_tp m I obs i}
                       else {i. (\<alpha>_key, i) \<in> ooov_\<alpha> \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov_\<alpha> \<and> i < j \<and> j < m))}) = {})"
    if bi: "\<forall>(a, bs) \<in> set back_index. \<forall>b \<in> set bs. a = proj b"
    by (simp only: cell[OF bi])
  show ?thesis unfolding rwf_negi_gc_def by (rule conj_cong_cells[OF cells])
qed

text \<open>\<^bold>\<open>What the re-parameterisation buys, and what it does not.\<close>
  \<open>wf_negi\<close>/\<open>rwf_negi_gc\<close> ARE the old invariants re-parameterised, not different
  predicates: at a completed set that IS a prefix they collapse to the old bodies verbatim, since
  \<open>absent {..< wm} = absent_below wm\<close> and the two watermark conjuncts become
  \<open>True\<close>.  That does NOT let an argument phrased at a prefix be reused at a general gapped
  set, and that is not an oversight: it is \<open>NEGSINCE_hull_ne_RNEGSINCE\<close> again.  A proof
  that consumes the \<open>k < wm\<close> SHAPE (rather than merely carrying the absence argument) has
  to be redone.\<close>



section \<open>The synthesis bridge: a gapped set is a PREFIX over a WIDENED alpha channel\<close>

text \<open>\<^bold>\<open>The observation that makes the port cheap, and it is an equality, not an
  approximation.\<close>  \<open>NEGSINCE_hull_ne_RNEGSINCE\<close> refuted reusing the prefix
  OPERATOR at a hull floor.  It does not refute reusing the prefix LEMMAS, and the difference is
  exactly this: a prefix lemma is stated over an ARBITRARY alpha verdict set, so it may be cited at
  a set of our own choosing.  Widen the alpha verdict set by declaring, at every time-point the
  completed set has NOT settled, that EVERY tuple has an alpha verdict.  Call that
  \<open>synth\<close>.  Then the set-gated absent set at \<open>t\<close> is literally the
  prefix absent set of the widened channel at the ceiling \<open>Suc (tps_top t)\<close>:

    \<open>absent (set_of t) A = absent_below (Suc (tps_top t)) (synth t A)\<close>

  because a point is absent-and-settled iff it is at or below the top, is not a hole, and carries no
  verdict.  Above \<^const>\<open>tps_top\<close> nothing is settled, so nothing is lost by capping there.

  \<^bold>\<open>What this buys and what it does not.\<close>  It buys the whole \<open>anti_pseq\<close>
  layer and the whole \<open>wf_Sats\<close>/\<open>update_sats_time\<close> layer by CITATION: those
  lemmas take the absence argument as an opaque set and the break list as an opaque list, and
  \<open>anti_gaps\<close> below is the break list of the widened channel.  It does NOT buy
  \<open>wf_negi\<close>/\<open>rwf_negi_gc\<close>, and the reason is the reason Stage 1 existed: those
  predicates ALSO pin \<open>set pseq\<close> to the REAL alpha verdicts, and the widened channel has
  more.  So the invariant stays re-parameterised, and the two \<open>compute_results\<close> functions
  stay real forks -- that is where the holes are folded in for the computation and left out of the
  state.\<close>

definition synth :: "tpset \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set" where
  "synth t A = A \<union> (UNIV \<times> {k. k \<le> tps_top t \<and> k \<notin> set_of t})"

lemma synth_iff [simp]:
  "((a, k) \<in> synth t A) \<longleftrightarrow> ((a, k) \<in> A \<or> (k \<le> tps_top t \<and> k \<notin> set_of t))"
  unfolding synth_def by simp


text \<open>The bridge itself.  Proved pointwise so that neither side is ever unfolded inside a search
  tactic.\<close>

lemma absent_eq_absent_below_synth:
  "absent (set_of t) A = absent_below (Suc (tps_top t)) (synth t A)"
proof (intro set_eqI)
  fix x :: "'a list \<times> nat"
  obtain a k where x: "x = (a, k)" by (cases x)
  have L: "(x \<in> absent (set_of t) A) \<longleftrightarrow> (k \<in> set_of t \<and> (a, k) \<notin> A)"
    unfolding x by simp
  have R: "(x \<in> absent_below (Suc (tps_top t)) (synth t A))
         \<longleftrightarrow> (k \<le> tps_top t \<and> \<not> ((a, k) \<in> A \<or> (k \<le> tps_top t \<and> k \<notin> set_of t)))"
    unfolding x absent_below_def by (simp add: less_Suc_eq_le)
  show "(x \<in> absent (set_of t) A) = (x \<in> absent_below (Suc (tps_top t)) (synth t A))"
  proof (unfold L R, intro iffI)
    assume A: "k \<in> set_of t \<and> (a, k) \<notin> A"
    hence "k \<le> tps_top t" using tps_top_ge by blast
    thus "k \<le> tps_top t \<and> \<not> ((a, k) \<in> A \<or> (k \<le> tps_top t \<and> k \<notin> set_of t))"
      using A by blast
  next
    assume B: "k \<le> tps_top t \<and> \<not> ((a, k) \<in> A \<or> (k \<le> tps_top t \<and> k \<notin> set_of t))"
    thus "k \<in> set_of t \<and> (a, k) \<notin> A" by blast
  qed
qed

text \<open>Shared corollary of the bridge, in the fixed-set citation shape the Future direction
  needs.  Homed here so that \<open>NegUntil\<close> does not depend on \<open>NegSince\<close>; the
  \<open>RNEGSINCE\<close> twin lives in \<open>NegSince\<close>.\<close>

lemma RNEGUNTIL_eq_NEGUNTIL_rsynth:
  "RNEGUNTIL I obs attrs (set_of t) A B = NEGUNTIL I obs attrs (Suc (tps_top t)) (synth t A) B"
proof -
  have abs: "absent {..< Suc (tps_top t)} (synth t A) = absent (set_of t) A"
    unfolding absent_below_eq_absent[symmetric]
    by (rule absent_eq_absent_below_synth[symmetric])
  have "NEGUNTIL I obs attrs (Suc (tps_top t)) (synth t A) B
      = UNTIL I obs attrs (absent {..< Suc (tps_top t)} (synth t A)) B"
    unfolding NEGUNTIL_eq_RNEGUNTIL RNEGUNTIL_eq_UNTIL ..
  also have "\<dots> = UNTIL I obs attrs (absent (set_of t) A) B" unfolding abs ..
  finally have "NEGUNTIL I obs attrs (Suc (tps_top t)) (synth t A) B
              = UNTIL I obs attrs (absent (set_of t) A) B" .
  thus ?thesis unfolding RNEGUNTIL_eq_UNTIL by simp
qed

text \<open>The break list of the widened channel: the stored alpha verdicts of one key, plus the
  holes.  \<^const>\<open>rget_anti_sequence\<close> already folds exactly this list, so the
  \<open>prefix_form\<close> lemmas below are what let a prefix lemma about
  \<open>get_anti_sequence\<close> at ceiling \<open>wm - 1\<close> be cited here.\<close>

definition anti_gaps :: "nat list \<Rightarrow> tpset \<Rightarrow> nat list" where
  "anti_gaps pseq t = pseq @ tps_holes t"

lemma set_anti_gaps_holes:
  "set (anti_gaps pseq t) = set pseq \<union> {k. k \<le> tps_top t \<and> k \<notin> set_of t}"
  unfolding anti_gaps_def by (simp add: set_tps_holes)

lemma set_anti_gaps:
  assumes "set pseq = {k. (a, k) \<in> A}"
  shows "set (anti_gaps pseq t) = {k. (a, k) \<in> synth t A}"
  unfolding set_anti_gaps_holes assms by auto

lemma rget_anti_sequence_prefix_form:
  "rget_anti_sequence pseq t s
     = get_anti_sequence Temporal.Past (anti_gaps pseq t) s (Suc (tps_top t) - 1)"
  unfolding rget_anti_sequence_def anti_gaps_def by simp


section \<open>The anti-sequence over a completed SET, Future mode\<close>

text \<open>The \<^const>\<open>Temporal.Future\<close> twin of \<^const>\<open>rget_anti_sequence\<close>: the run
  goes DOWN from the anchor rather than up, so the break is the GREATEST break point below the
  anchor.  Folding the holes into the break list works for the same reason it does in the Past case,
  and the prefix ceiling now enters only through the \<open>Suc e < s\<close> guard, which is exactly the
  statement "the anchor sits more than one point above everything settled", i.e. the run is
  empty.\<close>

definition rget_anti_sequence_fut :: "nat list \<Rightarrow> tpset \<Rightarrow> nat \<Rightarrow> nat" where
  "rget_anti_sequence_fut gaps t s =
     get_anti_sequence Temporal.Future (gaps @ tps_holes t) s (tps_top t)"

lemma rget_anti_sequence_fut_prefix_form:
  "rget_anti_sequence_fut pseq t s
     = get_anti_sequence Temporal.Future (anti_gaps pseq t) s (Suc (tps_top t) - 1)"
  unfolding rget_anti_sequence_fut_def anti_gaps_def by simp

lemma get_anti_sequence_Future_above:
  "Suc e < s \<Longrightarrow> get_anti_sequence Temporal.Future gaps s e = s"
  by (simp add: get_anti_sequence_def)

lemma rget_anti_sequence_fut_le: "rget_anti_sequence_fut gaps t s \<le> s"
  unfolding rget_anti_sequence_fut_def by (rule get_anti_sequence_Future_le)

lemma rget_anti_sequence_fut_no_break:
  assumes le: "rget_anti_sequence_fut gaps t s \<le> k" and ks: "k < s"
  shows "k \<notin> set gaps \<and> k \<in> set_of t"
proof -
  have le': "get_anti_sequence Temporal.Future (gaps @ tps_holes t) s (tps_top t) \<le> k"
    using le unfolding rget_anti_sequence_fut_def .
  have nb: "k \<notin> set (gaps @ tps_holes t)"
    by (rule get_anti_sequence_Future_no_break[OF le' ks])
  have g: "k \<notin> set gaps" and h: "k \<notin> set (tps_holes t)" using nb by simp_all
  have sle: "\<not> Suc (tps_top t) < s"
  proof
    assume A: "Suc (tps_top t) < s"
    have "get_anti_sequence Temporal.Future (gaps @ tps_holes t) s (tps_top t) = s"
      by (rule get_anti_sequence_Future_above[OF A])
    thus False using le' ks by simp
  qed
  have ktop: "k \<le> tps_top t" using ks sle by simp
  have "k \<in> set_of t" using h ktop unfolding set_tps_holes by simp
  thus ?thesis using g by blast
qed

lemma rget_anti_sequence_fut_complete:
  assumes nb: "\<And>k. q \<le> k \<Longrightarrow> k < s \<Longrightarrow> k \<notin> set gaps \<and> k \<in> set_of t"
  shows "rget_anti_sequence_fut gaps t s \<le> q"
proof (cases "s \<le> q")
  case True
  have "rget_anti_sequence_fut gaps t s \<le> s" by (rule rget_anti_sequence_fut_le)
  thus ?thesis using True by simp
next
  case False
  hence qs: "q < s" by simp
  have pin: "s - 1 \<in> set_of t" using nb[of "s - 1"] qs by simp
  have "s - 1 \<le> tps_top t" by (rule tps_top_ge[OF pin])
  hence sf: "\<not> Suc (tps_top t) < s" using qs by linarith
  have nb': "k \<notin> set (gaps @ tps_holes t)" if a: "q \<le> k" and b: "k < s" for k
  proof -
    have g: "k \<notin> set gaps" and hin: "k \<in> set_of t" using nb[OF a b] by blast+
    have "k \<notin> set (tps_holes t)" using hin unfolding set_tps_holes by simp
    thus ?thesis using g by simp
  qed
  show ?thesis unfolding rget_anti_sequence_fut_def
    by (rule get_anti_sequence_Future_complete[OF sf nb'])
qed

lemma rget_anti_sequence_fut_maximal:
  "rget_anti_sequence_fut gaps t s = 0
   \<or> rget_anti_sequence_fut gaps t s - 1 \<in> set gaps
   \<or> rget_anti_sequence_fut gaps t s - 1 \<notin> set_of t"
proof -
  let ?r = "rget_anti_sequence_fut gaps t s"
  have disj: "?r = 0 \<or> ?r - 1 \<in> set (gaps @ tps_holes t) \<or> Suc (tps_top t) < s"
    unfolding rget_anti_sequence_fut_def by (rule get_anti_sequence_Future_maximal)
  show ?thesis using disj
  proof (elim disjE)
    assume "?r = 0" thus ?thesis by blast
  next
    assume A: "?r - 1 \<in> set (gaps @ tps_holes t)"
    have "?r - 1 \<in> set gaps \<or> ?r - 1 \<in> set (tps_holes t)" using A by simp
    thus ?thesis unfolding set_tps_holes by blast
  next
    assume A: "Suc (tps_top t) < s"
    have re: "?r = s" unfolding rget_anti_sequence_fut_def
      by (rule get_anti_sequence_Future_above[OF A])
    have "tps_top t < ?r - 1" unfolding re using A by simp
    hence "?r - 1 \<notin> set_of t" by (rule above_tps_top)
    thus ?thesis by blast
  qed
qed

text \<open>The characterisation in the form the specification asks for, the Future twin of
  \<open>rget_anti_sequence_spec\<close>: the run BELOW an anchor is exactly the interval of
  time-points that are settled and carry no alpha verdict.\<close>



section \<open>The helpers, threaded on the completed set\<close>

text \<open>Each is the prefix helper at the WIDENED channel: the break list becomes
  \<^const>\<open>anti_gaps\<close> and the scalar ceiling becomes \<open>Suc (tps_top t) - 1\<close>.  Stating
  them this way rather than re-deriving each body is deliberate -- it is what makes every prefix
  lemma about the helper citable here -- and each comes with the unfolded form, which is where the
  anchor-dependent ceiling becomes visible: what governs the run above (below) an anchor is the
  first hole above (below) THAT anchor, not a global scalar.

  \<open>tp\<close> is DROPPED from \<^const>\<open>neg_comp_res\<close> and
  \<^const>\<open>neg_compute_results\<close>: it is a dead parameter in both bodies, and on the range wire
  the alpha-claim branch has no natural index to supply.\<close>

definition ranti_pseq_fn_sat :: "Sat \<Rightarrow> nat list \<Rightarrow> tpset \<Rightarrow> Sat" where
  "ranti_pseq_fn_sat sat pseq t =
     anti_pseq_fn_sat Temporal.Past sat (anti_gaps pseq t) (Suc (tps_top t) - 1)"

lemma ranti_pseq_fn_sat_eq:
  "ranti_pseq_fn_sat sat pseq t = Sat (lowest_tp sat) (highest_tp sat)
     (max (seq sat) (rget_anti_sequence pseq t (highest_tp sat)))
     (lowest_out sat) (highest_out sat)"
  unfolding ranti_pseq_fn_sat_def rget_anti_sequence_def anti_gaps_def
  by (cases sat) (simp add: anti_pseq_fn_sat_def Let_def)

definition ranti_pseq_fn_seq :: "Seq \<Rightarrow> nat list \<Rightarrow> tpset \<Rightarrow> Seq" where
  "ranti_pseq_fn_seq sv pseq t =
     anti_pseq_fn_seq Temporal.Past sv (anti_gaps pseq t) (Suc (tps_top t) - 1)"

lemma ranti_pseq_fn_seq_eq:
  "ranti_pseq_fn_seq sv pseq t = Seq (beta_tp sv) (rget_anti_sequence pseq t (beta_tp sv))"
  unfolding ranti_pseq_fn_seq_def rget_anti_sequence_def anti_gaps_def
  by (cases sv) (simp add: anti_pseq_fn_seq_def)

definition rneg_comp_res ::
  "Sats \<Rightarrow> obs_seq \<Rightarrow> \<I> \<Rightarrow> nat list \<Rightarrow> tpset \<Rightarrow> (Sats \<times> nat list)" where
  "rneg_comp_res sats obs I pseq t =
     neg_comp_res Temporal.Past 0 sats obs I (anti_gaps pseq t) (Suc (tps_top t) - 1)"

lemma rneg_comp_res_eq:
  "rneg_comp_res sats obs I pseq t =
     update_sats_time Temporal.Past
       (Sats (map (\<lambda>s. ranti_pseq_fn_sat s pseq t) (active sats))
             (map (\<lambda>sv. ranti_pseq_fn_seq sv pseq t) (parked sats))) obs I"
  unfolding rneg_comp_res_def ranti_pseq_fn_sat_def ranti_pseq_fn_seq_def
  by (simp add: neg_comp_res_def Let_def)

text \<open>\<^bold>\<open>The Future helper is NOT the Past helper with the run reversed, and anyone reading
  the two chains side by side will assume it is.\<close>  Compare the two unfolded forms below.  The
  Past helper takes \<open>max (seq sat) (rget_anti_sequence \<dots>)\<close>, an unconditional
  \<^const>\<open>max\<close> which \<open>anti_run_extends\<close> collapses by proving the second argument
  dominates.  The Future helper takes a two-disjunct GUARD,
  \<open>lowest_tp sat < mval \<or> Suc (tps_top t) < lowest_tp sat\<close>, and on the guarded branch
  returns \<open>seq sat\<close> UNCHANGED.  There is nothing to collapse: the anchor may sit below the
  garbage-collection floor, or more than one point above everything settled, and in either case the
  stored sequence stands.  This is the same extra structure the Future fork carries in
  \<open>insert_neg_beta_fut\<close>, here live in the helper itself.

  \<^bold>\<open>What the consumer needs, traced rather than guessed.\<close>
  \<open>update_sat_seq_extend_wf_fut\<close>  (prefix development) cites the two extend lemmas at
  :4068 and :4070, so the EXACT value is required and a weak \<open>\<le>\<close> bound will not do.  But
  it cites them with no guard hypothesis: the premises are the run, the break-list invariant, and two
  ARITHMETIC side conditions \<open>m \<le> wm\<^sub>\<alpha>\<close> and \<open>wm\<^sub>\<alpha> \<le> i\<close>, from which the
  lemmas discharge the guard internally.  So the range twins take the exact conclusion with
  \<open>m \<le> Suc (tps_top ta)\<close> as the surviving side condition, and the second one is free:
  it is \<open>tps_top ta \<le> tps_top ta'\<close>, which the range track already has from
  \<open>set_of ta \<subseteq> set_of ta'\<close>.  Neither a guard hypothesis nor a weakened bound is
  the right shape, which is why this was worth tracing.\<close>

definition ranti_pseq_fn_sat_fut :: "nat \<Rightarrow> Sat \<Rightarrow> nat list \<Rightarrow> tpset \<Rightarrow> Sat" where
  "ranti_pseq_fn_sat_fut mval sat pseq t =
     anti_pseq_fn_sat_fut mval (Suc (tps_top t)) sat (anti_gaps pseq t)"

lemma ranti_pseq_fn_sat_fut_eq:
  "ranti_pseq_fn_sat_fut mval sat pseq t = Sat (lowest_tp sat) (highest_tp sat)
     (if lowest_tp sat < mval \<or> Suc (tps_top t) < lowest_tp sat then seq sat
      else rget_anti_sequence_fut pseq t (lowest_tp sat))
     (lowest_out sat) (highest_out sat)"
  unfolding ranti_pseq_fn_sat_fut_def rget_anti_sequence_fut_def anti_gaps_def
  by (simp add: anti_pseq_fn_sat_fut_def)

definition ranti_pseq_fn_seq_fut :: "Seq \<Rightarrow> nat list \<Rightarrow> tpset \<Rightarrow> Seq" where
  "ranti_pseq_fn_seq_fut sv pseq t =
     anti_pseq_fn_seq_fut (Suc (tps_top t)) sv (anti_gaps pseq t)"

lemma ranti_pseq_fn_seq_fut_eq:
  "ranti_pseq_fn_seq_fut sv pseq t =
     Seq (beta_tp sv) (if Suc (tps_top t) < beta_tp sv then beta_tp sv
                       else rget_anti_sequence_fut pseq t (beta_tp sv))"
  unfolding ranti_pseq_fn_seq_fut_def rget_anti_sequence_fut_def anti_gaps_def
  by (simp add: anti_pseq_fn_seq_fut_def)

definition rneg_comp_res_fut ::
  "nat \<Rightarrow> Sats \<Rightarrow> obs_seq \<Rightarrow> \<I> \<Rightarrow> nat list \<Rightarrow> tpset \<Rightarrow> (Sats \<times> nat list)" where
  "rneg_comp_res_fut mval sats obs I pseq t =
     neg_comp_res_fut mval (Suc (tps_top t)) 0 sats obs I (anti_gaps pseq t)"

lemma rneg_comp_res_fut_eq:
  "rneg_comp_res_fut mval sats obs I pseq t =
     update_sats_time Temporal.Future
       (Sats (map (\<lambda>s. ranti_pseq_fn_sat_fut mval s pseq t) (active sats))
             (map (\<lambda>sv. ranti_pseq_fn_seq_fut sv pseq t) (parked sats))) obs I"
  unfolding rneg_comp_res_fut_def ranti_pseq_fn_sat_fut_def ranti_pseq_fn_seq_fut_def
  by (simp add: neg_comp_res_fut_def Let_def)

text \<open>\<^bold>\<open>The two real forks.\<close>  \<^const>\<open>neg_compute_results\<close> reads
  \<open>pseq\<close> out of the mapping and writes it back, so the hole-folding has to happen INSIDE it:
  the computation runs on \<^const>\<open>anti_gaps\<close> while the state keeps the un-augmented
  \<open>pseq\<close>.  That asymmetry is forced, not stylistic -- \<open>pseq\<close> is pinned to the REAL
  alpha verdicts by \<^const>\<open>rwf_negi_gc\<close>, and the augmentation is not invertible (an alpha
  verdict at an unsettled point IS a hole), so there is no way to run the prefix function on an
  augmented mapping and strip the augmentation afterwards.\<close>

definition rneg_compute_results ::
  "obs_seq \<Rightarrow> \<I> \<Rightarrow> tpset \<Rightarrow> ('a list \<times> 'a list list) list
   \<Rightarrow> 'a \<alpha>_\<beta>_mapping \<Rightarrow> 'a \<alpha>_\<beta>_mapping \<times> ('a list \<times> nat list) list" where
  "rneg_compute_results obs_seq I t back_index mapping = (
   let
    \<alpha>s = back_index_all_\<alpha> back_index;
    res = map (\<lambda>\<alpha>. case mapping \<alpha> of None \<Rightarrow> undefined | Some (inner, pseq) \<Rightarrow> (let
          \<beta>s = back_index_all_\<beta> \<alpha> back_index;
          new_inner = map (\<lambda>\<beta>. (case inner \<beta> of
                     None \<Rightarrow> (Sats [] [], [])
                   | Some sats \<Rightarrow> rneg_comp_res sats obs_seq I pseq t)) \<beta>s;
          new_sats = map fst new_inner;
          outputs = zip \<beta>s (map snd new_inner);
          mapping' = map_of (zip \<beta>s new_sats)
         in ((mapping', pseq), outputs))) \<alpha>s;
    new_mappings = map fst res;
    aggr_output = concat (map snd res)
   in
    ((map_of (zip \<alpha>s new_mappings)), aggr_output))"

definition rneg_compute_results_fut ::
  "nat \<Rightarrow> obs_seq \<Rightarrow> \<I> \<Rightarrow> tpset \<Rightarrow> ('a list \<times> 'a list list) list
   \<Rightarrow> 'a \<alpha>_\<beta>_mapping \<Rightarrow> 'a \<alpha>_\<beta>_mapping \<times> ('a list \<times> nat list) list" where
  "rneg_compute_results_fut mval obs_seq I t back_index mapping = (
   let
    \<alpha>s = back_index_all_\<alpha> back_index;
    res = map (\<lambda>\<alpha>. case mapping \<alpha> of None \<Rightarrow> undefined | Some (inner, pseq) \<Rightarrow> (let
          \<beta>s = back_index_all_\<beta> \<alpha> back_index;
          new_inner = map (\<lambda>\<beta>. (case inner \<beta> of
                     None \<Rightarrow> (Sats [] [], [])
                   | Some sats \<Rightarrow> rneg_comp_res_fut mval sats obs_seq I pseq t)) \<beta>s;
          new_sats = map fst new_inner;
          outputs = zip \<beta>s (map snd new_inner);
          mapping' = map_of (zip \<beta>s new_sats)
         in ((mapping', pseq), outputs))) \<alpha>s;
    new_mappings = map fst res;
    aggr_output = concat (map snd res)
   in
    ((map_of (zip \<alpha>s new_mappings)), aggr_output))"

text \<open>The two bookkeeping lemmas, the twins of \<open>neg_compute_results_dom\<close> and
  \<open>_lookup\<close>.  Every preservation proof consumes exactly these: the domain is unchanged, and a
  lookup exposes the per-beta computation.\<close>

lemma rneg_compute_results_dom:
  "(fst (rneg_compute_results obs' I t back_index sats_seqs) \<alpha>_key = None)
     = (\<alpha>_key \<notin> fst ` set back_index)"
  by (simp add: rneg_compute_results_def Let_def map_of_zip_map set_back_index_all_\<alpha>)

lemma rneg_compute_results_lookup:
  assumes a: "sats_seqs \<alpha>_key = Some (inner, pseq)" and m: "\<alpha>_key \<in> fst ` set back_index"
  shows "fst (rneg_compute_results obs' I t back_index sats_seqs) \<alpha>_key
       = Some (map_of (zip (back_index_all_\<beta> \<alpha>_key back_index)
              (map (\<lambda>\<beta>. fst (case inner \<beta> of None \<Rightarrow> (Sats [] [], [])
                              | Some sats \<Rightarrow> rneg_comp_res sats obs' I pseq t))
                   (back_index_all_\<beta> \<alpha>_key back_index))), pseq)"
  using a m
  by (simp add: rneg_compute_results_def Let_def map_of_zip_map set_back_index_all_\<alpha> comp_def)

lemma rneg_compute_results_fut_dom:
  "(fst (rneg_compute_results_fut mval obs' I t back_index sats_seqs) \<alpha>_key = None)
     = (\<alpha>_key \<notin> fst ` set back_index)"
  by (simp add: rneg_compute_results_fut_def Let_def map_of_zip_map set_back_index_all_\<alpha>)

lemma rneg_compute_results_fut_lookup:
  assumes a: "sats_seqs \<alpha>_key = Some (inner, pseq)" and m: "\<alpha>_key \<in> fst ` set back_index"
  shows "fst (rneg_compute_results_fut mval obs' I t back_index sats_seqs) \<alpha>_key
       = Some (map_of (zip (back_index_all_\<beta> \<alpha>_key back_index)
              (map (\<lambda>\<beta>. fst (case inner \<beta> of None \<Rightarrow> (Sats [] [], [])
                              | Some sats \<Rightarrow> rneg_comp_res_fut mval sats obs' I pseq t))
                   (back_index_all_\<beta> \<alpha>_key back_index))), pseq)"
  using a m
  by (simp add: rneg_compute_results_fut_def Let_def map_of_zip_map set_back_index_all_\<alpha> comp_def)

text \<open>The beta-arrival forks.  Same shape: the anti-run endpoint is computed on the augmented
  break list, the stored \<open>pseq\<close> is the real one.\<close>

definition insert_neg_beta ::
  "'a list \<Rightarrow> 'a list \<Rightarrow> tp \<Rightarrow> \<I> \<Rightarrow> obs_seq \<Rightarrow> tpset \<Rightarrow> 'a \<alpha>_\<beta>_mapping
   \<Rightarrow> 'a \<alpha>_\<beta>_mapping \<times> nat list" where
  "insert_neg_beta \<alpha>_key \<beta>_key tp I obs t mapping = (
   case mapping \<alpha>_key of
     Some (inner_map, pseq) \<Rightarrow>
       (let seq_end = rget_anti_sequence pseq t tp;
            sats = (case inner_map \<beta>_key of Some sats \<Rightarrow> sats | None \<Rightarrow> Sats [] []);
            (sats', output) = insert_neg_beta_in_sats sats Temporal.Past tp I obs seq_end;
            new_mapping = mapping(\<alpha>_key \<mapsto> (inner_map(\<beta>_key \<mapsto> sats'), pseq))
        in (new_mapping, output))
   | None \<Rightarrow>
       (let seq_end = rget_anti_sequence [] t tp;
            (sats', output) = insert_neg_beta_in_sats (Sats [] []) Temporal.Past tp I obs seq_end;
            new_mapping = mapping(\<alpha>_key \<mapsto> ((Map.empty)(\<beta>_key \<mapsto> sats'), []))
        in (new_mapping, output)))"

definition insert_neg_beta_fut ::
  "'a list \<Rightarrow> 'a list \<Rightarrow> tp \<Rightarrow> \<I> \<Rightarrow> obs_seq \<Rightarrow> tpset \<Rightarrow> 'a \<alpha>_\<beta>_mapping
   \<Rightarrow> 'a \<alpha>_\<beta>_mapping \<times> nat list" where
  "insert_neg_beta_fut \<alpha>_key \<beta>_key tp I obs t mapping = (
   case mapping \<alpha>_key of
     Some (inner_map, pseq) \<Rightarrow>
       (let seq_end = (if Suc (tps_top t) < tp then tp else rget_anti_sequence_fut pseq t tp);
            sats = (case inner_map \<beta>_key of Some sats \<Rightarrow> sats | None \<Rightarrow> Sats [] []);
            (sats', output) = insert_neg_beta_in_sats sats Temporal.Future tp I obs seq_end;
            new_mapping = mapping(\<alpha>_key \<mapsto> (inner_map(\<beta>_key \<mapsto> sats'), pseq))
        in (new_mapping, output))
   | None \<Rightarrow>
       (let seq_end = (if Suc (tps_top t) < tp then tp else rget_anti_sequence_fut [] t tp);
            (sats', output) = insert_neg_beta_in_sats (Sats [] []) Temporal.Future tp I obs seq_end;
            new_mapping = mapping(\<alpha>_key \<mapsto> ((Map.empty)(\<beta>_key \<mapsto> sats'), []))
        in (new_mapping, output)))"

text \<open>The Future endpoint guard is the prefix guard at the widened channel and not a new decision:
  \<open>insert_neg_beta_fut\<close> tests \<open>wmi < tp\<close>, which at \<open>wmi\<close> instantiated to
  \<open>Suc (tps_top t)\<close> is the test below.  It is also redundant with what
  \<^const>\<open>rget_anti_sequence_fut\<close> computes, and the lemma records that -- kept in the
  definition only so the fork matches its ancestor line for line.\<close>

lemma rget_anti_sequence_fut_above:
  "Suc (tps_top t) < tp \<Longrightarrow> rget_anti_sequence_fut pseq t tp = tp"
  unfolding rget_anti_sequence_fut_def by (rule get_anti_sequence_Future_above)


section \<open>The two operators\<close>

text \<open>\<^bold>\<open>One mode-parametric invariant, two operator machines\<close> -- the prefix structure,
  kept.  Both are the prefix operator with three changes and only three:

  \<^item> the channel carrier is \<open>dn :: 2 \<Rightarrow> tpset\<close>, and the anti-run ceiling is the
    ALPHA channel's completed set \<open>dn 1\<close> rather than the scalar \<open>f 1 - 1\<close>;
  \<^item> the trigger for garbage collection moves from the deleted prefix wire's \<open>Adv\<close> to
    \<^const>\<open>Cmp\<close>, with the frontier the prefix floor \<^const>\<open>hull_of\<close> of the
    completed sets -- collection is MANDATORY, a claim must still collect;
  \<^item> the completion channel: BOTH operators now announce, each through the SAME derived view its
    positive counterpart uses (\<^const>\<open>since_ok\<close>, Since.thy, and
    \<^const>\<open>until_ok\<close>, Until.thy), because the \<^const>\<open>compl_set\<close> clauses at
    \<^const>\<open>NegSince\<close> and \<^const>\<open>NegUntil\<close> are character-identical to the
    ones at \<^const>\<open>Since\<close> and \<^const>\<open>Until\<close>.

  \<^bold>\<open>What is NOT a change, and this is the point of the whole stage.\<close>  The alpha-claim
  branch EMITS VERDICTS.  That reads as new, and it is new relative to every other range operator,
  but it is not new relative to the prefix ancestor: \<open>neg_since_op\<close>'s \<open>Adv\<close> branch
  already calls \<^const>\<open>neg_compute_results\<close> when the advancing channel is the alpha one.
  Settling window points is what makes a negated verdict derivable, so the
  alpha-\<^const>\<open>Cmp\<close> branch is that same call with the WIDENED COMPLETED SET
  \<open>dn' 1\<close> in place of the advanced watermark.  \<^const>\<open>NegSince\<close> and
  \<^const>\<open>NegUntil\<close> are therefore the only operators in the development whose
  \<^const>\<open>oooverdicts\<close> grows on a claim.\<close>

primcorec neg_since_op ::
  "(2 \<Rightarrow> tpset) \<Rightarrow> ('a list \<Rightarrow> 'a list) \<Rightarrow> \<I> \<Rightarrow> obs_seq \<Rightarrow> (2 \<Rightarrow> nat list) \<Rightarrow>
   ('a list \<times> 'a list list) list \<Rightarrow> 'a \<alpha>_\<beta>_mapping \<Rightarrow> 'a binary_op" where
  "neg_since_op dn proj I obs attrs back_index sats = Op (\<lambda>ev. case ev of
     Val k i v \<Rightarrow>
       (if k = 1
        then (let bi = back_index_add_\<alpha> v back_index
              in ([], neg_since_op dn proj I obs attrs bi
                        (insert_neg_alpha v i obs I bi sats)))
        else (let ak = proj v;
                  bi = back_index_add_\<beta> ak v back_index;
                  (sats', out) = insert_neg_beta ak v i I obs (dn 1) sats
              in (map (\<lambda>j. oVal j
                      (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) out,
                  neg_since_op dn proj I obs attrs bi sats')))
   | TS i t \<Rightarrow>
       (let obs' = insert_into_obsseq i t obs;
            (sats', out) = rneg_compute_results obs' I (dn 1) back_index sats
        in (List.maps (\<lambda>(w, is). map (\<lambda>j. oVal j
                (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)) is) out
              @ range_claim (newly_since dn obs dn obs' I),
            neg_since_op dn proj I obs' attrs back_index sats'))
   | Cmp k lo hi \<Rightarrow>
       (let dn' = dn(k := tps_insert_range lo hi (dn k));
            m = min (hull_of (dn' 1)) (hull_of (dn' 2));
            (sats', out) = (if k = 1
                            then rneg_compute_results obs I (dn' 1) back_index sats
                            else (sats, []));
            (bi', sats'') = clean_up_temporal Temporal.Past (m - 1) I obs back_index sats'
        in (List.maps (\<lambda>(w, is). map (\<lambda>j. oVal j
                (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)) is) out
              @ range_claim (newly_since dn obs dn' obs I),
            neg_since_op dn' proj I obs attrs bi' sats'')))"

primcorec neg_until_op ::
  "(2 \<Rightarrow> tpset) \<Rightarrow> ('a list \<Rightarrow> 'a list) \<Rightarrow> \<I> \<Rightarrow> obs_seq \<Rightarrow> (2 \<Rightarrow> nat list) \<Rightarrow>
   ('a list \<times> 'a list list) list \<Rightarrow> 'a \<alpha>_\<beta>_mapping \<Rightarrow> 'a binary_op" where
  "neg_until_op dn proj I obs attrs back_index sats = Op (\<lambda>ev. case ev of
     Val k i v \<Rightarrow>
       (if k = 1
        then (let bi = back_index_add_\<alpha> v back_index
              in ([], neg_until_op dn proj I obs attrs bi
                        (insert_neg_alpha v i obs I bi sats)))
        else (let ak = proj v;
                  bi = back_index_add_\<beta> ak v back_index;
                  (sats', out) = insert_neg_beta_fut ak v i I obs (dn 1) sats
              in (map (\<lambda>j. oVal j
                      (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) out,
                  neg_until_op dn proj I obs attrs bi sats')))
   | TS i t \<Rightarrow>
       (let obs' = insert_into_obsseq i t obs;
            (sats', out) = rneg_compute_results_fut
              (wm_until_op I obs (min (hull_of (dn 1)) (hull_of (dn 2))) - 1)
              obs' I (dn 1) back_index sats
        in (List.maps (\<lambda>(w, is). map (\<lambda>j. oVal j
                (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)) is) out
              @ range_claim (newly_until dn obs dn obs' I),
            neg_until_op dn proj I obs' attrs back_index sats'))
   | Cmp k lo hi \<Rightarrow>
       (let dn' = dn(k := tps_insert_range lo hi (dn k));
            w = wm_until_op I obs (min (hull_of (dn' 1)) (hull_of (dn' 2)));
            (sats', out) = (if k = 1
                            then rneg_compute_results_fut
                                   (wm_until_op I obs (min (hull_of (dn 1)) (hull_of (dn 2))) - 1)
                                   obs I (dn' 1) back_index sats
                            else (sats, []));
            (bi', sats'') = clean_up_temporal_fut_reach (w - 1) I obs back_index sats'
        in (List.maps (\<lambda>(w, is). map (\<lambda>j. oVal j
                (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)) is) out
              @ range_claim (newly_until dn obs dn' obs I),
            neg_until_op dn' proj I obs attrs bi' sats'')))"


section \<open>Step equations\<close>

text \<open>Named so that no later proof unfolds a \<open>primcorec\<close> body.  The claim equations are
  the ones that carry the design decision, and they answer "what does an alpha claim do": it
  computes results at the WIDENED set, emits them, and only then collects.

  \<^bold>\<open>The output order on both emitting branches of BOTH operators is load-bearing, and more
  so than on the positive track.\<close>  \<open>since_op\<close>'s and \<open>until_op\<close>'s
  \<^const>\<open>Cmp\<close> branch emits a claim ALONE; here the alpha-claim branch emits verdicts AND
  a claim, and a single alpha claim can simultaneously settle a window point (releasing the negated
  verdict at \<open>i\<close>) and complete \<open>i\<close> itself.  \<^const>\<open>valid_outputs\<close>
  threads the announced set through the batch and checks a verdict against the PRE-claim set, so
  \<open>oooverdicts @ claim\<close> is legal and the reverse is not.  A reordering here fails the
  LEGALITY conjunct of \<open>step_ok\<close>, not the completion one.\<close>

lemma neg_since_op_Val_\<alpha>:
  "step (neg_since_op dn proj I obs attrs back_index sats) (Val 1 i v) =
     ([], let bi = back_index_add_\<alpha> v back_index
          in neg_since_op dn proj I obs attrs bi (insert_neg_alpha v i obs I bi sats))"
  by (simp add: Let_def)

lemma neg_since_op_Val_\<beta>:
  "k \<noteq> 1 \<Longrightarrow>
   step (neg_since_op dn proj I obs attrs back_index sats) (Val k i v) =
     (let ak = proj v;
          bi = back_index_add_\<beta> ak v back_index;
          (sats', out) = insert_neg_beta ak v i I obs (dn 1) sats
      in (map (\<lambda>j. oVal j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) out,
          neg_since_op dn proj I obs attrs bi sats'))"
  by (simp add: Let_def split_beta)

lemma neg_since_op_TS:
  "step (neg_since_op dn proj I obs attrs back_index sats) (TS i t) =
     (let obs' = insert_into_obsseq i t obs;
          (sats', out) = rneg_compute_results obs' I (dn 1) back_index sats
      in (List.maps (\<lambda>(w, is). map (\<lambda>j. oVal j
              (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)) is) out
            @ range_claim (newly_since dn obs dn obs' I),
          neg_since_op dn proj I obs' attrs back_index sats'))"
  by (simp add: Let_def split_beta)

lemma neg_since_op_Cmp:
  "step (neg_since_op dn proj I obs attrs back_index sats) (Cmp k lo hi) =
     (let dn' = dn(k := tps_insert_range lo hi (dn k));
          m = min (hull_of (dn' 1)) (hull_of (dn' 2));
          (sats', out) = (if k = 1
                          then rneg_compute_results obs I (dn' 1) back_index sats
                          else (sats, []));
          (bi', sats'') = clean_up_temporal Temporal.Past (m - 1) I obs back_index sats'
      in (List.maps (\<lambda>(w, is). map (\<lambda>j. oVal j
              (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)) is) out
            @ range_claim (newly_since dn obs dn' obs I),
          neg_since_op dn' proj I obs attrs bi' sats''))"
  by (simp add: Let_def split_beta)

lemma neg_until_op_Val_\<alpha>:
  "step (neg_until_op dn proj I obs attrs back_index sats) (Val 1 i v) =
     ([], let bi = back_index_add_\<alpha> v back_index
          in neg_until_op dn proj I obs attrs bi (insert_neg_alpha v i obs I bi sats))"
  by (simp add: Let_def)

lemma neg_until_op_Val_\<beta>:
  "k \<noteq> 1 \<Longrightarrow>
   step (neg_until_op dn proj I obs attrs back_index sats) (Val k i v) =
     (let ak = proj v;
          bi = back_index_add_\<beta> ak v back_index;
          (sats', out) = insert_neg_beta_fut ak v i I obs (dn 1) sats
      in (map (\<lambda>j. oVal j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) out,
          neg_until_op dn proj I obs attrs bi sats'))"
  by (simp add: Let_def split_beta)

lemma neg_until_op_TS:
  "step (neg_until_op dn proj I obs attrs back_index sats) (TS i t) =
     (let obs' = insert_into_obsseq i t obs;
          (sats', out) = rneg_compute_results_fut
            (wm_until_op I obs (min (hull_of (dn 1)) (hull_of (dn 2))) - 1)
            obs' I (dn 1) back_index sats
      in (List.maps (\<lambda>(w, is). map (\<lambda>j. oVal j
              (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)) is) out
            @ range_claim (newly_until dn obs dn obs' I),
          neg_until_op dn proj I obs' attrs back_index sats'))"
  by (simp add: Let_def split_beta)

lemma neg_until_op_Cmp:
  "step (neg_until_op dn proj I obs attrs back_index sats) (Cmp k lo hi) =
     (let dn' = dn(k := tps_insert_range lo hi (dn k));
          w = wm_until_op I obs (min (hull_of (dn' 1)) (hull_of (dn' 2)));
          (sats', out) = (if k = 1
                          then rneg_compute_results_fut
                                 (wm_until_op I obs (min (hull_of (dn 1)) (hull_of (dn 2))) - 1)
                                 obs I (dn' 1) back_index sats
                          else (sats, []));
          (bi', sats'') = clean_up_temporal_fut_reach (w - 1) I obs back_index sats'
      in (List.maps (\<lambda>(w, is). map (\<lambda>j. oVal j
              (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)) is) out
            @ range_claim (newly_until dn obs dn' obs I),
          neg_until_op dn' proj I obs attrs bi' sats''))"
  by (simp add: Let_def split_beta)


section \<open>What became of the old "no branch ever announces" block\<close>

text \<open>\<^bold>\<open>Nothing survives of it, and that is the point of the stage.\<close>  Both
  operators now emit \<^const>\<open>oCmp\<close> on their \<^const>\<open>TS\<close> and their
  \<^const>\<open>Cmp\<close> branch, so both emission-shape lemmas and everything derived from them
  (\<open>_no_claim\<close>, \<open>_step_legal\<close>, \<open>_steps_shape\<close>,
  \<open>_steps_silent\<close>, \<open>_steps_legal\<close>, \<open>_steps_completion_ok\<close>) became
  FALSE with the window-quantified \<^const>\<open>compl_set\<close> clauses and were DELETED rather than
  orphaned.  The two output-contract conjuncts they used to stand in for are now carried by the batch
  theorems in NegSince.thy and NegUntil.thy, exactly as on the positive track.\<close>

section \<open>Preservation at a FIXED completed set\<close>

text \<open>\<^bold>\<open>The triage, applied.\<close>  Three of the four events leave the completed sets
  ALONE -- an alpha verdict, a beta verdict, a timestamp -- and on those the synthesis bridge does
  the whole job: the absence argument is a fixed set, so the prefix lemma at
  \<open>ooov\<alpha> := synth ta ooov\<alpha>\<close> and \<open>wm\<^sub>\<alpha> := Suc (tps_top ta)\<close>
  IS the range lemma.  The one thing that has to be arranged by hand is the break list: the prefix
  lemmas want it to be the FULL verdict list of the set they are stated at, while the operator holds
  a garbage-collected \<open>pseq\<close>.  The prefix development solves that with
  \<open>live_pseq_above_eq\<close> -- collection only ever drops points below the frontier, and an
  anti-run starts at a LIVE anchor and goes up -- and \<open>anti_gaps_live_above_eq\<close> below is
  that argument with the holes carried along, which they survive because the hole set is not
  collected at all.

  \<^bold>\<open>What this does NOT cover, stated precisely because it is the residual.\<close>  The
  alpha-\<^const>\<open>Cmp\<close> branch WIDENS the completed set, and there the bridge fails: widening
  \<open>set_of ta \<subseteq> set_of ta'\<close> can FILL AN INTERIOR HOLE, and then
  \<open>synth ta ooov\<alpha>\<close> and \<open>synth ta' ooov\<alpha>\<close> are incomparable, so the two
  absent sets are not related by a frontier bump.  The prefix \<open>_extend\<close> family
  (\<open>wf_Sats_update_sats_time_live_extend\<close> and the four \<open>update_time_*_extend\<close>
  lemmas under it) is stated exactly for a frontier bump at a FIXED verdict set, so it is the one
  family that is not citable and has to be re-proved over the set.\<close>

text \<open>\<open>tp\<close> really is dead in both \<open>comp_res\<close> bodies, which is what lets the
  forks drop it; recorded rather than assumed.\<close>

lemma neg_comp_res_tp_irrelevant:
  "neg_comp_res mode tp sats obs I pseq \<alpha>f = neg_comp_res mode tp' sats obs I pseq \<alpha>f"
  by (simp add: neg_comp_res_def)


lemma finite_rsynth_key:
  assumes "finite {k. (a, k) \<in> A}"
  shows "finite {k. (a, k) \<in> synth ta A}"
proof (rule finite_subset[of _ "{k. (a, k) \<in> A} \<union> {.. tps_top ta}"])
  show "{k. (a, k) \<in> synth ta A} \<subseteq> {k. (a, k) \<in> A} \<union> {.. tps_top ta}" by auto
  show "finite ({k. (a, k) \<in> A} \<union> {.. tps_top ta})" using assms by simp
qed

text \<open>The collected break list and the full one agree above any LIVE anchor, holes included.
  This is \<open>live_pseq_above_eq\<close> with the hole component appended on both sides; the holes need
  no argument at all, since they are recomputed from the completed set and never collected.\<close>

lemma anti_gaps_live_above_eq:
  assumes wfobs: "wf_obs_seq obs"
      and lives: "live_tp m I obs s"
      and invlive: "set pseq = {k. (a, k) \<in> A \<and> live_tp m I obs k}"
      and setB: "set pseqB = {k. (a, k) \<in> synth ta A}"
  shows "{g \<in> set (anti_gaps pseq ta). s < g} = {g \<in> set pseqB. s < g}"
proof -
  have up: "{g \<in> set pseq. s < g} = {g. (a, g) \<in> A \<and> s < g}"
    by (rule live_pseq_above_eq[OF wfobs lives invlive])
  have "{g \<in> set (anti_gaps pseq ta). s < g}
      = {g \<in> set pseq. s < g} \<union> {g. g \<le> tps_top ta \<and> g \<notin> set_of ta \<and> s < g}"
    unfolding set_anti_gaps_holes by blast
  also have "\<dots> = {g. (a, g) \<in> A \<and> s < g} \<union> {g. g \<le> tps_top ta \<and> g \<notin> set_of ta \<and> s < g}"
    unfolding up ..
  also have "\<dots> = {g \<in> set pseqB. s < g}" unfolding setB by auto
  finally show ?thesis .
qed

text \<open>The timestamp branch, at the level the invariant consumes it.  The absence argument is the
  same set on both sides -- only \<open>obs\<close> moves -- so this is
  \<open>wf_Sats_Past_neg_comp_res\<close> cited at the widened channel, with the break list swapped for
  the full one by \<open>neg_comp_res_pseq_cong\<close>.  That is the prefix \<open>_gc\<close> proof
  verbatim in structure; only the two set identities are new.\<close>

lemma wf_Sats_Past_rneg_comp_res_gc:
  assumes wf:      "wf_Sats Temporal.Past m proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v sats"
      and amax:    "active_seq_maximal proj (absent (set_of ta) ooov\<alpha>) v sats"
      and pmax:    "parked_seq_maximal proj (absent (set_of ta) ooov\<alpha>) v sats"
      and invlive: "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> live_tp m I obs k}"
      and aalive:  "\<forall>s\<in>set (active sats). live_tp m I obs (highest_tp s)"
      and palive:  "\<forall>s\<in>set (parked sats). live_tp m I obs (beta_tp s)"
      and obs':    "obs' = insert_into_obsseq tp tsv obs"
      and wfobs:   "wf_obs_seq obs"
      and notlit:  "\<And>u. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp u"
      and tslo:    "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> tsv"
      and tshi:    "enat tsv \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and exJ:     "\<And>j. j < m \<Longrightarrow> snd (approximate_ts j obs) = enat (fst (approximate_ts j obs))"
      and exFr:    "0 < m \<Longrightarrow> snd (approximate_ts m obs) = enat (fst (approximate_ts m obs))"
  shows "wf_Sats Temporal.Past m proj I obs' (absent (set_of ta) ooov\<alpha>) ooov\<beta> v
           (fst (rneg_comp_res sats obs' I pseq ta))"
proof -
  define B where "B = synth ta ooov\<alpha>"
  have abs: "absent (set_of ta) ooov\<alpha> = absent_below (Suc (tps_top ta)) B"
    unfolding B_def by (rule absent_eq_absent_below_synth)
  have finA: "finite {k. (proj v, k) \<in> ooov\<alpha>}"
  proof (rule finite_subset[of _ "set pseq \<union> {0..<m}"])
    show "{k. (proj v, k) \<in> ooov\<alpha>} \<subseteq> set pseq \<union> {0..<m}"
      using invlive by (simp add: live_tp_def) fastforce
  qed simp
  have finB: "finite {k. (proj v, k) \<in> B}" unfolding B_def by (rule finite_rsynth_key[OF finA])
  define pseqB where "pseqB = sorted_list_of_set {k. (proj v, k) \<in> B}"
  have setB: "set pseqB = {k. (proj v, k) \<in> B}" unfolding pseqB_def using finB by simp
  have tpirr: "neg_comp_res Temporal.Past 0 sats obs' I (anti_gaps pseq ta) (Suc (tps_top ta) - 1)
             = neg_comp_res Temporal.Past tp sats obs' I (anti_gaps pseq ta) (Suc (tps_top ta) - 1)"
    by (rule neg_comp_res_tp_irrelevant)
  have eq: "rneg_comp_res sats obs' I pseq ta
          = neg_comp_res Temporal.Past tp sats obs' I pseqB (Suc (tps_top ta) - 1)"
    unfolding rneg_comp_res_def tpirr
  proof (rule neg_comp_res_pseq_cong)
    show "\<forall>s\<in>set (active sats).
            {g \<in> set (anti_gaps pseq ta). highest_tp s < g} = {g \<in> set pseqB. highest_tp s < g}"
    proof
      fix s assume s: "s \<in> set (active sats)"
      have lv: "live_tp m I obs (highest_tp s)" using aalive s by blast
      show "{g \<in> set (anti_gaps pseq ta). highest_tp s < g} = {g \<in> set pseqB. highest_tp s < g}"
        by (rule anti_gaps_live_above_eq[OF wfobs lv invlive setB[unfolded B_def]])
    qed
    show "\<forall>sv\<in>set (parked sats).
            {g \<in> set (anti_gaps pseq ta). beta_tp sv < g} = {g \<in> set pseqB. beta_tp sv < g}"
    proof
      fix sv assume s: "sv \<in> set (parked sats)"
      have lv: "live_tp m I obs (beta_tp sv)" using palive s by blast
      show "{g \<in> set (anti_gaps pseq ta). beta_tp sv < g} = {g \<in> set pseqB. beta_tp sv < g}"
        by (rule anti_gaps_live_above_eq[OF wfobs lv invlive setB[unfolded B_def]])
    qed
  qed
  show ?thesis
    unfolding abs eq
    by (rule wf_Sats_Past_neg_comp_res[OF wf[unfolded abs] amax[unfolded abs] pmax[unfolded abs]
             setB obs' wfobs notlit tslo tshi exJ exFr])
qed

text \<open>The beta-arrival branch, same route: the run endpoint the fork computes is the prefix run
  endpoint at the widened channel, so \<open>wf_Sats_Past_insert_neg_beta_in_sats\<close> applies as it
  stands.\<close>

lemma wf_Sats_Past_insert_neg_beta_in_sats_gc:
  assumes wf:      "wf_Sats Temporal.Past m proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v sats"
      and invlive: "set pseq = {j. (proj v, j) \<in> ooov\<alpha> \<and> live_tp m I obs j}"
      and wfobs:   "wf_obs_seq obs"
      and livei:   "live_tp m I obs i"
  shows "wf_Sats Temporal.Past m proj I obs (absent (set_of ta) ooov\<alpha>) (insert (v, i) ooov\<beta>) v
           (fst (insert_neg_beta_in_sats sats Temporal.Past i I obs (rget_anti_sequence pseq ta i)))"
proof -
  define B where "B = synth ta ooov\<alpha>"
  have abs: "absent (set_of ta) ooov\<alpha> = absent_below (Suc (tps_top ta)) B"
    unfolding B_def by (rule absent_eq_absent_below_synth)
  have finA: "finite {j. (proj v, j) \<in> ooov\<alpha>}"
  proof (rule finite_subset[of _ "set pseq \<union> {0..<m}"])
    show "{j. (proj v, j) \<in> ooov\<alpha>} \<subseteq> set pseq \<union> {0..<m}"
      using invlive by (simp add: live_tp_def) fastforce
  qed simp
  have finB: "finite {j. (proj v, j) \<in> B}" unfolding B_def by (rule finite_rsynth_key[OF finA])
  define pseqB where "pseqB = sorted_list_of_set {j. (proj v, j) \<in> B}"
  have setB: "set pseqB = {j. (proj v, j) \<in> B}" unfolding pseqB_def using finB by simp
  have distB: "distinct pseqB" unfolding pseqB_def by simp
  have above: "{g \<in> set (anti_gaps pseq ta). i < g} = {g \<in> set pseqB. i < g}"
    by (rule anti_gaps_live_above_eq[OF wfobs livei invlive setB[unfolded B_def]])
  have sendeq: "rget_anti_sequence pseq ta i
              = get_anti_sequence Temporal.Past pseqB i (Suc (tps_top ta) - 1)"
    unfolding rget_anti_sequence_prefix_form
    by (rule get_anti_sequence_Past_set_above_cong[OF above])
  show ?thesis
    unfolding abs sendeq
    by (rule wf_Sats_Past_insert_neg_beta_in_sats[OF wf[unfolded abs] setB distB wfobs livei])
qed

section \<open>The invariant is preserved by the timestamp branch\<close>

text \<open>\<^bold>\<open>The range twin of \<open>wf_negi_gc_neg_compute_results\<close>, and the shape of the
  saving.\<close>  The proof is the prefix proof with three substitutions and nothing else: the two
  \<open>f\<close> conjuncts are gone because \<^const>\<open>rwf_negi_gc\<close> has no watermark map, the
  bookkeeping goes through the fork's own \<open>dom\<close>/\<open>lookup\<close> pair, and the ONE place
  the absence argument is consumed -- the per-beta call -- goes through
  \<open>wf_Sats_Past_rneg_comp_res_gc\<close> instead of its prefix ancestor.  Everything else is
  mapping algebra that never looks at the absent set, which is why re-proving it is transcription
  rather than reasoning.\<close>

lemma rwf_negi_gc_rneg_compute_results:
  assumes wf:      "rwf_negi_gc Temporal.Past m dn ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs
                      back_index sats_seqs"
      and obs':    "obs' = insert_into_obsseq tp tsv obs"
      and notlit:  "\<And>u. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp u"
      and tslo:    "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> tsv"
      and tshi:    "enat tsv \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and seqmax:  "\<forall>\<alpha>_key inner pseq \<beta>_key sats.
                      sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow>
                      active_seq_maximal proj (absent (set_of (dn (1 :: 2))) ooov\<alpha>) \<beta>_key sats"
      and pseqmax: "\<forall>\<alpha>_key inner pseq \<beta>_key sats.
                      sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow>
                      parked_seq_maximal proj (absent (set_of (dn (1 :: 2))) ooov\<alpha>) \<beta>_key sats"
      and exJ:     "\<And>j. j < m \<Longrightarrow> snd (approximate_ts j obs) = enat (fst (approximate_ts j obs))"
      and exFr:    "0 < m \<Longrightarrow> snd (approximate_ts m obs) = enat (fst (approximate_ts m obs))"
      and Sobs:    "wf_obs_seq obs"
  shows "rwf_negi_gc Temporal.Past m dn ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs' attrs back_index
           (fst (rneg_compute_results obs' I (dn (1 :: 2)) back_index sats_seqs))"
proof -
  let ?ss' = "fst (rneg_compute_results obs' I (dn (1 :: 2)) back_index sats_seqs)"
  from wf[unfolded rwf_negi_gc_unfold]
  have S3: "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)"
   and S5: "attrs (1 :: 2) = fv_tra \<alpha>" and S6: "attrs (2 :: 2) = fv_tra \<beta>"
   and BI1: "\<forall>(a, bs)\<in>set back_index. \<forall>b\<in>set bs. a = proj b"
   and DBA: "distinct (back_index_all_\<alpha> back_index)" by blast+
  have Sobs': "wf_obs_seq obs'"
    unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF Sobs notlit tslo tshi])
  have liveq: "\<And>k. live_tp m I obs' k = live_tp m I obs k"
    unfolding obs' by (rule live_tp_obs_insert_eq[OF Sobs notlit tslo tshi exJ exFr])
  from wf[unfolded rwf_negi_gc_unfold] have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
          wf_Sats Temporal.Past m proj I obs (absent (set_of (dn (1 :: 2))) ooov\<alpha>) ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
        \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index
              \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i} = {}"
    by meson
  have PK': "\<forall>\<alpha>_key \<beta>_key. case ?ss' \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
          wf_Sats Temporal.Past m proj I obs' (absent (set_of (dn (1 :: 2))) ooov\<alpha>) ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
        \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs' i})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index
              \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs' i} = {}"
  proof (intro allI)
    fix \<alpha>_key \<beta>_key
    show "case ?ss' \<alpha>_key of
        Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
          Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
            wf_Sats Temporal.Past m proj I obs' (absent (set_of (dn (1 :: 2))) ooov\<alpha>) ooov\<beta> \<beta>_key sats
        | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
          \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
          \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs' i})
      | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index
                \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs' i} = {}"
    proof (cases "sats_seqs \<alpha>_key")
      case None
      have nbi: "\<alpha>_key \<notin> fst ` set back_index"
       and empty\<alpha>: "{i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i} = {}"
        using PKin[rule_format, of \<alpha>_key \<beta>_key] None by auto
      have ssN: "?ss' \<alpha>_key = None" using nbi by (simp add: rneg_compute_results_dom)
      have empty\<alpha>': "{i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs' i} = {}"
        using empty\<alpha> liveq by simp
      show ?thesis using ssN nbi empty\<alpha>' by simp
    next
      case (Some a)
      obtain inner pseq where sq: "sats_seqs \<alpha>_key = Some (inner, pseq)"
        using Some by (cases a) auto
      have vkey: "distinct pseq \<and> (case inner \<beta>_key of
          Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
            wf_Sats Temporal.Past m proj I obs (absent (set_of (dn (1 :: 2))) ooov\<alpha>) ooov\<beta> \<beta>_key sats
        | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
          \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
          \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i})"
        using PKin[rule_format, of \<alpha>_key \<beta>_key] sq by simp
      have m\<alpha>: "\<alpha>_key \<in> fst ` set back_index" using vkey by simp
      have domin: "set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner" using vkey by simp
      have pseqlive: "set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i}" using vkey by simp
      define inn where "inn = map_of (zip (back_index_all_\<beta> \<alpha>_key back_index)
              (map (\<lambda>\<beta>. fst (case inner \<beta> of None \<Rightarrow> (Sats [] [], [])
                              | Some sats \<Rightarrow> rneg_comp_res sats obs' I pseq (dn (1 :: 2))))
                   (back_index_all_\<beta> \<alpha>_key back_index)))"
      have look: "?ss' \<alpha>_key = Some (inn, pseq)"
        unfolding inn_def
        by (rule rneg_compute_results_lookup[where sats_seqs = sats_seqs and \<alpha>_key = \<alpha>_key
                   and obs' = obs' and I = I and t = "dn (1 :: 2)", OF sq m\<alpha>])
      have dominn: "dom inn = set (back_index_all_\<beta> \<alpha>_key back_index)"
        by (auto simp: inn_def map_of_zip_map dom_def split: if_splits)
      have pseqlive': "set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs' i}"
        using pseqlive liveq by simp
      have innerc: "case inn \<beta>_key of
          Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
            wf_Sats Temporal.Past m proj I obs' (absent (set_of (dn (1 :: 2))) ooov\<alpha>) ooov\<beta> \<beta>_key sats
        | None \<Rightarrow> True"
      proof (cases "\<beta>_key \<in> set (back_index_all_\<beta> \<alpha>_key back_index)")
        case True
        have bindom: "\<beta>_key \<in> dom inner" using True domin by simp
        then obtain sats0 where issome: "inner \<beta>_key = Some sats0" by auto
        have iv: "inn \<beta>_key = Some (fst (rneg_comp_res sats0 obs' I pseq (dn (1 :: 2))))"
          unfolding inn_def using True issome by (simp add: map_of_zip_map)
        have \<beta>in: "\<beta>_key \<in> fst ` ooov\<beta>" and p\<beta>: "\<alpha>_key = proj \<beta>_key"
          and wfs: "wf_Sats Temporal.Past m proj I obs (absent (set_of (dn (1 :: 2))) ooov\<alpha>)
                      ooov\<beta> \<beta>_key sats0"
          using vkey issome by (auto split: option.splits)
        have sm: "active_seq_maximal proj (absent (set_of (dn (1 :: 2))) ooov\<alpha>) \<beta>_key sats0"
          by (rule seqmax[rule_format, OF sq issome])
        have pm: "parked_seq_maximal proj (absent (set_of (dn (1 :: 2))) ooov\<alpha>) \<beta>_key sats0"
          by (rule pseqmax[rule_format, OF sq issome])
        have aal: "\<forall>s\<in>set (active sats0). live_tp m I obs (highest_tp s)"
          using wfs by (simp add: wf_Sats_Past_def)
        have pal: "\<forall>s\<in>set (parked sats0). live_tp m I obs (beta_tp s)"
          using wfs by (simp add: wf_Sats_Past_def)
        have iv2: "set pseq = {k. (proj \<beta>_key, k) \<in> ooov\<alpha> \<and> live_tp m I obs k}"
          using pseqlive p\<beta> by simp
        have wfnew: "wf_Sats Temporal.Past m proj I obs' (absent (set_of (dn (1 :: 2))) ooov\<alpha>)
                       ooov\<beta> \<beta>_key (fst (rneg_comp_res sats0 obs' I pseq (dn (1 :: 2))))"
          by (rule wf_Sats_Past_rneg_comp_res_gc[OF wfs sm pm iv2 aal pal obs' Sobs
                     notlit tslo tshi exJ exFr])
        show ?thesis unfolding iv using \<beta>in p\<beta> wfnew by simp
      next
        case False
        have "inn \<beta>_key = None" unfolding inn_def using False by (simp add: map_of_zip_map)
        thus ?thesis by simp
      qed
      have "distinct pseq \<and> (case inn \<beta>_key of
          Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
            wf_Sats Temporal.Past m proj I obs' (absent (set_of (dn (1 :: 2))) ooov\<alpha>) ooov\<beta> \<beta>_key sats
        | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
          \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inn
          \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs' i})"
        using vkey innerc m\<alpha> dominn pseqlive' by simp
      thus ?thesis unfolding look by simp
    qed
  qed
  have OLDdt: "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> live_tp m I obs j \<longrightarrow>
       (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats)"
    using wf[unfolded rwf_negi_gc_unfold] by auto
  have NEW': "\<forall>b j. (b, j) \<in> ooov\<beta>
       \<and> (if Temporal.Past = Temporal.Future then m \<le> j else live_tp m I obs' j) \<longrightarrow>
       (\<exists>inner pseq sats. ?ss' (proj b) = Some (inner, pseq) \<and> inner b = Some sats)"
  proof (intro allI impI, elim conjE)
    fix b j assume bj: "(b, j) \<in> ooov\<beta>"
      and aj0: "(if Temporal.Past = Temporal.Future then m \<le> j else live_tp m I obs' j)"
    have aj: "live_tp m I obs' j" using aj0 by simp
    have aj_obs: "live_tp m I obs j" using aj liveq by simp
    from OLDdt bj aj_obs obtain inner_b pseq_b sats_b where
      sqb: "sats_seqs (proj b) = Some (inner_b, pseq_b)" and innb: "inner_b b = Some sats_b" by blast
    have m\<alpha>b: "proj b \<in> fst ` set back_index" using PKin[rule_format, of "proj b" b] sqb by simp
    have domb: "set (back_index_all_\<beta> (proj b) back_index) = dom inner_b"
      using PKin[rule_format, of "proj b" b] sqb by simp
    have bin: "b \<in> set (back_index_all_\<beta> (proj b) back_index)" using innb domb by auto
    define inn_b where "inn_b = map_of (zip (back_index_all_\<beta> (proj b) back_index)
            (map (\<lambda>\<beta>. fst (case inner_b \<beta> of None \<Rightarrow> (Sats [] [], [])
                            | Some sats \<Rightarrow> rneg_comp_res sats obs' I pseq_b (dn (1 :: 2))))
                 (back_index_all_\<beta> (proj b) back_index)))"
    have look_b: "?ss' (proj b) = Some (inn_b, pseq_b)"
      unfolding inn_b_def
      by (rule rneg_compute_results_lookup[where sats_seqs = sats_seqs and \<alpha>_key = "proj b"
                 and obs' = obs' and I = I and t = "dn (1 :: 2)", OF sqb m\<alpha>b])
    have "inn_b b = Some (fst (case inner_b b of None \<Rightarrow> (Sats [] [], [])
                                | Some sats \<Rightarrow> rneg_comp_res sats obs' I pseq_b (dn (1 :: 2))))"
      unfolding inn_b_def using bin by (simp add: map_of_zip_map)
    hence "inn_b b \<noteq> None" by simp
    then obtain sats' where "inn_b b = Some sats'" by auto
    thus "\<exists>inner pseq sats. ?ss' (proj b) = Some (inner, pseq) \<and> inner b = Some sats"
      using look_b by blast
  qed
  show ?thesis unfolding rwf_negi_gc_unfold
    using S3 S5 S6 BI1 DBA PK' NEW' by meson
qed

section \<open>The state shape along a batch\<close>

text \<open>\<^bold>\<open>What used to stand here discharged two of the three \<open>step_ok\<close>
  conjuncts for BOTH operators from the emission shape alone, before any batch reasoning.\<close>  That
  shortcut was exactly what \<open>compl_set = {}\<close> bought, and it died with it: at
  \<^const>\<open>NegSince\<close> and at \<^const>\<open>NegUntil\<close> alike the completion delta is
  no longer \<open>{} - {}\<close> and the freshness half of \<^const>\<open>valid_outputs\<close> is no
  longer a membership test on the empty set.  Both halves are therefore gone, and the two conjuncts
  are proved where the positive track proves them, inside the batch inductions of NegSince.thy and
  NegUntil.thy.

  The two state-shape lemmas below survive the swap -- they speak about the successor STATE and not
  about the output -- but with the shape block gone they have no consumer left; the batch inductions
  obtain the successor state from the per-event step lemmas instead.\<close>

lemma neg_since_op_step_state:
  "\<exists>dn' obs' bi' ss'. snd (step (neg_since_op dn proj I obs attrs back_index sats) ev)
                      = neg_since_op dn' proj I obs' attrs bi' ss'"
proof (cases ev)
  case (Val k i v)
  thus ?thesis by (cases "k = 1") (auto simp: Let_def split_beta)
next
  case (TS i t)
  thus ?thesis by (auto simp: Let_def split_beta)
next
  case (Cmp k lo hi)
  thus ?thesis by (cases "k = 1") (auto simp: Let_def split_beta)
qed

lemma neg_until_op_step_state:
  "\<exists>dn' obs' bi' ss'. snd (step (neg_until_op dn proj I obs attrs back_index sats) ev)
                      = neg_until_op dn' proj I obs' attrs bi' ss'"
proof (cases ev)
  case (Val k i v)
  thus ?thesis by (cases "k = 1") (auto simp: Let_def split_beta)
next
  case (TS i t)
  thus ?thesis by (auto simp: Let_def split_beta)
next
  case (Cmp k lo hi)
  thus ?thesis by (cases "k = 1") (auto simp: Let_def split_beta)
qed

text \<open>\<^bold>\<open>The two \<open>_steps_completion_ok\<close> corollaries are GONE, both of them, and
  so are the two \<open>_steps_shape\<close> lemmas they were built on and the
  \<open>_steps_silent\<close>/\<open>_steps_legal\<close> pair between.\<close>  They read the completion and
  legality conjuncts of \<open>step_ok\<close> off claim-freeness at \<open>compl_set = {}\<close>, and a
  claim-free operator cannot satisfy a completion conjunct that is an EQUALITY against a non-empty
  specification delta.  What replaces them, per operator, is the output contract carried by the batch
  theorem: the announced set of a batch is exactly the delta of the derived completion view across
  it, and the batch is a legal token stream against the view it starts from.\<close>

section \<open>The invariant is preserved by an alpha verdict\<close>

text \<open>\<^bold>\<open>The one branch where the range wire is CHEAPER than the prefix wire.\<close>  The
  prefix proof needs \<open>wm\<^sub>\<alpha> \<le> i\<close> to know the arriving verdict cannot change the
  absent set; on the range wire that fact is \<^const>\<open>valid_inputs\<close> itself -- a verdict only
  ever lands at a time-point its own channel has NOT settled -- and it is already isolated as
  \<open>absent_stable_fresh\<close>.  So the freshness side condition is \<open>\<not> covered (dn 1) i\<close>
  rather than a watermark comparison, and it is strictly weaker: the prefix form demands the point be
  above the FLOOR, this one only that the point be undecided.

  Note the operator calls \<^const>\<open>insert_neg_alpha\<close> unchanged.  There is nothing to fork: it
  stores the arriving time-point in \<open>pseq\<close> and touches no anti-run, so the completed set does
  not enter.\<close>

lemma rwf_negi_gc_rinsert_neg_alpha:
  assumes wf:  "rwf_negi_gc Temporal.Past m dn ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs
                  back_index sats_seqs"
      and nc:  "\<not> covered (dn (1 :: 2)) i"
      and mle: "m \<le> hull_of (dn (1 :: 2))"
      and Sobs: "wf_obs_seq obs"
  shows "rwf_negi_gc Temporal.Past m dn (insert (v, i) ooov\<alpha>) ooov\<beta> \<alpha> \<beta> proj I obs attrs
           (back_index_add_\<alpha> v back_index)
           (insert_neg_alpha v i obs I (back_index_add_\<alpha> v back_index) sats_seqs)"
proof -
  let ?\<alpha>' = "insert (v, i) ooov\<alpha>"
  let ?bi' = "back_index_add_\<alpha> v back_index"
  let ?ss' = "insert_neg_alpha v i obs I ?bi' sats_seqs"
  let ?A = "absent (set_of (dn (1 :: 2))) ooov\<alpha>"
  have inotin: "i \<notin> set_of (dn (1 :: 2))" using nc unfolding covered_def by simp
  have ab: "absent (set_of (dn (1 :: 2))) ?\<alpha>' = ?A"
  proof (rule absent_stable_fresh[symmetric])
    show "ooov\<alpha> \<subseteq> ?\<alpha>'" by blast
    show "\<And>a k. (a, k) \<in> ?\<alpha>' - ooov\<alpha> \<Longrightarrow> k \<notin> set_of (dn (1 :: 2))"
      using inotin by blast
  qed
  have hi: "hull_of (dn (1 :: 2)) \<le> i" by (rule not_covered_ge_hull[OF nc])
  have mi: "m \<le> i" using mle hi by simp
  have ilive: "live_tp m I obs i" using mi by (simp add: live_tp_def)
  have keys: "fst ` set ?bi' = insert v (fst ` set back_index)"
    by (auto simp: set_back_index_add_\<alpha>)
  from wf[unfolded rwf_negi_gc_unfold]
  have S3: "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)"
   and S5: "attrs (1 :: 2) = fv_tra \<alpha>" and S6: "attrs (2 :: 2) = fv_tra \<beta>"
   and BIp: "\<forall>(a, bs)\<in>set back_index. \<forall>b\<in>set bs. a = proj b"
   and dist\<alpha>: "distinct (back_index_all_\<alpha> back_index)" by blast+
  from wf[unfolded rwf_negi_gc_unfold] have SATS: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
       Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
         Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
           wf_Sats Temporal.Past m proj I obs ?A ooov\<beta> \<beta>_key sats
       | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
         \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
         \<and> (set pseq = {ia. (\<alpha>_key, ia) \<in> ooov\<alpha> \<and> live_tp m I obs ia})
     | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index
               \<and> {ia. (\<alpha>_key, ia) \<in> ooov\<alpha> \<and> live_tp m I obs ia} = {}"
    by meson
  from wf[unfolded rwf_negi_gc_unfold] have LIVEB: "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> live_tp m I obs j
       \<longrightarrow> (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats)"
    by auto
  have c11: "\<forall>(a, bs)\<in>set ?bi'. \<forall>b\<in>set bs. a = proj b"
    using BIp by (auto simp: set_back_index_add_\<alpha> split: if_splits)
  have c14: "distinct (back_index_all_\<alpha> ?bi')"
    by (rule back_index_add_\<alpha>_distinct_all_\<alpha>[OF dist\<alpha>])
  have bb: "\<And>\<alpha>k. back_index_all_\<beta> \<alpha>k ?bi' = back_index_all_\<beta> \<alpha>k back_index" by simp
  have SATS': "\<forall>\<alpha>_key \<beta>_key. case ?ss' \<alpha>_key of
       Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
         Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
           wf_Sats Temporal.Past m proj I obs (absent (set_of (dn (1 :: 2))) ?\<alpha>') ooov\<beta> \<beta>_key sats
       | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set ?bi'
         \<and> set (back_index_all_\<beta> \<alpha>_key ?bi') = dom inner
         \<and> (set pseq = {ia. (\<alpha>_key, ia) \<in> ?\<alpha>' \<and> live_tp m I obs ia})
     | None \<Rightarrow> \<alpha>_key \<notin> fst ` set ?bi'
               \<and> {ia. (\<alpha>_key, ia) \<in> ?\<alpha>' \<and> live_tp m I obs ia} = {}"
  proof (intro allI)
    fix \<alpha>_key \<beta>_key
    note hk = SATS[rule_format, of \<alpha>_key \<beta>_key]
    show "case ?ss' \<alpha>_key of
       Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
         Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
           wf_Sats Temporal.Past m proj I obs (absent (set_of (dn (1 :: 2))) ?\<alpha>') ooov\<beta> \<beta>_key sats
       | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set ?bi'
         \<and> set (back_index_all_\<beta> \<alpha>_key ?bi') = dom inner
         \<and> (set pseq = {ia. (\<alpha>_key, ia) \<in> ?\<alpha>' \<and> live_tp m I obs ia})
     | None \<Rightarrow> \<alpha>_key \<notin> fst ` set ?bi'
               \<and> {ia. (\<alpha>_key, ia) \<in> ?\<alpha>' \<and> live_tp m I obs ia} = {}"
    proof (cases "\<alpha>_key = v")
      case False
      have ss: "?ss' \<alpha>_key = sats_seqs \<alpha>_key"
        by (auto simp: insert_neg_alpha_def False split: option.splits)
      have aeq: "{ia. (\<alpha>_key, ia) \<in> ?\<alpha>' \<and> live_tp m I obs ia}
               = {ia. (\<alpha>_key, ia) \<in> ooov\<alpha> \<and> live_tp m I obs ia}" using False by auto
      have ink: "(\<alpha>_key \<in> fst ` set ?bi') = (\<alpha>_key \<in> fst ` set back_index)"
        using False keys by auto
      show ?thesis using hk unfolding ss ab aeq ink bb by (auto split: option.splits)
    next
      case True
      show ?thesis
      proof (cases "sats_seqs v")
        case None
        hence ssv: "?ss' \<alpha>_key = Some (Map.empty, [i])"
          using True by (simp add: insert_neg_alpha_def)
        from hk None True have vbi: "v \<notin> fst ` set back_index"
          and vempty: "{ia. (v, ia) \<in> ooov\<alpha> \<and> live_tp m I obs ia} = {}"
          by (simp_all split: option.splits)
        have vnotin: "\<And>ia. (v, ia) \<in> ooov\<alpha> \<Longrightarrow> \<not> live_tp m I obs ia"
          using vempty by blast
        have va: "{ia. (v, ia) \<in> ?\<alpha>' \<and> live_tp m I obs ia} = {i}"
          using ilive vnotin by auto
        have bbv: "back_index_all_\<beta> v ?bi' = []"
        proof -
          have "find (\<lambda>(val, _). val = v) back_index = None"
            using vbi by (auto simp: find_None_iff case_prod_beta image_iff)
          hence "back_index_all_\<beta> v back_index = []" by (simp add: back_index_all_\<beta>_def)
          thus ?thesis using bb by simp
        qed
        show ?thesis using True ssv keys va bbv unfolding ab by auto
      next
        case (Some p)
        obtain inner pseq where p: "p = (inner, pseq)" by (cases p)
        with True Some have ssv: "?ss' \<alpha>_key = Some (inner, List.insert i pseq)"
          by (simp add: insert_neg_alpha_def)
        from hk Some p True
        have old_v: "distinct pseq \<and> (case inner \<beta>_key of
            Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> v = proj \<beta>_key \<and>
              wf_Sats Temporal.Past m proj I obs ?A ooov\<beta> \<beta>_key sats
          | None \<Rightarrow> True) \<and> v \<in> fst ` set back_index
            \<and> set (back_index_all_\<beta> v back_index) = dom inner
            \<and> (set pseq = {ia. (v, ia) \<in> ooov\<alpha> \<and> live_tp m I obs ia})"
          by (simp split: option.splits)
        have seteq: "set (List.insert i pseq) = {ia. (v, ia) \<in> ?\<alpha>' \<and> live_tp m I obs ia}"
          using old_v ilive by auto
        have di: "distinct (List.insert i pseq)"
          using old_v by (cases "i \<in> set pseq") (auto simp: List.insert_def)
        show ?thesis using True ssv keys seteq di old_v unfolding ab bb
          by (auto split: option.splits)
      qed
    qed
  qed
  have LIVEB': "\<forall>b j. (b, j) \<in> ooov\<beta>
       \<and> (if Temporal.Past = Temporal.Future then m \<le> j else live_tp m I obs j)
       \<longrightarrow> (\<exists>inner pseq sats. ?ss' (proj b) = Some (inner, pseq) \<and> inner b = Some sats)"
  proof (intro allI impI)
    fix b j assume A: "(b, j) \<in> ooov\<beta>
      \<and> (if Temporal.Past = Temporal.Future then m \<le> j else live_tp m I obs j)"
    have "(b, j) \<in> ooov\<beta> \<and> live_tp m I obs j" using A by simp
    then obtain inner pseq sats where old: "sats_seqs (proj b) = Some (inner, pseq)"
      and ib: "inner b = Some sats" using LIVEB by blast
    show "\<exists>inner pseq sats. ?ss' (proj b) = Some (inner, pseq) \<and> inner b = Some sats"
    proof (cases "proj b = v")
      case False
      hence "?ss' (proj b) = sats_seqs (proj b)"
        by (auto simp: insert_neg_alpha_def split: option.splits)
      thus ?thesis using old ib by auto
    next
      case True
      with old have "sats_seqs v = Some (inner, pseq)" by simp
      hence "?ss' (proj b) = Some (inner, List.insert i pseq)"
        using True by (simp add: insert_neg_alpha_def)
      thus ?thesis using ib by auto
    qed
  qed
  show ?thesis unfolding rwf_negi_gc_unfold
    using S3 S5 S6 c11 c14 SATS' LIVEB' by meson
qed

section \<open>The moving branch: the absence set GROWS, and the encoding is what was incomparable\<close>

text \<open>\<^bold>\<open>Correction to the residual recorded above, and it dissolves it.\<close>  The claim that
  a widening claim leaves the two absent sets incomparable is a fact about
  \<^const>\<open>synth\<close>, NOT about the absence argument the invariant carries.
  \<^const>\<open>synth\<close> mentions the HOLES, and filling an interior gap deletes a hole; the
  invariant slot holds \<^term>\<open>absent (set_of (dn (1 :: 2))) ooov\<alpha>\<close>, which
  \<open>absent_mono_D\<close> makes MONOTONE in the completed set.  So across an alpha claim the
  absence argument only grows, and the frontier-bump hypothesis \<open>wm\<^sub>\<alpha> \<le> i\<close> of the
  prefix \<open>_extend\<close> family is used for exactly one thing: to know the OLD absent set is
  contained in the NEW one.  \<^const>\<open>absent\<close>'s monotonicity supplies that directly.

  The two lemmas after the next record the encoding failure precisely, so that nobody retries the
  \<^const>\<open>synth\<close> route on the one branch that moves the set: it fails in BOTH directions,
  and abstractly, not by accident of a chosen witness.\<close>


lemma absent_grow_mono:
  assumes "set_of ta \<subseteq> set_of ta'"
  shows "absent (set_of ta) A \<subseteq> absent (set_of ta') A"
  by (rule absent_mono_D[OF assms])

text \<open>Filling an interior hole DELETES a pair from the synthesised channel: the encoding is not
  monotone upward.\<close>

lemma synth_hole_filled_not_subset:
  assumes hole:  "k \<le> tps_top ta"
      and nin:   "k \<notin> set_of ta"
      and fill:  "k \<in> set_of ta'"
      and fresh: "(a, k) \<notin> A"
  shows "(a, k) \<in> synth ta A \<and> (a, k) \<notin> synth ta' A"
  using hole nin fill fresh by simp

text \<open>And raising the top OPENS holes the old channel never had: it is not monotone downward
  either.  So the encoding is genuinely incomparable across a claim, while
  \<^const>\<open>absent\<close> is monotone -- which is the whole point of keeping the invariant on
  \<^const>\<open>absent\<close> and using the bridge only where the set stands still.\<close>

lemma synth_gap_opened_not_superset:
  assumes above: "tps_top ta < k"
      and hole': "k \<le> tps_top ta'"
      and nin':  "k \<notin> set_of ta'"
      and fresh: "(a, k) \<notin> A"
  shows "(a, k) \<notin> synth ta A \<and> (a, k) \<in> synth ta' A"
proof -
  have "k \<notin> set_of ta" using above by (rule above_tps_top)
  thus ?thesis using above hole' nin' fresh by simp
qed


section \<open>The \<open>_extend\<close> leaves over a GROWING completed set\<close>

text \<open>\<^bold>\<open>The guard question, answered by proof rather than by argument.\<close>  These are the
  three prefix leaves in which \<open>le : wm\<^sub>\<alpha> \<le> i\<close> is CONSUMED
  (\<open>anti_pseq_fn_sat_extend_maximal\<close>, \<open>_sat_extend_run\<close>, \<open>_seq_extend_run\<close>),
  restated with \<open>set_of ta \<subseteq> set_of ta'\<close> in its place.  They go through, so the two
  directions inside \<open>wf_Sats Temporal.Past\<close> do NOT conflict under monotone growth: every clause
  that merely CONTAINS the absence set rides on \<open>absent_mono_D\<close>, and the clauses that pull
  the other way are precisely the ones the recomputation exists to repair, which need the
  break-list/ceiling correspondence and not the frontier shape.

  \<^bold>\<open>And the range form is strictly SIMPLER than its ancestor.\<close>  The prefix proofs spend
  most of their length on \<open>max s (i - 1)\<close> arithmetic, case-splitting on whether the old run
  endpoint sits above or below the new ceiling.  Here that case is VACUOUS: the old run is
  alpha-absent and settled at \<open>ta\<close>, hence settled at \<open>ta'\<close>, so
  \<open>rget_anti_sequence_complete\<close> puts the new endpoint at or above the old one
  unconditionally.  \<open>anti_run_extends\<close> is that step, and everything else follows from it.\<close>

lemma anti_run_extends:
  assumes wfs: "wf_Sat Temporal.Past proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v s"
      and inv: "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and sub: "set_of ta \<subseteq> set_of ta'"
  shows "seq s \<le> rget_anti_sequence pseq ta' (highest_tp s)"
proof (rule rget_anti_sequence_complete)
  fix k assume k1: "highest_tp s < k" and k2: "k \<le> seq s"
  have run: "\<forall>i\<in>{highest_tp s + 1 .. seq s}. (proj v, i) \<in> absent (set_of ta) ooov\<alpha>"
    using wfs by (auto simp: wf_Sat_def wf_Sat_pre_def)
  have kin: "(proj v, k) \<in> absent (set_of ta) ooov\<alpha>" using run k1 k2 by auto
  have kta: "k \<in> set_of ta" and knv: "(proj v, k) \<notin> ooov\<alpha>" using kin by simp_all
  have "k \<in> set_of ta'" using kta sub by blast
  moreover have "k \<notin> set pseq" using knv inv by simp
  ultimately show "k \<notin> set pseq \<and> k \<in> set_of ta'" by blast
qed

lemma ranti_pseq_fn_sat_seq_eq:
  assumes wfs: "wf_Sat Temporal.Past proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v s"
      and inv: "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and sub: "set_of ta \<subseteq> set_of ta'"
  shows "seq (ranti_pseq_fn_sat s pseq ta') = rget_anti_sequence pseq ta' (highest_tp s)"
proof -
  have ge: "seq s \<le> rget_anti_sequence pseq ta' (highest_tp s)"
    by (rule anti_run_extends[OF wfs inv sub])
  have "seq (ranti_pseq_fn_sat s pseq ta')
      = max (seq s) (rget_anti_sequence pseq ta' (highest_tp s))"
    by (simp add: ranti_pseq_fn_sat_eq)
  thus ?thesis using ge by simp
qed

lemma ranti_pseq_fn_sat_extend_maximal:
  assumes wfs: "wf_Sat Temporal.Past proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v s"
      and inv: "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and sub: "set_of ta \<subseteq> set_of ta'"
  shows "(proj v, seq (ranti_pseq_fn_sat s pseq ta') + 1) \<notin> absent (set_of ta') ooov\<alpha>"
proof -
  let ?g = "rget_anti_sequence pseq ta' (highest_tp s)"
  have seqeq: "seq (ranti_pseq_fn_sat s pseq ta') = ?g"
    by (rule ranti_pseq_fn_sat_seq_eq[OF wfs inv sub])
  have "?g + 1 \<in> set pseq \<or> ?g + 1 \<notin> set_of ta'" by (rule rget_anti_sequence_maximal)
  thus ?thesis unfolding seqeq
  proof (elim disjE)
    assume "?g + 1 \<in> set pseq"
    hence "(proj v, ?g + 1) \<in> ooov\<alpha>" using inv by simp
    thus "(proj v, ?g + 1) \<notin> absent (set_of ta') ooov\<alpha>" by simp
  next
    assume "?g + 1 \<notin> set_of ta'"
    thus "(proj v, ?g + 1) \<notin> absent (set_of ta') ooov\<alpha>" by simp
  qed
qed

lemma ranti_pseq_fn_sat_extend_run:
  assumes wfs: "wf_Sat Temporal.Past proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v s"
      and inv: "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and sub: "set_of ta \<subseteq> set_of ta'"
  shows "\<forall>k \<in> {highest_tp s + 1 .. seq (ranti_pseq_fn_sat s pseq ta')}.
           (proj v, k) \<in> absent (set_of ta') ooov\<alpha>"
proof -
  let ?g = "rget_anti_sequence pseq ta' (highest_tp s)"
  have seqeq: "seq (ranti_pseq_fn_sat s pseq ta') = ?g"
    by (rule ranti_pseq_fn_sat_seq_eq[OF wfs inv sub])
  show ?thesis
  proof (intro ballI)
    fix k assume k: "k \<in> {highest_tp s + 1 .. seq (ranti_pseq_fn_sat s pseq ta')}"
    have k1: "highest_tp s < k" and k2: "k \<le> ?g" using k seqeq by auto
    have nb: "k \<notin> set pseq \<and> k \<in> set_of ta'"
      by (rule rget_anti_sequence_no_break[OF k1 k2])
    have "(proj v, k) \<notin> ooov\<alpha>" using nb inv by simp
    thus "(proj v, k) \<in> absent (set_of ta') ooov\<alpha>" using nb by simp
  qed
qed

text \<open>\<^bold>\<open>The Future twins of the two lemmas above.\<close>  Both are proved DIRECTLY on
  \<^const>\<open>absent\<close> rather than by citing their prefix ancestors, and that is forced rather
  than stylistic: the ancestor carries ONE \<open>ooov\<^sub>\<alpha>\<close> under two different watermarks, while
  the range statement carries two different completed sets, so the synthesis bridge would have to
  supply \<open>synth ta\<close> on one side and \<open>synth ta'\<close> on the other.  That is the class-(3)
  MOVING case, where the bridge is provably useless.  The Past twins were written the same way for
  the same reason.

  The run lemma below splits on the guard and closes both branches, and neither branch needs the
  arithmetic side condition: on the guarded branch the stored sequence stands and the old run
  transports along \<open>set_of ta \<subseteq> set_of ta'\<close>; on the unguarded branch the run is read
  off \<open>rget_anti_sequence_fut_no_break\<close> outright, and neither the old well-formedness nor
  the containment is used at all.\<close>

lemma anti_run_extends_fut:
  assumes wfs: "wf_Sat Temporal.Future proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v s"
      and inv: "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and sub: "set_of ta \<subseteq> set_of ta'"
  shows "rget_anti_sequence_fut pseq ta' (lowest_tp s) \<le> seq s"
proof (rule rget_anti_sequence_fut_complete)
  fix k assume k1: "seq s \<le> k" and k2: "k < lowest_tp s"
  have pre: "wf_Sat_pre Temporal.Future proj (absent (set_of ta) ooov\<alpha>) ooov\<beta> v s"
    using wfs by (rule wf_Sat_Future_imp_pre)
  have run: "\<forall>i\<in>{seq s ..< lowest_tp s}. (proj v, i) \<in> absent (set_of ta) ooov\<alpha>"
    using pre by (simp add: wf_Sat_pre_def)
  have kin: "(proj v, k) \<in> absent (set_of ta) ooov\<alpha>" using run k1 k2 by auto
  have kta: "k \<in> set_of ta" and knv: "(proj v, k) \<notin> ooov\<alpha>" using kin by simp_all
  have "k \<in> set_of ta'" using kta sub by blast
  moreover have "k \<notin> set pseq" using knv inv by simp
  ultimately show "k \<notin> set pseq \<and> k \<in> set_of ta'" by blast
qed

lemma ranti_pseq_fn_sat_fut_extend_run:
  assumes wfs: "wf_Sat Temporal.Future proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v s"
      and inv: "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and sub: "set_of ta \<subseteq> set_of ta'"
  shows "\<forall>k \<in> {seq (ranti_pseq_fn_sat_fut mval s pseq ta') ..< lowest_tp s}.
           (proj v, k) \<in> absent (set_of ta') ooov\<alpha>"
proof (cases "lowest_tp s < mval \<or> Suc (tps_top ta') < lowest_tp s")
  case True
  have sq: "seq (ranti_pseq_fn_sat_fut mval s pseq ta') = seq s"
    using True by (simp add: ranti_pseq_fn_sat_fut_eq)
  have pre: "wf_Sat_pre Temporal.Future proj (absent (set_of ta) ooov\<alpha>) ooov\<beta> v s"
    using wfs by (rule wf_Sat_Future_imp_pre)
  have run: "\<forall>k\<in>{seq s ..< lowest_tp s}. (proj v, k) \<in> absent (set_of ta) ooov\<alpha>"
    using pre by (simp add: wf_Sat_pre_def)
  show ?thesis unfolding sq
  proof (rule ballI)
    fix k assume k: "k \<in> {seq s ..< lowest_tp s}"
    have kin: "(proj v, k) \<in> absent (set_of ta) ooov\<alpha>" using run k by blast
    have kta: "k \<in> set_of ta" and knv: "(proj v, k) \<notin> ooov\<alpha>" using kin by simp_all
    have "k \<in> set_of ta'" using kta sub by blast
    thus "(proj v, k) \<in> absent (set_of ta') ooov\<alpha>" using knv by simp
  qed
next
  case False
  have sq: "seq (ranti_pseq_fn_sat_fut mval s pseq ta')
          = rget_anti_sequence_fut pseq ta' (lowest_tp s)"
    using False by (simp add: ranti_pseq_fn_sat_fut_eq)
  show ?thesis unfolding sq
  proof (rule ballI)
    fix k assume k: "k \<in> {rget_anti_sequence_fut pseq ta' (lowest_tp s) ..< lowest_tp s}"
    have k1: "rget_anti_sequence_fut pseq ta' (lowest_tp s) \<le> k" and k2: "k < lowest_tp s"
      using k by auto
    have nb: "k \<notin> set pseq \<and> k \<in> set_of ta'"
      by (rule rget_anti_sequence_fut_no_break[OF k1 k2])
    have "(proj v, k) \<notin> ooov\<alpha>" using nb inv by simp
    thus "(proj v, k) \<in> absent (set_of ta') ooov\<alpha>" using nb by simp
  qed
qed

text \<open>\<^bold>\<open>The premise is \<open>hull_of\<close>, and \<open>tps_top\<close> here would be UNSOUND.\<close>
  This is the porting rule of the whole development, in the one place it bites hardest.  A watermark
  premise \<open>k < wm\<^sub>\<alpha>\<close> is \<open>absent {..< wm\<^sub>\<alpha>}\<close>: the settled part is DOWNWARD
  CLOSED, and the prefix proof uses that closure directly, stepping from
  \<open>seq s \<le> lowest_tp s < m \<le> wm\<^sub>\<alpha>\<close> to \<open>seq s - 1 < wm\<^sub>\<alpha>\<close>.  A completed set
  has no such closure.  \<open>tps_top\<close> measures how far the set REACHES; \<open>hull_of\<close>
  measures how far it is GAPLESS, and only the second carries "settled and everything below settled".

  With \<open>mval \<le> Suc (tps_top ta)\<close> the statement is FALSE, and the failure is semantic rather
  than a proof-technique failure.  Take \<open>set_of ta = {0, 2}\<close>, \<open>set_of ta' = {0, 1, 2}\<close>
  (a claim filling the hole at 1), \<open>ooov\<^sub>\<alpha> = {}\<close>, \<open>pseq = []\<close>, a sat with
  \<open>seq s = lowest_tp s = 2\<close> and \<open>mval = 3\<close>.  Every premise holds -- the run is vacuous,
  and \<open>sm\<close> holds because \<open>1 \<notin> {0,2}\<close> -- the guard fires via
  \<open>lowest_tp s < mval\<close>, so the sequence is NOT recomputed, and the conclusion fails because
  \<open>1 \<in> {0,1,2}\<close>.  The stored sequence stopped at 2 BECAUSE 1 was unsettled; once the claim
  settles 1 the run should extend, and the unrecomputed sequence is genuinely no longer maximal.
  \<open>mval \<le> hull_of ta\<close> excludes the instance (\<open>hull_of {0,2} = 1\<close>), and it is free at
  every use site: \<open>mval\<close> IS the garbage-collection floor and this operator's frontier is a
  prefix floor over \<^const>\<open>hull_of\<close> by construction.

  This is \<open>NEGSINCE_hull_ne_RNEGSINCE\<close> arriving from the other side.  Gaps break watermark
  reasoning in BOTH directions -- there, reusing a prefix operator at a hull floor was sound but
  incomplete; here, a hull premise weakened to a reach premise is unsound -- and
  \<^const>\<open>hull_of\<close> is the repair in both.\<close>

lemma ranti_pseq_fn_sat_fut_extend_maximal:
  assumes wfs:  "wf_Sat Temporal.Future proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v s"
      and bm:   "seq s \<le> lowest_tp s"
      and sm:   "seq s = 0 \<or> (proj v, seq s - 1) \<notin> absent (set_of ta) ooov\<alpha>"
      and inv:  "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and sub:  "set_of ta \<subseteq> set_of ta'"
      and mlew: "mval \<le> hull_of ta"
  shows "seq (ranti_pseq_fn_sat_fut mval s pseq ta') = 0 \<or>
         (proj v, seq (ranti_pseq_fn_sat_fut mval s pseq ta') - 1)
           \<notin> absent (set_of ta') ooov\<alpha>"
proof (cases "lowest_tp s < mval \<or> Suc (tps_top ta') < lowest_tp s")
  case True
  have sq: "seq (ranti_pseq_fn_sat_fut mval s pseq ta') = seq s"
    using True by (simp add: ranti_pseq_fn_sat_fut_eq)
  have pre: "wf_Sat_pre Temporal.Future proj (absent (set_of ta) ooov\<alpha>) ooov\<beta> v s"
    using wfs by (rule wf_Sat_Future_imp_pre)
  have run: "\<forall>k\<in>{seq s ..< lowest_tp s}. (proj v, k) \<in> absent (set_of ta) ooov\<alpha>"
    using pre by (simp add: wf_Sat_pre_def)
  text \<open>Stated as a named \<open>have\<close> rather than \<open>show ?thesis unfolding sq\<close>:
    \<open>?thesis\<close> is bound by the enclosing \<open>show\<close> and \<open>unfolding\<close> rewrites
    the GOAL without rebinding it, so every inner \<open>thus ?thesis\<close> would aim at the
    un-unfolded statement.\<close>
  have main: "seq s = 0 \<or> (proj v, seq s - 1) \<notin> absent (set_of ta') ooov\<alpha>"
  proof (cases "seq s = 0")
    case True thus ?thesis by blast
  next
    case False
    have goal: "(proj v, seq s - 1) \<notin> absent (set_of ta') ooov\<alpha>"
    proof (cases "(proj v, seq s - 1) \<in> ooov\<alpha>")
      case True thus ?thesis by simp
    next
      case notv: False
      have nta: "seq s - 1 \<notin> set_of ta" using sm False notv by simp
      have "seq s - 1 \<notin> set_of ta'"
        using \<open>lowest_tp s < mval \<or> Suc (tps_top ta') < lowest_tp s\<close>
      proof (elim disjE)
        assume lt: "lowest_tp s < mval"
        have "seq s - 1 < hull_of ta" using bm lt mlew False by simp
        hence "covered ta (seq s - 1)" by (rule covered_hull)
        hence "seq s - 1 \<in> set_of ta" unfolding covered_def .
        thus ?thesis using nta by simp
      next
        assume gt: "Suc (tps_top ta') < lowest_tp s"
        have empty: "seq s = lowest_tp s"
        proof (rule ccontr)
          assume "seq s \<noteq> lowest_tp s"
          hence lts: "seq s < lowest_tp s" using bm by simp
          have mem: "lowest_tp s - 1 \<in> {seq s ..< lowest_tp s}" using lts by auto
          have "(proj v, lowest_tp s - 1) \<in> absent (set_of ta) ooov\<alpha>" using run mem by blast
          hence "lowest_tp s - 1 \<in> set_of ta" by simp
          hence "lowest_tp s - 1 \<in> set_of ta'" using sub by blast
          hence "lowest_tp s - 1 \<le> tps_top ta'" by (rule tps_top_ge)
          thus False using gt by simp
        qed
        have "tps_top ta' < seq s - 1" using gt unfolding empty by simp
        thus ?thesis by (rule above_tps_top)
      qed
      thus ?thesis by simp
    qed
    show ?thesis using goal by blast
  qed
  show ?thesis unfolding sq by (rule main)
next
  case False
  have sq: "seq (ranti_pseq_fn_sat_fut mval s pseq ta')
          = rget_anti_sequence_fut pseq ta' (lowest_tp s)"
    using False by (simp add: ranti_pseq_fn_sat_fut_eq)
  let ?r = "rget_anti_sequence_fut pseq ta' (lowest_tp s)"
  have disj: "?r = 0 \<or> ?r - 1 \<in> set pseq \<or> ?r - 1 \<notin> set_of ta'"
    by (rule rget_anti_sequence_fut_maximal)
  have main: "?r = 0 \<or> (proj v, ?r - 1) \<notin> absent (set_of ta') ooov\<alpha>"
    using disj
  proof (elim disjE)
    assume "?r = 0" thus ?thesis by blast
  next
    assume "?r - 1 \<in> set pseq"
    hence "(proj v, ?r - 1) \<in> ooov\<alpha>" using inv by simp
    thus ?thesis by simp
  next
    assume "?r - 1 \<notin> set_of ta'"
    thus ?thesis by simp
  qed
  show ?thesis unfolding sq by (rule main)
qed

text \<open>\<^bold>\<open>The parked twins in Future mode, and the gapless-versus-reach question answers
  itself here.\<close>  \<open>ranti_pseq_fn_seq_fut\<close> has a ONE-disjunct guard,
  \<open>Suc (tps_top t) < beta_tp sv\<close>, where the sat helper has two.  There is no \<open>mval\<close>
  in it at all, so there is no garbage-collection branch and hence no gaplessness claim to make: the
  only question either lemma asks is whether the anchor reaches above everything settled, which is
  exactly what \<^const>\<open>tps_top\<close> answers.  Neither lemma takes a \<^const>\<open>hull_of\<close>
  premise, and neither takes an arithmetic premise of any kind.

  That is the check paying off rather than being skipped: the sat maximality lemma one screen up
  needed BOTH measures, one per branch, and it would have been natural to carry a
  \<^const>\<open>hull_of\<close> premise down here by inheritance.  It would have been dead weight.\<close>

lemma ranti_pseq_fn_seq_fut_extend_run:
  assumes inv: "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
  shows "\<forall>k \<in> {sequence (ranti_pseq_fn_seq_fut sv pseq ta') ..< beta_tp sv}.
           (proj v, k) \<in> absent (set_of ta') ooov\<alpha>"
proof (cases "Suc (tps_top ta') < beta_tp sv")
  case True
  have sq: "sequence (ranti_pseq_fn_seq_fut sv pseq ta') = beta_tp sv"
    using True by (simp add: ranti_pseq_fn_seq_fut_eq)
  show ?thesis unfolding sq by simp
next
  case False
  have sq: "sequence (ranti_pseq_fn_seq_fut sv pseq ta')
          = rget_anti_sequence_fut pseq ta' (beta_tp sv)"
    using False by (simp add: ranti_pseq_fn_seq_fut_eq)
  have main: "\<forall>k \<in> {rget_anti_sequence_fut pseq ta' (beta_tp sv) ..< beta_tp sv}.
                (proj v, k) \<in> absent (set_of ta') ooov\<alpha>"
  proof (rule ballI)
    fix k assume k: "k \<in> {rget_anti_sequence_fut pseq ta' (beta_tp sv) ..< beta_tp sv}"
    have k1: "rget_anti_sequence_fut pseq ta' (beta_tp sv) \<le> k" and k2: "k < beta_tp sv"
      using k by auto
    have nb: "k \<notin> set pseq \<and> k \<in> set_of ta'"
      by (rule rget_anti_sequence_fut_no_break[OF k1 k2])
    have "(proj v, k) \<notin> ooov\<alpha>" using nb inv by simp
    thus "(proj v, k) \<in> absent (set_of ta') ooov\<alpha>" using nb by simp
  qed
  show ?thesis unfolding sq by (rule main)
qed

lemma ranti_pseq_fn_seq_fut_extend_maximal:
  assumes inv: "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
  shows "sequence (ranti_pseq_fn_seq_fut sv pseq ta') = 0 \<or>
         (proj v, sequence (ranti_pseq_fn_seq_fut sv pseq ta') - 1)
           \<notin> absent (set_of ta') ooov\<alpha>"
proof (cases "Suc (tps_top ta') < beta_tp sv")
  case True
  have sq: "sequence (ranti_pseq_fn_seq_fut sv pseq ta') = beta_tp sv"
    using True by (simp add: ranti_pseq_fn_seq_fut_eq)
  have "tps_top ta' < beta_tp sv - 1" using True by simp
  hence nm: "beta_tp sv - 1 \<notin> set_of ta'" by (rule above_tps_top)
  have main: "beta_tp sv = 0 \<or> (proj v, beta_tp sv - 1) \<notin> absent (set_of ta') ooov\<alpha>"
    using nm by simp
  show ?thesis unfolding sq by (rule main)
next
  case False
  have sq: "sequence (ranti_pseq_fn_seq_fut sv pseq ta')
          = rget_anti_sequence_fut pseq ta' (beta_tp sv)"
    using False by (simp add: ranti_pseq_fn_seq_fut_eq)
  let ?r = "rget_anti_sequence_fut pseq ta' (beta_tp sv)"
  have disj: "?r = 0 \<or> ?r - 1 \<in> set pseq \<or> ?r - 1 \<notin> set_of ta'"
    by (rule rget_anti_sequence_fut_maximal)
  have main: "?r = 0 \<or> (proj v, ?r - 1) \<notin> absent (set_of ta') ooov\<alpha>"
    using disj
  proof (elim disjE)
    assume "?r = 0" thus ?thesis by blast
  next
    assume "?r - 1 \<in> set pseq"
    hence "(proj v, ?r - 1) \<in> ooov\<alpha>" using inv by simp
    thus ?thesis by simp
  next
    assume "?r - 1 \<notin> set_of ta'"
    thus ?thesis by simp
  qed
  show ?thesis unfolding sq by (rule main)
qed

text \<open>The parked twins.  These need neither the old well-formedness nor
  \<open>set_of ta \<subseteq> set_of ta'\<close>: a parked entry carries no committed run, so its new
  sequence is read off the new channel outright.\<close>

lemma ranti_pseq_fn_seq_extend_run:
  assumes inv: "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
  shows "\<forall>k \<in> {beta_tp sv + 1 .. sequence (ranti_pseq_fn_seq sv pseq ta')}.
           (proj v, k) \<in> absent (set_of ta') ooov\<alpha>"
proof (intro ballI)
  fix k assume k: "k \<in> {beta_tp sv + 1 .. sequence (ranti_pseq_fn_seq sv pseq ta')}"
  have seqeq: "sequence (ranti_pseq_fn_seq sv pseq ta') = rget_anti_sequence pseq ta' (beta_tp sv)"
    by (simp add: ranti_pseq_fn_seq_eq)
  have k1: "beta_tp sv < k" and k2: "k \<le> rget_anti_sequence pseq ta' (beta_tp sv)"
    using k seqeq by auto
  have nb: "k \<notin> set pseq \<and> k \<in> set_of ta'"
    by (rule rget_anti_sequence_no_break[OF k1 k2])
  have "(proj v, k) \<notin> ooov\<alpha>" using nb inv by simp
  thus "(proj v, k) \<in> absent (set_of ta') ooov\<alpha>" using nb by simp
qed

lemma ranti_pseq_fn_seq_extend_maximal:
  assumes inv: "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
  shows "beta_tp sv \<le> sequence (ranti_pseq_fn_seq sv pseq ta')
       \<and> (proj v, sequence (ranti_pseq_fn_seq sv pseq ta') + 1)
           \<notin> absent (set_of ta') ooov\<alpha>"
proof -
  let ?g = "rget_anti_sequence pseq ta' (beta_tp sv)"
  have seqeq: "sequence (ranti_pseq_fn_seq sv pseq ta') = ?g"
    by (simp add: ranti_pseq_fn_seq_eq)
  have fl: "beta_tp sv \<le> ?g" by (rule rget_anti_sequence_floor)
  have mx: "?g + 1 \<in> set pseq \<or> ?g + 1 \<notin> set_of ta'" by (rule rget_anti_sequence_maximal)
  have "(proj v, ?g + 1) \<notin> absent (set_of ta') ooov\<alpha>"
    using mx
  proof (elim disjE)
    assume "?g + 1 \<in> set pseq"
    hence "(proj v, ?g + 1) \<in> ooov\<alpha>" using inv by simp
    thus ?thesis by simp
  next
    assume "?g + 1 \<notin> set_of ta'"
    thus ?thesis by simp
  qed
  thus ?thesis using fl seqeq by simp
qed

text \<open>The geometry lemmas, needed by everything above the leaves: the recomputation moves only the
  \<open>seq\<close> field.\<close>

lemma ranti_pseq_fn_sat_geom:
  "lowest_tp (ranti_pseq_fn_sat s pseq ta) = lowest_tp s
 \<and> highest_tp (ranti_pseq_fn_sat s pseq ta) = highest_tp s
 \<and> lowest_out (ranti_pseq_fn_sat s pseq ta) = lowest_out s
 \<and> highest_out (ranti_pseq_fn_sat s pseq ta) = highest_out s"
  by (simp add: ranti_pseq_fn_sat_eq)

lemma ranti_pseq_fn_seq_geom:
  "beta_tp (ranti_pseq_fn_seq sv pseq ta) = beta_tp sv"
  by (simp add: ranti_pseq_fn_seq_eq)

text \<open>\<^bold>\<open>The two maximality predicates, re-established at the WIDENED set.\<close>  This is the
  packaged form the \<open>_extend\<close> chain consumes, and it is the answer the coordinator asked for:
  the recomputation restores maximality against the grown absence set, so nothing in
  \<open>wf_Sats Temporal.Past\<close> that mentions the absence set positively obstructs the
  generalisation.  What is NOT here, and is the honest remainder, is the OUTPUT-EXACTNESS half of
  \<^const>\<open>wf_Sat\<close> at \<^const>\<open>Temporal.Past\<close> together with
  \<open>region_subsumes\<close> and the coverage clause of \<open>wf_Sats Temporal.Past\<close>: those are
  antitone, they are what \<open>update_sats_time\<close> repairs by EMITTING, and they are the content of
  \<open>update_time_sats_kept_wf_extend\<close> / \<open>_updates_wf_extend\<close> /
  \<open>update_time_union_cover_extend\<close>.\<close>

lemma anti_seq_maximal_extend:
  assumes wf:  "wf_Sats Temporal.Past m proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v sats"
      and inv: "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and sub: "set_of ta \<subseteq> set_of ta'"
  shows "active_seq_maximal proj (absent (set_of ta') ooov\<alpha>) v
           (Sats (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats))
                 (map (\<lambda>sv. ranti_pseq_fn_seq sv pseq ta') (parked sats)))
       \<and> parked_seq_maximal proj (absent (set_of ta') ooov\<alpha>) v
           (Sats (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats))
                 (map (\<lambda>sv. ranti_pseq_fn_seq sv pseq ta') (parked sats)))"
proof (intro conjI)
  have wfact: "\<forall>s\<in>set (active sats).
                 wf_Sat Temporal.Past proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v s"
    using wf by (simp add: wf_Sats_Past_def)
  show "active_seq_maximal proj (absent (set_of ta') ooov\<alpha>) v
          (Sats (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats))
                (map (\<lambda>sv. ranti_pseq_fn_seq sv pseq ta') (parked sats)))"
    unfolding active_seq_maximal_def Sats.sel
  proof (intro ballI)
    fix s' assume "s' \<in> set (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats))"
    then obtain s where sin: "s \<in> set (active sats)" and s': "s' = ranti_pseq_fn_sat s pseq ta'"
      by auto
    have wfs: "wf_Sat Temporal.Past proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v s"
      using wfact sin by blast
    show "(proj v, seq s' + 1) \<notin> absent (set_of ta') ooov\<alpha>"
      unfolding s' by (rule ranti_pseq_fn_sat_extend_maximal[OF wfs inv sub])
  qed
  show "parked_seq_maximal proj (absent (set_of ta') ooov\<alpha>) v
          (Sats (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats))
                (map (\<lambda>sv. ranti_pseq_fn_seq sv pseq ta') (parked sats)))"
    unfolding parked_seq_maximal_def Sats.sel
  proof (intro ballI)
    fix sv' assume "sv' \<in> set (map (\<lambda>sv. ranti_pseq_fn_seq sv pseq ta') (parked sats))"
    then obtain sv where s': "sv' = ranti_pseq_fn_seq sv pseq ta'" by auto
    have mx: "beta_tp sv \<le> sequence (ranti_pseq_fn_seq sv pseq ta')
            \<and> (proj v, sequence (ranti_pseq_fn_seq sv pseq ta') + 1)
                \<notin> absent (set_of ta') ooov\<alpha>"
      by (rule ranti_pseq_fn_seq_extend_maximal
                 [where proj = proj and v = v and sv = sv and ta' = ta' and pseq = pseq, OF inv])
    show "beta_tp sv' \<le> sequence sv'
        \<and> (proj v, sequence sv' + 1) \<notin> absent (set_of ta') ooov\<alpha>"
      unfolding s' using mx by (simp add: ranti_pseq_fn_seq_geom)
  qed
qed

text \<open>And the run conditions of \<^const>\<open>wf_Sat_pre\<close>, at the widened set, for the whole
  recomputed state.  With \<open>anti_seq_maximal_extend\<close> these are every conjunct of
  \<open>wf_Sats Temporal.Past\<close> that reads the absence set POSITIVELY; the antitone conjuncts are
  the remainder named above.\<close>

lemma anti_runs_extend:
  assumes wf:  "wf_Sats Temporal.Past m proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v sats"
      and inv: "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and sub: "set_of ta \<subseteq> set_of ta'"
  shows "(\<forall>s'\<in>set (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats)).
            \<forall>k \<in> {highest_tp s' + 1 .. seq s'}. (proj v, k) \<in> absent (set_of ta') ooov\<alpha>)
       \<and> (\<forall>sv'\<in>set (map (\<lambda>sv. ranti_pseq_fn_seq sv pseq ta') (parked sats)).
            \<forall>k \<in> {beta_tp sv' + 1 .. sequence sv'}.
              (proj v, k) \<in> absent (set_of ta') ooov\<alpha>)"
proof -
  have wfact: "\<forall>s\<in>set (active sats).
                 wf_Sat Temporal.Past proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v s"
    using wf by (simp add: wf_Sats_Past_def)
  have A: "\<forall>s'\<in>set (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats)).
             \<forall>k \<in> {highest_tp s' + 1 .. seq s'}. (proj v, k) \<in> absent (set_of ta') ooov\<alpha>"
  proof (rule ballI)
    fix s' assume "s' \<in> set (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats))"
    then obtain s where sin: "s \<in> set (active sats)" and se: "s' = ranti_pseq_fn_sat s pseq ta'"
      by auto
    have wfs: "wf_Sat Temporal.Past proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v s"
      using wfact sin by blast
    have run: "\<forall>k \<in> {highest_tp s + 1 .. seq (ranti_pseq_fn_sat s pseq ta')}.
                 (proj v, k) \<in> absent (set_of ta') ooov\<alpha>"
      by (rule ranti_pseq_fn_sat_extend_run[OF wfs inv sub])
    show "\<forall>k \<in> {highest_tp s' + 1 .. seq s'}. (proj v, k) \<in> absent (set_of ta') ooov\<alpha>"
      unfolding se using run by (simp add: ranti_pseq_fn_sat_geom)
  qed
  have B: "\<forall>sv'\<in>set (map (\<lambda>sv. ranti_pseq_fn_seq sv pseq ta') (parked sats)).
             \<forall>k \<in> {beta_tp sv' + 1 .. sequence sv'}.
               (proj v, k) \<in> absent (set_of ta') ooov\<alpha>"
  proof (rule ballI)
    fix sv' assume "sv' \<in> set (map (\<lambda>sv. ranti_pseq_fn_seq sv pseq ta') (parked sats))"
    then obtain sv where se: "sv' = ranti_pseq_fn_seq sv pseq ta'" by auto
    have run: "\<forall>k \<in> {beta_tp sv + 1 .. sequence (ranti_pseq_fn_seq sv pseq ta')}.
                 (proj v, k) \<in> absent (set_of ta') ooov\<alpha>"
      by (rule ranti_pseq_fn_seq_extend_run
                 [where proj = proj and v = v and sv = sv and ta' = ta' and pseq = pseq, OF inv])
    show "\<forall>k \<in> {beta_tp sv' + 1 .. sequence sv'}.
            (proj v, k) \<in> absent (set_of ta') ooov\<alpha>"
      unfolding se using run by (simp add: ranti_pseq_fn_seq_geom)
  qed
  show ?thesis using A B by blast
qed

section \<open>The last missing premise shape, and the redirect bundle\<close>

text \<open>\<^bold>\<open>The range replacement for the prefix's \<open>[0 ..< wm\<^sub>\<alpha>]\<close>
  enumeration.\<close>  Every \<open>_extend\<close> lemma above the leaves takes an \<open>inv_i'\<close>/
  \<open>dist_i'\<close> pair: the NEW absent set handed over as a distinct list.  The prefix builds it as
  \<open>filter (\<lambda>k. (proj v, k) \<notin> ooov\<alpha>) [0 ..< wm\<^sub>\<alpha>]\<close> -- the
  \<open>k < wm\<close> shape in its most literal form, and the last place it had to be replaced rather
  than instantiated.  Here the enumeration runs over the completed set itself, which is finite by
  construction.\<close>

definition absent_list ::
  "('a list \<Rightarrow> 'a list) \<Rightarrow> 'a list \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> tpset \<Rightarrow> nat list" where
  "absent_list proj v A t = filter (\<lambda>k. (proj v, k) \<notin> A) (sorted_list_of_set (set_of t))"

lemma set_absent_list:
  "set (absent_list proj v A t) = {k. (proj v, k) \<in> absent (set_of t) A}"
proof -
  have "set (absent_list proj v A t) = {k \<in> set_of t. (proj v, k) \<notin> A}"
    unfolding absent_list_def by (simp add: set_filter)
  also have "\<dots> = {k. (proj v, k) \<in> absent (set_of t) A}" by auto
  finally show ?thesis .
qed

lemma distinct_absent_list: "distinct (absent_list proj v A t)"
  unfolding absent_list_def by simp

text \<open>\<^bold>\<open>The redirect bundle.\<close>  Stated in the style of \<open>since_preservation_layer\<close>
  (Since): it resolves only if every lemma the \<open>_extend\<close> transcription needs to swap in
  actually exists, so it is the check that the port of the chain is unblocked.

  \<^bold>\<open>What it is for, concretely.\<close>  In the prefix core
  \<open>update_sat_seq_extend_wf\<close>  (prefix development) the frontier hypothesis
  \<open>le : wm\<^sub>\<alpha> \<le> i\<close> is consumed at exactly FOUR sites, and nowhere else in the whole
  chain below \<open>wf_Sats_update_sats_time_live_extend\<close>:

  \<^item> :541 \<open>anti_pseq_fn_sat_extend_run[OF old inv le]\<close>
    \<open>\<rightarrow>\<close> \<open>ranti_pseq_fn_sat_extend_run[OF wfs inv sub]\<close>;
  \<^item> :543 \<open>anti_pseq_fn_sat_extend_maximal[OF old inv le]\<close>
    \<open>\<rightarrow>\<close> \<open>ranti_pseq_fn_sat_extend_maximal[OF wfs inv sub]\<close>;
  \<^item> :595 \<open>absent_below wm\<^sub>\<alpha> ooov\<alpha> \<subseteq> absent_below i ooov\<alpha>\<close>
    \<open>\<rightarrow>\<close> \<open>absent_mono_D[OF sub]\<close>;
  \<^item> :631 the interior-cover disjunct, again only the same inclusion
    \<open>\<rightarrow>\<close> \<open>absent_mono_D[OF sub]\<close>.

  So the frontier hypothesis IS the inclusion \<open>A \<subseteq> A'\<close> plus the two leaves, and all
  four replacements are now available.  That is the evidence that the \<open>_extend\<close>
  generalisation needs no new mathematics: it is a transcription with four known redirect points.\<close>

lemmas extend_redirects =
  ranti_pseq_fn_sat_extend_run ranti_pseq_fn_sat_extend_maximal
  ranti_pseq_fn_seq_extend_run ranti_pseq_fn_seq_extend_maximal
  ranti_pseq_fn_sat_geom ranti_pseq_fn_seq_geom
  absent_mono_D absent_grow_mono set_absent_list distinct_absent_list
  anti_seq_maximal_extend anti_runs_extend

section \<open>The \<open>_extend\<close> core over a growing completed set\<close>

text \<open>\<^bold>\<open>The transcription, with the four redirects spent.\<close>  This is
  \<open>update_sat_seq_extend_wf\<close>  (prefix development) with
  \<open>absent_below wm\<^sub>\<alpha> ooov\<alpha> \<rightarrow> absent (set_of ta) ooov\<alpha>\<close>,
  \<open>absent_below i ooov\<alpha> \<rightarrow> absent (set_of ta') ooov\<alpha>\<close>,
  \<open>anti_pseq_fn_sat Past s pseq (i - 1) \<rightarrow> ranti_pseq_fn_sat s pseq ta'\<close>, and
  \<open>le \<rightarrow> sub\<close>.  The four sites where the frontier hypothesis was consumed are the two
  leaf citations and the two inclusion steps; each is now \<open>ranti_pseq_fn_sat_extend_run\<close>,
  \<open>_extend_maximal\<close>, or \<open>absent_mono_D[OF sub]\<close>.  Everything else --
  \<open>qual_band_extend_up\<close>, \<open>qual_band_in_range\<close>, the two anchor-monotonicity lemmas,
  \<open>qual_band_le\<close>, \<open>update_sat_no_fire_Range\<close>, \<open>update_sat_def\<close> -- reads the
  absence set as an opaque parameter and is cited unchanged.\<close>

lemma update_sat_seq_extend_wf:
  assumes wfobs:  "wf_obs_seq obs"
      and old:    "wf_Sat Temporal.Past proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v s"
      and eok:    "sat_endpoints_ok I obs s"
      and inv:    "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and sub:    "set_of ta \<subseteq> set_of ta'"
  shows "wf_Sat Temporal.Past proj I obs (absent (set_of ta') ooov\<alpha>) ooov\<beta> v
           (if new_output (ranti_pseq_fn_sat s pseq ta') (qual_band I obs (lowest_tp s) (Ranges.Range (lowest_tp s) (seq (ranti_pseq_fn_sat s pseq ta')))) \<or> new_output (ranti_pseq_fn_sat s pseq ta') (qual_band I obs (highest_tp s) (Ranges.Range (lowest_tp s) (seq (ranti_pseq_fn_sat s pseq ta'))))
            then fst (update_sat Temporal.Past (ranti_pseq_fn_sat s pseq ta')
                  (qual_band I obs (lowest_tp s) (Ranges.Range (lowest_tp s) (seq (ranti_pseq_fn_sat s pseq ta'))))
                  (qual_band I obs (highest_tp s) (Ranges.Range (lowest_tp s) (seq (ranti_pseq_fn_sat s pseq ta')))))
            else (ranti_pseq_fn_sat s pseq ta'))"
proof -
  define ns where "ns = seq (ranti_pseq_fn_sat s pseq ta')"
  have ltRA: "lowest_tp (ranti_pseq_fn_sat s pseq ta') = lowest_tp s"
   and htRA: "highest_tp (ranti_pseq_fn_sat s pseq ta') = highest_tp s"
   and loRA: "lowest_out (ranti_pseq_fn_sat s pseq ta') = lowest_out s"
   and hoRA: "highest_out (ranti_pseq_fn_sat s pseq ta') = highest_out s"
    using ranti_pseq_fn_sat_geom by (metis)+
  obtain a1 b1 a2 b2 where
        apl: "qual_band I obs (lowest_tp s) (Ranges.Range (lowest_tp s) (seq s)) = Range a1 b1"
    and aph: "qual_band I obs (highest_tp s) (Ranges.Range (lowest_tp s) (seq s)) = Range a2 b2"
    and lo_pl: "lowest_out s = a1"
    and ho_pl: "highest_out s = b2"
    using eok by (auto simp: sat_endpoints_ok_def)
  have lo_eq: "lowest_out s = max a1 (lowest_tp s)"
    using qual_band_bounds(1)[OF apl] lo_pl by (simp add: max.absorb1)
  have ho_eq: "highest_out s = min b2 (seq s)"
    using qual_band_bounds(3)[OF aph] ho_pl by (simp add: min.absorb1)
  have a2ho: "a2 \<le> highest_out s"
    using qual_band_le[OF aph] ho_pl by simp
  from old have preo: "wf_Sat_pre Temporal.Past proj (absent (set_of ta) ooov\<alpha>) ooov\<beta> v s"
    and outo: "{lowest_out s..highest_out s} = {q. \<exists>j. (v,q,j) \<in> SEQ proj (absent (set_of ta) ooov\<alpha>) ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s \<and> tp_qualifies I obs j q}"
    by (auto simp: wf_Sat_def)
  from preo have ltht: "lowest_tp s \<le> highest_tp s" and loho: "lowest_out s \<le> highest_out s"
    and lolt: "lowest_tp s \<le> lowest_out s" and htho: "highest_tp s \<le> highest_out s"
    and hoseq: "highest_out s \<le> seq s" and ltseq: "lowest_tp s \<le> seq s"
    and blt\<beta>: "(v, lowest_tp s) \<in> ooov\<beta>" and bht\<beta>: "(v, highest_tp s) \<in> ooov\<beta>"
    by (auto simp: wf_Sat_pre_Past_unfold)
  have nsge: "seq s \<le> ns" unfolding ns_def by (simp add: ranti_pseq_fn_sat_eq)
  have runi: "\<forall>k\<in>{highest_tp s + 1 .. ns}. (proj v, k) \<in> absent (set_of ta') ooov\<alpha>"
    unfolding ns_def by (rule ranti_pseq_fn_sat_extend_run[OF old inv sub])
  have smaxi: "(proj v, ns + 1) \<notin> absent (set_of ta') ooov\<alpha>"
    unfolding ns_def by (rule ranti_pseq_fn_sat_extend_maximal[OF old inv sub])
  have monoA: "absent (set_of ta) ooov\<alpha> \<subseteq> absent (set_of ta') ooov\<alpha>"
    by (rule absent_mono_D[OF sub])
  obtain b1u where apl': "qual_band I obs (lowest_tp s) (Ranges.Range (lowest_tp s) ns) = Range a1 b1u" and b1u: "b1 \<le> b1u"
    using qual_band_extend_up[OF apl nsge] by blast
  obtain b2u where aph': "qual_band I obs (highest_tp s) (Ranges.Range (lowest_tp s) ns) = Range a2 b2u" and b2u: "b2 \<le> b2u"
    using qual_band_extend_up[OF aph nsge] by blast
  have a1lo: "a1 \<le> lowest_out s" using lo_eq by simp
  have b2ho: "highest_out s \<le> b2u" using ho_eq b2u by simp
  have res_eq: "fst (update_sat Temporal.Past (ranti_pseq_fn_sat s pseq ta')
                  (qual_band I obs (lowest_tp s) (Ranges.Range (lowest_tp s) ns))
                  (qual_band I obs (highest_tp s) (Ranges.Range (lowest_tp s) ns)))
              = Sat (lowest_tp s) (highest_tp s) ns (max a1 (lowest_tp s)) (min b2u ns)"
    unfolding apl' aph' using a1lo b2ho ranti_pseq_fn_sat_geom ns_def
    by (simp add: update_sat_def Let_def min_def max_def ltRA htRA loRA hoRA ns_def[symmetric])
  have ltns: "lowest_tp s \<le> ns" using ltseq nsge by simp
  have htns: "highest_tp s \<le> ns" using htho hoseq nsge by simp
  have bound: "\<And>j q. lowest_tp s \<le> j \<Longrightarrow> j \<le> highest_tp s \<Longrightarrow> j \<le> q \<Longrightarrow> (\<forall>k\<in>{j+1..q}. (proj v,k) \<in> absent (set_of ta') ooov\<alpha>)
                 \<Longrightarrow> tp_qualifies I obs j q \<Longrightarrow> q \<in> {max a1 (lowest_tp s) .. min b2u ns}"
  proof -
    fix j q assume ltj: "lowest_tp s \<le> j" and jht: "j \<le> highest_tp s"
      and jq: "j \<le> q" and runj: "\<forall>k\<in>{j+1..q}. (proj v,k) \<in> absent (set_of ta') ooov\<alpha>" and irq: "tp_qualifies I obs j q"
    have qseq: "q \<le> ns"
    proof (rule ccontr)
      assume "\<not> q \<le> ns" hence "ns + 1 \<le> q" by simp
      moreover have "j + 1 \<le> ns + 1" using jht htns by simp
      ultimately have "ns + 1 \<in> {j+1..q}" by simp
      hence "(proj v, ns + 1) \<in> absent (set_of ta') ooov\<alpha>" using runj by blast
      thus False using smaxi by simp
    qed
    have qmem: "in_range q (qual_band I obs j (Ranges.Range (lowest_tp s) ns))"
      using qual_band_in_range[OF wfobs] irq ltj jq qseq by (auto simp: in_range_def)
    then obtain aj bj where apj: "qual_band I obs j (Ranges.Range (lowest_tp s) ns) = Range aj bj"
      by (cases "qual_band I obs j (Ranges.Range (lowest_tp s) ns)") (auto simp: in_range_def)
    have qaj: "aj \<le> q" and qbj: "q \<le> bj" using qmem apj by (auto simp: in_range_def)
    have el: "a1 \<le> aj" by (rule qual_band_min_anchor_mono[OF wfobs ltj apl' apj])
    have eh: "bj \<le> b2u" by (rule qual_band_max_anchor_mono[OF wfobs jht apj aph'])
    have "a1 \<le> q" using el qaj by simp
    hence ql: "max a1 (lowest_tp s) \<le> q" using ltj jq by simp
    have "q \<le> b2u" using eh qbj by simp
    hence "q \<le> min b2u ns" using qseq by simp
    with ql show "q \<in> {max a1 (lowest_tp s) .. min b2u ns}" by simp
  qed
  have reach': "{max a1 (lowest_tp s) .. min b2u ns} = {q. \<exists>j. (v,q,j) \<in> SEQ proj (absent (set_of ta') ooov\<alpha>) ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s \<and> tp_qualifies I obs j q}"
  proof (rule equalityI; rule subsetI)
    fix q assume qin: "q \<in> {max a1 (lowest_tp s) .. min b2u ns}"
    have qlt: "lowest_tp s \<le> q" and qa1: "a1 \<le> q" and qseq: "q \<le> ns" and qb2u: "q \<le> b2u" using qin by auto
    have loeqa1: "lowest_out s = max a1 (lowest_tp s)" using lo_eq by simp
    consider (mid) "lowest_out s \<le> q \<and> q \<le> highest_out s" | (high) "highest_out s < q" using qin loeqa1 by force
    then show "q \<in> {q. \<exists>j. (v,q,j) \<in> SEQ proj (absent (set_of ta') ooov\<alpha>) ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s \<and> tp_qualifies I obs j q}"
    proof cases
      case mid
      hence "q \<in> {lowest_out s .. highest_out s}" by simp
      with outo obtain j where j: "(v,q,j) \<in> SEQ proj (absent (set_of ta) ooov\<alpha>) ooov\<beta>" "lowest_tp s \<le> j" "j \<le> highest_tp s" "tp_qualifies I obs j q" by blast
      text \<open>\<open>sub\<close> and not \<open>monoA\<close>: \<open>absent_iff\<close> is a simp rule, so
        \<open>auto\<close> has already decomposed both absent sets into their membership form and what it
        needs is the inclusion on \<^const>\<open>set_of\<close> itself.\<close>
      have "(v,q,j) \<in> SEQ proj (absent (set_of ta') ooov\<alpha>) ooov\<beta>"
        using j(1) sub by (auto simp: SEQ_def)
      with j(2,3,4) show ?thesis by blast
    next
      case high
      have qa2: "a2 \<le> q" using high a2ho by simp
      have runht: "\<forall>k\<in>{highest_tp s+1..q}. (proj v,k) \<in> absent (set_of ta') ooov\<alpha>" using runi qseq by auto
      have "(v,q,highest_tp s) \<in> SEQ proj (absent (set_of ta') ooov\<alpha>) ooov\<beta>" using high htho bht\<beta> runht by (auto simp: SEQ_def)
      moreover have "tp_qualifies I obs (highest_tp s) q"
      proof -
        have "in_range q (qual_band I obs (highest_tp s) (Ranges.Range (lowest_tp s) ns))"
          using qa2 qb2u aph' by (simp add: in_range_def)
        thus ?thesis using qual_band_in_range[OF wfobs] by auto
      qed
      ultimately show ?thesis using ltht by blast
    qed
  next
    fix q assume "q \<in> {q. \<exists>j. (v,q,j) \<in> SEQ proj (absent (set_of ta') ooov\<alpha>) ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s \<and> tp_qualifies I obs j q}"
    then obtain j where jb1: "lowest_tp s \<le> j" and jb2: "j \<le> highest_tp s" and sqj: "(v,q,j) \<in> SEQ proj (absent (set_of ta') ooov\<alpha>) ooov\<beta>" and irj: "tp_qualifies I obs j q" by blast
    have jq: "j \<le> q" and rj: "\<forall>k\<in>{j+1..q}. (proj v,k) \<in> absent (set_of ta') ooov\<alpha>" using sqj by (auto simp: SEQ_def)
    show "q \<in> {max a1 (lowest_tp s) .. min b2u ns}" by (rule bound[OF jb1 jb2 jq rj irj])
  qed
  have lo'ho': "max a1 (lowest_tp s) \<le> min b2u ns" using lo_eq ho_eq b2u loho hoseq nsge by simp
  have rs': "region_subsumes proj I obs (absent (set_of ta') ooov\<alpha>) v (Sat (lowest_tp s) (highest_tp s) ns (max a1 (lowest_tp s)) (min b2u ns))"
    unfolding region_subsumes_def Sat.sel
  proof (intro allI impI, elim conjE)
    fix tp ii assume tlt: "lowest_tp s \<le> tp" and tht: "tp \<le> highest_tp s" and ti: "tp \<le> ii"
      and iri: "tp_qualifies I obs tp ii" and runi2: "\<forall>k\<in>{tp+1..<ii+1}. (proj v,k) \<in> absent (set_of ta') ooov\<alpha>"
    have run': "\<forall>k\<in>{tp+1..ii}. (proj v,k) \<in> absent (set_of ta') ooov\<alpha>" using runi2 by auto
    have "ii \<in> {max a1 (lowest_tp s) .. min b2u ns}" by (rule bound[OF tlt tht ti run' iri])
    thus "max a1 (lowest_tp s) \<le> ii \<and> ii \<le> min b2u ns" by simp
  qed
  have mixed: "\<forall>k\<in>{Suc (lowest_tp s)..highest_tp s - 1}. (proj v, k) \<in> absent (set_of ta') ooov\<alpha> \<or> (v, k) \<in> ooov\<beta>"
  proof
    fix k assume k: "k \<in> {Suc (lowest_tp s)..highest_tp s - 1}"
    have "(proj v, k) \<in> absent (set_of ta) ooov\<alpha> \<or> (v, k) \<in> ooov\<beta>" using preo k by (auto simp: wf_Sat_pre_Past_unfold)
    thus "(proj v, k) \<in> absent (set_of ta') ooov\<alpha> \<or> (v, k) \<in> ooov\<beta>" using monoA by blast
  qed
  have pre': "wf_Sat_pre Temporal.Past proj (absent (set_of ta') ooov\<alpha>) ooov\<beta> v (Sat (lowest_tp s) (highest_tp s) ns (max a1 (lowest_tp s)) (min b2u ns))"
    using ltht lo'ho' ltns htns htho b2ho lolt blt\<beta> bht\<beta> mixed runi
    by (auto simp: wf_Sat_pre_Past_unfold)
  have coreWf: "wf_Sat Temporal.Past proj I obs (absent (set_of ta') ooov\<alpha>) ooov\<beta> v (fst (update_sat Temporal.Past (ranti_pseq_fn_sat s pseq ta') (qual_band I obs (lowest_tp s) (Ranges.Range (lowest_tp s) ns)) (qual_band I obs (highest_tp s) (Ranges.Range (lowest_tp s) ns))))"
    unfolding res_eq using pre' reach' rs' by (simp add: wf_Sat_def)
  have a1lt: "lowest_tp s \<le> a1"
  proof -
    have "in_range a1 (qual_band I obs (lowest_tp s) (Ranges.Range (lowest_tp s) ns))"
      by (simp add: apl' in_range_def qual_band_le[OF apl'])
    with qual_band_in_range[OF wfobs] show ?thesis by (auto simp: in_range_def)
  qed
  have b1ns: "b1u \<le> ns"
  proof -
    have "in_range b1u (qual_band I obs (lowest_tp s) (Ranges.Range (lowest_tp s) ns))"
      by (simp add: apl' in_range_def qual_band_le[OF apl'])
    with qual_band_in_range[OF wfobs] show ?thesis by (auto simp: in_range_def)
  qed
  have a2lt: "lowest_tp s \<le> a2"
  proof -
    have "in_range a2 (qual_band I obs (highest_tp s) (Ranges.Range (lowest_tp s) ns))"
      by (simp add: aph' in_range_def qual_band_le[OF aph'])
    with qual_band_in_range[OF wfobs] show ?thesis by (auto simp: in_range_def)
  qed
  have b2ns: "b2u \<le> ns"
  proof -
    have "in_range b2u (qual_band I obs (highest_tp s) (Ranges.Range (lowest_tp s) ns))"
      by (simp add: aph' in_range_def qual_band_le[OF aph'])
    with qual_band_in_range[OF wfobs] show ?thesis by (auto simp: in_range_def)
  qed
  have RAeq: "ranti_pseq_fn_sat s pseq ta' = Sat (lowest_tp s) (highest_tp s) ns (lowest_out s) (highest_out s)"
    unfolding ns_def by (simp add: ranti_pseq_fn_sat_eq)
  have honse: "highest_out s \<le> ns" using hoseq nsge by linarith
  have nofire: "\<not> (new_output (ranti_pseq_fn_sat s pseq ta') (qual_band I obs (lowest_tp s) (Ranges.Range (lowest_tp s) ns)) \<or> new_output (ranti_pseq_fn_sat s pseq ta') (qual_band I obs (highest_tp s) (Ranges.Range (lowest_tp s) ns))) \<Longrightarrow> fst (update_sat Temporal.Past (ranti_pseq_fn_sat s pseq ta') (qual_band I obs (lowest_tp s) (Ranges.Range (lowest_tp s) ns)) (qual_band I obs (highest_tp s) (Ranges.Range (lowest_tp s) ns))) = ranti_pseq_fn_sat s pseq ta'"
  proof -
    assume nc: "\<not> (new_output (ranti_pseq_fn_sat s pseq ta') (qual_band I obs (lowest_tp s) (Ranges.Range (lowest_tp s) ns)) \<or> new_output (ranti_pseq_fn_sat s pseq ta') (qual_band I obs (highest_tp s) (Ranges.Range (lowest_tp s) ns)))"
    have np: "\<not> new_output (Sat (lowest_tp s) (highest_tp s) ns (lowest_out s) (highest_out s)) (Ranges.Range a1 b1u)" using nc apl' RAeq by simp
    have nc2: "\<not> new_output (Sat (lowest_tp s) (highest_tp s) ns (lowest_out s) (highest_out s)) (Ranges.Range a2 b2u)" using nc aph' RAeq by simp
    have "fst (update_sat Temporal.Past (Sat (lowest_tp s) (highest_tp s) ns (lowest_out s) (highest_out s)) (Ranges.Range a1 b1u) (Ranges.Range a2 b2u)) = Sat (lowest_tp s) (highest_tp s) ns (lowest_out s) (highest_out s)"
      by (rule update_sat_no_fire_Range[OF np nc2]) (use lolt honse a1lt b1ns a2lt b2ns qual_band_le[OF apl'] qual_band_le[OF aph'] in simp_all)
    thus ?thesis unfolding apl' aph' RAeq by simp
  qed
  show ?thesis using coreWf nofire
    by (cases "new_output (ranti_pseq_fn_sat s pseq ta') (qual_band I obs (lowest_tp s) (Ranges.Range (lowest_tp s) ns)) \<or> new_output (ranti_pseq_fn_sat s pseq ta') (qual_band I obs (highest_tp s) (Ranges.Range (lowest_tp s) ns))")
       (auto simp add: ns_def)
qed

text \<open>The endpoint twin.  Worth noting: its prefix ancestor declares \<open>inv\<close> and \<open>le\<close>
  and uses NEITHER -- the endpoint bookkeeping never consults the absence set, only the geometry.  So
  this one is a transcription with no redirects at all, and the two premises are kept solely so it
  drops into \<open>split_active_extend_eok\<close> beside its partner.\<close>

lemma update_sat_seq_extend_eok:
  assumes wfobs:  "wf_obs_seq obs"
      and old:    "wf_Sat Temporal.Past proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v s"
      and eok:    "sat_endpoints_ok I obs s"
      and inv:    "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and sub:    "set_of ta \<subseteq> set_of ta'"
  shows "sat_endpoints_ok I obs
           (if new_output (ranti_pseq_fn_sat s pseq ta') (qual_band I obs (lowest_tp s) (Ranges.Range (lowest_tp s) (seq (ranti_pseq_fn_sat s pseq ta')))) \<or> new_output (ranti_pseq_fn_sat s pseq ta') (qual_band I obs (highest_tp s) (Ranges.Range (lowest_tp s) (seq (ranti_pseq_fn_sat s pseq ta'))))
            then fst (update_sat Temporal.Past (ranti_pseq_fn_sat s pseq ta') (qual_band I obs (lowest_tp s) (Ranges.Range (lowest_tp s) (seq (ranti_pseq_fn_sat s pseq ta')))) (qual_band I obs (highest_tp s) (Ranges.Range (lowest_tp s) (seq (ranti_pseq_fn_sat s pseq ta')))))
            else (ranti_pseq_fn_sat s pseq ta'))"
proof -
  define ns where "ns = seq (ranti_pseq_fn_sat s pseq ta')"
  have ltRA: "lowest_tp (ranti_pseq_fn_sat s pseq ta') = lowest_tp s"
   and htRA: "highest_tp (ranti_pseq_fn_sat s pseq ta') = highest_tp s"
   and loRA: "lowest_out (ranti_pseq_fn_sat s pseq ta') = lowest_out s"
   and hoRA: "highest_out (ranti_pseq_fn_sat s pseq ta') = highest_out s"
    using ranti_pseq_fn_sat_geom by (metis)+
  obtain a1 b1 a2 b2 where
        apl: "qual_band I obs (lowest_tp s) (Ranges.Range (lowest_tp s) (seq s)) = Range a1 b1"
    and aph: "qual_band I obs (highest_tp s) (Ranges.Range (lowest_tp s) (seq s)) = Range a2 b2"
    and lo_pl: "lowest_out s = a1"
    and ho_pl: "highest_out s = b2"
    using eok by (auto simp: sat_endpoints_ok_def)
  have lo_eq: "lowest_out s = max a1 (lowest_tp s)"
    using qual_band_bounds(1)[OF apl] lo_pl by (simp add: max.absorb1)
  have ho_eq: "highest_out s = min b2 (seq s)"
    using qual_band_bounds(3)[OF aph] ho_pl by (simp add: min.absorb1)
  have a2ho: "a2 \<le> highest_out s"
    using qual_band_le[OF aph] ho_pl by simp
  from old have preo: "wf_Sat_pre Temporal.Past proj (absent (set_of ta) ooov\<alpha>) ooov\<beta> v s" by (auto simp: wf_Sat_def)
  from preo have loho: "lowest_out s \<le> highest_out s" and lolt: "lowest_tp s \<le> lowest_out s"
    and hoseq: "highest_out s \<le> seq s" and ltseq: "lowest_tp s \<le> seq s" and ltht: "lowest_tp s \<le> highest_tp s"
    by (auto simp: wf_Sat_pre_Past_unfold)
  have nsge: "seq s \<le> ns" unfolding ns_def by (simp add: ranti_pseq_fn_sat_eq)
  obtain b1u where apl': "qual_band I obs (lowest_tp s) (Ranges.Range (lowest_tp s) (ns)) = Range a1 b1u" and b1u: "b1 \<le> b1u"
    using qual_band_extend_up[OF apl nsge] by blast
  obtain b2u where aph': "qual_band I obs (highest_tp s) (Ranges.Range (lowest_tp s) (ns)) = Range a2 b2u" and b2u: "b2 \<le> b2u"
    using qual_band_extend_up[OF aph nsge] by blast
  have a1lo: "a1 \<le> lowest_out s" using lo_eq by simp
  have b2ho: "highest_out s \<le> b2u" using ho_eq b2u by simp
  have ab1u: "a1 \<le> b1u" using qual_band_le[OF apl'] .
  have ab2u: "a2 \<le> b2u" using qual_band_le[OF aph'] .
  have honse: "highest_out s \<le> ns" using hoseq nsge by linarith
  have a1ge: "lowest_tp s \<le> a1"
  proof -
    have "in_range a1 (qual_band I obs (lowest_tp s) (Ranges.Range (lowest_tp s) (ns)))" using apl' ab1u by (simp add: in_range_def)
    with qual_band_in_range[OF wfobs] show ?thesis by (auto simp: in_range_def)
  qed
  have a2ge: "lowest_tp s \<le> a2"
  proof -
    have "in_range a2 (qual_band I obs (highest_tp s) (Ranges.Range (lowest_tp s) (ns)))" using aph' ab2u by (simp add: in_range_def)
    with qual_band_in_range[OF wfobs] show ?thesis by (auto simp: in_range_def)
  qed
  have b1ns: "b1u \<le> ns"
  proof -
    have "in_range b1u (qual_band I obs (lowest_tp s) (Ranges.Range (lowest_tp s) (ns)))" using apl' ab1u by (simp add: in_range_def)
    with qual_band_in_range[OF wfobs] show ?thesis by (auto simp: in_range_def)
  qed
  have b2ns: "b2u \<le> ns"
  proof -
    have "in_range b2u (qual_band I obs (highest_tp s) (Ranges.Range (lowest_tp s) (ns)))" using aph' ab2u by (simp add: in_range_def)
    with qual_band_in_range[OF wfobs] show ?thesis by (auto simp: in_range_def)
  qed
  have a2ns: "a2 \<le> ns" using ab2u b2ns by linarith
  have res_eq: "fst (update_sat Temporal.Past (ranti_pseq_fn_sat s pseq ta') (qual_band I obs (lowest_tp s) (Ranges.Range (lowest_tp s) (ns))) (qual_band I obs (highest_tp s) (Ranges.Range (lowest_tp s) (ns))))
              = Sat (lowest_tp s) (highest_tp s) ns (max a1 (lowest_tp s)) (min b2u ns)"
    unfolding apl' aph' using a1lo b2ho ranti_pseq_fn_sat_geom ns_def
    by (simp add: update_sat_def Let_def min_def max_def ltRA htRA loRA hoRA ns_def[symmetric])
  have RAeq: "ranti_pseq_fn_sat s pseq ta' = Sat (lowest_tp s) (highest_tp s) ns (lowest_out s) (highest_out s)"
    unfolding ns_def by (simp add: ranti_pseq_fn_sat_eq)
  have fireEok: "sat_endpoints_ok I obs (fst (update_sat Temporal.Past (ranti_pseq_fn_sat s pseq ta') (qual_band I obs (lowest_tp s) (Ranges.Range (lowest_tp s) (ns))) (qual_band I obs (highest_tp s) (Ranges.Range (lowest_tp s) (ns)))))"
    unfolding res_eq sat_endpoints_ok_def Sat.sel
    using apl' aph' a1ge b2ns
    by (auto simp: max.absorb1 min.absorb1 intro!: exI[of _ a1] exI[of _ b1u] exI[of _ a2] exI[of _ b2u])
  show ?thesis
  proof (cases "new_output (ranti_pseq_fn_sat s pseq ta') (qual_band I obs (lowest_tp s) (Ranges.Range (lowest_tp s) (ns))) \<or> new_output (ranti_pseq_fn_sat s pseq ta') (qual_band I obs (highest_tp s) (Ranges.Range (lowest_tp s) (ns)))")
    case True thus ?thesis using fireEok by (simp add: ns_def)
  next
    case False
    have np: "\<not> new_output (Sat (lowest_tp s) (highest_tp s) ns (lowest_out s) (highest_out s)) (Ranges.Range (a1) (b1u))" using False apl' RAeq by simp
    have nc2: "\<not> new_output (Sat (lowest_tp s) (highest_tp s) ns (lowest_out s) (highest_out s)) (Ranges.Range (a2) (b2u))" using False aph' RAeq by simp
    have idf: "fst (update_sat Temporal.Past (Sat (lowest_tp s) (highest_tp s) ns (lowest_out s) (highest_out s)) (Ranges.Range (a1) (b1u)) (Ranges.Range (a2) (b2u))) = Sat (lowest_tp s) (highest_tp s) ns (lowest_out s) (highest_out s)"
      by (rule update_sat_no_fire_Range[OF np nc2]) (use lolt honse a1ge ab1u b1ns a2ge ab2u b2ns in simp_all)
    have idn: "fst (update_sat Temporal.Past (ranti_pseq_fn_sat s pseq ta') (qual_band I obs (lowest_tp s) (Ranges.Range (lowest_tp s) (ns))) (qual_band I obs (highest_tp s) (Ranges.Range (lowest_tp s) (ns)))) = (ranti_pseq_fn_sat s pseq ta')"
      using idf unfolding apl' aph' RAeq by simp
    show ?thesis using False fireEok idn by (simp add: ns_def)
  qed
qed

section \<open>The \<open>le\<close>-free plumbing of the \<open>_extend\<close> chain\<close>

text \<open>None of these consumes the frontier hypothesis -- three of them declare it and never use it,
  which the trace already predicted -- so each is a transcription with the recomputation and the two
  absent sets renamed.  Two of the prefix proofs finish with \<open>smt\<close>; both are replaced by a
  \<open>rule\<close> citation here, because the range leaves deliver exactly the fact the \<open>smt\<close>
  call was searching for.  That is not a stylistic preference: \<open>smt\<close> is off limits in this
  development, and the substitution is what makes the transcription legal rather than blocked.\<close>

lemma split_active_extend_wf:
  assumes wfobs: "wf_obs_seq obs"
      and inv:   "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and sub:   "set_of ta \<subseteq> set_of ta'"
      and sats0wf: "\<forall>s0\<in>set as0. wf_Sat Temporal.Past proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v s0 \<and> sat_endpoints_ok I obs s0"
  shows "\<forall>s \<in> set (fst (split_on_opt_time_active Temporal.Past (map (\<lambda>s0. ranti_pseq_fn_sat s0 pseq ta') as0) [] [] [] obs I))
              \<union> set (fst (snd (split_on_opt_time_active Temporal.Past (map (\<lambda>s0. ranti_pseq_fn_sat s0 pseq ta') as0) [] [] [] obs I))).
         wf_Sat Temporal.Past proj I obs (absent (set_of ta') ooov\<alpha>) ooov\<beta> v s"
proof
  fix s
  assume "s \<in> set (fst (split_on_opt_time_active Temporal.Past (map (\<lambda>s0. ranti_pseq_fn_sat s0 pseq ta') as0) [] [] [] obs I))
              \<union> set (fst (snd (split_on_opt_time_active Temporal.Past (map (\<lambda>s0. ranti_pseq_fn_sat s0 pseq ta') as0) [] [] [] obs I)))"
  hence "s \<in> (\<lambda>e. if new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                      \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                  then fst (update_sat Temporal.Past e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                                                      (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))
                  else e) ` set (map (\<lambda>s0. ranti_pseq_fn_sat s0 pseq ta') as0)"
    using split_active_set[of "map (\<lambda>s0. ranti_pseq_fn_sat s0 pseq ta') as0" "[]" "[]" "[]" obs I] by auto
  then obtain e where ein: "e \<in> set (map (\<lambda>s0. ranti_pseq_fn_sat s0 pseq ta') as0)"
    and seqe: "s = (if new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                        \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                    then fst (update_sat Temporal.Past e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                                                        (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))
                    else e)" by blast
  from ein obtain s0 where s0in: "s0 \<in> set as0" and es0: "e = ranti_pseq_fn_sat s0 pseq ta'" by auto
  have sw: "wf_Sat Temporal.Past proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v s0"
   and se: "sat_endpoints_ok I obs s0" using sats0wf s0in by auto
  have geomlo: "lowest_tp (ranti_pseq_fn_sat s0 pseq ta') = lowest_tp s0"
   and geomhi: "highest_tp (ranti_pseq_fn_sat s0 pseq ta') = highest_tp s0"
    using ranti_pseq_fn_sat_geom by blast+
  show "wf_Sat Temporal.Past proj I obs (absent (set_of ta') ooov\<alpha>) ooov\<beta> v s"
    unfolding seqe es0 geomlo geomhi
    by (rule update_sat_seq_extend_wf[OF wfobs sw se inv sub])
qed

lemma split_active_extend_eok:
  assumes wfobs: "wf_obs_seq obs"
      and inv:   "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and sub:   "set_of ta \<subseteq> set_of ta'"
      and sats0wf: "\<forall>s0\<in>set as0. wf_Sat Temporal.Past proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v s0 \<and> sat_endpoints_ok I obs s0"
  shows "\<forall>s \<in> set (fst (split_on_opt_time_active Temporal.Past (map (\<lambda>s0. ranti_pseq_fn_sat s0 pseq ta') as0) [] [] [] obs I))
              \<union> set (fst (snd (split_on_opt_time_active Temporal.Past (map (\<lambda>s0. ranti_pseq_fn_sat s0 pseq ta') as0) [] [] [] obs I))).
         sat_endpoints_ok I obs s"
proof
  fix s
  assume "s \<in> set (fst (split_on_opt_time_active Temporal.Past (map (\<lambda>s0. ranti_pseq_fn_sat s0 pseq ta') as0) [] [] [] obs I))
              \<union> set (fst (snd (split_on_opt_time_active Temporal.Past (map (\<lambda>s0. ranti_pseq_fn_sat s0 pseq ta') as0) [] [] [] obs I)))"
  hence "s \<in> (\<lambda>e. if new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                      \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                  then fst (update_sat Temporal.Past e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                                                      (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))
                  else e) ` set (map (\<lambda>s0. ranti_pseq_fn_sat s0 pseq ta') as0)"
    using split_active_set[of "map (\<lambda>s0. ranti_pseq_fn_sat s0 pseq ta') as0" "[]" "[]" "[]" obs I] by auto
  then obtain e where ein: "e \<in> set (map (\<lambda>s0. ranti_pseq_fn_sat s0 pseq ta') as0)"
    and seqe: "s = (if new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                        \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                    then fst (update_sat Temporal.Past e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                                                        (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))
                    else e)" by blast
  from ein obtain s0 where s0in: "s0 \<in> set as0" and es0: "e = ranti_pseq_fn_sat s0 pseq ta'" by auto
  have sw: "wf_Sat Temporal.Past proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v s0"
   and se: "sat_endpoints_ok I obs s0" using sats0wf s0in by auto
  have geomlo: "lowest_tp (ranti_pseq_fn_sat s0 pseq ta') = lowest_tp s0"
   and geomhi: "highest_tp (ranti_pseq_fn_sat s0 pseq ta') = highest_tp s0"
    using ranti_pseq_fn_sat_geom by blast+
  show "sat_endpoints_ok I obs s"
    unfolding seqe es0 geomlo geomhi
    by (rule update_sat_seq_extend_eok[OF wfobs sw se inv sub])
qed

text \<open>\<^bold>\<open>The first \<open>smt\<close> replacement.\<close>  The prefix maximality step here is a
  nine-lemma \<open>smt (verit, ccfv_SIG)\<close> blob reconstructing that the parked sequence is maximal at
  the new set.  \<open>ranti_pseq_fn_seq_extend_maximal\<close> is exactly that statement, so the step
  becomes one \<open>rule\<close>.\<close>

lemma update_time_parked_ready_extend:
  assumes wf:      "wf_Sats Temporal.Past m proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v sats"
      and inv:     "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and inv_i':  "set pseq_i' = {k. (proj v, k) \<in> absent (set_of ta') ooov\<alpha>}"
      and dist_i': "distinct pseq_i'"
  shows "\<forall>sv\<in>set (parked sats). (v, beta_tp sv) \<in> ooov\<beta>
           \<and> sequence (ranti_pseq_fn_seq sv pseq ta') = up (get_pseq Temporal.Past (beta_tp sv) pseq_i')"
proof
  fix sv assume svin: "sv \<in> set (parked sats)"
  have b: "(v, beta_tp sv) \<in> ooov\<beta>" using wf svin by (simp add: wf_Sats_Past_def)
  have run_i: "\<forall>k\<in>{beta_tp sv + 1 .. sequence (ranti_pseq_fn_seq sv pseq ta')}.
                 (proj v, k) \<in> absent (set_of ta') ooov\<alpha>"
    by (rule ranti_pseq_fn_seq_extend_run
               [where proj = proj and v = v and sv = sv and ta' = ta' and pseq = pseq, OF inv])
  have mx: "beta_tp sv \<le> sequence (ranti_pseq_fn_seq sv pseq ta')
          \<and> (proj v, sequence (ranti_pseq_fn_seq sv pseq ta') + 1)
              \<notin> absent (set_of ta') ooov\<alpha>"
    by (rule ranti_pseq_fn_seq_extend_maximal
               [where proj = proj and v = v and sv = sv and ta' = ta' and pseq = pseq, OF inv])
  have max_i: "(proj v, sequence (ranti_pseq_fn_seq sv pseq ta') + 1)
                 \<notin> absent (set_of ta') ooov\<alpha>" using mx by blast
  have floor: "beta_tp sv \<le> sequence (ranti_pseq_fn_seq sv pseq ta')" using mx by blast
  have run_i': "\<forall>k. beta_tp sv < k \<and> k \<le> sequence (ranti_pseq_fn_seq sv pseq ta')
                  \<longrightarrow> (proj v, k) \<in> absent (set_of ta') ooov\<alpha>"
    using run_i by auto
  have lower: "sequence (ranti_pseq_fn_seq sv pseq ta')
             \<le> up (get_pseq Temporal.Past (beta_tp sv) pseq_i')"
    by (rule get_pseq_run_complete[where proj=proj and v=v, OF inv_i' dist_i' run_i'])
  have upper: "up (get_pseq Temporal.Past (beta_tp sv) pseq_i')
             \<le> sequence (ranti_pseq_fn_seq sv pseq ta')"
  proof (rule ccontr)
    assume "\<not> up (get_pseq Temporal.Past (beta_tp sv) pseq_i')
              \<le> sequence (ranti_pseq_fn_seq sv pseq ta')"
    hence ge: "sequence (ranti_pseq_fn_seq sv pseq ta') + 1
             \<le> up (get_pseq Temporal.Past (beta_tp sv) pseq_i')" by simp
    have lt: "beta_tp sv < sequence (ranti_pseq_fn_seq sv pseq ta') + 1" using floor by simp
    from get_pseq_run_alpha[where proj=proj and v=v, OF inv_i' lt ge]
    have "(proj v, sequence (ranti_pseq_fn_seq sv pseq ta') + 1)
            \<in> absent (set_of ta') ooov\<alpha>" .
    thus False using max_i by simp
  qed
  show "(v, beta_tp sv) \<in> ooov\<beta>
      \<and> sequence (ranti_pseq_fn_seq sv pseq ta') = up (get_pseq Temporal.Past (beta_tp sv) pseq_i')"
    using b lower upper by simp
qed

text \<open>\<^bold>\<open>The second \<open>smt\<close> replacement.\<close>  The prefix closes with
  \<open>smt (verit) pbeta pready psort update_time_parked_wf_pre\<close>; the three facts are exactly that
  lemma's three premises in order, so \<open>rule\<close> serves.\<close>

lemma update_time_sats_parked_wf_extend:
  assumes wf:  "wf_Sats Temporal.Past m proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v sats"
      and inv: "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
  shows "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) (fst (split_on_opt_time_passive Temporal.Past (map (\<lambda>sv. ranti_pseq_fn_seq sv pseq ta') (parked sats)) [] [] [] obs I))
       \<and> (\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Past (map (\<lambda>sv. ranti_pseq_fn_seq sv pseq ta') (parked sats)) [] [] [] obs I)). \<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> absent (set_of ta') ooov\<alpha>)
       \<and> (\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Past (map (\<lambda>sv. ranti_pseq_fn_seq sv pseq ta') (parked sats)) [] [] [] obs I)). (v, beta_tp s) \<in> ooov\<beta>)"
proof -
  have pC3: "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) (parked sats)"
    using wf by (simp add: wf_Sats_Past_def)
  have psort: "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) (map (\<lambda>sv. ranti_pseq_fn_seq sv pseq ta') (parked sats))"
    using pC3 by (simp add: sorted_wrt_map ranti_pseq_fn_seq_geom)
  have pready: "\<forall>s\<in>set (map (\<lambda>sv. ranti_pseq_fn_seq sv pseq ta') (parked sats)). beta_tp s \<le> sequence s \<and> (\<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> absent (set_of ta') ooov\<alpha>)"
  proof
    fix s assume "s \<in> set (map (\<lambda>sv. ranti_pseq_fn_seq sv pseq ta') (parked sats))"
    then obtain sv where sv: "sv \<in> set (parked sats)" and es: "s = ranti_pseq_fn_seq sv pseq ta'" by auto
    have bts: "beta_tp s = beta_tp sv" unfolding es by (rule ranti_pseq_fn_seq_geom)
    have mx: "beta_tp sv \<le> sequence (ranti_pseq_fn_seq sv pseq ta')
            \<and> (proj v, sequence (ranti_pseq_fn_seq sv pseq ta') + 1) \<notin> absent (set_of ta') ooov\<alpha>"
      by (rule ranti_pseq_fn_seq_extend_maximal
                 [where proj = proj and v = v and sv = sv and ta' = ta' and pseq = pseq, OF inv])
    have run: "\<forall>k\<in>{beta_tp sv + 1 .. sequence (ranti_pseq_fn_seq sv pseq ta')}. (proj v, k) \<in> absent (set_of ta') ooov\<alpha>"
      by (rule ranti_pseq_fn_seq_extend_run
                 [where proj = proj and v = v and sv = sv and ta' = ta' and pseq = pseq, OF inv])
    show "beta_tp s \<le> sequence s \<and> (\<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> absent (set_of ta') ooov\<alpha>)"
      unfolding es using mx run bts es by simp
  qed
  have pbeta: "\<forall>s\<in>set (map (\<lambda>sv. ranti_pseq_fn_seq sv pseq ta') (parked sats)). (v, beta_tp s) \<in> ooov\<beta>"
  proof
    fix s assume "s \<in> set (map (\<lambda>sv. ranti_pseq_fn_seq sv pseq ta') (parked sats))"
    then obtain sv where sv: "sv \<in> set (parked sats)" and es: "s = ranti_pseq_fn_seq sv pseq ta'" by auto
    have "(v, beta_tp sv) \<in> ooov\<beta>" using wf sv by (simp add: wf_Sats_Past_def)
    thus "(v, beta_tp s) \<in> ooov\<beta>" unfolding es by (simp add: ranti_pseq_fn_seq_geom)
  qed
  show ?thesis
    by (rule update_time_parked_wf_pre[where proj = proj and v = v, OF psort pready pbeta])
qed

lemma update_time_sats_kept_wf_extend:
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats Temporal.Past m proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v sats"
      and inv:   "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and sub:   "set_of ta \<subseteq> set_of ta'"
  shows "(\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Past (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats)) [] [] [] obs I)). wf_Sat Temporal.Past proj I obs (absent (set_of ta') ooov\<alpha>) ooov\<beta> v s)
       \<and> sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (fst (split_on_opt_time_active Temporal.Past (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats)) [] [] [] obs I))
       \<and> \<not> overlap (fst (split_on_opt_time_active Temporal.Past (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats)) [] [] [] obs I)) Temporal.Past
       \<and> (\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Past (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats)) [] [] [] obs I)). sat_endpoints_ok I obs s)"
proof -
  have aC1: "\<forall>s\<in>set (active sats). wf_Sat Temporal.Past proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v s"
    using wf by (simp add: wf_Sats_Past_def)
  have aC2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (active sats)" using wf by (simp add: wf_Sats_Past_def)
  have aC4: "\<not> overlap (active sats) Temporal.Past" using wf by (simp add: wf_Sats_Past_def)
  have aC6: "\<forall>s\<in>set (active sats). sat_endpoints_ok I obs s" using wf by (simp add: wf_Sats_Past_def)
  have sats0wf: "\<forall>s0\<in>set (active sats). wf_Sat Temporal.Past proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v s0 \<and> sat_endpoints_ok I obs s0"
    using aC1 aC6 by blast
  have kept_wf: "\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Past (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats)) [] [] [] obs I)). wf_Sat Temporal.Past proj I obs (absent (set_of ta') ooov\<alpha>) ooov\<beta> v s"
    using split_active_extend_wf[OF wfobs inv sub sats0wf] by blast
  have kept_eok: "\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Past (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats)) [] [] [] obs I)). sat_endpoints_ok I obs s"
    using split_active_extend_eok[OF wfobs inv sub sats0wf] by blast
  have keq: "(fst (split_on_opt_time_active Temporal.Past (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats)) [] [] [] obs I)) = filter (\<lambda>e. \<not> (new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                              \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))) (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats))"
    by (rule split_active_kept_sublist)
  have aC2map: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats))"
    using aC2 by (simp add: sorted_wrt_map ranti_pseq_fn_sat_geom)
  have kept_sorted: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (fst (split_on_opt_time_active Temporal.Past (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats)) [] [] [] obs I))"
    unfolding keq by (rule sorted_wrt_filter_keep[OF aC2map])
  have ga0: "sorted_wrt (\<lambda>a b. highest_out a + 1 < lowest_out b) (active sats)"
    by (rule out_gap_sorted[OF aC1 aC2 aC4 wfobs])
  have gamap: "sorted_wrt (\<lambda>a b. highest_out a + 1 < lowest_out b) (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats))"
    using ga0 by (simp add: sorted_wrt_map ranti_pseq_fn_sat_geom)
  have gf: "sorted_wrt (\<lambda>a b. highest_out a + 1 < lowest_out b) (fst (split_on_opt_time_active Temporal.Past (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats)) [] [] [] obs I))"
    unfolding keq by (rule sorted_wrt_filter_keep[OF gamap])
  have kept_nov: "\<not> overlap (fst (split_on_opt_time_active Temporal.Past (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats)) [] [] [] obs I)) Temporal.Past"
    by (rule out_gap_imp_no_overlap[OF kept_wf gf])
  show ?thesis using kept_wf kept_sorted kept_nov kept_eok by blast
qed

lemma update_time_sats_updates_wf_extend:
  assumes wfobs:   "wf_obs_seq obs"
      and wf:      "wf_Sats Temporal.Past m proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v sats"
      and inv:     "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and sub:     "set_of ta \<subseteq> set_of ta'"
      and inv_i':  "set pseq_i' = {k. (proj v, k) \<in> absent (set_of ta') ooov\<alpha>}"
      and dist_i': "distinct pseq_i'"
  shows "\<forall>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Past (map (\<lambda>sv. ranti_pseq_fn_seq sv pseq ta') (parked sats)) [] [] [] obs I)) @ fst (snd (split_on_opt_time_active Temporal.Past (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats)) [] [] [] obs I))). wf_Sat Temporal.Past proj I obs (absent (set_of ta') ooov\<alpha>) ooov\<beta> v s \<and> sat_endpoints_ok I obs s"
proof -
  have aC1: "\<forall>s\<in>set (active sats). wf_Sat Temporal.Past proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v s"
    using wf by (simp add: wf_Sats_Past_def)
  have aC6: "\<forall>s\<in>set (active sats). sat_endpoints_ok I obs s" using wf by (simp add: wf_Sats_Past_def)
  have sats0wf: "\<forall>s0\<in>set (active sats). wf_Sat Temporal.Past proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v s0 \<and> sat_endpoints_ok I obs s0"
    using aC1 aC6 by blast
  have updated_wf: "\<forall>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Past (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats)) [] [] [] obs I))). wf_Sat Temporal.Past proj I obs (absent (set_of ta') ooov\<alpha>) ooov\<beta> v s"
    using split_active_extend_wf[OF wfobs inv sub sats0wf] by blast
  have updated_eok: "\<forall>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Past (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats)) [] [] [] obs I))). sat_endpoints_ok I obs s"
    using split_active_extend_eok[OF wfobs inv sub sats0wf] by blast
  have ready_ext: "\<forall>sv\<in>set (parked sats). (v, beta_tp sv) \<in> ooov\<beta> \<and> sequence (ranti_pseq_fn_seq sv pseq ta') = up (get_pseq Temporal.Past (beta_tp sv) pseq_i')"
    by (rule update_time_parked_ready_extend[OF wf inv inv_i' dist_i'])
  have ready_map: "\<forall>s\<in>set (map (\<lambda>sv. ranti_pseq_fn_seq sv pseq ta') (parked sats)). (v, beta_tp s) \<in> ooov\<beta> \<and> sequence s = up (get_pseq Temporal.Past (beta_tp s) pseq_i')"
  proof
    fix s assume "s \<in> set (map (\<lambda>sv. ranti_pseq_fn_seq sv pseq ta') (parked sats))"
    then obtain sv where sv: "sv \<in> set (parked sats)" and es: "s = ranti_pseq_fn_seq sv pseq ta'" by auto
    show "(v, beta_tp s) \<in> ooov\<beta> \<and> sequence s = up (get_pseq Temporal.Past (beta_tp s) pseq_i')"
      using ready_ext sv es by (simp add: ranti_pseq_fn_seq_geom)
  qed
  have unparked_wf: "\<forall>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Past (map (\<lambda>sv. ranti_pseq_fn_seq sv pseq ta') (parked sats)) [] [] [] obs I))). wf_Sat Temporal.Past proj I obs (absent (set_of ta') ooov\<alpha>) ooov\<beta> v s"
    by (rule split_passive_new_wf[where proj=proj and v=v, OF wfobs inv_i' dist_i' ready_map]) simp
  have unparked_eok: "\<forall>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Past (map (\<lambda>sv. ranti_pseq_fn_seq sv pseq ta') (parked sats)) [] [] [] obs I))). sat_endpoints_ok I obs s"
    by (rule split_passive_new_eok) simp
  show ?thesis using updated_wf updated_eok unparked_wf unparked_eok by auto
qed

text \<open>The coverage obligation -- the antitone conjunct of \<open>wf_Sats Temporal.Past\<close>, and the one
  the recomputation exists to repair.  Its prefix ancestor declares the frontier hypothesis and never
  uses it: the trivial triple \<open>(v, j, j)\<close> has an empty window, so it lies in
  \<^const>\<open>SEQ\<close> at ANY alpha set, and the stored coverage is then read off the OLD invariant.
  That is why the clause survives a growing absence set at all: the coverage obligation is
  discharged by a witness that does not depend on the absence set, so widening the set adds
  obligations only at time-points that already had one.\<close>

lemma update_time_union_cover_extend:
  assumes wfobs:   "wf_obs_seq obs"
      and wf:      "wf_Sats Temporal.Past m proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v sats"
      and inv:     "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and sub:     "set_of ta \<subseteq> set_of ta'"
      and inv_i':  "set pseq_i' = {k. (proj v, k) \<in> absent (set_of ta') ooov\<alpha>}"
      and dist_i': "distinct pseq_i'"
  shows "\<forall>j q. (v, q, j) \<in> SEQ proj (absent (set_of ta') ooov\<alpha>) (live_verdicts m I obs ooov\<beta>) \<longrightarrow> tp_qualifies I obs j q \<longrightarrow>
           (\<exists>e \<in> set (fst (split_on_opt_time_active Temporal.Past (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats)) [] [] [] obs I)) \<union> set (fst (snd (split_on_opt_time_passive Temporal.Past (map (\<lambda>sv. ranti_pseq_fn_seq sv pseq ta') (parked sats)) [] [] [] obs I))) \<union> set (fst (snd (split_on_opt_time_active Temporal.Past (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats)) [] [] [] obs I))). lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
proof (intro allI impI)
  fix j q assume seqL: "(v, q, j) \<in> SEQ proj (absent (set_of ta') ooov\<alpha>) (live_verdicts m I obs ooov\<beta>)" and ir: "tp_qualifies I obs j q"
  have bjL: "(v, j) \<in> live_verdicts m I obs ooov\<beta>" using seqL by (auto simp: SEQ_def)
  have triv: "(v, j, j) \<in> SEQ proj (absent (set_of ta) ooov\<alpha>) (live_verdicts m I obs ooov\<beta>)" using bjL by (auto simp: SEQ_def)
  from wf[unfolded wf_Sats_Past_def] have C5: "\<forall>i' j'. (v,i',j') \<in> SEQ proj (absent (set_of ta) ooov\<alpha>) (live_verdicts m I obs ooov\<beta>) \<longrightarrow>
      (if \<exists>i''. (v,i'',j') \<in> SEQ proj (absent (set_of ta) ooov\<alpha>) (live_verdicts m I obs ooov\<beta>) \<and> tp_qualifies I obs j' i''
       then \<exists>s\<in>set (active sats). j' \<in> {lowest_tp s..highest_tp s}
       else \<exists>s\<in>set (parked sats). beta_tp s = j')" by blast
  show "\<exists>e \<in> set (fst (split_on_opt_time_active Temporal.Past (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats)) [] [] [] obs I)) \<union> set (fst (snd (split_on_opt_time_passive Temporal.Past (map (\<lambda>sv. ranti_pseq_fn_seq sv pseq ta') (parked sats)) [] [] [] obs I))) \<union> set (fst (snd (split_on_opt_time_active Temporal.Past (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats)) [] [] [] obs I))). lowest_tp e \<le> j \<and> j \<le> highest_tp e"
  proof (cases "\<exists>i''. (v,i'',j) \<in> SEQ proj (absent (set_of ta) ooov\<alpha>) (live_verdicts m I obs ooov\<beta>) \<and> tp_qualifies I obs j i''")
    case True
    have "\<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}" using C5[rule_format, OF triv] True by simp
    then obtain s where s: "s \<in> set (active sats)" and js: "j \<in> {lowest_tp s..highest_tp s}" by blast
    have imgin: "(\<lambda>e. if new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e))) \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                  then fst (update_sat Temporal.Past e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e))) (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))) else e) (ranti_pseq_fn_sat s pseq ta') \<in> set (fst (split_on_opt_time_active Temporal.Past (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats)) [] [] [] obs I)) \<union> set (fst (snd (split_on_opt_time_active Temporal.Past (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats)) [] [] [] obs I)))"
      using s split_active_set[of "map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats)" "[]" "[]" "[]" obs I] by auto
    have imgreg: "lowest_tp ((\<lambda>e. if new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e))) \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                  then fst (update_sat Temporal.Past e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e))) (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))) else e) (ranti_pseq_fn_sat s pseq ta')) = lowest_tp s \<and> highest_tp ((\<lambda>e. if new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e))) \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                  then fst (update_sat Temporal.Past e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e))) (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))) else e) (ranti_pseq_fn_sat s pseq ta')) = highest_tp s"
      by (auto simp: update_sat_geom ranti_pseq_fn_sat_geom)
    show ?thesis
    proof (rule bexI[where x="(\<lambda>e. if new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e))) \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                  then fst (update_sat Temporal.Past e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e))) (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))) else e) (ranti_pseq_fn_sat s pseq ta')"])
      show "lowest_tp ((\<lambda>e. if new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e))) \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                  then fst (update_sat Temporal.Past e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e))) (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))) else e) (ranti_pseq_fn_sat s pseq ta')) \<le> j \<and> j \<le> highest_tp ((\<lambda>e. if new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e))) \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                  then fst (update_sat Temporal.Past e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e))) (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))) else e) (ranti_pseq_fn_sat s pseq ta'))" using imgreg js by simp
      show "(\<lambda>e. if new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e))) \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                  then fst (update_sat Temporal.Past e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e))) (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))) else e) (ranti_pseq_fn_sat s pseq ta') \<in> set (fst (split_on_opt_time_active Temporal.Past (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats)) [] [] [] obs I)) \<union> set (fst (snd (split_on_opt_time_passive Temporal.Past (map (\<lambda>sv. ranti_pseq_fn_seq sv pseq ta') (parked sats)) [] [] [] obs I))) \<union> set (fst (snd (split_on_opt_time_active Temporal.Past (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats)) [] [] [] obs I)))" using imgin by blast
    qed
  next
    case False
    have "\<exists>s\<in>set (parked sats). beta_tp s = j" using C5[rule_format, OF triv] False by simp
    then obtain s0 where s0: "s0 \<in> set (parked sats)" and bt: "beta_tp s0 = j" by blast
    have rdy: "(v, beta_tp s0) \<in> ooov\<beta> \<and> sequence (ranti_pseq_fn_seq s0 pseq ta') = up (get_pseq Temporal.Past (beta_tp s0) pseq_i')"
      using update_time_parked_ready_extend[OF wf inv inv_i' dist_i'] s0 by blast
    have seqr: "sequence (ranti_pseq_fn_seq s0 pseq ta') = up (get_pseq Temporal.Past (beta_tp (ranti_pseq_fn_seq s0 pseq ta')) pseq_i')"
      using rdy by (simp add: ranti_pseq_fn_seq_geom)
    have actj: "active_beta proj (absent (set_of ta') ooov\<alpha>) ooov\<beta> I obs v j" using seqL ir by (auto simp: active_beta_def SEQ_def live_verdicts_def)
    have actj': "active_beta proj (absent (set_of ta') ooov\<alpha>) ooov\<beta> I obs v (beta_tp (ranti_pseq_fn_seq s0 pseq ta'))"
      using actj bt by (simp add: ranti_pseq_fn_seq_geom)
    from active_beta_imp_fires[where proj=proj and v=v, OF inv_i' dist_i' seqr actj' wfobs] obtain sat_val ov
      where fires: "compute_sat Temporal.Past (beta_tp (ranti_pseq_fn_seq s0 pseq ta')) I obs [beta_tp (ranti_pseq_fn_seq s0 pseq ta') ..< Suc (sequence (ranti_pseq_fn_seq s0 pseq ta'))] = (Inr sat_val, ov)" by blast
    have s_in: "(ranti_pseq_fn_seq s0 pseq ta') \<in> set (map (\<lambda>sv. ranti_pseq_fn_seq sv pseq ta') (parked sats))" using s0 by auto
    have covin: "sat_val \<in> set (fst (snd (split_on_opt_time_passive Temporal.Past (map (\<lambda>sv. ranti_pseq_fn_seq sv pseq ta') (parked sats)) [] [] [] obs I)))" by (rule split_passive_new_covers[OF s_in fires])
    have satreg: "lowest_tp sat_val = j \<and> highest_tp sat_val = j"
      using compute_sat_Inr_shape[OF fires] bt by (simp add: ranti_pseq_fn_seq_geom)
    show ?thesis using covin satreg by auto
  qed
qed

text \<open>\<^bold>\<open>The assembly, and the end of the \<open>_extend\<close> chain.\<close>  Every conjunct of
  \<open>wf_Sats Temporal.Past\<close> at the WIDENED set, for the whole recomputed state.  Two of the
  frontier uses live here rather than in the leaves, and both are pure monotonicity:
  \<open>noi_w\<close> lifts an old \<^const>\<open>SEQ\<close> triple to the new absence set, and
  \<open>act_live_i\<close> lifts the lowest-out run.  Both become \<open>absent_mono_D\<close>, and the
  second is markedly shorter than its ancestor, which had to reason about \<open>k < wm\<^sub>\<alpha>\<close>
  against \<open>k < i\<close> under an interval bound.\<close>

lemma wf_Sats_update_sats_time_live_extend:
  assumes wfobs:   "wf_obs_seq obs"
      and wf:      "wf_Sats Temporal.Past m proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v sats"
      and inv:     "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and sub:     "set_of ta \<subseteq> set_of ta'"
      and inv_i':  "set pseq_i' = {k. (proj v, k) \<in> absent (set_of ta') ooov\<alpha>}"
      and dist_i': "distinct pseq_i'"
  shows "wf_Sats Temporal.Past m proj I obs (absent (set_of ta') ooov\<alpha>) ooov\<beta> v
           (fst (update_sats_time Temporal.Past (Sats (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats)) (map (\<lambda>sv. ranti_pseq_fn_seq sv pseq ta') (parked sats))) obs I))"
proof -
  let ?kept = "fst (split_on_opt_time_active Temporal.Past (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats)) [] [] [] obs I)"
  let ?updated = "fst (snd (split_on_opt_time_active Temporal.Past (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats)) [] [] [] obs I))"
  let ?unparked = "fst (snd (split_on_opt_time_passive Temporal.Past (map (\<lambda>sv. ranti_pseq_fn_seq sv pseq ta') (parked sats)) [] [] [] obs I))"
  let ?stillparked = "fst (split_on_opt_time_passive Temporal.Past (map (\<lambda>sv. ranti_pseq_fn_seq sv pseq ta') (parked sats)) [] [] [] obs I)"
  let ?new_active = "fst (apply_updates_list Temporal.Past ?kept (?unparked @ ?updated) [])"
  have monoA: "absent (set_of ta) ooov\<alpha> \<subseteq> absent (set_of ta') ooov\<alpha>"
    by (rule absent_mono_D[OF sub])
  have result_eq: "fst (update_sats_time Temporal.Past (Sats (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats)) (map (\<lambda>sv. ranti_pseq_fn_seq sv pseq ta') (parked sats))) obs I) = Sats ?new_active ?stillparked"
    by (simp add: update_sats_time_def Let_def split: prod.split)
  have nae: "?new_active = foldl (\<lambda>Aa x. fst (insert_into_active_inner Temporal.Past Aa x False)) ?kept (?unparked @ ?updated)"
    by (rule apply_updates_list_fst)
  have p3: "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) ?stillparked"
   and p7: "\<forall>s\<in>set ?stillparked. \<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> absent (set_of ta') ooov\<alpha>"
   and p8: "\<forall>s\<in>set ?stillparked. (v, beta_tp s) \<in> ooov\<beta>"
    using update_time_sats_parked_wf_extend[OF wf inv] by blast+
  have kc1: "\<forall>s\<in>set ?kept. wf_Sat Temporal.Past proj I obs (absent (set_of ta') ooov\<alpha>) ooov\<beta> v s"
   and kc2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) ?kept"
   and kc4: "\<not> overlap ?kept Temporal.Past"
   and kc6: "\<forall>s\<in>set ?kept. sat_endpoints_ok I obs s"
    using update_time_sats_kept_wf_extend[OF wfobs wf inv sub] by blast+
  have uwf: "\<forall>s\<in>set (?unparked @ ?updated). wf_Sat Temporal.Past proj I obs (absent (set_of ta') ooov\<alpha>) ooov\<beta> v s \<and> sat_endpoints_ok I obs s"
    using update_time_sats_updates_wf_extend[OF wfobs wf inv sub inv_i' dist_i'] by blast
  have src_sorted: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats))"
    using wf by (simp add: wf_Sats_Past_def sorted_wrt_map ranti_pseq_fn_sat_geom)
  have ku_reg: "\<forall>s\<in>set ?kept \<union> set ?updated. \<exists>a\<in>set (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats)). lowest_tp s = lowest_tp a \<and> highest_tp s = highest_tp a"
  proof
    fix s assume "s \<in> set ?kept \<union> set ?updated"
    hence "s \<in> (\<lambda>e. if new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                      \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                  then fst (update_sat Temporal.Past e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                                                      (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))
                  else e) ` set (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats))"
      using split_active_set[of "map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats)" "[]" "[]" "[]" obs I] by auto
    then obtain e where ein: "e \<in> set (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats))" and seqe: "s = (if new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                        \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                    then fst (update_sat Temporal.Past e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                                                        (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))
                    else e)" by blast
    show "\<exists>a\<in>set (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats)). lowest_tp s = lowest_tp a \<and> highest_tp s = highest_tp a"
      using ein seqe by (auto simp: update_sat_geom split: if_splits)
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
  have ucovL: "\<forall>j q. (v, q, j) \<in> SEQ proj (absent (set_of ta') ooov\<alpha>) (live_verdicts m I obs ooov\<beta>) \<longrightarrow> tp_qualifies I obs j q \<longrightarrow>
       (\<exists>e\<in>set ?kept \<union> set ?unparked \<union> set ?updated. lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
    using update_time_union_cover_extend[OF wfobs wf inv sub inv_i' dist_i'] by blast
  have aaliveIn: "\<forall>s\<in>set (active (Sats (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats)) (map (\<lambda>sv. ranti_pseq_fn_seq sv pseq ta') (parked sats)))). alive_act m I obs s"
    using wf by (auto simp: wf_Sats_Past_def alive_act_def ranti_pseq_fn_sat_geom)
  have paliveIn: "\<forall>s\<in>set (parked (Sats (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats)) (map (\<lambda>sv. ranti_pseq_fn_seq sv pseq ta') (parked sats)))). alive_park m I obs s"
    using wf by (auto simp: wf_Sats_Past_def alive_park_def ranti_pseq_fn_seq_geom)
  have pieces_alive: "\<forall>s\<in>set ?kept \<union> set (?unparked @ ?updated). live_tp m I obs (highest_tp s)"
    using update_sats_time_pieces_alive[OF aaliveIn paliveIn] by (simp add: alive_act_def)
  have coverH: "\<And>Css'. cl_inv proj I obs (absent (set_of ta') ooov\<alpha>) ooov\<beta> v Css' \<Longrightarrow> \<Union> (set Css') = set ?kept \<union> set (?unparked @ ?updated) \<Longrightarrow>
       (\<forall>S\<in>set Css'. \<forall>j q. Min (lowest_tp ` S) \<le> j \<longrightarrow> j \<le> Max (highest_tp ` S) \<longrightarrow> (v,q,j) \<in> SEQ proj (absent (set_of ta') ooov\<alpha>) ooov\<beta>
           \<longrightarrow> tp_qualifies I obs j q \<longrightarrow> (\<exists>e\<in>S. lowest_tp e \<le> j \<and> j \<le> highest_tp e))"
  proof -
    fix Css' assume clinv: "cl_inv proj I obs (absent (set_of ta') ooov\<alpha>) ooov\<beta> v Css'"
      and un: "\<Union> (set Css') = set ?kept \<union> set (?unparked @ ?updated)"
    show "\<forall>S\<in>set Css'. \<forall>j q. Min (lowest_tp ` S) \<le> j \<longrightarrow> j \<le> Max (highest_tp ` S) \<longrightarrow> (v,q,j) \<in> SEQ proj (absent (set_of ta') ooov\<alpha>) ooov\<beta>
           \<longrightarrow> tp_qualifies I obs j q \<longrightarrow> (\<exists>e\<in>S. lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
    proof (intro ballI allI impI)
      fix S j q assume S: "S \<in> set Css'" and jlo: "Min (lowest_tp ` S) \<le> j" and jhi: "j \<le> Max (highest_tp ` S)"
        and sq: "(v,q,j) \<in> SEQ proj (absent (set_of ta') ooov\<alpha>) ooov\<beta>" and ir: "tp_qualifies I obs j q"
      show "\<exists>e\<in>S. lowest_tp e \<le> j \<and> j \<le> highest_tp e"
      proof (cases "live_tp m I obs j")
        case True
        have sqL: "(v,q,j) \<in> SEQ proj (absent (set_of ta') ooov\<alpha>) (live_verdicts m I obs ooov\<beta>)" using sq True by (simp add: SEQ_live_iff)
        from ucovL sqL ir obtain e where eU: "e \<in> set ?kept \<union> set ?unparked \<union> set ?updated"
          and je: "lowest_tp e \<le> j \<and> j \<le> highest_tp e" by blast
        have eUC: "e \<in> \<Union> (set Css')" using eU un by auto
        from eUC obtain S' where S': "S' \<in> set Css'" and eS': "e \<in> S'" by blast
        have finS': "finite S'" using clinv S' by (auto simp: cl_inv_def)
        have jlo': "Min (lowest_tp ` S') \<le> j" using eS' finS' je by (meson Min_le finite_imageI imageI le_trans)
        have jhi': "j \<le> Max (highest_tp ` S')" using eS' finS' je by (meson Max_ge finite_imageI imageI le_trans)
        have tpsep: "\<forall>a b. a < b \<longrightarrow> b < length Css' \<longrightarrow> Max (highest_tp`(Css'!a)) < Min (lowest_tp`(Css'!b))"
          using clinv unfolding cl_inv_def by blast
        have "S = S'"
        proof (rule ccontr)
          assume ne: "S \<noteq> S'"
          obtain ia where ia: "ia < length Css'" and iaS: "Css'!ia = S" using S by (meson in_set_conv_nth)
          obtain kk where kk: "kk < length Css'" and kkS: "Css'!kk = S'" using S' by (meson in_set_conv_nth)
          have ik: "ia \<noteq> kk" using ne iaS kkS by auto
          show False
          proof (cases "ia < kk")
            case True
            have "Max (highest_tp`S) < Min (lowest_tp`S')" using tpsep True kk iaS kkS by auto
            thus False using jhi jlo' by linarith
          next
            case False hence "kk < ia" using ik by linarith
            have "Max (highest_tp`S') < Min (lowest_tp`S)" using tpsep \<open>kk < ia\<close> ia iaS kkS by auto
            thus False using jhi' jlo by linarith
          qed
        qed
        thus ?thesis using eS' je by blast
      next
        case False
        have finS: "finite S" using clinv S by (auto simp: cl_inv_def)
        have neS: "S \<noteq> {}" using clinv S by (auto simp: cl_inv_def)
        have aliveS: "\<forall>e\<in>S. live_tp m I obs (highest_tp e)"
        proof
          fix e assume "e \<in> S"
          hence "e \<in> set ?kept \<union> set (?unparked @ ?updated)" using S un by auto
          thus "live_tp m I obs (highest_tp e)" using pieces_alive by auto
        qed
        show ?thesis by (rule dead_tp_within_cluster_sat[OF wfobs finS neS aliveS jlo False])
      qed
    qed
  qed
  have a1: "\<forall>s\<in>set ?new_active. wf_Sat Temporal.Past proj I obs (absent (set_of ta') ooov\<alpha>) ooov\<beta> v s"
   and a2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) ?new_active"
   and a4: "\<not> overlap ?new_active Temporal.Past"
   and a6: "\<forall>s\<in>set ?new_active. sat_endpoints_ok I obs s"
    using fold_preserves_active_wf[OF wfobs kc1 kc2 kc4 kc6 uwf nopart coverH] by blast+
  have C5: "\<forall>i' j. (v, i', j) \<in> SEQ proj (absent (set_of ta') ooov\<alpha>) (live_verdicts m I obs ooov\<beta>) \<longrightarrow>
      (if \<exists>i''. (v, i'', j) \<in> SEQ proj (absent (set_of ta') ooov\<alpha>) (live_verdicts m I obs ooov\<beta>) \<and> tp_qualifies I obs j i''
       then \<exists>s\<in>set ?new_active. j \<in> {lowest_tp s..highest_tp s}
       else \<exists>s\<in>set ?stillparked. beta_tp s = j)"
  proof (intro allI impI)
    fix i' j assume seqij: "(v, i', j) \<in> SEQ proj (absent (set_of ta') ooov\<alpha>) (live_verdicts m I obs ooov\<beta>)"
    have livej: "live_tp m I obs j" using seqij by (auto simp: SEQ_def live_verdicts_def)
    have bjL: "(v, j) \<in> live_verdicts m I obs ooov\<beta>" using seqij by (auto simp: SEQ_def)
    have triv_w: "(v, j, j) \<in> SEQ proj (absent (set_of ta) ooov\<alpha>) (live_verdicts m I obs ooov\<beta>)" using bjL by (auto simp: SEQ_def)
    from wf[unfolded wf_Sats_Past_def] have C5in: "\<forall>ia j'. (v,ia,j') \<in> SEQ proj (absent (set_of ta) ooov\<alpha>) (live_verdicts m I obs ooov\<beta>) \<longrightarrow>
        (if \<exists>i''. (v,i'',j') \<in> SEQ proj (absent (set_of ta) ooov\<alpha>) (live_verdicts m I obs ooov\<beta>) \<and> tp_qualifies I obs j' i''
         then \<exists>s\<in>set (active sats). j' \<in> {lowest_tp s..highest_tp s}
         else \<exists>s\<in>set (parked sats). beta_tp s = j')" by blast
    show "if \<exists>i''. (v, i'', j) \<in> SEQ proj (absent (set_of ta') ooov\<alpha>) (live_verdicts m I obs ooov\<beta>) \<and> tp_qualifies I obs j i''
          then \<exists>s\<in>set ?new_active. j \<in> {lowest_tp s..highest_tp s}
          else \<exists>s\<in>set ?stillparked. beta_tp s = j"
    proof (cases "\<exists>i''. (v, i'', j) \<in> SEQ proj (absent (set_of ta') ooov\<alpha>) (live_verdicts m I obs ooov\<beta>) \<and> tp_qualifies I obs j i''")
      case True
      then obtain i'' where i'': "(v, i'', j) \<in> SEQ proj (absent (set_of ta') ooov\<alpha>) (live_verdicts m I obs ooov\<beta>)" "tp_qualifies I obs j i''" by blast
      from ucovL i'' obtain e where e: "e \<in> set ?kept \<union> set ?unparked \<union> set ?updated"
        and ej: "lowest_tp e \<le> j \<and> j \<le> highest_tp e" by blast
      have eku: "e \<in> set ?kept \<union> set (?unparked @ ?updated)" using e by auto
      have jset: "j \<in> {lowest_tp e .. highest_tp e}" using ej by simp
      from apply_updates_list_covers[OF eku jset] obtain e' where
        "e' \<in> set (foldl (\<lambda>Aa x. fst (insert_into_active_inner Temporal.Past Aa x False)) ?kept (?unparked @ ?updated))"
        and "j \<in> {lowest_tp e' .. highest_tp e'}" by blast
      hence "\<exists>s\<in>set ?new_active. j \<in> {lowest_tp s..highest_tp s}" using nae by auto
      thus ?thesis using True by simp
    next
      case False
      have noi_w: "\<not> (\<exists>i''. (v,i'',j) \<in> SEQ proj (absent (set_of ta) ooov\<alpha>) (live_verdicts m I obs ooov\<beta>) \<and> tp_qualifies I obs j i'')"
      proof
        assume "\<exists>i''. (v,i'',j) \<in> SEQ proj (absent (set_of ta) ooov\<alpha>) (live_verdicts m I obs ooov\<beta>) \<and> tp_qualifies I obs j i''"
        then obtain i'' where si: "(v,i'',j) \<in> SEQ proj (absent (set_of ta) ooov\<alpha>) (live_verdicts m I obs ooov\<beta>)" and iri: "tp_qualifies I obs j i''" by blast
        have "(v,i'',j) \<in> SEQ proj (absent (set_of ta') ooov\<alpha>) (live_verdicts m I obs ooov\<beta>)"
          using si sub by (auto simp: SEQ_def)
        with iri False show False by blast
      qed
      have "\<exists>s\<in>set (parked sats). beta_tp s = j" using C5in[rule_format, OF triv_w] noi_w by simp
      then obtain s0 where s0: "s0 \<in> set (parked sats)" and bt: "beta_tp s0 = j" by blast
      have rdy: "(v, beta_tp s0) \<in> ooov\<beta> \<and> sequence (ranti_pseq_fn_seq s0 pseq ta') = up (get_pseq Temporal.Past (beta_tp s0) pseq_i')"
        using update_time_parked_ready_extend[OF wf inv inv_i' dist_i'] s0 by blast
      have bj0: "(v, beta_tp (ranti_pseq_fn_seq s0 pseq ta')) \<in> ooov\<beta>" using rdy by (simp add: ranti_pseq_fn_seq_geom)
      have seqr: "sequence (ranti_pseq_fn_seq s0 pseq ta') = up (get_pseq Temporal.Past (beta_tp (ranti_pseq_fn_seq s0 pseq ta')) pseq_i')" using rdy by (simp add: ranti_pseq_fn_seq_geom)
      have notfire: "\<not> (\<exists>sat_val ov. compute_sat Temporal.Past (beta_tp (ranti_pseq_fn_seq s0 pseq ta')) I obs [beta_tp (ranti_pseq_fn_seq s0 pseq ta') ..< Suc (sequence (ranti_pseq_fn_seq s0 pseq ta'))] = (Inr sat_val, ov))"
      proof
        assume "\<exists>sat_val ov. compute_sat Temporal.Past (beta_tp (ranti_pseq_fn_seq s0 pseq ta')) I obs [beta_tp (ranti_pseq_fn_seq s0 pseq ta') ..< Suc (sequence (ranti_pseq_fn_seq s0 pseq ta'))] = (Inr sat_val, ov)"
        then obtain sat_val ov where csInr: "compute_sat Temporal.Past (beta_tp (ranti_pseq_fn_seq s0 pseq ta')) I obs [beta_tp (ranti_pseq_fn_seq s0 pseq ta') ..< Suc (sequence (ranti_pseq_fn_seq s0 pseq ta'))] = (Inr sat_val, ov)" by blast
        have ab: "active_beta proj (absent (set_of ta') ooov\<alpha>) ooov\<beta> I obs v (beta_tp (ranti_pseq_fn_seq s0 pseq ta'))"
          by (rule fires_imp_active[where proj=proj and v=v, OF inv_i' bj0 seqr csInr])
        from ab obtain i'' where "(v,i'',beta_tp (ranti_pseq_fn_seq s0 pseq ta')) \<in> SEQ proj (absent (set_of ta') ooov\<alpha>) ooov\<beta>" and "tp_qualifies I obs (beta_tp (ranti_pseq_fn_seq s0 pseq ta')) i''"
          by (auto simp: active_beta_def)
        hence "(v,i'',j) \<in> SEQ proj (absent (set_of ta') ooov\<alpha>) (live_verdicts m I obs ooov\<beta>) \<and> tp_qualifies I obs j i''"
          using bt livej by (auto simp: SEQ_def live_verdicts_def ranti_pseq_fn_seq_geom)
        thus False using False by blast
      qed
      have isl: "isl (fst (compute_sat Temporal.Past (beta_tp (ranti_pseq_fn_seq s0 pseq ta')) I obs [beta_tp (ranti_pseq_fn_seq s0 pseq ta') ..< Suc (sequence (ranti_pseq_fn_seq s0 pseq ta'))]))"
      proof (rule ccontr)
        assume "\<not> isl (fst (compute_sat Temporal.Past (beta_tp (ranti_pseq_fn_seq s0 pseq ta')) I obs [beta_tp (ranti_pseq_fn_seq s0 pseq ta') ..< Suc (sequence (ranti_pseq_fn_seq s0 pseq ta'))]))"
        then obtain b where "fst (compute_sat Temporal.Past (beta_tp (ranti_pseq_fn_seq s0 pseq ta')) I obs [beta_tp (ranti_pseq_fn_seq s0 pseq ta') ..< Suc (sequence (ranti_pseq_fn_seq s0 pseq ta'))]) = Inr b" by (cases "fst (compute_sat Temporal.Past (beta_tp (ranti_pseq_fn_seq s0 pseq ta')) I obs [beta_tp (ranti_pseq_fn_seq s0 pseq ta') ..< Suc (sequence (ranti_pseq_fn_seq s0 pseq ta'))])") auto
        hence "compute_sat Temporal.Past (beta_tp (ranti_pseq_fn_seq s0 pseq ta')) I obs [beta_tp (ranti_pseq_fn_seq s0 pseq ta') ..< Suc (sequence (ranti_pseq_fn_seq s0 pseq ta'))] = (Inr b, snd (compute_sat Temporal.Past (beta_tp (ranti_pseq_fn_seq s0 pseq ta')) I obs [beta_tp (ranti_pseq_fn_seq s0 pseq ta') ..< Suc (sequence (ranti_pseq_fn_seq s0 pseq ta'))]))" by (metis prod.collapse)
        thus False using notfire by blast
      qed
      have psin: "(ranti_pseq_fn_seq s0 pseq ta') \<in> set (map (\<lambda>sv. ranti_pseq_fn_seq sv pseq ta') (parked sats))" using s0 by auto
      have btaseq: "beta_tp (ranti_pseq_fn_seq s0 pseq ta') = j" using bt by (simp add: ranti_pseq_fn_seq_geom)
      have "(ranti_pseq_fn_seq s0 pseq ta') \<in> set (filter (\<lambda>s. isl (fst (compute_sat Temporal.Past (beta_tp s) I obs [beta_tp s ..< Suc (sequence s)]))) (map (\<lambda>sv. ranti_pseq_fn_seq sv pseq ta') (parked sats)))"
        using psin isl by simp
      hence "beta_tp (ranti_pseq_fn_seq s0 pseq ta') \<in> set (map beta_tp ?stillparked)"
        unfolding split_passive_old_beta by simp
      hence "\<exists>s\<in>set ?stillparked. beta_tp s = j" using btaseq by auto
      thus ?thesis by (simp only: if_not_P[OF False])
    qed
  qed
  have act_live: "\<forall>s\<in>set (active sats). \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> absent (set_of ta) ooov\<alpha>"
    using wf by (simp add: wf_Sats_Past_def)
  have act_live_i: "\<forall>s\<in>set (active sats). \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> absent (set_of ta') ooov\<alpha>"
    using act_live monoA by blast
  have ku_live: "\<forall>s\<in>set ?kept \<union> set ?updated. \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> absent (set_of ta') ooov\<alpha>"
  proof
    fix s assume "s \<in> set ?kept \<union> set ?updated"
    hence "s \<in> (\<lambda>e. if new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                      \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                  then fst (update_sat Temporal.Past e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                                                      (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))
                  else e) ` set (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats))"
      using split_active_set[of "map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats)" "[]" "[]" "[]" obs I] by auto
    then obtain e where ein: "e \<in> set (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats))" and seqe: "s = (if new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                        \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                    then fst (update_sat Temporal.Past e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                                                        (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))
                    else e)" by blast
    from ein obtain a where ain: "a \<in> set (active sats)" and ea: "e = ranti_pseq_fn_sat a pseq ta'" by auto
    have alt: "lowest_tp a \<le> lowest_out a" using ain wf by (auto simp: wf_Sats_Past_def wf_Sat_def wf_Sat_pre_def)
    have geomE: "lowest_tp e = lowest_tp a \<and> lowest_out e = lowest_out a" using ea by (simp add: ranti_pseq_fn_sat_geom)
    have "lowest_tp s = lowest_tp e \<and> lowest_out s \<le> lowest_out e"
      using seqe geomE alt by (auto simp: update_sat_def Let_def split: if_splits prod.split Ranges.split)
    hence "lowest_tp s = lowest_tp a \<and> lowest_out s \<le> lowest_out a" using geomE by simp
    thus "\<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> absent (set_of ta') ooov\<alpha>" using ain act_live_i by force
  qed
  have unp_live: "\<forall>s\<in>set ?unparked. \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> absent (set_of ta') ooov\<alpha>"
  proof
    fix s assume sin: "s \<in> set ?unparked"
    have wfs: "wf_Sat Temporal.Past proj I obs (absent (set_of ta') ooov\<alpha>) ooov\<beta> v s" using uwf sin by auto
    have pt: "lowest_tp s = highest_tp s" using unp_pts sin by auto
    have reach: "{lowest_out s..highest_out s} = {q. \<exists>j. (v,q,j) \<in> SEQ proj (absent (set_of ta') ooov\<alpha>) ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s \<and> tp_qualifies I obs j q}"
      using wfs by (simp add: wf_Sat_def)
    have lohi: "lowest_out s \<le> highest_out s" using wfs by (simp add: wf_Sat_def wf_Sat_pre_def)
    hence "lowest_out s \<in> {lowest_out s..highest_out s}" by simp
    with reach obtain j where seqj: "(v, lowest_out s, j) \<in> SEQ proj (absent (set_of ta') ooov\<alpha>) ooov\<beta>" and jb: "lowest_tp s \<le> j" "j \<le> highest_tp s" by blast
    from jb pt have "j = lowest_tp s" by simp
    with seqj have "(v, lowest_out s, lowest_tp s) \<in> SEQ proj (absent (set_of ta') ooov\<alpha>) ooov\<beta>" by simp
    thus "\<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> absent (set_of ta') ooov\<alpha>" by (auto simp: SEQ_def)
  qed
  have kept_live: "\<forall>s\<in>set ?kept. \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> absent (set_of ta') ooov\<alpha>" using ku_live by auto
  have upd_live: "\<forall>x\<in>set (?unparked @ ?updated). \<forall>k\<in>{lowest_tp x + 1 .. lowest_out x}. (proj v, k) \<in> absent (set_of ta') ooov\<alpha>"
    using ku_live unp_live by auto
  have a9: "\<forall>s\<in>set ?new_active. \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> absent (set_of ta') ooov\<alpha>"
    using apply_updates_list_run_covered[where proj=proj and v=v and ooov\<alpha>="absent (set_of ta') ooov\<alpha>", OF kept_live upd_live] by simp
  have outalive: "(\<forall>s\<in>set (active (fst (update_sats_time Temporal.Past (Sats (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats)) (map (\<lambda>sv. ranti_pseq_fn_seq sv pseq ta') (parked sats))) obs I))). alive_act m I obs s)
       \<and> (\<forall>s\<in>set (parked (fst (update_sats_time Temporal.Past (Sats (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats)) (map (\<lambda>sv. ranti_pseq_fn_seq sv pseq ta') (parked sats))) obs I))). alive_park m I obs s)"
    by (rule update_sats_time_all_alive[OF aaliveIn paliveIn])
  have a10: "\<forall>s\<in>set ?new_active. live_tp m I obs (highest_tp s)"
    using outalive result_eq by (simp add: alive_act_def)
  have a11: "\<forall>s\<in>set ?stillparked. live_tp m I obs (beta_tp s)"
    using outalive result_eq by (simp add: alive_park_def)
  show ?thesis unfolding result_eq
    by (simp only: wf_Sats_Past_def Sats.sel)
       (intro conjI; (rule a1 | rule a2 | rule p3 | rule a4 | rule a6 | rule p7 | rule p8 | rule C5 | rule a9 | rule a10 | rule a11))
qed

section \<open>Alpha-claim preservation: the invariant across a widening claim\<close>

text \<open>With the \<open>_extend\<close> chain in place this is short.  The alpha-claim branch recomputes
  every stored run against the WIDENED completed set and the invariant follows; the two premise shapes
  the chain asks for are supplied on the spot, the break list by
  \<open>anti_gaps_live_full_above_eq\<close> (garbage collection only drops points below the frontier, and
  an anti-run starts at a live anchor) and the enumerated new absent set by
  \<^const>\<open>absent_list\<close>.\<close>

lemma anti_gaps_live_full_above_eq:
  assumes wfobs:   "wf_obs_seq obs"
      and lives:   "live_tp m I obs s"
      and invlive: "set pseq = {k. (a, k) \<in> A \<and> live_tp m I obs k}"
      and setfull: "set pseq_full = {k. (a, k) \<in> A}"
  shows "{g \<in> set (anti_gaps pseq ta). s < g} = {g \<in> set (anti_gaps pseq_full ta). s < g}"
proof -
  have up: "{g \<in> set pseq. s < g} = {g. (a, g) \<in> A \<and> s < g}"
    by (rule live_pseq_above_eq[OF wfobs lives invlive])
  have "{g \<in> set (anti_gaps pseq ta). s < g}
      = {g \<in> set pseq. s < g} \<union> {g. g \<le> tps_top ta \<and> g \<notin> set_of ta \<and> s < g}"
    unfolding set_anti_gaps_holes by blast
  also have "\<dots> = {g. (a, g) \<in> A \<and> s < g} \<union> {g. g \<le> tps_top ta \<and> g \<notin> set_of ta \<and> s < g}"
    unfolding up ..
  also have "\<dots> = {g \<in> set (anti_gaps pseq_full ta). s < g}"
    unfolding set_anti_gaps_holes setfull by blast
  finally show ?thesis .
qed

lemma rneg_comp_res_gaps_cong:
  assumes "\<forall>s\<in>set (active sats). {g \<in> set (anti_gaps pseq ta). highest_tp s < g} = {g \<in> set (anti_gaps pseq2 ta). highest_tp s < g}"
      and "\<forall>sv\<in>set (parked sats). {g \<in> set (anti_gaps pseq ta). beta_tp sv < g} = {g \<in> set (anti_gaps pseq2 ta). beta_tp sv < g}"
  shows "rneg_comp_res sats obs I pseq ta = rneg_comp_res sats obs I pseq2 ta"
  unfolding rneg_comp_res_def by (rule neg_comp_res_pseq_cong[OF assms])

lemma wf_Sats_Past_rneg_comp_res_extend:
  assumes wf:      "wf_Sats Temporal.Past m proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v sats"
      and inv:     "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and sub:     "set_of ta \<subseteq> set_of ta'"
      and wfobs:   "wf_obs_seq obs"
      and inv_i':  "set pseq_i' = {k. (proj v, k) \<in> absent (set_of ta') ooov\<alpha>}"
      and dist_i': "distinct pseq_i'"
  shows "wf_Sats Temporal.Past m proj I obs (absent (set_of ta') ooov\<alpha>) ooov\<beta> v
           (fst (rneg_comp_res sats obs I pseq ta'))"
proof -
  have nc: "rneg_comp_res sats obs I pseq ta'
          = update_sats_time Temporal.Past
              (Sats (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats))
                    (map (\<lambda>sv. ranti_pseq_fn_seq sv pseq ta') (parked sats))) obs I"
    by (rule rneg_comp_res_eq)
  show ?thesis unfolding nc
    by (rule wf_Sats_update_sats_time_live_extend[OF wfobs wf inv sub inv_i' dist_i'])
qed

lemma wf_Sats_Past_rneg_comp_res_extend_gc:
  assumes wf:      "wf_Sats Temporal.Past m proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v sats"
      and invlive: "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> live_tp m I obs k}"
      and aalive:  "\<forall>s\<in>set (active sats). live_tp m I obs (highest_tp s)"
      and palive:  "\<forall>s\<in>set (parked sats). live_tp m I obs (beta_tp s)"
      and sub:     "set_of ta \<subseteq> set_of ta'"
      and wfobs:   "wf_obs_seq obs"
  shows "wf_Sats Temporal.Past m proj I obs (absent (set_of ta') ooov\<alpha>) ooov\<beta> v
           (fst (rneg_comp_res sats obs I pseq ta'))"
proof -
  define pseq_full where "pseq_full = sorted_list_of_set {k. (proj v, k) \<in> ooov\<alpha>}"
  have fin: "finite {k. (proj v, k) \<in> ooov\<alpha>}"
  proof (rule finite_subset[of _ "set pseq \<union> {0..<m}"])
    show "{k. (proj v, k) \<in> ooov\<alpha>} \<subseteq> set pseq \<union> {0..<m}"
      using invlive by (simp add: live_tp_def) fastforce
  qed simp
  have setf: "set pseq_full = {k. (proj v, k) \<in> ooov\<alpha>}"
    unfolding pseq_full_def using fin by simp
  have eq: "rneg_comp_res sats obs I pseq ta' = rneg_comp_res sats obs I pseq_full ta'"
  proof (rule rneg_comp_res_gaps_cong)
    show "\<forall>s\<in>set (active sats). {g \<in> set (anti_gaps pseq ta'). highest_tp s < g}
                              = {g \<in> set (anti_gaps pseq_full ta'). highest_tp s < g}"
    proof
      fix s assume s: "s \<in> set (active sats)"
      have lv: "live_tp m I obs (highest_tp s)" using aalive s by blast
      show "{g \<in> set (anti_gaps pseq ta'). highest_tp s < g}
          = {g \<in> set (anti_gaps pseq_full ta'). highest_tp s < g}"
        by (rule anti_gaps_live_full_above_eq
                   [where a = "proj v" and A = ooov\<alpha> and m = m and I = I,
                    OF wfobs lv invlive setf])
    qed
    show "\<forall>sv\<in>set (parked sats). {g \<in> set (anti_gaps pseq ta'). beta_tp sv < g}
                               = {g \<in> set (anti_gaps pseq_full ta'). beta_tp sv < g}"
    proof
      fix sv assume s: "sv \<in> set (parked sats)"
      have lv: "live_tp m I obs (beta_tp sv)" using palive s by blast
      show "{g \<in> set (anti_gaps pseq ta'). beta_tp sv < g}
          = {g \<in> set (anti_gaps pseq_full ta'). beta_tp sv < g}"
        by (rule anti_gaps_live_full_above_eq
                   [where a = "proj v" and A = ooov\<alpha> and m = m and I = I,
                    OF wfobs lv invlive setf])
    qed
  qed
  define pi' where "pi' = absent_list proj v ooov\<alpha> ta'"
  have inv_i': "set pi' = {k. (proj v, k) \<in> absent (set_of ta') ooov\<alpha>}"
    unfolding pi'_def by (rule set_absent_list)
  have dist_i': "distinct pi'" unfolding pi'_def by (rule distinct_absent_list)
  show ?thesis unfolding eq
    by (rule wf_Sats_Past_rneg_comp_res_extend[OF wf setf sub wfobs inv_i' dist_i'])
qed

text \<open>\<^bold>\<open>And the invariant itself, across the alpha claim.\<close>  The transcription of
  \<open>wf_negi_gc_neg_compute_results_adv\<close>: the frontier bump \<open>wm\<^sub>\<alpha> := i\<close> becomes the
  widening \<open>dn \<rightarrow> dn'\<close> on channel 1, \<open>obs\<close> does not move (a claim carries no
  timestamp), and the per-beta step is the \<open>_extend_gc\<close> lemma above.  Note the \<open>pseq\<close>
  conjunct is untouched: the stored sequence list is the REAL alpha verdicts, and a claim adds no
  verdicts -- which is exactly the separation Stage 1 was built to preserve.\<close>

lemma rwf_negi_gc_rneg_compute_results_adv:
  assumes wf:      "rwf_negi_gc Temporal.Past m dn ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs
                      back_index sats_seqs"
      and seqmax:  "\<forall>\<alpha>_key inner pseq \<beta>_key sats.
                      sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow>
                      active_seq_maximal proj (absent (set_of (dn (1 :: 2))) ooov\<alpha>) \<beta>_key sats"
      and pseqmax: "\<forall>\<alpha>_key inner pseq \<beta>_key sats.
                      sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow>
                      parked_seq_maximal proj (absent (set_of (dn (1 :: 2))) ooov\<alpha>) \<beta>_key sats"
      and sub:     "set_of (dn (1 :: 2)) \<subseteq> set_of (dn' (1 :: 2))"
      and Sobs: "wf_obs_seq obs"
  shows "rwf_negi_gc Temporal.Past m dn' ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs back_index
           (fst (rneg_compute_results obs I (dn' (1 :: 2)) back_index sats_seqs))"
proof -
  let ?ss' = "fst (rneg_compute_results obs I (dn' (1 :: 2)) back_index sats_seqs)"
  from wf[unfolded rwf_negi_gc_unfold]
  have S3: "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)"
   and S5: "attrs (1 :: 2) = fv_tra \<alpha>" and S6: "attrs (2 :: 2) = fv_tra \<beta>"
   and BI1: "\<forall>(a, bs)\<in>set back_index. \<forall>b\<in>set bs. a = proj b"
   and DBA: "distinct (back_index_all_\<alpha> back_index)" by blast+
  from wf[unfolded rwf_negi_gc_unfold] have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
          wf_Sats Temporal.Past m proj I obs (absent (set_of (dn (1 :: 2))) ooov\<alpha>) ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
        \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index
              \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i} = {}"
    by meson
  have PK': "\<forall>\<alpha>_key \<beta>_key. case ?ss' \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
          wf_Sats Temporal.Past m proj I obs (absent (set_of (dn' (1 :: 2))) ooov\<alpha>) ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
        \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index
              \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i} = {}"
  proof (intro allI)
    fix \<alpha>_key \<beta>_key
    show "case ?ss' \<alpha>_key of
        Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
          Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
            wf_Sats Temporal.Past m proj I obs (absent (set_of (dn' (1 :: 2))) ooov\<alpha>) ooov\<beta> \<beta>_key sats
        | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
          \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
          \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i})
      | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index
                \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i} = {}"
    proof (cases "sats_seqs \<alpha>_key")
      case None
      have nbi: "\<alpha>_key \<notin> fst ` set back_index"
       and empty\<alpha>: "{i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i} = {}"
        using PKin[rule_format, of \<alpha>_key \<beta>_key] None by auto
      have ssN: "?ss' \<alpha>_key = None" using nbi by (simp add: rneg_compute_results_dom)
      show ?thesis using ssN nbi empty\<alpha> by simp
    next
      case (Some a)
      obtain inner pseq where sq: "sats_seqs \<alpha>_key = Some (inner, pseq)"
        using Some by (cases a) auto
      have vkey: "distinct pseq \<and> (case inner \<beta>_key of
          Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
            wf_Sats Temporal.Past m proj I obs (absent (set_of (dn (1 :: 2))) ooov\<alpha>) ooov\<beta> \<beta>_key sats
        | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
          \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
          \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i})"
        using PKin[rule_format, of \<alpha>_key \<beta>_key] sq by simp
      have m\<alpha>: "\<alpha>_key \<in> fst ` set back_index" using vkey by simp
      have domin: "set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner" using vkey by simp
      have pseqlive: "set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i}" using vkey by simp
      define inn where "inn = map_of (zip (back_index_all_\<beta> \<alpha>_key back_index)
              (map (\<lambda>\<beta>. fst (case inner \<beta> of None \<Rightarrow> (Sats [] [], [])
                              | Some sats \<Rightarrow> rneg_comp_res sats obs I pseq (dn' (1 :: 2))))
                   (back_index_all_\<beta> \<alpha>_key back_index)))"
      have look: "?ss' \<alpha>_key = Some (inn, pseq)"
        unfolding inn_def
        by (rule rneg_compute_results_lookup[where sats_seqs = sats_seqs and \<alpha>_key = \<alpha>_key
                   and obs' = obs and I = I and t = "dn' (1 :: 2)", OF sq m\<alpha>])
      have dominn: "dom inn = set (back_index_all_\<beta> \<alpha>_key back_index)"
        by (auto simp: inn_def map_of_zip_map dom_def split: if_splits)
      have innerc: "case inn \<beta>_key of
          Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
            wf_Sats Temporal.Past m proj I obs (absent (set_of (dn' (1 :: 2))) ooov\<alpha>) ooov\<beta> \<beta>_key sats
        | None \<Rightarrow> True"
      proof (cases "\<beta>_key \<in> set (back_index_all_\<beta> \<alpha>_key back_index)")
        case True
        have bindom: "\<beta>_key \<in> dom inner" using True domin by simp
        then obtain sats0 where issome: "inner \<beta>_key = Some sats0" by auto
        have iv: "inn \<beta>_key = Some (fst (rneg_comp_res sats0 obs I pseq (dn' (1 :: 2))))"
          unfolding inn_def using True issome by (simp add: map_of_zip_map)
        have \<beta>in: "\<beta>_key \<in> fst ` ooov\<beta>" and p\<beta>: "\<alpha>_key = proj \<beta>_key"
          and wfs: "wf_Sats Temporal.Past m proj I obs (absent (set_of (dn (1 :: 2))) ooov\<alpha>)
                      ooov\<beta> \<beta>_key sats0"
          using vkey issome by (auto split: option.splits)
        have aal: "\<forall>s\<in>set (active sats0). live_tp m I obs (highest_tp s)"
          using wfs by (simp add: wf_Sats_Past_def)
        have pal: "\<forall>s\<in>set (parked sats0). live_tp m I obs (beta_tp s)"
          using wfs by (simp add: wf_Sats_Past_def)
        have iv2: "set pseq = {k. (proj \<beta>_key, k) \<in> ooov\<alpha> \<and> live_tp m I obs k}"
          using pseqlive p\<beta> by simp
        have wfnew: "wf_Sats Temporal.Past m proj I obs (absent (set_of (dn' (1 :: 2))) ooov\<alpha>)
                       ooov\<beta> \<beta>_key (fst (rneg_comp_res sats0 obs I pseq (dn' (1 :: 2))))"
          by (rule wf_Sats_Past_rneg_comp_res_extend_gc[OF wfs iv2 aal pal sub Sobs])
        show ?thesis unfolding iv using \<beta>in p\<beta> wfnew by simp
      next
        case False
        have "inn \<beta>_key = None" unfolding inn_def using False by (simp add: map_of_zip_map)
        thus ?thesis by simp
      qed
      have "distinct pseq \<and> (case inn \<beta>_key of
          Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
            wf_Sats Temporal.Past m proj I obs (absent (set_of (dn' (1 :: 2))) ooov\<alpha>) ooov\<beta> \<beta>_key sats
        | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
          \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inn
          \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i})"
        using vkey innerc m\<alpha> dominn pseqlive by simp
      thus ?thesis unfolding look by simp
    qed
  qed
  have OLDdt: "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> live_tp m I obs j \<longrightarrow>
       (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats)"
    using wf[unfolded rwf_negi_gc_unfold] by auto
  have NEW': "\<forall>b j. (b, j) \<in> ooov\<beta>
       \<and> (if Temporal.Past = Temporal.Future then m \<le> j else live_tp m I obs j) \<longrightarrow>
       (\<exists>inner pseq sats. ?ss' (proj b) = Some (inner, pseq) \<and> inner b = Some sats)"
  proof (intro allI impI, elim conjE)
    fix b j assume bj: "(b, j) \<in> ooov\<beta>"
      and aj0: "(if Temporal.Past = Temporal.Future then m \<le> j else live_tp m I obs j)"
    have aj: "live_tp m I obs j" using aj0 by simp
    from OLDdt bj aj obtain inner_b pseq_b sats_b where
      sqb: "sats_seqs (proj b) = Some (inner_b, pseq_b)" and innb: "inner_b b = Some sats_b" by blast
    have m\<alpha>b: "proj b \<in> fst ` set back_index" using PKin[rule_format, of "proj b" b] sqb by simp
    have domb: "set (back_index_all_\<beta> (proj b) back_index) = dom inner_b"
      using PKin[rule_format, of "proj b" b] sqb by simp
    have bin: "b \<in> set (back_index_all_\<beta> (proj b) back_index)" using innb domb by auto
    define inn_b where "inn_b = map_of (zip (back_index_all_\<beta> (proj b) back_index)
            (map (\<lambda>\<beta>. fst (case inner_b \<beta> of None \<Rightarrow> (Sats [] [], [])
                            | Some sats \<Rightarrow> rneg_comp_res sats obs I pseq_b (dn' (1 :: 2))))
                 (back_index_all_\<beta> (proj b) back_index)))"
    have look_b: "?ss' (proj b) = Some (inn_b, pseq_b)"
      unfolding inn_b_def
      by (rule rneg_compute_results_lookup[where sats_seqs = sats_seqs and \<alpha>_key = "proj b"
                 and obs' = obs and I = I and t = "dn' (1 :: 2)", OF sqb m\<alpha>b])
    have "inn_b b = Some (fst (case inner_b b of None \<Rightarrow> (Sats [] [], [])
                                | Some sats \<Rightarrow> rneg_comp_res sats obs I pseq_b (dn' (1 :: 2))))"
      unfolding inn_b_def using bin by (simp add: map_of_zip_map)
    hence "inn_b b \<noteq> None" by simp
    then obtain sats' where "inn_b b = Some sats'" by auto
    thus "\<exists>inner pseq sats. ?ss' (proj b) = Some (inner, pseq) \<and> inner b = Some sats"
      using look_b by blast
  qed
  show ?thesis unfolding rwf_negi_gc_unfold
    using S3 S5 S6 BI1 DBA PK' NEW' by meson
qed

section \<open>Beta-arrival preservation: the invariant across a beta verdict\<close>

text \<open>The transcription of \<open>wf_negi_gc_insert_neg_beta\<close>.  The absence set does not move at
  all here -- a beta verdict changes the BETA set -- so there is no redirect to spend and no
  monotonicity step; the whole proof is mapping bookkeeping plus one appeal to
  \<open>wf_Sats_Past_insert_neg_beta_in_sats_gc\<close>, which has been available since the fixed-set
  round.  The prefix's frontier premises \<open>wm\<^sub>\<beta> \<le> i\<close> and \<open>m \<le> wm\<^sub>\<beta>\<close>
  become the wire's own freshness fact on channel 2 plus the GC floor, exactly as in
  \<open>rwf_negi_gc_rinsert_neg_alpha\<close>, and again the range form is the weaker requirement: it asks
  only that the arriving time-point be undecided, not that it sit above a watermark.\<close>

lemma rwf_negi_gc_rinsert_neg_beta:
  assumes wf:  "rwf_negi_gc Temporal.Past m dn ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs
                  back_index sats_seqs"
      and nc:  "\<not> covered (dn (2 :: 2)) i"
      and mle: "m \<le> hull_of (dn (2 :: 2))"
      and Sobs: "wf_obs_seq obs"
  shows "rwf_negi_gc Temporal.Past m dn ooov\<alpha> (insert (v, i) ooov\<beta>) \<alpha> \<beta> proj I obs attrs
           (back_index_add_\<beta> (proj v) v back_index)
           (fst (insert_neg_beta (proj v) v i I obs (dn (1 :: 2)) sats_seqs))"
proof -
  let ?\<beta>' = "insert (v, i) ooov\<beta>"
  let ?bi' = "back_index_add_\<beta> (proj v) v back_index"
  let ?ss' = "fst (insert_neg_beta (proj v) v i I obs (dn (1 :: 2)) sats_seqs)"
  let ?A = "absent (set_of (dn (1 :: 2))) ooov\<alpha>"
  have hi: "hull_of (dn (2 :: 2)) \<le> i" by (rule not_covered_ge_hull[OF nc])
  have mi: "m \<le> i" using mle hi by simp
  have livei: "live_tp m I obs i" using mi by (simp add: live_tp_def)
  from wf[unfolded rwf_negi_gc_unfold]
  have S3: "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)"
   and S5: "attrs (1 :: 2) = fv_tra \<alpha>" and S6: "attrs (2 :: 2) = fv_tra \<beta>"
   and BIp: "\<forall>(a, bs)\<in>set back_index. \<forall>b\<in>set bs. a = proj b"
   and dist\<alpha>: "distinct (back_index_all_\<alpha> back_index)" by blast+
  from wf[unfolded rwf_negi_gc_unfold] have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
          wf_Sats Temporal.Past m proj I obs ?A ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
        \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index
              \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i} = {}"
    by meson
  from wf[unfolded rwf_negi_gc_unfold] have OLDdt: "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> live_tp m I obs j \<longrightarrow>
       (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats)" by auto
  have keys: "fst ` set ?bi' = insert (proj v) (fst ` set back_index)"
    by (metis fst_set_back_index_add_\<beta>)
  have BIp': "\<forall>(a, bs)\<in>set ?bi'. \<forall>b\<in>set bs. a = proj b"
    by (rule back_index_add_\<beta>_proj[OF BIp refl])
  have dist\<alpha>': "distinct (back_index_all_\<alpha> ?bi')"
    by (rule back_index_add_\<beta>_distinct_all_\<alpha>[OF dist\<alpha>])
  have PK': "\<forall>\<alpha>_key \<beta>_key. case ?ss' \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ?\<beta>' \<and> \<alpha>_key = proj \<beta>_key \<and>
          wf_Sats Temporal.Past m proj I obs ?A ?\<beta>' \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set ?bi'
        \<and> set (back_index_all_\<beta> \<alpha>_key ?bi') = dom inner
        \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set ?bi'
              \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i} = {}"
  proof (intro allI)
    fix \<alpha>_key \<beta>_key
    note hk = PKin[rule_format, of \<alpha>_key \<beta>_key]
    show "case ?ss' \<alpha>_key of
        Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
          Some sats \<Rightarrow> \<beta>_key \<in> fst ` ?\<beta>' \<and> \<alpha>_key = proj \<beta>_key \<and>
            wf_Sats Temporal.Past m proj I obs ?A ?\<beta>' \<beta>_key sats
        | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set ?bi'
          \<and> set (back_index_all_\<beta> \<alpha>_key ?bi') = dom inner
          \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i})
      | None \<Rightarrow> \<alpha>_key \<notin> fst ` set ?bi'
                \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i} = {}"
    proof (cases "\<alpha>_key = proj v")
      case False
      have ss: "?ss' \<alpha>_key = sats_seqs \<alpha>_key"
        by (auto simp: insert_neg_beta_def Let_def case_prod_beta False fun_upd_other
                 split: option.splits prod.splits)
      have ink: "(\<alpha>_key \<in> fst ` set ?bi') = (\<alpha>_key \<in> fst ` set back_index)" using False keys by auto
      have b\<beta>eq: "back_index_all_\<beta> \<alpha>_key ?bi' = back_index_all_\<beta> \<alpha>_key back_index"
        by (rule back_index_all_\<beta>_add_\<beta>_other[OF False])
      show ?thesis
      proof (cases "sats_seqs \<alpha>_key")
        case None thus ?thesis using hk ss ink by (auto split: option.splits)
      next
        case (Some p)
        obtain inner pseq where p: "p = (inner, pseq)" by (cases p)
        with Some ss have ssv: "?ss' \<alpha>_key = Some (inner, pseq)" by simp
        from hk Some p have d: "distinct pseq"
          and ic: "case inner \<beta>_key of Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Past m proj I obs ?A ooov\<beta> \<beta>_key sats | None \<Rightarrow> True"
          and ak: "\<alpha>_key \<in> fst ` set back_index" and dm: "set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner"
          and sp: "set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i}" by (auto split: option.splits)
        have ic': "case inner \<beta>_key of Some sats \<Rightarrow> \<beta>_key \<in> fst ` ?\<beta>' \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Past m proj I obs ?A ?\<beta>' \<beta>_key sats | None \<Rightarrow> True"
        proof (cases "inner \<beta>_key")
          case None thus ?thesis by simp
        next
          case (Some sats)
          with ic have bk: "\<beta>_key \<in> fst ` ooov\<beta>" and pe: "\<alpha>_key = proj \<beta>_key"
            and wfs: "wf_Sats Temporal.Past m proj I obs ?A ooov\<beta> \<beta>_key sats" by auto
          have bkv: "\<beta>_key \<noteq> v" using pe False by metis
          have wfs': "wf_Sats Temporal.Past m proj I obs ?A ?\<beta>' \<beta>_key sats"
          proof -
            have eq: "wf_Sats Temporal.Past m proj I obs ?A ?\<beta>' \<beta>_key sats = wf_Sats Temporal.Past m proj I obs ?A ooov\<beta> \<beta>_key sats"
              using bkv by (intro wf_Sats_Past_cong) auto
            show ?thesis using wfs eq by simp
          qed
          show ?thesis using Some bk pe wfs' by auto
        qed
        show ?thesis using ssv d ic' ak ink dm sp b\<beta>eq by (auto split: option.splits)
      qed
    next
      case True
      have pvk: "proj v \<in> fst ` set ?bi'" using keys by simp
      have b\<beta>eq: "back_index_all_\<beta> (proj v) ?bi' = List.insert v (back_index_all_\<beta> (proj v) back_index)"
        by (simp add: back_index_all_\<beta>_add_\<beta>)
      show ?thesis
      proof (cases "sats_seqs (proj v)")
        case None
        let ?sats' = "fst (insert_neg_beta_in_sats (Sats [] []) Temporal.Past i I obs (rget_anti_sequence [] (dn (1 :: 2)) i))"
        have ssv: "?ss' (proj v) = Some ((Map.empty)(v \<mapsto> ?sats'), [])"
          using None by (auto simp: insert_neg_beta_def Let_def case_prod_beta split: prod.splits)
        from hk None True have pvbi: "proj v \<notin> fst ` set back_index"
          and emp\<alpha>: "{i. (proj v, i) \<in> ooov\<alpha> \<and> live_tp m I obs i} = {}" by (auto split: option.splits)
        have pinv: "set [] = {j. (proj v, j) \<in> ooov\<alpha> \<and> live_tp m I obs j}" using emp\<alpha> by simp
        have nolv: "\<And>j. (v, j) \<in> ooov\<beta> \<Longrightarrow> \<not> live_tp m I obs j"
        proof -
          fix j assume vj: "(v, j) \<in> ooov\<beta>"
          show "\<not> live_tp m I obs j"
          proof
            assume lj: "live_tp m I obs j"
            from OLDdt vj lj have "\<exists>inner pseq sats. sats_seqs (proj v) = Some (inner, pseq) \<and> inner v = Some sats" by blast
            thus False using None by auto
          qed
        qed
        have wf_empty: "wf_Sats Temporal.Past m proj I obs ?A ooov\<beta> v (Sats [] [])"
          using nolv by (auto simp: wf_Sats_Past_def SEQ_def live_verdicts_def)
        have hwf: "wf_Sats Temporal.Past m proj I obs ?A ?\<beta>' v ?sats'"
          by (rule wf_Sats_Past_insert_neg_beta_in_sats_gc[OF wf_empty pinv Sobs livei])
        have dom_eq: "set (back_index_all_\<beta> (proj v) ?bi') = dom ((Map.empty)(v \<mapsto> ?sats'))"
        proof -
          have "back_index_all_\<beta> (proj v) back_index = []"
          proof -
            have "find (\<lambda>(val, _). val = proj v) back_index = None"
              using pvbi by (auto simp: find_None_iff case_prod_beta image_iff)
            thus ?thesis by (simp add: back_index_all_\<beta>_def)
          qed
          thus ?thesis using b\<beta>eq by simp
        qed
        show ?thesis
        proof (cases "\<beta>_key = v")
          case True
          thus ?thesis using ssv \<open>\<alpha>_key = proj v\<close> hwf pvk pinv dom_eq by simp
        next
          case False
          thus ?thesis using ssv \<open>\<alpha>_key = proj v\<close> pvk pinv dom_eq by (simp split: option.splits)
        qed
      next
        case (Some p)
        obtain inner_map pseq where p: "p = (inner_map, pseq)" by (cases p)
        let ?sats0 = "(case inner_map v of Some s \<Rightarrow> s | None \<Rightarrow> Sats [] [])"
        let ?sats' = "fst (insert_neg_beta_in_sats ?sats0 Temporal.Past i I obs (rget_anti_sequence pseq (dn (1 :: 2)) i))"
        have ssv: "?ss' (proj v) = Some (inner_map(v \<mapsto> ?sats'), pseq)"
          using Some p by (auto simp: insert_neg_beta_def Let_def case_prod_beta split: prod.splits)
        note hkv = PKin[rule_format, of "proj v" v]
        from hkv Some p True have dpseq: "distinct pseq"
          and icv: "case inner_map v of Some sats \<Rightarrow> v \<in> fst ` ooov\<beta> \<and> proj v = proj v \<and> wf_Sats Temporal.Past m proj I obs ?A ooov\<beta> v sats | None \<Rightarrow> True"
          and dmv: "set (back_index_all_\<beta> (proj v) back_index) = dom inner_map"
          and spv: "set pseq = {i. (proj v, i) \<in> ooov\<alpha> \<and> live_tp m I obs i}" by (auto split: option.splits)
        have wf_sats0: "wf_Sats Temporal.Past m proj I obs ?A ooov\<beta> v ?sats0"
        proof (cases "inner_map v")
          case None
          have nolv: "\<And>j. (v, j) \<in> ooov\<beta> \<Longrightarrow> \<not> live_tp m I obs j"
          proof -
            fix j assume vj: "(v, j) \<in> ooov\<beta>"
            show "\<not> live_tp m I obs j"
            proof
              assume lj: "live_tp m I obs j"
              from OLDdt vj lj obtain inner pseq sats where sq2: "sats_seqs (proj v) = Some (inner, pseq)" and iv2: "inner v = Some sats" by blast
              have "inner = inner_map" using sq2 Some p by simp
              thus False using iv2 None by simp
            qed
          qed
          show ?thesis using None nolv by (auto simp: wf_Sats_Past_def SEQ_def live_verdicts_def)
        next
          case (Some sats) hence "wf_Sats Temporal.Past m proj I obs ?A ooov\<beta> v sats" using icv by simp
          thus ?thesis using Some by simp
        qed
        have pinv: "set pseq = {j. (proj v, j) \<in> ooov\<alpha> \<and> live_tp m I obs j}" using spv by simp
        have hwf: "wf_Sats Temporal.Past m proj I obs ?A ?\<beta>' v ?sats'"
          by (rule wf_Sats_Past_insert_neg_beta_in_sats_gc[OF wf_sats0 pinv Sobs livei])
        have dom_eq: "set (back_index_all_\<beta> (proj v) ?bi') = dom (inner_map(v \<mapsto> ?sats'))"
          using b\<beta>eq dmv by simp
        show ?thesis
        proof (cases "\<beta>_key = v")
          case True
          thus ?thesis using ssv \<open>\<alpha>_key = proj v\<close> hwf pvk dpseq spv dom_eq by simp
        next
          case False
          have inb: "(inner_map(v \<mapsto> ?sats')) \<beta>_key = inner_map \<beta>_key" using False by simp
          from hk Some p True have icb: "case inner_map \<beta>_key of Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> proj v = proj \<beta>_key \<and> wf_Sats Temporal.Past m proj I obs ?A ooov\<beta> \<beta>_key sats | None \<Rightarrow> True" by (auto split: option.splits)
          have icb': "case inner_map \<beta>_key of Some sats \<Rightarrow> \<beta>_key \<in> fst ` ?\<beta>' \<and> proj v = proj \<beta>_key \<and> wf_Sats Temporal.Past m proj I obs ?A ?\<beta>' \<beta>_key sats | None \<Rightarrow> True"
          proof (cases "inner_map \<beta>_key")
            case None thus ?thesis by simp
          next
            case (Some sats)
            with icb have bk: "\<beta>_key \<in> fst ` ooov\<beta>" and pe: "proj v = proj \<beta>_key"
              and wfs: "wf_Sats Temporal.Past m proj I obs ?A ooov\<beta> \<beta>_key sats" by auto
            have wfs': "wf_Sats Temporal.Past m proj I obs ?A ?\<beta>' \<beta>_key sats"
            proof -
              have eq: "wf_Sats Temporal.Past m proj I obs ?A ?\<beta>' \<beta>_key sats = wf_Sats Temporal.Past m proj I obs ?A ooov\<beta> \<beta>_key sats"
                using False by (intro wf_Sats_Past_cong) auto
              show ?thesis using wfs eq by simp
            qed
            show ?thesis using Some bk pe wfs' by auto
          qed
          show ?thesis using ssv inb icb' \<open>\<alpha>_key = proj v\<close> pvk dpseq spv dom_eq by (simp split: option.splits)
        qed
      qed
    qed
  qed
  have NEW': "\<forall>b j. (b, j) \<in> ?\<beta>' \<and> (if Temporal.Past = Temporal.Future then m \<le> j else live_tp m I obs j) \<longrightarrow>
       (\<exists>inner pseq sats. ?ss' (proj b) = Some (inner, pseq) \<and> inner b = Some sats)"
  proof (intro allI impI, elim conjE)
    fix b j assume bj: "(b, j) \<in> ?\<beta>'" and aj0: "(if Temporal.Past = Temporal.Future then m \<le> j else live_tp m I obs j)"
    have aj: "live_tp m I obs j" using aj0 by simp
    show "\<exists>inner pseq sats. ?ss' (proj b) = Some (inner, pseq) \<and> inner b = Some sats"
    proof (cases "(b, j) = (v, i)")
      case True
      hence bv: "b = v" by simp
      show ?thesis
      proof (cases "sats_seqs (proj v)")
        case None
        let ?sats' = "fst (insert_neg_beta_in_sats (Sats [] []) Temporal.Past i I obs (rget_anti_sequence [] (dn (1 :: 2)) i))"
        have "?ss' (proj v) = Some ((Map.empty)(v \<mapsto> ?sats'), [])"
          using None by (auto simp: insert_neg_beta_def Let_def case_prod_beta split: prod.splits)
        thus ?thesis using bv by auto
      next
        case (Some p)
        obtain inner_map pseq where p: "p = (inner_map, pseq)" by (cases p)
        let ?sats' = "fst (insert_neg_beta_in_sats (case inner_map v of Some s \<Rightarrow> s | None \<Rightarrow> Sats [] []) Temporal.Past i I obs (rget_anti_sequence pseq (dn (1 :: 2)) i))"
        have "?ss' (proj v) = Some (inner_map(v \<mapsto> ?sats'), pseq)"
          using Some p by (auto simp: insert_neg_beta_def Let_def case_prod_beta split: prod.splits)
        thus ?thesis using bv by auto
      qed
    next
      case False
      hence bjo: "(b, j) \<in> ooov\<beta>" using bj by auto
      from OLDdt bjo aj obtain inner_b pseq_b sats_b where
        sqb: "sats_seqs (proj b) = Some (inner_b, pseq_b)" and innb: "inner_b b = Some sats_b" by blast
      show ?thesis
      proof (cases "proj b = proj v")
        case False
        have "?ss' (proj b) = sats_seqs (proj b)"
          by (auto simp: insert_neg_beta_def Let_def case_prod_beta False fun_upd_other
                   split: option.splits prod.splits)
        thus ?thesis using sqb innb by auto
      next
        case True
        let ?sats' = "fst (insert_neg_beta_in_sats (case inner_b v of Some s \<Rightarrow> s | None \<Rightarrow> Sats [] []) Temporal.Past i I obs (rget_anti_sequence pseq_b (dn (1 :: 2)) i))"
        have sqv: "sats_seqs (proj v) = Some (inner_b, pseq_b)" using sqb True by simp
        have ss'v: "?ss' (proj v) = Some (inner_b(v \<mapsto> ?sats'), pseq_b)"
          using sqv by (auto simp: insert_neg_beta_def Let_def case_prod_beta split: prod.splits)
        have "\<exists>sats. (inner_b(v \<mapsto> ?sats')) b = Some sats"
        proof (cases "b = v")
          case True thus ?thesis by auto
        next
          case False thus ?thesis using innb by auto
        qed
        thus ?thesis using ss'v True by auto
      qed
    qed
  qed
  show ?thesis unfolding rwf_negi_gc_unfold
    using S3 S5 S6 BIp' dist\<alpha>' PK' NEW' by meson
qed

section \<open>Maximality is re-established by the recomputation\<close>

text \<open>The port of \<open>neg_comp_res_extend_seqmax\<close>, and the first brick of the batch layer: after
  recomputing against the widened set, the stored sequences are again the LONGEST the arrived alpha
  verdicts support.  Every \<open>compute_results\<close> preservation lemma takes maximality as a premise,
  so without this the batch cannot thread its own hypothesis from one event to the next.

  The observation sequence in the conclusion is left free: nothing before the
  \<^const>\<open>update_sats_time\<close> call reads it, so the one lemma serves both the claim branch (where
  \<open>obs\<close> stands still) and the timestamp branch (where it does not).\<close>

lemma rneg_comp_res_extend_seqmax:
  assumes wf:      "wf_Sats Temporal.Past m proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v sats"
      and inv:     "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and sub:     "set_of ta \<subseteq> set_of ta'"
      and inv_i':  "set pseq_i' = {k. (proj v, k) \<in> absent (set_of ta') ooov\<alpha>}"
      and dist_i': "distinct pseq_i'"
  shows "active_seq_maximal proj (absent (set_of ta') ooov\<alpha>) v (fst (rneg_comp_res sats obsX I pseq ta'))
       \<and> parked_seq_maximal proj (absent (set_of ta') ooov\<alpha>) v (fst (rneg_comp_res sats obsX I pseq ta'))"
proof -
  let ?pre = "Sats (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats))
                   (map (\<lambda>sv. ranti_pseq_fn_seq sv pseq ta') (parked sats))"
  have nc: "rneg_comp_res sats obsX I pseq ta' = update_sats_time Temporal.Past ?pre obsX I"
    by (rule rneg_comp_res_eq)
  have amax_re: "active_seq_maximal proj (absent (set_of ta') ooov\<alpha>) v ?pre"
    unfolding active_seq_maximal_def
  proof
    fix s assume "s \<in> set (active ?pre)"
    hence "s \<in> set (map (\<lambda>s. ranti_pseq_fn_sat s pseq ta') (active sats))" by simp
    then obtain a where ain: "a \<in> set (active sats)" and es: "s = ranti_pseq_fn_sat a pseq ta'" by auto
    have wfa: "wf_Sat Temporal.Past proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v a"
      using wf ain by (simp add: wf_Sats_Past_def)
    show "(proj v, seq s + 1) \<notin> absent (set_of ta') ooov\<alpha>"
      unfolding es by (rule ranti_pseq_fn_sat_extend_maximal[OF wfa inv sub])
  qed
  have seqr_re: "\<forall>s\<in>set (parked ?pre). sequence s = up (get_pseq Temporal.Past (beta_tp s) pseq_i')"
  proof
    fix s assume "s \<in> set (parked ?pre)"
    hence "s \<in> set (map (\<lambda>sv. ranti_pseq_fn_seq sv pseq ta') (parked sats))" by simp
    then obtain sv where svin: "sv \<in> set (parked sats)" and es: "s = ranti_pseq_fn_seq sv pseq ta'" by auto
    have "sequence (ranti_pseq_fn_seq sv pseq ta') = up (get_pseq Temporal.Past (beta_tp sv) pseq_i')"
      using update_time_parked_ready_extend[OF wf inv inv_i' dist_i'] svin by blast
    thus "sequence s = up (get_pseq Temporal.Past (beta_tp s) pseq_i')"
      unfolding es by (simp add: ranti_pseq_fn_seq_geom)
  qed
  show ?thesis unfolding nc
    by (rule update_sats_time_seqmax_core[OF amax_re inv_i' dist_i' seqr_re])
qed

text \<open>The two instances the operator branches need.  The claim branch widens the set; the
  timestamp branch leaves it alone, which is the \<open>ta' := ta\<close> instance -- so the fixed-set case
  costs nothing beyond supplying \<^const>\<open>absent_list\<close> for the enumerated absent set.\<close>

lemma rneg_comp_res_seqmax_claim:
  assumes wf:  "wf_Sats Temporal.Past m proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v sats"
      and inv: "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and sub: "set_of ta \<subseteq> set_of ta'"
  shows "active_seq_maximal proj (absent (set_of ta') ooov\<alpha>) v (fst (rneg_comp_res sats obsX I pseq ta'))
       \<and> parked_seq_maximal proj (absent (set_of ta') ooov\<alpha>) v (fst (rneg_comp_res sats obsX I pseq ta'))"
proof -
  have inv_i': "set (absent_list proj v ooov\<alpha> ta') = {k. (proj v, k) \<in> absent (set_of ta') ooov\<alpha>}"
    by (rule set_absent_list)
  have dist_i': "distinct (absent_list proj v ooov\<alpha> ta')" by (rule distinct_absent_list)
  show ?thesis by (rule rneg_comp_res_extend_seqmax[OF wf inv sub inv_i' dist_i'])
qed


section \<open>PART V: the Future half of the extend chain\<close>

section \<open>The geometry of the Future recomputation\<close>

text \<open>The Future twins of \<open>ranti_pseq_fn_sat_geom\<close> and \<open>ranti_pseq_fn_seq_geom\<close>.
  Both recomputations move only the sequence field, guard or no guard, which is what lets every
  sortedness and coverage argument above the leaves be carried across unchanged.\<close>

lemma ranti_pseq_fn_sat_fut_geom:
  "lowest_tp (ranti_pseq_fn_sat_fut mval s pseq t) = lowest_tp s
 \<and> highest_tp (ranti_pseq_fn_sat_fut mval s pseq t) = highest_tp s
 \<and> lowest_out (ranti_pseq_fn_sat_fut mval s pseq t) = lowest_out s
 \<and> highest_out (ranti_pseq_fn_sat_fut mval s pseq t) = highest_out s"
  by (simp add: ranti_pseq_fn_sat_fut_eq)

lemma ranti_pseq_fn_seq_fut_geom:
  "beta_tp (ranti_pseq_fn_seq_fut sv pseq t) = beta_tp sv"
  by (simp add: ranti_pseq_fn_seq_fut_eq)

text \<open>The parked floor.  Both branches of the guard sit at or below the anchor: the guarded one
  returns the anchor itself, the other \<^const>\<open>rget_anti_sequence_fut\<close>, which never rises
  above its argument.\<close>

lemma ranti_pseq_fn_seq_fut_bm: "sequence (ranti_pseq_fn_seq_fut sv pseq t) \<le> beta_tp sv"
  using rget_anti_sequence_fut_le[of pseq t "beta_tp sv"]
  by (simp add: ranti_pseq_fn_seq_fut_eq)

text \<open>\<^bold>\<open>The active floor, and it is where \<open>anti_run_extends_fut\<close> is spent.\<close>  The
  prefix ancestor proves this inline inside \<open>update_sat_seq_extend_wf_fut\<close> by re-deriving the
  completeness of the anti-sequence from the stored run.  On the range wire that derivation IS
  \<open>anti_run_extends_fut\<close>, already proved, so the step is one citation -- and the guarded
  branch, which the prefix has to case-split on separately, is a reflexivity.\<close>

lemma ranti_pseq_fn_sat_fut_seq_le:
  assumes wfs: "wf_Sat Temporal.Future proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v s"
      and inv: "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and sub: "set_of ta \<subseteq> set_of ta'"
  shows "seq (ranti_pseq_fn_sat_fut mval s pseq ta') \<le> seq s"
proof (cases "lowest_tp s < mval \<or> Suc (tps_top ta') < lowest_tp s")
  case True
  thus ?thesis by (simp add: ranti_pseq_fn_sat_fut_eq)
next
  case False
  have sq: "seq (ranti_pseq_fn_sat_fut mval s pseq ta')
          = rget_anti_sequence_fut pseq ta' (lowest_tp s)"
    using False by (simp add: ranti_pseq_fn_sat_fut_eq)
  show ?thesis unfolding sq by (rule anti_run_extends_fut[OF wfs inv sub])
qed


section \<open>The \<open>_extend\<close> core over a growing completed set, Future mode\<close>

text \<open>\<^bold>\<open>The transcription, with the redirects spent.\<close>  This is
  \<open>update_sat_seq_extend_wf_fut\<close>  (prefix development).  The frontier hypothesis
  \<open>le : wm\<^sub>\<alpha> \<le> i\<close> is consumed there at exactly four sites, the same count as in the Past
  ancestor and at the same kinds of place:

  \<^item> the run leaf \<open>anti_pseq_fn_sat_fut_extend_run[OF runo rinv le]\<close>
    \<open>\<rightarrow>\<close> \<open>ranti_pseq_fn_sat_fut_extend_run[OF old inv sub]\<close>;
  \<^item> the maximality leaf \<open>anti_pseq_fn_sat_fut_extend_maximal[OF runo bm sm rinv le mlew]\<close>
    \<open>\<rightarrow>\<close> \<open>ranti_pseq_fn_sat_fut_extend_maximal[OF old bm sm inv sub mlew]\<close>;
  \<^item> the \<open>mid\<close> branch of the reach equation, an inclusion of absence sets
    \<open>\<rightarrow>\<close> \<open>sub\<close> itself, handed to \<open>auto\<close>;
  \<^item> the \<open>mixed\<close> conjunct, the same inclusion \<open>\<rightarrow>\<close> \<open>monoA\<close>.

  The third is \<open>sub\<close> and not \<open>monoA\<close> on purpose: \<open>absent_iff\<close> is a simp rule,
  so by the time \<open>auto\<close> reaches the goal both absence sets are already decomposed into their
  membership form and what closes it is the inclusion on \<^const>\<open>set_of\<close> itself.\<close>

lemma update_sat_seq_extend_wf_fut:
  assumes wfobs:  "wf_obs_seq obs"
      and old:    "wf_Sat Temporal.Future proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v s"
      and eok:    "sat_endpoints_ok_fut I obs s"
      and sm:     "seq s = 0 \<or> (proj v, seq s - 1) \<notin> absent (set_of ta) ooov\<alpha>"
      and inv:    "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and sub:    "set_of ta \<subseteq> set_of ta'"
      and mlew:   "mval \<le> hull_of ta"
  shows "wf_Sat Temporal.Future proj I obs (absent (set_of ta') ooov\<alpha>) ooov\<beta> v
           (if new_output_fut (ranti_pseq_fn_sat_fut mval s pseq ta') (qual_band_fut I obs (lowest_tp s) (Ranges.Range (seq (ranti_pseq_fn_sat_fut mval s pseq ta')) (highest_tp s))) \<or> new_output_fut (ranti_pseq_fn_sat_fut mval s pseq ta') (qual_band_fut I obs (highest_tp s) (Ranges.Range (seq (ranti_pseq_fn_sat_fut mval s pseq ta')) (highest_tp s)))
            then fst (update_sat Temporal.Future (ranti_pseq_fn_sat_fut mval s pseq ta')
                  (qual_band_fut I obs (lowest_tp s) (Ranges.Range (seq (ranti_pseq_fn_sat_fut mval s pseq ta')) (highest_tp s)))
                  (qual_band_fut I obs (highest_tp s) (Ranges.Range (seq (ranti_pseq_fn_sat_fut mval s pseq ta')) (highest_tp s))))
            else (ranti_pseq_fn_sat_fut mval s pseq ta'))"
proof -
  define ns where "ns = seq (ranti_pseq_fn_sat_fut mval s pseq ta')"
  have ltRA: "lowest_tp (ranti_pseq_fn_sat_fut mval s pseq ta') = lowest_tp s"
   and htRA: "highest_tp (ranti_pseq_fn_sat_fut mval s pseq ta') = highest_tp s"
   and loRA: "lowest_out (ranti_pseq_fn_sat_fut mval s pseq ta') = lowest_out s"
   and hoRA: "highest_out (ranti_pseq_fn_sat_fut mval s pseq ta') = highest_out s"
    using ranti_pseq_fn_sat_fut_geom by (metis)+
  obtain a1 b1 a2 b2 where
        apl: "qual_band_fut I obs (lowest_tp s) (Ranges.Range (seq s) (highest_tp s)) = Range a1 b1"
    and aph: "qual_band_fut I obs (highest_tp s) (Ranges.Range (seq s) (highest_tp s)) = Range a2 b2"
    and lo_pl: "lowest_out s = a1"
    and ho_pl: "highest_out s = b2"
    using eok by (auto simp: sat_endpoints_ok_fut_def)
  have lo_eq: "lowest_out s = max a1 (seq s)"
    using qual_band_fut_bounds(1)[OF apl] lo_pl by (simp add: max.absorb1)
  have ho_eq: "highest_out s = min b2 (highest_tp s)"
    using qual_band_fut_bounds(2)[OF aph] ho_pl by (simp add: min.absorb1)
  have a2ho: "a2 \<le> highest_out s"
    using qual_band_fut_le[OF aph] ho_pl by simp
  from old have preo: "wf_Sat_pre Temporal.Future proj (absent (set_of ta) ooov\<alpha>) ooov\<beta> v s"
    and outo: "{lowest_out s..highest_out s} = {q. \<exists>j. (v,q,j) \<in> SEQ_fut proj (absent (set_of ta) ooov\<alpha>) ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s \<and> tp_qualifies I obs q j}"
    by (auto simp: wf_Sat_Future_def)
  from preo have ltht: "lowest_tp s \<le> highest_tp s" and loho: "lowest_out s \<le> highest_out s"
    and seqht: "seq s \<le> highest_tp s" and lolt: "lowest_out s \<le> lowest_tp s"
    and hoht: "highest_out s \<le> highest_tp s" and seqlo: "seq s \<le> lowest_out s"
    and blt\<beta>: "(v, lowest_tp s) \<in> ooov\<beta>" and bht\<beta>: "(v, highest_tp s) \<in> ooov\<beta>"
    and runo: "\<forall>k\<in>{seq s ..< lowest_tp s}. (proj v, k) \<in> absent (set_of ta) ooov\<alpha>"
    by (auto simp: wf_Sat_pre_Future_unfold)
  have bm: "seq s \<le> lowest_tp s" using seqlo lolt by simp
  have nsle: "ns \<le> seq s"
    unfolding ns_def by (rule ranti_pseq_fn_sat_fut_seq_le[OF old inv sub])
  have nslt: "ns \<le> lowest_tp s" using nsle bm by simp
  have runi: "\<forall>k\<in>{ns ..< lowest_tp s}. (proj v, k) \<in> absent (set_of ta') ooov\<alpha>"
    unfolding ns_def by (rule ranti_pseq_fn_sat_fut_extend_run[OF old inv sub])
  have smaxi: "ns = 0 \<or> (proj v, ns - 1) \<notin> absent (set_of ta') ooov\<alpha>"
    unfolding ns_def by (rule ranti_pseq_fn_sat_fut_extend_maximal[OF old bm sm inv sub mlew])
  have monoA: "absent (set_of ta) ooov\<alpha> \<subseteq> absent (set_of ta') ooov\<alpha>"
    by (rule absent_mono_D[OF sub])
  obtain a1d where apl': "qual_band_fut I obs (lowest_tp s) (Ranges.Range ns (highest_tp s)) = Range a1d b1" and a1d: "a1d \<le> a1"
    using qual_band_fut_extend_down[OF apl nsle] by blast
  obtain a2d where aph': "qual_band_fut I obs (highest_tp s) (Ranges.Range ns (highest_tp s)) = Range a2d b2" and a2d: "a2d \<le> a2"
    using qual_band_fut_extend_down[OF aph nsle] by blast
  have a1seq: "seq s \<le> a1"
  proof -
    have "in_range a1 (qual_band_fut I obs (lowest_tp s) (Ranges.Range (seq s) (highest_tp s)))"
      by (simp add: apl in_range_def qual_band_fut_le[OF apl])
    with qual_band_fut_in_range[OF wfobs] show ?thesis by (auto simp: in_range_def)
  qed
  have loa1: "lowest_out s = a1" using lo_eq a1seq by simp
  have a1lo: "a1d \<le> lowest_out s" using a1d loa1 by simp
  have b2ho: "highest_out s \<le> b2" using ho_eq by simp
  have res_eq: "fst (update_sat Temporal.Future (ranti_pseq_fn_sat_fut mval s pseq ta')
                  (qual_band_fut I obs (lowest_tp s) (Ranges.Range ns (highest_tp s)))
                  (qual_band_fut I obs (highest_tp s) (Ranges.Range ns (highest_tp s))))
              = Sat (lowest_tp s) (highest_tp s) ns (max a1d ns) (min b2 (highest_tp s))"
    unfolding apl' aph' using a1lo b2ho
    by (simp add: update_sat_def Let_def min_def max_def ltRA htRA loRA hoRA ns_def[symmetric])
  have nsht: "ns \<le> highest_tp s" using nslt ltht by simp
  have bound: "\<And>j q. lowest_tp s \<le> j \<Longrightarrow> j \<le> highest_tp s \<Longrightarrow> q \<le> j \<Longrightarrow> (\<forall>k\<in>{q..<j}. (proj v,k) \<in> absent (set_of ta') ooov\<alpha>)
                 \<Longrightarrow> tp_qualifies I obs q j \<Longrightarrow> q \<in> {max a1d ns .. min b2 (highest_tp s)}"
  proof -
    fix j q assume ltj: "lowest_tp s \<le> j" and jht: "j \<le> highest_tp s"
      and qj: "q \<le> j" and runj: "\<forall>k\<in>{q..<j}. (proj v,k) \<in> absent (set_of ta') ooov\<alpha>" and irq: "tp_qualifies I obs q j"
    have qns: "ns \<le> q"
    proof (rule ccontr)
      assume "\<not> ns \<le> q" hence qlt: "q < ns" by simp
      hence nspos: "0 < ns" by simp
      have "ns - 1 < j" using nslt ltj nspos by linarith
      moreover have "q \<le> ns - 1" using qlt by simp
      ultimately have "ns - 1 \<in> {q..<j}" by simp
      hence "(proj v, ns - 1) \<in> absent (set_of ta') ooov\<alpha>" using runj by blast
      thus False using smaxi nspos by simp
    qed
    have qmem: "in_range q (qual_band_fut I obs j (Ranges.Range ns (highest_tp s)))"
      using qual_band_fut_in_range[OF wfobs] irq qns qj jht by (auto simp: in_range_def)
    then obtain aj bj where apj: "qual_band_fut I obs j (Ranges.Range ns (highest_tp s)) = Range aj bj"
      by (cases "qual_band_fut I obs j (Ranges.Range ns (highest_tp s))") (auto simp: in_range_def)
    have qaj: "aj \<le> q" and qbj: "q \<le> bj" using qmem apj by (auto simp: in_range_def)
    have el: "a1d \<le> aj" by (rule qual_band_fut_min_anchor_mono[OF wfobs ltj apl' apj])
    have eh: "bj \<le> b2" by (rule qual_band_fut_max_anchor_mono[OF wfobs jht apj aph'])
    have "a1d \<le> q" using el qaj by simp
    hence ql: "max a1d ns \<le> q" using qns by simp
    have "q \<le> b2" using eh qbj by simp
    hence "q \<le> min b2 (highest_tp s)" using qj jht by simp
    with ql show "q \<in> {max a1d ns .. min b2 (highest_tp s)}" by simp
  qed
  have reach': "{max a1d ns .. min b2 (highest_tp s)} = {q. \<exists>j. (v,q,j) \<in> SEQ_fut proj (absent (set_of ta') ooov\<alpha>) ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s \<and> tp_qualifies I obs q j}"
  proof (rule equalityI; rule subsetI)
    fix q assume qin: "q \<in> {max a1d ns .. min b2 (highest_tp s)}"
    have qns: "ns \<le> q" and qa1d: "a1d \<le> q" and qb2: "q \<le> b2" and qht: "q \<le> highest_tp s" using qin by auto
    consider (mid) "lowest_out s \<le> q \<and> q \<le> highest_out s" | (low) "q < lowest_out s"
      using qin ho_eq by force
    then show "q \<in> {q. \<exists>j. (v,q,j) \<in> SEQ_fut proj (absent (set_of ta') ooov\<alpha>) ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s \<and> tp_qualifies I obs q j}"
    proof cases
      case mid
      hence "q \<in> {lowest_out s .. highest_out s}" by simp
      with outo obtain j where j: "(v,q,j) \<in> SEQ_fut proj (absent (set_of ta) ooov\<alpha>) ooov\<beta>" "lowest_tp s \<le> j" "j \<le> highest_tp s" "tp_qualifies I obs q j" by blast
      have "(v,q,j) \<in> SEQ_fut proj (absent (set_of ta') ooov\<alpha>) ooov\<beta>"
        using j(1) sub by (auto simp: SEQ_fut_def)
      with j(2,3,4) show ?thesis by blast
    next
      case low
      have qb1: "q \<le> b1" using low loa1 qual_band_fut_le[OF apl] by simp
      have runlt: "\<forall>k\<in>{q..<lowest_tp s}. (proj v,k) \<in> absent (set_of ta') ooov\<alpha>" using runi qns by auto
      have "(v,q,lowest_tp s) \<in> SEQ_fut proj (absent (set_of ta') ooov\<alpha>) ooov\<beta>"
        using low lolt blt\<beta> runlt by (auto simp: SEQ_fut_def)
      moreover have "tp_qualifies I obs q (lowest_tp s)"
      proof -
        have "in_range q (qual_band_fut I obs (lowest_tp s) (Ranges.Range ns (highest_tp s)))"
          using qa1d qb1 apl' by (simp add: in_range_def)
        thus ?thesis using qual_band_fut_in_range[OF wfobs] by auto
      qed
      ultimately show ?thesis using ltht by blast
    qed
  next
    fix q assume "q \<in> {q. \<exists>j. (v,q,j) \<in> SEQ_fut proj (absent (set_of ta') ooov\<alpha>) ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s \<and> tp_qualifies I obs q j}"
    then obtain j where jb1: "lowest_tp s \<le> j" and jb2: "j \<le> highest_tp s" and sqj: "(v,q,j) \<in> SEQ_fut proj (absent (set_of ta') ooov\<alpha>) ooov\<beta>" and irj: "tp_qualifies I obs q j" by blast
    have qj: "q \<le> j" and rj: "\<forall>k\<in>{q..<j}. (proj v,k) \<in> absent (set_of ta') ooov\<alpha>" using sqj by (auto simp: SEQ_fut_def)
    show "q \<in> {max a1d ns .. min b2 (highest_tp s)}" by (rule bound[OF jb1 jb2 qj rj irj])
  qed
  have lo'ho': "max a1d ns \<le> min b2 (highest_tp s)" using loa1 a1d ho_eq loho hoht nsle seqlo by simp
  have rs': "region_subsumes_fut proj I obs (absent (set_of ta') ooov\<alpha>) v (Sat (lowest_tp s) (highest_tp s) ns (max a1d ns) (min b2 (highest_tp s)))"
    unfolding region_subsumes_fut_def Sat.sel
  proof (intro allI impI, elim conjE)
    fix tp q assume tlt: "lowest_tp s \<le> tp" and tht: "tp \<le> highest_tp s" and qt: "q \<le> tp"
      and irt: "tp_qualifies I obs q tp" and runq: "\<forall>k\<in>{q ..< tp}. (proj v,k) \<in> absent (set_of ta') ooov\<alpha>"
    have "q \<in> {max a1d ns .. min b2 (highest_tp s)}" by (rule bound[OF tlt tht qt runq irt])
    thus "max a1d ns \<le> q \<and> q \<le> min b2 (highest_tp s)" by simp
  qed
  have mixed: "\<forall>k\<in>{Suc (lowest_tp s)..highest_tp s - 1}. (proj v, k) \<in> absent (set_of ta') ooov\<alpha> \<or> (v, k) \<in> ooov\<beta>"
  proof
    fix k assume k: "k \<in> {Suc (lowest_tp s)..highest_tp s - 1}"
    have "(proj v, k) \<in> absent (set_of ta) ooov\<alpha> \<or> (v, k) \<in> ooov\<beta>" using preo k by (auto simp: wf_Sat_pre_Future_unfold)
    thus "(proj v, k) \<in> absent (set_of ta') ooov\<alpha> \<or> (v, k) \<in> ooov\<beta>" using monoA by blast
  qed
  have a1dns: "max a1d ns \<le> lowest_tp s"
  proof -
    have "a1d \<le> lowest_tp s" using a1d loa1 lolt by simp
    thus ?thesis using nslt by simp
  qed
  have pre': "wf_Sat_pre Temporal.Future proj (absent (set_of ta') ooov\<alpha>) ooov\<beta> v (Sat (lowest_tp s) (highest_tp s) ns (max a1d ns) (min b2 (highest_tp s)))"
    using ltht lo'ho' nsht a1dns blt\<beta> bht\<beta> mixed runi
    by (auto simp: wf_Sat_pre_Future_unfold)
  have coreWf: "wf_Sat Temporal.Future proj I obs (absent (set_of ta') ooov\<alpha>) ooov\<beta> v (fst (update_sat Temporal.Future (ranti_pseq_fn_sat_fut mval s pseq ta') (qual_band_fut I obs (lowest_tp s) (Ranges.Range ns (highest_tp s))) (qual_band_fut I obs (highest_tp s) (Ranges.Range ns (highest_tp s)))))"
    unfolding res_eq using pre' reach' rs' by (simp add: wf_Sat_Future_def)
  have RAeq: "ranti_pseq_fn_sat_fut mval s pseq ta' = Sat (lowest_tp s) (highest_tp s) ns (lowest_out s) (highest_out s)"
    unfolding ns_def by (simp add: ranti_pseq_fn_sat_fut_eq)
  have nslo: "ns \<le> lowest_out s" using nsle seqlo by simp
  have a1dl: "ns \<le> a1d"
  proof -
    have "in_range a1d (qual_band_fut I obs (lowest_tp s) (Ranges.Range ns (highest_tp s)))"
      by (simp add: apl' in_range_def qual_band_fut_le[OF apl'])
    with qual_band_fut_in_range[OF wfobs] show ?thesis by (auto simp: in_range_def)
  qed
  have b1ht: "b1 \<le> highest_tp s"
  proof -
    have "in_range b1 (qual_band_fut I obs (lowest_tp s) (Ranges.Range ns (highest_tp s)))"
      by (simp add: apl' in_range_def qual_band_fut_le[OF apl'])
    with qual_band_fut_in_range[OF wfobs] show ?thesis by (auto simp: in_range_def)
  qed
  have a2dl: "ns \<le> a2d"
  proof -
    have "in_range a2d (qual_band_fut I obs (highest_tp s) (Ranges.Range ns (highest_tp s)))"
      by (simp add: aph' in_range_def qual_band_fut_le[OF aph'])
    with qual_band_fut_in_range[OF wfobs] show ?thesis by (auto simp: in_range_def)
  qed
  have b2ht: "b2 \<le> highest_tp s"
  proof -
    have "in_range b2 (qual_band_fut I obs (highest_tp s) (Ranges.Range ns (highest_tp s)))"
      by (simp add: aph' in_range_def qual_band_fut_le[OF aph'])
    with qual_band_fut_in_range[OF wfobs] show ?thesis by (auto simp: in_range_def)
  qed
  have nofire: "\<not> (new_output_fut (ranti_pseq_fn_sat_fut mval s pseq ta') (qual_band_fut I obs (lowest_tp s) (Ranges.Range ns (highest_tp s))) \<or> new_output_fut (ranti_pseq_fn_sat_fut mval s pseq ta') (qual_band_fut I obs (highest_tp s) (Ranges.Range ns (highest_tp s)))) \<Longrightarrow> fst (update_sat Temporal.Future (ranti_pseq_fn_sat_fut mval s pseq ta') (qual_band_fut I obs (lowest_tp s) (Ranges.Range ns (highest_tp s))) (qual_band_fut I obs (highest_tp s) (Ranges.Range ns (highest_tp s)))) = ranti_pseq_fn_sat_fut mval s pseq ta'"
  proof -
    assume nc: "\<not> (new_output_fut (ranti_pseq_fn_sat_fut mval s pseq ta') (qual_band_fut I obs (lowest_tp s) (Ranges.Range ns (highest_tp s))) \<or> new_output_fut (ranti_pseq_fn_sat_fut mval s pseq ta') (qual_band_fut I obs (highest_tp s) (Ranges.Range ns (highest_tp s))))"
    have np: "\<not> new_output_fut (Sat (lowest_tp s) (highest_tp s) ns (lowest_out s) (highest_out s)) (Ranges.Range a1d b1)" using nc apl' RAeq by simp
    have nc2: "\<not> new_output_fut (Sat (lowest_tp s) (highest_tp s) ns (lowest_out s) (highest_out s)) (Ranges.Range a2d b2)" using nc aph' RAeq by simp
    have "fst (update_sat Temporal.Future (Sat (lowest_tp s) (highest_tp s) ns (lowest_out s) (highest_out s)) (Ranges.Range a1d b1) (Ranges.Range a2d b2)) = Sat (lowest_tp s) (highest_tp s) ns (lowest_out s) (highest_out s)"
      by (rule update_sat_no_fire_Range_fut[OF np nc2]) (use nslo hoht a1dl b1ht a2dl b2ht qual_band_fut_le[OF apl'] qual_band_fut_le[OF aph'] in simp_all)
    thus ?thesis unfolding apl' aph' RAeq by simp
  qed
  show ?thesis using coreWf nofire ns_def by fastforce
qed

text \<open>The endpoint twin.  As in the Past, \<open>sm\<close> and \<open>mlew\<close> are declared and never
  used -- the endpoint bookkeeping never consults the absence set, only the geometry -- and they are
  kept solely so this drops into \<open>split_active_extend_eok_fut\<close> beside its partner.\<close>

lemma update_sat_seq_extend_eok_fut:
  assumes wfobs:  "wf_obs_seq obs"
      and old:    "wf_Sat Temporal.Future proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v s"
      and eok:    "sat_endpoints_ok_fut I obs s"
      and sm:     "seq s = 0 \<or> (proj v, seq s - 1) \<notin> absent (set_of ta) ooov\<alpha>"
      and inv:    "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and sub:    "set_of ta \<subseteq> set_of ta'"
      and mlew:   "mval \<le> hull_of ta"
  shows "sat_endpoints_ok_fut I obs
           (if new_output_fut (ranti_pseq_fn_sat_fut mval s pseq ta') (qual_band_fut I obs (lowest_tp s) (Ranges.Range (seq (ranti_pseq_fn_sat_fut mval s pseq ta')) (highest_tp s))) \<or> new_output_fut (ranti_pseq_fn_sat_fut mval s pseq ta') (qual_band_fut I obs (highest_tp s) (Ranges.Range (seq (ranti_pseq_fn_sat_fut mval s pseq ta')) (highest_tp s)))
            then fst (update_sat Temporal.Future (ranti_pseq_fn_sat_fut mval s pseq ta')
                  (qual_band_fut I obs (lowest_tp s) (Ranges.Range (seq (ranti_pseq_fn_sat_fut mval s pseq ta')) (highest_tp s)))
                  (qual_band_fut I obs (highest_tp s) (Ranges.Range (seq (ranti_pseq_fn_sat_fut mval s pseq ta')) (highest_tp s))))
            else (ranti_pseq_fn_sat_fut mval s pseq ta'))"
proof -
  define ns where "ns = seq (ranti_pseq_fn_sat_fut mval s pseq ta')"
  have ltRA: "lowest_tp (ranti_pseq_fn_sat_fut mval s pseq ta') = lowest_tp s"
   and htRA: "highest_tp (ranti_pseq_fn_sat_fut mval s pseq ta') = highest_tp s"
   and loRA: "lowest_out (ranti_pseq_fn_sat_fut mval s pseq ta') = lowest_out s"
   and hoRA: "highest_out (ranti_pseq_fn_sat_fut mval s pseq ta') = highest_out s"
    using ranti_pseq_fn_sat_fut_geom by (metis)+
  obtain a1 b1 a2 b2 where
        apl: "qual_band_fut I obs (lowest_tp s) (Ranges.Range (seq s) (highest_tp s)) = Range a1 b1"
    and aph: "qual_band_fut I obs (highest_tp s) (Ranges.Range (seq s) (highest_tp s)) = Range a2 b2"
    and lo_pl: "lowest_out s = a1"
    and ho_pl: "highest_out s = b2"
    using eok by (auto simp: sat_endpoints_ok_fut_def)
  have lo_eq: "lowest_out s = max a1 (seq s)"
    using qual_band_fut_bounds(1)[OF apl] lo_pl by (simp add: max.absorb1)
  have ho_eq: "highest_out s = min b2 (highest_tp s)"
    using qual_band_fut_bounds(2)[OF aph] ho_pl by (simp add: min.absorb1)
  have a2ho: "a2 \<le> highest_out s"
    using qual_band_fut_le[OF aph] ho_pl by simp
  from old have preo: "wf_Sat_pre Temporal.Future proj (absent (set_of ta) ooov\<alpha>) ooov\<beta> v s"
    by (auto simp: wf_Sat_Future_def)
  from preo have ltht: "lowest_tp s \<le> highest_tp s" and loho: "lowest_out s \<le> highest_out s"
    and seqht: "seq s \<le> highest_tp s" and lolt: "lowest_out s \<le> lowest_tp s"
    and hoht: "highest_out s \<le> highest_tp s" and seqlo: "seq s \<le> lowest_out s"
    by (auto simp: wf_Sat_pre_Future_unfold)
  have nsle: "ns \<le> seq s"
    unfolding ns_def by (rule ranti_pseq_fn_sat_fut_seq_le[OF old inv sub])
  obtain a1d where apl': "qual_band_fut I obs (lowest_tp s) (Ranges.Range ns (highest_tp s)) = Range a1d b1" and a1d: "a1d \<le> a1"
    using qual_band_fut_extend_down[OF apl nsle] by blast
  obtain a2d where aph': "qual_band_fut I obs (highest_tp s) (Ranges.Range ns (highest_tp s)) = Range a2d b2" and a2d: "a2d \<le> a2"
    using qual_band_fut_extend_down[OF aph nsle] by blast
  have a1seq: "seq s \<le> a1"
  proof -
    have "in_range a1 (qual_band_fut I obs (lowest_tp s) (Ranges.Range (seq s) (highest_tp s)))"
      by (simp add: apl in_range_def qual_band_fut_le[OF apl])
    with qual_band_fut_in_range[OF wfobs] show ?thesis by (auto simp: in_range_def)
  qed
  have loa1: "lowest_out s = a1" using lo_eq a1seq by simp
  have a1lo: "a1d \<le> lowest_out s" using a1d loa1 by simp
  have b2ho: "highest_out s \<le> b2" using ho_eq by simp
  have res_eq: "fst (update_sat Temporal.Future (ranti_pseq_fn_sat_fut mval s pseq ta')
                  (qual_band_fut I obs (lowest_tp s) (Ranges.Range ns (highest_tp s)))
                  (qual_band_fut I obs (highest_tp s) (Ranges.Range ns (highest_tp s))))
              = Sat (lowest_tp s) (highest_tp s) ns (max a1d ns) (min b2 (highest_tp s))"
    unfolding apl' aph' using a1lo b2ho
    by (simp add: update_sat_def Let_def min_def max_def ltRA htRA loRA hoRA ns_def[symmetric])
  have RAeq: "ranti_pseq_fn_sat_fut mval s pseq ta' = Sat (lowest_tp s) (highest_tp s) ns (lowest_out s) (highest_out s)"
    unfolding ns_def by (simp add: ranti_pseq_fn_sat_fut_eq)
  have nslo: "ns \<le> lowest_out s" using nsle seqlo by simp
  have a1dl: "ns \<le> a1d"
  proof -
    have "in_range a1d (qual_band_fut I obs (lowest_tp s) (Ranges.Range ns (highest_tp s)))"
      by (simp add: apl' in_range_def qual_band_fut_le[OF apl'])
    with qual_band_fut_in_range[OF wfobs] show ?thesis by (auto simp: in_range_def)
  qed
  have b1ht: "b1 \<le> highest_tp s"
  proof -
    have "in_range b1 (qual_band_fut I obs (lowest_tp s) (Ranges.Range ns (highest_tp s)))"
      by (simp add: apl' in_range_def qual_band_fut_le[OF apl'])
    with qual_band_fut_in_range[OF wfobs] show ?thesis by (auto simp: in_range_def)
  qed
  have a2dl: "ns \<le> a2d"
  proof -
    have "in_range a2d (qual_band_fut I obs (highest_tp s) (Ranges.Range ns (highest_tp s)))"
      by (simp add: aph' in_range_def qual_band_fut_le[OF aph'])
    with qual_band_fut_in_range[OF wfobs] show ?thesis by (auto simp: in_range_def)
  qed
  have b2ht: "b2 \<le> highest_tp s"
  proof -
    have "in_range b2 (qual_band_fut I obs (highest_tp s) (Ranges.Range ns (highest_tp s)))"
      by (simp add: aph' in_range_def qual_band_fut_le[OF aph'])
    with qual_band_fut_in_range[OF wfobs] show ?thesis by (auto simp: in_range_def)
  qed
  have fireEok: "sat_endpoints_ok_fut I obs (Sat (lowest_tp s) (highest_tp s) ns (max a1d ns) (min b2 (highest_tp s)))"
    unfolding sat_endpoints_ok_fut_def Sat.sel
    using apl' aph' a1dl b2ht
    by (auto simp: max.absorb1 min.absorb1 intro!: exI[of _ a1d] exI[of _ b1] exI[of _ a2d] exI[of _ b2])
  have coreEok: "sat_endpoints_ok_fut I obs (fst (update_sat Temporal.Future (ranti_pseq_fn_sat_fut mval s pseq ta') (qual_band_fut I obs (lowest_tp s) (Ranges.Range ns (highest_tp s))) (qual_band_fut I obs (highest_tp s) (Ranges.Range ns (highest_tp s)))))"
    unfolding res_eq by (rule fireEok)
  have nofire: "\<not> (new_output_fut (ranti_pseq_fn_sat_fut mval s pseq ta') (qual_band_fut I obs (lowest_tp s) (Ranges.Range ns (highest_tp s))) \<or> new_output_fut (ranti_pseq_fn_sat_fut mval s pseq ta') (qual_band_fut I obs (highest_tp s) (Ranges.Range ns (highest_tp s)))) \<Longrightarrow> fst (update_sat Temporal.Future (ranti_pseq_fn_sat_fut mval s pseq ta') (qual_band_fut I obs (lowest_tp s) (Ranges.Range ns (highest_tp s))) (qual_band_fut I obs (highest_tp s) (Ranges.Range ns (highest_tp s)))) = ranti_pseq_fn_sat_fut mval s pseq ta'"
  proof -
    assume nc: "\<not> (new_output_fut (ranti_pseq_fn_sat_fut mval s pseq ta') (qual_band_fut I obs (lowest_tp s) (Ranges.Range ns (highest_tp s))) \<or> new_output_fut (ranti_pseq_fn_sat_fut mval s pseq ta') (qual_band_fut I obs (highest_tp s) (Ranges.Range ns (highest_tp s))))"
    have np: "\<not> new_output_fut (Sat (lowest_tp s) (highest_tp s) ns (lowest_out s) (highest_out s)) (Ranges.Range a1d b1)" using nc apl' RAeq by simp
    have nc2: "\<not> new_output_fut (Sat (lowest_tp s) (highest_tp s) ns (lowest_out s) (highest_out s)) (Ranges.Range a2d b2)" using nc aph' RAeq by simp
    have "fst (update_sat Temporal.Future (Sat (lowest_tp s) (highest_tp s) ns (lowest_out s) (highest_out s)) (Ranges.Range a1d b1) (Ranges.Range a2d b2)) = Sat (lowest_tp s) (highest_tp s) ns (lowest_out s) (highest_out s)"
      by (rule update_sat_no_fire_Range_fut[OF np nc2]) (use nslo hoht a1dl b1ht a2dl b2ht qual_band_fut_le[OF apl'] qual_band_fut_le[OF aph'] in simp_all)
    thus ?thesis unfolding apl' aph' RAeq by simp
  qed
  show ?thesis using coreEok nofire ns_def by auto
qed


section \<open>The split layer, Future mode\<close>

lemma split_active_extend_wf_fut:
  assumes wfobs: "wf_obs_seq obs"
      and inv:   "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and sub:   "set_of ta \<subseteq> set_of ta'"
      and mlew:  "mval \<le> hull_of ta"
      and sats0wf: "\<forall>s0\<in>set as0. wf_Sat Temporal.Future proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v s0 \<and> sat_endpoints_ok_fut I obs s0 \<and> (seq s0 = 0 \<or> (proj v, seq s0 - 1) \<notin> absent (set_of ta) ooov\<alpha>)"
  shows "\<forall>s \<in> set (fst (split_on_opt_time_active Temporal.Future (map (\<lambda>s0. ranti_pseq_fn_sat_fut mval s0 pseq ta') as0) [] [] [] obs I))
              \<union> set (fst (snd (split_on_opt_time_active Temporal.Future (map (\<lambda>s0. ranti_pseq_fn_sat_fut mval s0 pseq ta') as0) [] [] [] obs I))).
         wf_Sat Temporal.Future proj I obs (absent (set_of ta') ooov\<alpha>) ooov\<beta> v s"
proof
  fix s
  assume "s \<in> set (fst (split_on_opt_time_active Temporal.Future (map (\<lambda>s0. ranti_pseq_fn_sat_fut mval s0 pseq ta') as0) [] [] [] obs I))
              \<union> set (fst (snd (split_on_opt_time_active Temporal.Future (map (\<lambda>s0. ranti_pseq_fn_sat_fut mval s0 pseq ta') as0) [] [] [] obs I)))"
  hence "s \<in> (\<lambda>e. if new_output_fut e (qual_band_fut I obs (lowest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                      \<or> new_output_fut e (qual_band_fut I obs (highest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                  then fst (update_sat Temporal.Future e (qual_band_fut I obs (lowest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                                                      (qual_band_fut I obs (highest_tp e) (Ranges.Range (seq e) (highest_tp e))))
                  else e) ` set (map (\<lambda>s0. ranti_pseq_fn_sat_fut mval s0 pseq ta') as0)"
    using split_active_set_fut[of "map (\<lambda>s0. ranti_pseq_fn_sat_fut mval s0 pseq ta') as0" "[]" "[]" "[]" obs I] by auto
  then obtain e where ein: "e \<in> set (map (\<lambda>s0. ranti_pseq_fn_sat_fut mval s0 pseq ta') as0)"
    and seqe: "s = (if new_output_fut e (qual_band_fut I obs (lowest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                        \<or> new_output_fut e (qual_band_fut I obs (highest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                    then fst (update_sat Temporal.Future e (qual_band_fut I obs (lowest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                                                        (qual_band_fut I obs (highest_tp e) (Ranges.Range (seq e) (highest_tp e))))
                    else e)" by blast
  from ein obtain s0 where s0in: "s0 \<in> set as0" and es0: "e = ranti_pseq_fn_sat_fut mval s0 pseq ta'" by auto
  have sw: "wf_Sat Temporal.Future proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v s0"
   and se: "sat_endpoints_ok_fut I obs s0"
   and sm0: "seq s0 = 0 \<or> (proj v, seq s0 - 1) \<notin> absent (set_of ta) ooov\<alpha>" using sats0wf s0in by auto
  have geomlo: "lowest_tp (ranti_pseq_fn_sat_fut mval s0 pseq ta') = lowest_tp s0"
   and geomhi: "highest_tp (ranti_pseq_fn_sat_fut mval s0 pseq ta') = highest_tp s0"
    using ranti_pseq_fn_sat_fut_geom by (metis)+
  show "wf_Sat Temporal.Future proj I obs (absent (set_of ta') ooov\<alpha>) ooov\<beta> v s"
    unfolding seqe es0 geomlo geomhi
    by (rule update_sat_seq_extend_wf_fut[OF wfobs sw se sm0 inv sub mlew])
qed

lemma split_active_extend_eok_fut:
  assumes wfobs: "wf_obs_seq obs"
      and inv:   "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and sub:   "set_of ta \<subseteq> set_of ta'"
      and mlew:  "mval \<le> hull_of ta"
      and sats0wf: "\<forall>s0\<in>set as0. wf_Sat Temporal.Future proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v s0 \<and> sat_endpoints_ok_fut I obs s0 \<and> (seq s0 = 0 \<or> (proj v, seq s0 - 1) \<notin> absent (set_of ta) ooov\<alpha>)"
  shows "\<forall>s \<in> set (fst (split_on_opt_time_active Temporal.Future (map (\<lambda>s0. ranti_pseq_fn_sat_fut mval s0 pseq ta') as0) [] [] [] obs I))
              \<union> set (fst (snd (split_on_opt_time_active Temporal.Future (map (\<lambda>s0. ranti_pseq_fn_sat_fut mval s0 pseq ta') as0) [] [] [] obs I))).
         sat_endpoints_ok_fut I obs s"
proof
  fix s
  assume "s \<in> set (fst (split_on_opt_time_active Temporal.Future (map (\<lambda>s0. ranti_pseq_fn_sat_fut mval s0 pseq ta') as0) [] [] [] obs I))
              \<union> set (fst (snd (split_on_opt_time_active Temporal.Future (map (\<lambda>s0. ranti_pseq_fn_sat_fut mval s0 pseq ta') as0) [] [] [] obs I)))"
  hence "s \<in> (\<lambda>e. if new_output_fut e (qual_band_fut I obs (lowest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                      \<or> new_output_fut e (qual_band_fut I obs (highest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                  then fst (update_sat Temporal.Future e (qual_band_fut I obs (lowest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                                                      (qual_band_fut I obs (highest_tp e) (Ranges.Range (seq e) (highest_tp e))))
                  else e) ` set (map (\<lambda>s0. ranti_pseq_fn_sat_fut mval s0 pseq ta') as0)"
    using split_active_set_fut[of "map (\<lambda>s0. ranti_pseq_fn_sat_fut mval s0 pseq ta') as0" "[]" "[]" "[]" obs I] by auto
  then obtain e where ein: "e \<in> set (map (\<lambda>s0. ranti_pseq_fn_sat_fut mval s0 pseq ta') as0)"
    and seqe: "s = (if new_output_fut e (qual_band_fut I obs (lowest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                        \<or> new_output_fut e (qual_band_fut I obs (highest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                    then fst (update_sat Temporal.Future e (qual_band_fut I obs (lowest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                                                        (qual_band_fut I obs (highest_tp e) (Ranges.Range (seq e) (highest_tp e))))
                    else e)" by blast
  from ein obtain s0 where s0in: "s0 \<in> set as0" and es0: "e = ranti_pseq_fn_sat_fut mval s0 pseq ta'" by auto
  have sw: "wf_Sat Temporal.Future proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v s0"
   and se: "sat_endpoints_ok_fut I obs s0"
   and sm0: "seq s0 = 0 \<or> (proj v, seq s0 - 1) \<notin> absent (set_of ta) ooov\<alpha>" using sats0wf s0in by auto
  have geomlo: "lowest_tp (ranti_pseq_fn_sat_fut mval s0 pseq ta') = lowest_tp s0"
   and geomhi: "highest_tp (ranti_pseq_fn_sat_fut mval s0 pseq ta') = highest_tp s0"
    using ranti_pseq_fn_sat_fut_geom by (metis)+
  show "sat_endpoints_ok_fut I obs s"
    unfolding seqe es0 geomlo geomhi
    by (rule update_sat_seq_extend_eok_fut[OF wfobs sw se sm0 inv sub mlew])
qed


section \<open>The \<open>sub\<close>-free and \<open>mlew\<close>-free plumbing of the parked half\<close>

text \<open>\<^bold>\<open>The parked half takes neither hypothesis, and that is a real difference from its
  ancestor rather than an omission.\<close>  The prefix \<open>update_time_parked_ready_extend_fut\<close>
  consumes \<open>manchor : m \<le> beta_tp sv\<close>, read out of \<open>wf_Sats Temporal.Future\<close>, in
  order to reach \<open>neg_beta_run_absent_reachaware_fut\<close>: on the prefix wire the break list is
  the GC'd one, so the run below the anchor is only sound above the collection floor.  On the range
  wire the run is read off \<open>rget_anti_sequence_fut_no_break\<close> outright and the floor never
  enters, which is what \<open>ranti_pseq_fn_seq_fut_extend_run\<close> records by taking only
  \<open>inv\<close>.  So \<open>manchor\<close> is dropped here, not carried and ignored.\<close>

lemma update_time_parked_ready_extend_fut:
  assumes wf:      "wf_Sats Temporal.Future m proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v sats"
      and inv:     "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and inv_i':  "set pseq_i' = {k. (proj v, k) \<in> absent (set_of ta') ooov\<alpha>}"
      and dist_i': "distinct pseq_i'"
  shows "\<forall>sv\<in>set (parked sats). (v, beta_tp sv) \<in> ooov\<beta>
           \<and> sequence (ranti_pseq_fn_seq_fut sv pseq ta')
               = low (get_pseq Temporal.Future (beta_tp sv) pseq_i')"
proof
  fix sv assume svin: "sv \<in> set (parked sats)"
  have b: "(v, beta_tp sv) \<in> ooov\<beta>" using wf svin by (simp add: wf_Sats_Future_def)
  have run_i: "\<forall>k\<in>{sequence (ranti_pseq_fn_seq_fut sv pseq ta') ..< beta_tp sv}.
                 (proj v, k) \<in> absent (set_of ta') ooov\<alpha>"
    by (rule ranti_pseq_fn_seq_fut_extend_run
               [where proj = proj and v = v and sv = sv and ta' = ta' and pseq = pseq, OF inv])
  have tpS: "sequence (ranti_pseq_fn_seq_fut sv pseq ta') \<le> beta_tp sv"
    by (rule ranti_pseq_fn_seq_fut_bm)
  have mx: "sequence (ranti_pseq_fn_seq_fut sv pseq ta') = 0
          \<or> (proj v, sequence (ranti_pseq_fn_seq_fut sv pseq ta') - 1)
              \<notin> absent (set_of ta') ooov\<alpha>"
    by (rule ranti_pseq_fn_seq_fut_extend_maximal
               [where proj = proj and v = v and sv = sv and ta' = ta' and pseq = pseq, OF inv])
  have run': "\<forall>k. sequence (ranti_pseq_fn_seq_fut sv pseq ta') \<le> k \<and> k < beta_tp sv
                \<longrightarrow> (proj v, k) \<in> absent (set_of ta') ooov\<alpha>"
    using run_i by auto
  have lower: "low (get_pseq Temporal.Future (beta_tp sv) pseq_i')
             \<le> sequence (ranti_pseq_fn_seq_fut sv pseq ta')"
    by (rule get_pseq_run_complete_fut[where proj = proj and v = v, OF inv_i' dist_i' run'])
  have upper: "sequence (ranti_pseq_fn_seq_fut sv pseq ta')
             \<le> low (get_pseq Temporal.Future (beta_tp sv) pseq_i')"
  proof (rule ccontr)
    assume neg: "\<not> sequence (ranti_pseq_fn_seq_fut sv pseq ta')
                  \<le> low (get_pseq Temporal.Future (beta_tp sv) pseq_i')"
    have ge: "low (get_pseq Temporal.Future (beta_tp sv) pseq_i')
            \<le> sequence (ranti_pseq_fn_seq_fut sv pseq ta') - 1" using neg by linarith
    have lt: "sequence (ranti_pseq_fn_seq_fut sv pseq ta') - 1 < beta_tp sv" using tpS neg by linarith
    from get_pseq_run_alpha_fut[where proj = proj and v = v, OF inv_i' lt ge]
    have "(proj v, sequence (ranti_pseq_fn_seq_fut sv pseq ta') - 1)
            \<in> absent (set_of ta') ooov\<alpha>" .
    thus False using mx neg by auto
  qed
  show "(v, beta_tp sv) \<in> ooov\<beta>
      \<and> sequence (ranti_pseq_fn_seq_fut sv pseq ta')
          = low (get_pseq Temporal.Future (beta_tp sv) pseq_i')"
    using b lower upper by simp
qed

lemma update_time_sats_parked_wf_fut_extend:
  assumes wf:  "wf_Sats Temporal.Future m proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v sats"
      and inv: "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
  shows "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) (fst (split_on_opt_time_passive Temporal.Future (map (\<lambda>sv. ranti_pseq_fn_seq_fut sv pseq ta') (parked sats)) [] [] [] obs I))
       \<and> (\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Future (map (\<lambda>sv. ranti_pseq_fn_seq_fut sv pseq ta') (parked sats)) [] [] [] obs I)). \<forall>k\<in>{sequence s ..< beta_tp s}. (proj v, k) \<in> absent (set_of ta') ooov\<alpha>)
       \<and> (\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Future (map (\<lambda>sv. ranti_pseq_fn_seq_fut sv pseq ta') (parked sats)) [] [] [] obs I)). (v, beta_tp s) \<in> ooov\<beta>)"
proof -
  have pC3: "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) (parked sats)"
    using wf by (simp add: wf_Sats_Future_def)
  have pC8: "\<forall>s\<in>set (parked sats). (v, beta_tp s) \<in> ooov\<beta>"
    using wf by (simp add: wf_Sats_Future_def)
  have psort: "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) (map (\<lambda>sv. ranti_pseq_fn_seq_fut sv pseq ta') (parked sats))"
    using pC3 by (simp add: sorted_wrt_map ranti_pseq_fn_seq_fut_geom)
  have pready: "\<forall>s\<in>set (map (\<lambda>sv. ranti_pseq_fn_seq_fut sv pseq ta') (parked sats)). sequence s \<le> beta_tp s \<and> (\<forall>k\<in>{sequence s ..< beta_tp s}. (proj v, k) \<in> absent (set_of ta') ooov\<alpha>)"
  proof
    fix s assume "s \<in> set (map (\<lambda>sv. ranti_pseq_fn_seq_fut sv pseq ta') (parked sats))"
    then obtain sv where sv: "sv \<in> set (parked sats)" and es: "s = ranti_pseq_fn_seq_fut sv pseq ta'" by auto
    have bts: "beta_tp s = beta_tp sv" using es by (simp add: ranti_pseq_fn_seq_fut_geom)
    have floor: "sequence s \<le> beta_tp sv" unfolding es by (rule ranti_pseq_fn_seq_fut_bm)
    have run: "\<forall>k\<in>{sequence s ..< beta_tp sv}. (proj v, k) \<in> absent (set_of ta') ooov\<alpha>"
      unfolding es
      by (rule ranti_pseq_fn_seq_fut_extend_run
                 [where proj = proj and v = v and sv = sv and ta' = ta' and pseq = pseq, OF inv])
    show "sequence s \<le> beta_tp s \<and> (\<forall>k\<in>{sequence s ..< beta_tp s}. (proj v, k) \<in> absent (set_of ta') ooov\<alpha>)"
      using floor run bts by simp
  qed
  have pbeta: "\<forall>s\<in>set (map (\<lambda>sv. ranti_pseq_fn_seq_fut sv pseq ta') (parked sats)). (v, beta_tp s) \<in> ooov\<beta>"
  proof
    fix s assume "s \<in> set (map (\<lambda>sv. ranti_pseq_fn_seq_fut sv pseq ta') (parked sats))"
    then obtain sv where sv: "sv \<in> set (parked sats)" and es: "s = ranti_pseq_fn_seq_fut sv pseq ta'" by auto
    show "(v, beta_tp s) \<in> ooov\<beta>" using pC8 sv es by (simp add: ranti_pseq_fn_seq_fut_geom)
  qed
  show ?thesis by (rule update_time_parked_wf_pre_fut[where proj = proj and v = v, OF psort pready pbeta])
qed


section \<open>The active half: kept, updated, and the coverage obligation\<close>

lemma update_time_sats_kept_wf_fut_extend:
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats Temporal.Future m proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v sats"
      and amax:  "active_seq_maximal_fut proj (absent (set_of ta) ooov\<alpha>) v sats"
      and inv:   "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and sub:   "set_of ta \<subseteq> set_of ta'"
      and mlew:  "mval \<le> hull_of ta"
  shows "(\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Future (map (\<lambda>s0. ranti_pseq_fn_sat_fut mval s0 pseq ta') (active sats)) [] [] [] obs I)). wf_Sat Temporal.Future proj I obs (absent (set_of ta') ooov\<alpha>) ooov\<beta> v s)
       \<and> sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (fst (split_on_opt_time_active Temporal.Future (map (\<lambda>s0. ranti_pseq_fn_sat_fut mval s0 pseq ta') (active sats)) [] [] [] obs I))
       \<and> \<not> overlap (fst (split_on_opt_time_active Temporal.Future (map (\<lambda>s0. ranti_pseq_fn_sat_fut mval s0 pseq ta') (active sats)) [] [] [] obs I)) Temporal.Future
       \<and> (\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Future (map (\<lambda>s0. ranti_pseq_fn_sat_fut mval s0 pseq ta') (active sats)) [] [] [] obs I)). sat_endpoints_ok_fut I obs s)"
proof -
  have aC1: "\<forall>s\<in>set (active sats). wf_Sat Temporal.Future proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v s"
    using wf by (simp add: wf_Sats_Future_def)
  have aC2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (active sats)"
    using wf by (simp add: wf_Sats_Future_def)
  have aC4: "\<not> overlap (active sats) Temporal.Future" using wf by (simp add: wf_Sats_Future_def)
  have aC6: "\<forall>s\<in>set (active sats). sat_endpoints_ok_fut I obs s"
    using wf by (simp add: wf_Sats_Future_def)
  have aSM: "\<forall>s\<in>set (active sats). seq s = 0 \<or> (proj v, seq s - 1) \<notin> absent (set_of ta) ooov\<alpha>"
    using amax by (simp add: active_seq_maximal_fut_def)
  have sats0wf: "\<forall>s0\<in>set (active sats). wf_Sat Temporal.Future proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v s0 \<and> sat_endpoints_ok_fut I obs s0 \<and> (seq s0 = 0 \<or> (proj v, seq s0 - 1) \<notin> absent (set_of ta) ooov\<alpha>)"
    using aC1 aC6 aSM by blast
  have kept_wf: "\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Future (map (\<lambda>s0. ranti_pseq_fn_sat_fut mval s0 pseq ta') (active sats)) [] [] [] obs I)). wf_Sat Temporal.Future proj I obs (absent (set_of ta') ooov\<alpha>) ooov\<beta> v s"
    using split_active_extend_wf_fut[OF wfobs inv sub mlew sats0wf] by blast
  have kept_eok: "\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Future (map (\<lambda>s0. ranti_pseq_fn_sat_fut mval s0 pseq ta') (active sats)) [] [] [] obs I)). sat_endpoints_ok_fut I obs s"
    using split_active_extend_eok_fut[OF wfobs inv sub mlew sats0wf] by blast
  have keq: "fst (split_on_opt_time_active Temporal.Future (map (\<lambda>s0. ranti_pseq_fn_sat_fut mval s0 pseq ta') (active sats)) [] [] [] obs I)
             = filter (\<lambda>e. \<not> (new_output_fut e (qual_band_fut I obs (lowest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                              \<or> new_output_fut e (qual_band_fut I obs (highest_tp e) (Ranges.Range (seq e) (highest_tp e))))) (map (\<lambda>s0. ranti_pseq_fn_sat_fut mval s0 pseq ta') (active sats))"
    by (simp add: split_active_filter_fut)
  have aC2map: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (map (\<lambda>s0. ranti_pseq_fn_sat_fut mval s0 pseq ta') (active sats))"
    using aC2 by (simp add: sorted_wrt_map ranti_pseq_fn_sat_fut_geom)
  have kept_sorted: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (fst (split_on_opt_time_active Temporal.Future (map (\<lambda>s0. ranti_pseq_fn_sat_fut mval s0 pseq ta') (active sats)) [] [] [] obs I))"
    unfolding keq by (rule sorted_wrt_filter_keep[OF aC2map])
  have ga0: "sorted_wrt (\<lambda>a b. highest_out a + 1 < lowest_out b) (active sats)"
    by (rule out_gap_srt_fut[OF aC1 aC2 aC4 wfobs])
  have gamap: "sorted_wrt (\<lambda>a b. highest_out a + 1 < lowest_out b) (map (\<lambda>s0. ranti_pseq_fn_sat_fut mval s0 pseq ta') (active sats))"
    using ga0 by (simp add: sorted_wrt_map ranti_pseq_fn_sat_fut_geom)
  have gf: "sorted_wrt (\<lambda>a b. highest_out a + 1 < lowest_out b) (fst (split_on_opt_time_active Temporal.Future (map (\<lambda>s0. ranti_pseq_fn_sat_fut mval s0 pseq ta') (active sats)) [] [] [] obs I))"
    unfolding keq by (rule sorted_wrt_filter_keep[OF gamap])
  have kept_nov: "\<not> overlap (fst (split_on_opt_time_active Temporal.Future (map (\<lambda>s0. ranti_pseq_fn_sat_fut mval s0 pseq ta') (active sats)) [] [] [] obs I)) Temporal.Future"
    by (rule out_gap_imp_no_overlap_fut[OF kept_wf gf])
  show ?thesis using kept_wf kept_sorted kept_nov kept_eok by blast
qed

lemma update_time_sats_updates_wf_fut_extend:
  assumes wfobs:   "wf_obs_seq obs"
      and wf:      "wf_Sats Temporal.Future m proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v sats"
      and amax:    "active_seq_maximal_fut proj (absent (set_of ta) ooov\<alpha>) v sats"
      and inv:     "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and sub:     "set_of ta \<subseteq> set_of ta'"
      and mlew:    "mval \<le> hull_of ta"
      and inv_i':  "set pseq_i' = {k. (proj v, k) \<in> absent (set_of ta') ooov\<alpha>}"
      and dist_i': "distinct pseq_i'"
  shows "\<forall>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Future (map (\<lambda>sv. ranti_pseq_fn_seq_fut sv pseq ta') (parked sats)) [] [] [] obs I))
               @ fst (snd (split_on_opt_time_active Temporal.Future (map (\<lambda>s0. ranti_pseq_fn_sat_fut mval s0 pseq ta') (active sats)) [] [] [] obs I))).
           wf_Sat Temporal.Future proj I obs (absent (set_of ta') ooov\<alpha>) ooov\<beta> v s \<and> sat_endpoints_ok_fut I obs s"
proof -
  have aC1: "\<forall>s\<in>set (active sats). wf_Sat Temporal.Future proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v s"
    using wf by (simp add: wf_Sats_Future_def)
  have aC6: "\<forall>s\<in>set (active sats). sat_endpoints_ok_fut I obs s"
    using wf by (simp add: wf_Sats_Future_def)
  have aSM: "\<forall>s\<in>set (active sats). seq s = 0 \<or> (proj v, seq s - 1) \<notin> absent (set_of ta) ooov\<alpha>"
    using amax by (simp add: active_seq_maximal_fut_def)
  have sats0wf: "\<forall>s0\<in>set (active sats). wf_Sat Temporal.Future proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v s0 \<and> sat_endpoints_ok_fut I obs s0 \<and> (seq s0 = 0 \<or> (proj v, seq s0 - 1) \<notin> absent (set_of ta) ooov\<alpha>)"
    using aC1 aC6 aSM by blast
  have updated_wf: "\<forall>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Future (map (\<lambda>s0. ranti_pseq_fn_sat_fut mval s0 pseq ta') (active sats)) [] [] [] obs I))). wf_Sat Temporal.Future proj I obs (absent (set_of ta') ooov\<alpha>) ooov\<beta> v s"
    using split_active_extend_wf_fut[OF wfobs inv sub mlew sats0wf] by blast
  have updated_eok: "\<forall>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Future (map (\<lambda>s0. ranti_pseq_fn_sat_fut mval s0 pseq ta') (active sats)) [] [] [] obs I))). sat_endpoints_ok_fut I obs s"
    using split_active_extend_eok_fut[OF wfobs inv sub mlew sats0wf] by blast
  have ready_ext: "\<forall>sv\<in>set (parked sats). (v, beta_tp sv) \<in> ooov\<beta> \<and> sequence (ranti_pseq_fn_seq_fut sv pseq ta') = low (get_pseq Temporal.Future (beta_tp sv) pseq_i')"
    by (rule update_time_parked_ready_extend_fut[OF wf inv inv_i' dist_i'])
  have ready_map: "\<forall>s\<in>set (map (\<lambda>sv. ranti_pseq_fn_seq_fut sv pseq ta') (parked sats)). (v, beta_tp s) \<in> ooov\<beta> \<and> sequence s = low (get_pseq Temporal.Future (beta_tp s) pseq_i')"
  proof
    fix s assume "s \<in> set (map (\<lambda>sv. ranti_pseq_fn_seq_fut sv pseq ta') (parked sats))"
    then obtain sv where sv: "sv \<in> set (parked sats)" and es: "s = ranti_pseq_fn_seq_fut sv pseq ta'" by auto
    show "(v, beta_tp s) \<in> ooov\<beta> \<and> sequence s = low (get_pseq Temporal.Future (beta_tp s) pseq_i')"
      using ready_ext sv es by (simp add: ranti_pseq_fn_seq_fut_geom)
  qed
  have unparked_wf: "\<forall>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Future (map (\<lambda>sv. ranti_pseq_fn_seq_fut sv pseq ta') (parked sats)) [] [] [] obs I))). wf_Sat Temporal.Future proj I obs (absent (set_of ta') ooov\<alpha>) ooov\<beta> v s"
    by (rule split_passive_new_wf_fut[where proj = proj and v = v, OF wfobs inv_i' dist_i' ready_map]) simp
  have unparked_eok: "\<forall>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Future (map (\<lambda>sv. ranti_pseq_fn_seq_fut sv pseq ta') (parked sats)) [] [] [] obs I))). sat_endpoints_ok_fut I obs s"
    by (rule split_passive_new_eok_fut) simp
  show ?thesis using updated_wf updated_eok unparked_wf unparked_eok by auto
qed

text \<open>The coverage obligation.  As in the Past, the frontier hypothesis is not needed at all: the
  trivial triple \<open>(v, j, j)\<close> has an empty window, so it lies in \<^const>\<open>SEQ_fut\<close> at
  ANY absence set and the stored coverage is read off the OLD invariant.  Neither \<open>sub\<close> nor
  \<open>mlew\<close> appears.\<close>

lemma update_time_union_cover_fut_extend:
  assumes wfobs:   "wf_obs_seq obs"
      and wf:      "wf_Sats Temporal.Future m proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v sats"
      and inv:     "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and inv_i':  "set pseq_i' = {k. (proj v, k) \<in> absent (set_of ta') ooov\<alpha>}"
      and dist_i': "distinct pseq_i'"
  shows "\<forall>j q. (v, q, j) \<in> SEQ_fut proj (absent (set_of ta') ooov\<alpha>) {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j} \<longrightarrow> tp_qualifies I obs q j \<longrightarrow>
           (\<exists>e \<in> set (fst (split_on_opt_time_active Temporal.Future (map (\<lambda>s0. ranti_pseq_fn_sat_fut mval s0 pseq ta') (active sats)) [] [] [] obs I))
                 \<union> set (fst (snd (split_on_opt_time_passive Temporal.Future (map (\<lambda>sv. ranti_pseq_fn_seq_fut sv pseq ta') (parked sats)) [] [] [] obs I)))
                 \<union> set (fst (snd (split_on_opt_time_active Temporal.Future (map (\<lambda>s0. ranti_pseq_fn_sat_fut mval s0 pseq ta') (active sats)) [] [] [] obs I))).
                lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
proof (intro allI impI)
  fix j q assume seq: "(v, q, j) \<in> SEQ_fut proj (absent (set_of ta') ooov\<alpha>) {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j}"
    and ir: "tp_qualifies I obs q j"
  let ?kept = "fst (split_on_opt_time_active Temporal.Future (map (\<lambda>s0. ranti_pseq_fn_sat_fut mval s0 pseq ta') (active sats)) [] [] [] obs I)"
  let ?updated = "fst (snd (split_on_opt_time_active Temporal.Future (map (\<lambda>s0. ranti_pseq_fn_sat_fut mval s0 pseq ta') (active sats)) [] [] [] obs I))"
  let ?unparked = "fst (snd (split_on_opt_time_passive Temporal.Future (map (\<lambda>sv. ranti_pseq_fn_seq_fut sv pseq ta') (parked sats)) [] [] [] obs I))"
  have actj: "active_beta_fut proj (absent (set_of ta') ooov\<alpha>) {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j} I obs v j"
    using seq ir by (auto simp: active_beta_fut_def)
  have bj: "(v, j) \<in> {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j}" using seq by (auto simp: SEQ_fut_def)
  have triv: "(v, j, j) \<in> SEQ_fut proj (absent (set_of ta) ooov\<alpha>) {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j}"
    using bj by (auto simp: SEQ_fut_def)
  from wf[unfolded wf_Sats_Future_def] have C5: "\<forall>i' j'. (v, i', j') \<in> SEQ_fut proj (absent (set_of ta) ooov\<alpha>) {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j} \<longrightarrow>
      (if \<exists>i''. (v, i'', j') \<in> SEQ_fut proj (absent (set_of ta) ooov\<alpha>) {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j} \<and> tp_qualifies I obs i'' j'
       then \<exists>s\<in>set (active sats). j' \<in> {lowest_tp s..highest_tp s}
       else \<exists>s\<in>set (parked sats). beta_tp s = j')" by blast
  show "\<exists>e \<in> set ?kept \<union> set ?unparked \<union> set ?updated. lowest_tp e \<le> j \<and> j \<le> highest_tp e"
  proof (cases "\<exists>i''. (v, i'', j) \<in> SEQ_fut proj (absent (set_of ta) ooov\<alpha>) {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j} \<and> tp_qualifies I obs i'' j")
    case True
    have "\<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}" using C5[rule_format, OF triv] True by simp
    then obtain s where s: "s \<in> set (active sats)" and js: "j \<in> {lowest_tp s..highest_tp s}" by blast
    let ?img = "(\<lambda>e. if new_output_fut e (qual_band_fut I obs (lowest_tp e) (Ranges.Range (seq e) (highest_tp e))) \<or> new_output_fut e (qual_band_fut I obs (highest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                     then fst (update_sat Temporal.Future e (qual_band_fut I obs (lowest_tp e) (Ranges.Range (seq e) (highest_tp e))) (qual_band_fut I obs (highest_tp e) (Ranges.Range (seq e) (highest_tp e)))) else e)"
    have imgin: "?img (ranti_pseq_fn_sat_fut mval s pseq ta') \<in> set ?kept \<union> set ?updated"
      using s split_active_set_fut[of "map (\<lambda>s0. ranti_pseq_fn_sat_fut mval s0 pseq ta') (active sats)" "[]" "[]" "[]" obs I] by auto
    have imgreg: "lowest_tp (?img (ranti_pseq_fn_sat_fut mval s pseq ta')) = lowest_tp s \<and> highest_tp (?img (ranti_pseq_fn_sat_fut mval s pseq ta')) = highest_tp s"
      by (auto simp: update_sat_geom ranti_pseq_fn_sat_fut_geom)
    show ?thesis
    proof (rule bexI[where x = "?img (ranti_pseq_fn_sat_fut mval s pseq ta')"])
      show "lowest_tp (?img (ranti_pseq_fn_sat_fut mval s pseq ta')) \<le> j \<and> j \<le> highest_tp (?img (ranti_pseq_fn_sat_fut mval s pseq ta'))" using imgreg js by simp
      show "?img (ranti_pseq_fn_sat_fut mval s pseq ta') \<in> set ?kept \<union> set ?unparked \<union> set ?updated" using imgin by blast
    qed
  next
    case False
    have "\<exists>s\<in>set (parked sats). beta_tp s = j" using C5[rule_format, OF triv] False by simp
    then obtain s0 where s0: "s0 \<in> set (parked sats)" and bt: "beta_tp s0 = j" by blast
    have rdy: "(v, beta_tp s0) \<in> ooov\<beta> \<and> sequence (ranti_pseq_fn_seq_fut s0 pseq ta') = low (get_pseq Temporal.Future (beta_tp s0) pseq_i')"
      using update_time_parked_ready_extend_fut[OF wf inv inv_i' dist_i'] s0 by blast
    have seqr: "sequence (ranti_pseq_fn_seq_fut s0 pseq ta') = low (get_pseq Temporal.Future (beta_tp (ranti_pseq_fn_seq_fut s0 pseq ta')) pseq_i')"
      using rdy by (simp add: ranti_pseq_fn_seq_fut_geom)
    have actj': "active_beta_fut proj (absent (set_of ta') ooov\<alpha>) {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j} I obs v (beta_tp (ranti_pseq_fn_seq_fut s0 pseq ta'))"
      using actj bt by (simp add: ranti_pseq_fn_seq_fut_geom)
    from active_beta_imp_fires_fut[where proj = proj and v = v, OF inv_i' dist_i' seqr actj' wfobs] obtain sat_val ov
      where fires: "compute_sat Temporal.Future (beta_tp (ranti_pseq_fn_seq_fut s0 pseq ta')) I obs [sequence (ranti_pseq_fn_seq_fut s0 pseq ta') ..< Suc (beta_tp (ranti_pseq_fn_seq_fut s0 pseq ta'))] = (Inr sat_val, ov)" by blast
    have s_in: "(ranti_pseq_fn_seq_fut s0 pseq ta') \<in> set (map (\<lambda>sv. ranti_pseq_fn_seq_fut sv pseq ta') (parked sats))" using s0 by auto
    have covin: "sat_val \<in> set ?unparked" by (rule split_passive_new_covers_fut[OF s_in fires])
    have satreg: "lowest_tp sat_val = j \<and> highest_tp sat_val = j"
      using compute_sat_Inr_shape_fut[OF fires] bt by (simp add: ranti_pseq_fn_seq_fut_geom)
    show ?thesis using covin satreg by auto
  qed
qed


section \<open>The assembly, and the end of the Future \<open>_extend\<close> chain\<close>

text \<open>Every conjunct of \<open>wf_Sats Temporal.Future\<close> at the WIDENED set, for the whole
  recomputed state.  Exactly two of the prefix's frontier uses live here rather than in the leaves,
  and both are pure monotonicity: \<open>noi\<close> lifts an old \<^const>\<open>SEQ_fut\<close> triple to the new
  absence set, and \<open>act_live_i\<close> lifts the highest-out run.  Both become
  \<open>absent_mono_D\<close>.\<close>

lemma wf_Sats_update_sats_time_fut_live_extend:
  assumes wfobs:   "wf_obs_seq obs"
      and wf:      "wf_Sats Temporal.Future m proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v sats"
      and amax:    "active_seq_maximal_fut proj (absent (set_of ta) ooov\<alpha>) v sats"
      and inv:     "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and sub:     "set_of ta \<subseteq> set_of ta'"
      and mlew:    "mval \<le> hull_of ta"
      and inv_i':  "set pseq_i' = {k. (proj v, k) \<in> absent (set_of ta') ooov\<alpha>}"
      and dist_i': "distinct pseq_i'"
  shows "wf_Sats Temporal.Future m proj I obs (absent (set_of ta') ooov\<alpha>) ooov\<beta> v
           (fst (update_sats_time Temporal.Future (Sats (map (\<lambda>s0. ranti_pseq_fn_sat_fut mval s0 pseq ta') (active sats)) (map (\<lambda>sv. ranti_pseq_fn_seq_fut sv pseq ta') (parked sats))) obs I))"
proof -
  let ?mA = "map (\<lambda>s0. ranti_pseq_fn_sat_fut mval s0 pseq ta') (active sats)"
  let ?mP = "map (\<lambda>sv. ranti_pseq_fn_seq_fut sv pseq ta') (parked sats)"
  let ?kept = "fst (split_on_opt_time_active Temporal.Future ?mA [] [] [] obs I)"
  let ?updated = "fst (snd (split_on_opt_time_active Temporal.Future ?mA [] [] [] obs I))"
  let ?unparked = "fst (snd (split_on_opt_time_passive Temporal.Future ?mP [] [] [] obs I))"
  let ?stillparked = "fst (split_on_opt_time_passive Temporal.Future ?mP [] [] [] obs I)"
  let ?new_active = "fst (apply_updates_list Temporal.Future ?kept (?unparked @ ?updated) [])"
  have result_eq: "fst (update_sats_time Temporal.Future (Sats ?mA ?mP) obs I) = Sats ?new_active ?stillparked"
    by (simp add: update_sats_time_def Let_def split: prod.split)
  have nae: "?new_active = foldl (\<lambda>A x. fst (insert_into_active_inner Temporal.Future A x False)) ?kept (?unparked @ ?updated)"
    by (rule apply_updates_list_fst)
  have monoA: "absent (set_of ta) ooov\<alpha> \<subseteq> absent (set_of ta') ooov\<alpha>"
    by (rule absent_mono_D[OF sub])
  have p3: "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) ?stillparked"
    and p7: "\<forall>s\<in>set ?stillparked. \<forall>k\<in>{sequence s ..< beta_tp s}. (proj v, k) \<in> absent (set_of ta') ooov\<alpha>"
    and p8: "\<forall>s\<in>set ?stillparked. (v, beta_tp s) \<in> ooov\<beta>"
    using update_time_sats_parked_wf_fut_extend[OF wf inv] by blast+
  have kc1: "\<forall>s\<in>set ?kept. wf_Sat Temporal.Future proj I obs (absent (set_of ta') ooov\<alpha>) ooov\<beta> v s"
    and kc2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) ?kept"
    and kc4: "\<not> overlap ?kept Temporal.Future"
    and kc6: "\<forall>s\<in>set ?kept. sat_endpoints_ok_fut I obs s"
    using update_time_sats_kept_wf_fut_extend[OF wfobs wf amax inv sub mlew] by blast+
  have uwf: "\<forall>s\<in>set (?unparked @ ?updated). wf_Sat Temporal.Future proj I obs (absent (set_of ta') ooov\<alpha>) ooov\<beta> v s \<and> sat_endpoints_ok_fut I obs s"
    using update_time_sats_updates_wf_fut_extend[OF wfobs wf amax inv sub mlew inv_i' dist_i'] by blast
  have src_sorted: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) ?mA"
    using wf by (simp add: wf_Sats_Future_def sorted_wrt_map ranti_pseq_fn_sat_fut_geom)
  have ku_reg: "\<forall>s\<in>set ?kept \<union> set ?updated. \<exists>a\<in>set ?mA. lowest_tp s = lowest_tp a \<and> highest_tp s = highest_tp a"
  proof
    fix s assume "s \<in> set ?kept \<union> set ?updated"
    hence "s \<in> (\<lambda>e. if new_output_fut e (qual_band_fut I obs (lowest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                      \<or> new_output_fut e (qual_band_fut I obs (highest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                  then fst (update_sat Temporal.Future e (qual_band_fut I obs (lowest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                                                      (qual_band_fut I obs (highest_tp e) (Ranges.Range (seq e) (highest_tp e))))
                  else e) ` set ?mA"
      using split_active_set_fut[of ?mA "[]" "[]" "[]" obs I] by auto
    then obtain a where a: "a \<in> set ?mA"
      and seqe: "s = (if new_output_fut a (qual_band_fut I obs (lowest_tp a) (Ranges.Range (seq a) (highest_tp a))) \<or> new_output_fut a (qual_band_fut I obs (highest_tp a) (Ranges.Range (seq a) (highest_tp a)))
                     then fst (update_sat Temporal.Future a (qual_band_fut I obs (lowest_tp a) (Ranges.Range (seq a) (highest_tp a))) (qual_band_fut I obs (highest_tp a) (Ranges.Range (seq a) (highest_tp a)))) else a)"
      by blast
    show "\<exists>a\<in>set ?mA. lowest_tp s = lowest_tp a \<and> highest_tp s = highest_tp a"
      using a seqe by (auto simp: update_sat_geom split: if_splits)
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
  have ucovL: "\<forall>j q. (v, q, j) \<in> SEQ_fut proj (absent (set_of ta') ooov\<alpha>) {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j} \<longrightarrow> tp_qualifies I obs q j \<longrightarrow>
       (\<exists>e\<in>set ?kept \<union> set ?unparked \<union> set ?updated. lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
    using update_time_union_cover_fut_extend[OF wfobs wf inv inv_i' dist_i'] by blast
  have hact: "\<forall>s\<in>set (active sats). m \<le> highest_tp s" using wf by (simp add: wf_Sats_Future_def)
  have bpark: "\<forall>s\<in>set (parked sats). m \<le> beta_tp s" using wf by (simp add: wf_Sats_Future_def)
  have unp: "\<forall>s\<in>set ?unparked. \<exists>s0\<in>set (parked sats). highest_tp s = beta_tp s0"
  proof
    fix s assume "s \<in> set ?unparked"
    then obtain sm ov where sm: "sm \<in> set ?mP"
      and cs: "compute_sat Temporal.Future (beta_tp sm) I obs [sequence sm ..< Suc (beta_tp sm)] = (Inr s, ov)"
      using split_passive_new_set_fut[of ?mP "[]" "[]" "[]" obs I] by auto
    from sm obtain s0 where s0: "s0 \<in> set (parked sats)" and esm: "sm = ranti_pseq_fn_seq_fut s0 pseq ta'" by auto
    have "highest_tp s = beta_tp sm" using compute_sat_Inr_shape_fut[OF cs] by simp
    hence "highest_tp s = beta_tp s0" using esm by (simp add: ranti_pseq_fn_seq_fut_geom)
    thus "\<exists>s0\<in>set (parked sats). highest_tp s = beta_tp s0" using s0 by blast
  qed
  have pieces_fr: "\<forall>s\<in>set ?kept \<union> set (?unparked @ ?updated). m \<le> highest_tp s"
  proof
    fix s assume sin: "s \<in> set ?kept \<union> set (?unparked @ ?updated)"
    show "m \<le> highest_tp s"
    proof (cases "s \<in> set ?unparked")
      case True
      then obtain s0 where "s0 \<in> set (parked sats)" and "highest_tp s = beta_tp s0" using unp by blast
      thus ?thesis using bpark by auto
    next
      case False
      with sin have "s \<in> set ?kept \<union> set ?updated" by auto
      then obtain a where aM: "a \<in> set ?mA" and hs: "highest_tp s = highest_tp a" using ku_reg by blast
      from aM obtain a0 where a0: "a0 \<in> set (active sats)" and ea: "a = ranti_pseq_fn_sat_fut mval a0 pseq ta'" by auto
      have "highest_tp a = highest_tp a0" using ea by (simp add: ranti_pseq_fn_sat_fut_geom)
      thus ?thesis using hs a0 hact by auto
    qed
  qed
  have coverH: "\<And>Css'. cl_inv_fut proj I obs (absent (set_of ta') ooov\<alpha>) ooov\<beta> v Css' \<Longrightarrow> \<Union> (set Css') = set ?kept \<union> set (?unparked @ ?updated) \<Longrightarrow>
       (\<forall>S\<in>set Css'. \<forall>j q. Min (lowest_tp ` S) \<le> j \<longrightarrow> j \<le> Max (highest_tp ` S) \<longrightarrow> (v, q, j) \<in> SEQ_fut proj (absent (set_of ta') ooov\<alpha>) ooov\<beta>
           \<longrightarrow> tp_qualifies I obs q j \<longrightarrow> (\<exists>e\<in>S. lowest_tp e \<le> j \<and> j \<le> highest_tp e))"
  proof -
    fix Css' assume clinv: "cl_inv_fut proj I obs (absent (set_of ta') ooov\<alpha>) ooov\<beta> v Css'"
      and un: "\<Union> (set Css') = set ?kept \<union> set (?unparked @ ?updated)"
    show "\<forall>S\<in>set Css'. \<forall>j q. Min (lowest_tp ` S) \<le> j \<longrightarrow> j \<le> Max (highest_tp ` S) \<longrightarrow> (v, q, j) \<in> SEQ_fut proj (absent (set_of ta') ooov\<alpha>) ooov\<beta>
           \<longrightarrow> tp_qualifies I obs q j \<longrightarrow> (\<exists>e\<in>S. lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
    proof (intro ballI allI impI)
      fix S j q assume S: "S \<in> set Css'" and jlo: "Min (lowest_tp ` S) \<le> j" and jhi: "j \<le> Max (highest_tp ` S)"
        and sq: "(v, q, j) \<in> SEQ_fut proj (absent (set_of ta') ooov\<alpha>) ooov\<beta>" and ir: "tp_qualifies I obs q j"
      show "\<exists>e\<in>S. lowest_tp e \<le> j \<and> j \<le> highest_tp e"
      proof (cases "m \<le> j")
        case True
        have bj: "(v, j) \<in> ooov\<beta>" using sq by (auto simp: SEQ_fut_def)
        have sqB: "(v, q, j) \<in> SEQ_fut proj (absent (set_of ta') ooov\<alpha>) {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j}" using sq True bj by (auto simp: SEQ_fut_def)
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
          obtain ia where ia: "ia < length Css'" and iaS: "Css'!ia = S" using S by (meson in_set_conv_nth)
          obtain kk where kk: "kk < length Css'" and kkS: "Css'!kk = S'" using S' by (meson in_set_conv_nth)
          have ik: "ia \<noteq> kk" using ne iaS kkS by auto
          show False
          proof (cases "ia < kk")
            case True
            have "Max (highest_tp`S) < Min (lowest_tp`S')" using tpsep True kk iaS kkS by auto
            thus False using jhi jlo' by linarith
          next
            case False hence "kk < ia" using ik by linarith
            have "Max (highest_tp`S') < Min (lowest_tp`S)" using tpsep \<open>kk < ia\<close> ia iaS kkS by auto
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
  have a1: "\<forall>s\<in>set ?new_active. wf_Sat Temporal.Future proj I obs (absent (set_of ta') ooov\<alpha>) ooov\<beta> v s"
    and a2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) ?new_active"
    and a4: "\<not> overlap ?new_active Temporal.Future"
    and a6: "\<forall>s\<in>set ?new_active. sat_endpoints_ok_fut I obs s"
    using fold_preserves_active_wf_fut[where ooov\<alpha> = "absent (set_of ta') ooov\<alpha>", OF wfobs kc1 kc2 kc4 kc6 uwf nopart coverH] by blast+
  from wf[unfolded wf_Sats_Future_def] have C5in: "\<forall>i' j. (v, i', j) \<in> SEQ_fut proj (absent (set_of ta) ooov\<alpha>) {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j} \<longrightarrow>
      (if \<exists>i''. (v, i'', j) \<in> SEQ_fut proj (absent (set_of ta) ooov\<alpha>) {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j} \<and> tp_qualifies I obs i'' j
       then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
       else \<exists>s\<in>set (parked sats). beta_tp s = j)" by blast
  have C5: "\<forall>i' j. (v, i', j) \<in> SEQ_fut proj (absent (set_of ta') ooov\<alpha>) {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j} \<longrightarrow>
      (if \<exists>i''. (v, i'', j) \<in> SEQ_fut proj (absent (set_of ta') ooov\<alpha>) {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j} \<and> tp_qualifies I obs i'' j
       then \<exists>s\<in>set ?new_active. j \<in> {lowest_tp s..highest_tp s}
       else \<exists>s\<in>set ?stillparked. beta_tp s = j)"
  proof (intro allI impI)
    fix i' j assume seqij: "(v, i', j) \<in> SEQ_fut proj (absent (set_of ta') ooov\<alpha>) {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j}"
    show "if \<exists>i''. (v, i'', j) \<in> SEQ_fut proj (absent (set_of ta') ooov\<alpha>) {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j} \<and> tp_qualifies I obs i'' j
          then \<exists>s\<in>set ?new_active. j \<in> {lowest_tp s..highest_tp s}
          else \<exists>s\<in>set ?stillparked. beta_tp s = j"
    proof (cases "\<exists>i''. (v, i'', j) \<in> SEQ_fut proj (absent (set_of ta') ooov\<alpha>) {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j} \<and> tp_qualifies I obs i'' j")
      case True
      then obtain i'' where i'': "(v, i'', j) \<in> SEQ_fut proj (absent (set_of ta') ooov\<alpha>) {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j}" "tp_qualifies I obs i'' j" by blast
      from ucovL i'' obtain e where e: "e \<in> set ?kept \<union> set ?unparked \<union> set ?updated"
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
      have triv: "(v, j, j) \<in> SEQ_fut proj (absent (set_of ta) ooov\<alpha>) {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j}" using bj by (auto simp: SEQ_fut_def)
      have noi: "\<not> (\<exists>i''. (v, i'', j) \<in> SEQ_fut proj (absent (set_of ta) ooov\<alpha>) {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j} \<and> tp_qualifies I obs i'' j)"
      proof
        assume "\<exists>i''. (v, i'', j) \<in> SEQ_fut proj (absent (set_of ta) ooov\<alpha>) {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j} \<and> tp_qualifies I obs i'' j"
        then obtain i'' where si: "(v, i'', j) \<in> SEQ_fut proj (absent (set_of ta) ooov\<alpha>) {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j}" and iri: "tp_qualifies I obs i'' j" by blast
        have "(v, i'', j) \<in> SEQ_fut proj (absent (set_of ta') ooov\<alpha>) {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j}"
          using si sub by (auto simp: SEQ_fut_def)
        with iri False show False by blast
      qed
      have "\<exists>s\<in>set (parked sats). beta_tp s = j" using C5in[rule_format, OF triv] noi by simp
      then obtain s0 where s0: "s0 \<in> set (parked sats)" and bt: "beta_tp s0 = j" by blast
      have rdy: "(v, beta_tp s0) \<in> ooov\<beta> \<and> sequence (ranti_pseq_fn_seq_fut s0 pseq ta') = low (get_pseq Temporal.Future (beta_tp s0) pseq_i')"
        using update_time_parked_ready_extend_fut[OF wf inv inv_i' dist_i'] s0 by blast
      have bj0: "(v, beta_tp (ranti_pseq_fn_seq_fut s0 pseq ta')) \<in> ooov\<beta>" using rdy by (simp add: ranti_pseq_fn_seq_fut_geom)
      have seqr: "sequence (ranti_pseq_fn_seq_fut s0 pseq ta') = low (get_pseq Temporal.Future (beta_tp (ranti_pseq_fn_seq_fut s0 pseq ta')) pseq_i')"
        using rdy by (simp add: ranti_pseq_fn_seq_fut_geom)
      have notfire: "\<not> (\<exists>sat_val ov. compute_sat Temporal.Future (beta_tp (ranti_pseq_fn_seq_fut s0 pseq ta')) I obs [sequence (ranti_pseq_fn_seq_fut s0 pseq ta') ..< Suc (beta_tp (ranti_pseq_fn_seq_fut s0 pseq ta'))] = (Inr sat_val, ov))"
      proof
        assume "\<exists>sat_val ov. compute_sat Temporal.Future (beta_tp (ranti_pseq_fn_seq_fut s0 pseq ta')) I obs [sequence (ranti_pseq_fn_seq_fut s0 pseq ta') ..< Suc (beta_tp (ranti_pseq_fn_seq_fut s0 pseq ta'))] = (Inr sat_val, ov)"
        then obtain sat_val ov where csInr: "compute_sat Temporal.Future (beta_tp (ranti_pseq_fn_seq_fut s0 pseq ta')) I obs [sequence (ranti_pseq_fn_seq_fut s0 pseq ta') ..< Suc (beta_tp (ranti_pseq_fn_seq_fut s0 pseq ta'))] = (Inr sat_val, ov)" by blast
        have "active_beta_fut proj (absent (set_of ta') ooov\<alpha>) ooov\<beta> I obs v (beta_tp (ranti_pseq_fn_seq_fut s0 pseq ta'))"
          by (rule fires_imp_active_fut[where proj = proj and v = v, OF inv_i' bj0 seqr csInr])
        hence "\<exists>i''. (v, i'', j) \<in> SEQ_fut proj (absent (set_of ta') ooov\<alpha>) {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j} \<and> tp_qualifies I obs i'' j"
          using bt bj by (auto simp: active_beta_fut_def SEQ_fut_def ranti_pseq_fn_seq_fut_geom)
        thus False using False by simp
      qed
      have isl: "isl (fst (compute_sat Temporal.Future (beta_tp (ranti_pseq_fn_seq_fut s0 pseq ta')) I obs [sequence (ranti_pseq_fn_seq_fut s0 pseq ta') ..< Suc (beta_tp (ranti_pseq_fn_seq_fut s0 pseq ta'))]))"
      proof (rule ccontr)
        assume "\<not> isl (fst (compute_sat Temporal.Future (beta_tp (ranti_pseq_fn_seq_fut s0 pseq ta')) I obs [sequence (ranti_pseq_fn_seq_fut s0 pseq ta') ..< Suc (beta_tp (ranti_pseq_fn_seq_fut s0 pseq ta'))]))"
        then obtain b where "fst (compute_sat Temporal.Future (beta_tp (ranti_pseq_fn_seq_fut s0 pseq ta')) I obs [sequence (ranti_pseq_fn_seq_fut s0 pseq ta') ..< Suc (beta_tp (ranti_pseq_fn_seq_fut s0 pseq ta'))]) = Inr b"
          by (cases "fst (compute_sat Temporal.Future (beta_tp (ranti_pseq_fn_seq_fut s0 pseq ta')) I obs [sequence (ranti_pseq_fn_seq_fut s0 pseq ta') ..< Suc (beta_tp (ranti_pseq_fn_seq_fut s0 pseq ta'))])") auto
        hence "compute_sat Temporal.Future (beta_tp (ranti_pseq_fn_seq_fut s0 pseq ta')) I obs [sequence (ranti_pseq_fn_seq_fut s0 pseq ta') ..< Suc (beta_tp (ranti_pseq_fn_seq_fut s0 pseq ta'))] = (Inr b, snd (compute_sat Temporal.Future (beta_tp (ranti_pseq_fn_seq_fut s0 pseq ta')) I obs [sequence (ranti_pseq_fn_seq_fut s0 pseq ta') ..< Suc (beta_tp (ranti_pseq_fn_seq_fut s0 pseq ta'))]))"
          by (metis prod.collapse)
        thus False using notfire by blast
      qed
      have psin: "(ranti_pseq_fn_seq_fut s0 pseq ta') \<in> set ?mP" using s0 by auto
      have "beta_tp (ranti_pseq_fn_seq_fut s0 pseq ta') \<in> set (map beta_tp ?stillparked)"
        unfolding split_passive_old_beta_fut using psin isl by auto
      hence "\<exists>s\<in>set ?stillparked. beta_tp s = j" using bt by (auto simp: ranti_pseq_fn_seq_fut_geom)
      thus ?thesis by (simp only: if_not_P[OF False])
    qed
  qed
  have act_live: "\<forall>s\<in>set (active sats). \<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> absent (set_of ta) ooov\<alpha>"
    using wf by (simp add: wf_Sats_Future_def)
  have act_live_i: "\<forall>s\<in>set (active sats). \<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> absent (set_of ta') ooov\<alpha>"
    using act_live monoA by blast
  have ku_live: "\<forall>s\<in>set ?kept \<union> set ?updated. \<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> absent (set_of ta') ooov\<alpha>"
  proof
    fix s assume "s \<in> set ?kept \<union> set ?updated"
    hence "s \<in> (\<lambda>e. if new_output_fut e (qual_band_fut I obs (lowest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                      \<or> new_output_fut e (qual_band_fut I obs (highest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                  then fst (update_sat Temporal.Future e (qual_band_fut I obs (lowest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                                                      (qual_band_fut I obs (highest_tp e) (Ranges.Range (seq e) (highest_tp e))))
                  else e) ` set ?mA"
      using split_active_set_fut[of ?mA "[]" "[]" "[]" obs I] by auto
    then obtain a where a: "a \<in> set ?mA"
      and seqe: "s = (if new_output_fut a (qual_band_fut I obs (lowest_tp a) (Ranges.Range (seq a) (highest_tp a))) \<or> new_output_fut a (qual_band_fut I obs (highest_tp a) (Ranges.Range (seq a) (highest_tp a)))
                     then fst (update_sat Temporal.Future a (qual_band_fut I obs (lowest_tp a) (Ranges.Range (seq a) (highest_tp a))) (qual_band_fut I obs (highest_tp a) (Ranges.Range (seq a) (highest_tp a)))) else a)"
      by blast
    from a obtain a0 where a0: "a0 \<in> set (active sats)" and ea: "a = ranti_pseq_fn_sat_fut mval a0 pseq ta'" by auto
    have aho0: "highest_out a0 \<le> highest_tp a0" using a0 wf by (auto simp: wf_Sats_Future_def wf_Sat_Future_def wf_Sat_pre_def)
    have geomA: "highest_tp a = highest_tp a0 \<and> highest_out a = highest_out a0" using ea by (simp add: ranti_pseq_fn_sat_fut_geom)
    have aho: "highest_out a \<le> highest_tp a" using aho0 geomA by simp
    have "highest_tp s = highest_tp a \<and> highest_out a \<le> highest_out s"
      using seqe aho by (auto simp: update_sat_def Let_def split: if_splits prod.split Ranges.split)
    hence "highest_tp s = highest_tp a0 \<and> highest_out a0 \<le> highest_out s" using geomA by simp
    thus "\<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> absent (set_of ta') ooov\<alpha>" using a0 act_live_i by force
  qed
  have unp_live: "\<forall>s\<in>set ?unparked. \<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> absent (set_of ta') ooov\<alpha>"
  proof
    fix s assume sin: "s \<in> set ?unparked"
    have wfs: "wf_Sat Temporal.Future proj I obs (absent (set_of ta') ooov\<alpha>) ooov\<beta> v s" using uwf sin by auto
    have pt: "lowest_tp s = highest_tp s" using unp_pts sin by auto
    have reach: "{lowest_out s..highest_out s} = {q. \<exists>j. (v,q,j) \<in> SEQ_fut proj (absent (set_of ta') ooov\<alpha>) ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s \<and> tp_qualifies I obs q j}"
      using wfs by (simp add: wf_Sat_Future_def)
    have lohi: "lowest_out s \<le> highest_out s" using wfs by (simp add: wf_Sat_Future_def wf_Sat_pre_def)
    hence "highest_out s \<in> {lowest_out s..highest_out s}" by simp
    with reach obtain j where seqj: "(v, highest_out s, j) \<in> SEQ_fut proj (absent (set_of ta') ooov\<alpha>) ooov\<beta>" and jb: "lowest_tp s \<le> j" "j \<le> highest_tp s" by blast
    from jb pt have "j = highest_tp s" by simp
    with seqj have "(v, highest_out s, highest_tp s) \<in> SEQ_fut proj (absent (set_of ta') ooov\<alpha>) ooov\<beta>" by simp
    thus "\<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> absent (set_of ta') ooov\<alpha>" by (auto simp: SEQ_fut_def)
  qed
  have kept_live: "\<forall>s\<in>set ?kept. \<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> absent (set_of ta') ooov\<alpha>" using ku_live by auto
  have upd_live: "\<forall>x\<in>set (?unparked @ ?updated). \<forall>k\<in>{highest_out x ..< highest_tp x}. (proj v, k) \<in> absent (set_of ta') ooov\<alpha>"
    using ku_live unp_live by auto
  have a9: "\<forall>s\<in>set ?new_active. \<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> absent (set_of ta') ooov\<alpha>"
    using apply_updates_list_run_covered_fut[where proj = proj and v = v and ooov\<alpha> = "absent (set_of ta') ooov\<alpha>", OF kept_live upd_live] by simp
  have htpach: "\<forall>s\<in>set ?new_active. \<exists>a\<in>set ?kept \<union> set (?unparked @ ?updated). highest_tp s = highest_tp a"
    using foldl_insert_active_inner_htp_achieved_fut[OF wfobs kc1 kc2 kc4 kc6 uwf] by blast
  have C10: "\<forall>s\<in>set ?new_active. m \<le> highest_tp s"
  proof
    fix s assume "s \<in> set ?new_active"
    then obtain a where "a \<in> set ?kept \<union> set (?unparked @ ?updated)" and "highest_tp s = highest_tp a" using htpach by blast
    thus "m \<le> highest_tp s" using pieces_fr by auto
  qed
  have C11: "\<forall>s\<in>set ?stillparked. m \<le> beta_tp s"
  proof
    fix s assume sin: "s \<in> set ?stillparked"
    have "beta_tp s \<in> set (map beta_tp ?stillparked)" using sin by simp
    hence "beta_tp s \<in> set (map beta_tp (filter (\<lambda>s. isl (fst (compute_sat Temporal.Future (beta_tp s) I obs [sequence s ..< Suc (beta_tp s)]))) ?mP))"
      by (simp add: split_passive_old_beta_fut)
    then obtain sv0 where sv0: "sv0 \<in> set ?mP" and bts: "beta_tp s = beta_tp sv0" by auto
    from sv0 obtain p0 where p0: "p0 \<in> set (parked sats)" and ep: "sv0 = ranti_pseq_fn_seq_fut p0 pseq ta'" by auto
    have "beta_tp sv0 = beta_tp p0" using ep by (simp add: ranti_pseq_fn_seq_fut_geom)
    thus "m \<le> beta_tp s" using bts p0 bpark by auto
  qed
  show ?thesis unfolding result_eq
    by (simp only: wf_Sats_Future_def Sats.sel)
       (intro conjI; (rule a1 | rule a2 | rule p3 | rule a4 | rule a6 | rule p7 | rule p8 | rule C5 | rule a9 | rule C10 | rule C11))
qed


section \<open>The invariant at \<^const>\<open>Temporal.Future\<close>, with the mode branch resolved\<close>

text \<open>The range twin of \<open>wf_negi_gc_Future_unfold\<close>  (prefix development), and it
  exists for the same reason: \<^const>\<open>rwf_negi_gc\<close> carries the mode as an \<open>if\<close>
  INSIDE two nested \<open>case\<close> expressions over options, and no search tactic reliably descends
  into that to discharge \<open>Temporal.Future = Temporal.Past\<close>.  The Past branch gets away
  without such a lemma because there the test is a reflexivity, which \<open>meson\<close>'s
  presimplification already removes.  Resolved once here, propositionally, exactly as the prefix
  does it.\<close>

lemma rwf_negi_gc_Future_unfold:
  "rwf_negi_gc Temporal.Future m dn ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs back_index sats_seqs \<longleftrightarrow>
  proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) \<and>
  attrs (1 :: 2) = fv_tra \<alpha> \<and>
  attrs (2 :: 2) = fv_tra \<beta> \<and>
  (\<forall>(a, bs) \<in> set back_index. \<forall>b \<in> set bs. a = proj b) \<and>
  distinct (back_index_all_\<alpha> back_index) \<and>
  (\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
    Some ((inner, pseq)) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some (sats) \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
                    wf_Sats Temporal.Future m proj I obs (absent (set_of (dn (1 :: 2))) ooov\<alpha>) ooov\<beta> \<beta>_key sats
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
                    wf_Sats Temporal.Future m proj I obs (absent (set_of (dn (1 :: 2))) ooov\<alpha>) ooov\<beta> \<beta>_key sats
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
                    wf_Sats Temporal.Future m proj I obs (absent (set_of (dn (1 :: 2))) ooov\<alpha>) ooov\<beta> \<beta>_key sats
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
                    wf_Sats Temporal.Future m proj I obs (absent (set_of (dn (1 :: 2))) ooov\<alpha>) ooov\<beta> \<beta>_key sats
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
                    wf_Sats Temporal.Future m proj I obs (absent (set_of (dn (1 :: 2))) ooov\<alpha>) ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True)
      \<and> \<alpha>_key \<in> fst ` set back_index
      \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
      \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> i < j \<and> j < m))})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> i < j \<and> j < m))} = {})"
    using cell by blast
  show ?thesis unfolding rwf_negi_gc_unfold PKeq by simp
qed


section \<open>The invariant is preserved by an alpha verdict, Future mode\<close>

text \<open>\<^bold>\<open>The same saving as in the Past, and it is the freshness obligation paying for
  itself.\<close>  The prefix \<open>wf_negi_gc_insert_neg_alpha_fut\<close> needs
  \<open>wm\<^sub>\<alpha> \<le> i\<close> twice: once to know the arriving verdict cannot change the absent set, and
  once (through \<open>mle\<close>) to know \<open>m \<le> i\<close>, which is what keeps the arriving point out of
  the collected part of \<open>pseq\<close>.  On the range wire the first is
  \<^const>\<open>valid_inputs\<close> in the form \<open>\<not> covered (dn 1) i\<close>, discharged by
  \<open>absent_stable_fresh\<close>, and the second follows from it via
  \<open>not_covered_ge_hull\<close>.  So ONE strictly weaker premise does both jobs, exactly as in
  \<open>rwf_negi_gc_rinsert_neg_alpha\<close>.

  Everything below the two set identities is the prefix proof unchanged: \<^const>\<open>insert_neg_alpha\<close>
  is not forked, and the reach-aware \<open>pseq\<close> shape is a property of the VERDICT set, which the
  completed set does not touch.\<close>

lemma rwf_negi_gc_rinsert_neg_alpha_fut:
  assumes wf:  "rwf_negi_gc Temporal.Future m dn ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs
                  back_index sats_seqs"
      and nc:  "\<not> covered (dn (1 :: 2)) i"
      and mle: "m \<le> hull_of (dn (1 :: 2))"
      and Sobs: "wf_obs_seq obs"
  shows "rwf_negi_gc Temporal.Future m dn (insert (v, i) ooov\<alpha>) ooov\<beta> \<alpha> \<beta> proj I obs attrs
           (back_index_add_\<alpha> v back_index)
           (insert_neg_alpha v i obs I (back_index_add_\<alpha> v back_index) sats_seqs)"
proof -
  let ?\<alpha>' = "insert (v, i) ooov\<alpha>"
  let ?bi' = "back_index_add_\<alpha> v back_index"
  let ?ss' = "insert_neg_alpha v i obs I ?bi' sats_seqs"
  let ?A = "absent (set_of (dn (1 :: 2))) ooov\<alpha>"
  have inotin: "i \<notin> set_of (dn (1 :: 2))" using nc unfolding covered_def by simp
  have ab: "absent (set_of (dn (1 :: 2))) ?\<alpha>' = ?A"
  proof (rule absent_stable_fresh[symmetric])
    show "ooov\<alpha> \<subseteq> ?\<alpha>'" by blast
    show "\<And>a k. (a, k) \<in> ?\<alpha>' - ooov\<alpha> \<Longrightarrow> k \<notin> set_of (dn (1 :: 2))"
      using inotin by blast
  qed
  have hi: "hull_of (dn (1 :: 2)) \<le> i" by (rule not_covered_ge_hull[OF nc])
  have mi: "m \<le> i" using mle hi by simp
  have keys: "fst ` set ?bi' = insert v (fst ` set back_index)"
    by (auto simp: set_back_index_add_\<alpha>)
  from wf[unfolded rwf_negi_gc_Future_unfold]
  have S3: "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)"
   and S5: "attrs (1 :: 2) = fv_tra \<alpha>" and S6: "attrs (2 :: 2) = fv_tra \<beta>"
   and BIp: "\<forall>(a, bs)\<in>set back_index. \<forall>b\<in>set bs. a = proj b"
   and dist\<alpha>: "distinct (back_index_all_\<alpha> back_index)" by blast+
  from wf[unfolded rwf_negi_gc_Future_unfold] have SATS: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
       Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
         Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
           wf_Sats Temporal.Future m proj I obs ?A ooov\<beta> \<beta>_key sats
       | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
         \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
         \<and> (set pseq = {ia. (\<alpha>_key, ia) \<in> ooov\<alpha> \<and> (m \<le> ia \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> ia < j \<and> j < m))})
     | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index
               \<and> {ia. (\<alpha>_key, ia) \<in> ooov\<alpha> \<and> (m \<le> ia \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> ia < j \<and> j < m))} = {}"
    by meson
  from wf[unfolded rwf_negi_gc_Future_unfold] have LIVEB: "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> m \<le> j
       \<longrightarrow> (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats)"
    by meson
  have c11: "\<forall>(a, bs)\<in>set ?bi'. \<forall>b\<in>set bs. a = proj b"
    using BIp by (auto simp: set_back_index_add_\<alpha> split: if_splits)
  have c14: "distinct (back_index_all_\<alpha> ?bi')"
    by (rule back_index_add_\<alpha>_distinct_all_\<alpha>[OF dist\<alpha>])
  have bb: "\<And>\<alpha>k. back_index_all_\<beta> \<alpha>k ?bi' = back_index_all_\<beta> \<alpha>k back_index"
    by (simp add: back_index_all_\<beta>_add_\<alpha>)
  have SATS': "\<forall>\<alpha>_key \<beta>_key. case ?ss' \<alpha>_key of
       Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
         Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
           wf_Sats Temporal.Future m proj I obs (absent (set_of (dn (1 :: 2))) ?\<alpha>') ooov\<beta> \<beta>_key sats
       | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set ?bi'
         \<and> set (back_index_all_\<beta> \<alpha>_key ?bi') = dom inner
         \<and> (set pseq = {ia. (\<alpha>_key, ia) \<in> ?\<alpha>' \<and> (m \<le> ia \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ?\<alpha>' \<and> ia < j \<and> j < m))})
     | None \<Rightarrow> \<alpha>_key \<notin> fst ` set ?bi'
               \<and> {ia. (\<alpha>_key, ia) \<in> ?\<alpha>' \<and> (m \<le> ia \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ?\<alpha>' \<and> ia < j \<and> j < m))} = {}"
  proof (intro allI)
    fix \<alpha>_key \<beta>_key
    note hk = SATS[rule_format, of \<alpha>_key \<beta>_key]
    show "case ?ss' \<alpha>_key of
       Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
         Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
           wf_Sats Temporal.Future m proj I obs (absent (set_of (dn (1 :: 2))) ?\<alpha>') ooov\<beta> \<beta>_key sats
       | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set ?bi'
         \<and> set (back_index_all_\<beta> \<alpha>_key ?bi') = dom inner
         \<and> (set pseq = {ia. (\<alpha>_key, ia) \<in> ?\<alpha>' \<and> (m \<le> ia \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ?\<alpha>' \<and> ia < j \<and> j < m))})
     | None \<Rightarrow> \<alpha>_key \<notin> fst ` set ?bi'
               \<and> {ia. (\<alpha>_key, ia) \<in> ?\<alpha>' \<and> (m \<le> ia \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ?\<alpha>' \<and> ia < j \<and> j < m))} = {}"
    proof (cases "\<alpha>_key = v")
      case False
      have ss: "?ss' \<alpha>_key = sats_seqs \<alpha>_key"
        by (auto simp: insert_neg_alpha_def False split: option.splits)
      have aeq: "{ia. (\<alpha>_key, ia) \<in> ?\<alpha>' \<and> (m \<le> ia \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ?\<alpha>' \<and> ia < j \<and> j < m))}
               = {ia. (\<alpha>_key, ia) \<in> ooov\<alpha> \<and> (m \<le> ia \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> ia < j \<and> j < m))}"
        using False by auto
      have ink: "(\<alpha>_key \<in> fst ` set ?bi') = (\<alpha>_key \<in> fst ` set back_index)"
        using False keys by auto
      show ?thesis using hk unfolding ss ab aeq ink bb by (auto split: option.splits)
    next
      case True
      show ?thesis
      proof (cases "sats_seqs v")
        case None
        hence ssv: "?ss' \<alpha>_key = Some (Map.empty, [i])"
          using True by (simp add: insert_neg_alpha_def)
        from hk None True have vbi: "v \<notin> fst ` set back_index"
          and vempty: "{ia. (v, ia) \<in> ooov\<alpha> \<and> (m \<le> ia \<or> \<not> (\<exists>j. (v, j) \<in> ooov\<alpha> \<and> ia < j \<and> j < m))} = {}"
          by (simp_all split: option.splits)
        have vnotin: "\<And>ia. (v, ia) \<in> ooov\<alpha> \<Longrightarrow> ia < m \<and> (\<exists>j. (v, j) \<in> ooov\<alpha> \<and> ia < j \<and> j < m)"
          using vempty by auto
        have va: "{ia. (v, ia) \<in> ?\<alpha>' \<and> (m \<le> ia \<or> \<not> (\<exists>j. (v, j) \<in> ?\<alpha>' \<and> ia < j \<and> j < m))} = {i}"
        proof
          show "{ia. (v, ia) \<in> ?\<alpha>' \<and> (m \<le> ia \<or> \<not> (\<exists>j. (v, j) \<in> ?\<alpha>' \<and> ia < j \<and> j < m))} \<subseteq> {i}"
          proof
            fix x assume "x \<in> {ia. (v, ia) \<in> ?\<alpha>' \<and> (m \<le> ia \<or> \<not> (\<exists>j. (v, j) \<in> ?\<alpha>' \<and> ia < j \<and> j < m))}"
            hence xm: "(v, x) \<in> ?\<alpha>'" and xc: "m \<le> x \<or> \<not> (\<exists>j. (v, j) \<in> ?\<alpha>' \<and> x < j \<and> j < m)" by auto
            have "x = i"
            proof (rule ccontr)
              assume "x \<noteq> i"
              hence xo: "(v, x) \<in> ooov\<alpha>" using xm by auto
              from vnotin[OF xo] have xlm: "x < m" and ex: "\<exists>j. (v, j) \<in> ooov\<alpha> \<and> x < j \<and> j < m" by auto
              from ex obtain j where "(v, j) \<in> ooov\<alpha>" "x < j" "j < m" by blast
              hence "(v, j) \<in> ?\<alpha>' \<and> x < j \<and> j < m" by auto
              thus False using xc xlm by auto
            qed
            thus "x \<in> {i}" by simp
          qed
        next
          show "{i} \<subseteq> {ia. (v, ia) \<in> ?\<alpha>' \<and> (m \<le> ia \<or> \<not> (\<exists>j. (v, j) \<in> ?\<alpha>' \<and> ia < j \<and> j < m))}"
            using mi by auto
        qed
        have bbv: "back_index_all_\<beta> v ?bi' = []"
        proof -
          have "find (\<lambda>(val, _). val = v) back_index = None"
            using vbi by (auto simp: find_None_iff case_prod_beta image_iff)
          hence "back_index_all_\<beta> v back_index = []" by (simp add: back_index_all_\<beta>_def)
          thus ?thesis using bb by simp
        qed
        show ?thesis using True ssv keys va bbv unfolding ab by auto
      next
        case (Some p)
        obtain inner pseq where p: "p = (inner, pseq)" by (cases p)
        with True Some have ssv: "?ss' \<alpha>_key = Some (inner, List.insert i pseq)"
          by (simp add: insert_neg_alpha_def)
        from hk Some p True
        have old_v: "distinct pseq \<and> (case inner \<beta>_key of
            Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> v = proj \<beta>_key \<and>
              wf_Sats Temporal.Future m proj I obs ?A ooov\<beta> \<beta>_key sats
          | None \<Rightarrow> True) \<and> v \<in> fst ` set back_index
            \<and> set (back_index_all_\<beta> v back_index) = dom inner
            \<and> (set pseq = {ia. (v, ia) \<in> ooov\<alpha> \<and> (m \<le> ia \<or> \<not> (\<exists>j. (v, j) \<in> ooov\<alpha> \<and> ia < j \<and> j < m))})"
          by (simp split: option.splits)
        have spv2: "set pseq = {ia. (v, ia) \<in> ooov\<alpha> \<and> (m \<le> ia \<or> \<not> (\<exists>j. (v, j) \<in> ooov\<alpha> \<and> ia < j \<and> j < m))}"
          using old_v by simp
        have seteq: "set (List.insert i pseq) = {ia. (v, ia) \<in> ?\<alpha>' \<and> (m \<le> ia \<or> \<not> (\<exists>j. (v, j) \<in> ?\<alpha>' \<and> ia < j \<and> j < m))}"
        proof
          show "set (List.insert i pseq) \<subseteq> {ia. (v, ia) \<in> ?\<alpha>' \<and> (m \<le> ia \<or> \<not> (\<exists>j. (v, j) \<in> ?\<alpha>' \<and> ia < j \<and> j < m))}"
          proof
            fix x assume "x \<in> set (List.insert i pseq)"
            hence xd: "x = i \<or> x \<in> set pseq" by (auto simp: set_insert)
            show "x \<in> {ia. (v, ia) \<in> ?\<alpha>' \<and> (m \<le> ia \<or> \<not> (\<exists>j. (v, j) \<in> ?\<alpha>' \<and> ia < j \<and> j < m))}"
            proof (cases "x = i")
              case True thus ?thesis using mi by auto
            next
              case False
              hence xp: "x \<in> set pseq" using xd by simp
              hence xo: "(v, x) \<in> ooov\<alpha>" and xc: "m \<le> x \<or> \<not> (\<exists>j. (v, j) \<in> ooov\<alpha> \<and> x < j \<and> j < m)"
                using spv2 by auto
              have xc': "m \<le> x \<or> \<not> (\<exists>j. (v, j) \<in> ?\<alpha>' \<and> x < j \<and> j < m)"
              proof (cases "m \<le> x")
                case True thus ?thesis by simp
              next
                case False
                have "\<not> (\<exists>j. (v, j) \<in> ?\<alpha>' \<and> x < j \<and> j < m)"
                proof
                  assume "\<exists>j. (v, j) \<in> ?\<alpha>' \<and> x < j \<and> j < m"
                  then obtain j where jj1: "(v, j) \<in> ?\<alpha>'" and jj2: "x < j" and jj3: "j < m" by blast
                  have "j \<noteq> i" using jj3 mi by auto
                  hence "(v, j) \<in> ooov\<alpha>" using jj1 by auto
                  thus False using xc False jj2 jj3 by auto
                qed
                thus ?thesis by simp
              qed
              show ?thesis using xo xc' by auto
            qed
          qed
        next
          show "{ia. (v, ia) \<in> ?\<alpha>' \<and> (m \<le> ia \<or> \<not> (\<exists>j. (v, j) \<in> ?\<alpha>' \<and> ia < j \<and> j < m))} \<subseteq> set (List.insert i pseq)"
          proof
            fix x assume "x \<in> {ia. (v, ia) \<in> ?\<alpha>' \<and> (m \<le> ia \<or> \<not> (\<exists>j. (v, j) \<in> ?\<alpha>' \<and> ia < j \<and> j < m))}"
            hence xm: "(v, x) \<in> ?\<alpha>'" and xc: "m \<le> x \<or> \<not> (\<exists>j. (v, j) \<in> ?\<alpha>' \<and> x < j \<and> j < m)" by auto
            show "x \<in> set (List.insert i pseq)"
            proof (cases "x = i")
              case True thus ?thesis by (simp add: set_insert)
            next
              case False
              hence xo: "(v, x) \<in> ooov\<alpha>" using xm by auto
              have xc2: "m \<le> x \<or> \<not> (\<exists>j. (v, j) \<in> ooov\<alpha> \<and> x < j \<and> j < m)" using xc by auto
              have "x \<in> set pseq" using spv2 xo xc2 by auto
              thus ?thesis by (simp add: set_insert)
            qed
          qed
        qed
        have di: "distinct (List.insert i pseq)"
          using old_v by (cases "i \<in> set pseq") (auto simp: List.insert_def)
        show ?thesis using True ssv keys seteq di old_v unfolding ab bb
          by (auto split: option.splits)
      qed
    qed
  qed
  have LIVEB': "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> m \<le> j
       \<longrightarrow> (\<exists>inner pseq sats. ?ss' (proj b) = Some (inner, pseq) \<and> inner b = Some sats)"
  proof (intro allI impI)
    fix b j assume A: "(b, j) \<in> ooov\<beta> \<and> m \<le> j"
    then obtain inner pseq sats where old: "sats_seqs (proj b) = Some (inner, pseq)"
      and ib: "inner b = Some sats" using LIVEB by blast
    show "\<exists>inner pseq sats. ?ss' (proj b) = Some (inner, pseq) \<and> inner b = Some sats"
    proof (cases "proj b = v")
      case False
      hence "?ss' (proj b) = sats_seqs (proj b)"
        by (auto simp: insert_neg_alpha_def split: option.splits)
      thus ?thesis using old ib by auto
    next
      case True
      with old have "sats_seqs v = Some (inner, pseq)" by simp
      hence "?ss' (proj b) = Some (inner, List.insert i pseq)"
        using True by (simp add: insert_neg_alpha_def)
      thus ?thesis using ib by auto
    qed
  qed
  show ?thesis unfolding rwf_negi_gc_Future_unfold
    using S3 S5 S6 c11 c14 SATS' LIVEB' by meson
qed


section \<open>Why the Past's \<open>pseq_full\<close> swap does not port, and what replaces it\<close>

text \<open>\<^bold>\<open>The Past \<open>_gc\<close> bridges swap the collected break list for the FULL one, and
  in Future mode that swap is FALSE.\<close>  This is the obstruction the three remaining event-kind
  branches (\<open>rwf_negi_gc_rneg_compute_results_fut\<close>, \<open>_rinsert_neg_beta_fut\<close>,
  \<open>_rneg_compute_results_adv_fut\<close>) run into, so it is recorded here rather than rediscovered.

  Every Past \<open>_gc\<close> lemma -- \<open>wf_Sats_Past_rneg_comp_res_gc\<close>,
  \<open>wf_Sats_Past_insert_neg_beta_in_sats_gc\<close>,
  \<open>wf_Sats_Past_rneg_comp_res_extend_gc\<close> -- moves from the operator's garbage-collected
  \<open>pseq\<close> to the full verdict list by \<open>anti_gaps_live_above_eq\<close>: collection drops only
  points BELOW the frontier, a Past anti-run starts at a live anchor and goes UP, so the two lists
  agree on everything the run reads.  The Future run goes DOWN, so it reads exactly the part that was
  collected, and the Future collection is not "drop below the frontier" but the REACH-AWARE rule
  \<open>m \<le> k \<or> (\<nexists>j. k < j < m with a verdict at j)\<close>: it keeps the greatest verdict below the
  frontier and discards the rest.

  Below the frontier the two lists therefore compute different run endpoints, machine-checked.  With
  verdicts at 2 and 4, frontier 5, the collected list is \<open>[4]\<close> and the full list
  \<open>[2, 4]\<close>; at the anchor 3 the collected list sees no break at all and reports 0, the full
  list sees the break at 2 and reports 3.

  \<^bold>\<open>At or above the frontier the swap is sound, and that is the shape to prove.\<close>  If
  \<open>m \<le> s\<close> then the greatest verdict below \<open>s\<close>, call it \<open>M\<close>, survives
  collection: either \<open>m \<le> M\<close>, or \<open>M < m \<le> s\<close> and no verdict lies strictly between
  \<open>M\<close> and \<open>s\<close>, hence none between \<open>M\<close> and \<open>m\<close>.  Since
  \<^const>\<open>rget_anti_sequence_fut\<close> reads the break list only through that greatest element,
  the two lists agree there.  So the Future \<open>_gc\<close> bridges are the Past ones with
  \<open>live_tp m I obs anchor\<close> replaced by \<open>m \<le> anchor\<close>, which
  \<open>wf_Sats Temporal.Future\<close> supplies for PARKED entries (its \<open>m \<le> beta_tp\<close>
  conjunct) and a beta arrival supplies for itself, and which for ACTIVE entries is NOT available --
  \<open>wf_Sats Temporal.Future\<close> gives \<open>m \<le> highest_tp\<close>, not
  \<open>m \<le> lowest_tp\<close>.  That gap is precisely what the guard
  \<open>lowest_tp sat < mval\<close> inside \<^const>\<open>ranti_pseq_fn_sat_fut\<close> exists to absorb: on
  the guarded branch the stored sequence stands and the break list is not consulted at all.  So the
  active half needs \<open>m \<le> mval\<close> alongside the \<open>mval \<le> hull_of ta\<close> that
  \<open>ranti_pseq_fn_sat_fut_extend_maximal\<close> already demands, and both hold at the operator's
  own frontier, which is a prefix floor over \<^const>\<open>hull_of\<close>.\<close>

lemma reach_collected_pseq_swap_below_floor_fails:
  fixes A :: "('a list \<times> nat) set"
  assumes A: "A = {(a, 2), (a, 4)}"
  shows "set [4 :: nat] = {k. (a, k) \<in> A \<and> (5 \<le> k \<or> \<not> (\<exists>j. (a, j) \<in> A \<and> k < j \<and> j < 5))}
       \<and> set [2 :: nat, 4] = {k. (a, k) \<in> A}
       \<and> get_anti_sequence Temporal.Future [4] 3 10
           \<noteq> get_anti_sequence Temporal.Future [2, 4] 3 10"
proof -
  have coll: "set [4 :: nat] = {k. (a, k) \<in> A \<and> (5 \<le> k \<or> \<not> (\<exists>j. (a, j) \<in> A \<and> k < j \<and> j < 5))}"
  proof (intro set_eqI iffI)
    fix k :: nat assume "k \<in> set [4 :: nat]"
    hence k4: "k = 4" by simp
    show "k \<in> {k. (a, k) \<in> A \<and> (5 \<le> k \<or> \<not> (\<exists>j. (a, j) \<in> A \<and> k < j \<and> j < 5))}"
      unfolding A using k4 by auto
  next
    fix k :: nat
    assume "k \<in> {k. (a, k) \<in> A \<and> (5 \<le> k \<or> \<not> (\<exists>j. (a, j) \<in> A \<and> k < j \<and> j < 5))}"
    hence kA: "(a, k) \<in> A"
      and kc: "5 \<le> k \<or> \<not> (\<exists>j. (a, j) \<in> A \<and> k < j \<and> j < 5)" by auto
    have k24: "k = 2 \<or> k = 4" using kA unfolding A by auto
    have kne2: "k \<noteq> 2"
    proof
      assume k2: "k = 2"
      have w: "(a, 4 :: nat) \<in> A" unfolding A by simp
      have "\<exists>j. (a, j) \<in> A \<and> k < j \<and> j < 5" using w k2 by force
      thus False using kc k2 by simp
    qed
    show "k \<in> set [4 :: nat]" using k24 kne2 by simp
  qed
  have full: "set [2 :: nat, 4] = {k. (a, k) \<in> A}" unfolding A by auto
  have g1: "get_anti_sequence Temporal.Future [4 :: nat] 3 10 = 0"
    by (simp add: get_anti_sequence_def Let_def)
  have g2: "get_anti_sequence Temporal.Future [2 :: nat, 4] 3 10 = 3"
    by (simp add: get_anti_sequence_def Let_def)
  show ?thesis using coll full g1 g2 by simp
qed


section \<open>The repair: a GREATEST-ELEMENT congruence, and the swap above the floor\<close>

text \<open>\<^bold>\<open>The level matters, and it is the whole content of the refutation above.\<close>  The
  Past bridge \<open>get_anti_sequence_Past_set_above_cong\<close>  (prefix development) asks for
  the two break SETS above the anchor to be EQUAL.  Its Future analogue cannot: the collected and the
  full list genuinely differ below the anchor.  What \<^const>\<open>get_anti_sequence\<close> reads in
  Future mode is only \<open>Max\<close> of the part below the anchor, so the congruence must be stated at
  that level -- emptiness aligned, greatest elements equal -- and then the collected list qualifies.\<close>

lemma get_anti_sequence_Future_max_cong:
  assumes emp: "({g \<in> set gaps1. g < s} = {}) = ({g \<in> set gaps2. g < s} = {})"
      and mx:  "{g \<in> set gaps1. g < s} \<noteq> {}
                  \<Longrightarrow> Max {g \<in> set gaps1. g < s} = Max {g \<in> set gaps2. g < s}"
  shows "get_anti_sequence Temporal.Future gaps1 s e = get_anti_sequence Temporal.Future gaps2 s e"
proof -
  have s1: "set (filter (\<lambda>g. g < s) gaps1) = {g \<in> set gaps1. g < s}" by auto
  have s2: "set (filter (\<lambda>g. g < s) gaps2) = {g \<in> set gaps2. g < s}" by auto
  text \<open>\<open>emp\<close> is consumed through \<open>iffD1\<close>/\<open>iffD2\<close> rather than handed to a
    simpset.  A simpset normalises both \<open>_ = {}\<close> sides into quantifier form before it can use
    the equivalence, and then cannot chain them; the explicit destruction cannot fail.\<close>
  have fwd: "{g \<in> set gaps1. g < s} = {} \<Longrightarrow> {g \<in> set gaps2. g < s} = {}"
    by (rule iffD1[OF emp])
  have bwd: "{g \<in> set gaps2. g < s} = {} \<Longrightarrow> {g \<in> set gaps1. g < s} = {}"
    by (rule iffD2[OF emp])
  show ?thesis
  proof (cases "Suc e < s")
    case T: True
    show ?thesis by (simp add: get_anti_sequence_def T)
  next
    case NE: False
    show ?thesis
    proof (cases "{g \<in> set gaps1. g < s} = {}")
      case E: True
      have T2: "{g \<in> set gaps2. g < s} = {}" by (rule fwd[OF E])
      have f1: "filter (\<lambda>g. g < s) gaps1 = []" using E by (auto simp: filter_empty_conv)
      have f2: "filter (\<lambda>g. g < s) gaps2 = []" using T2 by (auto simp: filter_empty_conv)
      show ?thesis by (simp add: get_anti_sequence_def Let_def NE f1 f2)
    next
      case N: False
      have F2: "{g \<in> set gaps2. g < s} \<noteq> {}"
      proof (rule notI)
        assume Z: "{g \<in> set gaps2. g < s} = {}"
        have "{g \<in> set gaps1. g < s} = {}" by (rule bwd[OF Z])
        with N show False by simp
      qed
      have f1: "filter (\<lambda>g. g < s) gaps1 \<noteq> []" using N by (auto simp: filter_empty_conv)
      have f2: "filter (\<lambda>g. g < s) gaps2 \<noteq> []" using F2 by (auto simp: filter_empty_conv)
      text \<open>Stated VERBATIM as \<open>mx\<close>'s conclusion, with no \<open>unfolding\<close> in between, and
        the simpset does the bridging at the use site: \<open>set_filter\<close> is already a simp rule, so
        the goal's \<open>set (filter \<dots>)\<close> normalises to the comprehension on its own.\<close>
      have mm: "Max {g \<in> set gaps1. g < s} = Max {g \<in> set gaps2. g < s}" by (rule mx[OF N])
      show ?thesis by (simp add: get_anti_sequence_def Let_def NE f1 f2 s1 s2 mm)
    qed
  qed
qed

text \<open>The same at the range wire's own endpoint function.  The holes are recomputed from the
  completed set and are identical on both sides, so they ride along: adding one finite set to both
  arguments preserves both "greatest element" conditions.\<close>

lemma rget_anti_sequence_fut_pseq_cong:
  assumes emp: "({g \<in> set pseq1. g < s} = {}) = ({g \<in> set pseq2. g < s} = {})"
      and mx:  "{g \<in> set pseq1. g < s} \<noteq> {}
                  \<Longrightarrow> Max {g \<in> set pseq1. g < s} = Max {g \<in> set pseq2. g < s}"
  shows "rget_anti_sequence_fut pseq1 t s = rget_anti_sequence_fut pseq2 t s"
proof -
  let ?H = "{g \<in> set (tps_holes t). g < s}"
  let ?P1 = "{g \<in> set pseq1. g < s}"
  let ?P2 = "{g \<in> set pseq2. g < s}"
  have u1: "{g \<in> set (pseq1 @ tps_holes t). g < s} = ?P1 \<union> ?H" by auto
  have u2: "{g \<in> set (pseq2 @ tps_holes t). g < s} = ?P2 \<union> ?H" by auto
  have f1: "finite ?P1" by (rule finite_subset[of _ "set pseq1"]) auto
  have f2: "finite ?P2" by (rule finite_subset[of _ "set pseq2"]) auto
  have fH: "finite ?H" by (rule finite_subset[of _ "set (tps_holes t)"]) auto
  have fwd: "?P1 = {} \<Longrightarrow> ?P2 = {}" by (rule iffD1[OF emp])
  have bwd: "?P2 = {} \<Longrightarrow> ?P1 = {}" by (rule iffD2[OF emp])
  have empU: "((?P1 \<union> ?H) = {}) = ((?P2 \<union> ?H) = {})"
  proof
    assume Z: "?P1 \<union> ?H = {}"
    have a: "?P1 = {}" and b: "?H = {}" using Z by blast+
    show "?P2 \<union> ?H = {}" using fwd[OF a] b by blast
  next
    assume Z: "?P2 \<union> ?H = {}"
    have a: "?P2 = {}" and b: "?H = {}" using Z by blast+
    show "?P1 \<union> ?H = {}" using bwd[OF a] b by blast
  qed
  have mxU: "(?P1 \<union> ?H) \<noteq> {} \<Longrightarrow> Max (?P1 \<union> ?H) = Max (?P2 \<union> ?H)"
  proof -
    assume ne: "(?P1 \<union> ?H) \<noteq> {}"
    show "Max (?P1 \<union> ?H) = Max (?P2 \<union> ?H)"
    proof (cases "?H = {}")
      case HE: True
      have p1: "?P1 \<noteq> {}" using ne HE by blast
      show ?thesis unfolding HE using mx[OF p1] by simp
    next
      case Hne: False
      show ?thesis
      proof (cases "?P1 = {}")
        case PE: True
        have P2E: "?P2 = {}" by (rule fwd[OF PE])
        show ?thesis unfolding PE P2E by simp
      next
        case P1ne: False
        have P2ne: "?P2 \<noteq> {}"
        proof (rule notI)
          assume Z: "?P2 = {}"
          have "?P1 = {}" by (rule bwd[OF Z])
          with P1ne show False by simp
        qed
        have e1: "Max (?P1 \<union> ?H) = max (Max ?P1) (Max ?H)"
          by (rule Max_Un[OF f1 P1ne fH Hne])
        have e2: "Max (?P2 \<union> ?H) = max (Max ?P2) (Max ?H)"
          by (rule Max_Un[OF f2 P2ne fH Hne])
        show ?thesis unfolding e1 e2 using mx[OF P1ne] by simp
      qed
    qed
  qed
  text \<open>The two premises are stated in the EXACT instantiated shape and rewritten by \<open>u1\<close>,
    \<open>u2\<close> before the citation.  Handing them to \<open>simp_all\<close> as side conditions does not
    work: the simpset rewrites \<open>mxU\<close>'s own premise using \<open>empU\<close> and then the fact no
    longer matches the subgoal it was meant to discharge.\<close>
  have e': "({g \<in> set (pseq1 @ tps_holes t). g < s} = {})
          = ({g \<in> set (pseq2 @ tps_holes t). g < s} = {})"
    unfolding u1 u2 by (rule empU)
  have m': "{g \<in> set (pseq1 @ tps_holes t). g < s} \<noteq> {}
              \<Longrightarrow> Max {g \<in> set (pseq1 @ tps_holes t). g < s}
                  = Max {g \<in> set (pseq2 @ tps_holes t). g < s}"
    unfolding u1 u2 by (rule mxU)
  show ?thesis
    unfolding rget_anti_sequence_fut_def
    by (rule get_anti_sequence_Future_max_cong[OF e' m'])
qed

text \<open>\<^bold>\<open>The mathematical content, and the premise it turns on.\<close>  At an anchor at or above
  the collection floor the greatest verdict below the anchor SURVIVES collection.  Either it is at or
  above the floor, in which case the reach-aware rule keeps it outright; or it is below the floor,
  and then -- because the anchor is at or above the floor and nothing lies strictly between the
  greatest element and the anchor -- nothing lies strictly between it and the floor either, which is
  exactly the second disjunct of the rule.  The counterexample above is the case
  \<open>s < m\<close>, where the second reading fails because a verdict may sit in \<open>[s, m)\<close>.\<close>

lemma reach_pseq_below_anchor_cong:
  assumes inv:  "set pseq = {k. (a, k) \<in> A \<and> (m \<le> k \<or> \<not> (\<exists>j. (a, j) \<in> A \<and> k < j \<and> j < m))}"
      and full: "set pseqF = {k. (a, k) \<in> A}"
      and anch: "m \<le> s"
  shows "({g \<in> set pseq. g < s} = {}) = ({g \<in> set pseqF. g < s} = {})
       \<and> ({g \<in> set pseq. g < s} \<noteq> {}
            \<longrightarrow> Max {g \<in> set pseq. g < s} = Max {g \<in> set pseqF. g < s})"
proof -
  let ?P = "{g \<in> set pseq. g < s}"
  let ?F = "{g \<in> set pseqF. g < s}"
  have PF: "?P \<subseteq> ?F" using inv full by auto
  have finF: "finite ?F" by (rule finite_subset[of _ "set pseqF"]) auto
  have finP: "finite ?P" by (rule finite_subset[of _ "set pseq"]) auto
  have topin: "?F \<noteq> {} \<Longrightarrow> Max ?F \<in> ?P"
  proof -
    assume ne: "?F \<noteq> {}"
    have MF: "Max ?F \<in> ?F" by (rule Max_in[OF finF ne])
    have MA: "(a, Max ?F) \<in> A" using MF full by auto
    have MS: "Max ?F < s" using MF by auto
    have cond: "m \<le> Max ?F \<or> \<not> (\<exists>j. (a, j) \<in> A \<and> Max ?F < j \<and> j < m)"
    proof (cases "m \<le> Max ?F")
      case True thus ?thesis by blast
    next
      case False
      have "\<not> (\<exists>j. (a, j) \<in> A \<and> Max ?F < j \<and> j < m)"
      proof
        assume "\<exists>j. (a, j) \<in> A \<and> Max ?F < j \<and> j < m"
        then obtain j where jA: "(a, j) \<in> A" and jgt: "Max ?F < j" and jlt: "j < m" by blast
        have jls: "j < s" using jlt anch by simp
        have jF: "j \<in> ?F" using jA jls full by auto
        have "j \<le> Max ?F" by (rule Max_ge[OF finF jF])
        thus False using jgt by simp
      qed
      thus ?thesis by blast
    qed
    have "Max ?F \<in> set pseq" unfolding inv using MA cond by simp
    thus "Max ?F \<in> ?P" using MS by simp
  qed
  have emp: "(?P = {}) = (?F = {})"
  proof
    assume PE: "?P = {}"
    show "?F = {}"
    proof (rule ccontr)
      assume "?F \<noteq> {}"
      hence "Max ?F \<in> ?P" by (rule topin)
      thus False using PE by blast
    qed
  next
    assume "?F = {}" thus "?P = {}" using PF by blast
  qed
  have mxc: "?P \<noteq> {} \<longrightarrow> Max ?P = Max ?F"
  proof
    assume ne: "?P \<noteq> {}"
    have neF: "?F \<noteq> {}"
    proof (rule notI)
      assume Z: "?F = {}"
      have "?P = {}" using Z PF by blast
      with ne show False by simp
    qed
    have le: "Max ?P \<le> Max ?F" by (rule Max_mono[OF PF ne finF])
    have ge: "Max ?F \<le> Max ?P" by (rule Max_ge[OF finP topin[OF neF]])
    show "Max ?P = Max ?F" using le ge by simp
  qed
  show ?thesis using emp mxc by blast
qed

text \<open>The two helper congruences, and the guards are where the active/parked asymmetry shows.  The
  parked helper's guard is about REACH only, so its anchor obligation is discharged by
  \<open>wf_Sats Temporal.Future\<close>'s own \<open>m \<le> beta_tp\<close> conjunct.  The sat helper's guard
  has the extra disjunct \<open>lowest_tp sat < mval\<close>, and that disjunct is what stands in for the
  \<open>m \<le> lowest_tp\<close> the invariant does NOT provide.\<close>

lemma ranti_pseq_fn_sat_fut_pseq_cong:
  assumes g: "\<not> (lowest_tp sat < mval \<or> Suc (tps_top t) < lowest_tp sat)
                \<Longrightarrow> rget_anti_sequence_fut pseq1 t (lowest_tp sat)
                    = rget_anti_sequence_fut pseq2 t (lowest_tp sat)"
  shows "ranti_pseq_fn_sat_fut mval sat pseq1 t = ranti_pseq_fn_sat_fut mval sat pseq2 t"
proof (cases "lowest_tp sat < mval \<or> Suc (tps_top t) < lowest_tp sat")
  case True
  thus ?thesis by (simp add: ranti_pseq_fn_sat_fut_eq)
next
  case False
  show ?thesis using g[OF False] False by (simp add: ranti_pseq_fn_sat_fut_eq)
qed

lemma ranti_pseq_fn_seq_fut_pseq_cong:
  assumes g: "\<not> Suc (tps_top t) < beta_tp sv
                \<Longrightarrow> rget_anti_sequence_fut pseq1 t (beta_tp sv)
                    = rget_anti_sequence_fut pseq2 t (beta_tp sv)"
  shows "ranti_pseq_fn_seq_fut sv pseq1 t = ranti_pseq_fn_seq_fut sv pseq2 t"
proof (cases "Suc (tps_top t) < beta_tp sv")
  case True
  thus ?thesis by (simp add: ranti_pseq_fn_seq_fut_eq)
next
  case False
  show ?thesis using g[OF False] False by (simp add: ranti_pseq_fn_seq_fut_eq)
qed

text \<open>The Future twin of \<open>neg_comp_res_pseq_cong\<close>  (prefix development), which is
  stated at \<^const>\<open>Temporal.Past\<close> only and so is not citable here.\<close>

lemma rneg_comp_res_fut_pseq_cong:
  assumes A: "\<forall>s\<in>set (active sats). ranti_pseq_fn_sat_fut mval s pseq1 t = ranti_pseq_fn_sat_fut mval s pseq2 t"
      and P: "\<forall>sv\<in>set (parked sats). ranti_pseq_fn_seq_fut sv pseq1 t = ranti_pseq_fn_seq_fut sv pseq2 t"
  shows "rneg_comp_res_fut mval sats obs I pseq1 t = rneg_comp_res_fut mval sats obs I pseq2 t"
proof -
  have mA: "map (\<lambda>s. ranti_pseq_fn_sat_fut mval s pseq1 t) (active sats)
          = map (\<lambda>s. ranti_pseq_fn_sat_fut mval s pseq2 t) (active sats)"
    by (rule map_cong[OF refl]) (use A in blast)
  have mP: "map (\<lambda>sv. ranti_pseq_fn_seq_fut sv pseq1 t) (parked sats)
          = map (\<lambda>sv. ranti_pseq_fn_seq_fut sv pseq2 t) (parked sats)"
    by (rule map_cong[OF refl]) (use P in blast)
  show ?thesis unfolding rneg_comp_res_fut_eq mA mP ..
qed


section \<open>The alpha-claim branch, Future mode\<close>

text \<open>The one-line lift of the \<open>_extend\<close> assembly onto the operator's own fork, exactly as
  \<open>wf_Sats_Past_rneg_comp_res_extend\<close>  (NegTemporal.thy) does in the Past.\<close>

lemma wf_Sats_Future_rneg_comp_res_extend:
  assumes wfobs:   "wf_obs_seq obs"
      and wf:      "wf_Sats Temporal.Future m proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v sats"
      and amax:    "active_seq_maximal_fut proj (absent (set_of ta) ooov\<alpha>) v sats"
      and inv:     "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and sub:     "set_of ta \<subseteq> set_of ta'"
      and mlew:    "mval \<le> hull_of ta"
      and inv_i':  "set pseq_i' = {k. (proj v, k) \<in> absent (set_of ta') ooov\<alpha>}"
      and dist_i': "distinct pseq_i'"
  shows "wf_Sats Temporal.Future m proj I obs (absent (set_of ta') ooov\<alpha>) ooov\<beta> v
           (fst (rneg_comp_res_fut mval sats obs I pseq ta'))"
  unfolding rneg_comp_res_fut_eq
  by (rule wf_Sats_update_sats_time_fut_live_extend[OF wfobs wf amax inv sub mlew inv_i' dist_i'])

text \<open>\<^bold>\<open>And the same at the COLLECTED break list, with the swap done at the level the
  refutation licenses.\<close>  Two premises replace the Past's \<open>aalive\<close>/\<open>palive\<close> pair:
  \<open>mlo : m \<le> mval\<close> covers the active half through the helper's own guard, and the parked
  half is covered by \<open>wf_Sats Temporal.Future\<close> itself.  \<open>mhi : mval \<le> hull_of ta\<close>
  is the premise the maximality leaf already demanded, unchanged; both hold at this operator's
  frontier, which is a prefix floor over \<^const>\<open>hull_of\<close> by construction.\<close>

lemma wf_Sats_Future_rneg_comp_res_extend_gc:
  assumes wfobs:    "wf_obs_seq obs"
      and wf:       "wf_Sats Temporal.Future m proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v sats"
      and amax:     "active_seq_maximal_fut proj (absent (set_of ta) ooov\<alpha>) v sats"
      and invreach: "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> (m \<le> k \<or> \<not> (\<exists>j. (proj v, j) \<in> ooov\<alpha> \<and> k < j \<and> j < m))}"
      and mlo:      "m \<le> mval"
      and mhi:      "mval \<le> hull_of ta"
      and sub:      "set_of ta \<subseteq> set_of ta'"
  shows "wf_Sats Temporal.Future m proj I obs (absent (set_of ta') ooov\<alpha>) ooov\<beta> v
           (fst (rneg_comp_res_fut mval sats obs I pseq ta'))"
proof -
  have finA: "finite {k. (proj v, k) \<in> ooov\<alpha>}"
  proof (rule finite_subset[of _ "set pseq \<union> {0..<m}"])
    show "{k. (proj v, k) \<in> ooov\<alpha>} \<subseteq> set pseq \<union> {0..<m}"
    proof
      fix k assume "k \<in> {k. (proj v, k) \<in> ooov\<alpha>}"
      hence kA: "(proj v, k) \<in> ooov\<alpha>" by simp
      show "k \<in> set pseq \<union> {0..<m}"
      proof (cases "m \<le> k")
        case True
        have "k \<in> set pseq" unfolding invreach using kA True by simp
        thus ?thesis by simp
      next
        case False thus ?thesis by simp
      qed
    qed
  qed simp
  define pseqF where "pseqF = sorted_list_of_set {k. (proj v, k) \<in> ooov\<alpha>}"
  have setF: "set pseqF = {k. (proj v, k) \<in> ooov\<alpha>}" unfolding pseqF_def using finA by simp
  have cong_anchor: "\<And>s. m \<le> s \<Longrightarrow>
      rget_anti_sequence_fut pseq ta' s = rget_anti_sequence_fut pseqF ta' s"
  proof -
    fix s :: nat assume ms: "m \<le> s"
    have C: "({g \<in> set pseq. g < s} = {}) = ({g \<in> set pseqF. g < s} = {})
           \<and> ({g \<in> set pseq. g < s} \<noteq> {}
                \<longrightarrow> Max {g \<in> set pseq. g < s} = Max {g \<in> set pseqF. g < s})"
      by (rule reach_pseq_below_anchor_cong[OF invreach setF ms])
    have e: "({g \<in> set pseq. g < s} = {}) = ({g \<in> set pseqF. g < s} = {})"
      by (rule conjunct1[OF C])
    have mxx: "{g \<in> set pseq. g < s} \<noteq> {}
                 \<Longrightarrow> Max {g \<in> set pseq. g < s} = Max {g \<in> set pseqF. g < s}"
      using conjunct2[OF C] by blast
    show "rget_anti_sequence_fut pseq ta' s = rget_anti_sequence_fut pseqF ta' s"
      by (rule rget_anti_sequence_fut_pseq_cong[OF e mxx])
  qed
  have eq: "rneg_comp_res_fut mval sats obs I pseq ta' = rneg_comp_res_fut mval sats obs I pseqF ta'"
  proof (rule rneg_comp_res_fut_pseq_cong)
    show "\<forall>s\<in>set (active sats).
            ranti_pseq_fn_sat_fut mval s pseq ta' = ranti_pseq_fn_sat_fut mval s pseqF ta'"
    proof
      fix s assume s: "s \<in> set (active sats)"
      have g: "\<not> (lowest_tp s < mval \<or> Suc (tps_top ta') < lowest_tp s)
                 \<Longrightarrow> rget_anti_sequence_fut pseq ta' (lowest_tp s)
                     = rget_anti_sequence_fut pseqF ta' (lowest_tp s)"
      proof -
        assume ng: "\<not> (lowest_tp s < mval \<or> Suc (tps_top ta') < lowest_tp s)"
        have "mval \<le> lowest_tp s" using ng by simp
        hence "m \<le> lowest_tp s" using mlo by simp
        thus "rget_anti_sequence_fut pseq ta' (lowest_tp s)
              = rget_anti_sequence_fut pseqF ta' (lowest_tp s)" by (rule cong_anchor)
      qed
      show "ranti_pseq_fn_sat_fut mval s pseq ta' = ranti_pseq_fn_sat_fut mval s pseqF ta'"
        by (rule ranti_pseq_fn_sat_fut_pseq_cong[OF g])
    qed
    show "\<forall>sv\<in>set (parked sats).
            ranti_pseq_fn_seq_fut sv pseq ta' = ranti_pseq_fn_seq_fut sv pseqF ta'"
    proof
      fix sv assume sv: "sv \<in> set (parked sats)"
      have mb: "m \<le> beta_tp sv" using wf sv by (simp add: wf_Sats_Future_def)
      have g: "\<not> Suc (tps_top ta') < beta_tp sv
                 \<Longrightarrow> rget_anti_sequence_fut pseq ta' (beta_tp sv)
                     = rget_anti_sequence_fut pseqF ta' (beta_tp sv)"
        using cong_anchor[OF mb] by simp
      show "ranti_pseq_fn_seq_fut sv pseq ta' = ranti_pseq_fn_seq_fut sv pseqF ta'"
        by (rule ranti_pseq_fn_seq_fut_pseq_cong[OF g])
    qed
  qed
  define pi' where "pi' = absent_list proj v ooov\<alpha> ta'"
  have inv_i': "set pi' = {k. (proj v, k) \<in> absent (set_of ta') ooov\<alpha>}"
    unfolding pi'_def by (rule set_absent_list)
  have dist_i': "distinct pi'" unfolding pi'_def by (rule distinct_absent_list)
  show ?thesis unfolding eq
    by (rule wf_Sats_Future_rneg_comp_res_extend[OF wfobs wf amax setF sub mhi inv_i' dist_i'])
qed

text \<open>\<^bold>\<open>And the invariant itself, across the alpha claim.\<close>  The transcription of
  \<open>rwf_negi_gc_rneg_compute_results_adv\<close>  (NegTemporal.thy) at
  \<^const>\<open>Temporal.Future\<close>: the \<open>pseq\<close> conjunct is untouched -- a claim adds no alpha
  verdicts and does not move the collection floor, so the reach-aware set is literally the same set --
  and the per-beta step is the \<open>_gc\<close> bridge above.  Only \<open>seqmax\<close> is needed, not the
  parked twin: \<open>wf_Sats_update_sats_time_fut_live_extend\<close> asks for active maximality alone.\<close>

lemma rwf_negi_gc_rneg_compute_results_adv_fut:
  assumes wf:      "rwf_negi_gc Temporal.Future m dn ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs
                      back_index sats_seqs"
      and seqmax:  "\<forall>\<alpha>_key inner pseq \<beta>_key sats.
                      sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow>
                      active_seq_maximal_fut proj (absent (set_of (dn (1 :: 2))) ooov\<alpha>) \<beta>_key sats"
      and mlo:     "m \<le> mval"
      and mhi:     "mval \<le> hull_of (dn (1 :: 2))"
      and sub:     "set_of (dn (1 :: 2)) \<subseteq> set_of (dn' (1 :: 2))"
      and Sobs: "wf_obs_seq obs"
  shows "rwf_negi_gc Temporal.Future m dn' ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs back_index
           (fst (rneg_compute_results_fut mval obs I (dn' (1 :: 2)) back_index sats_seqs))"
proof -
  let ?ss' = "fst (rneg_compute_results_fut mval obs I (dn' (1 :: 2)) back_index sats_seqs)"
  let ?R = "\<lambda>\<alpha>_key. {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> i < j \<and> j < m))}"
  from wf[unfolded rwf_negi_gc_Future_unfold]
  have S3: "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)"
   and S5: "attrs (1 :: 2) = fv_tra \<alpha>" and S6: "attrs (2 :: 2) = fv_tra \<beta>"
   and BI1: "\<forall>(a, bs)\<in>set back_index. \<forall>b\<in>set bs. a = proj b"
   and DBA: "distinct (back_index_all_\<alpha> back_index)" by blast+
  from wf[unfolded rwf_negi_gc_Future_unfold] have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
          wf_Sats Temporal.Future m proj I obs (absent (set_of (dn (1 :: 2))) ooov\<alpha>) ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
        \<and> (set pseq = ?R \<alpha>_key)
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> ?R \<alpha>_key = {}"
    by meson
  have PK': "\<forall>\<alpha>_key \<beta>_key. case ?ss' \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
          wf_Sats Temporal.Future m proj I obs (absent (set_of (dn' (1 :: 2))) ooov\<alpha>) ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
        \<and> (set pseq = ?R \<alpha>_key)
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> ?R \<alpha>_key = {}"
  proof (intro allI)
    fix \<alpha>_key \<beta>_key
    show "case ?ss' \<alpha>_key of
        Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
          Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
            wf_Sats Temporal.Future m proj I obs (absent (set_of (dn' (1 :: 2))) ooov\<alpha>) ooov\<beta> \<beta>_key sats
        | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
          \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
          \<and> (set pseq = ?R \<alpha>_key)
      | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> ?R \<alpha>_key = {}"
    proof (cases "sats_seqs \<alpha>_key")
      case None
      have nbi: "\<alpha>_key \<notin> fst ` set back_index"
       and empty\<alpha>: "?R \<alpha>_key = {}"
        using PKin[rule_format, of \<alpha>_key \<beta>_key] None by auto
      have ssN: "?ss' \<alpha>_key = None" using nbi by (simp add: rneg_compute_results_fut_dom)
      show ?thesis using ssN nbi empty\<alpha> by simp
    next
      case (Some a)
      obtain inner pseq where sq: "sats_seqs \<alpha>_key = Some (inner, pseq)"
        using Some by (cases a) auto
      have vkey: "distinct pseq \<and> (case inner \<beta>_key of
          Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
            wf_Sats Temporal.Future m proj I obs (absent (set_of (dn (1 :: 2))) ooov\<alpha>) ooov\<beta> \<beta>_key sats
        | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
          \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
          \<and> (set pseq = ?R \<alpha>_key)"
        using PKin[rule_format, of \<alpha>_key \<beta>_key] sq by simp
      have m\<alpha>: "\<alpha>_key \<in> fst ` set back_index" using vkey by simp
      have domin: "set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner" using vkey by simp
      have pseqreach: "set pseq = ?R \<alpha>_key" using vkey by simp
      define inn where "inn = map_of (zip (back_index_all_\<beta> \<alpha>_key back_index)
              (map (\<lambda>\<beta>. fst (case inner \<beta> of None \<Rightarrow> (Sats [] [], [])
                              | Some sats \<Rightarrow> rneg_comp_res_fut mval sats obs I pseq (dn' (1 :: 2))))
                   (back_index_all_\<beta> \<alpha>_key back_index)))"
      have look: "?ss' \<alpha>_key = Some (inn, pseq)"
        unfolding inn_def
        by (rule rneg_compute_results_fut_lookup[where sats_seqs = sats_seqs and \<alpha>_key = \<alpha>_key
                   and obs' = obs and I = I and t = "dn' (1 :: 2)", OF sq m\<alpha>])
      have dominn: "dom inn = set (back_index_all_\<beta> \<alpha>_key back_index)"
        by (auto simp: inn_def map_of_zip_map dom_def split: if_splits)
      have innerc: "case inn \<beta>_key of
          Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
            wf_Sats Temporal.Future m proj I obs (absent (set_of (dn' (1 :: 2))) ooov\<alpha>) ooov\<beta> \<beta>_key sats
        | None \<Rightarrow> True"
      proof (cases "\<beta>_key \<in> set (back_index_all_\<beta> \<alpha>_key back_index)")
        case True
        have bindom: "\<beta>_key \<in> dom inner" using True domin by simp
        then obtain sats0 where issome: "inner \<beta>_key = Some sats0" by auto
        have iv: "inn \<beta>_key = Some (fst (rneg_comp_res_fut mval sats0 obs I pseq (dn' (1 :: 2))))"
          unfolding inn_def using True issome by (simp add: map_of_zip_map)
        have \<beta>in: "\<beta>_key \<in> fst ` ooov\<beta>" and p\<beta>: "\<alpha>_key = proj \<beta>_key"
          and wfs: "wf_Sats Temporal.Future m proj I obs (absent (set_of (dn (1 :: 2))) ooov\<alpha>)
                      ooov\<beta> \<beta>_key sats0"
          using vkey issome by (auto split: option.splits)
        have amx: "active_seq_maximal_fut proj (absent (set_of (dn (1 :: 2))) ooov\<alpha>) \<beta>_key sats0"
          using seqmax sq issome by blast
        have iv2: "set pseq = {k. (proj \<beta>_key, k) \<in> ooov\<alpha>
                     \<and> (m \<le> k \<or> \<not> (\<exists>j. (proj \<beta>_key, j) \<in> ooov\<alpha> \<and> k < j \<and> j < m))}"
          using pseqreach p\<beta> by simp
        have wfnew: "wf_Sats Temporal.Future m proj I obs (absent (set_of (dn' (1 :: 2))) ooov\<alpha>)
                       ooov\<beta> \<beta>_key (fst (rneg_comp_res_fut mval sats0 obs I pseq (dn' (1 :: 2))))"
          by (rule wf_Sats_Future_rneg_comp_res_extend_gc[OF Sobs wfs amx iv2 mlo mhi sub])
        show ?thesis unfolding iv using \<beta>in p\<beta> wfnew by simp
      next
        case False
        have "inn \<beta>_key = None" unfolding inn_def using False by (simp add: map_of_zip_map)
        thus ?thesis by simp
      qed
      have "distinct pseq \<and> (case inn \<beta>_key of
          Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
            wf_Sats Temporal.Future m proj I obs (absent (set_of (dn' (1 :: 2))) ooov\<alpha>) ooov\<beta> \<beta>_key sats
        | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
          \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inn
          \<and> (set pseq = ?R \<alpha>_key)"
        using vkey innerc m\<alpha> dominn pseqreach by simp
      thus ?thesis unfolding look by simp
    qed
  qed
  have OLDdt: "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> m \<le> j \<longrightarrow>
       (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats)"
    using wf[unfolded rwf_negi_gc_Future_unfold] by meson
  have NEW': "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> m \<le> j \<longrightarrow>
       (\<exists>inner pseq sats. ?ss' (proj b) = Some (inner, pseq) \<and> inner b = Some sats)"
  proof (intro allI impI, elim conjE)
    fix b j assume bj: "(b, j) \<in> ooov\<beta>" and aj: "m \<le> j"
    from OLDdt bj aj obtain inner_b pseq_b sats_b where
      sqb: "sats_seqs (proj b) = Some (inner_b, pseq_b)" and innb: "inner_b b = Some sats_b" by blast
    have m\<alpha>b: "proj b \<in> fst ` set back_index" using PKin[rule_format, of "proj b" b] sqb by simp
    have domb: "set (back_index_all_\<beta> (proj b) back_index) = dom inner_b"
      using PKin[rule_format, of "proj b" b] sqb by simp
    have bin: "b \<in> set (back_index_all_\<beta> (proj b) back_index)" using innb domb by auto
    define inn_b where "inn_b = map_of (zip (back_index_all_\<beta> (proj b) back_index)
            (map (\<lambda>\<beta>. fst (case inner_b \<beta> of None \<Rightarrow> (Sats [] [], [])
                            | Some sats \<Rightarrow> rneg_comp_res_fut mval sats obs I pseq_b (dn' (1 :: 2))))
                 (back_index_all_\<beta> (proj b) back_index)))"
    have look_b: "?ss' (proj b) = Some (inn_b, pseq_b)"
      unfolding inn_b_def
      by (rule rneg_compute_results_fut_lookup[where sats_seqs = sats_seqs and \<alpha>_key = "proj b"
                 and obs' = obs and I = I and t = "dn' (1 :: 2)", OF sqb m\<alpha>b])
    have "inn_b b = Some (fst (case inner_b b of None \<Rightarrow> (Sats [] [], [])
                                | Some sats \<Rightarrow> rneg_comp_res_fut mval sats obs I pseq_b (dn' (1 :: 2))))"
      unfolding inn_b_def using bin by (simp add: map_of_zip_map)
    hence "inn_b b \<noteq> None" by simp
    then obtain sats' where "inn_b b = Some sats'" by auto
    thus "\<exists>inner pseq sats. ?ss' (proj b) = Some (inner, pseq) \<and> inner b = Some sats"
      using look_b by blast
  qed
  show ?thesis unfolding rwf_negi_gc_Future_unfold
    using S3 S5 S6 BI1 DBA PK' NEW' by meson
qed

end
