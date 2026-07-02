theory NegativeSince
  imports
    NegativeTemporal
begin

primcorec neg_since_op :: "(2 \<Rightarrow> tp) \<Rightarrow> ('a list \<Rightarrow> 'a list) \<Rightarrow> Interval.\<I> \<Rightarrow> obs_seq \<Rightarrow> (2 \<Rightarrow> nat list) \<Rightarrow> ('a list \<times> 'a list list) list \<Rightarrow> 'a \<alpha>_\<beta>_mapping \<Rightarrow> 'a binary_operator" where
  "neg_since_op f proj I obs attrs back_index sats_seqs = Op (\<lambda>i. case i of 
     input.Val k i v \<Rightarrow> (if k=1 
      then (let back_index = back_index_add_\<alpha> v back_index
             in ([], neg_since_op f proj I obs attrs back_index (insert_neg_alpha v i obs I back_index sats_seqs))) 
      else (let \<alpha>_key = proj v;
                back_index = back_index_add_\<beta> \<alpha>_key v back_index;
                (sats_seq', output) = insert_neg_beta Temporal.Past \<alpha>_key v i I obs (f 1 - 1) sats_seqs
             in (map (\<lambda>i. output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) output, neg_since_op f proj I obs attrs back_index sats_seq')))
   | input.TS i t \<Rightarrow> 
      let obs' = insert_into_obsseq i t obs; 
          (sats_seqs', output) = neg_compute_results Temporal.Past i obs' I (f 1 - 1) back_index sats_seqs
      in
      (List.maps (\<lambda>(v, is). map (\<lambda>i. output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) output, neg_since_op f proj I obs' attrs back_index sats_seqs')
   | input.Adv k i \<Rightarrow> let f' = f(k := i); m = min (f' 1) (f' 2);
       (sats_seqs', output) = (if k = 1 then
         neg_compute_results Temporal.Past i obs I (i - 1) back_index sats_seqs else (sats_seqs, []));
       output' = List.maps (\<lambda>(v, is). map (\<lambda>i. output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) output; 
       adv = if min (f 1) (f 2) < m then output' @ [output.Adv m] else output';
       (back_index', sats_seqs'') = clean_up_temporal Temporal.Past (m - 1) I obs back_index sats_seqs'
      in (adv, neg_since_op f' proj I obs attrs back_index' sats_seqs''))"

definition NEGSINCE :: "Interval.\<I> \<Rightarrow> obs_seq \<Rightarrow> (2 \<Rightarrow> nat list) \<Rightarrow> nat \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set" where
  \<comment> \<open>negated-since verdict set (dual of SINCE): the inner \<alpha> is REPLACED by confirmed \<alpha>-ABSENCE
     \<dash> every window tp k must be at/below the \<alpha>-frontier \<alpha>f (= f 1 = wm \<alpha> - 1, the last CERTAIN tp)
     AND carry no \<alpha>-verdict.  cf. SINCE in Since.thy.\<close>
  "NEGSINCE I obs attrs \<alpha>f A B =
    {(v, i).
      \<exists>j \<le> i. (v, j) \<in> B \<and>
      (\<forall>k \<in> {j + 1 ..< i + 1}. k < \<alpha>f \<and> (perm_tuple (attrs 2) (attrs 1) v, k) \<notin> A) \<and>
      tp_qualifies I obs j i}"

lemma NEGSINCE_insert_\<alpha>_subset:
  \<comment> \<open>NEGSINCE is ANTI-monotone in \<alpha> (A): adding an \<alpha>-verdict (a break) can only KILL absence-verdicts.\<close>
  "NEGSINCE I obs attrs \<alpha>f (insert (a, m) A) B \<subseteq> NEGSINCE I obs attrs \<alpha>f A B"
  by (auto simp: NEGSINCE_def)

lemma wf_negi_gc_insert_neg_alpha:
  \<comment> \<open>k=1 BREAK preservation for \<open>wf_negi_gc\<close> (frontier m): the \<alpha>-verdict at i \<ge> wm_\<alpha> (\<ge> m, so LIVE) leaves
     \<open>absent_below wm_\<alpha>\<close> and the absence-sats untouched; the LIVE pseq[v] gains i (i live), back_index += v.
     Mirror of \<open>wf_negi_insert_neg_alpha\<close> with the relativised cell / pseq-live / live-\<beta> conjuncts.\<close>
  assumes wf: "wf_negi_gc Temporal.Past m wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
      and wm: "wm_\<alpha> \<le> i"
      and mle: "m \<le> wm_\<alpha>"
  shows "wf_negi_gc Temporal.Past m wm_\<alpha> wm_\<beta> (insert (v, i) ooov\<alpha>) ooov\<beta> \<alpha> \<beta> f proj I obs attrs
           (back_index_add_\<alpha> v back_index) (insert_neg_alpha v i obs I (back_index_add_\<alpha> v back_index) sats_seqs)"
proof -
  let ?\<alpha>' = "insert (v, i) ooov\<alpha>"
  let ?bi' = "back_index_add_\<alpha> v back_index"
  let ?ss' = "insert_neg_alpha v i obs I ?bi' sats_seqs"
  have ab: "absent_below wm_\<alpha> ?\<alpha>' = absent_below wm_\<alpha> ooov\<alpha>"
    using wm by (auto simp: absent_below_def)
  have keys: "fst ` set ?bi' = insert v (fst ` set back_index)"
    by (auto simp: set_back_index_add_\<alpha>)
  have ilive: "live_tp m I obs i" using wm mle by (simp add: live_tp_def)
  from wf[unfolded wf_negi_gc_def]
  have S1: "f 1 = wm_\<alpha>" and S2: "f 2 = wm_\<beta>" and S3: "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)"
   and Sobs: "wf_obs_seq obs" and S5: "attrs 1 = fv_tra \<alpha>" and S6: "attrs 2 = fv_tra \<beta>"
   and S7: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>" and S8: "length (attrs 1) \<le> length (attrs 2)"
   and S9: "distinct (attrs 1)" and S10: "distinct (attrs 2)"
   and BIp: "\<forall>(a, bs)\<in>set back_index. \<forall>b\<in>set bs. a = proj b"
   and dist\<alpha>: "distinct (back_index_all_\<alpha> back_index)" by blast+
  from wf[unfolded wf_negi_gc_def] have SATS: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
       Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
         Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key sats
       | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner \<and> (set pseq = {ia. (\<alpha>_key, ia) \<in> ooov\<alpha> \<and> live_tp m I obs ia})
     | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {ia. (\<alpha>_key, ia) \<in> ooov\<alpha> \<and> live_tp m I obs ia} = {}" by meson
  from wf[unfolded wf_negi_gc_def] have LIVEB: "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> live_tp m I obs j \<longrightarrow> (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats)" by auto
  have c11: "\<forall>(a, bs)\<in>set ?bi'. \<forall>b\<in>set bs. a = proj b"
    using BIp by (auto simp: set_back_index_add_\<alpha> split: if_splits)
  have c14: "distinct (back_index_all_\<alpha> ?bi')"
    by (rule back_index_add_\<alpha>_distinct_all_\<alpha>[OF dist\<alpha>])
  have bb: "\<And>\<alpha>k. back_index_all_\<beta> \<alpha>k ?bi' = back_index_all_\<beta> \<alpha>k back_index"
    by (simp add: back_index_all_\<beta>_add_\<alpha>)
  have SATS': "\<forall>\<alpha>_key \<beta>_key. case ?ss' \<alpha>_key of
       Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
         Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats_live m proj I obs (absent_below wm_\<alpha> ?\<alpha>') ooov\<beta> \<beta>_key sats
       | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set ?bi' \<and> set (back_index_all_\<beta> \<alpha>_key ?bi') = dom inner \<and> (set pseq = {ia. (\<alpha>_key, ia) \<in> ?\<alpha>' \<and> live_tp m I obs ia})
     | None \<Rightarrow> \<alpha>_key \<notin> fst ` set ?bi' \<and> {ia. (\<alpha>_key, ia) \<in> ?\<alpha>' \<and> live_tp m I obs ia} = {}"
  proof (intro allI)
    fix \<alpha>_key \<beta>_key
    note hk = SATS[rule_format, of \<alpha>_key \<beta>_key]
    show "case ?ss' \<alpha>_key of
       Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
         Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats_live m proj I obs (absent_below wm_\<alpha> ?\<alpha>') ooov\<beta> \<beta>_key sats
       | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set ?bi' \<and> set (back_index_all_\<beta> \<alpha>_key ?bi') = dom inner \<and> (set pseq = {ia. (\<alpha>_key, ia) \<in> ?\<alpha>' \<and> live_tp m I obs ia})
     | None \<Rightarrow> \<alpha>_key \<notin> fst ` set ?bi' \<and> {ia. (\<alpha>_key, ia) \<in> ?\<alpha>' \<and> live_tp m I obs ia} = {}"
    proof (cases "\<alpha>_key = v")
      case False
      have ss: "?ss' \<alpha>_key = sats_seqs \<alpha>_key" by (auto simp: insert_neg_alpha_def False split: option.splits)
      have aeq: "{ia. (\<alpha>_key, ia) \<in> ?\<alpha>' \<and> live_tp m I obs ia} = {ia. (\<alpha>_key, ia) \<in> ooov\<alpha> \<and> live_tp m I obs ia}" using False by auto
      have ink: "(\<alpha>_key \<in> fst ` set ?bi') = (\<alpha>_key \<in> fst ` set back_index)" using False keys by auto
      show ?thesis using hk unfolding ss ab aeq ink bb by (auto split: option.splits)
    next
      case True
      show ?thesis
      proof (cases "sats_seqs v")
        case None
        hence ssv: "?ss' \<alpha>_key = Some (Map.empty, [i])" using True by (simp add: insert_neg_alpha_def)
        from hk None True have vbi: "v \<notin> fst ` set back_index" and vempty: "{ia. (v, ia) \<in> ooov\<alpha> \<and> live_tp m I obs ia} = {}" by (simp_all split: option.splits)
        have vnotin: "\<And>ia. (v, ia) \<in> ooov\<alpha> \<Longrightarrow> \<not> live_tp m I obs ia" using vempty by blast
        have va: "{ia. (v, ia) \<in> ?\<alpha>' \<and> live_tp m I obs ia} = {i}" using ilive vnotin by auto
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
        with True Some have ssv: "?ss' \<alpha>_key = Some (inner, List.insert i pseq)" by (simp add: insert_neg_alpha_def)
        from hk Some p True
        have old_v: "distinct pseq \<and> (case inner \<beta>_key of
            Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> v = proj \<beta>_key \<and> wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key sats
          | None \<Rightarrow> True) \<and> v \<in> fst ` set back_index \<and> set (back_index_all_\<beta> v back_index) = dom inner \<and> (set pseq = {ia. (v, ia) \<in> ooov\<alpha> \<and> live_tp m I obs ia})"
          by (simp split: option.splits)
        have seteq: "set (List.insert i pseq) = {ia. (v, ia) \<in> ?\<alpha>' \<and> live_tp m I obs ia}" using old_v ilive by auto
        have di: "distinct (List.insert i pseq)" using old_v by (cases "i \<in> set pseq") (auto simp: List.insert_def)
        show ?thesis using True ssv keys seteq di old_v unfolding ab bb by (auto split: option.splits)
      qed
    qed
  qed  have LIVEB': "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> (if Temporal.Past = Temporal.Future then m \<le> j else live_tp m I obs j) \<longrightarrow> (\<exists>inner pseq sats. ?ss' (proj b) = Some (inner, pseq) \<and> inner b = Some sats)"
  proof (intro allI impI)
    fix b j assume A: "(b, j) \<in> ooov\<beta> \<and> (if Temporal.Past = Temporal.Future then m \<le> j else live_tp m I obs j)"
    have "(b, j) \<in> ooov\<beta> \<and> live_tp m I obs j" using A by simp
    then obtain inner pseq sats where old: "sats_seqs (proj b) = Some (inner, pseq)" and ib: "inner b = Some sats" using LIVEB by blast
    show "\<exists>inner pseq sats. ?ss' (proj b) = Some (inner, pseq) \<and> inner b = Some sats"
    proof (cases "proj b = v")
      case False
      hence "?ss' (proj b) = sats_seqs (proj b)" by (auto simp: insert_neg_alpha_def split: option.splits)
      thus ?thesis using old ib by auto
    next
      case True
      with old have "sats_seqs v = Some (inner, pseq)" by simp
      hence "?ss' (proj b) = Some (inner, List.insert i pseq)" using True by (simp add: insert_neg_alpha_def)
      thus ?thesis using ib by auto
    qed
  qed
  show ?thesis unfolding wf_negi_gc_def
    using S1 S2 S3 Sobs S5 S6 S7 S8 S9 S10 c11 c14 SATS' LIVEB' by meson
qed

lemma get_anti_sequence_Past_le:  \<comment> \<open>the absence-run top never exceeds the frontier e (= wm \<alpha> − 1)\<close>
  "get_anti_sequence Temporal.Past gaps s e \<le> max s e"
  by (auto simp: get_anti_sequence_def Let_def max_def)

lemma get_anti_sequence_Past_floor:
  \<comment> \<open>clamp (2026-06-28): run-top never below the anchor s \<Longrightarrow> range [s, run-top] never backward\<close>
  "s \<le> get_anti_sequence Temporal.Past gaps s e"
  by (simp add: get_anti_sequence_def Let_def)

lemma get_anti_sequence_Past_no_break:
  \<comment> \<open>no \<alpha>-break (gap) lies in the run window (s, seq_end]\<close>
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
  \<comment> \<open>completeness: any q below the frontier whose window (s,q] is break-free is reached by the run\<close>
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
  \<comment> \<open>maximality of the absence run: either it reaches the frontier (e \<le> result) or its successor is
     an \<alpha>-break (result+1 \<in> gaps).  With e = wm \<alpha> − 1 and gaps the \<alpha>-points (set pseq = {k. (proj v,k)\<in>ooov\<alpha>}),
     this gives active/parked_seq_maximal w.r.t. absent_below wm \<alpha> ooov\<alpha> (the seqmax/pseqmax needed for
     wf_Sats_update_sats_time, supplied for free by the anti-sequence construction).\<close>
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
  \<comment> \<open>re-anti-sequencing an active sat is a no-op when its seq is already maximal (= get_anti_sequence):
     under wf_Sat (run \<subseteq> absent_below) + active_seq_maximal, seq s = get_anti_sequence, so anti_pseq_fn_sat = id.\<close>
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
  \<comment> \<open>re-anti-sequencing a parked Seq is a no-op when its sequence is already maximal (= get_anti_sequence):
     anti_pseq_fn_seq REPLACES sequence, so we need both \<le> (via no_break+maximality) and \<ge> (via _complete / _floor).\<close>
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

lemma anti_pseq_fn_sat_extend_maximal:
  \<comment> \<open>Adv frontier-extend dual of \<open>anti_pseq_fn_sat_idem\<close>: re-anti-sequencing an active sat to the
     ADVANCED frontier \<open>i - 1\<close> (\<open>i \<ge> wm_\<alpha>\<close>) yields a seq maximal w.r.t. the GROWN absence region
     \<open>absent_below i\<close> \<dash> its successor is an \<alpha>-break or reaches the new frontier.\<close>
  assumes wfs: "wf_Sat Temporal.Past proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v s"
      and inv: "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and le:  "wm_\<alpha> \<le> i"
  shows "(proj v, seq (anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) + 1) \<notin> absent_below i ooov\<alpha>"
proof -
  let ?g = "get_anti_sequence Temporal.Past pseq (highest_tp s) (i - 1)"
  have seqeq: "seq (anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) = max (seq s) ?g"
    by (cases s) (simp add: anti_pseq_fn_sat_def Let_def)
  have runabs: "\<forall>k \<in> {highest_tp s + 1 .. seq s}. (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>"
    using wfs by (auto simp: wf_Sat_def wf_Sat_pre_def)
  have nb: "\<And>k. highest_tp s < k \<Longrightarrow> k \<le> seq s \<Longrightarrow> k \<notin> set pseq"
  proof -
    fix k assume "highest_tp s < k" "k \<le> seq s"
    hence "(proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>" using runabs by auto
    thus "k \<notin> set pseq" using inv by (auto simp: absent_below_def)
  qed
  have "i - 1 \<le> ?g \<or> ?g + 1 \<in> set pseq" by (rule get_anti_sequence_Past_maximal)
  thus ?thesis
  proof
    assume "i - 1 \<le> ?g"
    hence "i \<le> max (seq s) ?g + 1" by linarith
    thus ?thesis using seqeq by (simp add: absent_below_def)
  next
    assume gbreak: "?g + 1 \<in> set pseq"
    show ?thesis
    proof (cases "seq s \<le> ?g")
      case True
      hence "max (seq s) ?g = ?g" by simp
      thus ?thesis using seqeq gbreak inv by (simp add: absent_below_def)
    next
      case False
      hence gs: "?g < seq s" by simp
      have "i \<le> seq s"
      proof (rule ccontr)
        assume "\<not> i \<le> seq s"
        hence qe: "seq s \<le> i - 1" by simp
        have "seq s \<le> ?g" by (rule get_anti_sequence_Past_complete[OF nb qe])
        thus False using gs by simp
      qed
      hence "i \<le> max (seq s) ?g + 1" by linarith
      thus ?thesis using seqeq by (simp add: absent_below_def)
    qed
  qed
qed

lemma anti_pseq_fn_sat_extend_run:
  \<comment> \<open>the re-anchored active run \<open>(highest_tp, seq']\<close> stays inside the GROWN absence region
     \<open>absent_below i\<close>: the old run is \<subseteq> \<open>absent_below wm_\<alpha> \<subseteq> absent_below i\<close>, the extension is
     break-free (\<open>get_anti_sequence_Past_no_break\<close>) and below \<open>i\<close>; if \<open>highest_tp \<ge> i\<close> the run is empty.\<close>
  assumes wfs: "wf_Sat Temporal.Past proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v s"
      and inv: "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and le:  "wm_\<alpha> \<le> i"
  shows "\<forall>k \<in> {highest_tp s + 1 .. seq (anti_pseq_fn_sat Temporal.Past s pseq (i - 1))}.
           (proj v, k) \<in> absent_below i ooov\<alpha>"
proof -
  let ?g = "get_anti_sequence Temporal.Past pseq (highest_tp s) (i - 1)"
  let ?G = "max (seq s) ?g"
  have seqeq: "seq (anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) = ?G"
    by (cases s) (simp add: anti_pseq_fn_sat_def Let_def)
  have htp_le: "highest_tp s \<le> seq s" using wfs by (auto simp: wf_Sat_def wf_Sat_pre_def)
  have runabs: "\<forall>k \<in> {highest_tp s + 1 .. seq s}. (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>"
    using wfs by (auto simp: wf_Sat_def wf_Sat_pre_def)
  have ghi: "?g \<le> max (highest_tp s) (i - 1)" by (rule get_anti_sequence_Past_le)
  have seqs_lt: "highest_tp s < seq s \<Longrightarrow> seq s < wm_\<alpha>"
  proof -
    assume "highest_tp s < seq s"
    hence "(proj v, seq s) \<in> absent_below wm_\<alpha> ooov\<alpha>" using runabs by auto
    thus "seq s < wm_\<alpha>" by (simp add: absent_below_def)
  qed
  have key: "highest_tp s < ?G \<Longrightarrow> ?G < i"
  proof -
    assume hG: "highest_tp s < ?G"
    have ipos: "highest_tp s < i"
    proof (rule ccontr)
      assume "\<not> highest_tp s < i"
      hence hge: "i \<le> highest_tp s" by simp
      have e1: "seq s \<le> highest_tp s"
      proof (rule ccontr)
        assume "\<not> seq s \<le> highest_tp s"
        hence h: "highest_tp s < seq s" by simp
        have "seq s < wm_\<alpha>" by (rule seqs_lt[OF h])
        thus False using h hge le by linarith
      qed
      have im1: "i - 1 \<le> highest_tp s" using hge by linarith
      have e2: "?g \<le> highest_tp s" using ghi im1 by (simp add: max.absorb1)
      have "max (seq s) ?g \<le> highest_tp s" using e1 e2 by simp
      thus False using hG by linarith
    qed
    have slt: "seq s < i"
    proof (cases "highest_tp s < seq s")
      case True from seqs_lt[OF True] le show ?thesis by linarith
    next
      case False from htp_le ipos False show ?thesis by simp
    qed
    have glt: "?g < i"
    proof -
      have "highest_tp s \<le> i - 1" using ipos by linarith
      hence "?g \<le> i - 1" using ghi by (simp add: max_def)
      thus ?thesis using ipos by linarith
    qed
    show "?G < i" using slt glt by simp
  qed
  show ?thesis
  proof
    fix k assume k: "k \<in> {highest_tp s + 1 .. seq (anti_pseq_fn_sat Temporal.Past s pseq (i - 1))}"
    hence k1: "highest_tp s < k" and k2: "k \<le> ?G" using seqeq by auto
    have hG: "highest_tp s < ?G" using k1 k2 by simp
    have lti: "k < i" using key[OF hG] k2 by linarith
    have notA: "(proj v, k) \<notin> ooov\<alpha>"
    proof (cases "k \<le> seq s")
      case True
      from runabs k1 True have "(proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>" by auto
      thus ?thesis by (simp add: absent_below_def)
    next
      case False
      hence kg: "k \<le> ?g" using k2 by simp
      have "k \<notin> set pseq" by (rule get_anti_sequence_Past_no_break[OF k1 kg])
      thus ?thesis using inv by auto
    qed
    show "(proj v, k) \<in> absent_below i ooov\<alpha>" using notA lti by (simp add: absent_below_def)
  qed
qed

lemma anti_pseq_fn_seq_extend_run:
  \<comment> \<open>parked dual of \<open>anti_pseq_fn_sat_extend_run\<close>: the re-anchored parked run \<open>(beta_tp, sequence']\<close>
     (\<open>sequence' = get_anti_sequence \<dots> (i-1)\<close>) stays inside \<open>absent_below i\<close> (break-free + below \<open>i\<close>).\<close>
  assumes inv: "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
  shows "\<forall>k \<in> {beta_tp sv + 1 .. sequence (anti_pseq_fn_seq Temporal.Past sv pseq (i - 1))}.
           (proj v, k) \<in> absent_below i ooov\<alpha>"
proof -
  let ?g = "get_anti_sequence Temporal.Past pseq (beta_tp sv) (i - 1)"
  have seqeq: "sequence (anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) = ?g"
    by (cases sv) (simp add: anti_pseq_fn_seq_def)
  have ghi: "?g \<le> max (beta_tp sv) (i - 1)" by (rule get_anti_sequence_Past_le)
  show ?thesis
  proof
    fix k assume k: "k \<in> {beta_tp sv + 1 .. sequence (anti_pseq_fn_seq Temporal.Past sv pseq (i - 1))}"
    hence k1: "beta_tp sv < k" and k2: "k \<le> ?g" using seqeq by auto
    have gpos: "beta_tp sv < ?g" using k1 k2 by simp
    have gi: "?g \<le> i - 1"
    proof (cases "beta_tp sv \<le> i - 1")
      case True thus ?thesis using ghi by (simp add: max_def)
    next
      case False
      hence "max (beta_tp sv) (i - 1) = beta_tp sv" by (simp add: max_def)
      hence "?g \<le> beta_tp sv" using ghi by simp
      thus ?thesis using gpos by linarith
    qed
    have lti: "k < i" using k2 gi gpos by linarith
    have "k \<notin> set pseq" by (rule get_anti_sequence_Past_no_break[OF k1 k2])
    hence "(proj v, k) \<notin> ooov\<alpha>" using inv by auto
    thus "(proj v, k) \<in> absent_below i ooov\<alpha>" using lti by (simp add: absent_below_def)
  qed
qed

lemma anti_pseq_fn_sat_geom:
  \<comment> \<open>the active re-anchor changes ONLY \<open>seq\<close> \<dash> lowest_tp/highest_tp/lowest_out/highest_out are kept
     (so sortedness, non-overlap and the output range carry over from the original sat).\<close>
  "lowest_tp (anti_pseq_fn_sat Temporal.Past s pseq af) = lowest_tp s
 \<and> highest_tp (anti_pseq_fn_sat Temporal.Past s pseq af) = highest_tp s
 \<and> lowest_out (anti_pseq_fn_sat Temporal.Past s pseq af) = lowest_out s
 \<and> highest_out (anti_pseq_fn_sat Temporal.Past s pseq af) = highest_out s"
  by (cases s) (simp add: anti_pseq_fn_sat_def Let_def)

lemma anti_pseq_fn_seq_geom:
  \<comment> \<open>the parked re-anchor keeps \<open>beta_tp\<close> (only \<open>sequence\<close> is replaced).\<close>
  "beta_tp (anti_pseq_fn_seq Temporal.Past sv pseq af) = beta_tp sv"
  by (cases sv) (simp add: anti_pseq_fn_seq_def)

lemma update_time_parked_wf_pre:
  \<comment> \<open>\<open>update_time_sats_parked_wf\<close> generalised to a weaker (\<open>wf_Sat_pre\<close>-level) precondition: the
     still-parked output of \<open>split_on_opt_time_passive\<close> stays sorted / run-\<subseteq>-\<open>ooov\<alpha>\<close> / \<open>\<beta>\<close>-anchored
     given ONLY the parked facts (sorted+ready+\<beta>), not full \<open>wf_Sats\<close>.  Needed for the Adv extend,
     where the re-anchored parked sats are \<open>wf_Sat_pre\<close> but the intermediate state is not full \<open>wf_Sats\<close>.\<close>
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
  \<comment> \<open>no-fire identity for non-empty qual_band args within \<open>[lowest_tp, seq]\<close>: when neither anchor's
     band reaches beyond the current output, \<open>update_sat\<close> is the identity.  (The general arbitrary-range
     version is FALSE \<dash> \<open>update_sat\<close> uses the raw lower; within-range is what holds for qual_bands.)\<close>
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

lemma update_sat_seq_extend_wf:
  \<comment> \<open>Adv frontier-extend dual of \<open>update_sat_time_wf\<close>: obs UNCHANGED but the re-anchored seq is
     EXTENDED to \<open>get_anti_sequence \<dots> (i-1)\<close> and the \<alpha>-slot grows \<open>absent_below wm_\<alpha> \<rightarrow> absent_below i\<close>.
     The qual_band over the longer range grows upward (\<open>qual_band_extend_up\<close>, lower bound kept); the new
     high verdicts sit on the extended absence run (\<open>anti_pseq_fn_sat_extend_run\<close>) bounded by
     \<open>anti_pseq_fn_sat_extend_maximal\<close>; old verdicts carry by \<open>absent_below\<close>/SEQ monotonicity.\<close>
  assumes wfobs:  "wf_obs_seq obs"
      and old:    "wf_Sat Temporal.Past proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v s"
      and eok:    "sat_endpoints_ok I obs s"
      and inv:    "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and le:     "wm_\<alpha> \<le> i"
  shows "wf_Sat Temporal.Past proj I obs (absent_below i ooov\<alpha>) ooov\<beta> v
           (if new_output (anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (qual_band I obs (lowest_tp s) (Ranges.Range (lowest_tp s) (seq (anti_pseq_fn_sat Temporal.Past s pseq (i - 1))))) \<or> new_output (anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (qual_band I obs (highest_tp s) (Ranges.Range (lowest_tp s) (seq (anti_pseq_fn_sat Temporal.Past s pseq (i - 1)))))
            then fst (update_sat Temporal.Past (anti_pseq_fn_sat Temporal.Past s pseq (i - 1))
                  (qual_band I obs (lowest_tp s) (Ranges.Range (lowest_tp s) (seq (anti_pseq_fn_sat Temporal.Past s pseq (i - 1)))))
                  (qual_band I obs (highest_tp s) (Ranges.Range (lowest_tp s) (seq (anti_pseq_fn_sat Temporal.Past s pseq (i - 1))))))
            else (anti_pseq_fn_sat Temporal.Past s pseq (i - 1)))"
proof -
  define ns where "ns = seq (anti_pseq_fn_sat Temporal.Past s pseq (i - 1))"
  have ltRA: "lowest_tp (anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) = lowest_tp s"
   and htRA: "highest_tp (anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) = highest_tp s"
   and loRA: "lowest_out (anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) = lowest_out s"
   and hoRA: "highest_out (anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) = highest_out s"
    using anti_pseq_fn_sat_geom by (metis)+
  \<comment> \<open>endpoints / output of the ORIGINAL sat over absent_below wm_\<alpha>\<close>
  obtain a1 b1 a2 b2 where
        apl: "qual_band I obs (lowest_tp s) (Ranges.Range (lowest_tp s) (seq s)) = Range a1 b1"
    and aph: "qual_band I obs (highest_tp s) (Ranges.Range (lowest_tp s) (seq s)) = Range a2 b2"
    and lo_eq: "lowest_out s = max a1 (lowest_tp s)"
    and ho_eq: "highest_out s = min b2 (seq s)"
    and a2ho: "a2 \<le> highest_out s"
    using eok by (auto simp: sat_endpoints_ok_def)
  from old have preo: "wf_Sat_pre Temporal.Past proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v s"
    and outo: "{lowest_out s..highest_out s} = {q. \<exists>j. (v,q,j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s \<and> tp_qualifies I obs j q}"
    by (auto simp: wf_Sat_def)
  from preo have ltht: "lowest_tp s \<le> highest_tp s" and loho: "lowest_out s \<le> highest_out s"
    and lolt: "lowest_tp s \<le> lowest_out s" and htho: "highest_tp s \<le> highest_out s"
    and hoseq: "highest_out s \<le> seq s" and ltseq: "lowest_tp s \<le> seq s"
    and blt\<beta>: "(v, lowest_tp s) \<in> ooov\<beta>" and bht\<beta>: "(v, highest_tp s) \<in> ooov\<beta>"
    by (auto simp: wf_Sat_pre_Past_unfold)
  \<comment> \<open>the extended seq dominates the old; run and maximality of the re-anchored sat (over absent_below i)\<close>
  have nsge: "seq s \<le> ns" unfolding ns_def by (cases s) (simp add: anti_pseq_fn_sat_def Let_def)
  have runi: "\<forall>k\<in>{highest_tp s + 1 .. ns}. (proj v, k) \<in> absent_below i ooov\<alpha>"
    unfolding ns_def by (rule anti_pseq_fn_sat_extend_run[OF old inv le])
  have smaxi: "(proj v, ns + 1) \<notin> absent_below i ooov\<alpha>"
    unfolding ns_def by (rule anti_pseq_fn_sat_extend_maximal[OF old inv le])
  \<comment> \<open>qual_band over the LONGER range: lower bound kept, upper grows\<close>
  obtain b1u where apl': "qual_band I obs (lowest_tp s) (Ranges.Range (lowest_tp s) ns) = Range a1 b1u" and b1u: "b1 \<le> b1u"
    using qual_band_extend_up[OF apl nsge] by blast
  obtain b2u where aph': "qual_band I obs (highest_tp s) (Ranges.Range (lowest_tp s) ns) = Range a2 b2u" and b2u: "b2 \<le> b2u"
    using qual_band_extend_up[OF aph nsge] by blast
  have a1lo: "a1 \<le> lowest_out s" using lo_eq by simp
  have b2ho: "highest_out s \<le> b2u" using ho_eq b2u by simp
  have res_eq: "fst (update_sat Temporal.Past (anti_pseq_fn_sat Temporal.Past s pseq (i - 1))
                  (qual_band I obs (lowest_tp s) (Ranges.Range (lowest_tp s) ns))
                  (qual_band I obs (highest_tp s) (Ranges.Range (lowest_tp s) ns)))
              = Sat (lowest_tp s) (highest_tp s) ns (max a1 (lowest_tp s)) (min b2u ns)"
    unfolding apl' aph' using a1lo b2ho
    apply (simp add: update_sat_def Let_def min_def max_def ltRA htRA loRA hoRA ns_def[symmetric])
    using anti_pseq_fn_sat_geom ns_def by auto
  have ltns: "lowest_tp s \<le> ns" using ltseq nsge by simp
  have htns: "highest_tp s \<le> ns" using htho hoseq nsge by simp
  \<comment> \<open>bound: every SEQ-qual q (anchor in [lowest_tp,highest_tp]) over absent_below i lands in [max a1 lowest_tp, min b2u ns]\<close>
  have bound: "\<And>j q. lowest_tp s \<le> j \<Longrightarrow> j \<le> highest_tp s \<Longrightarrow> j \<le> q \<Longrightarrow> (\<forall>k\<in>{j+1..q}. (proj v,k) \<in> absent_below i ooov\<alpha>)
                 \<Longrightarrow> tp_qualifies I obs j q \<Longrightarrow> q \<in> {max a1 (lowest_tp s) .. min b2u ns}"
  proof -
    fix j q assume ltj: "lowest_tp s \<le> j" and jht: "j \<le> highest_tp s"
      and jq: "j \<le> q" and runj: "\<forall>k\<in>{j+1..q}. (proj v,k) \<in> absent_below i ooov\<alpha>" and irq: "tp_qualifies I obs j q"
    have qseq: "q \<le> ns"
    proof (rule ccontr)
      assume "\<not> q \<le> ns" hence "ns + 1 \<le> q" by simp
      moreover have "j + 1 \<le> ns + 1" using jht htns by simp
      ultimately have "ns + 1 \<in> {j+1..q}" by simp
      hence "(proj v, ns + 1) \<in> absent_below i ooov\<alpha>" using runj by blast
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
  \<comment> \<open>reach: that band equals the SEQ-qual set over absent_below i\<close>
  have reach': "{max a1 (lowest_tp s) .. min b2u ns} = {q. \<exists>j. (v,q,j) \<in> SEQ proj (absent_below i ooov\<alpha>) ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s \<and> tp_qualifies I obs j q}"
  proof (rule equalityI; rule subsetI)
    fix q assume qin: "q \<in> {max a1 (lowest_tp s) .. min b2u ns}"
    have qlt: "lowest_tp s \<le> q" and qa1: "a1 \<le> q" and qseq: "q \<le> ns" and qb2u: "q \<le> b2u" using qin by auto
    have loeqa1: "lowest_out s = max a1 (lowest_tp s)" using lo_eq by simp
    consider (mid) "lowest_out s \<le> q \<and> q \<le> highest_out s" | (high) "highest_out s < q" using qin loeqa1 by force
    then show "q \<in> {q. \<exists>j. (v,q,j) \<in> SEQ proj (absent_below i ooov\<alpha>) ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s \<and> tp_qualifies I obs j q}"
    proof cases
      case mid
      hence "q \<in> {lowest_out s .. highest_out s}" by simp
      with outo obtain j where j: "(v,q,j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta>" "lowest_tp s \<le> j" "j \<le> highest_tp s" "tp_qualifies I obs j q" by blast
      have "absent_below wm_\<alpha> ooov\<alpha> \<subseteq> absent_below i ooov\<alpha>" using le by (auto simp: absent_below_def)
      hence "(v,q,j) \<in> SEQ proj (absent_below i ooov\<alpha>) ooov\<beta>" using j(1) by (auto simp: SEQ_def)
      with j(2,3,4) show ?thesis by blast
    next
      case high
      have qa2: "a2 \<le> q" using high a2ho by simp
      have runht: "\<forall>k\<in>{highest_tp s+1..q}. (proj v,k) \<in> absent_below i ooov\<alpha>" using runi qseq by auto
      have "(v,q,highest_tp s) \<in> SEQ proj (absent_below i ooov\<alpha>) ooov\<beta>" using high htho bht\<beta> runht by (auto simp: SEQ_def)
      moreover have "tp_qualifies I obs (highest_tp s) q"
      proof -
        have "in_range q (qual_band I obs (highest_tp s) (Ranges.Range (lowest_tp s) ns))"
          using qa2 qb2u aph' by (simp add: in_range_def)
        thus ?thesis using qual_band_in_range[OF wfobs] by auto
      qed
      ultimately show ?thesis using ltht by blast
    qed
  next
    fix q assume "q \<in> {q. \<exists>j. (v,q,j) \<in> SEQ proj (absent_below i ooov\<alpha>) ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s \<and> tp_qualifies I obs j q}"
    then obtain j where jb1: "lowest_tp s \<le> j" and jb2: "j \<le> highest_tp s" and sqj: "(v,q,j) \<in> SEQ proj (absent_below i ooov\<alpha>) ooov\<beta>" and irj: "tp_qualifies I obs j q" by blast
    have jq: "j \<le> q" and rj: "\<forall>k\<in>{j+1..q}. (proj v,k) \<in> absent_below i ooov\<alpha>" using sqj by (auto simp: SEQ_def)
    show "q \<in> {max a1 (lowest_tp s) .. min b2u ns}" by (rule bound[OF jb1 jb2 jq rj irj])
  qed
  have lo'ho': "max a1 (lowest_tp s) \<le> min b2u ns" using lo_eq ho_eq b2u loho hoseq nsge by simp
  have rs': "region_subsumes proj I obs (absent_below i ooov\<alpha>) v (Sat (lowest_tp s) (highest_tp s) ns (max a1 (lowest_tp s)) (min b2u ns))"
    unfolding region_subsumes_def Sat.sel
  proof (intro allI impI, elim conjE)
    fix tp ii assume tlt: "lowest_tp s \<le> tp" and tht: "tp \<le> highest_tp s" and ti: "tp \<le> ii"
      and iri: "tp_qualifies I obs tp ii" and runi2: "\<forall>k\<in>{tp+1..<ii+1}. (proj v,k) \<in> absent_below i ooov\<alpha>"
    have run': "\<forall>k\<in>{tp+1..ii}. (proj v,k) \<in> absent_below i ooov\<alpha>" using runi2 by auto
    have "ii \<in> {max a1 (lowest_tp s) .. min b2u ns}" by (rule bound[OF tlt tht ti run' iri])
    thus "max a1 (lowest_tp s) \<le> ii \<and> ii \<le> min b2u ns" by simp
  qed
  have mixed: "\<forall>k\<in>{Suc (lowest_tp s)..highest_tp s - 1}. (proj v, k) \<in> absent_below i ooov\<alpha> \<or> (v, k) \<in> ooov\<beta>"
  proof
    fix k assume k: "k \<in> {Suc (lowest_tp s)..highest_tp s - 1}"
    have "(proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha> \<or> (v, k) \<in> ooov\<beta>" using preo k by (auto simp: wf_Sat_pre_Past_unfold)
    thus "(proj v, k) \<in> absent_below i ooov\<alpha> \<or> (v, k) \<in> ooov\<beta>" using le by (auto simp: absent_below_def)
  qed
  have pre': "wf_Sat_pre Temporal.Past proj I obs (absent_below i ooov\<alpha>) ooov\<beta> v (Sat (lowest_tp s) (highest_tp s) ns (max a1 (lowest_tp s)) (min b2u ns))"
    using ltht lo'ho' ltns htns htho b2ho lolt blt\<beta> bht\<beta> mixed runi
    by (auto simp: wf_Sat_pre_Past_unfold)
  have coreWf: "wf_Sat Temporal.Past proj I obs (absent_below i ooov\<alpha>) ooov\<beta> v (fst (update_sat Temporal.Past (anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (qual_band I obs (lowest_tp s) (Ranges.Range (lowest_tp s) ns)) (qual_band I obs (highest_tp s) (Ranges.Range (lowest_tp s) ns))))"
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
  have RAeq: "anti_pseq_fn_sat Temporal.Past s pseq (i - 1) = Sat (lowest_tp s) (highest_tp s) ns (lowest_out s) (highest_out s)" unfolding ns_def by (cases s) (simp add: anti_pseq_fn_sat_def Let_def)
  have honse: "highest_out s \<le> ns" using hoseq nsge by linarith
  have nofire: "\<not> (new_output (anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (qual_band I obs (lowest_tp s) (Ranges.Range (lowest_tp s) ns)) \<or> new_output (anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (qual_band I obs (highest_tp s) (Ranges.Range (lowest_tp s) ns))) \<Longrightarrow> fst (update_sat Temporal.Past (anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (qual_band I obs (lowest_tp s) (Ranges.Range (lowest_tp s) ns)) (qual_band I obs (highest_tp s) (Ranges.Range (lowest_tp s) ns))) = anti_pseq_fn_sat Temporal.Past s pseq (i - 1)"
  proof -
    assume nc: "\<not> (new_output (anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (qual_band I obs (lowest_tp s) (Ranges.Range (lowest_tp s) ns)) \<or> new_output (anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (qual_band I obs (highest_tp s) (Ranges.Range (lowest_tp s) ns)))"
    have np: "\<not> new_output (Sat (lowest_tp s) (highest_tp s) ns (lowest_out s) (highest_out s)) (Ranges.Range a1 b1u)" using nc apl' RAeq by simp
    have nc2: "\<not> new_output (Sat (lowest_tp s) (highest_tp s) ns (lowest_out s) (highest_out s)) (Ranges.Range a2 b2u)" using nc aph' RAeq by simp
    have "fst (update_sat Temporal.Past (Sat (lowest_tp s) (highest_tp s) ns (lowest_out s) (highest_out s)) (Ranges.Range a1 b1u) (Ranges.Range a2 b2u)) = Sat (lowest_tp s) (highest_tp s) ns (lowest_out s) (highest_out s)"
      by (rule update_sat_no_fire_Range[OF np nc2]) (use lolt honse a1lt b1ns a2lt b2ns qual_band_le[OF apl'] qual_band_le[OF aph'] in simp_all)
    thus ?thesis unfolding apl' aph' RAeq by simp
  qed
  show ?thesis using coreWf nofire 
    apply (cases "new_output (anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (qual_band I obs (lowest_tp s) (Ranges.Range (lowest_tp s) ns)) \<or> new_output (anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (qual_band I obs (highest_tp s) (Ranges.Range (lowest_tp s) ns))") 
     apply auto
    by (metis ns_def One_nat_def)+
qed

lemma update_sat_seq_extend_eok:
  \<comment> \<open>eok companion of \<open>update_sat_seq_extend_wf\<close>: re-anchored/output-recomputed sat keeps
     \<open>sat_endpoints_ok\<close> (obs UNCHANGED).  Same scaffold as the wf core; fire result eok via \<open>res_eq\<close>
     (witnesses a1,b1u,a2,b2u), no-fire branch reduces to the fire result by \<open>update_sat_no_fire_Range\<close>.\<close>
  assumes wfobs:  "wf_obs_seq obs"
      and old:    "wf_Sat Temporal.Past proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v s"
      and eok:    "sat_endpoints_ok I obs s"
      and inv:    "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and le:     "wm_\<alpha> \<le> i"
  shows "sat_endpoints_ok I obs
           (if new_output (anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (qual_band I obs (lowest_tp s) (Ranges.Range (lowest_tp s) (seq (anti_pseq_fn_sat Temporal.Past s pseq (i - 1))))) \<or> new_output (anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (qual_band I obs (highest_tp s) (Ranges.Range (lowest_tp s) (seq (anti_pseq_fn_sat Temporal.Past s pseq (i - 1)))))
            then fst (update_sat Temporal.Past (anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (qual_band I obs (lowest_tp s) (Ranges.Range (lowest_tp s) (seq (anti_pseq_fn_sat Temporal.Past s pseq (i - 1))))) (qual_band I obs (highest_tp s) (Ranges.Range (lowest_tp s) (seq (anti_pseq_fn_sat Temporal.Past s pseq (i - 1))))))
            else (anti_pseq_fn_sat Temporal.Past s pseq (i - 1)))"
proof -
  define ns where "ns = seq (anti_pseq_fn_sat Temporal.Past s pseq (i - 1))"
  have ltRA: "lowest_tp (anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) = lowest_tp s"
   and htRA: "highest_tp (anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) = highest_tp s"
   and loRA: "lowest_out (anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) = lowest_out s"
   and hoRA: "highest_out (anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) = highest_out s"
    using anti_pseq_fn_sat_geom by (metis)+
  obtain a1 b1 a2 b2 where
        apl: "qual_band I obs (lowest_tp s) (Ranges.Range (lowest_tp s) (seq s)) = Range a1 b1"
    and aph: "qual_band I obs (highest_tp s) (Ranges.Range (lowest_tp s) (seq s)) = Range a2 b2"
    and lo_eq: "lowest_out s = max a1 (lowest_tp s)"
    and ho_eq: "highest_out s = min b2 (seq s)"
    and a2ho: "a2 \<le> highest_out s"
    using eok by (auto simp: sat_endpoints_ok_def)
  from old have preo: "wf_Sat_pre Temporal.Past proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v s" by (auto simp: wf_Sat_def)
  from preo have loho: "lowest_out s \<le> highest_out s" and lolt: "lowest_tp s \<le> lowest_out s"
    and hoseq: "highest_out s \<le> seq s" and ltseq: "lowest_tp s \<le> seq s" and ltht: "lowest_tp s \<le> highest_tp s"
    by (auto simp: wf_Sat_pre_Past_unfold)
  have nsge: "seq s \<le> ns" unfolding ns_def by (cases s) (simp add: anti_pseq_fn_sat_def Let_def)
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
  have res_eq: "fst (update_sat Temporal.Past (anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (qual_band I obs (lowest_tp s) (Ranges.Range (lowest_tp s) (ns))) (qual_band I obs (highest_tp s) (Ranges.Range (lowest_tp s) (ns))))
              = Sat (lowest_tp s) (highest_tp s) ns (max a1 (lowest_tp s)) (min b2u ns)"
    unfolding apl' aph' using a1lo b2ho
    apply (simp add: update_sat_def Let_def min_def max_def ltRA htRA loRA hoRA ns_def[symmetric])
    using anti_pseq_fn_sat_geom ns_def by auto
  have RAeq: "anti_pseq_fn_sat Temporal.Past s pseq (i - 1) = Sat (lowest_tp s) (highest_tp s) ns (lowest_out s) (highest_out s)"
    unfolding ns_def by (cases s) (simp add: anti_pseq_fn_sat_def Let_def)
  have fireEok: "sat_endpoints_ok I obs (fst (update_sat Temporal.Past (anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (qual_band I obs (lowest_tp s) (Ranges.Range (lowest_tp s) (ns))) (qual_band I obs (highest_tp s) (Ranges.Range (lowest_tp s) (ns)))))"
    unfolding res_eq sat_endpoints_ok_def Sat.sel
    using apl' aph' ab2u a2ns by (auto intro!: exI[of _ a1] exI[of _ b1u] exI[of _ a2] exI[of _ b2u])
  show ?thesis
  proof (cases "new_output (anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (qual_band I obs (lowest_tp s) (Ranges.Range (lowest_tp s) (ns))) \<or> new_output (anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (qual_band I obs (highest_tp s) (Ranges.Range (lowest_tp s) (ns)))")
    case True thus ?thesis using fireEok by (simp add: ns_def)
  next
    case False
    have np: "\<not> new_output (Sat (lowest_tp s) (highest_tp s) ns (lowest_out s) (highest_out s)) (Ranges.Range (a1) (b1u))" using False apl' RAeq by simp
    have nc2: "\<not> new_output (Sat (lowest_tp s) (highest_tp s) ns (lowest_out s) (highest_out s)) (Ranges.Range (a2) (b2u))" using False aph' RAeq by simp
    have idf: "fst (update_sat Temporal.Past (Sat (lowest_tp s) (highest_tp s) ns (lowest_out s) (highest_out s)) (Ranges.Range (a1) (b1u)) (Ranges.Range (a2) (b2u))) = Sat (lowest_tp s) (highest_tp s) ns (lowest_out s) (highest_out s)"
      by (rule update_sat_no_fire_Range[OF np nc2]) (use lolt honse a1ge ab1u b1ns a2ge ab2u b2ns in simp_all)
    have idn: "fst (update_sat Temporal.Past (anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (qual_band I obs (lowest_tp s) (Ranges.Range (lowest_tp s) (ns))) (qual_band I obs (highest_tp s) (Ranges.Range (lowest_tp s) (ns)))) = (anti_pseq_fn_sat Temporal.Past s pseq (i - 1))"
      using idf unfolding apl' aph' RAeq by simp
    show ?thesis using False fireEok idn by (simp add: ns_def)
  qed
qed

lemma split_active_extend_wf:
  \<comment> \<open>Adv-extend analog of \<open>split_active_time_wf\<close>: \<open>split_on_opt_time_active\<close> over the RE-ANCHORED
     active list (\<open>map (anti_pseq_fn_sat \<dots> (i-1))\<close>) keeps every output sat \<open>wf_Sat\<close> at the GROWN
     slot \<open>absent_below i\<close>.  Per-sat via \<open>update_sat_seq_extend_wf\<close> (the step-form core), routed
     through \<open>split_active_set\<close> + \<open>anti_pseq_fn_sat_geom\<close> (re-anchor keeps lowest_tp/highest_tp).\<close>
  assumes wfobs: "wf_obs_seq obs"
      and inv:   "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and le:    "wm_\<alpha> \<le> i"
      and sats0wf: "\<forall>s0\<in>set as0. wf_Sat Temporal.Past proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v s0 \<and> sat_endpoints_ok I obs s0"
  shows "\<forall>s \<in> set (fst (split_on_opt_time_active Temporal.Past (map (\<lambda>s0. anti_pseq_fn_sat Temporal.Past s0 pseq (i - 1)) as0) [] [] [] obs I))
              \<union> set (fst (snd (split_on_opt_time_active Temporal.Past (map (\<lambda>s0. anti_pseq_fn_sat Temporal.Past s0 pseq (i - 1)) as0) [] [] [] obs I))).
         wf_Sat Temporal.Past proj I obs (absent_below i ooov\<alpha>) ooov\<beta> v s"
proof
  fix s
  assume "s \<in> set (fst (split_on_opt_time_active Temporal.Past (map (\<lambda>s0. anti_pseq_fn_sat Temporal.Past s0 pseq (i - 1)) as0) [] [] [] obs I))
              \<union> set (fst (snd (split_on_opt_time_active Temporal.Past (map (\<lambda>s0. anti_pseq_fn_sat Temporal.Past s0 pseq (i - 1)) as0) [] [] [] obs I)))"
  hence "s \<in> (\<lambda>e. if new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                      \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                  then fst (update_sat Temporal.Past e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                                                      (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))
                  else e) ` set (map (\<lambda>s0. anti_pseq_fn_sat Temporal.Past s0 pseq (i - 1)) as0)"
    using split_active_set[of "map (\<lambda>s0. anti_pseq_fn_sat Temporal.Past s0 pseq (i - 1)) as0" "[]" "[]" "[]" obs I] by auto
  then obtain e where ein: "e \<in> set (map (\<lambda>s0. anti_pseq_fn_sat Temporal.Past s0 pseq (i - 1)) as0)"
    and seqe: "s = (if new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                        \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                    then fst (update_sat Temporal.Past e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                                                        (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))
                    else e)" by blast
  from ein obtain s0 where s0in: "s0 \<in> set as0" and es0: "e = anti_pseq_fn_sat Temporal.Past s0 pseq (i - 1)" by auto
  have sw: "wf_Sat Temporal.Past proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v s0"
   and se: "sat_endpoints_ok I obs s0" using sats0wf s0in by auto
  have geomlo: "lowest_tp (anti_pseq_fn_sat Temporal.Past s0 pseq (i - 1)) = lowest_tp s0"
   and geomhi: "highest_tp (anti_pseq_fn_sat Temporal.Past s0 pseq (i - 1)) = highest_tp s0"
    using anti_pseq_fn_sat_geom by blast+
  show "wf_Sat Temporal.Past proj I obs (absent_below i ooov\<alpha>) ooov\<beta> v s"
    unfolding seqe es0 geomlo geomhi
    by (rule update_sat_seq_extend_wf[OF wfobs sw se inv le])
qed

lemma split_active_extend_eok:
  \<comment> \<open>eok analog of \<open>split_active_extend_wf\<close> (mirror of \<open>split_active_time_eok\<close>): every output sat of
     \<open>split_on_opt_time_active\<close> over the re-anchored active list satisfies \<open>sat_endpoints_ok\<close>.  Per-sat via
     \<open>update_sat_seq_extend_eok\<close>.\<close>
  assumes wfobs: "wf_obs_seq obs"
      and inv:   "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and le:    "wm_\<alpha> \<le> i"
      and sats0wf: "\<forall>s0\<in>set as0. wf_Sat Temporal.Past proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v s0 \<and> sat_endpoints_ok I obs s0"
  shows "\<forall>s \<in> set (fst (split_on_opt_time_active Temporal.Past (map (\<lambda>s0. anti_pseq_fn_sat Temporal.Past s0 pseq (i - 1)) as0) [] [] [] obs I))
              \<union> set (fst (snd (split_on_opt_time_active Temporal.Past (map (\<lambda>s0. anti_pseq_fn_sat Temporal.Past s0 pseq (i - 1)) as0) [] [] [] obs I))).
         sat_endpoints_ok I obs s"
proof
  fix s
  assume "s \<in> set (fst (split_on_opt_time_active Temporal.Past (map (\<lambda>s0. anti_pseq_fn_sat Temporal.Past s0 pseq (i - 1)) as0) [] [] [] obs I))
              \<union> set (fst (snd (split_on_opt_time_active Temporal.Past (map (\<lambda>s0. anti_pseq_fn_sat Temporal.Past s0 pseq (i - 1)) as0) [] [] [] obs I)))"
  hence "s \<in> (\<lambda>e. if new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                      \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                  then fst (update_sat Temporal.Past e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                                                      (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))
                  else e) ` set (map (\<lambda>s0. anti_pseq_fn_sat Temporal.Past s0 pseq (i - 1)) as0)"
    using split_active_set[of "map (\<lambda>s0. anti_pseq_fn_sat Temporal.Past s0 pseq (i - 1)) as0" "[]" "[]" "[]" obs I] by auto
  then obtain e where ein: "e \<in> set (map (\<lambda>s0. anti_pseq_fn_sat Temporal.Past s0 pseq (i - 1)) as0)"
    and seqe: "s = (if new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                        \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                    then fst (update_sat Temporal.Past e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                                                        (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))
                    else e)" by blast
  from ein obtain s0 where s0in: "s0 \<in> set as0" and es0: "e = anti_pseq_fn_sat Temporal.Past s0 pseq (i - 1)" by auto
  have sw: "wf_Sat Temporal.Past proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v s0"
   and se: "sat_endpoints_ok I obs s0" using sats0wf s0in by auto
  have geomlo: "lowest_tp (anti_pseq_fn_sat Temporal.Past s0 pseq (i - 1)) = lowest_tp s0"
   and geomhi: "highest_tp (anti_pseq_fn_sat Temporal.Past s0 pseq (i - 1)) = highest_tp s0"
    using anti_pseq_fn_sat_geom by blast+
  show "sat_endpoints_ok I obs s"
    unfolding seqe es0 geomlo geomhi
    by (rule update_sat_seq_extend_eok[OF wfobs sw se inv le])
qed

lemma update_time_parked_ready_extend:
  \<comment> \<open>re-anchored parked readiness over the GROWN slot \<open>absent_below i\<close>: the re-anti-seq'd parked
     sequence equals \<open>up (get_pseq \<dots> pseq_i')\<close> (the run-complete / maximal characterisation), where
     \<open>pseq_i'\<close> enumerates the absent-below-i \<alpha>-points.  Cover-extend dual of \<open>update_time_parked_ready_live\<close>;
     run/maximal from \<open>anti_pseq_fn_seq_extend_run\<close>/\<open>_maximal\<close> (no floor needed for the equality).\<close>
  assumes wf:      "wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v sats"
      and inv:     "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and inv_i':  "set pseq_i' = {k. (proj v, k) \<in> absent_below i ooov\<alpha>}"
      and dist_i': "distinct pseq_i'"
  shows "\<forall>sv\<in>set (parked sats). (v, beta_tp sv) \<in> ooov\<beta> \<and> sequence (anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) = up (get_pseq Temporal.Past (beta_tp sv) pseq_i')"
proof
  fix sv assume svin: "sv \<in> set (parked sats)"
  have b: "(v, beta_tp sv) \<in> ooov\<beta>" using wf svin by (simp add: wf_Sats_live_def)
  have run_i: "\<forall>k\<in>{beta_tp sv + 1 .. sequence (anti_pseq_fn_seq Temporal.Past sv pseq (i - 1))}. (proj v, k) \<in> absent_below i ooov\<alpha>"
       by (meson anti_pseq_fn_seq_extend_run inv)
     have max_i: "(proj v, sequence (anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) + 1) \<notin> absent_below i ooov\<alpha>"
       by auto (smt (verit, ccfv_SIG) One_nat_def Seq.sel(2) Suc_eq_plus1
           absent_below_def anti_pseq_fn_seq_def case_prodE
           get_anti_sequence_Past_maximal inv le_diff_conv linorder_not_less
           mem_Collect_eq snd_conv)
  have run_i': "\<forall>k. beta_tp sv < k \<and> k \<le> sequence (anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) \<longrightarrow> (proj v, k) \<in> absent_below i ooov\<alpha>"
    using run_i by auto
  have lower: "sequence (anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) \<le> up (get_pseq Temporal.Past (beta_tp sv) pseq_i')"
    by (rule get_pseq_run_complete[where proj=proj and v=v, OF inv_i' dist_i' run_i'])
  have upper: "up (get_pseq Temporal.Past (beta_tp sv) pseq_i') \<le> sequence (anti_pseq_fn_seq Temporal.Past sv pseq (i - 1))"
  proof (rule ccontr)
    assume "\<not> up (get_pseq Temporal.Past (beta_tp sv) pseq_i') \<le> sequence (anti_pseq_fn_seq Temporal.Past sv pseq (i - 1))"
    hence ge: "sequence (anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) + 1 \<le> up (get_pseq Temporal.Past (beta_tp sv) pseq_i')" by simp
    have "beta_tp sv < sequence (anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) + 1"
      by (simp add: anti_pseq_fn_seq_def get_anti_sequence_Past_floor less_iff_succ_less_eq)
    from get_pseq_run_alpha[where proj=proj and v=v, OF inv_i' this ge] have "(proj v, sequence (anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) + 1) \<in> absent_below i ooov\<alpha>" .
    thus False using max_i by simp
  qed
  show "(v, beta_tp sv) \<in> ooov\<beta> \<and> sequence (anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) = up (get_pseq Temporal.Past (beta_tp sv) pseq_i')" using b lower upper by simp
qed

lemma update_time_union_cover_extend:
  \<comment> \<open>cover-extend: every (live) \<alpha>-qualifying anchor j over the GROWN slot \<open>absent_below i\<close> is spanned by
     some output piece of the re-anchored recompute (obs UNCHANGED).  Bridge: trivial triple (v,j,j) over
     \<open>absent_below wm_\<alpha>\<close> feeds the input \<open>C5\<close>; active-over-wm_\<alpha> \<Longrightarrow> re-anchored active sat (tp-span kept by
     \<open>update_sat_geom\<close>/\<open>anti_pseq_fn_sat_geom\<close>); else parked over wm_\<alpha> but FIRES over absent_below i
     (\<open>update_time_parked_ready_extend\<close> + \<open>active_beta_imp_fires\<close> + \<open>split_passive_new_covers\<close>).\<close>
  assumes wfobs:   "wf_obs_seq obs"
      and wf:      "wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v sats"
      and inv:     "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and le:      "wm_\<alpha> \<le> i"
      and inv_i':  "set pseq_i' = {k. (proj v, k) \<in> absent_below i ooov\<alpha>}"
      and dist_i': "distinct pseq_i'"
  shows "\<forall>j q. (v, q, j) \<in> SEQ proj (absent_below i ooov\<alpha>) (live_verdicts m I obs ooov\<beta>) \<longrightarrow> tp_qualifies I obs j q \<longrightarrow>
           (\<exists>e \<in> set (fst (split_on_opt_time_active Temporal.Past (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)) [] [] [] obs I)) \<union> set (fst (snd (split_on_opt_time_passive Temporal.Past (map (\<lambda>sv. anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) (parked sats)) [] [] [] obs I))) \<union> set (fst (snd (split_on_opt_time_active Temporal.Past (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)) [] [] [] obs I))). lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
proof (intro allI impI)
  fix j q assume seqL: "(v, q, j) \<in> SEQ proj (absent_below i ooov\<alpha>) (live_verdicts m I obs ooov\<beta>)" and ir: "tp_qualifies I obs j q"
  have bjL: "(v, j) \<in> live_verdicts m I obs ooov\<beta>" using seqL by (auto simp: SEQ_def)
  have triv: "(v, j, j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (live_verdicts m I obs ooov\<beta>)" using bjL by (auto simp: SEQ_def)
  from wf[unfolded wf_Sats_live_def] have C5: "\<forall>i' j'. (v,i',j') \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (live_verdicts m I obs ooov\<beta>) \<longrightarrow>
      (if \<exists>i''. (v,i'',j') \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (live_verdicts m I obs ooov\<beta>) \<and> tp_qualifies I obs j' i''
       then \<exists>s\<in>set (active sats). j' \<in> {lowest_tp s..highest_tp s}
       else \<exists>s\<in>set (parked sats). beta_tp s = j')" by blast
  show "\<exists>e \<in> set (fst (split_on_opt_time_active Temporal.Past (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)) [] [] [] obs I)) \<union> set (fst (snd (split_on_opt_time_passive Temporal.Past (map (\<lambda>sv. anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) (parked sats)) [] [] [] obs I))) \<union> set (fst (snd (split_on_opt_time_active Temporal.Past (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)) [] [] [] obs I))). lowest_tp e \<le> j \<and> j \<le> highest_tp e"
  proof (cases "\<exists>i''. (v,i'',j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (live_verdicts m I obs ooov\<beta>) \<and> tp_qualifies I obs j i''")
    case True
    have "\<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}" using C5[rule_format, OF triv] True by simp
    then obtain s where s: "s \<in> set (active sats)" and js: "j \<in> {lowest_tp s..highest_tp s}" by blast
    have imgin: "(\<lambda>e. if new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e))) \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                  then fst (update_sat Temporal.Past e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e))) (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))) else e) (anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) \<in> set (fst (split_on_opt_time_active Temporal.Past (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)) [] [] [] obs I)) \<union> set (fst (snd (split_on_opt_time_active Temporal.Past (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)) [] [] [] obs I)))"
      using s split_active_set[of "map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)" "[]" "[]" "[]" obs I] by auto
    have imgreg: "lowest_tp ((\<lambda>e. if new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e))) \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                  then fst (update_sat Temporal.Past e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e))) (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))) else e) (anti_pseq_fn_sat Temporal.Past s pseq (i - 1))) = lowest_tp s \<and> highest_tp ((\<lambda>e. if new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e))) \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                  then fst (update_sat Temporal.Past e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e))) (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))) else e) (anti_pseq_fn_sat Temporal.Past s pseq (i - 1))) = highest_tp s"
      by (auto simp: update_sat_geom anti_pseq_fn_sat_geom)
    show ?thesis
    proof (rule bexI[where x="(\<lambda>e. if new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e))) \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                  then fst (update_sat Temporal.Past e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e))) (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))) else e) (anti_pseq_fn_sat Temporal.Past s pseq (i - 1))"])
      show "lowest_tp ((\<lambda>e. if new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e))) \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                  then fst (update_sat Temporal.Past e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e))) (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))) else e) (anti_pseq_fn_sat Temporal.Past s pseq (i - 1))) \<le> j \<and> j \<le> highest_tp ((\<lambda>e. if new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e))) \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                  then fst (update_sat Temporal.Past e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e))) (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))) else e) (anti_pseq_fn_sat Temporal.Past s pseq (i - 1)))" using imgreg js by simp
      show "(\<lambda>e. if new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e))) \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                  then fst (update_sat Temporal.Past e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e))) (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))) else e) (anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) \<in> set (fst (split_on_opt_time_active Temporal.Past (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)) [] [] [] obs I)) \<union> set (fst (snd (split_on_opt_time_passive Temporal.Past (map (\<lambda>sv. anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) (parked sats)) [] [] [] obs I))) \<union> set (fst (snd (split_on_opt_time_active Temporal.Past (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)) [] [] [] obs I)))" using imgin by blast
    qed
  next
    case False
    have "\<exists>s\<in>set (parked sats). beta_tp s = j" using C5[rule_format, OF triv] False by simp
    then obtain s0 where s0: "s0 \<in> set (parked sats)" and bt: "beta_tp s0 = j" by blast
    have rdy: "(v, beta_tp s0) \<in> ooov\<beta> \<and> sequence (anti_pseq_fn_seq Temporal.Past s0 pseq (i - 1)) = up (get_pseq Temporal.Past (beta_tp s0) pseq_i')"
      using update_time_parked_ready_extend[OF wf inv inv_i' dist_i'] s0 by blast
    have seqr: "sequence (anti_pseq_fn_seq Temporal.Past s0 pseq (i - 1)) = up (get_pseq Temporal.Past (beta_tp (anti_pseq_fn_seq Temporal.Past s0 pseq (i - 1))) pseq_i')"
      using rdy by (simp add: anti_pseq_fn_seq_geom)
    have actj: "active_beta proj (absent_below i ooov\<alpha>) ooov\<beta> I obs v j" using seqL ir by (auto simp: active_beta_def SEQ_def live_verdicts_def)
    have actj': "active_beta proj (absent_below i ooov\<alpha>) ooov\<beta> I obs v (beta_tp (anti_pseq_fn_seq Temporal.Past s0 pseq (i - 1)))"
      using actj bt by (simp add: anti_pseq_fn_seq_geom)
    from active_beta_imp_fires[where proj=proj and v=v, OF inv_i' dist_i' seqr actj' wfobs] obtain sat_val ov
      where fires: "compute_sat Temporal.Past (beta_tp (anti_pseq_fn_seq Temporal.Past s0 pseq (i - 1))) I obs [beta_tp (anti_pseq_fn_seq Temporal.Past s0 pseq (i - 1)) ..< Suc (sequence (anti_pseq_fn_seq Temporal.Past s0 pseq (i - 1)))] = (Inr sat_val, ov)" by blast
    have s_in: "(anti_pseq_fn_seq Temporal.Past s0 pseq (i - 1)) \<in> set (map (\<lambda>sv. anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) (parked sats))" using s0 by auto
    have covin: "sat_val \<in> set (fst (snd (split_on_opt_time_passive Temporal.Past (map (\<lambda>sv. anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) (parked sats)) [] [] [] obs I)))" by (rule split_passive_new_covers[OF s_in fires])
    have satreg: "lowest_tp sat_val = j \<and> highest_tp sat_val = j"
      using compute_sat_Inr_shape[OF fires] bt by (simp add: anti_pseq_fn_seq_geom)
    show ?thesis using covin satreg by auto
  qed
qed

lemma update_time_sats_parked_wf_extend:
  \<comment> \<open>p3/p7/p8 for the re-anchored parked list: still-parked output stays sorted / run-\<in>-absent_below i /
     \<beta>-anchored.  Establish psort (sorted, beta_tp kept by geom) / pready (floor + extend_run) / pbeta (input C8),
     then \<open>update_time_parked_wf_pre\<close>.\<close>
  assumes wf:  "wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v sats"
      and inv: "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
  shows "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) (fst (split_on_opt_time_passive Temporal.Past (map (\<lambda>sv. anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) (parked sats)) [] [] [] obs I))
       \<and> (\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Past (map (\<lambda>sv. anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) (parked sats)) [] [] [] obs I)). \<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> absent_below i ooov\<alpha>)
       \<and> (\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Past (map (\<lambda>sv. anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) (parked sats)) [] [] [] obs I)). (v, beta_tp s) \<in> ooov\<beta>)"
proof -
  have pC3: "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) (parked sats)" using wf by (simp add: wf_Sats_live_def)
  have psort: "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) (map (\<lambda>sv. anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) (parked sats))"
    using pC3 by (simp add: sorted_wrt_map anti_pseq_fn_seq_geom)
  have pready: "\<forall>s\<in>set (map (\<lambda>sv. anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) (parked sats)). beta_tp s \<le> sequence s \<and> (\<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> absent_below i ooov\<alpha>)"
  proof
    fix s assume "s \<in> set (map (\<lambda>sv. anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) (parked sats))"
    then obtain sv where sv: "sv \<in> set (parked sats)" and es: "s = anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)" by auto
    have seqeq: "sequence s = get_anti_sequence Temporal.Past pseq (beta_tp sv) (i - 1)" using es by (cases sv) (simp add: anti_pseq_fn_seq_def)
    have bts: "beta_tp s = beta_tp sv" using es by (simp add: anti_pseq_fn_seq_geom)
    have floor: "beta_tp sv \<le> sequence s" unfolding seqeq by (rule get_anti_sequence_Past_floor)
    have run: "\<forall>k\<in>{beta_tp sv + 1 .. sequence s}. (proj v, k) \<in> absent_below i ooov\<alpha>"
      using es anti_pseq_fn_seq_extend_run[where proj=proj and v=v and sv=sv and i=i, OF inv] by simp
    show "beta_tp s \<le> sequence s \<and> (\<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> absent_below i ooov\<alpha>)"
      using floor run bts by simp
  qed
  have pbeta: "\<forall>s\<in>set (map (\<lambda>sv. anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) (parked sats)). (v, beta_tp s) \<in> ooov\<beta>"
  proof
    fix s assume "s \<in> set (map (\<lambda>sv. anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) (parked sats))"
    then obtain sv where sv: "sv \<in> set (parked sats)" and es: "s = anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)" by auto
    have "(v, beta_tp sv) \<in> ooov\<beta>" using wf sv by (simp add: wf_Sats_live_def)
    thus "(v, beta_tp s) \<in> ooov\<beta>" using es by (simp add: anti_pseq_fn_seq_geom)
  qed
  show ?thesis by (smt (verit) pbeta pready psort update_time_parked_wf_pre)
qed

lemma update_time_sats_kept_wf_extend:
  \<comment> \<open>kc1/kc2/kc4/kc6 for the re-anchored kept (no-fire) actives: wf at absent_below i (\<open>split_active_extend_wf\<close>),
     eok (\<open>split_active_extend_eok\<close>), region-sorted + out-gap/non-overlap transferred from the INPUT actives via
     \<open>anti_pseq_fn_sat_geom\<close> (all four geometric fields kept) + \<open>sorted_wrt_filter_keep\<close>.\<close>
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v sats"
      and inv:   "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and le:    "wm_\<alpha> \<le> i"
  shows "(\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Past (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)) [] [] [] obs I)). wf_Sat Temporal.Past proj I obs (absent_below i ooov\<alpha>) ooov\<beta> v s)
       \<and> sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (fst (split_on_opt_time_active Temporal.Past (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)) [] [] [] obs I))
       \<and> \<not> overlap (fst (split_on_opt_time_active Temporal.Past (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)) [] [] [] obs I)) Temporal.Past
       \<and> (\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Past (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)) [] [] [] obs I)). sat_endpoints_ok I obs s)"
proof -
  have aC1: "\<forall>s\<in>set (active sats). wf_Sat Temporal.Past proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v s" using wf by (simp add: wf_Sats_live_def)
  have aC2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (active sats)" using wf by (simp add: wf_Sats_live_def)
  have aC4: "\<not> overlap (active sats) Temporal.Past" using wf by (simp add: wf_Sats_live_def)
  have aC6: "\<forall>s\<in>set (active sats). sat_endpoints_ok I obs s" using wf by (simp add: wf_Sats_live_def)
  have sats0wf: "\<forall>s0\<in>set (active sats). wf_Sat Temporal.Past proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v s0 \<and> sat_endpoints_ok I obs s0"
    using aC1 aC6 by blast
  have kept_wf: "\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Past (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)) [] [] [] obs I)). wf_Sat Temporal.Past proj I obs (absent_below i ooov\<alpha>) ooov\<beta> v s"
    using split_active_extend_wf[OF wfobs inv le sats0wf] by blast
  have kept_eok: "\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Past (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)) [] [] [] obs I)). sat_endpoints_ok I obs s"
    using split_active_extend_eok[OF wfobs inv le sats0wf] by blast
  have keq: "(fst (split_on_opt_time_active Temporal.Past (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)) [] [] [] obs I)) = filter (\<lambda>e. \<not> (new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                              \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))) (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats))"
    by (rule split_active_kept_sublist)
  have aC2map: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats))"
    using aC2 by (simp add: sorted_wrt_map anti_pseq_fn_sat_geom)
  have kept_sorted: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (fst (split_on_opt_time_active Temporal.Past (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)) [] [] [] obs I))"
    unfolding keq by (rule sorted_wrt_filter_keep[OF aC2map])
  have ga0: "sorted_wrt (\<lambda>a b. highest_out a + 1 < lowest_out b) (active sats)"
    by (rule out_gap_sorted[OF aC1 aC2 aC4 wfobs])
  have gamap: "sorted_wrt (\<lambda>a b. highest_out a + 1 < lowest_out b) (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats))"
    using ga0 by (simp add: sorted_wrt_map anti_pseq_fn_sat_geom)
  have gf: "sorted_wrt (\<lambda>a b. highest_out a + 1 < lowest_out b) (fst (split_on_opt_time_active Temporal.Past (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)) [] [] [] obs I))"
    unfolding keq by (rule sorted_wrt_filter_keep[OF gamap])
  have kept_nov: "\<not> overlap (fst (split_on_opt_time_active Temporal.Past (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)) [] [] [] obs I)) Temporal.Past"
    by (rule out_gap_imp_no_overlap[OF kept_wf gf])
  show ?thesis using kept_wf kept_sorted kept_nov kept_eok by blast
qed

lemma update_time_sats_updates_wf_extend:
  \<comment> \<open>uwf for the re-anchored unparked@updated: updated via \<open>split_active_extend_wf\<close>/\<open>_eok\<close>; unparked
     (newly-fired parked) via \<open>split_passive_new_wf\<close>/\<open>_eok\<close> with the re-anchored readiness
     (\<open>update_time_parked_ready_extend\<close> lifted to the mapped parked list).\<close>
  assumes wfobs:   "wf_obs_seq obs"
      and wf:      "wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v sats"
      and inv:     "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and le:      "wm_\<alpha> \<le> i"
      and inv_i':  "set pseq_i' = {k. (proj v, k) \<in> absent_below i ooov\<alpha>}"
      and dist_i': "distinct pseq_i'"
  shows "\<forall>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Past (map (\<lambda>sv. anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) (parked sats)) [] [] [] obs I)) @ fst (snd (split_on_opt_time_active Temporal.Past (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)) [] [] [] obs I))). wf_Sat Temporal.Past proj I obs (absent_below i ooov\<alpha>) ooov\<beta> v s \<and> sat_endpoints_ok I obs s"
proof -
  have aC1: "\<forall>s\<in>set (active sats). wf_Sat Temporal.Past proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v s" using wf by (simp add: wf_Sats_live_def)
  have aC6: "\<forall>s\<in>set (active sats). sat_endpoints_ok I obs s" using wf by (simp add: wf_Sats_live_def)
  have sats0wf: "\<forall>s0\<in>set (active sats). wf_Sat Temporal.Past proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v s0 \<and> sat_endpoints_ok I obs s0"
    using aC1 aC6 by blast
  have updated_wf: "\<forall>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Past (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)) [] [] [] obs I))). wf_Sat Temporal.Past proj I obs (absent_below i ooov\<alpha>) ooov\<beta> v s"
    using split_active_extend_wf[OF wfobs inv le sats0wf] by blast
  have updated_eok: "\<forall>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Past (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)) [] [] [] obs I))). sat_endpoints_ok I obs s"
    using split_active_extend_eok[OF wfobs inv le sats0wf] by blast
  have ready_ext: "\<forall>sv\<in>set (parked sats). (v, beta_tp sv) \<in> ooov\<beta> \<and> sequence (anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) = up (get_pseq Temporal.Past (beta_tp sv) pseq_i')"
    by (rule update_time_parked_ready_extend[OF wf inv inv_i' dist_i'])
  have ready_map: "\<forall>s\<in>set (map (\<lambda>sv. anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) (parked sats)). (v, beta_tp s) \<in> ooov\<beta> \<and> sequence s = up (get_pseq Temporal.Past (beta_tp s) pseq_i')"
  proof
    fix s assume "s \<in> set (map (\<lambda>sv. anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) (parked sats))"
    then obtain sv where sv: "sv \<in> set (parked sats)" and es: "s = anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)" by auto
    show "(v, beta_tp s) \<in> ooov\<beta> \<and> sequence s = up (get_pseq Temporal.Past (beta_tp s) pseq_i')"
      using ready_ext sv es by (simp add: anti_pseq_fn_seq_geom)
  qed
  have unparked_wf: "\<forall>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Past (map (\<lambda>sv. anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) (parked sats)) [] [] [] obs I))). wf_Sat Temporal.Past proj I obs (absent_below i ooov\<alpha>) ooov\<beta> v s"
    by (rule split_passive_new_wf[where proj=proj and v=v, OF wfobs inv_i' dist_i' ready_map]) simp
  have unparked_eok: "\<forall>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Past (map (\<lambda>sv. anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) (parked sats)) [] [] [] obs I))). sat_endpoints_ok I obs s"
    by (rule split_passive_new_eok) simp
  show ?thesis using updated_wf updated_eok unparked_wf unparked_eok by auto
qed

lemma alive_tp_mono_obs:
  \<comment> \<open>reverse of \<open>alive_tp_antimono_obs\<close>: if additionally the FRONTIER \<open>fr\<close> is exact (its lower bound
     doesn't rise under the insert), aliveness transfers obs \<rightarrow> obs'.  For NegSince the frontier
     \<open>m = min wm\<close> is below both watermarks, hence a literal (exact), so this applies.\<close>
  assumes wfobs:  "wf_obs_seq obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and exJ:    "\<And>j. j < fr \<Longrightarrow> snd (approximate_ts j obs) = enat (fst (approximate_ts j obs))"
      and exFr:   "0 < fr \<Longrightarrow> snd (approximate_ts fr obs) = enat (fst (approximate_ts fr obs))"
      and alive:  "alive_tp fr I obs j"
  shows "alive_tp fr I (insert_into_obsseq tp ts obs) j"
proof (cases "j < fr")
  case False thus ?thesis unfolding alive_tp_def by simp
next
  case True
  have frpos: "0 < fr" using True by simp
  let ?obs' = "insert_into_obsseq tp ts obs"
  have fj: "approximate_ts j ?obs' = approximate_ts j obs"
    by (rule approximate_ts_insert_exact[OF wfobs notlit tslo tshi exJ[OF True]])
  have ffr: "approximate_ts fr ?obs' = approximate_ts fr obs"
    by (rule approximate_ts_insert_exact[OF wfobs notlit tslo tshi exFr[OF frpos]])
  from alive True have "enat (fst (approximate_ts fr obs)) \<le> enat (fst (approximate_ts j obs)) + right I"
    unfolding alive_tp_def by simp
  thus ?thesis unfolding alive_tp_def using True fj ffr by simp
qed

lemma live_tp_obs_insert_eq:
  \<comment> \<open>under exactness below+at the frontier, \<open>live_tp\<close> is INVARIANT across the TS obs-refinement
     (both \<open>alive_tp_mono_obs\<close> and \<open>alive_tp_antimono_obs\<close>).  Lets the pseq-live / live-\<open>\<beta>\<close>-completeness
     conjuncts carry obs \<rightarrow> obs' in the recompute step.\<close>
  assumes wfobs:  "wf_obs_seq obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and exJ:    "\<And>j. j < fr \<Longrightarrow> snd (approximate_ts j obs) = enat (fst (approximate_ts j obs))"
      and exFr:   "0 < fr \<Longrightarrow> snd (approximate_ts fr obs) = enat (fst (approximate_ts fr obs))"
  shows "live_tp fr I (insert_into_obsseq tp ts obs) j = live_tp fr I obs j"
proof
  assume A: "live_tp fr I (insert_into_obsseq tp ts obs) j"
  have "alive_tp fr I obs j"
    by (rule alive_tp_antimono_obs[OF wfobs notlit tslo tshi exJ A[unfolded live_tp_eq_alive_tp]])
  thus "live_tp fr I obs j" by (simp add: live_tp_eq_alive_tp)
next
  assume A: "live_tp fr I obs j"
  have "alive_tp fr I (insert_into_obsseq tp ts obs) j"
    by (rule alive_tp_mono_obs[OF wfobs notlit tslo tshi exJ exFr A[unfolded live_tp_eq_alive_tp]])
  thus "live_tp fr I (insert_into_obsseq tp ts obs) j" by (simp add: live_tp_eq_alive_tp)
qed

lemma update_time_parked_ready_live:
  assumes wf:    "wf_Sats_live m proj I obs ooov\<alpha> ooov\<beta> v sats"
      and inv':  "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>}"
      and dist': "distinct pseq'"
      and pmax:  "parked_seq_maximal proj ooov\<alpha> v sats"
  shows "\<forall>s\<in>set (parked sats). (v, beta_tp s) \<in> ooov\<beta> \<and> sequence s = up (get_pseq Temporal.Past (beta_tp s) pseq')"
proof
  fix s assume sin: "s \<in> set (parked sats)"
  have b: "(v, beta_tp s) \<in> ooov\<beta>" using wf sin by (simp add: wf_Sats_live_def)
  have run: "\<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> ooov\<alpha>" using wf sin by (simp add: wf_Sats_live_def)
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
  assumes wf:    "wf_Sats_live m proj I obs ooov\<alpha> ooov\<beta> v sats"
      and pmax:  "parked_seq_maximal proj ooov\<alpha> v sats"
  shows "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) (fst (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I))
       \<and> (\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I)). \<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> ooov\<alpha>)
       \<and> (\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I)). (v, beta_tp s) \<in> ooov\<beta>)"
proof -
  have pC3: "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) (parked sats)" using wf by (simp add: wf_Sats_live_def)
  have pC8: "\<forall>s\<in>set (parked sats). (v, beta_tp s) \<in> ooov\<beta>" using wf by (simp add: wf_Sats_live_def)
  have C3: "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) (fst (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I))"
    by (rule sorted_parked_still[OF pC3])
  have ready: "\<forall>s\<in>set (parked sats). beta_tp s \<le> sequence s \<and> (\<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> ooov\<alpha>)"
  proof
    fix s assume sin: "s \<in> set (parked sats)"
    have "\<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> ooov\<alpha>" using wf sin by (simp add: wf_Sats_live_def)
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
      and wf:    "wf_Sats_live m proj I obs ooov\<alpha> ooov\<beta> v sats"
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
  have aC1: "\<forall>s\<in>set (active sats). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s" using wf by (simp add: wf_Sats_live_def)
  have aC2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (active sats)" using wf by (simp add: wf_Sats_live_def)
  have aC4: "\<not> overlap (active sats) Temporal.Past" using wf by (simp add: wf_Sats_live_def)
  have aC6: "\<forall>s\<in>set (active sats). sat_endpoints_ok I obs s" using wf by (simp add: wf_Sats_live_def)
  have aC9: "\<forall>s\<in>set (active sats). \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>" using wf by (simp add: wf_Sats_live_def)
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
      and wf:    "wf_Sats_live m proj I obs ooov\<alpha> ooov\<beta> v sats"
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
  have aC1: "\<forall>s\<in>set (active sats). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s" using wf by (simp add: wf_Sats_live_def)
  have aC6: "\<forall>s\<in>set (active sats). sat_endpoints_ok I obs s" using wf by (simp add: wf_Sats_live_def)
  have aC9: "\<forall>s\<in>set (active sats). \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>" using wf by (simp add: wf_Sats_live_def)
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
  \<comment> \<open>A DEAD tp in a cluster's tp-range lies WITHIN some cluster sat's span: the min-\<open>lowest_tp\<close> sat
     \<open>e\<close> has LIVE \<open>highest_tp\<close>, so \<open>j > highest_tp e\<close> would force \<open>j\<close> live (\<open>live_tp_upward\<close>), contra.
     This is what lets \<open>coverH\<close> hold over the FULL \<open>ooov\<beta>\<close> from only the relativised (live) union cover —
     every output sat is all-alive (\<open>update_sats_time_all_alive\<close>), so dead anchors can't fall in gaps.\<close>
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
      and wf:    "wf_Sats_live m proj I obs ooov\<alpha> ooov\<beta> v sats"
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
  from wf[unfolded wf_Sats_live_def] have C5: "\<forall>i' j'. (v, i', j') \<in> SEQ proj ooov\<alpha> (live_verdicts m I obs ooov\<beta>) \<longrightarrow>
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
  \<comment> \<open>\<open>update_sats_time\<close> preserves all-alive: every output active/parked sat's anchor (highest_tp /
     beta_tp) is one of the INPUT anchors (kept/updated active sats keep highest_tp via \<open>ku_reg\<close>;
     unparked sats get \<open>highest_tp = beta_tp\<close> of an input parked; still-parked keep their beta_tp),
     so input all-alive \<Longrightarrow> output all-alive.  Extracted from \<open>wf_Sats'_update_sats_time\<close> (Since.thy).\<close>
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
  \<comment> \<open>The PRE-fold pieces (kept \<union> unparked \<union> updated) of \<open>update_sats_time\<close> are all-alive — the \<open>ku_alive\<close>
     step of \<open>update_sats_time_all_alive\<close>, exposed for \<open>coverH\<close> (dead anchors can't fall in cluster gaps).\<close>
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
  \<comment> \<open>\<open>update_sats_time\<close> preserves \<open>wf_Sats_live\<close> (the HYBRID: full per-sat wf_Sat + relativised
     completeness).  Per-sat/structural from the \<open>_live\<close> subs; the FULL-\<open>ooov\<beta>\<close> \<open>coverH\<close> for
     \<open>fold_preserves_active_wf\<close> from the LIVE union cover + \<open>update_sats_time_pieces_alive\<close> (dead
     anchors can't fall in cluster gaps, \<open>dead_tp_within_cluster_sat\<close>); completeness relativised
     via \<open>SEQ_live_iff\<close>; all-alive via \<open>update_sats_time_all_alive\<close>; obs\<leftrightarrow>obs' by \<open>live_tp_obs_insert_eq\<close>.\<close>
  assumes wf:     "wf_Sats_live m proj I obs ooov\<alpha> ooov\<beta> v sats"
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
  shows "wf_Sats_live m proj I obs' ooov\<alpha> ooov\<beta> v (fst (update_sats_time Temporal.Past sats obs' I))"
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
    using wf by (simp add: wf_Sats_live_def)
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
    using wf by (simp add: wf_Sats_live_def alive_act_def live_tp_eq_alive_tp)
  have paliveIn: "\<forall>s\<in>set (parked sats). alive_park m I obs s"
    using wf by (simp add: wf_Sats_live_def alive_park_def live_tp_eq_alive_tp)
  have pieces_alive: "\<forall>s\<in>set ?kept \<union> set (?unparked @ ?updated). live_tp m I obs (highest_tp s)"
    using update_sats_time_pieces_alive[OF aaliveIn paliveIn] by (simp add: alive_act_def live_tp_eq_alive_tp)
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
  from wf[unfolded wf_Sats_live_def] have C5in: "\<forall>i j. (v, i, j) \<in> SEQ proj ooov\<alpha> (live_verdicts m I obs ooov\<beta>) \<longrightarrow>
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
    using wf by (simp add: wf_Sats_live_def)
  have ku_live: "\<forall>s\<in>set ?kept \<union> set ?updated. \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>"
  proof
    fix s assume "s \<in> set ?kept \<union> set ?updated"
    then obtain a where a: "a \<in> set (active sats)"
      and seqe: "s = (if new_output a (qual_band I obs' (lowest_tp a) (Ranges.Range (lowest_tp a) (seq a))) \<or> new_output a (qual_band I obs' (highest_tp a) (Ranges.Range (lowest_tp a) (seq a)))
                     then fst (update_sat Temporal.Past a (qual_band I obs' (lowest_tp a) (Ranges.Range (lowest_tp a) (seq a))) (qual_band I obs' (highest_tp a) (Ranges.Range (lowest_tp a) (seq a)))) else a)"
      using split_active_set[of "active sats" "[]" "[]" "[]" obs' I] by auto
    have alt: "lowest_tp a \<le> lowest_out a" using a wf by (auto simp: wf_Sats_live_def wf_Sat_def wf_Sat_pre_def)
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
    hence "live_tp m I obs (highest_tp s)" by (simp add: alive_act_def live_tp_eq_alive_tp)
    thus "live_tp m I obs' (highest_tp s)" unfolding obs' using live_tp_obs_insert_eq[OF wfobs notlit tslo tshi exJ exFr] by simp
  qed
  have a11: "\<forall>s\<in>set ?stillparked. live_tp m I obs' (beta_tp s)"
  proof
    fix s assume "s \<in> set ?stillparked"
    hence "alive_park m I obs s" using outalive result_eq by simp
    hence "live_tp m I obs (beta_tp s)" by (simp add: alive_park_def live_tp_eq_alive_tp)
    thus "live_tp m I obs' (beta_tp s)" unfolding obs' using live_tp_obs_insert_eq[OF wfobs notlit tslo tshi exJ exFr] by simp
  qed
  show ?thesis unfolding result_eq
    by (simp only: wf_Sats_live_def Sats.sel lvbridge)
       (intro conjI; (rule a1 | rule a2 | rule p3 | rule a4 | rule a6 | rule p7 | rule p8 | rule C5 | rule a9 | rule a10 | rule a11))
qed

lemma neg_reanti_idem_live:
  \<comment> \<open>\<open>neg_reanti_idem\<close> for \<open>wf_Sats_live\<close> (uses only conj 1 per-sat + conj 6 parked-run, shared with \<open>wf_Sats\<close>).\<close>
  assumes wf:   "wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v sats"
      and amax: "active_seq_maximal proj (absent_below wm_\<alpha> ooov\<alpha>) v sats"
      and pmax: "parked_seq_maximal proj (absent_below wm_\<alpha> ooov\<alpha>) v sats"
      and inv:  "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
  shows "Sats (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (wm_\<alpha> - 1)) (active sats))
              (map (\<lambda>sv. anti_pseq_fn_seq Temporal.Past sv pseq (wm_\<alpha> - 1)) (parked sats)) = sats"
proof -
  have A: "map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (wm_\<alpha> - 1)) (active sats) = active sats"
  proof (rule map_idI)
    fix s assume s: "s \<in> set (active sats)"
    have wfs: "wf_Sat Temporal.Past proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v s" using wf s unfolding wf_Sats_live_def by blast
    have sm: "(proj v, seq s + 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>" using amax s unfolding active_seq_maximal_def by blast
    show "anti_pseq_fn_sat Temporal.Past s pseq (wm_\<alpha> - 1) = s" by (rule anti_pseq_fn_sat_idem[OF wfs sm inv])
  qed
  have P: "map (\<lambda>sv. anti_pseq_fn_seq Temporal.Past sv pseq (wm_\<alpha> - 1)) (parked sats) = parked sats"
  proof (rule map_idI)
    fix sv assume sv: "sv \<in> set (parked sats)"
    have run: "\<forall>k\<in>{beta_tp sv + 1 .. sequence sv}. (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>" using wf sv unfolding wf_Sats_live_def by blast
    have bm: "beta_tp sv \<le> sequence sv" using pmax sv unfolding parked_seq_maximal_def by blast
    have sm: "(proj v, sequence sv + 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>" using pmax sv unfolding parked_seq_maximal_def by blast
    show "anti_pseq_fn_seq Temporal.Past sv pseq (wm_\<alpha> - 1) = sv" by (rule anti_pseq_fn_seq_idem[where proj=proj and v=v and wm_\<alpha>=wm_\<alpha> and ooov\<alpha>=ooov\<alpha>, OF run bm sm inv])
  qed
  show ?thesis using A P by (cases sats) simp
qed

lemma wf_Sats_update_sats_time_live_extend:
  \<comment> \<open>Adv aggregate: \<open>update_sats_time\<close> over the RE-ANCHORED sats preserves \<open>wf_Sats_live\<close> while GROWING
     the slot \<open>absent_below wm_\<alpha> \<rightarrow> absent_below i\<close> (obs UNCHANGED).  Mirror of \<open>wf_Sats_update_sats_time_live\<close>
     with the extend sub-lemmas (kept/updates/parked/cover-extend) + the step-form core.\<close>
  assumes wfobs:   "wf_obs_seq obs"
      and wf:      "wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v sats"
      and inv:     "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and le:      "wm_\<alpha> \<le> i"
      and inv_i':  "set pseq_i' = {k. (proj v, k) \<in> absent_below i ooov\<alpha>}"
      and dist_i': "distinct pseq_i'"
  shows "wf_Sats_live m proj I obs (absent_below i ooov\<alpha>) ooov\<beta> v
           (fst (update_sats_time Temporal.Past (Sats (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)) (map (\<lambda>sv. anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) (parked sats))) obs I))"
proof -
  let ?kept = "fst (split_on_opt_time_active Temporal.Past (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)) [] [] [] obs I)"
  let ?updated = "fst (snd (split_on_opt_time_active Temporal.Past (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)) [] [] [] obs I))"
  let ?unparked = "fst (snd (split_on_opt_time_passive Temporal.Past (map (\<lambda>sv. anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) (parked sats)) [] [] [] obs I))"
  let ?stillparked = "fst (split_on_opt_time_passive Temporal.Past (map (\<lambda>sv. anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) (parked sats)) [] [] [] obs I)"
  let ?new_active = "fst (apply_updates_list Temporal.Past ?kept (?unparked @ ?updated) [])"
  have result_eq: "fst (update_sats_time Temporal.Past (Sats (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)) (map (\<lambda>sv. anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) (parked sats))) obs I) = Sats ?new_active ?stillparked"
    by (simp add: update_sats_time_def Let_def split: prod.split)
  have nae: "?new_active = foldl (\<lambda>Aa x. fst (insert_into_active_inner Temporal.Past Aa x False)) ?kept (?unparked @ ?updated)"
    by (rule apply_updates_list_fst)
  have p3: "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) ?stillparked"
   and p7: "\<forall>s\<in>set ?stillparked. \<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> absent_below i ooov\<alpha>"
   and p8: "\<forall>s\<in>set ?stillparked. (v, beta_tp s) \<in> ooov\<beta>"
    using update_time_sats_parked_wf_extend[OF wf inv] by blast+
  have kc1: "\<forall>s\<in>set ?kept. wf_Sat Temporal.Past proj I obs (absent_below i ooov\<alpha>) ooov\<beta> v s"
   and kc2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) ?kept"
   and kc4: "\<not> overlap ?kept Temporal.Past"
   and kc6: "\<forall>s\<in>set ?kept. sat_endpoints_ok I obs s"
    using update_time_sats_kept_wf_extend[OF wfobs wf inv le] by blast+
  have uwf: "\<forall>s\<in>set (?unparked @ ?updated). wf_Sat Temporal.Past proj I obs (absent_below i ooov\<alpha>) ooov\<beta> v s \<and> sat_endpoints_ok I obs s"
    using update_time_sats_updates_wf_extend[OF wfobs wf inv le inv_i' dist_i'] by blast
  have src_sorted: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats))"
    using wf by (simp add: wf_Sats_live_def sorted_wrt_map anti_pseq_fn_sat_geom)
  have ku_reg: "\<forall>s\<in>set ?kept \<union> set ?updated. \<exists>a\<in>set (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)). lowest_tp s = lowest_tp a \<and> highest_tp s = highest_tp a"
  proof
    fix s assume "s \<in> set ?kept \<union> set ?updated"
    hence "s \<in> (\<lambda>e. if new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                      \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                  then fst (update_sat Temporal.Past e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                                                      (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))
                  else e) ` set (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats))"
      using split_active_set[of "map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)" "[]" "[]" "[]" obs I] by auto
    then obtain e where ein: "e \<in> set (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats))" and seqe: "s = (if new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                        \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                    then fst (update_sat Temporal.Past e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                                                        (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))
                    else e)" by blast
    show "\<exists>a\<in>set (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)). lowest_tp s = lowest_tp a \<and> highest_tp s = highest_tp a"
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
  have ucovL: "\<forall>j q. (v, q, j) \<in> SEQ proj (absent_below i ooov\<alpha>) (live_verdicts m I obs ooov\<beta>) \<longrightarrow> tp_qualifies I obs j q \<longrightarrow>
       (\<exists>e\<in>set ?kept \<union> set ?unparked \<union> set ?updated. lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
    using update_time_union_cover_extend[OF wfobs wf inv le inv_i' dist_i'] by blast
  have aaliveIn: "\<forall>s\<in>set (active (Sats (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)) (map (\<lambda>sv. anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) (parked sats)))). alive_act m I obs s"
    using wf by (auto simp: wf_Sats_live_def alive_act_def live_tp_eq_alive_tp anti_pseq_fn_sat_geom)
  have paliveIn: "\<forall>s\<in>set (parked (Sats (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)) (map (\<lambda>sv. anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) (parked sats)))). alive_park m I obs s"
    using wf by (auto simp: wf_Sats_live_def alive_park_def live_tp_eq_alive_tp anti_pseq_fn_seq_geom)
  have pieces_alive: "\<forall>s\<in>set ?kept \<union> set (?unparked @ ?updated). live_tp m I obs (highest_tp s)"
    using update_sats_time_pieces_alive[OF aaliveIn paliveIn] by (simp add: alive_act_def live_tp_eq_alive_tp)
  have coverH: "\<And>Css'. cl_inv proj I obs (absent_below i ooov\<alpha>) ooov\<beta> v Css' \<Longrightarrow> \<Union> (set Css') = set ?kept \<union> set (?unparked @ ?updated) \<Longrightarrow>
       (\<forall>S\<in>set Css'. \<forall>j q. Min (lowest_tp ` S) \<le> j \<longrightarrow> j \<le> Max (highest_tp ` S) \<longrightarrow> (v,q,j) \<in> SEQ proj (absent_below i ooov\<alpha>) ooov\<beta>
           \<longrightarrow> tp_qualifies I obs j q \<longrightarrow> (\<exists>e\<in>S. lowest_tp e \<le> j \<and> j \<le> highest_tp e))"
  proof -
    fix Css' assume clinv: "cl_inv proj I obs (absent_below i ooov\<alpha>) ooov\<beta> v Css'"
      and un: "\<Union> (set Css') = set ?kept \<union> set (?unparked @ ?updated)"
    show "\<forall>S\<in>set Css'. \<forall>j q. Min (lowest_tp ` S) \<le> j \<longrightarrow> j \<le> Max (highest_tp ` S) \<longrightarrow> (v,q,j) \<in> SEQ proj (absent_below i ooov\<alpha>) ooov\<beta>
           \<longrightarrow> tp_qualifies I obs j q \<longrightarrow> (\<exists>e\<in>S. lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
    proof (intro ballI allI impI)
      fix S j q assume S: "S \<in> set Css'" and jlo: "Min (lowest_tp ` S) \<le> j" and jhi: "j \<le> Max (highest_tp ` S)"
        and sq: "(v,q,j) \<in> SEQ proj (absent_below i ooov\<alpha>) ooov\<beta>" and ir: "tp_qualifies I obs j q"
      show "\<exists>e\<in>S. lowest_tp e \<le> j \<and> j \<le> highest_tp e"
      proof (cases "live_tp m I obs j")
        case True
        have sqL: "(v,q,j) \<in> SEQ proj (absent_below i ooov\<alpha>) (live_verdicts m I obs ooov\<beta>)" using sq True by (simp add: SEQ_live_iff)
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
  have a1: "\<forall>s\<in>set ?new_active. wf_Sat Temporal.Past proj I obs (absent_below i ooov\<alpha>) ooov\<beta> v s"
   and a2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) ?new_active"
   and a4: "\<not> overlap ?new_active Temporal.Past"
   and a6: "\<forall>s\<in>set ?new_active. sat_endpoints_ok I obs s"
    using fold_preserves_active_wf[OF wfobs kc1 kc2 kc4 kc6 uwf nopart coverH] by blast+
  have C5: "\<forall>i' j. (v, i', j) \<in> SEQ proj (absent_below i ooov\<alpha>) (live_verdicts m I obs ooov\<beta>) \<longrightarrow>
      (if \<exists>i''. (v, i'', j) \<in> SEQ proj (absent_below i ooov\<alpha>) (live_verdicts m I obs ooov\<beta>) \<and> tp_qualifies I obs j i''
       then \<exists>s\<in>set ?new_active. j \<in> {lowest_tp s..highest_tp s}
       else \<exists>s\<in>set ?stillparked. beta_tp s = j)"
  proof (intro allI impI)
    fix i' j assume seqij: "(v, i', j) \<in> SEQ proj (absent_below i ooov\<alpha>) (live_verdicts m I obs ooov\<beta>)"
    have livej: "live_tp m I obs j" using seqij by (auto simp: SEQ_def live_verdicts_def)
    have bjL: "(v, j) \<in> live_verdicts m I obs ooov\<beta>" using seqij by (auto simp: SEQ_def)
    have triv_w: "(v, j, j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (live_verdicts m I obs ooov\<beta>)" using bjL by (auto simp: SEQ_def)
    from wf[unfolded wf_Sats_live_def] have C5in: "\<forall>ia j'. (v,ia,j') \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (live_verdicts m I obs ooov\<beta>) \<longrightarrow>
        (if \<exists>i''. (v,i'',j') \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (live_verdicts m I obs ooov\<beta>) \<and> tp_qualifies I obs j' i''
         then \<exists>s\<in>set (active sats). j' \<in> {lowest_tp s..highest_tp s}
         else \<exists>s\<in>set (parked sats). beta_tp s = j')" by blast
    show "if \<exists>i''. (v, i'', j) \<in> SEQ proj (absent_below i ooov\<alpha>) (live_verdicts m I obs ooov\<beta>) \<and> tp_qualifies I obs j i''
          then \<exists>s\<in>set ?new_active. j \<in> {lowest_tp s..highest_tp s}
          else \<exists>s\<in>set ?stillparked. beta_tp s = j"
    proof (cases "\<exists>i''. (v, i'', j) \<in> SEQ proj (absent_below i ooov\<alpha>) (live_verdicts m I obs ooov\<beta>) \<and> tp_qualifies I obs j i''")
      case True
      then obtain i'' where i'': "(v, i'', j) \<in> SEQ proj (absent_below i ooov\<alpha>) (live_verdicts m I obs ooov\<beta>)" "tp_qualifies I obs j i''" by blast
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
      have noi_w: "\<not> (\<exists>i''. (v,i'',j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (live_verdicts m I obs ooov\<beta>) \<and> tp_qualifies I obs j i'')"
      proof
        assume "\<exists>i''. (v,i'',j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (live_verdicts m I obs ooov\<beta>) \<and> tp_qualifies I obs j i''"
        then obtain i'' where si: "(v,i'',j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (live_verdicts m I obs ooov\<beta>)" and iri: "tp_qualifies I obs j i''" by blast
        have "(v,i'',j) \<in> SEQ proj (absent_below i ooov\<alpha>) (live_verdicts m I obs ooov\<beta>)" using si le by (auto simp: SEQ_def absent_below_def)
        with iri False show False by blast
      qed
      have "\<exists>s\<in>set (parked sats). beta_tp s = j" using C5in[rule_format, OF triv_w] noi_w by simp
      then obtain s0 where s0: "s0 \<in> set (parked sats)" and bt: "beta_tp s0 = j" by blast
      have rdy: "(v, beta_tp s0) \<in> ooov\<beta> \<and> sequence (anti_pseq_fn_seq Temporal.Past s0 pseq (i - 1)) = up (get_pseq Temporal.Past (beta_tp s0) pseq_i')"
        using update_time_parked_ready_extend[OF wf inv inv_i' dist_i'] s0 by blast
      have bj0: "(v, beta_tp (anti_pseq_fn_seq Temporal.Past s0 pseq (i - 1))) \<in> ooov\<beta>" using rdy by (simp add: anti_pseq_fn_seq_geom)
      have seqr: "sequence (anti_pseq_fn_seq Temporal.Past s0 pseq (i - 1)) = up (get_pseq Temporal.Past (beta_tp (anti_pseq_fn_seq Temporal.Past s0 pseq (i - 1))) pseq_i')" using rdy by (simp add: anti_pseq_fn_seq_geom)
      have notfire: "\<not> (\<exists>sat_val ov. compute_sat Temporal.Past (beta_tp (anti_pseq_fn_seq Temporal.Past s0 pseq (i - 1))) I obs [beta_tp (anti_pseq_fn_seq Temporal.Past s0 pseq (i - 1)) ..< Suc (sequence (anti_pseq_fn_seq Temporal.Past s0 pseq (i - 1)))] = (Inr sat_val, ov))"
      proof
        assume "\<exists>sat_val ov. compute_sat Temporal.Past (beta_tp (anti_pseq_fn_seq Temporal.Past s0 pseq (i - 1))) I obs [beta_tp (anti_pseq_fn_seq Temporal.Past s0 pseq (i - 1)) ..< Suc (sequence (anti_pseq_fn_seq Temporal.Past s0 pseq (i - 1)))] = (Inr sat_val, ov)"
        then obtain sat_val ov where csInr: "compute_sat Temporal.Past (beta_tp (anti_pseq_fn_seq Temporal.Past s0 pseq (i - 1))) I obs [beta_tp (anti_pseq_fn_seq Temporal.Past s0 pseq (i - 1)) ..< Suc (sequence (anti_pseq_fn_seq Temporal.Past s0 pseq (i - 1)))] = (Inr sat_val, ov)" by blast
        have ab: "active_beta proj (absent_below i ooov\<alpha>) ooov\<beta> I obs v (beta_tp (anti_pseq_fn_seq Temporal.Past s0 pseq (i - 1)))"
          by (rule fires_imp_active[where proj=proj and v=v, OF inv_i' bj0 seqr csInr])
        from ab obtain i'' where "(v,i'',beta_tp (anti_pseq_fn_seq Temporal.Past s0 pseq (i - 1))) \<in> SEQ proj (absent_below i ooov\<alpha>) ooov\<beta>" and "tp_qualifies I obs (beta_tp (anti_pseq_fn_seq Temporal.Past s0 pseq (i - 1))) i''"
          by (auto simp: active_beta_def)
        hence "(v,i'',j) \<in> SEQ proj (absent_below i ooov\<alpha>) (live_verdicts m I obs ooov\<beta>) \<and> tp_qualifies I obs j i''"
          using bt livej by (auto simp: SEQ_def live_verdicts_def anti_pseq_fn_seq_geom)
        thus False using False by blast
      qed
      have isl: "isl (fst (compute_sat Temporal.Past (beta_tp (anti_pseq_fn_seq Temporal.Past s0 pseq (i - 1))) I obs [beta_tp (anti_pseq_fn_seq Temporal.Past s0 pseq (i - 1)) ..< Suc (sequence (anti_pseq_fn_seq Temporal.Past s0 pseq (i - 1)))]))"
      proof (rule ccontr)
        assume "\<not> isl (fst (compute_sat Temporal.Past (beta_tp (anti_pseq_fn_seq Temporal.Past s0 pseq (i - 1))) I obs [beta_tp (anti_pseq_fn_seq Temporal.Past s0 pseq (i - 1)) ..< Suc (sequence (anti_pseq_fn_seq Temporal.Past s0 pseq (i - 1)))]))"
        then obtain b where "fst (compute_sat Temporal.Past (beta_tp (anti_pseq_fn_seq Temporal.Past s0 pseq (i - 1))) I obs [beta_tp (anti_pseq_fn_seq Temporal.Past s0 pseq (i - 1)) ..< Suc (sequence (anti_pseq_fn_seq Temporal.Past s0 pseq (i - 1)))]) = Inr b" by (cases "fst (compute_sat Temporal.Past (beta_tp (anti_pseq_fn_seq Temporal.Past s0 pseq (i - 1))) I obs [beta_tp (anti_pseq_fn_seq Temporal.Past s0 pseq (i - 1)) ..< Suc (sequence (anti_pseq_fn_seq Temporal.Past s0 pseq (i - 1)))])") auto
        hence "compute_sat Temporal.Past (beta_tp (anti_pseq_fn_seq Temporal.Past s0 pseq (i - 1))) I obs [beta_tp (anti_pseq_fn_seq Temporal.Past s0 pseq (i - 1)) ..< Suc (sequence (anti_pseq_fn_seq Temporal.Past s0 pseq (i - 1)))] = (Inr b, snd (compute_sat Temporal.Past (beta_tp (anti_pseq_fn_seq Temporal.Past s0 pseq (i - 1))) I obs [beta_tp (anti_pseq_fn_seq Temporal.Past s0 pseq (i - 1)) ..< Suc (sequence (anti_pseq_fn_seq Temporal.Past s0 pseq (i - 1)))]))" by (metis prod.collapse)
        thus False using notfire by blast
      qed
      have psin: "(anti_pseq_fn_seq Temporal.Past s0 pseq (i - 1)) \<in> set (map (\<lambda>sv. anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) (parked sats))" using s0 by auto
      have btaseq: "beta_tp (anti_pseq_fn_seq Temporal.Past s0 pseq (i - 1)) = j" using bt by (simp add: anti_pseq_fn_seq_geom)
      have "(anti_pseq_fn_seq Temporal.Past s0 pseq (i - 1)) \<in> set (filter (\<lambda>s. isl (fst (compute_sat Temporal.Past (beta_tp s) I obs [beta_tp s ..< Suc (sequence s)]))) (map (\<lambda>sv. anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) (parked sats)))"
        using psin isl by simp
      hence "beta_tp (anti_pseq_fn_seq Temporal.Past s0 pseq (i - 1)) \<in> set (map beta_tp ?stillparked)"
        unfolding split_passive_old_beta by simp
      hence "\<exists>s\<in>set ?stillparked. beta_tp s = j" using btaseq by auto
      thus ?thesis by (simp only: if_not_P[OF False])
    qed
  qed
  have act_live: "\<forall>s\<in>set (active sats). \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>"
    using wf by (simp add: wf_Sats_live_def)
  have act_live_i: "\<forall>s\<in>set (active sats). \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> absent_below i ooov\<alpha>"
    using act_live le by (auto simp: absent_below_def) (meson atLeastAtMost_iff order_less_le_trans)
  have ku_live: "\<forall>s\<in>set ?kept \<union> set ?updated. \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> absent_below i ooov\<alpha>"
  proof
    fix s assume "s \<in> set ?kept \<union> set ?updated"
    hence "s \<in> (\<lambda>e. if new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                      \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                  then fst (update_sat Temporal.Past e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                                                      (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))
                  else e) ` set (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats))"
      using split_active_set[of "map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)" "[]" "[]" "[]" obs I] by auto
    then obtain e where ein: "e \<in> set (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats))" and seqe: "s = (if new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                        \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                    then fst (update_sat Temporal.Past e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                                                        (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))
                    else e)" by blast
    from ein obtain a where ain: "a \<in> set (active sats)" and ea: "e = anti_pseq_fn_sat Temporal.Past a pseq (i - 1)" by auto
    have alt: "lowest_tp a \<le> lowest_out a" using ain wf by (auto simp: wf_Sats_live_def wf_Sat_def wf_Sat_pre_def)
    have geomE: "lowest_tp e = lowest_tp a \<and> lowest_out e = lowest_out a" using ea by (simp add: anti_pseq_fn_sat_geom)
    have "lowest_tp s = lowest_tp e \<and> lowest_out s \<le> lowest_out e"
      using seqe geomE alt by (auto simp: update_sat_def Let_def split: if_splits prod.split Ranges.split)
    hence "lowest_tp s = lowest_tp a \<and> lowest_out s \<le> lowest_out a" using geomE by simp
    thus "\<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> absent_below i ooov\<alpha>" using ain act_live_i by force
  qed
  have unp_live: "\<forall>s\<in>set ?unparked. \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> absent_below i ooov\<alpha>"
  proof
    fix s assume sin: "s \<in> set ?unparked"
    have wfs: "wf_Sat Temporal.Past proj I obs (absent_below i ooov\<alpha>) ooov\<beta> v s" using uwf sin by auto
    have pt: "lowest_tp s = highest_tp s" using unp_pts sin by auto
    have reach: "{lowest_out s..highest_out s} = {q. \<exists>j. (v,q,j) \<in> SEQ proj (absent_below i ooov\<alpha>) ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s \<and> tp_qualifies I obs j q}"
      using wfs by (simp add: wf_Sat_def)
    have lohi: "lowest_out s \<le> highest_out s" using wfs by (simp add: wf_Sat_def wf_Sat_pre_def)
    hence "lowest_out s \<in> {lowest_out s..highest_out s}" by simp
    with reach obtain j where seqj: "(v, lowest_out s, j) \<in> SEQ proj (absent_below i ooov\<alpha>) ooov\<beta>" and jb: "lowest_tp s \<le> j" "j \<le> highest_tp s" by blast
    from jb pt have "j = lowest_tp s" by simp
    with seqj have "(v, lowest_out s, lowest_tp s) \<in> SEQ proj (absent_below i ooov\<alpha>) ooov\<beta>" by simp
    thus "\<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> absent_below i ooov\<alpha>" by (auto simp: SEQ_def)
  qed
  have kept_live: "\<forall>s\<in>set ?kept. \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> absent_below i ooov\<alpha>" using ku_live by auto
  have upd_live: "\<forall>x\<in>set (?unparked @ ?updated). \<forall>k\<in>{lowest_tp x + 1 .. lowest_out x}. (proj v, k) \<in> absent_below i ooov\<alpha>"
    using ku_live unp_live by auto
  have a9: "\<forall>s\<in>set ?new_active. \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> absent_below i ooov\<alpha>"
    using apply_updates_list_run_covered[where proj=proj and v=v and ooov\<alpha>="absent_below i ooov\<alpha>", OF kept_live upd_live] by simp
  have outalive: "(\<forall>s\<in>set (active (fst (update_sats_time Temporal.Past (Sats (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)) (map (\<lambda>sv. anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) (parked sats))) obs I))). alive_act m I obs s)
       \<and> (\<forall>s\<in>set (parked (fst (update_sats_time Temporal.Past (Sats (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)) (map (\<lambda>sv. anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) (parked sats))) obs I))). alive_park m I obs s)"
    by (rule update_sats_time_all_alive[OF aaliveIn paliveIn])
  have a10: "\<forall>s\<in>set ?new_active. live_tp m I obs (highest_tp s)"
    using outalive result_eq by (simp add: alive_act_def live_tp_eq_alive_tp)
  have a11: "\<forall>s\<in>set ?stillparked. live_tp m I obs (beta_tp s)"
    using outalive result_eq by (simp add: alive_park_def live_tp_eq_alive_tp)
  show ?thesis unfolding result_eq
    by (simp only: wf_Sats_live_def Sats.sel)
       (intro conjI; (rule a1 | rule a2 | rule p3 | rule a4 | rule a6 | rule p7 | rule p8 | rule C5 | rule a9 | rule a10 | rule a11))
qed

lemma wf_Sats_live_neg_comp_res_extend:
  \<comment> \<open>Adv per-cell: under the frame \<open>i-1\<close> (frontier ADVANCE, obs UNCHANGED) \<open>neg_comp_res\<close> does NOT collapse \<dash>
     it re-anchors then \<open>update_sats_time\<close>; by \<open>neg_comp_res_def\<close> this equals the re-anchored aggregate
     \<open>wf_Sats_update_sats_time_live_extend\<close>, growing the slot \<open>absent_below wm_\<alpha> \<rightarrow> absent_below i\<close>.\<close>
  assumes wf:      "wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v sats"
      and inv:     "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and le:      "wm_\<alpha> \<le> i"
      and wfobs:   "wf_obs_seq obs"
      and inv_i':  "set pseq_i' = {k. (proj v, k) \<in> absent_below i ooov\<alpha>}"
      and dist_i': "distinct pseq_i'"
  shows "wf_Sats_live m proj I obs (absent_below i ooov\<alpha>) ooov\<beta> v (fst (neg_comp_res Temporal.Past i sats obs I pseq (i - 1)))"
proof -
  have nc: "neg_comp_res Temporal.Past i sats obs I pseq (i - 1)
          = update_sats_time Temporal.Past (Sats (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)) (map (\<lambda>sv. anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) (parked sats))) obs I"
    by (simp add: neg_comp_res_def Let_def)
  show ?thesis unfolding nc by (rule wf_Sats_update_sats_time_live_extend[OF wfobs wf inv le inv_i' dist_i'])
qed

lemma wf_Sats_live_neg_comp_res:
  \<comment> \<open>\<open>wf_Sats_neg_comp_res\<close> for \<open>wf_Sats_live\<close>: under maximality \<open>neg_comp_res\<close> collapses to
     \<open>update_sats_time\<close> (\<open>neg_reanti_idem_live\<close>), then \<open>wf_Sats_update_sats_time_live\<close>.  This is the
     per-cell recompute preservation for \<open>wf_negi_gc\<close>.\<close>
  assumes wf:     "wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v sats"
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
  shows "wf_Sats_live m proj I obs' (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v
           (fst (neg_comp_res Temporal.Past tp sats obs' I pseq (wm_\<alpha> - 1)))"
proof -
  have nc: "neg_comp_res Temporal.Past tp sats obs' I pseq (wm_\<alpha> - 1) = update_sats_time Temporal.Past sats obs' I"
    apply (simp add: neg_comp_res_def Let_def neg_reanti_idem_live[OF wf amax pmax inv])
    using amax inv wf neg_reanti_idem_live pmax by fastforce
  define pseq' where "pseq' = filter (\<lambda>k. (proj v, k) \<notin> ooov\<alpha>) [0..<wm_\<alpha>]"
  have inv': "set pseq' = {k. (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>}"
    by (auto simp: pseq'_def absent_below_def)
  have dist': "distinct pseq'" by (simp add: pseq'_def)
  show ?thesis
    unfolding nc by (rule wf_Sats_update_sats_time_live[OF wf obs' wfobs notlit tslo tshi amax pmax inv' dist' exJ exFr])
qed

lemma wf_Sats_live_neg_comp_res_gc:
  \<comment> \<open>\<open>wf_Sats_live_neg_comp_res\<close> for the LIVE pseq of \<open>wf_negi_gc\<close>: by \<open>neg_comp_res_pseq_cong\<close> the
     live pseq gives the same result as the reconstructed full pseq (all-alive \<Longrightarrow> no GC-removed \<alpha>-point
     above a live anchor, \<open>live_pseq_above_eq\<close>), reducing to the full-pseq \<open>wf_Sats_live_neg_comp_res\<close>.\<close>
  assumes wf:     "wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v sats"
      and amax:   "active_seq_maximal proj (absent_below wm_\<alpha> ooov\<alpha>) v sats"
      and pmax:   "parked_seq_maximal proj (absent_below wm_\<alpha> ooov\<alpha>) v sats"
      and invlive: "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> live_tp m I obs k}"
      and aalive: "\<forall>s\<in>set (active sats). live_tp m I obs (highest_tp s)"
      and palive: "\<forall>s\<in>set (parked sats). live_tp m I obs (beta_tp s)"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and wfobs:  "wf_obs_seq obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and exJ:    "\<And>j. j < m \<Longrightarrow> snd (approximate_ts j obs) = enat (fst (approximate_ts j obs))"
      and exFr:   "0 < m \<Longrightarrow> snd (approximate_ts m obs) = enat (fst (approximate_ts m obs))"
  shows "wf_Sats_live m proj I obs' (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v
           (fst (neg_comp_res Temporal.Past tp sats obs' I pseq (wm_\<alpha> - 1)))"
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
  show ?thesis
    unfolding eq by (rule wf_Sats_live_neg_comp_res[OF wf amax pmax setf obs' wfobs notlit tslo tshi exJ exFr])
qed

lemma wf_Sats_live_neg_comp_res_extend_gc:
  \<comment> \<open>Adv per-cell for the LIVE pseq of \<open>wf_negi_gc\<close> (frame i-1, frontier ADVANCE, obs UNCHANGED):
     \<open>neg_comp_res_pseq_cong\<close> reduces the live pseq to the reconstructed full pseq above each live anchor
     (\<open>live_pseq_above_eq\<close>, all-alive), then the full-pseq EXTEND \<open>wf_Sats_live_neg_comp_res_extend\<close>.
     NB no maximality/exJ/exFr needed (the EXTEND aggregate doesn't use them; obs is unchanged).\<close>
  assumes wf:      "wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v sats"
      and invlive: "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> live_tp m I obs k}"
      and aalive:  "\<forall>s\<in>set (active sats). live_tp m I obs (highest_tp s)"
      and palive:  "\<forall>s\<in>set (parked sats). live_tp m I obs (beta_tp s)"
      and le:      "wm_\<alpha> \<le> i"
      and wfobs:   "wf_obs_seq obs"
      and inv_i':  "set pseq_i' = {k. (proj v, k) \<in> absent_below i ooov\<alpha>}"
      and dist_i': "distinct pseq_i'"
  shows "wf_Sats_live m proj I obs (absent_below i ooov\<alpha>) ooov\<beta> v
           (fst (neg_comp_res Temporal.Past i sats obs I pseq (i - 1)))"
proof -
  define pseq_full where "pseq_full = sorted_list_of_set {k. (proj v, k) \<in> ooov\<alpha>}"
  have fin: "finite {k. (proj v, k) \<in> ooov\<alpha>}"
  proof (rule finite_subset[of _ "set pseq \<union> {0..<m}"])
    show "{k. (proj v, k) \<in> ooov\<alpha>} \<subseteq> set pseq \<union> {0..<m}"
      using invlive by (simp add: live_tp_def) fastforce
  qed simp
  have setf: "set pseq_full = {k. (proj v, k) \<in> ooov\<alpha>}"
    unfolding pseq_full_def using fin by simp
  have eq: "neg_comp_res Temporal.Past i sats obs I pseq (i - 1)
          = neg_comp_res Temporal.Past i sats obs I pseq_full (i - 1)"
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
  show ?thesis
    unfolding eq by (rule wf_Sats_live_neg_comp_res_extend[OF wf setf le wfobs inv_i' dist_i'])
qed

lemma neg_comp_res_live_eq_update:
  \<comment> \<open>Output-side \<open>nc\<close> handle: under maximality + all-alive + the LIVE pseq, \<open>neg_comp_res\<close> collapses to plain
     \<open>update_sats_time\<close> (\<open>neg_comp_res_pseq_cong\<close> reduces the live pseq to the full pseq above each live anchor,
     then \<open>neg_reanti_idem_live\<close>).  \<open>wf_Sats_live_neg_comp_res_gc\<close> used this only internally; \<open>update_time_out_gc\<close>
     needs it explicitly for \<open>perw\<close> in \<open>neg_compute_results_out_gc\<close>.\<close>
  assumes wf:     "wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v sats"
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

lemma neg_compute_results_dom:
  \<comment> \<open>domain of the recomputed mapping = the \<alpha>-keys of back_index (same as insert_time_dom).\<close>
  "(fst (neg_compute_results Temporal.Past tp obs' I \<alpha>f back_index sats_seqs) \<alpha>_key = None)
     = (\<alpha>_key \<notin> fst ` set back_index)"
  by (simp add: neg_compute_results_def Let_def map_of_zip_map set_back_index_all_\<alpha>)

lemma neg_compute_results_lookup:
  \<comment> \<open>per-\<alpha> lookup of the recomputed mapping: pseq kept, inner re-keyed via neg_comp_res (analog of insert_time_lookup).\<close>
  assumes a: "sats_seqs \<alpha>_key = Some (inner, pseq)" and m: "\<alpha>_key \<in> fst ` set back_index"
  shows "fst (neg_compute_results Temporal.Past tp obs' I \<alpha>f back_index sats_seqs) \<alpha>_key
       = Some (map_of (zip (back_index_all_\<beta> \<alpha>_key back_index)
              (map (\<lambda>\<beta>. fst (case inner \<beta> of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res Temporal.Past tp sats obs' I pseq \<alpha>f))
                   (back_index_all_\<beta> \<alpha>_key back_index))), pseq)"
  using a m by (simp add: neg_compute_results_def Let_def map_of_zip_map set_back_index_all_\<alpha> comp_def)

lemma wf_negi_gc_neg_compute_results:
  \<comment> \<open>Producer 2/3 for \<open>wf_negi_gc\<close> (the GC/relativised invariant): the TS recompute \<open>neg_compute_results\<close>
     preserves \<open>wf_negi_gc\<close>.  Mirror of \<open>wf_negi_neg_compute_results\<close> but per-cell uses the hybrid
     \<open>wf_Sats_live_neg_comp_res_gc\<close> (live pseq \<rightarrow> wf_Sats_live obs'); back_index/pseq unchanged so the domain
     ties, pseq-live set and live-\<beta> completeness carry, bridged obs\<rightarrow>obs' by \<open>live_tp_obs_insert_eq\<close>.\<close>
  assumes wf:     "wf_negi_gc Temporal.Past m wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and seqmax: "\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow> active_seq_maximal proj (absent_below wm_\<alpha> ooov\<alpha>) \<beta>_key sats"
      and pseqmax: "\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow> parked_seq_maximal proj (absent_below wm_\<alpha> ooov\<alpha>) \<beta>_key sats"
      and exJ:    "\<And>j. j < m \<Longrightarrow> snd (approximate_ts j obs) = enat (fst (approximate_ts j obs))"
      and exFr:   "0 < m \<Longrightarrow> snd (approximate_ts m obs) = enat (fst (approximate_ts m obs))"
  shows "wf_negi_gc Temporal.Past m wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs' attrs back_index
           (fst (neg_compute_results Temporal.Past tp obs' I (wm_\<alpha> - 1) back_index sats_seqs))"
proof -
  let ?ss' = "fst (neg_compute_results Temporal.Past tp obs' I (wm_\<alpha> - 1) back_index sats_seqs)"
  from wf[unfolded wf_negi_gc_def] have S1: "f 1 = wm_\<alpha>" and S2: "f 2 = wm_\<beta>"
    and S3: "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)" and Sobs: "wf_obs_seq obs"
    and S5: "attrs 1 = fv_tra \<alpha>" and S6: "attrs 2 = fv_tra \<beta>" and S7: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>"
    and S8: "length (attrs 1) \<le> length (attrs 2)" and S9: "distinct (attrs 1)" and S10: "distinct (attrs 2)"
    and BI1: "\<forall>(a, bs)\<in>set back_index. \<forall>b\<in>set bs. a = proj b"
    and DBA: "distinct (back_index_all_\<alpha> back_index)" by blast+
  have Sobs': "wf_obs_seq obs'" unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF Sobs notlit tslo tshi])
  have liveq: "\<And>k. live_tp m I obs' k = live_tp m I obs k"
    unfolding obs' by (rule live_tp_obs_insert_eq[OF Sobs notlit tslo tshi exJ exFr])
  from wf[unfolded wf_negi_gc_def] have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
          wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i} = {}"
    by meson
  have PK': "\<forall>\<alpha>_key \<beta>_key. case ?ss' \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
          wf_Sats_live m proj I obs' (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs' i})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs' i} = {}"
  proof (intro allI)
    fix \<alpha>_key \<beta>_key
    show "case ?ss' \<alpha>_key of
        Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
          Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
            wf_Sats_live m proj I obs' (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key sats
        | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
          \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs' i})
      | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs' i} = {}"
    proof (cases "sats_seqs \<alpha>_key")
      case None
      have nbi: "\<alpha>_key \<notin> fst ` set back_index" and empty\<alpha>: "{i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i} = {}"
        using PKin[rule_format, of \<alpha>_key \<beta>_key] None by auto
      have ssN: "?ss' \<alpha>_key = None" using nbi by (simp add: neg_compute_results_dom)
      have empty\<alpha>': "{i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs' i} = {}" using empty\<alpha> liveq by simp
      show ?thesis using ssN nbi empty\<alpha>' by simp
    next
      case (Some a)
      obtain inner pseq where sq: "sats_seqs \<alpha>_key = Some (inner, pseq)" using Some by (cases a) auto
      have vkey: "distinct pseq \<and> (case inner \<beta>_key of
          Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
            wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key sats
        | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
          \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i})"
        using PKin[rule_format, of \<alpha>_key \<beta>_key] sq by simp
      have m\<alpha>: "\<alpha>_key \<in> fst ` set back_index" using vkey by simp
      have domin: "set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner" using vkey by simp
      have pseqlive: "set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i}" using vkey by simp
      define inn where "inn = map_of (zip (back_index_all_\<beta> \<alpha>_key back_index)
              (map (\<lambda>\<beta>. fst (case inner \<beta> of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res Temporal.Past tp sats obs' I pseq (wm_\<alpha> - 1)))
                   (back_index_all_\<beta> \<alpha>_key back_index)))"
      have look: "?ss' \<alpha>_key = Some (inn, pseq)"
        unfolding inn_def by (rule neg_compute_results_lookup[where sats_seqs=sats_seqs and \<alpha>_key=\<alpha>_key and tp=tp and obs'=obs' and I=I and \<alpha>f="wm_\<alpha> - 1", OF sq m\<alpha>])
      have dominn: "dom inn = set (back_index_all_\<beta> \<alpha>_key back_index)"
        by (auto simp: inn_def map_of_zip_map dom_def split: if_splits)
      have pseqlive': "set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs' i}" using pseqlive liveq by simp
      have innerc: "case inn \<beta>_key of
          Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats_live m proj I obs' (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key sats
        | None \<Rightarrow> True"
      proof (cases "\<beta>_key \<in> set (back_index_all_\<beta> \<alpha>_key back_index)")
        case True
        have bindom: "\<beta>_key \<in> dom inner" using True domin by simp
        then obtain sats0 where issome: "inner \<beta>_key = Some sats0" by auto
        have iv: "inn \<beta>_key = Some (fst (neg_comp_res Temporal.Past tp sats0 obs' I pseq (wm_\<alpha> - 1)))"
          unfolding inn_def using True issome by (simp add: map_of_zip_map)
        have \<beta>in: "\<beta>_key \<in> fst ` ooov\<beta>" and p\<beta>: "\<alpha>_key = proj \<beta>_key"
          and wfs: "wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key sats0"
          using vkey issome by (auto split: option.splits)
        have sm: "active_seq_maximal proj (absent_below wm_\<alpha> ooov\<alpha>) \<beta>_key sats0" by (rule seqmax[rule_format, OF sq issome])
        have pm: "parked_seq_maximal proj (absent_below wm_\<alpha> ooov\<alpha>) \<beta>_key sats0" by (rule pseqmax[rule_format, OF sq issome])
        have aal: "\<forall>s\<in>set (active sats0). live_tp m I obs (highest_tp s)" using wfs by (simp add: wf_Sats_live_def)
        have pal: "\<forall>s\<in>set (parked sats0). live_tp m I obs (beta_tp s)" using wfs by (simp add: wf_Sats_live_def)
        have iv2: "set pseq = {k. (proj \<beta>_key, k) \<in> ooov\<alpha> \<and> live_tp m I obs k}" using pseqlive p\<beta> by simp
        have wfnew: "wf_Sats_live m proj I obs' (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key (fst (neg_comp_res Temporal.Past tp sats0 obs' I pseq (wm_\<alpha> - 1)))"
          by (rule wf_Sats_live_neg_comp_res_gc[OF wfs sm pm iv2 aal pal obs' Sobs notlit tslo tshi exJ exFr])
        show ?thesis unfolding iv using \<beta>in p\<beta> wfnew by simp
      next
        case False
        have "inn \<beta>_key = None" unfolding inn_def using False by (simp add: map_of_zip_map)
        thus ?thesis by simp
      qed
      have "distinct pseq \<and> (case inn \<beta>_key of
          Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats_live m proj I obs' (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key sats
        | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
          \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inn \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs' i})"
        using vkey innerc m\<alpha> dominn pseqlive' by simp
      thus ?thesis unfolding look by simp
    qed
  qed
  have OLDdt: "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> live_tp m I obs j \<longrightarrow>
       (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats)"
    using wf[unfolded wf_negi_gc_def] by auto
  have NEW': "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> (if Temporal.Past = Temporal.Future then m \<le> j else live_tp m I obs' j) \<longrightarrow>
       (\<exists>inner pseq sats. ?ss' (proj b) = Some (inner, pseq) \<and> inner b = Some sats)"
  proof (intro allI impI, elim conjE)
    fix b j assume bj: "(b, j) \<in> ooov\<beta>" and aj0: "(if Temporal.Past = Temporal.Future then m \<le> j else live_tp m I obs' j)"
    have aj: "live_tp m I obs' j" using aj0 by simp
    have aj_obs: "live_tp m I obs j" using aj liveq by simp
    from OLDdt bj aj_obs obtain inner_b pseq_b sats_b where
      sqb: "sats_seqs (proj b) = Some (inner_b, pseq_b)" and innb: "inner_b b = Some sats_b" by blast
    have m\<alpha>b: "proj b \<in> fst ` set back_index" using PKin[rule_format, of "proj b" b] sqb by simp
    have domb: "set (back_index_all_\<beta> (proj b) back_index) = dom inner_b" using PKin[rule_format, of "proj b" b] sqb by simp
    have bin: "b \<in> set (back_index_all_\<beta> (proj b) back_index)" using innb domb by auto
    define inn_b where "inn_b = map_of (zip (back_index_all_\<beta> (proj b) back_index)
            (map (\<lambda>\<beta>. fst (case inner_b \<beta> of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res Temporal.Past tp sats obs' I pseq_b (wm_\<alpha> - 1)))
                 (back_index_all_\<beta> (proj b) back_index)))"
    have look_b: "?ss' (proj b) = Some (inn_b, pseq_b)"
      unfolding inn_b_def by (rule neg_compute_results_lookup[where sats_seqs=sats_seqs and \<alpha>_key="proj b" and tp=tp and obs'=obs' and I=I and \<alpha>f="wm_\<alpha> - 1", OF sqb m\<alpha>b])
    have "inn_b b = Some (fst (case inner_b b of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res Temporal.Past tp sats obs' I pseq_b (wm_\<alpha> - 1)))"
      unfolding inn_b_def using bin by (simp add: map_of_zip_map)
    hence "inn_b b \<noteq> None" by simp
    then obtain sats' where "inn_b b = Some sats'" by auto
    thus "\<exists>inner pseq sats. ?ss' (proj b) = Some (inner, pseq) \<and> inner b = Some sats" using look_b by blast
  qed
  show ?thesis unfolding wf_negi_gc_def
    using S1 S2 S3 Sobs' S5 S6 S7 S8 S9 S10 BI1 DBA PK' NEW' by meson
qed

lemma wf_negi_gc_neg_compute_results_adv:
  \<comment> \<open>Producer 2/3 for \<open>wf_negi_gc\<close> (the GC/relativised invariant): the TS recompute \<open>neg_compute_results\<close>
     preserves \<open>wf_negi_gc\<close>.  Mirror of \<open>wf_negi_neg_compute_results\<close> but per-cell uses the hybrid
     \<open>wf_Sats_live_neg_comp_res_gc\<close> (live pseq \<rightarrow> wf_Sats_live obs); back_index/pseq unchanged so the domain
     ties, pseq-live set and live-\<beta> completeness carry, bridged obs\<rightarrow>obs by \<open>live_tp_obs_insert_eq\<close>.\<close>
  assumes wf:     "wf_negi_gc Temporal.Past m wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
      and seqmax: "\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow> active_seq_maximal proj (absent_below wm_\<alpha> ooov\<alpha>) \<beta>_key sats"
      and pseqmax: "\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow> parked_seq_maximal proj (absent_below wm_\<alpha> ooov\<alpha>) \<beta>_key sats"
      and le:     "wm_\<alpha> \<le> i"
  shows "wf_negi_gc Temporal.Past m i wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> (f(1 := i)) proj I obs attrs back_index
           (fst (neg_compute_results Temporal.Past i obs I (i - 1) back_index sats_seqs))"
proof -
  let ?ss' = "fst (neg_compute_results Temporal.Past i obs I (i - 1) back_index sats_seqs)"
  from wf[unfolded wf_negi_gc_def] have S1: "f 1 = wm_\<alpha>" and S2: "f 2 = wm_\<beta>"
    and S3: "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)" and Sobs: "wf_obs_seq obs"
    and S5: "attrs 1 = fv_tra \<alpha>" and S6: "attrs 2 = fv_tra \<beta>" and S7: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>"
    and S8: "length (attrs 1) \<le> length (attrs 2)" and S9: "distinct (attrs 1)" and S10: "distinct (attrs 2)"
    and BI1: "\<forall>(a, bs)\<in>set back_index. \<forall>b\<in>set bs. a = proj b"
    and DBA: "distinct (back_index_all_\<alpha> back_index)" by blast+
  from wf[unfolded wf_negi_gc_def] have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
          wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i} = {}"
    by meson
  have PK': "\<forall>\<alpha>_key \<beta>_key. case ?ss' \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
          wf_Sats_live m proj I obs (absent_below i ooov\<alpha>) ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i} = {}"
  proof (intro allI)
    fix \<alpha>_key \<beta>_key
    show "case ?ss' \<alpha>_key of
        Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
          Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
            wf_Sats_live m proj I obs (absent_below i ooov\<alpha>) ooov\<beta> \<beta>_key sats
        | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
          \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i})
      | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i} = {}"
    proof (cases "sats_seqs \<alpha>_key")
      case None
      have nbi: "\<alpha>_key \<notin> fst ` set back_index" and empty\<alpha>: "{i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i} = {}"
        using PKin[rule_format, of \<alpha>_key \<beta>_key] None by auto
      have ssN: "?ss' \<alpha>_key = None" using nbi by (simp add: neg_compute_results_dom)
      have empty\<alpha>': "{i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i} = {}" using empty\<alpha> by simp
      show ?thesis using ssN nbi empty\<alpha>' by simp
    next
      case (Some a)
      obtain inner pseq where sq: "sats_seqs \<alpha>_key = Some (inner, pseq)" using Some by (cases a) auto
      have vkey: "distinct pseq \<and> (case inner \<beta>_key of
          Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
            wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key sats
        | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
          \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i})"
        using PKin[rule_format, of \<alpha>_key \<beta>_key] sq by simp
      have m\<alpha>: "\<alpha>_key \<in> fst ` set back_index" using vkey by simp
      have domin: "set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner" using vkey by simp
      have pseqlive: "set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i}" using vkey by simp
      define inn where "inn = map_of (zip (back_index_all_\<beta> \<alpha>_key back_index)
              (map (\<lambda>\<beta>. fst (case inner \<beta> of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res Temporal.Past i sats obs I pseq (i - 1)))
                   (back_index_all_\<beta> \<alpha>_key back_index)))"
      have look: "?ss' \<alpha>_key = Some (inn, pseq)"
        unfolding inn_def by (rule neg_compute_results_lookup[where sats_seqs=sats_seqs and \<alpha>_key=\<alpha>_key and tp=i and obs'=obs and I=I and \<alpha>f="i - 1", OF sq m\<alpha>])
      have dominn: "dom inn = set (back_index_all_\<beta> \<alpha>_key back_index)"
        by (auto simp: inn_def map_of_zip_map dom_def split: if_splits)
      have pseqlive': "set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i}" using pseqlive by simp
      have innerc: "case inn \<beta>_key of
          Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats_live m proj I obs (absent_below i ooov\<alpha>) ooov\<beta> \<beta>_key sats
        | None \<Rightarrow> True"
      proof (cases "\<beta>_key \<in> set (back_index_all_\<beta> \<alpha>_key back_index)")
        case True
        have bindom: "\<beta>_key \<in> dom inner" using True domin by simp
        then obtain sats0 where issome: "inner \<beta>_key = Some sats0" by auto
        have iv: "inn \<beta>_key = Some (fst (neg_comp_res Temporal.Past i sats0 obs I pseq (i - 1)))"
          unfolding inn_def using True issome by (simp add: map_of_zip_map)
        have \<beta>in: "\<beta>_key \<in> fst ` ooov\<beta>" and p\<beta>: "\<alpha>_key = proj \<beta>_key"
          and wfs: "wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key sats0"
          using vkey issome by (auto split: option.splits)
        have sm: "active_seq_maximal proj (absent_below wm_\<alpha> ooov\<alpha>) \<beta>_key sats0" by (rule seqmax[rule_format, OF sq issome])
        have pm: "parked_seq_maximal proj (absent_below wm_\<alpha> ooov\<alpha>) \<beta>_key sats0" by (rule pseqmax[rule_format, OF sq issome])
        have aal: "\<forall>s\<in>set (active sats0). live_tp m I obs (highest_tp s)" using wfs by (simp add: wf_Sats_live_def)
        have pal: "\<forall>s\<in>set (parked sats0). live_tp m I obs (beta_tp s)" using wfs by (simp add: wf_Sats_live_def)
        have iv2: "set pseq = {k. (proj \<beta>_key, k) \<in> ooov\<alpha> \<and> live_tp m I obs k}" using pseqlive p\<beta> by simp
        have invi: "set (filter (\<lambda>k. (proj \<beta>_key, k) \<notin> ooov\<alpha>) [0..<i]) = {k. (proj \<beta>_key, k) \<in> absent_below i ooov\<alpha>}"
          by (auto simp: absent_below_def)
        have disti: "distinct (filter (\<lambda>k. (proj \<beta>_key, k) \<notin> ooov\<alpha>) [0..<i])" by simp
        have wfnew: "wf_Sats_live m proj I obs (absent_below i ooov\<alpha>) ooov\<beta> \<beta>_key (fst (neg_comp_res Temporal.Past i sats0 obs I pseq (i - 1)))"
          by (rule wf_Sats_live_neg_comp_res_extend_gc[OF wfs iv2 aal pal le Sobs invi disti])
        show ?thesis unfolding iv using \<beta>in p\<beta> wfnew by simp
      next
        case False
        have "inn \<beta>_key = None" unfolding inn_def using False by (simp add: map_of_zip_map)
        thus ?thesis by simp
      qed
      have "distinct pseq \<and> (case inn \<beta>_key of
          Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats_live m proj I obs (absent_below i ooov\<alpha>) ooov\<beta> \<beta>_key sats
        | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
          \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inn \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i})"
        using vkey innerc m\<alpha> dominn pseqlive' by simp
      thus ?thesis unfolding look by simp
    qed
  qed
  have OLDdt: "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> live_tp m I obs j \<longrightarrow>
       (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats)"
    using wf[unfolded wf_negi_gc_def] by auto
  have NEW': "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> (if Temporal.Past = Temporal.Future then m \<le> j else live_tp m I obs j) \<longrightarrow>
       (\<exists>inner pseq sats. ?ss' (proj b) = Some (inner, pseq) \<and> inner b = Some sats)"
  proof (intro allI impI, elim conjE)
    fix b j assume bj: "(b, j) \<in> ooov\<beta>" and aj0: "(if Temporal.Past = Temporal.Future then m \<le> j else live_tp m I obs j)"
    have aj: "live_tp m I obs j" using aj0 by simp
    have aj_obs: "live_tp m I obs j" using aj by simp
    from OLDdt bj aj_obs obtain inner_b pseq_b sats_b where
      sqb: "sats_seqs (proj b) = Some (inner_b, pseq_b)" and innb: "inner_b b = Some sats_b" by blast
    have m\<alpha>b: "proj b \<in> fst ` set back_index" using PKin[rule_format, of "proj b" b] sqb by simp
    have domb: "set (back_index_all_\<beta> (proj b) back_index) = dom inner_b" using PKin[rule_format, of "proj b" b] sqb by simp
    have bin: "b \<in> set (back_index_all_\<beta> (proj b) back_index)" using innb domb by auto
    define inn_b where "inn_b = map_of (zip (back_index_all_\<beta> (proj b) back_index)
            (map (\<lambda>\<beta>. fst (case inner_b \<beta> of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res Temporal.Past i sats obs I pseq_b (i - 1)))
                 (back_index_all_\<beta> (proj b) back_index)))"
    have look_b: "?ss' (proj b) = Some (inn_b, pseq_b)"
      unfolding inn_b_def by (rule neg_compute_results_lookup[where sats_seqs=sats_seqs and \<alpha>_key="proj b" and tp=i and obs'=obs and I=I and \<alpha>f="i - 1", OF sqb m\<alpha>b])
    have "inn_b b = Some (fst (case inner_b b of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res Temporal.Past i sats obs I pseq_b (i - 1)))"
      unfolding inn_b_def using bin by (simp add: map_of_zip_map)
    hence "inn_b b \<noteq> None" by simp
    then obtain sats' where "inn_b b = Some sats'" by auto
    thus "\<exists>inner pseq sats. ?ss' (proj b) = Some (inner, pseq) \<and> inner b = Some sats" using look_b by blast
  qed
  have S1': "(f(1 := i)) 1 = i" by simp
  have S2': "(f(1 := i)) 2 = wm_\<beta>" using S2 by simp
  show ?thesis unfolding wf_negi_gc_def
    using S1' S2' S3 Sobs S5 S6 S7 S8 S9 S10 BI1 DBA PK' NEW' by meson
qed

lemma split_passive_unparked_beta:
  \<comment> \<open>Each unparked (fired) sat is single-anchored at some source parked sat's \<open>beta_tp\<close> (\<open>compute_sat_Inr_shape\<close>:
     the fired sat is \<open>Sat i i \<dots>\<close>).  Lets the unparked case of \<open>update_sats_time_snd_lb\<close> inherit \<open>beta_tp\<close> liveness
     from the \<open>wf_Sats_live\<close> parked invariant.\<close>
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
  \<comment> \<open>obs-only variant of \<open>recent_qual_anchor_live\<close>: a qualifying pair (j,mm) over \<open>obs\<close> with verdict mm at/above
     the frontier fr has a LIVE anchor j (no insert bridge needed — pure \<open>approximate_ts_mono\<close> + fr exactness).
     Used for the old-full witness in \<open>update_time_out_gc\<close>'s \<open>snd\<subseteq>D\<close>.\<close>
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
  have q2: "snd (approximate_ts mm obs) \<le> enat (fst (approximate_ts j obs)) + right I"
    using qual by (simp add: tp_qualifies_def)
  have mono: "snd (approximate_ts fr obs) \<le> snd (approximate_ts mm obs)"
    using approximate_ts_mono[OF wfobs mfr] by simp
  have "snd (approximate_ts fr obs) \<le> enat (fst (approximate_ts j obs)) + right I" using mono q2 by simp
  hence "enat (fst (approximate_ts fr obs)) \<le> enat (fst (approximate_ts j obs)) + right I" using exFr[OF frpos] by simp
  thus ?thesis using True by (simp add: live_tp_def)
qed

lemma recent_qual_anchor_live:
  \<comment> \<open>GC-soundness core: a qualifying pair (j,m) over obs' whose verdict m is at/above the frontier fr has a
     LIVE anchor j.  qual \<Longrightarrow> snd(approx m) \<le> fst(approx j)+right; m\<ge>fr \<Longrightarrow> snd(approx fr)\<le>snd(approx m) (mono);
     fr exact \<Longrightarrow> snd(approx fr)=fst(approx fr); exactness below fr keeps approx j/fr stable obs'\<leftrightarrow>obs.  So a
     recent NEGSINCE-delta verdict is never produced by a GC-removed (dead-anchor) cell — live cells suffice.\<close>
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
  have q2: "snd (approximate_ts m obs') \<le> enat (fst (approximate_ts j obs')) + right I"
    using qual by (simp add: tp_qualifies_def)
  have mono: "snd (approximate_ts fr obs') \<le> snd (approximate_ts m obs')"
    using approximate_ts_mono[OF Sobs' mfr] by simp
  have "snd (approximate_ts fr obs') \<le> enat (fst (approximate_ts j obs')) + right I" using mono q2 by simp
  hence "enat (fst (approximate_ts fr obs)) \<le> enat (fst (approximate_ts j obs)) + right I"
    using ffr fj exFr[OF frpos] by simp
  thus ?thesis using True by (simp add: live_tp_def)
qed

lemma negsince_full_below_fr_eq:
  \<comment> \<open>Below the frontier fr the SEQ-derived verdict set is obs\<leftrightarrow>obs' invariant: a verdict mm<fr has all its
     anchors j\<le>mm<fr exact, so \<open>tp_qualifies\<close> is unchanged (\<open>tp_qualifies_insert_det\<close>).  Hence new-full and
     old-full agree below fr — the engine of \<open>update_time_out_gc\<close>'s \<open>snd\<subseteq>[fr,\<infinity>)\<close>.\<close>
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
  \<comment> \<open>\<open>active_out_imp_seq\<close> for \<open>wf_Sats_live\<close>: output\<subseteq>full-SEQ-derived, using only the FULL per-sat wf_Sat (conj 1).\<close>
  assumes wf: "wf_Sats_live m proj I obs ooov\<alpha> ooov\<beta> v sats"
      and s:  "s \<in> set (active sats)"
      and m1: "lowest_out s \<le> mm" and m2: "mm \<le> highest_out s"
  shows "\<exists>j. (v, mm, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j mm"
proof -
  from wf[unfolded wf_Sats_live_def] s have wfs: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s" by blast
  have "{lowest_out s..highest_out s} =
        {i. \<exists>j. (v, i, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s \<and> tp_qualifies I obs j i}"
    using wfs by (simp add: wf_Sat_def)
  with m1 m2 show ?thesis by auto
qed

lemma seq_imp_active_out_gc:
  \<comment> \<open>\<open>seq_imp_active_out\<close> for \<open>wf_Sats_live\<close>: a LIVE SEQ point lies in some active sat's output range
     (relativised completeness covers live anchors; full per-sat gives the output-region char).\<close>
  assumes wf:  "wf_Sats_live m proj I obs ooov\<alpha> ooov\<beta> v sats"
      and seq: "(v, mm, j) \<in> SEQ proj ooov\<alpha> (live_verdicts m I obs ooov\<beta>)"
      and ir:  "tp_qualifies I obs j mm"
  shows "\<exists>s\<in>set (active sats). lowest_out s \<le> mm \<and> mm \<le> highest_out s"
proof -
  from wf[unfolded wf_Sats_live_def]
  have cov: "\<forall>i j. (v, i, j) \<in> SEQ proj ooov\<alpha> (live_verdicts m I obs ooov\<beta>) \<longrightarrow>
      (if \<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> (live_verdicts m I obs ooov\<beta>) \<and> tp_qualifies I obs j i'
       then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
       else \<exists>s\<in>set (parked sats). beta_tp s = j)" by blast
  have act: "\<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> (live_verdicts m I obs ooov\<beta>) \<and> tp_qualifies I obs j i'"
    using seq ir by blast
  have "\<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}"
    using cov[rule_format, OF seq] act by simp
  then obtain s where s: "s \<in> set (active sats)" and jin: "j \<in> {lowest_tp s..highest_tp s}" by blast
  from wf[unfolded wf_Sats_live_def] s have wfs: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s" by blast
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
  \<comment> \<open>The GC'd cell's recompute emits only verdicts \<ge> the frontier m.  A mm<m output point lies in some output
     active sat (out_sound); by \<open>apply_updates_list_reach_subset\<close> it comes from a kept / updated / unparked sat.
     KEPT\<subseteq>input-active (directly old-region); UPDATED shares its source's span (\<open>update_sat\<close> keeps lowest/highest_tp,
     \<open>ku_reg\<close>) so the source covers mm (qual unchanged below m, \<open>tp_qualifies_insert_det\<close>); UNPARKED is single-\<beta> at a
     parked \<open>beta_tp\<close> (\<open>split_passive_unparked_beta\<close>) which \<open>wf_Sats_live\<close> forces LIVE \<Longrightarrow> \<open>seq_imp_active_out_gc\<close>
     routes mm into an active sat.  Either way mm\<in>old-region, contradicting the recompute filter.\<close>
  assumes wf:     "wf_Sats_live m proj I obs ooov\<alpha> ooov\<beta> v sats"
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
    using mm update_sats_time_out_sound[of sats obs' I] nact_eq by blast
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
    using split_active_old_subset[of "active sats" "[]" "[]" "[]" obs' I] sa by simp
  \<comment> \<open>ku_reg: every updated sat shares an input active sat's span (update_sat keeps lowest/highest_tp)\<close>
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
  \<comment> \<open>the three cases all land in the old (input-active) region\<close>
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
      have wfa: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v a" using a wf by (simp add: wf_Sats_live_def)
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
      have plive: "live_tp m I obs (beta_tp p)" using p wf by (simp add: wf_Sats_live_def)
      have pbeta: "(v, beta_tp p) \<in> ooov\<beta>" using p wf by (simp add: wf_Sats_live_def)
      have jlive': "(v, j) \<in> live_verdicts m I obs ooov\<beta>" using plive pbeta jeq pb by (simp add: live_verdicts_def)
      have jseqlive: "(v, mm, j) \<in> SEQ proj ooov\<alpha> (live_verdicts m I obs ooov\<beta>)"
        using jseq jlive' by (auto simp: SEQ_def live_verdicts_def)
      show ?thesis using seq_imp_active_out_gc[OF wf jseqlive jqual] 
        by simp
    qed
  qed
  with mm_notold show False by blast
qed

lemma update_sats_time_snd_lb_extend:
  \<comment> \<open>mge for the Adv (re-anchored, obs FIXED) recompute: the RE-ANCHORED cell emits only verdicts \<le> the
     frontier m.  Dual of \<open>update_sats_time_snd_lb\<close> via the EXTEND helpers + \<open>anti_pseq_fn_sat\<close>
     out-preservation; the qual-transfer becomes SEQ(absent_below i)\<Longrightarrow>SEQ(absent_below wm_\<alpha>) below wm_\<alpha>.\<close>
  assumes wfobs:   "wf_obs_seq obs"
      and wf:      "wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v sats"
      and inv:     "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and le:      "wm_\<alpha> \<le> i"
      and mle:     "m \<le> wm_\<alpha>"
      and inv_i':  "set pseq_i' = {k. (proj v, k) \<in> absent_below i ooov\<alpha>}"
      and dist_i': "distinct pseq_i'"
      and mm:      "mm \<in> set (snd (update_sats_time Temporal.Past (Sats (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)) (map (\<lambda>sv. anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) (parked sats))) obs I))"
  shows "m \<le> mm"
proof (rule ccontr)
  assume "\<not> m \<le> mm" hence mmlt: "mm < m" by simp
  hence mmwm: "mm < wm_\<alpha>" using mle by simp
  obtain prk unp out where sp: "split_on_opt_time_passive Temporal.Past (map (\<lambda>sv. anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) (parked sats)) [] [] [] obs I = (prk, unp, out)"
    by (cases "split_on_opt_time_passive Temporal.Past (map (\<lambda>sv. anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) (parked sats)) [] [] [] obs I") auto
  obtain kept upd out' where sa: "split_on_opt_time_active Temporal.Past (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)) [] [] [] obs I = (kept, upd, out')"
    by (cases "split_on_opt_time_active Temporal.Past (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)) [] [] [] obs I") auto
  obtain nact out'' where au: "apply_updates_list Temporal.Past kept (unp @ upd) [] = (nact, out'')"
    by (cases "apply_updates_list Temporal.Past kept (unp @ upd) []") auto
  have snd_eq: "snd (update_sats_time Temporal.Past (Sats (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)) (map (\<lambda>sv. anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) (parked sats))) obs I)
      = filter (\<lambda>m. m \<notin> set (concat (map (\<lambda>s. [lowest_out s ..< highest_out s + 1]) (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats))))) (List.remdups (out @ out' @ out''))"
    using sp sa au by (simp add: update_sats_time_def Let_def)
  have nact_eq: "active (fst (update_sats_time Temporal.Past (Sats (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)) (map (\<lambda>sv. anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) (parked sats))) obs I)) = nact"
    using sp sa au by (simp add: update_sats_time_def Let_def)
  have go1: "\<And>x. lowest_out (anti_pseq_fn_sat Temporal.Past x pseq (i - 1)) = lowest_out x"
    and go2: "\<And>x. highest_out (anti_pseq_fn_sat Temporal.Past x pseq (i - 1)) = highest_out x"
    using anti_pseq_fn_sat_geom by blast+
  have RAaout: "(\<Union>s\<in>set (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)). {lowest_out s..highest_out s}) = (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
    using go1 go2 by auto
  have mm_notold: "mm \<notin> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
  proof -
    have "mm \<notin> set (concat (map (\<lambda>s. [lowest_out s ..< highest_out s + 1]) (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats))))"
      using mm unfolding snd_eq by auto
    hence "mm \<notin> (\<Union>s\<in>set (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)). {lowest_out s..highest_out s})" by fastforce
    thus ?thesis using RAaout by blast
  qed
  have mm_new: "mm \<in> (\<Union>s\<in>set nact. {lowest_out s..highest_out s})"
    using mm update_sats_time_out_sound[of "Sats (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)) (map (\<lambda>sv. anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) (parked sats))" obs I] nact_eq by blast
  have kc1: "\<forall>s\<in>set kept. wf_Sat Temporal.Past proj I obs (absent_below i ooov\<alpha>) ooov\<beta> v s"
   and kc2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) kept"
   and kc4: "\<not> overlap kept Temporal.Past"
   and kc6: "\<forall>s\<in>set kept. sat_endpoints_ok I obs s"
    using update_time_sats_kept_wf_extend[OF wfobs wf inv le] sa by auto
  have uwf: "\<forall>s\<in>set (unp @ upd). wf_Sat Temporal.Past proj I obs (absent_below i ooov\<alpha>) ooov\<beta> v s \<and> sat_endpoints_ok I obs s"
    using update_time_sats_updates_wf_extend[OF wfobs wf inv le inv_i' dist_i'] sp sa by simp
  have aul_sub: "(\<Union>s\<in>set nact. {lowest_out s..highest_out s})
      \<subseteq> (\<Union>s\<in>set kept. {lowest_out s..highest_out s}) \<union> (\<Union>s\<in>set (unp @ upd). {lowest_out s..highest_out s})"
    using apply_updates_list_reach_subset[OF wfobs kc1 kc2 kc4 kc6 uwf] au by simp
  have kept_sub: "set kept \<subseteq> set (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats))"
    using split_active_old_subset[of "map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)" "[]" "[]" "[]" obs I] sa by simp
  have ku_reg: "\<forall>s\<in>set upd. \<exists>a0\<in>set (active sats). lowest_tp s = lowest_tp a0 \<and> highest_tp s = highest_tp a0"
  proof
    fix s assume "s \<in> set upd"
    hence "s \<in> set (fst (snd (split_on_opt_time_active Temporal.Past (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)) [] [] [] obs I)))" using sa by simp
    hence "s \<in> (\<lambda>e. if new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e))) \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))) then fst (update_sat Temporal.Past e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e))) (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))) else e) ` set (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats))"
      using split_active_set[of "map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)" "[]" "[]" "[]" obs I] by auto
    then obtain e where ein: "e \<in> set (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats))" and seqe: "s = (if new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e))) \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))) then fst (update_sat Temporal.Past e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e))) (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))) else e)" by blast
    from ein obtain e0 where e0: "e0 \<in> set (active sats)" and ee: "e = anti_pseq_fn_sat Temporal.Past e0 pseq (i - 1)" by auto
    have se: "lowest_tp s = lowest_tp e \<and> highest_tp s = highest_tp e" using seqe by (auto simp: update_sat_geom split: if_splits)
    have ee0: "lowest_tp e = lowest_tp e0 \<and> highest_tp e = highest_tp e0" using ee by (simp add: anti_pseq_fn_sat_geom)
    show "\<exists>a0\<in>set (active sats). lowest_tp s = lowest_tp a0 \<and> highest_tp s = highest_tp a0"
      using e0 se ee0 by auto
  qed
  have unp_pts: "\<forall>s\<in>set unp. lowest_tp s = highest_tp s"
    using split_passive_new_points[of "[]" "map (\<lambda>sv. anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) (parked sats)" "[]" "[]" obs I] sp by simp
  from mm_new aul_sub have "mm \<in> (\<Union>s\<in>set kept. {lowest_out s..highest_out s}) \<union> (\<Union>s\<in>set (unp @ upd). {lowest_out s..highest_out s})" by blast
  hence "mm \<in> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
  proof
    assume "mm \<in> (\<Union>s\<in>set kept. {lowest_out s..highest_out s})"
    then obtain s where s: "s \<in> set kept" and mms: "mm \<in> {lowest_out s..highest_out s}" by blast
    have "s \<in> set (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats))" using s kept_sub by blast
    thus ?thesis unfolding RAaout[symmetric] using mms by auto
  next
    assume "mm \<in> (\<Union>s\<in>set (unp @ upd). {lowest_out s..highest_out s})"
    then obtain s where s: "s \<in> set (unp @ upd)" and mms: "mm \<in> {lowest_out s..highest_out s}" by blast
    have wfs': "wf_Sat Temporal.Past proj I obs (absent_below i ooov\<alpha>) ooov\<beta> v s" using s uwf by simp
    have regs: "{lowest_out s..highest_out s} = {q. \<exists>j. (v, q, j) \<in> SEQ proj (absent_below i ooov\<alpha>) ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s \<and> tp_qualifies I obs j q}"
      using wfs' by (simp add: wf_Sat_def)
    from mms regs obtain j where jseq: "(v, mm, j) \<in> SEQ proj (absent_below i ooov\<alpha>) ooov\<beta>"
      and jlo: "lowest_tp s \<le> j" and jhi: "j \<le> highest_tp s" and jqual: "tp_qualifies I obs j mm" by auto
    have jmm: "j \<le> mm" using jseq by (simp add: SEQ_def)
    have jseq': "(v, mm, j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta>"
      using jseq jmm mmwm by (auto simp: SEQ_def absent_below_def)
    from s have "s \<in> set unp \<union> set upd" by auto
    thus ?thesis
    proof
      assume "s \<in> set upd"
      with ku_reg obtain a0 where a0: "a0 \<in> set (active sats)" and alo: "lowest_tp s = lowest_tp a0" and ahi: "highest_tp s = highest_tp a0" by blast
      have wfa0: "wf_Sat Temporal.Past proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v a0" using a0 wf by (simp add: wf_Sats_live_def)
      have rega0: "{lowest_out a0..highest_out a0} = {q. \<exists>j. (v, q, j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<and> lowest_tp a0 \<le> j \<and> j \<le> highest_tp a0 \<and> tp_qualifies I obs j q}"
        using wfa0 by (simp add: wf_Sat_def)
      have "mm \<in> {lowest_out a0..highest_out a0}" using jseq' jlo jhi jqual rega0 alo ahi by auto
      thus ?thesis using a0 by blast
    next
      assume sU: "s \<in> set unp"
      hence pt: "lowest_tp s = highest_tp s" using unp_pts by simp
      have jeq: "j = lowest_tp s" using jlo jhi pt by simp
      have "\<exists>p\<in>set (map (\<lambda>sv. anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) (parked sats)). lowest_tp s = beta_tp p"
        using sU split_passive_unparked_beta[of "map (\<lambda>sv. anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) (parked sats)" "[]" "[]" "[]" obs I] sp by auto
      then obtain p where p: "p \<in> set (map (\<lambda>sv. anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) (parked sats))" and pb: "lowest_tp s = beta_tp p" by blast
      from p obtain p0 where p0: "p0 \<in> set (parked sats)" and pe: "p = anti_pseq_fn_seq Temporal.Past p0 pseq (i - 1)" by auto
      have pb0: "beta_tp p = beta_tp p0" using pe by (simp add: anti_pseq_fn_seq_geom)
      have plive: "live_tp m I obs (beta_tp p0)" using p0 wf by (simp add: wf_Sats_live_def)
      have pbeta: "(v, beta_tp p0) \<in> ooov\<beta>" using p0 wf by (simp add: wf_Sats_live_def)
      have jlive': "(v, j) \<in> live_verdicts m I obs ooov\<beta>" using plive pbeta jeq pb pb0 by (simp add: live_verdicts_def)
      have jseqlive: "(v, mm, j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (live_verdicts m I obs ooov\<beta>)"
        using jseq' jlive' by (auto simp: SEQ_def live_verdicts_def)
      show ?thesis using seq_imp_active_out_gc[OF wf jseqlive jqual] by simp
    qed
  qed
  with mm_notold show False by blast
qed

lemma update_time_out_gc:
  \<comment> \<open>Per-cell recompute output = full NEGSINCE delta D, for the GC'd (\<open>wf_Sats_live\<close>) cell.  Restructures
     \<open>update_time_out\<close>: it cannot use \<open>newR\<close>/\<open>oldR\<close> = full-SEQ (those need full completeness); instead
     \<open>snd_lb\<close> forces output points \<open>\<ge>m\<close>, where \<open>recent_qual_anchor_live\<close>/\<open>qual_anchor_live\<close> make every anchor
     LIVE so the relativised completeness (region-char \<open>_gc\<close> lemmas) coincides with full.  Skeleton (splits,
     \<open>claimA\<close>) reused from \<open>update_time_out\<close>.\<close>
  assumes wf:     "wf_Sats_live m proj I obs ooov\<alpha> ooov\<beta> v sats"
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
  have wf': "wf_Sats_live m proj I obs' ooov\<alpha> ooov\<beta> v (fst (update_sats_time Temporal.Past sats obs' I))"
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
    using split_active_old_subset[of "active sats" "[]" "[]" "[]" obs' I] sa by simp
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
    hence "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s" using wf by (simp add: wf_Sats_live_def)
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
        using mm update_sats_time_out_sound[of sats obs' I] by blast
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

lemma update_time_out_adv_gc:
  \<comment> \<open>Adv per-cell output = the FRONTIER-ADVANCE NEGSINCE delta D_adv (obs FIXED), dual of \<open>update_time_out_gc\<close>:
     re-anchored (\<open>anti_pseq_fn_sat\<close>) recompute emits exactly the SEQ verdicts certified by the GROWN absence
     region absent_below i but NOT by absent_below wm_\<alpha>.  mge by \<open>update_sats_time_snd_lb_extend\<close>; the below-frontier
     case uses SEQ(absent_below i)=SEQ(absent_below wm_\<alpha>) for mm<wm_\<alpha>; NEW via the RA-output wf, OLD via the input wf.\<close>
  assumes wfobs:   "wf_obs_seq obs"
      and wf:      "wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v sats"
      and inv:     "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and le:      "wm_\<alpha> \<le> i"
      and mle:     "m \<le> wm_\<alpha>"
      and inv_i':  "set pseq_i' = {k. (proj v, k) \<in> absent_below i ooov\<alpha>}"
      and dist_i': "distinct pseq_i'"
      and exFr:    "0 < m \<Longrightarrow> snd (approximate_ts m obs) = enat (fst (approximate_ts m obs))"
  shows "set (snd (update_sats_time Temporal.Past (Sats (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)) (map (\<lambda>sv. anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) (parked sats))) obs I)) = {mm. \<exists>j. (v, mm, j) \<in> SEQ proj (absent_below i ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs j mm} - {mm. \<exists>j. (v, mm, j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs j mm}"
proof -
  have wf'_i: "wf_Sats_live m proj I obs (absent_below i ooov\<alpha>) ooov\<beta> v (fst (update_sats_time Temporal.Past (Sats (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)) (map (\<lambda>sv. anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) (parked sats))) obs I))"
    by (rule wf_Sats_update_sats_time_live_extend[OF wfobs wf inv le inv_i' dist_i'])
  have go1: "\<And>x af. lowest_out (anti_pseq_fn_sat Temporal.Past x pseq af) = lowest_out x"
    using anti_pseq_fn_sat_geom by blast
  have go2: "\<And>x af. highest_out (anti_pseq_fn_sat Temporal.Past x pseq af) = highest_out x"
    using anti_pseq_fn_sat_geom by blast
  obtain prk unp out where sp: "split_on_opt_time_passive Temporal.Past (map (\<lambda>sv. anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) (parked sats)) [] [] [] obs I = (prk, unp, out)"
    by (cases "split_on_opt_time_passive Temporal.Past (map (\<lambda>sv. anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) (parked sats)) [] [] [] obs I") auto
  obtain kept upd out' where sa: "split_on_opt_time_active Temporal.Past (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)) [] [] [] obs I = (kept, upd, out')"
    by (cases "split_on_opt_time_active Temporal.Past (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)) [] [] [] obs I") auto
  obtain nact out'' where au: "apply_updates_list Temporal.Past kept (unp @ upd) [] = (nact, out'')"
    by (cases "apply_updates_list Temporal.Past kept (unp @ upd) []") auto
  have snd_eq: "snd (update_sats_time Temporal.Past (Sats (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)) (map (\<lambda>sv. anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) (parked sats))) obs I)
      = filter (\<lambda>m. m \<notin> set (concat (map (\<lambda>s. [lowest_out s ..< highest_out s + 1]) (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats))))) (List.remdups (out @ out' @ out''))"
    using sp sa au by (simp add: update_sats_time_def Let_def)
  have nact_eq: "active (fst (update_sats_time Temporal.Past (Sats (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)) (map (\<lambda>sv. anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) (parked sats))) obs I)) = nact"
    using sp sa au by (simp add: update_sats_time_def Let_def)
  have RAaout: "(\<Union>s\<in>set (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)). {lowest_out s..highest_out s}) = (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
    by (auto simp: go1 go2)
  have kc1: "\<forall>s\<in>set kept. wf_Sat Temporal.Past proj I obs (absent_below i ooov\<alpha>) ooov\<beta> v s"
   and kc2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) kept"
   and kc4: "\<not> overlap kept Temporal.Past"
   and kc6: "\<forall>s\<in>set kept. sat_endpoints_ok I obs s"
    using update_time_sats_kept_wf_extend[OF wfobs wf inv le] sa by auto
  have uwf: "\<forall>s\<in>set (unp @ upd). wf_Sat Temporal.Past proj I obs (absent_below i ooov\<alpha>) ooov\<beta> v s \<and> sat_endpoints_ok I obs s"
    using update_time_sats_updates_wf_extend[OF wfobs wf inv le inv_i' dist_i'] sp sa by simp
  have unp_out: "(\<Union>s\<in>set unp. {lowest_out s..highest_out s}) = set out"
  proof -
    have "set (snd (snd (split_on_opt_time_passive Temporal.Past (map (\<lambda>sv. anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) (parked sats)) [] [] [] obs I))) = (\<Union>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Past (map (\<lambda>sv. anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) (parked sats)) [] [] [] obs I))). {lowest_out s..highest_out s})"
      by (rule split_passive_out_unparked_gen) simp
    thus ?thesis using sp by simp
  qed
  have act_bounds: "\<forall>s\<in>set (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)). lowest_tp s \<le> lowest_out s \<and> lowest_out s \<le> highest_out s \<and> highest_out s \<le> seq s"
  proof
    fix s assume "s \<in> set (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats))"
    then obtain s0 where s0: "s0 \<in> set (active sats)" and es: "s = anti_pseq_fn_sat Temporal.Past s0 pseq (i - 1)" by auto
    have wfs0: "wf_Sat Temporal.Past proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v s0" using s0 wf by (simp add: wf_Sats_live_def)
    have b0: "lowest_tp s0 \<le> lowest_out s0 \<and> lowest_out s0 \<le> highest_out s0 \<and> highest_out s0 \<le> seq s0" using wfs0 by (auto simp: wf_Sat_Past_unfold)
    have seqge: "seq s0 \<le> seq s" unfolding es by (cases s0) (simp add: anti_pseq_fn_sat_def Let_def)
    have ls: "lowest_tp s = lowest_tp s0" "lowest_out s = lowest_out s0" "highest_out s = highest_out s0"
      unfolding es by (simp_all add: anti_pseq_fn_sat_geom)
    show "lowest_tp s \<le> lowest_out s \<and> lowest_out s \<le> highest_out s \<and> highest_out s \<le> seq s"
      unfolding ls using b0 seqge by (intro conjI; linarith)
  qed
  have upd_sub: "(\<Union>s\<in>set upd. {lowest_out s..highest_out s}) \<subseteq> (\<Union>s\<in>set (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)). {lowest_out s..highest_out s}) \<union> set out'"
  proof -
    have "(\<Union>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Past (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)) [] [] [] obs I))). {lowest_out s..highest_out s})
        \<subseteq> (\<Union>s\<in>set ([]::Sat list). {lowest_out s..highest_out s}) \<union> (\<Union>s\<in>set (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)). {lowest_out s..highest_out s})
          \<union> set (snd (snd (split_on_opt_time_active Temporal.Past (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)) [] [] [] obs I)))"
      by (rule split_active_upd_reach[OF act_bounds])
    thus ?thesis using sa by simp
  qed
  have aul_sub: "(\<Union>s\<in>set nact. {lowest_out s..highest_out s})
      \<subseteq> (\<Union>s\<in>set kept. {lowest_out s..highest_out s}) \<union> (\<Union>s\<in>set (unp @ upd). {lowest_out s..highest_out s})"
    using apply_updates_list_reach_subset[OF wfobs kc1 kc2 kc4 kc6 uwf] au by simp
  have kept_sub: "set kept \<subseteq> set (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats))"
    using split_active_old_subset[of "map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)" "[]" "[]" "[]" obs I] sa by simp
  have claimA: "(\<Union>s\<in>set nact. {lowest_out s..highest_out s})
      \<subseteq> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s}) \<union> set (out @ out' @ out'')"
  proof -
    have kS: "(\<Union>s\<in>set kept. {lowest_out s..highest_out s}) \<subseteq> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
      using kept_sub RAaout by auto
    have uS: "(\<Union>s\<in>set (unp @ upd). {lowest_out s..highest_out s}) \<subseteq> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s}) \<union> set (out @ out' @ out'')"
      using unp_out upd_sub RAaout by auto
    show ?thesis using aul_sub kS uS by blast
  qed
  show ?thesis
  proof (rule equalityI)
    show "set (snd (update_sats_time Temporal.Past (Sats (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)) (map (\<lambda>sv. anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) (parked sats))) obs I)) \<subseteq> {mm. \<exists>j. (v, mm, j) \<in> SEQ proj (absent_below i ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs j mm} - {mm. \<exists>j. (v, mm, j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs j mm}"
    proof
      fix mm assume mm: "mm \<in> set (snd (update_sats_time Temporal.Past (Sats (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)) (map (\<lambda>sv. anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) (parked sats))) obs I))"
      have mge: "m \<le> mm" by (rule update_sats_time_snd_lb_extend[OF wfobs wf inv le mle inv_i' dist_i' mm])
      have "mm \<in> (\<Union>s\<in>set (active (fst (update_sats_time Temporal.Past (Sats (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)) (map (\<lambda>sv. anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) (parked sats))) obs I))). {lowest_out s..highest_out s})"
        using mm update_sats_time_out_sound[of "Sats (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)) (map (\<lambda>sv. anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) (parked sats))" obs I] by blast
      then obtain s where s: "s \<in> set (active (fst (update_sats_time Temporal.Past (Sats (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)) (map (\<lambda>sv. anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) (parked sats))) obs I)))" and mms: "mm \<in> {lowest_out s..highest_out s}" by blast
      have mm_newfull: "\<exists>j. (v, mm, j) \<in> SEQ proj (absent_below i ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs j mm"
        using active_out_imp_seq_gc[OF wf'_i s] mms by auto
      have mm_notoldregion: "mm \<notin> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
      proof -
        have "mm \<notin> set (concat (map (\<lambda>s. [lowest_out s ..< highest_out s + 1]) (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats))))"
          using mm unfolding snd_eq by auto
        hence "mm \<notin> (\<Union>s\<in>set (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)). {lowest_out s..highest_out s})" by fastforce
        thus ?thesis using RAaout by blast
      qed
      have mm_notoldfull: "\<not> (\<exists>j. (v, mm, j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs j mm)"
      proof
        assume "\<exists>j. (v, mm, j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs j mm"
        then obtain j where jseq: "(v, mm, j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta>" and jqual: "tp_qualifies I obs j mm" by blast
        have jlive: "live_tp m I obs j" by (rule qual_anchor_live[OF wfobs exFr jqual mge])
        have "(v, j) \<in> ooov\<beta>" using jseq by (simp add: SEQ_def)
        hence jlv: "(v, j) \<in> live_verdicts m I obs ooov\<beta>" using jlive by (simp add: live_verdicts_def)
        have jseqlive: "(v, mm, j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (live_verdicts m I obs ooov\<beta>)" using jseq jlv by (auto simp: SEQ_def live_verdicts_def)
        have "mm \<in> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
          using seq_imp_active_out_gc[OF wf jseqlive jqual] by auto
        with mm_notoldregion show False by blast
      qed
      show "mm \<in> {mm. \<exists>j. (v, mm, j) \<in> SEQ proj (absent_below i ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs j mm} - {mm. \<exists>j. (v, mm, j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs j mm}"
        using mm_newfull mm_notoldfull by blast
    qed
  next
    show "{mm. \<exists>j. (v, mm, j) \<in> SEQ proj (absent_below i ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs j mm} - {mm. \<exists>j. (v, mm, j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs j mm} \<subseteq> set (snd (update_sats_time Temporal.Past (Sats (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)) (map (\<lambda>sv. anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) (parked sats))) obs I))"
    proof
      fix mm assume "mm \<in> {mm. \<exists>j. (v, mm, j) \<in> SEQ proj (absent_below i ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs j mm} - {mm. \<exists>j. (v, mm, j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs j mm}"
      hence mmnew: "\<exists>j. (v, mm, j) \<in> SEQ proj (absent_below i ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs j mm"
        and mmnotold: "\<not> (\<exists>j. (v, mm, j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs j mm)" by auto
      have mge: "m \<le> mm"
      proof (rule ccontr)
        assume "\<not> m \<le> mm" hence mmlt: "mm < m" by simp
        hence mmwm: "mm < wm_\<alpha>" using mle by simp
        have keq: "\<And>k. k \<le> mm \<Longrightarrow> ((proj v, k) \<in> absent_below i ooov\<alpha>) = ((proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>)"
          using mmwm le by (auto simp: absent_below_def)
        have "(\<exists>j. (v, mm, j) \<in> SEQ proj (absent_below i ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs j mm)
            = (\<exists>j. (v, mm, j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs j mm)"
          by (force simp: SEQ_def keq)
        thus False using mmnew mmnotold by blast
      qed
      from mmnew obtain j where jseq: "(v, mm, j) \<in> SEQ proj (absent_below i ooov\<alpha>) ooov\<beta>" and jqual: "tp_qualifies I obs j mm" by blast
      have jlive: "live_tp m I obs j" by (rule qual_anchor_live[OF wfobs exFr jqual mge])
      have "(v, j) \<in> ooov\<beta>" using jseq by (simp add: SEQ_def)
      hence jlv: "(v, j) \<in> live_verdicts m I obs ooov\<beta>" using jlive by (simp add: live_verdicts_def)
      have jseqlive: "(v, mm, j) \<in> SEQ proj (absent_below i ooov\<alpha>) (live_verdicts m I obs ooov\<beta>)" using jseq jlv by (auto simp: SEQ_def live_verdicts_def)
      have mm_newregion: "mm \<in> (\<Union>s\<in>set nact. {lowest_out s..highest_out s})"
        using seq_imp_active_out_gc[OF wf'_i jseqlive jqual] nact_eq by auto
      have mm_notoldregion: "mm \<notin> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
      proof
        assume "mm \<in> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
        then obtain s where s: "s \<in> set (active sats)" and mms: "mm \<in> {lowest_out s..highest_out s}" by blast
        have "\<exists>j. (v, mm, j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs j mm"
          using active_out_imp_seq_gc[OF wf s] mms by auto
        with mmnotold show False by blast
      qed
      have "mm \<in> set (out @ out' @ out'')" using mm_newregion claimA mm_notoldregion by blast
      moreover have "mm \<notin> set (concat (map (\<lambda>s. [lowest_out s ..< highest_out s + 1]) (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats))))"
        using mm_notoldregion RAaout by fastforce
      ultimately show "mm \<in> set (snd (update_sats_time Temporal.Past (Sats (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)) (map (\<lambda>sv. anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) (parked sats))) obs I))" using snd_eq by auto
    qed
  qed
qed

lemma neg_compute_results_out_gc:
  \<comment> \<open>GC version of \<open>neg_compute_results_out\<close>: per-cell output = D via \<open>neg_comp_res_live_eq_update\<close> \<circ>
     \<open>update_time_out_gc\<close>; aggregate over the RELATIVISED back_index using \<open>wf_negi_gc\<close>'s live-\<beta>-completeness
     (LIVEB) in place of BI2/BI3 — a nonempty \<open>D w\<close> has a recent verdict whose anchor \<open>recent_qual_anchor_live\<close>
     forces LIVE, so LIVEB supplies a cell.  Frontier m = min wm−1 \<Longrightarrow> exJ/exFr from the capstone literal cond.\<close>
  assumes wf: "wf_negi_gc Temporal.Past m wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
      and obs': "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and seqmax: "\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow> active_seq_maximal proj (absent_below wm_\<alpha> ooov\<alpha>) \<beta>_key sats"
      and pseqmax: "\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow> parked_seq_maximal proj (absent_below wm_\<alpha> ooov\<alpha>) \<beta>_key sats"
      and exJ:    "\<And>j. j < m \<Longrightarrow> snd (approximate_ts j obs) = enat (fst (approximate_ts j obs))"
      and exFr:   "0 < m \<Longrightarrow> snd (approximate_ts m obs) = enat (fst (approximate_ts m obs))"
  shows "set (List.maps (\<lambda>(w, is). map (\<lambda>mm. output.Val mm w) is) (snd (neg_compute_results Temporal.Past tp obs' I (wm_\<alpha> - 1) back_index sats_seqs)))
       = (\<lambda>(w, mm). output.Val mm w) ` (NEGSINCE I obs' attrs wm_\<alpha> ooov\<alpha> ooov\<beta> - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)"
proof -
  from wf[unfolded wf_negi_gc_def]
  have S3: "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)" and Sobs: "wf_obs_seq obs"
   and S5: "attrs 1 = fv_tra \<alpha>" and S6: "attrs 2 = fv_tra \<beta>"
   and BI4: "distinct (back_index_all_\<alpha> back_index)" by auto
  from wf[unfolded wf_negi_gc_def] have SATS: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i} = {}" by meson
  from wf[unfolded wf_negi_gc_def] have LIVEB: "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> live_tp m I obs j \<longrightarrow> (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats)" by auto
  have pj: "perm_tuple (attrs 2) (attrs 1) = proj" using S3 S5 S6 by simp
  have Sobs': "wf_obs_seq obs'" unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF Sobs notlit tslo tshi])
  have ns: "\<And>w mm obs0. ((w, mm) \<in> NEGSINCE I obs0 attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)
        = (\<exists>j. (w, mm, j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs0 j mm)"
    by (auto simp: NEGSINCE_def SEQ_def absent_below_def pj)
  define D where "D = (\<lambda>w. {mm. \<exists>j. (w, mm, j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs' j mm}
                          - {mm. \<exists>j. (w, mm, j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs j mm})"
  have Dchar: "\<And>w mm. (mm \<in> D w) = ((w, mm) \<in> NEGSINCE I obs' attrs wm_\<alpha> ooov\<alpha> ooov\<beta> - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)"
    unfolding D_def using ns by auto
  have covb: "\<And>w mm. (w, mm) \<in> NEGSINCE I obs' attrs wm_\<alpha> ooov\<alpha> ooov\<beta> - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta> \<Longrightarrow> w \<in> fst ` ooov\<beta>"
  proof -
    fix w mm assume "(w, mm) \<in> NEGSINCE I obs' attrs wm_\<alpha> ooov\<alpha> ooov\<beta> - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>"
    hence "(w, mm) \<in> NEGSINCE I obs' attrs wm_\<alpha> ooov\<alpha> ooov\<beta>" by auto
    then obtain j where "(w, mm, j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta>" using ns by blast
    thus "w \<in> fst ` ooov\<beta>" by (force simp: SEQ_def image_iff)
  qed
  have RHS_eq: "(\<lambda>(w, mm). output.Val mm w) ` (NEGSINCE I obs' attrs wm_\<alpha> ooov\<alpha> ooov\<beta> - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)
      = (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>mm. output.Val mm w) ` (D w))"
  proof (rule set_eqI, rule iffI)
    fix x assume "x \<in> (\<lambda>(w, mm). output.Val mm w) ` (NEGSINCE I obs' attrs wm_\<alpha> ooov\<alpha> ooov\<beta> - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)"
    then obtain w mm where xwm: "x = output.Val mm w" and d: "(w, mm) \<in> NEGSINCE I obs' attrs wm_\<alpha> ooov\<alpha> ooov\<beta> - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>" by auto
    have "w \<in> fst ` ooov\<beta>" using d covb by blast
    moreover have "mm \<in> D w" using d by (simp add: Dchar)
    ultimately show "x \<in> (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>mm. output.Val mm w) ` (D w))" using xwm by auto
  next
    fix x assume "x \<in> (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>mm. output.Val mm w) ` (D w))"
    then obtain w mm where mD: "mm \<in> D w" and xwm: "x = output.Val mm w" by blast
    hence "(w, mm) \<in> NEGSINCE I obs' attrs wm_\<alpha> ooov\<alpha> ooov\<beta> - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>" by (simp add: Dchar)
    thus "x \<in> (\<lambda>(w, mm). output.Val mm w) ` (NEGSINCE I obs' attrs wm_\<alpha> ooov\<alpha> ooov\<beta> - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)" using xwm by auto
  qed
  have nn: "\<And>\<alpha>k. \<alpha>k \<in> set (back_index_all_\<alpha> back_index) \<Longrightarrow> \<exists>inner pseq. sats_seqs \<alpha>k = Some (inner, pseq)"
  proof -
    fix \<alpha>k assume "\<alpha>k \<in> set (back_index_all_\<alpha> back_index)"
    hence "\<alpha>k \<in> fst ` set back_index" by (simp add: set_back_index_all_\<alpha>)
    hence "sats_seqs \<alpha>k \<noteq> None" using SATS[rule_format, of \<alpha>k undefined] by (cases "sats_seqs \<alpha>k") auto
    thus "\<exists>inner pseq. sats_seqs \<alpha>k = Some (inner, pseq)" by auto
  qed
  have outp_eq: "snd (neg_compute_results Temporal.Past tp obs' I (wm_\<alpha> - 1) back_index sats_seqs)
      = concat (map (\<lambda>\<alpha>k. case sats_seqs \<alpha>k of None \<Rightarrow> [] | Some (inner, pseq) \<Rightarrow>
                  zip (back_index_all_\<beta> \<alpha>k back_index)
                      (map (\<lambda>\<beta>k. snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res Temporal.Past tp sats obs' I pseq (wm_\<alpha> - 1)))
                           (back_index_all_\<beta> \<alpha>k back_index)))
            (back_index_all_\<alpha> back_index))"
    unfolding neg_compute_results_def Let_def prod.sel map_map
    apply (rule arg_cong[where f=concat])
    apply (rule map_cong[OF refl])
    apply (frule nn, elim exE)
    apply (simp add: comp_def)
    done
  have perw: "\<And>\<alpha>k \<beta>k inner pseq sats. sats_seqs \<alpha>k = Some (inner, pseq) \<Longrightarrow> inner \<beta>k = Some sats \<Longrightarrow>
        set (snd (neg_comp_res Temporal.Past tp sats obs' I pseq (wm_\<alpha> - 1))) = D \<beta>k"
  proof -
    fix \<alpha>k \<beta>k inner pseq sats assume sq: "sats_seqs \<alpha>k = Some (inner, pseq)" and bs: "inner \<beta>k = Some sats"
    have vkey: "distinct pseq \<and> (case inner \<beta>k of
        Some sats \<Rightarrow> \<beta>k \<in> fst ` ooov\<beta> \<and> \<alpha>k = proj \<beta>k \<and> wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>k sats
      | None \<Rightarrow> True) \<and> \<alpha>k \<in> fst ` set back_index \<and> set (back_index_all_\<beta> \<alpha>k back_index) = dom inner \<and> (set pseq = {i. (\<alpha>k, i) \<in> ooov\<alpha> \<and> live_tp m I obs i})"
      using SATS[rule_format, of \<alpha>k \<beta>k] sq by simp
    have wfs: "wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>k sats" using vkey bs by (auto split: option.splits)
    have p\<beta>: "\<alpha>k = proj \<beta>k" using vkey bs by (auto split: option.splits)
    have iv: "set pseq = {k. (proj \<beta>k, k) \<in> ooov\<alpha> \<and> live_tp m I obs k}" using vkey p\<beta> by auto
    have sm: "active_seq_maximal proj (absent_below wm_\<alpha> ooov\<alpha>) \<beta>k sats" by (rule seqmax[rule_format, OF sq bs])
    have pm: "parked_seq_maximal proj (absent_below wm_\<alpha> ooov\<alpha>) \<beta>k sats" by (rule pseqmax[rule_format, OF sq bs])
    have aalive: "\<forall>s\<in>set (active sats). live_tp m I obs (highest_tp s)" using wfs by (simp add: wf_Sats_live_def)
    have palive: "\<forall>s\<in>set (parked sats). live_tp m I obs (beta_tp s)" using wfs by (simp add: wf_Sats_live_def)
    have nc: "neg_comp_res Temporal.Past tp sats obs' I pseq (wm_\<alpha> - 1) = update_sats_time Temporal.Past sats obs' I"
      by (rule neg_comp_res_live_eq_update[OF wfs sm pm iv aalive palive Sobs])
    define pseq' where "pseq' = filter (\<lambda>k. (proj \<beta>k, k) \<notin> ooov\<alpha>) [0..<wm_\<alpha>]"
    have inv': "set pseq' = {k. (proj \<beta>k, k) \<in> absent_below wm_\<alpha> ooov\<alpha>}" by (auto simp: pseq'_def absent_below_def)
    have dist': "distinct pseq'" by (simp add: pseq'_def)
    have "set (snd (update_sats_time Temporal.Past sats obs' I)) = D \<beta>k"
      unfolding D_def by (rule update_time_out_gc[OF wfs obs' Sobs notlit tslo tshi sm pm inv' dist' exJ exFr])
    thus "set (snd (neg_comp_res Temporal.Past tp sats obs' I pseq (wm_\<alpha> - 1))) = D \<beta>k" using nc by simp
  qed
  have lhs_eq: "set (List.maps (\<lambda>(w, is). map (\<lambda>mm. output.Val mm w) is) (snd (neg_compute_results Temporal.Past tp obs' I (wm_\<alpha> - 1) back_index sats_seqs)))
      = (\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index). \<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index).
           (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. output.Val mm \<beta>k) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res Temporal.Past tp sats obs' I pseq (wm_\<alpha> - 1))) | None \<Rightarrow> {}))"
  proof -
    have "set (List.maps (\<lambda>(w, is). map (\<lambda>mm. output.Val mm w) is) (snd (neg_compute_results Temporal.Past tp obs' I (wm_\<alpha> - 1) back_index sats_seqs)))
        = (\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index). set (List.maps (\<lambda>(w, is). map (\<lambda>mm. output.Val mm w) is) (case sats_seqs \<alpha>k of None \<Rightarrow> [] | Some (inner, pseq) \<Rightarrow> zip (back_index_all_\<beta> \<alpha>k back_index) (map (\<lambda>\<beta>k. snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res Temporal.Past tp sats obs' I pseq (wm_\<alpha> - 1))) (back_index_all_\<beta> \<alpha>k back_index)))))"
      unfolding outp_eq maps_concat by (simp add: image_image)
    also have "... = (\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index). \<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index). (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. output.Val mm \<beta>k) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res Temporal.Past tp sats obs' I pseq (wm_\<alpha> - 1))) | None \<Rightarrow> {}))"
    proof (rule SUP_cong[OF refl])
      fix \<alpha>k assume "\<alpha>k \<in> set (back_index_all_\<alpha> back_index)"
      show "set (List.maps (\<lambda>(w, is). map (\<lambda>mm. output.Val mm w) is) (case sats_seqs \<alpha>k of None \<Rightarrow> [] | Some (inner, pseq) \<Rightarrow> zip (back_index_all_\<beta> \<alpha>k back_index) (map (\<lambda>\<beta>k. snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res Temporal.Past tp sats obs' I pseq (wm_\<alpha> - 1))) (back_index_all_\<beta> \<alpha>k back_index))))
          = (\<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index). (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. output.Val mm \<beta>k) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res Temporal.Past tp sats obs' I pseq (wm_\<alpha> - 1))) | None \<Rightarrow> {}))"
      proof (cases "sats_seqs \<alpha>k")
        case None thus ?thesis by simp
      next
        case (Some ip)
        obtain inner pseq where ip: "ip = (inner, pseq)" by fastforce
        have "set (List.maps (\<lambda>(w, is). map (\<lambda>mm. output.Val mm w) is) (zip (back_index_all_\<beta> \<alpha>k back_index) (map (\<lambda>\<beta>k. snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res Temporal.Past tp sats obs' I pseq (wm_\<alpha> - 1))) (back_index_all_\<beta> \<alpha>k back_index))))
            = (\<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index). (\<lambda>mm. output.Val mm \<beta>k) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res Temporal.Past tp sats obs' I pseq (wm_\<alpha> - 1))))"
          by (rule set_maps_zip_map[where g=\<open>\<lambda>w mm. output.Val mm w\<close> and h=\<open>\<lambda>\<beta>k. snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res Temporal.Past tp sats obs' I pseq (wm_\<alpha> - 1))\<close>])
        thus ?thesis unfolding Some ip by simp
      qed
    qed
    finally show ?thesis .
  qed
  have lhsD: "(\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index). \<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index).
           (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. output.Val mm \<beta>k) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res Temporal.Past tp sats obs' I pseq (wm_\<alpha> - 1))) | None \<Rightarrow> {}))
      = (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>mm. output.Val mm w) ` (D w))"
  proof (rule set_eqI, rule iffI)
    fix x assume "x \<in> (\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index). \<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index).
           (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. output.Val mm \<beta>k) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res Temporal.Past tp sats obs' I pseq (wm_\<alpha> - 1))) | None \<Rightarrow> {}))"
    then obtain \<alpha>k \<beta>k where ak: "\<alpha>k \<in> set (back_index_all_\<alpha> back_index)" and bk: "\<beta>k \<in> set (back_index_all_\<beta> \<alpha>k back_index)"
      and xin: "x \<in> (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. output.Val mm \<beta>k) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res Temporal.Past tp sats obs' I pseq (wm_\<alpha> - 1))) | None \<Rightarrow> {})" by blast
    then obtain inner pseq where sq: "sats_seqs \<alpha>k = Some (inner, pseq)" by (cases "sats_seqs \<alpha>k") auto
    show "x \<in> (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>mm. output.Val mm w) ` (D w))"
    proof (cases "inner \<beta>k")
      case None thus ?thesis using xin sq by simp
    next
      case (Some sats)
      have "\<beta>k \<in> fst ` ooov\<beta>" using SATS[rule_format, of \<alpha>k \<beta>k] sq Some by (auto split: option.splits)
      moreover have "x \<in> (\<lambda>mm. output.Val mm \<beta>k) ` (D \<beta>k)" using xin sq Some perw[OF sq Some] by simp
      ultimately show ?thesis by auto
    qed
  next
    fix x assume "x \<in> (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>mm. output.Val mm w) ` (D w))"
    then obtain w m0 where w: "w \<in> fst ` ooov\<beta>" and m0D: "m0 \<in> D w" and xwm: "x = output.Val m0 w" by blast
    have m0new: "\<exists>j. (w, m0, j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs' j m0"
      and m0notold: "\<not> (\<exists>j. (w, m0, j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs j m0)"
      using m0D unfolding D_def by auto
    have m0ge: "m \<le> m0"
    proof (rule ccontr)
      assume "\<not> m \<le> m0" hence m0lt: "m0 < m" by simp
      have "(\<exists>j. (w, m0, j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs' j m0)
          = (\<exists>j. (w, m0, j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs j m0)"
        by (rule negsince_full_below_fr_eq[OF Sobs notlit tslo tshi exJ obs' m0lt])
      thus False using m0new m0notold by blast
    qed
    from m0new obtain j where jseq: "(w, m0, j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta>" and jqual': "tp_qualifies I obs' j m0" by blast
    have jlive: "live_tp m I obs j" by (rule recent_qual_anchor_live[OF Sobs notlit tslo tshi exJ exFr obs' jqual' m0ge])
    have "(w, j) \<in> ooov\<beta>" using jseq by (simp add: SEQ_def)
    hence "(w, j) \<in> ooov\<beta> \<and> live_tp m I obs j" using jlive by simp
    then obtain inner pseq sats where sq: "sats_seqs (proj w) = Some (inner, pseq)" and bs: "inner w = Some sats" using LIVEB by blast
    have wbk: "w \<in> set (back_index_all_\<beta> (proj w) back_index)"
    proof -
      have "set (back_index_all_\<beta> (proj w) back_index) = dom inner" using SATS[rule_format, of "proj w" w] sq by simp
      thus ?thesis using bs by (auto simp: dom_def)
    qed
    have akbi: "proj w \<in> set (back_index_all_\<alpha> back_index)"
    proof -
      have "proj w \<in> fst ` set back_index" using SATS[rule_format, of "proj w" w] sq by simp
      thus ?thesis by (simp add: set_back_index_all_\<alpha>)
    qed
    have xup: "x \<in> (\<lambda>mm. output.Val mm w) ` set (snd (neg_comp_res Temporal.Past tp sats obs' I pseq (wm_\<alpha> - 1)))"
      using m0D perw[OF sq bs] xwm by simp
    have xcase: "x \<in> (case sats_seqs (proj w) of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. output.Val mm w) ` set (snd (case inner w of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res Temporal.Past tp sats obs' I pseq (wm_\<alpha> - 1))) | None \<Rightarrow> {})"
      using xup sq bs by simp
    show "x \<in> (\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index). \<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index).
           (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. output.Val mm \<beta>k) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res Temporal.Past tp sats obs' I pseq (wm_\<alpha> - 1))) | None \<Rightarrow> {}))"
      using akbi wbk xcase by blast
  qed
  show ?thesis unfolding lhs_eq lhsD by (rule RHS_eq[symmetric])
qed

lemma neg_compute_results_out_adv_gc:
  \<comment> \<open>Adv aggregate output = NEGSINCE frontier-advance delta (obs FIXED): mirror of \<open>neg_compute_results_out_gc\<close>
     but obs unchanged + frontier wm_\<alpha>\<Longrightarrow>i.  Per-cell = \<open>update_time_out_adv_gc\<close> via the live\<Longrightarrow>full pseq bridge
     (\<open>neg_comp_res_pseq_cong\<close>/\<open>live_pseq_above_eq\<close>); a nonempty D w has a recent verdict whose anchor is LIVE
     (\<open>qual_anchor_live\<close>, frontier-agree below wm_\<alpha>) so LIVEB supplies a cell.\<close>
  assumes wf: "wf_negi_gc Temporal.Past m wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
      and le:  "wm_\<alpha> \<le> i"
      and mle: "m \<le> wm_\<alpha>"
      and seqmax: "\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow> active_seq_maximal proj (absent_below wm_\<alpha> ooov\<alpha>) \<beta>_key sats"
      and pseqmax: "\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow> parked_seq_maximal proj (absent_below wm_\<alpha> ooov\<alpha>) \<beta>_key sats"
      and exFr: "0 < m \<Longrightarrow> snd (approximate_ts m obs) = enat (fst (approximate_ts m obs))"
  shows "set (List.maps (\<lambda>(w, is). map (\<lambda>mm. output.Val mm w) is) (snd (neg_compute_results Temporal.Past i obs I (i - 1) back_index sats_seqs)))
       = (\<lambda>(w, mm). output.Val mm w) ` (NEGSINCE I obs attrs i ooov\<alpha> ooov\<beta> - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)"
proof -
  from wf[unfolded wf_negi_gc_def]
  have S3: "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)" and Sobs: "wf_obs_seq obs"
   and S5: "attrs 1 = fv_tra \<alpha>" and S6: "attrs 2 = fv_tra \<beta>"
   and BI4: "distinct (back_index_all_\<alpha> back_index)" by auto
  from wf[unfolded wf_negi_gc_def] have SATS: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i} = {}" by meson
  from wf[unfolded wf_negi_gc_def] have LIVEB: "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> live_tp m I obs j \<longrightarrow> (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats)" by auto
  have pj: "perm_tuple (attrs 2) (attrs 1) = proj" using S3 S5 S6 by simp
  have ns: "\<And>w mm af. ((w, mm) \<in> NEGSINCE I obs attrs af ooov\<alpha> ooov\<beta>)
        = (\<exists>j. (w, mm, j) \<in> SEQ proj (absent_below af ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs j mm)"
    by (auto simp: NEGSINCE_def SEQ_def absent_below_def pj)
  define D where "D = (\<lambda>w. {mm. \<exists>j. (w, mm, j) \<in> SEQ proj (absent_below i ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs j mm}
                          - {mm. \<exists>j. (w, mm, j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs j mm})"
  have Dchar: "\<And>w mm. (mm \<in> D w) = ((w, mm) \<in> NEGSINCE I obs attrs i ooov\<alpha> ooov\<beta> - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)"
    unfolding D_def using ns by auto
  have covb: "\<And>w mm. (w, mm) \<in> NEGSINCE I obs attrs i ooov\<alpha> ooov\<beta> - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta> \<Longrightarrow> w \<in> fst ` ooov\<beta>"
  proof -
    fix w mm assume "(w, mm) \<in> NEGSINCE I obs attrs i ooov\<alpha> ooov\<beta> - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>"
    hence "(w, mm) \<in> NEGSINCE I obs attrs i ooov\<alpha> ooov\<beta>" by auto
    then obtain j where "(w, mm, j) \<in> SEQ proj (absent_below i ooov\<alpha>) ooov\<beta>" using ns by blast
    thus "w \<in> fst ` ooov\<beta>" by (force simp: SEQ_def image_iff)
  qed
  have RHS_eq: "(\<lambda>(w, mm). output.Val mm w) ` (NEGSINCE I obs attrs i ooov\<alpha> ooov\<beta> - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)
      = (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>mm. output.Val mm w) ` (D w))"
  proof (rule set_eqI, rule iffI)
    fix x assume "x \<in> (\<lambda>(w, mm). output.Val mm w) ` (NEGSINCE I obs attrs i ooov\<alpha> ooov\<beta> - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)"
    then obtain w mm where xwm: "x = output.Val mm w" and d: "(w, mm) \<in> NEGSINCE I obs attrs i ooov\<alpha> ooov\<beta> - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>" by auto
    have "w \<in> fst ` ooov\<beta>" using d covb by blast
    moreover have "mm \<in> D w" using d by (simp add: Dchar)
    ultimately show "x \<in> (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>mm. output.Val mm w) ` (D w))" using xwm by auto
  next
    fix x assume "x \<in> (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>mm. output.Val mm w) ` (D w))"
    then obtain w mm where mD: "mm \<in> D w" and xwm: "x = output.Val mm w" by blast
    hence "(w, mm) \<in> NEGSINCE I obs attrs i ooov\<alpha> ooov\<beta> - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>" by (simp add: Dchar)
    thus "x \<in> (\<lambda>(w, mm). output.Val mm w) ` (NEGSINCE I obs attrs i ooov\<alpha> ooov\<beta> - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)" using xwm by auto
  qed
  have nn: "\<And>\<alpha>k. \<alpha>k \<in> set (back_index_all_\<alpha> back_index) \<Longrightarrow> \<exists>inner pseq. sats_seqs \<alpha>k = Some (inner, pseq)"
  proof -
    fix \<alpha>k assume "\<alpha>k \<in> set (back_index_all_\<alpha> back_index)"
    hence "\<alpha>k \<in> fst ` set back_index" by (simp add: set_back_index_all_\<alpha>)
    hence "sats_seqs \<alpha>k \<notin> {None}" using SATS[rule_format, of "\<alpha>k" undefined] by (cases "sats_seqs \<alpha>k") auto
    thus "\<exists>inner pseq. sats_seqs \<alpha>k = Some (inner, pseq)" by auto
  qed
  have outp_eq: "snd (neg_compute_results Temporal.Past i obs I (i - 1) back_index sats_seqs)
      = concat (map (\<lambda>\<alpha>k. case sats_seqs \<alpha>k of None \<Rightarrow> [] | Some (inner, pseq) \<Rightarrow>
                  zip (back_index_all_\<beta> \<alpha>k back_index)
                      (map (\<lambda>\<beta>k. snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res Temporal.Past i sats obs I pseq (i - 1)))
                           (back_index_all_\<beta> \<alpha>k back_index)))
            (back_index_all_\<alpha> back_index))"
    unfolding neg_compute_results_def Let_def prod.sel map_map
    apply (rule arg_cong[where f=concat])
    apply (rule map_cong[OF refl])
    apply (frule nn, elim exE)
    apply (simp add: comp_def)
    done
  have perw: "\<And>\<alpha>k \<beta>k inner pseq sats. sats_seqs \<alpha>k = Some (inner, pseq) \<Longrightarrow> inner \<beta>k = Some sats \<Longrightarrow>
        set (snd (neg_comp_res Temporal.Past i sats obs I pseq (i - 1))) = D \<beta>k"
  proof -
    fix \<alpha>k \<beta>k inner pseq sats assume sq: "sats_seqs \<alpha>k = Some (inner, pseq)" and bs: "inner \<beta>k = Some sats"
    have vkey: "distinct pseq \<and> (case inner \<beta>k of
        Some sats \<Rightarrow> \<beta>k \<in> fst ` ooov\<beta> \<and> \<alpha>k = proj \<beta>k \<and> wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>k sats
      | None \<Rightarrow> True) \<and> \<alpha>k \<in> fst ` set back_index \<and> set (back_index_all_\<beta> \<alpha>k back_index) = dom inner \<and> (set pseq = {i. (\<alpha>k, i) \<in> ooov\<alpha> \<and> live_tp m I obs i})"
      using SATS[rule_format, of "\<alpha>k" "\<beta>k"] sq by simp
    have wfs: "wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>k sats" using vkey bs by (auto split: option.splits)
    have p\<beta>: "\<alpha>k = proj \<beta>k" using vkey bs by (auto split: option.splits)
    have iv: "set pseq = {k. (proj \<beta>k, k) \<in> ooov\<alpha> \<and> live_tp m I obs k}" using vkey p\<beta> by auto
    have aalive: "\<forall>s\<in>set (active sats). live_tp m I obs (highest_tp s)" using wfs by (simp add: wf_Sats_live_def)
    have palive: "\<forall>s\<in>set (parked sats). live_tp m I obs (beta_tp s)" using wfs by (simp add: wf_Sats_live_def)
    define pseq_full where "pseq_full = sorted_list_of_set {k. (proj \<beta>k, k) \<in> ooov\<alpha>}"
    have fin: "finite {k. (proj \<beta>k, k) \<in> ooov\<alpha>}"
    proof (rule finite_subset[of _ "set pseq \<union> {0..<m}"])
      show "{k. (proj \<beta>k, k) \<in> ooov\<alpha>} \<subseteq> set pseq \<union> {0..<m}"
        using iv by (simp add: live_tp_def) fastforce
    qed simp
    have setf: "set pseq_full = {k. (proj \<beta>k, k) \<in> ooov\<alpha>}"
      unfolding pseq_full_def using fin by simp
    have eq: "neg_comp_res Temporal.Past i sats obs I pseq (i - 1) = neg_comp_res Temporal.Past i sats obs I pseq_full (i - 1)"
    proof (rule neg_comp_res_pseq_cong)
      show "\<forall>s\<in>set (active sats). {g \<in> set pseq. highest_tp s < g} = {g \<in> set pseq_full. highest_tp s < g}"
      proof
        fix s assume "s \<in> set (active sats)"
        hence "{g \<in> set pseq. highest_tp s < g} = {g. (proj \<beta>k, g) \<in> ooov\<alpha> \<and> highest_tp s < g}"
          using aalive by (intro live_pseq_above_eq[OF Sobs _ iv]) blast
        thus "{g \<in> set pseq. highest_tp s < g} = {g \<in> set pseq_full. highest_tp s < g}" using setf by auto
      qed
      show "\<forall>sv\<in>set (parked sats). {g \<in> set pseq. beta_tp sv < g} = {g \<in> set pseq_full. beta_tp sv < g}"
      proof
        fix sv assume "sv \<in> set (parked sats)"
        hence "{g \<in> set pseq. beta_tp sv < g} = {g. (proj \<beta>k, g) \<in> ooov\<alpha> \<and> beta_tp sv < g}"
          using palive by (intro live_pseq_above_eq[OF Sobs _ iv]) blast
        thus "{g \<in> set pseq. beta_tp sv < g} = {g \<in> set pseq_full. beta_tp sv < g}" using setf by auto
      qed
    qed
    have nc: "neg_comp_res Temporal.Past i sats obs I pseq_full (i - 1) = update_sats_time Temporal.Past (Sats (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq_full (i - 1)) (active sats)) (map (\<lambda>sv. anti_pseq_fn_seq Temporal.Past sv pseq_full (i - 1)) (parked sats))) obs I"
      by (simp add: neg_comp_res_def Let_def)
    define pseq_i' where "pseq_i' = filter (\<lambda>k. (proj \<beta>k, k) \<notin> ooov\<alpha>) [0..<i]"
    have inv_i': "set pseq_i' = {k. (proj \<beta>k, k) \<in> absent_below i ooov\<alpha>}" by (auto simp: pseq_i'_def absent_below_def)
    have dist_i': "distinct pseq_i'" by (simp add: pseq_i'_def)
    have "set (snd (update_sats_time Temporal.Past (Sats (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq_full (i - 1)) (active sats)) (map (\<lambda>sv. anti_pseq_fn_seq Temporal.Past sv pseq_full (i - 1)) (parked sats))) obs I)) = D \<beta>k"
      unfolding D_def by (rule update_time_out_adv_gc[OF Sobs wfs setf le mle inv_i' dist_i' exFr])
    thus "set (snd (neg_comp_res Temporal.Past i sats obs I pseq (i - 1))) = D \<beta>k" using eq nc by simp
  qed
  have lhs_eq: "set (List.maps (\<lambda>(w, is). map (\<lambda>mm. output.Val mm w) is) (snd (neg_compute_results Temporal.Past i obs I (i - 1) back_index sats_seqs)))
      = (\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index). \<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index).
           (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. output.Val mm \<beta>k) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res Temporal.Past i sats obs I pseq (i - 1))) | None \<Rightarrow> {}))"
  proof -
    have "set (List.maps (\<lambda>(w, is). map (\<lambda>mm. output.Val mm w) is) (snd (neg_compute_results Temporal.Past i obs I (i - 1) back_index sats_seqs)))
        = (\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index). set (List.maps (\<lambda>(w, is). map (\<lambda>mm. output.Val mm w) is) (case sats_seqs \<alpha>k of None \<Rightarrow> [] | Some (inner, pseq) \<Rightarrow> zip (back_index_all_\<beta> \<alpha>k back_index) (map (\<lambda>\<beta>k. snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res Temporal.Past i sats obs I pseq (i - 1))) (back_index_all_\<beta> \<alpha>k back_index)))))"
      unfolding outp_eq maps_concat by (simp add: image_image)
    also have "... = (\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index). \<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index). (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. output.Val mm \<beta>k) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res Temporal.Past i sats obs I pseq (i - 1))) | None \<Rightarrow> {}))"
    proof (rule SUP_cong[OF refl])
      fix \<alpha>k assume "\<alpha>k \<in> set (back_index_all_\<alpha> back_index)"
      show "set (List.maps (\<lambda>(w, is). map (\<lambda>mm. output.Val mm w) is) (case sats_seqs \<alpha>k of None \<Rightarrow> [] | Some (inner, pseq) \<Rightarrow> zip (back_index_all_\<beta> \<alpha>k back_index) (map (\<lambda>\<beta>k. snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res Temporal.Past i sats obs I pseq (i - 1))) (back_index_all_\<beta> \<alpha>k back_index))))
          = (\<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index). (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. output.Val mm \<beta>k) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res Temporal.Past i sats obs I pseq (i - 1))) | None \<Rightarrow> {}))"
      proof (cases "sats_seqs \<alpha>k")
        case None thus ?thesis by simp
      next
        case (Some ip)
        obtain inner pseq where ip: "ip = (inner, pseq)" by fastforce
        have "set (List.maps (\<lambda>(w, is). map (\<lambda>mm. output.Val mm w) is) (zip (back_index_all_\<beta> \<alpha>k back_index) (map (\<lambda>\<beta>k. snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res Temporal.Past i sats obs I pseq (i - 1))) (back_index_all_\<beta> \<alpha>k back_index))))
            = (\<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index). (\<lambda>mm. output.Val mm \<beta>k) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res Temporal.Past i sats obs I pseq (i - 1))))"
          by (rule set_maps_zip_map[where g=\<open>\<lambda>w mm. output.Val mm w\<close> and h=\<open>\<lambda>\<beta>k. snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res Temporal.Past i sats obs I pseq (i - 1))\<close>])
        thus ?thesis unfolding Some ip by simp
      qed
    qed
    finally show ?thesis .
  qed
  have lhsD: "(\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index). \<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index).
           (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. output.Val mm \<beta>k) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res Temporal.Past i sats obs I pseq (i - 1))) | None \<Rightarrow> {}))
      = (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>mm. output.Val mm w) ` (D w))"
  proof (rule set_eqI, rule iffI)
    fix x assume "x \<in> (\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index). \<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index).
           (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. output.Val mm \<beta>k) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res Temporal.Past i sats obs I pseq (i - 1))) | None \<Rightarrow> {}))"
    then obtain \<alpha>k \<beta>k where ak: "\<alpha>k \<in> set (back_index_all_\<alpha> back_index)" and bk: "\<beta>k \<in> set (back_index_all_\<beta> \<alpha>k back_index)"
      and xin: "x \<in> (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. output.Val mm \<beta>k) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res Temporal.Past i sats obs I pseq (i - 1))) | None \<Rightarrow> {})" by blast
    then obtain inner pseq where sq: "sats_seqs \<alpha>k = Some (inner, pseq)" by (cases "sats_seqs \<alpha>k") auto
    show "x \<in> (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>mm. output.Val mm w) ` (D w))"
    proof (cases "inner \<beta>k")
      case None thus ?thesis using xin sq by simp
    next
      case (Some sats)
      have "\<beta>k \<in> fst ` ooov\<beta>" using SATS[rule_format, of "\<alpha>k" "\<beta>k"] sq Some by (auto split: option.splits)
      moreover have "x \<in> (\<lambda>mm. output.Val mm \<beta>k) ` (D \<beta>k)" using xin sq Some perw[OF sq Some] by simp
      ultimately show ?thesis by auto
    qed
  next
    fix x assume "x \<in> (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>mm. output.Val mm w) ` (D w))"
    then obtain w m0 where w: "w \<in> fst ` ooov\<beta>" and m0D: "m0 \<in> D w" and xwm: "x = output.Val m0 w" by blast
    have m0new: "\<exists>j. (w, m0, j) \<in> SEQ proj (absent_below i ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs j m0"
      and m0notold: "\<not> (\<exists>j. (w, m0, j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs j m0)"
      using m0D unfolding D_def by auto
    have m0ge: "m \<le> m0"
    proof (rule ccontr)
      assume "\<not> m \<le> m0" hence m0lt: "m0 < m" by simp
      hence m0wm: "m0 < wm_\<alpha>" using mle by simp
      have keq: "\<And>k. k \<le> m0 \<Longrightarrow> ((proj w, k) \<in> absent_below i ooov\<alpha>) = ((proj w, k) \<in> absent_below wm_\<alpha> ooov\<alpha>)"
        using m0wm le by (auto simp: absent_below_def)
      have "(\<exists>j. (w, m0, j) \<in> SEQ proj (absent_below i ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs j m0)
          = (\<exists>j. (w, m0, j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs j m0)"
        by (force simp: SEQ_def keq)
      thus False using m0new m0notold by blast
    qed
    from m0new obtain j where jseq: "(w, m0, j) \<in> SEQ proj (absent_below i ooov\<alpha>) ooov\<beta>" and jqual: "tp_qualifies I obs j m0" by blast
    have jlive: "live_tp m I obs j" by (rule qual_anchor_live[OF Sobs exFr jqual m0ge])
    have "(w, j) \<in> ooov\<beta>" using jseq by (simp add: SEQ_def)
    hence "(w, j) \<in> ooov\<beta> \<and> live_tp m I obs j" using jlive by simp
    then obtain inner pseq sats where sq: "sats_seqs (proj w) = Some (inner, pseq)" and bs: "inner w = Some sats" using LIVEB by blast
    have wbk: "w \<in> set (back_index_all_\<beta> (proj w) back_index)"
    proof -
      have "set (back_index_all_\<beta> (proj w) back_index) = dom inner" using SATS[rule_format, of "proj w" w] sq by simp
      thus ?thesis using bs by (auto simp: dom_def)
    qed
    have akbi: "proj w \<in> set (back_index_all_\<alpha> back_index)"
    proof -
      have "proj w \<in> fst ` set back_index" using SATS[rule_format, of "proj w" w] sq by simp
      thus ?thesis by (simp add: set_back_index_all_\<alpha>)
    qed
    have xup: "x \<in> (\<lambda>mm. output.Val mm w) ` set (snd (neg_comp_res Temporal.Past i sats obs I pseq (i - 1)))"
      using m0D perw[OF sq bs] xwm by simp
    have xcase: "x \<in> (case sats_seqs (proj w) of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. output.Val mm w) ` set (snd (case inner w of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res Temporal.Past i sats obs I pseq (i - 1))) | None \<Rightarrow> {})"
      using xup sq bs by simp
    show "x \<in> (\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index). \<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index).
           (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. output.Val mm \<beta>k) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res Temporal.Past i sats obs I pseq (i - 1))) | None \<Rightarrow> {}))"
      using akbi wbk xcase by blast
  qed
  show ?thesis unfolding lhs_eq lhsD by (rule RHS_eq[symmetric])
qed

lemma update_time_parked'_ready_live:
  \<comment> \<open>live-cell version of update_time_parked'_ready@Since.thy:2495: uses only the PARKED conditions
     (beta\<in>ooov\<beta> + parked-run) which wf_Sats_live also has.\<close>
  assumes wf:    "wf_Sats_live m proj I obs ooov\<alpha> ooov\<beta> v sats"
      and inv':  "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>}"
      and dist': "distinct pseq'"
      and pmax:  "parked_seq_maximal proj ooov\<alpha> v sats"
  shows "\<forall>s\<in>set (parked sats). (v, beta_tp s) \<in> ooov\<beta> \<and> sequence s = up (get_pseq Temporal.Past (beta_tp s) pseq')"
proof
  fix s assume sin: "s \<in> set (parked sats)"
  have b: "(v, beta_tp s) \<in> ooov\<beta>" using wf sin by (simp add: wf_Sats_live_def)
  have run: "\<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> ooov\<alpha>" using wf sin by (simp add: wf_Sats_live_def)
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

lemma update_sats_time_seqmax_live:
  \<comment> \<open>live-cell version of update_sats_time_seqmax@Since.thy:13791: wf used ONLY for seqr via
     update_time_parked'_ready_live; the rest reuses the wf-free split/apply seqmax lemmas.\<close>
  assumes wf: "wf_Sats_live m proj I obs ooov\<alpha> ooov\<beta> v sats"
      and amax: "active_seq_maximal proj ooov\<alpha> v sats"
      and pmax: "parked_seq_maximal proj ooov\<alpha> v sats"
      and inv': "set pseq' = {j. (proj v, j) \<in> ooov\<alpha>}"
      and dist': "distinct pseq'"
  shows "active_seq_maximal proj ooov\<alpha> v (fst (update_sats_time Temporal.Past sats obs' I))
       \<and> parked_seq_maximal proj ooov\<alpha> v (fst (update_sats_time Temporal.Past sats obs' I))"
proof -
  have aM: "\<forall>s\<in>set (active sats). (proj v, seq s + 1) \<notin> ooov\<alpha>" using amax by (simp add: active_seq_maximal_def)
  have seqr: "\<forall>s\<in>set (parked sats). sequence s = up (get_pseq Temporal.Past (beta_tp s) pseq')"
    using update_time_parked'_ready_live[OF wf inv' dist' pmax] by simp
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

lemma update_sats_time_seqmax_core:
  \<comment> \<open>shared core of update_sats_time_seqmax(_live): with the parked readiness seqr supplied DIRECTLY
     (the only thing the cell-wf was used for), update_sats_time yields maximal output.  Reused by the Adv
     frontier-extend where seqr comes from update_time_parked_ready_extend (re-anchored parked).\<close>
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

lemma neg_comp_res_extend_seqmax:
  \<comment> \<open>Adv per-cell EXTEND seqmax: re-anchoring to the advanced frame i-1 (obs UNCHANGED) makes the cell
     maximal w.r.t. the GROWN slot absent_below i \<dash> active maximality from anti_pseq_fn_sat_extend_maximal,
     parked readiness from update_time_parked_ready_extend, then update_sats_time_seqmax_core.\<close>
  assumes wf:      "wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v sats"
      and inv:     "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and le:      "wm_\<alpha> \<le> i"
      and inv_i':  "set pseq_i' = {k. (proj v, k) \<in> absent_below i ooov\<alpha>}"
      and dist_i': "distinct pseq_i'"
  shows "active_seq_maximal proj (absent_below i ooov\<alpha>) v (fst (neg_comp_res Temporal.Past i sats obs I pseq (i - 1)))
       \<and> parked_seq_maximal proj (absent_below i ooov\<alpha>) v (fst (neg_comp_res Temporal.Past i sats obs I pseq (i - 1)))"
proof -
  have nc: "neg_comp_res Temporal.Past i sats obs I pseq (i - 1) = update_sats_time Temporal.Past (Sats (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)) (map (\<lambda>sv. anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) (parked sats))) obs I"
    by (simp add: neg_comp_res_def Let_def)
  have amax_re: "active_seq_maximal proj (absent_below i ooov\<alpha>) v (Sats (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)) (map (\<lambda>sv. anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) (parked sats)))"
    unfolding active_seq_maximal_def
  proof
    fix s assume "s \<in> set (active (Sats (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)) (map (\<lambda>sv. anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) (parked sats))))"
    hence "s \<in> set (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats))" by simp
    then obtain a where ain: "a \<in> set (active sats)" and es: "s = anti_pseq_fn_sat Temporal.Past a pseq (i - 1)" by auto
    have wfa: "wf_Sat Temporal.Past proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v a" using wf ain by (simp add: wf_Sats_live_def)
    show "(proj v, seq s + 1) \<notin> absent_below i ooov\<alpha>" unfolding es by (rule anti_pseq_fn_sat_extend_maximal[OF wfa inv le])
  qed
  have seqr_re: "\<forall>s\<in>set (parked (Sats (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)) (map (\<lambda>sv. anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) (parked sats)))). sequence s = up (get_pseq Temporal.Past (beta_tp s) pseq_i')"
  proof
    fix s assume "s \<in> set (parked (Sats (map (\<lambda>s. anti_pseq_fn_sat Temporal.Past s pseq (i - 1)) (active sats)) (map (\<lambda>sv. anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) (parked sats))))"
    hence "s \<in> set (map (\<lambda>sv. anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) (parked sats))" by simp
    then obtain sv where svin: "sv \<in> set (parked sats)" and es: "s = anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)" by auto
    have "sequence (anti_pseq_fn_seq Temporal.Past sv pseq (i - 1)) = up (get_pseq Temporal.Past (beta_tp sv) pseq_i')"
      using update_time_parked_ready_extend[OF wf inv inv_i' dist_i'] svin by blast
    thus "sequence s = up (get_pseq Temporal.Past (beta_tp s) pseq_i')" unfolding es by (simp add: anti_pseq_fn_seq_geom)
  qed
  show ?thesis unfolding nc by (rule update_sats_time_seqmax_core[OF amax_re inv_i' dist_i' seqr_re])
qed

lemma negsats_maximal_neg_compute_results_gc:
  \<comment> \<open>GC/relativised version of negsats_maximal_neg_compute_results: same per-cell seqmax but the cell
     carries the LIVE pseq (wf_negi_gc); per-cell neg_comp_res over the live pseq reduces to update_sats_time
     via neg_comp_res_pseq_cong (all-alive \<Rightarrow> no GC-removed \<alpha>-point above an anchor, live_pseq_above_eq)
     + neg_reanti_idem_live, then update_sats_time_seqmax_live.\<close>
  assumes wf:     "wf_negi_gc Temporal.Past m wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and seqmax: "\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow> active_seq_maximal proj (absent_below wm_\<alpha> ooov\<alpha>) \<beta>_key sats"
      and pseqmax: "\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow> parked_seq_maximal proj (absent_below wm_\<alpha> ooov\<alpha>) \<beta>_key sats"
      and exJ:    "\<And>j. j < m \<Longrightarrow> snd (approximate_ts j obs) = enat (fst (approximate_ts j obs))"
      and exFr:   "0 < m \<Longrightarrow> snd (approximate_ts m obs) = enat (fst (approximate_ts m obs))"
  shows "sats_maximal proj (absent_below wm_\<alpha> ooov\<alpha>) (fst (neg_compute_results Temporal.Past tp obs' I (wm_\<alpha> - 1) back_index sats_seqs))"
proof -
  let ?ss' = "fst (neg_compute_results Temporal.Past tp obs' I (wm_\<alpha> - 1) back_index sats_seqs)"
  from wf[unfolded wf_negi_gc_def] have Sobs: "wf_obs_seq obs" by blast
  from wf[unfolded wf_negi_gc_def] have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
          wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i} = {}"
    by meson
  have key: "\<And>\<alpha>_key inner pseq \<beta>_key sats. ?ss' \<alpha>_key = Some (inner, pseq) \<Longrightarrow> inner \<beta>_key = Some sats \<Longrightarrow>
               active_seq_maximal proj (absent_below wm_\<alpha> ooov\<alpha>) \<beta>_key sats \<and> parked_seq_maximal proj (absent_below wm_\<alpha> ooov\<alpha>) \<beta>_key sats"
  proof -
    fix \<alpha>_key inner pseq \<beta>_key sats
    assume look': "?ss' \<alpha>_key = Some (inner, pseq)" and inn': "inner \<beta>_key = Some sats"
    have a_some: "sats_seqs \<alpha>_key \<noteq> None"
    proof
      assume "sats_seqs \<alpha>_key = None"
      hence "\<alpha>_key \<notin> fst ` set back_index" using PKin[rule_format, of \<alpha>_key \<beta>_key] by simp
      hence "?ss' \<alpha>_key = None" by (simp add: neg_compute_results_dom)
      thus False using look' by simp
    qed
    then obtain old_inner opseq where sq: "sats_seqs \<alpha>_key = Some (old_inner, opseq)" by auto
    have vkey: "distinct opseq \<and> (case old_inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
          wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom old_inner \<and> (set opseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i})"
      using PKin[rule_format, of \<alpha>_key \<beta>_key] sq by simp
    have m\<alpha>: "\<alpha>_key \<in> fst ` set back_index" using vkey by simp
    define inn where "inn = map_of (zip (back_index_all_\<beta> \<alpha>_key back_index)
            (map (\<lambda>\<beta>. fst (case old_inner \<beta> of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res Temporal.Past tp sats obs' I opseq (wm_\<alpha> - 1)))
                 (back_index_all_\<beta> \<alpha>_key back_index)))"
    have look: "?ss' \<alpha>_key = Some (inn, opseq)"
      unfolding inn_def by (rule neg_compute_results_lookup[where sats_seqs=sats_seqs and \<alpha>_key=\<alpha>_key and tp=tp and obs'=obs' and I=I and \<alpha>f="wm_\<alpha> - 1", OF sq m\<alpha>])
    have inneq: "inner = inn" using look look' by simp
    have b_in: "\<beta>_key \<in> set (back_index_all_\<beta> \<alpha>_key back_index)"
    proof -
      have "inn \<beta>_key = Some sats" using inn' inneq by simp
      thus ?thesis unfolding inn_def by (metis map_of_SomeD set_zip_leftD)
    qed
    have inn_b: "inn \<beta>_key = Some (fst (case old_inner \<beta>_key of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res Temporal.Past tp sats obs' I opseq (wm_\<alpha> - 1)))"
      unfolding inn_def using b_in by (simp add: map_of_zip_map)
    have sats_eq: "sats = fst (case old_inner \<beta>_key of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res Temporal.Past tp sats obs' I opseq (wm_\<alpha> - 1))"
      using inn' inneq inn_b by simp
    show "active_seq_maximal proj (absent_below wm_\<alpha> ooov\<alpha>) \<beta>_key sats \<and> parked_seq_maximal proj (absent_below wm_\<alpha> ooov\<alpha>) \<beta>_key sats"
    proof (cases "old_inner \<beta>_key")
      case None thus ?thesis using sats_eq by (simp add: active_seq_maximal_def parked_seq_maximal_def)
    next
      case (Some os)
      have p\<beta>: "\<alpha>_key = proj \<beta>_key" using vkey Some by (auto split: option.splits)
      have wfos: "wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key os" using vkey Some by (auto split: option.splits)
      have amos: "active_seq_maximal proj (absent_below wm_\<alpha> ooov\<alpha>) \<beta>_key os" by (rule seqmax[rule_format, OF sq Some])
      have pmos: "parked_seq_maximal proj (absent_below wm_\<alpha> ooov\<alpha>) \<beta>_key os" by (rule pseqmax[rule_format, OF sq Some])
      have aal: "\<forall>s\<in>set (active os). live_tp m I obs (highest_tp s)" using wfos by (simp add: wf_Sats_live_def)
      have pal: "\<forall>s\<in>set (parked os). live_tp m I obs (beta_tp s)" using wfos by (simp add: wf_Sats_live_def)
      have ivlive: "set opseq = {k. (proj \<beta>_key, k) \<in> ooov\<alpha> \<and> live_tp m I obs k}" using vkey p\<beta> by auto
      define pseq_full where "pseq_full = sorted_list_of_set {k. (proj \<beta>_key, k) \<in> ooov\<alpha>}"
      have fin: "finite {k. (proj \<beta>_key, k) \<in> ooov\<alpha>}"
      proof (rule finite_subset[of _ "set opseq \<union> {0..<m}"])
        show "{k. (proj \<beta>_key, k) \<in> ooov\<alpha>} \<subseteq> set opseq \<union> {0..<m}"
          using ivlive by (simp add: live_tp_def) fastforce
      qed simp
      have setf: "set pseq_full = {k. (proj \<beta>_key, k) \<in> ooov\<alpha>}" unfolding pseq_full_def using fin by simp
      have eq: "neg_comp_res Temporal.Past tp os obs' I opseq (wm_\<alpha> - 1) = neg_comp_res Temporal.Past tp os obs' I pseq_full (wm_\<alpha> - 1)"
      proof (rule neg_comp_res_pseq_cong)
        show "\<forall>s\<in>set (active os). {g \<in> set opseq. highest_tp s < g} = {g \<in> set pseq_full. highest_tp s < g}"
        proof
          fix s assume "s \<in> set (active os)"
          hence "{g \<in> set opseq. highest_tp s < g} = {g. (proj \<beta>_key, g) \<in> ooov\<alpha> \<and> highest_tp s < g}"
            using aal by (intro live_pseq_above_eq[OF Sobs _ ivlive]) blast
          thus "{g \<in> set opseq. highest_tp s < g} = {g \<in> set pseq_full. highest_tp s < g}" using setf by auto
        qed
        show "\<forall>sv\<in>set (parked os). {g \<in> set opseq. beta_tp sv < g} = {g \<in> set pseq_full. beta_tp sv < g}"
        proof
          fix sv assume "sv \<in> set (parked os)"
          hence "{g \<in> set opseq. beta_tp sv < g} = {g. (proj \<beta>_key, g) \<in> ooov\<alpha> \<and> beta_tp sv < g}"
            using pal by (intro live_pseq_above_eq[OF Sobs _ ivlive]) blast
          thus "{g \<in> set opseq. beta_tp sv < g} = {g \<in> set pseq_full. beta_tp sv < g}" using setf by auto
        qed
      qed
      have nc: "neg_comp_res Temporal.Past tp os obs' I pseq_full (wm_\<alpha> - 1) = update_sats_time Temporal.Past os obs' I"
        unfolding neg_comp_res_def Let_def neg_reanti_idem_live[OF wfos amos pmos setf] by (rule refl)
      have se: "sats = fst (update_sats_time Temporal.Past os obs' I)" using sats_eq Some eq nc by simp
      define pseq' where "pseq' = filter (\<lambda>k. (proj \<beta>_key, k) \<notin> ooov\<alpha>) [0..<wm_\<alpha>]"
      have inv': "set pseq' = {j. (proj \<beta>_key, j) \<in> absent_below wm_\<alpha> ooov\<alpha>}" by (auto simp: pseq'_def absent_below_def)
      have dist': "distinct pseq'" by (simp add: pseq'_def)
      show ?thesis unfolding se by (rule update_sats_time_seqmax_live[OF wfos amos pmos inv' dist'])
    qed
  qed
  show ?thesis using key by (auto simp: sats_maximal_def)
qed

lemma negsats_maximal_neg_compute_results_adv_gc:
  \<comment> \<open>Adv EXTEND seqmax aggregate: the frontier-advance recompute (obs UNCHANGED, frame i-1, slot grows
     to absent_below i) makes EVERY cell maximal w.r.t. absent_below i.  No input maximality needed (the
     re-anchoring establishes it); per-cell live pseq reduced to full via neg_comp_res_pseq_cong, then
     neg_comp_res_extend_seqmax.  Mirror of negsats_maximal_neg_compute_results_gc.\<close>
  assumes wf:  "wf_negi_gc Temporal.Past m wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
      and le:  "wm_\<alpha> \<le> i"
  shows "sats_maximal proj (absent_below i ooov\<alpha>) (fst (neg_compute_results Temporal.Past i obs I (i - 1) back_index sats_seqs))"
proof -
  let ?ss' = "fst (neg_compute_results Temporal.Past i obs I (i - 1) back_index sats_seqs)"
  from wf[unfolded wf_negi_gc_def] have Sobs: "wf_obs_seq obs" by blast
  from wf[unfolded wf_negi_gc_def] have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
          wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i} = {}"
    by meson
  have key: "\<And>\<alpha>_key inner pseq \<beta>_key sats. ?ss' \<alpha>_key = Some (inner, pseq) \<Longrightarrow> inner \<beta>_key = Some sats \<Longrightarrow>
               active_seq_maximal proj (absent_below i ooov\<alpha>) \<beta>_key sats \<and> parked_seq_maximal proj (absent_below i ooov\<alpha>) \<beta>_key sats"
  proof -
    fix \<alpha>_key inner pseq \<beta>_key sats
    assume look': "?ss' \<alpha>_key = Some (inner, pseq)" and inn': "inner \<beta>_key = Some sats"
    have a_some: "sats_seqs \<alpha>_key \<notin> {None}"
    proof
      assume "sats_seqs \<alpha>_key \<in> {None}"
      hence "\<alpha>_key \<notin> fst ` set back_index" using PKin[rule_format, of \<alpha>_key \<beta>_key] by simp
      hence "?ss' \<alpha>_key = None" by (simp add: neg_compute_results_dom)
      thus False using look' by simp
    qed
    then obtain old_inner opseq where sq: "sats_seqs \<alpha>_key = Some (old_inner, opseq)" by auto
    have vkey: "distinct opseq \<and> (case old_inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
          wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom old_inner \<and> (set opseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i})"
      using PKin[rule_format, of \<alpha>_key \<beta>_key] sq by simp
    have m\<alpha>: "\<alpha>_key \<in> fst ` set back_index" using vkey by simp
    define inn where "inn = map_of (zip (back_index_all_\<beta> \<alpha>_key back_index)
            (map (\<lambda>\<beta>. fst (case old_inner \<beta> of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res Temporal.Past i sats obs I opseq (i - 1)))
                 (back_index_all_\<beta> \<alpha>_key back_index)))"
    have look: "?ss' \<alpha>_key = Some (inn, opseq)"
      unfolding inn_def by (rule neg_compute_results_lookup[where sats_seqs=sats_seqs and \<alpha>_key=\<alpha>_key and tp=i and obs'=obs and I=I and \<alpha>f="i - 1", OF sq m\<alpha>])
    have inneq: "inner = inn" using look look' by simp
    have b_in: "\<beta>_key \<in> set (back_index_all_\<beta> \<alpha>_key back_index)"
    proof -
      have "inn \<beta>_key = Some sats" using inn' inneq by simp
      thus ?thesis unfolding inn_def by (metis map_of_SomeD set_zip_leftD)
    qed
    have inn_b: "inn \<beta>_key = Some (fst (case old_inner \<beta>_key of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res Temporal.Past i sats obs I opseq (i - 1)))"
      unfolding inn_def using b_in by (simp add: map_of_zip_map)
    have sats_eq: "sats = fst (case old_inner \<beta>_key of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res Temporal.Past i sats obs I opseq (i - 1))"
      using inn' inneq inn_b by simp
    show "active_seq_maximal proj (absent_below i ooov\<alpha>) \<beta>_key sats \<and> parked_seq_maximal proj (absent_below i ooov\<alpha>) \<beta>_key sats"
    proof (cases "old_inner \<beta>_key")
      case None thus ?thesis using sats_eq by (simp add: active_seq_maximal_def parked_seq_maximal_def)
    next
      case (Some os)
      have p\<beta>: "\<alpha>_key = proj \<beta>_key" using vkey Some by (auto split: option.splits)
      have wfos: "wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key os" using vkey Some by (auto split: option.splits)
      have aal: "\<forall>s\<in>set (active os). live_tp m I obs (highest_tp s)" using wfos by (simp add: wf_Sats_live_def)
      have pal: "\<forall>s\<in>set (parked os). live_tp m I obs (beta_tp s)" using wfos by (simp add: wf_Sats_live_def)
      have ivlive: "set opseq = {k. (proj \<beta>_key, k) \<in> ooov\<alpha> \<and> live_tp m I obs k}" using vkey p\<beta> by auto
      define pseq_full where "pseq_full = sorted_list_of_set {k. (proj \<beta>_key, k) \<in> ooov\<alpha>}"
      have fin: "finite {k. (proj \<beta>_key, k) \<in> ooov\<alpha>}"
      proof (rule finite_subset[of _ "set opseq \<union> {0..<m}"])
        show "{k. (proj \<beta>_key, k) \<in> ooov\<alpha>} \<subseteq> set opseq \<union> {0..<m}" using ivlive by (simp add: live_tp_def) fastforce
      qed simp
      have setf: "set pseq_full = {k. (proj \<beta>_key, k) \<in> ooov\<alpha>}" unfolding pseq_full_def using fin by simp
      have eq: "neg_comp_res Temporal.Past i os obs I opseq (i - 1) = neg_comp_res Temporal.Past i os obs I pseq_full (i - 1)"
      proof (rule neg_comp_res_pseq_cong)
        show "\<forall>s\<in>set (active os). {g \<in> set opseq. highest_tp s < g} = {g \<in> set pseq_full. highest_tp s < g}"
        proof
          fix s assume "s \<in> set (active os)"
          hence "{g \<in> set opseq. highest_tp s < g} = {g. (proj \<beta>_key, g) \<in> ooov\<alpha> \<and> highest_tp s < g}"
            using aal by (intro live_pseq_above_eq[OF Sobs _ ivlive]) blast
          thus "{g \<in> set opseq. highest_tp s < g} = {g \<in> set pseq_full. highest_tp s < g}" using setf by auto
        qed
        show "\<forall>sv\<in>set (parked os). {g \<in> set opseq. beta_tp sv < g} = {g \<in> set pseq_full. beta_tp sv < g}"
        proof
          fix sv assume "sv \<in> set (parked os)"
          hence "{g \<in> set opseq. beta_tp sv < g} = {g. (proj \<beta>_key, g) \<in> ooov\<alpha> \<and> beta_tp sv < g}"
            using pal by (intro live_pseq_above_eq[OF Sobs _ ivlive]) blast
          thus "{g \<in> set opseq. beta_tp sv < g} = {g \<in> set pseq_full. beta_tp sv < g}" using setf by auto
        qed
      qed
      define pseq_i' where "pseq_i' = filter (\<lambda>k. (proj \<beta>_key, k) \<notin> ooov\<alpha>) [0..<i]"
      have inv_i': "set pseq_i' = {j. (proj \<beta>_key, j) \<in> absent_below i ooov\<alpha>}" by (auto simp: pseq_i'_def absent_below_def)
      have dist_i': "distinct pseq_i'" by (simp add: pseq_i'_def)
      have se: "sats = fst (neg_comp_res Temporal.Past i os obs I opseq (i - 1))" using sats_eq Some by simp
      show ?thesis unfolding se eq by (rule neg_comp_res_extend_seqmax[OF wfos setf le inv_i' dist_i'])
    qed
  qed
  show ?thesis using key by (auto simp: sats_maximal_def)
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
  \<comment> \<open>the singleton Sat from compute_neg_sat (Inr) over the absence-run is wf_Sat for the inserted \<beta>,
     \<alpha>-slot = confirmed-absence set absent_below wm_\<alpha> ooov\<alpha> (run capped at the frontier wm_\<alpha>−1).\<close>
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
    have "in_range q ov = (in_range q (Range i ?send) \<and> tp_qualifies I obs i q)"
      unfolding ov_eq by (rule qual_band_in_range[OF wfobs])
    thus "in_range q ov = (i \<le> q \<and> q \<le> ?send \<and> tp_qualifies I obs i q)"
      by (simp add: in_range_def)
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
  have pre: "wf_Sat_pre Temporal.Past proj I obs (absent_below wm_\<alpha> ooov\<alpha>) (insert (v,i) ooov\<beta>) v lone"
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
  \<comment> \<open>dual of compute_sat_Inl_no_out: when compute_neg_sat parks (Inl), there is no qualifying output at
     anchor i.  Now TRUE for all i — the clamp keeps Range i ?send non-backward, so i's own qualification
     is genuinely checked (and excluded, since Inl \<Longrightarrow> qual_band = Empty).\<close>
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

lemma wf_Sats_live_insert_neg_beta_in_sats:
  \<comment> \<open>\<open>wf_Sats_insert_neg_beta_in_sats\<close> for the HYBRID \<open>wf_Sats_live\<close>: same on-key \<beta> insertion, relativised
     completeness.  New anchor i is LIVE (premise \<open>livei\<close>); per-sat/structural from \<open>wf_Sats_live_def\<close>;
     c6 relativised over \<open>live_verdicts\<close> (\<open>seq_eq_off\<close> holds for live_verdicts at j\<noteq>i); the merge \<open>cover'\<close>
     full-cover resolved exactly like the recompute (live j via c6_base, dead j via \<open>dead_tp_within_cluster_sat\<close>
     on the all-alive block); all-alive carried + new sat@i live.\<close>
  assumes wf:       "wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v sats"
      and pseq_inv: "set pseq = {j. (proj v, j) \<in> ooov\<alpha>}"
      and pseq_dst: "distinct pseq"
      and wfobs:    "wf_obs_seq obs"
      and livei:    "live_tp m I obs i"
  shows "wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) (insert (v, i) ooov\<beta>) v
           (fst (insert_neg_beta_in_sats sats Temporal.Past i I obs (get_anti_sequence Temporal.Past pseq i (wm_\<alpha> - 1))))"
proof -
  let ?\<beta>' = "insert (v, i) ooov\<beta>"
  let ?send = "get_anti_sequence Temporal.Past pseq i (wm_\<alpha> - 1)"
  obtain res ov where cs: "compute_neg_sat Temporal.Past i I obs ?send = (res, ov)"
    by (cases "compute_neg_sat Temporal.Past i I obs ?send") auto
  have wf_act: "\<forall>s\<in>set (active sats). wf_Sat Temporal.Past proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v s"
    using wf by (simp add: wf_Sats_live_def)
  have sorted_tp: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (active sats)" using wf by (simp add: wf_Sats_live_def)
  have sorted_p: "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) (parked sats)" using wf by (simp add: wf_Sats_live_def)
  have nov: "\<not> overlap (active sats) Temporal.Past" using wf by (simp add: wf_Sats_live_def)
  have park_beta\<beta>_base: "\<forall>s\<in>set (parked sats). (v, beta_tp s) \<in> ooov\<beta>" using wf by (simp add: wf_Sats_live_def)
  have park_beta\<beta>': "\<forall>s\<in>set (parked sats). (v, beta_tp s) \<in> ?\<beta>'" using park_beta\<beta>_base by blast
  have aalive: "\<forall>s\<in>set (active sats). live_tp m I obs (highest_tp s)" using wf by (simp add: wf_Sats_live_def)
  have palive: "\<forall>s\<in>set (parked sats). live_tp m I obs (beta_tp s)" using wf by (simp add: wf_Sats_live_def)
  have c6_base: "\<forall>i' j. (v,i',j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (live_verdicts m I obs ooov\<beta>) \<longrightarrow>
       (if \<exists>k. (v,k,j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (live_verdicts m I obs ooov\<beta>) \<and> tp_qualifies I obs j k
        then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
        else \<exists>s\<in>set (parked sats). beta_tp s = j)"
    using wf by (simp add: wf_Sats_live_def) (metis atLeastAtMost_iff)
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
        using sorted_p apply (induct "parked sats") apply auto
        using sorted_wrt_map_mono strict_sorted_iff by blast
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
      have eok_act': "\<forall>s\<in>set (active sats). sat_endpoints_ok I obs s" using wf by (simp add: wf_Sats_live_def)
      have run_park': "\<forall>s\<in>set (parked sats). \<forall>k\<in>{beta_tp s + 1..sequence s}. (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>"
        using wf by (simp add: wf_Sats_live_def)
      have run_seqval: "\<forall>k\<in>{beta_tp seq_val + 1..sequence seq_val}. (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>"
        using alpha_run by (simp add: seq_eq)
      have c_run: "\<forall>s\<in>set ?parked'. \<forall>k\<in>{beta_tp s + 1..sequence s}. (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>"
        using run_park' run_seqval set_parked'_eq by auto
      have c8_inl: "\<forall>s\<in>set ?parked'. (v, beta_tp s) \<in> ?\<beta>'"
        using park_beta\<beta>' set_parked'_eq beta_seq by auto
      have c9inl: "\<forall>s\<in>set (active sats). \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>"
        using wf by (simp add: wf_Sats_live_def)
      have palive': "\<forall>s\<in>set ?parked'. live_tp m I obs (beta_tp s)"
        using palive livei beta_seq set_parked'_eq by auto
      show ?thesis
        unfolding result_eq wf_Sats_live_def Sats.sel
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
    have eok_act'': "\<forall>s\<in>set (active sats). sat_endpoints_ok I obs s" using wf by (simp add: wf_Sats_live_def)
    have run_park'': "\<forall>s\<in>set (parked sats). \<forall>k\<in>{beta_tp s + 1..sequence s}. (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>" using wf by (simp add: wf_Sats_live_def)
    have live_act: "\<forall>s\<in>set (active sats). \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>" using wf by (simp add: wf_Sats_live_def)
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
        unfolding result_eq inner_eq wf_Sats_live_def Sats.sel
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
        unfolding result_eq inner_eq wf_Sats_live_def Sats.sel
        using c1 c2 sorted_p c4 c_eok run_park'' park_beta\<beta>' c6 c9mrg aalive'' palive by blast
    qed
  qed
qed

lemma wf_Sats_live_insert_neg_beta_in_sats_gc:
  \<comment> \<open>\<open>wf_Sats_live_insert_neg_beta_in_sats\<close> for the LIVE pseq of \<open>wf_negi_gc\<close>: the new anchor i is live,
     so \<open>get_anti_sequence\<close> over the live pseq = over the reconstructed full pseq (\<open>get_anti_sequence_live_anchor_eq\<close>),
     reducing to the full-pseq \<beta>-heart.\<close>
  assumes wf:      "wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v sats"
      and invlive: "set pseq = {j. (proj v, j) \<in> ooov\<alpha> \<and> live_tp m I obs j}"
      and wfobs:   "wf_obs_seq obs"
      and livei:   "live_tp m I obs i"
  shows "wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) (insert (v, i) ooov\<beta>) v
           (fst (insert_neg_beta_in_sats sats Temporal.Past i I obs (get_anti_sequence Temporal.Past pseq i (wm_\<alpha> - 1))))"
proof -
  define pseq_full where "pseq_full = sorted_list_of_set {j. (proj v, j) \<in> ooov\<alpha>}"
  have fin: "finite {j. (proj v, j) \<in> ooov\<alpha>}"
  proof (rule finite_subset[of _ "set pseq \<union> {0..<m}"])
    show "{j. (proj v, j) \<in> ooov\<alpha>} \<subseteq> set pseq \<union> {0..<m}"
      using invlive by (simp add: live_tp_def) fastforce
  qed simp
  have setf: "set pseq_full = {j. (proj v, j) \<in> ooov\<alpha>}"
    unfolding pseq_full_def using fin by simp
  have dist_full: "distinct pseq_full" unfolding pseq_full_def by simp
  have sendeq: "get_anti_sequence Temporal.Past pseq i (wm_\<alpha> - 1) = get_anti_sequence Temporal.Past pseq_full i (wm_\<alpha> - 1)"
    by (rule get_anti_sequence_live_anchor_eq[OF wfobs livei invlive setf])
  show ?thesis
    unfolding sendeq by (rule wf_Sats_live_insert_neg_beta_in_sats[OF wf setf dist_full wfobs livei])
qed

lemma wf_Sats_live_cong:
  \<comment> \<open>\<open>wf_Sats_cong\<close> for \<open>wf_Sats_live\<close>: the invariant depends on the verdict sets only through the
     value-v slices \<open>(proj v,_)\<in>ooov\<alpha>\<close> / \<open>(v,_)\<in>ooov\<beta>\<close>; agreement there \<Longrightarrow> equality.  Used to swap an
     off-key (\<beta>_key\<noteq>v) cell from \<open>ooov\<beta>\<close> to \<open>insert (v,i) ooov\<beta>\<close>.\<close>
  assumes a: "\<forall>j. ((proj v, j) \<in> ooov\<alpha>') = ((proj v, j) \<in> ooov\<alpha>)"
      and b: "\<forall>j. ((v, j) \<in> ooov\<beta>') = ((v, j) \<in> ooov\<beta>)"
  shows "wf_Sats_live m proj I obs ooov\<alpha>' ooov\<beta>' v sats = wf_Sats_live m proj I obs ooov\<alpha> ooov\<beta> v sats"
  using a b by (simp add: wf_Sats_live_def wf_Sat_pre_def wf_Sat_def active_beta_def SEQ_def region_subsumes_def live_verdicts_def)

lemma wf_negi_gc_insert_neg_beta:
  \<comment> \<open>Producer 3/3 for \<open>wf_negi_gc\<close>: a \<beta> at i (LIVE, i\<ge>wm_\<beta>\<ge>m) starts an absence-run; cell for \<open>proj v\<close>
     gets the new sat via \<open>wf_Sats_live_insert_neg_beta_in_sats_gc\<close>; obs unchanged (no bridge); dom inner
     and back_index grow by v together; live-\<beta> extended by the live (v,i).  Mirror of \<open>wf_negi_insert_neg_beta\<close>.\<close>
  assumes wf: "wf_negi_gc Temporal.Past m wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
      and wm\<beta>: "wm_\<beta> \<le> i"
      and mle: "m \<le> wm_\<beta>"
  shows "wf_negi_gc Temporal.Past m wm_\<alpha> wm_\<beta> ooov\<alpha> (insert (v, i) ooov\<beta>) \<alpha> \<beta> f proj I obs attrs
           (back_index_add_\<beta> (proj v) v back_index) (fst (insert_neg_beta Temporal.Past (proj v) v i I obs (f 1 - 1) sats_seqs))"
proof -
  let ?\<beta>' = "insert (v, i) ooov\<beta>"
  let ?bi' = "back_index_add_\<beta> (proj v) v back_index"
  let ?ss' = "fst (insert_neg_beta Temporal.Past (proj v) v i I obs (f 1 - 1) sats_seqs)"
  have livei: "live_tp m I obs i" using mle wm\<beta> by (simp add: live_tp_ge)
  from wf[unfolded wf_negi_gc_def]
  have S1: "f 1 = wm_\<alpha>" and S2: "f 2 = wm_\<beta>" and S3: "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)"
   and Sobs: "wf_obs_seq obs" and S5: "attrs 1 = fv_tra \<alpha>" and S6: "attrs 2 = fv_tra \<beta>"
   and S7: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>" and S8: "length (attrs 1) \<le> length (attrs 2)"
   and S9: "distinct (attrs 1)" and S10: "distinct (attrs 2)"
   and BIp: "\<forall>(a, bs)\<in>set back_index. \<forall>b\<in>set bs. a = proj b"
   and dist\<alpha>: "distinct (back_index_all_\<alpha> back_index)" by blast+
  from wf[unfolded wf_negi_gc_def] have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
          wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i} = {}"
    by meson
  from wf[unfolded wf_negi_gc_def] have OLDdt: "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> live_tp m I obs j \<longrightarrow>
       (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats)" by auto
  have keys: "fst ` set ?bi' = insert (proj v) (fst ` set back_index)" by (metis fst_set_back_index_add_\<beta>)
  have BIp': "\<forall>(a, bs)\<in>set ?bi'. \<forall>b\<in>set bs. a = proj b" by (rule back_index_add_\<beta>_proj[OF BIp refl])
  have dist\<alpha>': "distinct (back_index_all_\<alpha> ?bi')" by (rule back_index_add_\<beta>_distinct_all_\<alpha>[OF dist\<alpha>])
  have PK': "\<forall>\<alpha>_key \<beta>_key. case ?ss' \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ?\<beta>' \<and> \<alpha>_key = proj \<beta>_key \<and>
          wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ?\<beta>' \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set ?bi'
        \<and> set (back_index_all_\<beta> \<alpha>_key ?bi') = dom inner \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set ?bi' \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i} = {}"
  proof (intro allI)
    fix \<alpha>_key \<beta>_key
    note hk = PKin[rule_format, of \<alpha>_key \<beta>_key]
    show "case ?ss' \<alpha>_key of
        Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
          Some sats \<Rightarrow> \<beta>_key \<in> fst ` ?\<beta>' \<and> \<alpha>_key = proj \<beta>_key \<and>
            wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ?\<beta>' \<beta>_key sats
        | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set ?bi'
          \<and> set (back_index_all_\<beta> \<alpha>_key ?bi') = dom inner \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i})
      | None \<Rightarrow> \<alpha>_key \<notin> fst ` set ?bi' \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i} = {}"
    proof (cases "\<alpha>_key = proj v")
      case False
      have ss: "?ss' \<alpha>_key = sats_seqs \<alpha>_key"
        by (auto simp: insert_neg_beta_def Let_def case_prod_beta False fun_upd_other split: option.splits prod.splits)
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
          and ic: "case inner \<beta>_key of Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key sats | None \<Rightarrow> True"
          and ak: "\<alpha>_key \<in> fst ` set back_index" and dm: "set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner"
          and sp: "set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i}" by (auto split: option.splits)
        have ic': "case inner \<beta>_key of Some sats \<Rightarrow> \<beta>_key \<in> fst ` ?\<beta>' \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ?\<beta>' \<beta>_key sats | None \<Rightarrow> True"
        proof (cases "inner \<beta>_key")
          case None thus ?thesis by simp
        next
          case (Some sats)
          with ic have bk: "\<beta>_key \<in> fst ` ooov\<beta>" and pe: "\<alpha>_key = proj \<beta>_key"
            and wfs: "wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key sats" by auto
          have bkv: "\<beta>_key \<noteq> v" using pe False by metis
          have wfs': "wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ?\<beta>' \<beta>_key sats"
          proof -
            have eq: "wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ?\<beta>' \<beta>_key sats = wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key sats"
              using bkv by (intro wf_Sats_live_cong) auto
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
        let ?sats' = "fst (insert_neg_beta_in_sats (Sats [] []) Temporal.Past i I obs (get_anti_sequence Temporal.Past [] i (f 1 - 1)))"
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
        have wf_empty: "wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v (Sats [] [])"
          using nolv by (auto simp: wf_Sats_live_def SEQ_def live_verdicts_def)
        have hwf: "wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ?\<beta>' v ?sats'"
          using wf_Sats_live_insert_neg_beta_in_sats_gc[OF wf_empty pinv Sobs livei] by (simp add: S1)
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
        let ?sats' = "fst (insert_neg_beta_in_sats ?sats0 Temporal.Past i I obs (get_anti_sequence Temporal.Past pseq i (f 1 - 1)))"
        have ssv: "?ss' (proj v) = Some (inner_map(v \<mapsto> ?sats'), pseq)"
          using Some p by (auto simp: insert_neg_beta_def Let_def case_prod_beta split: prod.splits)
        note hkv = PKin[rule_format, of "proj v" v]
        from hkv Some p True have dpseq: "distinct pseq"
          and icv: "case inner_map v of Some sats \<Rightarrow> v \<in> fst ` ooov\<beta> \<and> proj v = proj v \<and> wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v sats | None \<Rightarrow> True"
          and dmv: "set (back_index_all_\<beta> (proj v) back_index) = dom inner_map"
          and spv: "set pseq = {i. (proj v, i) \<in> ooov\<alpha> \<and> live_tp m I obs i}" by (auto split: option.splits)
        have wf_sats0: "wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v ?sats0"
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
          show ?thesis using None nolv by (auto simp: wf_Sats_live_def SEQ_def live_verdicts_def)
        next
          case (Some sats) hence "wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v sats" using icv by simp
          thus ?thesis using Some by simp
        qed
        have pinv: "set pseq = {j. (proj v, j) \<in> ooov\<alpha> \<and> live_tp m I obs j}" using spv by simp
        have hwf: "wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ?\<beta>' v ?sats'"
          using wf_Sats_live_insert_neg_beta_in_sats_gc[OF wf_sats0 pinv Sobs livei] by (simp add: S1)
        have dom_eq: "set (back_index_all_\<beta> (proj v) ?bi') = dom (inner_map(v \<mapsto> ?sats'))"
          using b\<beta>eq dmv by simp
        show ?thesis
        proof (cases "\<beta>_key = v")
          case True
          thus ?thesis using ssv \<open>\<alpha>_key = proj v\<close> hwf pvk dpseq spv dom_eq by simp
        next
          case False
          have inb: "(inner_map(v \<mapsto> ?sats')) \<beta>_key = inner_map \<beta>_key" using False by simp
          from hk Some p True have icb: "case inner_map \<beta>_key of Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> proj v = proj \<beta>_key \<and> wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key sats | None \<Rightarrow> True" by (auto split: option.splits)
          have icb': "case inner_map \<beta>_key of Some sats \<Rightarrow> \<beta>_key \<in> fst ` ?\<beta>' \<and> proj v = proj \<beta>_key \<and> wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ?\<beta>' \<beta>_key sats | None \<Rightarrow> True"
          proof (cases "inner_map \<beta>_key")
            case None thus ?thesis by simp
          next
            case (Some sats)
            with icb have bk: "\<beta>_key \<in> fst ` ooov\<beta>" and pe: "proj v = proj \<beta>_key"
              and wfs: "wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key sats" by auto
            have wfs': "wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ?\<beta>' \<beta>_key sats"
            proof -
              have eq: "wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ?\<beta>' \<beta>_key sats = wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key sats"
                using False by (intro wf_Sats_live_cong) auto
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
        let ?sats' = "fst (insert_neg_beta_in_sats (Sats [] []) Temporal.Past i I obs (get_anti_sequence Temporal.Past [] i (f 1 - 1)))"
        have "?ss' (proj v) = Some ((Map.empty)(v \<mapsto> ?sats'), [])"
          using None by (auto simp: insert_neg_beta_def Let_def case_prod_beta split: prod.splits)
        thus ?thesis using bv by auto
      next
        case (Some p)
        obtain inner_map pseq where p: "p = (inner_map, pseq)" by (cases p)
        let ?sats' = "fst (insert_neg_beta_in_sats (case inner_map v of Some s \<Rightarrow> s | None \<Rightarrow> Sats [] []) Temporal.Past i I obs (get_anti_sequence Temporal.Past pseq i (f 1 - 1)))"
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
          by (auto simp: insert_neg_beta_def Let_def case_prod_beta False fun_upd_other split: option.splits prod.splits)
        thus ?thesis using sqb innb by auto
      next
        case True
        let ?sats' = "fst (insert_neg_beta_in_sats (case inner_b v of Some s \<Rightarrow> s | None \<Rightarrow> Sats [] []) Temporal.Past i I obs (get_anti_sequence Temporal.Past pseq_b i (f 1 - 1)))"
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
  show ?thesis unfolding wf_negi_gc_def
    using S1 S2 S3 Sobs S5 S6 S7 S8 S9 S10 BIp' dist\<alpha>' PK' NEW' by meson
qed

lemma compute_neg_sat_Inr_newreach:
  \<comment> \<open>the firing sat's output range = exactly the new SEQ points reachable from the inserted \<beta> at i.\<close>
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
  \<comment> \<open>\<open>insert_neg_beta_in_sats_out\<close> for the GC'd (\<open>wf_Sats_live\<close>) cell: the live pseq reduces to the full pseq
     above the live anchor i (\<open>get_anti_sequence_live_anchor_eq\<close>), so the new \<beta>'s reach is unchanged; the old
     reach is only LIVE (\<open>seq_imp_active_out_gc\<close>), but the new \<beta> confirms verdicts at mm \<ge> i \<ge> m (recent), where
     any full-old anchor is live (\<open>qual_anchor_live\<close>) \<Longrightarrow> live-old = full-old on the new reach \<Longrightarrow> same D as full.\<close>
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v sats"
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
    from wf[unfolded wf_Sats_live_def]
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
  \<comment> \<open>The NEGSINCE \<beta>-delta equals the \<open>(v, _)\<close>-image of \<open>D\<close> (the new-\<beta> reach minus the old). Pure
     \<dash> no state invariant \<dash> so shared by \<open>insert_neg_beta_out\<close> and its GC variant.\<close>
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

lemma wf_Sats_live_empty_no_liveb:
  \<comment> \<open>The empty cell \<open>Sats [] []\<close> is \<open>wf_Sats_live\<close> whenever \<open>v\<close> has NO live \<open>\<beta>\<close>-anchor:
     completeness is relativised to live anchors, of which there are then none.\<close>
  assumes "\<not> (\<exists>j. (v, j) \<in> ooov\<beta> \<and> live_tp m I obs j)"
  shows "wf_Sats_live m proj I obs ooov\<alpha> ooov\<beta> v (Sats [] [])"
proof -
  have noseq: "\<not> (\<exists>i j. (v, i, j) \<in> SEQ proj ooov\<alpha> (live_verdicts m I obs ooov\<beta>))"
  proof (rule notI)
    assume "\<exists>i j. (v, i, j) \<in> SEQ proj ooov\<alpha> (live_verdicts m I obs ooov\<beta>)"
    then obtain i j where ij: "(v, i, j) \<in> SEQ proj ooov\<alpha> (live_verdicts m I obs ooov\<beta>)" by blast
    have "live_tp m I obs j" using ij by (rule SEQ_live_anchor)
    moreover have "(v, j) \<in> ooov\<beta>" using ij by (auto simp: SEQ_def live_verdicts_def)
    ultimately show False using assms by blast
  qed
  show ?thesis using noseq by (auto simp: wf_Sats_live_def)
qed

lemma insert_neg_beta_out_gc:
  \<comment> \<open>\<open>insert_neg_beta_out\<close> for the GC'd state: per-cell output via \<open>insert_neg_beta_in_sats_out_gc\<close>
     (\<open>wf_Sats_live\<close> cell + live pseq + frontier-exact \<open>exFr\<close>); the None branches build the empty
     cell's live wf via \<open>wf_Sats_live_empty_no_liveb\<close> (no live \<open>\<beta>\<close> by \<open>LIVEB\<close>); the \<open>\<beta>\<close>-delta tail
     is pure (\<open>negbeta_delta_eq\<close>).\<close>
  assumes wf: "wf_negi_gc Temporal.Past m wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
      and wm: "wm_\<beta> \<le> i"
      and mle: "m \<le> wm_\<beta>"
      and exFr: "0 < m \<Longrightarrow> snd (approximate_ts m obs) = enat (fst (approximate_ts m obs))"
  shows "set (map (\<lambda>m. output.Val m (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) (snd (insert_neg_beta Temporal.Past (proj v) v i I obs (f 1 - 1) sats_seqs)))
       = (\<lambda>(w, m). output.Val m (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)) `
           (NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> (insert (v, i) ooov\<beta>) - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)"
proof -
  have imle: "m \<le> i" using mle wm by simp
  from wf[unfolded wf_negi_gc_def]
  have S1: "f 1 = wm_\<alpha>" and S3: "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)" and S5: "attrs 1 = fv_tra \<alpha>"
   and S6: "attrs 2 = fv_tra \<beta>" and Sobs: "wf_obs_seq obs" by blast+
  have pe: "perm_tuple (attrs 2) (attrs 1) = proj" using S3 S5 S6 by simp
  from wf[unfolded wf_negi_gc_def] have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
          wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i} = {}"
    by meson
  from wf[unfolded wf_negi_gc_def] have LIVEB: "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> live_tp m I obs j \<longrightarrow>
       (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats)" by auto
  define D where "D = {m. (v, m, i) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v, i) ooov\<beta>) \<and> tp_qualifies I obs i m
                          \<and> \<not> (\<exists>j. (v, m, j) \<in> SEQ proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs j m)}"
  note hk = PKin[rule_format, of "proj v" v]
  have outset: "set (snd (insert_neg_beta Temporal.Past (proj v) v i I obs (f 1 - 1) sats_seqs)) = D"
  proof (cases "sats_seqs (proj v)")
    case None
    from hk None have emptylive: "{k. (proj v, k) \<in> ooov\<alpha> \<and> live_tp m I obs k} = {}" by (auto split: option.splits)
    have invlive0: "set ([]::nat list) = {k. (proj v, k) \<in> ooov\<alpha> \<and> live_tp m I obs k}" using emptylive by simp
    have d0: "distinct ([]::nat list)" by simp
    have nolb: "\<not> (\<exists>j. (v, j) \<in> ooov\<beta> \<and> live_tp m I obs j)"
    proof (rule notI)
      assume "\<exists>j. (v, j) \<in> ooov\<beta> \<and> live_tp m I obs j"
      then obtain j where "(v, j) \<in> ooov\<beta>" "live_tp m I obs j" by blast
      with LIVEB obtain inner pseq sats where "sats_seqs (proj v) = Some (inner, pseq)" by blast
      thus False using None by simp
    qed
    have wfe: "wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v (Sats [] [])"
      by (simp add: nolb wf_Sats_live_empty_no_liveb)
    have out_eq: "snd (insert_neg_beta Temporal.Past (proj v) v i I obs (f 1 - 1) sats_seqs)
        = snd (insert_neg_beta_in_sats (Sats [] []) Temporal.Past i I obs (get_anti_sequence Temporal.Past [] i (f 1 - 1)))"
      using None by (simp add: insert_neg_beta_def Let_def split: prod.split)
    show ?thesis unfolding out_eq D_def using insert_neg_beta_in_sats_out_gc[OF Sobs wfe invlive0 d0 exFr imle] by (simp add: S1)
  next
    case (Some p)
    obtain inner_map pseq where p: "p = (inner_map, pseq)" by (cases p)
    from hk Some p have dpseq: "distinct pseq"
      and ic: "case inner_map v of Some sats \<Rightarrow> v \<in> fst ` ooov\<beta> \<and> proj v = proj v \<and> wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v sats | None \<Rightarrow> True"
      and invlive: "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> live_tp m I obs k}" by (auto split: option.splits)
    show ?thesis
    proof (cases "inner_map v")
      case None
      have nolb: "\<not> (\<exists>j. (v, j) \<in> ooov\<beta> \<and> live_tp m I obs j)"
      proof (rule notI)
        assume "\<exists>j. (v, j) \<in> ooov\<beta> \<and> live_tp m I obs j"
        then obtain j where "(v, j) \<in> ooov\<beta>" "live_tp m I obs j" by blast
        with LIVEB obtain inner' pseq' sats' where "sats_seqs (proj v) = Some (inner', pseq') \<and> inner' v = Some sats'" by blast
        thus False using Some p None by auto
      qed
      have wfe: "wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v (Sats [] [])"
        using nolb wf_Sats_live_empty_no_liveb by blast
      have out_eq: "snd (insert_neg_beta Temporal.Past (proj v) v i I obs (f 1 - 1) sats_seqs)
          = snd (insert_neg_beta_in_sats (Sats [] []) Temporal.Past i I obs (get_anti_sequence Temporal.Past pseq i (f 1 - 1)))"
        using Some p None by (simp add: insert_neg_beta_def Let_def split: prod.split)
      show ?thesis unfolding out_eq D_def using insert_neg_beta_in_sats_out_gc[OF Sobs wfe invlive dpseq exFr imle] by (simp add: S1)
    next
      case (Some sats0)
      have wfsats: "wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v sats0" using ic Some by simp
      have out_eq: "snd (insert_neg_beta Temporal.Past (proj v) v i I obs (f 1 - 1) sats_seqs)
          = snd (insert_neg_beta_in_sats sats0 Temporal.Past i I obs (get_anti_sequence Temporal.Past pseq i (f 1 - 1)))"
        using \<open>sats_seqs (proj v) = Some p\<close> p Some by (simp add: insert_neg_beta_def Let_def split: prod.split)
      show ?thesis unfolding out_eq D_def using insert_neg_beta_in_sats_out_gc[OF Sobs wfsats invlive dpseq exFr imle] by (simp add: S1)
    qed
  qed
  have delta: "NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> (insert (v, i) ooov\<beta>) - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta> = (\<lambda>m. (v, m)) ` D"
    using negbeta_delta_eq[OF pe] by (simp add: D_def)
  show ?thesis using outset delta by (auto simp: image_image)
qed

lemma NEGSINCE_mono_\<beta>:
  assumes "B \<subseteq> B'"
  shows "NEGSINCE I obs attrs \<alpha>f A B \<subseteq> NEGSINCE I obs attrs \<alpha>f A B'"
  using assms by (fastforce simp: NEGSINCE_def)

lemma NEGSINCE_insert_\<alpha>_frontier:
  assumes "\<alpha>f \<le> i"
  shows "NEGSINCE I obs attrs \<alpha>f (insert (v, i) A) B = NEGSINCE I obs attrs \<alpha>f A B"
  using assms by (simp add: NEGSINCE_def) fastforce

lemma NEGSINCE_Binsert_delta_tp:
  assumes "(v', j') \<in> NEGSINCE I obs attrs \<alpha>f A (insert (v, i) B) - NEGSINCE I obs attrs \<alpha>f A B"
  shows "i \<le> j'"
proof -
  from assms have inS: "(v', j') \<in> NEGSINCE I obs attrs \<alpha>f A (insert (v, i) B)"
    and notinS: "(v', j') \<notin> NEGSINCE I obs attrs \<alpha>f A B" by auto
  from inS obtain j where ji: "j \<le> j'" and jB: "(v', j) \<in> insert (v, i) B"
    and chain: "\<forall>k \<in> {j+1..<j'+1}. k < \<alpha>f \<and> (perm_tuple (attrs 2) (attrs 1) v', k) \<notin> A"
    and ir: "tp_qualifies I obs j j'" by (auto simp: NEGSINCE_def)
  have "(v', j) = (v, i)"
  proof (rule ccontr)
    assume "(v', j) \<noteq> (v, i)"
    hence "(v', j) \<in> B" using jB by auto
    hence "(v', j') \<in> NEGSINCE I obs attrs \<alpha>f A B" using ji chain ir by (auto simp: NEGSINCE_def)
    thus False using notinS by simp
  qed
  hence "j = i" by simp
  thus ?thesis using ji by simp
qed

lemma compute_neg_sat_Inr_seqmax:
  \<comment> \<open>the active sat produced by compute_neg_sat over the anti-sequence is MAXIMAL: its seq = get_anti_sequence,
     and get_anti_sequence_Past_maximal says seq+1 is at/above the frontier or is an \<alpha>-point \<Longrightarrow> \<notin> absent_below.\<close>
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
  \<comment> \<open>the parked Seq produced by compute_neg_sat over the anti-sequence is MAXIMAL (and beta_tp \<le> sequence).\<close>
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
  \<comment> \<open>inserting the new (maximal) anti-sequence sat preserves active/parked maximality — mirror of
     insert_beta_in_sats_seqmax@Since.thy:14106 (compute_neg_sat seqmax + shared insert_into_active/parked).\<close>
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
  \<comment> \<open>gc/live-pseq version of insert_neg_beta_in_sats_seqmax: the anchor i is live so get_anti_sequence
     over the live pseq = over the reconstructed full pseq (\<open>get_anti_sequence_live_anchor_eq\<close>), reducing
     to the full-pseq insert_neg_beta_in_sats_seqmax.\<close>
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

lemma insert_neg_beta_seqmax_gc:
  \<comment> \<open>k=2 Val producer (GC): insert_neg_beta preserves sats_maximal under wf_negi_gc.  Mirror of
     insert_neg_beta_seqmax but the cell pseq is LIVE; the new (live, i\<ge>wm_\<beta>\<ge>m) anchor's anti-sequence
     over the live pseq agrees with the full pseq (\<open>insert_neg_beta_in_sats_seqmax_gc\<close>); None case reads
     the empty LIVE set straight off wf_negi_gc.\<close>
  assumes wf: "wf_negi_gc Temporal.Past m wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
    and sm: "sats_maximal proj (absent_below wm_\<alpha> ooov\<alpha>) sats_seqs"
    and wm\<beta>: "wm_\<beta> \<le> i"
    and mle: "m \<le> wm_\<beta>"
  shows "sats_maximal proj (absent_below wm_\<alpha> ooov\<alpha>) (fst (insert_neg_beta Temporal.Past (proj v) v i I obs (wm_\<alpha> - 1) sats_seqs))"
proof -
  have livei: "live_tp m I obs i" using mle wm\<beta> by (simp add: live_tp_ge)
  from wf[unfolded wf_negi_gc_def] have Sobs: "wf_obs_seq obs" by blast
  from wf[unfolded wf_negi_gc_def] have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
          wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i} = {}"
    by meson
  show ?thesis
  proof (cases "sats_seqs (proj v)")
    case None
    obtain s' outp where ibs: "insert_neg_beta_in_sats (Sats [] []) Temporal.Past i I obs (get_anti_sequence Temporal.Past [] i (wm_\<alpha> - 1)) = (s', outp)" by fastforce
    have res: "fst (insert_neg_beta Temporal.Past (proj v) v i I obs (wm_\<alpha> - 1) sats_seqs) = sats_seqs(proj v \<mapsto> (Map.empty(v \<mapsto> s'), []))"
      using None ibs by (simp add: insert_neg_beta_def Let_def case_prod_beta)
    have pinv: "set ([]::nat list) = {j. (proj v, j) \<in> ooov\<alpha> \<and> live_tp m I obs j}" using None PKin[rule_format, of "proj v" v] by simp
    have base: "(\<forall>s\<in>set (active (fst (insert_neg_beta_in_sats (Sats [] []) Temporal.Past i I obs (get_anti_sequence Temporal.Past [] i (wm_\<alpha> - 1))))). (proj v, seq s + 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>) \<and> (\<forall>s\<in>set (parked (fst (insert_neg_beta_in_sats (Sats [] []) Temporal.Past i I obs (get_anti_sequence Temporal.Past [] i (wm_\<alpha> - 1))))). beta_tp s \<le> sequence s \<and> (proj v, sequence s + 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>)"
      by (rule insert_neg_beta_in_sats_seqmax_gc[where proj=proj and v=v and ooov\<alpha>=ooov\<alpha> and m=m and sats="Sats [] []", OF pinv _ _ Sobs livei]; simp)
    hence s'max: "(\<forall>s\<in>set (active s'). (proj v, seq s + 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>) \<and> (\<forall>s\<in>set (parked s'). beta_tp s \<le> sequence s \<and> (proj v, sequence s + 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>)" using ibs by simp
    show ?thesis unfolding res sats_maximal_def
    proof (intro allI impI)
      fix \<alpha>k inn pq \<beta>k sts
      assume a: "(sats_seqs(proj v \<mapsto> (Map.empty(v \<mapsto> s'), []))) \<alpha>k = Some (inn, pq)" and b: "inn \<beta>k = Some sts"
      show "active_seq_maximal proj (absent_below wm_\<alpha> ooov\<alpha>) \<beta>k sts \<and> parked_seq_maximal proj (absent_below wm_\<alpha> ooov\<alpha>) \<beta>k sts"
      proof (cases "\<alpha>k = proj v")
        case True
        hence "inn = Map.empty(v \<mapsto> s')" using a by simp
        hence "\<beta>k = v \<and> sts = s'" using b by (auto split: if_splits)
        thus ?thesis using s'max by (auto simp: active_seq_maximal_def parked_seq_maximal_def)
      next
        case False
        hence "sats_seqs \<alpha>k = Some (inn, pq)" using a by simp
        thus ?thesis using sm b by (auto simp: sats_maximal_def)
      qed
    qed
  next
    case (Some ip)
    obtain inner0 pseq0 where ip: "ip = (inner0, pseq0)" by (cases ip)
    have spv: "sats_seqs (proj v) = Some (inner0, pseq0)" using Some ip by simp
    define s0 where "s0 = (case inner0 v of None \<Rightarrow> Sats [] [] | Some s \<Rightarrow> s)"
    obtain s' outp where ibs: "insert_neg_beta_in_sats s0 Temporal.Past i I obs (get_anti_sequence Temporal.Past pseq0 i (wm_\<alpha> - 1)) = (s', outp)" by fastforce
    have res: "fst (insert_neg_beta Temporal.Past (proj v) v i I obs (wm_\<alpha> - 1) sats_seqs) = sats_seqs(proj v \<mapsto> (inner0(v \<mapsto> s'), pseq0))"
      using spv ibs by (simp add: insert_neg_beta_def Let_def case_prod_beta s0_def)
    have invlive: "set pseq0 = {j. (proj v, j) \<in> ooov\<alpha> \<and> live_tp m I obs j}" using PKin[rule_format, of "proj v" v] spv by simp
    have inmax: "active_seq_maximal proj (absent_below wm_\<alpha> ooov\<alpha>) v s0 \<and> parked_seq_maximal proj (absent_below wm_\<alpha> ooov\<alpha>) v s0"
    proof (cases "inner0 v")
      case None thus ?thesis by (simp add: s0_def active_seq_maximal_def parked_seq_maximal_def)
    next
      case (Some s) thus ?thesis using sm spv by (auto simp: s0_def sats_maximal_def)
    qed
    have amax: "\<forall>s\<in>set (active s0). (proj v, seq s + 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>" using inmax by (simp add: active_seq_maximal_def)
    have pmax: "\<forall>s\<in>set (parked s0). beta_tp s \<le> sequence s \<and> (proj v, sequence s + 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>" using inmax by (simp add: parked_seq_maximal_def)
    have base: "(\<forall>s\<in>set (active (fst (insert_neg_beta_in_sats s0 Temporal.Past i I obs (get_anti_sequence Temporal.Past pseq0 i (wm_\<alpha> - 1))))). (proj v, seq s + 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>) \<and> (\<forall>s\<in>set (parked (fst (insert_neg_beta_in_sats s0 Temporal.Past i I obs (get_anti_sequence Temporal.Past pseq0 i (wm_\<alpha> - 1))))). beta_tp s \<le> sequence s \<and> (proj v, sequence s + 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>)"
      by (rule insert_neg_beta_in_sats_seqmax_gc[where proj=proj and v=v and ooov\<alpha>=ooov\<alpha> and m=m and sats=s0, OF invlive amax pmax Sobs livei])
    hence s'max: "(\<forall>s\<in>set (active s'). (proj v, seq s + 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>) \<and> (\<forall>s\<in>set (parked s'). beta_tp s \<le> sequence s \<and> (proj v, sequence s + 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>)" using ibs by simp
    show ?thesis unfolding res sats_maximal_def
    proof (intro allI impI)
      fix \<alpha>k inn pq \<beta>k sts
      assume a: "(sats_seqs(proj v \<mapsto> (inner0(v \<mapsto> s'), pseq0))) \<alpha>k = Some (inn, pq)" and b: "inn \<beta>k = Some sts"
      show "active_seq_maximal proj (absent_below wm_\<alpha> ooov\<alpha>) \<beta>k sts \<and> parked_seq_maximal proj (absent_below wm_\<alpha> ooov\<alpha>) \<beta>k sts"
      proof (cases "\<alpha>k = proj v")
        case True
        hence ieq: "inn = inner0(v \<mapsto> s')" using a by simp
        show ?thesis
        proof (cases "\<beta>k = v")
          case True thus ?thesis using ieq b s'max by (auto simp: active_seq_maximal_def parked_seq_maximal_def)
        next
          case False
          hence "inner0 \<beta>k = Some sts" using ieq b by simp
          thus ?thesis using sm spv by (auto simp: sats_maximal_def)
        qed
      next
        case False
        hence "sats_seqs \<alpha>k = Some (inn, pq)" using a by simp
        thus ?thesis using sm b by (auto simp: sats_maximal_def)
      qed
    qed
  qed
qed

lemma insert_neg_alpha_seqmax:
  \<comment> \<open>k=1 Val producer: insert_neg_alpha only adds tp to the \<alpha>-key's pseq (inner sats unchanged) \<Longrightarrow> sats_maximal preserved.\<close>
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

lemma neg_since_op_step_Val_max_gc:
  assumes wf:  "wf_negi_gc Temporal.Past m wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
      and sm:  "sats_maximal proj (absent_below wm_\<alpha> ooov\<alpha>) sats_seqs"
      and wm:  "if k = 1 then wm_\<alpha> \<le> i else wm_\<beta> \<le> i"
      and mlea: "m \<le> wm_\<alpha>"
      and mleb: "m \<le> wm_\<beta>"
      and exFr: "0 < m \<Longrightarrow> snd (approximate_ts m obs) = enat (fst (approximate_ts m obs))"
      and len: "length v = length (attrs k)"
      and st:  "step (neg_since_op f proj I obs attrs back_index sats_seqs) (input.Val k i v) = (out, M)"
  shows "\<exists>back_index' sats_seqs'. M = neg_since_op f proj I obs attrs back_index' sats_seqs' \<and>
     wf_negi_gc Temporal.Past m wm_\<alpha> wm_\<beta> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
       (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<alpha> \<beta> f proj I obs attrs back_index' sats_seqs' \<and>
     sats_maximal proj (absent_below wm_\<alpha> ooov\<alpha>) sats_seqs' \<and>
     set out = (\<lambda>(v, i). output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) ` (if k = 1 then NEGSINCE I obs attrs wm_\<alpha> (insert (v, i) ooov\<alpha>) ooov\<beta> - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta> else NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> (insert (v, i) ooov\<beta>) - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)"
proof (cases "k = 1")
  case True
  have Meq: "M = neg_since_op f proj I obs attrs (back_index_add_\<alpha> v back_index) (insert_neg_alpha v i obs I (back_index_add_\<alpha> v back_index) sats_seqs)"
    and outeq: "out = []" using st True by (simp_all add: Let_def)
  have wm1: "wm_\<alpha> \<le> i" using wm True by simp
  have wf': "wf_negi_gc Temporal.Past m wm_\<alpha> wm_\<beta> (insert (v, i) ooov\<alpha>) ooov\<beta> \<alpha> \<beta> f proj I obs attrs (back_index_add_\<alpha> v back_index) (insert_neg_alpha v i obs I (back_index_add_\<alpha> v back_index) sats_seqs)"
    by (rule wf_negi_gc_insert_neg_alpha[OF wf wm1 mlea])
  have max': "sats_maximal proj (absent_below wm_\<alpha> ooov\<alpha>) (insert_neg_alpha v i obs I (back_index_add_\<alpha> v back_index) sats_seqs)"
    by (rule insert_neg_alpha_seqmax[OF sm])
  have del: "NEGSINCE I obs attrs wm_\<alpha> (insert (v, i) ooov\<alpha>) ooov\<beta> - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta> = {}"
    using NEGSINCE_insert_\<alpha>_subset by blast
  show ?thesis using Meq wf' max' outeq del True
    by (auto intro!: exI[where x="back_index_add_\<alpha> v back_index"] exI[where x="insert_neg_alpha v i obs I (back_index_add_\<alpha> v back_index) sats_seqs"])
next
  case False
  hence k2: "k = 2" by (rule not1_2_eq_2)
  obtain ss' outp where ib: "insert_neg_beta Temporal.Past (proj v) v i I obs (f 1 - 1) sats_seqs = (ss', outp)"
    by (cases "insert_neg_beta Temporal.Past (proj v) v i I obs (f 1 - 1) sats_seqs") auto
  have S1: "f 1 = wm_\<alpha>" using wf[unfolded wf_negi_gc_def] by blast
  have Meq: "M = neg_since_op f proj I obs attrs (back_index_add_\<beta> (proj v) v back_index) ss'"
    and outeq: "out = map (\<lambda>m. output.Val m (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) outp"
    using st False k2 ib by (simp_all add: Let_def case_prod_beta)
  have wm2: "wm_\<beta> \<le> i" using wm False by simp
  have e: "ss' = fst (insert_neg_beta Temporal.Past (proj v) v i I obs (f 1 - 1) sats_seqs)" using ib by simp
  have e2: "ss' = fst (insert_neg_beta Temporal.Past (proj v) v i I obs (wm_\<alpha> - 1) sats_seqs)" using e S1 by simp
  have op: "outp = snd (insert_neg_beta Temporal.Past (proj v) v i I obs (f 1 - 1) sats_seqs)" using ib by simp
  have wf': "wf_negi_gc Temporal.Past m wm_\<alpha> wm_\<beta> ooov\<alpha> (insert (v, i) ooov\<beta>) \<alpha> \<beta> f proj I obs attrs (back_index_add_\<beta> (proj v) v back_index) ss'"
    unfolding e by (rule wf_negi_gc_insert_neg_beta[OF wf wm2 mleb])
  have max': "sats_maximal proj (absent_below wm_\<alpha> ooov\<alpha>) ss'"
    unfolding e2 by (rule insert_neg_beta_seqmax_gc[OF wf sm wm2 mleb])
  have outeq': "set out = (\<lambda>(w, m). output.Val m (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)) ` (NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> (insert (v, i) ooov\<beta>) - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)"
    unfolding outeq op by (rule insert_neg_beta_out_gc[OF wf wm2 mleb exFr])
  show ?thesis using Meq wf' max' outeq' False
    by (auto intro!: exI[where x="back_index_add_\<beta> (proj v) v back_index"] exI[where x=ss'] simp: case_prod_beta cong: image_cong)
qed

lemma NEGSINCE_obs_mono:
  \<comment> \<open>NEGSINCE is monotone under obs-refinement (TS step): obs only enters via tp_qualifies, which grows
     (approximation_obs_mono).  Dual of SINCE_obs_mono@Since.thy:13582; used for BsubA in the capstone TS case.\<close>
  assumes wfobs:  "wf_obs_seq obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
  shows "NEGSINCE I obs attrs \<alpha>f A B \<subseteq> NEGSINCE I (insert_into_obsseq tp ts obs) attrs \<alpha>f A B"
proof
  fix x assume "x \<in> NEGSINCE I obs attrs \<alpha>f A B"
  then obtain v i j where x: "x = (v, i)" and j: "j \<le> i" "(v, j) \<in> B"
      "\<forall>k\<in>{j+1..<i+1}. k < \<alpha>f \<and> (perm_tuple (attrs 2) (attrs 1) v, k) \<notin> A"
      "tp_qualifies I obs j i"
    by (auto simp: NEGSINCE_def)
  have "tp_qualifies I (insert_into_obsseq tp ts obs) j i"
    using j(4) by (rule approximation_obs_mono[OF wfobs notlit tslo tshi])
  thus "x \<in> NEGSINCE I (insert_into_obsseq tp ts obs) attrs \<alpha>f A B"
    using x j by (auto simp: NEGSINCE_def)
qed

lemma negsince_TS_delta_tp_lb:
  \<comment> \<open>a new NEGSINCE verdict produced by a TS step has tp \<ge> W (the watermark): below W obs is fully determined,
     so tp_qualifies is unchanged \<Longrightarrow> the verdict would already hold \<Longrightarrow> contradiction.  Mirror of since_TS_delta_tp_lb@Since.thy:14008.\<close>
  assumes wf: "wf_obs_seq obs"
    and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
    and tslo: "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
    and tshi: "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
    and compl:  "\<forall>p < W. \<exists>t. find (inside_tp p) obs = Some (Literal p t)"
    and compl': "\<forall>p < W. \<exists>t. find (inside_tp p) (insert_into_obsseq tp ts obs) = Some (Literal p t)"
    and mem: "(v, i) \<in> NEGSINCE I (insert_into_obsseq tp ts obs) attrs \<alpha>f A B - NEGSINCE I obs attrs \<alpha>f A B"
  shows "W \<le> i"
proof (rule ccontr)
  assume "\<not> W \<le> i"
  hence iW: "i < W" by simp
  let ?obs' = "insert_into_obsseq tp ts obs"
  from mem have inS': "(v, i) \<in> NEGSINCE I ?obs' attrs \<alpha>f A B" and notinS: "(v, i) \<notin> NEGSINCE I obs attrs \<alpha>f A B" by auto
  from inS' have "\<exists>j\<le>i. (v,j)\<in>B \<and> (\<forall>k\<in>{j+1..<i+1}. k<\<alpha>f \<and> (perm_tuple (attrs 2) (attrs 1) v, k)\<notin>A) \<and> tp_qualifies I ?obs' j i"
    by (simp add: NEGSINCE_def)
  then obtain j where ji: "j\<le>i" and jB: "(v,j)\<in>B"
    and chain: "\<forall>k\<in>{j+1..<i+1}. k<\<alpha>f \<and> (perm_tuple (attrs 2) (attrs 1) v, k)\<notin>A"
    and ir': "tp_qualifies I ?obs' j i" by blast
  have jW: "j < W" using ji iW by simp
  from compl iW obtain ts_i where lit_i: "find (inside_tp i) obs = Some (Literal i ts_i)" by blast
  from compl jW obtain ts_j where lit_j: "find (inside_tp j) obs = Some (Literal j ts_j)" by blast
  have ai: "approximate_ts i obs = to_ts_range (Literal i ts_i)" unfolding approximate_ts_def lit_i by simp
  have exact_i: "snd (approximate_ts i obs) = enat (fst (approximate_ts i obs))" using ai by simp
  have aj: "approximate_ts j obs = to_ts_range (Literal j ts_j)" unfolding approximate_ts_def lit_j by simp
  have exact_j: "snd (approximate_ts j obs) = enat (fst (approximate_ts j obs))" using aj by simp
  have noflip: "tp_qualifies I ?obs' j i = tp_qualifies I obs j i"
    by (rule tp_qualifies_insert_det[OF wf notlit tslo tshi exact_j exact_i])
  have ir: "tp_qualifies I obs j i" using ir' noflip by simp
  have "(v, i) \<in> NEGSINCE I obs attrs \<alpha>f A B" using ji jB chain ir by (auto simp: NEGSINCE_def)
  thus False using notinS by simp
qed

lemma clean_up_inner_mapping_lookup_some:
  \<comment> \<open>strengthening of clean_up_inner_mapping_dom: a surviving \<beta>-key traces to the original sat AND
     exposes the per-sat clean_up_sats relation (for the subset/maximality carry).\<close>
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
  \<comment> \<open>clean_up_temporal preserves sats_maximal: each cleaned active/parked list is a SUBSET of the original
     (clean_up_sats_subset), so maximality (a \<forall> over those lists) carries.  Slot ooov\<alpha> unchanged by clean.\<close>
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

lemma neg_since_op_step_Adv_max_gc:
  \<comment> \<open>Adv k=1 step for wf_negi_gc WITH sats_maximal: re-derives the clean(extend) state ss'' explicitly
     (Adv_gc_wf body) + the output (Adv_gc) + max (negsats_maximal_neg_compute_results_adv_gc then
     clean_up_temporal_preserves_sats_maximal).  Slot grows to absent_below i.\<close>
  assumes wf: "wf_negi_gc Temporal.Past (min wm_\<alpha> wm_\<beta> - 1) wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
      and seqmax: "\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow> active_seq_maximal proj (absent_below wm_\<alpha> ooov\<alpha>) \<beta>_key sats"
      and pseqmax: "\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow> parked_seq_maximal proj (absent_below wm_\<alpha> ooov\<alpha>) \<beta>_key sats"
      and le: "wm_\<alpha> \<le> i"
      and exFr: "0 < min wm_\<alpha> wm_\<beta> - 1 \<Longrightarrow> snd (approximate_ts (min wm_\<alpha> wm_\<beta> - 1) obs) = enat (fst (approximate_ts (min wm_\<alpha> wm_\<beta> - 1) obs))"
      and st: "step (neg_since_op f proj I obs attrs back_index sats_seqs) (input.Adv 1 i) = (out, M)"
  shows "\<exists>back_index' sats_seqs' vout. M = neg_since_op (f(1 := i)) proj I obs attrs back_index' sats_seqs' \<and>
     wf_negi_gc Temporal.Past (min i wm_\<beta> - 1) i wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> (f(1 := i)) proj I obs attrs back_index' sats_seqs' \<and>
     sats_maximal proj (absent_below i ooov\<alpha>) sats_seqs' \<and>
     out = vout @ (if min (f 1) (f 2) < min i wm_\<beta> then [output.Adv (min i wm_\<beta>)] else []) \<and>
     set vout = (\<lambda>(v, mm). output.Val mm (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) ` (NEGSINCE I obs attrs i ooov\<alpha> ooov\<beta> - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>) \<and>
     (\<forall>x\<in>set vout. \<exists>e w. x = output.Val e w)"
proof -
  have S1: "f 1 = wm_\<alpha>" and S2: "f 2 = wm_\<beta>" using wf[unfolded wf_negi_gc_def] by blast+
  obtain ss0 outp where it1: "neg_compute_results Temporal.Past i obs I (i - 1) back_index sats_seqs = (ss0, outp)" by (cases "neg_compute_results Temporal.Past i obs I (i - 1) back_index sats_seqs") auto
  obtain bi'' ss'' where it2: "clean_up_temporal Temporal.Past (min i (f 2) - 1) I obs back_index ss0 = (bi'', ss'')"
    by (cases "clean_up_temporal Temporal.Past (min i (f 2) - 1) I obs back_index ss0") auto
  define outp' where "outp' = List.maps (\<lambda>(v, is). map (\<lambda>ii. output.Val ii (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) outp"
  have stval: "step (neg_since_op f proj I obs attrs back_index sats_seqs) (input.Adv 1 i)
      = (if min (f 1) (f 2) < min i (f 2) then outp' @ [output.Adv (min i (f 2))] else outp', neg_since_op (f(1 := i)) proj I obs attrs bi'' ss'')"
    using it1 it2 by (simp add: Let_def case_prod_beta outp'_def)
  have Meq: "M = neg_since_op (f(1 := i)) proj I obs attrs bi'' ss''" using st stval by simp
  have outeq: "out = (if min (f 1) (f 2) < min i (f 2) then outp' @ [output.Adv (min i (f 2))] else outp')" using st stval by simp
  have op: "outp = snd (neg_compute_results Temporal.Past i obs I (i - 1) back_index sats_seqs)" using it1 by simp
  have mle: "min wm_\<alpha> wm_\<beta> - 1 \<le> wm_\<alpha>" using min.cobounded1[of wm_\<alpha> wm_\<beta>] by linarith
  have wfE: "wf_negi_gc Temporal.Past (min wm_\<alpha> wm_\<beta> - 1) i wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> (f(1 := i)) proj I obs attrs back_index ss0"
    using wf_negi_gc_neg_compute_results_adv[OF wf seqmax pseqmax le] it1 by simp
  have leC: "min wm_\<alpha> wm_\<beta> - 1 \<le> min i (f 2) - 1" unfolding S2 by (rule diff_le_mono[OF min.mono[OF le order_refl]])
  have wfC: "wf_negi_gc Temporal.Past (min i (f 2) - 1) i wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> (f(1 := i)) proj I obs attrs bi'' ss''"
    by (rule clean_up_temporal_preserves_wf_negi_gc[OF wfE it2[symmetric] leC])
  have sm0: "sats_maximal proj (absent_below i ooov\<alpha>) ss0" using negsats_maximal_neg_compute_results_adv_gc[OF wf le] it1 by simp
  have sm'': "sats_maximal proj (absent_below i ooov\<alpha>) ss''" by (rule clean_up_temporal_preserves_sats_maximal[OF it2 sm0])
  have base: "(\<lambda>(w, mm). output.Val mm w) ` {(w, mm). \<exists>is. (w, is) \<in> set outp \<and> mm \<in> set is}
            = (\<lambda>(w, mm). output.Val mm w) ` (NEGSINCE I obs attrs i ooov\<alpha> ooov\<beta> - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)"
    using neg_compute_results_out_adv_gc[OF wf le mle seqmax pseqmax exFr] unfolding op[symmetric] maps_Val_set[of "\<lambda>x. x"] .
  have PD: "{(w, mm). \<exists>is. (w, is) \<in> set outp \<and> mm \<in> set is} = (NEGSINCE I obs attrs i ooov\<alpha> ooov\<beta> - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)" using base by (simp add: Val_image_eq_iff)
  have setoutp': "set outp' = (\<lambda>(v, mm). output.Val mm (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) ` (NEGSINCE I obs attrs i ooov\<alpha> ooov\<beta> - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)"
    unfolding outp'_def maps_Val_set PD ..
  have outset: "set out = (if min (f 1) (f 2) < min i wm_\<beta> then {output.Adv (min i wm_\<beta>)} else {}) \<union> (\<lambda>(v, mm). output.Val mm (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) ` (NEGSINCE I obs attrs i ooov\<alpha> ooov\<beta> - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)"
    unfolding outeq using setoutp' S2 by auto
  have listout: "out = outp' @ (if min (f 1) (f 2) < min i wm_\<beta> then [output.Adv (min i wm_\<beta>)] else [])" using outeq S2 by simp
  have allval: "\<forall>x\<in>set outp'. \<exists>e w. x = output.Val e w" by (auto simp: outp'_def)
  show ?thesis using Meq wfC[unfolded S2] sm'' listout setoutp' allval by blast
qed

lemma neg_since_op_step_Adv_max_unified_gc:
  \<comment> \<open>Unified Adv step (both k) for wf_negi_gc WITH sats_maximal AND exact output — combines
     neg_since_op_step_Adv_max_gc (k=1, extend+clean, NEGSINCE delta) and the k=2 clean-only re-derivation
     (exact watermark output, Val-empty since the NEGSINCE delta is wm_\<alpha>-self = {}).  Output/wm/slot in the
     uniform if-k=1/k=2 form, matching the positive since_op_step_Adv shape for the capstone Adv mirror.\<close>
  assumes wf: "wf_negi_gc Temporal.Past (min wm_\<alpha> wm_\<beta> - 1) wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
      and sm: "sats_maximal proj (absent_below wm_\<alpha> ooov\<alpha>) sats_seqs"
      and wm_gt: "if k = 1 then wm_\<alpha> < i else wm_\<beta> < i"
      and exFr: "0 < min wm_\<alpha> wm_\<beta> - 1 \<Longrightarrow> snd (approximate_ts (min wm_\<alpha> wm_\<beta> - 1) obs) = enat (fst (approximate_ts (min wm_\<alpha> wm_\<beta> - 1) obs))"
      and st: "step (neg_since_op f proj I obs attrs back_index sats_seqs) (input.Adv k i) = (out, M)"
  shows "\<exists>back_index' sats_seqs' vout. M = neg_since_op (f(k := i)) proj I obs attrs back_index' sats_seqs' \<and>
     wf_negi_gc Temporal.Past (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>) - 1) (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>) ooov\<alpha> ooov\<beta> \<alpha> \<beta> (f(k := i)) proj I obs attrs back_index' sats_seqs' \<and>
     sats_maximal proj (absent_below (if k = 1 then i else wm_\<alpha>) ooov\<alpha>) sats_seqs' \<and>
     out = vout @ (if min wm_\<alpha> wm_\<beta> < min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>) then [output.Adv (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>))] else []) \<and>
     set vout = (\<lambda>(v, mm). output.Val mm (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) ` (NEGSINCE I obs attrs (if k = 1 then i else wm_\<alpha>) ooov\<alpha> ooov\<beta> - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>) \<and>
     (\<forall>x\<in>set vout. \<exists>e w. x = output.Val e w)"
proof (cases "k = 1")
  case True
  have S1: "f 1 = wm_\<alpha>" and S2: "f 2 = wm_\<beta>" using wf[unfolded wf_negi_gc_def] by blast+
  have le: "wm_\<alpha> \<le> i" using wm_gt True by simp
  have seqmax: "\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow> active_seq_maximal proj (absent_below wm_\<alpha> ooov\<alpha>) \<beta>_key sats" using sm by (auto simp: sats_maximal_def)
  have pseqmax: "\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow> parked_seq_maximal proj (absent_below wm_\<alpha> ooov\<alpha>) \<beta>_key sats" using sm by (auto simp: sats_maximal_def)
  have sta: "step (neg_since_op f proj I obs attrs back_index sats_seqs) (input.Adv 1 i) = (out, M)" using st True by simp
  from neg_since_op_step_Adv_max_gc[OF wf seqmax pseqmax le exFr sta] obtain bi' ss' vout where
      Ma: "M = neg_since_op (f(1 := i)) proj I obs attrs bi' ss'"
    and wfa: "wf_negi_gc Temporal.Past (min i wm_\<beta> - 1) i wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> (f(1 := i)) proj I obs attrs bi' ss'"
    and maxa: "sats_maximal proj (absent_below i ooov\<alpha>) ss'"
    and outa: "out = vout @ (if min (f 1) (f 2) < min i wm_\<beta> then [output.Adv (min i wm_\<beta>)] else [])"
    and setvout: "set vout = (\<lambda>(v, mm). output.Val mm (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) ` (NEGSINCE I obs attrs i ooov\<alpha> ooov\<beta> - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)"
    and allvout: "\<forall>x\<in>set vout. \<exists>e w. x = output.Val e w" by blast
  show ?thesis
  proof (intro exI[where x=bi'] exI[where x=ss'] exI[where x=vout] conjI)
    show "M = neg_since_op (f(k := i)) proj I obs attrs bi' ss'" using Ma True by simp
    show "wf_negi_gc Temporal.Past (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>) - 1) (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>) ooov\<alpha> ooov\<beta> \<alpha> \<beta> (f(k := i)) proj I obs attrs bi' ss'" using wfa True by simp
    show "sats_maximal proj (absent_below (if k = 1 then i else wm_\<alpha>) ooov\<alpha>) ss'" using maxa True by simp
    show "out = vout @ (if min wm_\<alpha> wm_\<beta> < min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>) then [output.Adv (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>))] else [])" using outa True S1 S2 by simp
    show "set vout = (\<lambda>(v, mm). output.Val mm (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) ` (NEGSINCE I obs attrs (if k = 1 then i else wm_\<alpha>) ooov\<alpha> ooov\<beta> - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)" using setvout True by simp
    show "\<forall>x\<in>set vout. \<exists>e w. x = output.Val e w" by (rule allvout)
  qed
next
  case False
  hence k2: "k = 2" by (rule not1_2_eq_2)
  have S1: "f 1 = wm_\<alpha>" and S2: "f 2 = wm_\<beta>" using wf[unfolded wf_negi_gc_def] by blast+
  have ne21: "(2::2) \<noteq> 1" using enum_distinct[where 'a=2] unfolding enum_2' by simp
  have le2: "wm_\<beta> \<le> i" using wm_gt False by simp
  obtain bi'' ss'' where it2: "clean_up_temporal Temporal.Past (min wm_\<alpha> i - 1) I obs back_index sats_seqs = (bi'', ss'')"
    by (cases "clean_up_temporal Temporal.Past (min wm_\<alpha> i - 1) I obs back_index sats_seqs") auto
  have Meq: "M = neg_since_op (f(k := i)) proj I obs attrs bi'' ss''"
  proof -
    have "snd (step (neg_since_op f proj I obs attrs back_index sats_seqs) (input.Adv k i)) = neg_since_op (f(k := i)) proj I obs attrs bi'' ss''"
      using it2 k2 ne21 S1 by (simp add: Let_def case_prod_beta)
    thus ?thesis using st by simp
  qed
  have outlist: "out = (if min (f 1) (f 2) < min wm_\<alpha> i then [output.Adv (min wm_\<alpha> i)] else [])"
  proof (cases "min (f 1) (f 2) < min wm_\<alpha> i")
    case True
    have "out = [output.Adv (min wm_\<alpha> i)]" using st it2 k2 ne21 S1 True by auto
    thus ?thesis using True by simp
  next
    case False
    have "out = []" using st it2 k2 ne21 S1 False by auto
    thus ?thesis using False by simp
  qed
  have leC: "min wm_\<alpha> wm_\<beta> - 1 \<le> min wm_\<alpha> i - 1" by (rule diff_le_mono[OF min.mono[OF order_refl le2]])
  have wfC: "wf_negi_gc Temporal.Past (min wm_\<alpha> i - 1) wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs bi'' ss''"
    by (rule clean_up_temporal_preserves_wf_negi_gc[OF wf it2[symmetric] leC])
  have wfR: "wf_negi_gc Temporal.Past (min wm_\<alpha> i - 1) wm_\<alpha> i ooov\<alpha> ooov\<beta> \<alpha> \<beta> (f(k := i)) proj I obs attrs bi'' ss''"
    using wfC k2 ne21 S1 unfolding wf_negi_gc_def by auto
  have sm'': "sats_maximal proj (absent_below wm_\<alpha> ooov\<alpha>) ss''" by (rule clean_up_temporal_preserves_sats_maximal[OF it2 sm])
  show ?thesis
  proof (intro exI[where x=bi''] exI[where x=ss''] exI[where x="[]"] conjI)
    show "M = neg_since_op (f(k := i)) proj I obs attrs bi'' ss''" by (rule Meq)
    show "wf_negi_gc Temporal.Past (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>) - 1) (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>) ooov\<alpha> ooov\<beta> \<alpha> \<beta> (f(k := i)) proj I obs attrs bi'' ss''"
      using wfR k2 by simp
    show "sats_maximal proj (absent_below (if k = 1 then i else wm_\<alpha>) ooov\<alpha>) ss''" using sm'' k2 by simp
    show "out = [] @ (if min wm_\<alpha> wm_\<beta> < min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>) then [output.Adv (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>))] else [])" using outlist k2 S1 S2 by auto
    show "set [] = (\<lambda>(v, mm). output.Val mm (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) ` (NEGSINCE I obs attrs (if k = 1 then i else wm_\<alpha>) ooov\<alpha> ooov\<beta> - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)" using k2 by simp
    show "\<forall>x\<in>set ([]::_ list). \<exists>e w. x = output.Val e w" by simp
  qed
qed

lemma NEGSINCE_mono_\<alpha>f:
  \<comment> \<open>NEGSINCE is MONOTONE in the \<alpha>-frontier \<alpha>f: advancing the frontier WEAKENS the chain condition
     k < \<alpha>f, so more absence-chains qualify.  Used for the B\<subseteq>A telescoping half of the capstone Adv case
     (NEGSINCE at wm_\<alpha> \<subseteq> NEGSINCE at the advanced i).\<close>
  assumes "\<alpha>f \<le> \<alpha>f'"
  shows "NEGSINCE I obs attrs \<alpha>f A B \<subseteq> NEGSINCE I obs attrs \<alpha>f' A B"
  using assms by (fastforce simp: NEGSINCE_def)

lemma NEGSINCE_frontier_delta_lb:
  \<comment> \<open>a verdict newly produced by ADVANCING the frontier (\<alpha>f \<rightarrow> \<alpha>f') has output index \<le> \<alpha>f: had
     j' < \<alpha>f, the whole chain would be < \<alpha>f already, so it was a verdict at the OLD frontier too.  Used for
     valid_outputs of the capstone Adv NEGSINCE delta.\<close>
  assumes "(v, j') \<in> NEGSINCE I obs attrs \<alpha>f' A B - NEGSINCE I obs attrs \<alpha>f A B"
  shows "\<alpha>f \<le> j'"
proof (rule ccontr)
  assume "\<not> \<alpha>f \<le> j'"
  hence lt: "j' < \<alpha>f" by simp
  from assms have inS': "(v, j') \<in> NEGSINCE I obs attrs \<alpha>f' A B"
    and notinS: "(v, j') \<notin> NEGSINCE I obs attrs \<alpha>f A B" by auto
  from inS' obtain j where "j \<le> j'" "(v, j) \<in> B"
    "\<forall>k\<in>{j+1..<j'+1}. k < \<alpha>f' \<and> (perm_tuple (attrs 2) (attrs 1) v, k) \<notin> A"
    "tp_qualifies I obs j j'" by (auto simp: NEGSINCE_def)
  hence "(v, j') \<in> NEGSINCE I obs attrs \<alpha>f A B" using lt by (fastforce simp: NEGSINCE_def)
  thus False using notinS by simp
qed

lemma compl_imp_exact:
  \<comment> \<open>from the Literal-completeness premise (compl) of the capstone: every tp below the certain-frontier
     is a Literal in obs, so approximate_ts there is EXACT (snd = enat fst).  Supplies exJ (j<m) and exFr
     (0<m \<Longrightarrow> m, since m=min wm-1 < min wm) to the gc step lemmas.\<close>
  assumes compl: "\<forall>p < L. \<exists>t. find (inside_tp p) obs = Some (Literal p t)"
      and jL: "j < L"
  shows "snd (approximate_ts j obs) = enat (fst (approximate_ts j obs))"
proof -
  from compl jL obtain t where lit: "find (inside_tp j) obs = Some (Literal j t)" by blast
  have "approximate_ts j obs = to_ts_range (Literal j t)" unfolding approximate_ts_def lit by simp
  thus ?thesis by simp
qed

lemma neg_since_op_steps_gc:
  \<comment> \<open>GC/relativised capstone: dual of \<open>neg_since_op_steps\<close> stated with \<open>wf_negi_gc\<close> (GC frontier
     m = min watermarks), which SURVIVES the Adv clean_up_temporal (full wf_negi cannot, cf. Since FINDING).
     Case 3 (Adv) = EXTEND (\<open>wf_negi_gc_neg_compute_results_adv\<close>) then clean (\<open>clean_up_temporal_preserves_wf_negi_gc\<close>).\<close>
  "wf_negi_gc Temporal.Past (min wm_\<alpha> wm_\<beta> - 1) wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs \<and> sats_maximal proj (absent_below wm_\<alpha> ooov\<alpha>) sats_seqs \<Longrightarrow>
   valid_inputs f attrs is \<Longrightarrow> valid_ts f obs is \<Longrightarrow>
   steps (neg_since_op f proj I obs attrs back_index sats_seqs) is = (out, M) \<Longrightarrow>
   (\<forall>p < min wm_\<alpha> wm_\<beta>. \<exists>t. find (inside_tp p) obs = Some (Literal p t)) \<Longrightarrow>
   (\<forall>(v, j)\<in>ooov\<beta>. length v = length (attrs 2)) \<Longrightarrow>
   valid_outputs (min wm_\<alpha> wm_\<beta>) (length (sane_union (attrs 1) (attrs 2))) out \<and>
   (\<exists>f' back_index' sats_seqs' obs'. M = neg_since_op f' proj I obs' attrs back_index' sats_seqs' \<and>
     wf_negi_gc Temporal.Past
       (min (Max (insert wm_\<alpha> {i. input.Adv 1 i \<in> set is})) (Max (insert wm_\<beta> {i. input.Adv 2 i \<in> set is})) - 1)
       (Max (insert wm_\<alpha> {i. input.Adv 1 i \<in> set is}))
       (Max (insert wm_\<beta> {i. input.Adv 2 i \<in> set is}))
       (ooov\<alpha> \<union> {(v, i). input.Val 1 i v \<in> set is})
       (ooov\<beta> \<union> {(v, i). input.Val 2 i v \<in> set is}) \<alpha> \<beta> f' proj I obs' attrs back_index' sats_seqs' \<and>
     {(v, i). output.Val i v \<in> set out} =
       (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) `
       (NEGSINCE I obs' attrs (Max (insert wm_\<alpha> {i. input.Adv 1 i \<in> set is}))
            (ooov\<alpha> \<union> {(v,i). input.Val 1 i v \<in> set is}) (ooov\<beta> \<union> {(v,i). input.Val 2 i v \<in> set is}) -
        NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>) \<and>
     NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>
       \<subseteq> NEGSINCE I obs' attrs (Max (insert wm_\<alpha> {i. input.Adv 1 i \<in> set is}))
            (ooov\<alpha> \<union> {(v, i). input.Val 1 i v \<in> set is}) (ooov\<beta> \<union> {(v, i). input.Val 2 i v \<in> set is}) \<and>
     obs' = obs_after obs is \<and>
     sats_maximal proj (absent_below (Max (insert wm_\<alpha> {i. input.Adv 1 i \<in> set is})) (ooov\<alpha> \<union> {(v, i). input.Val 1 i v \<in> set is})) sats_seqs') \<and>
   valid_Adv {i. output.Adv i \<in> set out} (min wm_\<alpha> wm_\<beta>)       (min (Max (insert wm_\<alpha> {i. input.Adv 1 i \<in> set is})) (Max (insert wm_\<beta> {i. input.Adv 2 i \<in> set is})))"
  proof (induct f attrs "is" arbitrary: out M wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> obs back_index sats_seqs rule: valid_inputs.induct)
    case (1 f attrs)
    from "1.prems"(4) have o: "out = []" "M = neg_since_op f proj I obs attrs back_index sats_seqs" by auto
    show ?case using o "1.prems"(1)
      by (auto intro!: exI[where x=f] exI[where x=back_index] exI[where x=sats_seqs] exI[where x=obs])
  next
    case (2 f attrs k i v "is")
    \<comment> \<open>Val k i v: k=1 = insert_neg_alpha (BREAK), k=2 = insert_neg_beta; telescope via NEGSINCE-mono
       (note: NEGSINCE is anti-mono in \<alpha>, so old\<subseteq>new uses that the break lands above the frontier; \<alpha>f-growth absorbed by IH mono_i).\<close>
    have wf2: "wf_negi_gc Temporal.Past (min wm_\<alpha> wm_\<beta> - 1) wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs" using "2.prems"(1) by simp
    have sm2: "sats_maximal proj (absent_below wm_\<alpha> ooov\<alpha>) sats_seqs" using "2.prems"(1) by simp
    from "2.prems"(2) have fki: "f k \<le> i" and lenv: "length v = length (attrs k)" and vis: "valid_inputs f attrs is" by auto
    have wmf2: "f 1 = wm_\<alpha>" "f 2 = wm_\<beta>" using wf2 by (simp_all add: wf_negi_gc_def)
    have wm: "if k = 1 then wm_\<alpha> \<le> i else wm_\<beta> \<le> i" using fki wmf2 by (cases "k = 1") (auto dest!: not1_2_eq_2)
    have mlea: "min wm_\<alpha> wm_\<beta> - 1 \<le> wm_\<alpha>" using min.cobounded1[of "wm_\<alpha>" "wm_\<beta>"] by linarith
    have mleb: "min wm_\<alpha> wm_\<beta> - 1 \<le> wm_\<beta>" using min.cobounded2[of "wm_\<alpha>" "wm_\<beta>"] by linarith
    have exFr: "0 < min wm_\<alpha> wm_\<beta> - 1 \<Longrightarrow> snd (approximate_ts (min wm_\<alpha> wm_\<beta> - 1) obs) = enat (fst (approximate_ts (min wm_\<alpha> wm_\<beta> - 1) obs))"
    proof -
      assume "0 < min wm_\<alpha> wm_\<beta> - 1"
      hence "min wm_\<alpha> wm_\<beta> - 1 < min wm_\<alpha> wm_\<beta>" by auto
      thus ?thesis by (rule compl_imp_exact[OF "2.prems"(5)])
    qed
    obtain out_v M_v where sv: "step (neg_since_op f proj I obs attrs back_index sats_seqs) (input.Val k i v) = (out_v, M_v)" by fastforce
    obtain bi' ss' where Mv: "M_v = neg_since_op f proj I obs attrs bi' ss'"
      and wf': "wf_negi_gc Temporal.Past (min wm_\<alpha> wm_\<beta> - 1) wm_\<alpha> wm_\<beta> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<alpha> \<beta> f proj I obs attrs bi' ss'"
      and max': "sats_maximal proj (absent_below wm_\<alpha> ooov\<alpha>) ss'"
      and outv: "set out_v = (\<lambda>(v, i). output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) ` (if k = 1 then NEGSINCE I obs attrs wm_\<alpha> (insert (v, i) ooov\<alpha>) ooov\<beta> - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta> else NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> (insert (v, i) ooov\<beta>) - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)"
      using neg_since_op_step_Val_max_gc[OF wf2 sm2 wm mlea mleb exFr lenv sv] by blast
    obtain o_r M_r where sr: "steps (neg_since_op f proj I obs attrs bi' ss') is = (o_r, M_r)" by fastforce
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
    have abeq: "absent_below wm_\<alpha> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) = absent_below wm_\<alpha> ooov\<alpha>"
    proof (cases "k = 1")
      case True
      have "wm_\<alpha> \<le> i" using wm True by simp
      thus ?thesis using True by (auto simp: absent_below_def)
    next
      case False thus ?thesis by simp
    qed
    have max'': "sats_maximal proj (absent_below wm_\<alpha> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)) ss'" using max' abeq by simp
    note IH = 2(1)[OF conjI[OF wf' max''] vis vts sr compl2 D2']
    from IH have vo_r: "valid_outputs (min wm_\<alpha> wm_\<beta>) (length (sane_union (attrs 1) (attrs 2))) o_r"
      and adv_r: "valid_Adv {ia. output.Adv ia \<in> set o_r} (min wm_\<alpha> wm_\<beta>) (min (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set is})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set is})))" by auto
    from IH obtain f'' bi'' ss'' obs'' where Mr_eq: "M_r = neg_since_op f'' proj I obs'' attrs bi'' ss''"
      and wf_i: "wf_negi_gc Temporal.Past (min (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set is})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set is})) - 1) (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set is})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set is})) ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). input.Val 1 m w \<in> set is}) ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). input.Val 2 m w \<in> set is}) \<alpha> \<beta> f'' proj I obs'' attrs bi'' ss''"
      and val_i: "{(w, m). output.Val m w \<in> set o_r} = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) ` (NEGSINCE I obs'' attrs (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set is})) ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). input.Val 1 m w \<in> set is}) ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). input.Val 2 m w \<in> set is}) - NEGSINCE I obs attrs wm_\<alpha> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>))"
      and mono_i: "NEGSINCE I obs attrs wm_\<alpha> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<subseteq> NEGSINCE I obs'' attrs (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set is})) ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). input.Val 1 m w \<in> set is}) ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). input.Val 2 m w \<in> set is})"
      and obsp: "obs'' = obs_after obs is"
      and sm_i: "sats_maximal proj (absent_below (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set is})) ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). input.Val 1 m w \<in> set is})) ss''" by blast
    have advset: "{ia. input.Adv 1 ia \<in> set (input.Val k i v # is)} = {ia. input.Adv 1 ia \<in> set is}"
                 "{ia. input.Adv 2 ia \<in> set (input.Val k i v # is)} = {ia. input.Adv 2 ia \<in> set is}" by auto
    have union\<alpha>: "ooov\<alpha> \<union> {(w, m). input.Val 1 m w \<in> set (input.Val k i v # is)} = (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). input.Val 1 m w \<in> set is}"
      by (cases "k = 1") auto
    have union\<beta>: "ooov\<beta> \<union> {(w, m). input.Val 2 m w \<in> set (input.Val k i v # is)} = (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). input.Val 2 m w \<in> set is}"
      by (cases "k = 1") (auto dest!: not1_2_eq_2)
    have BsubA: "NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta> \<subseteq> NEGSINCE I obs attrs wm_\<alpha> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>)"
    proof (cases "k = 1")
      case True
      have wi: "wm_\<alpha> \<le> i" using wm True by simp
      have "NEGSINCE I obs attrs wm_\<alpha> (insert (v, i) ooov\<alpha>) ooov\<beta> = NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>" by (rule NEGSINCE_insert_\<alpha>_frontier[OF wi])
      thus ?thesis using True by simp
    next
      case False
      have "ooov\<beta> \<subseteq> insert (v, i) ooov\<beta>" by auto
      hence "NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta> \<subseteq> NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> (insert (v, i) ooov\<beta>)" by (rule NEGSINCE_mono_\<beta>)
      thus ?thesis using False by simp
    qed
    have deltaeq: "(if k = 1 then NEGSINCE I obs attrs wm_\<alpha> (insert (v, i) ooov\<alpha>) ooov\<beta> - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta> else NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> (insert (v, i) ooov\<beta>) - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>) = NEGSINCE I obs attrs wm_\<alpha> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>"
      by (cases "k = 1") auto
    have valout_v: "{(w, m). output.Val m w \<in> set out_v} = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) ` (NEGSINCE I obs attrs wm_\<alpha> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)"
      unfolding outv deltaeq by (fastforce simp: image_iff split: prod.splits)
    have allvals: "\<forall>x\<in>set out_v. \<exists>w e. x = output.Val e w" using outv by (auto simp: image_iff split: prod.splits)
    have telescope: "{(w, m). output.Val m w \<in> set out} = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) ` (NEGSINCE I obs'' attrs (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set is})) ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). input.Val 1 m w \<in> set is}) ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). input.Val 2 m w \<in> set is}) - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)"
    proof -
      have un: "(NEGSINCE I obs attrs wm_\<alpha> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>) \<union> (NEGSINCE I obs'' attrs (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set is})) ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). input.Val 1 m w \<in> set is}) ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). input.Val 2 m w \<in> set is}) - NEGSINCE I obs attrs wm_\<alpha> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>)) = NEGSINCE I obs'' attrs (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set is})) ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). input.Val 1 m w \<in> set is}) ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). input.Val 2 m w \<in> set is}) - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>"
        using BsubA mono_i by blast
      have "{(w, m). output.Val m w \<in> set out} = {(w, m). output.Val m w \<in> set out_v} \<union> {(w, m). output.Val m w \<in> set o_r}"
        unfolding outM(1) by auto
      also have "... = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) ` ((NEGSINCE I obs attrs wm_\<alpha> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>) \<union> (NEGSINCE I obs'' attrs (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set is})) ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). input.Val 1 m w \<in> set is}) ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). input.Val 2 m w \<in> set is}) - NEGSINCE I obs attrs wm_\<alpha> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>)))"
        by (simp add: valout_v val_i image_Un)
      finally show ?thesis unfolding un .
    qed
    show ?case
    proof (intro conjI)
      have voa: "valid_outputs (min wm_\<alpha> wm_\<beta>) (length (sane_union (attrs 1) (attrs 2))) out_v"
      proof (rule valid_outputs_all_Val, intro ballI)
        fix x assume xin: "x \<in> set out_v"
        then obtain w m where xeq: "x = output.Val m w" using outv by (auto simp: image_iff split: prod.splits)
        have vmem: "output.Val m w \<in> set out_v" using xin xeq by simp
        have "(w, m) \<in> (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) ` (NEGSINCE I obs attrs wm_\<alpha> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)"
        proof -
          have "(w, m) \<in> {(w, m). output.Val m w \<in> set out_v}" using vmem by simp
          thus ?thesis using valout_v by blast
        qed
        then obtain w' where mem: "(w', m) \<in> NEGSINCE I obs attrs wm_\<alpha> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>"
          and weq: "w = perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w'" by auto
        have wj: "min wm_\<alpha> wm_\<beta> \<le> m"
        proof (cases "k = 1")
          case True
          have wi: "wm_\<alpha> \<le> i" using wm True by simp
          have inset: "(w', m) \<in> NEGSINCE I obs attrs wm_\<alpha> (insert (v, i) ooov\<alpha>) ooov\<beta> - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>" using mem True by simp
          have "NEGSINCE I obs attrs wm_\<alpha> (insert (v, i) ooov\<alpha>) ooov\<beta> = NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>" by (rule NEGSINCE_insert_\<alpha>_frontier[OF wi])
          hence "NEGSINCE I obs attrs wm_\<alpha> (insert (v, i) ooov\<alpha>) ooov\<beta> - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta> = {}" by simp
          thus ?thesis using inset by auto
        next
          case False
          have "(w', m) \<in> NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> (insert (v, i) ooov\<beta>) - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>" using mem False by simp
          hence im: "i \<le> m" by (rule NEGSINCE_Binsert_delta_tp)
          have "wm_\<beta> \<le> i" using wm False by simp
          hence "wm_\<beta> \<le> m" using im by simp
          thus ?thesis by (rule min.coboundedI2)
        qed
        have "length w = length (sane_union (attrs 1) (attrs 2))" using weq by simp
        thus "\<exists>ia va. x = output.Val ia va \<and> min wm_\<alpha> wm_\<beta> \<le> ia \<and> length va = length (sane_union (attrs 1) (attrs 2))" using xeq wj by auto
      qed
      show "valid_outputs (min wm_\<alpha> wm_\<beta>) (length (sane_union (attrs 1) (attrs 2))) out"
        unfolding outM(1) by (rule valid_outputs_append[OF voa vo_r allvals])
    next
      show "\<exists>f' back_index' sats_seqs' obs'. M = neg_since_op f' proj I obs' attrs back_index' sats_seqs' \<and>
         wf_negi_gc Temporal.Past (min (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Val k i v # is)})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Val k i v # is)})) - 1) (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Val k i v # is)})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Val k i v # is)})) (ooov\<alpha> \<union> {(w, m). input.Val 1 m w \<in> set (input.Val k i v # is)}) (ooov\<beta> \<union> {(w, m). input.Val 2 m w \<in> set (input.Val k i v # is)}) \<alpha> \<beta> f' proj I obs' attrs back_index' sats_seqs' \<and>
         {(w, m). output.Val m w \<in> set out} = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) ` (NEGSINCE I obs' attrs (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Val k i v # is)})) (ooov\<alpha> \<union> {(w, m). input.Val 1 m w \<in> set (input.Val k i v # is)}) (ooov\<beta> \<union> {(w, m). input.Val 2 m w \<in> set (input.Val k i v # is)}) - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>) \<and>
         NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta> \<subseteq> NEGSINCE I obs' attrs (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Val k i v # is)})) (ooov\<alpha> \<union> {(w, m). input.Val 1 m w \<in> set (input.Val k i v # is)}) (ooov\<beta> \<union> {(w, m). input.Val 2 m w \<in> set (input.Val k i v # is)}) \<and>
         obs' = obs_after obs (input.Val k i v # is) \<and>
         sats_maximal proj (absent_below (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Val k i v # is)})) (ooov\<alpha> \<union> {(w, m). input.Val 1 m w \<in> set (input.Val k i v # is)})) sats_seqs'"
      proof (intro exI[where x=f''] exI[where x=bi''] exI[where x=ss''] exI[where x=obs''] conjI)
        show "M = neg_since_op f'' proj I obs'' attrs bi'' ss''" using outM(2) Mr_eq by simp
        show "wf_negi_gc Temporal.Past (min (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Val k i v # is)})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Val k i v # is)})) - 1) (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Val k i v # is)})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Val k i v # is)})) (ooov\<alpha> \<union> {(w, m). input.Val 1 m w \<in> set (input.Val k i v # is)}) (ooov\<beta> \<union> {(w, m). input.Val 2 m w \<in> set (input.Val k i v # is)}) \<alpha> \<beta> f'' proj I obs'' attrs bi'' ss''"
          using wf_i unfolding advset union\<alpha> union\<beta> by simp
        show "{(w, m). output.Val m w \<in> set out} = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) ` (NEGSINCE I obs'' attrs (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Val k i v # is)})) (ooov\<alpha> \<union> {(w, m). input.Val 1 m w \<in> set (input.Val k i v # is)}) (ooov\<beta> \<union> {(w, m). input.Val 2 m w \<in> set (input.Val k i v # is)}) - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)"
          using telescope unfolding advset union\<alpha> union\<beta> by simp
        show "NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta> \<subseteq> NEGSINCE I obs'' attrs (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Val k i v # is)})) (ooov\<alpha> \<union> {(w, m). input.Val 1 m w \<in> set (input.Val k i v # is)}) (ooov\<beta> \<union> {(w, m). input.Val 2 m w \<in> set (input.Val k i v # is)})"
          using BsubA mono_i unfolding advset union\<alpha> union\<beta> by blast
        show "obs'' = obs_after obs (input.Val k i v # is)" using obsp by simp
        show "sats_maximal proj (absent_below (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Val k i v # is)})) (ooov\<alpha> \<union> {(w, m). input.Val 1 m w \<in> set (input.Val k i v # is)})) ss''"
          using sm_i unfolding advset union\<alpha> by simp
      qed
    next
      show "valid_Adv {ia. output.Adv ia \<in> set out} (min wm_\<alpha> wm_\<beta>) (min (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Val k i v # is)})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Val k i v # is)})))"
      proof -
        have "{ia. output.Adv ia \<in> set out} = {ia. output.Adv ia \<in> set o_r}" unfolding outM(1) using allvals by auto
        thus ?thesis using adv_r unfolding advset by simp
      qed
    qed
  next
    case (3 f attrs k i "is")
    have wf3: "wf_negi_gc Temporal.Past (min wm_\<alpha> wm_\<beta> - 1) wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs" using "3.prems"(1) by simp
    have sm3: "sats_maximal proj (absent_below wm_\<alpha> ooov\<alpha>) sats_seqs" using "3.prems"(1) by simp
    have wmf: "f 1 = wm_\<alpha>" "f 2 = wm_\<beta>" using wf3 by (simp_all add: wf_negi_gc_def)
    from "3.prems"(2) have ki: "f k < i" and vis: "valid_inputs (f(k := i)) attrs is" by auto
    have wm_gt: "if k = 1 then wm_\<alpha> < i else wm_\<beta> < i" using ki wmf by (cases "k = 1") (auto dest!: not1_2_eq_2)
    have wle: "wm_\<alpha> \<le> (if k = 1 then i else wm_\<alpha>)" "wm_\<beta> \<le> (if k = 2 then i else wm_\<beta>)" using wm_gt by (auto split: if_splits)
    have exFr: "0 < min wm_\<alpha> wm_\<beta> - 1 \<Longrightarrow> snd (approximate_ts (min wm_\<alpha> wm_\<beta> - 1) obs) = enat (fst (approximate_ts (min wm_\<alpha> wm_\<beta> - 1) obs))"
    proof -
      assume "0 < min wm_\<alpha> wm_\<beta> - 1"
      hence "min wm_\<alpha> wm_\<beta> - 1 < min wm_\<alpha> wm_\<beta>" by linarith
      thus ?thesis by (rule compl_imp_exact[OF "3.prems"(5)])
    qed
    obtain out_a M_a where sa: "step (neg_since_op f proj I obs attrs back_index sats_seqs) (input.Adv k i) = (out_a, M_a)" by fastforce
    from neg_since_op_step_Adv_max_unified_gc[OF wf3 sm3 wm_gt exFr sa] obtain bi_a ss_a vout where
        Ma: "M_a = neg_since_op (f(k := i)) proj I obs attrs bi_a ss_a"
      and wfa: "wf_negi_gc Temporal.Past (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>) - 1) (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>) ooov\<alpha> ooov\<beta> \<alpha> \<beta> (f(k := i)) proj I obs attrs bi_a ss_a"
      and maxa: "sats_maximal proj (absent_below (if k = 1 then i else wm_\<alpha>) ooov\<alpha>) ss_a"
      and outa: "out_a = vout @ (if min wm_\<alpha> wm_\<beta> < min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>) then [output.Adv (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>))] else [])"
      and setvout: "set vout = (\<lambda>(v, mm). output.Val mm (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) ` (NEGSINCE I obs attrs (if k = 1 then i else wm_\<alpha>) ooov\<alpha> ooov\<beta> - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)"
      and allvout: "\<forall>x\<in>set vout. \<exists>e w. x = output.Val e w" by blast
    obtain oi Mi where si: "steps (neg_since_op (f(k := i)) proj I obs attrs bi_a ss_a) is = (oi, Mi)" by fastforce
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
    note IH = 3(1)[OF conjI[OF wfa maxa] vis vts si compl3 "3.prems"(6)]
    from IH have vo_i: "valid_outputs (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>)) (length (sane_union (attrs 1) (attrs 2))) oi"
      and adv_i: "valid_Adv {ia. output.Adv ia \<in> set oi} (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>)) (min (Max (insert (if k = 1 then i else wm_\<alpha>) {ia. input.Adv 1 ia \<in> set is})) (Max (insert (if k = 2 then i else wm_\<beta>) {ia. input.Adv 2 ia \<in> set is})))" by auto
    from IH obtain f'' bi' ss' obs' where Mi_eq: "Mi = neg_since_op f'' proj I obs' attrs bi' ss'"
      and wf_i: "wf_negi_gc Temporal.Past (min (Max (insert (if k = 1 then i else wm_\<alpha>) {ia. input.Adv 1 ia \<in> set is})) (Max (insert (if k = 2 then i else wm_\<beta>) {ia. input.Adv 2 ia \<in> set is})) - 1) (Max (insert (if k = 1 then i else wm_\<alpha>) {ia. input.Adv 1 ia \<in> set is})) (Max (insert (if k = 2 then i else wm_\<beta>) {ia. input.Adv 2 ia \<in> set is})) (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set is}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set is}) \<alpha> \<beta> f'' proj I obs' attrs bi' ss'"
      and val_i: "{(v, ia). output.Val ia v \<in> set oi} = (\<lambda>(v, ia). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, ia)) ` (NEGSINCE I obs' attrs (Max (insert (if k = 1 then i else wm_\<alpha>) {ia. input.Adv 1 ia \<in> set is})) (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set is}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set is}) - NEGSINCE I obs attrs (if k = 1 then i else wm_\<alpha>) ooov\<alpha> ooov\<beta>)"
      and mono_i: "NEGSINCE I obs attrs (if k = 1 then i else wm_\<alpha>) ooov\<alpha> ooov\<beta> \<subseteq> NEGSINCE I obs' attrs (Max (insert (if k = 1 then i else wm_\<alpha>) {ia. input.Adv 1 ia \<in> set is})) (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set is}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set is})"
      and obsp: "obs' = obs_after obs is"
      and sm_i: "sats_maximal proj (absent_below (Max (insert (if k = 1 then i else wm_\<alpha>) {ia. input.Adv 1 ia \<in> set is})) (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set is})) ss'" by blast
    have fina: "finite {ia. input.Adv 1 ia \<in> set is}" "finite {ia. input.Adv 2 ia \<in> set is}" by (rule finite_adv)+
    have advset: "{ia. input.Adv 1 ia \<in> set (input.Adv k i # is)} = (if k = 1 then insert i {ia. input.Adv 1 ia \<in> set is} else {ia. input.Adv 1 ia \<in> set is})"
                 "{ia. input.Adv 2 ia \<in> set (input.Adv k i # is)} = (if k = 2 then insert i {ia. input.Adv 2 ia \<in> set is} else {ia. input.Adv 2 ia \<in> set is})" by auto
    have valset: "{(v, ia). input.Val 1 ia v \<in> set (input.Adv k i # is)} = {(v, ia). input.Val 1 ia v \<in> set is}" "{(v, ia). input.Val 2 ia v \<in> set (input.Adv k i # is)} = {(v, ia). input.Val 2 ia v \<in> set is}" by auto
    have mxa: "Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)}) = Max (insert (if k = 1 then i else wm_\<alpha>) {ia. input.Adv 1 ia \<in> set is})"
    proof (cases "k = 1")
      case True
      have "Max (insert wm_\<alpha> (insert i {ia. input.Adv 1 ia \<in> set is})) = max wm_\<alpha> (Max (insert i {ia. input.Adv 1 ia \<in> set is}))" using fina(1) by (simp add: Max_insert)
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
      have "Max (insert wm_\<beta> (insert i {ia. input.Adv 2 ia \<in> set is})) = max wm_\<beta> (Max (insert i {ia. input.Adv 2 ia \<in> set is}))" using fina(2) by (simp add: Max_insert)
      also have "\<dots> = Max (insert i {ia. input.Adv 2 ia \<in> set is})"
      proof -
        have "i \<le> Max (insert i {ia. input.Adv 2 ia \<in> set is})" by (rule Max_ge[OF finite.insertI[OF fina(2)] insertI1])
        thus ?thesis using True wm_gt by simp
      qed
      finally show ?thesis using True advset(2) by simp
    next
      case False thus ?thesis using not2_2_eq_1 by (auto simp: advset(2))
    qed
    have BsubA: "NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta> \<subseteq> NEGSINCE I obs attrs (if k = 1 then i else wm_\<alpha>) ooov\<alpha> ooov\<beta>" by (rule NEGSINCE_mono_\<alpha>f[OF wle(1)])
    have voutval: "valid_outputs (min wm_\<alpha> wm_\<beta>) (length (sane_union (attrs 1) (attrs 2))) vout"
    proof (rule valid_outputs_all_Vals, intro ballI)
      fix x assume "x \<in> set vout"
      then obtain v mm where vm: "(v, mm) \<in> NEGSINCE I obs attrs (if k = 1 then i else wm_\<alpha>) ooov\<alpha> ooov\<beta> - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>" and xe: "x = output.Val mm (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)" using setvout by auto
      have "wm_\<alpha> \<le> mm" using vm by (meson NEGSINCE_frontier_delta_lb)
      hence "min wm_\<alpha> wm_\<beta> \<le> mm" by (simp add: min.coboundedI1)
      thus "\<exists>ia v'. x = output.Val ia v' \<and> min wm_\<alpha> wm_\<beta> \<le> ia \<and> length v' = length (sane_union (attrs 1) (attrs 2))" using xe by simp
    qed
    have outvalset: "{(v, ia). output.Val ia v \<in> set vout} = (\<lambda>(v, ia). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, ia)) ` (NEGSINCE I obs attrs (if k = 1 then i else wm_\<alpha>) ooov\<alpha> ooov\<beta> - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)"
      unfolding setvout by (fastforce simp: image_iff split: prod.splits)
    show ?case
    proof (intro conjI)
      show "valid_outputs (min wm_\<alpha> wm_\<beta>) (length (sane_union (attrs 1) (attrs 2))) out"
        unfolding outM(1) outa
      proof (cases "min wm_\<alpha> wm_\<beta> < min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>)")
        case True
        have a1: "valid_outputs (min wm_\<alpha> wm_\<beta>) (length (sane_union (attrs 1) (attrs 2))) ([output.Adv (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>))] @ oi)" using vo_i True by simp
        have "valid_outputs (min wm_\<alpha> wm_\<beta>) (length (sane_union (attrs 1) (attrs 2))) (vout @ [output.Adv (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>))] @ oi)" using voutval a1 allvout by (auto intro!: valid_outputs_append)
        thus "valid_outputs (min wm_\<alpha> wm_\<beta>) (length (sane_union (attrs 1) (attrs 2))) ((vout @ (if min wm_\<alpha> wm_\<beta> < min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>) then [output.Adv (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>))] else [])) @ oi)" using True by simp
      next
        case False
        have me: "min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>) = min wm_\<alpha> wm_\<beta>" using False wle by (auto simp: min_def split: if_splits)
        have vo_i': "valid_outputs (min wm_\<alpha> wm_\<beta>) (length (sane_union (attrs 1) (attrs 2))) oi" using vo_i me by simp
        have "valid_outputs (min wm_\<alpha> wm_\<beta>) (length (sane_union (attrs 1) (attrs 2))) (vout @ oi)" using voutval vo_i' allvout by (auto intro!: valid_outputs_append)
        thus "valid_outputs (min wm_\<alpha> wm_\<beta>) (length (sane_union (attrs 1) (attrs 2))) ((vout @ (if min wm_\<alpha> wm_\<beta> < min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>) then [output.Adv (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>))] else [])) @ oi)" using me by simp
      qed
    next
      show "\<exists>f' back_index' sats_seqs' obs'. M = neg_since_op f' proj I obs' attrs back_index' sats_seqs' \<and>
         wf_negi_gc Temporal.Past (min (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Adv k i # is)})) - 1) (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Adv k i # is)})) (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.Adv k i # is)}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set (input.Adv k i # is)}) \<alpha> \<beta> f' proj I obs' attrs back_index' sats_seqs' \<and>
         {(v, ia). output.Val ia v \<in> set out} = (\<lambda>(v, ia). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, ia)) ` (NEGSINCE I obs' attrs (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)})) (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.Adv k i # is)}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set (input.Adv k i # is)}) - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>) \<and>
         NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta> \<subseteq> NEGSINCE I obs' attrs (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)})) (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.Adv k i # is)}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set (input.Adv k i # is)}) \<and>
         obs' = obs_after obs (input.Adv k i # is) \<and>
         sats_maximal proj (absent_below (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)})) (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.Adv k i # is)})) sats_seqs'"
      proof (intro exI[where x=f''] exI[where x=bi'] exI[where x=ss'] exI[where x=obs'] conjI)
        show "M = neg_since_op f'' proj I obs' attrs bi' ss'" using outM(2) Mi_eq by simp
        show "wf_negi_gc Temporal.Past (min (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Adv k i # is)})) - 1) (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Adv k i # is)})) (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.Adv k i # is)}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set (input.Adv k i # is)}) \<alpha> \<beta> f'' proj I obs' attrs bi' ss'"
          using wf_i unfolding mxa mxb valset by simp
        show "{(v, ia). output.Val ia v \<in> set out} = (\<lambda>(v, ia). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, ia)) ` (NEGSINCE I obs' attrs (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)})) (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.Adv k i # is)}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set (input.Adv k i # is)}) - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)"
        proof -
          have un: "(NEGSINCE I obs attrs (if k = 1 then i else wm_\<alpha>) ooov\<alpha> ooov\<beta> - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>) \<union> (NEGSINCE I obs' attrs (Max (insert (if k = 1 then i else wm_\<alpha>) {ia. input.Adv 1 ia \<in> set is})) (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set is}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set is}) - NEGSINCE I obs attrs (if k = 1 then i else wm_\<alpha>) ooov\<alpha> ooov\<beta>) = NEGSINCE I obs' attrs (Max (insert (if k = 1 then i else wm_\<alpha>) {ia. input.Adv 1 ia \<in> set is})) (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set is}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set is}) - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>" using BsubA mono_i by blast
          have "{(v, ia). output.Val ia v \<in> set out} = {(v, ia). output.Val ia v \<in> set vout} \<union> {(v, ia). output.Val ia v \<in> set oi}"
            unfolding outM(1) outa by (auto split: if_splits)
          also have "... = (\<lambda>(v, ia). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, ia)) ` ((NEGSINCE I obs attrs (if k = 1 then i else wm_\<alpha>) ooov\<alpha> ooov\<beta> - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>) \<union> (NEGSINCE I obs' attrs (Max (insert (if k = 1 then i else wm_\<alpha>) {ia. input.Adv 1 ia \<in> set is})) (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set is}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set is}) - NEGSINCE I obs attrs (if k = 1 then i else wm_\<alpha>) ooov\<alpha> ooov\<beta>))"
            unfolding outvalset val_i by (simp add: image_Un)
          finally show ?thesis unfolding un mxa valset by simp
        qed
        show "NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta> \<subseteq> NEGSINCE I obs' attrs (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)})) (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.Adv k i # is)}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set (input.Adv k i # is)})" using BsubA mono_i unfolding mxa valset by blast
        show "obs' = obs_after obs (input.Adv k i # is)" using obsp by simp
        show "sats_maximal proj (absent_below (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)})) (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.Adv k i # is)})) ss'" using sm_i unfolding mxa valset by simp
      qed
    next
      show "valid_Adv {ia. output.Adv ia \<in> set out} (min wm_\<alpha> wm_\<beta>) (min (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Adv k i # is)})))"
      proof (cases "min wm_\<alpha> wm_\<beta> < min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>)")
        case True
        have oa: "out_a = vout @ [output.Adv (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>))]" using outa True by simp
        have setout: "{ia. output.Adv ia \<in> set out} = insert (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>)) {ia. output.Adv ia \<in> set oi}"
          unfolding outM(1) oa using allvout by (auto simp: image_iff)
        have iAdv: "inj output.Adv" by (simp add: inj_def)
        have finA: "finite {ia. output.Adv ia \<in> set oi}" using finite_vimageI[OF finite_set[of oi] iAdv] by (simp add: vimage_def)
        have nmxa: "Max (insert wm_\<alpha> (insert (if k = 1 then i else wm_\<alpha>) {ia. input.Adv 1 ia \<in> set is})) = Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)})" by (cases "k = 1") (auto simp: advset(1) insert_commute insert_Collect_compr)
        have nmxb: "Max (insert wm_\<beta> (insert (if k = 2 then i else wm_\<beta>) {ia. input.Adv 2 ia \<in> set is})) = Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Adv k i # is)})" by (cases "k = 2") (auto simp: advset(2) insert_commute insert_Collect_compr dest!: not2_2_eq_1)
        show ?thesis unfolding setout
          using valid_Adv_mono[OF adv_i refl refl finA fina(1) fina(2) True wle(1) wle(2) refl refl refl] nmxa nmxb by simp
      next
        case False
        have oa: "out_a = vout" using outa False by simp
        have mineq: "min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>) = min wm_\<alpha> wm_\<beta>" using False wle by (auto simp: min_def split: if_splits)
        have "{ia. output.Adv ia \<in> set out} = {ia. output.Adv ia \<in> set oi}" unfolding outM(1) oa using allvout by (auto simp: image_iff)
        thus ?thesis using adv_i mineq mxa mxb by simp
      qed
    qed
  next
    case (4 f attrs tp ts "is")
    \<comment> \<open>TS tp ts: obs \<rightarrow> obs' = insert_into_obsseq, ooov/wm FIXED; state stays wf_negi + maximal (neg_compute_results
       recompute), output = NEGSINCE delta (obs' vs obs); telescope (B\<subseteq>A via NEGSINCE_obs_mono, A\<subseteq>C via IH mono).\<close>
    define obs' where "obs' = insert_into_obsseq tp ts obs"
    have wfobs: "wf_obs_seq obs" using "4.prems"(1) by (simp add: wf_negi_gc_def)
    have wfs4: "wf_negi_gc Temporal.Past (min wm_\<alpha> wm_\<beta> - 1) wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs" using "4.prems"(1) by simp
    have sm4: "sats_maximal proj (absent_below wm_\<alpha> ooov\<alpha>) sats_seqs" using "4.prems"(1) by simp
    have sm4a: "\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow> active_seq_maximal proj (absent_below wm_\<alpha> ooov\<alpha>) \<beta>_key sats" using sm4 by (auto simp: sats_maximal_def)
    have sm4p: "\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow> parked_seq_maximal proj (absent_below wm_\<alpha> ooov\<alpha>) \<beta>_key sats" using sm4 by (auto simp: sats_maximal_def)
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
    have S1: "f 1 = wm_\<alpha>" using wfs4 by (simp add: wf_negi_gc_def)
    have exJ: "\<And>j. j < min wm_\<alpha> wm_\<beta> - 1 \<Longrightarrow> snd (approximate_ts j obs) = enat (fst (approximate_ts j obs))"
    proof -
      fix j assume "j < min wm_\<alpha> wm_\<beta> - 1"
      hence "j < min wm_\<alpha> wm_\<beta>" by linarith
      thus "snd (approximate_ts j obs) = enat (fst (approximate_ts j obs))" by (rule compl_imp_exact[OF "4.prems"(5)])
    qed
    have exFr: "0 < min wm_\<alpha> wm_\<beta> - 1 \<Longrightarrow> snd (approximate_ts (min wm_\<alpha> wm_\<beta> - 1) obs) = enat (fst (approximate_ts (min wm_\<alpha> wm_\<beta> - 1) obs))"
    proof -
      assume "0 < min wm_\<alpha> wm_\<beta> - 1"
      hence "min wm_\<alpha> wm_\<beta> - 1 < min wm_\<alpha> wm_\<beta>" by linarith
      thus ?thesis by (rule compl_imp_exact[OF "4.prems"(5)])
    qed
    obtain ss_t outp_t where it: "neg_compute_results Temporal.Past tp obs' I (f 1 - 1) back_index sats_seqs = (ss_t, outp_t)"
      by (cases "neg_compute_results Temporal.Past tp obs' I (f 1 - 1) back_index sats_seqs") auto
    have stu: "step (neg_since_op f proj I obs attrs back_index sats_seqs) (input.TS tp ts)
               = (List.maps (\<lambda>(v, is). map (\<lambda>j. output.Val j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) outp_t, neg_since_op f proj I obs' attrs back_index ss_t)"
      using it by (simp add: Let_def case_prod_beta obs'_def)
    obtain o_r M_r where sr: "steps (neg_since_op f proj I obs' attrs back_index ss_t) is = (o_r, M_r)" by fastforce
    have outM: "out = List.maps (\<lambda>(v, is). map (\<lambda>j. output.Val j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) outp_t @ o_r" "M = M_r"
      using "4.prems"(4) stu sr unfolding steps_Cons by (auto simp: split_beta)
    have e: "ss_t = fst (neg_compute_results Temporal.Past tp obs' I (wm_\<alpha> - 1) back_index sats_seqs)" using it S1 by simp
    have wf': "wf_negi_gc Temporal.Past (min wm_\<alpha> wm_\<beta> - 1) wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs' attrs back_index ss_t"
      unfolding e by (rule wf_negi_gc_neg_compute_results[OF wfs4 obs'_def notlit tslo tshi sm4a sm4p exJ exFr])
    have sm_t: "sats_maximal proj (absent_below wm_\<alpha> ooov\<alpha>) ss_t"
      unfolding e by (rule negsats_maximal_neg_compute_results_gc[OF wfs4 obs'_def notlit tslo tshi sm4a sm4p exJ exFr])
    have op: "outp_t = snd (neg_compute_results Temporal.Past tp obs' I (wm_\<alpha> - 1) back_index sats_seqs)" using it S1 by simp
    have outt: "set (List.maps (\<lambda>(v, is). map (\<lambda>j. output.Val j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) outp_t) = (\<lambda>(v, j). output.Val j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) ` (NEGSINCE I obs' attrs wm_\<alpha> ooov\<alpha> ooov\<beta> - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)"
    proof -
      have base: "(\<lambda>(w, m). output.Val m w) ` {(w, m). \<exists>is. (w, is) \<in> set outp_t \<and> m \<in> set is}
                = (\<lambda>(w, m). output.Val m w) ` (NEGSINCE I obs' attrs wm_\<alpha> ooov\<alpha> ooov\<beta> - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)"
        using neg_compute_results_out_gc[OF wfs4 obs'_def notlit tslo tshi sm4a sm4p exJ exFr]
        unfolding op[symmetric] maps_Val_set[of "\<lambda>x. x"] .
      hence PD: "{(w, m). \<exists>is. (w, is) \<in> set outp_t \<and> m \<in> set is}
               = NEGSINCE I obs' attrs wm_\<alpha> ooov\<alpha> ooov\<beta> - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>"
        by (simp add: Val_image_eq_iff)
      show ?thesis unfolding maps_Val_set PD ..
    qed
    have wmf4: "f 1 = wm_\<alpha>" "f 2 = wm_\<beta>" using "4.prems"(1) by (simp_all add: wf_negi_gc_def)
    have complTS: "\<forall>p < min wm_\<alpha> wm_\<beta>. \<exists>t. find (inside_tp p) obs' = Some (Literal p t)"
    proof (intro allI impI)
      fix p assume pm: "p < min wm_\<alpha> wm_\<beta>"
      then obtain t where lp: "find (inside_tp p) obs = Some (Literal p t)" using "4.prems"(5) by blast
      have tpne: "tp \<noteq> 0" using tpc pm wmf4 by auto
      have "find (inside_tp p) obs' = Some (Literal p t)" unfolding obs'_def by (rule insert_preserves_lit_cover[OF wfobs notlit tslo tshi tpne lp])
      thus "\<exists>t. find (inside_tp p) obs' = Some (Literal p t)" by blast
    qed
    note IH = 4(1)[OF conjI[OF wf' sm_t] vis vts' sr complTS "4.prems"(6)]
    from IH have vo_i: "valid_outputs (min wm_\<alpha> wm_\<beta>) (length (sane_union (attrs 1) (attrs 2))) o_r"
      and adv_i: "valid_Adv {ia. output.Adv ia \<in> set o_r} (min wm_\<alpha> wm_\<beta>) (min (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set is})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set is})))" by auto
    from IH obtain f'' bi'' ss'' obs'' where Mr_eq: "M_r = neg_since_op f'' proj I obs'' attrs bi'' ss''"
      and wf_i: "wf_negi_gc Temporal.Past (min (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set is})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set is})) - 1) (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set is})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set is})) (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set is}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set is}) \<alpha> \<beta> f'' proj I obs'' attrs bi'' ss''"
      and val_i: "{(v, ia). output.Val ia v \<in> set o_r} = (\<lambda>(v, ia). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, ia)) ` (NEGSINCE I obs'' attrs (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set is})) (ooov\<alpha> \<union> {(v,ia). input.Val 1 ia v \<in> set is}) (ooov\<beta> \<union> {(v,ia). input.Val 2 ia v \<in> set is}) - NEGSINCE I obs' attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)"
      and mono_i: "NEGSINCE I obs' attrs wm_\<alpha> ooov\<alpha> ooov\<beta> \<subseteq> NEGSINCE I obs'' attrs (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set is})) (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set is}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set is})"
      and obsp: "obs'' = obs_after obs' is"
      and sm_i: "sats_maximal proj (absent_below (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set is})) (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set is})) ss''" by blast
    have BsubA: "NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta> \<subseteq> NEGSINCE I obs' attrs wm_\<alpha> ooov\<alpha> ooov\<beta>"
      unfolding obs'_def by (rule NEGSINCE_obs_mono[OF wfobs notlit tslo tshi])
    have advset: "{ia. input.Adv 1 ia \<in> set (input.TS tp ts # is)} = {ia. input.Adv 1 ia \<in> set is}"
                 "{ia. input.Adv 2 ia \<in> set (input.TS tp ts # is)} = {ia. input.Adv 2 ia \<in> set is}" by auto
    have valset: "{(v, ia). input.Val 1 ia v \<in> set (input.TS tp ts # is)} = {(v, ia). input.Val 1 ia v \<in> set is}"
                 "{(v, ia). input.Val 2 ia v \<in> set (input.TS tp ts # is)} = {(v, ia). input.Val 2 ia v \<in> set is}" by auto
    have valout_t: "{(v, ia). output.Val ia v \<in> set (List.maps (\<lambda>(v, is). map (\<lambda>j. output.Val j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) outp_t)} = (\<lambda>(v, ia). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, ia)) ` (NEGSINCE I obs' attrs wm_\<alpha> ooov\<alpha> ooov\<beta> - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)"
      unfolding outt by (fastforce simp: image_iff split: prod.splits)
    have telescope: "{(v, ia). output.Val ia v \<in> set out} = (\<lambda>(v, ia). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, ia)) ` (NEGSINCE I obs'' attrs (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set is})) (ooov\<alpha> \<union> {(v,ia). input.Val 1 ia v \<in> set is}) (ooov\<beta> \<union> {(v,ia). input.Val 2 ia v \<in> set is}) - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)"
    proof -
      have un: "(NEGSINCE I obs' attrs wm_\<alpha> ooov\<alpha> ooov\<beta> - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>) \<union> (NEGSINCE I obs'' attrs (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set is})) (ooov\<alpha> \<union> {(v,ia). input.Val 1 ia v \<in> set is}) (ooov\<beta> \<union> {(v,ia). input.Val 2 ia v \<in> set is}) - NEGSINCE I obs' attrs wm_\<alpha> ooov\<alpha> ooov\<beta>) = NEGSINCE I obs'' attrs (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set is})) (ooov\<alpha> \<union> {(v,ia). input.Val 1 ia v \<in> set is}) (ooov\<beta> \<union> {(v,ia). input.Val 2 ia v \<in> set is}) - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>"
        using BsubA mono_i by blast
      have "{(v, ia). output.Val ia v \<in> set out} = {(v, ia). output.Val ia v \<in> set (List.maps (\<lambda>(v, is). map (\<lambda>j. output.Val j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) outp_t)} \<union> {(v, ia). output.Val ia v \<in> set o_r}"
        unfolding outM(1) by auto
      also have "... = (\<lambda>(v, ia). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, ia)) ` ((NEGSINCE I obs' attrs wm_\<alpha> ooov\<alpha> ooov\<beta> - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>) \<union> (NEGSINCE I obs'' attrs (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set is})) (ooov\<alpha> \<union> {(v,ia). input.Val 1 ia v \<in> set is}) (ooov\<beta> \<union> {(v,ia). input.Val 2 ia v \<in> set is}) - NEGSINCE I obs' attrs wm_\<alpha> ooov\<alpha> ooov\<beta>))"
        by (simp only: valout_t val_i image_Un)
      finally show ?thesis unfolding un .
    qed
    show ?case
    proof (intro conjI)
      have voa: "valid_outputs (min wm_\<alpha> wm_\<beta>) (length (sane_union (attrs 1) (attrs 2))) (List.maps (\<lambda>(v, is). map (\<lambda>j. output.Val j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) outp_t)"
      proof (rule valid_outputs_all_Val, intro ballI)
        fix x assume xin: "x \<in> set (List.maps (\<lambda>(v, is). map (\<lambda>j. output.Val j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) outp_t)"
        then obtain v j where xeq: "x = output.Val j v" by auto
        have vmem: "output.Val j v \<in> set (List.maps (\<lambda>(v, is). map (\<lambda>j. output.Val j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) outp_t)" using xin xeq by simp
        have "(v, j) \<in> (\<lambda>(v, ia). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, ia)) ` (NEGSINCE I obs' attrs wm_\<alpha> ooov\<alpha> ooov\<beta> - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)"
        proof -
          have "(v, j) \<in> {(v, ia). output.Val ia v \<in> set (List.maps (\<lambda>(v, is). map (\<lambda>j. output.Val j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) outp_t)}" using vmem by simp
          thus ?thesis using valout_t by blast
        qed
        then obtain v' where mem: "(v', j) \<in> NEGSINCE I obs' attrs wm_\<alpha> ooov\<alpha> ooov\<beta> - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>"
          and veq: "v = perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v'" by auto
        have wj: "min wm_\<alpha> wm_\<beta> \<le> j" by (rule negsince_TS_delta_tp_lb[OF wfobs notlit tslo tshi "4.prems"(5) complTS[unfolded obs'_def] mem[unfolded obs'_def]])
        have "length v = length (sane_union (attrs 1) (attrs 2))" using veq by simp
        thus "\<exists>ia va. x = output.Val ia va \<and> min wm_\<alpha> wm_\<beta> \<le> ia \<and> length va = length (sane_union (attrs 1) (attrs 2))" using xeq wj by auto
      qed
      have allvals: "\<forall>x\<in>set (List.maps (\<lambda>(v, is). map (\<lambda>j. output.Val j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) outp_t). \<exists>v e. x = output.Val e v" by auto
      show "valid_outputs (min wm_\<alpha> wm_\<beta>) (length (sane_union (attrs 1) (attrs 2))) out"
        unfolding outM(1) by (rule valid_outputs_append[OF voa vo_i allvals])
    next
      show "\<exists>f' back_index' sats_seqs' obs'. M = neg_since_op f' proj I obs' attrs back_index' sats_seqs' \<and>
         wf_negi_gc Temporal.Past (min (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.TS tp ts # is)})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.TS tp ts # is)})) - 1) (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.TS tp ts # is)})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.TS tp ts # is)})) (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.TS tp ts # is)}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set (input.TS tp ts # is)}) \<alpha> \<beta> f' proj I obs' attrs back_index' sats_seqs' \<and>
         {(v, ia). output.Val ia v \<in> set out} = (\<lambda>(v, ia). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, ia)) ` (NEGSINCE I obs' attrs (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.TS tp ts # is)})) (ooov\<alpha> \<union> {(v,ia). input.Val 1 ia v \<in> set (input.TS tp ts # is)}) (ooov\<beta> \<union> {(v,ia). input.Val 2 ia v \<in> set (input.TS tp ts # is)}) - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>) \<and>
         NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta> \<subseteq> NEGSINCE I obs' attrs (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.TS tp ts # is)})) (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.TS tp ts # is)}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set (input.TS tp ts # is)}) \<and>
         obs' = obs_after obs (input.TS tp ts # is) \<and>
         sats_maximal proj (absent_below (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.TS tp ts # is)})) (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.TS tp ts # is)})) sats_seqs'"
      proof (intro exI[where x=f''] exI[where x=bi''] exI[where x=ss''] exI[where x=obs''] conjI)
        show "M = neg_since_op f'' proj I obs'' attrs bi'' ss''" using outM(2) Mr_eq by simp
        show "wf_negi_gc Temporal.Past (min (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.TS tp ts # is)})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.TS tp ts # is)})) - 1) (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.TS tp ts # is)})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.TS tp ts # is)})) (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.TS tp ts # is)}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set (input.TS tp ts # is)}) \<alpha> \<beta> f'' proj I obs'' attrs bi'' ss''"
          using wf_i unfolding advset valset by simp
        show "{(v, ia). output.Val ia v \<in> set out} = (\<lambda>(v, ia). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, ia)) ` (NEGSINCE I obs'' attrs (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.TS tp ts # is)})) (ooov\<alpha> \<union> {(v,ia). input.Val 1 ia v \<in> set (input.TS tp ts # is)}) (ooov\<beta> \<union> {(v,ia). input.Val 2 ia v \<in> set (input.TS tp ts # is)}) - NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)"
          using telescope unfolding valset by simp
        show "NEGSINCE I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta> \<subseteq> NEGSINCE I obs'' attrs (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.TS tp ts # is)})) (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.TS tp ts # is)}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set (input.TS tp ts # is)})"
          using BsubA mono_i unfolding valset by auto
        show "obs'' = obs_after obs (input.TS tp ts # is)" using obsp by (simp add: obs'_def)
        show "sats_maximal proj (absent_below (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.TS tp ts # is)})) (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.TS tp ts # is)})) ss''"
          using sm_i unfolding advset valset by simp
      qed
    next
      show "valid_Adv {ia. output.Adv ia \<in> set out} (min wm_\<alpha> wm_\<beta>) (min (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.TS tp ts # is)})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.TS tp ts # is)})))"
      proof -
        have "{ia. output.Adv ia \<in> set out} = {ia. output.Adv ia \<in> set o_r}" unfolding outM(1) by auto
        thus ?thesis using adv_i unfolding advset by simp
     qed
  qed
qed

lemma wf_negi_init: "wf_negsince \<pi> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs \<Longrightarrow>
  wf_negi Temporal.Past (wm \<pi> \<alpha>) (wm \<pi> \<beta>) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>) \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
  unfolding wf_negsince_def by blast

lemma oooverdicts_NegSince_qualifies:
  assumes refl: "obs_reflects_trace \<pi> obs"
      and fv: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>"
  shows "oooverdicts \<pi> (NegSince \<alpha> I \<beta>)
       = (\<lambda>(v, i). (perm_tuple (fv_tra \<beta>) (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) v, i)) `
         {(v, i). \<exists>j\<le>i. (v, j) \<in> oooverdicts \<pi> \<beta>
            \<and> (\<forall>k\<in>{j+1..<i+1}. k < wm \<pi> \<alpha> \<and> (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<notin> oooverdicts \<pi> \<alpha>)
            \<and> tp_qualifies I obs j i}"
proof -
  have setsu: "set (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) = set (fv_tra \<beta>)" using fv by (auto simp: sane_union_def)
  have set\<alpha>\<beta>: "set (fv_tra \<alpha>) \<subseteq> set (fv_tra \<beta>)" using fv by simp
  have subsu: "set (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) \<subseteq> set (fv_tra \<beta>)" using setsu by simp
  have fvNS: "fv_tra (NegSince \<alpha> I \<beta>) = sane_union (fv_tra \<alpha>) (fv_tra \<beta>)" by (simp add: fv_tra_def)
  show ?thesis
  proof (intro equalityI subsetI)
    fix x assume "x \<in> oooverdicts \<pi> (NegSince \<alpha> I \<beta>)"
    then obtain w i where xeq: "x = (map (the \<circ> w) (fv_tra (NegSince \<alpha> I \<beta>)), i)"
      and mon: "ooomon \<pi> w i (NegSince \<alpha> I \<beta>)" and dm: "FV_tra (NegSince \<alpha> I \<beta>) \<subseteq> dom w"
      unfolding oooverdicts_def by blast
    have dm\<beta>: "FV_tra \<beta> \<subseteq> dom w" and dm\<alpha>: "FV_tra \<alpha> \<subseteq> dom w" using dm fv by auto
    from mon obtain j where ji: "j \<le> i"
      and win: "\<forall>\<tau> \<tau>'. ooolower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> oooupper \<pi> i \<longrightarrow> ooolower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> oooupper \<pi> j \<longrightarrow> mem (\<tau> - \<tau>') I"
      and mon\<beta>: "ooomon \<pi> w j \<beta>" and chain: "\<forall>k \<in> {j <.. i}. k < wm \<pi> \<alpha> \<and> \<not> ooomon \<pi> w k \<alpha>" by auto
    define v where "v = map (the \<circ> w) (fv_tra \<beta>)"
    have v\<beta>: "(v, j) \<in> oooverdicts \<pi> \<beta>" unfolding oooverdicts_def v_def using mon\<beta> dm\<beta> by blast
    have permv: "perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v = map (the \<circ> w) (fv_tra \<alpha>)"
      unfolding v_def by (rule perm_tuple_restrict[OF set\<alpha>\<beta>])
    have chain': "\<forall>k\<in>{j+1..<i+1}. k < wm \<pi> \<alpha> \<and> (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<notin> oooverdicts \<pi> \<alpha>"
    proof (intro ballI)
      fix k assume kin: "k \<in> {j+1..<i+1}"
      hence kgt: "k \<in> {j <.. i}" by auto
      have klt: "k < wm \<pi> \<alpha>" using chain kgt by auto
      have nmon: "\<not> ooomon \<pi> w k \<alpha>" using chain kgt by auto
      have "(perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<notin> oooverdicts \<pi> \<alpha>"
      proof
        assume "(perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<in> oooverdicts \<pi> \<alpha>"
        hence "(map (the \<circ> w) (fv_tra \<alpha>), k) \<in> oooverdicts \<pi> \<alpha>" using permv by simp
        then obtain wk where tup: "map (the \<circ> wk) (fv_tra \<alpha>) = map (the \<circ> w) (fv_tra \<alpha>)"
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
      thus "k < wm \<pi> \<alpha> \<and> (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<notin> oooverdicts \<pi> \<alpha>" using klt by blast
    qed
    have q: "tp_qualifies I obs j i" using tp_qualifies_window[OF refl] win by blast
    have permu: "perm_tuple (fv_tra \<beta>) (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) v = map (the \<circ> w) (fv_tra (NegSince \<alpha> I \<beta>))"
      unfolding v_def fvNS by (rule perm_tuple_restrict[OF subsu])
    show "x \<in> (\<lambda>(v, i). (perm_tuple (fv_tra \<beta>) (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) v, i)) ` {(v, i). \<exists>j\<le>i. (v, j) \<in> oooverdicts \<pi> \<beta>
            \<and> (\<forall>k\<in>{j+1..<i+1}. k < wm \<pi> \<alpha> \<and> (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<notin> oooverdicts \<pi> \<alpha>)
            \<and> tp_qualifies I obs j i}"
      unfolding xeq using ji v\<beta> chain' q permu by (auto intro!: image_eqI[of _ _ "(v, i)"])
  next
    fix x assume "x \<in> (\<lambda>(v, i). (perm_tuple (fv_tra \<beta>) (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) v, i)) ` {(v, i). \<exists>j\<le>i. (v, j) \<in> oooverdicts \<pi> \<beta>
            \<and> (\<forall>k\<in>{j+1..<i+1}. k < wm \<pi> \<alpha> \<and> (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<notin> oooverdicts \<pi> \<alpha>)
            \<and> tp_qualifies I obs j i}"
    then obtain v i j where xeq: "x = (perm_tuple (fv_tra \<beta>) (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) v, i)"
      and ji: "j \<le> i" and v\<beta>: "(v, j) \<in> oooverdicts \<pi> \<beta>"
      and chain: "\<forall>k\<in>{j+1..<i+1}. k < wm \<pi> \<alpha> \<and> (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<notin> oooverdicts \<pi> \<alpha>"
      and q: "tp_qualifies I obs j i" by auto
    from v\<beta> obtain w' where veq: "v = map (the \<circ> w') (fv_tra \<beta>)"
      and mon\<beta>: "ooomon \<pi> w' j \<beta>" and dm\<beta>: "FV_tra \<beta> \<subseteq> dom w'"
      unfolding oooverdicts_def by blast
    have dm\<alpha>: "FV_tra \<alpha> \<subseteq> dom w'" using dm\<beta> fv by auto
    have permv: "perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v = map (the \<circ> w') (fv_tra \<alpha>)"
      unfolding veq by (rule perm_tuple_restrict[OF set\<alpha>\<beta>])
    have chainw: "\<forall>k \<in> {j <.. i}. k < wm \<pi> \<alpha> \<and> \<not> ooomon \<pi> w' k \<alpha>"
    proof (intro ballI)
      fix k assume kin: "k \<in> {j <.. i}"
      hence kin': "k \<in> {j+1..<i+1}" by auto
      have klt: "k < wm \<pi> \<alpha>" using chain kin' by auto
      have nin: "(perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<notin> oooverdicts \<pi> \<alpha>" using chain kin' by auto
      have "\<not> ooomon \<pi> w' k \<alpha>"
      proof
        assume "ooomon \<pi> w' k \<alpha>"
        hence "(map (the \<circ> w') (fv_tra \<alpha>), k) \<in> oooverdicts \<pi> \<alpha>"
          unfolding oooverdicts_def using dm\<alpha> by blast
        thus False using nin permv by simp
      qed
      thus "k < wm \<pi> \<alpha> \<and> \<not> ooomon \<pi> w' k \<alpha>" using klt by blast
    qed
    have win: "\<forall>\<tau> \<tau>'. ooolower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> oooupper \<pi> i \<longrightarrow> ooolower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> oooupper \<pi> j \<longrightarrow> mem (\<tau> - \<tau>') I"
      using tp_qualifies_window[OF refl] q by blast
    have mon: "ooomon \<pi> w' i (NegSince \<alpha> I \<beta>)" using ji win mon\<beta> chainw by auto
    have dmNS: "FV_tra (NegSince \<alpha> I \<beta>) \<subseteq> dom w'" using dm\<beta> fv by auto
    have permu: "perm_tuple (fv_tra \<beta>) (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) v = map (the \<circ> w') (fv_tra (NegSince \<alpha> I \<beta>))"
      unfolding veq fvNS by (rule perm_tuple_restrict[OF subsu])
    show "x \<in> oooverdicts \<pi> (NegSince \<alpha> I \<beta>)"
      unfolding xeq permu oooverdicts_def using mon dmNS by blast
  qed
qed

lemma oooverdicts_NegSince_NEGSINCE:
  assumes refl: "obs_reflects_trace \<pi> obs"
      and fv: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>"
      and a1: "attrs 1 = fv_tra \<alpha>" and a2: "attrs 2 = fv_tra \<beta>"
  shows "oooverdicts \<pi> (NegSince \<alpha> I \<beta>)
       = (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) ` NEGSINCE I obs attrs (wm \<pi> \<alpha>) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)"
  unfolding oooverdicts_NegSince_qualifies[OF refl fv] NEGSINCE_def a1 a2 ..

\<comment> \<open>relativised (GC) high-level NegSince invariant: dual of \<open>wf_negsince\<close> with \<open>wf_negi_gc\<close> (GC frontier
   m = min watermarks); survives the operator's clean_up_temporal GC (cf. FINDING that full wf can't).\<close>
definition "wf_negsince_gc \<pi> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs \<longleftrightarrow>
  wf_negi_gc Temporal.Past (min (wm \<pi> \<alpha>) (wm \<pi> \<beta>) - 1) (wm \<pi> \<alpha>) (wm \<pi> \<beta>) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)
          \<alpha> \<beta> f proj I obs attrs back_index sats_seqs \<and>
  (\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow>
      (\<forall>s\<in>set (active sats). (proj \<beta>_key, seq s + 1) \<notin> absent_below (wm \<pi> \<alpha>) (oooverdicts \<pi> \<alpha>))
    \<and> (\<forall>s\<in>set (parked sats). beta_tp s \<le> sequence s \<and> (proj \<beta>_key, sequence s + 1) \<notin> absent_below (wm \<pi> \<alpha>) (oooverdicts \<pi> \<alpha>))) \<and>
  (\<forall>k t. ooo\<tau> \<pi> k = Some t \<longrightarrow> find (inside_tp k) obs = Some (Literal k t)) \<and>
  (\<forall>k t. find (inside_tp k) obs = Some (Literal k t) \<longrightarrow> ooo\<tau> \<pi> k = Some t) \<and>
  (\<forall>k. approximate_ts k obs = oooTsInterval \<pi> k)"

\<comment> \<open>GC-wiring helpers (mirror wf_negi_init / wf_negsince_imp_* / wf_negsince_repack for the relativised
   wf_negsince_gc): project onto neg_since_op_steps_gc's premises and repack its result.\<close>
lemma wf_negi_gc_init: "wf_negsince_gc \<pi> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs \<Longrightarrow>
  wf_negi_gc Temporal.Past (min (wm \<pi> \<alpha>) (wm \<pi> \<beta>) - 1) (wm \<pi> \<alpha>) (wm \<pi> \<beta>) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>) \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
  unfolding wf_negsince_gc_def by blast

lemma wf_negsince_gc_imp_sats_maximal: "wf_negsince_gc \<pi> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs \<Longrightarrow>
  sats_maximal proj (absent_below (wm \<pi> \<alpha>) (oooverdicts \<pi> \<alpha>)) sats_seqs"
  unfolding wf_negsince_gc_def sats_maximal_def active_seq_maximal_def parked_seq_maximal_def by blast

lemma wf_negsince_gc_imp_obs_reflects: "wf_negsince_gc \<pi> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs \<Longrightarrow> obs_reflects_trace \<pi> obs"
  unfolding wf_negsince_gc_def obs_reflects_trace_def by blast

lemma wf_negsince_gc_repack:
  assumes wfi: "wf_negi_gc Temporal.Past (min (wm \<pi> \<alpha>) (wm \<pi> \<beta>) - 1) (wm \<pi> \<alpha>) (wm \<pi> \<beta>) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>) \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
      and sm: "sats_maximal proj (absent_below (wm \<pi> \<alpha>) (oooverdicts \<pi> \<alpha>)) sats_seqs"
      and refl: "obs_reflects_trace \<pi> obs"
  shows "wf_negsince_gc \<pi> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
  using wfi sm refl
  unfolding wf_negsince_gc_def sats_maximal_def active_seq_maximal_def parked_seq_maximal_def obs_reflects_trace_def
  by fast

end