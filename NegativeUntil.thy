theory NegativeUntil
  imports
    NegativeTemporal
begin

primcorec neg_until_op :: "(2 \<Rightarrow> tp) \<Rightarrow> ('a list \<Rightarrow> 'a list) \<Rightarrow> Interval.\<I> \<Rightarrow> obs_seq \<Rightarrow> (2 \<Rightarrow> nat list) \<Rightarrow> ('a list \<times> 'a list list) list \<Rightarrow> 'a \<alpha>_\<beta>_mapping \<Rightarrow> 'a binary_operator" where
  "neg_until_op f proj I obs attrs back_index sats_seqs = Op (\<lambda>i. case i of 
     input.Val k i v \<Rightarrow> (if k=1 
      then (let back_index = back_index_add_\<alpha> v back_index
             in ([], neg_until_op f proj I obs attrs back_index (insert_neg_alpha v i obs I back_index sats_seqs))) 
      else (let \<alpha>_key = proj v;
                back_index = back_index_add_\<beta> \<alpha>_key v back_index;
                (sats_seq', output) = insert_neg_beta Temporal.Future \<alpha>_key v i I obs (f 1 - 1) sats_seqs
             in (map (\<lambda>i. output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) output, neg_until_op f proj I obs attrs back_index sats_seq')))
   | input.TS i t \<Rightarrow> 
      let obs' = insert_into_obsseq i t obs; 
          (sats_seqs', output) = neg_compute_results Temporal.Future i obs' I (f 1 - 1) back_index sats_seqs
      in
      (List.maps (\<lambda>(v, is). map (\<lambda>i. output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) output, neg_until_op f proj I obs' attrs back_index sats_seqs')
   | input.Adv k i \<Rightarrow> let f' = f(k := i); m = min (f' 1) (f' 2);
       w_old = wm_until_op I obs (min (f 1) (f 2)); w = wm_until_op I obs m;
       (sats_seqs', output) = (if k = 1 then
         neg_compute_results Temporal.Future i obs I (i - 1) back_index sats_seqs else (sats_seqs, []));
       output' = List.maps (\<lambda>(v, is). map (\<lambda>i. output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) output; 
       adv = if w_old < w then  output' @ [output.Adv w] else output';
       (back_index', sats_seqs'') = clean_up_temporal Temporal.Future w I obs back_index sats_seqs'
      in (adv, neg_until_op f' proj I obs attrs back_index' sats_seqs''))"

definition NEGUNTIL :: "Interval.\<I> \<Rightarrow> obs_seq \<Rightarrow> (2 \<Rightarrow> nat list) \<Rightarrow> nat \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set" where
  \<comment> \<open>negated-until verdict set = Future dual of NEGSINCE: positive UNTIL's forward window
     (\<open>\<exists>j\<ge>i\<close>, \<alpha>-run \<open>{i..<j}\<close>, \<open>tp_qualifies I obs i j\<close>) with \<alpha> REPLACED by confirmed \<alpha>-ABSENCE
     (each run tp \<open>k < \<alpha>f\<close> AND carries no \<alpha>-verdict).  cf. NEGSINCE / UNTIL.\<close>
  "NEGUNTIL I obs attrs \<alpha>f A B =
    {(v, i).
      \<exists>j \<ge> i. (v, j) \<in> B \<and>
      (\<forall>k \<in> {i ..< j}. k < \<alpha>f \<and> (perm_tuple (attrs 2) (attrs 1) v, k) \<notin> A) \<and>
      tp_qualifies I obs i j}"

lemma NEGUNTIL_insert_\<alpha>_subset:
  \<comment> \<open>NEGUNTIL is ANTI-monotone in \<alpha> (A): adding an \<alpha>-verdict (a break) can only KILL absence-verdicts.\<close>
  "NEGUNTIL I obs attrs \<alpha>f (insert (a, m) A) B \<subseteq> NEGUNTIL I obs attrs \<alpha>f A B"
  by (auto simp: NEGUNTIL_def)

lemma NEGUNTIL_mono_\<beta>:
  assumes "B \<subseteq> B'"
  shows "NEGUNTIL I obs attrs \<alpha>f A B \<subseteq> NEGUNTIL I obs attrs \<alpha>f A B'"
  using assms by (fastforce simp: NEGUNTIL_def)

lemma NEGUNTIL_insert_\<alpha>_frontier:
  \<comment> \<open>an \<alpha>-verdict at/above the frontier (\<open>\<alpha>f \<le> i\<close>) cannot affect any window tp \<open>k < \<alpha>f \<le> i\<close> (so \<open>k \<noteq> i\<close>).\<close>
  assumes "\<alpha>f \<le> i"
  shows "NEGUNTIL I obs attrs \<alpha>f (insert (v, i) A) B = NEGUNTIL I obs attrs \<alpha>f A B"
  using assms by (simp add: NEGUNTIL_def) fastforce

lemma NEGUNTIL_mono_\<alpha>f:
  \<comment> \<open>NEGUNTIL is MONOTONE in the \<alpha>-frontier \<alpha>f: advancing it WEAKENS the chain condition \<open>k < \<alpha>f\<close>.\<close>
  assumes "\<alpha>f \<le> \<alpha>f'"
  shows "NEGUNTIL I obs attrs \<alpha>f A B \<subseteq> NEGUNTIL I obs attrs \<alpha>f' A B"
  using assms by (fastforce simp: NEGUNTIL_def)

lemma NEGUNTIL_Binsert_delta_tp:
  \<comment> \<open>Future dual of NEGSINCE_Binsert_delta_tp: a verdict newly produced by inserting \<beta>-verdict \<open>(v,i)\<close>
     uses it as the forward witness \<open>j = i \<ge> j'\<close>, so the OUTPUT index \<open>j' \<le> i\<close> (\<le>, not \<ge>).\<close>
  assumes "(v', j') \<in> NEGUNTIL I obs attrs \<alpha>f A (insert (v, i) B) - NEGUNTIL I obs attrs \<alpha>f A B"
  shows "j' \<le> i"
proof -
  from assms have inS: "(v', j') \<in> NEGUNTIL I obs attrs \<alpha>f A (insert (v, i) B)"
    and notinS: "(v', j') \<notin> NEGUNTIL I obs attrs \<alpha>f A B" by auto
  from inS obtain j where ji: "j' \<le> j" and jB: "(v', j) \<in> insert (v, i) B"
    and chain: "\<forall>k \<in> {j'..<j}. k < \<alpha>f \<and> (perm_tuple (attrs 2) (attrs 1) v', k) \<notin> A"
    and ir: "tp_qualifies I obs j' j" by (auto simp: NEGUNTIL_def)
  have "(v', j) = (v, i)"
  proof (rule ccontr)
    assume "(v', j) \<noteq> (v, i)"
    hence "(v', j) \<in> B" using jB by auto
    hence "(v', j') \<in> NEGUNTIL I obs attrs \<alpha>f A B" using ji chain ir by (auto simp: NEGUNTIL_def)
    thus False using notinS by simp
  qed
  hence "j = i" by simp
  thus ?thesis using ji by simp
qed

lemma NEGUNTIL_obs_mono:
  \<comment> \<open>NEGUNTIL is monotone under obs-refinement (TS step): obs only enters via \<open>tp_qualifies I obs i j\<close>,
     which grows under \<open>approximation_obs_mono\<close>.  Dual of NEGSINCE_obs_mono; used for BsubA in the capstone TS case.\<close>
  assumes wfobs:  "wf_obs_seq obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
  shows "NEGUNTIL I obs attrs \<alpha>f A B \<subseteq> NEGUNTIL I (insert_into_obsseq tp ts obs) attrs \<alpha>f A B"
proof
  fix x assume "x \<in> NEGUNTIL I obs attrs \<alpha>f A B"
  then obtain v i j where x: "x = (v, i)" and j: "i \<le> j" "(v, j) \<in> B"
      "\<forall>k\<in>{i..<j}. k < \<alpha>f \<and> (perm_tuple (attrs 2) (attrs 1) v, k) \<notin> A"
      "tp_qualifies I obs i j"
    by (auto simp: NEGUNTIL_def)
  have "tp_qualifies I (insert_into_obsseq tp ts obs) i j"
    using j(4) by (rule approximation_obs_mono[OF wfobs notlit tslo tshi])
  thus "x \<in> NEGUNTIL I (insert_into_obsseq tp ts obs) attrs \<alpha>f A B"
    using x j by (auto simp: NEGUNTIL_def)
qed

lemma compl_imp_exact:
  \<comment> \<open>local copy (NegSince not imported): below the Literal-certain frontier, approximate_ts is EXACT.\<close>
  assumes compl: "\<forall>p < L. \<exists>t. find (inside_tp p) obs = Some (Literal p t)"
      and jL: "j < L"
  shows "snd (approximate_ts j obs) = enat (fst (approximate_ts j obs))"
proof -
  from compl jL obtain t where lit: "find (inside_tp j) obs = Some (Literal j t)" by blast
  have "approximate_ts j obs = to_ts_range (Literal j t)" unfolding approximate_ts_def lit by simp
  thus ?thesis by simp
qed

lemma wm_until_op_le_arg:
  \<comment> \<open>the Future watermark lags: \<open>wm_until_op I obs w0 \<le> w0\<close> (w0 itself is in the Inf-set, as every
     earlier tp's lo-ts is \<le> w0's hi-ts + right I by ts-monotonicity).  Needed for the gc frontier
     \<open>wm_until_op(min) - 1 \<le> wm_\<alpha>\<close> arithmetic in the capstone.\<close>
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

lemma NEGUNTIL_Binsert_delta_wm:
  \<comment> \<open>watermark lower bound for the Val k=2 \<beta>-insert delta: a new NEGUNTIL verdict uses \<beta>=(v,i) as its
     forward witness (j=i), so the window [m,i] qualifies \<Longrightarrow> wm_until_op I obs w0 \<le> m (w0 \<le> i).  The core
     \<open>UNTIL_delta_wm_core\<close> is verdict-shape-agnostic (pure window/tp_qualifies), reused directly.\<close>
  assumes wf: "wf_obs_seq obs"
      and mem: "(w', m) \<in> NEGUNTIL I obs attrs \<alpha>f A (insert (v, i) B) - NEGUNTIL I obs attrs \<alpha>f A B"
      and le: "w0 \<le> i"
  shows "wm_until_op I obs w0 \<le> m"
proof -
  from mem have inU: "(w', m) \<in> NEGUNTIL I obs attrs \<alpha>f A (insert (v, i) B)"
    and notU: "(w', m) \<notin> NEGUNTIL I obs attrs \<alpha>f A B" by auto
  from inU obtain j where jm: "m \<le> j" and jB: "(w', j) \<in> insert (v, i) B"
    and chain: "\<forall>k \<in> {m ..< j}. k < \<alpha>f \<and> (perm_tuple (attrs 2) (attrs 1) w', k) \<notin> A"
    and q: "tp_qualifies I obs m j" by (auto simp: NEGUNTIL_def)
  have "(w', j) = (v, i)"
  proof (rule ccontr)
    assume "(w', j) \<noteq> (v, i)"
    hence "(w', j) \<in> B" using jB by auto
    hence "(w', m) \<in> NEGUNTIL I obs attrs \<alpha>f A B" using jm chain q by (auto simp: NEGUNTIL_def)
    thus False using notU by simp
  qed
  hence "j = i" by simp
  hence "w0 \<le> j" using le by simp
  thus ?thesis using UNTIL_delta_wm_core[OF wf jm _ q] by simp
qed

lemma NEGUNTIL_frontier_delta_wm:
  \<comment> \<open>watermark lower bound for the Adv k=1 \<alpha>-frontier advance delta (\<alpha>f \<rightarrow> \<alpha>f'): a verdict NEW at \<alpha>f' has
     some window tp \<open>k \<ge> \<alpha>f\<close> (else it held at \<alpha>f), so the witness \<open>j > k \<ge> \<alpha>f \<ge> w0\<close>, giving \<open>w0 \<le> j\<close> and the core.\<close>
  assumes wf: "wf_obs_seq obs"
      and mem: "(w', m) \<in> NEGUNTIL I obs attrs \<alpha>f' A B - NEGUNTIL I obs attrs \<alpha>f A B"
      and le: "w0 \<le> \<alpha>f"
  shows "wm_until_op I obs w0 \<le> m"
proof -
  from mem have inU: "(w', m) \<in> NEGUNTIL I obs attrs \<alpha>f' A B"
    and notU: "(w', m) \<notin> NEGUNTIL I obs attrs \<alpha>f A B" by auto
  from inU obtain j where jm: "m \<le> j" and jB: "(w', j) \<in> B"
    and chain: "\<forall>k \<in> {m ..< j}. k < \<alpha>f' \<and> (perm_tuple (attrs 2) (attrs 1) w', k) \<notin> A"
    and q: "tp_qualifies I obs m j" by (auto simp: NEGUNTIL_def)
  have "\<exists>k \<in> {m ..< j}. \<alpha>f \<le> k"
  proof (rule ccontr)
    assume "\<not> (\<exists>k \<in> {m ..< j}. \<alpha>f \<le> k)"
    hence "\<forall>k \<in> {m ..< j}. k < \<alpha>f" by auto
    hence "(w', m) \<in> NEGUNTIL I obs attrs \<alpha>f A B" using jm jB chain q by (auto simp: NEGUNTIL_def)
    thus False using notU by simp
  qed
  then obtain k where kmj: "k \<in> {m ..< j}" and kf: "\<alpha>f \<le> k" by auto
  have "w0 \<le> j" using le kf kmj by auto
  thus ?thesis using UNTIL_delta_wm_core[OF wf jm _ q] by simp
qed

lemma NEGUNTIL_TS_delta_wm:
  \<comment> \<open>watermark lower bound for the TS-refinement delta (obs \<rightarrow> obs'): a verdict NEW under obs' but not obs
     must have witness j with w0 \<le> j (else its window [m,j] is fully below w0 where obs/obs' agree, so it
     held already), giving the core.  Dual of UNTIL_TS_delta_wm; chain condition is inert to the argument.\<close>
  assumes wf: "wf_obs_seq obs"
      and wf': "wf_obs_seq obs'"
      and obs'_def: "obs' = insert_into_obsseq k i obs"
      and notlit: "\<And>t. obs ! (find_index_obs k compare_tp obs) \<noteq> Literal k t"
      and tslo: "fst (to_ts_range (obs ! (find_index_obs k compare_tp obs))) \<le> i"
      and tshi: "enat i \<le> snd (to_ts_range (obs ! (find_index_obs k compare_tp obs)))"
      and compl: "\<forall>p < w0. \<exists>t. find (inside_tp p) obs = Some (Literal p t)"
      and stab: "wm_until_op I obs w0 = wm_until_op I obs' w0"
      and mem: "(w', m) \<in> NEGUNTIL I obs' attrs \<alpha>f A B - NEGUNTIL I obs attrs \<alpha>f A B"
  shows "wm_until_op I obs w0 \<le> m"
proof -
  from mem have inU': "(w', m) \<in> NEGUNTIL I obs' attrs \<alpha>f A B" and notU: "(w', m) \<notin> NEGUNTIL I obs attrs \<alpha>f A B" by auto
  from inU' obtain j where jm: "m \<le> j" and jB: "(w', j) \<in> B"
    and chain: "\<forall>l \<in> {m ..< j}. l < \<alpha>f \<and> (perm_tuple (attrs 2) (attrs 1) w', l) \<notin> A"
    and q': "tp_qualifies I obs' m j" by (auto simp: NEGUNTIL_def)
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
    have "(w', m) \<in> NEGUNTIL I obs attrs \<alpha>f A B" using jm jB chain q by (auto simp: NEGUNTIL_def)
    thus False using notU by simp
  qed
  show ?thesis using stab UNTIL_delta_wm_core[OF wf' jm jw q'] by simp
qed

lemma wf_negi_gc_insert_neg_alpha_fut:
  \<comment> \<open>Future dual of \<open>wf_negi_gc_insert_neg_alpha\<close>: the k=1 \<alpha>-BREAK leaves the sats (hence the opaque
     \<open>wf_Sats_fut_live\<close> clause) UNTOUCHED \<dash> insert_neg_alpha only grows pseq[v] + back_index.  Mode-agnostic
     except \<open>wf_Sats_live\<rightarrow>wf_Sats_fut_live\<close> and the Future-first \<open>if\<close> in the \<beta>-coverage (now \<open>m \<le> j\<close>).\<close>
  assumes wf: "wf_negi_gc Temporal.Future m wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
      and wm: "wm_\<alpha> \<le> i"
      and mle: "m \<le> wm_\<alpha>"
  shows "wf_negi_gc Temporal.Future m wm_\<alpha> wm_\<beta> (insert (v, i) ooov\<alpha>) ooov\<beta> \<alpha> \<beta> f proj I obs attrs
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
         Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key sats
       | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner \<and> (set pseq = {ia. (\<alpha>_key, ia) \<in> ooov\<alpha> \<and> live_tp m I obs ia})
     | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {ia. (\<alpha>_key, ia) \<in> ooov\<alpha> \<and> live_tp m I obs ia} = {}" by (simp split: option.splits) (metis (mono_tags, lifting) not_Some_eq[of None])
  from wf[unfolded wf_negi_gc_def] have LIVEB: "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> m \<le> j \<longrightarrow> (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats)" by auto
  have c11: "\<forall>(a, bs)\<in>set ?bi'. \<forall>b\<in>set bs. a = proj b"
    using BIp by (auto simp: set_back_index_add_\<alpha> split: if_splits)
  have c14: "distinct (back_index_all_\<alpha> ?bi')"
    by (rule back_index_add_\<alpha>_distinct_all_\<alpha>[OF dist\<alpha>])
  have bb: "\<And>\<alpha>k. back_index_all_\<beta> \<alpha>k ?bi' = back_index_all_\<beta> \<alpha>k back_index"
    by (simp add: back_index_all_\<beta>_add_\<alpha>)
  have SATS': "\<forall>\<alpha>_key \<beta>_key. case ?ss' \<alpha>_key of
       Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
         Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> (if Temporal.Future = Temporal.Past then wf_Sats_live m proj I obs (absent_below wm_\<alpha> ?\<alpha>') ooov\<beta> \<beta>_key sats else wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ?\<alpha>') ooov\<beta> \<beta>_key sats)
       | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set ?bi' \<and> set (back_index_all_\<beta> \<alpha>_key ?bi') = dom inner \<and> (set pseq = {ia. (\<alpha>_key, ia) \<in> ?\<alpha>' \<and> live_tp m I obs ia})
     | None \<Rightarrow> \<alpha>_key \<notin> fst ` set ?bi' \<and> {ia. (\<alpha>_key, ia) \<in> ?\<alpha>' \<and> live_tp m I obs ia} = {}"
  proof (intro allI)
    fix \<alpha>_key \<beta>_key
    note hk = SATS[rule_format, of \<alpha>_key \<beta>_key]
    show "case ?ss' \<alpha>_key of
       Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
         Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> (if Temporal.Future = Temporal.Past then wf_Sats_live m proj I obs (absent_below wm_\<alpha> ?\<alpha>') ooov\<beta> \<beta>_key sats else wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ?\<alpha>') ooov\<beta> \<beta>_key sats)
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
            Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> v = proj \<beta>_key \<and> wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key sats
          | None \<Rightarrow> True) \<and> v \<in> fst ` set back_index \<and> set (back_index_all_\<beta> v back_index) = dom inner \<and> (set pseq = {ia. (v, ia) \<in> ooov\<alpha> \<and> live_tp m I obs ia})"
          by (simp split: option.splits)
        have seteq: "set (List.insert i pseq) = {ia. (v, ia) \<in> ?\<alpha>' \<and> live_tp m I obs ia}" using old_v ilive by auto
        have di: "distinct (List.insert i pseq)" using old_v by (cases "i \<in> set pseq") (auto simp: List.insert_def)
        show ?thesis using True ssv keys seteq di old_v unfolding ab bb by (auto split: option.splits)
      qed
    qed
  qed
  have LIVEB': "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> (if Temporal.Future = Temporal.Future then m \<le> j else live_tp m I obs j) \<longrightarrow> (\<exists>inner pseq sats. ?ss' (proj b) = Some (inner, pseq) \<and> inner b = Some sats)"
  proof (intro allI impI)
    fix b j assume A: "(b, j) \<in> ooov\<beta> \<and> (if Temporal.Future = Temporal.Future then m \<le> j else live_tp m I obs j)"
    have "(b, j) \<in> ooov\<beta> \<and> m \<le> j" using A by simp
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

lemma insert_neg_alpha_seqmax_fut:
  \<comment> \<open>Future dual: insert_neg_alpha only grows the \<alpha>-key's pseq (inner sats unchanged) \<Longrightarrow> sats_maximal_fut preserved.\<close>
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

lemma wf_Sats_fut_live_cong:
  \<comment> \<open>Future dual of wf_Sats_live_cong: wf_Sats_fut_live depends on the verdict sets only through the
     value-v slices (proj v,_)\<in>ooov\<alpha> / (v,_)\<in>ooov\<beta>; agreement there \<Longrightarrow> equality.\<close>
  assumes a: "\<forall>j. ((proj v, j) \<in> ooov\<alpha>') = ((proj v, j) \<in> ooov\<alpha>)"
      and b: "\<forall>j. ((v, j) \<in> ooov\<beta>') = ((v, j) \<in> ooov\<beta>)"
  shows "wf_Sats_fut_live m proj I obs ooov\<alpha>' ooov\<beta>' v sats = wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> v sats"
  using a b by (simp add: wf_Sats_fut_live_def wf_Sat_pre_def wf_Sat_fut_def SEQ_fut_def region_subsumes_fut_def)

\<comment> \<open>=== (a) \<beta>-insert leaves (Future duals) \<dash> STUBBED (sorry), signatures pinned by the Val step below.
   Heart = wf_Sats_fut_live_insert_neg_beta_in_sats (deep forward sat-geometry, the big unbuilt piece). ===\<close>
lemma wf_negi_gc_insert_neg_beta_fut:
  \<comment> \<open>Future dual of wf_negi_gc_insert_neg_beta@NegSince4688. STUB.\<close>
  assumes wf: "wf_negi_gc Temporal.Future m wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
      and wm\<beta>: "wm_\<beta> \<le> i"
      and mle: "m \<le> wm_\<beta>"
  shows "wf_negi_gc Temporal.Future m wm_\<alpha> wm_\<beta> ooov\<alpha> (insert (v, i) ooov\<beta>) \<alpha> \<beta> f proj I obs attrs
           (back_index_add_\<beta> (proj v) v back_index) (fst (insert_neg_beta Temporal.Future (proj v) v i I obs (f 1 - 1) sats_seqs))"
  sorry

lemma get_anti_sequence_Future_maximal:
  \<comment> \<open>the Future absence-run-bottom is maximal: 0, or its predecessor is a gap (\<alpha>-break), or the anchor is
     above the frontier (Suc e < s), where the guarded walk returns s itself (empty run).\<close>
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
  \<comment> \<open>the Future absence-run-bottom never exceeds the anchor s (the guard returns s itself).\<close>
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
  \<comment> \<open>no \<alpha>-break (gap) lies in the Future run window [run-bottom, s).  Guard case (Suc e < s) is vacuous.\<close>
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
  \<comment> \<open>completeness in the walk regime (s \<le> Suc e): any q whose window [q, s) is break-free lower-bounds
     the run-bottom from above.\<close>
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

lemma anti_pseq_fn_seq_idem_fut:
  \<comment> \<open>re-anti-sequencing a parked Seq (Future) is the identity when its sequence is already maximal.
     Guard regime (beta_tp > wm_\<alpha>): the wf run-invariant forces an EMPTY run (sequence = beta_tp), and the
     guarded get_anti_sequence returns the anchor, so it is fixed.  Walk regime (beta_tp \<le> wm_\<alpha>): \<le> via
     get_anti_sequence_Future_complete, \<ge> via get_anti_sequence_Future_no_break + the settled maximality break.
     (wm_\<alpha> = 0 is degenerate \<dash> absent_below is empty \<dash> so it is excluded here and handled trivially upstream.)\<close>
  assumes run: "\<forall>k\<in>{sequence sv ..< beta_tp sv}. (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>"
      and bm:  "sequence sv \<le> beta_tp sv"
      and sm:  "sequence sv = 0 \<or> (proj v, sequence sv - 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>"
      and inv: "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and wpos: "0 < wm_\<alpha>"
  shows "anti_pseq_fn_seq Temporal.Future sv pseq (wm_\<alpha> - 1) = sv"
proof -
  let ?gas = "get_anti_sequence Temporal.Future pseq (beta_tp sv) (wm_\<alpha> - 1)"
  have "?gas = sequence sv"
  proof (cases "Suc (wm_\<alpha> - 1) < beta_tp sv")
    case True
    have gas_eq: "?gas = beta_tp sv" using True by (simp add: get_anti_sequence_def)
    have "sequence sv = beta_tp sv"
    proof (rule ccontr)
      assume "sequence sv \<noteq> beta_tp sv"
      hence lt: "sequence sv < beta_tp sv" using bm by simp
      have "beta_tp sv - 1 \<in> {sequence sv ..< beta_tp sv}" using lt by auto
      hence "(proj v, beta_tp sv - 1) \<in> absent_below wm_\<alpha> ooov\<alpha>" using run by blast
      hence "beta_tp sv - 1 < wm_\<alpha>" by (simp add: absent_below_def)
      hence "beta_tp sv \<le> wm_\<alpha>" using lt by linarith
      thus False using True wpos by (cases wm_\<alpha>) auto
    qed
    thus ?thesis using gas_eq by simp
  next
    case sf: False
    have ble: "beta_tp sv \<le> wm_\<alpha>" using sf wpos by (cases wm_\<alpha>) auto
    have gle: "?gas \<le> sequence sv"
    proof (rule get_anti_sequence_Future_complete[OF sf])
      fix k assume a: "sequence sv \<le> k" and b: "k < beta_tp sv"
      have "(proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>" using run a b by auto
      thus "k \<notin> set pseq" using inv by (auto simp: absent_below_def)
    qed
    have gge: "sequence sv \<le> ?gas"
    proof (cases "sequence sv = 0")
      case True thus ?thesis by simp
    next
      case False
      hence pos: "0 < sequence sv" by simp
      show ?thesis
      proof (rule ccontr)
        assume "\<not> sequence sv \<le> ?gas"
        hence glt: "?gas < sequence sv" by simp
        have lt: "sequence sv - 1 < beta_tp sv" using pos bm by linarith
        have ge: "?gas \<le> sequence sv - 1" using glt by linarith
        have "sequence sv - 1 \<notin> set pseq" by (rule get_anti_sequence_Future_no_break[OF ge lt])
        hence nA: "(proj v, sequence sv - 1) \<notin> ooov\<alpha>" using inv by simp
        have wmge: "wm_\<alpha> \<le> sequence sv - 1" using sm pos nA by (auto simp: absent_below_def)
        show False using wmge ble bm pos by linarith
      qed
    qed
    show ?thesis using gle gge by simp
  qed
  thus ?thesis by (cases sv) (simp add: anti_pseq_fn_seq_def)
qed

lemma anti_pseq_fn_sat_idem_fut:
  \<comment> \<open>active dual of anti_pseq_fn_seq_idem_fut: re-anti-sequencing an active Sat (Future) is the identity
     when its seq is already maximal.  anti_pseq_fn_sat takes min (seq s) gas at anchor lowest_tp s; the wf
     run [seq s, lowest_tp s) \<subseteq> absent_below + maximality pin gas = seq s.  (wm_\<alpha> > 0 as for the parked case.)\<close>
  assumes run: "\<forall>k\<in>{seq s ..< lowest_tp s}. (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>"
      and bm:  "seq s \<le> lowest_tp s"
      and sm:  "seq s = 0 \<or> (proj v, seq s - 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>"
      and inv: "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and wpos: "0 < wm_\<alpha>"
  shows "anti_pseq_fn_sat Temporal.Future s pseq (wm_\<alpha> - 1) = s"
proof -
  let ?gas = "get_anti_sequence Temporal.Future pseq (lowest_tp s) (wm_\<alpha> - 1)"
  have "?gas = seq s"
  proof (cases "Suc (wm_\<alpha> - 1) < lowest_tp s")
    case True
    have gas_eq: "?gas = lowest_tp s" using True by (simp add: get_anti_sequence_def)
    have "seq s = lowest_tp s"
    proof (rule ccontr)
      assume "seq s \<noteq> lowest_tp s"
      hence lt: "seq s < lowest_tp s" using bm by simp
      have "lowest_tp s - 1 \<in> {seq s ..< lowest_tp s}" using lt by auto
      hence "(proj v, lowest_tp s - 1) \<in> absent_below wm_\<alpha> ooov\<alpha>" using run by blast
      hence "lowest_tp s - 1 < wm_\<alpha>" by (simp add: absent_below_def)
      hence "lowest_tp s \<le> wm_\<alpha>" using lt by linarith
      thus False using True wpos by (cases wm_\<alpha>) auto
    qed
    thus ?thesis using gas_eq by simp
  next
    case sf: False
    have ble: "lowest_tp s \<le> wm_\<alpha>" using sf wpos by (cases wm_\<alpha>) auto
    have gle: "?gas \<le> seq s"
    proof (rule get_anti_sequence_Future_complete[OF sf])
      fix k assume a: "seq s \<le> k" and b: "k < lowest_tp s"
      have "(proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>" using run a b by auto
      thus "k \<notin> set pseq" using inv by (auto simp: absent_below_def)
    qed
    have gge: "seq s \<le> ?gas"
    proof (cases "seq s = 0")
      case True thus ?thesis by simp
    next
      case False
      hence pos: "0 < seq s" by simp
      show ?thesis
      proof (rule ccontr)
        assume "\<not> seq s \<le> ?gas"
        hence glt: "?gas < seq s" by simp
        have lt: "seq s - 1 < lowest_tp s" using pos bm by linarith
        have ge: "?gas \<le> seq s - 1" using glt by linarith
        have "seq s - 1 \<notin> set pseq" by (rule get_anti_sequence_Future_no_break[OF ge lt])
        hence nA: "(proj v, seq s - 1) \<notin> ooov\<alpha>" using inv by simp
        have wmge: "wm_\<alpha> \<le> seq s - 1" using sm pos nA by (auto simp: absent_below_def)
        show False using wmge ble bm pos by linarith
      qed
    qed
    show ?thesis using gle gge by simp
  qed
  thus ?thesis by (cases s) (simp add: anti_pseq_fn_sat_def)
qed

lemma neg_reanti_idem_live_fut:
  \<comment> \<open>Future dual of neg_reanti_idem_live@NegSince1747: re-anti-sequencing every sat in a wf+maximal cell is
     the identity, so neg_comp_res reduces to update_sats_time on the UNCHANGED cell.  (wm_\<alpha> > 0; the
     wm_\<alpha> = 0 case is degenerate \<dash> absent_below empty \<dash> and handled trivially by the caller.)\<close>
  assumes wf:   "wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v sats"
      and amax: "active_seq_maximal_fut proj (absent_below wm_\<alpha> ooov\<alpha>) v sats"
      and pmax: "parked_seq_maximal_fut proj (absent_below wm_\<alpha> ooov\<alpha>) v sats"
      and inv:  "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and wpos: "0 < wm_\<alpha>"
  shows "Sats (map (\<lambda>s. anti_pseq_fn_sat Temporal.Future s pseq (wm_\<alpha> - 1)) (active sats))
              (map (\<lambda>sv. anti_pseq_fn_seq Temporal.Future sv pseq (wm_\<alpha> - 1)) (parked sats)) = sats"
proof -
  have A: "map (\<lambda>s. anti_pseq_fn_sat Temporal.Future s pseq (wm_\<alpha> - 1)) (active sats) = active sats"
  proof (rule map_idI)
    fix s assume s: "s \<in> set (active sats)"
    have wfs: "wf_Sat_fut proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v s" using wf s unfolding wf_Sats_fut_live_def by blast
    have pre: "wf_Sat_pre Temporal.Future proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v s" using wfs by (rule wf_Sat_fut_imp_pre)
    have run: "\<forall>k\<in>{seq s ..< lowest_tp s}. (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>" using pre by (simp add: wf_Sat_pre_def)
    have bm: "seq s \<le> lowest_tp s" using pre by (auto simp: wf_Sat_pre_def)
    have sm: "seq s = 0 \<or> (proj v, seq s - 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>" using amax s unfolding active_seq_maximal_fut_def by blast
    show "anti_pseq_fn_sat Temporal.Future s pseq (wm_\<alpha> - 1) = s" by (rule anti_pseq_fn_sat_idem_fut[where proj=proj and v=v, OF run bm sm inv wpos])
  qed
  have P: "map (\<lambda>sv. anti_pseq_fn_seq Temporal.Future sv pseq (wm_\<alpha> - 1)) (parked sats) = parked sats"
  proof (rule map_idI)
    fix sv assume sv: "sv \<in> set (parked sats)"
    have run: "\<forall>k\<in>{sequence sv ..< beta_tp sv}. (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>" using wf sv unfolding wf_Sats_fut_live_def by blast
    have bm: "sequence sv \<le> beta_tp sv" using pmax sv unfolding parked_seq_maximal_fut_def by blast
    have sm: "sequence sv = 0 \<or> (proj v, sequence sv - 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>" using pmax sv unfolding parked_seq_maximal_fut_def by blast
    show "anti_pseq_fn_seq Temporal.Future sv pseq (wm_\<alpha> - 1) = sv" by (rule anti_pseq_fn_seq_idem_fut[where proj=proj and v=v, OF run bm sm inv wpos])
  qed
  show ?thesis using A P by (cases sats) simp
qed

lemma update_time_parked'_ready_live_fut:
  \<comment> \<open>live (wf_Sats_fut_live) variant of update_time_parked'_ready_fut@Until10660 \<dash> uses only the parked
     run + beta\<in>ooov_\<beta> conjuncts, which are identical in wf_Sats_fut_live.\<close>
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
  \<comment> \<open>live (wf_Sats_fut_live) variant of update_sats_time_seqmax_fut@Until12066 \<dash> wf used ONLY for the parked
     readiness via update_time_parked'_ready_live_fut; the split/apply seqmax lemmas are wf-free.\<close>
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

lemma compute_neg_sat_Inr_seqmax_fut:
  \<comment> \<open>the active sat from compute_neg_sat (Future) has seq = the absence-run-bottom, which is maximal
     (seq-1 is an \<alpha>-break or 0), so seq \<notin> the confirmed-absence set.\<close>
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
  \<comment> \<open>the parked Seq from compute_neg_sat (Future): sequence = run-bottom \<le> beta_tp = i, and maximal.\<close>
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
  \<comment> \<open>Future deep seqmax geometry: the sat freshly built by insert_neg_beta_in_sats (Future) over the
     absence-run-bottom preserves sats_maximal_fut.  Inr \<rightarrow> insert_into_active + the shared Future producer
     insert_into_active_inner_seqmax_fut; Inl \<rightarrow> insert_into_parked.  Mirror of @NegSince5282.\<close>
  assumes invlive: "set pseq = {j. (proj v, j) \<in> ooov\<alpha> \<and> live_tp m I obs j}"
    and amax: "\<forall>s\<in>set (active sats). seq s = 0 \<or> (proj v, seq s - 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>"
    and pmax: "\<forall>s\<in>set (parked sats). sequence s \<le> beta_tp s \<and> (sequence s = 0 \<or> (proj v, sequence s - 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>)"
    and wfobs: "wf_obs_seq obs"
    and livei: "live_tp m I obs i"
  shows "(\<forall>s\<in>set (active (fst (insert_neg_beta_in_sats sats Temporal.Future i I obs (get_anti_sequence Temporal.Future pseq i (wm_\<alpha> - 1))))). seq s = 0 \<or> (proj v, seq s - 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>)
       \<and> (\<forall>s\<in>set (parked (fst (insert_neg_beta_in_sats sats Temporal.Future i I obs (get_anti_sequence Temporal.Future pseq i (wm_\<alpha> - 1))))). sequence s \<le> beta_tp s \<and> (sequence s = 0 \<or> (proj v, sequence s - 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>))"
proof -
  have inv': "\<forall>k\<in>set pseq. (proj v, k) \<in> ooov\<alpha>" using invlive by auto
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

lemma insert_neg_beta_seqmax_gc_fut:
  \<comment> \<open>k=2 Val producer (GC, Future): insert_neg_beta preserves sats_maximal_fut.  Mapping bookkeeping over
     insert_neg_beta_in_sats_seqmax_gc_fut; dual of insert_neg_beta_seqmax_gc@NegSince5340 with the _fut form.\<close>
  assumes wf: "wf_negi_gc Temporal.Future m wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
    and sm: "sats_maximal_fut proj (absent_below wm_\<alpha> ooov\<alpha>) sats_seqs"
    and wm\<beta>: "wm_\<beta> \<le> i"
    and mle: "m \<le> wm_\<beta>"
  shows "sats_maximal_fut proj (absent_below wm_\<alpha> ooov\<alpha>) (fst (insert_neg_beta Temporal.Future (proj v) v i I obs (wm_\<alpha> - 1) sats_seqs))"
proof -
  have livei: "live_tp m I obs i" using mle wm\<beta> by (simp add: live_tp_ge)
  from wf[unfolded wf_negi_gc_def] have Sobs: "wf_obs_seq obs" by blast
  from wf[unfolded wf_negi_gc_def] have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
          (if Temporal.Future = Temporal.Past then wf_Sats_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key sats else wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key sats)
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i} = {}"
    by meson
  show ?thesis
  proof (cases "sats_seqs (proj v)")
    case None
    obtain s' outp where ibs: "insert_neg_beta_in_sats (Sats [] []) Temporal.Future i I obs (get_anti_sequence Temporal.Future [] i (wm_\<alpha> - 1)) = (s', outp)" by fastforce
    have res: "fst (insert_neg_beta Temporal.Future (proj v) v i I obs (wm_\<alpha> - 1) sats_seqs) = sats_seqs(proj v \<mapsto> (Map.empty(v \<mapsto> s'), []))"
      using None ibs by (simp add: insert_neg_beta_def Let_def case_prod_beta)
    have pinv: "set ([]::nat list) = {j. (proj v, j) \<in> ooov\<alpha> \<and> live_tp m I obs j}" using None PKin[rule_format, of "proj v" v] by simp
    have base: "(\<forall>s\<in>set (active (fst (insert_neg_beta_in_sats (Sats [] []) Temporal.Future i I obs (get_anti_sequence Temporal.Future [] i (wm_\<alpha> - 1))))). seq s = 0 \<or> (proj v, seq s - 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>) \<and> (\<forall>s\<in>set (parked (fst (insert_neg_beta_in_sats (Sats [] []) Temporal.Future i I obs (get_anti_sequence Temporal.Future [] i (wm_\<alpha> - 1))))). sequence s \<le> beta_tp s \<and> (sequence s = 0 \<or> (proj v, sequence s - 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>))"
      by (rule insert_neg_beta_in_sats_seqmax_gc_fut[where proj=proj and v=v and ooov\<alpha>=ooov\<alpha> and m=m and sats="Sats [] []", OF pinv _ _ Sobs livei]; simp)
    hence s'max: "(\<forall>s\<in>set (active s'). seq s = 0 \<or> (proj v, seq s - 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>) \<and> (\<forall>s\<in>set (parked s'). sequence s \<le> beta_tp s \<and> (sequence s = 0 \<or> (proj v, sequence s - 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>))" using ibs by simp
    show ?thesis unfolding res sats_maximal_fut_def
    proof (intro allI impI)
      fix \<alpha>k inn pq \<beta>k sts
      assume a: "(sats_seqs(proj v \<mapsto> (Map.empty(v \<mapsto> s'), []))) \<alpha>k = Some (inn, pq)" and b: "inn \<beta>k = Some sts"
      show "active_seq_maximal_fut proj (absent_below wm_\<alpha> ooov\<alpha>) \<beta>k sts \<and> parked_seq_maximal_fut proj (absent_below wm_\<alpha> ooov\<alpha>) \<beta>k sts"
      proof (cases "\<alpha>k = proj v")
        case True
        hence "inn = Map.empty(v \<mapsto> s')" using a by simp
        hence "\<beta>k = v \<and> sts = s'" using b by (auto split: if_splits)
        thus ?thesis using s'max by (auto simp: active_seq_maximal_fut_def parked_seq_maximal_fut_def)
      next
        case False
        hence "sats_seqs \<alpha>k = Some (inn, pq)" using a by simp
        thus ?thesis using sm b by (auto simp: sats_maximal_fut_def)
      qed
    qed
  next
    case (Some ip)
    obtain inner0 pseq0 where ip: "ip = (inner0, pseq0)" by (cases ip)
    have spv: "sats_seqs (proj v) = Some (inner0, pseq0)" using Some ip by simp
    define s0 where "s0 = (case inner0 v of None \<Rightarrow> Sats [] [] | Some s \<Rightarrow> s)"
    obtain s' outp where ibs: "insert_neg_beta_in_sats s0 Temporal.Future i I obs (get_anti_sequence Temporal.Future pseq0 i (wm_\<alpha> - 1)) = (s', outp)" by fastforce
    have res: "fst (insert_neg_beta Temporal.Future (proj v) v i I obs (wm_\<alpha> - 1) sats_seqs) = sats_seqs(proj v \<mapsto> (inner0(v \<mapsto> s'), pseq0))"
      using spv ibs by (simp add: insert_neg_beta_def Let_def case_prod_beta s0_def)
    have invlive: "set pseq0 = {j. (proj v, j) \<in> ooov\<alpha> \<and> live_tp m I obs j}" using PKin[rule_format, of "proj v" v] spv by simp
    have inmax: "active_seq_maximal_fut proj (absent_below wm_\<alpha> ooov\<alpha>) v s0 \<and> parked_seq_maximal_fut proj (absent_below wm_\<alpha> ooov\<alpha>) v s0"
    proof (cases "inner0 v")
      case None thus ?thesis by (simp add: s0_def active_seq_maximal_fut_def parked_seq_maximal_fut_def)
    next
      case (Some s) thus ?thesis using sm spv by (auto simp: s0_def sats_maximal_fut_def)
    qed
    have amax: "\<forall>s\<in>set (active s0). seq s = 0 \<or> (proj v, seq s - 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>" using inmax by (simp add: active_seq_maximal_fut_def)
    have pmax: "\<forall>s\<in>set (parked s0). sequence s \<le> beta_tp s \<and> (sequence s = 0 \<or> (proj v, sequence s - 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>)" using inmax by (simp add: parked_seq_maximal_fut_def)
    have base: "(\<forall>s\<in>set (active (fst (insert_neg_beta_in_sats s0 Temporal.Future i I obs (get_anti_sequence Temporal.Future pseq0 i (wm_\<alpha> - 1))))). seq s = 0 \<or> (proj v, seq s - 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>) \<and> (\<forall>s\<in>set (parked (fst (insert_neg_beta_in_sats s0 Temporal.Future i I obs (get_anti_sequence Temporal.Future pseq0 i (wm_\<alpha> - 1))))). sequence s \<le> beta_tp s \<and> (sequence s = 0 \<or> (proj v, sequence s - 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>))"
      by (rule insert_neg_beta_in_sats_seqmax_gc_fut[where proj=proj and v=v and ooov\<alpha>=ooov\<alpha> and m=m and sats=s0, OF invlive amax pmax Sobs livei])
    hence s'max: "(\<forall>s\<in>set (active s'). seq s = 0 \<or> (proj v, seq s - 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>) \<and> (\<forall>s\<in>set (parked s'). sequence s \<le> beta_tp s \<and> (sequence s = 0 \<or> (proj v, sequence s - 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>))" using ibs by simp
    show ?thesis unfolding res sats_maximal_fut_def
    proof (intro allI impI)
      fix \<alpha>k inn pq \<beta>k sts
      assume a: "(sats_seqs(proj v \<mapsto> (inner0(v \<mapsto> s'), pseq0))) \<alpha>k = Some (inn, pq)" and b: "inn \<beta>k = Some sts"
      show "active_seq_maximal_fut proj (absent_below wm_\<alpha> ooov\<alpha>) \<beta>k sts \<and> parked_seq_maximal_fut proj (absent_below wm_\<alpha> ooov\<alpha>) \<beta>k sts"
      proof (cases "\<alpha>k = proj v")
        case True
        hence ieq: "inn = inner0(v \<mapsto> s')" using a by simp
        show ?thesis
        proof (cases "\<beta>k = v")
          case True thus ?thesis using ieq b s'max by (auto simp: active_seq_maximal_fut_def parked_seq_maximal_fut_def)
        next
          case False
          hence "inner0 \<beta>k = Some sts" using ieq b by simp
          thus ?thesis using sm spv by (auto simp: sats_maximal_fut_def)
        qed
      next
        case False
        hence "sats_seqs \<alpha>k = Some (inn, pq)" using a by simp
        thus ?thesis using sm b by (auto simp: sats_maximal_fut_def)
      qed
    qed
  qed
qed

lemma insert_neg_beta_out_gc_fut:
  \<comment> \<open>Future dual of insert_neg_beta_out_gc@NegSince5119. STUB. (output SET = NEGUNTIL delta; the
     valid_outputs index lower bound at wm_until_op is a capstone concern, not here.)\<close>
  assumes wf: "wf_negi_gc Temporal.Future m wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
      and wm: "wm_\<beta> \<le> i"
      and mle: "m \<le> wm_\<beta>"
      and exFr: "0 < m \<Longrightarrow> snd (approximate_ts m obs) = enat (fst (approximate_ts m obs))"
  shows "set (map (\<lambda>m. output.Val m (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) (snd (insert_neg_beta Temporal.Future (proj v) v i I obs (f 1 - 1) sats_seqs)))
       = (\<lambda>(w, m). output.Val m (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)) `
           (NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> (insert (v, i) ooov\<beta>) - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)"
  sorry

lemma neg_until_op_step_Val_max_gc:
  \<comment> \<open>Val step (dual of neg_since_op_step_Val_max_gc@NegSince5470): k=1 \<alpha>-break (NEGUNTIL anti-mono \<Rightarrow> empty
     delta), k=2 \<beta>-insert (NEGUNTIL delta).  Assembles the proven _fut leaves (k=1) + the (a) stubs (k=2).\<close>
  assumes wf:  "wf_negi_gc Temporal.Future m wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
      and sm:  "sats_maximal_fut proj (absent_below wm_\<alpha> ooov\<alpha>) sats_seqs"
      and wm:  "if k = 1 then wm_\<alpha> \<le> i else wm_\<beta> \<le> i"
      and mlea: "m \<le> wm_\<alpha>"
      and mleb: "m \<le> wm_\<beta>"
      and exFr: "0 < m \<Longrightarrow> snd (approximate_ts m obs) = enat (fst (approximate_ts m obs))"
      and len: "length v = length (attrs k)"
      and st:  "step (neg_until_op f proj I obs attrs back_index sats_seqs) (input.Val k i v) = (out, M)"
  shows "\<exists>back_index' sats_seqs'. M = neg_until_op f proj I obs attrs back_index' sats_seqs' \<and>
     wf_negi_gc Temporal.Future m wm_\<alpha> wm_\<beta> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
       (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<alpha> \<beta> f proj I obs attrs back_index' sats_seqs' \<and>
     sats_maximal_fut proj (absent_below wm_\<alpha> ooov\<alpha>) sats_seqs' \<and>
     set out = (\<lambda>(v, i). output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) ` (if k = 1 then NEGUNTIL I obs attrs wm_\<alpha> (insert (v, i) ooov\<alpha>) ooov\<beta> - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta> else NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> (insert (v, i) ooov\<beta>) - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)"
proof (cases "k = 1")
  case True
  have Meq: "M = neg_until_op f proj I obs attrs (back_index_add_\<alpha> v back_index) (insert_neg_alpha v i obs I (back_index_add_\<alpha> v back_index) sats_seqs)"
    and outeq: "out = []" using st True by (simp_all add: Let_def)
  have wm1: "wm_\<alpha> \<le> i" using wm True by simp
  have wf': "wf_negi_gc Temporal.Future m wm_\<alpha> wm_\<beta> (insert (v, i) ooov\<alpha>) ooov\<beta> \<alpha> \<beta> f proj I obs attrs (back_index_add_\<alpha> v back_index) (insert_neg_alpha v i obs I (back_index_add_\<alpha> v back_index) sats_seqs)"
    by (rule wf_negi_gc_insert_neg_alpha_fut[OF wf wm1 mlea])
  have max': "sats_maximal_fut proj (absent_below wm_\<alpha> ooov\<alpha>) (insert_neg_alpha v i obs I (back_index_add_\<alpha> v back_index) sats_seqs)"
    by (rule insert_neg_alpha_seqmax_fut[OF sm])
  have del: "NEGUNTIL I obs attrs wm_\<alpha> (insert (v, i) ooov\<alpha>) ooov\<beta> - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta> = {}"
    using NEGUNTIL_insert_\<alpha>_subset by blast
  show ?thesis using Meq wf' max' outeq del True
    by (auto intro!: exI[where x="back_index_add_\<alpha> v back_index"] exI[where x="insert_neg_alpha v i obs I (back_index_add_\<alpha> v back_index) sats_seqs"])
next
  case False
  hence k2: "k = 2" by (rule not1_2_eq_2)
  obtain ss' outp where ib: "insert_neg_beta Temporal.Future (proj v) v i I obs (f 1 - 1) sats_seqs = (ss', outp)"
    by (cases "insert_neg_beta Temporal.Future (proj v) v i I obs (f 1 - 1) sats_seqs") auto
  have S1: "f 1 = wm_\<alpha>" using wf[unfolded wf_negi_gc_def] by blast
  have Meq: "M = neg_until_op f proj I obs attrs (back_index_add_\<beta> (proj v) v back_index) ss'"
    and outeq: "out = map (\<lambda>m. output.Val m (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) outp"
    using st False k2 ib by (simp_all add: Let_def case_prod_beta)
  have wm2: "wm_\<beta> \<le> i" using wm False by simp
  have e: "ss' = fst (insert_neg_beta Temporal.Future (proj v) v i I obs (f 1 - 1) sats_seqs)" using ib by simp
  have e2: "ss' = fst (insert_neg_beta Temporal.Future (proj v) v i I obs (wm_\<alpha> - 1) sats_seqs)" using e S1 by simp
  have op: "outp = snd (insert_neg_beta Temporal.Future (proj v) v i I obs (f 1 - 1) sats_seqs)" using ib by simp
  have wf': "wf_negi_gc Temporal.Future m wm_\<alpha> wm_\<beta> ooov\<alpha> (insert (v, i) ooov\<beta>) \<alpha> \<beta> f proj I obs attrs (back_index_add_\<beta> (proj v) v back_index) ss'"
    unfolding e by (rule wf_negi_gc_insert_neg_beta_fut[OF wf wm2 mleb])
  have max': "sats_maximal_fut proj (absent_below wm_\<alpha> ooov\<alpha>) ss'"
    unfolding e2 by (rule insert_neg_beta_seqmax_gc_fut[OF wf sm wm2 mleb])
  have outeq': "set out = (\<lambda>(w, m). output.Val m (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)) ` (NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> (insert (v, i) ooov\<beta>) - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)"
    unfolding outeq op by (rule insert_neg_beta_out_gc_fut[OF wf wm2 mleb exFr])
  show ?thesis using Meq wf' max' outeq' False
    by (auto intro!: exI[where x="back_index_add_\<beta> (proj v) v back_index"] exI[where x=ss'] simp: case_prod_beta cong: image_cong)
qed

lemma neg_until_op_step_Adv_max_unified_gc:
  \<comment> \<open>Adv step (dual of neg_since_op_step_Adv_max_unified_gc@NegSince5670): EXTEND (k=1 neg_compute_results
     Future) + CLEAN (clean_up_temporal Future, via (b) clean_up_temporal_preserves_wf_negi_gc_fut) + the
     Adv watermark at wm_until_op.  STUB \<dash> pins the capstone Adv-case interface.\<close>
  assumes wf: "wf_negi_gc Temporal.Future (wm_until_op I obs (min wm_\<alpha> wm_\<beta>) - 1) wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
      and sm: "sats_maximal_fut proj (absent_below wm_\<alpha> ooov\<alpha>) sats_seqs"
      and wm_gt: "if k = 1 then wm_\<alpha> < i else wm_\<beta> < i"
      and exFr: "0 < wm_until_op I obs (min wm_\<alpha> wm_\<beta>) - 1 \<Longrightarrow> snd (approximate_ts (wm_until_op I obs (min wm_\<alpha> wm_\<beta>) - 1) obs) = enat (fst (approximate_ts (wm_until_op I obs (min wm_\<alpha> wm_\<beta>) - 1) obs))"
      and st: "step (neg_until_op f proj I obs attrs back_index sats_seqs) (input.Adv k i) = (out, M)"
  shows "\<exists>back_index' sats_seqs' vout. M = neg_until_op (f(k := i)) proj I obs attrs back_index' sats_seqs' \<and>
     wf_negi_gc Temporal.Future (wm_until_op I obs (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>)) - 1) (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>) ooov\<alpha> ooov\<beta> \<alpha> \<beta> (f(k := i)) proj I obs attrs back_index' sats_seqs' \<and>
     sats_maximal_fut proj (absent_below (if k = 1 then i else wm_\<alpha>) ooov\<alpha>) sats_seqs' \<and>
     out = vout @ (if wm_until_op I obs (min wm_\<alpha> wm_\<beta>) < wm_until_op I obs (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>)) then [output.Adv (wm_until_op I obs (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>)))] else []) \<and>
     set vout = (\<lambda>(v, mm). output.Val mm (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) ` (NEGUNTIL I obs attrs (if k = 1 then i else wm_\<alpha>) ooov\<alpha> ooov\<beta> - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>) \<and>
     (\<forall>x\<in>set vout. \<exists>e w. x = output.Val e w)"
  sorry

\<comment> \<open>=== TS/Adv-extend neg_compute_results Future leaves (duals) \<dash> STUBBED.  Same forward sat-geometry
   family as the (a) \<beta>-insert leaves (heart = wf_Sats_fut_live from the absence-run). ===\<close>
lemma wf_negi_gc_neg_compute_results_fut:
  \<comment> \<open>Future dual of wf_negi_gc_neg_compute_results@NegSince2250. STUB.\<close>
  assumes wf:     "wf_negi_gc Temporal.Future m wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and seqmax: "\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow> active_seq_maximal_fut proj (absent_below wm_\<alpha> ooov\<alpha>) \<beta>_key sats"
      and pseqmax: "\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow> parked_seq_maximal_fut proj (absent_below wm_\<alpha> ooov\<alpha>) \<beta>_key sats"
      and exJ:    "\<And>j. j < m \<Longrightarrow> snd (approximate_ts j obs) = enat (fst (approximate_ts j obs))"
      and exFr:   "0 < m \<Longrightarrow> snd (approximate_ts m obs) = enat (fst (approximate_ts m obs))"
  shows "wf_negi_gc Temporal.Future m wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs' attrs back_index
           (fst (neg_compute_results Temporal.Future tp obs' I (wm_\<alpha> - 1) back_index sats_seqs))"
  sorry

lemma negsats_maximal_neg_compute_results_gc_fut:
  \<comment> \<open>Future dual of negsats_maximal_neg_compute_results_gc@NegSince3757. STUB.\<close>
  assumes wf:     "wf_negi_gc Temporal.Future m wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and seqmax: "\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow> active_seq_maximal_fut proj (absent_below wm_\<alpha> ooov\<alpha>) \<beta>_key sats"
      and pseqmax: "\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow> parked_seq_maximal_fut proj (absent_below wm_\<alpha> ooov\<alpha>) \<beta>_key sats"
      and exJ:    "\<And>j. j < m \<Longrightarrow> snd (approximate_ts j obs) = enat (fst (approximate_ts j obs))"
      and exFr:   "0 < m \<Longrightarrow> snd (approximate_ts m obs) = enat (fst (approximate_ts m obs))"
  shows "sats_maximal_fut proj (absent_below wm_\<alpha> ooov\<alpha>) (fst (neg_compute_results Temporal.Future tp obs' I (wm_\<alpha> - 1) back_index sats_seqs))"
  sorry

lemma neg_compute_results_out_gc_fut:
  \<comment> \<open>Future dual of neg_compute_results_out_gc@NegSince3235. STUB.\<close>
  assumes wf: "wf_negi_gc Temporal.Future m wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
      and obs': "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and seqmax: "\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow> active_seq_maximal_fut proj (absent_below wm_\<alpha> ooov\<alpha>) \<beta>_key sats"
      and pseqmax: "\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow> parked_seq_maximal_fut proj (absent_below wm_\<alpha> ooov\<alpha>) \<beta>_key sats"
      and exJ:    "\<And>j. j < m \<Longrightarrow> snd (approximate_ts j obs) = enat (fst (approximate_ts j obs))"
      and exFr:   "0 < m \<Longrightarrow> snd (approximate_ts m obs) = enat (fst (approximate_ts m obs))"
  shows "set (List.maps (\<lambda>(w, is). map (\<lambda>mm. output.Val mm w) is) (snd (neg_compute_results Temporal.Future tp obs' I (wm_\<alpha> - 1) back_index sats_seqs)))
       = (\<lambda>(w, mm). output.Val mm w) ` (NEGUNTIL I obs' attrs wm_\<alpha> ooov\<alpha> ooov\<beta> - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)"
  sorry

\<comment> \<open>relativised (GC) high-level NegUntil invariant: Future dual of \<open>wf_negsince_gc\<close> \<dash> \<open>wf_negi_gc Future\<close>
   at the GC frontier \<open>min wm - 1\<close>, with the FUTURE sat-maximality conjuncts (\<open>seq s - 1\<close>, \<open>sequence s \<le> beta_tp s\<close>)
   from \<open>wf_neguntil\<close>.  STUB scaffolding (top-down): proofs of the wiring helpers/capstone deferred.\<close>
definition "wf_neguntil_gc \<pi> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs \<longleftrightarrow>
  wf_negi_gc Temporal.Future (wm_until_op I obs (min (wm \<pi> \<alpha>) (wm \<pi> \<beta>)) - 1) (wm \<pi> \<alpha>) (wm \<pi> \<beta>) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)
          \<alpha> \<beta> f proj I obs attrs back_index sats_seqs \<and>
  (\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow>
      (\<forall>s\<in>set (active sats). seq s = 0 \<or> (proj \<beta>_key, seq s - 1) \<notin> absent_below (wm \<pi> \<alpha>) (oooverdicts \<pi> \<alpha>))
    \<and> (\<forall>s\<in>set (parked sats). sequence s \<le> beta_tp s \<and> (sequence s = 0 \<or> (proj \<beta>_key, sequence s - 1) \<notin> absent_below (wm \<pi> \<alpha>) (oooverdicts \<pi> \<alpha>)))) \<and>
  (\<forall>k t. ooo\<tau> \<pi> k = Some t \<longrightarrow> find (inside_tp k) obs = Some (Literal k t)) \<and>
  (\<forall>k t. find (inside_tp k) obs = Some (Literal k t) \<longrightarrow> ooo\<tau> \<pi> k = Some t) \<and>
  (\<forall>k. approximate_ts k obs = oooTsInterval \<pi> k)"

\<comment> \<open>OPERATOR CAPSTONE (STUB).  HYBRID: gc-state preservation + NEGUNTIL output-delta + sats_maximal_fut
   from \<open>neg_since_op_steps_gc\<close> (Future/NEGUNTIL/sats_maximal_fut subs); valid_outputs/valid_Adv at the
   operator future-watermark \<open>wm_until_op I obs (min wm)\<close> from \<open>until_op_steps_strong\<close>.
   Adv case = EXTEND (\<open>neg_compute_results Future\<close>) then clean (\<open>clean_up_temporal Future\<close>).\<close>
lemma neg_until_op_steps_gc:
  "wf_negi_gc Temporal.Future (wm_until_op I obs (min wm_\<alpha> wm_\<beta>) - 1) wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs \<and> sats_maximal_fut proj (absent_below wm_\<alpha> ooov\<alpha>) sats_seqs \<Longrightarrow>
   valid_inputs f attrs is \<Longrightarrow> valid_ts f obs is \<Longrightarrow>
   steps (neg_until_op f proj I obs attrs back_index sats_seqs) is = (out, M) \<Longrightarrow>
   (\<forall>p < min wm_\<alpha> wm_\<beta>. \<exists>t. find (inside_tp p) obs = Some (Literal p t)) \<Longrightarrow>
   (\<forall>(v, j)\<in>ooov\<beta>. length v = length (attrs 2)) \<Longrightarrow>
   valid_outputs (wm_until_op I obs (min wm_\<alpha> wm_\<beta>)) (length (sane_union (attrs 1) (attrs 2))) out \<and>
   (\<exists>f' back_index' sats_seqs' obs'. M = neg_until_op f' proj I obs' attrs back_index' sats_seqs' \<and>
     wf_negi_gc Temporal.Future
       (wm_until_op I obs' (min (Max (insert wm_\<alpha> {i. input.Adv 1 i \<in> set is})) (Max (insert wm_\<beta> {i. input.Adv 2 i \<in> set is}))) - 1)
       (Max (insert wm_\<alpha> {i. input.Adv 1 i \<in> set is}))
       (Max (insert wm_\<beta> {i. input.Adv 2 i \<in> set is}))
       (ooov\<alpha> \<union> {(v, i). input.Val 1 i v \<in> set is})
       (ooov\<beta> \<union> {(v, i). input.Val 2 i v \<in> set is}) \<alpha> \<beta> f' proj I obs' attrs back_index' sats_seqs' \<and>
     {(v, i). output.Val i v \<in> set out} =
       (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) `
       (NEGUNTIL I obs' attrs (Max (insert wm_\<alpha> {i. input.Adv 1 i \<in> set is}))
            (ooov\<alpha> \<union> {(v,i). input.Val 1 i v \<in> set is}) (ooov\<beta> \<union> {(v,i). input.Val 2 i v \<in> set is}) -
        NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>) \<and>
     NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>
       \<subseteq> NEGUNTIL I obs' attrs (Max (insert wm_\<alpha> {i. input.Adv 1 i \<in> set is}))
            (ooov\<alpha> \<union> {(v, i). input.Val 1 i v \<in> set is}) (ooov\<beta> \<union> {(v, i). input.Val 2 i v \<in> set is}) \<and>
     obs' = obs_after obs is \<and>
     sats_maximal_fut proj (absent_below (Max (insert wm_\<alpha> {i. input.Adv 1 i \<in> set is})) (ooov\<alpha> \<union> {(v, i). input.Val 1 i v \<in> set is})) sats_seqs') \<and>
   valid_Adv {i. output.Adv i \<in> set out} (wm_until_op I obs (min wm_\<alpha> wm_\<beta>))
       (wm_until_op I (obs_after obs is) (min (Max (insert wm_\<alpha> {i. input.Adv 1 i \<in> set is})) (Max (insert wm_\<beta> {i. input.Adv 2 i \<in> set is}))))"
proof (induct f attrs "is" arbitrary: out M wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> obs back_index sats_seqs rule: valid_inputs.induct)
  case (1 f attrs)
  from "1.prems"(4) have o: "out = []" "M = neg_until_op f proj I obs attrs back_index sats_seqs" by auto
  show ?case using o "1.prems"(1)
    by (auto intro!: exI[where x=f] exI[where x=back_index] exI[where x=sats_seqs] exI[where x=obs] simp: valid_Adv_def)
next
  case (2 f attrs k i v "is")
    have wf2: "wf_negi_gc Temporal.Future (wm_until_op I obs (min wm_\<alpha> wm_\<beta>) - 1) wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs" using "2.prems"(1) by simp
    have sm2: "sats_maximal_fut proj (absent_below wm_\<alpha> ooov\<alpha>) sats_seqs" using "2.prems"(1) by simp
    from "2.prems"(2) have fki: "f k \<le> i" and lenv: "length v = length (attrs k)" and vis: "valid_inputs f attrs is" by auto
    have wmf2: "f 1 = wm_\<alpha>" "f 2 = wm_\<beta>" using wf2 by (simp_all add: wf_negi_gc_def)
    have wm: "if k = 1 then wm_\<alpha> \<le> i else wm_\<beta> \<le> i" using fki wmf2 by (cases "k = 1") (auto dest!: not1_2_eq_2)
    have wfobs2: "wf_obs_seq obs" using wf2 by (simp add: wf_negi_gc_def)
    have wmle: "wm_until_op I obs (min wm_\<alpha> wm_\<beta>) \<le> min wm_\<alpha> wm_\<beta>" by (rule wm_until_op_le_arg[OF wfobs2])
    have mlea: "wm_until_op I obs (min wm_\<alpha> wm_\<beta>) - 1 \<le> wm_\<alpha>" using wmle min.cobounded1[of wm_\<alpha> wm_\<beta>] by linarith
    have mleb: "wm_until_op I obs (min wm_\<alpha> wm_\<beta>) - 1 \<le> wm_\<beta>" using wmle min.cobounded2[of wm_\<alpha> wm_\<beta>] by linarith
    have exFr: "0 < wm_until_op I obs (min wm_\<alpha> wm_\<beta>) - 1 \<Longrightarrow> snd (approximate_ts (wm_until_op I obs (min wm_\<alpha> wm_\<beta>) - 1) obs) = enat (fst (approximate_ts (wm_until_op I obs (min wm_\<alpha> wm_\<beta>) - 1) obs))"
    proof -
      assume "0 < wm_until_op I obs (min wm_\<alpha> wm_\<beta>) - 1"
      hence "wm_until_op I obs (min wm_\<alpha> wm_\<beta>) - 1 < min wm_\<alpha> wm_\<beta>" using wmle by linarith
      thus ?thesis by (rule compl_imp_exact[OF "2.prems"(5)])
    qed
    obtain out_v M_v where sv: "step (neg_until_op f proj I obs attrs back_index sats_seqs) (input.Val k i v) = (out_v, M_v)" by fastforce
    obtain bi' ss' where Mv: "M_v = neg_until_op f proj I obs attrs bi' ss'"
      and wf': "wf_negi_gc Temporal.Future (wm_until_op I obs (min wm_\<alpha> wm_\<beta>) - 1) wm_\<alpha> wm_\<beta> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<alpha> \<beta> f proj I obs attrs bi' ss'"
      and max': "sats_maximal_fut proj (absent_below wm_\<alpha> ooov\<alpha>) ss'"
      and outv: "set out_v = (\<lambda>(v, i). output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) ` (if k = 1 then NEGUNTIL I obs attrs wm_\<alpha> (insert (v, i) ooov\<alpha>) ooov\<beta> - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta> else NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> (insert (v, i) ooov\<beta>) - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)"
      using neg_until_op_step_Val_max_gc[OF wf2 sm2 wm mlea mleb exFr lenv sv] by blast
    obtain o_r M_r where sr: "steps (neg_until_op f proj I obs attrs bi' ss') is = (o_r, M_r)" by fastforce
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
    have max'': "sats_maximal_fut proj (absent_below wm_\<alpha> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)) ss'" using max' abeq by simp
    note IH = 2(1)[OF conjI[OF wf' max''] vis vts sr compl2 D2']
    from IH have vo_r: "valid_outputs (wm_until_op I obs (min wm_\<alpha> wm_\<beta>)) (length (sane_union (attrs 1) (attrs 2))) o_r"
      and adv_r: "valid_Adv {ia. output.Adv ia \<in> set o_r} (wm_until_op I obs (min wm_\<alpha> wm_\<beta>)) (wm_until_op I (obs_after obs is) (min (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set is})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set is}))))" by auto
    from IH obtain f'' bi'' ss'' obs'' where Mr_eq: "M_r = neg_until_op f'' proj I obs'' attrs bi'' ss''"
      and wf_i: "wf_negi_gc Temporal.Future (wm_until_op I obs'' (min (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set is})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set is}))) - 1) (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set is})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set is})) ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). input.Val 1 m w \<in> set is}) ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). input.Val 2 m w \<in> set is}) \<alpha> \<beta> f'' proj I obs'' attrs bi'' ss''"
      and val_i: "{(w, m). output.Val m w \<in> set o_r} = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) ` (NEGUNTIL I obs'' attrs (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set is})) ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). input.Val 1 m w \<in> set is}) ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). input.Val 2 m w \<in> set is}) - NEGUNTIL I obs attrs wm_\<alpha> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>))"
      and mono_i: "NEGUNTIL I obs attrs wm_\<alpha> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<subseteq> NEGUNTIL I obs'' attrs (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set is})) ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). input.Val 1 m w \<in> set is}) ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). input.Val 2 m w \<in> set is})"
      and obsp: "obs'' = obs_after obs is"
      and sm_i: "sats_maximal_fut proj (absent_below (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set is})) ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). input.Val 1 m w \<in> set is})) ss''" by blast
    have advset: "{ia. input.Adv 1 ia \<in> set (input.Val k i v # is)} = {ia. input.Adv 1 ia \<in> set is}"
                 "{ia. input.Adv 2 ia \<in> set (input.Val k i v # is)} = {ia. input.Adv 2 ia \<in> set is}" by auto
    have union\<alpha>: "ooov\<alpha> \<union> {(w, m). input.Val 1 m w \<in> set (input.Val k i v # is)} = (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). input.Val 1 m w \<in> set is}"
      by (cases "k = 1") auto
    have union\<beta>: "ooov\<beta> \<union> {(w, m). input.Val 2 m w \<in> set (input.Val k i v # is)} = (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). input.Val 2 m w \<in> set is}"
      by (cases "k = 1") (auto dest!: not1_2_eq_2)
    have obsafter: "obs_after obs (input.Val k i v # is) = obs_after obs is" by simp
    have BsubA: "NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta> \<subseteq> NEGUNTIL I obs attrs wm_\<alpha> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>)"
    proof (cases "k = 1")
      case True
      have wi: "wm_\<alpha> \<le> i" using wm True by simp
      have "NEGUNTIL I obs attrs wm_\<alpha> (insert (v, i) ooov\<alpha>) ooov\<beta> = NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>" by (rule NEGUNTIL_insert_\<alpha>_frontier[OF wi])
      thus ?thesis using True by simp
    next
      case False
      have "ooov\<beta> \<subseteq> insert (v, i) ooov\<beta>" by auto
      hence "NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta> \<subseteq> NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> (insert (v, i) ooov\<beta>)" by (rule NEGUNTIL_mono_\<beta>)
      thus ?thesis using False by simp
    qed
    have deltaeq: "(if k = 1 then NEGUNTIL I obs attrs wm_\<alpha> (insert (v, i) ooov\<alpha>) ooov\<beta> - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta> else NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> (insert (v, i) ooov\<beta>) - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>) = NEGUNTIL I obs attrs wm_\<alpha> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>"
      by (cases "k = 1") auto
    have valout_v: "{(w, m). output.Val m w \<in> set out_v} = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) ` (NEGUNTIL I obs attrs wm_\<alpha> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)"
      unfolding outv deltaeq by (fastforce simp: image_iff split: prod.splits)
    have allvals: "\<forall>x\<in>set out_v. \<exists>w e. x = output.Val e w" using outv by (auto simp: image_iff split: prod.splits)
    have telescope: "{(w, m). output.Val m w \<in> set out} = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) ` (NEGUNTIL I obs'' attrs (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set is})) ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). input.Val 1 m w \<in> set is}) ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). input.Val 2 m w \<in> set is}) - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)"
    proof -
      have un: "(NEGUNTIL I obs attrs wm_\<alpha> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>) \<union> (NEGUNTIL I obs'' attrs (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set is})) ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). input.Val 1 m w \<in> set is}) ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). input.Val 2 m w \<in> set is}) - NEGUNTIL I obs attrs wm_\<alpha> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>)) = NEGUNTIL I obs'' attrs (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set is})) ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). input.Val 1 m w \<in> set is}) ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). input.Val 2 m w \<in> set is}) - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>"
        using BsubA mono_i by blast
      have "{(w, m). output.Val m w \<in> set out} = {(w, m). output.Val m w \<in> set out_v} \<union> {(w, m). output.Val m w \<in> set o_r}"
        unfolding outM(1) by auto
      also have "... = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) ` ((NEGUNTIL I obs attrs wm_\<alpha> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>) \<union> (NEGUNTIL I obs'' attrs (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set is})) ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). input.Val 1 m w \<in> set is}) ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). input.Val 2 m w \<in> set is}) - NEGUNTIL I obs attrs wm_\<alpha> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>)))"
        by (simp add: valout_v val_i image_Un)
      finally show ?thesis unfolding un .
    qed
    show ?case
    proof (intro conjI)
      have voa: "valid_outputs (wm_until_op I obs (min wm_\<alpha> wm_\<beta>)) (length (sane_union (attrs 1) (attrs 2))) out_v"
      proof (rule valid_outputs_all_Val, intro ballI)
        fix x assume xin: "x \<in> set out_v"
        then obtain w m where xeq: "x = output.Val m w" using outv by (auto simp: image_iff split: prod.splits)
        have vmem: "output.Val m w \<in> set out_v" using xin xeq by simp
        have "(w, m) \<in> (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) ` (NEGUNTIL I obs attrs wm_\<alpha> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)"
        proof -
          have "(w, m) \<in> {(w, m). output.Val m w \<in> set out_v}" using vmem by simp
          thus ?thesis using valout_v by blast
        qed
        then obtain w' where mem: "(w', m) \<in> NEGUNTIL I obs attrs wm_\<alpha> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>"
          and weq: "w = perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w'" by auto
        have wj: "wm_until_op I obs (min wm_\<alpha> wm_\<beta>) \<le> m"
        proof (cases "k = 1")
          case True
          have wi: "wm_\<alpha> \<le> i" using wm True by simp
          have inset: "(w', m) \<in> NEGUNTIL I obs attrs wm_\<alpha> (insert (v, i) ooov\<alpha>) ooov\<beta> - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>" using mem True by simp
          have "NEGUNTIL I obs attrs wm_\<alpha> (insert (v, i) ooov\<alpha>) ooov\<beta> = NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>" by (rule NEGUNTIL_insert_\<alpha>_frontier[OF wi])
          hence "NEGUNTIL I obs attrs wm_\<alpha> (insert (v, i) ooov\<alpha>) ooov\<beta> - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta> = {}" by simp
          thus ?thesis using inset by auto
        next
          case False
          have memB: "(w', m) \<in> NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> (insert (v, i) ooov\<beta>) - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>" using mem False by simp
          have wmbi: "wm_\<beta> \<le> i" using wm False by simp
          have minle: "min wm_\<alpha> wm_\<beta> \<le> i" using wmbi min.cobounded2[of wm_\<alpha> wm_\<beta>] by linarith
          show ?thesis by (rule NEGUNTIL_Binsert_delta_wm[OF wfobs2 memB minle])
        qed
        have "length w = length (sane_union (attrs 1) (attrs 2))" using weq by simp
        thus "\<exists>ia va. x = output.Val ia va \<and> wm_until_op I obs (min wm_\<alpha> wm_\<beta>) \<le> ia \<and> length va = length (sane_union (attrs 1) (attrs 2))" using xeq wj by auto
      qed
      show "valid_outputs (wm_until_op I obs (min wm_\<alpha> wm_\<beta>)) (length (sane_union (attrs 1) (attrs 2))) out"
        unfolding outM(1) by (rule valid_outputs_append[OF voa vo_r allvals])
    next
      show "\<exists>f' back_index' sats_seqs' obs'. M = neg_until_op f' proj I obs' attrs back_index' sats_seqs' \<and>
         wf_negi_gc Temporal.Future (wm_until_op I obs' (min (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Val k i v # is)})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Val k i v # is)}))) - 1) (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Val k i v # is)})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Val k i v # is)})) (ooov\<alpha> \<union> {(w, m). input.Val 1 m w \<in> set (input.Val k i v # is)}) (ooov\<beta> \<union> {(w, m). input.Val 2 m w \<in> set (input.Val k i v # is)}) \<alpha> \<beta> f' proj I obs' attrs back_index' sats_seqs' \<and>
         {(w, m). output.Val m w \<in> set out} = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) ` (NEGUNTIL I obs' attrs (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Val k i v # is)})) (ooov\<alpha> \<union> {(w, m). input.Val 1 m w \<in> set (input.Val k i v # is)}) (ooov\<beta> \<union> {(w, m). input.Val 2 m w \<in> set (input.Val k i v # is)}) - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>) \<and>
         NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta> \<subseteq> NEGUNTIL I obs' attrs (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Val k i v # is)})) (ooov\<alpha> \<union> {(w, m). input.Val 1 m w \<in> set (input.Val k i v # is)}) (ooov\<beta> \<union> {(w, m). input.Val 2 m w \<in> set (input.Val k i v # is)}) \<and>
         obs' = obs_after obs (input.Val k i v # is) \<and>
         sats_maximal_fut proj (absent_below (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Val k i v # is)})) (ooov\<alpha> \<union> {(w, m). input.Val 1 m w \<in> set (input.Val k i v # is)})) sats_seqs'"
      proof (intro exI[where x=f''] exI[where x=bi''] exI[where x=ss''] exI[where x=obs''] conjI)
        show "M = neg_until_op f'' proj I obs'' attrs bi'' ss''" using outM(2) Mr_eq by simp
        show "wf_negi_gc Temporal.Future (wm_until_op I obs'' (min (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Val k i v # is)})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Val k i v # is)}))) - 1) (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Val k i v # is)})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Val k i v # is)})) (ooov\<alpha> \<union> {(w, m). input.Val 1 m w \<in> set (input.Val k i v # is)}) (ooov\<beta> \<union> {(w, m). input.Val 2 m w \<in> set (input.Val k i v # is)}) \<alpha> \<beta> f'' proj I obs'' attrs bi'' ss''"
          using wf_i unfolding advset union\<alpha> union\<beta> by simp
        show "{(w, m). output.Val m w \<in> set out} = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) ` (NEGUNTIL I obs'' attrs (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Val k i v # is)})) (ooov\<alpha> \<union> {(w, m). input.Val 1 m w \<in> set (input.Val k i v # is)}) (ooov\<beta> \<union> {(w, m). input.Val 2 m w \<in> set (input.Val k i v # is)}) - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)"
          using telescope unfolding advset union\<alpha> union\<beta> by simp
        show "NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta> \<subseteq> NEGUNTIL I obs'' attrs (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Val k i v # is)})) (ooov\<alpha> \<union> {(w, m). input.Val 1 m w \<in> set (input.Val k i v # is)}) (ooov\<beta> \<union> {(w, m). input.Val 2 m w \<in> set (input.Val k i v # is)})"
          using BsubA mono_i unfolding advset union\<alpha> union\<beta> by blast
        show "obs'' = obs_after obs (input.Val k i v # is)" using obsp by simp
        show "sats_maximal_fut proj (absent_below (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Val k i v # is)})) (ooov\<alpha> \<union> {(w, m). input.Val 1 m w \<in> set (input.Val k i v # is)})) ss''"
          using sm_i unfolding advset union\<alpha> by simp
      qed
    next
      show "valid_Adv {ia. output.Adv ia \<in> set out} (wm_until_op I obs (min wm_\<alpha> wm_\<beta>)) (wm_until_op I (obs_after obs (input.Val k i v # is)) (min (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Val k i v # is)})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Val k i v # is)}))))"
      proof -
        have "{ia. output.Adv ia \<in> set out} = {ia. output.Adv ia \<in> set o_r}" unfolding outM(1) using allvals by auto
        thus ?thesis using adv_r unfolding advset obsafter by simp
      qed
    qed
next
  case (3 f attrs k i "is")
    have wf3: "wf_negi_gc Temporal.Future (wm_until_op I obs (min wm_\<alpha> wm_\<beta>) - 1) wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs" using "3.prems"(1) by simp
    have sm3: "sats_maximal_fut proj (absent_below wm_\<alpha> ooov\<alpha>) sats_seqs" using "3.prems"(1) by simp
    have wfobs3: "wf_obs_seq obs" using wf3 by (simp add: wf_negi_gc_def)
    have wmle: "wm_until_op I obs (min wm_\<alpha> wm_\<beta>) \<le> min wm_\<alpha> wm_\<beta>" by (rule wm_until_op_le_arg[OF wfobs3])
    have wmf: "f 1 = wm_\<alpha>" "f 2 = wm_\<beta>" using wf3 by (simp_all add: wf_negi_gc_def)
    from "3.prems"(2) have ki: "f k < i" and vis: "valid_inputs (f(k := i)) attrs is" by auto
    have wm_gt: "if k = 1 then wm_\<alpha> < i else wm_\<beta> < i" using ki wmf by (cases "k = 1") (auto dest!: not1_2_eq_2)
    have wle: "wm_\<alpha> \<le> (if k = 1 then i else wm_\<alpha>)" "wm_\<beta> \<le> (if k = 2 then i else wm_\<beta>)" using wm_gt by (auto split: if_splits)
    have exFr: "0 < wm_until_op I obs (min wm_\<alpha> wm_\<beta>) - 1 \<Longrightarrow> snd (approximate_ts (wm_until_op I obs (min wm_\<alpha> wm_\<beta>) - 1) obs) = enat (fst (approximate_ts (wm_until_op I obs (min wm_\<alpha> wm_\<beta>) - 1) obs))"
    proof -
      assume "0 < wm_until_op I obs (min wm_\<alpha> wm_\<beta>) - 1"
      hence "wm_until_op I obs (min wm_\<alpha> wm_\<beta>) - 1 < min wm_\<alpha> wm_\<beta>" using wmle by linarith
      thus ?thesis by (rule compl_imp_exact[OF "3.prems"(5)])
    qed
    obtain out_a M_a where sa: "step (neg_until_op f proj I obs attrs back_index sats_seqs) (input.Adv k i) = (out_a, M_a)" by fastforce
    from neg_until_op_step_Adv_max_unified_gc[OF wf3 sm3 wm_gt exFr sa] obtain bi_a ss_a vout where
        Ma: "M_a = neg_until_op (f(k := i)) proj I obs attrs bi_a ss_a"
      and wfa: "wf_negi_gc Temporal.Future (wm_until_op I obs (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>)) - 1) (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>) ooov\<alpha> ooov\<beta> \<alpha> \<beta> (f(k := i)) proj I obs attrs bi_a ss_a"
      and maxa: "sats_maximal_fut proj (absent_below (if k = 1 then i else wm_\<alpha>) ooov\<alpha>) ss_a"
      and outa: "out_a = vout @ (if wm_until_op I obs (min wm_\<alpha> wm_\<beta>) < wm_until_op I obs (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>)) then [output.Adv (wm_until_op I obs (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>)))] else [])"
      and setvout: "set vout = (\<lambda>(v, mm). output.Val mm (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) ` (NEGUNTIL I obs attrs (if k = 1 then i else wm_\<alpha>) ooov\<alpha> ooov\<beta> - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)"
      and allvout: "\<forall>x\<in>set vout. \<exists>e w. x = output.Val e w" by blast
    obtain oi Mi where si: "steps (neg_until_op (f(k := i)) proj I obs attrs bi_a ss_a) is = (oi, Mi)" by fastforce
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
    from IH have vo_i: "valid_outputs (wm_until_op I obs (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>))) (length (sane_union (attrs 1) (attrs 2))) oi"
      and adv_i: "valid_Adv {ia. output.Adv ia \<in> set oi} (wm_until_op I obs (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>))) (wm_until_op I (obs_after obs is) (min (Max (insert (if k = 1 then i else wm_\<alpha>) {ia. input.Adv 1 ia \<in> set is})) (Max (insert (if k = 2 then i else wm_\<beta>) {ia. input.Adv 2 ia \<in> set is}))))" by auto
    from IH obtain f'' bi' ss' obs' where Mi_eq: "Mi = neg_until_op f'' proj I obs' attrs bi' ss'"
      and wf_i: "wf_negi_gc Temporal.Future (wm_until_op I obs' (min (Max (insert (if k = 1 then i else wm_\<alpha>) {ia. input.Adv 1 ia \<in> set is})) (Max (insert (if k = 2 then i else wm_\<beta>) {ia. input.Adv 2 ia \<in> set is}))) - 1) (Max (insert (if k = 1 then i else wm_\<alpha>) {ia. input.Adv 1 ia \<in> set is})) (Max (insert (if k = 2 then i else wm_\<beta>) {ia. input.Adv 2 ia \<in> set is})) (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set is}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set is}) \<alpha> \<beta> f'' proj I obs' attrs bi' ss'"
      and val_i: "{(v, ia). output.Val ia v \<in> set oi} = (\<lambda>(v, ia). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, ia)) ` (NEGUNTIL I obs' attrs (Max (insert (if k = 1 then i else wm_\<alpha>) {ia. input.Adv 1 ia \<in> set is})) (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set is}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set is}) - NEGUNTIL I obs attrs (if k = 1 then i else wm_\<alpha>) ooov\<alpha> ooov\<beta>)"
      and mono_i: "NEGUNTIL I obs attrs (if k = 1 then i else wm_\<alpha>) ooov\<alpha> ooov\<beta> \<subseteq> NEGUNTIL I obs' attrs (Max (insert (if k = 1 then i else wm_\<alpha>) {ia. input.Adv 1 ia \<in> set is})) (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set is}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set is})"
      and obsp: "obs' = obs_after obs is"
      and sm_i: "sats_maximal_fut proj (absent_below (Max (insert (if k = 1 then i else wm_\<alpha>) {ia. input.Adv 1 ia \<in> set is})) (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set is})) ss'" by blast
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
    have BsubA: "NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta> \<subseteq> NEGUNTIL I obs attrs (if k = 1 then i else wm_\<alpha>) ooov\<alpha> ooov\<beta>" by (rule NEGUNTIL_mono_\<alpha>f[OF wle(1)])
    have voutval: "valid_outputs (wm_until_op I obs (min wm_\<alpha> wm_\<beta>)) (length (sane_union (attrs 1) (attrs 2))) vout"
    proof (rule valid_outputs_all_Vals, intro ballI)
      fix x assume "x \<in> set vout"
      then obtain v mm where vm: "(v, mm) \<in> NEGUNTIL I obs attrs (if k = 1 then i else wm_\<alpha>) ooov\<alpha> ooov\<beta> - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>" and xe: "x = output.Val mm (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)" using setvout by auto
      have "wm_until_op I obs (min wm_\<alpha> wm_\<beta>) \<le> mm" by (rule NEGUNTIL_frontier_delta_wm[OF wfobs3 vm min.cobounded1])
      thus "\<exists>ia v'. x = output.Val ia v' \<and> wm_until_op I obs (min wm_\<alpha> wm_\<beta>) \<le> ia \<and> length v' = length (sane_union (attrs 1) (attrs 2))" using xe by simp
    qed
    have outvalset: "{(v, ia). output.Val ia v \<in> set vout} = (\<lambda>(v, ia). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, ia)) ` (NEGUNTIL I obs attrs (if k = 1 then i else wm_\<alpha>) ooov\<alpha> ooov\<beta> - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)"
      unfolding setvout by (fastforce simp: image_iff split: prod.splits)
    have advout_a: "{ia. output.Adv ia \<in> set out_a} = (if wm_until_op I obs (min wm_\<alpha> wm_\<beta>) < wm_until_op I obs (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>)) then {wm_until_op I obs (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>))} else {})"
      unfolding outa using allvout by (auto simp: image_iff)
    have stepAdv: "valid_Adv {ia. output.Adv ia \<in> set out_a} (wm_until_op I obs (min wm_\<alpha> wm_\<beta>)) (wm_until_op I obs (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>)))"
      unfolding advout_a using m01 by (cases "wm_until_op I obs (min wm_\<alpha> wm_\<beta>) < wm_until_op I obs (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>))") (auto simp: valid_Adv_def)
    show ?case
    proof (intro conjI)
      show "valid_outputs (wm_until_op I obs (min wm_\<alpha> wm_\<beta>)) (length (sane_union (attrs 1) (attrs 2))) out"
        unfolding outM(1) outa
      proof (cases "wm_until_op I obs (min wm_\<alpha> wm_\<beta>) < wm_until_op I obs (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>))")
        case True
        have advval: "valid_outputs (wm_until_op I obs (min wm_\<alpha> wm_\<beta>)) (length (sane_union (attrs 1) (attrs 2))) ([output.Adv (wm_until_op I obs (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>)))] @ oi)"
          using True vo_i by simp
        have "valid_outputs (wm_until_op I obs (min wm_\<alpha> wm_\<beta>)) (length (sane_union (attrs 1) (attrs 2))) (vout @ [output.Adv (wm_until_op I obs (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>)))] @ oi)"
          using voutval advval allvout by (auto intro!: valid_outputs_append)
        thus "valid_outputs (wm_until_op I obs (min wm_\<alpha> wm_\<beta>)) (length (sane_union (attrs 1) (attrs 2))) ((vout @ (if wm_until_op I obs (min wm_\<alpha> wm_\<beta>) < wm_until_op I obs (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>)) then [output.Adv (wm_until_op I obs (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>)))] else [])) @ oi)" using True by simp
      next
        case False
        have "valid_outputs (wm_until_op I obs (min wm_\<alpha> wm_\<beta>)) (length (sane_union (attrs 1) (attrs 2))) (vout @ oi)"
          using voutval voi0 allvout by (auto intro!: valid_outputs_append)
        thus "valid_outputs (wm_until_op I obs (min wm_\<alpha> wm_\<beta>)) (length (sane_union (attrs 1) (attrs 2))) ((vout @ (if wm_until_op I obs (min wm_\<alpha> wm_\<beta>) < wm_until_op I obs (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>)) then [output.Adv (wm_until_op I obs (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>)))] else [])) @ oi)" using False by simp
      qed
    next
      show "\<exists>f' back_index' sats_seqs' obs'. M = neg_until_op f' proj I obs' attrs back_index' sats_seqs' \<and>
         wf_negi_gc Temporal.Future (wm_until_op I obs' (min (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Adv k i # is)}))) - 1) (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Adv k i # is)})) (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.Adv k i # is)}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set (input.Adv k i # is)}) \<alpha> \<beta> f' proj I obs' attrs back_index' sats_seqs' \<and>
         {(v, ia). output.Val ia v \<in> set out} = (\<lambda>(v, ia). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, ia)) ` (NEGUNTIL I obs' attrs (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)})) (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.Adv k i # is)}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set (input.Adv k i # is)}) - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>) \<and>
         NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta> \<subseteq> NEGUNTIL I obs' attrs (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)})) (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.Adv k i # is)}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set (input.Adv k i # is)}) \<and>
         obs' = obs_after obs (input.Adv k i # is) \<and>
         sats_maximal_fut proj (absent_below (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)})) (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.Adv k i # is)})) sats_seqs'"
      proof (intro exI[where x=f''] exI[where x=bi'] exI[where x=ss'] exI[where x=obs'] conjI)
        show "M = neg_until_op f'' proj I obs' attrs bi' ss'" using outM(2) Mi_eq by simp
        show "wf_negi_gc Temporal.Future (wm_until_op I obs' (min (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Adv k i # is)}))) - 1) (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Adv k i # is)})) (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.Adv k i # is)}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set (input.Adv k i # is)}) \<alpha> \<beta> f'' proj I obs' attrs bi' ss'"
          using wf_i unfolding mxa mxb valset by simp
        show "{(v, ia). output.Val ia v \<in> set out} = (\<lambda>(v, ia). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, ia)) ` (NEGUNTIL I obs' attrs (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)})) (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.Adv k i # is)}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set (input.Adv k i # is)}) - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)"
        proof -
          have un: "(NEGUNTIL I obs attrs (if k = 1 then i else wm_\<alpha>) ooov\<alpha> ooov\<beta> - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>) \<union> (NEGUNTIL I obs' attrs (Max (insert (if k = 1 then i else wm_\<alpha>) {ia. input.Adv 1 ia \<in> set is})) (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set is}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set is}) - NEGUNTIL I obs attrs (if k = 1 then i else wm_\<alpha>) ooov\<alpha> ooov\<beta>) = NEGUNTIL I obs' attrs (Max (insert (if k = 1 then i else wm_\<alpha>) {ia. input.Adv 1 ia \<in> set is})) (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set is}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set is}) - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>" using BsubA mono_i by blast
          have "{(v, ia). output.Val ia v \<in> set out} = {(v, ia). output.Val ia v \<in> set vout} \<union> {(v, ia). output.Val ia v \<in> set oi}"
            unfolding outM(1) outa by (auto split: if_splits)
          also have "... = (\<lambda>(v, ia). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, ia)) ` ((NEGUNTIL I obs attrs (if k = 1 then i else wm_\<alpha>) ooov\<alpha> ooov\<beta> - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>) \<union> (NEGUNTIL I obs' attrs (Max (insert (if k = 1 then i else wm_\<alpha>) {ia. input.Adv 1 ia \<in> set is})) (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set is}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set is}) - NEGUNTIL I obs attrs (if k = 1 then i else wm_\<alpha>) ooov\<alpha> ooov\<beta>))"
            unfolding outvalset val_i by (simp add: image_Un)
          finally show ?thesis unfolding un mxa valset by simp
        qed
        show "NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta> \<subseteq> NEGUNTIL I obs' attrs (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)})) (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.Adv k i # is)}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set (input.Adv k i # is)})" using BsubA mono_i unfolding mxa valset by blast
        show "obs' = obs_after obs (input.Adv k i # is)" using obsp by simp
        show "sats_maximal_fut proj (absent_below (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)})) (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.Adv k i # is)})) ss'" using sm_i unfolding mxa valset by simp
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
    have wfobs: "wf_obs_seq obs" using "4.prems"(1) by (simp add: wf_negi_gc_def)
    have wfs4: "wf_negi_gc Temporal.Future (wm_until_op I obs (min wm_\<alpha> wm_\<beta>) - 1) wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs" using "4.prems"(1) by simp
    have wmle: "wm_until_op I obs (min wm_\<alpha> wm_\<beta>) \<le> min wm_\<alpha> wm_\<beta>" by (rule wm_until_op_le_arg[OF wfobs])
    have sm4: "sats_maximal_fut proj (absent_below wm_\<alpha> ooov\<alpha>) sats_seqs" using "4.prems"(1) by simp
    have sm4a: "\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow> active_seq_maximal_fut proj (absent_below wm_\<alpha> ooov\<alpha>) \<beta>_key sats" using sm4 by (auto simp: sats_maximal_fut_def)
    have sm4p: "\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow> parked_seq_maximal_fut proj (absent_below wm_\<alpha> ooov\<alpha>) \<beta>_key sats" using sm4 by (auto simp: sats_maximal_fut_def)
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
    obtain ss_t outp_t where it: "neg_compute_results Temporal.Future tp obs' I (f 1 - 1) back_index sats_seqs = (ss_t, outp_t)"
      by (cases "neg_compute_results Temporal.Future tp obs' I (f 1 - 1) back_index sats_seqs") auto
    have stu: "step (neg_until_op f proj I obs attrs back_index sats_seqs) (input.TS tp ts)
               = (List.maps (\<lambda>(v, is). map (\<lambda>j. output.Val j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) outp_t, neg_until_op f proj I obs' attrs back_index ss_t)"
      using it by (simp add: Let_def case_prod_beta obs'_def)
    obtain o_r M_r where sr: "steps (neg_until_op f proj I obs' attrs back_index ss_t) is = (o_r, M_r)" by fastforce
    have outM: "out = List.maps (\<lambda>(v, is). map (\<lambda>j. output.Val j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) outp_t @ o_r" "M = M_r"
      using "4.prems"(4) stu sr unfolding steps_Cons by (auto simp: split_beta)
    have e: "ss_t = fst (neg_compute_results Temporal.Future tp obs' I (wm_\<alpha> - 1) back_index sats_seqs)" using it S1 by simp
    have wf': "wf_negi_gc Temporal.Future (wm_until_op I obs (min wm_\<alpha> wm_\<beta>) - 1) wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs' attrs back_index ss_t"
      unfolding e by (rule wf_negi_gc_neg_compute_results_fut[OF wfs4 obs'_def notlit tslo tshi sm4a sm4p exJ exFr])
    have wfobs': "wf_obs_seq obs'" using wf' by (simp add: wf_negi_gc_def)
    have preqc: "\<And>p. p < min wm_\<alpha> wm_\<beta> \<Longrightarrow> approximate_ts p obs' = approximate_ts p obs"
    proof -
      fix p assume pw: "p < min wm_\<alpha> wm_\<beta>"
      have exact: "snd (approximate_ts p obs) = enat (fst (approximate_ts p obs))" by (rule compl_imp_exact[OF "4.prems"(5) pw])
      show "approximate_ts p obs' = approximate_ts p obs" unfolding obs'_def by (rule approximate_ts_insert_exact[OF wfobs notlit tslo tshi exact])
    qed
    have stab: "wm_until_op I obs (min wm_\<alpha> wm_\<beta>) = wm_until_op I obs' (min wm_\<alpha> wm_\<beta>)"
    proof (cases "min wm_\<alpha> wm_\<beta> = 0")
      case True thus ?thesis by (simp add: wm_until_op_def)
    next
      case False hence pos: "0 < min wm_\<alpha> wm_\<beta>" by simp
      show ?thesis by (rule wm_until_op_TS_stable[OF wfobs preqc pos])
    qed
    have wf'2: "wf_negi_gc Temporal.Future (wm_until_op I obs' (min wm_\<alpha> wm_\<beta>) - 1) wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs' attrs back_index ss_t"
      using wf' stab by simp
    have sm_t: "sats_maximal_fut proj (absent_below wm_\<alpha> ooov\<alpha>) ss_t"
      unfolding e by (rule negsats_maximal_neg_compute_results_gc_fut[OF wfs4 obs'_def notlit tslo tshi sm4a sm4p exJ exFr])
    have op: "outp_t = snd (neg_compute_results Temporal.Future tp obs' I (wm_\<alpha> - 1) back_index sats_seqs)" using it S1 by simp
    have outt: "set (List.maps (\<lambda>(v, is). map (\<lambda>j. output.Val j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) outp_t) = (\<lambda>(v, j). output.Val j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) ` (NEGUNTIL I obs' attrs wm_\<alpha> ooov\<alpha> ooov\<beta> - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)"
    proof -
      have base: "(\<lambda>(w, m). output.Val m w) ` {(w, m). \<exists>is. (w, is) \<in> set outp_t \<and> m \<in> set is}
                = (\<lambda>(w, m). output.Val m w) ` (NEGUNTIL I obs' attrs wm_\<alpha> ooov\<alpha> ooov\<beta> - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)"
        using neg_compute_results_out_gc_fut[OF wfs4 obs'_def notlit tslo tshi sm4a sm4p exJ exFr]
        unfolding op[symmetric] maps_Val_set[of "\<lambda>x. x"] .
      hence PD: "{(w, m). \<exists>is. (w, is) \<in> set outp_t \<and> m \<in> set is}
               = NEGUNTIL I obs' attrs wm_\<alpha> ooov\<alpha> ooov\<beta> - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>"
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
    note IH = 4(1)[OF conjI[OF wf'2 sm_t] vis vts' sr complTS "4.prems"(6)]
    from IH have vo_i0: "valid_outputs (wm_until_op I obs' (min wm_\<alpha> wm_\<beta>)) (length (sane_union (attrs 1) (attrs 2))) o_r"
      and adv_i0: "valid_Adv {ia. output.Adv ia \<in> set o_r} (wm_until_op I obs' (min wm_\<alpha> wm_\<beta>)) (wm_until_op I (obs_after obs' is) (min (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set is})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set is})))) " by auto
    have vo_i: "valid_outputs (wm_until_op I obs (min wm_\<alpha> wm_\<beta>)) (length (sane_union (attrs 1) (attrs 2))) o_r" using vo_i0 stab by simp
    have adv_i: "valid_Adv {ia. output.Adv ia \<in> set o_r} (wm_until_op I obs (min wm_\<alpha> wm_\<beta>)) (wm_until_op I (obs_after obs' is) (min (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set is})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set is}))))" using adv_i0 stab by simp
    from IH obtain f'' bi'' ss'' obs'' where Mr_eq: "M_r = neg_until_op f'' proj I obs'' attrs bi'' ss''"
      and wf_i: "wf_negi_gc Temporal.Future (wm_until_op I obs'' (min (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set is})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set is}))) - 1) (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set is})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set is})) (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set is}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set is}) \<alpha> \<beta> f'' proj I obs'' attrs bi'' ss''"
      and val_i: "{(v, ia). output.Val ia v \<in> set o_r} = (\<lambda>(v, ia). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, ia)) ` (NEGUNTIL I obs'' attrs (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set is})) (ooov\<alpha> \<union> {(v,ia). input.Val 1 ia v \<in> set is}) (ooov\<beta> \<union> {(v,ia). input.Val 2 ia v \<in> set is}) - NEGUNTIL I obs' attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)"
      and mono_i: "NEGUNTIL I obs' attrs wm_\<alpha> ooov\<alpha> ooov\<beta> \<subseteq> NEGUNTIL I obs'' attrs (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set is})) (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set is}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set is})"
      and obsp: "obs'' = obs_after obs' is"
      and sm_i: "sats_maximal_fut proj (absent_below (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set is})) (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set is})) ss''" by blast
    have BsubA: "NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta> \<subseteq> NEGUNTIL I obs' attrs wm_\<alpha> ooov\<alpha> ooov\<beta>"
      unfolding obs'_def by (rule NEGUNTIL_obs_mono[OF wfobs notlit tslo tshi])
    have obsafter_ts: "obs_after obs (input.TS tp ts # is) = obs_after obs' is" by (simp add: obs'_def)
    have advset: "{ia. input.Adv 1 ia \<in> set (input.TS tp ts # is)} = {ia. input.Adv 1 ia \<in> set is}"
                 "{ia. input.Adv 2 ia \<in> set (input.TS tp ts # is)} = {ia. input.Adv 2 ia \<in> set is}" by auto
    have valset: "{(v, ia). input.Val 1 ia v \<in> set (input.TS tp ts # is)} = {(v, ia). input.Val 1 ia v \<in> set is}"
                 "{(v, ia). input.Val 2 ia v \<in> set (input.TS tp ts # is)} = {(v, ia). input.Val 2 ia v \<in> set is}" by auto
    have valout_t: "{(v, ia). output.Val ia v \<in> set (List.maps (\<lambda>(v, is). map (\<lambda>j. output.Val j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) outp_t)} = (\<lambda>(v, ia). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, ia)) ` (NEGUNTIL I obs' attrs wm_\<alpha> ooov\<alpha> ooov\<beta> - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)"
      unfolding outt by (fastforce simp: image_iff split: prod.splits)
    have telescope: "{(v, ia). output.Val ia v \<in> set out} = (\<lambda>(v, ia). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, ia)) ` (NEGUNTIL I obs'' attrs (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set is})) (ooov\<alpha> \<union> {(v,ia). input.Val 1 ia v \<in> set is}) (ooov\<beta> \<union> {(v,ia). input.Val 2 ia v \<in> set is}) - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)"
    proof -
      have un: "(NEGUNTIL I obs' attrs wm_\<alpha> ooov\<alpha> ooov\<beta> - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>) \<union> (NEGUNTIL I obs'' attrs (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set is})) (ooov\<alpha> \<union> {(v,ia). input.Val 1 ia v \<in> set is}) (ooov\<beta> \<union> {(v,ia). input.Val 2 ia v \<in> set is}) - NEGUNTIL I obs' attrs wm_\<alpha> ooov\<alpha> ooov\<beta>) = NEGUNTIL I obs'' attrs (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set is})) (ooov\<alpha> \<union> {(v,ia). input.Val 1 ia v \<in> set is}) (ooov\<beta> \<union> {(v,ia). input.Val 2 ia v \<in> set is}) - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>"
        using BsubA mono_i by blast
      have "{(v, ia). output.Val ia v \<in> set out} = {(v, ia). output.Val ia v \<in> set (List.maps (\<lambda>(v, is). map (\<lambda>j. output.Val j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) outp_t)} \<union> {(v, ia). output.Val ia v \<in> set o_r}"
        unfolding outM(1) by auto
      also have "... = (\<lambda>(v, ia). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, ia)) ` ((NEGUNTIL I obs' attrs wm_\<alpha> ooov\<alpha> ooov\<beta> - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>) \<union> (NEGUNTIL I obs'' attrs (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set is})) (ooov\<alpha> \<union> {(v,ia). input.Val 1 ia v \<in> set is}) (ooov\<beta> \<union> {(v,ia). input.Val 2 ia v \<in> set is}) - NEGUNTIL I obs' attrs wm_\<alpha> ooov\<alpha> ooov\<beta>))"
        by (simp only: valout_t val_i image_Un)
      finally show ?thesis unfolding un .
    qed
    show ?case
    proof (intro conjI)
      have voa: "valid_outputs (wm_until_op I obs (min wm_\<alpha> wm_\<beta>)) (length (sane_union (attrs 1) (attrs 2))) (List.maps (\<lambda>(v, is). map (\<lambda>j. output.Val j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) outp_t)"
      proof (rule valid_outputs_all_Val, intro ballI)
        fix x assume xin: "x \<in> set (List.maps (\<lambda>(v, is). map (\<lambda>j. output.Val j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) outp_t)"
        then obtain v j where xeq: "x = output.Val j v" by auto
        have vmem: "output.Val j v \<in> set (List.maps (\<lambda>(v, is). map (\<lambda>j. output.Val j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) outp_t)" using xin xeq by simp
        have "(v, j) \<in> (\<lambda>(v, ia). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, ia)) ` (NEGUNTIL I obs' attrs wm_\<alpha> ooov\<alpha> ooov\<beta> - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)"
        proof -
          have "(v, j) \<in> {(v, ia). output.Val ia v \<in> set (List.maps (\<lambda>(v, is). map (\<lambda>j. output.Val j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) outp_t)}" using vmem by simp
          thus ?thesis using valout_t by blast
        qed
        then obtain v' where mem: "(v', j) \<in> NEGUNTIL I obs' attrs wm_\<alpha> ooov\<alpha> ooov\<beta> - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>"
          and veq: "v = perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v'" by auto
        have wj: "wm_until_op I obs (min wm_\<alpha> wm_\<beta>) \<le> j" by (rule NEGUNTIL_TS_delta_wm[OF wfobs wfobs' obs'_def notlit tslo tshi "4.prems"(5) stab mem])
        have "length v = length (sane_union (attrs 1) (attrs 2))" using veq by simp
        thus "\<exists>ia va. x = output.Val ia va \<and> wm_until_op I obs (min wm_\<alpha> wm_\<beta>) \<le> ia \<and> length va = length (sane_union (attrs 1) (attrs 2))" using xeq wj by auto
      qed
      have allvals: "\<forall>x\<in>set (List.maps (\<lambda>(v, is). map (\<lambda>j. output.Val j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) outp_t). \<exists>v e. x = output.Val e v" by auto
      show "valid_outputs (wm_until_op I obs (min wm_\<alpha> wm_\<beta>)) (length (sane_union (attrs 1) (attrs 2))) out"
        unfolding outM(1) by (rule valid_outputs_append[OF voa vo_i allvals])
    next
      show "\<exists>f' back_index' sats_seqs' obs'. M = neg_until_op f' proj I obs' attrs back_index' sats_seqs' \<and>
         wf_negi_gc Temporal.Future (wm_until_op I obs' (min (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.TS tp ts # is)})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.TS tp ts # is)}))) - 1) (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.TS tp ts # is)})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.TS tp ts # is)})) (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.TS tp ts # is)}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set (input.TS tp ts # is)}) \<alpha> \<beta> f' proj I obs' attrs back_index' sats_seqs' \<and>
         {(v, ia). output.Val ia v \<in> set out} = (\<lambda>(v, ia). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, ia)) ` (NEGUNTIL I obs' attrs (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.TS tp ts # is)})) (ooov\<alpha> \<union> {(v,ia). input.Val 1 ia v \<in> set (input.TS tp ts # is)}) (ooov\<beta> \<union> {(v,ia). input.Val 2 ia v \<in> set (input.TS tp ts # is)}) - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>) \<and>
         NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta> \<subseteq> NEGUNTIL I obs' attrs (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.TS tp ts # is)})) (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.TS tp ts # is)}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set (input.TS tp ts # is)}) \<and>
         obs' = obs_after obs (input.TS tp ts # is) \<and>
         sats_maximal_fut proj (absent_below (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.TS tp ts # is)})) (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.TS tp ts # is)})) sats_seqs'"
      proof (intro exI[where x=f''] exI[where x=bi''] exI[where x=ss''] exI[where x=obs''] conjI)
        show "M = neg_until_op f'' proj I obs'' attrs bi'' ss''" using outM(2) Mr_eq by simp
        show "wf_negi_gc Temporal.Future (wm_until_op I obs'' (min (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.TS tp ts # is)})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.TS tp ts # is)}))) - 1) (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.TS tp ts # is)})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.TS tp ts # is)})) (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.TS tp ts # is)}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set (input.TS tp ts # is)}) \<alpha> \<beta> f'' proj I obs'' attrs bi'' ss''"
          using wf_i unfolding advset valset by simp
        show "{(v, ia). output.Val ia v \<in> set out} = (\<lambda>(v, ia). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, ia)) ` (NEGUNTIL I obs'' attrs (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.TS tp ts # is)})) (ooov\<alpha> \<union> {(v,ia). input.Val 1 ia v \<in> set (input.TS tp ts # is)}) (ooov\<beta> \<union> {(v,ia). input.Val 2 ia v \<in> set (input.TS tp ts # is)}) - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)"
          using telescope unfolding valset by simp
        show "NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta> \<subseteq> NEGUNTIL I obs'' attrs (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.TS tp ts # is)})) (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.TS tp ts # is)}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set (input.TS tp ts # is)})"
          using BsubA mono_i unfolding valset by auto
        show "obs'' = obs_after obs (input.TS tp ts # is)" using obsp by (simp add: obs'_def)
        show "sats_maximal_fut proj (absent_below (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.TS tp ts # is)})) (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.TS tp ts # is)})) ss''"
          using sm_i unfolding advset valset by simp
      qed
    next
      show "valid_Adv {ia. output.Adv ia \<in> set out} (wm_until_op I obs (min wm_\<alpha> wm_\<beta>)) (wm_until_op I (obs_after obs (input.TS tp ts # is)) (min (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.TS tp ts # is)})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.TS tp ts # is)}))))"
      proof -
        have "{ia. output.Adv ia \<in> set out} = {ia. output.Adv ia \<in> set o_r}" unfolding outM(1) by auto
        thus ?thesis using adv_i unfolding advset obsafter_ts by simp
     qed
  qed
qed

\<comment> \<open>GC-wiring helpers (Future duals of wf_negi_gc_init / wf_negsince_gc_imp_* / wf_negsince_gc_repack):
   project onto neg_until_op_steps_gc's premises and repack its result.  STUB.\<close>
lemma wf_negi_gc_init_fut: "wf_neguntil_gc \<pi> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs \<Longrightarrow>
  wf_negi_gc Temporal.Future (wm_until_op I obs (min (wm \<pi> \<alpha>) (wm \<pi> \<beta>)) - 1) (wm \<pi> \<alpha>) (wm \<pi> \<beta>) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>) \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
  unfolding wf_neguntil_gc_def by blast

lemma wf_neguntil_gc_imp_sats_maximal: "wf_neguntil_gc \<pi> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs \<Longrightarrow>
  sats_maximal_fut proj (absent_below (wm \<pi> \<alpha>) (oooverdicts \<pi> \<alpha>)) sats_seqs"
  unfolding wf_neguntil_gc_def sats_maximal_fut_def active_seq_maximal_fut_def parked_seq_maximal_fut_def by blast

lemma wf_neguntil_gc_imp_obs_reflects: "wf_neguntil_gc \<pi> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs \<Longrightarrow> obs_reflects_trace \<pi> obs"
  unfolding wf_neguntil_gc_def obs_reflects_trace_def by blast

lemma wf_neguntil_gc_repack:
  assumes wfi: "wf_negi_gc Temporal.Future (wm_until_op I obs (min (wm \<pi> \<alpha>) (wm \<pi> \<beta>)) - 1) (wm \<pi> \<alpha>) (wm \<pi> \<beta>) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>) \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
      and sm: "sats_maximal_fut proj (absent_below (wm \<pi> \<alpha>) (oooverdicts \<pi> \<alpha>)) sats_seqs"
      and refl: "obs_reflects_trace \<pi> obs"
  shows "wf_neguntil_gc \<pi> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
  using wfi sm refl
  unfolding wf_neguntil_gc_def sats_maximal_fut_def active_seq_maximal_fut_def parked_seq_maximal_fut_def obs_reflects_trace_def
  by fast

\<comment> \<open>semantic bridge (Future dual of oooverdicts_NegSince_NEGSINCE): ooomon's NegUntil verdicts =
   perm-wrapped NEGUNTIL over the children's verdicts (NEGUNTIL carries the \<alpha>-frontier wm \<pi> \<alpha>).  STUB.\<close>
lemma oooverdicts_NegUntil_qualifies:
  \<comment> \<open>Future dual of oooverdicts_NegSince_qualifies@NegSince6263: NegSince's \<alpha>-ABSENCE chain argument
     (ooomon_cong contrapositive) over Until's FORWARD window (\<open>\<exists>j\<ge>i\<close>, \<open>mem(\<tau>'-\<tau>) I\<close>, \<open>{i..<j}\<close>, \<open>tp_qualifies I obs i j\<close>).\<close>
  assumes refl: "obs_reflects_trace \<pi> obs"
      and fv: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>"
  shows "oooverdicts \<pi> (NegUntil \<alpha> I \<beta>)
       = (\<lambda>(v, i). (perm_tuple (fv_tra \<beta>) (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) v, i)) `
         {(v, i). \<exists>j\<ge>i. (v, j) \<in> oooverdicts \<pi> \<beta>
            \<and> (\<forall>k\<in>{i..<j}. k < wm \<pi> \<alpha> \<and> (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<notin> oooverdicts \<pi> \<alpha>)
            \<and> tp_qualifies I obs i j}"
proof -
  have setsu: "set (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) = set (fv_tra \<beta>)" using fv by (auto simp: sane_union_def)
  have set\<alpha>\<beta>: "set (fv_tra \<alpha>) \<subseteq> set (fv_tra \<beta>)" using fv by simp
  have subsu: "set (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) \<subseteq> set (fv_tra \<beta>)" using setsu by simp
  have fvNU: "fv_tra (NegUntil \<alpha> I \<beta>) = sane_union (fv_tra \<alpha>) (fv_tra \<beta>)" by (simp add: fv_tra_def)
  show ?thesis
  proof (intro equalityI subsetI)
    fix x assume "x \<in> oooverdicts \<pi> (NegUntil \<alpha> I \<beta>)"
    then obtain w i where xeq: "x = (map (the \<circ> w) (fv_tra (NegUntil \<alpha> I \<beta>)), i)"
      and mon: "ooomon \<pi> w i (NegUntil \<alpha> I \<beta>)" and dm: "FV_tra (NegUntil \<alpha> I \<beta>) \<subseteq> dom w"
      unfolding oooverdicts_def by blast
    have dm\<beta>: "FV_tra \<beta> \<subseteq> dom w" and dm\<alpha>: "FV_tra \<alpha> \<subseteq> dom w" using dm fv by auto
    from mon obtain j where ji: "i \<le> j"
      and win: "\<forall>\<tau> \<tau>'. ooolower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> oooupper \<pi> i \<longrightarrow> ooolower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> oooupper \<pi> j \<longrightarrow> mem (\<tau>' - \<tau>) I"
      and mon\<beta>: "ooomon \<pi> w j \<beta>" and chain: "\<forall>k \<in> {i ..< j}. k < wm \<pi> \<alpha> \<and> \<not> ooomon \<pi> w k \<alpha>" by auto
    define v where "v = map (the \<circ> w) (fv_tra \<beta>)"
    have v\<beta>: "(v, j) \<in> oooverdicts \<pi> \<beta>" unfolding oooverdicts_def v_def using mon\<beta> dm\<beta> by blast
    have permv: "perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v = map (the \<circ> w) (fv_tra \<alpha>)"
      unfolding v_def by (rule perm_tuple_restrict[OF set\<alpha>\<beta>])
    have chain': "\<forall>k\<in>{i..<j}. k < wm \<pi> \<alpha> \<and> (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<notin> oooverdicts \<pi> \<alpha>"
    proof (intro ballI)
      fix k assume kin: "k \<in> {i..<j}"
      have klt: "k < wm \<pi> \<alpha>" using chain kin by auto
      have nmon: "\<not> ooomon \<pi> w k \<alpha>" using chain kin by auto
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
    have q: "tp_qualifies I obs i j" using tp_qualifies_window[OF refl] win by blast
    have permu: "perm_tuple (fv_tra \<beta>) (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) v = map (the \<circ> w) (fv_tra (NegUntil \<alpha> I \<beta>))"
      unfolding v_def fvNU by (rule perm_tuple_restrict[OF subsu])
    show "x \<in> (\<lambda>(v, i). (perm_tuple (fv_tra \<beta>) (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) v, i)) ` {(v, i). \<exists>j\<ge>i. (v, j) \<in> oooverdicts \<pi> \<beta>
            \<and> (\<forall>k\<in>{i..<j}. k < wm \<pi> \<alpha> \<and> (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<notin> oooverdicts \<pi> \<alpha>)
            \<and> tp_qualifies I obs i j}"
      unfolding xeq using ji v\<beta> chain' q permu by (auto intro!: image_eqI[of _ _ "(v, i)"])
  next
    fix x assume "x \<in> (\<lambda>(v, i). (perm_tuple (fv_tra \<beta>) (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) v, i)) ` {(v, i). \<exists>j\<ge>i. (v, j) \<in> oooverdicts \<pi> \<beta>
            \<and> (\<forall>k\<in>{i..<j}. k < wm \<pi> \<alpha> \<and> (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<notin> oooverdicts \<pi> \<alpha>)
            \<and> tp_qualifies I obs i j}"
    then obtain v i j where xeq: "x = (perm_tuple (fv_tra \<beta>) (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) v, i)"
      and ji: "i \<le> j" and v\<beta>: "(v, j) \<in> oooverdicts \<pi> \<beta>"
      and chain: "\<forall>k\<in>{i..<j}. k < wm \<pi> \<alpha> \<and> (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<notin> oooverdicts \<pi> \<alpha>"
      and q: "tp_qualifies I obs i j" by auto
    from v\<beta> obtain w' where veq: "v = map (the \<circ> w') (fv_tra \<beta>)"
      and mon\<beta>: "ooomon \<pi> w' j \<beta>" and dm\<beta>: "FV_tra \<beta> \<subseteq> dom w'"
      unfolding oooverdicts_def by blast
    have dm\<alpha>: "FV_tra \<alpha> \<subseteq> dom w'" using dm\<beta> fv by auto
    have permv: "perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v = map (the \<circ> w') (fv_tra \<alpha>)"
      unfolding veq by (rule perm_tuple_restrict[OF set\<alpha>\<beta>])
    have chainw: "\<forall>k \<in> {i ..< j}. k < wm \<pi> \<alpha> \<and> \<not> ooomon \<pi> w' k \<alpha>"
    proof (intro ballI)
      fix k assume kin: "k \<in> {i ..< j}"
      have klt: "k < wm \<pi> \<alpha>" using chain kin by auto
      have nin: "(perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<notin> oooverdicts \<pi> \<alpha>" using chain kin by auto
      have "\<not> ooomon \<pi> w' k \<alpha>"
      proof
        assume "ooomon \<pi> w' k \<alpha>"
        hence "(map (the \<circ> w') (fv_tra \<alpha>), k) \<in> oooverdicts \<pi> \<alpha>"
          unfolding oooverdicts_def using dm\<alpha> by blast
        thus False using nin permv by simp
      qed
      thus "k < wm \<pi> \<alpha> \<and> \<not> ooomon \<pi> w' k \<alpha>" using klt by blast
    qed
    have win: "\<forall>\<tau> \<tau>'. ooolower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> oooupper \<pi> i \<longrightarrow> ooolower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> oooupper \<pi> j \<longrightarrow> mem (\<tau>' - \<tau>) I"
      using tp_qualifies_window[OF refl] q by blast
    have mon: "ooomon \<pi> w' i (NegUntil \<alpha> I \<beta>)" using ji win mon\<beta> chainw by auto
    have dmNU: "FV_tra (NegUntil \<alpha> I \<beta>) \<subseteq> dom w'" using dm\<beta> fv by auto
    have permu: "perm_tuple (fv_tra \<beta>) (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) v = map (the \<circ> w') (fv_tra (NegUntil \<alpha> I \<beta>))"
      unfolding veq fvNU by (rule perm_tuple_restrict[OF subsu])
    show "x \<in> oooverdicts \<pi> (NegUntil \<alpha> I \<beta>)"
      unfolding xeq permu oooverdicts_def using mon dmNU by blast
  qed
qed

lemma oooverdicts_NegUntil_NEGUNTIL:
  assumes refl: "obs_reflects_trace \<pi> obs"
      and fv: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>"
      and a1: "attrs 1 = fv_tra \<alpha>" and a2: "attrs 2 = fv_tra \<beta>"
  shows "oooverdicts \<pi> (NegUntil \<alpha> I \<beta>)
       = (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) ` NEGUNTIL I obs attrs (wm \<pi> \<alpha>) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)"
  unfolding oooverdicts_NegUntil_qualifies[OF refl fv] NEGUNTIL_def a1 a2 ..

end
