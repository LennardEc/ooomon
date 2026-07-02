theory NegativeUntil
  imports
    NegativeTemporal
begin


definition anti_pseq_fn_sat_fut :: "nat \<Rightarrow> nat \<Rightarrow> Sat \<Rightarrow> nat list \<Rightarrow> Sat" where
  \<comment> \<open>m-guarded Future re-anti-sequencing of an ACTIVE sat: STRADDLERS (\<open>lowest_tp < mval\<close> \<dash> anchors
     below the GC frontier, where the reach pseq under-walks) and above-watermark sats KEEP their seq;
     anchors in \<open>[mval, wmi]\<close> take the TRUE reach-protected walk (extends self-fired actives at the
     frontier advance \<dash> the active face of bug #6).\<close>
  "anti_pseq_fn_sat_fut mval wmi sat pseq = Sat (lowest_tp sat) (highest_tp sat)
     (if lowest_tp sat < mval \<or> wmi < lowest_tp sat then seq sat
      else get_anti_sequence Temporal.Future pseq (lowest_tp sat) (wmi - 1))
     (lowest_out sat) (highest_out sat)"

definition anti_pseq_fn_seq_fut :: "nat \<Rightarrow> Seq \<Rightarrow> nat list \<Rightarrow> Seq" where
  \<comment> \<open>guarded Future re-anti-sequencing of a parked entry (Val-path convention: UNTRUNCATED
     watermark \<open>wmi\<close>).  Anchors above the watermark keep the empty run; others take the TRUE walk.
     The plain walk EXTENDS guarded parks at frontier advance (operator bug #6: the shared
     \<open>anti_pseq_fn_seq\<close>'s Future \<open>max\<close> pinned them forever); the \<open>wmi < beta_tp\<close> guard avoids the
     \<open>\<alpha>f = wmi - 1\<close> nat-truncation corner at \<open>wmi = 0\<close> (bug #7).\<close>
  "anti_pseq_fn_seq_fut wmi sv pseq = Seq (beta_tp sv) (if wmi < beta_tp sv then beta_tp sv else get_anti_sequence Temporal.Future pseq (beta_tp sv) (wmi - 1))"

definition neg_comp_res_fut :: "nat \<Rightarrow> nat \<Rightarrow> tp \<Rightarrow> Sats \<Rightarrow> obs_seq \<Rightarrow> Interval.\<I> \<Rightarrow> nat list \<Rightarrow> (Sats \<times> nat list)" where
 "neg_comp_res_fut mval wmi tp sats obs I pseq = (
    let 
      parked' = map (\<lambda>sat. anti_pseq_fn_seq_fut wmi sat pseq) (parked sats);
      active' = map (\<lambda>sat. anti_pseq_fn_sat_fut mval wmi sat pseq) (active sats);
      sats' = Sats active' parked'
   in update_sats_time Temporal.Future sats' obs I)"

definition neg_compute_results_fut :: "nat \<Rightarrow> nat \<Rightarrow> tp \<Rightarrow> obs_seq \<Rightarrow> Interval.\<I> \<Rightarrow> ('a list \<times> 'a list list) list 
  \<Rightarrow> 'a \<alpha>_\<beta>_mapping \<Rightarrow> 'a \<alpha>_\<beta>_mapping \<times> ('a list \<times> nat list) list" where 
  "neg_compute_results_fut mval wmi tp obs_seq I back_index mapping = (
   let
    \<alpha>s = back_index_all_\<alpha> back_index;
    res = map (\<lambda>\<alpha>. case mapping \<alpha> of None \<Rightarrow> undefined | Some (inner, pseq) \<Rightarrow> (let 
          \<beta>s = back_index_all_\<beta> \<alpha> back_index; 
          new_inner = map (\<lambda>\<beta>. (case inner \<beta> of 
                     None \<Rightarrow> (Sats [] [], []) 
                   | Some sats \<Rightarrow> neg_comp_res_fut mval wmi tp sats obs_seq I pseq)) \<beta>s;
          new_sats = map fst new_inner;          
          outputs = zip \<beta>s (map snd new_inner);
          mapping' = map_of (zip \<beta>s new_sats)
         in  ((mapping', pseq), outputs))) \<alpha>s;
    new_mappings = map fst res;
    aggr_output  = concat (map snd res)
   in
    ((map_of (zip \<alpha>s new_mappings)), aggr_output))"

definition insert_neg_beta_fut :: "'a list \<Rightarrow> 'a list \<Rightarrow> tp \<Rightarrow> Interval.\<I> \<Rightarrow> obs_seq \<Rightarrow> tp \<Rightarrow> 'a \<alpha>_\<beta>_mapping \<Rightarrow> 'a \<alpha>_\<beta>_mapping \<times> nat list" where
  "insert_neg_beta_fut \<alpha>_key \<beta>_key tp I obs wmi mapping = (
   case mapping \<alpha>_key of
   Some (inner_map, pseq) \<Rightarrow>
    let seq_end = (if wmi < tp then tp else get_anti_sequence Temporal.Future pseq tp (wmi - 1));
        sats = (case inner_map \<beta>_key of Some sats \<Rightarrow> sats | None \<Rightarrow> Sats [] []);
        (sats', output) = insert_neg_beta_in_sats sats Temporal.Future tp I obs seq_end;
        new_mapping = mapping(\<alpha>_key \<mapsto> (inner_map(\<beta>_key \<mapsto> sats'), pseq))
    in (new_mapping, output)
  | None \<Rightarrow> let seq_end = (if wmi < tp then tp else get_anti_sequence Temporal.Future [] tp (wmi - 1));
     (sats', output) = insert_neg_beta_in_sats (Sats [] []) Temporal.Future tp I obs seq_end;
     new_mapping = mapping(\<alpha>_key \<mapsto> ((Map.empty)(\<beta>_key \<mapsto> sats'), []))
   in (new_mapping, output))"

primcorec neg_until_op :: "(2 \<Rightarrow> tp) \<Rightarrow> ('a list \<Rightarrow> 'a list) \<Rightarrow> Interval.\<I> \<Rightarrow> obs_seq \<Rightarrow> (2 \<Rightarrow> nat list) \<Rightarrow> ('a list \<times> 'a list list) list \<Rightarrow> 'a \<alpha>_\<beta>_mapping \<Rightarrow> 'a binary_operator" where
  "neg_until_op f proj I obs attrs back_index sats_seqs = Op (\<lambda>i. case i of 
     input.Val k i v \<Rightarrow> (if k=1 
      then (let back_index = back_index_add_\<alpha> v back_index
             in ([], neg_until_op f proj I obs attrs back_index (insert_neg_alpha v i obs I back_index sats_seqs))) 
      else (let \<alpha>_key = proj v;
                back_index = back_index_add_\<beta> \<alpha>_key v back_index;
                (sats_seq', output) = insert_neg_beta_fut \<alpha>_key v i I obs (f 1) sats_seqs
             in (map (\<lambda>i. output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) output, neg_until_op f proj I obs attrs back_index sats_seq')))
   | input.TS i t \<Rightarrow> 
      let obs' = insert_into_obsseq i t obs; 
          (sats_seqs', output) = neg_compute_results_fut (wm_until_op I obs (min (f 1) (f 2)) - 1) (f 1) i obs' I back_index sats_seqs
      in
      (List.maps (\<lambda>(v, is). map (\<lambda>i. output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) output, neg_until_op f proj I obs' attrs back_index sats_seqs')
   | input.Adv k i \<Rightarrow> let f' = f(k := i); m = min (f' 1) (f' 2);
       w_old = wm_until_op I obs (min (f 1) (f 2)); w = wm_until_op I obs m;
       (sats_seqs', output) = (if k = 1 then
         neg_compute_results_fut (wm_until_op I obs (min (f 1) (f 2)) - 1) i i obs I back_index sats_seqs else (sats_seqs, []));
       output' = List.maps (\<lambda>(v, is). map (\<lambda>i. output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) output; 
       adv = if w_old < w then  output' @ [output.Adv w] else output';
       (back_index', sats_seqs'') = clean_up_temporal_fut_reach (w - 1) I obs back_index sats_seqs'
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
  have mi: "m \<le> i" using mle wm by simp
  from wf[unfolded wf_negi_gc_def]
  have S1: "f 1 = wm_\<alpha>" and S2: "f 2 = wm_\<beta>" and S3: "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)"
   and Sobs: "wf_obs_seq obs" and S5: "attrs 1 = fv_tra \<alpha>" and S6: "attrs 2 = fv_tra \<beta>"
   and S7: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>" and S8: "length (attrs 1) \<le> length (attrs 2)"
   and S9: "distinct (attrs 1)" and S10: "distinct (attrs 2)"
   and BIp: "\<forall>(a, bs)\<in>set back_index. \<forall>b\<in>set bs. a = proj b"
   and dist\<alpha>: "distinct (back_index_all_\<alpha> back_index)" by blast+
  from wf[unfolded wf_negi_gc_Future_unfold] have SATS: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
       Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
         Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key sats
       | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner \<and> (set pseq = {ia. (\<alpha>_key, ia) \<in> ooov\<alpha> \<and> (m \<le> ia \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> ia < j \<and> j < m))})
     | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {ia. (\<alpha>_key, ia) \<in> ooov\<alpha> \<and> (m \<le> ia \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> ia < j \<and> j < m))} = {}" by meson
  from wf[unfolded wf_negi_gc_Future_unfold] have LIVEB: "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> m \<le> j \<longrightarrow> (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats)" by meson
  have c11: "\<forall>(a, bs)\<in>set ?bi'. \<forall>b\<in>set bs. a = proj b"
    using BIp by (auto simp: set_back_index_add_\<alpha> split: if_splits)
  have c14: "distinct (back_index_all_\<alpha> ?bi')"
    by (rule back_index_add_\<alpha>_distinct_all_\<alpha>[OF dist\<alpha>])
  have bb: "\<And>\<alpha>k. back_index_all_\<beta> \<alpha>k ?bi' = back_index_all_\<beta> \<alpha>k back_index"
    by (simp add: back_index_all_\<beta>_add_\<alpha>)
  have SATS': "\<forall>\<alpha>_key \<beta>_key. case ?ss' \<alpha>_key of
       Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
         Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ?\<alpha>') ooov\<beta> \<beta>_key sats
       | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set ?bi' \<and> set (back_index_all_\<beta> \<alpha>_key ?bi') = dom inner \<and> (set pseq = {ia. (\<alpha>_key, ia) \<in> ?\<alpha>' \<and> (m \<le> ia \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ?\<alpha>' \<and> ia < j \<and> j < m))})
     | None \<Rightarrow> \<alpha>_key \<notin> fst ` set ?bi' \<and> {ia. (\<alpha>_key, ia) \<in> ?\<alpha>' \<and> (m \<le> ia \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ?\<alpha>' \<and> ia < j \<and> j < m))} = {}"
  proof (intro allI)
    fix \<alpha>_key \<beta>_key
    note hk = SATS[rule_format, of \<alpha>_key \<beta>_key]
    show "case ?ss' \<alpha>_key of
       Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
         Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ?\<alpha>') ooov\<beta> \<beta>_key sats
       | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set ?bi' \<and> set (back_index_all_\<beta> \<alpha>_key ?bi') = dom inner \<and> (set pseq = {ia. (\<alpha>_key, ia) \<in> ?\<alpha>' \<and> (m \<le> ia \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ?\<alpha>' \<and> ia < j \<and> j < m))})
     | None \<Rightarrow> \<alpha>_key \<notin> fst ` set ?bi' \<and> {ia. (\<alpha>_key, ia) \<in> ?\<alpha>' \<and> (m \<le> ia \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ?\<alpha>' \<and> ia < j \<and> j < m))} = {}"
    proof (cases "\<alpha>_key = v")
      case False
      have ss: "?ss' \<alpha>_key = sats_seqs \<alpha>_key" by (auto simp: insert_neg_alpha_def False split: option.splits)
      have aeq: "{ia. (\<alpha>_key, ia) \<in> ?\<alpha>' \<and> (m \<le> ia \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ?\<alpha>' \<and> ia < j \<and> j < m))} = {ia. (\<alpha>_key, ia) \<in> ooov\<alpha> \<and> (m \<le> ia \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> ia < j \<and> j < m))}" using False by auto
      have ink: "(\<alpha>_key \<in> fst ` set ?bi') = (\<alpha>_key \<in> fst ` set back_index)" using False keys by auto
      show ?thesis using hk unfolding ss ab aeq ink bb by (auto split: option.splits)
    next
      case True
      show ?thesis
      proof (cases "sats_seqs v")
        case None
        hence ssv: "?ss' \<alpha>_key = Some (Map.empty, [i])" using True by (simp add: insert_neg_alpha_def)
        from hk None True have vbi: "v \<notin> fst ` set back_index" and vempty: "{ia. (v, ia) \<in> ooov\<alpha> \<and> (m \<le> ia \<or> \<not> (\<exists>j. (v, j) \<in> ooov\<alpha> \<and> ia < j \<and> j < m))} = {}" by (simp_all split: option.splits)
        have vnotin: "\<And>ia. (v, ia) \<in> ooov\<alpha> \<Longrightarrow> ia < m \<and> (\<exists>j. (v, j) \<in> ooov\<alpha> \<and> ia < j \<and> j < m)" using vempty by auto
        have va: "{ia. (v, ia) \<in> ?\<alpha>' \<and> (m \<le> ia \<or> \<not> (\<exists>j. (v, j) \<in> ?\<alpha>' \<and> ia < j \<and> j < m))} = {i}"
        proof
          show "{ia. (v, ia) \<in> ?\<alpha>' \<and> (m \<le> ia \<or> \<not> (\<exists>j. (v, j) \<in> ?\<alpha>' \<and> ia < j \<and> j < m))} \<subseteq> {i}"
          proof
            fix x assume "x \<in> {ia. (v, ia) \<in> ?\<alpha>' \<and> (m \<le> ia \<or> \<not> (\<exists>j. (v, j) \<in> ?\<alpha>' \<and> ia < j \<and> j < m))}"
            hence xm: "(v, x) \<in> ?\<alpha>' " and xc: "m \<le> x \<or> \<not> (\<exists>j. (v, j) \<in> ?\<alpha>' \<and> x < j \<and> j < m)" by auto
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
          show "{i} \<subseteq> {ia. (v, ia) \<in> ?\<alpha>' \<and> (m \<le> ia \<or> \<not> (\<exists>j. (v, j) \<in> ?\<alpha>' \<and> ia < j \<and> j < m))}" using mi by auto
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
        with True Some have ssv: "?ss' \<alpha>_key = Some (inner, List.insert i pseq)" by (simp add: insert_neg_alpha_def)
        from hk Some p True
        have old_v: "distinct pseq \<and> (case inner \<beta>_key of
            Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> v = proj \<beta>_key \<and> wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key sats
          | None \<Rightarrow> True) \<and> v \<in> fst ` set back_index \<and> set (back_index_all_\<beta> v back_index) = dom inner \<and> (set pseq = {ia. (v, ia) \<in> ooov\<alpha> \<and> (m \<le> ia \<or> \<not> (\<exists>j. (v, j) \<in> ooov\<alpha> \<and> ia < j \<and> j < m))})"
          by (simp split: option.splits)
        have spv2: "set pseq = {ia. (v, ia) \<in> ooov\<alpha> \<and> (m \<le> ia \<or> \<not> (\<exists>j. (v, j) \<in> ooov\<alpha> \<and> ia < j \<and> j < m))}" using old_v by simp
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
              hence xo: "(v, x) \<in> ooov\<alpha>" and xc: "m \<le> x \<or> \<not> (\<exists>j. (v, j) \<in> ooov\<alpha> \<and> x < j \<and> j < m)" using spv2 by auto
              have xc': "m \<le> x \<or> \<not> (\<exists>j. (v, j) \<in> ?\<alpha>' \<and> x < j \<and> j < m)"
              proof (cases "m \<le> x")
                case True thus ?thesis by simp
              next
                case False
                have "\<not> (\<exists>j. (v, j) \<in> ?\<alpha>' \<and> x < j \<and> j < m)"
                proof
                  assume "\<exists>j. (v, j) \<in> ?\<alpha>' \<and> x < j \<and> j < m"
                  then obtain j where jj1: "(v, j) \<in> ?\<alpha>' " and jj2: "x < j" and jj3: "j < m" by blast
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
            hence xm: "(v, x) \<in> ?\<alpha>' " and xc: "m \<le> x \<or> \<not> (\<exists>j. (v, j) \<in> ?\<alpha>' \<and> x < j \<and> j < m)" by auto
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
        have di: "distinct (List.insert i pseq)" using old_v by (cases "i \<in> set pseq") (auto simp: List.insert_def)
        show ?thesis using True ssv keys seteq di old_v unfolding ab bb by (auto split: option.splits)
      qed
    qed
  qed
  have LIVEB': "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> m \<le> j \<longrightarrow> (\<exists>inner pseq sats. ?ss' (proj b) = Some (inner, pseq) \<and> inner b = Some sats)"
  proof (intro allI impI)
    fix b j assume A: "(b, j) \<in> ooov\<beta> \<and> m \<le> j"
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
  show ?thesis unfolding wf_negi_gc_Future_unfold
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

lemma wf_Sats_fut_live_cong:
  \<comment> \<open>Future dual of wf_Sats_live_cong: wf_Sats_fut_live depends on the verdict sets only through the
     value-v slices (proj v,_)\<in>ooov\<alpha> / (v,_)\<in>ooov\<beta>; agreement there \<Longrightarrow> equality.\<close>
  assumes a: "\<forall>j. ((proj v, j) \<in> ooov\<alpha>') = ((proj v, j) \<in> ooov\<alpha>)"
      and b: "\<forall>j. ((v, j) \<in> ooov\<beta>') = ((v, j) \<in> ooov\<beta>)"
  shows "wf_Sats_fut_live m proj I obs ooov\<alpha>' ooov\<beta>' v sats = wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> v sats"
  using a b by (simp add: wf_Sats_fut_live_def wf_Sat_pre_def wf_Sat_fut_def SEQ_fut_def region_subsumes_fut_def)

lemma compute_neg_sat_Inr_endpoints_fut:
  \<comment> \<open>Future dual/parametric-send variant of compute_sat_Inr_endpoints_fut@Until3219.\<close>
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
  \<comment> \<open>The Inr sat from compute_neg_sat over a run-bottom send that is \<alpha>-absent (run_abs) and lower-bounds every
     qualifying verdict (send_lb) is wf_Sat_fut for the inserted \<beta>.  Parametric-send variant of
     compute_neg_sat_Inr_wf_Sat_fut (run_abs replaces the full-pseq alpha, send_lb replaces complete).\<close>
  assumes wfobs: "wf_obs_seq obs"
      and cs: "compute_neg_sat Temporal.Future i I obs send = (Inr lone, ov)"
      and run_abs: "\<forall>k\<in>{send..<i}. (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>"
      and send_lb: "\<And>mm. (v, mm, i) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v, i) ooov\<beta>) \<Longrightarrow> tp_qualifies I obs mm i \<Longrightarrow> send \<le> mm"
      and send_i: "send \<le> i"
  shows "wf_Sat_fut proj I obs (absent_below wm_\<alpha> ooov\<alpha>) (insert (v, i) ooov\<beta>) v lone"
proof -
  from compute_neg_sat_Inr_shape_fut[OF cs]
  have lone_eq: "lone = Sat i i send (low ov) (up ov)" and ov_eq: "ov = qual_band_fut I obs i (Range send i)" and lohi: "low ov \<le> up ov" by auto
  have ne: "ov \<noteq> Empty" using cs by (auto simp: compute_neg_sat_def Let_def split: if_splits)
  obtain lo hi where ov_R: "ov = Range lo hi" using ne by (cases ov) auto
  have memiff: "\<And>q. in_range q ov = (send \<le> q \<and> q \<le> i \<and> tp_qualifies I obs q i)"
  proof -
    fix q
    have "in_range q ov = (in_range q (Range send i) \<and> tp_qualifies I obs q i)"
      unfolding ov_eq by (rule qual_band_fut_in_range[OF wfobs])
    thus "in_range q ov = (send \<le> q \<and> q \<le> i \<and> tp_qualifies I obs q i)" by (simp add: in_range_def)
  qed
  have lo_mem: "in_range lo ov" and hi_mem: "in_range hi ov" using ov_R lohi by (simp_all add: in_range_def)
  have Slo: "send \<le> low ov" and loi: "low ov \<le> i" using memiff[of lo] lo_mem ov_R by (auto simp: in_range_def)
  have Shi: "send \<le> up ov" and hii: "up ov \<le> i" using memiff[of hi] hi_mem ov_R by (auto simp: in_range_def)
  have alpha: "\<And>k. send \<le> k \<Longrightarrow> k < i \<Longrightarrow> (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>" using run_abs by auto
  have ext: "\<forall>k\<in>{send..<i}. (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>" using run_abs by simp
  have pre: "wf_Sat_pre Temporal.Future proj I obs (absent_below wm_\<alpha> ooov\<alpha>) (insert (v,i) ooov\<beta>) v lone"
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
  \<comment> \<open>naive-liveness (m \<le> highest_tp) Future dual of dead_tp_within_cluster_sat@NegSince1287: a tp j below
     the frontier (j < m) in a cluster's tp-range lies within some cluster sat's span \<dash> the min-lowest sat e
     has m \<le> highest_tp e, so j > highest_tp e would force m \<le> j, contra j < m.\<close>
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

lemma wf_Sats_fut_live_insert_neg_beta_in_sats:
  \<comment> \<open>Future dual of wf_Sats_live_insert_neg_beta_in_sats@NegSince4139, parametric in the run-bottom send.
     run_abs (the run [send,i) is \<alpha>-absent — from R2's cap + crux) + send_lb (send \<le> every qualifying verdict —
     from confinement+frontier) make the new \<beta>@i sat wf and preserve the relativised completeness (conj 8 over
     the m\<le>j B-set).  Adapts the positive Future heart wf_Sats_insert_beta_in_sats_fut@Until4060.\<close>
  assumes wf: "wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v sats"
      and wfobs: "wf_obs_seq obs"
      and mi: "m \<le> i"
      and run_abs: "\<forall>k\<in>{send..<i}. (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>"
      and send_i: "send \<le> i"
      and send_lb: "\<And>mm. (v, mm, i) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v, i) ooov\<beta>) \<Longrightarrow> tp_qualifies I obs mm i \<Longrightarrow> send \<le> mm"
  shows "wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) (insert (v, i) ooov\<beta>) v
           (fst (insert_neg_beta_in_sats sats Temporal.Future i I obs send))"
proof -
  let ?\<beta>' = "insert (v, i) ooov\<beta>"
  let ?A = "absent_below wm_\<alpha> ooov\<alpha>"
  let ?B = "{(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j}"
  let ?B' = "{(b, j). (b, j) \<in> ?\<beta>' \<and> m \<le> j}"
  obtain res ov where cs: "compute_neg_sat Temporal.Future i I obs send = (res, ov)"
    by (cases "compute_neg_sat Temporal.Future i I obs send") auto
  have wf_act: "\<forall>s\<in>set (active sats). wf_Sat_fut proj I obs ?A ooov\<beta> v s" using wf by (simp add: wf_Sats_fut_live_def)
  have sorted_tp: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (active sats)" using wf by (simp add: wf_Sats_fut_live_def)
  have sorted_p: "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) (parked sats)" using wf by (simp add: wf_Sats_fut_live_def)
  have nov: "\<not> overlap (active sats) Temporal.Future" using wf by (simp add: wf_Sats_fut_live_def)
  have eok_act: "\<forall>s\<in>set (active sats). sat_endpoints_ok_fut I obs s" using wf by (simp add: wf_Sats_fut_live_def)
  have run_park: "\<forall>s\<in>set (parked sats). \<forall>k\<in>{sequence s ..< beta_tp s}. (proj v, k) \<in> ?A" using wf by (simp add: wf_Sats_fut_live_def)
  have park_beta: "\<forall>s\<in>set (parked sats). (v, beta_tp s) \<in> ooov\<beta>" using wf by (simp add: wf_Sats_fut_live_def)
  have park_beta': "\<forall>s\<in>set (parked sats). (v, beta_tp s) \<in> ?\<beta>'" using park_beta by blast
  have c9: "\<forall>s\<in>set (active sats). \<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> ?A" using wf by (simp add: wf_Sats_fut_live_def)
  have hact: "\<forall>s\<in>set (active sats). m \<le> highest_tp s" using wf by (simp add: wf_Sats_fut_live_def)
  have bpark: "\<forall>s\<in>set (parked sats). m \<le> beta_tp s" using wf by (simp add: wf_Sats_fut_live_def)
  have c6_base: "\<forall>i' j. (v,i',j) \<in> SEQ_fut proj ?A ?B \<longrightarrow>
       (if \<exists>k. (v,k,j) \<in> SEQ_fut proj ?A ?B \<and> tp_qualifies I obs k j
        then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
        else \<exists>s\<in>set (parked sats). beta_tp s = j)"
    using wf by (simp add: wf_Sats_fut_live_def) (meson atLeastAtMost_iff)
  have wf_act': "\<forall>s\<in>set (active sats). wf_Sat_fut proj I obs ?A ?\<beta>' v s"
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
        by (simp add: qk qual_band_fut_in_range wfobs)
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
        using sorted_p apply (induct "parked sats") apply auto
        using sorted_wrt_map_mono strict_sorted_iff by blast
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
        unfolding result_eq wf_Sats_fut_live_def Sats.sel
        using wf_act' sorted_tp c3 nov eok_act c_run c8_inl c6 c9 hact c11 by blast
    qed
  next
    case (Inr lone)
    have cs_Inr: "compute_neg_sat Temporal.Future i I obs send = (Inr lone, ov)" using cs Inr by simp
    have wf_lone': "wf_Sat_fut proj I obs ?A ?\<beta>' v lone"
      using cs_Inr neg_new_sat_wf_fut run_abs send_i send_lb wfobs by blast
    from compute_neg_sat_Inr_shape_fut[OF cs_Inr]
    have lone_shape: "lone = Sat i i send (low ov) (up ov)" by simp
    have lone_lt: "lowest_tp lone = i" and lone_ht: "highest_tp lone = i" by (simp_all add: lone_shape)
    have single': "highest_tp lone = lowest_tp lone" using lone_lt lone_ht by simp
    have eok_lone: "sat_endpoints_ok_fut I obs lone" by (rule compute_neg_sat_Inr_endpoints_fut[OF cs_Inr])
    have live_lone: "\<forall>k\<in>{highest_out lone ..< highest_tp lone}. (proj v, k) \<in> ?A"
    proof -
      have run: "\<forall>k\<in>{seq lone ..< lowest_tp lone}. (proj v, k) \<in> ?A"
        using wf_lone' by (auto simp: wf_Sat_fut_def wf_Sat_pre_def)
      have b1: "seq lone \<le> lowest_out lone" and b2: "lowest_out lone \<le> highest_out lone"
        using wf_lone' by (auto simp: wf_Sat_fut_def wf_Sat_pre_def)
      have slo: "seq lone \<le> highest_out lone" using b1 b2 by linarith
      show ?thesis using run slo lone_lt lone_ht by force
    qed
    have lone_out: "{lowest_out lone..highest_out lone}
          = {q. \<exists>j'. (v,q,j') \<in> SEQ_fut proj ?A ?\<beta>' \<and> lowest_tp lone \<le> j' \<and> j' \<le> highest_tp lone
                     \<and> tp_qualifies I obs q j'}"
      using wf_lone' by (simp add: wf_Sat_fut_def)
    have lone_lohi: "lowest_out lone \<le> highest_out lone"
      using wf_lone' by (simp add: wf_Sat_fut_def wf_Sat_pre_def)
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
        have wfs': "wf_Sat_fut proj I obs ?A ?\<beta>' v s" using wf_act' s_in by blast
        have nc: "\<not> is_connected Temporal.Future lone s" using no_conn s_in by blast
        show "highest_tp lone < lowest_tp s \<or> highest_tp s < lowest_tp lone"
          by (rule no_conn_single_imp_off_region_fut[OF wfs' wf_lone' single' nc])
      qed
      from wf_Sats_insert_into_active_no_overlap_struct_fut[OF wf_act' sorted_tp nov wf_lone' no_conn dr']
      have c1: "\<forall>s\<in>set (sort_key highest_tp (active sats @ [lone])). wf_Sat_fut proj I obs ?A ?\<beta>' v s"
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
        unfolding result_eq inner_eq wf_Sats_fut_live_def Sats.sel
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
      have wf_mid': "\<forall>x\<in>set ?mid. wf_Sat_fut proj I obs ?A ?\<beta>' v x" using wf_act' mid_sub by blast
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
      have cc_wf: "wf_Sat_fut proj I obs ?A ?\<beta>' v (fst (chain_merge Temporal.Future lone ?mid []))"
        by (rule chain_merge_wf_cov_fut[OF wf_lone' wf_mid' conn_mid cover' wfobs])
      from wf_Sats_insert_into_active_merge_struct_fut[OF wf_act' sorted_tp nov cc_wf wf_lone' wfobs conn_ex eok_lone eok_act]
      have c1: "\<forall>s\<in>set (fst (merge_sat_into_active Temporal.Future lone ?conn (active sats))). wf_Sat_fut proj I obs ?A ?\<beta>' v s"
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
        unfolding result_eq inner_eq wf_Sats_fut_live_def Sats.sel
        using c1 c2 sorted_p c4 c_eok run_park park_beta' cc8 cc9 cc10 bpark by blast
    qed
  qed
qed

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
  from wf[unfolded wf_negi_gc_Future_unfold] have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
          wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> i < j \<and> j < m))})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> i < j \<and> j < m))} = {}"
    by meson
  show ?thesis
  proof (cases "sats_seqs (proj v)")
    case None
    obtain s' outp where ibs: "insert_neg_beta_in_sats (Sats [] []) Temporal.Future i I obs (get_anti_sequence Temporal.Future [] i (wm_\<alpha> - 1)) = (s', outp)" by fastforce
    have res: "fst (insert_neg_beta Temporal.Future (proj v) v i I obs (wm_\<alpha> - 1) sats_seqs) = sats_seqs(proj v \<mapsto> (Map.empty(v \<mapsto> s'), []))"
      using None ibs by (simp add: insert_neg_beta_def Let_def case_prod_beta)
    have pinv: "\<forall>k\<in>set ([]::nat list). (proj v, k) \<in> ooov\<alpha>" by simp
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
    have invlive: "\<forall>k\<in>set pseq0. (proj v, k) \<in> ooov\<alpha>" using PKin[rule_format, of "proj v" v] spv by auto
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

lemma compute_neg_sat_Inr_wf_Sat_fut:
  \<comment> \<open>Future dual of compute_neg_sat_Inr_wf_Sat@NegSince3971 (\<alpha>-slot = absent_below wm_\<alpha> ooov\<alpha>, run
     capped at the frontier).  Unlike Past, the Future downward walk is NOT intrinsically capped at
     wm_\<alpha>−1, so the \<alpha>-membership needs the frontier guard (walk \<Longrightarrow> i \<le> wm_\<alpha>) + the 0<wm_\<alpha> corner.\<close>
  assumes cs:    "compute_neg_sat Temporal.Future i I obs (get_anti_sequence Temporal.Future pseq i (wm_\<alpha> - 1)) = (Inr lone, ov)"
      and wfobs: "wf_obs_seq obs"
      and inv:   "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and wpos:  "0 < wm_\<alpha>"
  shows "wf_Sat_fut proj I obs (absent_below wm_\<alpha> ooov\<alpha>) (insert (v,i) ooov\<beta>) v lone"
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
    have "in_range q ov = (in_range q (Range ?send i) \<and> tp_qualifies I obs q i)"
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
  have pre: "wf_Sat_pre Temporal.Future proj I obs (absent_below wm_\<alpha> ooov\<alpha>) (insert (v,i) ooov\<beta>) v lone"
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
  \<comment> \<open>Future dual of compute_neg_sat_Inl_no_out@NegSince4094: when compute_neg_sat parks (Inl), no
     qualifying output at anchor i.  Same guard/cap handling as compute_neg_sat_Inr_wf_Sat_fut.\<close>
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
  have "in_range k (qual_band_fut I obs i (Range ?send i)) = (in_range k (Range ?send i) \<and> tp_qualifies I obs k i)"
    by (rule qual_band_fut_in_range[OF wfobs])
  moreover have "in_range k (Range ?send i)" using Sk ik by (simp add: in_range_def)
  ultimately have "in_range k (qual_band_fut I obs i (Range ?send i))" using tqk by simp
  thus False using ov_emp by (simp add: in_range_def)
qed

lemma compute_neg_sat_Inr_newreach_fut:
  \<comment> \<open>Future dual of compute_neg_sat_Inr_newreach@NegSince4941: the firing sat's output range = exactly
     the new SEQ_fut points reachable from the inserted \<beta> at i.\<close>
  assumes cs: "compute_neg_sat Temporal.Future i I obs (get_anti_sequence Temporal.Future pseq i (wm_\<alpha> - 1)) = (Inr lone, ov)"
      and wfobs: "wf_obs_seq obs"
      and inv: "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and wpos: "0 < wm_\<alpha>"
  shows "{lowest_out lone .. highest_out lone}
       = {m. (v, m, i) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v, i) ooov\<beta>) \<and> tp_qualifies I obs m i}"
proof -
  have wfl: "wf_Sat_fut proj I obs (absent_below wm_\<alpha> ooov\<alpha>) (insert (v, i) ooov\<beta>) v lone"
    by (rule compute_neg_sat_Inr_wf_Sat_fut[where proj=proj and v=v, OF cs wfobs inv wpos])
  from compute_neg_sat_Inr_shape_fut[OF cs]
  have shp: "lone = Sat i i (get_anti_sequence Temporal.Future pseq i (wm_\<alpha> - 1)) (low ov) (up ov)" by simp
  have lt: "lowest_tp lone = i" and ht: "highest_tp lone = i" by (simp_all add: shp)
  have "{lowest_out lone .. highest_out lone}
      = {m. \<exists>j. (v, m, j) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v, i) ooov\<beta>) \<and> lowest_tp lone \<le> j \<and> j \<le> highest_tp lone \<and> tp_qualifies I obs m j}"
    using wfl by (simp add: wf_Sat_fut_def)
  also have "... = {m. (v, m, i) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v, i) ooov\<beta>) \<and> tp_qualifies I obs m i}"
    using lt ht by auto
  finally show ?thesis .
qed

lemma wf_Sats_fut_live_empty_no_liveb:
  \<comment> \<open>Future dual of wf_Sats_live_empty_no_liveb: the empty cell Sats [] [] is wf_Sats_fut_live when v has
     NO \<beta>-anchor at or above the frontier m (completeness conj 8 relativised to {m\<le>j}, then vacuous).\<close>
  assumes "\<not> (\<exists>j. (v, j) \<in> ooov\<beta> \<and> m \<le> j)"
  shows "wf_Sats_fut_live m proj I obs ooov\<alpha> ooov\<beta> v (Sats [] [])"
proof -
  have noseq: "\<not> (\<exists>i j. (v, i, j) \<in> SEQ_fut proj ooov\<alpha> {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j})"
  proof (rule notI)
    assume "\<exists>i j. (v, i, j) \<in> SEQ_fut proj ooov\<alpha> {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j}"
    then obtain i j where "(v, i, j) \<in> SEQ_fut proj ooov\<alpha> {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j}" by blast
    hence "(v, j) \<in> ooov\<beta> \<and> m \<le> j" by (auto simp: SEQ_fut_def)
    thus False using assms by blast
  qed
  show ?thesis using noseq by (auto simp: wf_Sats_fut_live_def)
qed

lemma negbeta_delta_eq_fut:
  \<comment> \<open>Future dual of negbeta_delta_eq (pure, no state invariant): the NEGUNTIL \<beta>-delta = (v,_)-image of D_fut.\<close>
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

lemma qual_anchor_live_fut:
  \<comment> \<open>Future dual of qual_anchor_live@NegSince2561: a verdict mm that qualifies via an anchor i \<ge> m has
     every anchor j \<ge> mm LIVE.  Pure monotonicity (NO exactness): the Future forward window gives j \<ge> mm
     and the interval right-bound + m \<le> i force \<not>dead j.\<close>
  assumes wfobs: "wf_obs_seq obs"
      and mi:    "m \<le> i"
      and quali: "tp_qualifies I obs mm i"
      and mmj:   "mm \<le> j"
  shows "live_tp m I obs j"
proof (cases "j < m")
  case False thus ?thesis by (simp add: live_tp_def)
next
  case True
  have qr: "snd (approximate_ts i obs) \<le> enat (fst (approximate_ts mm obs)) + right I"
    using quali by (simp add: tp_qualifies_def)
  have mono_mmj: "enat (fst (approximate_ts mm obs)) \<le> enat (fst (approximate_ts j obs))"
    using approximate_ts_mono[OF wfobs mmj] by simp
  have mono_mi: "enat (fst (approximate_ts m obs)) \<le> enat (fst (approximate_ts i obs))"
    using approximate_ts_mono[OF wfobs mi] by simp
  have lohi: "enat (fst (approximate_ts i obs)) \<le> snd (approximate_ts i obs)"
    by (rule approximate_ts_lo_le_hi[OF wfobs])
  show ?thesis
  proof (rule ccontr)
    assume "\<not> live_tp m I obs j"
    hence dead: "enat (fst (approximate_ts j obs)) + right I < enat (fst (approximate_ts m obs))"
      using True by (simp add: live_tp_def)
    have "snd (approximate_ts i obs) \<le> enat (fst (approximate_ts mm obs)) + right I" using qr .
    also have "... \<le> enat (fst (approximate_ts j obs)) + right I" using mono_mmj add_right_mono by blast
    also have "... < enat (fst (approximate_ts m obs))" using dead .
    also have "... \<le> snd (approximate_ts i obs)" using mono_mi lohi by (rule order_trans)
    finally have "snd (approximate_ts i obs) < snd (approximate_ts i obs)" .
    thus False by simp
  qed
qed

lemma seq_fut_qual_live_imp_full_fut:
  \<comment> \<open>Confinement: a qualifying Future SEQ point over the LIVE \<alpha>-absence (live pseq drops dead \<alpha>) is also
     a SEQ point over the FULL \<alpha>-absence — a crossed dead-\<alpha> point k (mm\<le>k) would be forced LIVE by
     qual_anchor_live_fut, contradiction.  This is what replaces the (false) live-anchor-eq for Future.\<close>
  assumes wfobs: "wf_obs_seq obs"
      and mi: "m \<le> i"
      and seq: "(v, mm, i) \<in> SEQ_fut proj (absent_below wm_\<alpha> {(w,k). (w,k) \<in> ooov\<alpha> \<and> live_tp m I obs k}) B"
      and qual: "tp_qualifies I obs mm i"
  shows "(v, mm, i) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) B"
proof -
  from seq have mmi: "mm \<le> i" and viB: "(v, i) \<in> B"
    and run: "\<forall>k\<in>{mm..<i}. (proj v, k) \<in> absent_below wm_\<alpha> {(w,k). (w,k) \<in> ooov\<alpha> \<and> live_tp m I obs k}"
    by (auto simp: SEQ_fut_def)
  have "\<forall>k\<in>{mm..<i}. (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>"
  proof
    fix k assume kmem: "k \<in> {mm..<i}"
    hence mmk: "mm \<le> k" and ki: "k < i" by auto
    from run kmem have "(proj v, k) \<in> absent_below wm_\<alpha> {(w,k). (w,k) \<in> ooov\<alpha> \<and> live_tp m I obs k}" by blast
    hence kw: "k < wm_\<alpha>" and knal: "(proj v, k) \<notin> {(w,k). (w,k) \<in> ooov\<alpha> \<and> live_tp m I obs k}"
      by (auto simp: absent_below_def)
    have "(proj v, k) \<notin> ooov\<alpha>"
    proof
      assume "(proj v, k) \<in> ooov\<alpha>"
      hence "\<not> live_tp m I obs k" using knal by auto
      moreover have "live_tp m I obs k" by (rule qual_anchor_live_fut[OF wfobs mi qual mmk])
      ultimately show False by simp
    qed
    thus "(proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>" using kw by (simp add: absent_below_def)
  qed
  thus ?thesis using mmi viB by (auto simp: SEQ_fut_def)
qed

lemma frontier_le_verdict_fut:
  \<comment> \<open>The wm_until_op frontier property: any verdict mm qualifying via an anchor i \<ge> min_wm is at/above the
     frontier wm_until_op(min_wm) − 1.  Future analog of the Past's automatic mm \<ge> anchor \<ge> m (Future verdicts
     are \<le> anchor, so the frontier is supplied by wm_until_op).  Pure monotonicity — no exactness.\<close>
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
    also have "... \<le> enat (fst (approximate_ts mm obs)) + right I" using qual by (simp add: tp_qualifies_def)
    also have "... \<le> snd (approximate_ts mm obs) + right I"
      using approximate_ts_lo_le_hi[OF wfobs] by (simp add: add_right_mono)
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
  \<comment> \<open>\<open>active_out_imp_seq_fut\<close> for the GC'd (\<open>wf_Sats_fut_live\<close>) cell: output \<subseteq> full-SEQ_fut, using only
     the FULL per-sat \<open>wf_Sat_fut\<close> (conj 1).\<close>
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
  \<comment> \<open>\<open>seq_imp_active_out_fut\<close> for \<open>wf_Sats_fut_live\<close>: a SEQ_fut point whose anchor is LIVE (\<open>m\<le>j\<close>, i.e.
     in the relativised \<open>\<beta>\<close>-set B) lies in some active sat's output range \<dash> the C5 completeness covers
     exactly the B-anchors; the full per-sat \<open>wf_Sat_fut\<close> gives the output-region char.\<close>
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

lemma insert_neg_beta_in_sats_out_gc_fut:
  \<comment> \<open>Future dual of insert_neg_beta_in_sats_out_gc@NegSince4962.  The live pseq is the FULL pseq of the
     live \<alpha>-set Al = {(w,k)\<in>ooov\<alpha>. live_tp m k}, so the compute_neg_sat_*_fut lemmas apply over Al; the
     new reach over Al equals the full reach on the qualifying region (seq_fut_qual_live_imp_full_fut);
     every new-reach verdict mm has m \<le> mm (frontierP, from wm_until_op), so old-full witnesses j \<ge> mm \<ge> m
     are in the completeness set B \<Longrightarrow> live active sats cover them.  NO exM / live-anchor-eq needed.\<close>
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v sats"
      and invlive: "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> live_tp m I obs k}"
      and dist:  "distinct pseq"
      and frontierP: "\<And>mm. tp_qualifies I obs mm i \<Longrightarrow> m \<le> mm"
      and imle:  "m \<le> i"
      and wpos:  "0 < wm_\<alpha>"
  shows "set (snd (insert_neg_beta_in_sats sats Temporal.Future i I obs (get_anti_sequence Temporal.Future pseq i (wm_\<alpha> - 1))))
       = {mm. (v, mm, i) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v, i) ooov\<beta>) \<and> tp_qualifies I obs mm i
             \<and> \<not> (\<exists>j. (v, mm, j) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs mm j)}"
  (is "_ = ?D")
proof -
  define Al where "Al = {(w, k). (w, k) \<in> ooov\<alpha> \<and> live_tp m I obs k}"
  have invAl: "set pseq = {k. (proj v, k) \<in> Al}" using invlive by (auto simp: Al_def)
  let ?send = "get_anti_sequence Temporal.Future pseq i (wm_\<alpha> - 1)"
  obtain result ov where cs: "compute_neg_sat Temporal.Future i I obs ?send = (result, ov)" by fastforce
  show ?thesis
  proof (cases result)
    case (Inl sq)
    have csInl: "compute_neg_sat Temporal.Future i I obs ?send = (Inl sq, ov)" using cs Inl by simp
    have noout_Al: "\<not> (\<exists>k. (v, k, i) \<in> SEQ_fut proj (absent_below wm_\<alpha> Al) (insert (v, i) ooov\<beta>) \<and> tp_qualifies I obs k i)"
      using compute_neg_sat_Inl_no_out_fut[where proj=proj and v=v and ooov\<alpha>=Al, OF csInl wfobs invAl wpos] .
    have out0: "snd (insert_neg_beta_in_sats sats Temporal.Future i I obs ?send) = []"
      using csInl by (simp add: insert_neg_beta_in_sats_def insert_into_parked_def Let_def split: prod.split)
    have "?D = {}"
    proof -
      { fix mm assume "mm \<in> ?D"
        hence seqfull: "(v, mm, i) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v, i) ooov\<beta>)"
          and q: "tp_qualifies I obs mm i" by auto
        have "(v, mm, i) \<in> SEQ_fut proj (absent_below wm_\<alpha> Al) (insert (v, i) ooov\<beta>)"
          using seqfull by (auto simp: SEQ_fut_def Al_def absent_below_def)
        with q noout_Al have False by blast }
      thus ?thesis by blast
    qed
    thus "set (snd (insert_neg_beta_in_sats sats Temporal.Future i I obs ?send)) = ?D" using out0 by simp
  next
    case (Inr lone)
    have csInr: "compute_neg_sat Temporal.Future i I obs ?send = (Inr lone, ov)" using cs Inr by simp
    have out_eq: "snd (insert_neg_beta_in_sats sats Temporal.Future i I obs ?send)
        = snd (insert_into_active_inner Temporal.Future (active sats) lone True)"
      using csInr by (simp add: insert_neg_beta_in_sats_def insert_into_active_def Let_def split: prod.split)
    have wfl: "wf_Sat_fut proj I obs (absent_below wm_\<alpha> Al) (insert (v, i) ooov\<beta>) v lone"
      by (rule compute_neg_sat_Inr_wf_Sat_fut[where proj=proj and v=v and ooov\<alpha>=Al, OF csInr wfobs invAl wpos])
    have lonef: "seq lone \<le> lowest_out lone \<and> lowest_out lone \<le> highest_out lone \<and> highest_out lone \<le> highest_tp lone"
      using wfl by (auto simp: wf_Sat_fut_unfold)
    from wf[unfolded wf_Sats_fut_live_def]
    have wfa: "\<forall>s\<in>set (active sats). wf_Sat_fut proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v s"
      and srt: "sorted_wrt (\<lambda>a b. highest_tp a < lowest_tp b) (active sats)"
      and nov: "\<not> overlap (active sats) Temporal.Future" by blast+
    have uo: "set (snd (insert_into_active_inner Temporal.Future (active sats) lone True))
        = {lowest_out lone..highest_out lone} - (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
      by (rule insert_into_active_inner_out_fut[OF wfobs wfa srt nov lonef])
    have nrAl: "{lowest_out lone..highest_out lone}
        = {mm. (v, mm, i) \<in> SEQ_fut proj (absent_below wm_\<alpha> Al) (insert (v, i) ooov\<beta>) \<and> tp_qualifies I obs mm i}"
      by (rule compute_neg_sat_Inr_newreach_fut[where proj=proj and v=v and ooov\<alpha>=Al and ooov\<beta>=ooov\<beta>, OF csInr wfobs invAl wpos])
    have nr: "{lowest_out lone..highest_out lone}
        = {mm. (v, mm, i) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v, i) ooov\<beta>) \<and> tp_qualifies I obs mm i}"
    proof -
      have "\<And>mm. ((v, mm, i) \<in> SEQ_fut proj (absent_below wm_\<alpha> Al) (insert (v, i) ooov\<beta>) \<and> tp_qualifies I obs mm i)
            = ((v, mm, i) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v, i) ooov\<beta>) \<and> tp_qualifies I obs mm i)"
      proof
        fix mm assume asm: "(v, mm, i) \<in> SEQ_fut proj (absent_below wm_\<alpha> Al) (insert (v, i) ooov\<beta>) \<and> tp_qualifies I obs mm i"
        hence seqAl: "(v, mm, i) \<in> SEQ_fut proj (absent_below wm_\<alpha> {(w,k). (w,k) \<in> ooov\<alpha> \<and> live_tp m I obs k}) (insert (v, i) ooov\<beta>)"
          and q: "tp_qualifies I obs mm i" by (auto simp: Al_def)
        show "(v, mm, i) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v, i) ooov\<beta>) \<and> tp_qualifies I obs mm i"
          using seq_fut_qual_live_imp_full_fut[OF wfobs imle seqAl q] q by blast
      next
        fix mm assume "(v, mm, i) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v, i) ooov\<beta>) \<and> tp_qualifies I obs mm i"
        thus "(v, mm, i) \<in> SEQ_fut proj (absent_below wm_\<alpha> Al) (insert (v, i) ooov\<beta>) \<and> tp_qualifies I obs mm i"
          by (auto simp: SEQ_fut_def Al_def absent_below_def)
      qed
      thus ?thesis using nrAl by simp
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

lemma insert_neg_beta_fut_pos:
  \<comment> \<open>For a positive \<alpha>-watermark the guarded Future \<beta>-insert coincides with the plain one at \<alpha>f = wm-1:
     the guard wm < tp equals the get_anti_sequence guard Suc(wm-1) < tp (as Suc(wm-1)=wm when 0<wm),
     so both pick the same seq_end.  Lets every proven insert_neg_beta_\<dots> leaf transfer for 0 < wm.\<close>
  assumes wpos: "0 < wmi"
  shows "insert_neg_beta_fut \<alpha>_key \<beta>_key tp I obs wmi mapping
       = insert_neg_beta Temporal.Future \<alpha>_key \<beta>_key tp I obs (wmi - 1) mapping"
proof -
  have g: "\<And>gaps. (if wmi < tp then tp else get_anti_sequence Temporal.Future gaps tp (wmi - 1))
             = get_anti_sequence Temporal.Future gaps tp (wmi - 1)"
  proof -
    fix gaps
    show "(if wmi < tp then tp else get_anti_sequence Temporal.Future gaps tp (wmi - 1))
          = get_anti_sequence Temporal.Future gaps tp (wmi - 1)"
    proof (cases "wmi < tp")
      case True
      hence "Suc (wmi - 1) < tp" using wpos by simp
      hence "get_anti_sequence Temporal.Future gaps tp (wmi - 1) = tp" by (simp add: get_anti_sequence_def)
      thus ?thesis using True by simp
    next
      case False thus ?thesis by simp
    qed
  qed
  show ?thesis
    by (simp add: insert_neg_beta_fut_def insert_neg_beta_def g Let_def cong: option.case_cong)
qed

lemma insert_neg_beta_in_sats_out_empty_fut:
  \<comment> \<open>wm_\<alpha> = 0 empty-run \<beta>-insert (seq_end = i): absent_below 0 = {}, so SEQ_fut is only self-verdicts and
     the reach is the self-point i.  The \<beta> self-fires at i iff it qualifies (and i is not already an old
     \<beta>-verdict), else parks — matching the NEGUNTIL delta.  No 0<wm_\<alpha> needed (the run is vacuously \<alpha>-absent).\<close>
  assumes wfobs: "wf_obs_seq obs"
      and wf: "wf_Sats_fut_live m proj I obs (absent_below 0 ooov\<alpha>) ooov\<beta> v sats"
      and mle: "m \<le> i"
  shows "set (snd (insert_neg_beta_in_sats sats Temporal.Future i I obs i))
       = {mm. (v, mm, i) \<in> SEQ_fut proj (absent_below 0 ooov\<alpha>) (insert (v, i) ooov\<beta>) \<and> tp_qualifies I obs mm i
             \<and> \<not> (\<exists>j. (v, mm, j) \<in> SEQ_fut proj (absent_below 0 ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs mm j)}"
  (is "_ = ?D")
proof -
  have ab0: "absent_below 0 ooov\<alpha> = {}" by (auto simp: absent_below_def)
  have seqself: "\<And>mm j B. ((v, mm, j) \<in> SEQ_fut proj (absent_below 0 ooov\<alpha>) B) = (mm = j \<and> (v, j) \<in> B)"
    by (auto simp: SEQ_fut_def ab0)
  have Dval: "?D = (if tp_qualifies I obs i i \<and> (v, i) \<notin> ooov\<beta> then {i} else {})"
    by (auto simp: seqself)
  obtain result ov where cs: "compute_neg_sat Temporal.Future i I obs i = (result, ov)" by fastforce
  have ov_qb: "ov = qual_band_fut I obs i (Range i i)" using cs by (simp add: compute_neg_sat_def Let_def)
  show ?thesis
  proof (cases result)
    case (Inl sq)
    have csInl: "compute_neg_sat Temporal.Future i I obs i = (Inl sq, ov)" using cs Inl by simp
    have out0: "snd (insert_neg_beta_in_sats sats Temporal.Future i I obs i) = []"
      using csInl by (simp add: insert_neg_beta_in_sats_def insert_into_parked_def Let_def split: prod.split)
    have ovE: "ov = Empty" using csInl by (auto simp: compute_neg_sat_def Let_def split: if_splits)
    have noq: "\<not> tp_qualifies I obs i i"
    proof
      assume q: "tp_qualifies I obs i i"
      have "in_range i (qual_band_fut I obs i (Range i i)) = (in_range i (Range i i) \<and> tp_qualifies I obs i i)"
        by (rule qual_band_fut_in_range[OF wfobs])
      hence "in_range i (qual_band_fut I obs i (Range i i))" using q by (simp add: in_range_def)
      thus False using ovE ov_qb by (simp add: in_range_def)
    qed
    have "?D = {}" using Dval noq by simp
    thus ?thesis using out0 by simp
  next
    case (Inr lone)
    have csInr: "compute_neg_sat Temporal.Future i I obs i = (Inr lone, ov)" using cs Inr by simp
    from compute_neg_sat_Inr_shape_fut[OF csInr]
    have lone_eq: "lone = Sat i i i (low ov) (up ov)" and lohi: "low ov \<le> up ov" by auto
    have out_eq: "snd (insert_neg_beta_in_sats sats Temporal.Future i I obs i)
        = snd (insert_into_active_inner Temporal.Future (active sats) lone True)"
      using csInr by (simp add: insert_neg_beta_in_sats_def insert_into_active_def Let_def split: prod.split)
    have ne: "ov \<noteq> Empty" using csInr by (auto simp: compute_neg_sat_def Let_def split: if_splits)
    obtain lo hi where ov_R: "ov = Range lo hi" using ne by (cases ov) auto
    have memiff: "\<And>q. in_range q ov = (q = i \<and> tp_qualifies I obs i i)"
    proof -
      fix q
      have "in_range q ov = (in_range q (Range i i) \<and> tp_qualifies I obs q i)"
        unfolding ov_qb by (rule qual_band_fut_in_range[OF wfobs])
      thus "in_range q ov = (q = i \<and> tp_qualifies I obs i i)" by (auto simp: in_range_def)
    qed
    have lo_mem: "in_range lo ov" and hi_mem: "in_range hi ov" using ov_R lohi by (simp_all add: in_range_def)
    have loi: "lo = i" and qii: "tp_qualifies I obs i i" using memiff[of lo] lo_mem ov_R by (auto simp: in_range_def)
    have hii: "hi = i" using memiff[of hi] hi_mem ov_R by (auto simp: in_range_def)
    have low_i: "low ov = i" and up_i: "up ov = i" using ov_R loi hii by simp_all
    have sl: "lowest_out lone = i" "highest_out lone = i" "lowest_tp lone = i" "highest_tp lone = i" "seq lone = i"
      by (simp_all add: lone_eq low_i up_i)
    have lonef: "seq lone \<le> lowest_out lone \<and> lowest_out lone \<le> highest_out lone \<and> highest_out lone \<le> highest_tp lone"
      using sl by simp
    from wf[unfolded wf_Sats_fut_live_def]
    have wfa: "\<forall>s\<in>set (active sats). wf_Sat_fut proj I obs (absent_below 0 ooov\<alpha>) ooov\<beta> v s"
      and srt: "sorted_wrt (\<lambda>a b. highest_tp a < lowest_tp b) (active sats)"
      and nov: "\<not> overlap (active sats) Temporal.Future" by blast+
    have uo: "set (snd (insert_into_active_inner Temporal.Future (active sats) lone True))
        = {lowest_out lone..highest_out lone} - (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
      by (rule insert_into_active_inner_out_fut[OF wfobs wfa srt nov lonef])
    have iact: "(i \<in> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})) = ((v, i) \<in> ooov\<beta>)"
    proof
      assume "i \<in> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
      then obtain s where s: "s \<in> set (active sats)" and ms: "i \<in> {lowest_out s..highest_out s}" by blast
      have m1: "lowest_out s \<le> i" and m2: "i \<le> highest_out s" using ms by auto
      have "\<exists>j. (v, i, j) \<in> SEQ_fut proj (absent_below 0 ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs i j"
        by (rule active_out_imp_seq_gc_fut[OF wf s m1 m2])
      thus "(v, i) \<in> ooov\<beta>" by (auto simp: seqself)
    next
      assume vb: "(v, i) \<in> ooov\<beta>"
      have jB: "(v, i) \<in> {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j}" using vb mle by simp
      have sB: "(v, i, i) \<in> SEQ_fut proj (absent_below 0 ooov\<alpha>) {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j}"
        using jB by (simp add: seqself)
      have "\<exists>s\<in>set (active sats). lowest_out s \<le> i \<and> i \<le> highest_out s"
        by (rule seq_imp_active_out_gc_fut[OF wf sB qii])
      thus "i \<in> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})" by auto
    qed
    have "set (snd (insert_neg_beta_in_sats sats Temporal.Future i I obs i))
        = {i} - (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
      using out_eq uo sl by simp
    also have "... = (if (v, i) \<in> ooov\<beta> then {} else {i})" using iact by auto
    also have "... = ?D" using Dval qii by auto
    finally show ?thesis .
  qed
qed


lemma neg_beta_run_absent_reachaware_fut:
  \<comment> \<open>Option A crux (replaces the R2 above-m crux): with the REACH-AWARE pseq the downward walk finds the TRUE
     \<alpha>-break, so the run [walk,i) is FULLY \<alpha>-absent (no \<ge>m restriction) — exactly what the STANDARD
     wf_Sats_fut_live/wf_Sat_fut need, so the heart applies unchanged.  Proof: k in the run \<Longrightarrow> k\<notin>pseq
     (get_anti_sequence_Future_no_break); if (proj v,k)\<in>ooov\<alpha> then k\<ge>m gives k\<in>pseq directly, or k<m gives the
     topmost sub-m \<alpha> ?t\<ge>k with ?t\<in>pseq and walk\<le>?t<i, contradicting no_break at ?t.\<close>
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
  \<comment> \<open>Option A cell wf: the UNCAPPED Future \<beta>-insert over the REACH-AWARE pseq preserves the STANDARD
     wf_Sats_fut_live.  send = the operator's seq_end (if wm_\<alpha><i then i else full walk).  run_abs FULL from
     neg_beta_run_absent_reachaware_fut; send_lb from get_anti_sequence_Future_complete (the run is genuinely
     \<alpha>-absent so no frontier hypothesis is needed).  Heart applied unchanged.\<close>
  assumes wfsats0: "wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v sats0"
      and pinv: "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> (m \<le> k \<or> \<not>(\<exists>j. (proj v, j) \<in> ooov\<alpha> \<and> k < j \<and> j < m))}"
      and wfobs: "wf_obs_seq obs"
      and mi: "m \<le> i"
  shows "wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) (insert (v,i) ooov\<beta>) v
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
  have "wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) (insert (v,i) ooov\<beta>) v
          (fst (insert_neg_beta_in_sats sats0 Temporal.Future i I obs walk))"
    by (rule wf_Sats_fut_live_insert_neg_beta_in_sats[OF wfsats0 wfobs mi run_abs walk_le send_lb])
  thus ?thesis unfolding walk_def by simp
qed

lemma seq_fut_reachaware_imp_full_fut:
  \<comment> \<open>Reach confinement (Option A): a SEQ_fut run that is absent from the REACH-AWARE \<alpha>-set is absent
     from the FULL \<alpha>-set.  Any full-\<alpha> point k in the run that the reach set dropped is sub-m non-topmost;
     the TOPMOST sub-m \<alpha> h (kept by reach) then also lies in the run (k < h < m \<le> i), contradicting
     the run's reach-absence at h.\<close>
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
  \<comment> \<open>Option A output heart: reach-aware pseq \<Longrightarrow> the uncapped walk is the TRUE break, so the sat's reach = the
     FULL SEQ_fut points (reach confinement seq_fut_reachaware_imp_full_fut replaces the live confinement).
     Mirror of insert_neg_beta_in_sats_out_gc_fut with the live \<alpha>-set Al replaced by the reach-aware set Ar.\<close>
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v sats"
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
    have wfl: "wf_Sat_fut proj I obs (absent_below wm_\<alpha> Ar) (insert (v, i) ooov\<beta>) v lone"
      by (rule compute_neg_sat_Inr_wf_Sat_fut[where proj=proj and v=v and ooov\<alpha>=Ar, OF csInr wfobs invAr wpos])
    have lonef: "seq lone \<le> lowest_out lone \<and> lowest_out lone \<le> highest_out lone \<and> highest_out lone \<le> highest_tp lone"
      using wfl by (auto simp: wf_Sat_fut_unfold)
    from wf[unfolded wf_Sats_fut_live_def]
    have wfa: "\<forall>s\<in>set (active sats). wf_Sat_fut proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v s"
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

lemma neg_beta_run_absent_above_m_fut:
  \<comment> \<open>Preservation crux for the relativised \<beta>-WF: the Future \<beta>-insert's absence-run over the LIVE pseq is
     \<alpha>-absent at every run point \<ge> m.  Dead-\<alpha> are all < m so live-\<alpha> in the run are excluded by the walk
     (get_anti_sequence_Future_no_break) after lifting via live_tp_ge; a run point \<ge> m that were \<alpha> would be
     live, hence in the live pseq, contradicting no_break.  This is what the reach-floor-m relaxation of
     conj 6/9 (and wf_Sat_fut's run condition) needs — and verdicts are \<ge> m (frontier_le_verdict_fut), so it
     is also sufficient for the output char.\<close>
  assumes inv: "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> live_tp m I obs k}"
      and iwm: "i \<le> wm_\<alpha>"
      and sk:  "get_anti_sequence Temporal.Future pseq i (wm_\<alpha> - 1) \<le> k"
      and ki:  "k < i"
      and mk:  "m \<le> k"
  shows "(proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>"
proof -
  have kw: "k < wm_\<alpha>" using ki iwm by simp
  have "(proj v, k) \<notin> ooov\<alpha>"
  proof
    assume "(proj v, k) \<in> ooov\<alpha>"
    hence "k \<in> set pseq" using mk inv by (simp add: live_tp_ge)
    moreover have "k \<notin> set pseq" by (rule get_anti_sequence_Future_no_break[OF sk ki])
    ultimately show False by simp
  qed
  thus ?thesis using kw by (simp add: absent_below_def)
qed

lemma qual_band_fut_cap_fut:
  \<comment> \<open>R2 cap: raising the run-bottom from s to max m s leaves the future qual-band unchanged, because no
     verdict below the frontier m qualifies (frontierP) — so the qualifying set over [s,i] and [max m s,i] coincide.\<close>
  assumes fr: "\<And>k. tp_qualifies I obs k i \<Longrightarrow> m \<le> k"
  shows "qual_band_fut I obs i (Ranges.Range (max m s) i) = qual_band_fut I obs i (Ranges.Range s i)"
proof -
  have setQ: "{k \<in> {max m s..i}. tp_qualifies I obs k i} = {k \<in> {s..i}. tp_qualifies I obs k i}"
  proof
    show "{k \<in> {max m s..i}. tp_qualifies I obs k i} \<subseteq> {k \<in> {s..i}. tp_qualifies I obs k i}" by auto
  next
    show "{k \<in> {s..i}. tp_qualifies I obs k i} \<subseteq> {k \<in> {max m s..i}. tp_qualifies I obs k i}"
    proof
      fix k assume "k \<in> {k \<in> {s..i}. tp_qualifies I obs k i}"
      hence ks: "s \<le> k" and ki: "k \<le> i" and qk: "tp_qualifies I obs k i" by auto
      have "m \<le> k" using fr[OF qk] .
      thus "k \<in> {k \<in> {max m s..i}. tp_qualifies I obs k i}" using ks ki qk by auto
    qed
  qed
  show ?thesis by (simp add: qual_band_fut_def Let_def setQ) (meson fr)
qed

lemma insert_neg_beta_in_sats_out_cong_fut:
  \<comment> \<open>R2 cap-invariance: the output SET of insert_neg_beta_in_sats depends only on the reach ov (=qual_band_fut),
     not on the run-bottom seq_end (which only sets the sat's sequence field).  insert_into_active_inner_out_fut
     characterises the output as {lowest_out..highest_out} - existing, a function of ov's low/high alone.\<close>
  assumes wfobs: "wf_obs_seq obs"
      and wfsats: "\<forall>s\<in>set (active sats). wf_Sat_fut proj I obs ooov\<alpha> ooov\<beta> v s"
      and sorted: "sorted_wrt (\<lambda>a b. highest_tp a < lowest_tp b) (active sats)"
      and nov: "\<not> overlap (active sats) Temporal.Future"
      and ov_eq: "qual_band_fut I obs i (Ranges.Range s1 i) = qual_band_fut I obs i (Ranges.Range s2 i)"
  shows "set (snd (insert_neg_beta_in_sats sats Temporal.Future i I obs s1))
       = set (snd (insert_neg_beta_in_sats sats Temporal.Future i I obs s2))"
proof -
  have cs: "\<And>s. compute_neg_sat Temporal.Future i I obs s
      = ((if qual_band_fut I obs i (Ranges.Range s i) = Empty then Inl (Seq i s)
          else Inr (Sat i i s (low (qual_band_fut I obs i (Ranges.Range s i))) (up (qual_band_fut I obs i (Ranges.Range s i))))),
         qual_band_fut I obs i (Ranges.Range s i))"
    by (simp add: compute_neg_sat_def Let_def)
  show ?thesis
  proof (cases "qual_band_fut I obs i (Ranges.Range s1 i) = Empty")
    case True
    hence T2: "qual_band_fut I obs i (Ranges.Range s2 i) = Empty" using ov_eq by simp
    have "insert_neg_beta_in_sats sats Temporal.Future i I obs s1 = insert_into_parked sats (Seq i s1)"
      using cs[of s1] True by (simp add: insert_neg_beta_in_sats_def)
    moreover have "insert_neg_beta_in_sats sats Temporal.Future i I obs s2 = insert_into_parked sats (Seq i s2)"
      using cs[of s2] T2 by (simp add: insert_neg_beta_in_sats_def)
    ultimately show ?thesis by (simp add: insert_into_parked_def Let_def)
  next
    case False
    hence F2: "qual_band_fut I obs i (Ranges.Range s2 i) \<noteq> Empty" using ov_eq by simp
    obtain lo hi where lohi: "qual_band_fut I obs i (Ranges.Range s1 i) = Range lo hi"
      using False by (cases "qual_band_fut I obs i (Ranges.Range s1 i)") auto
    have lohi2: "qual_band_fut I obs i (Ranges.Range s2 i) = Range lo hi" using lohi ov_eq by simp
    have bound: "\<And>s. qual_band_fut I obs i (Ranges.Range s i) = Range lo hi \<Longrightarrow> s \<le> lo \<and> lo \<le> hi \<and> hi \<le> i"
    proof -
      fix s assume q: "qual_band_fut I obs i (Ranges.Range s i) = Range lo hi"
      have "in_range lo (qual_band_fut I obs i (Ranges.Range s i))" and "in_range hi (qual_band_fut I obs i (Ranges.Range s i))"
        using q
        apply (simp add: in_range_def qual_band_fut_le)
        using in_range_def q qual_band_fut_le by force
      hence "in_range lo (Ranges.Range s i)" "in_range hi (Ranges.Range s i)"
        using qual_band_fut_in_range[OF wfobs] by blast+
      thus "s \<le> lo \<and> lo \<le> hi \<and> hi \<le> i" using q in_range_def qual_band_fut_le by force
    qed
    have lonef1: "seq (Sat i i s1 lo hi) \<le> lowest_out (Sat i i s1 lo hi) \<and> lowest_out (Sat i i s1 lo hi) \<le> highest_out (Sat i i s1 lo hi) \<and> highest_out (Sat i i s1 lo hi) \<le> highest_tp (Sat i i s1 lo hi)"
      using bound[OF lohi] by simp
    have lonef2: "seq (Sat i i s2 lo hi) \<le> lowest_out (Sat i i s2 lo hi) \<and> lowest_out (Sat i i s2 lo hi) \<le> highest_out (Sat i i s2 lo hi) \<and> highest_out (Sat i i s2 lo hi) \<le> highest_tp (Sat i i s2 lo hi)"
      using bound[OF lohi2] by simp
    have o1: "insert_neg_beta_in_sats sats Temporal.Future i I obs s1 = insert_into_active Temporal.Future sats (Sat i i s1 lo hi) True"
      using cs[of s1] False lohi by (simp add: insert_neg_beta_in_sats_def)
    have o2: "insert_neg_beta_in_sats sats Temporal.Future i I obs s2 = insert_into_active Temporal.Future sats (Sat i i s2 lo hi) True"
      using cs[of s2] F2 lohi2 by (simp add: insert_neg_beta_in_sats_def)
    have e1: "set (snd (insert_into_active Temporal.Future sats (Sat i i s1 lo hi) True)) = {lo..hi} - (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
      using insert_into_active_inner_out_fut[OF wfobs wfsats sorted nov lonef1] by (simp add: insert_into_active_def Let_def case_prod_beta)
    have e2: "set (snd (insert_into_active Temporal.Future sats (Sat i i s2 lo hi) True)) = {lo..hi} - (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
      using insert_into_active_inner_out_fut[OF wfobs wfsats sorted nov lonef2] by (simp add: insert_into_active_def Let_def case_prod_beta)
    show ?thesis using o1 o2 e1 e2 by simp
  qed
qed

lemma insert_neg_beta_out_gc_fut:
  \<comment> \<open>Future dual of insert_neg_beta_out_gc@NegSince5120: per-cell output = NEGUNTIL \<beta>-delta via the heart
     insert_neg_beta_in_sats_out_gc_fut (frontierP from wm_until_op replaces the Past's exFr; wpos guards the
     \<alpha>-frontier); empty cells via wf_Sats_fut_live_empty_no_liveb; pure \<beta>-delta via negbeta_delta_eq_fut.\<close>
  assumes wf: "wf_negi_gc Temporal.Future m wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
      and wm: "wm_\<beta> \<le> i"
      and mle: "m \<le> wm_\<beta>"
      and frontierP: "\<And>mm. tp_qualifies I obs mm i \<Longrightarrow> m \<le> mm"
      and wpos: "0 < wm_\<alpha>"
  shows "set (map (\<lambda>m. output.Val m (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) (snd (insert_neg_beta Temporal.Future (proj v) v i I obs (f 1 - 1) sats_seqs)))
       = (\<lambda>(w, m). output.Val m (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)) `
           (NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> (insert (v, i) ooov\<beta>) - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)"
proof -
  have imle: "m \<le> i" using mle wm by simp
  from wf[unfolded wf_negi_gc_def]
  have S1: "f 1 = wm_\<alpha>" and S3: "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)" and S5: "attrs 1 = fv_tra \<alpha>"
   and S6: "attrs 2 = fv_tra \<beta>" and Sobs: "wf_obs_seq obs" by blast+
  have pe: "perm_tuple (attrs 2) (attrs 1) = proj" using S3 S5 S6 by simp
  from wf[unfolded wf_negi_gc_Future_unfold] have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
          wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> i < j \<and> j < m))})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> i < j \<and> j < m))} = {}"
    by meson
  from wf[unfolded wf_negi_gc_def] have LIVEB: "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> m \<le> j \<longrightarrow>
       (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats)" by auto
  define D where "D = {mm. (v, mm, i) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v, i) ooov\<beta>) \<and> tp_qualifies I obs mm i
                          \<and> \<not> (\<exists>j. (v, mm, j) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs mm j)}"
  note hk = PKin[rule_format, of "proj v" v]
  have outset: "set (snd (insert_neg_beta Temporal.Future (proj v) v i I obs (f 1 - 1) sats_seqs)) = D"
  proof (cases "sats_seqs (proj v)")
    case None
    from hk None have emptylive: "{k. (proj v, k) \<in> ooov\<alpha> \<and> (m \<le> k \<or> \<not> (\<exists>j. (proj v, j) \<in> ooov\<alpha> \<and> k < j \<and> j < m))} = {}" by (auto split: option.splits)
    have invlive0: "set ([]::nat list) = {k. (proj v, k) \<in> ooov\<alpha> \<and> (m \<le> k \<or> \<not> (\<exists>j. (proj v, j) \<in> ooov\<alpha> \<and> k < j \<and> j < m))}" using emptylive by simp
    have d0: "distinct ([]::nat list)" by simp
    have nolb: "\<not> (\<exists>j. (v, j) \<in> ooov\<beta> \<and> m \<le> j)"
    proof (rule notI)
      assume "\<exists>j. (v, j) \<in> ooov\<beta> \<and> m \<le> j"
      then obtain j where "(v, j) \<in> ooov\<beta>" "m \<le> j" by blast
      with LIVEB obtain inner pseq sats where "sats_seqs (proj v) = Some (inner, pseq)" by blast
      thus False using None by simp
    qed
    have wfe: "wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v (Sats [] [])"
      by (rule wf_Sats_fut_live_empty_no_liveb[OF nolb])
    have out_eq: "snd (insert_neg_beta Temporal.Future (proj v) v i I obs (f 1 - 1) sats_seqs)
        = snd (insert_neg_beta_in_sats (Sats [] []) Temporal.Future i I obs (get_anti_sequence Temporal.Future [] i (f 1 - 1)))"
      using None by (simp add: insert_neg_beta_def Let_def split: prod.split)
    show ?thesis unfolding out_eq D_def S1
      using insert_neg_beta_in_sats_out_reachfut[OF Sobs wfe invlive0 d0 frontierP imle wpos]  S1 out_eq by presburger
  next
    case (Some p)
    obtain inner_map pseq where p: "p = (inner_map, pseq)" by (cases p)
    from hk Some p have dpseq: "distinct pseq"
      and ic: "case inner_map v of Some sats \<Rightarrow> v \<in> fst ` ooov\<beta> \<and> proj v = proj v \<and> wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v sats | None \<Rightarrow> True"
      and invlive: "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> (m \<le> k \<or> \<not> (\<exists>j. (proj v, j) \<in> ooov\<alpha> \<and> k < j \<and> j < m))}" by (auto split: option.splits)
    show ?thesis
    proof (cases "inner_map v")
      case None
      have nolb: "\<not> (\<exists>j. (v, j) \<in> ooov\<beta> \<and> m \<le> j)"
      proof (rule notI)
        assume "\<exists>j. (v, j) \<in> ooov\<beta> \<and> m \<le> j"
        then obtain j where "(v, j) \<in> ooov\<beta>" "m \<le> j" by blast
        with LIVEB obtain inner' pseq' sats' where "sats_seqs (proj v) = Some (inner', pseq') \<and> inner' v = Some sats'" by blast
        thus False using Some p None by auto
      qed
      have wfe: "wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v (Sats [] [])"
        by (rule wf_Sats_fut_live_empty_no_liveb[OF nolb])
      have out_eq: "snd (insert_neg_beta Temporal.Future (proj v) v i I obs (f 1 - 1) sats_seqs)
          = snd (insert_neg_beta_in_sats (Sats [] []) Temporal.Future i I obs (get_anti_sequence Temporal.Future pseq i (f 1 - 1)))"
        using Some p None by (simp add: insert_neg_beta_def Let_def split: prod.split)
      show ?thesis unfolding out_eq D_def S1
        using insert_neg_beta_in_sats_out_reachfut[OF Sobs wfe invlive dpseq frontierP imle wpos] S1 out_eq by presburger
    next
      case (Some sats0)
      have wfsats: "wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v sats0" using ic Some by simp
      have out_eq: "snd (insert_neg_beta Temporal.Future (proj v) v i I obs (f 1 - 1) sats_seqs)
          = snd (insert_neg_beta_in_sats sats0 Temporal.Future i I obs (get_anti_sequence Temporal.Future pseq i (f 1 - 1)))"
        using \<open>sats_seqs (proj v) = Some p\<close> p Some by (simp add: insert_neg_beta_def Let_def split: prod.split)
      show ?thesis unfolding out_eq D_def S1
        using insert_neg_beta_in_sats_out_reachfut[OF Sobs wfsats invlive dpseq frontierP imle wpos] S1 out_eq by presburger
    qed
  qed
  have delta: "NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> (insert (v, i) ooov\<beta>) - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta> = (\<lambda>m. (v, m)) ` D"
    using negbeta_delta_eq_fut[OF pe] by (simp add: D_def)
  show ?thesis using outset delta by (auto simp: image_image)
qed

lemma neg_beta_cell_wf_capped_fut:
  \<comment> \<open>R2 cell wf: the capped Future \<beta>-insert (send = max m walk) preserves wf_Sats_fut_live.  run_abs from the
     crux neg_beta_run_absent_above_m_fut (send \<ge> m); send_lb = max(m,walk) \<le> every qualifying verdict mm via
     frontier (m\<le>mm) + get_anti_sequence_Future_complete (walk\<le>mm — the run [mm,i) is \<alpha>-absent, hence pseq-free).\<close>
  assumes wfsats0: "wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v sats0"
      and pinv: "set pseq = {j. (proj v, j) \<in> ooov\<alpha> \<and> live_tp m I obs j}"
      and wfobs: "wf_obs_seq obs"
      and mi: "m \<le> i"
      and frontierP: "\<And>mm. tp_qualifies I obs mm i \<Longrightarrow> m \<le> mm"
  shows "wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) (insert (v,i) ooov\<beta>) v
           (fst (insert_neg_beta_in_sats sats0 Temporal.Future i I obs
                  (max m (if wm_\<alpha> < i then i else get_anti_sequence Temporal.Future pseq i (wm_\<alpha> - 1)))))"
proof -
  define walk where "walk = (if wm_\<alpha> < i then i else get_anti_sequence Temporal.Future pseq i (wm_\<alpha> - 1))"
  define send where "send = max m walk"
  have walk_le: "walk \<le> i"
    unfolding walk_def using get_anti_sequence_Future_le[of pseq i "wm_\<alpha>-1"] by (cases "wm_\<alpha> < i") auto
  have send_i: "send \<le> i" unfolding send_def using walk_le mi by simp
  have run_abs: "\<forall>k\<in>{send..<i}. (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>"
  proof (cases "wm_\<alpha> < i")
    case True
    hence "send = i" unfolding send_def walk_def using mi by simp
    thus ?thesis by simp
  next
    case False
    hence iwm: "i \<le> wm_\<alpha>" by simp
    have wk: "walk = get_anti_sequence Temporal.Future pseq i (wm_\<alpha> - 1)" unfolding walk_def using False by simp
    show ?thesis
    proof
      fix k assume "k \<in> {send..<i}"
      hence sk0: "send \<le> k" and ki: "k < i" by auto
      have "walk \<le> k" using sk0 unfolding send_def by simp
      hence wlk: "get_anti_sequence Temporal.Future pseq i (wm_\<alpha> - 1) \<le> k" using wk by simp
      have mk: "m \<le> k" using sk0 unfolding send_def by simp
      show "(proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>"
        by (metis (no_types, lifting) absent_below_def assms(2) case_prodI
            get_anti_sequence_Future_no_break iwm ki linorder_not_less live_tp_def mem_Collect_eq mk
            order_less_le_trans wlk)
    qed
  qed
  have send_lb: "\<And>mm. (v, mm, i) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v, i) ooov\<beta>) \<Longrightarrow> tp_qualifies I obs mm i \<Longrightarrow> send \<le> mm"
  proof -
    fix mm assume sq: "(v, mm, i) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) (insert (v, i) ooov\<beta>)" and qm: "tp_qualifies I obs mm i"
    have mmi: "mm \<le> i" using sq by (simp add: SEQ_fut_def)
    have mm_m: "m \<le> mm" using frontierP[OF qm] .
    have runabs: "\<forall>k\<in>{mm..<i}. (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>" using sq by (auto simp: SEQ_fut_def)
    have walk_mm: "walk \<le> mm"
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
    show "send \<le> mm" unfolding send_def using mm_m walk_mm by simp
  qed
  have "wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) (insert (v,i) ooov\<beta>) v
          (fst (insert_neg_beta_in_sats sats0 Temporal.Future i I obs send))"
    by (rule wf_Sats_fut_live_insert_neg_beta_in_sats[OF wfsats0 wfobs mi run_abs send_i send_lb])
  thus ?thesis unfolding send_def walk_def by simp
qed

(* ===== wf_negi_gc_insert_neg_beta_fut : the beta-WF main prize (Future dual of NegSince wf_negi_gc_insert_neg_beta) ===== *)
lemma wf_negi_gc_insert_neg_beta_fut:
  assumes wf: "wf_negi_gc Temporal.Future m wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
      and wm\<beta>: "wm_\<beta> \<le> i"
      and mle: "m \<le> wm_\<beta>"
  shows "wf_negi_gc Temporal.Future m wm_\<alpha> wm_\<beta> ooov\<alpha> (insert (v, i) ooov\<beta>) \<alpha> \<beta> f proj I obs attrs
           (back_index_add_\<beta> (proj v) v back_index) (fst (insert_neg_beta_fut (proj v) v i I obs (f 1) sats_seqs))"
proof -
  let ?R = "\<lambda>\<alpha>_key. {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> i < j \<and> j < m))}"
  let ?\<beta>' = "insert (v, i) ooov\<beta>"
  let ?bi' = "back_index_add_\<beta> (proj v) v back_index"
  let ?ss' = "fst (insert_neg_beta_fut (proj v) v i I obs (f 1) sats_seqs)"
  have mi: "m \<le> i" using mle wm\<beta> by simp
  from wf[unfolded wf_negi_gc_Future_unfold]
  have S1: "f 1 = wm_\<alpha>" and S2: "f 2 = wm_\<beta>" and S3: "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)"
   and Sobs: "wf_obs_seq obs" and S5: "attrs 1 = fv_tra \<alpha>" and S6: "attrs 2 = fv_tra \<beta>"
   and S7: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>" and S8: "length (attrs 1) \<le> length (attrs 2)"
   and S9: "distinct (attrs 1)" and S10: "distinct (attrs 2)"
   and BIp: "\<forall>(a, bs)\<in>set back_index. \<forall>b\<in>set bs. a = proj b"
   and dist\<alpha>: "distinct (back_index_all_\<alpha> back_index)" by blast+
  from wf[unfolded wf_negi_gc_Future_unfold] have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
          wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner \<and> (set pseq = ?R \<alpha>_key)
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> ?R \<alpha>_key = {}"
    by meson
  from wf[unfolded wf_negi_gc_Future_unfold] have OLDdt: "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> m \<le> j \<longrightarrow>
       (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats)" by meson
  have keys: "fst ` set ?bi' = insert (proj v) (fst ` set back_index)" by (metis fst_set_back_index_add_\<beta>)
  have BIp': "\<forall>(a, bs)\<in>set ?bi'. \<forall>b\<in>set bs. a = proj b" by (rule back_index_add_\<beta>_proj[OF BIp refl])
  have dist\<alpha>': "distinct (back_index_all_\<alpha> ?bi')" by (rule back_index_add_\<beta>_distinct_all_\<alpha>[OF dist\<alpha>])
  have PK': "\<forall>\<alpha>_key \<beta>_key. case ?ss' \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ?\<beta>' \<and> \<alpha>_key = proj \<beta>_key \<and>
          wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ?\<beta>' \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set ?bi'
        \<and> set (back_index_all_\<beta> \<alpha>_key ?bi') = dom inner \<and> (set pseq = ?R \<alpha>_key)
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set ?bi' \<and> ?R \<alpha>_key = {}"
  proof (intro allI)
    fix \<alpha>_key \<beta>_key
    note hk = PKin[rule_format, of \<alpha>_key \<beta>_key]
    show "case ?ss' \<alpha>_key of
        Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
          Some sats \<Rightarrow> \<beta>_key \<in> fst ` ?\<beta>' \<and> \<alpha>_key = proj \<beta>_key \<and>
            wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ?\<beta>' \<beta>_key sats
        | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set ?bi'
          \<and> set (back_index_all_\<beta> \<alpha>_key ?bi') = dom inner \<and> (set pseq = ?R \<alpha>_key)
      | None \<Rightarrow> \<alpha>_key \<notin> fst ` set ?bi' \<and> ?R \<alpha>_key = {}"
    proof (cases "\<alpha>_key = proj v")
      case False
      have ss: "?ss' \<alpha>_key = sats_seqs \<alpha>_key"
        by (auto simp: insert_neg_beta_fut_def Let_def case_prod_beta False fun_upd_other split: option.splits prod.splits)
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
          and ic: "case inner \<beta>_key of Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key sats | None \<Rightarrow> True"
          and ak: "\<alpha>_key \<in> fst ` set back_index" and dm: "set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner"
          and sp: "set pseq = ?R \<alpha>_key" by (auto split: option.splits)
        have ic': "case inner \<beta>_key of Some sats \<Rightarrow> \<beta>_key \<in> fst ` ?\<beta>' \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ?\<beta>' \<beta>_key sats | None \<Rightarrow> True"
        proof (cases "inner \<beta>_key")
          case None thus ?thesis by simp
        next
          case (Some sats)
          with ic have bk: "\<beta>_key \<in> fst ` ooov\<beta>" and pe: "\<alpha>_key = proj \<beta>_key"
            and wfs: "wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key sats" by auto
          have bkv: "\<beta>_key \<noteq> v" using pe False by metis
          have wfs': "wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ?\<beta>' \<beta>_key sats"
          proof -
            have eq: "wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ?\<beta>' \<beta>_key sats = wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key sats"
              using bkv by (intro wf_Sats_fut_live_cong) auto
            show ?thesis using wfs eq by simp
          qed
          show ?thesis using Some bk pe wfs' by auto
        qed
        show ?thesis using ssv d ic' ak dm sp ink b\<beta>eq by (auto split: option.splits)
      qed
    next
      case True
      have pvk: "proj v \<in> fst ` set ?bi'" using keys by simp
      have b\<beta>eq: "back_index_all_\<beta> (proj v) ?bi' = List.insert v (back_index_all_\<beta> (proj v) back_index)"
        by (simp add: back_index_all_\<beta>_add_\<beta>)
      show ?thesis
      proof (cases "sats_seqs (proj v)")
        case None
        let ?seq0 = "if wm_\<alpha> < i then i else get_anti_sequence Temporal.Future [] i (wm_\<alpha> - 1)"
        let ?sats' = "fst (insert_neg_beta_in_sats (Sats [] []) Temporal.Future i I obs ?seq0)"
        have ssv: "?ss' (proj v) = Some ((Map.empty)(v \<mapsto> ?sats'), [])"
          using None by (auto simp: insert_neg_beta_fut_def Let_def case_prod_beta S1 split: prod.splits)
        from hk None True have pvbi: "proj v \<notin> fst ` set back_index"
          and emp\<alpha>: "?R (proj v) = {}" by (auto split: option.splits)
        have pinv: "set [] = {k. (proj v, k) \<in> ooov\<alpha> \<and> (m \<le> k \<or> \<not> (\<exists>j. (proj v, j) \<in> ooov\<alpha> \<and> k < j \<and> j < m))}"
          using emp\<alpha> by simp
        have nolv: "\<And>j. (v, j) \<in> ooov\<beta> \<Longrightarrow> \<not> m \<le> j"
        proof -
          fix j assume vj: "(v, j) \<in> ooov\<beta>"
          show "\<not> m \<le> j"
          proof
            assume lj: "m \<le> j"
            from OLDdt vj lj have "\<exists>inner pseq sats. sats_seqs (proj v) = Some (inner, pseq) \<and> inner v = Some sats" by blast
            thus False using None by auto
          qed
        qed
        have wf_empty: "wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v (Sats [] [])"
          using nolv by (auto simp: wf_Sats_fut_live_def SEQ_fut_def)
        have hwf: "wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ?\<beta>' v ?sats'"
          using neg_beta_cell_wf_reachfut[where proj=proj and v=v, OF wf_empty pinv Sobs mi] .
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
          thus ?thesis using ssv \<open>\<alpha>_key = proj v\<close> hwf pvk pinv dom_eq emp\<alpha> by simp
        next
          case False
          thus ?thesis using ssv \<open>\<alpha>_key = proj v\<close> pvk pinv dom_eq emp\<alpha> by (simp split: option.splits)
        qed
      next
        case (Some p)
        obtain inner_map pseq where p: "p = (inner_map, pseq)" by (cases p)
        let ?seq0 = "if wm_\<alpha> < i then i else get_anti_sequence Temporal.Future pseq i (wm_\<alpha> - 1)"
        let ?sats0 = "(case inner_map v of Some s \<Rightarrow> s | None \<Rightarrow> Sats [] [])"
        let ?sats' = "fst (insert_neg_beta_in_sats ?sats0 Temporal.Future i I obs ?seq0)"
        have ssv: "?ss' (proj v) = Some (inner_map(v \<mapsto> ?sats'), pseq)"
          using Some p by (auto simp: insert_neg_beta_fut_def Let_def case_prod_beta S1 split: prod.splits)
        note hkv = PKin[rule_format, of "proj v" v]
        from hkv Some p True have dpseq: "distinct pseq"
          and icv: "case inner_map v of Some sats \<Rightarrow> v \<in> fst ` ooov\<beta> \<and> proj v = proj v \<and> wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v sats | None \<Rightarrow> True"
          and dmv: "set (back_index_all_\<beta> (proj v) back_index) = dom inner_map"
          and spv: "set pseq = ?R (proj v)" by (auto split: option.splits)
        have wf_sats0: "wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v ?sats0"
        proof (cases "inner_map v")
          case None
          have nolv: "\<And>j. (v, j) \<in> ooov\<beta> \<Longrightarrow> \<not> m \<le> j"
          proof -
            fix j assume vj: "(v, j) \<in> ooov\<beta>"
            show "\<not> m \<le> j"
            proof
              assume lj: "m \<le> j"
              from OLDdt vj lj obtain inner pseq sats where sq2: "sats_seqs (proj v) = Some (inner, pseq)" and iv2: "inner v = Some sats" by blast
              have "inner = inner_map" using sq2 Some p by simp
              thus False using iv2 None by simp
            qed
          qed
          show ?thesis using None nolv by (auto simp: wf_Sats_fut_live_def SEQ_fut_def)
        next
          case (Some sats) hence "wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v sats" using icv by simp
          thus ?thesis using Some by simp
        qed
        have pinv: "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> (m \<le> k \<or> \<not> (\<exists>j. (proj v, j) \<in> ooov\<alpha> \<and> k < j \<and> j < m))}"
          using spv by simp
        have hwf: "wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ?\<beta>' v ?sats'"
          using neg_beta_cell_wf_reachfut[where proj=proj and v=v, OF wf_sats0 pinv Sobs mi] .
        have dom_eq: "set (back_index_all_\<beta> (proj v) ?bi') = dom (inner_map(v \<mapsto> ?sats'))"
          using b\<beta>eq dmv by simp
        show ?thesis
        proof (cases "\<beta>_key = v")
          case True
          thus ?thesis using ssv \<open>\<alpha>_key = proj v\<close> hwf pvk dpseq spv dom_eq by simp
        next
          case False
          have inb: "(inner_map(v \<mapsto> ?sats')) \<beta>_key = inner_map \<beta>_key" using False by simp
          from hk Some p True have icb: "case inner_map \<beta>_key of Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> proj v = proj \<beta>_key \<and> wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key sats | None \<Rightarrow> True" by (auto split: option.splits)
          have icb': "case inner_map \<beta>_key of Some sats \<Rightarrow> \<beta>_key \<in> fst ` ?\<beta>' \<and> proj v = proj \<beta>_key \<and> wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ?\<beta>' \<beta>_key sats | None \<Rightarrow> True"
          proof (cases "inner_map \<beta>_key")
            case None thus ?thesis by simp
          next
            case (Some sats)
            with icb have bk: "\<beta>_key \<in> fst ` ooov\<beta>" and pe: "proj v = proj \<beta>_key"
              and wfs: "wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key sats" by auto
            have bkv: "\<beta>_key \<noteq> v" using False by blast
            have wfs': "wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ?\<beta>' \<beta>_key sats"
            proof -
              have eq: "wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ?\<beta>' \<beta>_key sats = wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key sats"
                using bkv by (intro wf_Sats_fut_live_cong) auto
              show ?thesis using wfs eq by simp
            qed
            show ?thesis using Some bk pe wfs' by auto
          qed
          show ?thesis using ssv inb icb' \<open>\<alpha>_key = proj v\<close> pvk dpseq spv dom_eq by (simp split: option.splits)
        qed
      qed
    qed
  qed
  have NEW': "\<forall>b j. (b, j) \<in> ?\<beta>' \<and> m \<le> j \<longrightarrow>
       (\<exists>inner pseq sats. ?ss' (proj b) = Some (inner, pseq) \<and> inner b = Some sats)"
  proof (intro allI impI, elim conjE)
    fix b j assume bj: "(b, j) \<in> ?\<beta>'" and aj: "m \<le> j"
    show "\<exists>inner pseq sats. ?ss' (proj b) = Some (inner, pseq) \<and> inner b = Some sats"
    proof (cases "(b, j) = (v, i)")
      case True
      hence bv: "b = v" by simp
      show ?thesis
      proof (cases "sats_seqs (proj v)")
        case None
        let ?seq0 = "if wm_\<alpha> < i then i else get_anti_sequence Temporal.Future [] i (wm_\<alpha> - 1)"
        let ?sats' = "fst (insert_neg_beta_in_sats (Sats [] []) Temporal.Future i I obs ?seq0)"
        have "?ss' (proj v) = Some ((Map.empty)(v \<mapsto> ?sats'), [])"
          using None by (auto simp: insert_neg_beta_fut_def Let_def case_prod_beta S1 split: prod.splits)
        thus ?thesis using bv by auto
      next
        case (Some p)
        obtain inner_map pseq where p: "p = (inner_map, pseq)" by (cases p)
        let ?seq0 = "if wm_\<alpha> < i then i else get_anti_sequence Temporal.Future pseq i (wm_\<alpha> - 1)"
        let ?sats' = "fst (insert_neg_beta_in_sats (case inner_map v of Some s \<Rightarrow> s | None \<Rightarrow> Sats [] []) Temporal.Future i I obs ?seq0)"
        have "?ss' (proj v) = Some (inner_map(v \<mapsto> ?sats'), pseq)"
          using Some p by (auto simp: insert_neg_beta_fut_def Let_def case_prod_beta S1 split: prod.splits)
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
          by (auto simp: insert_neg_beta_fut_def Let_def case_prod_beta False fun_upd_other split: option.splits prod.splits)
        thus ?thesis using sqb innb by auto
      next
        case True
        let ?seq0 = "if wm_\<alpha> < i then i else get_anti_sequence Temporal.Future pseq_b i (wm_\<alpha> - 1)"
        let ?sats' = "fst (insert_neg_beta_in_sats (case inner_b v of Some s \<Rightarrow> s | None \<Rightarrow> Sats [] []) Temporal.Future i I obs ?seq0)"
        have sqv: "sats_seqs (proj v) = Some (inner_b, pseq_b)" using sqb True by simp
        have ss'v: "?ss' (proj v) = Some (inner_b(v \<mapsto> ?sats'), pseq_b)"
          using sqv by (auto simp: insert_neg_beta_fut_def Let_def case_prod_beta S1 split: prod.splits)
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
  show ?thesis unfolding wf_negi_gc_Future_unfold
    using S1 S2 S3 Sobs S5 S6 S7 S8 S9 S10 BIp' dist\<alpha>' PK' NEW' by meson
qed

lemma insert_neg_beta_fut_out:
  \<comment> \<open>Output of the guarded Future \<beta>-insert = NEGUNTIL delta, for ALL wm_\<alpha>.  0<f 1 via the bridge to the
     proven insert_neg_beta_out_gc_fut; f 1=0 (wm_\<alpha>=0) via the empty-run inner leaf.  No wpos hypothesis.\<close>
  assumes wf: "wf_negi_gc Temporal.Future m wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
      and wm: "wm_\<beta> \<le> i"
      and mle: "m \<le> wm_\<beta>"
      and frontierP: "\<And>mm. tp_qualifies I obs mm i \<Longrightarrow> m \<le> mm"
  shows "set (map (\<lambda>m. output.Val m (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) (snd (insert_neg_beta_fut (proj v) v i I obs (f 1) sats_seqs)))
       = (\<lambda>(w, m). output.Val m (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)) `
           (NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> (insert (v, i) ooov\<beta>) - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)"
proof (cases "0 < f 1")
  case True
  have S1: "f 1 = wm_\<alpha>" using wf by (simp add: wf_negi_gc_def)
  have wpos: "0 < wm_\<alpha>" using True S1 by simp
  have "insert_neg_beta_fut (proj v) v i I obs (f 1) sats_seqs = insert_neg_beta Temporal.Future (proj v) v i I obs (f 1 - 1) sats_seqs"
    by (rule insert_neg_beta_fut_pos[OF True])
  thus ?thesis using insert_neg_beta_out_gc_fut[OF wf wm mle frontierP wpos] by simp
next
  case False
  hence f0: "f 1 = 0" by simp
  from wf[unfolded wf_negi_gc_def]
  have S1: "f 1 = wm_\<alpha>" and S3: "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)" and S5: "attrs 1 = fv_tra \<alpha>"
   and S6: "attrs 2 = fv_tra \<beta>" and Sobs: "wf_obs_seq obs" by blast+
  have w0: "wm_\<alpha> = 0" using S1 f0 by simp
  have pe: "perm_tuple (attrs 2) (attrs 1) = proj" using S3 S5 S6 by simp
  have imle: "m \<le> i" using mle wm by simp
  from wf[unfolded wf_negi_gc_Future_unfold] have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
          wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> i < j \<and> j < m))})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> i < j \<and> j < m))} = {}"
    by meson
  from wf[unfolded wf_negi_gc_def] have LIVEB: "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> m \<le> j \<longrightarrow>
       (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats)" by auto
  define D where "D = {mm. (v, mm, i) \<in> SEQ_fut proj (absent_below 0 ooov\<alpha>) (insert (v, i) ooov\<beta>) \<and> tp_qualifies I obs mm i
                          \<and> \<not> (\<exists>j. (v, mm, j) \<in> SEQ_fut proj (absent_below 0 ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs mm j)}"
  note hk = PKin[rule_format, of "proj v" v]
  have si: "\<And>gaps. (if f 1 < i then i else get_anti_sequence Temporal.Future gaps i (f 1 - 1)) = i"
    using f0 by (cases "0 < i") (auto simp: get_anti_sequence_def)
  have outset: "set (snd (insert_neg_beta_fut (proj v) v i I obs (f 1) sats_seqs)) = D"
  proof (cases "sats_seqs (proj v)")
    case None
    have nolb: "\<not> (\<exists>j. (v, j) \<in> ooov\<beta> \<and> m \<le> j)"
    proof (rule notI)
      assume "\<exists>j. (v, j) \<in> ooov\<beta> \<and> m \<le> j"
      then obtain j where "(v, j) \<in> ooov\<beta>" "m \<le> j" by blast
      with LIVEB obtain inner pseq sats where "sats_seqs (proj v) = Some (inner, pseq)" by blast
      thus False using None by simp
    qed
    have wfe: "wf_Sats_fut_live m proj I obs (absent_below 0 ooov\<alpha>) ooov\<beta> v (Sats [] [])"
      by (rule wf_Sats_fut_live_empty_no_liveb[OF nolb])
    have oe: "snd (insert_neg_beta_fut (proj v) v i I obs (f 1) sats_seqs) = snd (insert_neg_beta_in_sats (Sats [] []) Temporal.Future i I obs i)"
      using None by (simp add: insert_neg_beta_fut_def Let_def si split: prod.split)
    show ?thesis unfolding oe D_def by (rule insert_neg_beta_in_sats_out_empty_fut[OF Sobs wfe imle])
  next
    case (Some p)
    obtain inner_map pseq where p: "p = (inner_map, pseq)" by (cases p)
    from hk Some p have ic: "case inner_map v of Some sats \<Rightarrow> v \<in> fst ` ooov\<beta> \<and> proj v = proj v \<and> wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v sats | None \<Rightarrow> True"
      by (auto split: option.splits)
    show ?thesis
    proof (cases "inner_map v")
      case None
      have nolb: "\<not> (\<exists>j. (v, j) \<in> ooov\<beta> \<and> m \<le> j)"
      proof (rule notI)
        assume "\<exists>j. (v, j) \<in> ooov\<beta> \<and> m \<le> j"
        then obtain j where "(v, j) \<in> ooov\<beta>" "m \<le> j" by blast
        with LIVEB obtain inner' pseq' sats' where "sats_seqs (proj v) = Some (inner', pseq') \<and> inner' v = Some sats'" by blast
        thus False using Some p None by auto
      qed
      have wfe: "wf_Sats_fut_live m proj I obs (absent_below 0 ooov\<alpha>) ooov\<beta> v (Sats [] [])"
        by (rule wf_Sats_fut_live_empty_no_liveb[OF nolb])
      have oe: "snd (insert_neg_beta_fut (proj v) v i I obs (f 1) sats_seqs) = snd (insert_neg_beta_in_sats (Sats [] []) Temporal.Future i I obs i)"
        using Some p None by (simp add: insert_neg_beta_fut_def Let_def si split: prod.split)
      show ?thesis unfolding oe D_def by (rule insert_neg_beta_in_sats_out_empty_fut[OF Sobs wfe imle])
    next
      case (Some sats0)
      have wfsats: "wf_Sats_fut_live m proj I obs (absent_below 0 ooov\<alpha>) ooov\<beta> v sats0" using ic Some w0 by simp
      have oe: "snd (insert_neg_beta_fut (proj v) v i I obs (f 1) sats_seqs) = snd (insert_neg_beta_in_sats sats0 Temporal.Future i I obs i)"
        using \<open>sats_seqs (proj v) = Some p\<close> p Some by (simp add: insert_neg_beta_fut_def Let_def si split: prod.split)
      show ?thesis unfolding oe D_def by (rule insert_neg_beta_in_sats_out_empty_fut[OF Sobs wfsats imle])
    qed
  qed
  have delta: "NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> (insert (v, i) ooov\<beta>) - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta> = (\<lambda>m. (v, m)) ` D"
    using negbeta_delta_eq_fut[OF pe] unfolding D_def w0 by simp
  show ?thesis using outset delta by (auto simp: image_image)
qed

lemma insert_neg_beta_in_sats_parked_le_empty_fut:
  \<comment> \<open>Empty-run (seq_end = i) insert preserves the parked invariant sequence \<le> beta_tp: Inr leaves parked
     untouched, Inl adds Seq i i (i \<le> i).  Used for the wm_\<alpha> = 0 seqmax (the \<notin>absent_below 0 = {} disjunct
     is then trivial).\<close>
  assumes pmax: "\<forall>s\<in>set (parked sats). sequence s \<le> beta_tp s"
  shows "\<forall>s\<in>set (parked (fst (insert_neg_beta_in_sats sats Temporal.Future i I obs i))). sequence s \<le> beta_tp s"
proof -
  obtain res r where cs: "compute_neg_sat Temporal.Future i I obs i = (res, r)" by fastforce
  show ?thesis
  proof (cases res)
    case (Inr sat_val)
    have "insert_neg_beta_in_sats sats Temporal.Future i I obs i = insert_into_active Temporal.Future sats sat_val True"
      using cs Inr by (simp add: insert_neg_beta_in_sats_def Let_def case_prod_beta)
    hence "parked (fst (insert_neg_beta_in_sats sats Temporal.Future i I obs i)) = parked sats"
      by (simp add: insert_into_active_def case_prod_beta)
    thus ?thesis using pmax by simp
  next
    case (Inl seq_val)
    have shp: "seq_val = Seq i i" using cs Inl by (auto simp: compute_neg_sat_def Let_def split: if_splits)
    have "insert_neg_beta_in_sats sats Temporal.Future i I obs i = insert_into_parked sats seq_val"
      using cs Inl by (simp add: insert_neg_beta_in_sats_def Let_def case_prod_beta)
    thus ?thesis using pmax shp by (auto simp: insert_into_parked_def Let_def split: if_splits)
  qed
qed

lemma insert_neg_beta_fut_seqmax:
  \<comment> \<open>Guarded Future \<beta>-insert preserves sats_maximal_fut, all wm_\<alpha>.  0<f 1 via the bridge; f 1=0 (wm_\<alpha>=0)
     via absent_below 0 = {} (active + \<or>-disjunct trivial) + insert_neg_beta_in_sats_parked_le_empty_fut.\<close>
  assumes wf: "wf_negi_gc Temporal.Future m wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
      and sm: "sats_maximal_fut proj (absent_below wm_\<alpha> ooov\<alpha>) sats_seqs"
      and wm\<beta>: "wm_\<beta> \<le> i"
      and mle: "m \<le> wm_\<beta>"
  shows "sats_maximal_fut proj (absent_below wm_\<alpha> ooov\<alpha>) (fst (insert_neg_beta_fut (proj v) v i I obs (f 1) sats_seqs))"
proof (cases "0 < f 1")
  case True
  have "insert_neg_beta_fut (proj v) v i I obs (f 1) sats_seqs = insert_neg_beta Temporal.Future (proj v) v i I obs (f 1 - 1) sats_seqs"
    by (rule insert_neg_beta_fut_pos[OF True])
  moreover have S1: "f 1 = wm_\<alpha>" using wf by (simp add: wf_negi_gc_def)
  ultimately show ?thesis using insert_neg_beta_seqmax_gc_fut[OF wf sm wm\<beta> mle] by simp
next
  case False
  hence f0: "f 1 = 0" by simp
  have S1: "f 1 = wm_\<alpha>" using wf by (simp add: wf_negi_gc_def)
  have w0: "wm_\<alpha> = 0" using S1 f0 by simp
  have ab0: "absent_below wm_\<alpha> ooov\<alpha> = {}" using w0 by (auto simp: absent_below_def)
  have si: "\<And>gaps. (if f 1 < i then i else get_anti_sequence Temporal.Future gaps i (f 1 - 1)) = i"
    using f0 by (cases "0 < i") (auto simp: get_anti_sequence_def)
  have pked: "\<forall>\<alpha>k inn pq \<beta>k sts. (fst (insert_neg_beta_fut (proj v) v i I obs (f 1) sats_seqs)) \<alpha>k = Some (inn, pq) \<longrightarrow> inn \<beta>k = Some sts \<longrightarrow> (\<forall>s\<in>set (parked sts). sequence s \<le> beta_tp s)"
  proof (intro allI impI)
    fix \<alpha>k inn pq \<beta>k sts
    assume a: "(fst (insert_neg_beta_fut (proj v) v i I obs (f 1) sats_seqs)) \<alpha>k = Some (inn, pq)" and b: "inn \<beta>k = Some sts"
    show "\<forall>s\<in>set (parked sts). sequence s \<le> beta_tp s"
    proof (cases "sats_seqs (proj v)")
      case None
      have res: "fst (insert_neg_beta_fut (proj v) v i I obs (f 1) sats_seqs) = sats_seqs(proj v \<mapsto> (Map.empty(v \<mapsto> fst (insert_neg_beta_in_sats (Sats [] []) Temporal.Future i I obs i)), []))"
        using None by (simp add: insert_neg_beta_fut_def Let_def si case_prod_beta)
      show ?thesis
      proof (cases "\<alpha>k = proj v")
        case True
        hence "inn = Map.empty(v \<mapsto> fst (insert_neg_beta_in_sats (Sats [] []) Temporal.Future i I obs i))" using a res by simp
        hence "sts = fst (insert_neg_beta_in_sats (Sats [] []) Temporal.Future i I obs i)" using b by (auto split: if_splits)
        thus ?thesis using insert_neg_beta_in_sats_parked_le_empty_fut[of "Sats [] []" i I obs] by simp
      next
        case False
        hence "sats_seqs \<alpha>k = Some (inn, pq)" using a res by simp
        thus ?thesis using sm b parked_seq_maximal_fut_def sats_maximal_fut_def by blast
      qed
    next
      case (Some ip)
      obtain inner0 pseq0 where ip: "ip = (inner0, pseq0)" by (cases ip)
      have spv: "sats_seqs (proj v) = Some (inner0, pseq0)" using Some ip by simp
      define s0 where "s0 = (case inner0 v of None \<Rightarrow> Sats [] [] | Some s \<Rightarrow> s)"
      have res: "fst (insert_neg_beta_fut (proj v) v i I obs (f 1) sats_seqs) = sats_seqs(proj v \<mapsto> (inner0(v \<mapsto> fst (insert_neg_beta_in_sats s0 Temporal.Future i I obs i)), pseq0))"
        using spv by (simp add: insert_neg_beta_fut_def Let_def si case_prod_beta s0_def)
      have pmax0: "\<forall>s\<in>set (parked s0). sequence s \<le> beta_tp s"
      proof (cases "inner0 v")
        case None thus ?thesis by (simp add: s0_def)
      next
        case (Some s) thus ?thesis using sm spv by (auto simp: s0_def sats_maximal_fut_def parked_seq_maximal_fut_def) blast
      qed
      show ?thesis
      proof (cases "\<alpha>k = proj v")
        case True
        hence "inn = inner0(v \<mapsto> fst (insert_neg_beta_in_sats s0 Temporal.Future i I obs i))" using a res by simp
        thus ?thesis
        proof (cases "\<beta>k = v")
          case True
          hence "sts = fst (insert_neg_beta_in_sats s0 Temporal.Future i I obs i)" using b \<open>inn = _\<close> by (simp split: if_splits)
          thus ?thesis using insert_neg_beta_in_sats_parked_le_empty_fut[OF pmax0] by simp
        next
          case False
          hence "inner0 \<beta>k = Some sts" using b \<open>inn = _\<close> by simp
          thus ?thesis using sm spv parked_seq_maximal_fut_def sats_maximal_fut_def by blast
        qed
      next
        case False
        hence "sats_seqs \<alpha>k = Some (inn, pq)" using a res by simp
        thus ?thesis using sm b by (auto simp: sats_maximal_fut_def parked_seq_maximal_fut_def) blast
      qed
    qed
  qed
  show ?thesis unfolding sats_maximal_fut_def
  proof (intro allI impI)
    fix \<alpha>k inn pq \<beta>k sts
    assume a: "(fst (insert_neg_beta_fut (proj v) v i I obs (f 1) sats_seqs)) \<alpha>k = Some (inn, pq)" and b: "inn \<beta>k = Some sts"
    have "\<forall>s\<in>set (parked sts). sequence s \<le> beta_tp s" using pked a b by blast
    thus "active_seq_maximal_fut proj (absent_below wm_\<alpha> ooov\<alpha>) \<beta>k sts \<and> parked_seq_maximal_fut proj (absent_below wm_\<alpha> ooov\<alpha>) \<beta>k sts"
      by (simp add: active_seq_maximal_fut_def parked_seq_maximal_fut_def ab0)
  qed
qed

lemma neg_until_op_step_Val_max_gc:
  \<comment> \<open>Val step (dual of neg_since_op_step_Val_max_gc@NegSince5470): k=1 \<alpha>-break (NEGUNTIL anti-mono \<Rightarrow> empty
     delta), k=2 \<beta>-insert (NEGUNTIL delta).  Assembles the proven _fut leaves (k=1) + the (a) stubs (k=2).\<close>
  assumes wf:  "wf_negi_gc Temporal.Future m wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
      and sm:  "sats_maximal_fut proj (absent_below wm_\<alpha> ooov\<alpha>) sats_seqs"
      and wm:  "if k = 1 then wm_\<alpha> \<le> i else wm_\<beta> \<le> i"
      and mlea: "m \<le> wm_\<alpha>"
      and mleb: "m \<le> wm_\<beta>"
      and frontierP: "\<And>mm. tp_qualifies I obs mm i \<Longrightarrow> m \<le> mm"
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
  obtain ss' outp where ib: "insert_neg_beta_fut (proj v) v i I obs (f 1) sats_seqs = (ss', outp)"
    by (cases "insert_neg_beta_fut (proj v) v i I obs (f 1) sats_seqs") auto
  have Meq: "M = neg_until_op f proj I obs attrs (back_index_add_\<beta> (proj v) v back_index) ss'"
    and outeq: "out = map (\<lambda>m. output.Val m (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) outp"
    using st False k2 ib by (simp_all add: Let_def case_prod_beta)
  have wm2: "wm_\<beta> \<le> i" using wm False by simp
  have e: "ss' = fst (insert_neg_beta_fut (proj v) v i I obs (f 1) sats_seqs)" using ib by simp
  have op: "outp = snd (insert_neg_beta_fut (proj v) v i I obs (f 1) sats_seqs)" using ib by simp
  have wf': "wf_negi_gc Temporal.Future m wm_\<alpha> wm_\<beta> ooov\<alpha> (insert (v, i) ooov\<beta>) \<alpha> \<beta> f proj I obs attrs (back_index_add_\<beta> (proj v) v back_index) ss'"
    unfolding e by (rule wf_negi_gc_insert_neg_beta_fut[OF wf wm2 mleb])
  have max': "sats_maximal_fut proj (absent_below wm_\<alpha> ooov\<alpha>) ss'"
    unfolding e by (rule insert_neg_beta_fut_seqmax[OF wf sm wm2 mleb])
  have outeq': "set out = (\<lambda>(w, m). output.Val m (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)) ` (NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> (insert (v, i) ooov\<beta>) - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)"
    unfolding outeq op by (rule insert_neg_beta_fut_out[OF wf wm2 mleb frontierP])
  show ?thesis using Meq wf' max' outeq' False
    by (auto intro!: exI[where x="back_index_add_\<beta> (proj v) v back_index"] exI[where x=ss'] simp: case_prod_beta cong: image_cong)
qed

lemma clean_up_inner_mapping_lookup_some_fut:
  \<comment> \<open>Future twin of clean_up_inner_mapping_lookup_some@NegSince: a surviving \<beta>-key traces to the
     original sat AND exposes the per-sat clean_up_sats relation (for the subset/maximality carry).\<close>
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
  \<comment> \<open>Future twin of clean_up_temporal_preserves_sats_maximal@NegSince: cleaned active/parked lists are
     SUBSETS of the originals (clean_up_sats_subset_fut), so maximality carries.  Slot ooov\<alpha> unchanged.\<close>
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

\<comment> \<open>=== TS/Adv-extend neg_compute_results Future leaves (duals)  \<dash> STUBBED.  Same forward sat-geometry
   family as the (a) \<beta>-insert leaves (heart = wf_Sats_fut_live from the absence-run). ===\<close>
lemma update_time_sats_parked_wf_fut_live:
  \<comment> \<open>live copy of update_time_sats_parked_wf_fut@Until10687 (parked conjuncts shared; swap def).\<close>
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
  \<comment> \<open>live copy of update_time_union_cover_fut@Until10798: SEQ_fut completeness relativised to the live
     \<beta>-slot {(b,j). (b,j)\<in>ooov\<beta> \<and> m\<le>j} (input C5 from wf_Sats_fut_live_def, same set on the conclusion),
     plus the live parked readiness.\<close>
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
  \<comment> \<open>live copy of update_time_sats_kept_wf_fut@Until10713 \<dash> uses only the shared per-sat/structural
     conjuncts (1,2,4,5,9), identical in wf_Sats_fut_live; swap the extraction def.\<close>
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
  \<comment> \<open>live copy of update_time_sats_updates_wf_fut@Until10761 \<dash> shared conjuncts + the LIVE parked
     readiness update_time_parked'_ready_live_fut in place of the positive one.\<close>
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
  \<comment> \<open>each Sat produced by the active-merge fold has its highest_tp achieved by some input
     (kept/updates): the cluster merge (set_merge_fut) takes Max of the cluster's highest_tp, and
     clusters are finite nonempty subsets of the inputs.  Underlies naive frontier survival (m \<le> highest_tp)
     for the Future TS wf preservation.\<close>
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
  \<comment> \<open>naive frontier survival (m \<le> highest_tp / m \<le> beta_tp) for update_sats_time Future: output active
     anchors are achieved by an input active highest_tp (ku_reg) or an input parked beta_tp (unparked);
     output parked beta_tps are a subset of input parked beta_tps.  Dual of update_sats_time_all_alive@NegSince1377.\<close>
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
  \<comment> \<open>live variant of wf_Sats_update_sats_time_fut@Until10862 (dual of wf_Sats_update_sats_time_live@NegSince1490).\<close>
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

lemma neg_compute_results_dom_fut:
  \<comment> \<open>Future twin of neg_compute_results_dom@NegSince2222 (proof mode-agnostic via neg_compute_results_def).\<close>
  "(fst (neg_compute_results_fut mval wmi tp obs' I back_index sats_seqs) \<alpha>_key = None)
     = (\<alpha>_key \<notin> fst ` set back_index)"
  by (simp add: neg_compute_results_fut_def Let_def map_of_zip_map set_back_index_all_\<alpha>)

lemma neg_compute_results_lookup_fut:
  \<comment> \<open>Future twin of neg_compute_results_lookup@NegSince2228.\<close>
  assumes a: "sats_seqs \<alpha>_key = Some (inner, pseq)" and m: "\<alpha>_key \<in> fst ` set back_index"
  shows "fst (neg_compute_results_fut mval wmi tp obs' I back_index sats_seqs) \<alpha>_key
       = Some (map_of (zip (back_index_all_\<beta> \<alpha>_key back_index)
              (map (\<lambda>\<beta>. fst (case inner \<beta> of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res_fut mval wmi tp sats obs' I pseq))
                   (back_index_all_\<beta> \<alpha>_key back_index))), pseq)"
  using a m by (simp add: neg_compute_results_fut_def Let_def map_of_zip_map set_back_index_all_\<alpha> comp_def)

lemma anti_pseq_fn_seq_idem_live_fut:
  \<comment> \<open>guarded plain-walk recompute idem over the REACH-AWARE pseq (Option A): guard case \<dash> the wf
     run forces an empty run (sequence = beta_tp) above the watermark; walk case \<dash> gle via
     run-absence (get_anti_sequence_Future_complete), gge via the reach guarantee (the settled break
     \<open>sequence - 1\<close> is an \<alpha> that is either \<ge> m or, the run being \<alpha>-free up to beta_tp \<ge> m, the
     TOPMOST \<alpha> below m, hence KEPT by the reach GC \<dash> the walk cannot pass it).\<close>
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

lemma anti_pseq_fn_sat_idem_live_fut:
  \<comment> \<open>active dual over the LIVE opseq (anchor lowest_tp, run [seq, lowest_tp) \<subseteq> absent_below).\<close>
  assumes run: "\<forall>k\<in>{seq s ..< lowest_tp s}. (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>"
      and bm:  "seq s \<le> lowest_tp s"
      and inv: "set pseq \<subseteq> {k. (proj v, k) \<in> ooov\<alpha>}"
  shows "anti_pseq_fn_sat Temporal.Future s pseq (wm_\<alpha> - 1) = s"
proof -
  let ?gas = "get_anti_sequence Temporal.Future pseq (lowest_tp s) (wm_\<alpha> - 1)"
  have gle: "?gas \<le> seq s"
  proof (cases "Suc (wm_\<alpha> - 1) < lowest_tp s")
    case True
    have geq: "?gas = lowest_tp s" using True by (simp add: get_anti_sequence_def)
    have "seq s = lowest_tp s"
    proof (rule ccontr)
      assume "seq s \<noteq> lowest_tp s"
      hence lt: "seq s < lowest_tp s" using bm by simp
      have "lowest_tp s - 1 \<in> {seq s ..< lowest_tp s}" using lt by auto
      hence "(proj v, lowest_tp s - 1) \<in> absent_below wm_\<alpha> ooov\<alpha>" using run by blast
      hence "lowest_tp s - 1 < wm_\<alpha>" by (simp add: absent_below_def)
      hence "lowest_tp s \<le> wm_\<alpha>" using lt by linarith
      thus False using True by (cases wm_\<alpha>) auto
    qed
    thus ?thesis using geq by simp
  next
    case sf: False
    show ?thesis
    proof (rule get_anti_sequence_Future_complete[OF sf])
      fix k assume a: "seq s \<le> k" and b: "k < lowest_tp s"
      have "(proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>" using run a b by auto
      hence "(proj v, k) \<notin> ooov\<alpha>" by (simp add: absent_below_def)
      thus "k \<notin> set pseq" using inv by blast
    qed
  qed
  have "max (seq s) ?gas = seq s" using gle by (simp add: max.absorb1)
  thus ?thesis by (cases s) (simp add: anti_pseq_fn_sat_def)
qed

lemma anti_pseq_fn_sat_idem_reach_fut:
  \<comment> \<open>m-guarded active recompute idem over the REACH-AWARE pseq: straddlers/above-watermark KEEP (guard);
     walk regime (m \<le> lowest_tp \<le> wm_\<alpha>) \<dash> gle via run-absence, gge via the reach guarantee (the
     settled break \<open>seq - 1\<close> is \<ge> m or the topmost sub-m \<alpha>, hence in the reach pseq).\<close>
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
  \<comment> \<open>Future dual of update_sat_no_fire_Range@NegSince520: no-fire identity for in-range qual_bands
     within \<open>[seq, highest_tp]\<close> (the Future clamp window).\<close>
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

lemma anti_pseq_fn_sat_fut_geom:
  \<comment> \<open>the m-guarded active re-anchor changes ONLY \<open>seq\<close> \<dash> tp/out endpoints carry over.\<close>
  "lowest_tp (anti_pseq_fn_sat_fut mval wmi s pseq) = lowest_tp s
 \<and> highest_tp (anti_pseq_fn_sat_fut mval wmi s pseq) = highest_tp s
 \<and> lowest_out (anti_pseq_fn_sat_fut mval wmi s pseq) = lowest_out s
 \<and> highest_out (anti_pseq_fn_sat_fut mval wmi s pseq) = highest_out s"
  by (cases s) (simp add: anti_pseq_fn_sat_fut_def)

lemma anti_pseq_fn_seq_fut_geom:
  \<comment> \<open>the guarded parked re-anchor keeps \<open>beta_tp\<close>.\<close>
  "beta_tp (anti_pseq_fn_seq_fut wmi sv pseq) = beta_tp sv"
  by (cases sv) (simp add: anti_pseq_fn_seq_fut_def)

lemma anti_pseq_fn_seq_fut_bm:
  \<comment> \<open>the re-walked sequence never exceeds the anchor.\<close>
  shows "sequence (anti_pseq_fn_seq_fut i sv pseq) \<le> beta_tp sv"
  using get_anti_sequence_Future_le[of pseq "beta_tp sv" "i - 1"]
  by (auto simp: anti_pseq_fn_seq_fut_def)

lemma anti_pseq_fn_sat_fut_extend_run:
  \<comment> \<open>Adv frontier-extend, active run leg: keep cases carry the OLD run into the grown region
     (\<open>absent_below wm_\<alpha> \<subseteq> absent_below i\<close>); walk case = the Option A crux at anchor \<open>lowest_tp\<close>.\<close>
  assumes run: "\<forall>k\<in>{seq s ..< lowest_tp s}. (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>"
      and rinv: "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> (m \<le> k \<or> \<not> (\<exists>j. (proj v, j) \<in> ooov\<alpha> \<and> k < j \<and> j < m))}"
      and le: "wm_\<alpha> \<le> i"
  shows "\<forall>k\<in>{seq (anti_pseq_fn_sat_fut m i s pseq) ..< lowest_tp s}. (proj v, k) \<in> absent_below i ooov\<alpha>"
proof (cases "lowest_tp s < m \<or> i < lowest_tp s")
  case True
  have sq: "seq (anti_pseq_fn_sat_fut m i s pseq) = seq s" using True by (simp add: anti_pseq_fn_sat_fut_def)
  show ?thesis unfolding sq
  proof
    fix k assume "k \<in> {seq s ..< lowest_tp s}"
    hence "(proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>" using run by blast
    thus "(proj v, k) \<in> absent_below i ooov\<alpha>" using le by (auto simp: absent_below_def)
  qed
next
  case False
  hence manchor: "m \<le> lowest_tp s" and ble: "lowest_tp s \<le> i" by auto
  have sq: "seq (anti_pseq_fn_sat_fut m i s pseq) = get_anti_sequence Temporal.Future pseq (lowest_tp s) (i - 1)"
    using False by (simp add: anti_pseq_fn_sat_fut_def)
  show ?thesis
  proof
    fix k assume "k \<in> {seq (anti_pseq_fn_sat_fut m i s pseq) ..< lowest_tp s}"
    hence sk: "get_anti_sequence Temporal.Future pseq (lowest_tp s) (i - 1) \<le> k" and kb: "k < lowest_tp s"
      using sq by auto
    show "(proj v, k) \<in> absent_below i ooov\<alpha>"
      by (rule neg_beta_run_absent_reachaware_fut[where proj=proj and v=v, OF rinv manchor sk kb ble])
  qed
qed

lemma anti_pseq_fn_sat_fut_extend_maximal:
  \<comment> \<open>Adv frontier-extend, active maximality leg.  Keep cases: straddlers' breaks are genuine \<alpha>
     (seq - 1 < wm_\<alpha> when the run is nonempty, else the run-empty keep pins seq at lowest_tp whose
     predecessor is \<ge> i under the watermark guard or an \<alpha> via the old maximality); walk case: the
     walk's predecessor is in the pseq.\<close>
  assumes run: "\<forall>k\<in>{seq s ..< lowest_tp s}. (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>"
      and bm: "seq s \<le> lowest_tp s"
      and sm: "seq s = 0 \<or> (proj v, seq s - 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>"
      and rinv: "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> (m \<le> k \<or> \<not> (\<exists>j. (proj v, j) \<in> ooov\<alpha> \<and> k < j \<and> j < m))}"
      and le: "wm_\<alpha> \<le> i"
      and mlew: "m \<le> wm_\<alpha>"
  shows "seq (anti_pseq_fn_sat_fut m i s pseq) = 0 \<or>
         (proj v, seq (anti_pseq_fn_sat_fut m i s pseq) - 1) \<notin> absent_below i ooov\<alpha>"
proof (cases "lowest_tp s < m \<or> i < lowest_tp s")
  case True
  have sq: "seq (anti_pseq_fn_sat_fut m i s pseq) = seq s" using True by (simp add: anti_pseq_fn_sat_fut_def)
  show ?thesis
  proof (cases "seq s = 0")
    case True thus ?thesis unfolding sq by simp
  next
    case pos0: False
    hence pos: "0 < seq s" by simp
    from True show ?thesis
    proof
      assume strad: "lowest_tp s < m"
      have "seq s - 1 < wm_\<alpha>" using bm strad mlew pos by linarith
      hence "(proj v, seq s - 1) \<in> ooov\<alpha>" using sm pos by (auto simp: absent_below_def)
      thus ?thesis unfolding sq by (simp add: absent_below_def)
    next
      assume abv: "i < lowest_tp s"
      show ?thesis
      proof (cases "seq s < lowest_tp s")
        case True
        have "seq s < wm_\<alpha>"
        proof -
          have "seq s \<in> {seq s ..< lowest_tp s}" using True by simp
          hence "(proj v, seq s) \<in> absent_below wm_\<alpha> ooov\<alpha>" using run by blast
          thus ?thesis by (simp add: absent_below_def)
        qed
        hence "seq s - 1 < wm_\<alpha>" by simp
        hence "(proj v, seq s - 1) \<in> ooov\<alpha>" using sm pos by (auto simp: absent_below_def)
        thus ?thesis unfolding sq by (simp add: absent_below_def)
      next
        case False
        hence "seq s = lowest_tp s" using bm by simp
        hence "seq s - 1 \<ge> i" using abv by simp
        thus ?thesis unfolding sq by (auto simp: absent_below_def)
      qed
    qed
  qed
next
  case False
  have sq: "seq (anti_pseq_fn_sat_fut m i s pseq) = get_anti_sequence Temporal.Future pseq (lowest_tp s) (i - 1)"
    using False by (simp add: anti_pseq_fn_sat_fut_def)
  from False have ble: "lowest_tp s \<le> i" by auto
  let ?B = "filter (\<lambda>g. g < lowest_tp s) pseq"
  show ?thesis
  proof (cases "Suc (i - 1) < lowest_tp s")
    case True
    hence "get_anti_sequence Temporal.Future pseq (lowest_tp s) (i - 1) = lowest_tp s" by (simp add: get_anti_sequence_def)
    moreover have "lowest_tp s - 1 \<ge> i \<or> lowest_tp s = 0" using True by (cases i) auto
    ultimately show ?thesis unfolding sq by (auto simp: absent_below_def)
  next
    case sf: False
    show ?thesis
    proof (cases "?B = []")
      case True
      hence "get_anti_sequence Temporal.Future pseq (lowest_tp s) (i - 1) = 0" using sf by (simp add: get_anti_sequence_def)
      thus ?thesis unfolding sq by simp
    next
      case ne: False
      have exB: "\<exists>x. x \<in> set pseq \<and> x < lowest_tp s"
      proof -
        obtain x xs where "?B = x # xs" using ne by (cases ?B) auto
        hence "x \<in> set ?B" by simp
        thus ?thesis by auto
      qed
      have gv: "get_anti_sequence Temporal.Future pseq (lowest_tp s) (i - 1) = Max (set ?B) + 1"
        using sf ne by (simp add: get_anti_sequence_def Let_def)
      have "Max (set ?B) \<in> set ?B" by (metis ne list.set_finite set_empty Max_in)
      hence "Max (set ?B) \<in> set pseq" by simp
      hence "(proj v, Max (set ?B)) \<in> ooov\<alpha>" using rinv by auto
      thus ?thesis unfolding sq gv by (simp add: absent_below_def)
    qed
  qed
qed

lemma update_sat_seq_extend_wf_fut:
  \<comment> \<open>Adv frontier-extend heart (Future dual of update_sat_seq_extend_wf@NegSince541): obs UNCHANGED,
     the re-anchored seq EXTENDS DOWNWARD to the reach-protected walk and the \<alpha>-slot grows
     \<open>absent_below wm_\<alpha> \<rightarrow> absent_below i\<close>.  The qual_band over the longer range grows downward
     (\<open>qual_band_fut_extend_down\<close>, upper bound kept); the new low verdicts sit on the extended absence
     run bounded by the extend legs; old verdicts carry by \<open>absent_below\<close>/SEQ_fut monotonicity.\<close>
  assumes wfobs:  "wf_obs_seq obs"
      and old:    "wf_Sat_fut proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v s"
      and eok:    "sat_endpoints_ok_fut I obs s"
      and sm:     "seq s = 0 \<or> (proj v, seq s - 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>"
      and rinv:   "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> (m \<le> k \<or> \<not> (\<exists>j. (proj v, j) \<in> ooov\<alpha> \<and> k < j \<and> j < m))}"
      and le:     "wm_\<alpha> \<le> i"
      and mlew:   "m \<le> wm_\<alpha>"
  shows "wf_Sat_fut proj I obs (absent_below i ooov\<alpha>) ooov\<beta> v
           (if new_output_fut (anti_pseq_fn_sat_fut m i s pseq) (qual_band_fut I obs (lowest_tp s) (Ranges.Range (seq (anti_pseq_fn_sat_fut m i s pseq)) (highest_tp s))) \<or> new_output_fut (anti_pseq_fn_sat_fut m i s pseq) (qual_band_fut I obs (highest_tp s) (Ranges.Range (seq (anti_pseq_fn_sat_fut m i s pseq)) (highest_tp s)))
            then fst (update_sat Temporal.Future (anti_pseq_fn_sat_fut m i s pseq)
                  (qual_band_fut I obs (lowest_tp s) (Ranges.Range (seq (anti_pseq_fn_sat_fut m i s pseq)) (highest_tp s)))
                  (qual_band_fut I obs (highest_tp s) (Ranges.Range (seq (anti_pseq_fn_sat_fut m i s pseq)) (highest_tp s))))
            else (anti_pseq_fn_sat_fut m i s pseq))"
proof -
  define ns where "ns = seq (anti_pseq_fn_sat_fut m i s pseq)"
  have ltRA: "lowest_tp (anti_pseq_fn_sat_fut m i s pseq) = lowest_tp s"
   and htRA: "highest_tp (anti_pseq_fn_sat_fut m i s pseq) = highest_tp s"
   and loRA: "lowest_out (anti_pseq_fn_sat_fut m i s pseq) = lowest_out s"
   and hoRA: "highest_out (anti_pseq_fn_sat_fut m i s pseq) = highest_out s"
    using anti_pseq_fn_sat_fut_geom by (metis)+
  obtain a1 b1 a2 b2 where
        apl: "qual_band_fut I obs (lowest_tp s) (Ranges.Range (seq s) (highest_tp s)) = Range a1 b1"
    and aph: "qual_band_fut I obs (highest_tp s) (Ranges.Range (seq s) (highest_tp s)) = Range a2 b2"
    and lo_eq: "lowest_out s = max a1 (seq s)"
    and ho_eq: "highest_out s = min b2 (highest_tp s)"
    and a2ho: "a2 \<le> highest_out s"
    using eok by (auto simp: sat_endpoints_ok_fut_def)
  from old have preo: "wf_Sat_pre Temporal.Future proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v s"
    and outo: "{lowest_out s..highest_out s} = {q. \<exists>j. (v,q,j) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s \<and> tp_qualifies I obs q j}"
    by (auto simp: wf_Sat_fut_def)
  from preo have ltht: "lowest_tp s \<le> highest_tp s" and loho: "lowest_out s \<le> highest_out s"
    and seqht: "seq s \<le> highest_tp s" and lolt: "lowest_out s \<le> lowest_tp s"
    and hoht: "highest_out s \<le> highest_tp s" and seqlo: "seq s \<le> lowest_out s"
    and blt\<beta>: "(v, lowest_tp s) \<in> ooov\<beta>" and bht\<beta>: "(v, highest_tp s) \<in> ooov\<beta>"
    and runo: "\<forall>k\<in>{seq s ..< lowest_tp s}. (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>"
    by (auto simp: wf_Sat_pre_Future_unfold)
  have bm: "seq s \<le> lowest_tp s" using seqlo lolt by simp
  \<comment> \<open>the extended seq is dominated by the old; run and maximality over absent_below i\<close>
  have nsle: "ns \<le> seq s"
  proof (cases "lowest_tp s < m \<or> i < lowest_tp s")
    case True thus ?thesis unfolding ns_def by (cases s) (simp add: anti_pseq_fn_sat_fut_def)
  next
    case False
    hence lti: "lowest_tp s \<le> i" by auto
    have sf: "\<not> Suc (i - 1) < lowest_tp s" using lti by (cases i) auto
    have sq: "ns = get_anti_sequence Temporal.Future pseq (lowest_tp s) (i - 1)"
      unfolding ns_def using False by (cases s) (simp add: anti_pseq_fn_sat_fut_def)
    have "get_anti_sequence Temporal.Future pseq (lowest_tp s) (i - 1) \<le> seq s"
    proof (rule get_anti_sequence_Future_complete[OF sf])
      fix k assume a: "seq s \<le> k" and b: "k < lowest_tp s"
      have "(proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>" using runo a b by auto
      hence "(proj v, k) \<notin> ooov\<alpha>" by (simp add: absent_below_def)
      thus "k \<notin> set pseq" using rinv by auto
    qed
    thus ?thesis using sq by simp
  qed
  have nslt: "ns \<le> lowest_tp s"
  proof (cases "lowest_tp s < m \<or> i < lowest_tp s")
    case True thus ?thesis unfolding ns_def using bm by (cases s) (simp add: anti_pseq_fn_sat_fut_def)
  next
    case False
    have sq: "ns = get_anti_sequence Temporal.Future pseq (lowest_tp s) (i - 1)"
      unfolding ns_def using False by (cases s) (simp add: anti_pseq_fn_sat_fut_def)
    show ?thesis unfolding sq by (rule get_anti_sequence_Future_le)
  qed
  have runi: "\<forall>k\<in>{ns ..< lowest_tp s}. (proj v, k) \<in> absent_below i ooov\<alpha>"
    unfolding ns_def by (rule anti_pseq_fn_sat_fut_extend_run[where proj=proj and v=v, OF runo rinv le])
  have smaxi: "ns = 0 \<or> (proj v, ns - 1) \<notin> absent_below i ooov\<alpha>"
    unfolding ns_def by (rule anti_pseq_fn_sat_fut_extend_maximal[where proj=proj and v=v, OF runo bm sm rinv le mlew])
  \<comment> \<open>qual_band over the LONGER range: upper bound kept, lower drops\<close>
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
  have res_eq: "fst (update_sat Temporal.Future (anti_pseq_fn_sat_fut m i s pseq)
                  (qual_band_fut I obs (lowest_tp s) (Ranges.Range ns (highest_tp s)))
                  (qual_band_fut I obs (highest_tp s) (Ranges.Range ns (highest_tp s))))
              = Sat (lowest_tp s) (highest_tp s) ns (max a1d ns) (min b2 (highest_tp s))"
    unfolding apl' aph' using a1lo b2ho
    by (simp add: update_sat_def Let_def min_def max_def ltRA htRA loRA hoRA ns_def[symmetric])
  have nsht: "ns \<le> highest_tp s" using nslt ltht by simp
  \<comment> \<open>bound: every SEQ_fut-qual q (anchor in [lowest_tp,highest_tp]) over absent_below i lands in the band\<close>
  have bound: "\<And>j q. lowest_tp s \<le> j \<Longrightarrow> j \<le> highest_tp s \<Longrightarrow> q \<le> j \<Longrightarrow> (\<forall>k\<in>{q..<j}. (proj v,k) \<in> absent_below i ooov\<alpha>)
                 \<Longrightarrow> tp_qualifies I obs q j \<Longrightarrow> q \<in> {max a1d ns .. min b2 (highest_tp s)}"
  proof -
    fix j q assume ltj: "lowest_tp s \<le> j" and jht: "j \<le> highest_tp s"
      and qj: "q \<le> j" and runj: "\<forall>k\<in>{q..<j}. (proj v,k) \<in> absent_below i ooov\<alpha>" and irq: "tp_qualifies I obs q j"
    have qns: "ns \<le> q"
    proof (rule ccontr)
      assume "\<not> ns \<le> q" hence qlt: "q < ns" by simp
      hence nspos: "0 < ns" by simp
      have "ns - 1 < j" using nslt ltj nspos by linarith
      moreover have "q \<le> ns - 1" using qlt by simp
      ultimately have "ns - 1 \<in> {q..<j}" by simp
      hence "(proj v, ns - 1) \<in> absent_below i ooov\<alpha>" using runj by blast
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
  \<comment> \<open>reach: that band equals the SEQ_fut-qual set over absent_below i\<close>
  have reach': "{max a1d ns .. min b2 (highest_tp s)} = {q. \<exists>j. (v,q,j) \<in> SEQ_fut proj (absent_below i ooov\<alpha>) ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s \<and> tp_qualifies I obs q j}"
  proof (rule equalityI; rule subsetI)
    fix q assume qin: "q \<in> {max a1d ns .. min b2 (highest_tp s)}"
    have qns: "ns \<le> q" and qa1d: "a1d \<le> q" and qb2: "q \<le> b2" and qht: "q \<le> highest_tp s" using qin by auto
    consider (mid) "lowest_out s \<le> q \<and> q \<le> highest_out s" | (low) "q < lowest_out s"
      using qin ho_eq by force
    then show "q \<in> {q. \<exists>j. (v,q,j) \<in> SEQ_fut proj (absent_below i ooov\<alpha>) ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s \<and> tp_qualifies I obs q j}"
    proof cases
      case mid
      hence "q \<in> {lowest_out s .. highest_out s}" by simp
      with outo obtain j where j: "(v,q,j) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta>" "lowest_tp s \<le> j" "j \<le> highest_tp s" "tp_qualifies I obs q j" by blast
      have "absent_below wm_\<alpha> ooov\<alpha> \<subseteq> absent_below i ooov\<alpha>" using le by (auto simp: absent_below_def)
      hence "(v,q,j) \<in> SEQ_fut proj (absent_below i ooov\<alpha>) ooov\<beta>" using j(1) by (auto simp: SEQ_fut_def)
      with j(2,3,4) show ?thesis by blast
    next
      case low
      have qb1: "q \<le> b1" using low loa1 qual_band_fut_le[OF apl] by simp
      have runlt: "\<forall>k\<in>{q..<lowest_tp s}. (proj v,k) \<in> absent_below i ooov\<alpha>" using runi qns by auto
      have "(v,q,lowest_tp s) \<in> SEQ_fut proj (absent_below i ooov\<alpha>) ooov\<beta>"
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
    fix q assume "q \<in> {q. \<exists>j. (v,q,j) \<in> SEQ_fut proj (absent_below i ooov\<alpha>) ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s \<and> tp_qualifies I obs q j}"
    then obtain j where jb1: "lowest_tp s \<le> j" and jb2: "j \<le> highest_tp s" and sqj: "(v,q,j) \<in> SEQ_fut proj (absent_below i ooov\<alpha>) ooov\<beta>" and irj: "tp_qualifies I obs q j" by blast
    have qj: "q \<le> j" and rj: "\<forall>k\<in>{q..<j}. (proj v,k) \<in> absent_below i ooov\<alpha>" using sqj by (auto simp: SEQ_fut_def)
    show "q \<in> {max a1d ns .. min b2 (highest_tp s)}" by (rule bound[OF jb1 jb2 qj rj irj])
  qed
  have lo'ho': "max a1d ns \<le> min b2 (highest_tp s)" using loa1 a1d ho_eq loho hoht nsle seqlo by simp
  have rs': "region_subsumes_fut proj I obs (absent_below i ooov\<alpha>) v (Sat (lowest_tp s) (highest_tp s) ns (max a1d ns) (min b2 (highest_tp s)))"
    unfolding region_subsumes_fut_def Sat.sel
  proof (intro allI impI, elim conjE)
    fix tp q assume tlt: "lowest_tp s \<le> tp" and tht: "tp \<le> highest_tp s" and qt: "q \<le> tp"
      and irt: "tp_qualifies I obs q tp" and runq: "\<forall>k\<in>{q ..< tp}. (proj v,k) \<in> absent_below i ooov\<alpha>"
    have "q \<in> {max a1d ns .. min b2 (highest_tp s)}" by (rule bound[OF tlt tht qt runq irt])
    thus "max a1d ns \<le> q \<and> q \<le> min b2 (highest_tp s)" by simp
  qed
  have mixed: "\<forall>k\<in>{Suc (lowest_tp s)..highest_tp s - 1}. (proj v, k) \<in> absent_below i ooov\<alpha> \<or> (v, k) \<in> ooov\<beta>"
  proof
    fix k assume k: "k \<in> {Suc (lowest_tp s)..highest_tp s - 1}"
    have "(proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha> \<or> (v, k) \<in> ooov\<beta>" using preo k by (auto simp: wf_Sat_pre_Future_unfold)
    thus "(proj v, k) \<in> absent_below i ooov\<alpha> \<or> (v, k) \<in> ooov\<beta>" using le by (auto simp: absent_below_def)
  qed
  have a1dns: "max a1d ns \<le> lowest_tp s"
  proof -
    have "a1d \<le> lowest_tp s" using a1d loa1 lolt by simp
    thus ?thesis using nslt by simp
  qed
  have pre': "wf_Sat_pre Temporal.Future proj I obs (absent_below i ooov\<alpha>) ooov\<beta> v (Sat (lowest_tp s) (highest_tp s) ns (max a1d ns) (min b2 (highest_tp s)))"
    using ltht lo'ho' nsht a1dns blt\<beta> bht\<beta> mixed runi
    by (auto simp: wf_Sat_pre_Future_unfold)
  have coreWf: "wf_Sat_fut proj I obs (absent_below i ooov\<alpha>) ooov\<beta> v (fst (update_sat Temporal.Future (anti_pseq_fn_sat_fut m i s pseq) (qual_band_fut I obs (lowest_tp s) (Ranges.Range ns (highest_tp s))) (qual_band_fut I obs (highest_tp s) (Ranges.Range ns (highest_tp s)))))"
    unfolding res_eq using pre' reach' rs' by (simp add: wf_Sat_fut_def)
  have RAeq: "anti_pseq_fn_sat_fut m i s pseq = Sat (lowest_tp s) (highest_tp s) ns (lowest_out s) (highest_out s)"
    unfolding ns_def by (cases s) (simp add: anti_pseq_fn_sat_fut_def)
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
  have nofire: "\<not> (new_output_fut (anti_pseq_fn_sat_fut m i s pseq) (qual_band_fut I obs (lowest_tp s) (Ranges.Range ns (highest_tp s))) \<or> new_output_fut (anti_pseq_fn_sat_fut m i s pseq) (qual_band_fut I obs (highest_tp s) (Ranges.Range ns (highest_tp s)))) \<Longrightarrow> fst (update_sat Temporal.Future (anti_pseq_fn_sat_fut m i s pseq) (qual_band_fut I obs (lowest_tp s) (Ranges.Range ns (highest_tp s))) (qual_band_fut I obs (highest_tp s) (Ranges.Range ns (highest_tp s)))) = anti_pseq_fn_sat_fut m i s pseq"
  proof -
    assume nc: "\<not> (new_output_fut (anti_pseq_fn_sat_fut m i s pseq) (qual_band_fut I obs (lowest_tp s) (Ranges.Range ns (highest_tp s))) \<or> new_output_fut (anti_pseq_fn_sat_fut m i s pseq) (qual_band_fut I obs (highest_tp s) (Ranges.Range ns (highest_tp s))))"
    have np: "\<not> new_output_fut (Sat (lowest_tp s) (highest_tp s) ns (lowest_out s) (highest_out s)) (Ranges.Range a1d b1)" using nc apl' RAeq by simp
    have nc2: "\<not> new_output_fut (Sat (lowest_tp s) (highest_tp s) ns (lowest_out s) (highest_out s)) (Ranges.Range a2d b2)" using nc aph' RAeq by simp
    have "fst (update_sat Temporal.Future (Sat (lowest_tp s) (highest_tp s) ns (lowest_out s) (highest_out s)) (Ranges.Range a1d b1) (Ranges.Range a2d b2)) = Sat (lowest_tp s) (highest_tp s) ns (lowest_out s) (highest_out s)"
      by (rule update_sat_no_fire_Range_fut[OF np nc2]) (use nslo hoht a1dl b1ht a2dl b2ht qual_band_fut_le[OF apl'] qual_band_fut_le[OF aph'] in simp_all)
    thus ?thesis unfolding apl' aph' RAeq by simp
  qed
  show ?thesis using coreWf nofire
    apply (cases "new_output_fut (anti_pseq_fn_sat_fut m i s pseq) (qual_band_fut I obs (lowest_tp s) (Ranges.Range (seq (anti_pseq_fn_sat_fut m i s pseq)) (highest_tp s))) \<or> new_output_fut (anti_pseq_fn_sat_fut m i s pseq) (qual_band_fut I obs (highest_tp s) (Ranges.Range (seq (anti_pseq_fn_sat_fut m i s pseq)) (highest_tp s)))")
     apply (auto simp: ns_def[symmetric])
    done
qed

lemma update_time_parked_wf_pre_fut:
  \<comment> \<open>Future dual of update_time_parked_wf_pre@NegSince499: the still-parked output of
     split_on_opt_time_passive stays sorted / run-\<subseteq> / \<beta>-anchored from parked facts alone
     (wf_Sat_pre level \<dash> the Adv-extend intermediate state is not full wf_Sats).\<close>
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

lemma anti_pseq_fn_seq_fut_extend_run:
  \<comment> \<open>Adv frontier-extend, parked run leg: the guarded re-walk at the ADVANCED watermark \<open>i\<close> yields a
     run inside the GROWN absence region \<open>absent_below i\<close>.  Guard case (\<open>i < beta_tp\<close>): empty run.
     Walk case: the Option A crux at anchor \<open>beta_tp\<close>, frontier \<open>i\<close>.\<close>
  assumes rinv: "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> (m \<le> k \<or> \<not> (\<exists>j. (proj v, j) \<in> ooov\<alpha> \<and> k < j \<and> j < m))}"
      and manchor: "m \<le> beta_tp sv"
  shows "\<forall>k\<in>{sequence (anti_pseq_fn_seq_fut i sv pseq) ..< beta_tp sv}. (proj v, k) \<in> absent_below i ooov\<alpha>"
proof (cases "i < beta_tp sv")
  case True thus ?thesis by (simp add: anti_pseq_fn_seq_fut_def)
next
  case False
  hence ble: "beta_tp sv \<le> i" by simp
  have sq: "sequence (anti_pseq_fn_seq_fut i sv pseq) = get_anti_sequence Temporal.Future pseq (beta_tp sv) (i - 1)"
    using False by (simp add: anti_pseq_fn_seq_fut_def)
  show ?thesis
  proof
    fix k assume "k \<in> {sequence (anti_pseq_fn_seq_fut i sv pseq) ..< beta_tp sv}"
    hence sk: "get_anti_sequence Temporal.Future pseq (beta_tp sv) (i - 1) \<le> k" and kb: "k < beta_tp sv"
      using sq by auto
    show "(proj v, k) \<in> absent_below i ooov\<alpha>"
      by (rule neg_beta_run_absent_reachaware_fut[where proj=proj and v=v, OF rinv manchor sk kb ble])
  qed
qed

lemma anti_pseq_fn_seq_fut_extend_maximal:
  \<comment> \<open>Adv frontier-extend, parked maximality leg: the re-walked sequence is maximal w.r.t.
     \<open>absent_below i\<close> \<dash> its predecessor is an \<alpha>-break (in the pseq) or \<ge> the new watermark (guard).\<close>
  assumes rinv: "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> (m \<le> k \<or> \<not> (\<exists>j. (proj v, j) \<in> ooov\<alpha> \<and> k < j \<and> j < m))}"
  shows "sequence (anti_pseq_fn_seq_fut i sv pseq) = 0 \<or>
         (proj v, sequence (anti_pseq_fn_seq_fut i sv pseq) - 1) \<notin> absent_below i ooov\<alpha>"
proof (cases "i < beta_tp sv")
  case True
  have sq: "sequence (anti_pseq_fn_seq_fut i sv pseq) = beta_tp sv" using True by (simp add: anti_pseq_fn_seq_fut_def)
  have "beta_tp sv - 1 \<ge> i" using True by simp
  thus ?thesis unfolding sq by (auto simp: absent_below_def)
next
  case False
  have sq: "sequence (anti_pseq_fn_seq_fut i sv pseq) = get_anti_sequence Temporal.Future pseq (beta_tp sv) (i - 1)"
    using False by (simp add: anti_pseq_fn_seq_fut_def)
  let ?B = "filter (\<lambda>g. g < beta_tp sv) pseq"
  show ?thesis
  proof (cases "Suc (i - 1) < beta_tp sv")
    case True
    hence "get_anti_sequence Temporal.Future pseq (beta_tp sv) (i - 1) = beta_tp sv" by (simp add: get_anti_sequence_def)
    moreover have "beta_tp sv - 1 \<ge> i \<or> beta_tp sv = 0" using True by (cases i) auto
    ultimately show ?thesis unfolding sq by (auto simp: absent_below_def)
  next
    case sf: False
    show ?thesis
    proof (cases "?B = []")
      case True
      hence "get_anti_sequence Temporal.Future pseq (beta_tp sv) (i - 1) = 0" using sf by (simp add: get_anti_sequence_def)
      thus ?thesis unfolding sq by simp
    next
      case ne: False
      have exB: "\<exists>x. x \<in> set pseq \<and> x < beta_tp sv"
      proof -
        obtain x xs where "?B = x # xs" using ne by (cases ?B) auto
        hence "x \<in> set ?B" by simp
        thus ?thesis by auto
      qed
      have gv: "get_anti_sequence Temporal.Future pseq (beta_tp sv) (i - 1) = Max (set ?B) + 1"
        using sf ne by (simp add: get_anti_sequence_def Let_def)
      have "Max (set ?B) \<in> set ?B" by (metis ne Max_in list.set_finite set_empty)
      hence "Max (set ?B) \<in> set pseq" by simp
      hence "(proj v, Max (set ?B)) \<in> ooov\<alpha>" using rinv by auto
      thus ?thesis unfolding sq gv by (simp add: absent_below_def)
    qed
  qed
qed

lemma update_sat_seq_extend_eok_fut:
  \<comment> \<open>eok companion of \<open>update_sat_seq_extend_wf_fut\<close> (Future dual of update_sat_seq_extend_eok@NegSince726):
     the re-anchored/output-recomputed sat keeps \<open>sat_endpoints_ok_fut\<close> (obs UNCHANGED).  \<open>res_eq\<close> is
     unconditional, so ONE eok fact (witnesses a1d,b1,a2d,b2 over the extended range) covers both the
     fire branch (directly) and the no-fire branch (via the no-fire collapse).\<close>
  assumes wfobs:  "wf_obs_seq obs"
      and old:    "wf_Sat_fut proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v s"
      and eok:    "sat_endpoints_ok_fut I obs s"
      and sm:     "seq s = 0 \<or> (proj v, seq s - 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>"
      and rinv:   "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> (m \<le> k \<or> \<not> (\<exists>j. (proj v, j) \<in> ooov\<alpha> \<and> k < j \<and> j < m))}"
      and le:     "wm_\<alpha> \<le> i"
      and mlew:   "m \<le> wm_\<alpha>"
  shows "sat_endpoints_ok_fut I obs
           (if new_output_fut (anti_pseq_fn_sat_fut m i s pseq) (qual_band_fut I obs (lowest_tp s) (Ranges.Range (seq (anti_pseq_fn_sat_fut m i s pseq)) (highest_tp s))) \<or> new_output_fut (anti_pseq_fn_sat_fut m i s pseq) (qual_band_fut I obs (highest_tp s) (Ranges.Range (seq (anti_pseq_fn_sat_fut m i s pseq)) (highest_tp s)))
            then fst (update_sat Temporal.Future (anti_pseq_fn_sat_fut m i s pseq)
                  (qual_band_fut I obs (lowest_tp s) (Ranges.Range (seq (anti_pseq_fn_sat_fut m i s pseq)) (highest_tp s)))
                  (qual_band_fut I obs (highest_tp s) (Ranges.Range (seq (anti_pseq_fn_sat_fut m i s pseq)) (highest_tp s))))
            else (anti_pseq_fn_sat_fut m i s pseq))"
proof -
  define ns where "ns = seq (anti_pseq_fn_sat_fut m i s pseq)"
  have ltRA: "lowest_tp (anti_pseq_fn_sat_fut m i s pseq) = lowest_tp s"
   and htRA: "highest_tp (anti_pseq_fn_sat_fut m i s pseq) = highest_tp s"
   and loRA: "lowest_out (anti_pseq_fn_sat_fut m i s pseq) = lowest_out s"
   and hoRA: "highest_out (anti_pseq_fn_sat_fut m i s pseq) = highest_out s"
    using anti_pseq_fn_sat_fut_geom by (metis)+
  obtain a1 b1 a2 b2 where
        apl: "qual_band_fut I obs (lowest_tp s) (Ranges.Range (seq s) (highest_tp s)) = Range a1 b1"
    and aph: "qual_band_fut I obs (highest_tp s) (Ranges.Range (seq s) (highest_tp s)) = Range a2 b2"
    and lo_eq: "lowest_out s = max a1 (seq s)"
    and ho_eq: "highest_out s = min b2 (highest_tp s)"
    and a2ho: "a2 \<le> highest_out s"
    using eok by (auto simp: sat_endpoints_ok_fut_def)
  from old have preo: "wf_Sat_pre Temporal.Future proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v s"
    by (auto simp: wf_Sat_fut_def)
  from preo have ltht: "lowest_tp s \<le> highest_tp s" and loho: "lowest_out s \<le> highest_out s"
    and seqht: "seq s \<le> highest_tp s" and lolt: "lowest_out s \<le> lowest_tp s"
    and hoht: "highest_out s \<le> highest_tp s" and seqlo: "seq s \<le> lowest_out s"
    and runo: "\<forall>k\<in>{seq s ..< lowest_tp s}. (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>"
    by (auto simp: wf_Sat_pre_Future_unfold)
  have bm: "seq s \<le> lowest_tp s" using seqlo lolt by simp
  have nsle: "ns \<le> seq s"
  proof (cases "lowest_tp s < m \<or> i < lowest_tp s")
    case True thus ?thesis unfolding ns_def by (cases s) (simp add: anti_pseq_fn_sat_fut_def)
  next
    case False
    hence lti: "lowest_tp s \<le> i" by auto
    have sf: "\<not> Suc (i - 1) < lowest_tp s" using lti by (cases i) auto
    have sq: "ns = get_anti_sequence Temporal.Future pseq (lowest_tp s) (i - 1)"
      unfolding ns_def using False by (cases s) (simp add: anti_pseq_fn_sat_fut_def)
    have "get_anti_sequence Temporal.Future pseq (lowest_tp s) (i - 1) \<le> seq s"
    proof (rule get_anti_sequence_Future_complete[OF sf])
      fix k assume a: "seq s \<le> k" and b: "k < lowest_tp s"
      have "(proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>" using runo a b by auto
      hence "(proj v, k) \<notin> ooov\<alpha>" by (simp add: absent_below_def)
      thus "k \<notin> set pseq" using rinv by auto
    qed
    thus ?thesis using sq by simp
  qed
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
  have res_eq: "fst (update_sat Temporal.Future (anti_pseq_fn_sat_fut m i s pseq)
                  (qual_band_fut I obs (lowest_tp s) (Ranges.Range ns (highest_tp s)))
                  (qual_band_fut I obs (highest_tp s) (Ranges.Range ns (highest_tp s))))
              = Sat (lowest_tp s) (highest_tp s) ns (max a1d ns) (min b2 (highest_tp s))"
    unfolding apl' aph' using a1lo b2ho
    by (simp add: update_sat_def Let_def min_def max_def ltRA htRA loRA hoRA ns_def[symmetric])
  have RAeq: "anti_pseq_fn_sat_fut m i s pseq = Sat (lowest_tp s) (highest_tp s) ns (lowest_out s) (highest_out s)"
    unfolding ns_def by (cases s) (simp add: anti_pseq_fn_sat_fut_def)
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
    using apl' aph' qual_band_fut_le[OF aph'] b2ht
    by (auto intro!: exI[of _ a1d] exI[of _ b1] exI[of _ a2d] exI[of _ b2])
  have coreEok: "sat_endpoints_ok_fut I obs (fst (update_sat Temporal.Future (anti_pseq_fn_sat_fut m i s pseq) (qual_band_fut I obs (lowest_tp s) (Ranges.Range ns (highest_tp s))) (qual_band_fut I obs (highest_tp s) (Ranges.Range ns (highest_tp s)))))"
    unfolding res_eq by (rule fireEok)
  have nofire: "\<not> (new_output_fut (anti_pseq_fn_sat_fut m i s pseq) (qual_band_fut I obs (lowest_tp s) (Ranges.Range ns (highest_tp s))) \<or> new_output_fut (anti_pseq_fn_sat_fut m i s pseq) (qual_band_fut I obs (highest_tp s) (Ranges.Range ns (highest_tp s)))) \<Longrightarrow> fst (update_sat Temporal.Future (anti_pseq_fn_sat_fut m i s pseq) (qual_band_fut I obs (lowest_tp s) (Ranges.Range ns (highest_tp s))) (qual_band_fut I obs (highest_tp s) (Ranges.Range ns (highest_tp s)))) = anti_pseq_fn_sat_fut m i s pseq"
  proof -
    assume nc: "\<not> (new_output_fut (anti_pseq_fn_sat_fut m i s pseq) (qual_band_fut I obs (lowest_tp s) (Ranges.Range ns (highest_tp s))) \<or> new_output_fut (anti_pseq_fn_sat_fut m i s pseq) (qual_band_fut I obs (highest_tp s) (Ranges.Range ns (highest_tp s))))"
    have np: "\<not> new_output_fut (Sat (lowest_tp s) (highest_tp s) ns (lowest_out s) (highest_out s)) (Ranges.Range a1d b1)" using nc apl' RAeq by simp
    have nc2: "\<not> new_output_fut (Sat (lowest_tp s) (highest_tp s) ns (lowest_out s) (highest_out s)) (Ranges.Range a2d b2)" using nc aph' RAeq by simp
    have "fst (update_sat Temporal.Future (Sat (lowest_tp s) (highest_tp s) ns (lowest_out s) (highest_out s)) (Ranges.Range a1d b1) (Ranges.Range a2d b2)) = Sat (lowest_tp s) (highest_tp s) ns (lowest_out s) (highest_out s)"
      by (rule update_sat_no_fire_Range_fut[OF np nc2]) (use nslo hoht a1dl b1ht a2dl b2ht qual_band_fut_le[OF apl'] qual_band_fut_le[OF aph'] in simp_all)
    thus ?thesis unfolding apl' aph' RAeq by simp
  qed
  show ?thesis using coreEok nofire
    apply (cases "new_output_fut (anti_pseq_fn_sat_fut m i s pseq) (qual_band_fut I obs (lowest_tp s) (Ranges.Range (seq (anti_pseq_fn_sat_fut m i s pseq)) (highest_tp s))) \<or> new_output_fut (anti_pseq_fn_sat_fut m i s pseq) (qual_band_fut I obs (highest_tp s) (Ranges.Range (seq (anti_pseq_fn_sat_fut m i s pseq)) (highest_tp s)))")
     apply (auto simp: ns_def[symmetric])
    done
qed

lemma split_active_extend_wf_fut:
  \<comment> \<open>Future dual of split_active_extend_wf@NegSince813: \<open>split_on_opt_time_active\<close> over the RE-ANCHORED
     active list keeps every output sat \<open>wf_Sat_fut\<close> at the GROWN slot \<open>absent_below i\<close> (obs UNCHANGED).
     Per-sat via \<open>update_sat_seq_extend_wf_fut\<close>, routed through \<open>split_active_set_fut\<close> +
     \<open>anti_pseq_fn_sat_fut_geom\<close>.\<close>
  assumes wfobs: "wf_obs_seq obs"
      and rinv:  "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> (m \<le> k \<or> \<not> (\<exists>j. (proj v, j) \<in> ooov\<alpha> \<and> k < j \<and> j < m))}"
      and le:    "wm_\<alpha> \<le> i"
      and mlew:  "m \<le> wm_\<alpha>"
      and sats0wf: "\<forall>s0\<in>set as0. wf_Sat_fut proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v s0 \<and> sat_endpoints_ok_fut I obs s0 \<and> (seq s0 = 0 \<or> (proj v, seq s0 - 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>)"
  shows "\<forall>s \<in> set (fst (split_on_opt_time_active Temporal.Future (map (\<lambda>s0. anti_pseq_fn_sat_fut m i s0 pseq) as0) [] [] [] obs I))
              \<union> set (fst (snd (split_on_opt_time_active Temporal.Future (map (\<lambda>s0. anti_pseq_fn_sat_fut m i s0 pseq) as0) [] [] [] obs I))).
         wf_Sat_fut proj I obs (absent_below i ooov\<alpha>) ooov\<beta> v s"
proof
  fix s
  assume "s \<in> set (fst (split_on_opt_time_active Temporal.Future (map (\<lambda>s0. anti_pseq_fn_sat_fut m i s0 pseq) as0) [] [] [] obs I))
              \<union> set (fst (snd (split_on_opt_time_active Temporal.Future (map (\<lambda>s0. anti_pseq_fn_sat_fut m i s0 pseq) as0) [] [] [] obs I)))"
  hence "s \<in> (\<lambda>e. if new_output_fut e (qual_band_fut I obs (lowest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                      \<or> new_output_fut e (qual_band_fut I obs (highest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                  then fst (update_sat Temporal.Future e (qual_band_fut I obs (lowest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                                                      (qual_band_fut I obs (highest_tp e) (Ranges.Range (seq e) (highest_tp e))))
                  else e) ` set (map (\<lambda>s0. anti_pseq_fn_sat_fut m i s0 pseq) as0)"
    using split_active_set_fut[of "map (\<lambda>s0. anti_pseq_fn_sat_fut m i s0 pseq) as0" "[]" "[]" "[]" obs I] by auto
  then obtain e where ein: "e \<in> set (map (\<lambda>s0. anti_pseq_fn_sat_fut m i s0 pseq) as0)"
    and seqe: "s = (if new_output_fut e (qual_band_fut I obs (lowest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                        \<or> new_output_fut e (qual_band_fut I obs (highest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                    then fst (update_sat Temporal.Future e (qual_band_fut I obs (lowest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                                                        (qual_band_fut I obs (highest_tp e) (Ranges.Range (seq e) (highest_tp e))))
                    else e)" by blast
  from ein obtain s0 where s0in: "s0 \<in> set as0" and es0: "e = anti_pseq_fn_sat_fut m i s0 pseq" by auto
  have sw: "wf_Sat_fut proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v s0"
   and se: "sat_endpoints_ok_fut I obs s0"
   and sm0: "seq s0 = 0 \<or> (proj v, seq s0 - 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>" using sats0wf s0in by auto
  have geomlo: "lowest_tp (anti_pseq_fn_sat_fut m i s0 pseq) = lowest_tp s0"
   and geomhi: "highest_tp (anti_pseq_fn_sat_fut m i s0 pseq) = highest_tp s0"
    using anti_pseq_fn_sat_fut_geom by (metis)+
  show "wf_Sat_fut proj I obs (absent_below i ooov\<alpha>) ooov\<beta> v s"
    unfolding seqe es0 geomlo geomhi
    by (rule update_sat_seq_extend_wf_fut[OF wfobs sw se sm0 rinv le mlew])
qed

lemma split_active_extend_eok_fut:
  \<comment> \<open>eok companion of \<open>split_active_extend_wf_fut\<close>: per-sat via \<open>update_sat_seq_extend_eok_fut\<close>.\<close>
  assumes wfobs: "wf_obs_seq obs"
      and rinv:  "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> (m \<le> k \<or> \<not> (\<exists>j. (proj v, j) \<in> ooov\<alpha> \<and> k < j \<and> j < m))}"
      and le:    "wm_\<alpha> \<le> i"
      and mlew:  "m \<le> wm_\<alpha>"
      and sats0wf: "\<forall>s0\<in>set as0. wf_Sat_fut proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v s0 \<and> sat_endpoints_ok_fut I obs s0 \<and> (seq s0 = 0 \<or> (proj v, seq s0 - 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>)"
  shows "\<forall>s \<in> set (fst (split_on_opt_time_active Temporal.Future (map (\<lambda>s0. anti_pseq_fn_sat_fut m i s0 pseq) as0) [] [] [] obs I))
              \<union> set (fst (snd (split_on_opt_time_active Temporal.Future (map (\<lambda>s0. anti_pseq_fn_sat_fut m i s0 pseq) as0) [] [] [] obs I))).
         sat_endpoints_ok_fut I obs s"
proof
  fix s
  assume "s \<in> set (fst (split_on_opt_time_active Temporal.Future (map (\<lambda>s0. anti_pseq_fn_sat_fut m i s0 pseq) as0) [] [] [] obs I))
              \<union> set (fst (snd (split_on_opt_time_active Temporal.Future (map (\<lambda>s0. anti_pseq_fn_sat_fut m i s0 pseq) as0) [] [] [] obs I)))"
  hence "s \<in> (\<lambda>e. if new_output_fut e (qual_band_fut I obs (lowest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                      \<or> new_output_fut e (qual_band_fut I obs (highest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                  then fst (update_sat Temporal.Future e (qual_band_fut I obs (lowest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                                                      (qual_band_fut I obs (highest_tp e) (Ranges.Range (seq e) (highest_tp e))))
                  else e) ` set (map (\<lambda>s0. anti_pseq_fn_sat_fut m i s0 pseq) as0)"
    using split_active_set_fut[of "map (\<lambda>s0. anti_pseq_fn_sat_fut m i s0 pseq) as0" "[]" "[]" "[]" obs I] by auto
  then obtain e where ein: "e \<in> set (map (\<lambda>s0. anti_pseq_fn_sat_fut m i s0 pseq) as0)"
    and seqe: "s = (if new_output_fut e (qual_band_fut I obs (lowest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                        \<or> new_output_fut e (qual_band_fut I obs (highest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                    then fst (update_sat Temporal.Future e (qual_band_fut I obs (lowest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                                                        (qual_band_fut I obs (highest_tp e) (Ranges.Range (seq e) (highest_tp e))))
                    else e)" by blast
  from ein obtain s0 where s0in: "s0 \<in> set as0" and es0: "e = anti_pseq_fn_sat_fut m i s0 pseq" by auto
  have sw: "wf_Sat_fut proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v s0"
   and se: "sat_endpoints_ok_fut I obs s0"
   and sm0: "seq s0 = 0 \<or> (proj v, seq s0 - 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>" using sats0wf s0in by auto
  have geomlo: "lowest_tp (anti_pseq_fn_sat_fut m i s0 pseq) = lowest_tp s0"
   and geomhi: "highest_tp (anti_pseq_fn_sat_fut m i s0 pseq) = highest_tp s0"
    using anti_pseq_fn_sat_fut_geom by (metis)+
  show "sat_endpoints_ok_fut I obs s"
    unfolding seqe es0 geomlo geomhi
    by (rule update_sat_seq_extend_eok_fut[OF wfobs sw se sm0 rinv le mlew])
qed

lemma update_time_parked_ready_extend_fut:
  \<comment> \<open>Future dual of update_time_parked_ready_extend@NegSince890: the re-walked parked sequence equals
     \<open>low (get_pseq \<dots> pseq_i')\<close> over the GROWN slot, where \<open>pseq_i'\<close> enumerates the absent-below-i
     \<alpha>-points.  run/maximal from the parked extend legs; floor from \<open>anti_pseq_fn_seq_fut_bm\<close>.\<close>
  assumes wf:      "wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v sats"
      and rinv:    "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> (m \<le> k \<or> \<not> (\<exists>j. (proj v, j) \<in> ooov\<alpha> \<and> k < j \<and> j < m))}"
      and inv_i':  "set pseq_i' = {k. (proj v, k) \<in> absent_below i ooov\<alpha>}"
      and dist_i': "distinct pseq_i'"
  shows "\<forall>sv\<in>set (parked sats). (v, beta_tp sv) \<in> ooov\<beta> \<and> sequence (anti_pseq_fn_seq_fut i sv pseq) = low (get_pseq Temporal.Future (beta_tp sv) pseq_i')"
proof
  fix sv assume svin: "sv \<in> set (parked sats)"
  have b: "(v, beta_tp sv) \<in> ooov\<beta>" using wf svin by (simp add: wf_Sats_fut_live_def)
  have manchor: "m \<le> beta_tp sv" using wf svin by (simp add: wf_Sats_fut_live_def)
  have run_i: "\<forall>k\<in>{sequence (anti_pseq_fn_seq_fut i sv pseq) ..< beta_tp sv}. (proj v, k) \<in> absent_below i ooov\<alpha>"
    by (rule anti_pseq_fn_seq_fut_extend_run[where proj=proj and v=v, OF rinv manchor])
  have tpS: "sequence (anti_pseq_fn_seq_fut i sv pseq) \<le> beta_tp sv"
    by (rule anti_pseq_fn_seq_fut_bm)
  have mx: "sequence (anti_pseq_fn_seq_fut i sv pseq) = 0 \<or> (proj v, sequence (anti_pseq_fn_seq_fut i sv pseq) - 1) \<notin> absent_below i ooov\<alpha>"
    by (rule anti_pseq_fn_seq_fut_extend_maximal[where proj=proj and v=v, OF rinv])
  have run': "\<forall>k. sequence (anti_pseq_fn_seq_fut i sv pseq) \<le> k \<and> k < beta_tp sv \<longrightarrow> (proj v, k) \<in> absent_below i ooov\<alpha>"
    using run_i by auto
  have lower: "low (get_pseq Temporal.Future (beta_tp sv) pseq_i') \<le> sequence (anti_pseq_fn_seq_fut i sv pseq)"
    by (rule get_pseq_run_complete_fut[where proj=proj and v=v, OF inv_i' dist_i' run'])
  have upper: "sequence (anti_pseq_fn_seq_fut i sv pseq) \<le> low (get_pseq Temporal.Future (beta_tp sv) pseq_i')"
  proof (rule ccontr)
    assume neg: "\<not> sequence (anti_pseq_fn_seq_fut i sv pseq) \<le> low (get_pseq Temporal.Future (beta_tp sv) pseq_i')"
    have ge: "low (get_pseq Temporal.Future (beta_tp sv) pseq_i') \<le> sequence (anti_pseq_fn_seq_fut i sv pseq) - 1" using neg by linarith
    have lt: "sequence (anti_pseq_fn_seq_fut i sv pseq) - 1 < beta_tp sv" using tpS neg by linarith
    from get_pseq_run_alpha_fut[where proj=proj and v=v, OF inv_i' lt ge]
    have "(proj v, sequence (anti_pseq_fn_seq_fut i sv pseq) - 1) \<in> absent_below i ooov\<alpha>" .
    thus False using mx neg by auto
  qed
  show "(v, beta_tp sv) \<in> ooov\<beta> \<and> sequence (anti_pseq_fn_seq_fut i sv pseq) = low (get_pseq Temporal.Future (beta_tp sv) pseq_i')"
    using b lower upper by simp
qed

lemma update_time_sats_parked_wf_fut_extend:
  \<comment> \<open>p3/p7/p8 for the re-anchored parked list at the GROWN slot: sorted (geom) / run-\<in>-absent_below i
     (floor + extend_run) / \<beta>-anchored, then \<open>update_time_parked_wf_pre_fut\<close>.\<close>
  assumes wf:   "wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v sats"
      and rinv: "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> (m \<le> k \<or> \<not> (\<exists>j. (proj v, j) \<in> ooov\<alpha> \<and> k < j \<and> j < m))}"
  shows "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) (fst (split_on_opt_time_passive Temporal.Future (map (\<lambda>sv. anti_pseq_fn_seq_fut i sv pseq) (parked sats)) [] [] [] obs I))
       \<and> (\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Future (map (\<lambda>sv. anti_pseq_fn_seq_fut i sv pseq) (parked sats)) [] [] [] obs I)). \<forall>k\<in>{sequence s ..< beta_tp s}. (proj v, k) \<in> absent_below i ooov\<alpha>)
       \<and> (\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Future (map (\<lambda>sv. anti_pseq_fn_seq_fut i sv pseq) (parked sats)) [] [] [] obs I)). (v, beta_tp s) \<in> ooov\<beta>)"
proof -
  have pC3: "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) (parked sats)" using wf by (simp add: wf_Sats_fut_live_def)
  have pC8: "\<forall>s\<in>set (parked sats). (v, beta_tp s) \<in> ooov\<beta>" using wf by (simp add: wf_Sats_fut_live_def)
  have psort: "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) (map (\<lambda>sv. anti_pseq_fn_seq_fut i sv pseq) (parked sats))"
    using pC3 by (simp add: sorted_wrt_map anti_pseq_fn_seq_fut_geom)
  have pready: "\<forall>s\<in>set (map (\<lambda>sv. anti_pseq_fn_seq_fut i sv pseq) (parked sats)). sequence s \<le> beta_tp s \<and> (\<forall>k\<in>{sequence s ..< beta_tp s}. (proj v, k) \<in> absent_below i ooov\<alpha>)"
  proof
    fix s assume "s \<in> set (map (\<lambda>sv. anti_pseq_fn_seq_fut i sv pseq) (parked sats))"
    then obtain sv where sv: "sv \<in> set (parked sats)" and es: "s = anti_pseq_fn_seq_fut i sv pseq" by auto
    have manchor: "m \<le> beta_tp sv" using wf sv by (simp add: wf_Sats_fut_live_def)
    have bts: "beta_tp s = beta_tp sv" using es by (simp add: anti_pseq_fn_seq_fut_geom)
    have floor: "sequence s \<le> beta_tp sv" unfolding es by (rule anti_pseq_fn_seq_fut_bm)
    have run: "\<forall>k\<in>{sequence s ..< beta_tp sv}. (proj v, k) \<in> absent_below i ooov\<alpha>"
      unfolding es by (rule anti_pseq_fn_seq_fut_extend_run[where proj=proj and v=v, OF rinv manchor])
    show "sequence s \<le> beta_tp s \<and> (\<forall>k\<in>{sequence s ..< beta_tp s}. (proj v, k) \<in> absent_below i ooov\<alpha>)"
      using floor run bts by simp
  qed
  have pbeta: "\<forall>s\<in>set (map (\<lambda>sv. anti_pseq_fn_seq_fut i sv pseq) (parked sats)). (v, beta_tp s) \<in> ooov\<beta>"
  proof
    fix s assume "s \<in> set (map (\<lambda>sv. anti_pseq_fn_seq_fut i sv pseq) (parked sats))"
    then obtain sv where sv: "sv \<in> set (parked sats)" and es: "s = anti_pseq_fn_seq_fut i sv pseq" by auto
    show "(v, beta_tp s) \<in> ooov\<beta>" using pC8 sv es by (simp add: anti_pseq_fn_seq_fut_geom)
  qed
  show ?thesis by (rule update_time_parked_wf_pre_fut[where proj=proj and v=v, OF psort pready pbeta])
qed

lemma update_time_sats_kept_wf_fut_extend:
  \<comment> \<open>kc1/kc2/kc4/kc6 for the re-anchored kept actives at the GROWN slot: wf/eok per-sat via the extend
     leaves; region-sorted + out-gap/non-overlap transferred via \<open>anti_pseq_fn_sat_fut_geom\<close> (all four
     geometric fields kept) + \<open>sorted_wrt_filter_keep\<close>.\<close>
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v sats"
      and amax:  "active_seq_maximal_fut proj (absent_below wm_\<alpha> ooov\<alpha>) v sats"
      and rinv:  "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> (m \<le> k \<or> \<not> (\<exists>j. (proj v, j) \<in> ooov\<alpha> \<and> k < j \<and> j < m))}"
      and le:    "wm_\<alpha> \<le> i"
      and mlew:  "m \<le> wm_\<alpha>"
  shows "(\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Future (map (\<lambda>s0. anti_pseq_fn_sat_fut m i s0 pseq) (active sats)) [] [] [] obs I)). wf_Sat_fut proj I obs (absent_below i ooov\<alpha>) ooov\<beta> v s)
       \<and> sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (fst (split_on_opt_time_active Temporal.Future (map (\<lambda>s0. anti_pseq_fn_sat_fut m i s0 pseq) (active sats)) [] [] [] obs I))
       \<and> \<not> overlap (fst (split_on_opt_time_active Temporal.Future (map (\<lambda>s0. anti_pseq_fn_sat_fut m i s0 pseq) (active sats)) [] [] [] obs I)) Temporal.Future
       \<and> (\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Future (map (\<lambda>s0. anti_pseq_fn_sat_fut m i s0 pseq) (active sats)) [] [] [] obs I)). sat_endpoints_ok_fut I obs s)"
proof -
  have aC1: "\<forall>s\<in>set (active sats). wf_Sat_fut proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v s" using wf by (simp add: wf_Sats_fut_live_def)
  have aC2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (active sats)" using wf by (simp add: wf_Sats_fut_live_def)
  have aC4: "\<not> overlap (active sats) Temporal.Future" using wf by (simp add: wf_Sats_fut_live_def)
  have aC6: "\<forall>s\<in>set (active sats). sat_endpoints_ok_fut I obs s" using wf by (simp add: wf_Sats_fut_live_def)
  have aSM: "\<forall>s\<in>set (active sats). seq s = 0 \<or> (proj v, seq s - 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>"
    using amax by (simp add: active_seq_maximal_fut_def)
  have sats0wf: "\<forall>s0\<in>set (active sats). wf_Sat_fut proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v s0 \<and> sat_endpoints_ok_fut I obs s0 \<and> (seq s0 = 0 \<or> (proj v, seq s0 - 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>)"
    using aC1 aC6 aSM by blast
  have kept_wf: "\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Future (map (\<lambda>s0. anti_pseq_fn_sat_fut m i s0 pseq) (active sats)) [] [] [] obs I)). wf_Sat_fut proj I obs (absent_below i ooov\<alpha>) ooov\<beta> v s"
    using split_active_extend_wf_fut[OF wfobs rinv le mlew sats0wf] by blast
  have kept_eok: "\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Future (map (\<lambda>s0. anti_pseq_fn_sat_fut m i s0 pseq) (active sats)) [] [] [] obs I)). sat_endpoints_ok_fut I obs s"
    using split_active_extend_eok_fut[OF wfobs rinv le mlew sats0wf] by blast
  have keq: "fst (split_on_opt_time_active Temporal.Future (map (\<lambda>s0. anti_pseq_fn_sat_fut m i s0 pseq) (active sats)) [] [] [] obs I)
             = filter (\<lambda>e. \<not> (new_output_fut e (qual_band_fut I obs (lowest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                              \<or> new_output_fut e (qual_band_fut I obs (highest_tp e) (Ranges.Range (seq e) (highest_tp e))))) (map (\<lambda>s0. anti_pseq_fn_sat_fut m i s0 pseq) (active sats))"
    by (simp add: split_active_filter_fut)
  have aC2map: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (map (\<lambda>s0. anti_pseq_fn_sat_fut m i s0 pseq) (active sats))"
    using aC2 by (simp add: sorted_wrt_map anti_pseq_fn_sat_fut_geom)
  have kept_sorted: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (fst (split_on_opt_time_active Temporal.Future (map (\<lambda>s0. anti_pseq_fn_sat_fut m i s0 pseq) (active sats)) [] [] [] obs I))"
    unfolding keq by (rule sorted_wrt_filter_keep[OF aC2map])
  have ga0: "sorted_wrt (\<lambda>a b. highest_out a + 1 < lowest_out b) (active sats)"
    by (rule out_gap_srt_fut[OF aC1 aC2 aC4 wfobs])
  have gamap: "sorted_wrt (\<lambda>a b. highest_out a + 1 < lowest_out b) (map (\<lambda>s0. anti_pseq_fn_sat_fut m i s0 pseq) (active sats))"
    using ga0 by (simp add: sorted_wrt_map anti_pseq_fn_sat_fut_geom)
  have gf: "sorted_wrt (\<lambda>a b. highest_out a + 1 < lowest_out b) (fst (split_on_opt_time_active Temporal.Future (map (\<lambda>s0. anti_pseq_fn_sat_fut m i s0 pseq) (active sats)) [] [] [] obs I))"
    unfolding keq by (rule sorted_wrt_filter_keep[OF gamap])
  have kept_nov: "\<not> overlap (fst (split_on_opt_time_active Temporal.Future (map (\<lambda>s0. anti_pseq_fn_sat_fut m i s0 pseq) (active sats)) [] [] [] obs I)) Temporal.Future"
    by (rule out_gap_imp_no_overlap_fut[OF kept_wf gf])
  show ?thesis using kept_wf kept_sorted kept_nov kept_eok by blast
qed

lemma update_time_sats_updates_wf_fut_extend:
  \<comment> \<open>uwf for the re-anchored unparked@updated at the GROWN slot: updated via the extend leaves;
     unparked via \<open>split_passive_new_wf_fut\<close>/\<open>_eok_fut\<close> at slot \<open>absent_below i\<close> with the re-anchored
     readiness \<open>update_time_parked_ready_extend_fut\<close> lifted to the mapped parked list.\<close>
  assumes wfobs:   "wf_obs_seq obs"
      and wf:      "wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v sats"
      and amax:    "active_seq_maximal_fut proj (absent_below wm_\<alpha> ooov\<alpha>) v sats"
      and rinv:    "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> (m \<le> k \<or> \<not> (\<exists>j. (proj v, j) \<in> ooov\<alpha> \<and> k < j \<and> j < m))}"
      and le:      "wm_\<alpha> \<le> i"
      and mlew:    "m \<le> wm_\<alpha>"
      and inv_i':  "set pseq_i' = {k. (proj v, k) \<in> absent_below i ooov\<alpha>}"
      and dist_i': "distinct pseq_i'"
  shows "\<forall>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Future (map (\<lambda>sv. anti_pseq_fn_seq_fut i sv pseq) (parked sats)) [] [] [] obs I))
               @ fst (snd (split_on_opt_time_active Temporal.Future (map (\<lambda>s0. anti_pseq_fn_sat_fut m i s0 pseq) (active sats)) [] [] [] obs I))).
           wf_Sat_fut proj I obs (absent_below i ooov\<alpha>) ooov\<beta> v s \<and> sat_endpoints_ok_fut I obs s"
proof -
  have aC1: "\<forall>s\<in>set (active sats). wf_Sat_fut proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v s" using wf by (simp add: wf_Sats_fut_live_def)
  have aC6: "\<forall>s\<in>set (active sats). sat_endpoints_ok_fut I obs s" using wf by (simp add: wf_Sats_fut_live_def)
  have aSM: "\<forall>s\<in>set (active sats). seq s = 0 \<or> (proj v, seq s - 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>"
    using amax by (simp add: active_seq_maximal_fut_def)
  have sats0wf: "\<forall>s0\<in>set (active sats). wf_Sat_fut proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v s0 \<and> sat_endpoints_ok_fut I obs s0 \<and> (seq s0 = 0 \<or> (proj v, seq s0 - 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>)"
    using aC1 aC6 aSM by blast
  have updated_wf: "\<forall>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Future (map (\<lambda>s0. anti_pseq_fn_sat_fut m i s0 pseq) (active sats)) [] [] [] obs I))). wf_Sat_fut proj I obs (absent_below i ooov\<alpha>) ooov\<beta> v s"
    using split_active_extend_wf_fut[OF wfobs rinv le mlew sats0wf] by blast
  have updated_eok: "\<forall>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Future (map (\<lambda>s0. anti_pseq_fn_sat_fut m i s0 pseq) (active sats)) [] [] [] obs I))). sat_endpoints_ok_fut I obs s"
    using split_active_extend_eok_fut[OF wfobs rinv le mlew sats0wf] by blast
  have ready_ext: "\<forall>sv\<in>set (parked sats). (v, beta_tp sv) \<in> ooov\<beta> \<and> sequence (anti_pseq_fn_seq_fut i sv pseq) = low (get_pseq Temporal.Future (beta_tp sv) pseq_i')"
    by (rule update_time_parked_ready_extend_fut[OF wf rinv inv_i' dist_i'])
  have ready_map: "\<forall>s\<in>set (map (\<lambda>sv. anti_pseq_fn_seq_fut i sv pseq) (parked sats)). (v, beta_tp s) \<in> ooov\<beta> \<and> sequence s = low (get_pseq Temporal.Future (beta_tp s) pseq_i')"
  proof
    fix s assume "s \<in> set (map (\<lambda>sv. anti_pseq_fn_seq_fut i sv pseq) (parked sats))"
    then obtain sv where sv: "sv \<in> set (parked sats)" and es: "s = anti_pseq_fn_seq_fut i sv pseq" by auto
    show "(v, beta_tp s) \<in> ooov\<beta> \<and> sequence s = low (get_pseq Temporal.Future (beta_tp s) pseq_i')"
      using ready_ext sv es by (simp add: anti_pseq_fn_seq_fut_geom)
  qed
  have unparked_wf: "\<forall>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Future (map (\<lambda>sv. anti_pseq_fn_seq_fut i sv pseq) (parked sats)) [] [] [] obs I))). wf_Sat_fut proj I obs (absent_below i ooov\<alpha>) ooov\<beta> v s"
    by (rule split_passive_new_wf_fut[where proj=proj and v=v, OF wfobs inv_i' dist_i' ready_map]) simp
  have unparked_eok: "\<forall>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Future (map (\<lambda>sv. anti_pseq_fn_seq_fut i sv pseq) (parked sats)) [] [] [] obs I))). sat_endpoints_ok_fut I obs s"
    by (rule split_passive_new_eok_fut) simp
  show ?thesis using updated_wf updated_eok unparked_wf unparked_eok by auto
qed

lemma update_time_union_cover_fut_extend:
  \<comment> \<open>cover-extend (Future dual of update_time_union_cover_extend@NegSince926): every m-live \<beta>-anchor j
     qualifying over the GROWN slot \<open>absent_below i\<close> is spanned by some output piece of the re-anchored
     recompute (obs UNCHANGED).  Active case: input C5 + \<open>split_active_set_fut\<close> image (tp-span kept by
     geom); parked case: readiness-extend + \<open>active_beta_imp_fires_fut\<close> + \<open>split_passive_new_covers_fut\<close>.\<close>
  assumes wfobs:   "wf_obs_seq obs"
      and wf:      "wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v sats"
      and rinv:    "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> (m \<le> k \<or> \<not> (\<exists>j. (proj v, j) \<in> ooov\<alpha> \<and> k < j \<and> j < m))}"
      and inv_i':  "set pseq_i' = {k. (proj v, k) \<in> absent_below i ooov\<alpha>}"
      and dist_i': "distinct pseq_i'"
  shows "\<forall>j q. (v, q, j) \<in> SEQ_fut proj (absent_below i ooov\<alpha>) {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j} \<longrightarrow> tp_qualifies I obs q j \<longrightarrow>
           (\<exists>e \<in> set (fst (split_on_opt_time_active Temporal.Future (map (\<lambda>s0. anti_pseq_fn_sat_fut m i s0 pseq) (active sats)) [] [] [] obs I))
                 \<union> set (fst (snd (split_on_opt_time_passive Temporal.Future (map (\<lambda>sv. anti_pseq_fn_seq_fut i sv pseq) (parked sats)) [] [] [] obs I)))
                 \<union> set (fst (snd (split_on_opt_time_active Temporal.Future (map (\<lambda>s0. anti_pseq_fn_sat_fut m i s0 pseq) (active sats)) [] [] [] obs I))).
                lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
proof (intro allI impI)
  fix j q assume seq: "(v, q, j) \<in> SEQ_fut proj (absent_below i ooov\<alpha>) {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j}"
    and ir: "tp_qualifies I obs q j"
  let ?kept = "fst (split_on_opt_time_active Temporal.Future (map (\<lambda>s0. anti_pseq_fn_sat_fut m i s0 pseq) (active sats)) [] [] [] obs I)"
  let ?updated = "fst (snd (split_on_opt_time_active Temporal.Future (map (\<lambda>s0. anti_pseq_fn_sat_fut m i s0 pseq) (active sats)) [] [] [] obs I))"
  let ?unparked = "fst (snd (split_on_opt_time_passive Temporal.Future (map (\<lambda>sv. anti_pseq_fn_seq_fut i sv pseq) (parked sats)) [] [] [] obs I))"
  have actj: "active_beta_fut proj (absent_below i ooov\<alpha>) {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j} I obs v j"
    using seq ir by (auto simp: active_beta_fut_def)
  have bj: "(v, j) \<in> {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j}" using seq by (auto simp: SEQ_fut_def)
  have triv: "(v, j, j) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j}" using bj by (auto simp: SEQ_fut_def)
  from wf[unfolded wf_Sats_fut_live_def] have C5: "\<forall>i' j'. (v, i', j') \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j} \<longrightarrow>
      (if \<exists>i''. (v, i'', j') \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j} \<and> tp_qualifies I obs i'' j'
       then \<exists>s\<in>set (active sats). j' \<in> {lowest_tp s..highest_tp s}
       else \<exists>s\<in>set (parked sats). beta_tp s = j')" by blast
  show "\<exists>e \<in> set ?kept \<union> set ?unparked \<union> set ?updated. lowest_tp e \<le> j \<and> j \<le> highest_tp e"
  proof (cases "\<exists>i''. (v, i'', j) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j} \<and> tp_qualifies I obs i'' j")
    case True
    have "\<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}" using C5[rule_format, OF triv] True by simp
    then obtain s where s: "s \<in> set (active sats)" and js: "j \<in> {lowest_tp s..highest_tp s}" by blast
    let ?img = "(\<lambda>e. if new_output_fut e (qual_band_fut I obs (lowest_tp e) (Ranges.Range (seq e) (highest_tp e))) \<or> new_output_fut e (qual_band_fut I obs (highest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                     then fst (update_sat Temporal.Future e (qual_band_fut I obs (lowest_tp e) (Ranges.Range (seq e) (highest_tp e))) (qual_band_fut I obs (highest_tp e) (Ranges.Range (seq e) (highest_tp e)))) else e)"
    have imgin: "?img (anti_pseq_fn_sat_fut m i s pseq) \<in> set ?kept \<union> set ?updated"
      using s split_active_set_fut[of "map (\<lambda>s0. anti_pseq_fn_sat_fut m i s0 pseq) (active sats)" "[]" "[]" "[]" obs I] by auto
    have imgreg: "lowest_tp (?img (anti_pseq_fn_sat_fut m i s pseq)) = lowest_tp s \<and> highest_tp (?img (anti_pseq_fn_sat_fut m i s pseq)) = highest_tp s"
      by (auto simp: update_sat_geom anti_pseq_fn_sat_fut_geom)
    show ?thesis
    proof (rule bexI[where x="?img (anti_pseq_fn_sat_fut m i s pseq)"])
      show "lowest_tp (?img (anti_pseq_fn_sat_fut m i s pseq)) \<le> j \<and> j \<le> highest_tp (?img (anti_pseq_fn_sat_fut m i s pseq))" using imgreg js by simp
      show "?img (anti_pseq_fn_sat_fut m i s pseq) \<in> set ?kept \<union> set ?unparked \<union> set ?updated" using imgin by blast
    qed
  next
    case False
    have "\<exists>s\<in>set (parked sats). beta_tp s = j" using C5[rule_format, OF triv] False by simp
    then obtain s0 where s0: "s0 \<in> set (parked sats)" and bt: "beta_tp s0 = j" by blast
    have rdy: "(v, beta_tp s0) \<in> ooov\<beta> \<and> sequence (anti_pseq_fn_seq_fut i s0 pseq) = low (get_pseq Temporal.Future (beta_tp s0) pseq_i')"
      using update_time_parked_ready_extend_fut[OF wf rinv inv_i' dist_i'] s0 by blast
    have seqr: "sequence (anti_pseq_fn_seq_fut i s0 pseq) = low (get_pseq Temporal.Future (beta_tp (anti_pseq_fn_seq_fut i s0 pseq)) pseq_i')"
      using rdy by (simp add: anti_pseq_fn_seq_fut_geom)
    have actj': "active_beta_fut proj (absent_below i ooov\<alpha>) {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j} I obs v (beta_tp (anti_pseq_fn_seq_fut i s0 pseq))"
      using actj bt by (simp add: anti_pseq_fn_seq_fut_geom)
    from active_beta_imp_fires_fut[where proj=proj and v=v, OF inv_i' dist_i' seqr actj' wfobs] obtain sat_val ov
      where fires: "compute_sat Temporal.Future (beta_tp (anti_pseq_fn_seq_fut i s0 pseq)) I obs [sequence (anti_pseq_fn_seq_fut i s0 pseq) ..< Suc (beta_tp (anti_pseq_fn_seq_fut i s0 pseq))] = (Inr sat_val, ov)" by blast
    have s_in: "(anti_pseq_fn_seq_fut i s0 pseq) \<in> set (map (\<lambda>sv. anti_pseq_fn_seq_fut i sv pseq) (parked sats))" using s0 by auto
    have covin: "sat_val \<in> set ?unparked" by (rule split_passive_new_covers_fut[OF s_in fires])
    have satreg: "lowest_tp sat_val = j \<and> highest_tp sat_val = j"
      using compute_sat_Inr_shape_fut[OF fires] bt by (simp add: anti_pseq_fn_seq_fut_geom)
    show ?thesis using covin satreg by auto
  qed
qed

lemma wf_Sats_update_sats_time_fut_live_extend:
  \<comment> \<open>Adv aggregate (Future dual of wf_Sats_update_sats_time_live_extend@NegSince1775): \<open>update_sats_time\<close>
     over the RE-ANCHORED sats preserves \<open>wf_Sats_fut_live\<close> while GROWING the slot
     \<open>absent_below wm_\<alpha> \<rightarrow> absent_below i\<close> (obs UNCHANGED).  Mirror of \<open>wf_Sats_fut_live_update_sats_time\<close>
     with the extend sub-lemmas; frontier via htp-achieved + \<open>split_passive_old_beta_fut\<close>.\<close>
  assumes wfobs:   "wf_obs_seq obs"
      and wf:      "wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v sats"
      and amax:    "active_seq_maximal_fut proj (absent_below wm_\<alpha> ooov\<alpha>) v sats"
      and rinv:    "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> (m \<le> k \<or> \<not> (\<exists>j. (proj v, j) \<in> ooov\<alpha> \<and> k < j \<and> j < m))}"
      and le:      "wm_\<alpha> \<le> i"
      and mlew:    "m \<le> wm_\<alpha>"
      and inv_i':  "set pseq_i' = {k. (proj v, k) \<in> absent_below i ooov\<alpha>}"
      and dist_i': "distinct pseq_i'"
  shows "wf_Sats_fut_live m proj I obs (absent_below i ooov\<alpha>) ooov\<beta> v
           (fst (update_sats_time Temporal.Future (Sats (map (\<lambda>s0. anti_pseq_fn_sat_fut m i s0 pseq) (active sats)) (map (\<lambda>sv. anti_pseq_fn_seq_fut i sv pseq) (parked sats))) obs I))"
proof -
  let ?mA = "map (\<lambda>s0. anti_pseq_fn_sat_fut m i s0 pseq) (active sats)"
  let ?mP = "map (\<lambda>sv. anti_pseq_fn_seq_fut i sv pseq) (parked sats)"
  let ?kept = "fst (split_on_opt_time_active Temporal.Future ?mA [] [] [] obs I)"
  let ?updated = "fst (snd (split_on_opt_time_active Temporal.Future ?mA [] [] [] obs I))"
  let ?unparked = "fst (snd (split_on_opt_time_passive Temporal.Future ?mP [] [] [] obs I))"
  let ?stillparked = "fst (split_on_opt_time_passive Temporal.Future ?mP [] [] [] obs I)"
  let ?new_active = "fst (apply_updates_list Temporal.Future ?kept (?unparked @ ?updated) [])"
  have result_eq: "fst (update_sats_time Temporal.Future (Sats ?mA ?mP) obs I) = Sats ?new_active ?stillparked"
    by (simp add: update_sats_time_def Let_def split: prod.split)
  have nae: "?new_active = foldl (\<lambda>A x. fst (insert_into_active_inner Temporal.Future A x False)) ?kept (?unparked @ ?updated)"
    by (rule apply_updates_list_fst)
  have absub: "absent_below wm_\<alpha> ooov\<alpha> \<subseteq> absent_below i ooov\<alpha>" using le by (auto simp: absent_below_def)
  have p3: "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) ?stillparked"
    and p7: "\<forall>s\<in>set ?stillparked. \<forall>k\<in>{sequence s ..< beta_tp s}. (proj v, k) \<in> absent_below i ooov\<alpha>"
    and p8: "\<forall>s\<in>set ?stillparked. (v, beta_tp s) \<in> ooov\<beta>"
    using update_time_sats_parked_wf_fut_extend[OF wf rinv] by blast+
  have kc1: "\<forall>s\<in>set ?kept. wf_Sat_fut proj I obs (absent_below i ooov\<alpha>) ooov\<beta> v s"
    and kc2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) ?kept"
    and kc4: "\<not> overlap ?kept Temporal.Future"
    and kc6: "\<forall>s\<in>set ?kept. sat_endpoints_ok_fut I obs s"
    using update_time_sats_kept_wf_fut_extend[OF wfobs wf amax rinv le mlew] by blast+
  have uwf: "\<forall>s\<in>set (?unparked @ ?updated). wf_Sat_fut proj I obs (absent_below i ooov\<alpha>) ooov\<beta> v s \<and> sat_endpoints_ok_fut I obs s"
    using update_time_sats_updates_wf_fut_extend[OF wfobs wf amax rinv le mlew inv_i' dist_i'] by blast
  have src_sorted: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) ?mA"
    using wf by (simp add: wf_Sats_fut_live_def sorted_wrt_map anti_pseq_fn_sat_fut_geom)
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
    using kc1 uwf by (auto simp: wf_Sat_fut_unfold)
  have nopart: "\<forall>a\<in>set ?kept \<union> set (?unparked @ ?updated). \<forall>b\<in>set ?kept \<union> set (?unparked @ ?updated).
       highest_tp a < lowest_tp b \<or> highest_tp b < lowest_tp a
     \<or> (lowest_tp a \<le> lowest_tp b \<and> highest_tp b \<le> highest_tp a)
     \<or> (lowest_tp b \<le> lowest_tp a \<and> highest_tp a \<le> highest_tp b)"
    by (rule nopart_from_pieces[OF ku_reg src_sorted unp_pts wf_lh])
  have ucovL: "\<forall>j q. (v, q, j) \<in> SEQ_fut proj (absent_below i ooov\<alpha>) {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j} \<longrightarrow> tp_qualifies I obs q j \<longrightarrow>
       (\<exists>e\<in>set ?kept \<union> set ?unparked \<union> set ?updated. lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
    using update_time_union_cover_fut_extend[OF wfobs wf rinv inv_i' dist_i'] by blast
  have hact: "\<forall>s\<in>set (active sats). m \<le> highest_tp s" using wf by (simp add: wf_Sats_fut_live_def)
  have bpark: "\<forall>s\<in>set (parked sats). m \<le> beta_tp s" using wf by (simp add: wf_Sats_fut_live_def)
  have unp: "\<forall>s\<in>set ?unparked. \<exists>s0\<in>set (parked sats). highest_tp s = beta_tp s0"
  proof
    fix s assume "s \<in> set ?unparked"
    then obtain sm ov where sm: "sm \<in> set ?mP"
      and cs: "compute_sat Temporal.Future (beta_tp sm) I obs [sequence sm ..< Suc (beta_tp sm)] = (Inr s, ov)"
      using split_passive_new_set_fut[of ?mP "[]" "[]" "[]" obs I] by auto
    from sm obtain s0 where s0: "s0 \<in> set (parked sats)" and esm: "sm = anti_pseq_fn_seq_fut i s0 pseq" by auto
    have "highest_tp s = beta_tp sm" using compute_sat_Inr_shape_fut[OF cs] by simp
    hence "highest_tp s = beta_tp s0" using esm by (simp add: anti_pseq_fn_seq_fut_geom)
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
      from aM obtain a0 where a0: "a0 \<in> set (active sats)" and ea: "a = anti_pseq_fn_sat_fut m i a0 pseq" by auto
      have "highest_tp a = highest_tp a0" using ea by (simp add: anti_pseq_fn_sat_fut_geom)
      thus ?thesis using hs a0 hact by auto
    qed
  qed
  have coverH: "\<And>Css'. cl_inv_fut proj I obs (absent_below i ooov\<alpha>) ooov\<beta> v Css' \<Longrightarrow> \<Union> (set Css') = set ?kept \<union> set (?unparked @ ?updated) \<Longrightarrow>
       (\<forall>S\<in>set Css'. \<forall>j q. Min (lowest_tp ` S) \<le> j \<longrightarrow> j \<le> Max (highest_tp ` S) \<longrightarrow> (v, q, j) \<in> SEQ_fut proj (absent_below i ooov\<alpha>) ooov\<beta>
           \<longrightarrow> tp_qualifies I obs q j \<longrightarrow> (\<exists>e\<in>S. lowest_tp e \<le> j \<and> j \<le> highest_tp e))"
  proof -
    fix Css' assume clinv: "cl_inv_fut proj I obs (absent_below i ooov\<alpha>) ooov\<beta> v Css'"
      and un: "\<Union> (set Css') = set ?kept \<union> set (?unparked @ ?updated)"
    show "\<forall>S\<in>set Css'. \<forall>j q. Min (lowest_tp ` S) \<le> j \<longrightarrow> j \<le> Max (highest_tp ` S) \<longrightarrow> (v, q, j) \<in> SEQ_fut proj (absent_below i ooov\<alpha>) ooov\<beta>
           \<longrightarrow> tp_qualifies I obs q j \<longrightarrow> (\<exists>e\<in>S. lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
    proof (intro ballI allI impI)
      fix S j q assume S: "S \<in> set Css'" and jlo: "Min (lowest_tp ` S) \<le> j" and jhi: "j \<le> Max (highest_tp ` S)"
        and sq: "(v, q, j) \<in> SEQ_fut proj (absent_below i ooov\<alpha>) ooov\<beta>" and ir: "tp_qualifies I obs q j"
      show "\<exists>e\<in>S. lowest_tp e \<le> j \<and> j \<le> highest_tp e"
      proof (cases "m \<le> j")
        case True
        have bj: "(v, j) \<in> ooov\<beta>" using sq by (auto simp: SEQ_fut_def)
        have sqB: "(v, q, j) \<in> SEQ_fut proj (absent_below i ooov\<alpha>) {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j}" using sq True bj by (auto simp: SEQ_fut_def)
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
  have a1: "\<forall>s\<in>set ?new_active. wf_Sat_fut proj I obs (absent_below i ooov\<alpha>) ooov\<beta> v s"
    and a2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) ?new_active"
    and a4: "\<not> overlap ?new_active Temporal.Future"
    and a6: "\<forall>s\<in>set ?new_active. sat_endpoints_ok_fut I obs s"
    using fold_preserves_active_wf_fut[where ooov\<alpha> = "absent_below i ooov\<alpha>", OF wfobs kc1 kc2 kc4 kc6 uwf nopart coverH] by blast+
  from wf[unfolded wf_Sats_fut_live_def] have C5in: "\<forall>i' j. (v, i', j) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j} \<longrightarrow>
      (if \<exists>i''. (v, i'', j) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j} \<and> tp_qualifies I obs i'' j
       then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
       else \<exists>s\<in>set (parked sats). beta_tp s = j)" by blast
  have C5: "\<forall>i' j. (v, i', j) \<in> SEQ_fut proj (absent_below i ooov\<alpha>) {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j} \<longrightarrow>
      (if \<exists>i''. (v, i'', j) \<in> SEQ_fut proj (absent_below i ooov\<alpha>) {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j} \<and> tp_qualifies I obs i'' j
       then \<exists>s\<in>set ?new_active. j \<in> {lowest_tp s..highest_tp s}
       else \<exists>s\<in>set ?stillparked. beta_tp s = j)"
  proof (intro allI impI)
    fix i' j assume seqij: "(v, i', j) \<in> SEQ_fut proj (absent_below i ooov\<alpha>) {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j}"
    show "if \<exists>i''. (v, i'', j) \<in> SEQ_fut proj (absent_below i ooov\<alpha>) {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j} \<and> tp_qualifies I obs i'' j
          then \<exists>s\<in>set ?new_active. j \<in> {lowest_tp s..highest_tp s}
          else \<exists>s\<in>set ?stillparked. beta_tp s = j"
    proof (cases "\<exists>i''. (v, i'', j) \<in> SEQ_fut proj (absent_below i ooov\<alpha>) {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j} \<and> tp_qualifies I obs i'' j")
      case True
      then obtain i'' where i'': "(v, i'', j) \<in> SEQ_fut proj (absent_below i ooov\<alpha>) {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j}" "tp_qualifies I obs i'' j" by blast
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
      have triv: "(v, j, j) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j}" using bj by (auto simp: SEQ_fut_def)
      have noi: "\<not> (\<exists>i''. (v, i'', j) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j} \<and> tp_qualifies I obs i'' j)"
      proof
        assume "\<exists>i''. (v, i'', j) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j} \<and> tp_qualifies I obs i'' j"
        then obtain i'' where si: "(v, i'', j) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j}" and iri: "tp_qualifies I obs i'' j" by blast
        have "(v, i'', j) \<in> SEQ_fut proj (absent_below i ooov\<alpha>) {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j}"
          using si absub by (auto simp: SEQ_fut_def)
        with iri False show False by blast
      qed
      have "\<exists>s\<in>set (parked sats). beta_tp s = j" using C5in[rule_format, OF triv] noi by simp
      then obtain s0 where s0: "s0 \<in> set (parked sats)" and bt: "beta_tp s0 = j" by blast
      have rdy: "(v, beta_tp s0) \<in> ooov\<beta> \<and> sequence (anti_pseq_fn_seq_fut i s0 pseq) = low (get_pseq Temporal.Future (beta_tp s0) pseq_i')"
        using update_time_parked_ready_extend_fut[OF wf rinv inv_i' dist_i'] s0 by blast
      have bj0: "(v, beta_tp (anti_pseq_fn_seq_fut i s0 pseq)) \<in> ooov\<beta>" using rdy by (simp add: anti_pseq_fn_seq_fut_geom)
      have seqr: "sequence (anti_pseq_fn_seq_fut i s0 pseq) = low (get_pseq Temporal.Future (beta_tp (anti_pseq_fn_seq_fut i s0 pseq)) pseq_i')"
        using rdy by (simp add: anti_pseq_fn_seq_fut_geom)
      have notfire: "\<not> (\<exists>sat_val ov. compute_sat Temporal.Future (beta_tp (anti_pseq_fn_seq_fut i s0 pseq)) I obs [sequence (anti_pseq_fn_seq_fut i s0 pseq) ..< Suc (beta_tp (anti_pseq_fn_seq_fut i s0 pseq))] = (Inr sat_val, ov))"
      proof
        assume "\<exists>sat_val ov. compute_sat Temporal.Future (beta_tp (anti_pseq_fn_seq_fut i s0 pseq)) I obs [sequence (anti_pseq_fn_seq_fut i s0 pseq) ..< Suc (beta_tp (anti_pseq_fn_seq_fut i s0 pseq))] = (Inr sat_val, ov)"
        then obtain sat_val ov where csInr: "compute_sat Temporal.Future (beta_tp (anti_pseq_fn_seq_fut i s0 pseq)) I obs [sequence (anti_pseq_fn_seq_fut i s0 pseq) ..< Suc (beta_tp (anti_pseq_fn_seq_fut i s0 pseq))] = (Inr sat_val, ov)" by blast
        have "active_beta_fut proj (absent_below i ooov\<alpha>) ooov\<beta> I obs v (beta_tp (anti_pseq_fn_seq_fut i s0 pseq))"
          by (rule fires_imp_active_fut[where proj=proj and v=v, OF inv_i' bj0 seqr csInr])
        hence "\<exists>i''. (v, i'', j) \<in> SEQ_fut proj (absent_below i ooov\<alpha>) {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j} \<and> tp_qualifies I obs i'' j"
          using bt bj by (auto simp: active_beta_fut_def SEQ_fut_def anti_pseq_fn_seq_fut_geom)
        thus False using False by simp
      qed
      have isl: "isl (fst (compute_sat Temporal.Future (beta_tp (anti_pseq_fn_seq_fut i s0 pseq)) I obs [sequence (anti_pseq_fn_seq_fut i s0 pseq) ..< Suc (beta_tp (anti_pseq_fn_seq_fut i s0 pseq))]))"
      proof (rule ccontr)
        assume "\<not> isl (fst (compute_sat Temporal.Future (beta_tp (anti_pseq_fn_seq_fut i s0 pseq)) I obs [sequence (anti_pseq_fn_seq_fut i s0 pseq) ..< Suc (beta_tp (anti_pseq_fn_seq_fut i s0 pseq))]))"
        then obtain b where "fst (compute_sat Temporal.Future (beta_tp (anti_pseq_fn_seq_fut i s0 pseq)) I obs [sequence (anti_pseq_fn_seq_fut i s0 pseq) ..< Suc (beta_tp (anti_pseq_fn_seq_fut i s0 pseq))]) = Inr b"
          by (cases "fst (compute_sat Temporal.Future (beta_tp (anti_pseq_fn_seq_fut i s0 pseq)) I obs [sequence (anti_pseq_fn_seq_fut i s0 pseq) ..< Suc (beta_tp (anti_pseq_fn_seq_fut i s0 pseq))])") auto
        hence "compute_sat Temporal.Future (beta_tp (anti_pseq_fn_seq_fut i s0 pseq)) I obs [sequence (anti_pseq_fn_seq_fut i s0 pseq) ..< Suc (beta_tp (anti_pseq_fn_seq_fut i s0 pseq))] = (Inr b, snd (compute_sat Temporal.Future (beta_tp (anti_pseq_fn_seq_fut i s0 pseq)) I obs [sequence (anti_pseq_fn_seq_fut i s0 pseq) ..< Suc (beta_tp (anti_pseq_fn_seq_fut i s0 pseq))]))"
          by (metis prod.collapse)
        thus False using notfire by blast
      qed
      have psin: "(anti_pseq_fn_seq_fut i s0 pseq) \<in> set ?mP" using s0 by auto
      have "beta_tp (anti_pseq_fn_seq_fut i s0 pseq) \<in> set (map beta_tp ?stillparked)"
        unfolding split_passive_old_beta_fut using psin isl by auto
      hence "\<exists>s\<in>set ?stillparked. beta_tp s = j" using bt by (auto simp: anti_pseq_fn_seq_fut_geom)
      thus ?thesis by (simp only: if_not_P[OF False])
    qed
  qed
  have act_live: "\<forall>s\<in>set (active sats). \<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>"
    using wf by (simp add: wf_Sats_fut_live_def)
  have act_live_i: "\<forall>s\<in>set (active sats). \<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> absent_below i ooov\<alpha>"
    using act_live absub by blast
  have ku_live: "\<forall>s\<in>set ?kept \<union> set ?updated. \<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> absent_below i ooov\<alpha>"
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
    from a obtain a0 where a0: "a0 \<in> set (active sats)" and ea: "a = anti_pseq_fn_sat_fut m i a0 pseq" by auto
    have aho0: "highest_out a0 \<le> highest_tp a0" using a0 wf by (auto simp: wf_Sats_fut_live_def wf_Sat_fut_def wf_Sat_pre_def)
    have geomA: "highest_tp a = highest_tp a0 \<and> highest_out a = highest_out a0" using ea by (simp add: anti_pseq_fn_sat_fut_geom)
    have aho: "highest_out a \<le> highest_tp a" using aho0 geomA by simp
    have "highest_tp s = highest_tp a \<and> highest_out a \<le> highest_out s"
      using seqe aho by (auto simp: update_sat_def Let_def split: if_splits prod.split Ranges.split)
    hence "highest_tp s = highest_tp a0 \<and> highest_out a0 \<le> highest_out s" using geomA by simp
    thus "\<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> absent_below i ooov\<alpha>" using a0 act_live_i by force
  qed
  have unp_live: "\<forall>s\<in>set ?unparked. \<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> absent_below i ooov\<alpha>"
  proof
    fix s assume sin: "s \<in> set ?unparked"
    have wfs: "wf_Sat_fut proj I obs (absent_below i ooov\<alpha>) ooov\<beta> v s" using uwf sin by auto
    have pt: "lowest_tp s = highest_tp s" using unp_pts sin by auto
    have reach: "{lowest_out s..highest_out s} = {q. \<exists>j. (v,q,j) \<in> SEQ_fut proj (absent_below i ooov\<alpha>) ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s \<and> tp_qualifies I obs q j}"
      using wfs by (simp add: wf_Sat_fut_def)
    have lohi: "lowest_out s \<le> highest_out s" using wfs by (simp add: wf_Sat_fut_def wf_Sat_pre_def)
    hence "highest_out s \<in> {lowest_out s..highest_out s}" by simp
    with reach obtain j where seqj: "(v, highest_out s, j) \<in> SEQ_fut proj (absent_below i ooov\<alpha>) ooov\<beta>" and jb: "lowest_tp s \<le> j" "j \<le> highest_tp s" by blast
    from jb pt have "j = highest_tp s" by simp
    with seqj have "(v, highest_out s, highest_tp s) \<in> SEQ_fut proj (absent_below i ooov\<alpha>) ooov\<beta>" by simp
    thus "\<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> absent_below i ooov\<alpha>" by (auto simp: SEQ_fut_def)
  qed
  have kept_live: "\<forall>s\<in>set ?kept. \<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> absent_below i ooov\<alpha>" using ku_live by auto
  have upd_live: "\<forall>x\<in>set (?unparked @ ?updated). \<forall>k\<in>{highest_out x ..< highest_tp x}. (proj v, k) \<in> absent_below i ooov\<alpha>"
    using ku_live unp_live by auto
  have a9: "\<forall>s\<in>set ?new_active. \<forall>k\<in>{highest_out s ..< highest_tp s}. (proj v, k) \<in> absent_below i ooov\<alpha>"
    using apply_updates_list_run_covered_fut[where proj=proj and v=v and ooov\<alpha>="absent_below i ooov\<alpha>", OF kept_live upd_live] by simp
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
    from sv0 obtain p0 where p0: "p0 \<in> set (parked sats)" and ep: "sv0 = anti_pseq_fn_seq_fut i p0 pseq" by auto
    have "beta_tp sv0 = beta_tp p0" using ep by (simp add: anti_pseq_fn_seq_fut_geom)
    thus "m \<le> beta_tp s" using bts p0 bpark by auto
  qed
  show ?thesis unfolding result_eq
    by (simp only: wf_Sats_fut_live_def Sats.sel)
       (intro conjI; (rule a1 | rule a2 | rule p3 | rule a4 | rule a6 | rule p7 | rule p8 | rule C5 | rule a9 | rule C10 | rule C11))
qed

lemma wf_Sats_fut_live_neg_comp_res_extend:
  \<comment> \<open>Adv per-cell (Future dual of wf_Sats_live_neg_comp_res_extend@NegSince2035, reach-aware pseq so no
     live\<rightarrow>full cong needed): \<open>neg_comp_res_fut\<close> at the ADVANCED frontier i re-anchors then
     \<open>update_sats_time\<close>; by def this is the re-anchored aggregate, growing the slot
     \<open>absent_below wm_\<alpha> \<rightarrow> absent_below i\<close>.\<close>
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v sats"
      and amax:  "active_seq_maximal_fut proj (absent_below wm_\<alpha> ooov\<alpha>) v sats"
      and rinv:  "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> (m \<le> k \<or> \<not> (\<exists>j. (proj v, j) \<in> ooov\<alpha> \<and> k < j \<and> j < m))}"
      and le:    "wm_\<alpha> \<le> i"
      and mlew:  "m \<le> wm_\<alpha>"
  shows "wf_Sats_fut_live m proj I obs (absent_below i ooov\<alpha>) ooov\<beta> v (fst (neg_comp_res_fut m i tp sats obs I pseq))"
proof -
  define pseq_i' where "pseq_i' = filter (\<lambda>k. (proj v, k) \<notin> ooov\<alpha>) [0..<i]"
  have inv_i': "set pseq_i' = {k. (proj v, k) \<in> absent_below i ooov\<alpha>}"
    by (auto simp: pseq_i'_def absent_below_def)
  have dist_i': "distinct pseq_i'" by (simp add: pseq_i'_def)
  have nc: "neg_comp_res_fut m i tp sats obs I pseq
          = update_sats_time Temporal.Future (Sats (map (\<lambda>s0. anti_pseq_fn_sat_fut m i s0 pseq) (active sats)) (map (\<lambda>sv. anti_pseq_fn_seq_fut i sv pseq) (parked sats))) obs I"
    by (simp add: neg_comp_res_fut_def Let_def)
  show ?thesis unfolding nc
    by (rule wf_Sats_update_sats_time_fut_live_extend[OF wfobs wf amax rinv le mlew inv_i' dist_i'])
qed

lemma neg_comp_res_fut_seqmax_extend:
  \<comment> \<open>Adv per-cell seqmax (dual of the idem-collapsed \<open>update_sats_time_seqmax_live_fut\<close>): the re-anchored
     recompute is seq-maximal at the GROWN slot \<open>absent_below i\<close> \<dash> actives via the extend-maximality leg,
     parked via the readiness equation (intrinsically maximal), then the split/apply seqmax lemmas.\<close>
  assumes wf:   "wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v sats"
      and amax: "active_seq_maximal_fut proj (absent_below wm_\<alpha> ooov\<alpha>) v sats"
      and rinv: "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> (m \<le> k \<or> \<not> (\<exists>j. (proj v, j) \<in> ooov\<alpha> \<and> k < j \<and> j < m))}"
      and le:   "wm_\<alpha> \<le> i"
      and mlew: "m \<le> wm_\<alpha>"
  shows "active_seq_maximal_fut proj (absent_below i ooov\<alpha>) v (fst (neg_comp_res_fut m i tp sats obs I pseq))
       \<and> parked_seq_maximal_fut proj (absent_below i ooov\<alpha>) v (fst (neg_comp_res_fut m i tp sats obs I pseq))"
proof -
  let ?mA = "map (\<lambda>s0. anti_pseq_fn_sat_fut m i s0 pseq) (active sats)"
  let ?mP = "map (\<lambda>sv. anti_pseq_fn_seq_fut i sv pseq) (parked sats)"
  define pseq_i' where "pseq_i' = filter (\<lambda>k. (proj v, k) \<notin> ooov\<alpha>) [0..<i]"
  have inv_i': "set pseq_i' = {k. (proj v, k) \<in> absent_below i ooov\<alpha>}"
    by (auto simp: pseq_i'_def absent_below_def)
  have dist_i': "distinct pseq_i'" by (simp add: pseq_i'_def)
  have nc: "neg_comp_res_fut m i tp sats obs I pseq = update_sats_time Temporal.Future (Sats ?mA ?mP) obs I"
    by (simp add: neg_comp_res_fut_def Let_def)
  have aM: "\<forall>s\<in>set ?mA. seq s = 0 \<or> (proj v, seq s - 1) \<notin> absent_below i ooov\<alpha>"
  proof
    fix a assume "a \<in> set ?mA"
    then obtain a0 where a0: "a0 \<in> set (active sats)" and ea: "a = anti_pseq_fn_sat_fut m i a0 pseq" by auto
    have wfs: "wf_Sat_fut proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v a0" using wf a0 unfolding wf_Sats_fut_live_def by blast
    have pre: "wf_Sat_pre Temporal.Future proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v a0" using wfs by (rule wf_Sat_fut_imp_pre)
    have run: "\<forall>k\<in>{seq a0 ..< lowest_tp a0}. (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>" using pre by (simp add: wf_Sat_pre_def)
    have bm: "seq a0 \<le> lowest_tp a0" using pre by (auto simp: wf_Sat_pre_def)
    have smx: "seq a0 = 0 \<or> (proj v, seq a0 - 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>" using amax a0 unfolding active_seq_maximal_fut_def by blast
    show "seq a = 0 \<or> (proj v, seq a - 1) \<notin> absent_below i ooov\<alpha>"
      unfolding ea by (rule anti_pseq_fn_sat_fut_extend_maximal[where proj=proj and v=v, OF run bm smx rinv le mlew])
  qed
  have ready_ext: "\<forall>sv\<in>set (parked sats). (v, beta_tp sv) \<in> ooov\<beta> \<and> sequence (anti_pseq_fn_seq_fut i sv pseq) = low (get_pseq Temporal.Future (beta_tp sv) pseq_i')"
    by (rule update_time_parked_ready_extend_fut[OF wf rinv inv_i' dist_i'])
  have seqr: "\<forall>s\<in>set ?mP. sequence s = low (get_pseq Temporal.Future (beta_tp s) pseq_i')"
  proof
    fix s assume "s \<in> set ?mP"
    then obtain sv where sv: "sv \<in> set (parked sats)" and es: "s = anti_pseq_fn_seq_fut i sv pseq" by auto
    show "sequence s = low (get_pseq Temporal.Future (beta_tp s) pseq_i')"
      using ready_ext sv es by (simp add: anti_pseq_fn_seq_fut_geom)
  qed
  have act: "(\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Future ?mA [] [] [] obs I)). seq s = 0 \<or> (proj v, seq s - 1) \<notin> absent_below i ooov\<alpha>)
           \<and> (\<forall>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Future ?mA [] [] [] obs I))). seq s = 0 \<or> (proj v, seq s - 1) \<notin> absent_below i ooov\<alpha>)"
    by (rule split_active_time_seqmax_fut[where proj=proj and v=v, OF aM]) auto
  have pass: "(\<forall>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Future ?mP [] [] [] obs I))). seq s = 0 \<or> (proj v, seq s - 1) \<notin> absent_below i ooov\<alpha>)
            \<and> (\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Future ?mP [] [] [] obs I)). sequence s \<le> beta_tp s \<and> (sequence s = 0 \<or> (proj v, sequence s - 1) \<notin> absent_below i ooov\<alpha>))"
    by (rule split_passive_time_seqmax_fut[where proj=proj and v=v, OF inv_i' dist_i' seqr]) auto
  obtain parked' unparked outp where sp: "split_on_opt_time_passive Temporal.Future ?mP [] [] [] obs I = (parked', unparked, outp)"
    by (cases "split_on_opt_time_passive Temporal.Future ?mP [] [] [] obs I") auto
  obtain kept updated outa where sa: "split_on_opt_time_active Temporal.Future ?mA [] [] [] obs I = (kept, updated, outa)"
    by (cases "split_on_opt_time_active Temporal.Future ?mA [] [] [] obs I") auto
  obtain nact outaa where au: "apply_updates_list Temporal.Future kept (unparked @ updated) [] = (nact, outaa)"
    by (cases "apply_updates_list Temporal.Future kept (unparked @ updated) []") auto
  have keptM: "\<forall>s\<in>set kept. seq s = 0 \<or> (proj v, seq s - 1) \<notin> absent_below i ooov\<alpha>" using act sa by simp
  have updsM: "\<forall>s\<in>set (unparked @ updated). seq s = 0 \<or> (proj v, seq s - 1) \<notin> absent_below i ooov\<alpha>" using act pass sa sp by auto
  have nactM: "\<forall>s\<in>set nact. seq s = 0 \<or> (proj v, seq s - 1) \<notin> absent_below i ooov\<alpha>"
    using apply_updates_list_seqmax_fut[where proj=proj and v=v and res="[]", OF keptM updsM] au by simp
  have parkedM: "\<forall>s\<in>set parked'. sequence s \<le> beta_tp s \<and> (sequence s = 0 \<or> (proj v, sequence s - 1) \<notin> absent_below i ooov\<alpha>)" using pass sp by simp
  have res: "fst (update_sats_time Temporal.Future (Sats ?mA ?mP) obs I) = Sats nact parked'"
    using sp sa au by (simp add: update_sats_time_def Let_def case_prod_beta)
  show ?thesis using nactM parkedM unfolding nc res by (simp add: active_seq_maximal_fut_def parked_seq_maximal_fut_def)
qed

lemma wf_negi_gc_neg_compute_results_adv_fut:
  \<comment> \<open>Adv mapping-level wf (Future dual of wf_negi_gc_neg_compute_results_adv@NegSince2378): the frontier
     ADVANCE recompute \<open>neg_compute_results_fut m i\<close> (obs UNCHANGED) preserves \<open>wf_negi_gc\<close> while GROWING
     the slot to \<open>absent_below i\<close> and updating \<open>f(1 := i)\<close>.  Per-cell = \<open>wf_Sats_fut_live_neg_comp_res_extend\<close>;
     back_index/pseq unchanged (the reach pseq is m-relative, m fixed).\<close>
  assumes wf:     "wf_negi_gc Temporal.Future m wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
      and seqmax: "\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow> active_seq_maximal_fut proj (absent_below wm_\<alpha> ooov\<alpha>) \<beta>_key sats"
      and le:     "wm_\<alpha> \<le> i"
      and mlew:   "m \<le> wm_\<alpha>"
  shows "wf_negi_gc Temporal.Future m i wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> (f(1 := i)) proj I obs attrs back_index
           (fst (neg_compute_results_fut m i tp obs I back_index sats_seqs))"
proof -
  let ?ss' = "fst (neg_compute_results_fut m i tp obs I back_index sats_seqs)"
  from wf[unfolded wf_negi_gc_def] have S1: "f 1 = wm_\<alpha>" and S2: "f 2 = wm_\<beta>"
    and S3: "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)" and Sobs: "wf_obs_seq obs"
    and S5: "attrs 1 = fv_tra \<alpha>" and S6: "attrs 2 = fv_tra \<beta>" and S7: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>"
    and S8: "length (attrs 1) \<le> length (attrs 2)" and S9: "distinct (attrs 1)" and S10: "distinct (attrs 2)"
    and BI1: "\<forall>(a, bs)\<in>set back_index. \<forall>b\<in>set bs. a = proj b"
    and DBA: "distinct (back_index_all_\<alpha> back_index)" by blast+
  from wf[unfolded wf_negi_gc_Future_unfold] have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
          wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> i < j \<and> j < m))})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> i < j \<and> j < m))} = {}"
    by meson
  have PK': "\<forall>\<alpha>_key \<beta>_key. case ?ss' \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
          wf_Sats_fut_live m proj I obs (absent_below i ooov\<alpha>) ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> i < j \<and> j < m))})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> i < j \<and> j < m))} = {}"
  proof (intro allI)
    fix \<alpha>_key \<beta>_key
    show "case ?ss' \<alpha>_key of
        Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
          Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
            wf_Sats_fut_live m proj I obs (absent_below i ooov\<alpha>) ooov\<beta> \<beta>_key sats
        | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
          \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> i < j \<and> j < m))})
      | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> i < j \<and> j < m))} = {}"
    proof (cases "sats_seqs \<alpha>_key")
      case None
      have nbi: "\<alpha>_key \<notin> fst ` set back_index" and empty\<alpha>: "{i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> i < j \<and> j < m))} = {}"
        using PKin[rule_format, of \<alpha>_key \<beta>_key] None by auto
      have ssN: "?ss' \<alpha>_key = None" using nbi by (simp add: neg_compute_results_dom_fut)
      show ?thesis using ssN nbi empty\<alpha> by simp
    next
      case (Some a)
      obtain inner pseq where sq: "sats_seqs \<alpha>_key = Some (inner, pseq)" using Some by (cases a) auto
      have vkey: "distinct pseq \<and> (case inner \<beta>_key of
          Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
            wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key sats
        | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
          \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> i < j \<and> j < m))})"
        using PKin[rule_format, of \<alpha>_key \<beta>_key] sq by simp
      have m\<alpha>: "\<alpha>_key \<in> fst ` set back_index" using vkey by simp
      have domin: "set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner" using vkey by simp
      have pseqlive: "set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> i < j \<and> j < m))}" using vkey by simp
      define inn where "inn = map_of (zip (back_index_all_\<beta> \<alpha>_key back_index)
              (map (\<lambda>\<beta>. fst (case inner \<beta> of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res_fut m i tp sats obs I pseq))
                   (back_index_all_\<beta> \<alpha>_key back_index)))"
      have look: "?ss' \<alpha>_key = Some (inn, pseq)"
        unfolding inn_def by (rule neg_compute_results_lookup_fut[where sats_seqs=sats_seqs and \<alpha>_key=\<alpha>_key and tp=tp and obs'=obs and I=I and mval=m and wmi=i, OF sq m\<alpha>])
      have dominn: "dom inn = set (back_index_all_\<beta> \<alpha>_key back_index)"
        by (auto simp: inn_def map_of_zip_map dom_def split: if_splits)
      have innerc: "case inn \<beta>_key of
          Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats_fut_live m proj I obs (absent_below i ooov\<alpha>) ooov\<beta> \<beta>_key sats
        | None \<Rightarrow> True"
      proof (cases "\<beta>_key \<in> set (back_index_all_\<beta> \<alpha>_key back_index)")
        case True
        have bindom: "\<beta>_key \<in> dom inner" using True domin by simp
        then obtain sats0 where issome: "inner \<beta>_key = Some sats0" by auto
        have iv: "inn \<beta>_key = Some (fst (neg_comp_res_fut m i tp sats0 obs I pseq))"
          unfolding inn_def using True issome by (simp add: map_of_zip_map)
        have \<beta>in: "\<beta>_key \<in> fst ` ooov\<beta>" and p\<beta>: "\<alpha>_key = proj \<beta>_key"
          and wfs: "wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key sats0"
          using vkey issome by (auto split: option.splits)
        have sm: "active_seq_maximal_fut proj (absent_below wm_\<alpha> ooov\<alpha>) \<beta>_key sats0" by (rule seqmax[rule_format, OF sq issome])
        have iv2: "set pseq = {k. (proj \<beta>_key, k) \<in> ooov\<alpha> \<and> (m \<le> k \<or> \<not> (\<exists>j. (proj \<beta>_key, j) \<in> ooov\<alpha> \<and> k < j \<and> j < m))}" using pseqlive p\<beta> by auto
        have wfnew: "wf_Sats_fut_live m proj I obs (absent_below i ooov\<alpha>) ooov\<beta> \<beta>_key (fst (neg_comp_res_fut m i tp sats0 obs I pseq))"
          by (rule wf_Sats_fut_live_neg_comp_res_extend[OF Sobs wfs sm iv2 le mlew])
        show ?thesis unfolding iv using \<beta>in p\<beta> wfnew by simp
      next
        case False
        have "inn \<beta>_key = None" unfolding inn_def using False by (simp add: map_of_zip_map)
        thus ?thesis by simp
      qed
      have "distinct pseq \<and> (case inn \<beta>_key of
          Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats_fut_live m proj I obs (absent_below i ooov\<alpha>) ooov\<beta> \<beta>_key sats
        | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
          \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inn \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> i < j \<and> j < m))})"
        using vkey innerc m\<alpha> dominn pseqlive by simp
      thus ?thesis unfolding look by simp
    qed
  qed
  have OLDdt: "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> m \<le> j \<longrightarrow>
       (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats)"
    using wf[unfolded wf_negi_gc_Future_unfold] by meson
  have NEW': "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> m \<le> j \<longrightarrow>
       (\<exists>inner pseq sats. ?ss' (proj b) = Some (inner, pseq) \<and> inner b = Some sats)"
  proof (intro allI impI, elim conjE)
    fix b j assume bj: "(b, j) \<in> ooov\<beta>" and aj: "m \<le> j"
    from OLDdt bj aj obtain inner_b pseq_b sats_b where
      sqb: "sats_seqs (proj b) = Some (inner_b, pseq_b)" and innb: "inner_b b = Some sats_b" by blast
    have m\<alpha>b: "proj b \<in> fst ` set back_index" using PKin[rule_format, of "proj b" b] sqb by simp
    have domb: "set (back_index_all_\<beta> (proj b) back_index) = dom inner_b" using PKin[rule_format, of "proj b" b] sqb by simp
    have bin: "b \<in> set (back_index_all_\<beta> (proj b) back_index)" using innb domb by auto
    define inn_b where "inn_b = map_of (zip (back_index_all_\<beta> (proj b) back_index)
            (map (\<lambda>\<beta>. fst (case inner_b \<beta> of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res_fut m i tp sats obs I pseq_b))
                 (back_index_all_\<beta> (proj b) back_index)))"
    have look_b: "?ss' (proj b) = Some (inn_b, pseq_b)"
      unfolding inn_b_def by (rule neg_compute_results_lookup_fut[where sats_seqs=sats_seqs and \<alpha>_key="proj b" and tp=tp and obs'=obs and I=I and mval=m and wmi=i, OF sqb m\<alpha>b])
    have "inn_b b = Some (fst (case inner_b b of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res_fut m i tp sats obs I pseq_b))"
      unfolding inn_b_def using bin by (simp add: map_of_zip_map)
    hence "inn_b b \<noteq> None" by simp
    then obtain sats' where "inn_b b = Some sats'" by auto
    thus "\<exists>inner pseq sats. ?ss' (proj b) = Some (inner, pseq) \<and> inner b = Some sats" using look_b by blast
  qed
  have S1': "(f(1 := i)) 1 = i" by simp
  have S2': "(f(1 := i)) 2 = wm_\<beta>" using S2 by simp
  show ?thesis unfolding wf_negi_gc_Future_unfold
    using S1' S2' S3 Sobs S5 S6 S7 S8 S9 S10 BI1 DBA PK' NEW' by meson
qed

lemma negsats_maximal_neg_compute_results_adv_gc_fut:
  \<comment> \<open>Adv mapping-level seqmax (Future dual of negsats_maximal_neg_compute_results_adv_gc@NegSince3854):
     the frontier-advance recompute is seq-maximal at the GROWN slot; per-cell = \<open>neg_comp_res_fut_seqmax_extend\<close>.\<close>
  assumes wf:     "wf_negi_gc Temporal.Future m wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
      and seqmax: "\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow> active_seq_maximal_fut proj (absent_below wm_\<alpha> ooov\<alpha>) \<beta>_key sats"
      and le:     "wm_\<alpha> \<le> i"
      and mlew:   "m \<le> wm_\<alpha>"
  shows "sats_maximal_fut proj (absent_below i ooov\<alpha>) (fst (neg_compute_results_fut m i tp obs I back_index sats_seqs))"
proof -
  let ?ss' = "fst (neg_compute_results_fut m i tp obs I back_index sats_seqs)"
  from wf[unfolded wf_negi_gc_Future_unfold] have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
          wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> i < j \<and> j < m))})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> i < j \<and> j < m))} = {}"
    by meson
  have key: "\<And>\<alpha>_key inner pseq \<beta>_key sats. ?ss' \<alpha>_key = Some (inner, pseq) \<Longrightarrow> inner \<beta>_key = Some sats \<Longrightarrow>
               active_seq_maximal_fut proj (absent_below i ooov\<alpha>) \<beta>_key sats \<and> parked_seq_maximal_fut proj (absent_below i ooov\<alpha>) \<beta>_key sats"
  proof -
    fix \<alpha>_key inner pseq \<beta>_key sats
    assume look': "?ss' \<alpha>_key = Some (inner, pseq)" and inn': "inner \<beta>_key = Some sats"
    have a_some: "sats_seqs \<alpha>_key \<noteq> None"
    proof
      assume "sats_seqs \<alpha>_key = None"
      hence "\<alpha>_key \<notin> fst ` set back_index" using PKin[rule_format, of \<alpha>_key \<beta>_key] by simp
      hence "?ss' \<alpha>_key = None" by (simp add: neg_compute_results_dom_fut)
      thus False using look' by simp
    qed
    then obtain old_inner opseq where sq: "sats_seqs \<alpha>_key = Some (old_inner, opseq)" by auto
    have vkey: "distinct opseq \<and> (case old_inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
          wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom old_inner \<and> (set opseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> i < j \<and> j < m))})"
      using PKin[rule_format, of \<alpha>_key \<beta>_key] sq by simp
    have m\<alpha>: "\<alpha>_key \<in> fst ` set back_index" using vkey by simp
    define inn where "inn = map_of (zip (back_index_all_\<beta> \<alpha>_key back_index)
            (map (\<lambda>\<beta>. fst (case old_inner \<beta> of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res_fut m i tp sats obs I opseq))
                 (back_index_all_\<beta> \<alpha>_key back_index)))"
    have look: "?ss' \<alpha>_key = Some (inn, opseq)"
      unfolding inn_def by (rule neg_compute_results_lookup_fut[where sats_seqs=sats_seqs and \<alpha>_key=\<alpha>_key and tp=tp and obs'=obs and I=I and mval=m and wmi=i, OF sq m\<alpha>])
    have inneq: "inner = inn" using look look' by simp
    have b_in: "\<beta>_key \<in> set (back_index_all_\<beta> \<alpha>_key back_index)"
    proof -
      have "inn \<beta>_key = Some sats" using inn' inneq by simp
      thus ?thesis unfolding inn_def by (metis map_of_SomeD set_zip_leftD)
    qed
    have inn_b: "inn \<beta>_key = Some (fst (case old_inner \<beta>_key of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res_fut m i tp sats obs I opseq))"
      unfolding inn_def using b_in by (simp add: map_of_zip_map)
    have sats_eq: "sats = fst (case old_inner \<beta>_key of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res_fut m i tp sats obs I opseq)"
      using inn' inneq inn_b by simp
    show "active_seq_maximal_fut proj (absent_below i ooov\<alpha>) \<beta>_key sats \<and> parked_seq_maximal_fut proj (absent_below i ooov\<alpha>) \<beta>_key sats"
    proof (cases "old_inner \<beta>_key")
      case None thus ?thesis using sats_eq by (simp add: active_seq_maximal_fut_def parked_seq_maximal_fut_def)
    next
      case (Some os)
      have p\<beta>: "\<alpha>_key = proj \<beta>_key" using vkey Some by (auto split: option.splits)
      have wfos: "wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key os" using vkey Some by (auto split: option.splits)
      have amos: "active_seq_maximal_fut proj (absent_below wm_\<alpha> ooov\<alpha>) \<beta>_key os" by (rule seqmax[rule_format, OF sq Some])
      have ivsub: "set opseq = {k. (proj \<beta>_key, k) \<in> ooov\<alpha> \<and> (m \<le> k \<or> \<not> (\<exists>j. (proj \<beta>_key, j) \<in> ooov\<alpha> \<and> k < j \<and> j < m))}" using vkey p\<beta> by auto
      have se: "sats = fst (neg_comp_res_fut m i tp os obs I opseq)" using sats_eq Some by simp
      show ?thesis unfolding se by (rule neg_comp_res_fut_seqmax_extend[OF wfos amos ivsub le mlew])
    qed
  qed
  show ?thesis using key by (auto simp: sats_maximal_fut_def)
qed

lemma anti_pseq_fn_sat_fut_seq_le:
  \<comment> \<open>the re-anchored seq is dominated by the old (extension grows DOWNWARD): keep cases are identities,
     the walk is \<le> seq s by run-completeness over the reach pseq.\<close>
  assumes runo: "\<forall>k\<in>{seq s ..< lowest_tp s}. (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>"
      and rinv: "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> (m \<le> k \<or> \<not> (\<exists>j. (proj v, j) \<in> ooov\<alpha> \<and> k < j \<and> j < m))}"
  shows "seq (anti_pseq_fn_sat_fut m i s pseq) \<le> seq s"
proof (cases "lowest_tp s < m \<or> i < lowest_tp s")
  case True thus ?thesis by (cases s) (simp add: anti_pseq_fn_sat_fut_def)
next
  case False
  hence lti: "lowest_tp s \<le> i" by auto
  have sf: "\<not> Suc (i - 1) < lowest_tp s" using lti by (cases i) auto
  have sq: "seq (anti_pseq_fn_sat_fut m i s pseq) = get_anti_sequence Temporal.Future pseq (lowest_tp s) (i - 1)"
    using False by (cases s) (simp add: anti_pseq_fn_sat_fut_def)
  have "get_anti_sequence Temporal.Future pseq (lowest_tp s) (i - 1) \<le> seq s"
  proof (rule get_anti_sequence_Future_complete[OF sf])
    fix k assume a: "seq s \<le> k" and b: "k < lowest_tp s"
    have "(proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>" using runo a b by auto
    hence "(proj v, k) \<notin> ooov\<alpha>" by (simp add: absent_below_def)
    thus "k \<notin> set pseq" using rinv by auto
  qed
  thus ?thesis using sq by simp
qed

lemma neg_comp_res_fut_out_extend:
  \<comment> \<open>Adv per-cell output = the FRONTIER-ADVANCE SEQ_fut delta (obs FIXED), Future dual of
     update_time_out_adv_gc@NegSince3069.  NEW side via the extend aggregate wf; OLD-witness kill splits
     m\<le>j (live \<Longrightarrow> input coverage \<Longrightarrow> filtered) vs j<m: the emitting piece's own witness either uses a
     genuinely-new absence point (anchor \<ge> wm_\<alpha> \<Longrightarrow> \<open>UNTIL_delta_wm_core\<close> + wmA forces m < mm, absurd) or
     its run is entirely below wm_\<alpha> (slot-agreement \<Longrightarrow> the witness already held at wm_\<alpha> \<Longrightarrow> input coverage
     via the source cell \<Longrightarrow> filtered).\<close>
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v sats"
      and amax:  "active_seq_maximal_fut proj (absent_below wm_\<alpha> ooov\<alpha>) v sats"
      and rinv:  "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> (m \<le> k \<or> \<not> (\<exists>j. (proj v, j) \<in> ooov\<alpha> \<and> k < j \<and> j < m))}"
      and le:    "wm_\<alpha> \<le> i"
      and mlew:  "m \<le> wm_\<alpha>"
      and wmA:   "0 < m \<Longrightarrow> m < wm_until_op I obs wm_\<alpha>"
  shows "set (snd (neg_comp_res_fut m i tp sats obs I pseq))
       = {mm. \<exists>j. (v, mm, j) \<in> SEQ_fut proj (absent_below i ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs mm j}
         - {mm. \<exists>j. (v, mm, j) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs mm j}"
proof -
  let ?mA = "map (\<lambda>s0. anti_pseq_fn_sat_fut m i s0 pseq) (active sats)"
  let ?mP = "map (\<lambda>sv. anti_pseq_fn_seq_fut i sv pseq) (parked sats)"
  define pseq_i' where "pseq_i' = filter (\<lambda>k. (proj v, k) \<notin> ooov\<alpha>) [0..<i]"
  have inv_i': "set pseq_i' = {k. (proj v, k) \<in> absent_below i ooov\<alpha>}"
    by (auto simp: pseq_i'_def absent_below_def)
  have dist_i': "distinct pseq_i'" by (simp add: pseq_i'_def)
  have nc: "neg_comp_res_fut m i tp sats obs I pseq = update_sats_time Temporal.Future (Sats ?mA ?mP) obs I"
    by (simp add: neg_comp_res_fut_def Let_def)
  have wf'_i: "wf_Sats_fut_live m proj I obs (absent_below i ooov\<alpha>) ooov\<beta> v (fst (update_sats_time Temporal.Future (Sats ?mA ?mP) obs I))"
    using wf_Sats_fut_live_neg_comp_res_extend[OF wfobs wf amax rinv le mlew, of tp] nc by simp
  have go1: "\<And>x. lowest_out (anti_pseq_fn_sat_fut m i x pseq) = lowest_out x"
    using anti_pseq_fn_sat_fut_geom by blast
  have go2: "\<And>x. highest_out (anti_pseq_fn_sat_fut m i x pseq) = highest_out x"
    using anti_pseq_fn_sat_fut_geom by blast
  have RAaout: "(\<Union>s\<in>set ?mA. {lowest_out s..highest_out s}) = (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
    by (auto simp: go1 go2)
  obtain prk unp out where sp: "split_on_opt_time_passive Temporal.Future ?mP [] [] [] obs I = (prk, unp, out)"
    by (cases "split_on_opt_time_passive Temporal.Future ?mP [] [] [] obs I") auto
  obtain kept upd out' where sa: "split_on_opt_time_active Temporal.Future ?mA [] [] [] obs I = (kept, upd, out')"
    by (cases "split_on_opt_time_active Temporal.Future ?mA [] [] [] obs I") auto
  obtain nact out'' where au: "apply_updates_list Temporal.Future kept (unp @ upd) [] = (nact, out'')"
    by (cases "apply_updates_list Temporal.Future kept (unp @ upd) []") auto
  have snd_eq: "snd (update_sats_time Temporal.Future (Sats ?mA ?mP) obs I)
      = filter (\<lambda>m. m \<notin> set (concat (map (\<lambda>s. [lowest_out s ..< highest_out s + 1]) ?mA))) (List.remdups (out @ out' @ out''))"
    using sp sa au by (simp add: update_sats_time_def Let_def)
  have nact_eq: "active (fst (update_sats_time Temporal.Future (Sats ?mA ?mP) obs I)) = nact"
    using sp sa au by (simp add: update_sats_time_def Let_def)
  have kc: "\<forall>a\<in>set kept. wf_Sat_fut proj I obs (absent_below i ooov\<alpha>) ooov\<beta> v a"
   and kc2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) kept"
   and kc4: "\<not> overlap kept Temporal.Future"
   and kc6: "\<forall>a\<in>set kept. sat_endpoints_ok_fut I obs a"
    using update_time_sats_kept_wf_fut_extend[OF wfobs wf amax rinv le mlew] sa by auto
  have uwf: "\<forall>x\<in>set (unp @ upd). wf_Sat_fut proj I obs (absent_below i ooov\<alpha>) ooov\<beta> v x \<and> sat_endpoints_ok_fut I obs x"
    using update_time_sats_updates_wf_fut_extend[OF wfobs wf amax rinv le mlew inv_i' dist_i'] sp sa by simp
  have aul_sub: "(\<Union>s\<in>set nact. {lowest_out s..highest_out s}) \<subseteq> (\<Union>s\<in>set kept. {lowest_out s..highest_out s}) \<union> (\<Union>s\<in>set (unp @ upd). {lowest_out s..highest_out s})"
    using apply_updates_list_reach_subset_fut[OF wfobs kc kc2 kc4 kc6 uwf] au by simp
  have kept_sub: "set kept \<subseteq> set ?mA" using split_active_old_subset_fut[of ?mA "[]" "[]" "[]" obs I] sa by simp
  have unp_out: "(\<Union>s\<in>set unp. {lowest_out s..highest_out s}) = set out"
  proof -
    have "set (snd (snd (split_on_opt_time_passive Temporal.Future ?mP [] [] [] obs I)))
        = (\<Union>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Future ?mP [] [] [] obs I))). {lowest_out s..highest_out s})"
      by (rule split_passive_out_unparked_gen_fut) simp
    thus ?thesis using sp by simp
  qed
  have act_bounds: "\<forall>s\<in>set ?mA. seq s \<le> lowest_out s \<and> lowest_out s \<le> highest_out s \<and> highest_out s \<le> highest_tp s"
  proof
    fix s assume "s \<in> set ?mA"
    then obtain s0 where s0: "s0 \<in> set (active sats)" and es: "s = anti_pseq_fn_sat_fut m i s0 pseq" by auto
    have wfs0: "wf_Sat_fut proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v s0" using s0 wf by (simp add: wf_Sats_fut_live_def)
    have pre0: "wf_Sat_pre Temporal.Future proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v s0" using wfs0 by (rule wf_Sat_fut_imp_pre)
    have b0: "seq s0 \<le> lowest_out s0 \<and> lowest_out s0 \<le> highest_out s0 \<and> highest_out s0 \<le> highest_tp s0"
      using pre0 by (auto simp: wf_Sat_pre_Future_unfold)
    have runo: "\<forall>k\<in>{seq s0 ..< lowest_tp s0}. (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>"
      using pre0 by (auto simp: wf_Sat_pre_Future_unfold)
    have nsle: "seq s \<le> seq s0" unfolding es by (rule anti_pseq_fn_sat_fut_seq_le[where proj=proj and v=v, OF runo rinv])
    have ls: "lowest_out s = lowest_out s0" "highest_out s = highest_out s0" "highest_tp s = highest_tp s0"
      unfolding es by (simp_all add: anti_pseq_fn_sat_fut_geom)
    show "seq s \<le> lowest_out s \<and> lowest_out s \<le> highest_out s \<and> highest_out s \<le> highest_tp s"
      unfolding ls using b0 nsle by (intro conjI; linarith)
  qed
  have upd_sub: "(\<Union>s\<in>set upd. {lowest_out s..highest_out s}) \<subseteq> (\<Union>s\<in>set ?mA. {lowest_out s..highest_out s}) \<union> set out'"
  proof -
    have "(\<Union>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Future ?mA [] [] [] obs I))). {lowest_out s..highest_out s})
        \<subseteq> (\<Union>s\<in>set ([]::Sat list). {lowest_out s..highest_out s}) \<union> (\<Union>s\<in>set ?mA. {lowest_out s..highest_out s})
          \<union> set (snd (snd (split_on_opt_time_active Temporal.Future ?mA [] [] [] obs I)))"
      by (rule split_active_upd_reach_fut[OF act_bounds])
    thus ?thesis using sa by simp
  qed
  have claimA: "(\<Union>s\<in>set nact. {lowest_out s..highest_out s})
      \<subseteq> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s}) \<union> set (out @ out' @ out'')"
  proof -
    have kS: "(\<Union>s\<in>set kept. {lowest_out s..highest_out s}) \<subseteq> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
      using kept_sub RAaout by auto
    have uS: "(\<Union>s\<in>set (unp @ upd). {lowest_out s..highest_out s}) \<subseteq> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s}) \<union> set (out @ out' @ out'')"
      using unp_out upd_sub RAaout by auto
    show ?thesis using aul_sub kS uS by blast
  qed
  have result_eq: "set (snd (neg_comp_res_fut m i tp sats obs I pseq)) = set (snd (update_sats_time Temporal.Future (Sats ?mA ?mP) obs I))"
    using nc by simp
  show ?thesis unfolding result_eq
  proof (rule equalityI)
    show "set (snd (update_sats_time Temporal.Future (Sats ?mA ?mP) obs I))
        \<subseteq> {mm. \<exists>j. (v, mm, j) \<in> SEQ_fut proj (absent_below i ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs mm j}
          - {mm. \<exists>j. (v, mm, j) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs mm j}"
    proof
      fix mm assume mm: "mm \<in> set (snd (update_sats_time Temporal.Future (Sats ?mA ?mP) obs I))"
      have mm_notoldregion: "mm \<notin> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
      proof -
        have "mm \<notin> set (concat (map (\<lambda>s. [lowest_out s ..< highest_out s + 1]) ?mA))"
          using mm unfolding snd_eq by auto
        hence "mm \<notin> (\<Union>s\<in>set ?mA. {lowest_out s..highest_out s})" by fastforce
        thus ?thesis using RAaout by blast
      qed
      have "mm \<in> (\<Union>s\<in>set (active (fst (update_sats_time Temporal.Future (Sats ?mA ?mP) obs I))). {lowest_out s..highest_out s})"
        using mm update_sats_time_out_sound_fut[of "Sats ?mA ?mP" obs I] by blast
      then obtain s where s: "s \<in> set (active (fst (update_sats_time Temporal.Future (Sats ?mA ?mP) obs I)))" and mms: "mm \<in> {lowest_out s..highest_out s}" by blast
      have mm_newfull: "\<exists>j. (v, mm, j) \<in> SEQ_fut proj (absent_below i ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs mm j"
        using active_out_imp_seq_gc_fut[OF wf'_i s] mms by auto
      have mm_notoldfull: "\<not> (\<exists>j. (v, mm, j) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs mm j)"
      proof
        assume "\<exists>j. (v, mm, j) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs mm j"
        then obtain j where jseq: "(v, mm, j) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta>" and jqual: "tp_qualifies I obs mm j" by blast
        have jmm: "mm \<le> j" using jseq by (simp add: SEQ_fut_def)
        have jbeta: "(v, j) \<in> ooov\<beta>" using jseq by (simp add: SEQ_fut_def)
        show False
        proof (cases "m \<le> j")
          case True
          have jseqB: "(v, mm, j) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j}"
            using jseq jbeta True by (auto simp: SEQ_fut_def)
          have "mm \<in> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
            using seq_imp_active_out_gc_fut[OF wf jseqB jqual] by auto
          with mm_notoldregion show False by blast
        next
          case False
          hence jm: "j < m" by simp
          have mpos: "0 < m" using jm by linarith
          have mmm: "mm < m" using jmm jm by linarith
          have s_nact: "s \<in> set nact" using s nact_eq by simp
          have mm_nact: "mm \<in> (\<Union>s\<in>set nact. {lowest_out s..highest_out s})" using s_nact mms by blast
          have "mm \<in> (\<Union>s\<in>set kept. {lowest_out s..highest_out s}) \<union> (\<Union>s\<in>set (unp @ upd). {lowest_out s..highest_out s})"
            using mm_nact aul_sub by blast
          hence "mm \<in> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
          proof
            assume "mm \<in> (\<Union>s\<in>set kept. {lowest_out s..highest_out s})"
            then obtain sk where sk: "sk \<in> set kept" and mmk: "mm \<in> {lowest_out sk..highest_out sk}" by blast
            have "mm \<in> (\<Union>s\<in>set ?mA. {lowest_out s..highest_out s})" using sk kept_sub mmk by blast
            thus ?thesis using RAaout by blast
          next
            assume "mm \<in> (\<Union>s\<in>set (unp @ upd). {lowest_out s..highest_out s})"
            then obtain s0 where s0: "s0 \<in> set (unp @ upd)" and mms0: "mm \<in> {lowest_out s0..highest_out s0}" by blast
            have wfs0: "wf_Sat_fut proj I obs (absent_below i ooov\<alpha>) ooov\<beta> v s0" using s0 uwf by simp
            have reg0: "{lowest_out s0..highest_out s0} =
                {q. \<exists>j'. (v, q, j') \<in> SEQ_fut proj (absent_below i ooov\<alpha>) ooov\<beta> \<and> lowest_tp s0 \<le> j' \<and> j' \<le> highest_tp s0 \<and> tp_qualifies I obs q j'}"
              using wfs0 by (simp add: wf_Sat_fut_def)
            from mms0 reg0 obtain j0 where j0seq: "(v, mm, j0) \<in> SEQ_fut proj (absent_below i ooov\<alpha>) ooov\<beta>"
              and j0lo: "lowest_tp s0 \<le> j0" and j0hi: "j0 \<le> highest_tp s0" and j0q: "tp_qualifies I obs mm j0" by auto
            have j0mm: "mm \<le> j0" and j0run: "\<forall>k\<in>{mm..<j0}. (proj v, k) \<in> absent_below i ooov\<alpha>"
              and j0beta: "(v, j0) \<in> ooov\<beta>" using j0seq by (auto simp: SEQ_fut_def)
            show ?thesis
            proof (cases "\<exists>k\<in>{mm..<j0}. wm_\<alpha> \<le> k")
              case True
              then obtain k where kmj: "k \<in> {mm..<j0}" and kf: "wm_\<alpha> \<le> k" by blast
              have w0j0: "wm_\<alpha> \<le> j0" using kmj kf by auto
              have "wm_until_op I obs wm_\<alpha> \<le> mm" by (rule UNTIL_delta_wm_core[OF wfobs j0mm w0j0 j0q])
              hence "m < mm" using wmA[OF mpos] by linarith
              thus ?thesis using mmm by linarith
            next
              case False
              hence allk: "\<forall>k\<in>{mm..<j0}. k < wm_\<alpha>" by auto
              have j0seqW: "(v, mm, j0) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta>"
                using j0seq allk by (auto simp: SEQ_fut_def absent_below_def)
              show ?thesis
              proof (cases "s0 \<in> set upd")
                case True
                have "s0 \<in> set (fst (split_on_opt_time_active Temporal.Future ?mA [] [] [] obs I))
                          \<union> set (fst (snd (split_on_opt_time_active Temporal.Future ?mA [] [] [] obs I)))"
                  using True sa by simp
                hence "s0 \<in> (\<lambda>e. if new_output_fut e (qual_band_fut I obs (lowest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                                    \<or> new_output_fut e (qual_band_fut I obs (highest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                                then fst (update_sat Temporal.Future e (qual_band_fut I obs (lowest_tp e) (Ranges.Range (seq e) (highest_tp e)))
                                                                    (qual_band_fut I obs (highest_tp e) (Ranges.Range (seq e) (highest_tp e))))
                                else e) ` set ?mA"
                  using split_active_set_fut[of ?mA "[]" "[]" "[]" obs I] by auto
                then obtain a where aM: "a \<in> set ?mA"
                  and seqa: "s0 = (if new_output_fut a (qual_band_fut I obs (lowest_tp a) (Ranges.Range (seq a) (highest_tp a)))
                                     \<or> new_output_fut a (qual_band_fut I obs (highest_tp a) (Ranges.Range (seq a) (highest_tp a)))
                                   then fst (update_sat Temporal.Future a (qual_band_fut I obs (lowest_tp a) (Ranges.Range (seq a) (highest_tp a)))
                                                                          (qual_band_fut I obs (highest_tp a) (Ranges.Range (seq a) (highest_tp a)))) else a)"
                  by blast
                from aM obtain a0 where a0: "a0 \<in> set (active sats)" and ea: "a = anti_pseq_fn_sat_fut m i a0 pseq" by auto
                have alo: "lowest_tp s0 = lowest_tp a0" and ahi: "highest_tp s0 = highest_tp a0"
                  using seqa ea by (auto simp: update_sat_geom anti_pseq_fn_sat_fut_geom split: if_splits)
                have wfa0: "wf_Sat_fut proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v a0" using a0 wf by (simp add: wf_Sats_fut_live_def)
                have rega0: "{lowest_out a0..highest_out a0} =
                    {q. \<exists>j'. (v, q, j') \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<and> lowest_tp a0 \<le> j' \<and> j' \<le> highest_tp a0 \<and> tp_qualifies I obs q j'}"
                  using wfa0 by (simp add: wf_Sat_fut_def)
                have "mm \<in> {lowest_out a0..highest_out a0}" using j0seqW j0lo j0hi j0q rega0 alo ahi by auto
                thus ?thesis using a0 by blast
              next
                case False
                hence s0unp: "s0 \<in> set unp" using s0 by simp
                have s0fs: "s0 \<in> set (fst (snd (split_on_opt_time_passive Temporal.Future ?mP [] [] [] obs I)))"
                  using s0unp by (simp add: sp)
                obtain source ov where source: "source \<in> set ?mP"
                  and cs: "compute_sat Temporal.Future (beta_tp source) I obs [sequence source ..< Suc (beta_tp source)] = (Inr s0, ov)"
                  using s0fs split_passive_new_set_fut[of ?mP "[]" "[]" "[]" obs I] by auto
                from source obtain source0 where source0: "source0 \<in> set (parked sats)" and eso: "source = anti_pseq_fn_seq_fut i source0 pseq" by auto
                have htp: "highest_tp s0 = beta_tp source" and ltp: "lowest_tp s0 = beta_tp source"
                  using compute_sat_Inr_shape_fut[OF cs] by simp_all
                have bts: "beta_tp source = beta_tp source0" using eso by (simp add: anti_pseq_fn_seq_fut_geom)
                have j0eq: "j0 = beta_tp source0" using j0lo j0hi ltp htp bts by simp
                have mj0: "m \<le> j0" using source0 j0eq wf by (simp add: wf_Sats_fut_live_def)
                have jseqB0: "(v, mm, j0) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j}"
                  using j0seqW j0beta mj0 by (auto simp: SEQ_fut_def)
                show ?thesis using seq_imp_active_out_gc_fut[OF wf jseqB0 j0q] by auto
              qed
            qed
          qed
          with mm_notoldregion show False by blast
        qed
      qed
      show "mm \<in> {mm. \<exists>j. (v, mm, j) \<in> SEQ_fut proj (absent_below i ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs mm j}
                - {mm. \<exists>j. (v, mm, j) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs mm j}"
        using mm_newfull mm_notoldfull by blast
    qed
  next
    show "{mm. \<exists>j. (v, mm, j) \<in> SEQ_fut proj (absent_below i ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs mm j}
          - {mm. \<exists>j. (v, mm, j) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs mm j}
        \<subseteq> set (snd (update_sats_time Temporal.Future (Sats ?mA ?mP) obs I))"
    proof
      fix mm assume "mm \<in> {mm. \<exists>j. (v, mm, j) \<in> SEQ_fut proj (absent_below i ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs mm j}
                      - {mm. \<exists>j. (v, mm, j) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs mm j}"
      hence mmnew: "\<exists>j. (v, mm, j) \<in> SEQ_fut proj (absent_below i ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs mm j"
        and mmnotold: "\<not> (\<exists>j. (v, mm, j) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs mm j)" by auto
      from mmnew obtain j where jseq: "(v, mm, j) \<in> SEQ_fut proj (absent_below i ooov\<alpha>) ooov\<beta>" and jqual: "tp_qualifies I obs mm j" by blast
      have jmm: "mm \<le> j" and jbeta: "(v, j) \<in> ooov\<beta>"
        and jrun: "\<forall>k\<in>{mm..<j}. (proj v, k) \<in> absent_below i ooov\<alpha>" using jseq by (auto simp: SEQ_fut_def)
      have exk: "\<exists>k\<in>{mm..<j}. wm_\<alpha> \<le> k"
      proof (rule ccontr)
        assume "\<not> (\<exists>k\<in>{mm..<j}. wm_\<alpha> \<le> k)"
        hence "\<forall>k\<in>{mm..<j}. k < wm_\<alpha>" by auto
        hence "(v, mm, j) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta>"
          using jseq by (auto simp: SEQ_fut_def absent_below_def)
        thus False using jqual mmnotold by blast
      qed
      have mgej: "m \<le> j"
      proof -
        from exk obtain k where "k \<in> {mm..<j}" and "wm_\<alpha> \<le> k" by blast
        hence "wm_\<alpha> < j" by auto
        thus ?thesis using mlew by linarith
      qed
      have jseqB: "(v, mm, j) \<in> SEQ_fut proj (absent_below i ooov\<alpha>) {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j}"
        using jseq jbeta mgej by (auto simp: SEQ_fut_def)
      have mm_newregion: "mm \<in> (\<Union>s\<in>set nact. {lowest_out s..highest_out s})"
        using seq_imp_active_out_gc_fut[OF wf'_i jseqB jqual] nact_eq by auto
      have mm_notoldregion: "mm \<notin> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
      proof
        assume "mm \<in> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
        then obtain s where s: "s \<in> set (active sats)" and mms: "mm \<in> {lowest_out s..highest_out s}" by blast
        have "\<exists>j. (v, mm, j) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs mm j"
          using active_out_imp_seq_gc_fut[OF wf s] mms by auto
        with mmnotold show False by blast
      qed
      have "mm \<in> set (out @ out' @ out'')" using mm_newregion claimA mm_notoldregion by blast
      moreover have "mm \<notin> set (concat (map (\<lambda>s. [lowest_out s ..< highest_out s + 1]) ?mA))"
        using mm_notoldregion RAaout by fastforce
      ultimately show "mm \<in> set (snd (update_sats_time Temporal.Future (Sats ?mA ?mP) obs I))" using snd_eq by auto
    qed
  qed
qed

lemma neg_compute_results_out_adv_gc_fut:
  \<comment> \<open>Adv aggregate output = NEGUNTIL frontier-advance delta (obs FIXED), Future dual of
     neg_compute_results_out_adv_gc@NegSince3406: per-cell = \<open>neg_comp_res_fut_out_extend\<close>; a nonempty
     \<open>D w\<close> has every witness using a genuinely-new absence point, so its anchor is \<ge> m and LIVEB
     supplies a cell.\<close>
  assumes wf: "wf_negi_gc Temporal.Future m wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
      and seqmax: "\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow> active_seq_maximal_fut proj (absent_below wm_\<alpha> ooov\<alpha>) \<beta>_key sats"
      and le:   "wm_\<alpha> \<le> i"
      and mlew: "m \<le> wm_\<alpha>"
      and wmA:  "0 < m \<Longrightarrow> m < wm_until_op I obs wm_\<alpha>"
  shows "set (List.maps (\<lambda>(w, is). map (\<lambda>mm. output.Val mm w) is) (snd (neg_compute_results_fut m i tp obs I back_index sats_seqs)))
       = (\<lambda>(w, mm). output.Val mm w) ` (NEGUNTIL I obs attrs i ooov\<alpha> ooov\<beta> - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)"
proof -
  from wf[unfolded wf_negi_gc_def]
  have S3: "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)" and Sobs: "wf_obs_seq obs"
   and S5: "attrs 1 = fv_tra \<alpha>" and S6: "attrs 2 = fv_tra \<beta>"
   and BI4: "distinct (back_index_all_\<alpha> back_index)" by auto
  from wf[unfolded wf_negi_gc_Future_unfold] have SATS: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> i < j \<and> j < m))})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> i < j \<and> j < m))} = {}" by meson
  from wf[unfolded wf_negi_gc_Future_unfold] have LIVEB: "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> m \<le> j \<longrightarrow> (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats)" by meson
  have pj: "perm_tuple (attrs 2) (attrs 1) = proj" using S3 S5 S6 by simp
  have ns: "\<And>w mm \<alpha>f. ((w, mm) \<in> NEGUNTIL I obs attrs \<alpha>f ooov\<alpha> ooov\<beta>)
        = (\<exists>j. (w, mm, j) \<in> SEQ_fut proj (absent_below \<alpha>f ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs mm j)"
    by (auto simp: NEGUNTIL_def SEQ_fut_def absent_below_def pj)
  define D where "D = (\<lambda>w. {mm. \<exists>j. (w, mm, j) \<in> SEQ_fut proj (absent_below i ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs mm j}
                          - {mm. \<exists>j. (w, mm, j) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs mm j})"
  have Dchar: "\<And>w mm. (mm \<in> D w) = ((w, mm) \<in> NEGUNTIL I obs attrs i ooov\<alpha> ooov\<beta> - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)"
    unfolding D_def using ns by auto
  have covb: "\<And>w mm. (w, mm) \<in> NEGUNTIL I obs attrs i ooov\<alpha> ooov\<beta> - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta> \<Longrightarrow> w \<in> fst ` ooov\<beta>"
  proof -
    fix w mm assume "(w, mm) \<in> NEGUNTIL I obs attrs i ooov\<alpha> ooov\<beta> - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>"
    hence "(w, mm) \<in> NEGUNTIL I obs attrs i ooov\<alpha> ooov\<beta>" by auto
    then obtain j where "(w, mm, j) \<in> SEQ_fut proj (absent_below i ooov\<alpha>) ooov\<beta>" using ns by blast
    thus "w \<in> fst ` ooov\<beta>" by (force simp: SEQ_fut_def image_iff)
  qed
  have RHS_eq: "(\<lambda>(w, mm). output.Val mm w) ` (NEGUNTIL I obs attrs i ooov\<alpha> ooov\<beta> - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)
      = (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>mm. output.Val mm w) ` (D w))"
  proof (rule set_eqI, rule iffI)
    fix x assume "x \<in> (\<lambda>(w, mm). output.Val mm w) ` (NEGUNTIL I obs attrs i ooov\<alpha> ooov\<beta> - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)"
    then obtain w mm where xwm: "x = output.Val mm w" and d: "(w, mm) \<in> NEGUNTIL I obs attrs i ooov\<alpha> ooov\<beta> - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>" by auto
    have "w \<in> fst ` ooov\<beta>" using d covb by blast
    moreover have "mm \<in> D w" using d by (simp add: Dchar)
    ultimately show "x \<in> (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>mm. output.Val mm w) ` (D w))" using xwm by auto
  next
    fix x assume "x \<in> (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>mm. output.Val mm w) ` (D w))"
    then obtain w mm where mD: "mm \<in> D w" and xwm: "x = output.Val mm w" by blast
    hence "(w, mm) \<in> NEGUNTIL I obs attrs i ooov\<alpha> ooov\<beta> - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>" by (simp add: Dchar)
    thus "x \<in> (\<lambda>(w, mm). output.Val mm w) ` (NEGUNTIL I obs attrs i ooov\<alpha> ooov\<beta> - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)" using xwm by auto
  qed
  have nn: "\<And>\<alpha>k. \<alpha>k \<in> set (back_index_all_\<alpha> back_index) \<Longrightarrow> \<exists>inner pseq. sats_seqs \<alpha>k = Some (inner, pseq)"
  proof -
    fix \<alpha>k assume "\<alpha>k \<in> set (back_index_all_\<alpha> back_index)"
    hence "\<alpha>k \<in> fst ` set back_index" by (simp add: set_back_index_all_\<alpha>)
    hence "sats_seqs \<alpha>k \<noteq> None" using SATS[rule_format, of \<alpha>k undefined] by (cases "sats_seqs \<alpha>k") auto
    thus "\<exists>inner pseq. sats_seqs \<alpha>k = Some (inner, pseq)" by auto
  qed
  have outp_eq: "snd (neg_compute_results_fut m i tp obs I back_index sats_seqs)
      = concat (map (\<lambda>\<alpha>k. case sats_seqs \<alpha>k of None \<Rightarrow> [] | Some (inner, pseq) \<Rightarrow>
                  zip (back_index_all_\<beta> \<alpha>k back_index)
                      (map (\<lambda>\<beta>k. snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res_fut m i tp sats obs I pseq))
                           (back_index_all_\<beta> \<alpha>k back_index)))
            (back_index_all_\<alpha> back_index))"
    unfolding neg_compute_results_fut_def Let_def prod.sel map_map
    apply (rule arg_cong[where f=concat])
    apply (rule map_cong[OF refl])
    apply (frule nn, elim exE)
    apply (simp add: comp_def)
    done
  have perw: "\<And>\<alpha>k \<beta>k inner pseq sats. sats_seqs \<alpha>k = Some (inner, pseq) \<Longrightarrow> inner \<beta>k = Some sats \<Longrightarrow>
        set (snd (neg_comp_res_fut m i tp sats obs I pseq)) = D \<beta>k"
  proof -
    fix \<alpha>k \<beta>k inner pseq sats assume sq: "sats_seqs \<alpha>k = Some (inner, pseq)" and bs: "inner \<beta>k = Some sats"
    have vkey: "distinct pseq \<and> (case inner \<beta>k of
        Some sats \<Rightarrow> \<beta>k \<in> fst ` ooov\<beta> \<and> \<alpha>k = proj \<beta>k \<and> wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>k sats
      | None \<Rightarrow> True) \<and> \<alpha>k \<in> fst ` set back_index \<and> set (back_index_all_\<beta> \<alpha>k back_index) = dom inner \<and> (set pseq = {i. (\<alpha>k, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>k, j) \<in> ooov\<alpha> \<and> i < j \<and> j < m))})"
      using SATS[rule_format, of \<alpha>k \<beta>k] sq bs by auto
    have wfs: "wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>k sats" using vkey bs by (auto split: option.splits)
    have p\<beta>: "\<alpha>k = proj \<beta>k" using vkey bs by (auto split: option.splits)
    have ivsub: "set pseq = {k. (proj \<beta>k, k) \<in> ooov\<alpha> \<and> (m \<le> k \<or> \<not> (\<exists>j. (proj \<beta>k, j) \<in> ooov\<alpha> \<and> k < j \<and> j < m))}" using vkey p\<beta> by auto
    have sm: "active_seq_maximal_fut proj (absent_below wm_\<alpha> ooov\<alpha>) \<beta>k sats" by (rule seqmax[rule_format, OF sq bs])
    show "set (snd (neg_comp_res_fut m i tp sats obs I pseq)) = D \<beta>k"
      unfolding D_def by (rule neg_comp_res_fut_out_extend[OF Sobs wfs sm ivsub le mlew wmA])
  qed
  have lhs_eq: "set (List.maps (\<lambda>(w, is). map (\<lambda>mm. output.Val mm w) is) (snd (neg_compute_results_fut m i tp obs I back_index sats_seqs)))
      = (\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index). \<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index).
           (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. output.Val mm \<beta>k) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res_fut m i tp sats obs I pseq)) | None \<Rightarrow> {}))"
  proof -
    have "set (List.maps (\<lambda>(w, is). map (\<lambda>mm. output.Val mm w) is) (snd (neg_compute_results_fut m i tp obs I back_index sats_seqs)))
        = (\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index). set (List.maps (\<lambda>(w, is). map (\<lambda>mm. output.Val mm w) is) (case sats_seqs \<alpha>k of None \<Rightarrow> [] | Some (inner, pseq) \<Rightarrow> zip (back_index_all_\<beta> \<alpha>k back_index) (map (\<lambda>\<beta>k. snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res_fut m i tp sats obs I pseq)) (back_index_all_\<beta> \<alpha>k back_index)))))"
      unfolding outp_eq maps_concat by (simp add: image_image)
    also have "... = (\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index). \<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index). (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. output.Val mm \<beta>k) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res_fut m i tp sats obs I pseq)) | None \<Rightarrow> {}))"
    proof (rule SUP_cong[OF refl])
      fix \<alpha>k assume "\<alpha>k \<in> set (back_index_all_\<alpha> back_index)"
      show "set (List.maps (\<lambda>(w, is). map (\<lambda>mm. output.Val mm w) is) (case sats_seqs \<alpha>k of None \<Rightarrow> [] | Some (inner, pseq) \<Rightarrow> zip (back_index_all_\<beta> \<alpha>k back_index) (map (\<lambda>\<beta>k. snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res_fut m i tp sats obs I pseq)) (back_index_all_\<beta> \<alpha>k back_index))))
          = (\<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index). (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. output.Val mm \<beta>k) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res_fut m i tp sats obs I pseq)) | None \<Rightarrow> {}))"
      proof (cases "sats_seqs \<alpha>k")
        case None thus ?thesis by simp
      next
        case (Some ip)
        obtain inner pseq where ip: "ip = (inner, pseq)" by fastforce
        have "set (List.maps (\<lambda>(w, is). map (\<lambda>mm. output.Val mm w) is) (zip (back_index_all_\<beta> \<alpha>k back_index) (map (\<lambda>\<beta>k. snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res_fut m i tp sats obs I pseq)) (back_index_all_\<beta> \<alpha>k back_index))))
            = (\<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index). (\<lambda>mm. output.Val mm \<beta>k) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res_fut m i tp sats obs I pseq)))"
          by (rule set_maps_zip_map[where g=\<open>\<lambda>w mm. output.Val mm w\<close> and h=\<open>\<lambda>\<beta>k. snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res_fut m i tp sats obs I pseq)\<close>])
        thus ?thesis unfolding Some ip by simp
      qed
    qed
    finally show ?thesis .
  qed
  have lhsD: "(\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index). \<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index).
           (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. output.Val mm \<beta>k) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res_fut m i tp sats obs I pseq)) | None \<Rightarrow> {}))
      = (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>mm. output.Val mm w) ` (D w))"
  proof (rule set_eqI, rule iffI)
    fix x assume "x \<in> (\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index). \<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index).
           (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. output.Val mm \<beta>k) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res_fut m i tp sats obs I pseq)) | None \<Rightarrow> {}))"
    then obtain \<alpha>k \<beta>k where ak: "\<alpha>k \<in> set (back_index_all_\<alpha> back_index)" and bk: "\<beta>k \<in> set (back_index_all_\<beta> \<alpha>k back_index)"
      and xin: "x \<in> (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. output.Val mm \<beta>k) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res_fut m i tp sats obs I pseq)) | None \<Rightarrow> {})" by blast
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
    have m0new: "\<exists>j. (w, m0, j) \<in> SEQ_fut proj (absent_below i ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs m0 j"
      and m0notold: "\<not> (\<exists>j. (w, m0, j) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs m0 j)"
      using m0D unfolding D_def by auto
    from m0new obtain j where jseq: "(w, m0, j) \<in> SEQ_fut proj (absent_below i ooov\<alpha>) ooov\<beta>" and jqual: "tp_qualifies I obs m0 j" by blast
    have jm0: "m0 \<le> j" using jseq by (simp add: SEQ_fut_def)
    have exk: "\<exists>k\<in>{m0..<j}. wm_\<alpha> \<le> k"
    proof (rule ccontr)
      assume "\<not> (\<exists>k\<in>{m0..<j}. wm_\<alpha> \<le> k)"
      hence "\<forall>k\<in>{m0..<j}. k < wm_\<alpha>" by auto
      hence "(w, m0, j) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta>"
        using jseq by (auto simp: SEQ_fut_def absent_below_def)
      thus False using jqual m0notold by blast
    qed
    have mj: "m \<le> j"
    proof -
      from exk obtain k where "k \<in> {m0..<j}" and "wm_\<alpha> \<le> k" by blast
      hence "wm_\<alpha> < j" by auto
      thus ?thesis using mlew by linarith
    qed
    have jbeta: "(w, j) \<in> ooov\<beta>" using jseq by (simp add: SEQ_fut_def)
    then obtain inner pseq sats where sq: "sats_seqs (proj w) = Some (inner, pseq)" and bs: "inner w = Some sats" using LIVEB mj by blast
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
    have xup: "x \<in> (\<lambda>mm. output.Val mm w) ` set (snd (neg_comp_res_fut m i tp sats obs I pseq))"
      using m0D perw[OF sq bs] xwm by simp
    have xcase: "x \<in> (case sats_seqs (proj w) of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. output.Val mm w) ` set (snd (case inner w of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res_fut m i tp sats obs I pseq)) | None \<Rightarrow> {})"
      using xup sq bs by simp
    show "x \<in> (\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index). \<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index).
           (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. output.Val mm \<beta>k) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res_fut m i tp sats obs I pseq)) | None \<Rightarrow> {}))"
      using akbi wbk xcase by blast
  qed
  show ?thesis unfolding lhs_eq lhsD by (rule RHS_eq[symmetric])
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
proof (cases "k = 1")
  case True
  \<comment> \<open>k=1 EXTEND+CLEAN: extend via the Adv mapping-level trio (wf_negi_gc_neg_compute_results_adv_fut /
     negsats_maximal_neg_compute_results_adv_gc_fut / neg_compute_results_out_adv_gc_fut over the extend
     hearts), then clean at the advanced watermark via clean_up_temporal_preserves_wf_negi_gc_fut.\<close>
  have S1: "f 1 = wm_\<alpha>" and S2: "f 2 = wm_\<beta>" and Sobs: "wf_obs_seq obs"
    using wf[unfolded wf_negi_gc_def] by blast+
  have ne21: "(2::2) \<noteq> 1" using enum_distinct[where 'a=2] unfolding enum_2' by simp
  have le1: "wm_\<alpha> \<le> i" using wm_gt True by (simp add: less_imp_le)
  have seqmaxA: "\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow> active_seq_maximal_fut proj (absent_below wm_\<alpha> ooov\<alpha>) \<beta>_key sats"
    using sm unfolding sats_maximal_fut_def by blast
  have minle: "min wm_\<alpha> wm_\<beta> \<le> wm_\<alpha>" by simp
  have wle: "wm_until_op I obs (min wm_\<alpha> wm_\<beta>) \<le> min wm_\<alpha> wm_\<beta>" by (rule wm_until_op_le_arg[OF Sobs])
  have mlew: "wm_until_op I obs (min wm_\<alpha> wm_\<beta>) - 1 \<le> wm_\<alpha>" using wle minle by linarith
  have wmono\<alpha>: "wm_until_op I obs (min wm_\<alpha> wm_\<beta>) \<le> wm_until_op I obs wm_\<alpha>"
    by (rule wm_until_op_mono[OF Sobs]) simp
  have wmA: "0 < wm_until_op I obs (min wm_\<alpha> wm_\<beta>) - 1 \<Longrightarrow> wm_until_op I obs (min wm_\<alpha> wm_\<beta>) - 1 < wm_until_op I obs wm_\<alpha>"
    using wmono\<alpha> by linarith
  obtain ss1 outp where it1: "neg_compute_results_fut (wm_until_op I obs (min (f 1) (f 2)) - 1) i i obs I back_index sats_seqs = (ss1, outp)"
    by (cases "neg_compute_results_fut (wm_until_op I obs (min (f 1) (f 2)) - 1) i i obs I back_index sats_seqs") auto
  obtain bi'' ss'' where it2: "clean_up_temporal_fut_reach (wm_until_op I obs (min i wm_\<beta>) - 1) I obs back_index ss1 = (bi'', ss'')"
    by (cases "clean_up_temporal_fut_reach (wm_until_op I obs (min i wm_\<beta>) - 1) I obs back_index ss1") auto
  let ?vout = "List.maps (\<lambda>(v, is). map (\<lambda>j. output.Val j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) outp"
  have Meq: "M = neg_until_op (f(k := i)) proj I obs attrs bi'' ss''"
  proof -
    have "snd (step (neg_until_op f proj I obs attrs back_index sats_seqs) (input.Adv k i)) = neg_until_op (f(k := i)) proj I obs attrs bi'' ss''"
      using it1 it2 True ne21 S2 by (simp add: Let_def case_prod_beta)
    thus ?thesis using st by simp
  qed
  have outlist: "out = ?vout @ (if wm_until_op I obs (min (f 1) (f 2)) < wm_until_op I obs (min i wm_\<beta>) then [output.Adv (wm_until_op I obs (min i wm_\<beta>))] else [])"
  proof (cases "wm_until_op I obs (min (f 1) (f 2)) < wm_until_op I obs (min i wm_\<beta>)")
    case True2: True
    have "out = ?vout @ [output.Adv (wm_until_op I obs (min i wm_\<beta>))]"
      using st it1 it2 True ne21 S2 True2 by (auto simp: Let_def case_prod_beta)
    thus ?thesis using True2 by simp
  next
    case False2: False
    have "out = ?vout" using st it1 it2 True ne21 S2 False2 by (auto simp: Let_def case_prod_beta)
    thus ?thesis using False2 by simp
  qed
  have e1: "ss1 = fst (neg_compute_results_fut (wm_until_op I obs (min wm_\<alpha> wm_\<beta>) - 1) i i obs I back_index sats_seqs)"
    using it1 S1 S2 by simp
  have op: "outp = snd (neg_compute_results_fut (wm_until_op I obs (min wm_\<alpha> wm_\<beta>) - 1) i i obs I back_index sats_seqs)"
    using it1 S1 S2 by simp
  have wfE: "wf_negi_gc Temporal.Future (wm_until_op I obs (min wm_\<alpha> wm_\<beta>) - 1) i wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> (f(1 := i)) proj I obs attrs back_index ss1"
    unfolding e1 by (rule wf_negi_gc_neg_compute_results_adv_fut[OF wf seqmaxA le1 mlew])
  have sm1: "sats_maximal_fut proj (absent_below i ooov\<alpha>) ss1"
    unfolding e1 by (rule negsats_maximal_neg_compute_results_adv_gc_fut[OF wf seqmaxA le1 mlew])
  have wmmono: "wm_until_op I obs (min wm_\<alpha> wm_\<beta>) \<le> wm_until_op I obs (min i wm_\<beta>)"
    by (rule wm_until_op_mono[OF Sobs]) (use le1 in \<open>auto simp: min_le_iff_disj\<close>)
  have leC: "wm_until_op I obs (min wm_\<alpha> wm_\<beta>) - 1 \<le> wm_until_op I obs (min i wm_\<beta>) - 1"
    using wmmono by simp
  have wfC: "wf_negi_gc Temporal.Future (wm_until_op I obs (min i wm_\<beta>) - 1) i wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> (f(1 := i)) proj I obs attrs bi'' ss''"
    by (rule clean_up_temporal_preserves_wf_negi_gc_fut[OF wfE it2[symmetric] leC])
  have sm'': "sats_maximal_fut proj (absent_below i ooov\<alpha>) ss''"
    by (rule clean_up_temporal_preserves_sats_maximal_fut[OF it2 sm1])
  have outset0: "set (List.maps (\<lambda>(w, is). map (\<lambda>mm. output.Val mm w) is) outp)
            = (\<lambda>(w, mm). output.Val mm w) ` (NEGUNTIL I obs attrs i ooov\<alpha> ooov\<beta> - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)"
    unfolding op by (rule neg_compute_results_out_adv_gc_fut[OF wf seqmaxA le1 mlew wmA])
  have base: "(\<lambda>(w, mm). output.Val mm w) ` {(w, mm). \<exists>is. (w, is) \<in> set outp \<and> mm \<in> set is}
            = (\<lambda>(w, mm). output.Val mm w) ` (NEGUNTIL I obs attrs i ooov\<alpha> ooov\<beta> - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)"
    using outset0 unfolding maps_Val_set[of "\<lambda>x. x"] by simp
  hence PD: "{(w, mm). \<exists>is. (w, is) \<in> set outp \<and> mm \<in> set is}
           = NEGUNTIL I obs attrs i ooov\<alpha> ooov\<beta> - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>"
    by (simp add: Val_image_eq_iff)
  have setvout: "set ?vout = (\<lambda>(v, mm). output.Val mm (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) ` (NEGUNTIL I obs attrs i ooov\<alpha> ooov\<beta> - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)"
    unfolding maps_Val_set PD ..
  show ?thesis
  proof (intro exI[where x=bi''] exI[where x=ss''] exI[where x="?vout"] conjI)
    show "M = neg_until_op (f(k := i)) proj I obs attrs bi'' ss''" by (rule Meq)
    show "wf_negi_gc Temporal.Future (wm_until_op I obs (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>)) - 1) (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>) ooov\<alpha> ooov\<beta> \<alpha> \<beta> (f(k := i)) proj I obs attrs bi'' ss''"
      using wfC True by simp
    show "sats_maximal_fut proj (absent_below (if k = 1 then i else wm_\<alpha>) ooov\<alpha>) ss''" using sm'' True by simp
    show "out = ?vout @ (if wm_until_op I obs (min wm_\<alpha> wm_\<beta>) < wm_until_op I obs (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>)) then [output.Adv (wm_until_op I obs (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>)))] else [])"
      using outlist True S1 S2 by simp
    show "set ?vout = (\<lambda>(v, mm). output.Val mm (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) ` (NEGUNTIL I obs attrs (if k = 1 then i else wm_\<alpha>) ooov\<alpha> ooov\<beta> - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)"
      using setvout True by simp
    show "\<forall>x\<in>set ?vout. \<exists>e w. x = output.Val e w" using setvout by auto
  qed
next
  case False
  hence k2: "k = 2" by (rule not1_2_eq_2)
  have S1: "f 1 = wm_\<alpha>" and S2: "f 2 = wm_\<beta>" and Sobs: "wf_obs_seq obs"
    using wf[unfolded wf_negi_gc_def] by blast+
  have ne21: "(2::2) \<noteq> 1" using enum_distinct[where 'a=2] unfolding enum_2' by simp
  have le2: "wm_\<beta> \<le> i" using wm_gt False by (simp add: less_imp_le)
  obtain bi'' ss'' where it2: "clean_up_temporal_fut_reach (wm_until_op I obs (min wm_\<alpha> i) - 1) I obs back_index sats_seqs = (bi'', ss'')"
    by (cases "clean_up_temporal_fut_reach (wm_until_op I obs (min wm_\<alpha> i) - 1) I obs back_index sats_seqs") auto
  have Meq: "M = neg_until_op (f(k := i)) proj I obs attrs bi'' ss''"
  proof -
    have "snd (step (neg_until_op f proj I obs attrs back_index sats_seqs) (input.Adv k i)) = neg_until_op (f(k := i)) proj I obs attrs bi'' ss''"
      using it2 k2 ne21 S1 by (simp add: Let_def case_prod_beta)
    thus ?thesis using st by simp
  qed
  have outlist: "out = (if wm_until_op I obs (min (f 1) (f 2)) < wm_until_op I obs (min wm_\<alpha> i) then [output.Adv (wm_until_op I obs (min wm_\<alpha> i))] else [])"
  proof (cases "wm_until_op I obs (min (f 1) (f 2)) < wm_until_op I obs (min wm_\<alpha> i)")
    case True
    have "out = [output.Adv (wm_until_op I obs (min wm_\<alpha> i))]" using st it2 k2 ne21 S1 True by (auto simp: Let_def case_prod_beta)
    thus ?thesis using True by simp
  next
    case False
    have "out = []" using st it2 k2 ne21 S1 False by (auto simp: Let_def case_prod_beta)
    thus ?thesis using False by simp
  qed
  have wmmono: "wm_until_op I obs (min wm_\<alpha> wm_\<beta>) \<le> wm_until_op I obs (min wm_\<alpha> i)"
    by (rule wm_until_op_mono[OF Sobs]) (use le2 in auto)
  have leC: "wm_until_op I obs (min wm_\<alpha> wm_\<beta>) - 1 \<le> wm_until_op I obs (min wm_\<alpha> i) - 1"
    using wmmono by simp
  have wfC: "wf_negi_gc Temporal.Future (wm_until_op I obs (min wm_\<alpha> i) - 1) wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs attrs bi'' ss''"
    by (rule clean_up_temporal_preserves_wf_negi_gc_fut[OF wf it2[symmetric] leC])
  have wfR: "wf_negi_gc Temporal.Future (wm_until_op I obs (min wm_\<alpha> i) - 1) wm_\<alpha> i ooov\<alpha> ooov\<beta> \<alpha> \<beta> (f(k := i)) proj I obs attrs bi'' ss''"
    using wfC k2 ne21 unfolding wf_negi_gc_Future_unfold by auto
  have sm'': "sats_maximal_fut proj (absent_below wm_\<alpha> ooov\<alpha>) ss''"
    by (rule clean_up_temporal_preserves_sats_maximal_fut[OF it2 sm])
  show ?thesis
  proof (intro exI[where x=bi''] exI[where x=ss''] exI[where x="[]"] conjI)
    show "M = neg_until_op (f(k := i)) proj I obs attrs bi'' ss''" by (rule Meq)
    show "wf_negi_gc Temporal.Future (wm_until_op I obs (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>)) - 1) (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>) ooov\<alpha> ooov\<beta> \<alpha> \<beta> (f(k := i)) proj I obs attrs bi'' ss''"
      using wfR k2 by simp
    show "sats_maximal_fut proj (absent_below (if k = 1 then i else wm_\<alpha>) ooov\<alpha>) ss''" using sm'' k2 by simp
    show "out = [] @ (if wm_until_op I obs (min wm_\<alpha> wm_\<beta>) < wm_until_op I obs (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>)) then [output.Adv (wm_until_op I obs (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>)))] else [])"
      using outlist k2 S1 S2 by auto
    show "set [] = (\<lambda>(v, mm). output.Val mm (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) ` (NEGUNTIL I obs attrs (if k = 1 then i else wm_\<alpha>) ooov\<alpha> ooov\<beta> - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)" using k2 by simp
    show "\<forall>x\<in>set ([]::'a output list). \<exists>e w. x = output.Val e w" by simp
  qed
qed

lemma neg_reanti_idem_live_opseq_fut:
  \<comment> \<open>cell-level idem over the REACH-AWARE pseq: active via monotone-max (gle-only), parked via the
     reach guarantee (plain-walk recompute reproduces the settled break).  neg_comp_res reduces to
     update_sats_time on the UNCHANGED cell.\<close>
  assumes wf:  "wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v sats"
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
    have wfs: "wf_Sat_fut proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v s" using wf s unfolding wf_Sats_fut_live_def by blast
    have pre: "wf_Sat_pre Temporal.Future proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> v s" using wfs by (rule wf_Sat_fut_imp_pre)
    have run: "\<forall>k\<in>{seq s ..< lowest_tp s}. (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>" using pre by (simp add: wf_Sat_pre_def)
    have bm: "seq s \<le> lowest_tp s" using pre by (auto simp: wf_Sat_pre_def)
    have smx: "seq s = 0 \<or> (proj v, seq s - 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>" using amax s unfolding active_seq_maximal_fut_def by blast
    show "anti_pseq_fn_sat_fut m wm_\<alpha> s pseq = s" by (rule anti_pseq_fn_sat_idem_reach_fut[where proj=proj and v=v, OF run bm smx rinv])
  qed
  have P: "map (\<lambda>sv. anti_pseq_fn_seq_fut wm_\<alpha> sv pseq) (parked sats) = parked sats"
  proof (rule map_idI)
    fix sv assume sv: "sv \<in> set (parked sats)"
    have run: "\<forall>k\<in>{sequence sv ..< beta_tp sv}. (proj v, k) \<in> absent_below wm_\<alpha> ooov\<alpha>" using wf sv unfolding wf_Sats_fut_live_def by blast
    have bm: "sequence sv \<le> beta_tp sv" using pmax sv unfolding parked_seq_maximal_fut_def by blast
    have sm: "sequence sv = 0 \<or> (proj v, sequence sv - 1) \<notin> absent_below wm_\<alpha> ooov\<alpha>" using pmax sv unfolding parked_seq_maximal_fut_def by blast
    have manchor: "m \<le> beta_tp sv" using wf sv unfolding wf_Sats_fut_live_def by blast
    show "anti_pseq_fn_seq_fut wm_\<alpha> sv pseq = sv" by (rule anti_pseq_fn_seq_idem_live_fut[where proj=proj and v=v, OF run bm sm rinv manchor])
  qed
  show ?thesis using A P by (cases sats) simp
qed

lemma alive_tp_mono_obs:
  \<comment> \<open>copied from NegativeSince (not in NegativeUntil's import chain): aliveness transfers obs \<rightarrow> obs'
     when the frontier \<open>fr\<close> is exact under the insert.\<close>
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
  \<comment> \<open>copied from NegativeSince: under exactness below+at the frontier, \<open>live_tp\<close> is INVARIANT
     across the TS obs-refinement.  Carries the pseq-live conjunct obs \<rightarrow> obs'.\<close>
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
           (fst (neg_compute_results_fut m wm_\<alpha> tp obs' I back_index sats_seqs))"
proof -
  let ?ss' = "fst (neg_compute_results_fut m wm_\<alpha> tp obs' I back_index sats_seqs)"
  from wf[unfolded wf_negi_gc_def] have S1: "f 1 = wm_\<alpha>" and S2: "f 2 = wm_\<beta>"
    and S3: "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)" and Sobs: "wf_obs_seq obs"
    and S5: "attrs 1 = fv_tra \<alpha>" and S6: "attrs 2 = fv_tra \<beta>" and S7: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>"
    and S8: "length (attrs 1) \<le> length (attrs 2)" and S9: "distinct (attrs 1)" and S10: "distinct (attrs 2)"
    and BI1: "\<forall>(a, bs)\<in>set back_index. \<forall>b\<in>set bs. a = proj b"
    and DBA: "distinct (back_index_all_\<alpha> back_index)" by blast+
  have Sobs': "wf_obs_seq obs'" unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF Sobs notlit tslo tshi])
  have liveq: "\<And>k. live_tp m I obs' k = live_tp m I obs k"
    unfolding obs' by (rule live_tp_obs_insert_eq[OF Sobs notlit tslo tshi exJ exFr])
  from wf[unfolded wf_negi_gc_Future_unfold] have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
          wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> i < j \<and> j < m))})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> i < j \<and> j < m))} = {}"
    by meson
  have PK': "\<forall>\<alpha>_key \<beta>_key. case ?ss' \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
          wf_Sats_fut_live m proj I obs' (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> i < j \<and> j < m))})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> i < j \<and> j < m))} = {}"
  proof (intro allI)
    fix \<alpha>_key \<beta>_key
    show "case ?ss' \<alpha>_key of
        Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
          Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
            wf_Sats_fut_live m proj I obs' (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key sats
        | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
          \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> i < j \<and> j < m))})
      | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> i < j \<and> j < m))} = {}"
    proof (cases "sats_seqs \<alpha>_key")
      case None
      have nbi: "\<alpha>_key \<notin> fst ` set back_index" and empty\<alpha>: "{i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> i < j \<and> j < m))} = {}"
        using PKin[rule_format, of \<alpha>_key \<beta>_key] None by auto
      have ssN: "?ss' \<alpha>_key = None" using nbi by (simp add: neg_compute_results_dom_fut)
      have empty\<alpha>': "{i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> i < j \<and> j < m))} = {}" using empty\<alpha> liveq by simp
      show ?thesis using ssN nbi empty\<alpha>' by simp
    next
      case (Some a)
      obtain inner pseq where sq: "sats_seqs \<alpha>_key = Some (inner, pseq)" using Some by (cases a) auto
      have vkey: "distinct pseq \<and> (case inner \<beta>_key of
          Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
            wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key sats
        | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
          \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> i < j \<and> j < m))})"
        using PKin[rule_format, of \<alpha>_key \<beta>_key] sq by simp
      have m\<alpha>: "\<alpha>_key \<in> fst ` set back_index" using vkey by simp
      have domin: "set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner" using vkey by simp
      have pseqlive: "set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> i < j \<and> j < m))}" using vkey by simp
      define inn where "inn = map_of (zip (back_index_all_\<beta> \<alpha>_key back_index)
              (map (\<lambda>\<beta>. fst (case inner \<beta> of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res_fut m wm_\<alpha> tp sats obs' I pseq))
                   (back_index_all_\<beta> \<alpha>_key back_index)))"
      have look: "?ss' \<alpha>_key = Some (inn, pseq)"
        unfolding inn_def by (rule neg_compute_results_lookup_fut[where sats_seqs=sats_seqs and \<alpha>_key=\<alpha>_key and tp=tp and obs'=obs' and I=I and mval=m and wmi="wm_\<alpha>", OF sq m\<alpha>])
      have dominn: "dom inn = set (back_index_all_\<beta> \<alpha>_key back_index)"
        by (auto simp: inn_def map_of_zip_map dom_def split: if_splits)
      have pseqlive': "set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> i < j \<and> j < m))}" using pseqlive liveq by simp
      have innerc: "case inn \<beta>_key of
          Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats_fut_live m proj I obs' (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key sats
        | None \<Rightarrow> True"
      proof (cases "\<beta>_key \<in> set (back_index_all_\<beta> \<alpha>_key back_index)")
        case True
        have bindom: "\<beta>_key \<in> dom inner" using True domin by simp
        then obtain sats0 where issome: "inner \<beta>_key = Some sats0" by auto
        have iv: "inn \<beta>_key = Some (fst (neg_comp_res_fut m wm_\<alpha> tp sats0 obs' I pseq))"
          unfolding inn_def using True issome by (simp add: map_of_zip_map)
        have \<beta>in: "\<beta>_key \<in> fst ` ooov\<beta>" and p\<beta>: "\<alpha>_key = proj \<beta>_key"
          and wfs: "wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key sats0"
          using vkey issome by (auto split: option.splits)
        have sm: "active_seq_maximal_fut proj (absent_below wm_\<alpha> ooov\<alpha>) \<beta>_key sats0" by (rule seqmax[rule_format, OF sq issome])
        have pm: "parked_seq_maximal_fut proj (absent_below wm_\<alpha> ooov\<alpha>) \<beta>_key sats0" by (rule pseqmax[rule_format, OF sq issome])
        have afr: "\<forall>s\<in>set (active sats0). m \<le> highest_tp s" using wfs by (simp add: wf_Sats_fut_live_def)
        have pfr: "\<forall>s\<in>set (parked sats0). m \<le> beta_tp s" using wfs by (simp add: wf_Sats_fut_live_def)
        have iv2: "set pseq = {k. (proj \<beta>_key, k) \<in> ooov\<alpha> \<and> (m \<le> k \<or> \<not> (\<exists>j. (proj \<beta>_key, j) \<in> ooov\<alpha> \<and> k < j \<and> j < m))}" using pseqlive p\<beta> by auto
        define pseq2 where "pseq2 = filter (\<lambda>k. (proj \<beta>_key, k) \<notin> ooov\<alpha>) [0..<wm_\<alpha>]"
        have invp2: "set pseq2 = {ja. (proj \<beta>_key, ja) \<in> absent_below wm_\<alpha> ooov\<alpha>}" by (auto simp: pseq2_def absent_below_def)
        have distp2: "distinct pseq2" by (simp add: pseq2_def)
        have idem2: "fst (neg_comp_res_fut m wm_\<alpha> tp sats0 obs' I pseq) = fst (update_sats_time Temporal.Future sats0 obs' I)"
          unfolding neg_comp_res_fut_def Let_def neg_reanti_idem_live_opseq_fut[OF wfs sm pm iv2] by (rule refl)
        have wfnew: "wf_Sats_fut_live m proj I obs' (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key (fst (neg_comp_res_fut m wm_\<alpha> tp sats0 obs' I pseq))"
          unfolding idem2 by (rule wf_Sats_fut_live_update_sats_time[OF wfs obs' Sobs notlit tslo tshi sm pm invp2 distp2 afr pfr])
        show ?thesis unfolding iv using \<beta>in p\<beta> wfnew by simp
      next
        case False
        have "inn \<beta>_key = None" unfolding inn_def using False by (simp add: map_of_zip_map)
        thus ?thesis by simp
      qed
      have "distinct pseq \<and> (case inn \<beta>_key of
          Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats_fut_live m proj I obs' (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key sats
        | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
          \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inn \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> i < j \<and> j < m))})"
        using vkey innerc m\<alpha> dominn pseqlive' by simp
      thus ?thesis unfolding look by simp
    qed
  qed
  have OLDdt: "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> m \<le> j \<longrightarrow>
       (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats)"
    using wf[unfolded wf_negi_gc_Future_unfold] by meson
  have NEW': "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> m \<le> j \<longrightarrow>
       (\<exists>inner pseq sats. ?ss' (proj b) = Some (inner, pseq) \<and> inner b = Some sats)"
  proof (intro allI impI, elim conjE)
    fix b j assume bj: "(b, j) \<in> ooov\<beta>" and aj0: "m \<le> j"
    have aj: "m \<le> j" using aj0 by simp
    from OLDdt bj aj obtain inner_b pseq_b sats_b where
      sqb: "sats_seqs (proj b) = Some (inner_b, pseq_b)" and innb: "inner_b b = Some sats_b" by blast
    have m\<alpha>b: "proj b \<in> fst ` set back_index" using PKin[rule_format, of "proj b" b] sqb by simp
    have domb: "set (back_index_all_\<beta> (proj b) back_index) = dom inner_b" using PKin[rule_format, of "proj b" b] sqb by simp
    have bin: "b \<in> set (back_index_all_\<beta> (proj b) back_index)" using innb domb by auto
    define inn_b where "inn_b = map_of (zip (back_index_all_\<beta> (proj b) back_index)
            (map (\<lambda>\<beta>. fst (case inner_b \<beta> of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res_fut m wm_\<alpha> tp sats obs' I pseq_b))
                 (back_index_all_\<beta> (proj b) back_index)))"
    have look_b: "?ss' (proj b) = Some (inn_b, pseq_b)"
      unfolding inn_b_def by (rule neg_compute_results_lookup_fut[where sats_seqs=sats_seqs and \<alpha>_key="proj b" and tp=tp and obs'=obs' and I=I and mval=m and wmi="wm_\<alpha>", OF sqb m\<alpha>b])
    have "inn_b b = Some (fst (case inner_b b of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res_fut m wm_\<alpha> tp sats obs' I pseq_b))"
      unfolding inn_b_def using bin by (simp add: map_of_zip_map)
    hence "inn_b b \<noteq> None" by simp
    then obtain sats' where "inn_b b = Some sats'" by auto
    thus "\<exists>inner pseq sats. ?ss' (proj b) = Some (inner, pseq) \<and> inner b = Some sats" using look_b by blast
  qed
  show ?thesis unfolding wf_negi_gc_Future_unfold
    using S1 S2 S3 Sobs' S5 S6 S7 S8 S9 S10 BI1 DBA PK' NEW' by meson
qed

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
  shows "sats_maximal_fut proj (absent_below wm_\<alpha> ooov\<alpha>) (fst (neg_compute_results_fut m wm_\<alpha> tp obs' I back_index sats_seqs))"
proof -
  let ?ss' = "fst (neg_compute_results_fut m wm_\<alpha> tp obs' I back_index sats_seqs)"
  from wf[unfolded wf_negi_gc_def] have Sobs: "wf_obs_seq obs" by blast
  from wf[unfolded wf_negi_gc_Future_unfold] have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
          wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> i < j \<and> j < m))})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> i < j \<and> j < m))} = {}"
    by meson
  have key: "\<And>\<alpha>_key inner pseq \<beta>_key sats. ?ss' \<alpha>_key = Some (inner, pseq) \<Longrightarrow> inner \<beta>_key = Some sats \<Longrightarrow>
               active_seq_maximal_fut proj (absent_below wm_\<alpha> ooov\<alpha>) \<beta>_key sats \<and> parked_seq_maximal_fut proj (absent_below wm_\<alpha> ooov\<alpha>) \<beta>_key sats"
  proof -
    fix \<alpha>_key inner pseq \<beta>_key sats
    assume look': "?ss' \<alpha>_key = Some (inner, pseq)" and inn': "inner \<beta>_key = Some sats"
    have a_some: "sats_seqs \<alpha>_key \<noteq> None"
    proof
      assume "sats_seqs \<alpha>_key = None"
      hence "\<alpha>_key \<notin> fst ` set back_index" using PKin[rule_format, of \<alpha>_key \<beta>_key] by simp
      hence "?ss' \<alpha>_key = None" by (simp add: neg_compute_results_dom_fut)
      thus False using look' by simp
    qed
    then obtain old_inner opseq where sq: "sats_seqs \<alpha>_key = Some (old_inner, opseq)" by auto
    have vkey: "distinct opseq \<and> (case old_inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
          wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom old_inner \<and> (set opseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> i < j \<and> j < m))})"
      using PKin[rule_format, of \<alpha>_key \<beta>_key] sq by simp
    have m\<alpha>: "\<alpha>_key \<in> fst ` set back_index" using vkey by simp
    define inn where "inn = map_of (zip (back_index_all_\<beta> \<alpha>_key back_index)
            (map (\<lambda>\<beta>. fst (case old_inner \<beta> of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res_fut m wm_\<alpha> tp sats obs' I opseq))
                 (back_index_all_\<beta> \<alpha>_key back_index)))"
    have look: "?ss' \<alpha>_key = Some (inn, opseq)"
      unfolding inn_def by (rule neg_compute_results_lookup_fut[where sats_seqs=sats_seqs and \<alpha>_key=\<alpha>_key and tp=tp and obs'=obs' and I=I and mval=m and wmi="wm_\<alpha>", OF sq m\<alpha>])
    have inneq: "inner = inn" using look look' by simp
    have b_in: "\<beta>_key \<in> set (back_index_all_\<beta> \<alpha>_key back_index)"
    proof -
      have "inn \<beta>_key = Some sats" using inn' inneq by simp
      thus ?thesis unfolding inn_def by (metis map_of_SomeD set_zip_leftD)
    qed
    have inn_b: "inn \<beta>_key = Some (fst (case old_inner \<beta>_key of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res_fut m wm_\<alpha> tp sats obs' I opseq))"
      unfolding inn_def using b_in by (simp add: map_of_zip_map)
    have sats_eq: "sats = fst (case old_inner \<beta>_key of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res_fut m wm_\<alpha> tp sats obs' I opseq)"
      using inn' inneq inn_b by simp
    show "active_seq_maximal_fut proj (absent_below wm_\<alpha> ooov\<alpha>) \<beta>_key sats \<and> parked_seq_maximal_fut proj (absent_below wm_\<alpha> ooov\<alpha>) \<beta>_key sats"
    proof (cases "old_inner \<beta>_key")
      case None thus ?thesis using sats_eq by (simp add: active_seq_maximal_fut_def parked_seq_maximal_fut_def)
    next
      case (Some os)
      have p\<beta>: "\<alpha>_key = proj \<beta>_key" using vkey Some by (auto split: option.splits)
      have wfos: "wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key os" using vkey Some by (auto split: option.splits)
      have amos: "active_seq_maximal_fut proj (absent_below wm_\<alpha> ooov\<alpha>) \<beta>_key os" by (rule seqmax[rule_format, OF sq Some])
      have pmos: "parked_seq_maximal_fut proj (absent_below wm_\<alpha> ooov\<alpha>) \<beta>_key os" by (rule pseqmax[rule_format, OF sq Some])
      have ivlive: "set opseq = {k. (proj \<beta>_key, k) \<in> ooov\<alpha> \<and> (m \<le> k \<or> \<not> (\<exists>j. (proj \<beta>_key, j) \<in> ooov\<alpha> \<and> k < j \<and> j < m))}" using vkey p\<beta> by auto
      have inv_sub: "set opseq = {k. (proj \<beta>_key, k) \<in> ooov\<alpha> \<and> (m \<le> k \<or> \<not> (\<exists>j. (proj \<beta>_key, j) \<in> ooov\<alpha> \<and> k < j \<and> j < m))}" using ivlive p\<beta> by auto
      have nc: "neg_comp_res_fut m wm_\<alpha> tp os obs' I opseq = update_sats_time Temporal.Future os obs' I"
        unfolding neg_comp_res_fut_def Let_def neg_reanti_idem_live_opseq_fut[OF wfos amos pmos inv_sub] by (rule refl)
      have se: "sats = fst (update_sats_time Temporal.Future os obs' I)" using sats_eq Some nc by simp
      define pseq' where "pseq' = filter (\<lambda>k. (proj \<beta>_key, k) \<notin> ooov\<alpha>) [0..<wm_\<alpha>]"
      have inv': "set pseq' = {j. (proj \<beta>_key, j) \<in> absent_below wm_\<alpha> ooov\<alpha>}" by (auto simp: pseq'_def absent_below_def)
      have dist': "distinct pseq'" by (simp add: pseq'_def)
      show ?thesis unfolding se by (rule update_sats_time_seqmax_live_fut[OF wfos amos pmos inv' dist'])
    qed
  qed
  show ?thesis using key by (auto simp: sats_maximal_fut_def)
qed

lemma neguntil_full_below_fr_eq:
  \<comment> \<open>ANCHOR-below-frontier invariance (the Future analogue of \<open>negsince_full_below_fr_eq\<close>, but on the
     ANCHOR j, not the verdict mm \<dash> Future windows run FORWARD, \<open>mm\<le>j\<close>): when the anchor j is below the
     frontier fr, both j and mm \<le> j are exact, so \<open>tp_qualifies\<close> is obs\<leftrightarrow>obs' invariant
     (\<open>tp_qualifies_insert_det\<close>).  A sub-frontier-anchored verdict is therefore never a TS delta.\<close>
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
  \<comment> \<open>Per-cell recompute output = full NEGUNTIL delta D, for the GC'd (\<open>wf_Sats_fut_live\<close>) cell.
     Future dual of \<open>update_time_out_gc\<close>@NegSince2920.  DROPS the Past \<open>snd_lb\<close> (m\<le>mm is FALSE for
     Future \<dash> runs walk DOWN below the frontier).  D\<subseteq>snd is clean (delta's new witness forced \<ge>m by
     \<open>neguntil_full_below_fr_eq\<close>); snd\<subseteq>D splits the old-witness contradiction into m\<le>j' (clean) vs
     j'<m (ISOLATED \<dash> the sub-frontier-emission gap under investigation).\<close>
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
      and exM:    "0 < m \<Longrightarrow> (\<And>p. enat (fst (approximate_ts p obs)) \<le> enat (fst (approximate_ts m obs)) + right I \<Longrightarrow> snd (approximate_ts p obs) = enat (fst (approximate_ts p obs)))"
  shows "set (List.maps (\<lambda>(w, is). map (\<lambda>mm. output.Val mm w) is) (snd (neg_compute_results_fut m wm_\<alpha> tp obs' I back_index sats_seqs)))
       = (\<lambda>(w, mm). output.Val mm w) ` (NEGUNTIL I obs' attrs wm_\<alpha> ooov\<alpha> ooov\<beta> - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)"
proof -
  from wf[unfolded wf_negi_gc_def]
  have S3: "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)" and Sobs: "wf_obs_seq obs"
   and S5: "attrs 1 = fv_tra \<alpha>" and S6: "attrs 2 = fv_tra \<beta>"
   and BI4: "distinct (back_index_all_\<alpha> back_index)" by auto
  from wf[unfolded wf_negi_gc_Future_unfold] have SATS: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> i < j \<and> j < m))})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> i < j \<and> j < m))} = {}" by meson
  from wf[unfolded wf_negi_gc_def] have LIVEB: "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> m \<le> j \<longrightarrow> (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats)" by auto
  have pj: "perm_tuple (attrs 2) (attrs 1) = proj" using S3 S5 S6 by simp
  have Sobs': "wf_obs_seq obs'" unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF Sobs notlit tslo tshi])
  have ns: "\<And>w mm obs0. ((w, mm) \<in> NEGUNTIL I obs0 attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)
        = (\<exists>j. (w, mm, j) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs0 mm j)"
    by (auto simp: NEGUNTIL_def SEQ_fut_def absent_below_def pj)
  define D where "D = (\<lambda>w. {mm. \<exists>j. (w, mm, j) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs' mm j}
                          - {mm. \<exists>j. (w, mm, j) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs mm j})"
  have Dchar: "\<And>w mm. (mm \<in> D w) = ((w, mm) \<in> NEGUNTIL I obs' attrs wm_\<alpha> ooov\<alpha> ooov\<beta> - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)"
    unfolding D_def using ns by auto
  have covb: "\<And>w mm. (w, mm) \<in> NEGUNTIL I obs' attrs wm_\<alpha> ooov\<alpha> ooov\<beta> - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta> \<Longrightarrow> w \<in> fst ` ooov\<beta>"
  proof -
    fix w mm assume "(w, mm) \<in> NEGUNTIL I obs' attrs wm_\<alpha> ooov\<alpha> ooov\<beta> - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>"
    hence "(w, mm) \<in> NEGUNTIL I obs' attrs wm_\<alpha> ooov\<alpha> ooov\<beta>" by auto
    then obtain j where "(w, mm, j) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta>" using ns by blast
    thus "w \<in> fst ` ooov\<beta>" by (force simp: SEQ_fut_def image_iff)
  qed
  have RHS_eq: "(\<lambda>(w, mm). output.Val mm w) ` (NEGUNTIL I obs' attrs wm_\<alpha> ooov\<alpha> ooov\<beta> - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)
      = (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>mm. output.Val mm w) ` (D w))"
  proof (rule set_eqI, rule iffI)
    fix x assume "x \<in> (\<lambda>(w, mm). output.Val mm w) ` (NEGUNTIL I obs' attrs wm_\<alpha> ooov\<alpha> ooov\<beta> - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)"
    then obtain w mm where xwm: "x = output.Val mm w" and d: "(w, mm) \<in> NEGUNTIL I obs' attrs wm_\<alpha> ooov\<alpha> ooov\<beta> - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>" by auto
    have "w \<in> fst ` ooov\<beta>" using d covb by blast
    moreover have "mm \<in> D w" using d by (simp add: Dchar)
    ultimately show "x \<in> (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>mm. output.Val mm w) ` (D w))" using xwm by auto
  next
    fix x assume "x \<in> (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>mm. output.Val mm w) ` (D w))"
    then obtain w mm where mD: "mm \<in> D w" and xwm: "x = output.Val mm w" by blast
    hence "(w, mm) \<in> NEGUNTIL I obs' attrs wm_\<alpha> ooov\<alpha> ooov\<beta> - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>" by (simp add: Dchar)
    thus "x \<in> (\<lambda>(w, mm). output.Val mm w) ` (NEGUNTIL I obs' attrs wm_\<alpha> ooov\<alpha> ooov\<beta> - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)" using xwm by auto
  qed
  have nn: "\<And>\<alpha>k. \<alpha>k \<in> set (back_index_all_\<alpha> back_index) \<Longrightarrow> \<exists>inner pseq. sats_seqs \<alpha>k = Some (inner, pseq)"
  proof -
    fix \<alpha>k assume "\<alpha>k \<in> set (back_index_all_\<alpha> back_index)"
    hence "\<alpha>k \<in> fst ` set back_index" by (simp add: set_back_index_all_\<alpha>)
    hence "sats_seqs \<alpha>k \<noteq> None" using SATS[rule_format, of \<alpha>k undefined] by (cases "sats_seqs \<alpha>k") auto
    thus "\<exists>inner pseq. sats_seqs \<alpha>k = Some (inner, pseq)" by auto
  qed
  have outp_eq: "snd (neg_compute_results_fut m wm_\<alpha> tp obs' I back_index sats_seqs)
      = concat (map (\<lambda>\<alpha>k. case sats_seqs \<alpha>k of None \<Rightarrow> [] | Some (inner, pseq) \<Rightarrow>
                  zip (back_index_all_\<beta> \<alpha>k back_index)
                      (map (\<lambda>\<beta>k. snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res_fut m wm_\<alpha> tp sats obs' I pseq))
                           (back_index_all_\<beta> \<alpha>k back_index)))
            (back_index_all_\<alpha> back_index))"
    unfolding neg_compute_results_fut_def Let_def prod.sel map_map
    apply (rule arg_cong[where f=concat])
    apply (rule map_cong[OF refl])
    apply (frule nn, elim exE)
    apply (simp add: comp_def)
    done
  have perw: "\<And>\<alpha>k \<beta>k inner pseq sats. sats_seqs \<alpha>k = Some (inner, pseq) \<Longrightarrow> inner \<beta>k = Some sats \<Longrightarrow>
        set (snd (neg_comp_res_fut m wm_\<alpha> tp sats obs' I pseq)) = D \<beta>k"
  proof -
    fix \<alpha>k \<beta>k inner pseq sats assume sq: "sats_seqs \<alpha>k = Some (inner, pseq)" and bs: "inner \<beta>k = Some sats"
    have vkey: "distinct pseq \<and> (case inner \<beta>k of
        Some sats \<Rightarrow> \<beta>k \<in> fst ` ooov\<beta> \<and> \<alpha>k = proj \<beta>k \<and> wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>k sats
      | None \<Rightarrow> True) \<and> \<alpha>k \<in> fst ` set back_index \<and> set (back_index_all_\<beta> \<alpha>k back_index) = dom inner \<and> (set pseq = {i. (\<alpha>k, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>k, j) \<in> ooov\<alpha> \<and> i < j \<and> j < m))})"
      using SATS[rule_format, of \<alpha>k \<beta>k] sq bs by auto
    have wfs: "wf_Sats_fut_live m proj I obs (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<beta>k sats" using vkey bs by (auto split: option.splits)
    have p\<beta>: "\<alpha>k = proj \<beta>k" using vkey bs by (auto split: option.splits)
    have iv: "set pseq = {k. (\<alpha>k, k) \<in> ooov\<alpha> \<and> (m \<le> k \<or> \<not> (\<exists>j. (\<alpha>k, j) \<in> ooov\<alpha> \<and> k < j \<and> j < m))}" using vkey by auto
    have ivsub: "set pseq = {k. (proj \<beta>k, k) \<in> ooov\<alpha> \<and> (m \<le> k \<or> \<not> (\<exists>j. (proj \<beta>k, j) \<in> ooov\<alpha> \<and> k < j \<and> j < m))}" using iv p\<beta> by auto
    have sm: "active_seq_maximal_fut proj (absent_below wm_\<alpha> ooov\<alpha>) \<beta>k sats" by (rule seqmax[rule_format, OF sq bs])
    have pm: "parked_seq_maximal_fut proj (absent_below wm_\<alpha> ooov\<alpha>) \<beta>k sats" by (rule pseqmax[rule_format, OF sq bs])
    have nc: "neg_comp_res_fut m wm_\<alpha> tp sats obs' I pseq = update_sats_time Temporal.Future sats obs' I"
      unfolding neg_comp_res_fut_def Let_def neg_reanti_idem_live_opseq_fut[OF wfs sm pm ivsub] by (rule refl)
    define pseq' where "pseq' = filter (\<lambda>k. (proj \<beta>k, k) \<notin> ooov\<alpha>) [0..<wm_\<alpha>]"
    have inv': "set pseq' = {k. (proj \<beta>k, k) \<in> absent_below wm_\<alpha> ooov\<alpha>}" by (auto simp: pseq'_def absent_below_def)
    have dist': "distinct pseq'" by (simp add: pseq'_def)
    have "set (snd (update_sats_time Temporal.Future sats obs' I)) = D \<beta>k"
      unfolding D_def by (rule update_time_out_gc_fut[OF wfs obs' Sobs notlit tslo tshi sm pm inv' dist' exJ exFr exM])
    thus "set (snd (neg_comp_res_fut m wm_\<alpha> tp sats obs' I pseq)) = D \<beta>k" using nc by simp
  qed
  have lhs_eq: "set (List.maps (\<lambda>(w, is). map (\<lambda>mm. output.Val mm w) is) (snd (neg_compute_results_fut m wm_\<alpha> tp obs' I back_index sats_seqs)))
      = (\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index). \<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index).
           (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. output.Val mm \<beta>k) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res_fut m wm_\<alpha> tp sats obs' I pseq)) | None \<Rightarrow> {}))"
  proof -
    have "set (List.maps (\<lambda>(w, is). map (\<lambda>mm. output.Val mm w) is) (snd (neg_compute_results_fut m wm_\<alpha> tp obs' I back_index sats_seqs)))
        = (\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index). set (List.maps (\<lambda>(w, is). map (\<lambda>mm. output.Val mm w) is) (case sats_seqs \<alpha>k of None \<Rightarrow> [] | Some (inner, pseq) \<Rightarrow> zip (back_index_all_\<beta> \<alpha>k back_index) (map (\<lambda>\<beta>k. snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res_fut m wm_\<alpha> tp sats obs' I pseq)) (back_index_all_\<beta> \<alpha>k back_index)))))"
      unfolding outp_eq maps_concat by (simp add: image_image)
    also have "... = (\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index). \<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index). (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. output.Val mm \<beta>k) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res_fut m wm_\<alpha> tp sats obs' I pseq)) | None \<Rightarrow> {}))"
    proof (rule SUP_cong[OF refl])
      fix \<alpha>k assume "\<alpha>k \<in> set (back_index_all_\<alpha> back_index)"
      show "set (List.maps (\<lambda>(w, is). map (\<lambda>mm. output.Val mm w) is) (case sats_seqs \<alpha>k of None \<Rightarrow> [] | Some (inner, pseq) \<Rightarrow> zip (back_index_all_\<beta> \<alpha>k back_index) (map (\<lambda>\<beta>k. snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res_fut m wm_\<alpha> tp sats obs' I pseq)) (back_index_all_\<beta> \<alpha>k back_index))))
          = (\<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index). (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. output.Val mm \<beta>k) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res_fut m wm_\<alpha> tp sats obs' I pseq)) | None \<Rightarrow> {}))"
      proof (cases "sats_seqs \<alpha>k")
        case None thus ?thesis by simp
      next
        case (Some ip)
        obtain inner pseq where ip: "ip = (inner, pseq)" by fastforce
        have "set (List.maps (\<lambda>(w, is). map (\<lambda>mm. output.Val mm w) is) (zip (back_index_all_\<beta> \<alpha>k back_index) (map (\<lambda>\<beta>k. snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res_fut m wm_\<alpha> tp sats obs' I pseq)) (back_index_all_\<beta> \<alpha>k back_index))))
            = (\<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index). (\<lambda>mm. output.Val mm \<beta>k) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res_fut m wm_\<alpha> tp sats obs' I pseq)))"
          by (rule set_maps_zip_map[where g=\<open>\<lambda>w mm. output.Val mm w\<close> and h=\<open>\<lambda>\<beta>k. snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res_fut m wm_\<alpha> tp sats obs' I pseq)\<close>])
        thus ?thesis unfolding Some ip by simp
      qed
    qed
    finally show ?thesis .
  qed
  have lhsD: "(\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index). \<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index).
           (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. output.Val mm \<beta>k) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res_fut m wm_\<alpha> tp sats obs' I pseq)) | None \<Rightarrow> {}))
      = (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>mm. output.Val mm w) ` (D w))"
  proof (rule set_eqI, rule iffI)
    fix x assume "x \<in> (\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index). \<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index).
           (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. output.Val mm \<beta>k) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res_fut m wm_\<alpha> tp sats obs' I pseq)) | None \<Rightarrow> {}))"
    then obtain \<alpha>k \<beta>k where ak: "\<alpha>k \<in> set (back_index_all_\<alpha> back_index)" and bk: "\<beta>k \<in> set (back_index_all_\<beta> \<alpha>k back_index)"
      and xin: "x \<in> (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. output.Val mm \<beta>k) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res_fut m wm_\<alpha> tp sats obs' I pseq)) | None \<Rightarrow> {})" by blast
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
    have m0new: "\<exists>j. (w, m0, j) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs' m0 j"
      and m0notold: "\<not> (\<exists>j. (w, m0, j) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta> \<and> tp_qualifies I obs m0 j)"
      using m0D unfolding D_def by auto
    from m0new obtain j where jseq: "(w, m0, j) \<in> SEQ_fut proj (absent_below wm_\<alpha> ooov\<alpha>) ooov\<beta>" and jqual': "tp_qualifies I obs' m0 j" by blast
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
    then obtain inner pseq sats where sq: "sats_seqs (proj w) = Some (inner, pseq)" and bs: "inner w = Some sats" using LIVEB mj by blast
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
    have xup: "x \<in> (\<lambda>mm. output.Val mm w) ` set (snd (neg_comp_res_fut m wm_\<alpha> tp sats obs' I pseq))"
      using m0D perw[OF sq bs] xwm by simp
    have xcase: "x \<in> (case sats_seqs (proj w) of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. output.Val mm w) ` set (snd (case inner w of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res_fut m wm_\<alpha> tp sats obs' I pseq)) | None \<Rightarrow> {})"
      using xup sq bs by simp
    show "x \<in> (\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index). \<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index).
           (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. output.Val mm \<beta>k) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> neg_comp_res_fut m wm_\<alpha> tp sats obs' I pseq)) | None \<Rightarrow> {}))"
      using akbi wbk xcase by blast
  qed
  show ?thesis unfolding lhs_eq lhsD by (rule RHS_eq[symmetric])
qed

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
    proof -
      have imin: "min wm_\<alpha> wm_\<beta> \<le> i" using wm by (cases "k = 1") (auto simp: min_le_iff_disj)
      show ?thesis
        using neg_until_op_step_Val_max_gc[OF wf2 sm2 wm mlea mleb frontier_le_verdict_fut[OF wfobs2 imin] lenv sv] that by blast
    qed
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
    have S2: "f 2 = wm_\<beta>" using wfs4 by (simp add: wf_negi_gc_def)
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
    obtain ss_t outp_t where it: "neg_compute_results_fut (wm_until_op I obs (min (f 1) (f 2)) - 1) (f 1) tp obs' I back_index sats_seqs = (ss_t, outp_t)"
      by (cases "neg_compute_results_fut (wm_until_op I obs (min (f 1) (f 2)) - 1) (f 1) tp obs' I back_index sats_seqs") auto
    have stu: "step (neg_until_op f proj I obs attrs back_index sats_seqs) (input.TS tp ts)
               = (List.maps (\<lambda>(v, is). map (\<lambda>j. output.Val j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) outp_t, neg_until_op f proj I obs' attrs back_index ss_t)"
      using it by (simp add: Let_def case_prod_beta obs'_def)
    obtain o_r M_r where sr: "steps (neg_until_op f proj I obs' attrs back_index ss_t) is = (o_r, M_r)" by fastforce
    have outM: "out = List.maps (\<lambda>(v, is). map (\<lambda>j. output.Val j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) outp_t @ o_r" "M = M_r"
      using "4.prems"(4) stu sr unfolding steps_Cons by (auto simp: split_beta)
    have e: "ss_t = fst (neg_compute_results_fut (wm_until_op I obs (min wm_\<alpha> wm_\<beta>) - 1) wm_\<alpha> tp obs' I back_index sats_seqs)" using it S1 S2 by simp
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
    have op: "outp_t = snd (neg_compute_results_fut (wm_until_op I obs (min wm_\<alpha> wm_\<beta>) - 1) wm_\<alpha> tp obs' I back_index sats_seqs)" using it S1 S2 by simp
    have outt: "set (List.maps (\<lambda>(v, is). map (\<lambda>j. output.Val j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) outp_t) = (\<lambda>(v, j). output.Val j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) ` (NEGUNTIL I obs' attrs wm_\<alpha> ooov\<alpha> ooov\<beta> - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)"
    proof -
      have base: "(\<lambda>(w, m). output.Val m w) ` {(w, m). \<exists>is. (w, is) \<in> set outp_t \<and> m \<in> set is}
                = (\<lambda>(w, m). output.Val m w) ` (NEGUNTIL I obs' attrs wm_\<alpha> ooov\<alpha> ooov\<beta> - NEGUNTIL I obs attrs wm_\<alpha> ooov\<alpha> ooov\<beta>)"
        using neg_compute_results_out_gc_fut[OF wfs4 obs'_def notlit tslo tshi sm4a sm4p exJ exFr exM]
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
