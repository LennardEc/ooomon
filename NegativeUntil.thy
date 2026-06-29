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
  sorry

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
lemma oooverdicts_NegUntil_NEGUNTIL:
  assumes refl: "obs_reflects_trace \<pi> obs"
      and fv: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>"
      and a1: "attrs 1 = fv_tra \<alpha>" and a2: "attrs 2 = fv_tra \<beta>"
  shows "oooverdicts \<pi> (NegUntil \<alpha> I \<beta>)
       = (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) ` NEGUNTIL I obs attrs (wm \<pi> \<alpha>) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)"
  sorry

end
