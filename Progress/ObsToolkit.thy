theory ObsToolkit
  imports Base
begin

section \<open>Pure observation-sequence toolkit, transcribed from the OOOMon stack\<close>

text \<open>Every item below is a lemma of the OOOMon session's Temporal.thy / Since.thy, restated
  over \<open>ObservationSequence\<close> notions only (plus the mode datatype), so this session can
  use the observation sequence without importing the OOOMon trace stack.

  \<^bold>\<open>The source was never frozen, and this copy has since diverged.\<close>  It predates
  commit \<open>f7102fc\<close>, which rewrote 244 lines of Temporal.thy.  The known differences are
  recorded in \<open>CROSS_SESSION_MANIFEST.md\<close> at the repository root and are deliberate, not
  drift to be resynced: resyncing would falsify TemporalRefined.  The patch originally noted here
  stands: \<open>tp_qualifies_contig\<close> cites the ObservationSequence copy
  \<open>approximate_ts_mono_wf\<close> of the mono lemma.

  \<open>TemporalSpecial.thy\<close>, named in the original header, no longer exists in either session;
  its \<open>special_certain\<close> survives below, its \<open>special_target\<close> has been removed as
  unreachable, and its nearest OOOMon survivor is \<open>tgt\<close> (OOOMon/PrevNext.thy), which is
  bool-indexed rather than mode-indexed.\<close>

definition obs_cover :: "tp \<Rightarrow> obs_seq \<Rightarrow> obs" where
  "obs_cover j obs = the (find (inside_tp j) obs)"

lemma wf_obs_seq_find:
  assumes wf: "wf_obs_seq obs"
  shows "find (inside_tp j) obs = Some (obs_cover j obs)"
proof -
  have "\<exists>e \<in> set obs. inside_tp j e" by (rule wf_obs_seq_covers[OF wf])
  hence "find (inside_tp j) obs \<noteq> None" by (auto simp: find_None_iff)
  thus ?thesis by (cases "find (inside_tp j) obs") (auto simp: obs_cover_def)
qed

lemma approximate_ts_cover:
  assumes wf: "wf_obs_seq obs" and ins: "inside_tp j e" and mem: "e \<in> set obs"
  shows "approximate_ts j obs = to_ts_range e"
proof -
  have f: "find (inside_tp j) obs = Some (obs_cover j obs)" by (rule wf_obs_seq_find[OF wf])
  have c1: "inside_tp j (obs_cover j obs)" and c2: "obs_cover j obs \<in> set obs"
    using f by (metis find_Some_iff) (metis f find_Some_iff nth_mem)
  have "obs_cover j obs = e" using cover_entry_unique[OF wf c2 mem c1 ins] .
  thus ?thesis by (simp add: approximate_ts_def obs_cover_def del: inside_tp.simps)
qed

definition tp_qualifies :: "Interval.\<I> \<Rightarrow> obs_seq \<Rightarrow> tp \<Rightarrow> tp \<Rightarrow> bool" where
  "tp_qualifies I obs j i \<longleftrightarrow>
     (left I = 0 \<or> snd (approximate_ts j obs) + enat (left I) \<le> enat (fst (approximate_ts i obs))) \<and>
     snd (approximate_ts i obs) \<le> enat (fst (approximate_ts j obs)) + right I"

lemma tp_qualifies_contig:
  assumes wf: "wf_obs_seq obs"
      and i12: "i1 \<le> i2" and i23: "i2 \<le> i3"
      and q1: "tp_qualifies I obs j i1" and q3: "tp_qualifies I obs j i3"
  shows "tp_qualifies I obs j i2"
proof -
  have m12: "fst (approximate_ts i1 obs) \<le> fst (approximate_ts i2 obs)"
    unfolding wf_obs_seq_def
    by (simp add: approximate_ts_mono_wf i12 local.wf)
  have m23: "snd (approximate_ts i2 obs) \<le> snd (approximate_ts i3 obs)"
    unfolding wf_obs_seq_def
    by (simp add: approximate_ts_mono_wf i23 local.wf)
  have L: "left I = 0 \<or> snd (approximate_ts j obs) + enat (left I) \<le> enat (fst (approximate_ts i2 obs))"
    using q1 m12 unfolding tp_qualifies_def
    by (metis enat_ord_simps(1) order_trans)
  have R: "snd (approximate_ts i2 obs) \<le> enat (fst (approximate_ts j obs)) + right I"
    using q3 m23 unfolding tp_qualifies_def by (meson order_trans)
  show ?thesis unfolding tp_qualifies_def using L R by simp
qed

lemma approximate_ts_insert_narrow:
  assumes wf:     "wf_obs_seq obs"
    and notlit:   "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
    and tslo:     "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
    and tshi:     "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
  shows "fst (approximate_ts j obs) \<le> fst (approximate_ts j (insert_into_obsseq tp ts obs))
       \<and> snd (approximate_ts j (insert_into_obsseq tp ts obs)) \<le> snd (approximate_ts j obs)"
proof -
  define obs' where "obs' = insert_into_obsseq tp ts obs"
  have wf': "wf_obs_seq obs'"
    unfolding obs'_def by (rule wf_obs_seq_insert_into_obsseq[OF wf notlit tslo tshi])
  have f': "find (inside_tp j) obs' = Some (obs_cover j obs')" by (rule wf_obs_seq_find[OF wf'])
  have c1': "inside_tp j (obs_cover j obs')" using f' by (metis find_Some_iff)
  have c2': "obs_cover j obs' \<in> set obs'" using f' by (metis find_Some_iff nth_mem)
  have aobs': "approximate_ts j obs' = to_ts_range (obs_cover j obs')"
    by (rule approximate_ts_cover[OF wf' c1' c2'])
  have c2'': "obs_cover j obs' \<in> set (insert_into_obsseq tp ts obs)"
    using c2' by (simp add: obs'_def)
  obtain e where e_mem: "e \<in> set obs"
    and e_cov: "\<forall>j'. inside_tp j' (obs_cover j obs') \<longrightarrow> inside_tp j' e"
    and e_lo: "fst (to_ts_range e) \<le> fst (to_ts_range (obs_cover j obs'))"
    and e_hi: "snd (to_ts_range (obs_cover j obs')) \<le> snd (to_ts_range e)"
    using insert_into_obsseq_refines[OF wf notlit tslo tshi c2''] by blast
  have "inside_tp j e" using e_cov c1' by blast
  have aobs: "approximate_ts j obs = to_ts_range e"
    by (rule approximate_ts_cover[OF wf \<open>inside_tp j e\<close> e_mem])
  have "fst (approximate_ts j obs) \<le> fst (approximate_ts j obs')
        \<and> snd (approximate_ts j obs') \<le> snd (approximate_ts j obs)"
    using e_lo e_hi by (simp add: aobs aobs')
  thus ?thesis by (simp add: obs'_def)
qed

lemma approximation_subsume:
  assumes wf: "wf_obs_seq obs" and jle1: "j1 \<le> j" and jle2: "j \<le> j2"
      and q1: "tp_qualifies I obs j1 i"
      and q2: "tp_qualifies I obs j2 i"
  shows "tp_qualifies I obs j i"
proof -
  have m1: "fst (approximate_ts j1 obs) \<le> fst (approximate_ts j obs)"
           "snd (approximate_ts j1 obs) \<le> snd (approximate_ts j obs)"
    using approximate_ts_mono_wf[OF wf jle1] by auto
  have m2: "fst (approximate_ts j obs) \<le> fst (approximate_ts j2 obs)"
           "snd (approximate_ts j obs) \<le> snd (approximate_ts j2 obs)"
    using approximate_ts_mono_wf[OF wf jle2] by auto
  have L: "left I = 0 \<or> snd (approximate_ts j obs) + enat (left I) \<le> enat (fst (approximate_ts i obs))"
  proof (cases "left I = 0")
    case True thus ?thesis by simp
  next
    case False
    hence "snd (approximate_ts j2 obs) + enat (left I) \<le> enat (fst (approximate_ts i obs))"
      using q2 unfolding tp_qualifies_def by auto
    moreover have "snd (approximate_ts j obs) + enat (left I) \<le> snd (approximate_ts j2 obs) + enat (left I)"
      using m2(2) by (simp add: add_right_mono)
    ultimately show ?thesis by (meson order_trans)
  qed
  have R: "snd (approximate_ts i obs) \<le> enat (fst (approximate_ts j obs)) + right I"
  proof -
    have "snd (approximate_ts i obs) \<le> enat (fst (approximate_ts j1 obs)) + right I"
      using q1 unfolding tp_qualifies_def by auto
    moreover have "enat (fst (approximate_ts j1 obs)) + right I \<le> enat (fst (approximate_ts j obs)) + right I"
      using m1(1) by (simp add: add_right_mono)
    ultimately show ?thesis by (meson order_trans)
  qed
  show ?thesis unfolding tp_qualifies_def using L R by simp
qed

lemma approximation_obs_mono:
  assumes wf:     "wf_obs_seq obs"
    and notlit:   "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
    and tslo:     "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
    and tshi:     "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
    and ir:       "tp_qualifies I obs j i"
  shows "tp_qualifies I (insert_into_obsseq tp ts obs) j i"
proof -
  let ?obs' = "insert_into_obsseq tp ts obs"
  have nj: "fst (approximate_ts j obs) \<le> fst (approximate_ts j ?obs')
          \<and> snd (approximate_ts j ?obs') \<le> snd (approximate_ts j obs)"
    by (rule approximate_ts_insert_narrow[OF wf notlit tslo tshi])
  have ni: "fst (approximate_ts i obs) \<le> fst (approximate_ts i ?obs')
          \<and> snd (approximate_ts i ?obs') \<le> snd (approximate_ts i obs)"
    by (rule approximate_ts_insert_narrow[OF wf notlit tslo tshi])
  have L: "left I = 0 \<or> snd (approximate_ts j ?obs') + enat (left I) \<le> enat (fst (approximate_ts i ?obs'))"
  proof (cases "left I = 0")
    case True thus ?thesis by simp
  next
    case False
    hence "snd (approximate_ts j obs) + enat (left I) \<le> enat (fst (approximate_ts i obs))"
      using ir unfolding tp_qualifies_def by auto
    moreover have "snd (approximate_ts j ?obs') + enat (left I) \<le> snd (approximate_ts j obs) + enat (left I)"
      using nj by (simp add: add_right_mono)
    moreover have "enat (fst (approximate_ts i obs)) \<le> enat (fst (approximate_ts i ?obs'))"
      using ni by simp
    ultimately show ?thesis by (meson order_trans)
  qed
  have R: "snd (approximate_ts i ?obs') \<le> enat (fst (approximate_ts j ?obs')) + right I"
  proof -
    have "snd (approximate_ts i obs) \<le> enat (fst (approximate_ts j obs)) + right I"
      using ir unfolding tp_qualifies_def by auto
    moreover have "snd (approximate_ts i ?obs') \<le> snd (approximate_ts i obs)" using ni by simp
    moreover have "enat (fst (approximate_ts j obs)) + right I \<le> enat (fst (approximate_ts j ?obs')) + right I"
      using nj by (simp add: add_right_mono)
    ultimately show ?thesis by (meson order_trans)
  qed
  show ?thesis unfolding tp_qualifies_def using L R by simp
qed

lemma approximate_ts_insert_exact:
  assumes wf: "wf_obs_seq obs"
    and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
    and tslo: "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
    and tshi: "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
    and exact: "snd (approximate_ts m obs) = enat (fst (approximate_ts m obs))"
  shows "approximate_ts m (insert_into_obsseq tp ts obs) = approximate_ts m obs"
proof -
  let ?obs' = "insert_into_obsseq tp ts obs"
  have wf': "wf_obs_seq ?obs'" by (rule wf_obs_seq_insert_into_obsseq[OF wf notlit tslo tshi])
  define e' where "e' = the (find (inside_tp m) ?obs')"
  have fm': "find (inside_tp m) ?obs' = Some e'" using wf_obs_seq_find[OF wf'] by (simp add: e'_def obs_cover_def)
  have e'_mem: "e' \<in> set ?obs'" using fm' by (metis find_Some_iff nth_mem)
  have insm': "inside_tp m e'" using fm' by (metis find_Some_iff)
  have am': "approximate_ts m ?obs' = to_ts_range e'" by (rule approximate_ts_cover[OF wf' insm' e'_mem])
  from insert_into_obsseq_refines[OF wf notlit tslo tshi e'_mem] obtain e where
      e_obs: "e \<in> set obs" and cov: "\<And>j. inside_tp j e' \<Longrightarrow> inside_tp j e"
    and le1: "fst (to_ts_range e) \<le> fst (to_ts_range e')"
    and le2: "snd (to_ts_range e') \<le> snd (to_ts_range e)" by blast
  have insme: "inside_tp m e" using cov[OF insm'] .
  have am: "approximate_ts m obs = to_ts_range e" by (rule approximate_ts_cover[OF wf insme e_obs])
  have wfo': "wf_obs e'" using wf' e'_mem by (auto simp: wf_obs_seq_def list_all_iff)
  have b1: "enat (fst (to_ts_range e')) \<le> snd (to_ts_range e')" by (rule wf_obs_ts_le[OF wfo'])
  have exE: "snd (to_ts_range e) = enat (fst (to_ts_range e))" using exact am by simp
  have f1: "enat (fst (to_ts_range e)) \<le> enat (fst (to_ts_range e'))" using le1 by simp
  have f2: "snd (to_ts_range e') \<le> enat (fst (to_ts_range e))" using le2 exE by simp
  have back_: "enat (fst (to_ts_range e')) \<le> enat (fst (to_ts_range e))" using b1 f2 by (rule order_trans)
  have "enat (fst (to_ts_range e')) = enat (fst (to_ts_range e))" using back_ f1 by (rule order_antisym)
  hence eqf: "fst (to_ts_range e') = fst (to_ts_range e)" by simp
  have ge: "enat (fst (to_ts_range e)) \<le> snd (to_ts_range e')" using b1 eqf by simp
  have "snd (to_ts_range e') = enat (fst (to_ts_range e))" using f2 ge by (rule order_antisym)
  hence eqs: "snd (to_ts_range e') = snd (to_ts_range e)" using exE by simp
  have "to_ts_range e' = to_ts_range e" using eqf eqs by (metis prod.collapse)
  thus ?thesis using am' am by simp
qed

lemma insert_into_obsseq_mem_preserve:
  assumes wf: "wf_obs_seq obs" and mem: "e \<in> set obs" and ne: "\<not> inside_tp tp e" and tpne: "tp \<noteq> 0"
  shows "e \<in> set (insert_into_obsseq tp ts obs)"
proof -
  let ?i = "find_index_obs tp compare_tp obs"
  have il: "?i < length obs" and instp: "inside_tp tp (obs ! ?i)" using find_index_obs_inside[OF wf] by auto
  have neI: "e \<noteq> obs ! ?i" using ne instp by auto
  have "e \<in> set (take ?i obs @ obs ! ?i # drop (Suc ?i) obs)" using mem id_take_nth_drop[OF il] by simp
  hence e_in: "e \<in> set (take ?i obs) \<union> set (drop (Suc ?i) obs)" using neI by auto
  have suf_gen: "\<And>k. k < length obs \<Longrightarrow> (if k + 1 = length obs then [] else rev (take (length obs - k - 1) (rev obs))) = drop (Suc k) obs"
  proof -
    fix k assume kl: "k < length obs"
    show "(if k + 1 = length obs then [] else rev (take (length obs - k - 1) (rev obs))) = drop (Suc k) obs"
    proof (cases "k + 1 = length obs")
      case True thus ?thesis by simp
    next
      case neq: False
      have le: "Suc k \<le> length obs" using kl by simp
      have e1: "length obs - k - 1 = length obs - Suc k" by simp
      have e2: "length obs - (length obs - Suc k) = Suc k" using le by (rule diff_diff_cancel)
      have "rev (take (length obs - k - 1) (rev obs)) = drop (Suc k) obs" by (simp add: take_rev e1 e2)
      thus ?thesis using neq by simp
    qed
  qed
  have suf: "(if ?i + 1 = length obs then [] else rev (take (length obs - ?i - 1) (rev obs))) = drop (Suc ?i) obs"
    by (rule suf_gen[OF il])
  show "e \<in> set (insert_into_obsseq tp ts obs)"
    using e_in tpne suf unfolding insert_into_obsseq_def Let_def by (auto split: obs.splits if_splits)
qed

lemma insert_preserves_lit_cover:
  assumes wf: "wf_obs_seq obs"
    and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
    and tslo: "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
    and tshi: "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
    and tpne: "tp \<noteq> 0"
    and lit_p: "find (inside_tp p) obs = Some (Literal p tsp)"
  shows "find (inside_tp p) (insert_into_obsseq tp ts obs) = Some (Literal p tsp)"
proof -
  let ?obs' = "insert_into_obsseq tp ts obs"
  have wf': "wf_obs_seq ?obs'" by (rule wf_obs_seq_insert_into_obsseq[OF wf notlit tslo tshi])
  have memp: "Literal p tsp \<in> set obs" using lit_p by (metis find_Some_iff nth_mem)
  have insp: "inside_tp p (Literal p tsp)" by simp
  let ?i = "find_index_obs tp compare_tp obs"
  have il: "?i < length obs" and instp: "inside_tp tp (obs ! ?i)" using find_index_obs_inside[OF wf] by auto
  have memi: "obs ! ?i \<in> set obs" using il by simp
  have pne: "p \<noteq> tp"
  proof
    assume eq: "p = tp"
    have itp: "inside_tp tp (Literal p tsp)" using insp eq by simp
    have "obs ! ?i = Literal p tsp" by (rule cover_entry_unique[OF wf memi memp instp itp])
    thus False using notlit eq by auto
  qed
  have notin: "\<not> inside_tp tp (Literal p tsp)" using pne by simp
  have memp': "Literal p tsp \<in> set ?obs'" by (rule insert_into_obsseq_mem_preserve[OF wf memp notin tpne])
  have fp': "find (inside_tp p) ?obs' = Some (obs_cover p ?obs')" by (rule wf_obs_seq_find[OF wf'])
  have covmem: "obs_cover p ?obs' \<in> set ?obs'" using fp' by (metis find_Some_iff nth_mem)
  have covins: "inside_tp p (obs_cover p ?obs')" using fp' by (metis find_Some_iff)
  have "obs_cover p ?obs' = Literal p tsp" by (rule cover_entry_unique[OF wf' covmem memp' covins insp])
  thus ?thesis using fp' by simp
qed

lemma obs_cover_mem_inside:
  assumes wf: "wf_obs_seq obs"
  shows "obs_cover k obs \<in> set obs" and "inside_tp k (obs_cover k obs)"
  using wf_obs_seq_find[OF wf, of k] by (metis find_Some_iff nth_mem) (metis find_Some_iff wf wf_obs_seq_find)

lemma find_index_obs_cover:
  assumes wf: "wf_obs_seq obs"
  shows "obs ! (find_index_obs tp compare_tp obs) = obs_cover tp obs"
proof -
  have il: "find_index_obs tp compare_tp obs < length obs"
    and ins: "inside_tp tp (obs ! find_index_obs tp compare_tp obs)"
    using find_index_obs_inside[OF wf] by auto
  have mem: "obs ! find_index_obs tp compare_tp obs \<in> set obs" using il by simp
  have f: "find (inside_tp tp) obs = Some (obs_cover tp obs)" by (rule wf_obs_seq_find[OF wf])
  have cm: "obs_cover tp obs \<in> set obs" using f by (metis find_Some_iff nth_mem)
  have ci: "inside_tp tp (obs_cover tp obs)" using f by (metis find_Some_iff)
  show ?thesis by (rule cover_entry_unique[OF wf mem cm ins ci])
qed

lemma obs_cover_zero:
  assumes wf: "wf_obs_seq obs"
  shows "obs_cover 0 obs = obs ! 0"
proof -
  have nz: "obs \<noteq> []" using wf by (simp add: wf_obs_seq_def)
  have "obs_start (hd obs) = 0" using wf by (simp add: wf_obs_seq_def)
  hence ins0: "inside_tp 0 (obs ! 0)" using nz by (cases "obs ! 0") (auto simp: hd_conv_nth)
  have mem0: "obs ! 0 \<in> set obs" using nz by auto
  have f: "find (inside_tp 0) obs = Some (obs_cover 0 obs)" by (rule wf_obs_seq_find[OF wf])
  have cm: "obs_cover 0 obs \<in> set obs" using f by (metis find_Some_iff nth_mem)
  have ci: "inside_tp 0 (obs_cover 0 obs)" using f by (metis find_Some_iff)
  show ?thesis by (rule cover_entry_unique[OF wf cm mem0 ci ins0])
qed

lemma insert_frag_lit:
  assumes wf: "wf_obs_seq obs"
      and notlit: "\<And>u. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp u"
  shows "Literal tp ts \<in> set (insert_into_obsseq tp ts obs)"
proof (cases "tp = 0")
  case False
  show ?thesis unfolding insert_into_obsseq_def Let_def
    using False by (auto split: obs.splits if_splits)
next
  case True
  have c0: "obs ! 0 = obs_cover tp obs" using obs_cover_zero[OF wf] True by simp
  have idx: "obs ! (find_index_obs tp compare_tp obs) = obs_cover tp obs" by (rule find_index_obs_cover[OF wf])
  have nl0: "\<And>u. obs ! 0 \<noteq> Literal tp u" using notlit c0 idx by metis
  have nz: "obs \<noteq> []" using wf by (simp add: wf_obs_seq_def)
  have st0: "obs_start (obs ! 0) = 0" using wf nz by (simp add: wf_obs_seq_def hd_conv_nth)
  show ?thesis
  proof (cases "obs ! 0")
    case (Literal a x)
    have "a = 0" using st0 Literal by simp
    thus ?thesis using nl0[of x] Literal True by simp
  next
    case (Interval a x b y)
    thus ?thesis unfolding insert_into_obsseq_def Let_def using True by (auto split: if_splits)
  next
    case (InfInterval a x)
    thus ?thesis unfolding insert_into_obsseq_def Let_def using True by (auto split: if_splits)
  qed
qed

lemma insert_cover_at:
  assumes wf: "wf_obs_seq obs"
      and notlit: "\<And>u. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp u"
      and tslo: "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi: "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
  shows "find (inside_tp tp) (insert_into_obsseq tp ts obs) = Some (Literal tp ts)"
proof -
  have wf': "wf_obs_seq (insert_into_obsseq tp ts obs)" by (rule wf_obs_seq_insert_into_obsseq[OF wf notlit tslo tshi])
  have mem: "Literal tp ts \<in> set (insert_into_obsseq tp ts obs)" by (rule insert_frag_lit[OF wf notlit])
  have ins: "inside_tp tp (Literal tp ts)" by simp
  have "obs_cover tp (insert_into_obsseq tp ts obs) = Literal tp ts"
    by (rule cover_entry_unique[OF wf' obs_cover_mem_inside(1)[OF wf'] mem obs_cover_mem_inside(2)[OF wf'] ins])
  thus ?thesis using wf_obs_seq_find[OF wf'] by simp
qed

lemma insert_mem_preserve:
  assumes wf: "wf_obs_seq obs" and mem: "e \<in> set obs" and ne: "\<not> inside_tp tp e"
  shows "e \<in> set (insert_into_obsseq tp ts obs)"
proof (cases "tp = 0")
  case False show ?thesis by (rule insert_into_obsseq_mem_preserve[OF wf mem ne False])
next
  case True
  have nz: "obs \<noteq> []" using wf by (simp add: wf_obs_seq_def)
  have "obs_start (hd obs) = 0" using wf by (simp add: wf_obs_seq_def)
  hence ins0: "inside_tp 0 (obs ! 0)" using nz by (cases "obs ! 0") (auto simp: hd_conv_nth)
  have ne0: "e \<noteq> obs ! 0" using ne True ins0 by auto
  have e_tl: "e \<in> set (tl obs)" using mem ne0 nz by (metis hd_conv_nth list.collapse set_ConsD)
  have tl_eq: "rev (butlast (rev obs)) = tl obs" by simp
  show ?thesis
  proof (cases "1 < length obs")
    case llen: True
    show ?thesis using e_tl llen True tl_eq
      unfolding insert_into_obsseq_def Let_def by (auto split: obs.splits)
  next
    case False
    hence "tl obs = []" using nz by (cases obs) auto
    thus ?thesis using e_tl by simp
  qed
qed

lemma insert_frag_pre:
  assumes wf: "wf_obs_seq obs"
      and cvI: "obs_cover tp obs = Interval a x b y \<and> a < tp \<or> obs_cover tp obs = InfInterval a x \<and> a < tp"
  shows "Interval a x (tp - 1) ts \<in> set (insert_into_obsseq tp ts obs)"
proof -
  have idx: "obs ! (find_index_obs tp compare_tp obs) = obs_cover tp obs" by (rule find_index_obs_cover[OF wf])
  have tpne: "tp \<noteq> 0" using cvI by auto
  show ?thesis using cvI unfolding insert_into_obsseq_def Let_def idx
    using tpne by (auto split: if_splits)
qed

lemma insert_frag_post_int:
  assumes wf: "wf_obs_seq obs"
      and cvI: "obs_cover tp obs = Interval a x b y" and bgt: "tp < b"
  shows "Interval (tp + 1) ts b y \<in> set (insert_into_obsseq tp ts obs)"
proof -
  have idx: "obs ! (find_index_obs tp compare_tp obs) = obs_cover tp obs" by (rule find_index_obs_cover[OF wf])
  show ?thesis
  proof (cases "tp = 0")
    case False
    show ?thesis using cvI bgt unfolding insert_into_obsseq_def Let_def idx
      using False by (auto split: if_splits)
  next
    case True
    have c0: "obs ! 0 = Interval a x b y" using obs_cover_zero[OF wf] True cvI by simp
    show ?thesis unfolding insert_into_obsseq_def Let_def
      using True c0 bgt by (auto split: if_splits)
  qed
qed

lemma insert_frag_post_inf:
  assumes wf: "wf_obs_seq obs"
      and cvI: "obs_cover tp obs = InfInterval a x"
  shows "InfInterval (tp + 1) ts \<in> set (insert_into_obsseq tp ts obs)"
proof -
  have idx: "obs ! (find_index_obs tp compare_tp obs) = obs_cover tp obs" by (rule find_index_obs_cover[OF wf])
  show ?thesis
  proof (cases "tp = 0")
    case False
    show ?thesis using cvI unfolding insert_into_obsseq_def Let_def idx
      using False by (auto split: if_splits)
  next
    case True
    have c0: "obs ! 0 = InfInterval a x" using obs_cover_zero[OF wf] True cvI by simp
    show ?thesis unfolding insert_into_obsseq_def Let_def
      using True c0 by (auto split: if_splits)
  qed
qed

lemma insert_cover_preserve:
  assumes wf: "wf_obs_seq obs"
      and notlit: "\<And>u. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp u"
      and tslo: "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi: "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and nk: "\<not> inside_tp k (obs_cover tp obs)"
  shows "find (inside_tp k) (insert_into_obsseq tp ts obs) = find (inside_tp k) obs"
proof -
  have wf': "wf_obs_seq (insert_into_obsseq tp ts obs)" by (rule wf_obs_seq_insert_into_obsseq[OF wf notlit tslo tshi])
  let ?e = "obs_cover k obs"
  have em: "?e \<in> set obs" and ei: "inside_tp k ?e" using obs_cover_mem_inside[OF wf] by auto
  have netp: "\<not> inside_tp tp ?e"
  proof
    assume "inside_tp tp ?e"
    hence "?e = obs_cover tp obs"
      by (rule cover_entry_unique[OF wf em obs_cover_mem_inside(1)[OF wf] _ obs_cover_mem_inside(2)[OF wf]])
    thus False using nk ei by simp
  qed
  have mem': "?e \<in> set (insert_into_obsseq tp ts obs)" by (rule insert_mem_preserve[OF wf em netp])
  have "obs_cover k (insert_into_obsseq tp ts obs) = ?e"
    by (rule cover_entry_unique[OF wf' obs_cover_mem_inside(1)[OF wf'] mem' obs_cover_mem_inside(2)[OF wf'] ei])
  thus ?thesis using wf_obs_seq_find[OF wf'] wf_obs_seq_find[OF wf] by simp
qed

lemma insert_cover_inside_lt:
  assumes wf: "wf_obs_seq obs"
      and notlit: "\<And>u. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp u"
      and tslo: "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi: "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and ik: "inside_tp k (obs_cover tp obs)" and klt: "k < tp"
  shows "find (inside_tp k) (insert_into_obsseq tp ts obs)
         = Some (Interval (obs_start (obs_cover tp obs)) (fst (to_ts_range (obs_cover tp obs))) (tp - 1) ts)"
proof -
  have wf': "wf_obs_seq (insert_into_obsseq tp ts obs)" by (rule wf_obs_seq_insert_into_obsseq[OF wf notlit tslo tshi])
  have idx: "obs ! (find_index_obs tp compare_tp obs) = obs_cover tp obs" by (rule find_index_obs_cover[OF wf])
  have cvtp: "inside_tp tp (obs_cover tp obs)" by (rule obs_cover_mem_inside(2)[OF wf])
  have notlitcv: "\<And>u. obs_cover tp obs \<noteq> Literal tp u" using notlit idx by metis
  show ?thesis
  proof (cases "obs_cover tp obs")
    case (Literal m u)
    have "m = tp" using cvtp Literal by simp
    thus ?thesis using notlitcv[of u] Literal by simp
  next
    case (Interval a x b y)
    have ak: "a \<le> k" using ik Interval by simp
    hence alt: "a < tp" using klt by simp
    have frag: "Interval a x (tp - 1) ts \<in> set (insert_into_obsseq tp ts obs)"
      using insert_frag_pre[OF wf] Interval alt by simp
    have insf: "inside_tp k (Interval a x (tp - 1) ts)" using ak klt by simp
    have "obs_cover k (insert_into_obsseq tp ts obs) = Interval a x (tp - 1) ts"
      by (rule cover_entry_unique[OF wf' obs_cover_mem_inside(1)[OF wf'] frag obs_cover_mem_inside(2)[OF wf'] insf])
    thus ?thesis using wf_obs_seq_find[OF wf'] Interval by simp
  next
    case (InfInterval a x)
    have ak: "a \<le> k" using ik InfInterval by simp
    hence alt: "a < tp" using klt by simp
    have frag: "Interval a x (tp - 1) ts \<in> set (insert_into_obsseq tp ts obs)"
      using insert_frag_pre[OF wf] InfInterval alt by simp
    have insf: "inside_tp k (Interval a x (tp - 1) ts)" using ak klt by simp
    have "obs_cover k (insert_into_obsseq tp ts obs) = Interval a x (tp - 1) ts"
      by (rule cover_entry_unique[OF wf' obs_cover_mem_inside(1)[OF wf'] frag obs_cover_mem_inside(2)[OF wf'] insf])
    thus ?thesis using wf_obs_seq_find[OF wf'] InfInterval by simp
  qed
qed

lemma insert_cover_inside_gt:
  assumes wf: "wf_obs_seq obs"
      and notlit: "\<And>u. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp u"
      and tslo: "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi: "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and ik: "inside_tp k (obs_cover tp obs)" and kgt: "tp < k"
  shows "approximate_ts k (insert_into_obsseq tp ts obs) = (ts, snd (to_ts_range (obs_cover tp obs)))
       \<and> (\<forall>u. find (inside_tp k) (insert_into_obsseq tp ts obs) \<noteq> Some (Literal k u))"
proof -
  have wf': "wf_obs_seq (insert_into_obsseq tp ts obs)" by (rule wf_obs_seq_insert_into_obsseq[OF wf notlit tslo tshi])
  have idx: "obs ! (find_index_obs tp compare_tp obs) = obs_cover tp obs" by (rule find_index_obs_cover[OF wf])
  have cvtp: "inside_tp tp (obs_cover tp obs)" by (rule obs_cover_mem_inside(2)[OF wf])
  have notlitcv: "\<And>u. obs_cover tp obs \<noteq> Literal tp u" using notlit idx by metis
  show ?thesis
  proof (cases "obs_cover tp obs")
    case (Literal m u)
    have "m = tp" using cvtp Literal by simp
    thus ?thesis using notlitcv[of u] Literal by simp
  next
    case (Interval a x b y)
    have kb: "k \<le> b" using ik Interval by simp
    hence bgt: "tp < b" using kgt by simp
    have frag: "Interval (tp + 1) ts b y \<in> set (insert_into_obsseq tp ts obs)"
      using insert_frag_post_int[OF wf] Interval bgt by simp
    have insf: "inside_tp k (Interval (tp + 1) ts b y)" using kgt kb by simp
    have cv': "obs_cover k (insert_into_obsseq tp ts obs) = Interval (tp + 1) ts b y"
      by (rule cover_entry_unique[OF wf' obs_cover_mem_inside(1)[OF wf'] frag obs_cover_mem_inside(2)[OF wf'] insf])
    have fnd: "find (inside_tp k) (insert_into_obsseq tp ts obs) = Some (Interval (tp + 1) ts b y)"
      using wf_obs_seq_find[OF wf'] cv' by simp
    have ap: "approximate_ts k (insert_into_obsseq tp ts obs) = to_ts_range (obs_cover k (insert_into_obsseq tp ts obs))"
      by (rule approximate_ts_cover[OF wf' obs_cover_mem_inside(2)[OF wf'] obs_cover_mem_inside(1)[OF wf']])
    show ?thesis using ap cv' fnd Interval by simp
  next
    case (InfInterval a x)
    have frag: "InfInterval (tp + 1) ts \<in> set (insert_into_obsseq tp ts obs)"
      using insert_frag_post_inf[OF wf] InfInterval by simp
    have insf: "inside_tp k (InfInterval (tp + 1) ts)" using kgt by simp
    have cv': "obs_cover k (insert_into_obsseq tp ts obs) = InfInterval (tp + 1) ts"
      by (rule cover_entry_unique[OF wf' obs_cover_mem_inside(1)[OF wf'] frag obs_cover_mem_inside(2)[OF wf'] insf])
    have fnd: "find (inside_tp k) (insert_into_obsseq tp ts obs) = Some (InfInterval (tp + 1) ts)"
      using wf_obs_seq_find[OF wf'] cv' by simp
    have ap: "approximate_ts k (insert_into_obsseq tp ts obs) = to_ts_range (obs_cover k (insert_into_obsseq tp ts obs))"
      by (rule approximate_ts_cover[OF wf' obs_cover_mem_inside(2)[OF wf'] obs_cover_mem_inside(1)[OF wf']])
    show ?thesis using ap cv' fnd InfInterval by simp
  qed
qed

lemma cover_order:
  assumes wf: "wf_obs_seq obs" and mn: "m < n" and nin: "\<not> inside_tp n (obs_cover m obs)"
  shows "snd (to_ts_range (obs_cover m obs)) \<le> enat (fst (to_ts_range (obs_cover n obs)))"
proof -
  let ?cm = "obs_cover m obs" and ?cn = "obs_cover n obs"
  have cmm: "?cm \<in> set obs" and cmi: "inside_tp m ?cm" using obs_cover_mem_inside[OF wf] by auto
  have cnm: "?cn \<in> set obs" and cni: "inside_tp n ?cn" using obs_cover_mem_inside[OF wf] by auto
  obtain i where i: "i < length obs" "obs ! i = ?cm" using cmm by (metis in_set_conv_nth)
  obtain j where j: "j < length obs" "obs ! j = ?cn" using cnm by (metis in_set_conv_nth)
  have srt: "obs_sorted obs" and wfo: "list_all wf_obs obs" using wf by (simp_all add: wf_obs_seq_def)
  have ij: "i < j"
  proof (rule ccontr)
    assume "\<not> i < j"
    then consider (eq) "i = j" | (gt) "j < i" by linarith
    thus False
    proof cases
      case eq
      hence "?cm = ?cn" using i j by simp
      thus False using nin cni by simp
    next
      case gt
      have gap: "obs_end (obs ! j) < obs_start (obs ! i)" by (rule entry_gap[OF wf gt i(1)])
      have ninf: "\<not> is_Inf (obs ! j)" using not_last_not_Inf[OF wf] gt i(1) by simp
      have "n \<le> obs_end ?cn" using cni ninf j(2) by (cases "obs_cover n obs") auto
      moreover have "obs_start ?cm \<le> m" using cmi by (cases "obs_cover m obs") auto
      ultimately show False using gap i j mn by simp
    qed
  qed
  have sij: "Suc i \<le> j" using ij by simp
  have step: "obs_lt (obs ! i) (obs ! Suc i)" by (rule obs_sorted_nth[OF srt]) (use sij j(1) in simp)
  have a: "snd (to_ts_range (obs ! i)) \<le> enat (fst (to_ts_range (obs ! Suc i)))"
    using step by (simp add: obs_lt_alt)
  have b: "fst (to_ts_range (obs ! Suc i)) \<le> fst (to_ts_range (obs ! j))"
    using to_ts_mono_idx[OF srt wfo sij j(1)] by simp
  show ?thesis using a b i j by (metis enat_ord_simps(1) order_trans)
qed

datatype Temporal = Future | Past

definition special_certain :: "Temporal \<Rightarrow> Interval.\<I> \<Rightarrow> obs_seq \<Rightarrow> tp \<Rightarrow> bool" where
  "special_certain mode I obs tp =
     (if mode = Temporal.Past then tp_qualifies I obs tp (tp + 1) else tp_qualifies I obs (tp - 1) tp)"

lemma special_certain_obs_mono:
  assumes wfobs:  "wf_obs_seq obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and c:      "special_certain mode I obs j"
  shows "special_certain mode I (insert_into_obsseq tp ts obs) j"
  using c approximation_obs_mono[OF wfobs notlit tslo tshi]
  by (auto simp: special_certain_def split: if_splits)

lemma special_certain_insert_det:
  assumes wfobs:  "wf_obs_seq obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and ex:     "\<And>p. p < b \<Longrightarrow> snd (approximate_ts p obs) = enat (fst (approximate_ts p obs))"
      and jb:     "(if mode = Temporal.Past then j + 1 else j) < b"
  shows "special_certain mode I (insert_into_obsseq tp ts obs) j = special_certain mode I obs j"
proof (cases "mode = Temporal.Past")
  case True
  have e1: "approximate_ts j (insert_into_obsseq tp ts obs) = approximate_ts j obs"
    using approximate_ts_insert_exact[OF wfobs notlit tslo tshi ex[of j]] jb True by auto
  have e2: "approximate_ts (j + 1) (insert_into_obsseq tp ts obs) = approximate_ts (j + 1) obs"
    using approximate_ts_insert_exact[OF wfobs notlit tslo tshi ex[of "j + 1"]] jb True by auto
  show ?thesis using True e1 e2 special_certain_def tp_qualifies_def by presburger
next
  case False
  have e1: "approximate_ts (j - 1) (insert_into_obsseq tp ts obs) = approximate_ts (j - 1) obs"
    using approximate_ts_insert_exact[OF wfobs notlit tslo tshi ex[of "j - 1"]] jb False by auto
  have e2: "approximate_ts j (insert_into_obsseq tp ts obs) = approximate_ts j obs"
    using approximate_ts_insert_exact[OF wfobs notlit tslo tshi ex[of j]] jb False by auto
  show ?thesis using False e1 e2 special_certain_def tp_qualifies_def by presburger
qed

end
