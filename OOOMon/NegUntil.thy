(*  NegUntil on the range wire: the event-kind preservation branches that the Future _extend
    chain does not already cover, plus the output-delta and maximality layer.

    Split off NegTemporalRangeFut for the reason NegSinceBatch was split off NegSince: the
    Future _extend chain is 1000 lines that nothing here changes, and every increment below its
    top would re-check all of it.

    The organising fact is the one recorded at NegTemporalRangeFut's refutation section: the Past
    _gc bridges swap the COLLECTED break list for the FULL one, and in Future mode that swap is
    false below the collection floor.  The repair is reach_pseq_below_anchor_cong, sound at an
    anchor at or above the floor, and every bridge here is stated so that its anchor obligation is
    discharged by a premise the event already carries -- for a beta arrival, by m \<le> i, which is
    the arrival's own liveness fact.
*)

theory NegUntil
  imports NegTemporal
begin

section \<open>Beta-arrival preservation at a FIXED completed set, Future mode\<close>

text \<open>\<^bold>\<open>The Future twin of \<open>wf_Sats_live_insert_neg_beta_in_sats_gc\<close>, and the one
  step that is not a transcription.\<close>  The Past bridge swaps the operator's garbage-collected
  break list for the FULL verdict list of the widened channel in ONE move, by
  \<open>anti_gaps_live_above_eq\<close>: a Past anti-run starts at a live anchor and goes up, and
  collection only ever drops points below the frontier.  In Future mode that move is refuted
  (\<open>reach_collected_pseq_swap_below_floor_fails\<close>), so the swap is done in three, and each
  one is licensed separately:

  \<^item> the operator's collected list \<open>pseq\<close> against the FULL list of the real alpha
    verdicts, at the anchor \<open>i\<close> -- \<open>reach_pseq_below_anchor_cong\<close>, whose premise is
    \<open>m \<le> i\<close> and nothing else;
  \<^item> the full list PLUS the holes against the full list of the widened channel -- a set
    EQUALITY (\<open>set_anti_gaps\<close>), so \<open>get_anti_sequence_Future_max_cong\<close> takes it with
    both premises trivial;
  \<^item> the widened channel's full list against its own REACH-AWARE collection, which is the
    break list the prefix lemma is stated at -- \<open>reach_pseq_below_anchor_cong\<close> again, at the
    same anchor.

  The reach-aware collection of the widened channel is not the operator's list with the holes
  appended, and it is not asserted to be: it is constructed here as a sorted list of its own set and
  related to the operator's list only through the two congruences.  That is what keeps the lemma
  free of any hypothesis about where the holes sit relative to the floor.\<close>

lemma wf_Sats_fut_live_insert_neg_beta_in_sats_gc:
  assumes wf:       "wf_Sats_fut_live m proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v sats"
      and invreach: "set pseq = {k. (proj v, k) \<in> ooov\<alpha>
                       \<and> (m \<le> k \<or> \<not> (\<exists>j. (proj v, j) \<in> ooov\<alpha> \<and> k < j \<and> j < m))}"
      and wfobs:    "wf_obs_seq obs"
      and mi:       "m \<le> i"
  shows "wf_Sats_fut_live m proj I obs (absent (set_of ta) ooov\<alpha>) (insert (v, i) ooov\<beta>) v
           (fst (insert_neg_beta_in_sats sats Temporal.Future i I obs
                  (if Suc (tps_top ta) < i then i else rget_anti_sequence_fut pseq ta i)))"
proof -
  define B where "B = synth ta ooov\<alpha>"
  have abs: "absent (set_of ta) ooov\<alpha> = absent_below (Suc (tps_top ta)) B"
    unfolding B_def by (rule absent_eq_absent_below_synth)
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
  have finB: "finite {k. (proj v, k) \<in> B}" unfolding B_def by (rule finite_rsynth_key[OF finA])
  have finR: "finite {k. (proj v, k) \<in> B
                 \<and> (m \<le> k \<or> \<not> (\<exists>j. (proj v, j) \<in> B \<and> k < j \<and> j < m))}"
    by (rule finite_subset[of _ "{k. (proj v, k) \<in> B}"]) (use finB in auto)
  define pseqR where "pseqR = sorted_list_of_set {k. (proj v, k) \<in> B
                 \<and> (m \<le> k \<or> \<not> (\<exists>j. (proj v, j) \<in> B \<and> k < j \<and> j < m))}"
  have setR: "set pseqR = {k. (proj v, k) \<in> B
                 \<and> (m \<le> k \<or> \<not> (\<exists>j. (proj v, j) \<in> B \<and> k < j \<and> j < m))}"
    unfolding pseqR_def using finR by simp
  have setgap: "set (anti_gaps pseqF ta) = {k. (proj v, k) \<in> B}"
    unfolding B_def by (rule set_anti_gaps[OF setF])
  text \<open>Step one: the operator's collected list against the full verdict list, at the anchor.\<close>
  have stepA: "rget_anti_sequence_fut pseq ta i = rget_anti_sequence_fut pseqF ta i"
  proof -
    have C: "({g \<in> set pseq. g < i} = {}) = ({g \<in> set pseqF. g < i} = {})
           \<and> ({g \<in> set pseq. g < i} \<noteq> {}
                \<longrightarrow> Max {g \<in> set pseq. g < i} = Max {g \<in> set pseqF. g < i})"
      by (rule reach_pseq_below_anchor_cong[OF invreach setF mi])
    have e: "({g \<in> set pseq. g < i} = {}) = ({g \<in> set pseqF. g < i} = {})"
      by (rule conjunct1[OF C])
    have mxx: "{g \<in> set pseq. g < i} \<noteq> {}
                 \<Longrightarrow> Max {g \<in> set pseq. g < i} = Max {g \<in> set pseqF. g < i}"
      using conjunct2[OF C] by blast
    show ?thesis by (rule rget_anti_sequence_fut_pseq_cong[OF e mxx])
  qed
  text \<open>Steps two and three at once: the widened channel's full list is the gapped list by a set
    equality, and its reach-aware collection agrees with it at the anchor.\<close>
  have D: "({g \<in> set pseqR. g < i} = {}) = ({g \<in> set (anti_gaps pseqF ta). g < i} = {})
         \<and> ({g \<in> set pseqR. g < i} \<noteq> {}
              \<longrightarrow> Max {g \<in> set pseqR. g < i}
                  = Max {g \<in> set (anti_gaps pseqF ta). g < i})"
    by (rule reach_pseq_below_anchor_cong[OF setR setgap mi])
  have e2: "({g \<in> set (anti_gaps pseqF ta). g < i} = {}) = ({g \<in> set pseqR. g < i} = {})"
    by (rule sym[OF conjunct1[OF D]])
  have m2: "{g \<in> set (anti_gaps pseqF ta). g < i} \<noteq> {}
              \<Longrightarrow> Max {g \<in> set (anti_gaps pseqF ta). g < i} = Max {g \<in> set pseqR. g < i}"
  proof -
    assume ne: "{g \<in> set (anti_gaps pseqF ta). g < i} \<noteq> {}"
    have neR: "{g \<in> set pseqR. g < i} \<noteq> {}"
    proof (rule notI)
      assume Z: "{g \<in> set pseqR. g < i} = {}"
      have "{g \<in> set (anti_gaps pseqF ta). g < i} = {}"
        by (rule iffD1[OF conjunct1[OF D], OF Z])
      thus False using ne by simp
    qed
    have "Max {g \<in> set pseqR. g < i} = Max {g \<in> set (anti_gaps pseqF ta). g < i}"
      using conjunct2[OF D] neR by blast
    thus "Max {g \<in> set (anti_gaps pseqF ta). g < i} = Max {g \<in> set pseqR. g < i}" by simp
  qed
  have stepBC: "get_anti_sequence Temporal.Future (anti_gaps pseqF ta) i (Suc (tps_top ta) - 1)
              = get_anti_sequence Temporal.Future pseqR i (Suc (tps_top ta) - 1)"
    by (rule get_anti_sequence_Future_max_cong[OF e2 m2])
  have send: "rget_anti_sequence_fut pseq ta i
            = get_anti_sequence Temporal.Future pseqR i (Suc (tps_top ta) - 1)"
  proof -
    have "rget_anti_sequence_fut pseq ta i = rget_anti_sequence_fut pseqF ta i" by (rule stepA)
    also have "\<dots> = get_anti_sequence Temporal.Future (anti_gaps pseqF ta) i
                      (Suc (tps_top ta) - 1)"
      by (rule rget_anti_sequence_fut_prefix_form)
    also have "\<dots> = get_anti_sequence Temporal.Future pseqR i (Suc (tps_top ta) - 1)"
      by (rule stepBC)
    finally show ?thesis .
  qed
  have ifeq: "(if Suc (tps_top ta) < i then i else rget_anti_sequence_fut pseq ta i)
            = (if Suc (tps_top ta) < i then i
               else get_anti_sequence Temporal.Future pseqR i (Suc (tps_top ta) - 1))"
    using send by simp
  show ?thesis unfolding abs ifeq
    by (rule neg_beta_cell_wf_reachfut[where proj = proj and v = v,
             OF wf[unfolded abs] setR wfobs mi])
qed


section \<open>The invariant is preserved by a beta verdict, Future mode\<close>

text \<open>The transcription of \<open>wf_negi_gc_insert_neg_beta_fut\<close>  (prefix development) with
  the same two substitutions the Past range twin made: the prefix's frontier premises
  \<open>wm\<^sub>\<beta> \<le> i\<close> and \<open>m \<le> wm\<^sub>\<beta>\<close> become the wire's own freshness fact on
  channel 2 plus the GC floor, and the per-key appeal goes through the \<open>_gc\<close> bridge above.
  The absence set does not move -- a beta verdict changes the BETA set -- so there is no redirect to
  spend, and the reach-aware \<open>pseq\<close> conjunct is literally unchanged on both sides.\<close>

lemma rwf_negi_gc_rinsert_neg_beta_fut:
  assumes wf:  "rwf_negi_gc Temporal.Future m dn ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs
                  back_index sats_seqs"
      and nc:  "\<not> covered (dn (2 :: 2)) i"
      and mle: "m \<le> hull_of (dn (2 :: 2))"
  shows "rwf_negi_gc Temporal.Future m dn ooov\<alpha> (insert (v, i) ooov\<beta>) \<alpha> \<beta> proj I obs attrs
           (back_index_add_\<beta> (proj v) v back_index)
           (fst (insert_neg_beta_fut (proj v) v i I obs (dn (1 :: 2)) sats_seqs))"
proof -
  let ?R = "\<lambda>\<alpha>_key. {i. (\<alpha>_key, i) \<in> ooov\<alpha>
                       \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> i < j \<and> j < m))}"
  let ?\<beta>' = "insert (v, i) ooov\<beta>"
  let ?bi' = "back_index_add_\<beta> (proj v) v back_index"
  let ?ss' = "fst (insert_neg_beta_fut (proj v) v i I obs (dn (1 :: 2)) sats_seqs)"
  let ?A = "absent (set_of (dn (1 :: 2))) ooov\<alpha>"
  have hi: "hull_of (dn (2 :: 2)) \<le> i" by (rule not_covered_ge_hull[OF nc])
  have mi: "m \<le> i" using mle hi by simp
  from wf[unfolded rwf_negi_gc_Future_unfold]
  have S3: "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)"
   and Sobs: "wf_obs_seq obs" and S5: "attrs (1 :: 2) = fv_tra \<alpha>" and S6: "attrs (2 :: 2) = fv_tra \<beta>"
   and S7: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>" and S8: "length (attrs 1) \<le> length (attrs 2)"
   and S9: "distinct (attrs 1)" and S10: "distinct (attrs 2)"
   and BIp: "\<forall>(a, bs)\<in>set back_index. \<forall>b\<in>set bs. a = proj b"
   and dist\<alpha>: "distinct (back_index_all_\<alpha> back_index)" by blast+
  from wf[unfolded rwf_negi_gc_Future_unfold] have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
          wf_Sats_fut_live m proj I obs ?A ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
        \<and> (set pseq = ?R \<alpha>_key)
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> ?R \<alpha>_key = {}"
    by meson
  from wf[unfolded rwf_negi_gc_Future_unfold] have OLDdt: "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> m \<le> j \<longrightarrow>
       (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats)"
    by meson
  have keys: "fst ` set ?bi' = insert (proj v) (fst ` set back_index)"
    by (metis fst_set_back_index_add_\<beta>)
  have BIp': "\<forall>(a, bs)\<in>set ?bi'. \<forall>b\<in>set bs. a = proj b"
    by (rule back_index_add_\<beta>_proj[OF BIp refl])
  have dist\<alpha>': "distinct (back_index_all_\<alpha> ?bi')"
    by (rule back_index_add_\<beta>_distinct_all_\<alpha>[OF dist\<alpha>])
  have PK': "\<forall>\<alpha>_key \<beta>_key. case ?ss' \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ?\<beta>' \<and> \<alpha>_key = proj \<beta>_key \<and>
          wf_Sats_fut_live m proj I obs ?A ?\<beta>' \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set ?bi'
        \<and> set (back_index_all_\<beta> \<alpha>_key ?bi') = dom inner
        \<and> (set pseq = ?R \<alpha>_key)
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set ?bi' \<and> ?R \<alpha>_key = {}"
  proof (intro allI)
    fix \<alpha>_key \<beta>_key
    note hk = PKin[rule_format, of \<alpha>_key \<beta>_key]
    show "case ?ss' \<alpha>_key of
        Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
          Some sats \<Rightarrow> \<beta>_key \<in> fst ` ?\<beta>' \<and> \<alpha>_key = proj \<beta>_key \<and>
            wf_Sats_fut_live m proj I obs ?A ?\<beta>' \<beta>_key sats
        | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set ?bi'
          \<and> set (back_index_all_\<beta> \<alpha>_key ?bi') = dom inner
          \<and> (set pseq = ?R \<alpha>_key)
      | None \<Rightarrow> \<alpha>_key \<notin> fst ` set ?bi' \<and> ?R \<alpha>_key = {}"
    proof (cases "\<alpha>_key = proj v")
      case False
      have ss: "?ss' \<alpha>_key = sats_seqs \<alpha>_key"
        by (auto simp: insert_neg_beta_fut_def Let_def case_prod_beta False fun_upd_other
                 split: option.splits prod.splits)
      have ink: "(\<alpha>_key \<in> fst ` set ?bi') = (\<alpha>_key \<in> fst ` set back_index)"
        using False keys by auto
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
          and ic: "case inner \<beta>_key of
                     Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
                       wf_Sats_fut_live m proj I obs ?A ooov\<beta> \<beta>_key sats
                   | None \<Rightarrow> True"
          and ak: "\<alpha>_key \<in> fst ` set back_index"
          and dm: "set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner"
          and sp: "set pseq = ?R \<alpha>_key" by (auto split: option.splits)
        have ic': "case inner \<beta>_key of
                     Some sats \<Rightarrow> \<beta>_key \<in> fst ` ?\<beta>' \<and> \<alpha>_key = proj \<beta>_key \<and>
                       wf_Sats_fut_live m proj I obs ?A ?\<beta>' \<beta>_key sats
                   | None \<Rightarrow> True"
        proof (cases "inner \<beta>_key")
          case None thus ?thesis by simp
        next
          case (Some sats)
          with ic have bk: "\<beta>_key \<in> fst ` ooov\<beta>" and pe: "\<alpha>_key = proj \<beta>_key"
            and wfs: "wf_Sats_fut_live m proj I obs ?A ooov\<beta> \<beta>_key sats" by auto
          have bkv: "\<beta>_key \<noteq> v" using pe False by metis
          have wfs': "wf_Sats_fut_live m proj I obs ?A ?\<beta>' \<beta>_key sats"
          proof -
            have eq: "wf_Sats_fut_live m proj I obs ?A ?\<beta>' \<beta>_key sats
                    = wf_Sats_fut_live m proj I obs ?A ooov\<beta> \<beta>_key sats"
              using bkv by (intro wf_Sats_fut_live_cong) auto
            show ?thesis using wfs eq by simp
          qed
          show ?thesis using Some bk pe wfs' by auto
        qed
        show ?thesis using ssv d ic' ak ink dm sp b\<beta>eq by (auto split: option.splits)
      qed
    next
      case True
      have pvk: "proj v \<in> fst ` set ?bi'" using keys by simp
      have b\<beta>eq: "back_index_all_\<beta> (proj v) ?bi'
                = List.insert v (back_index_all_\<beta> (proj v) back_index)"
        by (simp add: back_index_all_\<beta>_add_\<beta>)
      show ?thesis
      proof (cases "sats_seqs (proj v)")
        case None
        let ?seq0 = "if Suc (tps_top (dn (1 :: 2))) < i then i
                     else rget_anti_sequence_fut [] (dn (1 :: 2)) i"
        let ?sats' = "fst (insert_neg_beta_in_sats (Sats [] []) Temporal.Future i I obs ?seq0)"
        have ssv: "?ss' (proj v) = Some ((Map.empty)(v \<mapsto> ?sats'), [])"
          using None by (auto simp: insert_neg_beta_fut_def Let_def case_prod_beta
                           split: prod.splits)
        from hk None True have pvbi: "proj v \<notin> fst ` set back_index"
          and emp\<alpha>: "?R (proj v) = {}" by (auto split: option.splits)
        have pinv: "set [] = {k. (proj v, k) \<in> ooov\<alpha>
                       \<and> (m \<le> k \<or> \<not> (\<exists>j. (proj v, j) \<in> ooov\<alpha> \<and> k < j \<and> j < m))}"
          using emp\<alpha> by simp
        have nolv: "\<And>j. (v, j) \<in> ooov\<beta> \<Longrightarrow> \<not> m \<le> j"
        proof -
          fix j assume vj: "(v, j) \<in> ooov\<beta>"
          show "\<not> m \<le> j"
          proof
            assume lj: "m \<le> j"
            from OLDdt vj lj have "\<exists>inner pseq sats. sats_seqs (proj v) = Some (inner, pseq)
                                     \<and> inner v = Some sats" by blast
            thus False using None by auto
          qed
        qed
        have wf_empty: "wf_Sats_fut_live m proj I obs ?A ooov\<beta> v (Sats [] [])"
          using nolv by (auto simp: wf_Sats_fut_live_def SEQ_fut_def)
        have hwf: "wf_Sats_fut_live m proj I obs ?A ?\<beta>' v ?sats'"
          using wf_Sats_fut_live_insert_neg_beta_in_sats_gc[where proj = proj and v = v,
                  OF wf_empty pinv Sobs mi] .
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
          thus ?thesis using ssv \<open>\<alpha>_key = proj v\<close> pvk pinv dom_eq emp\<alpha>
            by (simp split: option.splits)
        qed
      next
        case (Some p)
        obtain inner_map pseq where p: "p = (inner_map, pseq)" by (cases p)
        let ?seq0 = "if Suc (tps_top (dn (1 :: 2))) < i then i
                     else rget_anti_sequence_fut pseq (dn (1 :: 2)) i"
        let ?sats0 = "(case inner_map v of Some s \<Rightarrow> s | None \<Rightarrow> Sats [] [])"
        let ?sats' = "fst (insert_neg_beta_in_sats ?sats0 Temporal.Future i I obs ?seq0)"
        have ssv: "?ss' (proj v) = Some (inner_map(v \<mapsto> ?sats'), pseq)"
          using Some p by (auto simp: insert_neg_beta_fut_def Let_def case_prod_beta
                           split: prod.splits)
        note hkv = PKin[rule_format, of "proj v" v]
        from hkv Some p True have dpseq: "distinct pseq"
          and icv: "case inner_map v of
                      Some sats \<Rightarrow> v \<in> fst ` ooov\<beta> \<and> proj v = proj v \<and>
                        wf_Sats_fut_live m proj I obs ?A ooov\<beta> v sats
                    | None \<Rightarrow> True"
          and dmv: "set (back_index_all_\<beta> (proj v) back_index) = dom inner_map"
          and spv: "set pseq = ?R (proj v)" by (auto split: option.splits)
        have wf_sats0: "wf_Sats_fut_live m proj I obs ?A ooov\<beta> v ?sats0"
        proof (cases "inner_map v")
          case None
          have nolv: "\<And>j. (v, j) \<in> ooov\<beta> \<Longrightarrow> \<not> m \<le> j"
          proof -
            fix j assume vj: "(v, j) \<in> ooov\<beta>"
            show "\<not> m \<le> j"
            proof
              assume lj: "m \<le> j"
              from OLDdt vj lj obtain inner pseq sats
                where sq2: "sats_seqs (proj v) = Some (inner, pseq)" and iv2: "inner v = Some sats"
                by blast
              have "inner = inner_map" using sq2 Some p by simp
              thus False using iv2 None by simp
            qed
          qed
          show ?thesis using None nolv by (auto simp: wf_Sats_fut_live_def SEQ_fut_def)
        next
          case (Some sats)
          hence "wf_Sats_fut_live m proj I obs ?A ooov\<beta> v sats" using icv by simp
          thus ?thesis using Some by simp
        qed
        have pinv: "set pseq = {k. (proj v, k) \<in> ooov\<alpha>
                       \<and> (m \<le> k \<or> \<not> (\<exists>j. (proj v, j) \<in> ooov\<alpha> \<and> k < j \<and> j < m))}"
          using spv by simp
        have hwf: "wf_Sats_fut_live m proj I obs ?A ?\<beta>' v ?sats'"
          using wf_Sats_fut_live_insert_neg_beta_in_sats_gc[where proj = proj and v = v,
                  OF wf_sats0 pinv Sobs mi] .
        have dom_eq: "set (back_index_all_\<beta> (proj v) ?bi') = dom (inner_map(v \<mapsto> ?sats'))"
          using b\<beta>eq dmv by simp
        show ?thesis
        proof (cases "\<beta>_key = v")
          case True
          thus ?thesis using ssv \<open>\<alpha>_key = proj v\<close> hwf pvk dpseq spv dom_eq by simp
        next
          case False
          have inb: "(inner_map(v \<mapsto> ?sats')) \<beta>_key = inner_map \<beta>_key" using False by simp
          from hk Some p True have icb: "case inner_map \<beta>_key of
                Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> proj v = proj \<beta>_key \<and>
                  wf_Sats_fut_live m proj I obs ?A ooov\<beta> \<beta>_key sats
              | None \<Rightarrow> True" by (auto split: option.splits)
          have icb': "case inner_map \<beta>_key of
                Some sats \<Rightarrow> \<beta>_key \<in> fst ` ?\<beta>' \<and> proj v = proj \<beta>_key \<and>
                  wf_Sats_fut_live m proj I obs ?A ?\<beta>' \<beta>_key sats
              | None \<Rightarrow> True"
          proof (cases "inner_map \<beta>_key")
            case None thus ?thesis by simp
          next
            case (Some sats)
            with icb have bk: "\<beta>_key \<in> fst ` ooov\<beta>" and pe: "proj v = proj \<beta>_key"
              and wfs: "wf_Sats_fut_live m proj I obs ?A ooov\<beta> \<beta>_key sats" by auto
            have bkv: "\<beta>_key \<noteq> v" using False by blast
            have wfs': "wf_Sats_fut_live m proj I obs ?A ?\<beta>' \<beta>_key sats"
            proof -
              have eq: "wf_Sats_fut_live m proj I obs ?A ?\<beta>' \<beta>_key sats
                      = wf_Sats_fut_live m proj I obs ?A ooov\<beta> \<beta>_key sats"
                using bkv by (intro wf_Sats_fut_live_cong) auto
              show ?thesis using wfs eq by simp
            qed
            show ?thesis using Some bk pe wfs' by auto
          qed
          show ?thesis using ssv inb icb' \<open>\<alpha>_key = proj v\<close> pvk dpseq spv dom_eq
            by (simp split: option.splits)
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
        let ?seq0 = "if Suc (tps_top (dn (1 :: 2))) < i then i
                     else rget_anti_sequence_fut [] (dn (1 :: 2)) i"
        let ?sats' = "fst (insert_neg_beta_in_sats (Sats [] []) Temporal.Future i I obs ?seq0)"
        have "?ss' (proj v) = Some ((Map.empty)(v \<mapsto> ?sats'), [])"
          using None by (auto simp: insert_neg_beta_fut_def Let_def case_prod_beta
                          split: prod.splits)
        thus ?thesis using bv by auto
      next
        case (Some p)
        obtain inner_map pseq where p: "p = (inner_map, pseq)" by (cases p)
        let ?seq0 = "if Suc (tps_top (dn (1 :: 2))) < i then i
                     else rget_anti_sequence_fut pseq (dn (1 :: 2)) i"
        let ?sats' = "fst (insert_neg_beta_in_sats
                             (case inner_map v of Some s \<Rightarrow> s | None \<Rightarrow> Sats [] [])
                             Temporal.Future i I obs ?seq0)"
        have "?ss' (proj v) = Some (inner_map(v \<mapsto> ?sats'), pseq)"
          using Some p by (auto simp: insert_neg_beta_fut_def Let_def case_prod_beta
                           split: prod.splits)
        thus ?thesis using bv by auto
      qed
    next
      case False
      hence bjo: "(b, j) \<in> ooov\<beta>" using bj by auto
      from OLDdt bjo aj obtain inner_b pseq_b sats_b where
        sqb: "sats_seqs (proj b) = Some (inner_b, pseq_b)" and innb: "inner_b b = Some sats_b"
        by blast
      show ?thesis
      proof (cases "proj b = proj v")
        case False
        have "?ss' (proj b) = sats_seqs (proj b)"
          by (auto simp: insert_neg_beta_fut_def Let_def case_prod_beta False fun_upd_other
                   split: option.splits prod.splits)
        thus ?thesis using sqb innb by auto
      next
        case True
        let ?seq0 = "if Suc (tps_top (dn (1 :: 2))) < i then i
                     else rget_anti_sequence_fut pseq_b (dn (1 :: 2)) i"
        let ?sats' = "fst (insert_neg_beta_in_sats
                             (case inner_b v of Some s \<Rightarrow> s | None \<Rightarrow> Sats [] [])
                             Temporal.Future i I obs ?seq0)"
        have sqv: "sats_seqs (proj v) = Some (inner_b, pseq_b)" using sqb True by simp
        have ss'v: "?ss' (proj v) = Some (inner_b(v \<mapsto> ?sats'), pseq_b)"
          using sqv by (auto simp: insert_neg_beta_fut_def Let_def case_prod_beta
                         split: prod.splits)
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
  show ?thesis unfolding rwf_negi_gc_Future_unfold
    using S3 Sobs S5 S6 S7 S8 S9 S10 BIp' dist\<alpha>' PK' NEW' by meson
qed


section \<open>The gapped break list IS the widened channel's own collection\<close>

text \<open>\<^bold>\<open>The identity the timestamp branch turns on, and the one premise it costs.\<close>  The
  Future idempotence lemma \<open>neg_reanti_idem_live_opseq_fut\<close>  (prefix development) is
  stated at the REACH-AWARE break list of its own alpha set, and nowhere else: there is no full-list
  variant of it, because in Future mode the two lists genuinely disagree below the floor.  So to cite
  it at the widened channel \<open>synth t A\<close> the operator's list-plus-holes has to BE that
  channel's reach-aware collection, not merely agree with it at some anchor.

  It is, and the reason is a one-line geometric fact: at \<open>m \<le> hull_of t\<close> there are no
  holes below the floor, because everything below the hull is settled.  With the holes confined to
  \<open>{m..}\<close> the reach-aware rule is transparent to them -- above the floor it keeps everything,
  and below the floor the holes contribute neither members nor blockers -- so widening commutes with
  collection.

  \<^bold>\<open>Without \<open>m \<le> hull_of t\<close> this is false\<close>, and not marginally: a hole at
  \<open>k < m\<close> with an alpha verdict below it would be kept by the widened collection and would
  also SHADOW that verdict, deleting it from the collection, so the two lists would differ in both
  directions at once.  The premise is free at every use site, since the operator's floor is
  \<^const>\<open>wm_until_op\<close> of a \<^const>\<open>min\<close> of hulls and \<open>wm_until_op\<close> never
  exceeds its argument.\<close>

lemma tps_holes_above_floor:
  assumes mh: "m \<le> hull_of t" and k: "k \<le> tps_top t" and nc: "k \<notin> set_of t"
  shows "m \<le> k"
proof (rule ccontr)
  assume "\<not> m \<le> k"
  hence "k < hull_of t" using mh by simp
  hence "covered t k" by (rule covered_hull)
  thus False using nc by (simp add: covered_def)
qed

lemma set_anti_gaps_reach:
  assumes inv: "set pseq = {k. (a, k) \<in> A
                  \<and> (m \<le> k \<or> \<not> (\<exists>j. (a, j) \<in> A \<and> k < j \<and> j < m))}"
      and mh:  "m \<le> hull_of t"
  shows "set (anti_gaps pseq t)
       = {k. (a, k) \<in> synth t A
           \<and> (m \<le> k \<or> \<not> (\<exists>j. (a, j) \<in> synth t A \<and> k < j \<and> j < m))}"
proof -
  let ?H = "{k. k \<le> tps_top t \<and> k \<notin> set_of t}"
  have gaps: "set (anti_gaps pseq t) = set pseq \<union> ?H" by (rule set_anti_gaps_holes)
  have noH: "\<And>k. k \<in> ?H \<Longrightarrow> m \<le> k"
  proof -
    fix k assume "k \<in> ?H"
    hence "k \<le> tps_top t" and "k \<notin> set_of t" by auto
    thus "m \<le> k" by (rule tps_holes_above_floor[OF mh])
  qed
  have below: "\<And>j. j < m \<Longrightarrow> (a, j) \<in> synth t A \<Longrightarrow> (a, j) \<in> A"
  proof -
    fix j assume jm: "j < m" and js: "(a, j) \<in> synth t A"
    show "(a, j) \<in> A"
    proof (rule ccontr)
      assume nA: "(a, j) \<notin> A"
      have "j \<in> ?H" using js nA by simp
      hence "m \<le> j" by (rule noH)
      thus False using jm by simp
    qed
  qed
  show ?thesis
  proof (intro set_eqI iffI)
    fix k assume "k \<in> set (anti_gaps pseq t)"
    hence kU: "k \<in> set pseq \<union> ?H" using gaps by simp
    show "k \<in> {k. (a, k) \<in> synth t A
             \<and> (m \<le> k \<or> \<not> (\<exists>j. (a, j) \<in> synth t A \<and> k < j \<and> j < m))}"
    proof (cases "k \<in> ?H")
      case True
      have mk: "m \<le> k" by (rule noH[OF True])
      have ks: "(a, k) \<in> synth t A" using True by simp
      show ?thesis using mk ks by simp
    next
      case False
      hence kp: "k \<in> set pseq" using kU by blast
      have kA: "(a, k) \<in> A" using kp inv by simp
      have kc: "m \<le> k \<or> \<not> (\<exists>j. (a, j) \<in> A \<and> k < j \<and> j < m)" using kp inv by simp
      have ks: "(a, k) \<in> synth t A" using kA by simp
      show ?thesis
      proof (cases "m \<le> k")
        case True thus ?thesis using ks by simp
      next
        case mk: False
        have "\<not> (\<exists>j. (a, j) \<in> synth t A \<and> k < j \<and> j < m)"
        proof (rule notI)
          assume "\<exists>j. (a, j) \<in> synth t A \<and> k < j \<and> j < m"
          then obtain j where js: "(a, j) \<in> synth t A" and kj: "k < j" and jm: "j < m" by blast
          have jA: "(a, j) \<in> A" by (rule below[OF jm js])
          show False using kc mk jA kj jm by blast
        qed
        thus ?thesis using ks by simp
      qed
    qed
  next
    fix k assume "k \<in> {k. (a, k) \<in> synth t A
                    \<and> (m \<le> k \<or> \<not> (\<exists>j. (a, j) \<in> synth t A \<and> k < j \<and> j < m))}"
    hence ks: "(a, k) \<in> synth t A"
      and kc: "m \<le> k \<or> \<not> (\<exists>j. (a, j) \<in> synth t A \<and> k < j \<and> j < m)" by auto
    show "k \<in> set (anti_gaps pseq t)"
    proof (cases "(a, k) \<in> A")
      case True
      have kc': "m \<le> k \<or> \<not> (\<exists>j. (a, j) \<in> A \<and> k < j \<and> j < m)"
      proof (cases "m \<le> k")
        case T2: True thus ?thesis by blast
      next
        case F2: False
        have "\<not> (\<exists>j. (a, j) \<in> A \<and> k < j \<and> j < m)"
        proof (rule notI)
          assume "\<exists>j. (a, j) \<in> A \<and> k < j \<and> j < m"
          then obtain j where jA: "(a, j) \<in> A" and kj: "k < j" and jm: "j < m" by blast
          have "(a, j) \<in> synth t A" using jA by simp
          thus False using kc F2 kj jm by blast
        qed
        thus ?thesis by blast
      qed
      have "k \<in> set pseq" unfolding inv using True kc' by simp
      thus ?thesis using gaps by simp
    next
      case False
      have "k \<in> ?H" using ks False by simp
      thus ?thesis using gaps by blast
    qed
  qed
qed


section \<open>The invariant is preserved by the timestamp branch, Future mode\<close>

text \<open>\<^bold>\<open>The transcription of \<open>wf_negi_gc_neg_compute_results_fut\<close>
   (prefix development), and one premise pair VANISHES.\<close>  The prefix lemma carries
  \<open>exJ\<close> and \<open>exFr\<close>, and their only job there is \<open>live_tp_obs_insert_eq\<close>:
  the Past-shaped \<open>pseq\<close> conjunct is stated with \<^const>\<open>live_tp\<close>, so moving
  \<open>obs\<close> to \<open>obs'\<close> has to be shown not to move it.  At
  \<^const>\<open>Temporal.Future\<close> that conjunct is the REACH-AWARE set, which mentions neither
  \<open>obs\<close> nor \<open>I\<close>, so the two premises have no consumer and are dropped rather than
  transcribed.

  The floor \<open>m\<close> is the operator's own \<open>mval\<close> here and not a free parameter, because
  \<open>neg_reanti_idem_live_opseq_fut\<close> is stated with the recomputation's \<open>mval\<close> and the
  break list's collection floor EQUAL; the operator supplies them equal
  (\<open>wm_until_op_TS_stable\<close> keeps the floor fixed across a timestamp), so nothing is lost.\<close>

lemma rwf_negi_gc_rneg_compute_results_fut:
  assumes wf:      "rwf_negi_gc Temporal.Future m dn ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs
                      back_index sats_seqs"
      and obs':    "obs' = insert_into_obsseq tp tsv obs"
      and notlit:  "\<And>u. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp u"
      and tslo:    "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> tsv"
      and tshi:    "enat tsv \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and seqmax:  "\<forall>\<alpha>_key inner pseq \<beta>_key sats.
                      sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow>
                      active_seq_maximal_fut proj (absent (set_of (dn (1 :: 2))) ooov\<alpha>) \<beta>_key sats"
      and pseqmax: "\<forall>\<alpha>_key inner pseq \<beta>_key sats.
                      sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow>
                      parked_seq_maximal_fut proj (absent (set_of (dn (1 :: 2))) ooov\<alpha>) \<beta>_key sats"
      and mhull:   "m \<le> hull_of (dn (1 :: 2))"
  shows "rwf_negi_gc Temporal.Future m dn ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs' attrs back_index
           (fst (rneg_compute_results_fut m obs' I (dn (1 :: 2)) back_index sats_seqs))"
proof -
  let ?ss' = "fst (rneg_compute_results_fut m obs' I (dn (1 :: 2)) back_index sats_seqs)"
  let ?R = "\<lambda>\<alpha>_key. {i. (\<alpha>_key, i) \<in> ooov\<alpha>
                       \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> i < j \<and> j < m))}"
  let ?A = "absent (set_of (dn (1 :: 2))) ooov\<alpha>"
  define B where "B = synth (dn (1 :: 2)) ooov\<alpha>"
  have abs: "?A = absent_below (Suc (tps_top (dn (1 :: 2)))) B"
    unfolding B_def by (rule absent_eq_absent_below_synth)
  from wf[unfolded rwf_negi_gc_Future_unfold]
  have S3: "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)" and Sobs: "wf_obs_seq obs"
   and S5: "attrs (1 :: 2) = fv_tra \<alpha>" and S6: "attrs (2 :: 2) = fv_tra \<beta>"
   and S7: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>" and S8: "length (attrs 1) \<le> length (attrs 2)"
   and S9: "distinct (attrs 1)" and S10: "distinct (attrs 2)"
   and BI1: "\<forall>(a, bs)\<in>set back_index. \<forall>b\<in>set bs. a = proj b"
   and DBA: "distinct (back_index_all_\<alpha> back_index)" by blast+
  have Sobs': "wf_obs_seq obs'"
    unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF Sobs notlit tslo tshi])
  from wf[unfolded rwf_negi_gc_Future_unfold] have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
          wf_Sats_fut_live m proj I obs ?A ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
        \<and> (set pseq = ?R \<alpha>_key)
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> ?R \<alpha>_key = {}"
    by meson
  have PK': "\<forall>\<alpha>_key \<beta>_key. case ?ss' \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
          wf_Sats_fut_live m proj I obs' ?A ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
        \<and> (set pseq = ?R \<alpha>_key)
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> ?R \<alpha>_key = {}"
  proof (intro allI)
    fix \<alpha>_key \<beta>_key
    show "case ?ss' \<alpha>_key of
        Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
          Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
            wf_Sats_fut_live m proj I obs' ?A ooov\<beta> \<beta>_key sats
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
            wf_Sats_fut_live m proj I obs ?A ooov\<beta> \<beta>_key sats
        | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
          \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
          \<and> (set pseq = ?R \<alpha>_key)"
        using PKin[rule_format, of \<alpha>_key \<beta>_key] sq by simp
      have m\<alpha>: "\<alpha>_key \<in> fst ` set back_index" using vkey by simp
      have domin: "set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner" using vkey by simp
      have pseqreach: "set pseq = ?R \<alpha>_key" using vkey by simp
      define inn where "inn = map_of (zip (back_index_all_\<beta> \<alpha>_key back_index)
              (map (\<lambda>\<beta>. fst (case inner \<beta> of None \<Rightarrow> (Sats [] [], [])
                              | Some sats \<Rightarrow> rneg_comp_res_fut m sats obs' I pseq (dn (1 :: 2))))
                   (back_index_all_\<beta> \<alpha>_key back_index)))"
      have look: "?ss' \<alpha>_key = Some (inn, pseq)"
        unfolding inn_def
        by (rule rneg_compute_results_fut_lookup[where sats_seqs = sats_seqs and \<alpha>_key = \<alpha>_key
                   and obs' = obs' and I = I and t = "dn (1 :: 2)", OF sq m\<alpha>])
      have dominn: "dom inn = set (back_index_all_\<beta> \<alpha>_key back_index)"
        by (auto simp: inn_def map_of_zip_map dom_def split: if_splits)
      have innerc: "case inn \<beta>_key of
          Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
            wf_Sats_fut_live m proj I obs' ?A ooov\<beta> \<beta>_key sats
        | None \<Rightarrow> True"
      proof (cases "\<beta>_key \<in> set (back_index_all_\<beta> \<alpha>_key back_index)")
        case True
        have bindom: "\<beta>_key \<in> dom inner" using True domin by simp
        then obtain sats0 where issome: "inner \<beta>_key = Some sats0" by auto
        have iv: "inn \<beta>_key = Some (fst (rneg_comp_res_fut m sats0 obs' I pseq (dn (1 :: 2))))"
          unfolding inn_def using True issome by (simp add: map_of_zip_map)
        have \<beta>in: "\<beta>_key \<in> fst ` ooov\<beta>" and p\<beta>: "\<alpha>_key = proj \<beta>_key"
          and wfs: "wf_Sats_fut_live m proj I obs ?A ooov\<beta> \<beta>_key sats0"
          using vkey issome by (auto split: option.splits)
        have sm: "active_seq_maximal_fut proj ?A \<beta>_key sats0"
          using seqmax sq issome by blast
        have pm: "parked_seq_maximal_fut proj ?A \<beta>_key sats0"
          using pseqmax sq issome by blast
        have afr: "\<forall>s\<in>set (active sats0). m \<le> highest_tp s"
          using wfs by (simp add: wf_Sats_fut_live_def)
        have pfr: "\<forall>s\<in>set (parked sats0). m \<le> beta_tp s"
          using wfs by (simp add: wf_Sats_fut_live_def)
        have iv2: "set pseq = {k. (proj \<beta>_key, k) \<in> ooov\<alpha>
                     \<and> (m \<le> k \<or> \<not> (\<exists>j. (proj \<beta>_key, j) \<in> ooov\<alpha> \<and> k < j \<and> j < m))}"
          using pseqreach p\<beta> by simp
        have rinvB: "set (anti_gaps pseq (dn (1 :: 2)))
                   = {k. (proj \<beta>_key, k) \<in> B
                       \<and> (m \<le> k \<or> \<not> (\<exists>j. (proj \<beta>_key, j) \<in> B \<and> k < j \<and> j < m))}"
          unfolding B_def by (rule set_anti_gaps_reach[OF iv2 mhull])
        have idem: "Sats (map (\<lambda>s. anti_pseq_fn_sat_fut m (Suc (tps_top (dn (1 :: 2)))) s
                                     (anti_gaps pseq (dn (1 :: 2)))) (active sats0))
                         (map (\<lambda>sv. anti_pseq_fn_seq_fut (Suc (tps_top (dn (1 :: 2)))) sv
                                     (anti_gaps pseq (dn (1 :: 2)))) (parked sats0)) = sats0"
          by (rule neg_reanti_idem_live_opseq_fut[OF wfs[unfolded abs] sm[unfolded abs]
                     pm[unfolded abs] rinvB])
        have idem2: "fst (rneg_comp_res_fut m sats0 obs' I pseq (dn (1 :: 2)))
                   = fst (update_sats_time Temporal.Future sats0 obs' I)"
          unfolding rneg_comp_res_fut_def neg_comp_res_fut_def Let_def idem by (rule refl)
        define pi' where "pi' = absent_list proj \<beta>_key ooov\<alpha> (dn (1 :: 2))"
        have inv': "set pi' = {k. (proj \<beta>_key, k) \<in> ?A}"
          unfolding pi'_def by (rule set_absent_list)
        have dist': "distinct pi'" unfolding pi'_def by (rule distinct_absent_list)
        have wfnew: "wf_Sats_fut_live m proj I obs' ?A ooov\<beta> \<beta>_key
                       (fst (rneg_comp_res_fut m sats0 obs' I pseq (dn (1 :: 2))))"
          unfolding idem2
          by (rule wf_Sats_fut_live_update_sats_time[OF wfs obs' Sobs notlit tslo tshi sm pm
                     inv' dist' afr pfr])
        show ?thesis unfolding iv using \<beta>in p\<beta> wfnew by simp
      next
        case False
        have "inn \<beta>_key = None" unfolding inn_def using False by (simp add: map_of_zip_map)
        thus ?thesis by simp
      qed
      have "distinct pseq \<and> (case inn \<beta>_key of
          Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
            wf_Sats_fut_live m proj I obs' ?A ooov\<beta> \<beta>_key sats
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
      sqb: "sats_seqs (proj b) = Some (inner_b, pseq_b)" and innb: "inner_b b = Some sats_b"
      by blast
    have m\<alpha>b: "proj b \<in> fst ` set back_index" using PKin[rule_format, of "proj b" b] sqb by simp
    have domb: "set (back_index_all_\<beta> (proj b) back_index) = dom inner_b"
      using PKin[rule_format, of "proj b" b] sqb by simp
    have bin: "b \<in> set (back_index_all_\<beta> (proj b) back_index)" using innb domb by auto
    define inn_b where "inn_b = map_of (zip (back_index_all_\<beta> (proj b) back_index)
            (map (\<lambda>\<beta>. fst (case inner_b \<beta> of None \<Rightarrow> (Sats [] [], [])
                            | Some sats \<Rightarrow> rneg_comp_res_fut m sats obs' I pseq_b (dn (1 :: 2))))
                 (back_index_all_\<beta> (proj b) back_index)))"
    have look_b: "?ss' (proj b) = Some (inn_b, pseq_b)"
      unfolding inn_b_def
      by (rule rneg_compute_results_fut_lookup[where sats_seqs = sats_seqs and \<alpha>_key = "proj b"
                 and obs' = obs' and I = I and t = "dn (1 :: 2)", OF sqb m\<alpha>b])
    have "inn_b b = Some (fst (case inner_b b of None \<Rightarrow> (Sats [] [], [])
                                | Some sats \<Rightarrow> rneg_comp_res_fut m sats obs' I pseq_b (dn (1 :: 2))))"
      unfolding inn_b_def using bin by (simp add: map_of_zip_map)
    hence "inn_b b \<noteq> None" by simp
    then obtain sats' where "inn_b b = Some sats'" by auto
    thus "\<exists>inner pseq sats. ?ss' (proj b) = Some (inner, pseq) \<and> inner b = Some sats"
      using look_b by blast
  qed
  show ?thesis unfolding rwf_negi_gc_Future_unfold
    using S3 Sobs' S5 S6 S7 S8 S9 S10 BI1 DBA PK' NEW' by meson
qed


section \<open>Fixed-set citation for \<^const>\<open>RNEGUNTIL\<close>, and the guard that is not one\<close>

text \<open>The \<^const>\<open>RNEGUNTIL\<close> twins of \<open>RNEGSINCE_delta_eq_NEGSINCE_delta\<close> and
  \<open>RNEGSINCE_alpha_fresh_eq\<close>.  Both are the Past proofs with the operator name changed; the
  base equation \<open>RNEGUNTIL_eq_NEGUNTIL_rsynth\<close> already exists in \<open>NegTemporal\<close>.\<close>

lemma RNEGUNTIL_delta_eq_NEGUNTIL_delta:
  "RNEGUNTIL I obs attrs (set_of t) A B' - RNEGUNTIL I obs attrs (set_of t) A B
   = NEGUNTIL I obs attrs (Suc (tps_top t)) (synth t A) B'
     - NEGUNTIL I obs attrs (Suc (tps_top t)) (synth t A) B"
  unfolding RNEGUNTIL_eq_NEGUNTIL_rsynth ..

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

text \<open>\<^bold>\<open>The endpoint guard inside \<^const>\<open>insert_neg_beta_fut\<close> is redundant, and
  saying so once removes a case split from every lemma below.\<close>  The prefix needs
  \<open>insert_neg_beta_fut_pos\<close> and a hypothesis \<open>0 < wm\<^sub>\<alpha>\<close> to eliminate it, because its
  ceiling is a watermark that may be zero.  Here the ceiling is \<open>Suc (tps_top t)\<close>, which is
  positive by construction, so the elimination is unconditional.\<close>

lemma rget_anti_sequence_fut_unguarded:
  "(if Suc (tps_top t) < tp then tp else rget_anti_sequence_fut pseq t tp)
     = rget_anti_sequence_fut pseq t tp"
proof (cases "Suc (tps_top t) < tp")
  case True
  thus ?thesis using rget_anti_sequence_fut_above[OF True] by simp
next
  case False
  thus ?thesis by simp
qed


section \<open>Output delta of a beta arrival, Future mode\<close>

text \<open>The per-key delta.  \<open>insert_neg_beta_in_sats_out_reachfut\<close>  (prefix development) is
  stated at the reach-aware break list of its own alpha set, so the citation needs the gapped list to
  BE the widened channel's collection -- \<open>set_anti_gaps_reach\<close> again, and again at the cost of
  \<open>m \<le> hull_of ta\<close>.  \<^const>\<open>remdups\<close> supplies the distinctness the prefix wants and
  the gapped list does not have: an alpha verdict at an unsettled point IS a hole, so
  \<^const>\<open>anti_gaps\<close> can repeat.  That is invisible to
  \<^const>\<open>get_anti_sequence\<close>, which reads its argument only through
  \<^const>\<open>set\<close>.\<close>

lemma rinsert_neg_beta_in_sats_out_gc_fut:
  assumes wfobs:     "wf_obs_seq obs"
      and wf:        "wf_Sats_fut_live m proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v sats"
      and invreach:  "set pseq = {k. (proj v, k) \<in> ooov\<alpha>
                        \<and> (m \<le> k \<or> \<not> (\<exists>j. (proj v, j) \<in> ooov\<alpha> \<and> k < j \<and> j < m))}"
      and mhull:     "m \<le> hull_of ta"
      and frontierP: "\<And>mm. tp_qualifies I obs mm i \<Longrightarrow> m \<le> mm"
      and imle:      "m \<le> i"
  shows "set (snd (insert_neg_beta_in_sats sats Temporal.Future i I obs
                    (if Suc (tps_top ta) < i then i else rget_anti_sequence_fut pseq ta i)))
       = {mm. (v, mm, i) \<in> SEQ_fut proj (absent (set_of ta) ooov\<alpha>) (insert (v, i) ooov\<beta>)
              \<and> tp_qualifies I obs mm i
              \<and> \<not> (\<exists>j. (v, mm, j) \<in> SEQ_fut proj (absent (set_of ta) ooov\<alpha>) ooov\<beta>
                          \<and> tp_qualifies I obs mm j)}"
proof -
  have abs: "absent (set_of ta) ooov\<alpha> = absent_below (Suc (tps_top ta)) (synth ta ooov\<alpha>)"
    by (rule absent_eq_absent_below_synth)
  define pd where "pd = remdups (anti_gaps pseq ta)"
  have distpd: "distinct pd" unfolding pd_def by simp
  have setgap: "set (anti_gaps pseq ta) = set pd" unfolding pd_def by simp
  have setpd: "set pd = {k. (proj v, k) \<in> synth ta ooov\<alpha>
                 \<and> (m \<le> k \<or> \<not> (\<exists>j. (proj v, j) \<in> synth ta ooov\<alpha> \<and> k < j \<and> j < m))}"
    unfolding setgap[symmetric] by (rule set_anti_gaps_reach[OF invreach mhull])
  have e0: "({g \<in> set (anti_gaps pseq ta). g < i} = {}) = ({g \<in> set pd. g < i} = {})"
    by (simp add: setgap)
  have m0: "{g \<in> set (anti_gaps pseq ta). g < i} \<noteq> {}
              \<Longrightarrow> Max {g \<in> set (anti_gaps pseq ta). g < i} = Max {g \<in> set pd. g < i}"
    by (simp add: setgap)
  have send: "(if Suc (tps_top ta) < i then i else rget_anti_sequence_fut pseq ta i)
            = get_anti_sequence Temporal.Future pd i (Suc (tps_top ta) - 1)"
  proof -
    have "(if Suc (tps_top ta) < i then i else rget_anti_sequence_fut pseq ta i)
        = rget_anti_sequence_fut pseq ta i" by (rule rget_anti_sequence_fut_unguarded)
    also have "\<dots> = get_anti_sequence Temporal.Future (anti_gaps pseq ta) i
                      (Suc (tps_top ta) - 1)"
      by (rule rget_anti_sequence_fut_prefix_form)
    also have "\<dots> = get_anti_sequence Temporal.Future pd i (Suc (tps_top ta) - 1)"
      by (rule get_anti_sequence_Future_max_cong[OF e0 m0])
    finally show ?thesis .
  qed
  have wpos: "0 < Suc (tps_top ta)" by simp
  show ?thesis unfolding abs send
    by (rule insert_neg_beta_in_sats_out_reachfut[OF wfobs wf[unfolded abs] setpd distpd
             frontierP imle wpos])
qed

text \<open>The mapping-level wrapper, the Future twin of \<open>insert_neg_beta_out_gc\<close>.  Three cases,
  each closing on the per-key lemma; the right-hand side is converted from the set-gated difference to
  the watermark-gated one by \<open>RNEGUNTIL_delta_eq_NEGUNTIL_delta\<close>, after which the prefix's own
  \<open>negbeta_delta_eq_fut\<close> applies at the widened channel.\<close>

lemma insert_neg_beta_fut_out_gc:
  assumes wf:        "rwf_negi_gc Temporal.Future m dn ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs
                        back_index sats_seqs"
      and nc:        "\<not> covered (dn (2 :: 2)) i"
      and mleb:      "m \<le> hull_of (dn (2 :: 2))"
      and mlea:      "m \<le> hull_of (dn (1 :: 2))"
      and frontierP: "\<And>mm. tp_qualifies I obs mm i \<Longrightarrow> m \<le> mm"
  shows "set (map (\<lambda>j. oVal j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v))
                  (snd (insert_neg_beta_fut (proj v) v i I obs (dn (1 :: 2)) sats_seqs)))
       = (\<lambda>(w, j). oVal j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)) `
           (RNEGUNTIL I obs attrs (set_of (dn (1 :: 2))) ooov\<alpha> (insert (v, i) ooov\<beta>)
            - RNEGUNTIL I obs attrs (set_of (dn (1 :: 2))) ooov\<alpha> ooov\<beta>)"
proof -
  let ?A = "absent (set_of (dn (1 :: 2))) ooov\<alpha>"
  let ?R = "\<lambda>\<alpha>_key. {i. (\<alpha>_key, i) \<in> ooov\<alpha>
                       \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> i < j \<and> j < m))}"
  have hi: "hull_of (dn (2 :: 2)) \<le> i" by (rule not_covered_ge_hull[OF nc])
  have imle: "m \<le> i" using mleb hi by simp
  have abs: "?A = absent_below (Suc (tps_top (dn (1 :: 2)))) (synth (dn (1 :: 2)) ooov\<alpha>)"
    by (rule absent_eq_absent_below_synth)
  from wf[unfolded rwf_negi_gc_Future_unfold]
  have S3: "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)" and S5: "attrs (1 :: 2) = fv_tra \<alpha>"
   and S6: "attrs (2 :: 2) = fv_tra \<beta>" and Sobs: "wf_obs_seq obs" by blast+
  have pe: "perm_tuple (attrs 2) (attrs 1) = proj" using S3 S5 S6 by simp
  from wf[unfolded rwf_negi_gc_Future_unfold] have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
          wf_Sats_fut_live m proj I obs ?A ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
        \<and> (set pseq = ?R \<alpha>_key)
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> ?R \<alpha>_key = {}"
    by meson
  from wf[unfolded rwf_negi_gc_Future_unfold] have LIVEB: "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> m \<le> j \<longrightarrow>
       (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats)"
    by meson
  define D where "D = {mm. (v, mm, i) \<in> SEQ_fut proj ?A (insert (v, i) ooov\<beta>)
                        \<and> tp_qualifies I obs mm i
                        \<and> \<not> (\<exists>j. (v, mm, j) \<in> SEQ_fut proj ?A ooov\<beta>
                                    \<and> tp_qualifies I obs mm j)}"
  note hk = PKin[rule_format, of "proj v" v]
  have outset: "set (snd (insert_neg_beta_fut (proj v) v i I obs (dn (1 :: 2)) sats_seqs)) = D"
  proof (cases "sats_seqs (proj v)")
    case None
    from hk None have emptyR: "?R (proj v) = {}" by (auto split: option.splits)
    have invreach0: "set ([] :: nat list) = {k. (proj v, k) \<in> ooov\<alpha>
                       \<and> (m \<le> k \<or> \<not> (\<exists>j. (proj v, j) \<in> ooov\<alpha> \<and> k < j \<and> j < m))}"
      using emptyR by simp
    have nolb: "\<not> (\<exists>j. (v, j) \<in> ooov\<beta> \<and> m \<le> j)"
    proof (rule notI)
      assume "\<exists>j. (v, j) \<in> ooov\<beta> \<and> m \<le> j"
      then obtain j where "(v, j) \<in> ooov\<beta>" "m \<le> j" by blast
      with LIVEB obtain inner pseq sats where "sats_seqs (proj v) = Some (inner, pseq)" by blast
      thus False using None by simp
    qed
    have wfe: "wf_Sats_fut_live m proj I obs ?A ooov\<beta> v (Sats [] [])"
      by (rule wf_Sats_fut_live_empty_no_liveb[OF nolb])
    have out_eq: "snd (insert_neg_beta_fut (proj v) v i I obs (dn (1 :: 2)) sats_seqs)
        = snd (insert_neg_beta_in_sats (Sats [] []) Temporal.Future i I obs
                 (if Suc (tps_top (dn (1 :: 2))) < i then i
                  else rget_anti_sequence_fut [] (dn (1 :: 2)) i))"
      using None by (simp add: insert_neg_beta_fut_def Let_def split: prod.split)
    show ?thesis unfolding out_eq D_def
      by (rule rinsert_neg_beta_in_sats_out_gc_fut[OF Sobs wfe invreach0 mlea frontierP imle])
  next
    case (Some p)
    obtain inner_map pseq where p: "p = (inner_map, pseq)" by (cases p)
    from hk Some p have ic: "case inner_map v of
          Some sats \<Rightarrow> v \<in> fst ` ooov\<beta> \<and> proj v = proj v \<and>
            wf_Sats_fut_live m proj I obs ?A ooov\<beta> v sats
        | None \<Rightarrow> True"
      and invreach: "set pseq = ?R (proj v)" by (auto split: option.splits)
    have invreach': "set pseq = {k. (proj v, k) \<in> ooov\<alpha>
                       \<and> (m \<le> k \<or> \<not> (\<exists>j. (proj v, j) \<in> ooov\<alpha> \<and> k < j \<and> j < m))}"
      using invreach by simp
    show ?thesis
    proof (cases "inner_map v")
      case None
      have nolb: "\<not> (\<exists>j. (v, j) \<in> ooov\<beta> \<and> m \<le> j)"
      proof (rule notI)
        assume "\<exists>j. (v, j) \<in> ooov\<beta> \<and> m \<le> j"
        then obtain j where "(v, j) \<in> ooov\<beta>" "m \<le> j" by blast
        with LIVEB obtain inner' pseq' sats'
          where "sats_seqs (proj v) = Some (inner', pseq') \<and> inner' v = Some sats'" by blast
        thus False using Some p None by auto
      qed
      have wfe: "wf_Sats_fut_live m proj I obs ?A ooov\<beta> v (Sats [] [])"
        by (rule wf_Sats_fut_live_empty_no_liveb[OF nolb])
      have out_eq: "snd (insert_neg_beta_fut (proj v) v i I obs (dn (1 :: 2)) sats_seqs)
          = snd (insert_neg_beta_in_sats (Sats [] []) Temporal.Future i I obs
                   (if Suc (tps_top (dn (1 :: 2))) < i then i
                    else rget_anti_sequence_fut pseq (dn (1 :: 2)) i))"
        using Some p None by (simp add: insert_neg_beta_fut_def Let_def split: prod.split)
      show ?thesis unfolding out_eq D_def
        by (rule rinsert_neg_beta_in_sats_out_gc_fut[OF Sobs wfe invreach' mlea frontierP imle])
    next
      case (Some sats0)
      have wfsats: "wf_Sats_fut_live m proj I obs ?A ooov\<beta> v sats0" using ic Some by simp
      have out_eq: "snd (insert_neg_beta_fut (proj v) v i I obs (dn (1 :: 2)) sats_seqs)
          = snd (insert_neg_beta_in_sats sats0 Temporal.Future i I obs
                   (if Suc (tps_top (dn (1 :: 2))) < i then i
                    else rget_anti_sequence_fut pseq (dn (1 :: 2)) i))"
        using \<open>sats_seqs (proj v) = Some p\<close> p Some
        by (simp add: insert_neg_beta_fut_def Let_def split: prod.split)
      show ?thesis unfolding out_eq D_def
        by (rule rinsert_neg_beta_in_sats_out_gc_fut[OF Sobs wfsats invreach' mlea frontierP imle])
    qed
  qed
  have delta: "RNEGUNTIL I obs attrs (set_of (dn (1 :: 2))) ooov\<alpha> (insert (v, i) ooov\<beta>)
             - RNEGUNTIL I obs attrs (set_of (dn (1 :: 2))) ooov\<alpha> ooov\<beta>
             = (\<lambda>j. (v, j)) ` D"
    unfolding RNEGUNTIL_delta_eq_NEGUNTIL_delta D_def abs
    by (rule negbeta_delta_eq_fut[OF pe])
  show ?thesis using outset delta by (auto simp: image_image)
qed


section \<open>Maximality across a beta arrival, Future mode\<close>

text \<open>The per-key bridge.  \<open>insert_neg_beta_in_sats_seqmax_gc_fut\<close>  (prefix development)
  asks only for \<open>\<forall>k\<in>set pseq. (proj v, k) \<in> ooov\<alpha>\<close> -- a CONTAINMENT, not the
  collection identity -- so this bridge is free of \<open>m \<le> hull_of ta\<close> and free of the
  \<^const>\<open>remdups\<close> step alike: the holes are in the widened channel by definition of
  \<^const>\<open>synth\<close>, and duplicates do not matter to a containment.\<close>

lemma rinsert_neg_beta_in_sats_seqmax_gc_fut:
  assumes invreach: "set pseq = {k. (proj v, k) \<in> ooov\<alpha>
                       \<and> (m \<le> k \<or> \<not> (\<exists>j. (proj v, j) \<in> ooov\<alpha> \<and> k < j \<and> j < m))}"
      and amax:     "\<forall>s\<in>set (active sats).
                       seq s = 0 \<or> (proj v, seq s - 1) \<notin> absent (set_of ta) ooov\<alpha>"
      and pmax:     "\<forall>s\<in>set (parked sats). sequence s \<le> beta_tp s
                       \<and> (sequence s = 0 \<or> (proj v, sequence s - 1) \<notin> absent (set_of ta) ooov\<alpha>)"
      and wfobs:    "wf_obs_seq obs"
      and livei:    "live_tp m I obs i"
  shows "(\<forall>s\<in>set (active (fst (insert_neg_beta_in_sats sats Temporal.Future i I obs
             (if Suc (tps_top ta) < i then i else rget_anti_sequence_fut pseq ta i)))).
             seq s = 0 \<or> (proj v, seq s - 1) \<notin> absent (set_of ta) ooov\<alpha>)
       \<and> (\<forall>s\<in>set (parked (fst (insert_neg_beta_in_sats sats Temporal.Future i I obs
             (if Suc (tps_top ta) < i then i else rget_anti_sequence_fut pseq ta i)))).
             sequence s \<le> beta_tp s
             \<and> (sequence s = 0 \<or> (proj v, sequence s - 1) \<notin> absent (set_of ta) ooov\<alpha>))"
proof -
  have abs: "absent (set_of ta) ooov\<alpha> = absent_below (Suc (tps_top ta)) (synth ta ooov\<alpha>)"
    by (rule absent_eq_absent_below_synth)
  have inv': "\<forall>k\<in>set (anti_gaps pseq ta). (proj v, k) \<in> synth ta ooov\<alpha>"
  proof
    fix k assume "k \<in> set (anti_gaps pseq ta)"
    hence "k \<in> set pseq \<union> {g. g \<le> tps_top ta \<and> g \<notin> set_of ta}"
      using set_anti_gaps_holes by blast
    thus "(proj v, k) \<in> synth ta ooov\<alpha>" using invreach by auto
  qed
  have send: "(if Suc (tps_top ta) < i then i else rget_anti_sequence_fut pseq ta i)
            = get_anti_sequence Temporal.Future (anti_gaps pseq ta) i (Suc (tps_top ta) - 1)"
  proof -
    have "(if Suc (tps_top ta) < i then i else rget_anti_sequence_fut pseq ta i)
        = rget_anti_sequence_fut pseq ta i" by (rule rget_anti_sequence_fut_unguarded)
    also have "\<dots> = get_anti_sequence Temporal.Future (anti_gaps pseq ta) i
                      (Suc (tps_top ta) - 1)"
      by (rule rget_anti_sequence_fut_prefix_form)
    finally show ?thesis .
  qed
  show ?thesis unfolding abs send
    by (rule insert_neg_beta_in_sats_seqmax_gc_fut
               [where proj = proj and v = v and ooov\<alpha> = "synth ta ooov\<alpha>"
                  and wm_\<alpha> = "Suc (tps_top ta)" and m = m and I = I and obs = obs
                  and sats = sats and i = i and pseq = "anti_gaps pseq ta",
                OF inv' amax[unfolded abs] pmax[unfolded abs] wfobs livei])
qed

text \<open>The mapping wrapper, the Future twin of \<open>insert_neg_beta_seqmax_gc\<close>.  Pure
  bookkeeping; the absence set never moves across a beta verdict.\<close>

lemma insert_neg_beta_fut_seqmax:
  assumes wf:   "rwf_negi_gc Temporal.Future m dn ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs
                   back_index sats_seqs"
      and sm:   "sats_maximal_fut proj (absent (set_of (dn (1 :: 2))) ooov\<alpha>) sats_seqs"
      and nc:   "\<not> covered (dn (2 :: 2)) i"
      and mleb: "m \<le> hull_of (dn (2 :: 2))"
  shows "sats_maximal_fut proj (absent (set_of (dn (1 :: 2))) ooov\<alpha>)
           (fst (insert_neg_beta_fut (proj v) v i I obs (dn (1 :: 2)) sats_seqs))"
proof -
  let ?A = "absent (set_of (dn (1 :: 2))) ooov\<alpha>"
  let ?t = "dn (1 :: 2)"
  let ?R = "\<lambda>\<alpha>_key. {i. (\<alpha>_key, i) \<in> ooov\<alpha>
                       \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> i < j \<and> j < m))}"
  let ?g = "\<lambda>pseq. if Suc (tps_top ?t) < i then i else rget_anti_sequence_fut pseq ?t i"
  have hi: "hull_of (dn (2 :: 2)) \<le> i" by (rule not_covered_ge_hull[OF nc])
  have livei: "live_tp m I obs i" using mleb hi by (simp add: live_tp_def)
  from wf[unfolded rwf_negi_gc_Future_unfold] have Sobs: "wf_obs_seq obs" by blast
  from wf[unfolded rwf_negi_gc_Future_unfold] have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
          wf_Sats_fut_live m proj I obs ?A ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
        \<and> (set pseq = ?R \<alpha>_key)
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> ?R \<alpha>_key = {}"
    by meson
  show ?thesis
  proof (cases "sats_seqs (proj v)")
    case None
    obtain s' outp where ibs: "insert_neg_beta_in_sats (Sats [] []) Temporal.Future i I obs
        (?g []) = (s', outp)" by fastforce
    have res: "fst (insert_neg_beta_fut (proj v) v i I obs ?t sats_seqs)
             = sats_seqs(proj v \<mapsto> (Map.empty(v \<mapsto> s'), []))"
      using None ibs by (simp add: insert_neg_beta_fut_def Let_def case_prod_beta)
    have pinv: "set ([] :: nat list) = {k. (proj v, k) \<in> ooov\<alpha>
                  \<and> (m \<le> k \<or> \<not> (\<exists>j. (proj v, j) \<in> ooov\<alpha> \<and> k < j \<and> j < m))}"
      using None PKin[rule_format, of "proj v" v] by simp
    have base: "(\<forall>s\<in>set (active (fst (insert_neg_beta_in_sats (Sats [] []) Temporal.Future i I obs
                    (?g [])))). seq s = 0 \<or> (proj v, seq s - 1) \<notin> ?A)
              \<and> (\<forall>s\<in>set (parked (fst (insert_neg_beta_in_sats (Sats [] []) Temporal.Future i I obs
                    (?g [])))). sequence s \<le> beta_tp s
                       \<and> (sequence s = 0 \<or> (proj v, sequence s - 1) \<notin> ?A))"
      by (rule rinsert_neg_beta_in_sats_seqmax_gc_fut
                 [where proj = proj and v = v and ooov\<alpha> = ooov\<alpha> and m = m and I = I
                    and obs = obs and ta = ?t and sats = "Sats [] []" and i = i and pseq = "[]",
                  OF pinv _ _ Sobs livei]; simp)
    hence s'max: "(\<forall>s\<in>set (active s'). seq s = 0 \<or> (proj v, seq s - 1) \<notin> ?A)
                \<and> (\<forall>s\<in>set (parked s'). sequence s \<le> beta_tp s
                     \<and> (sequence s = 0 \<or> (proj v, sequence s - 1) \<notin> ?A))" using ibs by simp
    show ?thesis unfolding res sats_maximal_fut_def
    proof (intro allI impI)
      fix \<alpha>k inn pq \<beta>k sts
      assume a: "(sats_seqs(proj v \<mapsto> (Map.empty(v \<mapsto> s'), []))) \<alpha>k = Some (inn, pq)"
        and b: "inn \<beta>k = Some sts"
      show "active_seq_maximal_fut proj ?A \<beta>k sts \<and> parked_seq_maximal_fut proj ?A \<beta>k sts"
      proof (cases "\<alpha>k = proj v")
        case True
        hence "inn = Map.empty(v \<mapsto> s')" using a by simp
        hence "\<beta>k = v \<and> sts = s'" using b by (auto split: if_splits)
        thus ?thesis using s'max
          by (auto simp: active_seq_maximal_fut_def parked_seq_maximal_fut_def)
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
    obtain s' outp where ibs: "insert_neg_beta_in_sats s0 Temporal.Future i I obs
        (?g pseq0) = (s', outp)" by fastforce
    have res: "fst (insert_neg_beta_fut (proj v) v i I obs ?t sats_seqs)
             = sats_seqs(proj v \<mapsto> (inner0(v \<mapsto> s'), pseq0))"
      using spv ibs by (simp add: insert_neg_beta_fut_def Let_def case_prod_beta s0_def)
    have invreach: "set pseq0 = {k. (proj v, k) \<in> ooov\<alpha>
                      \<and> (m \<le> k \<or> \<not> (\<exists>j. (proj v, j) \<in> ooov\<alpha> \<and> k < j \<and> j < m))}"
      using PKin[rule_format, of "proj v" v] spv by simp
    have inmax: "active_seq_maximal_fut proj ?A v s0 \<and> parked_seq_maximal_fut proj ?A v s0"
    proof (cases "inner0 v")
      case None
      thus ?thesis
        by (simp add: s0_def active_seq_maximal_fut_def parked_seq_maximal_fut_def)
    next
      case (Some s) thus ?thesis using sm spv by (auto simp: s0_def sats_maximal_fut_def)
    qed
    have amax: "\<forall>s\<in>set (active s0). seq s = 0 \<or> (proj v, seq s - 1) \<notin> ?A"
      using inmax by (simp add: active_seq_maximal_fut_def)
    have pmax: "\<forall>s\<in>set (parked s0). sequence s \<le> beta_tp s
                  \<and> (sequence s = 0 \<or> (proj v, sequence s - 1) \<notin> ?A)"
      using inmax by (simp add: parked_seq_maximal_fut_def)
    have base: "(\<forall>s\<in>set (active (fst (insert_neg_beta_in_sats s0 Temporal.Future i I obs
                    (?g pseq0)))). seq s = 0 \<or> (proj v, seq s - 1) \<notin> ?A)
              \<and> (\<forall>s\<in>set (parked (fst (insert_neg_beta_in_sats s0 Temporal.Future i I obs
                    (?g pseq0)))). sequence s \<le> beta_tp s
                       \<and> (sequence s = 0 \<or> (proj v, sequence s - 1) \<notin> ?A))"
      by (rule rinsert_neg_beta_in_sats_seqmax_gc_fut
                 [where proj = proj and v = v and ooov\<alpha> = ooov\<alpha> and m = m and I = I
                    and obs = obs and ta = ?t and sats = s0 and i = i and pseq = pseq0,
                  OF invreach amax pmax Sobs livei])
    hence s'max: "(\<forall>s\<in>set (active s'). seq s = 0 \<or> (proj v, seq s - 1) \<notin> ?A)
                \<and> (\<forall>s\<in>set (parked s'). sequence s \<le> beta_tp s
                     \<and> (sequence s = 0 \<or> (proj v, sequence s - 1) \<notin> ?A))" using ibs by simp
    show ?thesis unfolding res sats_maximal_fut_def
    proof (intro allI impI)
      fix \<alpha>k inn pq \<beta>k sts
      assume a: "(sats_seqs(proj v \<mapsto> (inner0(v \<mapsto> s'), pseq0))) \<alpha>k = Some (inn, pq)"
        and b: "inn \<beta>k = Some sts"
      show "active_seq_maximal_fut proj ?A \<beta>k sts \<and> parked_seq_maximal_fut proj ?A \<beta>k sts"
      proof (cases "\<alpha>k = proj v")
        case True
        hence ieq: "inn = inner0(v \<mapsto> s')" using a by simp
        show ?thesis
        proof (cases "\<beta>k = v")
          case True
          thus ?thesis using ieq b s'max
            by (auto simp: active_seq_maximal_fut_def parked_seq_maximal_fut_def)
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


section \<open>The break-list swap, extracted\<close>

text \<open>\<^bold>\<open>The same move as inside \<open>wf_Sats_fut_live_rneg_comp_res_extend_gc\<close>, stated once
  so the three consumers below share it.\<close>  The recomputation reads the break list only through
  \<^const>\<open>rget_anti_sequence_fut\<close> at two anchors, and both are at or above the collection
  floor -- the active one because \<^const>\<open>ranti_pseq_fn_sat_fut\<close>'s guard absorbs everything
  below \<open>mval\<close>, the parked one because \<^const>\<open>wf_Sats_fut_live\<close> carries
  \<open>m \<le> beta_tp\<close>.  So the collected list and the full one give the same result, by
  \<open>reach_pseq_below_anchor_cong\<close>.  Neither \<open>obs\<close> nor the target completed set enters
  the argument, which is why one lemma serves the timestamp branch and the claim branch alike.\<close>

lemma rneg_comp_res_fut_gc_cong:
  assumes wf:       "wf_Sats_fut_live m proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v sats"
      and invreach: "set pseq = {k. (proj v, k) \<in> ooov\<alpha>
                       \<and> (m \<le> k \<or> \<not> (\<exists>j. (proj v, j) \<in> ooov\<alpha> \<and> k < j \<and> j < m))}"
      and setF:     "set pseqF = {k. (proj v, k) \<in> ooov\<alpha>}"
      and mlo:      "m \<le> mval"
  shows "rneg_comp_res_fut mval sats obsX I pseq ta'
       = rneg_comp_res_fut mval sats obsX I pseqF ta'"
proof -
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
  show ?thesis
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
      have mb: "m \<le> beta_tp sv" using wf sv by (simp add: wf_Sats_fut_live_def)
      have g: "\<not> Suc (tps_top ta') < beta_tp sv
                 \<Longrightarrow> rget_anti_sequence_fut pseq ta' (beta_tp sv)
                     = rget_anti_sequence_fut pseqF ta' (beta_tp sv)"
        using cong_anchor[OF mb] by simp
      show "ranti_pseq_fn_seq_fut sv pseq ta' = ranti_pseq_fn_seq_fut sv pseqF ta'"
        by (rule ranti_pseq_fn_seq_fut_pseq_cong[OF g])
    qed
  qed
qed

text \<open>The finiteness the two \<open>_gc\<close> wrappers need, from the reach-aware invariant alone:
  everything at or above the floor is listed, and below the floor there is nowhere to hide.\<close>

lemma finite_key_of_reach:
  fixes pseq :: "nat list" and m :: nat
  assumes invreach: "set pseq = {k. (a, k) \<in> A
                       \<and> (m \<le> k \<or> \<not> (\<exists>j. (a, j) \<in> A \<and> k < j \<and> j < m))}"
  shows "finite {k. (a, k) \<in> A}"
proof (rule finite_subset[of _ "set pseq \<union> {0..<m}"])
  show "{k. (a, k) \<in> A} \<subseteq> set pseq \<union> {0..<m}"
  proof
    fix k assume "k \<in> {k. (a, k) \<in> A}"
    hence kA: "(a, k) \<in> A" by simp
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


section \<open>Maximality is re-established by the recomputation, Future mode\<close>

text \<open>The port of \<open>neg_comp_res_fut_seqmax_extend\<close>  (prefix development).  Unlike its Past
  twin \<open>rneg_comp_res_extend_seqmax\<close> this one KEEPS the maximality premise: the Future
  extend-maximality leaf \<open>ranti_pseq_fn_sat_fut_extend_maximal\<close> needs the old sequence to have
  been maximal, because on its guarded branch the stored sequence stands and there is nothing to
  re-derive it from.\<close>

lemma rneg_comp_res_fut_extend_seqmax:
  assumes wf:   "wf_Sats_fut_live m proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v sats"
      and amax: "active_seq_maximal_fut proj (absent (set_of ta) ooov\<alpha>) v sats"
      and inv:  "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and sub:  "set_of ta \<subseteq> set_of ta'"
      and mhi:  "mval \<le> hull_of ta"
  shows "active_seq_maximal_fut proj (absent (set_of ta') ooov\<alpha>) v
           (fst (rneg_comp_res_fut mval sats obsX I pseq ta'))
       \<and> parked_seq_maximal_fut proj (absent (set_of ta') ooov\<alpha>) v
           (fst (rneg_comp_res_fut mval sats obsX I pseq ta'))"
proof -
  let ?A' = "absent (set_of ta') ooov\<alpha>"
  let ?mA = "map (\<lambda>s0. ranti_pseq_fn_sat_fut mval s0 pseq ta') (active sats)"
  let ?mP = "map (\<lambda>sv. ranti_pseq_fn_seq_fut sv pseq ta') (parked sats)"
  define pseq_i' where "pseq_i' = absent_list proj v ooov\<alpha> ta'"
  have inv_i': "set pseq_i' = {k. (proj v, k) \<in> ?A'}"
    unfolding pseq_i'_def by (rule set_absent_list)
  have dist_i': "distinct pseq_i'" unfolding pseq_i'_def by (rule distinct_absent_list)
  have nc: "rneg_comp_res_fut mval sats obsX I pseq ta'
          = update_sats_time Temporal.Future (Sats ?mA ?mP) obsX I"
    by (rule rneg_comp_res_fut_eq)
  have aM: "\<forall>s\<in>set ?mA. seq s = 0 \<or> (proj v, seq s - 1) \<notin> ?A'"
  proof
    fix a assume "a \<in> set ?mA"
    then obtain a0 where a0: "a0 \<in> set (active sats)"
      and ea: "a = ranti_pseq_fn_sat_fut mval a0 pseq ta'" by auto
    have wfs: "wf_Sat_fut proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v a0"
      using wf a0 unfolding wf_Sats_fut_live_def by blast
    have pre: "wf_Sat_pre Temporal.Future proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v a0"
      using wfs by (rule wf_Sat_fut_imp_pre)
    have bm: "seq a0 \<le> lowest_tp a0" using pre by (auto simp: wf_Sat_pre_def)
    have smx: "seq a0 = 0 \<or> (proj v, seq a0 - 1) \<notin> absent (set_of ta) ooov\<alpha>"
      using amax a0 unfolding active_seq_maximal_fut_def by blast
    show "seq a = 0 \<or> (proj v, seq a - 1) \<notin> ?A'"
      unfolding ea
      by (rule ranti_pseq_fn_sat_fut_extend_maximal[where proj = proj and v = v,
               OF wfs bm smx inv sub mhi])
  qed
  have ready_ext: "\<forall>sv\<in>set (parked sats). (v, beta_tp sv) \<in> ooov\<beta>
        \<and> sequence (ranti_pseq_fn_seq_fut sv pseq ta')
            = low (get_pseq Temporal.Future (beta_tp sv) pseq_i')"
    by (rule update_time_parked_ready_extend_fut[OF wf inv inv_i' dist_i'])
  have seqr: "\<forall>s\<in>set ?mP. sequence s = low (get_pseq Temporal.Future (beta_tp s) pseq_i')"
  proof
    fix s assume "s \<in> set ?mP"
    then obtain sv where sv: "sv \<in> set (parked sats)"
      and es: "s = ranti_pseq_fn_seq_fut sv pseq ta'" by auto
    show "sequence s = low (get_pseq Temporal.Future (beta_tp s) pseq_i')"
      using ready_ext sv es by (simp add: ranti_pseq_fn_seq_fut_geom)
  qed
  have act: "(\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Future ?mA [] [] [] obsX I)).
                seq s = 0 \<or> (proj v, seq s - 1) \<notin> ?A')
           \<and> (\<forall>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Future ?mA [] [] [] obsX I))).
                seq s = 0 \<or> (proj v, seq s - 1) \<notin> ?A')"
    by (rule split_active_time_seqmax_fut[where proj = proj and v = v, OF aM]) auto
  have pass: "(\<forall>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Future ?mP [] [] [] obsX I))).
                 seq s = 0 \<or> (proj v, seq s - 1) \<notin> ?A')
            \<and> (\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Future ?mP [] [] [] obsX I)).
                 sequence s \<le> beta_tp s
                 \<and> (sequence s = 0 \<or> (proj v, sequence s - 1) \<notin> ?A'))"
    by (rule split_passive_time_seqmax_fut[where proj = proj and v = v,
             OF inv_i' dist_i' seqr]) auto
  obtain parked' unparked outp
    where sp: "split_on_opt_time_passive Temporal.Future ?mP [] [] [] obsX I
             = (parked', unparked, outp)"
    by (cases "split_on_opt_time_passive Temporal.Future ?mP [] [] [] obsX I") auto
  obtain kept updated outa
    where sa: "split_on_opt_time_active Temporal.Future ?mA [] [] [] obsX I
             = (kept, updated, outa)"
    by (cases "split_on_opt_time_active Temporal.Future ?mA [] [] [] obsX I") auto
  obtain nact outaa where au: "apply_updates_list Temporal.Future kept (unparked @ updated) []
                             = (nact, outaa)"
    by (cases "apply_updates_list Temporal.Future kept (unparked @ updated) []") auto
  have keptM: "\<forall>s\<in>set kept. seq s = 0 \<or> (proj v, seq s - 1) \<notin> ?A'" using act sa by simp
  have updsM: "\<forall>s\<in>set (unparked @ updated). seq s = 0 \<or> (proj v, seq s - 1) \<notin> ?A'"
    using act pass sa sp by auto
  have nactM: "\<forall>s\<in>set nact. seq s = 0 \<or> (proj v, seq s - 1) \<notin> ?A'"
    using apply_updates_list_seqmax_fut[where proj = proj and v = v and res = "[]",
            OF keptM updsM] au by simp
  have parkedM: "\<forall>s\<in>set parked'. sequence s \<le> beta_tp s
                   \<and> (sequence s = 0 \<or> (proj v, sequence s - 1) \<notin> ?A')"
    using pass sp by simp
  have res: "fst (update_sats_time Temporal.Future (Sats ?mA ?mP) obsX I) = Sats nact parked'"
    using sp sa au by (simp add: update_sats_time_def Let_def case_prod_beta)
  show ?thesis using nactM parkedM unfolding nc res
    by (simp add: active_seq_maximal_fut_def parked_seq_maximal_fut_def)
qed

text \<open>And the same at the operator's garbage-collected break list.\<close>

lemma rneg_comp_res_fut_seqmax_gc:
  assumes wf:       "wf_Sats_fut_live m proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v sats"
      and amax:     "active_seq_maximal_fut proj (absent (set_of ta) ooov\<alpha>) v sats"
      and invreach: "set pseq = {k. (proj v, k) \<in> ooov\<alpha>
                       \<and> (m \<le> k \<or> \<not> (\<exists>j. (proj v, j) \<in> ooov\<alpha> \<and> k < j \<and> j < m))}"
      and mlo:      "m \<le> mval"
      and mhi:      "mval \<le> hull_of ta"
      and sub:      "set_of ta \<subseteq> set_of ta'"
  shows "active_seq_maximal_fut proj (absent (set_of ta') ooov\<alpha>) v
           (fst (rneg_comp_res_fut mval sats obsX I pseq ta'))
       \<and> parked_seq_maximal_fut proj (absent (set_of ta') ooov\<alpha>) v
           (fst (rneg_comp_res_fut mval sats obsX I pseq ta'))"
proof -
  have finA: "finite {k. (proj v, k) \<in> ooov\<alpha>}" by (rule finite_key_of_reach[OF invreach])
  define pseqF where "pseqF = sorted_list_of_set {k. (proj v, k) \<in> ooov\<alpha>}"
  have setF: "set pseqF = {k. (proj v, k) \<in> ooov\<alpha>}" unfolding pseqF_def using finA by simp
  have eq: "rneg_comp_res_fut mval sats obsX I pseq ta'
          = rneg_comp_res_fut mval sats obsX I pseqF ta'"
    by (rule rneg_comp_res_fut_gc_cong[OF wf invreach setF mlo])
  show ?thesis unfolding eq by (rule rneg_comp_res_fut_extend_seqmax[OF wf amax setF sub mhi])
qed

text \<open>The mapping wrapper.  One lemma covers both the claim branch and the timestamp branch, the
  latter as the \<open>dn' := dn\<close> instance, exactly as in the Past.\<close>

lemma sats_maximal_rneg_compute_results_fut:
  assumes wf:     "rwf_negi_gc Temporal.Future m dn ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs
                     back_index sats_seqs"
      and seqmax: "\<forall>\<alpha>_key inner pseq \<beta>_key sats.
                     sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow>
                     active_seq_maximal_fut proj (absent (set_of (dn (1 :: 2))) ooov\<alpha>) \<beta>_key sats"
      and mlo:    "m \<le> mval"
      and mhi:    "mval \<le> hull_of (dn (1 :: 2))"
      and sub:    "set_of (dn (1 :: 2)) \<subseteq> set_of (dn' (1 :: 2))"
  shows "sats_maximal_fut proj (absent (set_of (dn' (1 :: 2))) ooov\<alpha>)
           (fst (rneg_compute_results_fut mval obsX I (dn' (1 :: 2)) back_index sats_seqs))"
proof -
  let ?A = "absent (set_of (dn (1 :: 2))) ooov\<alpha>"
  let ?t = "dn' (1 :: 2)"
  let ?R = "\<lambda>\<alpha>_key. {i. (\<alpha>_key, i) \<in> ooov\<alpha>
                       \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> i < j \<and> j < m))}"
  let ?ss' = "fst (rneg_compute_results_fut mval obsX I ?t back_index sats_seqs)"
  from wf[unfolded rwf_negi_gc_Future_unfold] have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
          wf_Sats_fut_live m proj I obs ?A ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
        \<and> (set pseq = ?R \<alpha>_key)
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> ?R \<alpha>_key = {}" by meson
  have key: "\<And>\<alpha>_key inner pseq \<beta>_key sats. ?ss' \<alpha>_key = Some (inner, pseq)
        \<Longrightarrow> inner \<beta>_key = Some sats
        \<Longrightarrow> active_seq_maximal_fut proj (absent (set_of ?t) ooov\<alpha>) \<beta>_key sats
            \<and> parked_seq_maximal_fut proj (absent (set_of ?t) ooov\<alpha>) \<beta>_key sats"
  proof -
    fix \<alpha>_key inner pseq \<beta>_key sats
    assume look': "?ss' \<alpha>_key = Some (inner, pseq)" and inn': "inner \<beta>_key = Some sats"
    have a_some: "sats_seqs \<alpha>_key \<noteq> None"
    proof
      assume "sats_seqs \<alpha>_key = None"
      hence "\<alpha>_key \<notin> fst ` set back_index" using PKin[rule_format, of \<alpha>_key \<beta>_key] by simp
      hence "?ss' \<alpha>_key = None" by (simp add: rneg_compute_results_fut_dom)
      thus False using look' by simp
    qed
    then obtain old_inner opseq where sq: "sats_seqs \<alpha>_key = Some (old_inner, opseq)" by auto
    have vkey: "distinct opseq \<and> (case old_inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
          wf_Sats_fut_live m proj I obs ?A ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom old_inner
        \<and> (set opseq = ?R \<alpha>_key)"
      using PKin[rule_format, of \<alpha>_key \<beta>_key] sq by simp
    have m\<alpha>: "\<alpha>_key \<in> fst ` set back_index" using vkey by simp
    define inn where "inn = map_of (zip (back_index_all_\<beta> \<alpha>_key back_index)
            (map (\<lambda>\<beta>. fst (case old_inner \<beta> of None \<Rightarrow> (Sats [] [], [])
                            | Some sats \<Rightarrow> rneg_comp_res_fut mval sats obsX I opseq ?t))
                 (back_index_all_\<beta> \<alpha>_key back_index)))"
    have look: "?ss' \<alpha>_key = Some (inn, opseq)"
      unfolding inn_def
      by (rule rneg_compute_results_fut_lookup[where sats_seqs = sats_seqs and \<alpha>_key = \<alpha>_key
                 and obs' = obsX and I = I and t = ?t, OF sq m\<alpha>])
    have inneq: "inner = inn" using look look' by simp
    have b_in: "\<beta>_key \<in> set (back_index_all_\<beta> \<alpha>_key back_index)"
    proof -
      have "inn \<beta>_key = Some sats" using inn' inneq by simp
      thus ?thesis unfolding inn_def by (metis map_of_SomeD set_zip_leftD)
    qed
    have inn_b: "inn \<beta>_key = Some (fst (case old_inner \<beta>_key of None \<Rightarrow> (Sats [] [], [])
                    | Some sats \<Rightarrow> rneg_comp_res_fut mval sats obsX I opseq ?t))"
      unfolding inn_def using b_in by (simp add: map_of_zip_map)
    have sats_eq: "sats = fst (case old_inner \<beta>_key of None \<Rightarrow> (Sats [] [], [])
                    | Some sats \<Rightarrow> rneg_comp_res_fut mval sats obsX I opseq ?t)"
      using inn' inneq inn_b by simp
    show "active_seq_maximal_fut proj (absent (set_of ?t) ooov\<alpha>) \<beta>_key sats
        \<and> parked_seq_maximal_fut proj (absent (set_of ?t) ooov\<alpha>) \<beta>_key sats"
    proof (cases "old_inner \<beta>_key")
      case None
      thus ?thesis using sats_eq
        by (simp add: active_seq_maximal_fut_def parked_seq_maximal_fut_def)
    next
      case (Some os)
      have p\<beta>: "\<alpha>_key = proj \<beta>_key" using vkey Some by (auto split: option.splits)
      have wfos: "wf_Sats_fut_live m proj I obs ?A ooov\<beta> \<beta>_key os"
        using vkey Some by (auto split: option.splits)
      have amx: "active_seq_maximal_fut proj ?A \<beta>_key os" using seqmax sq Some by blast
      have ivreach: "set opseq = {k. (proj \<beta>_key, k) \<in> ooov\<alpha>
                       \<and> (m \<le> k \<or> \<not> (\<exists>j. (proj \<beta>_key, j) \<in> ooov\<alpha> \<and> k < j \<and> j < m))}"
        using vkey p\<beta> by auto
      have se: "sats = fst (rneg_comp_res_fut mval os obsX I opseq ?t)"
        using sats_eq Some by simp
      show ?thesis unfolding se
        by (rule rneg_comp_res_fut_seqmax_gc[OF wfos amx ivreach mlo mhi sub])
    qed
  qed
  show ?thesis using key by (auto simp: sats_maximal_fut_def)
qed

lemma sats_maximal_rneg_compute_results_fut_same:
  assumes wf:     "rwf_negi_gc Temporal.Future m dn ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs
                     back_index sats_seqs"
      and seqmax: "\<forall>\<alpha>_key inner pseq \<beta>_key sats.
                     sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow>
                     active_seq_maximal_fut proj (absent (set_of (dn (1 :: 2))) ooov\<alpha>) \<beta>_key sats"
      and mlo:    "m \<le> mval"
      and mhi:    "mval \<le> hull_of (dn (1 :: 2))"
  shows "sats_maximal_fut proj (absent (set_of (dn (1 :: 2))) ooov\<alpha>)
           (fst (rneg_compute_results_fut mval obsX I (dn (1 :: 2)) back_index sats_seqs))"
  by (rule sats_maximal_rneg_compute_results_fut[where dn' = dn, OF wf seqmax mlo mhi subset_refl])


section \<open>Output delta of the timestamp branch, Future mode\<close>

text \<open>The per-key delta.  \<open>update_time_out_gc_fut\<close>  (prefix development) takes the absence
  set as a wholly free parameter, so it is a triage class-(1) citation: no bridge, no synthesis, no
  \<open>synth\<close>.  The only work is the idempotence collapse, and that is the same
  \<open>set_anti_gaps_reach\<close> step the invariant branch used.\<close>

lemma rneg_comp_res_fut_out_gc:
  assumes wf:       "wf_Sats_fut_live m proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v sats"
      and amax:     "active_seq_maximal_fut proj (absent (set_of ta) ooov\<alpha>) v sats"
      and pmax:     "parked_seq_maximal_fut proj (absent (set_of ta) ooov\<alpha>) v sats"
      and invreach: "set pseq = {k. (proj v, k) \<in> ooov\<alpha>
                       \<and> (m \<le> k \<or> \<not> (\<exists>j. (proj v, j) \<in> ooov\<alpha> \<and> k < j \<and> j < m))}"
      and mhull:    "m \<le> hull_of ta"
      and obs':     "obs' = insert_into_obsseq tp tsv obs"
      and wfobs:    "wf_obs_seq obs"
      and notlit:   "\<And>u. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp u"
      and tslo:     "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> tsv"
      and tshi:     "enat tsv \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and exJ:      "\<And>j. j < m \<Longrightarrow> snd (approximate_ts j obs) = enat (fst (approximate_ts j obs))"
      and exFr:     "0 < m \<Longrightarrow> snd (approximate_ts m obs) = enat (fst (approximate_ts m obs))"
      and exM:      "0 < m \<Longrightarrow> (\<And>p. enat (fst (approximate_ts p obs))
                        \<le> enat (fst (approximate_ts m obs)) + right I
                        \<Longrightarrow> snd (approximate_ts p obs) = enat (fst (approximate_ts p obs)))"
  shows "set (snd (rneg_comp_res_fut m sats obs' I pseq ta))
       = {mm. \<exists>j. (v, mm, j) \<in> SEQ_fut proj (absent (set_of ta) ooov\<alpha>) ooov\<beta>
                  \<and> tp_qualifies I obs' mm j}
       - {mm. \<exists>j. (v, mm, j) \<in> SEQ_fut proj (absent (set_of ta) ooov\<alpha>) ooov\<beta>
                  \<and> tp_qualifies I obs mm j}"
proof -
  have abs: "absent (set_of ta) ooov\<alpha> = absent_below (Suc (tps_top ta)) (synth ta ooov\<alpha>)"
    by (rule absent_eq_absent_below_synth)
  have rinvB: "set (anti_gaps pseq ta)
             = {k. (proj v, k) \<in> synth ta ooov\<alpha>
                 \<and> (m \<le> k \<or> \<not> (\<exists>j. (proj v, j) \<in> synth ta ooov\<alpha> \<and> k < j \<and> j < m))}"
    by (rule set_anti_gaps_reach[OF invreach mhull])
  have idem: "Sats (map (\<lambda>s. anti_pseq_fn_sat_fut m (Suc (tps_top ta)) s (anti_gaps pseq ta))
                        (active sats))
                   (map (\<lambda>sv. anti_pseq_fn_seq_fut (Suc (tps_top ta)) sv (anti_gaps pseq ta))
                        (parked sats)) = sats"
    by (rule neg_reanti_idem_live_opseq_fut[OF wf[unfolded abs] amax[unfolded abs]
               pmax[unfolded abs] rinvB])
  have nc: "rneg_comp_res_fut m sats obs' I pseq ta = update_sats_time Temporal.Future sats obs' I"
    unfolding rneg_comp_res_fut_def neg_comp_res_fut_def Let_def idem by (rule refl)
  define pi' where "pi' = absent_list proj v ooov\<alpha> ta"
  have inv': "set pi' = {k. (proj v, k) \<in> absent (set_of ta) ooov\<alpha>}"
    unfolding pi'_def by (rule set_absent_list)
  have dist': "distinct pi'" unfolding pi'_def by (rule distinct_absent_list)
  show ?thesis unfolding nc
    by (rule update_time_out_gc_fut[OF wf obs' wfobs notlit tslo tshi amax pmax inv' dist'
             exJ exFr exM])
qed

text \<open>The \<open>None \<Rightarrow> undefined\<close> branch never fires, stated as its own lemma exactly as in the
  Past: the prefix closes this with \<open>smt\<close>, and here it is \<open>map_cong\<close> plus the
  totality hypothesis.\<close>

lemma rneg_compute_results_fut_snd_cong:
  assumes nn: "\<And>\<alpha>k. \<alpha>k \<in> set (back_index_all_\<alpha> back_index)
                     \<Longrightarrow> \<exists>inner pseq. mapping \<alpha>k = Some (inner, pseq)"
  shows "snd (rneg_compute_results_fut mval obs' I ta back_index mapping)
       = concat (map (\<lambda>\<alpha>k. case mapping \<alpha>k of None \<Rightarrow> []
                   | Some (inner, pseq) \<Rightarrow>
                       zip (back_index_all_\<beta> \<alpha>k back_index)
                           (map (\<lambda>\<beta>k. snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], [])
                                            | Some sats \<Rightarrow> rneg_comp_res_fut mval sats obs' I pseq ta))
                                (back_index_all_\<beta> \<alpha>k back_index)))
             (back_index_all_\<alpha> back_index))"
  unfolding rneg_compute_results_fut_def Let_def prod.sel map_map
  by (rule arg_cong[where f = concat], rule map_cong[OF refl])
     (auto dest!: nn simp: comp_def)

text \<open>And the delta itself.  The absence set is FIXED here -- only \<open>obs\<close> moves -- so the
  right-hand side converts by \<open>RNEGUNTIL_eq_NEGUNTIL_rsynth\<close> and the per-key work is
  \<open>rneg_comp_res_fut_out_gc\<close>.  The step that finds a stored cell for a NEW output is the
  Future one: from \<open>tp_qualifies\<close> at the output point and \<open>mm \<le> j\<close> the beta index
  \<open>j\<close> is at or above the floor (\<open>neguntil_full_below_fr_eq\<close>), which is exactly the
  coverage condition \<^const>\<open>rwf_negi_gc\<close> carries at
  \<^const>\<open>Temporal.Future\<close>.\<close>

lemma rneg_compute_results_fut_out_gc:
  assumes wf:      "rwf_negi_gc Temporal.Future m dn ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs
                      back_index sats_seqs"
      and obs':    "obs' = insert_into_obsseq tp tsv obs"
      and notlit:  "\<And>u. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp u"
      and tslo:    "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> tsv"
      and tshi:    "enat tsv \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and seqmax:  "\<forall>\<alpha>_key inner pseq \<beta>_key sats.
                      sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow>
                      active_seq_maximal_fut proj (absent (set_of (dn (1 :: 2))) ooov\<alpha>) \<beta>_key sats"
      and pseqmax: "\<forall>\<alpha>_key inner pseq \<beta>_key sats.
                      sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow>
                      parked_seq_maximal_fut proj (absent (set_of (dn (1 :: 2))) ooov\<alpha>) \<beta>_key sats"
      and mhull:   "m \<le> hull_of (dn (1 :: 2))"
      and exJ:     "\<And>j. j < m \<Longrightarrow> snd (approximate_ts j obs) = enat (fst (approximate_ts j obs))"
      and exFr:    "0 < m \<Longrightarrow> snd (approximate_ts m obs) = enat (fst (approximate_ts m obs))"
      and exM:     "0 < m \<Longrightarrow> (\<And>p. enat (fst (approximate_ts p obs))
                       \<le> enat (fst (approximate_ts m obs)) + right I
                       \<Longrightarrow> snd (approximate_ts p obs) = enat (fst (approximate_ts p obs)))"
  shows "set (List.maps (\<lambda>(w, is). map (\<lambda>mm. oVal mm w) is)
                (snd (rneg_compute_results_fut m obs' I (dn (1 :: 2)) back_index sats_seqs)))
       = (\<lambda>(w, mm). oVal mm w) `
           (RNEGUNTIL I obs' attrs (set_of (dn (1 :: 2))) ooov\<alpha> ooov\<beta>
            - RNEGUNTIL I obs attrs (set_of (dn (1 :: 2))) ooov\<alpha> ooov\<beta>)"
proof -
  let ?A = "absent (set_of (dn (1 :: 2))) ooov\<alpha>"
  let ?t = "dn (1 :: 2)"
  let ?R = "\<lambda>\<alpha>_key. {i. (\<alpha>_key, i) \<in> ooov\<alpha>
                       \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> i < j \<and> j < m))}"
  from wf[unfolded rwf_negi_gc_Future_unfold]
  have S3: "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)" and Sobs: "wf_obs_seq obs"
   and S5: "attrs (1 :: 2) = fv_tra \<alpha>" and S6: "attrs (2 :: 2) = fv_tra \<beta>" by blast+
  from wf[unfolded rwf_negi_gc_Future_unfold] have SATS: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
          wf_Sats_fut_live m proj I obs ?A ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
        \<and> (set pseq = ?R \<alpha>_key)
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> ?R \<alpha>_key = {}" by meson
  from wf[unfolded rwf_negi_gc_Future_unfold] have LIVEB: "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> m \<le> j
       \<longrightarrow> (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats)"
    by meson
  have pj: "perm_tuple (attrs 2) (attrs 1) = proj" using S3 S5 S6 by simp
  have ns: "\<And>w mm obs0. ((w, mm) \<in> RNEGUNTIL I obs0 attrs (set_of ?t) ooov\<alpha> ooov\<beta>)
        = (\<exists>j. (w, mm, j) \<in> SEQ_fut proj ?A ooov\<beta> \<and> tp_qualifies I obs0 mm j)"
    by (auto simp: RNEGUNTIL_def SEQ_fut_def pj)
  define D where "D = (\<lambda>w. {mm. \<exists>j. (w, mm, j) \<in> SEQ_fut proj ?A ooov\<beta>
                                    \<and> tp_qualifies I obs' mm j}
                          - {mm. \<exists>j. (w, mm, j) \<in> SEQ_fut proj ?A ooov\<beta>
                                    \<and> tp_qualifies I obs mm j})"
  have Dchar: "\<And>w mm. (mm \<in> D w)
        = ((w, mm) \<in> RNEGUNTIL I obs' attrs (set_of ?t) ooov\<alpha> ooov\<beta>
                     - RNEGUNTIL I obs attrs (set_of ?t) ooov\<alpha> ooov\<beta>)"
    unfolding D_def using ns by auto
  have covb: "\<And>w mm. (w, mm) \<in> RNEGUNTIL I obs' attrs (set_of ?t) ooov\<alpha> ooov\<beta>
                                 - RNEGUNTIL I obs attrs (set_of ?t) ooov\<alpha> ooov\<beta>
                     \<Longrightarrow> w \<in> fst ` ooov\<beta>"
  proof -
    fix w mm assume "(w, mm) \<in> RNEGUNTIL I obs' attrs (set_of ?t) ooov\<alpha> ooov\<beta>
                                - RNEGUNTIL I obs attrs (set_of ?t) ooov\<alpha> ooov\<beta>"
    hence "(w, mm) \<in> RNEGUNTIL I obs' attrs (set_of ?t) ooov\<alpha> ooov\<beta>" by auto
    then obtain j where "(w, mm, j) \<in> SEQ_fut proj ?A ooov\<beta>" using ns by blast
    thus "w \<in> fst ` ooov\<beta>" by (force simp: SEQ_fut_def image_iff)
  qed
  have RHS_eq: "(\<lambda>(w, mm). oVal mm w) `
        (RNEGUNTIL I obs' attrs (set_of ?t) ooov\<alpha> ooov\<beta>
         - RNEGUNTIL I obs attrs (set_of ?t) ooov\<alpha> ooov\<beta>)
      = (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>mm. oVal mm w) ` (D w))"
  proof (rule set_eqI, rule iffI)
    fix x assume "x \<in> (\<lambda>(w, mm). oVal mm w) `
        (RNEGUNTIL I obs' attrs (set_of ?t) ooov\<alpha> ooov\<beta>
         - RNEGUNTIL I obs attrs (set_of ?t) ooov\<alpha> ooov\<beta>)"
    then obtain w mm where xwm: "x = oVal mm w"
      and d: "(w, mm) \<in> RNEGUNTIL I obs' attrs (set_of ?t) ooov\<alpha> ooov\<beta>
                        - RNEGUNTIL I obs attrs (set_of ?t) ooov\<alpha> ooov\<beta>" by auto
    have "w \<in> fst ` ooov\<beta>" using d covb by blast
    moreover have "mm \<in> D w" using d by (simp add: Dchar)
    ultimately show "x \<in> (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>mm. oVal mm w) ` (D w))" using xwm by auto
  next
    fix x assume "x \<in> (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>mm. oVal mm w) ` (D w))"
    then obtain w mm where mD: "mm \<in> D w" and xwm: "x = oVal mm w" by blast
    hence "(w, mm) \<in> RNEGUNTIL I obs' attrs (set_of ?t) ooov\<alpha> ooov\<beta>
                     - RNEGUNTIL I obs attrs (set_of ?t) ooov\<alpha> ooov\<beta>" by (simp add: Dchar)
    thus "x \<in> (\<lambda>(w, mm). oVal mm w) `
        (RNEGUNTIL I obs' attrs (set_of ?t) ooov\<alpha> ooov\<beta>
         - RNEGUNTIL I obs attrs (set_of ?t) ooov\<alpha> ooov\<beta>)" using xwm by auto
  qed
  have nn: "\<And>\<alpha>k. \<alpha>k \<in> set (back_index_all_\<alpha> back_index)
                  \<Longrightarrow> \<exists>inner pseq. sats_seqs \<alpha>k = Some (inner, pseq)"
  proof -
    fix \<alpha>k assume "\<alpha>k \<in> set (back_index_all_\<alpha> back_index)"
    hence "\<alpha>k \<in> fst ` set back_index" by (simp add: set_back_index_all_\<alpha>)
    hence "sats_seqs \<alpha>k \<noteq> None" using SATS[rule_format, of \<alpha>k undefined]
      by (cases "sats_seqs \<alpha>k") auto
    thus "\<exists>inner pseq. sats_seqs \<alpha>k = Some (inner, pseq)" by auto
  qed
  have outp_eq: "snd (rneg_compute_results_fut m obs' I ?t back_index sats_seqs)
      = concat (map (\<lambda>\<alpha>k. case sats_seqs \<alpha>k of None \<Rightarrow> []
                  | Some (inner, pseq) \<Rightarrow>
                      zip (back_index_all_\<beta> \<alpha>k back_index)
                          (map (\<lambda>\<beta>k. snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], [])
                                           | Some sats \<Rightarrow> rneg_comp_res_fut m sats obs' I pseq ?t))
                               (back_index_all_\<beta> \<alpha>k back_index)))
            (back_index_all_\<alpha> back_index))"
    by (rule rneg_compute_results_fut_snd_cong[OF nn])
  have perw: "\<And>\<alpha>k \<beta>k inner pseq sats. sats_seqs \<alpha>k = Some (inner, pseq) \<Longrightarrow> inner \<beta>k = Some sats
        \<Longrightarrow> set (snd (rneg_comp_res_fut m sats obs' I pseq ?t)) = D \<beta>k"
  proof -
    fix \<alpha>k \<beta>k inner pseq sats
    assume sq: "sats_seqs \<alpha>k = Some (inner, pseq)" and bs: "inner \<beta>k = Some sats"
    have vkey: "distinct pseq \<and> (case inner \<beta>k of
        Some sats \<Rightarrow> \<beta>k \<in> fst ` ooov\<beta> \<and> \<alpha>k = proj \<beta>k \<and>
          wf_Sats_fut_live m proj I obs ?A ooov\<beta> \<beta>k sats
      | None \<Rightarrow> True) \<and> \<alpha>k \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>k back_index) = dom inner
        \<and> (set pseq = ?R \<alpha>k)"
      using SATS[rule_format, of \<alpha>k \<beta>k] sq by simp
    have wfs: "wf_Sats_fut_live m proj I obs ?A ooov\<beta> \<beta>k sats"
      using vkey bs by (auto split: option.splits)
    have p\<beta>: "\<alpha>k = proj \<beta>k" using vkey bs by (auto split: option.splits)
    have iv: "set pseq = {k. (proj \<beta>k, k) \<in> ooov\<alpha>
                \<and> (m \<le> k \<or> \<not> (\<exists>j. (proj \<beta>k, j) \<in> ooov\<alpha> \<and> k < j \<and> j < m))}"
      using vkey p\<beta> by auto
    have sm: "active_seq_maximal_fut proj ?A \<beta>k sats" by (rule seqmax[rule_format, OF sq bs])
    have pm: "parked_seq_maximal_fut proj ?A \<beta>k sats" by (rule pseqmax[rule_format, OF sq bs])
    show "set (snd (rneg_comp_res_fut m sats obs' I pseq ?t)) = D \<beta>k"
      unfolding D_def
      by (rule rneg_comp_res_fut_out_gc[OF wfs sm pm iv mhull obs' Sobs notlit tslo tshi
               exJ exFr exM])
  qed
  have lhs_eq: "set (List.maps (\<lambda>(w, is). map (\<lambda>mm. oVal mm w) is)
                       (snd (rneg_compute_results_fut m obs' I ?t back_index sats_seqs)))
      = (\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index). \<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index).
           (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. oVal mm \<beta>k) `
                set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], [])
                          | Some sats \<Rightarrow> rneg_comp_res_fut m sats obs' I pseq ?t))
            | None \<Rightarrow> {}))"
  proof -
    have "set (List.maps (\<lambda>(w, is). map (\<lambda>mm. oVal mm w) is)
                 (snd (rneg_compute_results_fut m obs' I ?t back_index sats_seqs)))
        = (\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index).
             set (List.maps (\<lambda>(w, is). map (\<lambda>mm. oVal mm w) is)
                   (case sats_seqs \<alpha>k of None \<Rightarrow> []
                    | Some (inner, pseq) \<Rightarrow> zip (back_index_all_\<beta> \<alpha>k back_index)
                        (map (\<lambda>\<beta>k. snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], [])
                                         | Some sats \<Rightarrow> rneg_comp_res_fut m sats obs' I pseq ?t))
                             (back_index_all_\<beta> \<alpha>k back_index)))))"
      unfolding outp_eq maps_concat by (simp add: image_image)
    also have "\<dots> = (\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index).
           \<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index).
           (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. oVal mm \<beta>k) `
                set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], [])
                          | Some sats \<Rightarrow> rneg_comp_res_fut m sats obs' I pseq ?t))
            | None \<Rightarrow> {}))"
    proof (rule SUP_cong[OF refl])
      fix \<alpha>k assume "\<alpha>k \<in> set (back_index_all_\<alpha> back_index)"
      show "set (List.maps (\<lambda>(w, is). map (\<lambda>mm. oVal mm w) is)
                  (case sats_seqs \<alpha>k of None \<Rightarrow> []
                   | Some (inner, pseq) \<Rightarrow> zip (back_index_all_\<beta> \<alpha>k back_index)
                       (map (\<lambda>\<beta>k. snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], [])
                                        | Some sats \<Rightarrow> rneg_comp_res_fut m sats obs' I pseq ?t))
                            (back_index_all_\<beta> \<alpha>k back_index))))
          = (\<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index).
               (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. oVal mm \<beta>k) `
                    set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], [])
                              | Some sats \<Rightarrow> rneg_comp_res_fut m sats obs' I pseq ?t))
                | None \<Rightarrow> {}))"
      proof (cases "sats_seqs \<alpha>k")
        case None thus ?thesis by simp
      next
        case (Some ip)
        obtain inner pseq where ip: "ip = (inner, pseq)" by fastforce
        have "set (List.maps (\<lambda>(w, is). map (\<lambda>mm. oVal mm w) is)
                    (zip (back_index_all_\<beta> \<alpha>k back_index)
                      (map (\<lambda>\<beta>k. snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], [])
                                       | Some sats \<Rightarrow> rneg_comp_res_fut m sats obs' I pseq ?t))
                           (back_index_all_\<beta> \<alpha>k back_index))))
            = (\<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index). (\<lambda>mm. oVal mm \<beta>k) `
                 set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], [])
                           | Some sats \<Rightarrow> rneg_comp_res_fut m sats obs' I pseq ?t)))"
          by (rule set_maps_zip_map[where g = \<open>\<lambda>w mm. oVal mm w\<close>
                and h = \<open>\<lambda>\<beta>k. snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], [])
                                    | Some sats \<Rightarrow> rneg_comp_res_fut m sats obs' I pseq ?t)\<close>])
        thus ?thesis unfolding Some ip by simp
      qed
    qed
    finally show ?thesis .
  qed
  have lhsD: "(\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index).
           \<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index).
           (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. oVal mm \<beta>k) `
                set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], [])
                          | Some sats \<Rightarrow> rneg_comp_res_fut m sats obs' I pseq ?t))
            | None \<Rightarrow> {}))
      = (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>mm. oVal mm w) ` (D w))"
  proof (rule set_eqI, rule iffI)
    fix x assume "x \<in> (\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index).
           \<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index).
           (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. oVal mm \<beta>k) `
                set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], [])
                          | Some sats \<Rightarrow> rneg_comp_res_fut m sats obs' I pseq ?t))
            | None \<Rightarrow> {}))"
    then obtain \<alpha>k \<beta>k where ak: "\<alpha>k \<in> set (back_index_all_\<alpha> back_index)"
      and bk: "\<beta>k \<in> set (back_index_all_\<beta> \<alpha>k back_index)"
      and xin: "x \<in> (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. oVal mm \<beta>k) `
                set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], [])
                          | Some sats \<Rightarrow> rneg_comp_res_fut m sats obs' I pseq ?t))
            | None \<Rightarrow> {})" by blast
    then obtain inner pseq where sq: "sats_seqs \<alpha>k = Some (inner, pseq)"
      by (cases "sats_seqs \<alpha>k") auto
    show "x \<in> (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>mm. oVal mm w) ` (D w))"
    proof (cases "inner \<beta>k")
      case None thus ?thesis using xin sq by simp
    next
      case (Some sats)
      have "\<beta>k \<in> fst ` ooov\<beta>" using SATS[rule_format, of \<alpha>k \<beta>k] sq Some
        by (auto split: option.splits)
      moreover have "x \<in> (\<lambda>mm. oVal mm \<beta>k) ` (D \<beta>k)" using xin sq Some perw[OF sq Some] by simp
      ultimately show ?thesis by auto
    qed
  next
    fix x assume "x \<in> (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>mm. oVal mm w) ` (D w))"
    then obtain w m0 where w: "w \<in> fst ` ooov\<beta>" and m0D: "m0 \<in> D w" and xwm: "x = oVal m0 w"
      by blast
    have m0new: "\<exists>j. (w, m0, j) \<in> SEQ_fut proj ?A ooov\<beta> \<and> tp_qualifies I obs' m0 j"
      and m0notold: "\<not> (\<exists>j. (w, m0, j) \<in> SEQ_fut proj ?A ooov\<beta> \<and> tp_qualifies I obs m0 j)"
      using m0D unfolding D_def by auto
    from m0new obtain j where jseq: "(w, m0, j) \<in> SEQ_fut proj ?A ooov\<beta>"
      and jqual': "tp_qualifies I obs' m0 j" by blast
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
    then obtain inner pseq sats where sq: "sats_seqs (proj w) = Some (inner, pseq)"
      and bs: "inner w = Some sats" using LIVEB mj by blast
    have wbk: "w \<in> set (back_index_all_\<beta> (proj w) back_index)"
    proof -
      have "set (back_index_all_\<beta> (proj w) back_index) = dom inner"
        using SATS[rule_format, of "proj w" w] sq by simp
      thus ?thesis using bs by (auto simp: dom_def)
    qed
    have akbi: "proj w \<in> set (back_index_all_\<alpha> back_index)"
    proof -
      have "proj w \<in> fst ` set back_index" using SATS[rule_format, of "proj w" w] sq by simp
      thus ?thesis by (simp add: set_back_index_all_\<alpha>)
    qed
    have xup: "x \<in> (\<lambda>mm. oVal mm w) ` set (snd (rneg_comp_res_fut m sats obs' I pseq ?t))"
      using m0D perw[OF sq bs] xwm by simp
    have xcase: "x \<in> (case sats_seqs (proj w) of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. oVal mm w) `
          set (snd (case inner w of None \<Rightarrow> (Sats [] [], [])
                    | Some sats \<Rightarrow> rneg_comp_res_fut m sats obs' I pseq ?t)) | None \<Rightarrow> {})"
      using xup sq bs by simp
    show "x \<in> (\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index).
           \<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index).
           (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. oVal mm \<beta>k) `
                set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], [])
                          | Some sats \<Rightarrow> rneg_comp_res_fut m sats obs' I pseq ?t))
            | None \<Rightarrow> {}))"
      using akbi wbk xcase by blast
  qed
  show ?thesis unfolding lhs_eq lhsD by (rule RHS_eq[symmetric])
qed


section \<open>Output delta of the alpha claim, Future mode\<close>

text \<open>\<^bold>\<open>The one lemma in the chain that is triage class (3) all the way down.\<close>  Its two
  absence sets are \<^const>\<open>absent\<close> at DIFFERENT completed sets, so the synthesis bridge is
  useless in both directions (\<open>synth_hole_filled_not_subset\<close>,
  \<open>synth_gap_opened_not_superset\<close>) and \<open>neg_comp_res_fut_out_extend\<close>
   (prefix development) has to be re-proved over the set.  Every leaf it cites is either already a
  range twin (\<open>update_time_sats_kept_wf_fut_extend\<close>,
  \<open>update_time_sats_updates_wf_fut_extend\<close>, \<open>ranti_pseq_fn_sat_fut_seq_le\<close>,
  \<open>wf_Sats_fut_live_rneg_comp_res_extend\<close>) or absence-set polymorphic and cited unchanged.

  \<^bold>\<open>Two premises change shape, and both changes are forced by geometry rather than by
  taste.\<close>  The prefix's dichotomy on a run point is "below the old watermark, or at or above it";
  here it is "settled in \<open>ta\<close>, or not", and the second horn gives
  \<open>hull_of ta \<le> k\<close> by \<open>not_covered_ge_hull\<close> rather than a watermark bound.  So

  \<^item> \<open>wmA\<close> is stated at \<^const>\<open>hull_of\<close>, not at the ceiling
    \<open>Suc (tps_top ta)\<close>: an unsettled run point may sit anywhere at or above the hull, in
    particular BELOW the top, so the top is not a bound on it;
  \<^item> \<open>mle : m \<le> hull_of ta\<close> is needed where the prefix used \<open>m \<le> wm\<^sub>\<alpha>\<close>,
    and for the same purpose -- to push the floor below the first unsettled point.

  Both hold at the operator's own frontier, which is \<^const>\<open>wm_until_op\<close> of a
  \<^const>\<open>min\<close> of hulls.\<close>

lemma rneg_comp_res_fut_out_extend:
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats_fut_live m proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v sats"
      and amax:  "active_seq_maximal_fut proj (absent (set_of ta) ooov\<alpha>) v sats"
      and inv:   "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and sub:   "set_of ta \<subseteq> set_of ta'"
      and mlew:  "mval \<le> hull_of ta"
      and mle:   "m \<le> hull_of ta"
      and wmA:   "0 < m \<Longrightarrow> m < wm_until_op I obs (hull_of ta)"
  shows "set (snd (rneg_comp_res_fut mval sats obs I pseq ta'))
       = {mm. \<exists>j. (v, mm, j) \<in> SEQ_fut proj (absent (set_of ta') ooov\<alpha>) ooov\<beta>
                  \<and> tp_qualifies I obs mm j}
         - {mm. \<exists>j. (v, mm, j) \<in> SEQ_fut proj (absent (set_of ta) ooov\<alpha>) ooov\<beta>
                    \<and> tp_qualifies I obs mm j}"
proof -
  let ?A = "absent (set_of ta) ooov\<alpha>"
  let ?A' = "absent (set_of ta') ooov\<alpha>"
  let ?mA = "map (\<lambda>s0. ranti_pseq_fn_sat_fut mval s0 pseq ta') (active sats)"
  let ?mP = "map (\<lambda>sv. ranti_pseq_fn_seq_fut sv pseq ta') (parked sats)"
  define pseq_i' where "pseq_i' = absent_list proj v ooov\<alpha> ta'"
  have inv_i': "set pseq_i' = {k. (proj v, k) \<in> ?A'}"
    unfolding pseq_i'_def by (rule set_absent_list)
  have dist_i': "distinct pseq_i'" unfolding pseq_i'_def by (rule distinct_absent_list)
  have nc: "rneg_comp_res_fut mval sats obs I pseq ta'
          = update_sats_time Temporal.Future (Sats ?mA ?mP) obs I"
    by (rule rneg_comp_res_fut_eq)
  have wf'_i: "wf_Sats_fut_live m proj I obs ?A' ooov\<beta> v
                 (fst (update_sats_time Temporal.Future (Sats ?mA ?mP) obs I))"
    using wf_Sats_fut_live_rneg_comp_res_extend[OF wfobs wf amax inv sub mlew inv_i' dist_i']
          nc by simp
  have go1: "\<And>x. lowest_out (ranti_pseq_fn_sat_fut mval x pseq ta') = lowest_out x"
    using ranti_pseq_fn_sat_fut_geom by blast
  have go2: "\<And>x. highest_out (ranti_pseq_fn_sat_fut mval x pseq ta') = highest_out x"
    using ranti_pseq_fn_sat_fut_geom by blast
  have RAaout: "(\<Union>s\<in>set ?mA. {lowest_out s..highest_out s})
              = (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
    by (auto simp: go1 go2)
  obtain prk unp out where sp: "split_on_opt_time_passive Temporal.Future ?mP [] [] [] obs I
                              = (prk, unp, out)"
    by (cases "split_on_opt_time_passive Temporal.Future ?mP [] [] [] obs I") auto
  obtain kept upd out' where sa: "split_on_opt_time_active Temporal.Future ?mA [] [] [] obs I
                                = (kept, upd, out')"
    by (cases "split_on_opt_time_active Temporal.Future ?mA [] [] [] obs I") auto
  obtain nact out'' where au: "apply_updates_list Temporal.Future kept (unp @ upd) []
                             = (nact, out'')"
    by (cases "apply_updates_list Temporal.Future kept (unp @ upd) []") auto
  have snd_eq: "snd (update_sats_time Temporal.Future (Sats ?mA ?mP) obs I)
      = filter (\<lambda>m. m \<notin> set (concat (map (\<lambda>s. [lowest_out s ..< highest_out s + 1]) ?mA)))
          (List.remdups (out @ out' @ out''))"
    using sp sa au by (simp add: update_sats_time_def Let_def)
  have nact_eq: "active (fst (update_sats_time Temporal.Future (Sats ?mA ?mP) obs I)) = nact"
    using sp sa au by (simp add: update_sats_time_def Let_def)
  have kc: "\<forall>a\<in>set kept. wf_Sat_fut proj I obs ?A' ooov\<beta> v a"
   and kc2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) kept"
   and kc4: "\<not> overlap kept Temporal.Future"
   and kc6: "\<forall>a\<in>set kept. sat_endpoints_ok_fut I obs a"
    using update_time_sats_kept_wf_fut_extend[OF wfobs wf amax inv sub mlew] sa by auto
  have uwf: "\<forall>x\<in>set (unp @ upd). wf_Sat_fut proj I obs ?A' ooov\<beta> v x
               \<and> sat_endpoints_ok_fut I obs x"
    using update_time_sats_updates_wf_fut_extend[OF wfobs wf amax inv sub mlew inv_i' dist_i']
          sp sa by simp
  have aul_sub: "(\<Union>s\<in>set nact. {lowest_out s..highest_out s})
      \<subseteq> (\<Union>s\<in>set kept. {lowest_out s..highest_out s})
        \<union> (\<Union>s\<in>set (unp @ upd). {lowest_out s..highest_out s})"
    using apply_updates_list_reach_subset_fut[OF wfobs kc kc2 kc4 kc6 uwf] au by simp
  have kept_sub: "set kept \<subseteq> set ?mA"
    using split_active_old_subset_fut[of ?mA "[]" "[]" "[]" obs I] sa by simp
  have unp_out: "(\<Union>s\<in>set unp. {lowest_out s..highest_out s}) = set out"
  proof -
    have "set (snd (snd (split_on_opt_time_passive Temporal.Future ?mP [] [] [] obs I)))
        = (\<Union>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Future ?mP [] [] [] obs I))).
             {lowest_out s..highest_out s})"
      by (rule split_passive_out_unparked_gen_fut) simp
    thus ?thesis using sp by simp
  qed
  have act_bounds: "\<forall>s\<in>set ?mA. seq s \<le> lowest_out s \<and> lowest_out s \<le> highest_out s
                      \<and> highest_out s \<le> highest_tp s"
  proof
    fix s assume "s \<in> set ?mA"
    then obtain s0 where s0: "s0 \<in> set (active sats)"
      and es: "s = ranti_pseq_fn_sat_fut mval s0 pseq ta'" by auto
    have wfs0: "wf_Sat_fut proj I obs ?A ooov\<beta> v s0" using s0 wf by (simp add: wf_Sats_fut_live_def)
    have pre0: "wf_Sat_pre Temporal.Future proj I obs ?A ooov\<beta> v s0"
      using wfs0 by (rule wf_Sat_fut_imp_pre)
    have b0: "seq s0 \<le> lowest_out s0 \<and> lowest_out s0 \<le> highest_out s0
                \<and> highest_out s0 \<le> highest_tp s0"
      using pre0 by (auto simp: wf_Sat_pre_Future_unfold)
    have nsle: "seq s \<le> seq s0" unfolding es
      by (rule ranti_pseq_fn_sat_fut_seq_le[where proj = proj and v = v, OF wfs0 inv sub])
    have ls: "lowest_out s = lowest_out s0" "highest_out s = highest_out s0"
             "highest_tp s = highest_tp s0"
      unfolding es by (simp_all add: ranti_pseq_fn_sat_fut_geom)
    show "seq s \<le> lowest_out s \<and> lowest_out s \<le> highest_out s \<and> highest_out s \<le> highest_tp s"
      unfolding ls using b0 nsle by (intro conjI; linarith)
  qed
  have upd_sub: "(\<Union>s\<in>set upd. {lowest_out s..highest_out s})
      \<subseteq> (\<Union>s\<in>set ?mA. {lowest_out s..highest_out s}) \<union> set out'"
  proof -
    have "(\<Union>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Future ?mA [] [] [] obs I))).
             {lowest_out s..highest_out s})
        \<subseteq> (\<Union>s\<in>set ([] :: Sat list). {lowest_out s..highest_out s})
          \<union> (\<Union>s\<in>set ?mA. {lowest_out s..highest_out s})
          \<union> set (snd (snd (split_on_opt_time_active Temporal.Future ?mA [] [] [] obs I)))"
      by (rule split_active_upd_reach_fut[OF act_bounds])
    thus ?thesis using sa by simp
  qed
  have claimA: "(\<Union>s\<in>set nact. {lowest_out s..highest_out s})
      \<subseteq> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s}) \<union> set (out @ out' @ out'')"
  proof -
    have kS: "(\<Union>s\<in>set kept. {lowest_out s..highest_out s})
            \<subseteq> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
      using kept_sub RAaout by auto
    have uS: "(\<Union>s\<in>set (unp @ upd). {lowest_out s..highest_out s})
            \<subseteq> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})
              \<union> set (out @ out' @ out'')"
      using unp_out upd_sub RAaout by auto
    show ?thesis using aul_sub kS uS by blast
  qed
  have result_eq: "set (snd (rneg_comp_res_fut mval sats obs I pseq ta'))
                 = set (snd (update_sats_time Temporal.Future (Sats ?mA ?mP) obs I))"
    using nc by simp
  show ?thesis unfolding result_eq
  proof (rule equalityI)
    show "set (snd (update_sats_time Temporal.Future (Sats ?mA ?mP) obs I))
        \<subseteq> {mm. \<exists>j. (v, mm, j) \<in> SEQ_fut proj ?A' ooov\<beta> \<and> tp_qualifies I obs mm j}
          - {mm. \<exists>j. (v, mm, j) \<in> SEQ_fut proj ?A ooov\<beta> \<and> tp_qualifies I obs mm j}"
    proof
      fix mm assume mm: "mm \<in> set (snd (update_sats_time Temporal.Future (Sats ?mA ?mP) obs I))"
      have mm_notoldregion: "mm \<notin> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
      proof -
        have "mm \<notin> set (concat (map (\<lambda>s. [lowest_out s ..< highest_out s + 1]) ?mA))"
          using mm unfolding snd_eq by auto
        hence "mm \<notin> (\<Union>s\<in>set ?mA. {lowest_out s..highest_out s})" by fastforce
        thus ?thesis using RAaout by blast
      qed
      have "mm \<in> (\<Union>s\<in>set (active (fst (update_sats_time Temporal.Future (Sats ?mA ?mP) obs I))).
                     {lowest_out s..highest_out s})"
        using mm update_sats_time_out_sound_fut[of "Sats ?mA ?mP" obs I] by blast
      then obtain s
        where s: "s \<in> set (active (fst (update_sats_time Temporal.Future (Sats ?mA ?mP) obs I)))"
          and mms: "mm \<in> {lowest_out s..highest_out s}" by blast
      have mm_newfull: "\<exists>j. (v, mm, j) \<in> SEQ_fut proj ?A' ooov\<beta> \<and> tp_qualifies I obs mm j"
        using active_out_imp_seq_gc_fut[OF wf'_i s] mms by auto
      have mm_notoldfull: "\<not> (\<exists>j. (v, mm, j) \<in> SEQ_fut proj ?A ooov\<beta>
                                   \<and> tp_qualifies I obs mm j)"
      proof
        assume "\<exists>j. (v, mm, j) \<in> SEQ_fut proj ?A ooov\<beta> \<and> tp_qualifies I obs mm j"
        then obtain j where jseq: "(v, mm, j) \<in> SEQ_fut proj ?A ooov\<beta>"
          and jqual: "tp_qualifies I obs mm j" by blast
        have jmm: "mm \<le> j" using jseq by (simp add: SEQ_fut_def)
        have jbeta: "(v, j) \<in> ooov\<beta>" using jseq by (simp add: SEQ_fut_def)
        show False
        proof (cases "m \<le> j")
          case True
          have jseqB: "(v, mm, j) \<in> SEQ_fut proj ?A {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j}"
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
          have "mm \<in> (\<Union>s\<in>set kept. {lowest_out s..highest_out s})
                   \<union> (\<Union>s\<in>set (unp @ upd). {lowest_out s..highest_out s})"
            using mm_nact aul_sub by blast
          hence "mm \<in> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
          proof
            assume "mm \<in> (\<Union>s\<in>set kept. {lowest_out s..highest_out s})"
            then obtain sk where sk: "sk \<in> set kept"
              and mmk: "mm \<in> {lowest_out sk..highest_out sk}" by blast
            have "mm \<in> (\<Union>s\<in>set ?mA. {lowest_out s..highest_out s})" using sk kept_sub mmk by blast
            thus ?thesis using RAaout by blast
          next
            assume "mm \<in> (\<Union>s\<in>set (unp @ upd). {lowest_out s..highest_out s})"
            then obtain s0 where s0: "s0 \<in> set (unp @ upd)"
              and mms0: "mm \<in> {lowest_out s0..highest_out s0}" by blast
            have wfs0: "wf_Sat_fut proj I obs ?A' ooov\<beta> v s0" using s0 uwf by simp
            have reg0: "{lowest_out s0..highest_out s0} =
                {q. \<exists>j'. (v, q, j') \<in> SEQ_fut proj ?A' ooov\<beta> \<and> lowest_tp s0 \<le> j'
                          \<and> j' \<le> highest_tp s0 \<and> tp_qualifies I obs q j'}"
              using wfs0 by (simp add: wf_Sat_fut_def)
            from mms0 reg0 obtain j0 where j0seq: "(v, mm, j0) \<in> SEQ_fut proj ?A' ooov\<beta>"
              and j0lo: "lowest_tp s0 \<le> j0" and j0hi: "j0 \<le> highest_tp s0"
              and j0q: "tp_qualifies I obs mm j0" by auto
            have j0mm: "mm \<le> j0" and j0run: "\<forall>k\<in>{mm..<j0}. (proj v, k) \<in> ?A'"
              and j0beta: "(v, j0) \<in> ooov\<beta>" using j0seq by (auto simp: SEQ_fut_def)
            show ?thesis
            proof (cases "\<exists>k\<in>{mm..<j0}. k \<notin> set_of ta")
              case True
              then obtain k where kmj: "k \<in> {mm..<j0}" and kf: "k \<notin> set_of ta" by blast
              have hk: "hull_of ta \<le> k" using kf by (simp add: not_covered_ge_hull covered_def)
              have w0j0: "hull_of ta \<le> j0" using kmj hk by auto
              have "wm_until_op I obs (hull_of ta) \<le> mm"
                by (rule UNTIL_delta_wm_core[OF wfobs j0mm w0j0 j0q])
              hence "m < mm" using wmA[OF mpos] by linarith
              thus ?thesis using mmm by linarith
            next
              case False
              hence allk: "\<forall>k\<in>{mm..<j0}. k \<in> set_of ta" by auto
              have j0seqW: "(v, mm, j0) \<in> SEQ_fut proj ?A ooov\<beta>"
                using j0seq allk by (auto simp: SEQ_fut_def)
              show ?thesis
              proof (cases "s0 \<in> set upd")
                case True
                have "s0 \<in> set (fst (split_on_opt_time_active Temporal.Future ?mA [] [] [] obs I))
                          \<union> set (fst (snd (split_on_opt_time_active Temporal.Future ?mA
                                                [] [] [] obs I)))"
                  using True sa by simp
                hence "s0 \<in> (\<lambda>e. if new_output_fut e (qual_band_fut I obs (lowest_tp e)
                                        (Ranges.Range (seq e) (highest_tp e)))
                                    \<or> new_output_fut e (qual_band_fut I obs (highest_tp e)
                                        (Ranges.Range (seq e) (highest_tp e)))
                                then fst (update_sat Temporal.Future e
                                        (qual_band_fut I obs (lowest_tp e)
                                          (Ranges.Range (seq e) (highest_tp e)))
                                        (qual_band_fut I obs (highest_tp e)
                                          (Ranges.Range (seq e) (highest_tp e))))
                                else e) ` set ?mA"
                  using split_active_set_fut[of ?mA "[]" "[]" "[]" obs I] by auto
                then obtain a where aM: "a \<in> set ?mA"
                  and seqa: "s0 = (if new_output_fut a (qual_band_fut I obs (lowest_tp a)
                                         (Ranges.Range (seq a) (highest_tp a)))
                                     \<or> new_output_fut a (qual_band_fut I obs (highest_tp a)
                                         (Ranges.Range (seq a) (highest_tp a)))
                                   then fst (update_sat Temporal.Future a
                                         (qual_band_fut I obs (lowest_tp a)
                                           (Ranges.Range (seq a) (highest_tp a)))
                                         (qual_band_fut I obs (highest_tp a)
                                           (Ranges.Range (seq a) (highest_tp a)))) else a)"
                  by blast
                from aM obtain a0 where a0: "a0 \<in> set (active sats)"
                  and ea: "a = ranti_pseq_fn_sat_fut mval a0 pseq ta'" by auto
                have alo: "lowest_tp s0 = lowest_tp a0" and ahi: "highest_tp s0 = highest_tp a0"
                  using seqa ea
                  by (auto simp: update_sat_geom ranti_pseq_fn_sat_fut_geom split: if_splits)
                have wfa0: "wf_Sat_fut proj I obs ?A ooov\<beta> v a0"
                  using a0 wf by (simp add: wf_Sats_fut_live_def)
                have rega0: "{lowest_out a0..highest_out a0} =
                    {q. \<exists>j'. (v, q, j') \<in> SEQ_fut proj ?A ooov\<beta> \<and> lowest_tp a0 \<le> j'
                              \<and> j' \<le> highest_tp a0 \<and> tp_qualifies I obs q j'}"
                  using wfa0 by (simp add: wf_Sat_fut_def)
                have "mm \<in> {lowest_out a0..highest_out a0}"
                  using j0seqW j0lo j0hi j0q rega0 alo ahi by auto
                thus ?thesis using a0 by blast
              next
                case False
                hence s0unp: "s0 \<in> set unp" using s0 by simp
                have s0fs: "s0 \<in> set (fst (snd (split_on_opt_time_passive Temporal.Future ?mP
                                                  [] [] [] obs I)))"
                  using s0unp by (simp add: sp)
                obtain source ov where source: "source \<in> set ?mP"
                  and cs: "compute_sat Temporal.Future (beta_tp source) I obs
                             [sequence source ..< Suc (beta_tp source)] = (Inr s0, ov)"
                  using s0fs split_passive_new_set_fut[of ?mP "[]" "[]" "[]" obs I] by auto
                from source obtain source0 where source0: "source0 \<in> set (parked sats)"
                  and eso: "source = ranti_pseq_fn_seq_fut source0 pseq ta'" by auto
                have htp: "highest_tp s0 = beta_tp source" and ltp: "lowest_tp s0 = beta_tp source"
                  using compute_sat_Inr_shape_fut[OF cs] by simp_all
                have bts: "beta_tp source = beta_tp source0"
                  using eso by (simp add: ranti_pseq_fn_seq_fut_geom)
                have j0eq: "j0 = beta_tp source0" using j0lo j0hi ltp htp bts by simp
                have mj0: "m \<le> j0" using source0 j0eq wf by (simp add: wf_Sats_fut_live_def)
                have jseqB0: "(v, mm, j0) \<in> SEQ_fut proj ?A {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j}"
                  using j0seqW j0beta mj0 by (auto simp: SEQ_fut_def)
                show ?thesis using seq_imp_active_out_gc_fut[OF wf jseqB0 j0q] by auto
              qed
            qed
          qed
          with mm_notoldregion show False by blast
        qed
      qed
      show "mm \<in> {mm. \<exists>j. (v, mm, j) \<in> SEQ_fut proj ?A' ooov\<beta> \<and> tp_qualifies I obs mm j}
                - {mm. \<exists>j. (v, mm, j) \<in> SEQ_fut proj ?A ooov\<beta> \<and> tp_qualifies I obs mm j}"
        using mm_newfull mm_notoldfull by blast
    qed
  next
    show "{mm. \<exists>j. (v, mm, j) \<in> SEQ_fut proj ?A' ooov\<beta> \<and> tp_qualifies I obs mm j}
          - {mm. \<exists>j. (v, mm, j) \<in> SEQ_fut proj ?A ooov\<beta> \<and> tp_qualifies I obs mm j}
        \<subseteq> set (snd (update_sats_time Temporal.Future (Sats ?mA ?mP) obs I))"
    proof
      fix mm assume "mm \<in> {mm. \<exists>j. (v, mm, j) \<in> SEQ_fut proj ?A' ooov\<beta>
                                    \<and> tp_qualifies I obs mm j}
                      - {mm. \<exists>j. (v, mm, j) \<in> SEQ_fut proj ?A ooov\<beta>
                                    \<and> tp_qualifies I obs mm j}"
      hence mmnew: "\<exists>j. (v, mm, j) \<in> SEQ_fut proj ?A' ooov\<beta> \<and> tp_qualifies I obs mm j"
        and mmnotold: "\<not> (\<exists>j. (v, mm, j) \<in> SEQ_fut proj ?A ooov\<beta>
                                \<and> tp_qualifies I obs mm j)" by auto
      from mmnew obtain j where jseq: "(v, mm, j) \<in> SEQ_fut proj ?A' ooov\<beta>"
        and jqual: "tp_qualifies I obs mm j" by blast
      have jmm: "mm \<le> j" and jbeta: "(v, j) \<in> ooov\<beta>"
        and jrun: "\<forall>k\<in>{mm..<j}. (proj v, k) \<in> ?A'" using jseq by (auto simp: SEQ_fut_def)
      have exk: "\<exists>k\<in>{mm..<j}. k \<notin> set_of ta"
      proof (rule ccontr)
        assume "\<not> (\<exists>k\<in>{mm..<j}. k \<notin> set_of ta)"
        hence "\<forall>k\<in>{mm..<j}. k \<in> set_of ta" by auto
        hence "(v, mm, j) \<in> SEQ_fut proj ?A ooov\<beta>" using jseq by (auto simp: SEQ_fut_def)
        thus False using jqual mmnotold by blast
      qed
      have mgej: "m \<le> j"
      proof -
        from exk obtain k where kmj: "k \<in> {mm..<j}" and kf: "k \<notin> set_of ta" by blast
        have "hull_of ta \<le> k" using kf by (simp add: not_covered_ge_hull covered_def)
        hence "hull_of ta < j" using kmj by auto
        thus ?thesis using mle by linarith
      qed
      have jseqB: "(v, mm, j) \<in> SEQ_fut proj ?A' {(b, j). (b, j) \<in> ooov\<beta> \<and> m \<le> j}"
        using jseq jbeta mgej by (auto simp: SEQ_fut_def)
      have mm_newregion: "mm \<in> (\<Union>s\<in>set nact. {lowest_out s..highest_out s})"
        using seq_imp_active_out_gc_fut[OF wf'_i jseqB jqual] nact_eq by auto
      have mm_notoldregion: "mm \<notin> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
      proof
        assume "mm \<in> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
        then obtain s where s: "s \<in> set (active sats)"
          and mms: "mm \<in> {lowest_out s..highest_out s}" by blast
        have "\<exists>j. (v, mm, j) \<in> SEQ_fut proj ?A ooov\<beta> \<and> tp_qualifies I obs mm j"
          using active_out_imp_seq_gc_fut[OF wf s] mms by auto
        with mmnotold show False by blast
      qed
      have "mm \<in> set (out @ out' @ out'')" using mm_newregion claimA mm_notoldregion by blast
      moreover have "mm \<notin> set (concat (map (\<lambda>s. [lowest_out s ..< highest_out s + 1]) ?mA))"
        using mm_notoldregion RAaout by fastforce
      ultimately show "mm \<in> set (snd (update_sats_time Temporal.Future (Sats ?mA ?mP) obs I))"
        using snd_eq by auto
    qed
  qed
qed

text \<open>And the same at the operator's collected break list, by the extracted congruence.\<close>

lemma rneg_comp_res_fut_out_extend_gc:
  assumes wfobs:    "wf_obs_seq obs"
      and wf:       "wf_Sats_fut_live m proj I obs (absent (set_of ta) ooov\<alpha>) ooov\<beta> v sats"
      and amax:     "active_seq_maximal_fut proj (absent (set_of ta) ooov\<alpha>) v sats"
      and invreach: "set pseq = {k. (proj v, k) \<in> ooov\<alpha>
                       \<and> (m \<le> k \<or> \<not> (\<exists>j. (proj v, j) \<in> ooov\<alpha> \<and> k < j \<and> j < m))}"
      and mlo:      "m \<le> mval"
      and mhi:      "mval \<le> hull_of ta"
      and sub:      "set_of ta \<subseteq> set_of ta'"
      and mle:      "m \<le> hull_of ta"
      and wmA:      "0 < m \<Longrightarrow> m < wm_until_op I obs (hull_of ta)"
  shows "set (snd (rneg_comp_res_fut mval sats obs I pseq ta'))
       = {mm. \<exists>j. (v, mm, j) \<in> SEQ_fut proj (absent (set_of ta') ooov\<alpha>) ooov\<beta>
                  \<and> tp_qualifies I obs mm j}
         - {mm. \<exists>j. (v, mm, j) \<in> SEQ_fut proj (absent (set_of ta) ooov\<alpha>) ooov\<beta>
                    \<and> tp_qualifies I obs mm j}"
proof -
  have finA: "finite {k. (proj v, k) \<in> ooov\<alpha>}" by (rule finite_key_of_reach[OF invreach])
  define pseqF where "pseqF = sorted_list_of_set {k. (proj v, k) \<in> ooov\<alpha>}"
  have setF: "set pseqF = {k. (proj v, k) \<in> ooov\<alpha>}" unfolding pseqF_def using finA by simp
  have eq: "rneg_comp_res_fut mval sats obs I pseq ta'
          = rneg_comp_res_fut mval sats obs I pseqF ta'"
    by (rule rneg_comp_res_fut_gc_cong[OF wf invreach setF mlo])
  show ?thesis unfolding eq
    by (rule rneg_comp_res_fut_out_extend[OF wfobs wf amax setF sub mhi mle wmA])
qed

text \<open>The mapping wrapper.  Same skeleton as the timestamp delta above; only the moving argument
  changes -- there \<open>obs\<close> moved and the completed set stood still, here the completed set moves
  and \<open>obs\<close> stands still -- so the step that finds a stored cell for a new output is the
  \<open>exk\<close> one from the per-key proof, lifted: a genuinely new output has an unsettled point in its
  run, and an unsettled point is at or above the hull, which is at or above the floor.\<close>

lemma rneg_compute_results_fut_out_adv_gc:
  assumes wf:     "rwf_negi_gc Temporal.Future m dn ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs
                     back_index sats_seqs"
      and seqmax: "\<forall>\<alpha>_key inner pseq \<beta>_key sats.
                     sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow>
                     active_seq_maximal_fut proj (absent (set_of (dn (1 :: 2))) ooov\<alpha>) \<beta>_key sats"
      and mlo:    "m \<le> mval"
      and mhi:    "mval \<le> hull_of (dn (1 :: 2))"
      and sub:    "set_of (dn (1 :: 2)) \<subseteq> set_of (dn' (1 :: 2))"
      and mle:    "m \<le> hull_of (dn (1 :: 2))"
      and wmA:    "0 < m \<Longrightarrow> m < wm_until_op I obs (hull_of (dn (1 :: 2)))"
  shows "set (List.maps (\<lambda>(w, is). map (\<lambda>mm. oVal mm w) is)
                (snd (rneg_compute_results_fut mval obs I (dn' (1 :: 2)) back_index sats_seqs)))
       = (\<lambda>(w, mm). oVal mm w) `
           (RNEGUNTIL I obs attrs (set_of (dn' (1 :: 2))) ooov\<alpha> ooov\<beta>
            - RNEGUNTIL I obs attrs (set_of (dn (1 :: 2))) ooov\<alpha> ooov\<beta>)"
proof -
  let ?A = "absent (set_of (dn (1 :: 2))) ooov\<alpha>"
  let ?A' = "absent (set_of (dn' (1 :: 2))) ooov\<alpha>"
  let ?t = "dn' (1 :: 2)"
  let ?R = "\<lambda>\<alpha>_key. {i. (\<alpha>_key, i) \<in> ooov\<alpha>
                       \<and> (m \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov\<alpha> \<and> i < j \<and> j < m))}"
  from wf[unfolded rwf_negi_gc_Future_unfold]
  have S3: "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)" and Sobs: "wf_obs_seq obs"
   and S5: "attrs (1 :: 2) = fv_tra \<alpha>" and S6: "attrs (2 :: 2) = fv_tra \<beta>" by blast+
  from wf[unfolded rwf_negi_gc_Future_unfold] have SATS: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
          wf_Sats_fut_live m proj I obs ?A ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
        \<and> (set pseq = ?R \<alpha>_key)
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> ?R \<alpha>_key = {}" by meson
  from wf[unfolded rwf_negi_gc_Future_unfold] have LIVEB: "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> m \<le> j
       \<longrightarrow> (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats)"
    by meson
  have pj: "perm_tuple (attrs 2) (attrs 1) = proj" using S3 S5 S6 by simp
  have ns: "\<And>w mm D. ((w, mm) \<in> RNEGUNTIL I obs attrs D ooov\<alpha> ooov\<beta>)
        = (\<exists>j. (w, mm, j) \<in> SEQ_fut proj (absent D ooov\<alpha>) ooov\<beta>
               \<and> tp_qualifies I obs mm j)"
    by (auto simp: RNEGUNTIL_def SEQ_fut_def pj)
  define D where "D = (\<lambda>w. {mm. \<exists>j. (w, mm, j) \<in> SEQ_fut proj ?A' ooov\<beta>
                                    \<and> tp_qualifies I obs mm j}
                          - {mm. \<exists>j. (w, mm, j) \<in> SEQ_fut proj ?A ooov\<beta>
                                    \<and> tp_qualifies I obs mm j})"
  have Dchar: "\<And>w mm. (mm \<in> D w)
        = ((w, mm) \<in> RNEGUNTIL I obs attrs (set_of ?t) ooov\<alpha> ooov\<beta>
                     - RNEGUNTIL I obs attrs (set_of (dn (1 :: 2))) ooov\<alpha> ooov\<beta>)"
    unfolding D_def using ns by auto
  have covb: "\<And>w mm. (w, mm) \<in> RNEGUNTIL I obs attrs (set_of ?t) ooov\<alpha> ooov\<beta>
                                 - RNEGUNTIL I obs attrs (set_of (dn (1 :: 2))) ooov\<alpha> ooov\<beta>
                     \<Longrightarrow> w \<in> fst ` ooov\<beta>"
  proof -
    fix w mm assume "(w, mm) \<in> RNEGUNTIL I obs attrs (set_of ?t) ooov\<alpha> ooov\<beta>
                                - RNEGUNTIL I obs attrs (set_of (dn (1 :: 2))) ooov\<alpha> ooov\<beta>"
    hence "(w, mm) \<in> RNEGUNTIL I obs attrs (set_of ?t) ooov\<alpha> ooov\<beta>" by auto
    then obtain j where "(w, mm, j) \<in> SEQ_fut proj ?A' ooov\<beta>" using ns by blast
    thus "w \<in> fst ` ooov\<beta>" by (force simp: SEQ_fut_def image_iff)
  qed
  have RHS_eq: "(\<lambda>(w, mm). oVal mm w) `
        (RNEGUNTIL I obs attrs (set_of ?t) ooov\<alpha> ooov\<beta>
         - RNEGUNTIL I obs attrs (set_of (dn (1 :: 2))) ooov\<alpha> ooov\<beta>)
      = (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>mm. oVal mm w) ` (D w))"
  proof (rule set_eqI, rule iffI)
    fix x assume "x \<in> (\<lambda>(w, mm). oVal mm w) `
        (RNEGUNTIL I obs attrs (set_of ?t) ooov\<alpha> ooov\<beta>
         - RNEGUNTIL I obs attrs (set_of (dn (1 :: 2))) ooov\<alpha> ooov\<beta>)"
    then obtain w mm where xwm: "x = oVal mm w"
      and d: "(w, mm) \<in> RNEGUNTIL I obs attrs (set_of ?t) ooov\<alpha> ooov\<beta>
                        - RNEGUNTIL I obs attrs (set_of (dn (1 :: 2))) ooov\<alpha> ooov\<beta>" by auto
    have "w \<in> fst ` ooov\<beta>" using d covb by blast
    moreover have "mm \<in> D w" using d by (simp add: Dchar)
    ultimately show "x \<in> (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>mm. oVal mm w) ` (D w))" using xwm by auto
  next
    fix x assume "x \<in> (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>mm. oVal mm w) ` (D w))"
    then obtain w mm where mD: "mm \<in> D w" and xwm: "x = oVal mm w" by blast
    hence "(w, mm) \<in> RNEGUNTIL I obs attrs (set_of ?t) ooov\<alpha> ooov\<beta>
                     - RNEGUNTIL I obs attrs (set_of (dn (1 :: 2))) ooov\<alpha> ooov\<beta>"
      by (simp add: Dchar)
    thus "x \<in> (\<lambda>(w, mm). oVal mm w) `
        (RNEGUNTIL I obs attrs (set_of ?t) ooov\<alpha> ooov\<beta>
         - RNEGUNTIL I obs attrs (set_of (dn (1 :: 2))) ooov\<alpha> ooov\<beta>)" using xwm by auto
  qed
  have nn: "\<And>\<alpha>k. \<alpha>k \<in> set (back_index_all_\<alpha> back_index)
                  \<Longrightarrow> \<exists>inner pseq. sats_seqs \<alpha>k = Some (inner, pseq)"
  proof -
    fix \<alpha>k assume "\<alpha>k \<in> set (back_index_all_\<alpha> back_index)"
    hence "\<alpha>k \<in> fst ` set back_index" by (simp add: set_back_index_all_\<alpha>)
    hence "sats_seqs \<alpha>k \<noteq> None" using SATS[rule_format, of \<alpha>k undefined]
      by (cases "sats_seqs \<alpha>k") auto
    thus "\<exists>inner pseq. sats_seqs \<alpha>k = Some (inner, pseq)" by auto
  qed
  have outp_eq: "snd (rneg_compute_results_fut mval obs I ?t back_index sats_seqs)
      = concat (map (\<lambda>\<alpha>k. case sats_seqs \<alpha>k of None \<Rightarrow> []
                  | Some (inner, pseq) \<Rightarrow>
                      zip (back_index_all_\<beta> \<alpha>k back_index)
                          (map (\<lambda>\<beta>k. snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], [])
                                           | Some sats \<Rightarrow> rneg_comp_res_fut mval sats obs I pseq ?t))
                               (back_index_all_\<beta> \<alpha>k back_index)))
            (back_index_all_\<alpha> back_index))"
    by (rule rneg_compute_results_fut_snd_cong[OF nn])
  have perw: "\<And>\<alpha>k \<beta>k inner pseq sats. sats_seqs \<alpha>k = Some (inner, pseq) \<Longrightarrow> inner \<beta>k = Some sats
        \<Longrightarrow> set (snd (rneg_comp_res_fut mval sats obs I pseq ?t)) = D \<beta>k"
  proof -
    fix \<alpha>k \<beta>k inner pseq sats
    assume sq: "sats_seqs \<alpha>k = Some (inner, pseq)" and bs: "inner \<beta>k = Some sats"
    have vkey: "distinct pseq \<and> (case inner \<beta>k of
        Some sats \<Rightarrow> \<beta>k \<in> fst ` ooov\<beta> \<and> \<alpha>k = proj \<beta>k \<and>
          wf_Sats_fut_live m proj I obs ?A ooov\<beta> \<beta>k sats
      | None \<Rightarrow> True) \<and> \<alpha>k \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>k back_index) = dom inner
        \<and> (set pseq = ?R \<alpha>k)"
      using SATS[rule_format, of \<alpha>k \<beta>k] sq by simp
    have wfs: "wf_Sats_fut_live m proj I obs ?A ooov\<beta> \<beta>k sats"
      using vkey bs by (auto split: option.splits)
    have p\<beta>: "\<alpha>k = proj \<beta>k" using vkey bs by (auto split: option.splits)
    have iv: "set pseq = {k. (proj \<beta>k, k) \<in> ooov\<alpha>
                \<and> (m \<le> k \<or> \<not> (\<exists>j. (proj \<beta>k, j) \<in> ooov\<alpha> \<and> k < j \<and> j < m))}"
      using vkey p\<beta> by auto
    have sm: "active_seq_maximal_fut proj ?A \<beta>k sats" by (rule seqmax[rule_format, OF sq bs])
    show "set (snd (rneg_comp_res_fut mval sats obs I pseq ?t)) = D \<beta>k"
      unfolding D_def
      by (rule rneg_comp_res_fut_out_extend_gc[OF Sobs wfs sm iv mlo mhi sub mle wmA])
  qed
  have lhs_eq: "set (List.maps (\<lambda>(w, is). map (\<lambda>mm. oVal mm w) is)
                       (snd (rneg_compute_results_fut mval obs I ?t back_index sats_seqs)))
      = (\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index). \<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index).
           (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. oVal mm \<beta>k) `
                set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], [])
                          | Some sats \<Rightarrow> rneg_comp_res_fut mval sats obs I pseq ?t))
            | None \<Rightarrow> {}))"
  proof -
    have "set (List.maps (\<lambda>(w, is). map (\<lambda>mm. oVal mm w) is)
                 (snd (rneg_compute_results_fut mval obs I ?t back_index sats_seqs)))
        = (\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index).
             set (List.maps (\<lambda>(w, is). map (\<lambda>mm. oVal mm w) is)
                   (case sats_seqs \<alpha>k of None \<Rightarrow> []
                    | Some (inner, pseq) \<Rightarrow> zip (back_index_all_\<beta> \<alpha>k back_index)
                        (map (\<lambda>\<beta>k. snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], [])
                                         | Some sats \<Rightarrow> rneg_comp_res_fut mval sats obs I pseq ?t))
                             (back_index_all_\<beta> \<alpha>k back_index)))))"
      unfolding outp_eq maps_concat by (simp add: image_image)
    also have "\<dots> = (\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index).
           \<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index).
           (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. oVal mm \<beta>k) `
                set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], [])
                          | Some sats \<Rightarrow> rneg_comp_res_fut mval sats obs I pseq ?t))
            | None \<Rightarrow> {}))"
    proof (rule SUP_cong[OF refl])
      fix \<alpha>k assume "\<alpha>k \<in> set (back_index_all_\<alpha> back_index)"
      show "set (List.maps (\<lambda>(w, is). map (\<lambda>mm. oVal mm w) is)
                  (case sats_seqs \<alpha>k of None \<Rightarrow> []
                   | Some (inner, pseq) \<Rightarrow> zip (back_index_all_\<beta> \<alpha>k back_index)
                       (map (\<lambda>\<beta>k. snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], [])
                                        | Some sats \<Rightarrow> rneg_comp_res_fut mval sats obs I pseq ?t))
                            (back_index_all_\<beta> \<alpha>k back_index))))
          = (\<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index).
               (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. oVal mm \<beta>k) `
                    set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], [])
                              | Some sats \<Rightarrow> rneg_comp_res_fut mval sats obs I pseq ?t))
                | None \<Rightarrow> {}))"
      proof (cases "sats_seqs \<alpha>k")
        case None thus ?thesis by simp
      next
        case (Some ip)
        obtain inner pseq where ip: "ip = (inner, pseq)" by fastforce
        have "set (List.maps (\<lambda>(w, is). map (\<lambda>mm. oVal mm w) is)
                    (zip (back_index_all_\<beta> \<alpha>k back_index)
                      (map (\<lambda>\<beta>k. snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], [])
                                       | Some sats \<Rightarrow> rneg_comp_res_fut mval sats obs I pseq ?t))
                           (back_index_all_\<beta> \<alpha>k back_index))))
            = (\<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index). (\<lambda>mm. oVal mm \<beta>k) `
                 set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], [])
                           | Some sats \<Rightarrow> rneg_comp_res_fut mval sats obs I pseq ?t)))"
          by (rule set_maps_zip_map[where g = \<open>\<lambda>w mm. oVal mm w\<close>
                and h = \<open>\<lambda>\<beta>k. snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], [])
                                    | Some sats \<Rightarrow> rneg_comp_res_fut mval sats obs I pseq ?t)\<close>])
        thus ?thesis unfolding Some ip by simp
      qed
    qed
    finally show ?thesis .
  qed
  have lhsD: "(\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index).
           \<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index).
           (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. oVal mm \<beta>k) `
                set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], [])
                          | Some sats \<Rightarrow> rneg_comp_res_fut mval sats obs I pseq ?t))
            | None \<Rightarrow> {}))
      = (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>mm. oVal mm w) ` (D w))"
  proof (rule set_eqI, rule iffI)
    fix x assume "x \<in> (\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index).
           \<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index).
           (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. oVal mm \<beta>k) `
                set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], [])
                          | Some sats \<Rightarrow> rneg_comp_res_fut mval sats obs I pseq ?t))
            | None \<Rightarrow> {}))"
    then obtain \<alpha>k \<beta>k where ak: "\<alpha>k \<in> set (back_index_all_\<alpha> back_index)"
      and bk: "\<beta>k \<in> set (back_index_all_\<beta> \<alpha>k back_index)"
      and xin: "x \<in> (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. oVal mm \<beta>k) `
                set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], [])
                          | Some sats \<Rightarrow> rneg_comp_res_fut mval sats obs I pseq ?t))
            | None \<Rightarrow> {})" by blast
    then obtain inner pseq where sq: "sats_seqs \<alpha>k = Some (inner, pseq)"
      by (cases "sats_seqs \<alpha>k") auto
    show "x \<in> (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>mm. oVal mm w) ` (D w))"
    proof (cases "inner \<beta>k")
      case None thus ?thesis using xin sq by simp
    next
      case (Some sats)
      have "\<beta>k \<in> fst ` ooov\<beta>" using SATS[rule_format, of \<alpha>k \<beta>k] sq Some
        by (auto split: option.splits)
      moreover have "x \<in> (\<lambda>mm. oVal mm \<beta>k) ` (D \<beta>k)" using xin sq Some perw[OF sq Some] by simp
      ultimately show ?thesis by auto
    qed
  next
    fix x assume "x \<in> (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>mm. oVal mm w) ` (D w))"
    then obtain w m0 where w: "w \<in> fst ` ooov\<beta>" and m0D: "m0 \<in> D w" and xwm: "x = oVal m0 w"
      by blast
    have m0new: "\<exists>j. (w, m0, j) \<in> SEQ_fut proj ?A' ooov\<beta> \<and> tp_qualifies I obs m0 j"
      and m0notold: "\<not> (\<exists>j. (w, m0, j) \<in> SEQ_fut proj ?A ooov\<beta> \<and> tp_qualifies I obs m0 j)"
      using m0D unfolding D_def by auto
    from m0new obtain j where jseq: "(w, m0, j) \<in> SEQ_fut proj ?A' ooov\<beta>"
      and jqual: "tp_qualifies I obs m0 j" by blast
    have exk: "\<exists>k\<in>{m0..<j}. k \<notin> set_of (dn (1 :: 2))"
    proof (rule ccontr)
      assume "\<not> (\<exists>k\<in>{m0..<j}. k \<notin> set_of (dn (1 :: 2)))"
      hence "\<forall>k\<in>{m0..<j}. k \<in> set_of (dn (1 :: 2))" by auto
      hence "(w, m0, j) \<in> SEQ_fut proj ?A ooov\<beta>" using jseq by (auto simp: SEQ_fut_def)
      thus False using jqual m0notold by blast
    qed
    have mj: "m \<le> j"
    proof -
      from exk obtain k where kmj: "k \<in> {m0..<j}" and kf: "k \<notin> set_of (dn (1 :: 2))" by blast
      have "hull_of (dn (1 :: 2)) \<le> k" using kf by (simp add: not_covered_ge_hull covered_def)
      hence "hull_of (dn (1 :: 2)) < j" using kmj by auto
      thus ?thesis using mle by linarith
    qed
    have jbeta: "(w, j) \<in> ooov\<beta>" using jseq by (simp add: SEQ_fut_def)
    then obtain inner pseq sats where sq: "sats_seqs (proj w) = Some (inner, pseq)"
      and bs: "inner w = Some sats" using LIVEB mj by blast
    have wbk: "w \<in> set (back_index_all_\<beta> (proj w) back_index)"
    proof -
      have "set (back_index_all_\<beta> (proj w) back_index) = dom inner"
        using SATS[rule_format, of "proj w" w] sq by simp
      thus ?thesis using bs by (auto simp: dom_def)
    qed
    have akbi: "proj w \<in> set (back_index_all_\<alpha> back_index)"
    proof -
      have "proj w \<in> fst ` set back_index" using SATS[rule_format, of "proj w" w] sq by simp
      thus ?thesis by (simp add: set_back_index_all_\<alpha>)
    qed
    have xup: "x \<in> (\<lambda>mm. oVal mm w) ` set (snd (rneg_comp_res_fut mval sats obs I pseq ?t))"
      using m0D perw[OF sq bs] xwm by simp
    have xcase: "x \<in> (case sats_seqs (proj w) of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. oVal mm w) `
          set (snd (case inner w of None \<Rightarrow> (Sats [] [], [])
                    | Some sats \<Rightarrow> rneg_comp_res_fut mval sats obs I pseq ?t)) | None \<Rightarrow> {})"
      using xup sq bs by simp
    show "x \<in> (\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index).
           \<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index).
           (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>mm. oVal mm \<beta>k) `
                set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], [])
                          | Some sats \<Rightarrow> rneg_comp_res_fut mval sats obs I pseq ?t))
            | None \<Rightarrow> {}))"
      using akbi wbk xcase by blast
  qed
  show ?thesis unfolding lhs_eq lhsD by (rule RHS_eq[symmetric])
qed


section \<open>GC preservation, Future mode: the class-(4) transcription\<close>

text \<open>The Future twin of \<open>clean_up_temporal_preserves_rwf_negi_gc\<close>, and it is the same
  kind of item: \<open>clean_up_temporal_preserves_wf_negi_gc_fut\<close>  (prefix development) has an
  absence set that never moves and every \<open>clean_up_*_fut\<close> lemma it calls is polymorphic in it,
  yet it cannot be cited, because it is stated OVER THE INVARIANT and \<^const>\<open>rwf_negi_gc\<close> is
  not reachable from \<^const>\<open>wf_negi_gc\<close> at a gapped completed set.  So this is a
  transcription with zero redirects: the absence set is renamed, the two \<open>f\<close> conjuncts are
  dropped, and nothing else changes.

  The Future collection is \<^const>\<open>clean_up_pseq_fut\<close>, which reads neither \<open>obs\<close> nor
  \<open>I\<close> -- it is the reach-aware rule, purely arithmetic -- so the Past's
  \<open>clean_up_pseq_preserves_live\<close> becomes \<open>clean_up_pseq_fut_preserves_reach\<close> and the
  \<open>live_tp\<close> monotonicity steps disappear with it.\<close>

lemma clean_up_temporal_fut_preserves_wf_negi_gc:
  assumes wf: "rwf_negi_gc Temporal.Future m dn ooov_\<alpha> ooov_\<beta> \<alpha> \<beta> proj I obs attrs
                 back_index sats_seqs"
      and cu: "(back_index', sats_seqs') = clean_up_temporal_fut_reach m' I obs back_index sats_seqs"
      and le: "m \<le> m'"
  shows "rwf_negi_gc Temporal.Future m' dn ooov_\<alpha> ooov_\<beta> \<alpha> \<beta> proj I obs attrs
           back_index' sats_seqs'"
proof -
  let ?A = "absent (set_of (dn (1 :: 2))) ooov_\<alpha>"
  let ?R = "\<lambda>mm \<alpha>_key. {i. (\<alpha>_key, i) \<in> ooov_\<alpha>
                        \<and> (mm \<le> i \<or> \<not> (\<exists>j. (\<alpha>_key, j) \<in> ooov_\<alpha> \<and> i < j \<and> j < mm))}"
  note wfd = wf[unfolded rwf_negi_gc_Future_unfold]
  have wfobs: "wf_obs_seq obs" using wfd by blast
  from wfd have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov_\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
          wf_Sats_fut_live m proj I obs ?A ooov_\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
        \<and> (set pseq = ?R m \<alpha>_key)
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> ?R m \<alpha>_key = {}"
    by meson
  have cu': "clean_up_temporal_fut_reach m' I obs back_index sats_seqs
           = (back_index', sats_seqs')" using cu by simp
  have bdom: "fst ` set back_index' = dom sats_seqs'"
    by (rule clean_up_temporal_back_index_dom_fut[OF cu'])
  have dba: "distinct (back_index_all_\<alpha> back_index')"
  proof -
    let ?per\<alpha> = "\<lambda>\<alpha>. case sats_seqs \<alpha> of None \<Rightarrow> None | Some (inn, ps) \<Rightarrow>
        (let psC = clean_up_pseq_fut m' ps;
             (bsC, inC) = clean_up_inner_mapping Temporal.Future m' I obs
                            (back_index_all_\<beta> \<alpha> back_index) inn
         in if bsC = [] \<and> psC = [] then None else Some ((\<alpha>, bsC), (inC, psC)))"
    have bi: "back_index' = map fst (map the (filter (\<lambda>i. i \<noteq> None)
                (map ?per\<alpha> (back_index_all_\<alpha> back_index))))"
      using cu' by (simp add: clean_up_temporal_fut_reach_def Let_def)
    have cond: "\<And>\<alpha>. \<alpha> \<in> set (back_index_all_\<alpha> back_index) \<Longrightarrow> ?per\<alpha> \<alpha> \<noteq> None
                     \<Longrightarrow> fst (fst (the (?per\<alpha> \<alpha>))) = \<alpha>"
      by (auto split: option.splits prod.splits if_splits simp: Let_def)
    have "back_index_all_\<alpha> back_index'
        = map (\<lambda>e. fst (fst e)) (map the (filter (\<lambda>i. i \<noteq> None)
            (map ?per\<alpha> (back_index_all_\<alpha> back_index))))"
      unfolding bi by (simp add: back_index_all_\<alpha>_def o_def case_prod_beta)
    also have "\<dots> = filter (\<lambda>\<alpha>. ?per\<alpha> \<alpha> \<noteq> None) (back_index_all_\<alpha> back_index)"
      by (rule map_fstfst_clean_eq_filter[OF cond])
    finally have eq: "back_index_all_\<alpha> back_index'
        = filter (\<lambda>\<alpha>. ?per\<alpha> \<alpha> \<noteq> None) (back_index_all_\<alpha> back_index)" .
    have "distinct (back_index_all_\<alpha> back_index)" using wfd by blast
    thus ?thesis unfolding eq by simp
  qed
  show ?thesis unfolding rwf_negi_gc_Future_unfold
  proof (intro conjI)
    show "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)" using wfd by blast
    show "wf_obs_seq obs" by (rule wfobs)
    show "attrs (1 :: 2) = fv_tra \<alpha>" using wfd by blast
    show "attrs (2 :: 2) = fv_tra \<beta>" using wfd by blast
    show "FV_tra \<alpha> \<subseteq> FV_tra \<beta>" using wfd by blast
    show "length (attrs 1) \<le> length (attrs 2)" using wfd by blast
    show "distinct (attrs 1)" using wfd by blast
    show "distinct (attrs 2)" using wfd by blast
    show "\<forall>(a, bs)\<in>set back_index'. \<forall>b\<in>set bs. a = proj b"
    proof safe
      fix a bs b assume abm: "(a, bs) \<in> set back_index'" and bm: "b \<in> set bs"
      from clean_up_temporal_back_index_lookup_fut[OF cu' abm] obtain inner pseq inner' where
        ci: "(bs, inner') = clean_up_inner_mapping Temporal.Future m' I obs
               (back_index_all_\<beta> a back_index) inner" by blast
      from clean_up_inner_mapping_betas_subset_fut[OF ci[symmetric]] bm
      have "b \<in> set (back_index_all_\<beta> a back_index)" by auto
      from back_index_all_\<beta>_mem[OF this] obtain vals where abi: "(a, vals) \<in> set back_index"
        and bvals: "b \<in> set vals" by blast
      have "\<forall>(x, vs)\<in>set back_index. \<forall>v\<in>set vs. x = proj v" using wfd by blast
      with abi bvals show "a = proj b" by fastforce
    qed
    show "distinct (back_index_all_\<alpha> back_index')" by (rule dba)
    show "\<forall>\<alpha>_key \<beta>_key. case sats_seqs' \<alpha>_key of
        Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
            Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov_\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
              wf_Sats_fut_live m' proj I obs ?A ooov_\<beta> \<beta>_key sats
          | None \<Rightarrow> True)
          \<and> \<alpha>_key \<in> fst ` set back_index'
          \<and> set (back_index_all_\<beta> \<alpha>_key back_index') = dom inner
          \<and> (set pseq = ?R m' \<alpha>_key)
      | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index' \<and> ?R m' \<alpha>_key = {}"
    proof (intro allI)
      fix \<alpha>_key \<beta>_key
      show "case sats_seqs' \<alpha>_key of
          Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
              Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov_\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
                wf_Sats_fut_live m' proj I obs ?A ooov_\<beta> \<beta>_key sats
            | None \<Rightarrow> True)
            \<and> \<alpha>_key \<in> fst ` set back_index'
            \<and> set (back_index_all_\<beta> \<alpha>_key back_index') = dom inner
            \<and> (set pseq = ?R m' \<alpha>_key)
        | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index' \<and> ?R m' \<alpha>_key = {}"
      proof (cases "sats_seqs' \<alpha>_key")
        case None
        note lk = None
        hence "\<alpha>_key \<notin> dom sats_seqs'" by (simp add: domIff)
        hence \<alpha>nbi: "\<alpha>_key \<notin> fst ` set back_index'" using bdom by simp
        have empty: "?R m' \<alpha>_key = {}"
        proof (cases "sats_seqs \<alpha>_key")
          case None
          hence "?R m \<alpha>_key = {}"
            using PKin[rule_format, of \<alpha>_key \<beta>_key] by (auto split: option.splits)
          hence "\<And>x. (\<alpha>_key, x) \<notin> ooov_\<alpha>" by (rule reach_set_empty_no_alpha)
          thus ?thesis by auto
        next
          case (Some ip)
          obtain inner pseq where ipe: "ip = (inner, pseq)" by (cases ip)
          with Some have mp: "sats_seqs \<alpha>_key = Some (inner, pseq)" by simp
          have inbi: "\<alpha>_key \<in> fst ` set back_index"
            using PKin[rule_format, of \<alpha>_key \<beta>_key] mp by (auto split: option.splits)
          hence in\<alpha>s: "\<alpha>_key \<in> set (back_index_all_\<alpha> back_index)"
            by (simp add: set_back_index_all_\<alpha>)
          have setp: "set pseq = ?R m \<alpha>_key"
            using PKin[rule_format, of \<alpha>_key \<beta>_key] mp by (auto split: option.splits)
          have "clean_up_pseq_fut m' pseq = []"
            by (rule clean_up_temporal_dropped_pseq_empty_fut[OF cu' lk in\<alpha>s mp])
          moreover have "set (clean_up_pseq_fut m' pseq) = ?R m' \<alpha>_key"
            by (rule clean_up_pseq_fut_preserves_reach[OF setp le])
          ultimately show ?thesis by simp
        qed
        from lk \<alpha>nbi empty show ?thesis by simp
      next
        case (Some ip)
        obtain inner' pseq' where ipe: "ip = (inner', pseq')" by (cases ip)
        with Some have lk: "sats_seqs' \<alpha>_key = Some (inner', pseq')" by simp
        from clean_up_temporal_mapping_lookup_fut[OF cu' lk] obtain inner pseq \<beta>s' where
          mp: "sats_seqs \<alpha>_key = Some (inner, pseq)"
          and psq: "pseq' = clean_up_pseq_fut m' pseq"
          and ci: "(\<beta>s', inner') = clean_up_inner_mapping Temporal.Future m' I obs
                     (back_index_all_\<beta> \<alpha>_key back_index) inner"
          by blast
        have pre\<alpha>\<beta>: "distinct pseq \<and> (case inner \<beta>_key of
                Some s \<Rightarrow> \<beta>_key \<in> fst ` ooov_\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
                  wf_Sats_fut_live m proj I obs ?A ooov_\<beta> \<beta>_key s
              | None \<Rightarrow> True)
              \<and> \<alpha>_key \<in> fst ` set back_index
              \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
              \<and> (set pseq = ?R m \<alpha>_key)"
          using PKin[rule_format, of \<alpha>_key \<beta>_key] mp by (auto split: option.splits)
        have wfall: "\<And>a inn ps b s. sats_seqs a = Some (inn, ps) \<Longrightarrow> inn b = Some s
              \<Longrightarrow> wf_Sats_fut_live m proj I obs ?A ooov_\<beta> b s"
        proof -
          fix a inn ps b s assume A: "sats_seqs a = Some (inn, ps)" and B: "inn b = Some s"
          show "wf_Sats_fut_live m proj I obs ?A ooov_\<beta> b s"
            using PKin[rule_format, of a b] A B by (auto split: option.splits)
        qed
        have dp: "distinct pseq" using pre\<alpha>\<beta> by simp
        have dpseq': "distinct pseq'" using psq dp by (simp add: clean_up_pseq_fut_distinct)
        have inbi: "\<alpha>_key \<in> fst ` set back_index'" using lk bdom by (auto simp: domIff)
        have pseqrel: "set pseq' = ?R m' \<alpha>_key"
        proof -
          have sp: "set pseq = ?R m \<alpha>_key" using pre\<alpha>\<beta> by simp
          have "set (clean_up_pseq_fut m' pseq) = ?R m' \<alpha>_key"
            by (rule clean_up_pseq_fut_preserves_reach[OF sp le])
          thus ?thesis using psq by simp
        qed
        have innercase: "case inner' \<beta>_key of
              Some s \<Rightarrow> \<beta>_key \<in> fst ` ooov_\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
                wf_Sats_fut_live m' proj I obs ?A ooov_\<beta> \<beta>_key s
            | None \<Rightarrow> True"
        proof (cases "inner' \<beta>_key")
          case None thus ?thesis by simp
        next
          case (Some s)
          from clean_up_inner_mapping_dom_fut[OF ci[symmetric] Some] obtain so
            where iso: "inner \<beta>_key = Some so" by blast
          have memb: "\<beta>_key \<in> fst ` ooov_\<beta> \<and> \<alpha>_key = proj \<beta>_key"
            using pre\<alpha>\<beta> iso by (simp split: option.splits)
          have "wf_Sats_fut_live m' proj I obs ?A ooov_\<beta> \<beta>_key s"
            by (rule clean_up_temporal_preserves_wf_Sats_fut_live[OF cu' wfall le wfobs lk Some])
          with memb Some show ?thesis by simp
        qed
        have g1: "set (back_index_all_\<beta> \<alpha>_key back_index') = dom inner'"
        proof -
          from inbi obtain bs0 where mem0: "(\<alpha>_key, bs0) \<in> set back_index'"
            by (auto simp: image_iff)
          from clean_up_temporal_back_index_lookup_fut[OF cu' mem0] obtain inner0 pseq0 inner'0
            where mp0: "sats_seqs \<alpha>_key = Some (inner0, pseq0)"
            and ci0: "(bs0, inner'0) = clean_up_inner_mapping Temporal.Future m' I obs
                        (back_index_all_\<beta> \<alpha>_key back_index) inner0" by blast
          from mp0 mp have ie0: "inner0 = inner" by simp
          from ci0 have ci0': "(bs0, inner'0) = clean_up_inner_mapping Temporal.Future m' I obs
                                 (back_index_all_\<beta> \<alpha>_key back_index) inner"
            using ie0 by simp
          have bbs: "bs0 = \<beta>s'" using ci0' ci by (metis Pair_inject)
          have "back_index_all_\<beta> \<alpha>_key back_index' = bs0"
            by (rule back_index_all_\<beta>_distinct_eq[OF mem0 dba])
          hence "back_index_all_\<beta> \<alpha>_key back_index' = \<beta>s'" using bbs by simp
          moreover have "dom inner' = set \<beta>s'"
            by (rule clean_up_inner_mapping_dom_eq_fut[OF ci[symmetric]])
          ultimately show ?thesis by simp
        qed
        show ?thesis using lk dpseq' innercase inbi pseqrel g1 by (simp split: option.splits)
      qed
    qed
    show "\<forall>b j. (b, j) \<in> ooov_\<beta> \<and> m' \<le> j \<longrightarrow>
        (\<exists>inner pseq sats. sats_seqs' (proj b) = Some (inner, pseq) \<and> inner b = Some sats)"
    proof (intro allI impI, elim conjE)
      fix b j assume bj: "(b, j) \<in> ooov_\<beta>" and mj': "m' \<le> j"
      have mj: "m \<le> j" using le mj' by simp
      have OLDdt: "\<forall>b j. (b, j) \<in> ooov_\<beta> \<and> m \<le> j \<longrightarrow>
          (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats)"
        using wfd by blast
      from OLDdt bj mj obtain inner_b pseq_b sats_b where
        sqb: "sats_seqs (proj b) = Some (inner_b, pseq_b)" and innb: "inner_b b = Some sats_b"
        by blast
      have wfsb: "wf_Sats_fut_live m proj I obs ?A ooov_\<beta> b sats_b"
        using PKin[rule_format, of "proj b" b] sqb innb by (auto split: option.splits)
      have dompk: "set (back_index_all_\<beta> (proj b) back_index) = dom inner_b"
        using PKin[rule_format, of "proj b" b] sqb by (auto split: option.splits)
      have projbi: "proj b \<in> fst ` set back_index"
        using PKin[rule_format, of "proj b" b] sqb by (auto split: option.splits)
      have seqjj: "(b, j, j) \<in> SEQ_fut proj ?A {(b, j). (b, j) \<in> ooov_\<beta> \<and> m \<le> j}"
        using bj mj by (auto simp: SEQ_fut_def)
      have cov: "(\<exists>s\<in>set (active sats_b). j \<in> {lowest_tp s..highest_tp s})
               \<or> (\<exists>s\<in>set (parked sats_b). beta_tp s = j)"
      proof -
        have c8: "\<forall>i j'. (b, i, j') \<in> SEQ_fut proj ?A {(b, j). (b, j) \<in> ooov_\<beta> \<and> m \<le> j} \<longrightarrow>
              (if \<exists>i'. (b, i', j') \<in> SEQ_fut proj ?A {(b, j). (b, j) \<in> ooov_\<beta> \<and> m \<le> j}
                        \<and> tp_qualifies I obs i' j'
               then \<exists>s\<in>set (active sats_b). j' \<in> {lowest_tp s..highest_tp s}
               else \<exists>s\<in>set (parked sats_b). beta_tp s = j')"
          using wfsb[unfolded wf_Sats_fut_live_def] by blast
        have "if \<exists>i'. (b, i', j) \<in> SEQ_fut proj ?A {(b, j). (b, j) \<in> ooov_\<beta> \<and> m \<le> j}
                       \<and> tp_qualifies I obs i' j
              then \<exists>s\<in>set (active sats_b). j \<in> {lowest_tp s..highest_tp s}
              else \<exists>s\<in>set (parked sats_b). beta_tp s = j"
          using c8 seqjj by blast
        thus ?thesis by (auto split: if_splits)
      qed
      have alive_sat: "(\<exists>s\<in>set (active sats_b). m' \<le> highest_tp s)
                     \<or> (\<exists>s\<in>set (parked sats_b). m' \<le> beta_tp s)"
        using cov
      proof
        assume "\<exists>s\<in>set (active sats_b). j \<in> {lowest_tp s..highest_tp s}"
        then obtain s where s: "s \<in> set (active sats_b)" and js: "j \<le> highest_tp s" by auto
        have "m' \<le> highest_tp s" using mj' js by simp
        thus ?thesis using s by auto
      next
        assume "\<exists>s\<in>set (parked sats_b). beta_tp s = j"
        then obtain s where s: "s \<in> set (parked sats_b)" and bs: "beta_tp s = j" by auto
        have "m' \<le> beta_tp s" using mj' bs by simp
        thus ?thesis using s by auto
      qed
      from clean_up_sats_alive_survives_fut[OF alive_sat] obtain sats_b' where
        cs: "clean_up_sats Temporal.Future m' I obs b sats_b = Some (b, sats_b')" by blast
      have bin: "b \<in> set (back_index_all_\<beta> (proj b) back_index)" using innb dompk by auto
      obtain \<beta>s' inner'_im
        where ci: "clean_up_inner_mapping Temporal.Future m' I obs
                     (back_index_all_\<beta> (proj b) back_index) inner_b = (\<beta>s', inner'_im)"
        by fastforce
      from clean_up_inner_mapping_survivor_fut[OF ci bin innb cs]
      have b\<beta>s': "b \<in> set \<beta>s'" and innim: "inner'_im b \<noteq> None" by auto
      have ain\<alpha>: "proj b \<in> set (back_index_all_\<alpha> back_index)"
        using projbi by (simp add: set_back_index_all_\<alpha>)
      have bsne: "\<beta>s' \<noteq> []" using b\<beta>s' by auto
      have "proj b \<in> fst ` set back_index'"
        by (rule clean_up_temporal_key_survives_fut[OF cu[symmetric] ain\<alpha> sqb ci bsne])
      hence "proj b \<in> dom sats_seqs'"
        using clean_up_temporal_back_index_dom_fut[OF cu[symmetric]] by simp
      then obtain inner'' pseq'' where ss': "sats_seqs' (proj b) = Some (inner'', pseq'')" by auto
      from clean_up_temporal_mapping_lookup_fut[OF cu[symmetric] ss'] obtain inner2 pseq2 \<beta>s2
        where mp2: "sats_seqs (proj b) = Some (inner2, pseq2)"
        and ci2: "(\<beta>s2, inner'') = clean_up_inner_mapping Temporal.Future m' I obs
                    (back_index_all_\<beta> (proj b) back_index) inner2" by blast
      have "inner2 = inner_b" using mp2 sqb by simp
      with ci2 ci have "inner'' = inner'_im" by (metis Pair_inject)
      hence "inner'' b \<noteq> None" using innim by simp
      then obtain sats'' where "inner'' b = Some sats''" by auto
      thus "\<exists>inner pseq sats. sats_seqs' (proj b) = Some (inner, pseq) \<and> inner b = Some sats"
        using ss' by blast
    qed
  qed
qed


section \<open>The Val step lemma, Future mode\<close>

text \<open>The Future twin of \<open>neg_since_op_step_Val_max\<close>  (NegSince.thy), and the
  differences are all in the SIDE CONDITIONS, not in the shape.  The Past branch pays for its beta
  output with \<open>exFr\<close>, an exactness fact about the frontier's own timestamp; the Future branch
  pays instead with \<open>frontierP\<close>, which says the floor lies at or below every time-point the
  window can still reach from \<open>i\<close>.  Both are discharged in the batch, and neither is
  discharged here, because the floor here is a wholly free \<open>m\<close>: no ingredient of this case
  reads the operator's own floor, so pinning it would only make the lemma harder to cite.

  \<open>insert_neg_alpha_seqmax_fut\<close>  (prefix development) is the class-(1) citation of the
  alpha branch: its absence set is a wholly free variable, so it instantiates at
  \<^const>\<open>absent\<close> with no bridge at all, exactly as its Past twin did.\<close>

lemma neg_until_op_step_Val_max:
  assumes wf:   "rwf_negi_gc Temporal.Future m dn ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs
                   back_index sats_seqs"
      and sm:   "sats_maximal_fut proj (absent (set_of (dn (1 :: 2))) ooov\<alpha>) sats_seqs"
      and nc:   "\<not> covered (dn k) i"
      and mlea: "m \<le> hull_of (dn (1 :: 2))"
      and mleb: "m \<le> hull_of (dn (2 :: 2))"
      and frontierP: "\<And>mm. tp_qualifies I obs mm i \<Longrightarrow> m \<le> mm"
      and st:   "step (neg_until_op dn proj I obs attrs back_index sats_seqs) (Val k i v) = (out, M)"
  shows "\<exists>bi' ss'. M = neg_until_op dn proj I obs attrs bi' ss' \<and>
     rwf_negi_gc Temporal.Future m dn (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
       (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<alpha> \<beta> proj I obs attrs bi' ss' \<and>
     sats_maximal_fut proj (absent (set_of (dn (1 :: 2))) ooov\<alpha>) ss' \<and>
     set out = (\<lambda>(w, j). oVal j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)) `
       (if k = 1
        then RNEGUNTIL I obs attrs (set_of (dn (1 :: 2))) (insert (v, i) ooov\<alpha>) ooov\<beta>
             - RNEGUNTIL I obs attrs (set_of (dn (1 :: 2))) ooov\<alpha> ooov\<beta>
        else RNEGUNTIL I obs attrs (set_of (dn (1 :: 2))) ooov\<alpha> (insert (v, i) ooov\<beta>)
             - RNEGUNTIL I obs attrs (set_of (dn (1 :: 2))) ooov\<alpha> ooov\<beta>)"
proof (cases "k = 1")
  case True
  have nc1: "\<not> covered (dn (1 :: 2)) i" using nc True by simp
  have Meq: "M = neg_until_op dn proj I obs attrs (back_index_add_\<alpha> v back_index)
                   (insert_neg_alpha v i obs I (back_index_add_\<alpha> v back_index) sats_seqs)"
    and outeq: "out = []" using st True by (simp_all add: neg_until_op_Val_\<alpha> Let_def)
  have wf': "rwf_negi_gc Temporal.Future m dn (insert (v, i) ooov\<alpha>) ooov\<beta> \<alpha> \<beta> proj I obs attrs
               (back_index_add_\<alpha> v back_index)
               (insert_neg_alpha v i obs I (back_index_add_\<alpha> v back_index) sats_seqs)"
    by (rule rwf_negi_gc_rinsert_neg_alpha_fut[OF wf nc1 mlea])
  have max': "sats_maximal_fut proj (absent (set_of (dn (1 :: 2))) ooov\<alpha>)
                (insert_neg_alpha v i obs I (back_index_add_\<alpha> v back_index) sats_seqs)"
    by (rule insert_neg_alpha_seqmax_fut[OF sm])
  have inotin: "i \<notin> set_of (dn (1 :: 2))" using nc1 unfolding covered_def by simp
  have del: "RNEGUNTIL I obs attrs (set_of (dn (1 :: 2))) (insert (v, i) ooov\<alpha>) ooov\<beta>
           - RNEGUNTIL I obs attrs (set_of (dn (1 :: 2))) ooov\<alpha> ooov\<beta> = {}"
    by (rule RNEGUNTIL_alpha_fresh_delta[OF inotin])
  show ?thesis using Meq wf' max' outeq del True
    by (auto intro!: exI[where x = "back_index_add_\<alpha> v back_index"]
                     exI[where x = "insert_neg_alpha v i obs I (back_index_add_\<alpha> v back_index)
                                      sats_seqs"])
next
  case False
  have nc2: "\<not> covered (dn (2 :: 2)) i" using nc False by (auto dest!: not1_2_eq_2)
  obtain ss' outp where
    ib: "insert_neg_beta_fut (proj v) v i I obs (dn (1 :: 2)) sats_seqs = (ss', outp)"
    by (cases "insert_neg_beta_fut (proj v) v i I obs (dn (1 :: 2)) sats_seqs") auto
  have Meq: "M = neg_until_op dn proj I obs attrs (back_index_add_\<beta> (proj v) v back_index) ss'"
    and outeq: "out = map (\<lambda>j. oVal j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) outp"
    using st False ib by (simp_all add: neg_until_op_Val_\<beta> Let_def case_prod_beta)
  have e: "ss' = fst (insert_neg_beta_fut (proj v) v i I obs (dn (1 :: 2)) sats_seqs)"
    using ib by simp
  have op: "outp = snd (insert_neg_beta_fut (proj v) v i I obs (dn (1 :: 2)) sats_seqs)"
    using ib by simp
  have wf': "rwf_negi_gc Temporal.Future m dn ooov\<alpha> (insert (v, i) ooov\<beta>) \<alpha> \<beta> proj I obs attrs
               (back_index_add_\<beta> (proj v) v back_index) ss'"
    unfolding e by (rule rwf_negi_gc_rinsert_neg_beta_fut[OF wf nc2 mleb])
  have max': "sats_maximal_fut proj (absent (set_of (dn (1 :: 2))) ooov\<alpha>) ss'"
    unfolding e by (rule insert_neg_beta_fut_seqmax[OF wf sm nc2 mleb])
  have outeq': "set out = (\<lambda>(w, j). oVal j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)) `
        (RNEGUNTIL I obs attrs (set_of (dn (1 :: 2))) ooov\<alpha> (insert (v, i) ooov\<beta>)
         - RNEGUNTIL I obs attrs (set_of (dn (1 :: 2))) ooov\<alpha> ooov\<beta>)"
    unfolding outeq op by (rule insert_neg_beta_fut_out_gc[OF wf nc2 mleb mlea frontierP])
  show ?thesis using Meq wf' max' outeq' False
    by (auto intro!: exI[where x = "back_index_add_\<beta> (proj v) v back_index"] exI[where x = ss']
             simp: case_prod_beta cong: image_cong)
qed


section \<open>The claim step: the branch that emits, Future mode\<close>

text \<open>\<^bold>\<open>The floor threaded here is the OPERATOR's own, and that is the whole difference
  from the Past twin.\<close>  \<open>neg_since_op_step_Cmp_max\<close> carries
  \<open>min (hull_of (dn 1)) (hull_of (dn 2)) - 1\<close>, a function of the completed sets alone; this
  operator carries \<open>wm_until_op I obs (min \<dots>) - 1\<close>, which additionally reads the
  observation sequence.  On a claim \<open>obs\<close> does not move, so the floor moves only through the
  completed set, and \<^const>\<open>wm_until_op\<close> is monotone in that argument -- which is exactly
  the \<open>le\<close> premise \<open>clean_up_temporal_fut_preserves_wf_negi_gc\<close> asks for.  The
  recomputation runs at the OLD floor (the operator's own choice) and the collector at the NEW one,
  so the two floors appear in different roles and must not be conflated.

  \<^bold>\<open>A premise that VANISHES.\<close>  The Past twin needs \<open>exFr\<close>, the exactness of the
  frontier's timestamp, because \<open>rneg_compute_results_out_adv_gc\<close> asks for it.  Its Future
  counterpart \<open>rneg_compute_results_fut_out_adv_gc\<close> does not: the Future output delta is
  driven by \<open>wmA\<close>, a statement about where the frontier sits relative to
  \<^const>\<open>wm_until_op\<close> of the alpha hull, and that is DERIVABLE here from monotonicity.  So
  the Future claim lemma takes strictly fewer hypotheses than the Past one, and the batch is
  correspondingly shorter.\<close>

lemma neg_until_op_step_Cmp_max:
  assumes wf:   "rwf_negi_gc Temporal.Future
                   (wm_until_op I obs (min (hull_of (dn (1 :: 2))) (hull_of (dn (2 :: 2)))) - 1)
                   dn ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs back_index sats_seqs"
      and sm:   "sats_maximal_fut proj (absent (set_of (dn (1 :: 2))) ooov\<alpha>) sats_seqs"
      and dn'd: "dn' = dn(1 := tps_insert_range lo hi (dn (1 :: 2)))"
      and st:   "step (neg_until_op dn proj I obs attrs back_index sats_seqs) (Cmp 1 lo hi)
                   = (out, M)"
  shows "\<exists>bi' ss' vals. M = neg_until_op dn' proj I obs attrs bi' ss' \<and>
     rwf_negi_gc Temporal.Future
       (wm_until_op I obs (min (hull_of (dn' (1 :: 2))) (hull_of (dn' (2 :: 2)))) - 1)
       dn' ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs bi' ss' \<and>
     sats_maximal_fut proj (absent (set_of (dn' (1 :: 2))) ooov\<alpha>) ss' \<and>
     out = vals @ range_claim (newly_until dn obs dn' obs I) \<and>
     set vals = (\<lambda>(w, j). oVal j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)) `
       (RNEGUNTIL I obs attrs (set_of (dn' (1 :: 2))) ooov\<alpha> ooov\<beta>
        - RNEGUNTIL I obs attrs (set_of (dn (1 :: 2))) ooov\<alpha> ooov\<beta>) \<and>
     (\<forall>x \<in> set vals. \<exists>j w. x = oVal j w)"
proof -
  let ?L  = "min (hull_of (dn (1 :: 2))) (hull_of (dn (2 :: 2)))"
  let ?L' = "min (hull_of (dn' (1 :: 2))) (hull_of (dn' (2 :: 2)))"
  let ?m  = "wm_until_op I obs ?L - 1"
  let ?m' = "wm_until_op I obs ?L' - 1"
  have wfobs: "wf_obs_seq obs" using wf[unfolded rwf_negi_gc_Future_unfold] by blast
  have d2: "dn' (2 :: 2) = dn (2 :: 2)" unfolding dn'd by simp
  have sub: "set_of (dn (1 :: 2)) \<subseteq> set_of (dn' (1 :: 2))" unfolding dn'd by simp
  have h1: "hull_of (dn (1 :: 2)) \<le> hull_of (dn' (1 :: 2))" by (rule hull_of_mono[OF sub])
  have Lle: "?L \<le> ?L'" unfolding d2 by (rule min.mono[OF h1 order_refl])
  have leC: "?m \<le> ?m'" by (rule diff_le_mono[OF wm_until_op_mono[OF wfobs Lle]])
  have wmle: "wm_until_op I obs ?L \<le> ?L" by (rule wm_until_op_le_arg[OF wfobs])
  have mhi: "?m \<le> hull_of (dn (1 :: 2))"
    using wmle min.cobounded1[of "hull_of (dn (1 :: 2))" "hull_of (dn (2 :: 2))"] by linarith
  have wmA: "0 < ?m \<Longrightarrow> ?m < wm_until_op I obs (hull_of (dn (1 :: 2)))"
  proof -
    assume pos: "0 < ?m"
    have "wm_until_op I obs ?L \<le> wm_until_op I obs (hull_of (dn (1 :: 2)))"
      by (rule wm_until_op_mono[OF wfobs min.cobounded1])
    thus ?thesis using pos by linarith
  qed
  have seqmax: "\<forall>\<alpha>_key inner pseq \<beta>_key sats.
      sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow>
      active_seq_maximal_fut proj (absent (set_of (dn (1 :: 2))) ooov\<alpha>) \<beta>_key sats"
    using sm by (auto simp: sats_maximal_fut_def)
  obtain ss0 outp where
    it1: "rneg_compute_results_fut ?m obs I (dn' (1 :: 2)) back_index sats_seqs = (ss0, outp)"
    by (cases "rneg_compute_results_fut ?m obs I (dn' (1 :: 2)) back_index sats_seqs") auto
  obtain bi'' ss'' where
    it2: "clean_up_temporal_fut_reach ?m' I obs back_index ss0 = (bi'', ss'')"
    by (cases "clean_up_temporal_fut_reach ?m' I obs back_index ss0") auto
  have stval: "step (neg_until_op dn proj I obs attrs back_index sats_seqs) (Cmp 1 lo hi)
      = (List.maps (\<lambda>(w, is). map (\<lambda>j. oVal j
             (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)) is) outp
           @ range_claim (newly_until dn obs dn' obs I),
         neg_until_op dn' proj I obs attrs bi'' ss'')"
    text \<open>Normalise FORWARD, as the Past twin does: \<open>dn'd\<close> sends both the goal and the
      \<open>using\<close> facts to the raw update, where they meet.\<close>
    using it1 it2 by (simp add: neg_until_op_Cmp Let_def case_prod_beta dn'd)
  have Meq: "M = neg_until_op dn' proj I obs attrs bi'' ss''" using st stval by simp
  have outeq: "out = List.maps (\<lambda>(w, is). map (\<lambda>j. oVal j
                 (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)) is) outp
                 @ range_claim (newly_until dn obs dn' obs I)"
    using st stval by simp
  have ss0e: "ss0 = fst (rneg_compute_results_fut ?m obs I (dn' (1 :: 2)) back_index sats_seqs)"
    using it1 by simp
  have op: "outp = snd (rneg_compute_results_fut ?m obs I (dn' (1 :: 2)) back_index sats_seqs)"
    using it1 by simp
  have wfE: "rwf_negi_gc Temporal.Future ?m dn' ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs
               back_index ss0"
    unfolding ss0e
    by (rule rwf_negi_gc_rneg_compute_results_adv_fut[where dn' = dn',
             OF wf seqmax order_refl mhi sub])
  have wfC: "rwf_negi_gc Temporal.Future ?m' dn' ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs bi'' ss''"
    by (rule clean_up_temporal_fut_preserves_wf_negi_gc[OF wfE it2[symmetric] leC])
  have sm0: "sats_maximal_fut proj (absent (set_of (dn' (1 :: 2))) ooov\<alpha>) ss0"
    unfolding ss0e
    by (rule sats_maximal_rneg_compute_results_fut[where dn' = dn',
             OF wf seqmax order_refl mhi sub])
  have sm'': "sats_maximal_fut proj (absent (set_of (dn' (1 :: 2))) ooov\<alpha>) ss''"
    by (rule clean_up_temporal_preserves_sats_maximal_fut[OF it2 sm0])
  have base: "(\<lambda>(w, j). oVal j w) ` {(w, j). \<exists>is. (w, is) \<in> set outp \<and> j \<in> set is}
            = (\<lambda>(w, j). oVal j w) `
              (RNEGUNTIL I obs attrs (set_of (dn' (1 :: 2))) ooov\<alpha> ooov\<beta>
               - RNEGUNTIL I obs attrs (set_of (dn (1 :: 2))) ooov\<alpha> ooov\<beta>)"
    using rneg_compute_results_fut_out_adv_gc[where dn' = dn',
            OF wf seqmax order_refl mhi sub mhi wmA]
    unfolding op[symmetric] maps_oVal_set[of "\<lambda>x. x"] .
  have PD: "{(w, j). \<exists>is. (w, is) \<in> set outp \<and> j \<in> set is}
          = (RNEGUNTIL I obs attrs (set_of (dn' (1 :: 2))) ooov\<alpha> ooov\<beta>
             - RNEGUNTIL I obs attrs (set_of (dn (1 :: 2))) ooov\<alpha> ooov\<beta>)"
    using base by (simp add: oVal_image_eq_iff)
  let ?vals = "List.maps (\<lambda>(w, is). map (\<lambda>j. oVal j
                 (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)) is) outp"
  have setout: "set ?vals = (\<lambda>(w, j). oVal j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)) `
        (RNEGUNTIL I obs attrs (set_of (dn' (1 :: 2))) ooov\<alpha> ooov\<beta>
         - RNEGUNTIL I obs attrs (set_of (dn (1 :: 2))) ooov\<alpha> ooov\<beta>)"
    unfolding maps_oVal_set PD ..
  have allval: "\<forall>x \<in> set ?vals. \<exists>j w. x = oVal j w"
    by (auto simp: maps_oVal_set)
  show ?thesis using Meq wfC sm'' outeq setout allval by blast
qed


section \<open>The timestamp step, Future mode\<close>

text \<open>\<^bold>\<open>Stated at the OLD floor, and that is deliberate.\<close>  The operator recomputes at
  \<open>wm_until_op I obs (min \<dots>) - 1\<close>, the floor of the OUTGOING observation sequence, and
  hands back a state carrying \<open>obs'\<close>.  The invariant is re-established at that same OLD
  floor.  Moving it to the floor of \<open>obs'\<close> is \<open>wm_until_op_TS_stable\<close>
   (prefix development) and belongs to the BATCH, where the literal coverage below the joint floor that
  its \<open>preqc\<close> premise needs is available; \<open>until_op_steps\<close>  (Until.thy)
  splits the work at exactly this seam and this lemma follows it.

  \<^bold>\<open>Premises that VANISH on the invariant branch but not on the output branch.\<close>
  \<open>rwf_negi_gc_rneg_compute_results_fut\<close> asks for no timestamp exactness at all, while
  \<open>rneg_compute_results_fut_out_gc\<close> asks for three (\<open>exJ\<close>, \<open>exFr\<close>,
  \<open>exM\<close>).  The three are therefore hypotheses of THIS lemma and not of the invariant lemma
  below it, which is the same asymmetry the Past track records at its own timestamp branch.\<close>

lemma neg_until_op_step_TS_max:
  assumes wf:     "rwf_negi_gc Temporal.Future
                     (wm_until_op I obs (min (hull_of (dn (1 :: 2))) (hull_of (dn (2 :: 2)))) - 1)
                     dn ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs back_index sats_seqs"
      and sm:     "sats_maximal_fut proj (absent (set_of (dn (1 :: 2))) ooov\<alpha>) sats_seqs"
      and obs'd:  "obs' = insert_into_obsseq tp tsv obs"
      and notlit: "\<And>u. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp u"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> tsv"
      and tshi:   "enat tsv \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and exJ:    "\<And>j. j < wm_until_op I obs (min (hull_of (dn (1 :: 2))) (hull_of (dn (2 :: 2)))) - 1
                     \<Longrightarrow> snd (approximate_ts j obs) = enat (fst (approximate_ts j obs))"
      and exFr:   "0 < wm_until_op I obs (min (hull_of (dn (1 :: 2))) (hull_of (dn (2 :: 2)))) - 1
                     \<Longrightarrow> snd (approximate_ts
                             (wm_until_op I obs (min (hull_of (dn (1 :: 2))) (hull_of (dn (2 :: 2)))) - 1) obs)
                       = enat (fst (approximate_ts
                             (wm_until_op I obs (min (hull_of (dn (1 :: 2))) (hull_of (dn (2 :: 2)))) - 1) obs))"
      and exM:    "0 < wm_until_op I obs (min (hull_of (dn (1 :: 2))) (hull_of (dn (2 :: 2)))) - 1
                     \<Longrightarrow> (\<And>p. enat (fst (approximate_ts p obs))
                           \<le> enat (fst (approximate_ts
                                 (wm_until_op I obs (min (hull_of (dn (1 :: 2))) (hull_of (dn (2 :: 2)))) - 1) obs))
                             + right I
                           \<Longrightarrow> snd (approximate_ts p obs) = enat (fst (approximate_ts p obs)))"
      and st:     "step (neg_until_op dn proj I obs attrs back_index sats_seqs) (TS tp tsv)
                     = (out, M)"
  shows "\<exists>bi' ss' vals. M = neg_until_op dn proj I obs' attrs bi' ss' \<and>
     rwf_negi_gc Temporal.Future
       (wm_until_op I obs (min (hull_of (dn (1 :: 2))) (hull_of (dn (2 :: 2)))) - 1)
       dn ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs' attrs bi' ss' \<and>
     sats_maximal_fut proj (absent (set_of (dn (1 :: 2))) ooov\<alpha>) ss' \<and>
     out = vals @ range_claim (newly_until dn obs dn obs' I) \<and>
     set vals = (\<lambda>(w, j). oVal j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)) `
       (RNEGUNTIL I obs' attrs (set_of (dn (1 :: 2))) ooov\<alpha> ooov\<beta>
        - RNEGUNTIL I obs attrs (set_of (dn (1 :: 2))) ooov\<alpha> ooov\<beta>) \<and>
     (\<forall>x \<in> set vals. \<exists>j w. x = oVal j w)"
proof -
  let ?L = "min (hull_of (dn (1 :: 2))) (hull_of (dn (2 :: 2)))"
  let ?m = "wm_until_op I obs ?L - 1"
  have wfobs: "wf_obs_seq obs" using wf[unfolded rwf_negi_gc_Future_unfold] by blast
  have wmle: "wm_until_op I obs ?L \<le> ?L" by (rule wm_until_op_le_arg[OF wfobs])
  have mhull: "?m \<le> hull_of (dn (1 :: 2))"
    using wmle min.cobounded1[of "hull_of (dn (1 :: 2))" "hull_of (dn (2 :: 2))"] by linarith
  have seqmax: "\<forall>\<alpha>_key inner pseq \<beta>_key sats.
      sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow>
      active_seq_maximal_fut proj (absent (set_of (dn (1 :: 2))) ooov\<alpha>) \<beta>_key sats"
    using sm by (auto simp: sats_maximal_fut_def)
  have pseqmax: "\<forall>\<alpha>_key inner pseq \<beta>_key sats.
      sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow>
      parked_seq_maximal_fut proj (absent (set_of (dn (1 :: 2))) ooov\<alpha>) \<beta>_key sats"
    using sm by (auto simp: sats_maximal_fut_def)
  obtain ss0 outp where
    it1: "rneg_compute_results_fut ?m obs' I (dn (1 :: 2)) back_index sats_seqs = (ss0, outp)"
    by (cases "rneg_compute_results_fut ?m obs' I (dn (1 :: 2)) back_index sats_seqs") auto
  have stval: "step (neg_until_op dn proj I obs attrs back_index sats_seqs) (TS tp tsv)
      = (List.maps (\<lambda>(w, is). map (\<lambda>j. oVal j
             (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)) is) outp
           @ range_claim (newly_until dn obs dn obs' I),
         neg_until_op dn proj I obs' attrs back_index ss0)"
    using it1 by (simp add: neg_until_op_TS Let_def case_prod_beta obs'd)
  have Meq: "M = neg_until_op dn proj I obs' attrs back_index ss0" using st stval by simp
  have outeq: "out = List.maps (\<lambda>(w, is). map (\<lambda>j. oVal j
                 (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)) is) outp
                 @ range_claim (newly_until dn obs dn obs' I)"
    using st stval by simp
  have ss0e: "ss0 = fst (rneg_compute_results_fut ?m obs' I (dn (1 :: 2)) back_index sats_seqs)"
    using it1 by simp
  have op: "outp = snd (rneg_compute_results_fut ?m obs' I (dn (1 :: 2)) back_index sats_seqs)"
    using it1 by simp
  have wf': "rwf_negi_gc Temporal.Future ?m dn ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs' attrs
               back_index ss0"
    unfolding ss0e
    by (rule rwf_negi_gc_rneg_compute_results_fut[OF wf obs'd notlit tslo tshi seqmax pseqmax mhull])
  have max': "sats_maximal_fut proj (absent (set_of (dn (1 :: 2))) ooov\<alpha>) ss0"
    unfolding ss0e
    by (rule sats_maximal_rneg_compute_results_fut_same[OF wf seqmax order_refl mhull])
  have base: "(\<lambda>(w, j). oVal j w) ` {(w, j). \<exists>is. (w, is) \<in> set outp \<and> j \<in> set is}
            = (\<lambda>(w, j). oVal j w) `
              (RNEGUNTIL I obs' attrs (set_of (dn (1 :: 2))) ooov\<alpha> ooov\<beta>
               - RNEGUNTIL I obs attrs (set_of (dn (1 :: 2))) ooov\<alpha> ooov\<beta>)"
    using rneg_compute_results_fut_out_gc[OF wf obs'd notlit tslo tshi seqmax pseqmax mhull
                                             exJ exFr exM]
    unfolding op[symmetric] maps_oVal_set[of "\<lambda>x. x"] .
  have PD: "{(w, j). \<exists>is. (w, is) \<in> set outp \<and> j \<in> set is}
          = (RNEGUNTIL I obs' attrs (set_of (dn (1 :: 2))) ooov\<alpha> ooov\<beta>
             - RNEGUNTIL I obs attrs (set_of (dn (1 :: 2))) ooov\<alpha> ooov\<beta>)"
    using base by (simp add: oVal_image_eq_iff)
  let ?vals = "List.maps (\<lambda>(w, is). map (\<lambda>j. oVal j
                 (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)) is) outp"
  have setout: "set ?vals = (\<lambda>(w, j). oVal j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)) `
        (RNEGUNTIL I obs' attrs (set_of (dn (1 :: 2))) ooov\<alpha> ooov\<beta>
         - RNEGUNTIL I obs attrs (set_of (dn (1 :: 2))) ooov\<alpha> ooov\<beta>)"
    unfolding maps_oVal_set PD ..
  have allval: "\<forall>x \<in> set ?vals. \<exists>j w. x = oVal j w"
    by (auto simp: maps_oVal_set)
  show ?thesis using Meq wf' max' outeq setout allval by blast
qed


section \<open>The beta claim, Future mode\<close>

text \<open>A claim on the beta channel touches neither the alpha completed set nor the observation
  sequence, so it emits no VERDICT and only collects.  It is no longer SILENT, though: a beta claim
  grows \<open>dn 2 = compl_set \<pi> \<beta>\<close>, which is the witness half of the window obligation,
  so it can complete time-points on its own and must announce them.  This is the one branch whose
  output changed from \<open>[]\<close> to a pure claim.  The floor also MOVES, because it is a
  \<^const>\<open>min\<close> over both channels, and that is the one place this differs from a no-op: the
  collector runs at the new floor and \<open>clean_up_temporal_fut_preserves_wf_negi_gc\<close> takes
  the invariant across it.

  The carrier swap on the invariant is done by rewriting, never by \<open>OF\<close>: \<open>?dn' 1\<close>
  is a higher-order pattern and a congruence lemma over it reports multiple unifiers.  Unfolding the
  definition and then \<open>d1\<close> makes the two bodies literally identical.\<close>

lemma neg_until_op_step_Cmp_beta:
  assumes wf:   "rwf_negi_gc Temporal.Future
                   (wm_until_op I obs (min (hull_of (dn (1 :: 2))) (hull_of (dn (2 :: 2)))) - 1)
                   dn ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs back_index sats_seqs"
      and sm:   "sats_maximal_fut proj (absent (set_of (dn (1 :: 2))) ooov\<alpha>) sats_seqs"
      and dn'd: "dn' = dn(2 := tps_insert_range lo hi (dn (2 :: 2)))"
      and st:   "step (neg_until_op dn proj I obs attrs back_index sats_seqs) (Cmp 2 lo hi)
                   = (out, M)"
  shows "\<exists>bi' ss'. M = neg_until_op dn' proj I obs attrs bi' ss' \<and>
     rwf_negi_gc Temporal.Future
       (wm_until_op I obs (min (hull_of (dn' (1 :: 2))) (hull_of (dn' (2 :: 2)))) - 1)
       dn' ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs bi' ss' \<and>
     sats_maximal_fut proj (absent (set_of (dn' (1 :: 2))) ooov\<alpha>) ss' \<and>
     out = range_claim (newly_until dn obs dn' obs I)"
proof -
  let ?L  = "min (hull_of (dn (1 :: 2))) (hull_of (dn (2 :: 2)))"
  let ?L' = "min (hull_of (dn' (1 :: 2))) (hull_of (dn' (2 :: 2)))"
  let ?m  = "wm_until_op I obs ?L - 1"
  let ?m' = "wm_until_op I obs ?L' - 1"
  have wfobs: "wf_obs_seq obs" using wf[unfolded rwf_negi_gc_Future_unfold] by blast
  have d1: "dn' (1 :: 2) = dn (1 :: 2)" unfolding dn'd by simp
  have sub2: "set_of (dn (2 :: 2)) \<subseteq> set_of (dn' (2 :: 2))" unfolding dn'd by simp
  have h2: "hull_of (dn (2 :: 2)) \<le> hull_of (dn' (2 :: 2))" by (rule hull_of_mono[OF sub2])
  have Lle: "?L \<le> ?L'" unfolding d1 by (rule min.mono[OF order_refl h2])
  have leC: "?m \<le> ?m'" by (rule diff_le_mono[OF wm_until_op_mono[OF wfobs Lle]])
  obtain bi'' ss'' where
    it2: "clean_up_temporal_fut_reach ?m' I obs back_index sats_seqs = (bi'', ss'')"
    by (cases "clean_up_temporal_fut_reach ?m' I obs back_index sats_seqs") auto
  have stval: "step (neg_until_op dn proj I obs attrs back_index sats_seqs) (Cmp 2 lo hi)
      = (range_claim (newly_until dn obs dn' obs I),
         neg_until_op dn' proj I obs attrs bi'' ss'')"
    using it2 by (simp add: neg_until_op_Cmp Let_def case_prod_beta dn'd)
  have Meq: "M = neg_until_op dn' proj I obs attrs bi'' ss''" using st stval by simp
  have outeq: "out = range_claim (newly_until dn obs dn' obs I)" using st stval by simp
  have wfd': "rwf_negi_gc Temporal.Future ?m dn' ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs
                back_index sats_seqs"
    unfolding rwf_negi_gc_def d1 using wf[unfolded rwf_negi_gc_def] .
  have wfC: "rwf_negi_gc Temporal.Future ?m' dn' ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs bi'' ss''"
    by (rule clean_up_temporal_fut_preserves_wf_negi_gc[OF wfd' it2[symmetric] leC])
  have sm': "sats_maximal_fut proj (absent (set_of (dn' (1 :: 2))) ooov\<alpha>) ss''"
    unfolding d1 by (rule clean_up_temporal_preserves_sats_maximal_fut[OF it2 sm])
  show ?thesis using Meq wfC sm' outeq by blast
qed

(*  NegUntil on the range wire: the BATCH THEOREM and the step obligation.

    Split out of NegUntil.thy at the batch-induction boundary, for the reason NegSinceBatch
    was split out of NegSince: a long sequential proof is one unit on the critical path, and
    isolating it lets it pipeline against the other range theories.

    THREE things distinguish this from neg_since_op_steps, and all three come from the frontier
    being DERIVED rather than read off the completed sets:

      1. The floor threaded is the OPERATOR's, wm_until_op I obs (min (hull 1) (hull 2)) - 1, so it
         reads the OBSERVATION SEQUENCE as well as the carrier.  A timestamp therefore moves it in
         principle, and wm_until_op_TS_stable is what says it does not in fact -- the insert lands
         at or above the joint floor, so it changes no approximate_ts BELOW the floor, which is the
         only place wm_until_op looks.
      2. A claim MOVES the floor, and the operator collects at the NEW one while recomputing at the
         OLD one.  clean_up_temporal_fut_preserves_wf_negi_gc takes le : m <= m' for exactly this.
      3. The alpha-claim branch needs NO timestamp exactness.  Its Past twin needs exFr; the Future
         output delta is driven by wmA instead, and wmA is derivable from monotonicity of
         wm_until_op.  So case 4 here is shorter than case 4 there.

    What is the SAME as NegSince, and is the reason this is not a transcription of until_op_steps:
    the verdict delta moves in THREE arguments, because an alpha claim widens the ABSENCE set.

    Per-event contributions the induction consumes, all in place:
      alpha verdict  -> neg_until_op_step_Val_max  (delta EMPTY, RNEGUNTIL_alpha_fresh_delta)
      beta verdict   -> neg_until_op_step_Val_max  (delta via insert_neg_beta_fut_out_gc)
      timestamp      -> neg_until_op_step_TS_max
      alpha claim    -> neg_until_op_step_Cmp_max
      beta claim     -> neg_until_op_step_Cmp_beta
*)

section \<open>The batch theorem and the step obligations\<close>

section \<open>The completion channel: the one freshness lemma the positive track did not need\<close>

text \<open>\<^bold>\<open>The derived view is \<^const>\<open>until_ok\<close> itself, unchanged.\<close>  The
  \<^const>\<open>NegUntil\<close> clause of \<^const>\<open>compl_set\<close> is character-identical to the
  \<^const>\<open>Until\<close> clause, because per-candidate decidedness is a statement about the
  CHILDREN and does not depend on the polarity with which the window conjunct enters the semantics.
  So the operator-side transcription is identical too, and this operator announces through
  \<^const>\<open>until_ok\<close>, \<^const>\<open>until_set\<close>, \<^const>\<open>newly_until\<close> and
  \<^const>\<open>range_claim\<close> (Until.thy, Since.thy) verbatim.  Defining a \<open>neg_until_ok\<close>
  twin would duplicate a dozen lemmas to say the same thing.  Nothing is stored: the view is computed
  from \<open>dn\<close> and \<open>obs\<close>, both of which this operator already carries, so
  \<open>wf_NegUntil\<close> (below) and \<open>rwf_negi_gc\<close> need no new conjunct.

  \<^bold>\<open>The horizon tier costs NOTHING here, and that is the Until lesson repeating.\<close>  A
  Future candidate lies ABOVE its anchor, so the joint prefix floor decides nothing by itself; what
  finishes a Future anchor is the \<open>\<tau>\<close>-adjusted horizon \<^const>\<open>wm_until_op\<close>.
  That function already exists (Until.thy), \<open>until_ok_below_horizon\<close> and
  \<open>until_set_below_horizon\<close> (Until.thy) are stated on a bare \<open>dn\<close>/\<open>obs\<close>
  pair and so apply to this operator as they stand, and -- the point -- \<^const>\<open>neg_until_op\<close>
  ALREADY COMPUTES \<^const>\<open>wm_until_op\<close> in both of its emitting branches, because it is the
  frontier its Future collector runs at.  So no new vocabulary, no new state, and no Neg-flavoured
  corollary: duplicating an already consumer-less statement would buy nothing.

  \<^bold>\<open>And an unbounded right endpoint needs no case split.\<close>  With
  \<open>right I = \<infinity>\<close> the specified set is empty, \<^const>\<open>until_set\<close>
  collapses with it through the bridge below, and \<^const>\<open>range_claim\<close> degenerates to the
  empty list on an empty delta by itself -- so the uniform transcription is already silent there and
  the operator never has to know why.  Nothing is landed for it.

  \<^bold>\<open>Three of the four freshness obligations are Until's, cited at a shifted alpha
  argument.\<close>  \<open>until_ok_frozen_beta\<close> and \<open>until_ok_frozen_TS\<close> (Until.thy)
  are stated at an ARBITRARY alpha argument \<open>A\<close>, so \<open>RNEGUNTIL_eq_UNTIL\<close>
  instantiates them at \<open>A := absent (set_of (dn 1)) ooov\<alpha>\<close> and they apply as they
  stand; the alpha-verdict branch owes nothing, because its verdict delta is EMPTY
  (\<open>RNEGUNTIL_alpha_fresh_eq\<close>).

  \<^bold>\<open>The fourth has no ancestor, and this is the one place the negation costs a lemma.\<close>
  The positive operator emits no verdict on a \<^const>\<open>Cmp\<close>, so it never has to freeze a
  completed time-point against a CLAIM; this one does, because an alpha claim widens the absence set
  and releases negated verdicts.  \<open>until_ok_frozen_alpha\<close> (Until.thy) is the wrong shape for
  it: that one freezes against the insertion of ONE tuple at an uncovered time-point, whereas here the
  alpha argument moves from \<open>absent D ooov\<alpha>\<close> to \<open>absent D' ooov\<alpha>\<close> with
  \<open>D \<subseteq> D'\<close>, an unbounded change.

  What replaces the freshness of the arriving tuple is AGREEMENT on the covered part: at a completed
  time-point every live window point is \<^const>\<open>covered\<close> on channel 1, and the two absence
  sets agree there whatever the claim did above.  The hypothesis is one-directional and does not even
  mention \<open>D \<subseteq> D'\<close> -- the widening enters only through the instance.  This is the
  Future twin of \<open>since_ok_frozen_alpha_agree\<close>  (NegSince.thy), with the window
  \<open>{m ..< j}\<close> in place of \<open>{j <.. m}\<close> and the candidate above the anchor rather
  than below it; like its Past twin it SUBSUMES \<open>until_ok_frozen_alpha\<close> (take
  \<open>A2 = insert (v, i) A\<close> at an uncovered \<open>i\<close>), which is recorded rather than
  acted on, since the specialised lemma has a live consumer in \<open>until_op_steps\<close>.\<close>

lemma until_ok_frozen_alpha_agree:
  assumes wfobs: "wf_obs_seq obs"
      and ok:    "until_ok dn obs I m"
      and down:  "\<And>u l. covered (dn 1) l \<Longrightarrow> (u, l) \<in> A2 \<Longrightarrow> (u, l) \<in> A"
      and new:   "(w, m) \<in> UNTIL I obs attrs A2 B"
      and nold:  "(w, m) \<notin> UNTIL I obs attrs A B"
  shows False
proof -
  from new obtain j where jm: "m \<le> j" and jb: "(w, j) \<in> B"
    and win: "\<forall>l \<in> {m ..< j}. (perm_tuple (attrs 2) (attrs 1) w, l) \<in> A2"
    and q: "tp_qualifies I obs m j" unfolding UNTIL_def by auto
  have nf: "\<not> tp_fails I obs m j" by (rule tp_qualifies_not_fails[OF wfobs q])
  have covw: "\<forall>l \<in> {m ..< j}. covered (dn 1) l" using ok jm nf unfolding until_ok_def by blast
  have winA: "\<forall>l \<in> {m ..< j}. (perm_tuple (attrs 2) (attrs 1) w, l) \<in> A"
  proof (intro ballI)
    fix l assume l: "l \<in> {m ..< j}"
    have c: "covered (dn 1) l" using covw l by blast
    have m2: "(perm_tuple (attrs 2) (attrs 1) w, l) \<in> A2" using win l by blast
    show "(perm_tuple (attrs 2) (attrs 1) w, l) \<in> A" by (rule down[OF c m2])
  qed
  have "(w, m) \<in> UNTIL I obs attrs A B" unfolding UNTIL_def using jm jb winA q by blast
  thus False using nold by simp
qed


section \<open>The batch theorem\<close>

text \<open>\<^bold>\<open>The emission-SHAPE conjunct is gone and the OUTPUT CONTRACT is in its
  place.\<close>  It used to stand in for both cheap \<open>step_ok\<close> conjuncts, and it is false now
  that three branches append an \<^const>\<open>oCmp\<close>.  What replaces it is what
  \<open>until_op_steps\<close> (Until.thy) carries: the ANNOUNCED set of the batch is exactly the delta
  of \<^const>\<open>until_set\<close> across it, and the batch is a legal token stream against the completed
  set it starts from.  The verdict conjuncts are untouched, because a claim carries no
  \<^const>\<open>oVal\<close> (\<open>no_oVal_range_claim\<close>).

  \<^bold>\<open>The one new hypothesis is \<^const>\<open>pinned_ins\<close>\<close>, taken for the same
  reason and discharged the same way as on the positive track: a completed time-point is dated, which
  neither \<^const>\<open>valid_inputs\<close> nor \<open>valid_ts\<close> says, and without it a timestamp
  could release a verdict INSIDE the set already announced.  It is derived at the unique call site by
  \<open>pinned_ins_no_TS\<close>, never assumed.

  \<^bold>\<open>Both \<^const>\<open>Cmp\<close> subcases now owe the contract, and the alpha one is the tight
  case.\<close>  A single alpha claim can settle a window point (releasing the negated verdict at
  \<open>i\<close>) and complete \<open>i\<close> in the SAME step, so the verdicts must precede the
  claim; the beta subcase, formerly trivially silent, now emits a claim with an empty verdict
  block.\<close>

lemma neg_until_op_steps:
  "rwf_negi_gc Temporal.Future
      (wm_until_op I obs (min (hull_of (dn 1)) (hull_of (dn 2))) - 1) dn
      ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs back_index sats_seqs
   \<and> sats_maximal_fut proj (absent (set_of (dn 1)) ooov\<alpha>) sats_seqs \<Longrightarrow>
   valid_inputs dn attrs is \<Longrightarrow>
   valid_ts obs is \<Longrightarrow>
   steps (neg_until_op dn proj I obs attrs back_index sats_seqs) is = (out, M) \<Longrightarrow>
   (\<forall>p < min (hull_of (dn 1)) (hull_of (dn 2)). \<exists>t. find (inside_tp p) obs = Some (Literal p t)) \<Longrightarrow>
   pinned_ins dn obs is \<Longrightarrow>
   (\<forall>p \<in> set_of (dn 1) \<union> set_of (dn 2). \<exists>t. find (inside_tp p) obs = Some (Literal p t)) \<Longrightarrow>
   announced out \<union> until_set dn obs I
     = until_set (final_dn dn is) (obs_after obs is) I \<and>
   valid_outputs (until_set dn obs I) (length (sane_union (attrs 1) (attrs 2))) out \<and>
   (\<exists>back_index' sats_seqs'.
      M = neg_until_op (final_dn dn is) proj I (obs_after obs is) attrs back_index' sats_seqs' \<and>
      rwf_negi_gc Temporal.Future
        (wm_until_op I (obs_after obs is)
           (min (hull_of (final_dn dn is 1)) (hull_of (final_dn dn is 2))) - 1) (final_dn dn is)
        (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is}) (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})
        \<alpha> \<beta> proj I (obs_after obs is) attrs back_index' sats_seqs' \<and>
      sats_maximal_fut proj
        (absent (set_of (final_dn dn is 1)) (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is}))
        sats_seqs' \<and>
      {(w, m). oVal m w \<in> set out}
        = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) `
          (RNEGUNTIL I (obs_after obs is) attrs (set_of (final_dn dn is 1))
             (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is}) (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})
           - RNEGUNTIL I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>) \<and>
      RNEGUNTIL I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>
        \<subseteq> RNEGUNTIL I (obs_after obs is) attrs (set_of (final_dn dn is 1))
             (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is}) (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is}))"
proof (induct dn attrs "is" arbitrary: out M ooov\<alpha> ooov\<beta> obs back_index sats_seqs
       rule: valid_inputs.induct)
  case (1 dn attrs)
  from "1.prems"(4) have o: "out = []" "M = neg_until_op dn proj I obs attrs back_index sats_seqs"
    by auto
  show ?case using o "1.prems"(1)
    by (auto intro!: exI[where x=back_index] exI[where x=sats_seqs])
next
  case (2 dn attrs k i v "is")
  let ?L = "min (hull_of (dn 1)) (hull_of (dn 2))"
  have wf2: "rwf_negi_gc Temporal.Future (wm_until_op I obs ?L - 1) dn
      ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs back_index sats_seqs" using "2.prems"(1) by simp
  have sm2: "sats_maximal_fut proj (absent (set_of (dn 1)) ooov\<alpha>) sats_seqs"
    using "2.prems"(1) by simp
  have wfobs: "wf_obs_seq obs" using wf2[unfolded rwf_negi_gc_Future_unfold] by blast
  from "2.prems"(2) have nc: "\<not> covered (dn k) i" and vis: "valid_inputs dn attrs is" by auto
  have ncset: "i \<notin> set_of (dn k)" using nc unfolding covered_def .
  from "2.prems"(3) have vts: "valid_ts obs is" by simp
  have wmle: "wm_until_op I obs ?L \<le> ?L" by (rule wm_until_op_le_arg[OF wfobs])
  have mlea: "wm_until_op I obs ?L - 1 \<le> hull_of (dn 1)"
    using wmle min.cobounded1[of "hull_of (dn 1)" "hull_of (dn 2)"] by linarith
  have mleb: "wm_until_op I obs ?L - 1 \<le> hull_of (dn 2)"
    using wmle min.cobounded2[of "hull_of (dn 1)" "hull_of (dn 2)"] by linarith
  text \<open>The frontier premise the Future beta branch pays with, in place of the Past's
    \<open>exFr\<close>: the arriving point lies at or above the joint floor, so every time-point the
    window can still reach from it lies at or above the frontier.\<close>
  have hk: "hull_of (dn k) \<le> i" by (rule not_covered_ge_hull[OF nc])
  have imin: "?L \<le> i"
  proof (cases "k = 1")
    case True thus ?thesis using hk by simp
  next
    case False
    hence "k = 2" by (rule not1_2_eq_2)
    thus ?thesis using hk by simp
  qed
  obtain out_v M_v where
    sv: "step (neg_until_op dn proj I obs attrs back_index sats_seqs) (Val k i v) = (out_v, M_v)"
    by fastforce
  from neg_until_op_step_Val_max[OF wf2 sm2 nc mlea mleb
         frontier_le_verdict_fut[OF wfobs imin] sv]
  obtain bi' ss' where Mv: "M_v = neg_until_op dn proj I obs attrs bi' ss'"
    and wf': "rwf_negi_gc Temporal.Future (wm_until_op I obs ?L - 1) dn
        (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
        (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>)
        \<alpha> \<beta> proj I obs attrs bi' ss'"
    and max': "sats_maximal_fut proj (absent (set_of (dn 1)) ooov\<alpha>) ss'"
    and outv: "set out_v = (\<lambda>(w, j). oVal j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)) `
        (if k = 1
         then RNEGUNTIL I obs attrs (set_of (dn 1)) (insert (v, i) ooov\<alpha>) ooov\<beta>
              - RNEGUNTIL I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>
         else RNEGUNTIL I obs attrs (set_of (dn 1)) ooov\<alpha> (insert (v, i) ooov\<beta>)
              - RNEGUNTIL I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>)"
    by blast
  have rabs_eq: "absent (set_of (dn 1)) (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
               = absent (set_of (dn 1)) ooov\<alpha>"
  proof (cases "k = 1")
    case True
    have n1: "i \<notin> set_of (dn 1)" using ncset True by simp
    show ?thesis using True n1 unfolding absent_def by auto
  next
    case False
    show ?thesis using False by simp
  qed
  have max'': "sats_maximal_fut proj
      (absent (set_of (dn 1)) (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)) ss'"
    unfolding rabs_eq by (rule max')
  obtain o_r M_r where sr: "steps (neg_until_op dn proj I obs attrs bi' ss') is = (o_r, M_r)"
    by fastforce
  have outM: "out = out_v @ o_r" "M = M_r"
    using "2.prems"(4) sv Mv sr unfolding steps_Cons by (auto simp: split_beta)
  have pinh: "pinned_dn dn obs" and pint: "pinned_ins dn obs is" using "2.prems"(6) by simp_all
  note IH = 2(1)[OF conjI[OF wf' max''] vis vts sr "2.prems"(5) pint]
  from IH have ann_r: "announced o_r \<union> until_set dn obs I
      = until_set (final_dn dn is) (obs_after obs is) I" by blast
  from IH have leg_r: "valid_outputs (until_set dn obs I)
      (length (sane_union (attrs 1) (attrs 2))) o_r" by blast
  from IH obtain bi'' ss'' where Mr_eq: "M_r = neg_until_op (final_dn dn is) proj I
        (obs_after obs is) attrs bi'' ss''"
    and wf_i: "rwf_negi_gc Temporal.Future
        (wm_until_op I (obs_after obs is)
           (min (hull_of (final_dn dn is 1)) (hull_of (final_dn dn is 2))) - 1) (final_dn dn is)
        ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is})
        ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). Val 2 m w \<in> set is})
        \<alpha> \<beta> proj I (obs_after obs is) attrs bi'' ss''"
    and sm_i: "sats_maximal_fut proj (absent (set_of (final_dn dn is 1))
        ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is})) ss''"
    and val_i: "{(w, m). oVal m w \<in> set o_r}
        = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) `
          (RNEGUNTIL I (obs_after obs is) attrs (set_of (final_dn dn is 1))
             ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is})
             ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). Val 2 m w \<in> set is})
           - RNEGUNTIL I obs attrs (set_of (dn 1))
               (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
               (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>))"
    and mono_i: "RNEGUNTIL I obs attrs (set_of (dn 1))
             (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
             (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>)
        \<subseteq> RNEGUNTIL I (obs_after obs is) attrs (set_of (final_dn dn is 1))
             ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is})
             ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). Val 2 m w \<in> set is})"
    by blast
  have union\<alpha>: "ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set (Val k i v # is)}
              = (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is}"
    by (cases "k = 1") auto
  have union\<beta>: "ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set (Val k i v # is)}
              = (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). Val 2 m w \<in> set is}"
    by (cases "k = 1") (auto dest!: not1_2_eq_2)
  have BsubA: "RNEGUNTIL I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>
             \<subseteq> RNEGUNTIL I obs attrs (set_of (dn 1))
                  (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
                  (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>)"
  proof (cases "k = 1")
    case True
    have n1: "i \<notin> set_of (dn 1)" using ncset True by simp
    have "RNEGUNTIL I obs attrs (set_of (dn 1)) (insert (v, i) ooov\<alpha>) ooov\<beta>
        = RNEGUNTIL I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>"
      by (rule RNEGUNTIL_alpha_fresh_eq[OF n1])
    thus ?thesis using True by simp
  next
    case False
    have sb: "ooov\<beta> \<subseteq> insert (v, i) ooov\<beta>" by blast
    have "RNEGUNTIL I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>
        \<subseteq> RNEGUNTIL I obs attrs (set_of (dn 1)) ooov\<alpha> (insert (v, i) ooov\<beta>)"
      by (rule RNEGUNTIL_mono_B[OF sb])
    thus ?thesis using False by simp
  qed
  have deltaeq: "(if k = 1
                  then RNEGUNTIL I obs attrs (set_of (dn 1)) (insert (v, i) ooov\<alpha>) ooov\<beta>
                       - RNEGUNTIL I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>
                  else RNEGUNTIL I obs attrs (set_of (dn 1)) ooov\<alpha> (insert (v, i) ooov\<beta>)
                       - RNEGUNTIL I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>)
                = RNEGUNTIL I obs attrs (set_of (dn 1))
                    (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
                    (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>)
                  - RNEGUNTIL I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>"
    by (cases "k = 1") auto
  have valout_v: "{(w, m). oVal m w \<in> set out_v}
      = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) `
        (RNEGUNTIL I obs attrs (set_of (dn 1))
           (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
           (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>)
         - RNEGUNTIL I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>)"
    unfolding outv deltaeq by (fastforce simp: image_iff split: prod.splits)
  have allv_v: "\<forall>x \<in> set out_v. \<exists>j w.
      x = oVal j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)"
    using outv by (auto simp: image_iff split: prod.splits)
  have telescope: "{(w, m). oVal m w \<in> set out}
      = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) `
        (RNEGUNTIL I (obs_after obs is) attrs (set_of (final_dn dn is 1))
           ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is})
           ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). Val 2 m w \<in> set is})
         - RNEGUNTIL I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>)"
  proof -
    have un: "(RNEGUNTIL I obs attrs (set_of (dn 1))
                 (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
                 (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>)
               - RNEGUNTIL I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>)
            \<union> (RNEGUNTIL I (obs_after obs is) attrs (set_of (final_dn dn is 1))
                 ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is})
                 ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). Val 2 m w \<in> set is})
               - RNEGUNTIL I obs attrs (set_of (dn 1))
                   (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
                   (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>))
            = RNEGUNTIL I (obs_after obs is) attrs (set_of (final_dn dn is 1))
                 ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is})
                 ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). Val 2 m w \<in> set is})
              - RNEGUNTIL I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>"
      using BsubA mono_i by blast
    have "{(w, m). oVal m w \<in> set out}
        = {(w, m). oVal m w \<in> set out_v} \<union> {(w, m). oVal m w \<in> set o_r}"
      unfolding outM(1) by auto
    also have "\<dots> = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) `
        ((RNEGUNTIL I obs attrs (set_of (dn 1))
            (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
            (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>)
          - RNEGUNTIL I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>)
         \<union> (RNEGUNTIL I (obs_after obs is) attrs (set_of (final_dn dn is 1))
              ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is})
              ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). Val 2 m w \<in> set is})
            - RNEGUNTIL I obs attrs (set_of (dn 1))
                (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
                (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>)))"
      by (simp only: valout_v val_i image_Un)
    finally show ?thesis unfolding un .
  qed
  have dnfin: "final_dn dn (Val k i v # is) = final_dn dn is" by simp
  have obsaf: "obs_after obs (Val k i v # is) = obs_after obs is" by simp
  text \<open>\<^bold>\<open>The fact branch announces nothing and freezes nothing out.\<close>  Neither
    \<open>dn\<close> nor \<open>obs\<close> moves, so \<^const>\<open>until_set\<close> is unchanged and the
    whole completion obligation is the tail's.  What the branch owes is FRESHNESS, and the alpha
    channel owes even less than that: its verdict delta is EMPTY, so there is no token to be fresh.
    On the beta channel the argument is Until's, cited through \<open>RNEGUNTIL_eq_UNTIL\<close> at the
    absence set -- a new cell must use the arriving tuple at its WITNESS, and that position is
    \<^const>\<open>covered\<close> on channel 2 at a completed time-point while a legal
    \<^const>\<open>Val\<close> lands only where the channel is uncovered.  Note the Future candidate lies
    ABOVE the anchor, which is what makes the witness reachable at all.\<close>
  have annv: "announced out_v = {}" by (rule announced_oVal_shape[OF allv_v])
  have freshv: "j \<notin> until_set dn obs I" if oj: "oVal j u \<in> set out_v" for j u
  proof
    assume "j \<in> until_set dn obs I"
    hence ok: "until_ok dn obs I j" unfolding until_set_def by simp
    from oj outv obtain w where
      wD: "(w, j) \<in> (if k = 1
              then RNEGUNTIL I obs attrs (set_of (dn 1)) (insert (v, i) ooov\<alpha>) ooov\<beta>
                   - RNEGUNTIL I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>
              else RNEGUNTIL I obs attrs (set_of (dn 1)) ooov\<alpha> (insert (v, i) ooov\<beta>)
                   - RNEGUNTIL I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>)"
      by (auto simp: image_iff split: prod.splits)
    show False
    proof (cases "k = 1")
      case True
      have n1: "i \<notin> set_of (dn 1)" using ncset True by simp
      have eqa: "RNEGUNTIL I obs attrs (set_of (dn 1)) (insert (v, i) ooov\<alpha>) ooov\<beta>
               = RNEGUNTIL I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>"
        by (rule RNEGUNTIL_alpha_fresh_eq[OF n1])
      show ?thesis using wD True unfolding eqa by simp
    next
      case False
      hence k2: "k = 2" by (rule not1_2_eq_2)
      have nc2: "\<not> covered (dn 2) i" using nc k2 by simp
      have n1: "(w, j) \<in> UNTIL I obs attrs (absent (set_of (dn 1)) ooov\<alpha>)
                             (insert (v, i) ooov\<beta>)"
        using wD False by (simp add: RNEGUNTIL_eq_UNTIL)
      have n2: "(w, j) \<notin> UNTIL I obs attrs (absent (set_of (dn 1)) ooov\<alpha>) ooov\<beta>"
        using wD False by (simp add: RNEGUNTIL_eq_UNTIL)
      show ?thesis by (rule until_ok_frozen_beta[OF ok wfobs nc2 n1 n2])
    qed
  qed
  have lenv: "length u = length (sane_union (attrs 1) (attrs 2))"
    if oj: "oVal j u \<in> set out_v" for j u
  proof -
    obtain j' w where "oVal j u = oVal j' (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)"
      using allv_v oj by blast
    thus ?thesis by simp
  qed
  have novs: "oCmp lo' hi' \<notin> set out_v" for lo' hi' using allv_v by force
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
    show "\<exists>back_index' sats_seqs'.
       M = neg_until_op (final_dn dn is) proj I (obs_after obs is) attrs back_index' sats_seqs' \<and>
       rwf_negi_gc Temporal.Future
         (wm_until_op I (obs_after obs is)
            (min (hull_of (final_dn dn is 1)) (hull_of (final_dn dn is 2))) - 1) (final_dn dn is)
         ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is})
         ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). Val 2 m w \<in> set is})
         \<alpha> \<beta> proj I (obs_after obs is) attrs back_index' sats_seqs' \<and>
       sats_maximal_fut proj (absent (set_of (final_dn dn is 1))
         ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is}))
         sats_seqs' \<and>
       {(w, m). oVal m w \<in> set out}
         = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) `
           (RNEGUNTIL I (obs_after obs is) attrs (set_of (final_dn dn is 1))
              ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is})
              ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). Val 2 m w \<in> set is})
            - RNEGUNTIL I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>) \<and>
       RNEGUNTIL I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>
         \<subseteq> RNEGUNTIL I (obs_after obs is) attrs (set_of (final_dn dn is 1))
              ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is})
              ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). Val 2 m w \<in> set is})"
    proof (intro exI[where x=bi''] exI[where x=ss''] conjI)
      show "M = neg_until_op (final_dn dn is) proj I (obs_after obs is) attrs bi'' ss''"
        unfolding outM(2) by (rule Mr_eq)
      show "rwf_negi_gc Temporal.Future
         (wm_until_op I (obs_after obs is)
            (min (hull_of (final_dn dn is 1)) (hull_of (final_dn dn is 2))) - 1) (final_dn dn is)
         ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is})
         ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). Val 2 m w \<in> set is})
         \<alpha> \<beta> proj I (obs_after obs is) attrs bi'' ss''"
        by (rule wf_i)
      show "sats_maximal_fut proj (absent (set_of (final_dn dn is 1))
         ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is})) ss''"
        by (rule sm_i)
      show "{(w, m). oVal m w \<in> set out}
         = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) `
           (RNEGUNTIL I (obs_after obs is) attrs (set_of (final_dn dn is 1))
              ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is})
              ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). Val 2 m w \<in> set is})
            - RNEGUNTIL I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>)"
        by (rule telescope)
      show "RNEGUNTIL I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>
         \<subseteq> RNEGUNTIL I (obs_after obs is) attrs (set_of (final_dn dn is 1))
              ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). Val 1 m w \<in> set is})
              ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). Val 2 m w \<in> set is})"
        by (rule subset_trans[OF BsubA mono_i])
    qed
  qed
next
  case (3 dn attrs tp t "is")
  define obs' where "obs' = insert_into_obsseq tp t obs"
  let ?L = "min (hull_of (dn 1)) (hull_of (dn 2))"
  have wf3: "rwf_negi_gc Temporal.Future (wm_until_op I obs ?L - 1) dn
      ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs back_index sats_seqs" using "3.prems"(1) by simp
  have sm3: "sats_maximal_fut proj (absent (set_of (dn 1)) ooov\<alpha>) sats_seqs"
    using "3.prems"(1) by simp
  have wfobs: "wf_obs_seq obs" using wf3[unfolded rwf_negi_gc_Future_unfold] by blast
  have wmle: "wm_until_op I obs ?L \<le> ?L" by (rule wm_until_op_le_arg[OF wfobs])
  from "3.prems"(2) have vis: "valid_inputs dn attrs is" by simp
  from "3.prems"(3) have notlit: "\<And>u. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp u"
    and tslo: "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> t"
    and tshi: "enat t \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
    and vts': "valid_ts obs' is" by (simp_all add: obs'_def)
  have tpc: "?L \<le> tp"
  proof (rule ccontr)
    assume "\<not> ?L \<le> tp"
    hence "tp < hull_of (dn 1)" by simp
    hence "covered (dn 1) tp" by (rule covered_hull)
    hence "tp \<in> set_of (dn 1) \<union> set_of (dn 2)" unfolding covered_def by blast
    then obtain u where fu: "find (inside_tp tp) obs = Some (Literal tp u)"
      using "3.prems"(7) by blast
    have "obs ! (find_index_obs tp compare_tp obs) = Literal tp u"
      using fu wf_obs_seq_find[OF wfobs, of tp] find_index_obs_cover[OF wfobs, of tp] by simp
    thus False using notlit by blast
  qed

  text \<open>The three exactness side conditions the Future output delta takes, derived exactly as in
    \<open>until_op_steps\<close>  (Until.thy): below the joint floor every time-point carries a
    \<^const>\<open>Literal\<close>, and the third one reduces to that because the frontier is the LEAST
    index passing the \<^const>\<open>wm_until_op\<close> test, so its predecessor fails it and failing it
    pins such a time-point below the floor.\<close>
  have exJ: "\<And>j. j < wm_until_op I obs ?L - 1 \<Longrightarrow>
      snd (approximate_ts j obs) = enat (fst (approximate_ts j obs))"
  proof -
    fix j assume "j < wm_until_op I obs ?L - 1"
    hence "j < ?L" using wmle by linarith
    thus "snd (approximate_ts j obs) = enat (fst (approximate_ts j obs))"
      by (rule Until.compl_imp_exact[OF "3.prems"(5)])
  qed
  have exFr: "0 < wm_until_op I obs ?L - 1 \<Longrightarrow>
      snd (approximate_ts (wm_until_op I obs ?L - 1) obs)
        = enat (fst (approximate_ts (wm_until_op I obs ?L - 1) obs))"
  proof -
    assume "0 < wm_until_op I obs ?L - 1"
    hence "wm_until_op I obs ?L - 1 < ?L" using wmle by linarith
    thus ?thesis by (rule Until.compl_imp_exact[OF "3.prems"(5)])
  qed
  have exM: "0 < wm_until_op I obs ?L - 1 \<Longrightarrow>
      (\<And>p. enat (fst (approximate_ts p obs))
              \<le> enat (fst (approximate_ts (wm_until_op I obs ?L - 1) obs)) + right I \<Longrightarrow>
            snd (approximate_ts p obs) = enat (fst (approximate_ts p obs)))"
  proof -
    assume pos: "0 < wm_until_op I obs ?L - 1"
    have notin: "wm_until_op I obs ?L - 1
        \<notin> {i. \<forall>l < ?L. enat (fst (approximate_ts l obs)) \<le> snd (approximate_ts i obs) + right I}"
    proof
      assume a: "wm_until_op I obs ?L - 1
          \<in> {i. \<forall>l < ?L. enat (fst (approximate_ts l obs)) \<le> snd (approximate_ts i obs) + right I}"
      have le1: "Inf {i. \<forall>l < ?L. enat (fst (approximate_ts l obs))
                            \<le> snd (approximate_ts i obs) + right I}
               \<le> wm_until_op I obs ?L - 1"
        by (rule wellorder_Inf_le1[OF a])
      have "wm_until_op I obs ?L \<le> wm_until_op I obs ?L - 1"
        using le1 by (simp add: wm_until_op_def)
      thus False using pos by linarith
    qed
    from notin obtain l0 where l0lt: "l0 < ?L"
      and l0gt: "\<not> (enat (fst (approximate_ts l0 obs))
                     \<le> snd (approximate_ts (wm_until_op I obs ?L - 1) obs) + right I)"
      by blast
    fix p assume hp: "enat (fst (approximate_ts p obs))
        \<le> enat (fst (approximate_ts (wm_until_op I obs ?L - 1) obs)) + right I"
    have lohi: "enat (fst (approximate_ts (wm_until_op I obs ?L - 1) obs))
              \<le> snd (approximate_ts (wm_until_op I obs ?L - 1) obs)"
      by (rule approximate_ts_lo_le_hi[OF wfobs])
    have chain: "enat (fst (approximate_ts p obs)) < enat (fst (approximate_ts l0 obs))"
    proof -
      have s1: "enat (fst (approximate_ts (wm_until_op I obs ?L - 1) obs)) + right I
              \<le> snd (approximate_ts (wm_until_op I obs ?L - 1) obs) + right I"
        using lohi by (rule add_right_mono)
      have s2: "enat (fst (approximate_ts p obs))
              \<le> snd (approximate_ts (wm_until_op I obs ?L - 1) obs) + right I"
        using hp s1 by (rule order_trans)
      have s3: "snd (approximate_ts (wm_until_op I obs ?L - 1) obs) + right I
              < enat (fst (approximate_ts l0 obs))"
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
    have "p < ?L" using plt l0lt by (rule less_trans)
    thus "snd (approximate_ts p obs) = enat (fst (approximate_ts p obs))"
      by (rule Until.compl_imp_exact[OF "3.prems"(5)])
  qed
  obtain out_t M_t where
    sv: "step (neg_until_op dn proj I obs attrs back_index sats_seqs) (TS tp t) = (out_t, M_t)"
    by fastforce
  from neg_until_op_step_TS_max[OF wf3 sm3 obs'_def notlit tslo tshi exJ exFr exM sv]
  obtain bi_t ss_t vals_t where Mt: "M_t = neg_until_op dn proj I obs' attrs bi_t ss_t"
    and wf'o: "rwf_negi_gc Temporal.Future (wm_until_op I obs ?L - 1) dn
        ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs' attrs bi_t ss_t"
    and sm_t: "sats_maximal_fut proj (absent (set_of (dn 1)) ooov\<alpha>) ss_t"
    and outdec: "out_t = vals_t @ range_claim (newly_until dn obs dn obs' I)"
    and outt: "set vals_t = (\<lambda>(w, j). oVal j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)) `
        (RNEGUNTIL I obs' attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>
         - RNEGUNTIL I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>)"
    by blast
  text \<open>\<^bold>\<open>The derived frontier is STABLE across the insert\<close>, and this is the step the
    Past track does not have: the invariant comes back at the OLD frontier and the induction
    hypothesis expects the frontier computed from the NEW sequence.  They agree because the insert
    lands at or above the joint floor, so it changes no \<^const>\<open>approximate_ts\<close> BELOW the
    floor, and \<^const>\<open>wm_until_op\<close> reads the sequence only there.\<close>
  have preqc: "\<And>p. p < ?L \<Longrightarrow> approximate_ts p obs' = approximate_ts p obs"
  proof -
    fix p assume pw: "p < ?L"
    have exact: "snd (approximate_ts p obs) = enat (fst (approximate_ts p obs))"
      by (rule Until.compl_imp_exact[OF "3.prems"(5) pw])
    show "approximate_ts p obs' = approximate_ts p obs"
      unfolding obs'_def by (rule approximate_ts_insert_exact[OF wfobs notlit tslo tshi exact])
  qed
  have stab: "wm_until_op I obs ?L = wm_until_op I obs' ?L"
  proof (cases "?L = 0")
    case True thus ?thesis by (simp add: wm_until_op_def)
  next
    case False hence pos: "0 < ?L" by simp
    show ?thesis by (rule wm_until_op_TS_stable[OF wfobs preqc pos])
  qed
  have wf': "rwf_negi_gc Temporal.Future (wm_until_op I obs' ?L - 1) dn
      ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs' attrs bi_t ss_t"
    using wf'o stab by simp
  have complTS: "\<forall>p < ?L. \<exists>u. find (inside_tp p) obs' = Some (Literal p u)"
  proof (cases "tp = 0")
    case True
    have "?L = 0" using tpc True by simp
    thus ?thesis by simp
  next
    case False
    show ?thesis
    proof (intro allI impI)
      fix p assume pm: "p < ?L"
      then obtain u where lit: "find (inside_tp p) obs = Some (Literal p u)"
        using "3.prems"(5) by blast
      have "find (inside_tp p) obs' = Some (Literal p u)"
        unfolding obs'_def by (rule insert_preserves_lit_cover[OF wfobs notlit tslo tshi False lit])
      thus "\<exists>u. find (inside_tp p) obs' = Some (Literal p u)" by blast
    qed
  qed
  obtain o_r M_r where sr: "steps (neg_until_op dn proj I obs' attrs bi_t ss_t) is = (o_r, M_r)"
    by fastforce
  have outM: "out = out_t @ o_r" "M = M_r"
    using "3.prems"(4) sv Mt sr unfolding steps_Cons by (auto simp: split_beta)
  have pinh: "pinned_dn dn obs" and pint: "pinned_ins dn obs' is"
    using "3.prems"(6) by (simp_all add: obs'_def)
  text \<open>A literal already standing at a decided time-point survives the insertion, whatever
    time-point the new stamp lands on, so the set-form coverage carries over verbatim.\<close>
  have complS': "\<forall>p \<in> set_of (dn 1) \<union> set_of (dn 2). \<exists>u. find (inside_tp p) obs' = Some (Literal p u)"
  proof
    fix p assume "p \<in> set_of (dn 1) \<union> set_of (dn 2)"
    then obtain u where lp: "find (inside_tp p) obs = Some (Literal p u)"
      using "3.prems"(7) by blast
    have "find (inside_tp p) obs' = Some (Literal p u)"
      unfolding obs'_def by (rule insert_preserves_lit_cover_gen[OF wfobs notlit tslo tshi lp])
    thus "\<exists>u. find (inside_tp p) obs' = Some (Literal p u)" by blast
  qed
  note IH = 3(1)[OF conjI[OF wf' sm_t] vis vts' sr complTS pint complS']
  from IH have ann_r: "announced o_r \<union> until_set dn obs' I
      = until_set (final_dn dn is) (obs_after obs' is) I" by blast
  from IH have leg_r: "valid_outputs (until_set dn obs' I)
      (length (sane_union (attrs 1) (attrs 2))) o_r" by blast
  from IH obtain bi'' ss'' where Mr_eq: "M_r = neg_until_op (final_dn dn is) proj I
        (obs_after obs' is) attrs bi'' ss''"
    and wf_i: "rwf_negi_gc Temporal.Future
        (wm_until_op I (obs_after obs' is)
           (min (hull_of (final_dn dn is 1)) (hull_of (final_dn dn is 2))) - 1) (final_dn dn is)
        (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is}) (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})
        \<alpha> \<beta> proj I (obs_after obs' is) attrs bi'' ss''"
    and sm_i: "sats_maximal_fut proj (absent (set_of (final_dn dn is 1))
        (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is})) ss''"
    and val_i: "{(w, m). oVal m w \<in> set o_r}
        = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) `
          (RNEGUNTIL I (obs_after obs' is) attrs (set_of (final_dn dn is 1))
             (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is}) (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})
           - RNEGUNTIL I obs' attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>)"
    and mono_i: "RNEGUNTIL I obs' attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>
        \<subseteq> RNEGUNTIL I (obs_after obs' is) attrs (set_of (final_dn dn is 1))
             (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is}) (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})"
    by blast
  have BsubA: "RNEGUNTIL I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>
             \<subseteq> RNEGUNTIL I obs' attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>"
    unfolding RNEGUNTIL_eq_UNTIL obs'_def by (rule UNTIL_obs_mono[OF wfobs notlit tslo tshi])
  have valset: "{(w, m). Val 1 m w \<in> set (TS tp t # is)} = {(w, m). Val 1 m w \<in> set is}"
               "{(w, m). Val 2 m w \<in> set (TS tp t # is)} = {(w, m). Val 2 m w \<in> set is}" by auto
  have dnfin: "final_dn dn (TS tp t # is) = final_dn dn is" by simp
  have obsafter: "obs_after obs (TS tp t # is) = obs_after obs' is" by (simp add: obs'_def)
  have oval_t: "{(w, m). oVal m w \<in> set out_t} = {(w, m). oVal m w \<in> set vals_t}"
    unfolding outdec using no_oVal_range_claim by auto
  have valout_t: "{(w, m). oVal m w \<in> set out_t}
      = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) `
        (RNEGUNTIL I obs' attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>
         - RNEGUNTIL I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>)"
    unfolding oval_t outt by (fastforce simp: image_iff split: prod.splits)
  have allv_t: "\<forall>x \<in> set vals_t. \<exists>j w.
      x = oVal j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)"
    using outt by (auto simp: image_iff split: prod.splits)
  have telescope: "{(w, m). oVal m w \<in> set out}
      = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) `
        (RNEGUNTIL I (obs_after obs' is) attrs (set_of (final_dn dn is 1))
           (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is}) (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})
         - RNEGUNTIL I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>)"
  proof -
    have un: "(RNEGUNTIL I obs' attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>
               - RNEGUNTIL I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>)
            \<union> (RNEGUNTIL I (obs_after obs' is) attrs (set_of (final_dn dn is 1))
                 (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is})
                 (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})
               - RNEGUNTIL I obs' attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>)
            = RNEGUNTIL I (obs_after obs' is) attrs (set_of (final_dn dn is 1))
                 (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is})
                 (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})
              - RNEGUNTIL I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>"
      using BsubA mono_i by blast
    have "{(w, m). oVal m w \<in> set out}
        = {(w, m). oVal m w \<in> set out_t} \<union> {(w, m). oVal m w \<in> set o_r}"
      unfolding outM(1) by auto
    also have "\<dots> = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) `
        ((RNEGUNTIL I obs' attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>
          - RNEGUNTIL I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>)
         \<union> (RNEGUNTIL I (obs_after obs' is) attrs (set_of (final_dn dn is 1))
              (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is})
              (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})
            - RNEGUNTIL I obs' attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>))"
      by (simp only: valout_t val_i image_Un)
    finally show ?thesis unfolding un .
  qed
  text \<open>\<^bold>\<open>A timestamp is a COMPLETION event here too, and in the Future direction it is
    the ONLY event that can finish an anchor at all.\<close>  It narrows every admissible box, so
    \<^const>\<open>tp_fails\<close> can only become more true, live candidates are retired and the
    completed set grows; a recorded timestamp far enough ABOVE the anchor retires the entire infinite
    candidate suffix in one step.  The verdicts it releases go out FIRST and the claim last, and the
    freshness of those verdicts against the OLD completed set is the pinnedness argument, cited from
    the positive track at the absence set: at an already completed time-point both the point and each
    of its live candidates are dated, so the window test was decided before the timestamp arrived and
    the cell was already there.\<close>
  have narrow: "\<And>p. fst (approximate_ts p obs) \<le> fst (approximate_ts p obs')
                   \<and> snd (approximate_ts p obs') \<le> snd (approximate_ts p obs)"
    unfolding obs'_def by (rule approximate_ts_insert_narrow[OF wfobs notlit tslo tshi])
  have wfobs': "wf_obs_seq obs'"
    unfolding obs'_def by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  have monoS: "until_set dn obs I \<subseteq> until_set dn obs' I" by (rule until_set_mono_obs[OF narrow])
  have annt: "announced out_t = newly_until dn obs dn obs' I"
    unfolding outdec announced_append announced_oVal_shape[OF allv_t]
      announced_range_claim[OF newly_until_finite] by simp
  have step1: "announced out_t \<union> until_set dn obs I = until_set dn obs' I"
    unfolding annt by (rule newly_until_union[OF monoS])
  have fresht: "j \<notin> until_set dn obs I" if oj: "oVal j u \<in> set vals_t" for j u
  proof
    assume "j \<in> until_set dn obs I"
    hence ok: "until_ok dn obs I j" unfolding until_set_def by simp
    from oj outt obtain w where
      wD: "(w, j) \<in> RNEGUNTIL I obs' attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>
                    - RNEGUNTIL I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>"
      by (auto simp: image_iff split: prod.splits)
    have n1: "(w, j) \<in> UNTIL I obs' attrs (absent (set_of (dn 1)) ooov\<alpha>) ooov\<beta>"
      using wD by (simp add: RNEGUNTIL_eq_UNTIL)
    have n2: "(w, j) \<notin> UNTIL I obs attrs (absent (set_of (dn 1)) ooov\<alpha>) ooov\<beta>"
      using wD by (simp add: RNEGUNTIL_eq_UNTIL)
    show False by (rule until_ok_frozen_TS[OF wfobs' narrow pinh ok n1 n2])
  qed
  have lent: "length u = length (sane_union (attrs 1) (attrs 2))"
    if oj: "oVal j u \<in> set vals_t" for j u
  proof -
    obtain j' w where "oVal j u = oVal j' (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)"
      using allv_t oj by blast
    thus ?thesis by simp
  qed
  have novt: "oCmp lo' hi' \<notin> set vals_t" for lo' hi' using allv_t by force
  have valsct: "\<And>j u. oVal j u \<in> set vals_t \<Longrightarrow>
      j \<notin> until_set dn obs I \<and> length u = length (sane_union (attrs 1) (attrs 2))"
    using fresht lent by blast
  show ?case
    unfolding valset dnfin obsafter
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
                  (range_claim (newly_until dn obs dn obs' I) @ o_r)"
        by (rule range_claim_legal[OF newly_until_finite newly_until_fresh r1])
      have "valid_outputs (until_set dn obs I) (length (sane_union (attrs 1) (attrs 2)))
              (vals_t @ (range_claim (newly_until dn obs dn obs' I) @ o_r))"
        by (rule valid_outputs_Val_block[OF r2 valsct novt])
      thus ?thesis unfolding outM(1) outdec by simp
    qed
    show "\<exists>back_index' sats_seqs'.
       M = neg_until_op (final_dn dn is) proj I (obs_after obs' is) attrs back_index' sats_seqs' \<and>
       rwf_negi_gc Temporal.Future
         (wm_until_op I (obs_after obs' is)
            (min (hull_of (final_dn dn is 1)) (hull_of (final_dn dn is 2))) - 1) (final_dn dn is)
         (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is}) (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})
         \<alpha> \<beta> proj I (obs_after obs' is) attrs back_index' sats_seqs' \<and>
       sats_maximal_fut proj (absent (set_of (final_dn dn is 1))
         (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is})) sats_seqs' \<and>
       {(w, m). oVal m w \<in> set out}
         = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) `
           (RNEGUNTIL I (obs_after obs' is) attrs (set_of (final_dn dn is 1))
              (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is}) (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})
            - RNEGUNTIL I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>) \<and>
       RNEGUNTIL I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>
         \<subseteq> RNEGUNTIL I (obs_after obs' is) attrs (set_of (final_dn dn is 1))
              (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is}) (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})"
    proof (intro exI[where x=bi''] exI[where x=ss''] conjI)
      show "M = neg_until_op (final_dn dn is) proj I (obs_after obs' is) attrs bi'' ss''"
        unfolding outM(2) by (rule Mr_eq)
      show "rwf_negi_gc Temporal.Future
         (wm_until_op I (obs_after obs' is)
            (min (hull_of (final_dn dn is 1)) (hull_of (final_dn dn is 2))) - 1) (final_dn dn is)
         (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is}) (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})
         \<alpha> \<beta> proj I (obs_after obs' is) attrs bi'' ss''"
        by (rule wf_i)
      show "sats_maximal_fut proj (absent (set_of (final_dn dn is 1))
         (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is})) ss''"
        by (rule sm_i)
      show "{(w, m). oVal m w \<in> set out}
         = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) `
           (RNEGUNTIL I (obs_after obs' is) attrs (set_of (final_dn dn is 1))
              (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is}) (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})
            - RNEGUNTIL I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>)"
        by (rule telescope)
      show "RNEGUNTIL I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>
         \<subseteq> RNEGUNTIL I (obs_after obs' is) attrs (set_of (final_dn dn is 1))
              (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is}) (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})"
        by (rule subset_trans[OF BsubA mono_i])
    qed
  qed
next
  case (4 dn attrs k lo hi "is")
  let ?dn2 = "dn(k := tps_insert_range lo hi (dn k))"
  have wf4: "rwf_negi_gc Temporal.Future
      (wm_until_op I obs (min (hull_of (dn 1)) (hull_of (dn 2))) - 1) dn
      ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs back_index sats_seqs" using "4.prems"(1) by simp
  have sm4: "sats_maximal_fut proj (absent (set_of (dn 1)) ooov\<alpha>) sats_seqs"
    using "4.prems"(1) by simp
  have wfobs4: "wf_obs_seq obs" using wf4[unfolded rwf_negi_gc_Future_unfold] by blast
  from "4.prems"(2) have vis: "valid_inputs ?dn2 attrs is" by simp
  from "4.prems"(3) have hulllit: "\<forall>p < hull_of (tps_insert_range lo hi (dn k)).
      \<exists>u. find (inside_tp p) obs = Some (Literal p u)" and vts': "valid_ts ?dn2 obs is"
    by simp_all
  have le: "min (hull_of (?dn2 1)) (hull_of (?dn2 2)) \<le> hull_of (tps_insert_range lo hi (dn k))"
  proof (cases "k = 1")
    case True
    have b1: "min (hull_of (?dn2 1)) (hull_of (?dn2 2)) \<le> hull_of (?dn2 1)" by (rule min.cobounded1)
    have e1: "hull_of (?dn2 1) = hull_of (tps_insert_range lo hi (dn k))" using True by simp
    show ?thesis using b1 e1 by simp
  next
    case False
    hence k2: "k = 2" by (rule not1_2_eq_2)
    have b2: "min (hull_of (?dn2 1)) (hull_of (?dn2 2)) \<le> hull_of (?dn2 2)" by (rule min.cobounded2)
    have e2: "hull_of (?dn2 2) = hull_of (tps_insert_range lo hi (dn k))" using k2 by simp
    show ?thesis using b2 e2 by simp
  qed
  have complC: "\<forall>p < min (hull_of (?dn2 1)) (hull_of (?dn2 2)).
      \<exists>u. find (inside_tp p) obs = Some (Literal p u)"
  proof (intro allI impI)
    fix p assume pm: "p < min (hull_of (?dn2 1)) (hull_of (?dn2 2))"
    have "p < hull_of (tps_insert_range lo hi (dn k))" using pm le by linarith
    thus "\<exists>u. find (inside_tp p) obs = Some (Literal p u)" using hulllit by blast
  qed
  have dnfin: "final_dn dn (Cmp k lo hi # is) = final_dn ?dn2 is" by simp
  have valset: "{(w, m). Val 1 m w \<in> set (Cmp k lo hi # is)} = {(w, m). Val 1 m w \<in> set is}"
               "{(w, m). Val 2 m w \<in> set (Cmp k lo hi # is)} = {(w, m). Val 2 m w \<in> set is}"
    by auto
  have obsafter: "obs_after obs (Cmp k lo hi # is) = obs_after obs is" by simp
  have pinh: "pinned_dn dn obs" and pint: "pinned_ins ?dn2 obs is" using "4.prems"(6) by simp_all
  text \<open>The claim grows one channel's completed set and leaves the other alone, so the completed
    set of the whole operator only grows.  Both subcases need it, and it is the SAME fact in both:
    \<^const>\<open>until_ok\<close> is monotone in each channel separately, and the claim's channel is
    the only one that moves.\<close>
  have monoS: "until_set dn obs I \<subseteq> until_set ?dn2 obs I"
    by (rule until_set_mono_dn[OF set_of_fun_upd_mono set_of_fun_upd_mono])
  have eqU: "until_set dn obs I \<union> newly_until dn obs ?dn2 obs I = until_set ?dn2 obs I"
    using newly_until_union[OF monoS] by blast
  obtain out_c M_c where sc: "step (neg_until_op dn proj I obs attrs back_index sats_seqs)
      (Cmp k lo hi) = (out_c, M_c)" by fastforce
  text \<open>\<^bold>\<open>The channel split.\<close>  A claim on the ALPHA channel widens the absence set and
    is the operator's only emitting completion; a claim on the beta channel only collects.  The two
    subcases use two different step lemmas, and only the first has a non-empty verdict delta to
    telescope.\<close>
  show ?case
  proof (cases "k = 1")
    case True
    have dn'eq: "?dn2 = dn(1 := tps_insert_range lo hi (dn 1))" using True by simp
    have sc1: "step (neg_until_op dn proj I obs attrs back_index sats_seqs) (Cmp 1 lo hi)
             = (out_c, M_c)" using sc True by simp
    from neg_until_op_step_Cmp_max[OF wf4 sm4 dn'eq sc1]
    obtain bi_c ss_c vals_c where Mc: "M_c = neg_until_op ?dn2 proj I obs attrs bi_c ss_c"
      and wfc: "rwf_negi_gc Temporal.Future
          (wm_until_op I obs (min (hull_of (?dn2 1)) (hull_of (?dn2 2))) - 1) ?dn2
          ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs bi_c ss_c"
      and smc: "sats_maximal_fut proj (absent (set_of (?dn2 1)) ooov\<alpha>) ss_c"
      and outdec: "out_c = vals_c @ range_claim (newly_until dn obs ?dn2 obs I)"
      and outc: "set vals_c
          = (\<lambda>(w, j). oVal j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)) `
            (RNEGUNTIL I obs attrs (set_of (?dn2 1)) ooov\<alpha> ooov\<beta>
             - RNEGUNTIL I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>)"
      by blast
    obtain o_r M_r where sr: "steps (neg_until_op ?dn2 proj I obs attrs bi_c ss_c) is = (o_r, M_r)"
      by fastforce
    have outM: "out = out_c @ o_r" "M = M_r"
      using "4.prems"(4) sc Mc sr unfolding steps_Cons by (auto simp: split_beta)
    note IH = 4(1)[OF conjI[OF wfc smc] vis vts' sr complC pint complS']
    from IH have ann_r: "announced o_r \<union> until_set ?dn2 obs I
        = until_set (final_dn ?dn2 is) (obs_after obs is) I" by blast
    from IH have leg_r: "valid_outputs (until_set ?dn2 obs I)
        (length (sane_union (attrs 1) (attrs 2))) o_r" by blast
    from IH obtain bi'' ss'' where Mr_eq: "M_r = neg_until_op (final_dn ?dn2 is) proj I
          (obs_after obs is) attrs bi'' ss''"
      and wf_i: "rwf_negi_gc Temporal.Future
          (wm_until_op I (obs_after obs is)
             (min (hull_of (final_dn ?dn2 is 1)) (hull_of (final_dn ?dn2 is 2))) - 1)
          (final_dn ?dn2 is)
          (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is}) (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})
          \<alpha> \<beta> proj I (obs_after obs is) attrs bi'' ss''"
      and sm_i: "sats_maximal_fut proj (absent (set_of (final_dn ?dn2 is 1))
          (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is})) ss''"
      and val_i: "{(w, m). oVal m w \<in> set o_r}
          = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) `
            (RNEGUNTIL I (obs_after obs is) attrs (set_of (final_dn ?dn2 is 1))
               (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is})
               (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})
             - RNEGUNTIL I obs attrs (set_of (?dn2 1)) ooov\<alpha> ooov\<beta>)"
      and mono_i: "RNEGUNTIL I obs attrs (set_of (?dn2 1)) ooov\<alpha> ooov\<beta>
          \<subseteq> RNEGUNTIL I (obs_after obs is) attrs (set_of (final_dn ?dn2 is 1))
               (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is})
               (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})"
      by blast
    have sub: "set_of (dn 1) \<subseteq> set_of (?dn2 1)" unfolding dn'eq by simp
    have BsubA: "RNEGUNTIL I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>
               \<subseteq> RNEGUNTIL I obs attrs (set_of (?dn2 1)) ooov\<alpha> ooov\<beta>"
      by (rule RNEGUNTIL_mono_D[OF sub])
    have oval_c: "{(w, m). oVal m w \<in> set out_c} = {(w, m). oVal m w \<in> set vals_c}"
      unfolding outdec using no_oVal_range_claim by auto
    have valout_c: "{(w, m). oVal m w \<in> set out_c}
        = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) `
          (RNEGUNTIL I obs attrs (set_of (?dn2 1)) ooov\<alpha> ooov\<beta>
           - RNEGUNTIL I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>)"
      unfolding oval_c outc by (fastforce simp: image_iff split: prod.splits)
    have allv_c: "\<forall>x \<in> set vals_c. \<exists>j w.
        x = oVal j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)"
      using outc by (auto simp: image_iff split: prod.splits)
    have telescope: "{(w, m). oVal m w \<in> set out}
        = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) `
          (RNEGUNTIL I (obs_after obs is) attrs (set_of (final_dn ?dn2 is 1))
             (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is})
             (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})
           - RNEGUNTIL I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>)"
    proof -
      have un: "(RNEGUNTIL I obs attrs (set_of (?dn2 1)) ooov\<alpha> ooov\<beta>
                 - RNEGUNTIL I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>)
              \<union> (RNEGUNTIL I (obs_after obs is) attrs (set_of (final_dn ?dn2 is 1))
                   (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is})
                   (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})
                 - RNEGUNTIL I obs attrs (set_of (?dn2 1)) ooov\<alpha> ooov\<beta>)
              = RNEGUNTIL I (obs_after obs is) attrs (set_of (final_dn ?dn2 is 1))
                   (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is})
                   (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})
                - RNEGUNTIL I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>"
        using BsubA mono_i by blast
      have "{(w, m). oVal m w \<in> set out}
          = {(w, m). oVal m w \<in> set out_c} \<union> {(w, m). oVal m w \<in> set o_r}"
        unfolding outM(1) by auto
      also have "\<dots> = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) `
          ((RNEGUNTIL I obs attrs (set_of (?dn2 1)) ooov\<alpha> ooov\<beta>
            - RNEGUNTIL I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>)
           \<union> (RNEGUNTIL I (obs_after obs is) attrs (set_of (final_dn ?dn2 is 1))
                (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is})
                (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})
              - RNEGUNTIL I obs attrs (set_of (?dn2 1)) ooov\<alpha> ooov\<beta>))"
        by (simp only: valout_c val_i image_Un)
      finally show ?thesis unfolding un .
    qed
    text \<open>\<^bold>\<open>The tight case of the whole slice.\<close>  ONE alpha claim can settle a window
      point -- making the negated verdict at \<open>i\<close> derivable for the first time -- and, in the
      same step, discharge the last window obligation of \<open>i\<close> itself.  So a verdict and the
      claim that covers it are emitted TOGETHER, and \<^const>\<open>valid_outputs\<close> reads the
      verdict against the PRE-claim set.  The freshness obligation is therefore not vacuous, and it is
      the one with no positive ancestor: the alpha argument moves from
      \<open>absent (set_of (dn 1)) ooov\<alpha>\<close> to \<open>absent (set_of (?dn2 1)) ooov\<alpha>\<close>,
      and the two agree on every \<^const>\<open>covered\<close> point, which is exactly where an already
      completed time-point's live window lies.\<close>
    have down: "(u, l) \<in> absent (set_of (dn 1)) ooov\<alpha>"
      if c: "covered (dn 1) l" and m2: "(u, l) \<in> absent (set_of (?dn2 1)) ooov\<alpha>" for u l
    proof -
      have lin: "l \<in> set_of (dn 1)" using c unfolding covered_def .
      have nA: "(u, l) \<notin> ooov\<alpha>" using m2 by simp
      show ?thesis using lin nA by simp
    qed
    have freshc: "j \<notin> until_set dn obs I" if oj: "oVal j u \<in> set vals_c" for j u
    proof
      assume "j \<in> until_set dn obs I"
      hence ok: "until_ok dn obs I j" unfolding until_set_def by simp
      from oj outc obtain w where
        wD: "(w, j) \<in> RNEGUNTIL I obs attrs (set_of (?dn2 1)) ooov\<alpha> ooov\<beta>
                      - RNEGUNTIL I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>"
        by (auto simp: image_iff split: prod.splits)
      have n1: "(w, j) \<in> UNTIL I obs attrs (absent (set_of (?dn2 1)) ooov\<alpha>) ooov\<beta>"
        using wD by (simp add: RNEGUNTIL_eq_UNTIL)
      have n2: "(w, j) \<notin> UNTIL I obs attrs (absent (set_of (dn 1)) ooov\<alpha>) ooov\<beta>"
        using wD by (simp add: RNEGUNTIL_eq_UNTIL)
      show False by (rule until_ok_frozen_alpha_agree[OF wfobs4 ok down n1 n2])
    qed
    have lenc: "length u = length (sane_union (attrs 1) (attrs 2))"
      if oj: "oVal j u \<in> set vals_c" for j u
    proof -
      obtain j' w where "oVal j u = oVal j' (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)"
        using allv_c oj by blast
      thus ?thesis by simp
    qed
    have novc: "oCmp lo' hi' \<notin> set vals_c" for lo' hi' using allv_c by force
    have valscc: "\<And>j u. oVal j u \<in> set vals_c \<Longrightarrow>
        j \<notin> until_set dn obs I \<and> length u = length (sane_union (attrs 1) (attrs 2))"
      using freshc lenc by blast
    have annc: "announced out_c = newly_until dn obs ?dn2 obs I"
      unfolding outdec announced_append announced_oVal_shape[OF allv_c]
        announced_range_claim[OF newly_until_finite] by simp
    have step1: "announced out_c \<union> until_set dn obs I = until_set ?dn2 obs I"
      unfolding annc by (rule newly_until_union[OF monoS])
    show ?thesis
      unfolding valset dnfin obsafter
    proof (intro conjI)
      show "announced out \<union> until_set dn obs I
          = until_set (final_dn ?dn2 is) (obs_after obs is) I"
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
                    (range_claim (newly_until dn obs ?dn2 obs I) @ o_r)"
          by (rule range_claim_legal[OF newly_until_finite newly_until_fresh r1])
        have "valid_outputs (until_set dn obs I) (length (sane_union (attrs 1) (attrs 2)))
                (vals_c @ (range_claim (newly_until dn obs ?dn2 obs I) @ o_r))"
          by (rule valid_outputs_Val_block[OF r2 valscc novc])
        thus ?thesis unfolding outM(1) outdec by simp
      qed
      show "\<exists>back_index' sats_seqs'.
         M = neg_until_op (final_dn ?dn2 is) proj I (obs_after obs is) attrs back_index' sats_seqs' \<and>
         rwf_negi_gc Temporal.Future
           (wm_until_op I (obs_after obs is)
              (min (hull_of (final_dn ?dn2 is 1)) (hull_of (final_dn ?dn2 is 2))) - 1)
           (final_dn ?dn2 is)
           (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is}) (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})
           \<alpha> \<beta> proj I (obs_after obs is) attrs back_index' sats_seqs' \<and>
         sats_maximal_fut proj (absent (set_of (final_dn ?dn2 is 1))
           (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is})) sats_seqs' \<and>
         {(w, m). oVal m w \<in> set out}
           = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) `
             (RNEGUNTIL I (obs_after obs is) attrs (set_of (final_dn ?dn2 is 1))
                (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is})
                (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})
              - RNEGUNTIL I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>) \<and>
         RNEGUNTIL I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>
           \<subseteq> RNEGUNTIL I (obs_after obs is) attrs (set_of (final_dn ?dn2 is 1))
                (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is})
                (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})"
      proof (intro exI[where x=bi''] exI[where x=ss''] conjI)
        show "M = neg_until_op (final_dn ?dn2 is) proj I (obs_after obs is) attrs bi'' ss''"
          unfolding outM(2) by (rule Mr_eq)
        show "rwf_negi_gc Temporal.Future
           (wm_until_op I (obs_after obs is)
              (min (hull_of (final_dn ?dn2 is 1)) (hull_of (final_dn ?dn2 is 2))) - 1)
           (final_dn ?dn2 is)
           (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is}) (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})
           \<alpha> \<beta> proj I (obs_after obs is) attrs bi'' ss''"
          by (rule wf_i)
        show "sats_maximal_fut proj (absent (set_of (final_dn ?dn2 is 1))
           (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is})) ss''"
          by (rule sm_i)
        show "{(w, m). oVal m w \<in> set out}
           = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) `
             (RNEGUNTIL I (obs_after obs is) attrs (set_of (final_dn ?dn2 is 1))
                (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is})
                (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})
              - RNEGUNTIL I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>)"
          by (rule telescope)
        show "RNEGUNTIL I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>
           \<subseteq> RNEGUNTIL I (obs_after obs is) attrs (set_of (final_dn ?dn2 is 1))
                (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is})
                (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})"
          by (rule subset_trans[OF BsubA mono_i])
      qed
    qed
  next
    case False
    hence k2: "k = 2" by (rule not1_2_eq_2)
    have dn'eq: "?dn2 = dn(2 := tps_insert_range lo hi (dn 2))" using k2 by simp
    have sc2: "step (neg_until_op dn proj I obs attrs back_index sats_seqs) (Cmp 2 lo hi)
             = (out_c, M_c)" using sc k2 by simp
    from neg_until_op_step_Cmp_beta[OF wf4 sm4 dn'eq sc2]
    obtain bi_c ss_c where Mc: "M_c = neg_until_op ?dn2 proj I obs attrs bi_c ss_c"
      and wfc: "rwf_negi_gc Temporal.Future
          (wm_until_op I obs (min (hull_of (?dn2 1)) (hull_of (?dn2 2))) - 1) ?dn2
          ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs bi_c ss_c"
      and smc: "sats_maximal_fut proj (absent (set_of (?dn2 1)) ooov\<alpha>) ss_c"
      and outc: "out_c = range_claim (newly_until dn obs ?dn2 obs I)" by blast
    obtain o_r M_r where sr: "steps (neg_until_op ?dn2 proj I obs attrs bi_c ss_c) is = (o_r, M_r)"
      by fastforce
    have outM: "out = out_c @ o_r" "M = M_r"
      using "4.prems"(4) sc Mc sr unfolding steps_Cons by (auto simp: split_beta)
    note IH = 4(1)[OF conjI[OF wfc smc] vis vts' sr complC pint complS']
    from IH have ann_r: "announced o_r \<union> until_set ?dn2 obs I
        = until_set (final_dn ?dn2 is) (obs_after obs is) I" by blast
    from IH have leg_r: "valid_outputs (until_set ?dn2 obs I)
        (length (sane_union (attrs 1) (attrs 2))) o_r" by blast
    text \<open>A beta claim moves no absence set, so the verdict set is literally the same one and the
      recursive call's verdict conclusion IS the goal.  This is where the fourth citation earns its
      keep: the subtrahend of the delta must read \<open>set_of (dn 1)\<close> and the recursion produces
      \<open>set_of (?dn2 1)\<close>, and those are the same set.  \<^bold>\<open>What is no longer
      nothing is the output contract\<close>: this branch used to emit \<open>[]\<close>, and it now emits
      a pure claim, because a beta claim grows the WITNESS channel and can complete time-points on its
      own.  With an empty verdict block the obligation is strictly easier than the alpha subcase, but
      it is no longer trivial.\<close>
    have same: "set_of (?dn2 1) = set_of (dn 1)" unfolding dn'eq by simp
    have eqB: "RNEGUNTIL I obs attrs (set_of (?dn2 1)) ooov\<alpha> ooov\<beta>
             = RNEGUNTIL I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>"
      unfolding same ..
    have ovaleq: "{(w, m). oVal m w \<in> set out} = {(w, m). oVal m w \<in> set o_r}"
      unfolding outM(1) outc using no_oVal_range_claim by auto
    have annc: "announced out_c = newly_until dn obs ?dn2 obs I"
      unfolding outc by (rule announced_range_claim[OF newly_until_finite])
    have step1: "announced out_c \<union> until_set dn obs I = until_set ?dn2 obs I"
      unfolding annc by (rule newly_until_union[OF monoS])
    show ?thesis
      unfolding valset dnfin obsafter
    proof (intro conjI)
      show "announced out \<union> until_set dn obs I
          = until_set (final_dn ?dn2 is) (obs_after obs is) I"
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
        show ?thesis unfolding outM(1) outc
          by (rule range_claim_legal[OF newly_until_finite newly_until_fresh r1])
      qed
      show "\<exists>back_index' sats_seqs'.
         M = neg_until_op (final_dn ?dn2 is) proj I (obs_after obs is) attrs back_index' sats_seqs' \<and>
         rwf_negi_gc Temporal.Future
           (wm_until_op I (obs_after obs is)
              (min (hull_of (final_dn ?dn2 is 1)) (hull_of (final_dn ?dn2 is 2))) - 1)
           (final_dn ?dn2 is)
           (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is}) (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})
           \<alpha> \<beta> proj I (obs_after obs is) attrs back_index' sats_seqs' \<and>
         sats_maximal_fut proj (absent (set_of (final_dn ?dn2 is 1))
           (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is})) sats_seqs' \<and>
         {(w, m). oVal m w \<in> set out}
           = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) `
             (RNEGUNTIL I (obs_after obs is) attrs (set_of (final_dn ?dn2 is 1))
                (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is})
                (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})
              - RNEGUNTIL I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>) \<and>
         RNEGUNTIL I obs attrs (set_of (dn 1)) ooov\<alpha> ooov\<beta>
           \<subseteq> RNEGUNTIL I (obs_after obs is) attrs (set_of (final_dn ?dn2 is 1))
                (ooov\<alpha> \<union> {(w, m). Val 1 m w \<in> set is})
                (ooov\<beta> \<union> {(w, m). Val 2 m w \<in> set is})"
        using IH unfolding ovaleq outM(2) eqB by blast
    qed
  qed
qed


section \<open>The constructor invariant\<close>

text \<open>The Future twin of \<open>wf_NegSince\<close>  (prefix development).  Two things differ from
  \<^const>\<open>wf_until\<close>, and both are the negation rather than the mode: the maximality
  conjunct is stated over the ABSENCE set, and the alpha coupling
  \<open>set_of (dn 1) = compl_set \<pi> \<alpha>\<close> is load-bearing in the SPECIFICATION as well as in
  the collector, because \<open>oooverdicts \<pi> (NegUntil \<alpha> I \<beta>)\<close> is phrased on
  \<open>absent (compl_set \<pi> \<alpha>) (oooverdicts \<pi> \<alpha>)\<close>.

  What this invariant does NOT carry, and \<^const>\<open>wf_until\<close> does, is the finiteness of the
  alpha verdicts.  The positive Future operator needs it as a hypothesis of every insert lemma; the
  negated one derives it from the invariant itself, by \<open>finite_key_of_reach\<close>
   (NegUntil.thy): the reach-aware break list is a LIST whose set is the per-key alpha
  slice, so the slice is finite by construction.\<close>

definition wf_NegUntil ::
  "(Formula.name \<times> event_data list) rtrace \<Rightarrow> tra \<Rightarrow> tra \<Rightarrow> (2 \<Rightarrow> tpset) \<Rightarrow>
   (event_data list \<Rightarrow> event_data list) \<Rightarrow> \<I> \<Rightarrow> obs_seq \<Rightarrow> (2 \<Rightarrow> nat list) \<Rightarrow>
   (event_data list \<times> event_data list list) list \<Rightarrow> event_data \<alpha>_\<beta>_mapping \<Rightarrow> bool" where
  "wf_NegUntil \<pi> \<alpha> \<beta> dn proj I obs attrs back_index sats \<longleftrightarrow>
     rwf_negi_gc Temporal.Future
       (wm_until_op I obs (min (hull_of (dn 1)) (hull_of (dn 2))) - 1) dn
       (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>) \<alpha> \<beta> proj I obs attrs back_index sats \<and>
     set_of (dn 1) = compl_set \<pi> \<alpha> \<and>
     set_of (dn 2) = compl_set \<pi> \<beta> \<and>
     obs_reflects \<pi> obs \<and>
     wf_obs_seq obs \<and>
     sats_maximal_fut proj (absent (set_of (dn 1)) (oooverdicts \<pi> \<alpha>)) sats"

lemma wf_NegUntilD_core:
  "wf_NegUntil \<pi> \<alpha> \<beta> dn proj I obs attrs back_index sats \<Longrightarrow>
   rwf_negi_gc Temporal.Future
     (wm_until_op I obs (min (hull_of (dn 1)) (hull_of (dn 2))) - 1) dn
     (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>) \<alpha> \<beta> proj I obs attrs back_index sats"
  unfolding wf_NegUntil_def by simp

lemma wf_NegUntilD_dn:
  "wf_NegUntil \<pi> \<alpha> \<beta> dn proj I obs attrs back_index sats \<Longrightarrow>
     set_of (dn 1) = compl_set \<pi> \<alpha> \<and> set_of (dn 2) = compl_set \<pi> \<beta>"
  unfolding wf_NegUntil_def by simp

lemma wf_NegUntilD_obs:
  "wf_NegUntil \<pi> \<alpha> \<beta> dn proj I obs attrs back_index sats \<Longrightarrow>
     obs_reflects \<pi> obs \<and> wf_obs_seq obs"
  unfolding wf_NegUntil_def by simp

lemma wf_NegUntilD_sats:
  "wf_NegUntil \<pi> \<alpha> \<beta> dn proj I obs attrs back_index sats \<Longrightarrow>
     sats_maximal_fut proj (absent (set_of (dn 1)) (oooverdicts \<pi> \<alpha>)) sats"
  text \<open>\<open>blast\<close>, not \<open>simp\<close>: the invariant contains the equation
    \<open>set_of (dn 1) = compl_set \<pi> \<alpha>\<close>, and the simplifier uses it on the CONCLUSION,
    turning this destructor into a statement about \<open>compl_set\<close> that no longer matches the
    conjunct.  The batch theorem wants the \<open>set_of\<close> form.\<close>
  unfolding wf_NegUntil_def by blast

lemma wf_NegUntil_compl:
  assumes wf: "wf_NegUntil \<pi> \<alpha> \<beta> dn proj I obs attrs back_index sats"
  shows "\<forall>p < min (hull_of (dn 1)) (hull_of (dn 2)). \<exists>t. find (inside_tp p) obs = Some (Literal p t)"
proof (intro allI impI)
  fix p assume pm: "p < min (hull_of (dn 1)) (hull_of (dn 2))"
  have "p < hull_of (dn 1)" using pm by simp
  hence cov: "covered (dn 1) p" by (rule covered_hull)
  have pin: "p \<in> set_of (dn 1)" using cov unfolding covered_def .
  have d1: "set_of (dn 1) = compl_set \<pi> \<alpha>" using wf_NegUntilD_dn[OF wf] by blast
  have "p \<in> compl_set \<pi> \<alpha>" using pin unfolding d1 .
  hence "p \<in> dset \<pi>" using compl_set_subset_dset by blast
  then obtain t where t: "r\<tau> \<pi> p = Some t" using dset_complete_has_ts by auto
  have "find (inside_tp p) obs = Some (Literal p t)"
    using t wf_NegUntilD_obs[OF wf] unfolding obs_reflects_def by blast
  thus "\<exists>t. find (inside_tp p) obs = Some (Literal p t)" by blast
qed

text \<open>\<^bold>\<open>The set-form coverage, discharged the same way and without the floor.\<close>\<close>

lemma wf_NegUntil_complS:
  assumes wf: "wf_NegUntil \<pi> \<alpha> \<beta> dn proj I obs attrs back_index sats"
  shows "\<forall>p \<in> set_of (dn 1) \<union> set_of (dn 2). \<exists>t. find (inside_tp p) obs = Some (Literal p t)"
proof
  fix p assume pm: "p \<in> set_of (dn 1) \<union> set_of (dn 2)"
  have d: "set_of (dn 1) = compl_set \<pi> \<alpha> \<and> set_of (dn 2) = compl_set \<pi> \<beta>"
    using wf_NegUntilD_dn[OF wf] by blast
  have "p \<in> compl_set \<pi> \<alpha> \<or> p \<in> compl_set \<pi> \<beta>" using pm d by blast
  hence "p \<in> dset \<pi>" using compl_set_subset_dset by blast
  then obtain t where t: "r\<tau> \<pi> p = Some t" using dset_complete_has_ts by auto
  have "find (inside_tp p) obs = Some (Literal p t)"
    using t wf_NegUntilD_obs[OF wf] unfolding obs_reflects_def by blast
  thus "\<exists>t. find (inside_tp p) obs = Some (Literal p t)" by blast
qed

text \<open>\<^bold>\<open>And the pinnedness hypothesis of the batch theorem, derived the same way.\<close>
  The copy of \<open>wf_until_pinned\<close>  (Until.thy), with the destructors renamed: a decided
  time-point lies in a child's completed set, hence in \<^const>\<open>dset\<close>, hence is dated.
  Nothing about the negation enters, and nothing about the MODE either, which is again the sign that
  the completion channel is a property of the CARRIER and not of the operator.\<close>

lemma wf_NegUntil_pinned:
  assumes wf: "wf_NegUntil \<pi> \<alpha> \<beta> dn proj I obs attrs back_index sats"
  shows "pinned_dn dn obs"
proof (rule pinned_dn_dset)
  show "obs_reflects \<pi> obs" using wf_NegUntilD_obs[OF wf] by blast
  fix k :: 2
  show "set_of (dn k) \<subseteq> dset \<pi>"
  proof (cases "k = 1")
    case True
    have "set_of (dn 1) = compl_set \<pi> \<alpha>" using wf_NegUntilD_dn[OF wf] by blast
    thus ?thesis unfolding True using compl_set_subset_dset by blast
  next
    case False
    hence k2: "k = 2" by (rule not1_2_eq_2)
    have "set_of (dn 2) = compl_set \<pi> \<beta>" using wf_NegUntilD_dn[OF wf] by blast
    thus ?thesis unfolding k2 using compl_set_subset_dset by blast
  qed
qed

text \<open>\<^bold>\<open>The bridge, and it is the positive one with the constructor renamed.\<close>  The
  \<^const>\<open>NegUntil\<close> clause of \<^const>\<open>compl_set\<close> is character-identical to the
  \<^const>\<open>Until\<close> clause, so \<open>until_ok_compl_set\<close>'s proof text transfers
  unchanged: \<open>tp_fails_ufail\<close> is an IFF, not a conservative test, and the two channel
  couplings turn \<^const>\<open>covered\<close> into membership in the children's completed sets.  The IFF
  is what makes the completion conjunct of \<open>step_ok\<close> -- an EQUALITY -- provable at all; a
  merely sound failure test would make the announced set a strict subset.\<close>

lemma until_set_compl_set_NegUntil:
  assumes refl: "obs_reflects \<pi> obs"
      and d1: "set_of (dn 1) = compl_set \<pi> \<alpha>"
      and d2: "set_of (dn 2) = compl_set \<pi> \<beta>"
  shows "until_set dn obs I = compl_set \<pi> (NegUntil \<alpha> I \<beta>)"
  unfolding until_set_def until_ok_def covered_def tp_fails_ufail[OF refl] d1 d2 by auto


section \<open>The \<open>step_ok\<close> obligation\<close>

text \<open>\<^bold>\<open>One hypothesis more than the positive operator needs, and it is not
  bookkeeping.\<close>  \<open>until_op_step_ok\<close> takes two merge hypotheses, one per VERDICT channel.
  This operator needs a third, \<open>mergeC\<close>, on the alpha channel's COMPLETIONS: the claims in the
  batch must bring the stored completed set up to \<open>compl_set \<pi>' \<alpha>\<close>.  The reason is
  structural rather than technical.  \<open>oooverdicts \<pi>' (NegUntil \<alpha> I \<beta>)\<close> is phrased on
  \<open>absent (compl_set \<pi>' \<alpha>) (oooverdicts \<pi>' \<alpha>)\<close>, so the completed set appears in
  the SPECIFICATION; a positive operator's specification never mentions it, and its completed sets are
  therefore free to lag behind the trace without affecting the verdict conjunct.  Here they may not.

  \<^bold>\<open>The other two conjuncts are no longer free.\<close>  They used to be discharged once and
  for all from claim-freeness at \<open>compl_set = {}\<close>; with the window-quantified clause the
  completion conjunct is an EQUALITY against a non-empty specification delta, so it is proved here
  exactly as \<open>until_op_step_ok\<close>  (Until.thy) proves it: the batch delivers the UNION
  equation, legality delivers the disjointness that turns a union into a difference, and the two ends
  are read through \<open>until_set_compl_set_NegUntil\<close> -- at \<open>\<pi>\<close> from the invariant's
  channel couplings, at \<open>\<pi>'\<close> from \<open>mergeC\<close>/\<open>chann2\<close>.

  \<^bold>\<open>Two further hypotheses, both honest additions.\<close>  \<open>chann2\<close> is the beta twin
  of \<open>mergeC\<close>: the completion channel reads BOTH children's completed sets, whereas the
  verdict channel of a negated operator reads only the alpha one, so \<open>mergeC\<close> alone no longer
  suffices.  \<^const>\<open>pinned_ins\<close> is the datedness of the decided time-points, discussed at
  the batch theorem.  Both are established at the single call site, the former as the \<open>fin2\<close>
  that already rebuilds the invariant at \<open>\<pi>'\<close>, the latter by \<open>pinned_ins_no_TS\<close>
  from the facts \<open>valid_ts_no_TS\<close> consumes.

  Note what is NOT needed: no case split on \<open>right I\<close>.  With an unbounded right endpoint the
  specified set is empty and \<^const>\<open>until_set\<close> collapses with it through the very bridge
  above, so the uniform transcription is already silent there.\<close>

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
  note sm = wf_NegUntilD_sats[OF wf]
  from core[unfolded rwf_negi_gc_Future_unfold] have a1: "attrs (1 :: 2) = fv_tra \<alpha>"
    and a2: "attrs (2 :: 2) = fv_tra \<beta>" and fvS: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>"
    and d2a: "distinct (attrs (2 :: 2))" by blast+
  have refl: "obs_reflects \<pi> obs" using wf_NegUntilD_obs[OF wf] by blast
  have d1: "set_of (dn 1) = compl_set \<pi> \<alpha>" and dn2: "set_of (dn 2) = compl_set \<pi> \<beta>"
    using wf_NegUntilD_dn[OF wf] by blast+
  let ?P = "\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)"
  let ?obs' = "obs_after obs is"
  note batch = neg_until_op_steps[OF conjI[OF core sm] legal legalts steps
                                      wf_NegUntil_compl[OF wf] pin wf_NegUntil_complS[OF wf]]
  have unio: "announced out \<union> until_set dn obs I
            = until_set (final_dn dn is) ?obs' I" using batch by blast
  have legb: "valid_outputs (until_set dn obs I)
                (length (sane_union (attrs 1) (attrs 2))) out" using batch by blast
  from batch obtain bi' ss' where
        vd: "{(v, i). oVal i v \<in> set out}
           = ?P ` (RNEGUNTIL I ?obs' attrs (set_of (final_dn dn is 1))
                     (oooverdicts \<pi> \<alpha> \<union> {(v, i). Val 1 i v \<in> set is})
                     (oooverdicts \<pi> \<beta> \<union> {(v, i). Val 2 i v \<in> set is})
                  - RNEGUNTIL I obs attrs (set_of (dn 1)) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>))"
    and sub: "RNEGUNTIL I obs attrs (set_of (dn 1)) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)
            \<subseteq> RNEGUNTIL I ?obs' attrs (set_of (final_dn dn is 1))
                 (oooverdicts \<pi> \<alpha> \<union> {(v, i). Val 1 i v \<in> set is})
                 (oooverdicts \<pi> \<beta> \<union> {(v, i). Val 2 i v \<in> set is})"
    by blast
  have A: "oooverdicts \<pi> \<alpha> \<union> {(v, i). Val (1 :: 2) i v \<in> set is} = oooverdicts \<pi>' \<alpha>"
    unfolding merge1 using mono1 by blast
  have B: "oooverdicts \<pi> \<beta> \<union> {(v, i). Val (2 :: 2) i v \<in> set is} = oooverdicts \<pi>' \<beta>"
    unfolding merge2 using mono2 by blast
  have vd': "{(v, i). oVal i v \<in> set out}
           = ?P ` (UNTIL I ?obs' attrs (absent (compl_set \<pi>' \<alpha>) (oooverdicts \<pi>' \<alpha>))
                     (oooverdicts \<pi>' \<beta>)
                  - UNTIL I obs attrs (absent (compl_set \<pi> \<alpha>) (oooverdicts \<pi> \<alpha>))
                      (oooverdicts \<pi> \<beta>))"
    using vd unfolding A B mergeC d1 RNEGUNTIL_eq_UNTIL .
  have sub': "UNTIL I obs attrs (absent (compl_set \<pi> \<alpha>) (oooverdicts \<pi> \<alpha>)) (oooverdicts \<pi> \<beta>)
            \<subseteq> UNTIL I ?obs' attrs (absent (compl_set \<pi>' \<alpha>) (oooverdicts \<pi>' \<alpha>))
                 (oooverdicts \<pi>' \<beta>)"
    using sub unfolding A B mergeC d1 RNEGUNTIL_eq_UNTIL .
  have setsu: "set (sane_union (attrs 1) (attrs 2)) = set (attrs 2)"
    using fvS a1 a2 by auto
  have subattr: "set (attrs 2) \<subseteq> set (sane_union (attrs 1) (attrs 2))" using setsu by simp
  have lenS: "length w = length (attrs 2)"
    if mem: "(w, m) \<in> UNTIL I ?obs' attrs (absent (compl_set \<pi>' \<alpha>) (oooverdicts \<pi>' \<alpha>))
                        (oooverdicts \<pi>' \<beta>)" for w m
  proof -
    obtain j where j: "(w, j) \<in> oooverdicts \<pi>' \<beta>" using UNTIL_fst_in_B[OF mem] by blast
    have "length w = length (fv_tra \<beta>)" by (rule oooverdicts_length[OF j])
    thus ?thesis unfolding a2 .
  qed
  have injP: "inj_on ?P (UNTIL I ?obs' attrs (absent (compl_set \<pi>' \<alpha>) (oooverdicts \<pi>' \<alpha>))
                           (oooverdicts \<pi>' \<beta>))"
    by (rule inj_on_perm_pair[OF d2a subattr lenS])
  have imdiff: "?P ` (UNTIL I ?obs' attrs (absent (compl_set \<pi>' \<alpha>) (oooverdicts \<pi>' \<alpha>))
                        (oooverdicts \<pi>' \<beta>)
                     - UNTIL I obs attrs (absent (compl_set \<pi> \<alpha>) (oooverdicts \<pi> \<alpha>))
                         (oooverdicts \<pi> \<beta>))
              = ?P ` UNTIL I ?obs' attrs (absent (compl_set \<pi>' \<alpha>) (oooverdicts \<pi>' \<alpha>))
                       (oooverdicts \<pi>' \<beta>)
              - ?P ` UNTIL I obs attrs (absent (compl_set \<pi> \<alpha>) (oooverdicts \<pi> \<alpha>))
                       (oooverdicts \<pi> \<beta>)"
    by (rule inj_on_image_set_diff[OF injP _ sub']) blast
  have spec: "oooverdicts \<pi>' (NegUntil \<alpha> I \<beta>)
            = ?P ` UNTIL I ?obs' attrs (absent (compl_set \<pi>' \<alpha>) (oooverdicts \<pi>' \<alpha>))
                     (oooverdicts \<pi>' \<beta>)"
    by (rule oooverdicts_NegUntil_UNTIL_absent[OF refl' fvS a1 a2])
  have spec0: "oooverdicts \<pi> (NegUntil \<alpha> I \<beta>)
             = ?P ` UNTIL I obs attrs (absent (compl_set \<pi> \<alpha>) (oooverdicts \<pi> \<alpha>))
                      (oooverdicts \<pi> \<beta>)"
    by (rule oooverdicts_NegUntil_UNTIL_absent[OF refl fvS a1 a2])
  have fvNegUntil: "fv_tra (NegUntil \<alpha> I \<beta>) = sane_union (attrs 1) (attrs 2)"
    unfolding a1 a2 by (simp add: fv_tra_def)
  text \<open>\<^bold>\<open>The completion half, now with content.\<close>  Both ends of the step are read
    through the same bridge, and legality has to be in hand FIRST: the batch delivers a union, and it
    is the disjointness of the announced set from the old completed set that turns that union into
    the difference \<open>step_ok\<close> asks for.\<close>
  have U0: "until_set dn obs I = compl_set \<pi> (NegUntil \<alpha> I \<beta>)"
    by (rule until_set_compl_set_NegUntil[OF refl d1 dn2])
  have U1: "until_set (final_dn dn is) ?obs' I = compl_set \<pi>' (NegUntil \<alpha> I \<beta>)"
    by (rule until_set_compl_set_NegUntil[OF refl' mergeC chann2])
  have legal': "valid_outputs (compl_set \<pi> (NegUntil \<alpha> I \<beta>))
                  (length (fv_tra (NegUntil \<alpha> I \<beta>))) out"
    using legb unfolding U0 fvNegUntil .
  have disj: "announced out \<inter> compl_set \<pi> (NegUntil \<alpha> I \<beta>) = {}"
    using announced_fresh[OF legal'] .
  show ?thesis unfolding step_ok_def
  proof (intro conjI)
    show "{(v, i). oVal i v \<in> set out}
        = oooverdicts \<pi>' (NegUntil \<alpha> I \<beta>) - oooverdicts \<pi> (NegUntil \<alpha> I \<beta>)"
      unfolding vd' imdiff spec spec0 ..
    show "announced out = compl_set \<pi>' (NegUntil \<alpha> I \<beta>) - compl_set \<pi> (NegUntil \<alpha> I \<beta>)"
      using unio disj unfolding U0 U1 by blast
    show "valid_outputs (compl_set \<pi> (NegUntil \<alpha> I \<beta>))
            (length (fv_tra (NegUntil \<alpha> I \<beta>))) out"
      by (rule legal')
  qed
qed

end
