theory Since
  imports
    Temporal
begin
definition SINCE :: "Interval.\<I> \<Rightarrow> obs_seq \<Rightarrow> (2 \<Rightarrow> nat list) \<Rightarrow>  ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set" where
"SINCE I obs attrs A B = 
  {(v, i). 
    \<exists>j \<le> i. (v, j) \<in> B \<and> 
    (\<forall>k \<in> {j + 1 ..< i + 1}. (perm_tuple (attrs 2) (attrs 1) v, k) \<in> A) \<and> 
    tp_qualifies I obs j i}"


definition "wf_since \<pi> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs \<longleftrightarrow>
  f (1 :: 2) = wm \<pi> \<alpha> \<and>
  f (2 :: 2) = wm \<pi> \<beta> \<and>
  proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) \<and>
  wf_obs_seq obs \<and>
  attrs (1 :: 2) = fv_tra \<alpha> \<and>
  attrs (2 :: 2) = fv_tra \<beta> \<and>
  FV_tra \<alpha> \<subseteq> FV_tra \<beta> \<and>
  length (attrs 1) \<le> length (attrs 2) \<and>
  distinct (attrs 1) \<and> distinct (attrs 2) \<and>
  (\<forall>(a, bs) \<in> set back_index. \<forall>b \<in> set bs. a = proj b) \<and>
  (fst ` (oooverdicts \<pi> \<alpha>) \<union> proj ` fst ` (oooverdicts \<pi> \<beta>) = fst ` set back_index) \<and>
  (fst ` (oooverdicts \<pi> \<beta>) = {b. b \<in> set (back_index_all_\<beta> (proj b) back_index)}) \<and>
  distinct (back_index_all_\<alpha> back_index) \<and>
  (\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
    Some ((inner, pseq)) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some (sats) \<Rightarrow> \<beta>_key \<in> fst ` (oooverdicts \<pi> \<beta>) \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats Temporal.Past proj I obs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>) \<beta>_key sats
  | None \<Rightarrow> \<beta>_key \<notin> fst ` (oooverdicts \<pi> \<beta>) \<or> proj \<beta>_key \<noteq> \<alpha>_key) \<and> \<alpha>_key \<in> fst ` set back_index \<and> (set pseq = {i. (\<alpha>_key, i) \<in> (oooverdicts \<pi> \<alpha>)})
  | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index) \<and>
  (\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow>
      (\<forall>s\<in>set (active sats). (proj \<beta>_key, seq s + 1) \<notin> oooverdicts \<pi> \<alpha>)
    \<and> (\<forall>s\<in>set (parked sats). beta_tp s \<le> sequence s \<and> (proj \<beta>_key, sequence s + 1) \<notin> oooverdicts \<pi> \<alpha>)) \<and>
  (\<forall>k t. ooo\<tau> \<pi> k = Some t \<longrightarrow> find (inside_tp k) obs = Some (Literal k t)) \<and>
  (\<forall>k t. find (inside_tp k) obs = Some (Literal k t) \<longrightarrow> ooo\<tau> \<pi> k = Some t) \<and>
  (\<forall>k. approximate_ts k obs = oooTsInterval \<pi> k)"


text \<open>chain_merge accumulates exactly the union of the merged block elements' output ranges
  (it merges @{term sat} with each @{term x} in @{term block}, emitting @{term x}'s output range
  @{term "[lowest_out x ..< highest_out x + 1]"} each step).  This is @{term old_out'} in
  @{const merge_sat_into_active}'s connected branch.\<close>
text \<open>Bridge (\<Longleftarrow>): every output point of an active Sat is a SEQ-reachable point (hence a SINCE point).
  Directly from the @{const wf_Sat} Past output clause.\<close>
text \<open>Bridge (\<Longrightarrow>): every SEQ-reachable point (hence every SINCE point) lies in some active Sat's
  output range.  From @{const wf_Sats} coverage (the point's \<beta>-tp is active \<Longrightarrow> covered by an active
  Sat whose tp-region contains it) plus that Sat's output clause.\<close>
text \<open>The new Sat from a firing @{const compute_sat} has output range = exactly the new SEQ points
  reachable from the inserted \<beta> at @{term i} (its only \<beta>-tp).  From @{thm compute_sat_Inr_wf_Sat}'s
  output clause specialised by @{thm lone_output_bounds} (lt = ht = i).\<close>
text \<open>Spec-side: the SINCE delta from inserting \<beta> @{term "(v, i)"} is exactly the NEW output points
  reachable from @{term i} (image over @{term v}-tuples only — any old \<beta>-witness would already place
  the point in @{term "SINCE ooov\<beta>"}).\<close>
lemma back_index_add_\<alpha>_dom:
  "fst ` set (back_index_add_\<alpha> v back_index) = insert v (fst ` set back_index)"
proof (cases "find (\<lambda>(val, _). val = v) back_index")
  case None thus ?thesis by (simp add: back_index_add_\<alpha>_def)
next
  case (Some x)
  obtain j where j: "j < length back_index" and pj: "(\<lambda>(val, _). val = v) (back_index ! j)"
    using Some by (auto simp: find_Some_iff)
  have "fst (back_index ! j) = v" using pj by (cases "back_index ! j") auto
  hence "v \<in> fst ` set back_index" using j by (metis (mono_tags, lifting) image_eqI nth_mem)
  thus ?thesis using Some by (auto simp: back_index_add_\<alpha>_def)
qed

text \<open>chain_merge accumulates exactly the union of the merged block elements' output ranges
  (it merges @{term sat} with each @{term x} in @{term block}, emitting @{term x}'s output range
  @{term "[lowest_out x ..< highest_out x + 1]"} each step).  This is @{term old_out'} in
  @{const merge_sat_into_active}'s connected branch.\<close>
text \<open>Bridge (\<Longleftarrow>): every output point of an active Sat is a SEQ-reachable point (hence a SINCE point).
  Directly from the @{const wf_Sat} Past output clause.\<close>
text \<open>Bridge (\<Longrightarrow>): every SEQ-reachable point (hence every SINCE point) lies in some active Sat's
  output range.  From @{const wf_Sats} coverage (the point's \<beta>-tp is active \<Longrightarrow> covered by an active
  Sat whose tp-region contains it) plus that Sat's output clause.\<close>
text \<open>The new Sat from a firing @{const compute_sat} has output range = exactly the new SEQ points
  reachable from the inserted \<beta> at @{term i} (its only \<beta>-tp).  From @{thm compute_sat_Inr_wf_Sat}'s
  output clause specialised by @{thm lone_output_bounds} (lt = ht = i).\<close>
text \<open>Spec-side: the SINCE delta from inserting \<beta> @{term "(v, i)"} is exactly the NEW output points
  reachable from @{term i} (image over @{term v}-tuples only — any old \<beta>-witness would already place
  the point in @{term "SINCE ooov\<beta>"}).\<close>

lemma zip_map_self:
  \<comment> \<open>zip a list with a map over ITSELF = the pointwise pairing.  insert_time builds its per-\<alpha> output as
     zip \<beta>s (map snd new_inner) where new_inner = map (\<dots> \<beta>) \<beta>s; this lemma rewrites it to the
     map (\<lambda>\<beta>. (\<beta>, \<dots>)) \<beta>s form that into_output_map_set / into_output_clean_lift consume.\<close>
  "zip xs (map f xs) = map (\<lambda>x. (x, f x)) xs"
  by (induct xs) auto

lemma since_delta_via_seq:
  assumes pj: "perm_tuple (attrs 2) (attrs 1) = proj"
  shows "SINCE I obs attrs ooov\<alpha> (insert (v, i) ooov\<beta>) - SINCE I obs attrs ooov\<alpha> ooov\<beta>
       = (\<lambda>m. (v, m)) ` {m. (v, m, i) \<in> SEQ proj ooov\<alpha> (insert (v, i) ooov\<beta>)
                  \<and> tp_qualifies I obs i m
                  \<and> (v, m) \<notin> SINCE I obs attrs ooov\<alpha> ooov\<beta>}"
proof -
  have since_seq: "\<And>w m B. ((w, m) \<in> SINCE I obs attrs ooov\<alpha> B)
        = (\<exists>j. (w, m, j) \<in> SEQ proj ooov\<alpha> B \<and> tp_qualifies I obs j m)"
    by (auto simp: SINCE_def SEQ_def pj)
  show ?thesis
  proof (rule set_eqI, rule iffI)
    fix p assume "p \<in> SINCE I obs attrs ooov\<alpha> (insert (v, i) ooov\<beta>) - SINCE I obs attrs ooov\<alpha> ooov\<beta>"
    then obtain w m where pwm: "p = (w, m)"
      and pin: "(w, m) \<in> SINCE I obs attrs ooov\<alpha> (insert (v, i) ooov\<beta>)"
      and pout: "(w, m) \<notin> SINCE I obs attrs ooov\<alpha> ooov\<beta>" by (cases p) auto
    from pin obtain j where seq: "(w, m, j) \<in> SEQ proj ooov\<alpha> (insert (v, i) ooov\<beta>)"
      and ir: "tp_qualifies I obs j m" using since_seq by blast
    have wj: "(w, j) \<in> insert (v, i) ooov\<beta>" using seq by (simp add: SEQ_def)
    have "(w, j) = (v, i)"
    proof (rule ccontr)
      assume "(w, j) \<noteq> (v, i)"
      with wj have "(w, j) \<in> ooov\<beta>" by auto
      hence "(w, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta>" using seq by (auto simp: SEQ_def)
      hence "(w, m) \<in> SINCE I obs attrs ooov\<alpha> ooov\<beta>" using ir since_seq by blast
      with pout show False ..
    qed
    hence wv: "w = v" and ji: "j = i" by auto
    have "(v, m, i) \<in> SEQ proj ooov\<alpha> (insert (v, i) ooov\<beta>)" using seq wv ji by simp
    moreover have "tp_qualifies I obs i m" using ir ji by simp
    ultimately show "p \<in> (\<lambda>m. (v, m)) ` {m. (v, m, i) \<in> SEQ proj ooov\<alpha> (insert (v, i) ooov\<beta>)
                  \<and> tp_qualifies I obs i m
                  \<and> (v, m) \<notin> SINCE I obs attrs ooov\<alpha> ooov\<beta>}"
      using pwm wv pout by (simp add: image_iff)
  next
    fix p assume "p \<in> (\<lambda>m. (v, m)) ` {m. (v, m, i) \<in> SEQ proj ooov\<alpha> (insert (v, i) ooov\<beta>)
                  \<and> tp_qualifies I obs i m
                  \<and> (v, m) \<notin> SINCE I obs attrs ooov\<alpha> ooov\<beta>}"
    then obtain m where pwm: "p = (v, m)"
      and seq: "(v, m, i) \<in> SEQ proj ooov\<alpha> (insert (v, i) ooov\<beta>)"
      and ir: "tp_qualifies I obs i m"
      and notin: "(v, m) \<notin> SINCE I obs attrs ooov\<alpha> ooov\<beta>" by auto
    have "(v, m) \<in> SINCE I obs attrs ooov\<alpha> (insert (v, i) ooov\<beta>)" using seq ir since_seq by blast
    thus "p \<in> SINCE I obs attrs ooov\<alpha> (insert (v, i) ooov\<beta>) - SINCE I obs attrs ooov\<alpha> ooov\<beta>"
      using pwm notin by simp
  qed
qed

text \<open>@{term id}-specialisations of the @{const merge_sat_into_active} positional helpers: when the
  flag list is @{term "map conn sats"} (so the second @{const zip} component is @{term sats} itself),
  the pre/connects/post blocks are just @{const takeWhile}/@{const dropWhile} of @{term conn} over @{term sats}.\<close>
text \<open>LINCHPIN: the emitted output of @{const insert_into_active_inner} (firing branch) is exactly the
  new Sat's output range minus the union of the existing active Sats' output ranges.  Both branches reduce
  to this: in the merge branch the algorithm only subtracts the CONTIGUOUS connected run, but every active
  Sat whose output overlaps @{term lone} IS in that run (contiguity, @{thm dropWhile_post_neg} + @{thm conn_convex});
  non-overlapping ones contribute nothing to the difference.\<close>
lemma insert_into_active_inner_out:
  assumes wfobs:  "wf_obs_seq obs"
      and wfsats: "\<forall>s\<in>set sats. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s"
      and sorted: "sorted_wrt (\<lambda>a b. highest_tp a < lowest_tp b) sats"
      and nov:    "\<not> overlap sats Temporal.Past"
      and lonef:  "lowest_tp lone \<le> lowest_out lone \<and> lowest_out lone \<le> highest_out lone \<and> highest_out lone \<le> seq lone"
  shows "set (snd (insert_into_active_inner Temporal.Past sats lone True))
       = {lowest_out lone..highest_out lone} - (\<Union>s\<in>set sats. {lowest_out s..highest_out s})"
proof -
  define conn where "conn = (\<lambda>sa. is_connected Temporal.Past lone sa \<or> is_connected Temporal.Past sa lone)"
  define DW where "DW = dropWhile (\<lambda>x. \<not> conn x) sats"
  let ?L = "{lowest_out lone..highest_out lone}"
  have fsats: "\<And>s. s \<in> set sats \<Longrightarrow> lowest_tp s \<le> lowest_out s \<and> lowest_out s \<le> highest_out s \<and> highest_out s \<le> seq s"
    using wfsats by (auto simp: wf_Sat_Past_unfold)
  have ov_conn: "\<And>s. s \<in> set sats \<Longrightarrow> ?L \<inter> {lowest_out s..highest_out s} \<noteq> {} \<Longrightarrow> conn s"
  proof -
    fix s assume s: "s \<in> set sats" and ne: "?L \<inter> {lowest_out s..highest_out s} \<noteq> {}"
    from ne obtain m where "m \<in> ?L" and "m \<in> {lowest_out s..highest_out s}" by blast
    hence "lowest_out lone \<le> highest_out s + 1 \<and> lowest_out s \<le> highest_out lone + 1" by auto
    thus "conn s" using conn_iff_OV[OF lonef fsats[OF s]] by (simp add: conn_def)
  qed
  have nonconn_disj: "\<And>s. s \<in> set sats \<Longrightarrow> \<not> conn s \<Longrightarrow> ?L \<inter> {lowest_out s..highest_out s} = {}"
    using ov_conn by blast
  show ?thesis
  proof (cases "list_all Not (map conn sats)")
    case True
    have allnc: "\<forall>s\<in>set sats. \<not> conn s" using True by (simp add: list_all_iff)
    have out_eq: "snd (insert_into_active_inner Temporal.Past sats lone True) = [lowest_out lone..<highest_out lone + 1]"
      using True by (simp add: insert_into_active_inner_def Let_def conn_def)
    have disj: "?L \<inter> (\<Union>s\<in>set sats. {lowest_out s..highest_out s}) = {}"
      using allnc nonconn_disj by blast
    have "set (snd (insert_into_active_inner Temporal.Past sats lone True)) = ?L"
      using out_eq by auto
    thus ?thesis using disj by auto
  next
    case False
    have out_eq: "snd (insert_into_active_inner Temporal.Past sats lone True)
        = snd (merge_sat_into_active Temporal.Past lone (map conn sats) sats)"
      using False by (simp add: insert_into_active_inner_def Let_def conn_def)
    have connects'_eq: "map snd (takeWhile (\<lambda>(b, s). b) (dropWhile (\<lambda>(b, s). \<not> b) (zip (map conn sats) sats)))
        = takeWhile conn DW"
      unfolding DW_def by (simp add: map_snd_dropWhile_zip_neg_id map_snd_takeWhile_zip_pos_id)
    have merge_snd: "snd (merge_sat_into_active Temporal.Past lone (map conn sats) sats)
        = novel_output [lowest_out lone..<highest_out lone + 1]
            (snd (chain_merge Temporal.Past lone (takeWhile conn DW) []))"
    proof -
      obtain cc oo where co: "chain_merge Temporal.Past lone (takeWhile conn DW) [] = (cc, oo)" by fastforce
      show ?thesis using connects'_eq co by (simp add: merge_sat_into_active_def Let_def)
    qed
    have Lset: "set [lowest_out lone..<highest_out lone + 1] = ?L" by auto
    have setout: "set (snd (insert_into_active_inner Temporal.Past sats lone True))
        = ?L - (\<Union>x\<in>set (takeWhile conn DW). {lowest_out x..highest_out x})"
    proof -
      have "set (snd (insert_into_active_inner Temporal.Past sats lone True))
          = set [lowest_out lone..<highest_out lone + 1] - set (snd (chain_merge Temporal.Past lone (takeWhile conn DW) []))"
        using out_eq merge_snd by (auto simp: novel_output_def)
      also have "\<dots> = ?L - (\<Union>x\<in>set (takeWhile conn DW). {lowest_out x..highest_out x})"
        using Lset by (simp add: chain_merge_out_set)
      finally show ?thesis .
    qed
    have part: "set sats = set (takeWhile (\<lambda>x. \<not> conn x) sats) \<union> set (takeWhile conn DW) \<union> set (dropWhile conn DW)"
    proof -
      have "set sats = set (takeWhile (\<lambda>x. \<not> conn x) sats) \<union> set (dropWhile (\<lambda>x. \<not> conn x) sats)"
        by (metis set_append takeWhile_dropWhile_id)
      also have "set (dropWhile (\<lambda>x. \<not> conn x) sats) = set (takeWhile conn DW) \<union> set (dropWhile conn DW)"
        unfolding DW_def by (metis set_append takeWhile_dropWhile_id)
      finally show ?thesis by auto
    qed
    have pre_nc: "\<forall>s\<in>set (takeWhile (\<lambda>x. \<not> conn x) sats). \<not> conn s"
      by (auto dest: set_takeWhileD)
    have gapnth: "\<forall>i j. i < j \<longrightarrow> j < length sats \<longrightarrow> Suc (highest_out (sats!i)) < lowest_out (sats!j)"
      using active_output_gap[OF wfsats sorted nov wfobs] by (simp add: sorted_wrt_iff_nth_less)
    have ford: "\<forall>x\<in>set sats. lowest_tp x \<le> lowest_out x \<and> lowest_out x \<le> highest_out x \<and> highest_out x \<le> seq x"
      using fsats by blast
    have convex: "\<And>a b c. a \<le> b \<Longrightarrow> b \<le> c \<Longrightarrow> c < length sats \<Longrightarrow> conn (sats!a) \<Longrightarrow> conn (sats!c) \<Longrightarrow> conn (sats!b)"
      unfolding conn_def using conn_convex[OF gapnth ford lonef] by blast
    have post_nc: "\<forall>s\<in>set (dropWhile conn DW). \<not> conn s"
      unfolding DW_def
    proof (rule dropWhile_post_neg)
      fix a b c assume "a \<le> b" and "b \<le> c" and "c < length sats" and "conn (sats ! a)" and "conn (sats ! c)"
      then show "conn (sats ! b)" by (rule convex)
    qed
    have conn_in: "\<And>s. s \<in> set sats \<Longrightarrow> conn s \<Longrightarrow> s \<in> set (takeWhile conn DW)"
      using part pre_nc post_nc by blast
    have inter_eq: "?L \<inter> (\<Union>s\<in>set sats. {lowest_out s..highest_out s})
                  = ?L \<inter> (\<Union>x\<in>set (takeWhile conn DW). {lowest_out x..highest_out x})"
    proof
      show "?L \<inter> (\<Union>s\<in>set sats. {lowest_out s..highest_out s})
          \<subseteq> ?L \<inter> (\<Union>x\<in>set (takeWhile conn DW). {lowest_out x..highest_out x})"
      proof
        fix m assume "m \<in> ?L \<inter> (\<Union>s\<in>set sats. {lowest_out s..highest_out s})"
        then obtain s where mL: "m \<in> ?L" and s: "s \<in> set sats" and ms: "m \<in> {lowest_out s..highest_out s}" by blast
        have "?L \<inter> {lowest_out s..highest_out s} \<noteq> {}" using mL ms by blast
        hence "s \<in> set (takeWhile conn DW)" using conn_in[OF s] ov_conn[OF s] by blast
        thus "m \<in> ?L \<inter> (\<Union>x\<in>set (takeWhile conn DW). {lowest_out x..highest_out x})" using mL ms by blast
      qed
    next
      show "?L \<inter> (\<Union>x\<in>set (takeWhile conn DW). {lowest_out x..highest_out x})
          \<subseteq> ?L \<inter> (\<Union>s\<in>set sats. {lowest_out s..highest_out s})"
        using part by blast
    qed
    have "?L - (\<Union>x\<in>set (takeWhile conn DW). {lowest_out x..highest_out x})
        = ?L - (\<Union>s\<in>set sats. {lowest_out s..highest_out s})"
      using inter_eq by blast
    thus ?thesis using setout by simp
  qed
qed

text \<open>Assembly: the emitted output of @{const insert_beta_in_sats} for the per-key Sats is exactly the
  delta @{term \<open>NEWREACH - SINCE_old\<close>}.  Inl (no fire) \<Longrightarrow> no new reach (@{thm compute_sat_Inl_no_out})
  \<Longrightarrow> empty; Inr (fire) \<Longrightarrow> @{thm insert_into_active_inner_out} gives reach minus existing active outputs,
  which by the bridge (\<open>active_out_imp_seq\<close>/\<open>seq_imp_active_out\<close>) are exactly the old SINCE points.\<close>
text \<open>Lift to @{const insert_beta}: the per-key Sats/pseq it feeds @{const insert_beta_in_sats} are
  exactly those guaranteed wf by \<open>wf_sincei\<close> (empty when the key is fresh, via @{thm wf_Sats_empty_off}).\<close>
text \<open>Keystone of the \<alpha>-side C5 (and of @{thm fold_preserves_active_wf}'s cover): every SEQ-firing over the
  GROWN \<alpha>-set @{term ooov\<alpha>'} is covered by @{term \<open>kept \<union> unparked \<union> updated\<close>}.  Clean tp-coverage (no
  gapfree): the firing's \<beta>-tp @{term j} already had the trivial triple @{term \<open>(v,j,j)\<close>} over @{term ooov\<alpha>}, so
  input C5 placed it in an active Sat (\<rightarrow> kept/updated, region preserved by @{thm pseq_fn_sat_geom}/@{thm update_sat_geom})
  or a parked Seq (\<rightarrow> now active over @{term ooov\<alpha>'}, fires via @{thm active_beta_imp_fires}, promoted by
  @{thm split_passive_new_covers} to a POINT at @{term j} via @{thm compute_sat_Inr_shape}).\<close>
text \<open>Converse of @{thm active_beta_imp_fires} (for the C5 parked branch): if a parked Seq carrying the
  full @{term ooov\<alpha>'}-reach FIRES, its \<beta> is active over @{term ooov\<alpha>'}.  Contrapositive: a non-active \<beta>
  does NOT fire, so its Seq stays parked (@{thm split_passive_old_beta}).\<close>
lemma fires_imp_active:
  assumes inv':  "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>'}"
      and bj:    "(v, beta_tp s) \<in> ooov\<beta>"
      and seqr:  "sequence s = up (get_pseq Temporal.Past (beta_tp s) pseq')"
      and cs:    "compute_sat Temporal.Past (beta_tp s) I obs [beta_tp s ..< Suc (sequence s)] = (Inr sat_val, ov)"
  shows "active_beta proj ooov\<alpha>' ooov\<beta> I obs v (beta_tp s)"
proof -
  let ?b = "beta_tp s"
  have bseq: "?b \<le> sequence s" using seqr up_get_pseq_Past_ge[of ?b pseq'] by simp
  have gp: "get_pseq Temporal.Past ?b [?b ..< Suc (sequence s)] = Range ?b (sequence s)" by (rule get_pseq_upt[OF bseq])
  have ne: "qual_band I obs ?b (get_pseq Temporal.Past ?b [?b ..< Suc (sequence s)]) \<noteq> Empty"
    using cs by (auto simp: compute_sat_def Let_def split: if_splits)
  then obtain lo hi where qb: "qual_band I obs ?b (Ranges.Range ?b (sequence s)) = Ranges.Range lo hi"
    unfolding gp by (cases "qual_band I obs ?b (Ranges.Range ?b (sequence s))") auto
  let ?Q = "{i \<in> {?b..sequence s}. tp_qualifies I obs ?b i}"
  have fin: "finite ?Q" by auto
  have Qne: "?Q \<noteq> {}" and lo_eq: "lo = Min ?Q"
    using qb by (auto simp: qual_band_def Let_def split: if_splits)
  have loQ: "lo \<in> ?Q" using lo_eq Min_in[OF fin Qne] by simp
  hence blo: "?b \<le> lo" "lo \<le> sequence s" and tq: "tp_qualifies I obs ?b lo" by auto
  have run: "\<forall>m\<in>{?b+1..<lo+1}. (proj v, m) \<in> ooov\<alpha>'"
  proof
    fix m assume "m \<in> {?b+1..<lo+1}"
    hence m: "?b < m" "m \<le> lo" by auto
    have "m \<le> up (get_pseq Temporal.Past ?b pseq')" using m(2) blo(2) seqr by simp
    thus "(proj v, m) \<in> ooov\<alpha>'" using get_pseq_run_alpha[where proj=proj and v=v, OF inv'] m(1) by blast
  qed
  have "(v, lo, ?b) \<in> SEQ proj ooov\<alpha>' ooov\<beta>"
    unfolding SEQ_def using blo(1) bj run by auto
  thus ?thesis using tq by (auto simp: active_beta_def)
qed

text \<open>(A) core: @{const update_alpha_sats} preserves @{const wf_Sats} over the grown \<alpha>-set @{term ooov\<alpha>'}.
  Minimal hyps (the 5).  Parked C3/C7/C8 from @{thm update_alpha_sats_parked_wf}; active C1/C2/C4/C6 from
  @{thm fold_preserves_active_wf} (kept base + unparked@updated, nopart via @{thm nopart_from_pieces},
  cover via @{thm cover_per_cluster_from_union}+\<open>update_alpha_union_cover\<close>); C5 active via the union
  cover + @{thm apply_updates_list_covers}, parked via @{thm fires_imp_active} (contrapositive) + @{thm split_passive_old_beta}.\<close>
lemma merge_sat_into_active_run_covered:
  assumes a: "\<forall>k\<in>{lowest_tp sat + 1 .. lowest_out sat}. (proj v, k) \<in> ooov\<alpha>"
      and b: "\<forall>s\<in>set sats. \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>"
  shows "\<forall>s\<in>set (fst (merge_sat_into_active mode sat connects sats)). \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>"
proof -
  let ?pre  = "map snd (takeWhile (\<lambda>(b,s). \<not>b) (zip connects sats))"
  let ?mid  = "map snd (takeWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip connects sats)))"
  let ?post = "map snd (dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip connects sats)))"
  have meq: "fst (merge_sat_into_active mode sat connects sats) = ?pre @ [fst (chain_merge mode sat ?mid [])] @ ?post"
    by (simp add: merge_sat_into_active_def Let_def split: prod.split)
  have pre_sub: "set ?pre \<subseteq> set sats"
  proof
    fix x assume "x \<in> set ?pre"
    then obtain c where "(c,x) \<in> set (takeWhile (\<lambda>(b,s). \<not>b) (zip connects sats))" by auto
    hence "(c,x) \<in> set (zip connects sats)" by (meson set_takeWhileD)
    thus "x \<in> set sats" by (rule set_zip_rightD)
  qed
  have mid_sub: "set ?mid \<subseteq> set sats"
  proof
    fix x assume "x \<in> set ?mid"
    then obtain c where "(c,x) \<in> set (takeWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip connects sats)))" by auto
    hence "(c,x) \<in> set (zip connects sats)" by (meson set_dropWhileD set_takeWhileD)
    thus "x \<in> set sats" by (rule set_zip_rightD)
  qed
  have post_sub: "set ?post \<subseteq> set sats"
  proof
    fix x assume "x \<in> set ?post"
    then obtain c where "(c,x) \<in> set (dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip connects sats)))" by auto
    hence "(c,x) \<in> set (zip connects sats)" by (meson set_dropWhileD)
    thus "x \<in> set sats" by (rule set_zip_rightD)
  qed
  have live_mid: "\<forall>s\<in>set ?mid. \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>" using b mid_sub by blast
  have live_cc: "\<forall>k\<in>{lowest_tp (fst (chain_merge mode sat ?mid [])) + 1 .. lowest_out (fst (chain_merge mode sat ?mid []))}. (proj v, k) \<in> ooov\<alpha>"
    by (rule chain_merge_run_covered[where proj=proj and v=v, OF a live_mid])
  show ?thesis unfolding meq using b live_cc pre_sub post_sub by auto
qed

lemma insert_into_active_inner_run_covered:
  assumes a: "\<forall>k\<in>{lowest_tp sat + 1 .. lowest_out sat}. (proj v, k) \<in> ooov\<alpha>"
      and b: "\<forall>s\<in>set A. \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>"
  shows "\<forall>s\<in>set (fst (insert_into_active_inner mode A sat f)). \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>"
proof (cases "list_all Not (map (\<lambda>sa. is_connected mode sat sa \<or> is_connected mode sa sat) A)")
  case True
  hence "fst (insert_into_active_inner mode A sat f) = sort_key highest_tp (A @ [sat])"
    by (simp add: insert_into_active_inner_def Let_def)
  thus ?thesis using a b by auto
next
  case False
  hence "fst (insert_into_active_inner mode A sat f)
       = fst (merge_sat_into_active mode sat (map (\<lambda>sa. is_connected mode sat sa \<or> is_connected mode sa sat) A) A)"
    by (simp add: insert_into_active_inner_def Let_def)
  thus ?thesis using merge_sat_into_active_run_covered[where proj=proj and v=v, OF a b] by simp
qed

lemma apply_updates_list_run_covered:
  assumes A: "\<forall>s\<in>set As. \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>"
      and U: "\<forall>x\<in>set updates. \<forall>k\<in>{lowest_tp x + 1 .. lowest_out x}. (proj v, k) \<in> ooov\<alpha>"
  shows "\<forall>s\<in>set (fst (apply_updates_list mode As updates res)). \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>"
proof -
  have "\<forall>s\<in>set (foldl (\<lambda>A x. fst (insert_into_active_inner mode A x False)) As updates). \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>"
    using A U
  proof (induct updates arbitrary: As)
    case Nil thus ?case by simp
  next
    case (Cons x xs)
    have xlive: "\<forall>k\<in>{lowest_tp x + 1 .. lowest_out x}. (proj v, k) \<in> ooov\<alpha>" using Cons.prems(2) by simp
    have step: "\<forall>s\<in>set (fst (insert_into_active_inner mode As x False)). \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>"
      by (rule insert_into_active_inner_run_covered[where proj=proj and v=v, OF xlive Cons.prems(1)])
    have xslive: "\<forall>x'\<in>set xs. \<forall>k\<in>{lowest_tp x' + 1 .. lowest_out x'}. (proj v, k) \<in> ooov\<alpha>" using Cons.prems(2) by simp
    have "foldl (\<lambda>A x. fst (insert_into_active_inner mode A x False)) As (x # xs)
        = foldl (\<lambda>A x. fst (insert_into_active_inner mode A x False)) (fst (insert_into_active_inner mode As x False)) xs" by simp
    thus ?case using Cons.hyps[OF step xslive] by simp
  qed
  thus ?thesis by (simp add: apply_updates_list_fst)
qed

text \<open>(A) lift: @{const insert_alpha} preserves \<open>wf_sincei\<close> (grows ooov\<alpha> by @{term "(v,i)"},
  back_index by @{const back_index_add_\<alpha>}).  Per-key: \<alpha>_key \<noteq> v is unchanged (upgrade ooov\<alpha>\<rightarrow>insert via
  @{thm wf_Sats_cong}); \<alpha>_key = v re-keys every \<beta>\<in>back_index_all_\<beta> v through \<open>wf_Sats_update_alpha_sats\<close>.\<close>
text \<open>(B) building block: after the \<alpha>-update, the new active outputs of @{const update_alpha_sats} cover
  exactly the SEQ-reach (= SINCE points) over the grown \<alpha>-set @{term ooov\<alpha>'}.  Immediate from the (A) core
  \<open>wf_Sats_update_alpha_sats\<close> + the output\<Leftrightarrow>SEQ bridge (\<open>active_out_imp_seq\<close>/\<open>seq_imp_active_out\<close>).\<close>
text \<open>(B) fold-output toolkit.  @{const chain_merge}'s result Sat (the merged cluster) has output
  range covering every input Sat's output (since @{const merge_sat} takes @{term min}/@{term max} of the
  output endpoints).\<close>
text \<open>@{const split_on_opt_time_active} keeps every Sat already in the @{term new} (fired) accumulator.\<close>
lemma split_active_new_mono:
  "set new \<subseteq> set (fst (snd (split_on_opt_time_active Temporal.Past xs old new acc obs I)))"
proof (induction xs arbitrary: old new acc)
  case Nil thus ?case by simp
next
  case (Cons sat xs)
  let ?pa = "qual_band I obs (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))"
  let ?ca = "qual_band I obs (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))"
  show ?case
  proof (cases "new_output sat ?pa \<or> new_output sat ?ca")
    case True
    obtain sat' out where us: "update_sat Temporal.Past sat ?pa ?ca = (sat', out)"
      by (cases "update_sat Temporal.Past sat ?pa ?ca") auto
    have "split_on_opt_time_active Temporal.Past (sat#xs) old new acc obs I
        = split_on_opt_time_active Temporal.Past xs old (sat'#new) (List.remdups (out @ acc)) obs I"
      using True us by (simp add: Let_def)
    thus ?thesis using Cons.IH[of old "sat'#new" "List.remdups (out @ acc)"]
      using local.Cons by fastforce
  next
    case False
    have "split_on_opt_time_active Temporal.Past (sat#xs) old new acc obs I
        = split_on_opt_time_active Temporal.Past xs (old @ [sat]) new acc obs I"
      using False by (simp add: Let_def)
    thus ?thesis using Cons.IH[of "old @ [sat]" new acc]
      using local.Cons by presburger
  qed
qed

text \<open>@{const split_on_opt_time_active} emits only into @{term acc} or the (extended, fired) updated Sats.\<close>
lemma split_active_out_in_updated:
  "set (snd (snd (split_on_opt_time_active Temporal.Past xs old new acc obs I)))
   \<subseteq> set acc \<union> (\<Union>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Past xs old new acc obs I))). {lowest_out s..highest_out s})"
proof (induction xs arbitrary: old new acc)
  case Nil thus ?case by simp
next
  case (Cons sat xs)
  let ?pa = "qual_band I obs (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))"
  let ?ca = "qual_band I obs (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))"
  show ?case
  proof (cases "new_output sat ?pa \<or> new_output sat ?ca")
    case True
    obtain sat' out where us: "update_sat Temporal.Past sat ?pa ?ca = (sat', out)"
      by (cases "update_sat Temporal.Past sat ?pa ?ca") auto
    have rec: "split_on_opt_time_active Temporal.Past (sat#xs) old new acc obs I
        = split_on_opt_time_active Temporal.Past xs old (sat'#new) (List.remdups (out @ acc)) obs I"
      using True us by (simp add: Let_def)
    have outsub: "set out \<subseteq> {lowest_out sat'..highest_out sat'}"
      using update_sat_out_in_sat[of Temporal.Past sat ?pa ?ca] us by simp
    have sv_in: "sat' \<in> set (fst (snd (split_on_opt_time_active Temporal.Past xs old (sat'#new) (List.remdups (out @ acc)) obs I)))"
      using split_active_new_mono[of "sat'#new" xs old "List.remdups (out @ acc)" obs I] by auto
    show ?thesis unfolding rec using Cons.IH[of old "sat'#new" "List.remdups (out @ acc)"] outsub sv_in by auto
  next
    case False
    have rec: "split_on_opt_time_active Temporal.Past (sat#xs) old new acc obs I
        = split_on_opt_time_active Temporal.Past xs (old @ [sat]) new acc obs I"
      using False by (simp add: Let_def)
    show ?thesis unfolding rec using Cons.IH[of "old @ [sat]" new acc] by simp
  qed
qed

text \<open>@{const split_on_opt_time_passive} (started empty) emits exactly the union of the unparked
  (newly-fired) Sats' output ranges — each fired Seq's emitted interval is that Sat's reach
  (@{thm compute_sat_Inr_shape}).\<close>
lemma split_passive_out_unparked_gen:
  "set acc = (\<Union>s\<in>set new. {lowest_out s..highest_out s}) \<Longrightarrow>
   set (snd (snd (split_on_opt_time_passive Temporal.Past xs old new acc obs I)))
   = (\<Union>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Past xs old new acc obs I))). {lowest_out s..highest_out s})"
proof (induction xs arbitrary: old new acc)
  case Nil thus ?case by simp
next
  case (Cons sat xs)
  obtain seq_sat r where cs: "compute_sat Temporal.Past (beta_tp sat) I obs [beta_tp sat ..< sequence sat + 1] = (seq_sat, r)"
    by fastforce
  show ?case
  proof (cases seq_sat)
    case (Inl seq_val)
    have rec: "split_on_opt_time_passive Temporal.Past (sat#xs) old new acc obs I
        = split_on_opt_time_passive Temporal.Past xs (old @ [seq_val]) new acc obs I"
      using cs Inl by (simp add: Let_def)
    show ?thesis unfolding rec using Cons.IH[OF Cons.prems] by blast
  next
    case (Inr sat_val)
    have rne: "r \<noteq> Empty" using cs[unfolded Inr] by (auto simp: compute_sat_def Let_def split: if_splits)
    have sv: "lowest_out sat_val = low r \<and> highest_out sat_val = up r"
      using compute_sat_Inr_shape[OF cs[unfolded Inr]] by simp
    have rec: "split_on_opt_time_passive Temporal.Past (sat#xs) old new acc obs I
        = split_on_opt_time_passive Temporal.Past xs old (sat_val # new) (List.remdups ([low r ..< up r + 1] @ acc)) obs I"
      using cs Inr rne by (simp add: Let_def)
    have hyp': "set (List.remdups ([low r ..< up r + 1] @ acc)) = (\<Union>s\<in>set (sat_val # new). {lowest_out s..highest_out s})"
      using Cons.prems sv by auto
    show ?thesis unfolding rec using Cons.IH[OF hyp'] by blast
  qed
qed

text \<open>Soundness assembly: every point @{const update_sats_time} emits lies in the new active reach.\<close>
lemma update_sats_time_out_sound:
  "set (snd (update_sats_time Temporal.Past sats obs I))
   \<subseteq> (\<Union>s\<in>set (active (fst (update_sats_time Temporal.Past sats obs I))). {lowest_out s..highest_out s})"
proof -
  obtain prk unp out where sp:
    "split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs I = (prk, unp, out)"
    by (cases "split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs I") auto
  obtain kept upd out' where sa:
    "split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs I = (kept, upd, out')"
    by (cases "split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs I") auto
  obtain nact out'' where au:
    "apply_updates_list Temporal.Past kept (unp @ upd) [] = (nact, out'')"
    by (cases "apply_updates_list Temporal.Past kept (unp @ upd) []") auto
  have fst_eq: "active (fst (update_sats_time Temporal.Past sats obs I)) = nact"
    using sp sa au by (simp add: update_sats_time_def Let_def)
  have snd_sub: "set (snd (update_sats_time Temporal.Past sats obs I)) \<subseteq> set out \<union> set out' \<union> set out''"
    using sp sa au by (auto simp: update_sats_time_def Let_def)
  have nact_super: "(\<Union>s\<in>set kept. {lowest_out s..highest_out s}) \<union> (\<Union>s\<in>set (unp @ upd). {lowest_out s..highest_out s})
                    \<subseteq> (\<Union>s\<in>set nact. {lowest_out s..highest_out s})"
    using apply_updates_list_reach_super[where A=kept and updates="unp @ upd" and mode=Temporal.Past and res="[]"] au by simp
  have out_sub: "set out \<subseteq> (\<Union>s\<in>set nact. {lowest_out s..highest_out s})"
  proof -
    have "set (snd (snd (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs I)))
        = (\<Union>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs I))). {lowest_out s..highest_out s})"
      by (rule split_passive_out_unparked_gen) simp
    thus ?thesis using sp nact_super by auto
  qed
  have out'_sub: "set out' \<subseteq> (\<Union>s\<in>set nact. {lowest_out s..highest_out s})"
  proof -
    have "set (snd (snd (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs I)))
        \<subseteq> set [] \<union> (\<Union>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs I))). {lowest_out s..highest_out s})"
      by (rule split_active_out_in_updated)
    thus ?thesis using sa nact_super by auto
  qed
  have out''_sub: "set out'' \<subseteq> (\<Union>s\<in>set nact. {lowest_out s..highest_out s})"
    using apply_updates_list_out_sound[where A=kept and updates="unp @ upd" and mode=Temporal.Past and res="[]"] au by simp
  show ?thesis using fst_eq snd_sub out_sub out'_sub out''_sub by auto
qed

text \<open>@{const pseq_fn_sat} (the \<alpha>-remap of an active Sat) only changes @{const seq}; the output range is kept.\<close>
text \<open>The emitted output of @{const update_sats_time} is disjoint from the original active reach (the
  @{term old_reach} filter): no already-covered verdict is re-emitted.\<close>
text \<open>(B) per-\<beta>, the \<subseteq> direction (soundness): @{const update_alpha_sats}'s emitted output is contained
  in the SINCE delta over the grown \<alpha>-set.  Combines \<open>update_alpha_new_reach\<close> (new reach = newSINCE),
  @{thm update_sats_time_out_sound} (emitted \<subseteq> new reach), and \<open>update_sats_time_out_disj\<close> (emitted
  avoids old reach = oldSINCE via the bridge \<open>active_out_imp_seq\<close>/\<open>seq_imp_active_out\<close>).\<close>
text \<open>(B) coverage building block: @{const update_sat} extends a (well-formed) Sat's output range by
  exactly the points it emits — the new range is the old range plus the emitted delta.\<close>
lemma update_sat_reach_eq:
  assumes "lowest_tp sat \<le> lowest_out sat" and "lowest_out sat \<le> highest_out sat" and "highest_out sat \<le> seq sat"
  shows "{lowest_out (fst (update_sat Temporal.Past sat prev_r curr_r)) .. highest_out (fst (update_sat Temporal.Past sat prev_r curr_r))}
       = {lowest_out sat .. highest_out sat} \<union> set (snd (update_sat Temporal.Past sat prev_r curr_r))"
  using assms by (auto simp: update_sat_def Let_def split: Ranges.split)

text \<open>@{const split_on_opt_time_active}: the emitted accumulator only grows, and the kept (old) Sats
  come from the input.\<close>
lemma split_active_acc_mono:
  "set acc \<subseteq> set (snd (snd (split_on_opt_time_active Temporal.Past xs old new acc obs I)))"
proof (induction xs arbitrary: old new acc)
  case Nil thus ?case by simp
next
  case (Cons sat xs)
  let ?pa = "qual_band I obs (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))"
  let ?ca = "qual_band I obs (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))"
  show ?case
  proof (cases "new_output sat ?pa \<or> new_output sat ?ca")
    case True
    obtain sat' out where us: "update_sat Temporal.Past sat ?pa ?ca = (sat', out)" by (cases "update_sat Temporal.Past sat ?pa ?ca") auto
    have "split_on_opt_time_active Temporal.Past (sat#xs) old new acc obs I = split_on_opt_time_active Temporal.Past xs old (sat'#new) (List.remdups (out @ acc)) obs I"
      using True us by (simp add: Let_def)
    thus ?thesis using Cons.IH[where old=old and new="sat'#new" and acc="List.remdups (out @ acc)"] by auto
  next
    case False
    have "split_on_opt_time_active Temporal.Past (sat#xs) old new acc obs I = split_on_opt_time_active Temporal.Past xs (old @ [sat]) new acc obs I"
      using False by (simp add: Let_def)
    thus ?thesis using Cons.IH[where old="old @ [sat]" and new=new and acc=acc] by simp
  qed
qed

lemma split_active_old_subset:
  "set (fst (split_on_opt_time_active Temporal.Past xs old new acc obs I)) \<subseteq> set old \<union> set xs"
proof (induction xs arbitrary: old new acc)
  case Nil thus ?case by simp
next
  case (Cons sat xs)
  let ?pa = "qual_band I obs (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))"
  let ?ca = "qual_band I obs (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))"
  show ?case
  proof (cases "new_output sat ?pa \<or> new_output sat ?ca")
    case True
    obtain sat' out where us: "update_sat Temporal.Past sat ?pa ?ca = (sat', out)" by (cases "update_sat Temporal.Past sat ?pa ?ca") auto
    have "split_on_opt_time_active Temporal.Past (sat#xs) old new acc obs I = split_on_opt_time_active Temporal.Past xs old (sat'#new) (List.remdups (out @ acc)) obs I"
      using True us by (simp add: Let_def)
    thus ?thesis using Cons.IH[of old "sat'#new" "List.remdups (out @ acc)"] by auto
  next
    case False
    have "split_on_opt_time_active Temporal.Past (sat#xs) old new acc obs I = split_on_opt_time_active Temporal.Past xs (old @ [sat]) new acc obs I"
      using False by (simp add: Let_def)
    thus ?thesis using Cons.IH[of "old @ [sat]" new acc] by auto
  qed
qed

text \<open>@{const split_on_opt_time_active}: the updated (extended) Sats' reach lies in @{term new} \<union> the
  inputs' reach \<union> the emitted output (each fired Sat is its old range plus its emitted delta,
  @{thm update_sat_reach_eq}).\<close>
lemma split_active_upd_reach:
  "\<forall>s\<in>set xs. lowest_tp s \<le> lowest_out s \<and> lowest_out s \<le> highest_out s \<and> highest_out s \<le> seq s \<Longrightarrow>
   (\<Union>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Past xs old new acc obs I))). {lowest_out s..highest_out s})
   \<subseteq> (\<Union>s\<in>set new. {lowest_out s..highest_out s}) \<union> (\<Union>s\<in>set xs. {lowest_out s..highest_out s})
     \<union> set (snd (snd (split_on_opt_time_active Temporal.Past xs old new acc obs I)))"
proof (induction xs arbitrary: old new acc)
  case Nil thus ?case by simp
next
  case (Cons sat xs)
  let ?pa = "qual_band I obs (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))"
  let ?ca = "qual_band I obs (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))"
  have bnd: "lowest_tp sat \<le> lowest_out sat \<and> lowest_out sat \<le> highest_out sat \<and> highest_out sat \<le> seq sat"
    using Cons.prems by simp
  have bnds_xs: "\<forall>s\<in>set xs. lowest_tp s \<le> lowest_out s \<and> lowest_out s \<le> highest_out s \<and> highest_out s \<le> seq s"
    using Cons.prems by simp
  show ?case
  proof (cases "new_output sat ?pa \<or> new_output sat ?ca")
    case True
    obtain sat' out where us: "update_sat Temporal.Past sat ?pa ?ca = (sat', out)" by (cases "update_sat Temporal.Past sat ?pa ?ca") auto
    have rec: "split_on_opt_time_active Temporal.Past (sat#xs) old new acc obs I
        = split_on_opt_time_active Temporal.Past xs old (sat'#new) (List.remdups (out @ acc)) obs I"
      using True us by (simp add: Let_def)
    have sat'_reach: "{lowest_out sat'..highest_out sat'} = {lowest_out sat..highest_out sat} \<union> set out"
      using update_sat_reach_eq[of sat ?pa ?ca] bnd us by simp
    have outsub: "set out \<subseteq> set (snd (snd (split_on_opt_time_active Temporal.Past xs old (sat'#new) (List.remdups (out @ acc)) obs I)))"
      using split_active_acc_mono[of "List.remdups (out @ acc)" xs old "sat'#new" obs I] by auto
    show ?thesis unfolding rec using Cons.IH[OF bnds_xs, of old "sat'#new" "List.remdups (out @ acc)"] sat'_reach outsub by auto
  next
    case False
    have rec: "split_on_opt_time_active Temporal.Past (sat#xs) old new acc obs I
        = split_on_opt_time_active Temporal.Past xs (old @ [sat]) new acc obs I"
      using False by (simp add: Let_def)
    show ?thesis unfolding rec using Cons.IH[OF bnds_xs, of "old @ [sat]" new acc] by auto
  qed
qed

lemma apply_updates_list_reach_subset:
  assumes wfobs: "wf_obs_seq obs"
      and kc1: "\<forall>a\<in>set kept. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v a"
      and kc2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) kept"
      and kc4: "\<not> overlap kept Temporal.Past"
      and kc6: "\<forall>a\<in>set kept. sat_endpoints_ok I obs a"
      and uwf: "\<forall>x\<in>set updates. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x \<and> sat_endpoints_ok I obs x"
  shows "(\<Union>s\<in>set (fst (apply_updates_list Temporal.Past kept updates [])). {lowest_out s..highest_out s})
       \<subseteq> (\<Union>s\<in>set kept. {lowest_out s..highest_out s}) \<union> (\<Union>s\<in>set updates. {lowest_out s..highest_out s})"
proof -
  have inv0: "cl_inv proj I obs ooov\<alpha> ooov\<beta> v (map (\<lambda>a. {a}) kept)"
    by (rule cl_inv_singletons[OF wfobs kc1 kc2 kc4 kc6])
  obtain Css' where F: "foldl (\<lambda>A x. fst (insert_into_active_inner Temporal.Past A x False)) (map set_merge (map (\<lambda>a. {a}) kept)) updates = map set_merge Css'"
    and inv': "cl_inv proj I obs ooov\<alpha> ooov\<beta> v Css'"
    and un': "\<Union> (set Css') = \<Union> (set (map (\<lambda>a. {a}) kept)) \<union> set updates"
    using cluster_fold[OF wfobs inv0 uwf] by blast
  have msingle: "map set_merge (map (\<lambda>a. {a}) kept) = kept" by (simp add: set_merge_singleton comp_def)
  have bridge: "fst (apply_updates_list Temporal.Past kept updates []) = map set_merge Css'"
    using F msingle by (simp add: apply_updates_list_fst)
  have un: "\<Union> (set Css') = set kept \<union> set updates" using un' by auto
  have "(\<Union>s\<in>set (fst (apply_updates_list Temporal.Past kept updates [])). {lowest_out s..highest_out s})
      = (\<Union>S\<in>set Css'. {lowest_out (set_merge S)..highest_out (set_merge S)})"
    using bridge by auto
  also have "\<dots> \<subseteq> (\<Union>S\<in>set Css'. \<Union>e\<in>S. {lowest_out e..highest_out e})"
  proof (rule UN_mono[OF subset_refl])
    fix S assume "S \<in> set Css'"
    hence cv: "output_convex S" using inv' by (auto simp: cl_inv_def)
    show "{lowest_out (set_merge S)..highest_out (set_merge S)} \<subseteq> (\<Union>e\<in>S. {lowest_out e..highest_out e})"
      using cv by (auto simp: output_convex_def set_merge_sel)
  qed
  also have "\<dots> = (\<Union>e\<in>\<Union>(set Css'). {lowest_out e..highest_out e})" by auto
  also have "\<dots> = (\<Union>s\<in>set kept. {lowest_out s..highest_out s}) \<union> (\<Union>s\<in>set updates. {lowest_out s..highest_out s})"
    using un by auto
  finally show ?thesis .
qed

text \<open>(B) per-\<beta> output = SINCE-delta.  \<subseteq> is \<open>update_alpha_out_subset\<close>.  \<supseteq> (coverage): every new
  SINCE point is in the new active reach (= newSINCE, \<open>update_alpha_new_reach\<close>), which by the no-bridge
  fold (@{thm apply_updates_list_reach_subset}) lies in the old reach \<union> the emitted output; not being old,
  it is emitted and survives the @{term old_reach} filter.\<close>
lemma insert_time_dom:
  "(fst (insert_time Temporal.Past tp obs' I back_index sats_seqs) \<alpha>_key = None)
     = (\<alpha>_key \<notin> fst ` set back_index)"
  by (simp add: insert_time_def Let_def map_of_zip_map set_back_index_all_\<alpha>)

lemma insert_time_lookup:
  assumes a: "sats_seqs \<alpha>_key = Some (inner, pseq)" and m: "\<alpha>_key \<in> fst ` set back_index"
  shows "fst (insert_time Temporal.Past tp obs' I back_index sats_seqs) \<alpha>_key
       = Some (map_of (zip (back_index_all_\<beta> \<alpha>_key back_index)
              (map (\<lambda>\<beta>. fst (case inner \<beta> of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Past sats obs' I))
                   (back_index_all_\<beta> \<alpha>_key back_index))), pseq)"
  using a m by (simp add: insert_time_def Let_def map_of_zip_map set_back_index_all_\<alpha> comp_def)


definition active_seq_maximal :: "('a list \<Rightarrow> 'a list) \<Rightarrow> ('a list \<times> tp) set \<Rightarrow> 'a list \<Rightarrow> Sats \<Rightarrow> bool" where
  "active_seq_maximal proj ooov\<alpha> v sats \<longleftrightarrow> (\<forall>s \<in> set (active sats). (proj v, seq s + 1) \<notin> ooov\<alpha>)"

definition parked_seq_maximal :: "('a list \<Rightarrow> 'a list) \<Rightarrow> ('a list \<times> tp) set \<Rightarrow> 'a list \<Rightarrow> Sats \<Rightarrow> bool" where
  "parked_seq_maximal proj ooov\<alpha> v sats \<longleftrightarrow> (\<forall>s \<in> set (parked sats). beta_tp s \<le> sequence s \<and> (proj v, sequence s + 1) \<notin> ooov\<alpha>)"


lemma qual_band_obs_insert_mono:
  assumes wf:     "wf_obs_seq obs"
    and notlit:   "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
    and tslo:     "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
    and tshi:     "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
    and r:        "qual_band I obs j (Ranges.Range lo hi) = Range a b"
    and r':       "qual_band I (insert_into_obsseq tp ts obs) j (Ranges.Range lo hi) = Range a' b'"
  shows "a' \<le> a \<and> b \<le> b'"
proof -
  have wf': "wf_obs_seq (insert_into_obsseq tp ts obs)"
    by (rule wf_obs_seq_insert_into_obsseq[OF wf notlit tslo tshi])
  have am: "in_range a (qual_band I obs j (Ranges.Range lo hi))"
    using r qual_band_le[OF r] by (simp add: in_range_def)
  have aq: "tp_qualifies I obs j a" and ar: "in_range a (Ranges.Range lo hi)"
    using qual_band_in_range[OF wf] am by auto
  have aq': "tp_qualifies I (insert_into_obsseq tp ts obs) j a"
    by (rule approximation_obs_mono[OF wf notlit tslo tshi aq])
  have "in_range a (qual_band I (insert_into_obsseq tp ts obs) j (Ranges.Range lo hi))"
    using qual_band_in_range[OF wf'] aq' ar by auto
  hence A: "a' \<le> a" using r' by (simp add: in_range_def)
  have bm: "in_range b (qual_band I obs j (Ranges.Range lo hi))"
    using r qual_band_le[OF r] by (simp add: in_range_def)
  have bq: "tp_qualifies I obs j b" and br: "in_range b (Ranges.Range lo hi)"
    using qual_band_in_range[OF wf] bm by auto
  have bq': "tp_qualifies I (insert_into_obsseq tp ts obs) j b"
    by (rule approximation_obs_mono[OF wf notlit tslo tshi bq])
  have "in_range b (qual_band I (insert_into_obsseq tp ts obs) j (Ranges.Range lo hi))"
    using qual_band_in_range[OF wf'] bq' br by auto
  hence B: "b \<le> b'" using r' by (simp add: in_range_def)
  show ?thesis using A B by simp
qed

lemma update_sat_time_wf:
  assumes wfobs:  "wf_obs_seq obs"
      and old:    "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sat"
      and eok:    "sat_endpoints_ok I obs sat"
      and live:   "\<forall>k\<in>{lowest_tp sat + 1 .. lowest_out sat}. (proj v, k) \<in> ooov\<alpha>"
      and seqmax: "(proj v, seq sat + 1) \<notin> ooov\<alpha>"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
  shows "wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v
           (fst (update_sat Temporal.Past sat (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))
                                              (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))))"
proof -
  obtain a1 b1 a2 b2 where
        apl: "qual_band I obs (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)) = Range a1 b1"
    and aph: "qual_band I obs (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)) = Range a2 b2"
    and lo_eq: "lowest_out sat = max a1 (lowest_tp sat)"
    and ho_eq: "highest_out sat = min b2 (seq sat)"
    and a2ho: "a2 \<le> highest_out sat"
    using eok  by (auto simp: sat_endpoints_ok_def)
  from old have preo: "wf_Sat_pre Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sat"
    and outo: "{lowest_out sat..highest_out sat} = {q. \<exists>j. (v,q,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> lowest_tp sat \<le> j \<and> j \<le> highest_tp sat \<and> tp_qualifies I obs j q}"
    and rso: "region_subsumes proj I obs ooov\<alpha> v sat"
    by (auto simp: wf_Sat_def)
  from preo have ltht: "lowest_tp sat \<le> highest_tp sat"
    and loho: "lowest_out sat \<le> highest_out sat"
    and lolt: "lowest_tp sat \<le> lowest_out sat"
    and htho: "highest_tp sat \<le> highest_out sat"
    and hoseq: "highest_out sat \<le> seq sat"
    and ltseq: "lowest_tp sat \<le> seq sat"
    and blt\<beta>: "(v, lowest_tp sat) \<in> ooov\<beta>"
    and bht\<beta>: "(v, highest_tp sat) \<in> ooov\<beta>"
    and ptop: "\<forall>i\<in>{highest_tp sat + 1 .. seq sat}. (proj v, i) \<in> ooov\<alpha>"
    by (auto simp: wf_Sat_pre_Past_unfold)
  have Sobs': "wf_obs_seq obs'" unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  have ab1: "a1 \<le> b1" using qual_band_le[OF apl] .
  have ab2: "a2 \<le> b2" using qual_band_le[OF aph] .
  have a1m: "in_range a1 (qual_band I obs (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using apl ab1 by (simp add: in_range_def)
  have a1q: "tp_qualifies I obs (lowest_tp sat) a1" and a1r: "in_range a1 (Ranges.Range (lowest_tp sat) (seq sat))"
    using qual_band_in_range[OF wfobs] a1m by auto
  have ial: "tp_qualifies I obs' (lowest_tp sat) a1"
    unfolding obs' by (rule approximation_obs_mono[OF wfobs notlit tslo tshi a1q])
  have a1m': "in_range a1 (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using qual_band_in_range[OF Sobs'] ial a1r by auto
  obtain a1' b1' where apl': "qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)) = Range a1' b1'"
    using a1m' by (cases "qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))") (auto simp: in_range_def)
  have a2m: "in_range a2 (qual_band I obs (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using aph ab2 by (simp add: in_range_def)
  have a2q: "tp_qualifies I obs (highest_tp sat) a2" and a2r: "in_range a2 (Ranges.Range (lowest_tp sat) (seq sat))"
    using qual_band_in_range[OF wfobs] a2m by auto
  have iah: "tp_qualifies I obs' (highest_tp sat) a2"
    unfolding obs' by (rule approximation_obs_mono[OF wfobs notlit tslo tshi a2q])
  have a2m': "in_range a2 (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using qual_band_in_range[OF Sobs'] iah a2r by auto
  obtain a2' b2' where aph': "qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)) = Range a2' b2'"
    using a2m' by (cases "qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))") (auto simp: in_range_def)
  have gl: "a1' \<le> a1 \<and> b1 \<le> b1'"
    by (rule qual_band_obs_insert_mono[OF wfobs notlit tslo tshi apl apl'[unfolded obs']])
  have gh: "a2' \<le> a2 \<and> b2 \<le> b2'"
    by (rule qual_band_obs_insert_mono[OF wfobs notlit tslo tshi aph aph'[unfolded obs']])
  have a1lo: "a1' \<le> lowest_out sat" using gl lo_eq by (simp add: max.coboundedI1)
  have b2ho: "highest_out sat \<le> b2'" using gh ho_eq by (simp add: min.coboundedI1)
  have res_eq: "fst (update_sat Temporal.Past sat (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))) (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))))
              = Sat (lowest_tp sat) (highest_tp sat) (seq sat) (max a1' (lowest_tp sat)) (min b2' (seq sat))"
    unfolding apl' aph' using a1lo b2ho by (simp add: update_sat_def Let_def min_def max_def)
  have Sobs': "wf_obs_seq obs'" unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  have flt: "find (inside_tp (lowest_tp sat)) obs' = Some (obs_cover (lowest_tp sat) obs')" by (rule wf_obs_seq_find[OF Sobs'])
  have fht: "find (inside_tp (highest_tp sat)) obs' = Some (obs_cover (highest_tp sat) obs')" by (rule wf_obs_seq_find[OF Sobs'])
  have bound: "\<And>j q. lowest_tp sat \<le> j \<Longrightarrow> j \<le> highest_tp sat \<Longrightarrow> j \<le> q \<Longrightarrow> (\<forall>k\<in>{j+1..q}. (proj v,k) \<in> ooov\<alpha>)
                 \<Longrightarrow> tp_qualifies I obs' j q \<Longrightarrow> q \<in> {max a1' (lowest_tp sat) .. min b2' (seq sat)}"
  proof -
    fix j q assume ltj: "lowest_tp sat \<le> j" and jht: "j \<le> highest_tp sat"
      and jq: "j \<le> q" and runj: "\<forall>k\<in>{j+1..q}. (proj v,k) \<in> ooov\<alpha>" and irq: "tp_qualifies I obs' j q"
    have qseq: "q \<le> seq sat"
    proof (rule ccontr)
      assume "\<not> q \<le> seq sat" hence "seq sat + 1 \<le> q" by simp
      moreover have "j + 1 \<le> seq sat + 1" using jht htho hoseq by simp
      ultimately have "seq sat + 1 \<in> {j+1..q}" by simp
      hence "(proj v, seq sat + 1) \<in> ooov\<alpha>" using runj by blast
      thus False using seqmax by simp
    qed
    have qmem: "in_range q (qual_band I obs' j (Ranges.Range (lowest_tp sat) (seq sat)))"
      using qual_band_in_range[OF Sobs'] irq ltj jq qseq by (auto simp: in_range_def)
    then obtain aj bj where apj: "qual_band I obs' j (Ranges.Range (lowest_tp sat) (seq sat)) = Range aj bj"
      by (cases "qual_band I obs' j (Ranges.Range (lowest_tp sat) (seq sat))") (auto simp: in_range_def)
    have qaj: "aj \<le> q" and qbj: "q \<le> bj" using qmem apj by (auto simp: in_range_def)
    have el: "a1' \<le> aj" by (rule qual_band_min_anchor_mono[OF Sobs' ltj apl' apj])
    have eh: "bj \<le> b2'" by (rule qual_band_max_anchor_mono[OF Sobs' jht apj aph'])
    have "a1' \<le> q" using el qaj by simp
    hence ql: "max a1' (lowest_tp sat) \<le> q" using ltj jq by simp
    have "q \<le> b2'" using eh qbj by simp
    hence "q \<le> min b2' (seq sat)" using qseq by simp
    with ql show "q \<in> {max a1' (lowest_tp sat) .. min b2' (seq sat)}" by simp
  qed
  have reach': "{max a1' (lowest_tp sat) .. min b2' (seq sat)} = {q. \<exists>j. (v,q,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> lowest_tp sat \<le> j \<and> j \<le> highest_tp sat \<and> tp_qualifies I obs' j q}"
  proof (rule equalityI; rule subsetI)
    fix q assume qin: "q \<in> {max a1' (lowest_tp sat) .. min b2' (seq sat)}"
    have qlt: "lowest_tp sat \<le> q" and qa1': "a1' \<le> q" and qseq: "q \<le> seq sat" and qb2': "q \<le> b2'" using qin by auto
    consider (mid) "lowest_out sat \<le> q \<and> q \<le> highest_out sat" | (low) "q < lowest_out sat" | (high) "highest_out sat < q" by linarith
    then show "q \<in> {q. \<exists>j. (v,q,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> lowest_tp sat \<le> j \<and> j \<le> highest_tp sat \<and> tp_qualifies I obs' j q}"
    proof cases
      case mid
      hence "q \<in> {lowest_out sat .. highest_out sat}" by simp
      with outo obtain j where j: "(v,q,j) \<in> SEQ proj ooov\<alpha> ooov\<beta>" "lowest_tp sat \<le> j" "j \<le> highest_tp sat" "tp_qualifies I obs j q" by blast
      have "tp_qualifies I obs' j q" using j(4) unfolding obs' by (rule approximation_obs_mono[OF wfobs notlit tslo tshi])
      with j(1,2,3) show ?thesis by blast
    next
      case low
      have lolt: "lowest_tp sat < lowest_out sat" using qlt low by simp
      have loa1: "lowest_out sat = a1" using lo_eq lolt by (simp add: max_def split: if_splits)
      have qb1: "q \<le> b1'" using low loa1 ab1 conjunct2[OF gl] by simp
      have runlt: "\<forall>k\<in>{lowest_tp sat+1..q}. (proj v,k) \<in> ooov\<alpha>" using live low by auto
      have "(v,q,lowest_tp sat) \<in> SEQ proj ooov\<alpha> ooov\<beta>" using qlt blt\<beta> runlt by (auto simp: SEQ_def)
      moreover have "tp_qualifies I obs' (lowest_tp sat) q"
      proof -
        have "in_range q (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
          using qa1' qb1 apl' by (simp add: in_range_def)
        thus ?thesis using qual_band_in_range[OF Sobs'] by auto
      qed
      ultimately show ?thesis using ltht by blast
    next
      case high
      have qa2': "a2' \<le> q" using high a2ho conjunct1[OF gh] by simp
      have runht: "\<forall>k\<in>{highest_tp sat+1..q}. (proj v,k) \<in> ooov\<alpha>" using ptop qseq by auto
      have "(v,q,highest_tp sat) \<in> SEQ proj ooov\<alpha> ooov\<beta>" using high htho bht\<beta> runht by (auto simp: SEQ_def)
      moreover have "tp_qualifies I obs' (highest_tp sat) q"
      proof -
        have "in_range q (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
          using qa2' qb2' aph' by (simp add: in_range_def)
        thus ?thesis using qual_band_in_range[OF Sobs'] by auto
      qed
      ultimately show ?thesis using ltht by blast
    qed
  next
    fix q assume "q \<in> {q. \<exists>j. (v,q,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> lowest_tp sat \<le> j \<and> j \<le> highest_tp sat \<and> tp_qualifies I obs' j q}"
    then obtain j where jb1: "lowest_tp sat \<le> j" and jb2: "j \<le> highest_tp sat" and sqj: "(v,q,j) \<in> SEQ proj ooov\<alpha> ooov\<beta>" and irj: "tp_qualifies I obs' j q" by blast
    have jq: "j \<le> q" and rj: "\<forall>k\<in>{j+1..q}. (proj v,k) \<in> ooov\<alpha>" using sqj by (auto simp: SEQ_def)
    show "q \<in> {max a1' (lowest_tp sat) .. min b2' (seq sat)}" by (rule bound[OF jb1 jb2 jq rj irj])
  qed
  have loslo: "max a1' (lowest_tp sat) \<le> lowest_out sat" using conjunct1[OF gl] lo_eq by (metis max.mono order_refl)
  have hosho: "highest_out sat \<le> min b2' (seq sat)" using conjunct2[OF gh] ho_eq by (metis min.mono order_refl)
  have lo'ho': "max a1' (lowest_tp sat) \<le> min b2' (seq sat)" using loslo hosho loho by linarith
  have rs': "region_subsumes proj I obs' ooov\<alpha> v (Sat (lowest_tp sat) (highest_tp sat) (seq sat) (max a1' (lowest_tp sat)) (min b2' (seq sat)))"
    unfolding region_subsumes_def Sat.sel
  proof (intro allI impI, elim conjE)
    fix tp i assume tlt: "lowest_tp sat \<le> tp" and tht: "tp \<le> highest_tp sat" and ti: "tp \<le> i"
      and iri: "tp_qualifies I obs' tp i" and runi: "\<forall>k\<in>{tp+1..<i+1}. (proj v,k) \<in> ooov\<alpha>"
    have run': "\<forall>k\<in>{tp+1..i}. (proj v,k) \<in> ooov\<alpha>" using runi by auto
    have "i \<in> {max a1' (lowest_tp sat) .. min b2' (seq sat)}" by (rule bound[OF tlt tht ti run' iri])
    thus "max a1' (lowest_tp sat) \<le> i \<and> i \<le> min b2' (seq sat)" by simp
  qed
  have pre': "wf_Sat_pre Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v (Sat (lowest_tp sat) (highest_tp sat) (seq sat) (max a1' (lowest_tp sat)) (min b2' (seq sat)))"
    using preo lo'ho' htho hosho by (auto simp: wf_Sat_pre_Past_unfold)
  show ?thesis unfolding res_eq using pre' reach' rs' by (simp add: wf_Sat_def)
qed

(* kept_time_wf REMOVED (2026-06-12): superseded — its no-fire identity argument is inlined
   (in band form, with both prev/curr pins) directly in update_sat_time_step_wf / _step_eok. *)

lemma update_sat_time_step_wf:
  assumes wfobs:  "wf_obs_seq obs"
      and old:    "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sat"
      and eok:    "sat_endpoints_ok I obs sat"
      and live:   "\<forall>k\<in>{lowest_tp sat + 1 .. lowest_out sat}. (proj v, k) \<in> ooov\<alpha>"
      and seqmax: "(proj v, seq sat + 1) \<notin> ooov\<alpha>"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
  shows "wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v
           (if new_output sat (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))
               \<or> new_output sat (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))
            then fst (update_sat Temporal.Past sat (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))
                                                   (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))))
            else sat)"
proof (cases "new_output sat (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))
               \<or> new_output sat (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))")
  case True
  thus ?thesis using update_sat_time_wf[OF wfobs old eok live seqmax obs' notlit tslo tshi] by simp
next
  case False
  hence ncurr: "\<not> new_output sat (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))" by simp
  obtain a1 b1 a2 b2 where
        apl: "qual_band I obs (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)) = Range a1 b1"
    and aph: "qual_band I obs (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)) = Range a2 b2"
    and lo_eq: "lowest_out sat = max a1 (lowest_tp sat)"
    and ho_eq: "highest_out sat = min b2 (seq sat)"
    and a2ho: "a2 \<le> highest_out sat"
    using eok by (auto simp: sat_endpoints_ok_def)
  have Sobs': "wf_obs_seq obs'" unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  from old have loho: "lowest_out sat \<le> highest_out sat" and hoseq: "highest_out sat \<le> seq sat"
    and ltlo: "lowest_tp sat \<le> lowest_out sat"
    by (auto simp: wf_Sat_Past_unfold)
  have ab1: "a1 \<le> b1" using qual_band_le[OF apl] .
  have ab2: "a2 \<le> b2" using qual_band_le[OF aph] .
  have a1m: "in_range a1 (qual_band I obs (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using apl ab1 by (simp add: in_range_def)
  have a1q: "tp_qualifies I obs (lowest_tp sat) a1" and a1r: "in_range a1 (Ranges.Range (lowest_tp sat) (seq sat))"
    using qual_band_in_range[OF wfobs] a1m by auto
  have ial: "tp_qualifies I obs' (lowest_tp sat) a1"
    unfolding obs' by (rule approximation_obs_mono[OF wfobs notlit tslo tshi a1q])
  have a1m': "in_range a1 (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using qual_band_in_range[OF Sobs'] ial a1r by auto
  obtain a1' b1' where apl': "qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)) = Range a1' b1'"
    using a1m' by (cases "qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))") (auto simp: in_range_def)
  have a2m: "in_range a2 (qual_band I obs (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using aph ab2 by (simp add: in_range_def)
  have a2q: "tp_qualifies I obs (highest_tp sat) a2" and a2r: "in_range a2 (Ranges.Range (lowest_tp sat) (seq sat))"
    using qual_band_in_range[OF wfobs] a2m by auto
  have iah: "tp_qualifies I obs' (highest_tp sat) a2"
    unfolding obs' by (rule approximation_obs_mono[OF wfobs notlit tslo tshi a2q])
  have a2m': "in_range a2 (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using qual_band_in_range[OF Sobs'] iah a2r by auto
  obtain a2' b2' where aph': "qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)) = Range a2' b2'"
    using a2m' by (cases "qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))") (auto simp: in_range_def)
  have a2'mem: "in_range a2' (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using aph' qual_band_le[OF aph'] by (simp add: in_range_def)
  have b2'mem: "in_range b2' (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using aph' qual_band_le[OF aph'] by (simp add: in_range_def)
  have a2'lt: "lowest_tp sat \<le> a2'"
    using qual_band_in_range[OF Sobs'] a2'mem by (auto simp: in_range_def)
  have b2'seq: "b2' \<le> seq sat"
    using qual_band_in_range[OF Sobs'] b2'mem by (auto simp: in_range_def)
  have ovc: "overlapping (Ranges.Range a2' b2') (Ranges.Range (lowest_tp sat) (seq sat)) = Ranges.Range a2' b2'"
    using a2'lt b2'seq qual_band_le[OF aph']
    by (simp add: overlapping_def Let_def is_empty_def
                  Min_atLeastAtMost_nat Max_atLeastAtMost_nat)
  have nb: "b2' \<le> highest_out sat"
    using ncurr by (simp add: new_output_def aph' ovc)
  have nprev: "\<not> new_output sat (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using False by simp
  have a1'memP: "in_range a1' (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using apl' qual_band_le[OF apl'] by (simp add: in_range_def)
  have b1'memP: "in_range b1' (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using apl' qual_band_le[OF apl'] by (simp add: in_range_def)
  have a1'ltP: "lowest_tp sat \<le> a1'"
    using qual_band_in_range[OF Sobs'] a1'memP by (auto simp: in_range_def)
  have b1'seqP: "b1' \<le> seq sat"
    using qual_band_in_range[OF Sobs'] b1'memP by (auto simp: in_range_def)
  have ovcP: "overlapping (Ranges.Range a1' b1') (Ranges.Range (lowest_tp sat) (seq sat)) = Ranges.Range a1' b1'"
    using a1'ltP b1'seqP qual_band_le[OF apl']
    by (simp add: overlapping_def Let_def is_empty_def
                  Min_atLeastAtMost_nat Max_atLeastAtMost_nat)
  have na: "lowest_out sat \<le> a1'"
    using nprev by (simp add: new_output_def apl' ovcP)
  have gl: "a1' \<le> a1 \<and> b1 \<le> b1'"
    by (rule qual_band_obs_insert_mono[OF wfobs notlit tslo tshi apl apl'[unfolded obs']])
  have a1lo: "a1' \<le> lowest_out sat" using gl lo_eq by (simp add: max.coboundedI1)
  have a1'lo_eq: "a1' = lowest_out sat" using a1lo na by simp
  have e1: "max (min a1' (lowest_out sat)) (lowest_tp sat) = lowest_out sat"
    using a1'lo_eq ltlo by simp
  have e2: "min (max b2' (highest_out sat)) (seq sat) = highest_out sat"
    using nb hoseq by simp
  have rid: "fst (update_sat Temporal.Past sat (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))
                                               (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))) = sat"
    unfolding apl' aph' using e1 e2
    by (cases sat) (simp add: update_sat_def Let_def)
  have "wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v
          (fst (update_sat Temporal.Past sat (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))
                                             (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))))"
    by (rule update_sat_time_wf[OF wfobs old eok live seqmax obs' notlit tslo tshi])
  hence "wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v sat" using rid by simp
  thus ?thesis using False by simp
qed

lemma update_sat_time_eok:
  assumes wfobs:  "wf_obs_seq obs"
      and old:    "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sat"
      and eok:    "sat_endpoints_ok I obs sat"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
  shows "sat_endpoints_ok I obs'
           (fst (update_sat Temporal.Past sat (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))
                                              (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))))"
proof -
  obtain a1 b1 a2 b2 where
        apl: "qual_band I obs (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)) = Range a1 b1"
    and aph: "qual_band I obs (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)) = Range a2 b2"
    and lo_eq: "lowest_out sat = max a1 (lowest_tp sat)"
    and ho_eq: "highest_out sat = min b2 (seq sat)"
    and a2ho: "a2 \<le> highest_out sat"
    using eok by (auto simp: sat_endpoints_ok_def)
  from old have preo: "wf_Sat_pre Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sat" by (rule wf_Sat_imp_pre)
  from preo have loho: "lowest_out sat \<le> highest_out sat" and hoseq: "highest_out sat \<le> seq sat"
    by (auto simp: wf_Sat_pre_Past_unfold)
  have Sobs': "wf_obs_seq obs'" unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  have ab1: "a1 \<le> b1" using qual_band_le[OF apl] .
  have ab2: "a2 \<le> b2" using qual_band_le[OF aph] .
  have a1m: "in_range a1 (qual_band I obs (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using apl ab1 by (simp add: in_range_def)
  have a1q: "tp_qualifies I obs (lowest_tp sat) a1" and a1r: "in_range a1 (Ranges.Range (lowest_tp sat) (seq sat))"
    using qual_band_in_range[OF wfobs] a1m by auto
  have ial: "tp_qualifies I obs' (lowest_tp sat) a1"
    unfolding obs' by (rule approximation_obs_mono[OF wfobs notlit tslo tshi a1q])
  have a1m': "in_range a1 (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using qual_band_in_range[OF Sobs'] ial a1r by auto
  obtain a1' b1' where apl': "qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)) = Range a1' b1'"
    using a1m' by (cases "qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))") (auto simp: in_range_def)
  have a2m: "in_range a2 (qual_band I obs (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using aph ab2 by (simp add: in_range_def)
  have a2q: "tp_qualifies I obs (highest_tp sat) a2" and a2r: "in_range a2 (Ranges.Range (lowest_tp sat) (seq sat))"
    using qual_band_in_range[OF wfobs] a2m by auto
  have iah: "tp_qualifies I obs' (highest_tp sat) a2"
    unfolding obs' by (rule approximation_obs_mono[OF wfobs notlit tslo tshi a2q])
  have a2m': "in_range a2 (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using qual_band_in_range[OF Sobs'] iah a2r by auto
  obtain a2' b2' where aph': "qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)) = Range a2' b2'"
    using a2m' by (cases "qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))") (auto simp: in_range_def)
  have gl: "a1' \<le> a1 \<and> b1 \<le> b1'"
    by (rule qual_band_obs_insert_mono[OF wfobs notlit tslo tshi apl apl'[unfolded obs']])
  have gh: "a2' \<le> a2 \<and> b2 \<le> b2'"
    by (rule qual_band_obs_insert_mono[OF wfobs notlit tslo tshi aph aph'[unfolded obs']])
  have a1lo: "a1' \<le> lowest_out sat" using gl lo_eq by (simp add: max.coboundedI1)
  have b2ho: "highest_out sat \<le> b2'" using gh ho_eq by (simp add: min.coboundedI1)
  have res_eq: "fst (update_sat Temporal.Past sat (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))) (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))))
              = Sat (lowest_tp sat) (highest_tp sat) (seq sat) (max a1' (lowest_tp sat)) (min b2' (seq sat))"
    unfolding apl' aph' using a1lo b2ho by (simp add: update_sat_def Let_def min_def max_def)
  have hosho: "highest_out sat \<le> min b2' (seq sat)" using conjunct2[OF gh] ho_eq by (metis min.mono order_refl)
  have a2'ho': "a2' \<le> min b2' (seq sat)" using conjunct1[OF gh] a2ho hosho by simp
  show ?thesis unfolding res_eq sat_endpoints_ok_def Sat.sel using apl' aph' a2'ho' by auto
qed

lemma update_sat_time_step_eok:
  assumes wfobs:  "wf_obs_seq obs"
      and old:    "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sat"
      and eok:    "sat_endpoints_ok I obs sat"
      and live:   "\<forall>k\<in>{lowest_tp sat + 1 .. lowest_out sat}. (proj v, k) \<in> ooov\<alpha>"
      and seqmax: "(proj v, seq sat + 1) \<notin> ooov\<alpha>"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
  shows "sat_endpoints_ok I obs'
           (if new_output sat (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))
               \<or> new_output sat (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))
            then fst (update_sat Temporal.Past sat (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))
                                                   (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))))
            else sat)"
proof (cases "new_output sat (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))
               \<or> new_output sat (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))")
  case True
  thus ?thesis
    using update_sat_time_eok[OF wfobs old eok obs' notlit tslo tshi] by simp
next
  case False
  hence ncurr: "\<not> new_output sat (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))" by simp
  obtain a1 b1 a2 b2 where
        apl: "qual_band I obs (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)) = Range a1 b1"
    and aph: "qual_band I obs (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)) = Range a2 b2"
    and lo_eq: "lowest_out sat = max a1 (lowest_tp sat)"
    and ho_eq: "highest_out sat = min b2 (seq sat)"
    and a2ho: "a2 \<le> highest_out sat"
    using eok by (auto simp: sat_endpoints_ok_def)
  have Sobs': "wf_obs_seq obs'" unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  have ab2: "a2 \<le> b2" using qual_band_le[OF aph] .
  have a2m: "in_range a2 (qual_band I obs (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using aph ab2 by (simp add: in_range_def)
  have a2q: "tp_qualifies I obs (highest_tp sat) a2" and a2r: "in_range a2 (Ranges.Range (lowest_tp sat) (seq sat))"
    using qual_band_in_range[OF wfobs] a2m by auto
  have iah: "tp_qualifies I obs' (highest_tp sat) a2"
    unfolding obs' by (rule approximation_obs_mono[OF wfobs notlit tslo tshi a2q])
  have a2m': "in_range a2 (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using qual_band_in_range[OF Sobs'] iah a2r by auto
  obtain a2' b2' where aph': "qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)) = Range a2' b2'"
    using a2m' by (cases "qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))") (auto simp: in_range_def)  have a2'mem: "in_range a2' (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using aph' qual_band_le[OF aph'] by (simp add: in_range_def)
  have b2'mem: "in_range b2' (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using aph' qual_band_le[OF aph'] by (simp add: in_range_def)
  have a2'lt: "lowest_tp sat \<le> a2'"
    using qual_band_in_range[OF Sobs'] a2'mem by (auto simp: in_range_def)
  have b2'seq: "b2' \<le> seq sat"
    using qual_band_in_range[OF Sobs'] b2'mem by (auto simp: in_range_def)
  have ovc: "overlapping (Ranges.Range a2' b2') (Ranges.Range (lowest_tp sat) (seq sat)) = Ranges.Range a2' b2'"
    using a2'lt b2'seq qual_band_le[OF aph']
    by (simp add: overlapping_def Let_def is_empty_def
                  Min_atLeastAtMost_nat Max_atLeastAtMost_nat)
  have nb: "b2' \<le> highest_out sat"
    using ncurr by (simp add: new_output_def aph' ovc)
  have gh: "a2' \<le> a2 \<and> b2 \<le> b2'"
    by (rule qual_band_obs_insert_mono[OF wfobs notlit tslo tshi aph aph'[unfolded obs']])
  have hob2': "highest_out sat \<le> b2'" using conjunct2[OF gh] ho_eq
    by (metis min.coboundedI1)
  have "sat_endpoints_ok I obs'
          (fst (update_sat Temporal.Past sat (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))
                                             (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))))"
    by (rule update_sat_time_eok[OF wfobs old eok obs' notlit tslo tshi])
  moreover have rid: "fst (update_sat Temporal.Past sat (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))
                                             (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))) = sat"
  proof -
    from old have loho: "lowest_out sat \<le> highest_out sat" and hoseq: "highest_out sat \<le> seq sat"
      and ltlo: "lowest_tp sat \<le> lowest_out sat"
      by (auto simp: wf_Sat_Past_unfold)
    have a1lt: "a1 \<le> b1" using qual_band_le[OF apl] .
    have a1m: "in_range a1 (qual_band I obs (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
      using apl a1lt by (simp add: in_range_def)
    have a1q: "tp_qualifies I obs (lowest_tp sat) a1" and a1r: "in_range a1 (Ranges.Range (lowest_tp sat) (seq sat))"
      using qual_band_in_range[OF wfobs] a1m by auto
    have ial: "tp_qualifies I obs' (lowest_tp sat) a1"
      unfolding obs' by (rule approximation_obs_mono[OF wfobs notlit tslo tshi a1q])
    have a1m': "in_range a1 (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
      using qual_band_in_range[OF Sobs'] ial a1r by auto
    obtain a1' b1' where apl': "qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)) = Range a1' b1'"
      using a1m' by (cases "qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))") (auto simp: in_range_def)
    have gl: "a1' \<le> a1 \<and> b1 \<le> b1'"
      by (rule qual_band_obs_insert_mono[OF wfobs notlit tslo tshi apl apl'[unfolded obs']])
    have a1lo: "a1' \<le> lowest_out sat" using gl lo_eq by (simp add: max.coboundedI1)
    have nprev: "\<not> new_output sat (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
      using False by simp
    have a1'memP: "in_range a1' (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
      using apl' qual_band_le[OF apl'] by (simp add: in_range_def)
    have b1'memP: "in_range b1' (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
      using apl' qual_band_le[OF apl'] by (simp add: in_range_def)
    have a1'ltP: "lowest_tp sat \<le> a1'"
      using qual_band_in_range[OF Sobs'] a1'memP by (auto simp: in_range_def)
    have b1'seqP: "b1' \<le> seq sat"
      using qual_band_in_range[OF Sobs'] b1'memP by (auto simp: in_range_def)
    have ovcP: "overlapping (Ranges.Range a1' b1') (Ranges.Range (lowest_tp sat) (seq sat)) = Ranges.Range a1' b1'"
      using a1'ltP b1'seqP qual_band_le[OF apl']
      by (simp add: overlapping_def Let_def is_empty_def
                    Min_atLeastAtMost_nat Max_atLeastAtMost_nat)
    have na: "lowest_out sat \<le> a1'"
      using nprev by (simp add: new_output_def apl' ovcP)
    have a1'lo_eq: "a1' = lowest_out sat" using a1lo na by simp
    have e1: "max (min a1' (lowest_out sat)) (lowest_tp sat) = lowest_out sat"
      using a1'lo_eq ltlo by simp
    have e2: "min (max b2' (highest_out sat)) (seq sat) = highest_out sat"
      using nb hoseq by simp
    show ?thesis unfolding apl' aph' using e1 e2
      by (cases sat) (simp add: update_sat_def Let_def)
  qed
  ultimately have "sat_endpoints_ok I obs' sat" by simp
  thus ?thesis using False by simp
qed

lemma split_active_time_wf:
  assumes wfobs: "wf_obs_seq obs"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and sats0wf: "\<forall>s\<in>set sats0. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s \<and> sat_endpoints_ok I obs s
                      \<and> (\<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>) \<and> (proj v, seq s + 1) \<notin> ooov\<alpha>"
      and keptwf: "\<forall>s\<in>set kept. wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v s"
      and updwf:  "\<forall>s\<in>set upd.  wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v s"
  shows "\<forall>s \<in> set (fst (split_on_opt_time_active Temporal.Past sats0 kept upd acc obs' I))
              \<union> set (fst (snd (split_on_opt_time_active Temporal.Past sats0 kept upd acc obs' I))).
         wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v s"
proof
  fix s
  assume "s \<in> set (fst (split_on_opt_time_active Temporal.Past sats0 kept upd acc obs' I))
              \<union> set (fst (snd (split_on_opt_time_active Temporal.Past sats0 kept upd acc obs' I)))"
  hence "s \<in> (\<lambda>e. if new_output e (qual_band I obs' (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                      \<or> new_output e (qual_band I obs' (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                  then fst (update_sat Temporal.Past e (qual_band I obs' (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                                                      (qual_band I obs' (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))
                  else e) ` set sats0 \<union> set kept \<union> set upd"
    using split_active_set by blast
  thus "wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v s"
  proof (elim UnE)
    assume "s \<in> (\<lambda>e. if new_output e (qual_band I obs' (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                         \<or> new_output e (qual_band I obs' (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                     then fst (update_sat Temporal.Past e (qual_band I obs' (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                                                         (qual_band I obs' (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))
                     else e) ` set sats0"
    then obtain s0 where s0in: "s0 \<in> set sats0"
      and seq: "s = (if new_output s0 (qual_band I obs' (lowest_tp s0) (Ranges.Range (lowest_tp s0) (seq s0)))
                          \<or> new_output s0 (qual_band I obs' (highest_tp s0) (Ranges.Range (lowest_tp s0) (seq s0)))
                      then fst (update_sat Temporal.Past s0 (qual_band I obs' (lowest_tp s0) (Ranges.Range (lowest_tp s0) (seq s0)))
                                                          (qual_band I obs' (highest_tp s0) (Ranges.Range (lowest_tp s0) (seq s0))))
                      else s0)" by auto
    have sw: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s0"
     and se: "sat_endpoints_ok I obs s0"
     and sl: "\<forall>k\<in>{lowest_tp s0 + 1 .. lowest_out s0}. (proj v, k) \<in> ooov\<alpha>"
     and sm: "(proj v, seq s0 + 1) \<notin> ooov\<alpha>" using sats0wf s0in by auto
    show "wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v s"
      unfolding seq by (rule update_sat_time_step_wf[OF wfobs sw se sl sm obs' notlit tslo tshi])
  next
    assume "s \<in> set kept" thus ?thesis using keptwf by blast
  next
    assume "s \<in> set upd" thus ?thesis using updwf by blast
  qed
qed

lemma split_active_time_eok:
  assumes wfobs: "wf_obs_seq obs"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and sats0wf: "\<forall>s\<in>set sats0. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s \<and> sat_endpoints_ok I obs s
                      \<and> (\<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>) \<and> (proj v, seq s + 1) \<notin> ooov\<alpha>"
      and kepteok: "\<forall>s\<in>set kept. sat_endpoints_ok I obs' s"
      and updeok:  "\<forall>s\<in>set upd.  sat_endpoints_ok I obs' s"
  shows "\<forall>s \<in> set (fst (split_on_opt_time_active Temporal.Past sats0 kept upd acc obs' I))
              \<union> set (fst (snd (split_on_opt_time_active Temporal.Past sats0 kept upd acc obs' I))).
         sat_endpoints_ok I obs' s"
proof
  fix s
  assume "s \<in> set (fst (split_on_opt_time_active Temporal.Past sats0 kept upd acc obs' I))
              \<union> set (fst (snd (split_on_opt_time_active Temporal.Past sats0 kept upd acc obs' I)))"
  hence "s \<in> (\<lambda>e. if new_output e (qual_band I obs' (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                      \<or> new_output e (qual_band I obs' (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                  then fst (update_sat Temporal.Past e (qual_band I obs' (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                                                      (qual_band I obs' (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))
                  else e) ` set sats0 \<union> set kept \<union> set upd"
    using split_active_set by auto
  thus "sat_endpoints_ok I obs' s"
  proof (elim UnE)
    assume "s \<in> (\<lambda>e. if new_output e (qual_band I obs' (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                         \<or> new_output e (qual_band I obs' (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                     then fst (update_sat Temporal.Past e (qual_band I obs' (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                                                         (qual_band I obs' (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))
                     else e) ` set sats0"
    then obtain s0 where s0in: "s0 \<in> set sats0"
      and seq: "s = (if new_output s0 (qual_band I obs' (lowest_tp s0) (Ranges.Range (lowest_tp s0) (seq s0)))
                          \<or> new_output s0 (qual_band I obs' (highest_tp s0) (Ranges.Range (lowest_tp s0) (seq s0)))
                      then fst (update_sat Temporal.Past s0 (qual_band I obs' (lowest_tp s0) (Ranges.Range (lowest_tp s0) (seq s0)))
                                                          (qual_band I obs' (highest_tp s0) (Ranges.Range (lowest_tp s0) (seq s0))))
                      else s0)" by auto
    have sw: "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s0"
     and se: "sat_endpoints_ok I obs s0"
     and sl: "\<forall>k\<in>{lowest_tp s0 + 1 .. lowest_out s0}. (proj v, k) \<in> ooov\<alpha>"
     and sm: "(proj v, seq s0 + 1) \<notin> ooov\<alpha>" using sats0wf s0in by auto
    show "sat_endpoints_ok I obs' s"
      unfolding seq by (rule update_sat_time_step_eok[OF wfobs sw se sl sm obs' notlit tslo tshi])
  next
    assume "s \<in> set kept" thus ?thesis using kepteok by blast
  next
    assume "s \<in> set upd" thus ?thesis using updeok by blast
  qed
qed


text \<open>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>
  FRONTIER-GC INTEGRATION — sound obligation (part 1) + interval-expiry core (part 2).

  The @{term cleanup_eq} used inside \<open>since_op_step_Adv\<close> is the UNCONDITIONAL
  operator equality @{term \<open>since_op f bi' ss' = since_op f bi ss\<close>}.  That is too strong:
  codata equality also quantifies over INVALID (non-monotone, below-frontier) future inputs,
  which distinguish the cleaned and uncleaned buffers.  Its sound replacement is the
  CONDITIONAL output-equivalence since_op_cleanup_steps_outeq (below).

  FINDING (re-threading scope).  Output-equivalence alone does NOT discharge since_op_steps: its conclusion existentially asserts \<open>wf_sincei\<close>
  for the buffers realising the FINAL state.  Along the cleaned trajectory that final state
  IS the cleaned operator, and no \<open>wf_sincei\<close>-buffer realises it, because two conjuncts
  pin the buffer to the FULL cumulative verdict history:

      fst ` ooov\<alpha> \<union> proj ` fst ` ooov\<beta> = fst ` set back_index      (mirror-\<alpha>)
      set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha>}                          (mirror-pseq)

  The GC drops interval-expired below-frontier entries, turning both into \<supseteq>/relativised
  forms.  Hence a fully sound integration must RELATIVISE \<open>wf_sincei\<close> (buffer = the
  not-yet-expired entries at/above the frontier) and re-establish that weaker invariant in
  @{text since_op_step_Val}, @{text since_op_step_TS}, @{text since_op_step_Adv}, chaining it
  in @{text since_op_steps}.  That is the true (still Since-local) blast radius; it is NOT
  contained in @{text since_op_step_Adv} alone.
  \<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<close>

lemma approximate_ts_lo_le_hi_loc:
  \<comment> \<open>local copy of @{text Until.approximate_ts_lo_le_hi} (Since does not import Until)\<close>
  assumes wf: "wf_obs_seq obs"
  shows "enat (fst (approximate_ts i obs)) \<le> snd (approximate_ts i obs)"
proof -
  have m: "obs_cover i obs \<in> set obs" by (rule obs_cover_mem_inside(1)[OF wf])
  have ins: "inside_tp i (obs_cover i obs)" by (rule obs_cover_mem_inside(2)[OF wf])
  have eq: "approximate_ts i obs = to_ts_range (obs_cover i obs)" by (rule approximate_ts_cover[OF wf ins m])
  have wfe: "wf_obs (obs_cover i obs)" using wf m by (auto simp: wf_obs_seq_def list_all_iff)
  show ?thesis unfolding eq by (rule wf_obs_ts_le[OF wfe])
qed

lemma clean_up_sats_drop_dead:
  \<comment> \<open>part 2 — INTERVAL-EXPIRY CORE (PROVED).  An anchor tp dropped by @{const clean_up_sats}
     (Past mode) because its window @{term \<open>fst (approximate_ts tp obs) + right I\<close>} ends strictly
     before the frontier's timestamp can never @{const tp_qualifies} any future @{term \<open>j \<ge> f_tp\<close>}.
     This is precisely the soundness reason the GC removes no live verdict, and is the per-step
     justification feeding the induction in \<open>since_op_cleanup_steps_outeq\<close>.\<close>
  assumes wfobs: "wf_obs_seq obs"
      and drop:  "enat (fst (approximate_ts tp obs)) + right I < enat (fst (approximate_ts f_tp obs))"
      and jge:   "f_tp \<le> j"
  shows "\<not> tp_qualifies I obs tp j"
proof -
  have m: "enat (fst (approximate_ts f_tp obs)) \<le> enat (fst (approximate_ts j obs))"
    using approximate_ts_mono[OF wfobs jge] by simp
  have lohi: "enat (fst (approximate_ts j obs)) \<le> snd (approximate_ts j obs)"
    by (rule approximate_ts_lo_le_hi_loc[OF wfobs])
  have "enat (fst (approximate_ts tp obs)) + right I < snd (approximate_ts j obs)"
    using drop m lohi by (meson less_le_trans order_trans)
  thus ?thesis unfolding tp_qualifies_def by auto
qed
text \<open>(DEAD output-insensitivity chain REMOVED 2026-06-25: clean_up_pseq_idem/_absorb, filter_gt_clean_up_pseq,
  get_pseq_clean_up_pseq, compute_sat_clean_up_pseq, insert_into_parked_snd_nil, insert_beta_in_sats_clean_outeq.
  All were for the abandoned interleaved-GC output argument; superseded by the relativised wf_sincei' route, where the
  Adv step emits only the watermark (no verdicts).  Their `fr \<le> tp` assumption is also exactly what the alive-relative
  clean_up_pseq refactor invalidates for alive sub-frontier Sats.)\<close>

text \<open>THE merge-output GC core (replaces the abandoned is_connected bridge).  insert_into_active emits
  diff = novel_output new_out old_out', where new_out = [lowest_out sat ..< highest_out sat + 1] is the NEW
  Sat's own output range and old_out' (from chain_merge) is the union of the connected old Sats' output ranges.
  novel_output only SUBTRACTS (filter (\<notin> old_out')), so the emitted output is always \<subseteq> new_out.  A GC-dropped
  (interval-dead) Sat contributes only sub-frontier positions to old_out', and these are DISJOINT from new_out
  (which is \<ge> frontier).  Hence dropping such a Sat from the merge chain leaves the emitted diff UNCHANGED —
  irrespective of whether it is_connected (so the past_overlap_pair adjacency subtlety is irrelevant to OUTPUT).\<close>



text \<open>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow> REVISED GC ARCHITECTURE (2026-06-24) \<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>
  The cleaned-vs-uncleaned OUTPUT-equivalence route (since_op_step_clean's structural state relation
  \<open>cleaned = clean_up_temporal(uncleaned)\<close>) is PROVABLY too strong: merge_sat sets the merged Sat's
  lowest_out = min(lowest_out a)(lowest_out b), so an adjacency-merge keeps a sub-frontier low_out in
  the uncleaned operator that clean_up_temporal (which only DROPS wholly-dead Sats, never trims a
  survivor's low end) cannot reproduce.  But that divergence is an ARTIFACT of having two operators.

  CORRECT route (reflect the GC in the well-formedness statement; single GC-live operator):
   • clean_up_sats only FILTERS the active/parked lists (clean_up_sats_subset below) \<Rightarrow> every SURVIVING
     Sat keeps wf_Sat (Temporal.thy:157, output range = SEQ-qualifying set — UNCHANGED; ooov stays full),
     sat_endpoints_ok, and its ooov-membership; sorted_wrt + \<not>overlap descend to sublists.
   • The ONLY wf_Sats conjunct GC breaks is the COVERAGE one (Temporal.thy:203-206: every SEQ-qualifying
     j is covered), and the ONLY wf_sincei conjuncts it breaks are the buffer-domain equalities (@43,44,49:
     buffer domain = FULL verdict history).  RELATIVISE exactly those: restrict the quantified j/i to the
     LIVE frontier {j. \<exists>i'\<ge>f_tp. (v,i',j)\<in>SEQ \<and> tp_qualifies I obs j i'}.  clean_up_sats_drop_dead (PROVED)
     is precisely the engine that the dropped coverage is wholly sub-frontier, hence not in the live set.
   • Then reprove since_op_step_{Val,TS,Adv} to PRESERVE the relativised wf_sincei' (the Adv case actually
     runs clean_up_temporal and must re-establish it), and verdict-correctness against the still-full spec.
  NO is_connected / merge-adjacency reasoning is needed for this route.  \<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<Midarrow>\<close>

text \<open>STAGED 2026-06-24, engine-UNVERIFIED (engine in memory-collapse) — verify/tune these next session.\<close>




lemma alive_tp_mono:
  \<comment> \<open>STAGED, engine-UNVERIFIED.  alive_tp is MONOTONE increasing in tp (larger reach \<Rightarrow> more likely to survive).
     This is what makes coverage PRESERVED: alive_tp fr j \<Longrightarrow> alive_tp fr (highest_tp) for the covering Sat (j \<le> highest_tp),
     so the covering Sat survives clean_up_sats.  Proof = approximate_ts_mono + add_right_mono.\<close>
  assumes "wf_obs_seq obs" and "j \<le> j'" and "alive_tp fr I obs j"
  shows "alive_tp fr I obs j'"
proof (cases "j' < fr")
  case False thus ?thesis unfolding alive_tp_def by simp
next
  case True
  hence jfr: "j < fr" using assms(2) by simp
  have mono: "fst (approximate_ts j obs) \<le> fst (approximate_ts j' obs)"
    using approximate_ts_mono[OF assms(1) assms(2)] by simp
  from assms(3) jfr have "enat (fst (approximate_ts fr obs)) \<le> enat (fst (approximate_ts j obs)) + right I"
    unfolding alive_tp_def by simp
  also have "\<dots> \<le> enat (fst (approximate_ts j' obs)) + right I"
    using mono by (simp add: add_right_mono)
  finally show ?thesis unfolding alive_tp_def by auto
qed

lemma alive_tp_antimono_fr:
  \<comment> \<open>STAGED, engine-UNVERIFIED.  alive_tp is ANTI-MONOTONE in the frontier fr (a higher frontier kills more).
     Needed for the Adv-case (cov) preservation across a frontier advance fr_old \<le> fr_new: an anchor still alive
     at the NEW frontier was already alive at the OLD one, so the pre-state's relativised coverage applies.\<close>
  assumes "wf_obs_seq obs" and "fr_old \<le> fr_new" and "alive_tp fr_new I obs j"
  shows "alive_tp fr_old I obs j"
proof (cases "j < fr_old")
  case False thus ?thesis unfolding alive_tp_def by simp
next
  case True
  hence jnew: "j < fr_new" using assms(2) by simp
  have mono: "fst (approximate_ts fr_old obs) \<le> fst (approximate_ts fr_new obs)"
    using approximate_ts_mono[OF assms(1) assms(2)] by simp
  from assms(3) jnew have "enat (fst (approximate_ts fr_new obs)) \<le> enat (fst (approximate_ts j obs)) + right I"
    unfolding alive_tp_def by simp
  with mono have "enat (fst (approximate_ts fr_old obs)) \<le> enat (fst (approximate_ts j obs)) + right I"
    by (meson enat_ord_simps(1) order_trans)
  thus ?thesis unfolding alive_tp_def using True by simp
qed

lemma alive_tp_antimono_obs:
  \<comment> \<open>alive_tp is ANTI-MONOTONE in the TS obs-refinement: a position alive over the refined obs' = insert_into_obsseq
     tp ts obs is alive over obs.  Below the frontier each position is EXACT (positions < watermark are literal), so its
     lower bound is UNCHANGED by the insert (approximate_ts_insert_exact); the frontier's lower bound only RISES
     (approximate_ts_insert_narrow).  Needed for the TS-step coverage bridge: a point alive at the new obs' was alive at
     obs_ref, so the pre-state relativised coverage applies.\<close>
  assumes wfobs:  "wf_obs_seq obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and exJ:    "j < fr \<Longrightarrow> snd (approximate_ts j obs) = enat (fst (approximate_ts j obs))"
      and alive': "alive_tp fr I (insert_into_obsseq tp ts obs) j"
  shows "alive_tp fr I obs j"
proof (cases "j < fr")
  case False thus ?thesis unfolding alive_tp_def by simp
next
  case True
  let ?obs' = "insert_into_obsseq tp ts obs"
  have fj: "approximate_ts j ?obs' = approximate_ts j obs"
    by (rule approximate_ts_insert_exact[OF wfobs notlit tslo tshi exJ[OF True]])
  have frle: "fst (approximate_ts fr obs) \<le> fst (approximate_ts fr ?obs')"
    using approximate_ts_insert_narrow[OF wfobs notlit tslo tshi] by simp
  from alive' True have "enat (fst (approximate_ts fr ?obs')) \<le> enat (fst (approximate_ts j ?obs')) + right I"
    unfolding alive_tp_def by simp
  with fj have "enat (fst (approximate_ts fr ?obs')) \<le> enat (fst (approximate_ts j obs)) + right I" by simp
  with frle have "enat (fst (approximate_ts fr obs)) \<le> enat (fst (approximate_ts j obs)) + right I"
    by (meson enat_ord_simps(1) order_trans)
  thus ?thesis unfolding alive_tp_def using True by simp
qed

definition "wf_Sat' fr mode proj I obs ooov\<alpha> ooov\<beta> v s \<longleftrightarrow>
    wf_Sat_pre mode proj I obs ooov\<alpha> ooov\<beta> v s \<and>
    (if mode = Temporal.Past
     then (\<forall>q\<in>{lowest_out s..highest_out s}. \<exists>j. (v, q, j) \<in> SEQ proj ooov\<alpha> ooov\<beta>
                \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s \<and> tp_qualifies I obs j q)
        \<and> (\<forall>q j. (v, q, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s
                 \<and> tp_qualifies I obs j q \<and> alive_tp fr I obs j \<longrightarrow> q \<in> {lowest_out s..highest_out s})
        \<and> (\<forall>tp i. lowest_tp s \<le> tp \<and> tp \<le> highest_tp s \<and> tp \<le> i \<and> tp_qualifies I obs tp i
                 \<and> (\<forall>k\<in>{tp + 1..<i + 1}. (proj v, k) \<in> ooov\<alpha>) \<and> alive_tp fr I obs tp
              \<longrightarrow> lowest_out s \<le> i \<and> i \<le> highest_out s)
     else (\<forall>i\<in>{lowest_out s..highest_out s}. \<exists>j. (v, j) \<in> ooov\<beta> \<and> in_range j (approximation mode i I obs)))"

lemma wf_Sat'_imp_pre: "wf_Sat' fr mode proj I obs ooov\<alpha> ooov\<beta> v s \<Longrightarrow> wf_Sat_pre mode proj I obs ooov\<alpha> ooov\<beta> v s"
  by (simp add: wf_Sat'_def)

lemma wf_Sat'_range_reachable:
  "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s \<Longrightarrow> q \<in> {lowest_out s..highest_out s} \<Longrightarrow>
   \<exists>j. (v, q, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s \<and> tp_qualifies I obs j q"
  by (auto simp: wf_Sat'_def)

lemma wf_Sat'_insert_beta_any:
  \<comment> \<open>wf_Sat' survives inserting a \<beta> at any tp: P1 grows (SEQ mono in \<beta>); P3 (region_subsumes)
     has NO \<beta> reference (= unchanged); P2's new j=tp case is exactly P3 (run from tp gives the \<alpha>-chain
     + tp_qualifies + alive), and the j\<noteq>tp case reduces to the base P2 (off-tp SEQ membership \<equiv> base).\<close>
  assumes wf: "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s"
  shows "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> (insert (v, tp) ooov\<beta>) v s"
proof -
  let ?\<beta>' = "insert (v, tp) ooov\<beta>"
  from wf have pre: "wf_Sat_pre Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s" by (rule wf_Sat'_imp_pre)
  have pre': "wf_Sat_pre Temporal.Past proj I obs ooov\<alpha> ?\<beta>' v s"
    using pre by (auto simp: wf_Sat_pre_Past_unfold)
  from wf have P1: "\<forall>q\<in>{lowest_out s..highest_out s}. \<exists>j. (v,q,j)\<in>SEQ proj ooov\<alpha> ooov\<beta>
                       \<and> lowest_tp s\<le>j \<and> j\<le>highest_tp s \<and> tp_qualifies I obs j q"
    by (simp add: wf_Sat'_def)
  from wf have P2: "\<forall>q j. (v,q,j)\<in>SEQ proj ooov\<alpha> ooov\<beta> \<and> lowest_tp s\<le>j \<and> j\<le>highest_tp s
                       \<and> tp_qualifies I obs j q \<and> alive_tp fr I obs j \<longrightarrow> q\<in>{lowest_out s..highest_out s}"
    by (simp add: wf_Sat'_def)
  from wf have P3: "\<forall>tp' i'. lowest_tp s\<le>tp' \<and> tp'\<le>highest_tp s \<and> tp'\<le>i' \<and> tp_qualifies I obs tp' i'
                       \<and> (\<forall>k\<in>{tp'+1..<i'+1}. (proj v,k)\<in>ooov\<alpha>) \<and> alive_tp fr I obs tp'
                     \<longrightarrow> lowest_out s\<le>i' \<and> i'\<le>highest_out s"
    by (simp add: wf_Sat'_def)
  have mono: "SEQ proj ooov\<alpha> ooov\<beta> \<subseteq> SEQ proj ooov\<alpha> ?\<beta>'" by (auto simp: SEQ_def)
  have P1': "\<forall>q\<in>{lowest_out s..highest_out s}. \<exists>j. (v,q,j)\<in>SEQ proj ooov\<alpha> ?\<beta>'
                \<and> lowest_tp s\<le>j \<and> j\<le>highest_tp s \<and> tp_qualifies I obs j q"
    using P1 mono by blast
  have P2': "\<forall>q j. (v,q,j)\<in>SEQ proj ooov\<alpha> ?\<beta>' \<and> lowest_tp s\<le>j \<and> j\<le>highest_tp s
                \<and> tp_qualifies I obs j q \<and> alive_tp fr I obs j \<longrightarrow> q\<in>{lowest_out s..highest_out s}"
  proof (intro allI impI, elim conjE)
    fix q j assume sq: "(v,q,j)\<in>SEQ proj ooov\<alpha> ?\<beta>'" and r1: "lowest_tp s\<le>j" and r2: "j\<le>highest_tp s"
       and tq: "tp_qualifies I obs j q" and aj: "alive_tp fr I obs j"
    show "q\<in>{lowest_out s..highest_out s}"
    proof (cases "j = tp")
      case True
      from sq have jq: "j\<le>q" and ach: "\<forall>k\<in>{j+1..<q+1}. (proj v,k)\<in>ooov\<alpha>" by (auto simp: SEQ_def)
      have "lowest_out s\<le>q \<and> q\<le>highest_out s" using P3 r1 r2 jq tq ach aj by blast
      thus ?thesis by simp
    next
      case False
      have "(v,q,j)\<in>SEQ proj ooov\<alpha> ooov\<beta>" using sq False by (auto simp: SEQ_def)
      thus ?thesis using P2 r1 r2 tq aj by blast
    qed
  qed
  show ?thesis unfolding wf_Sat'_def using pre' P1' P2' P3 by simp
qed

lemma get_pseq_run_complete_alive:
  \<comment> \<open>alive-inv' analog of get_pseq_run_complete: the alive-filtered pseq still completes the run from an ALIVE
     anchor tp, because every position above an alive tp is itself alive (alive_tp_mono), hence kept.\<close>
  assumes inv: "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> alive_tp fr I obs_ref k}"
      and dist: "distinct pseq"
      and run: "\<forall>k. tp < k \<and> k \<le> j \<longrightarrow> (proj v, k) \<in> ooov\<alpha>"
      and atp: "alive_tp fr I obs_ref tp"
      and wfobs: "wf_obs_seq obs_ref"
  shows "j \<le> up (get_pseq Temporal.Past tp pseq)"
proof -
  let ?xs = "filter (\<lambda>i. i > tp) (sort pseq)"
  have "sorted ?xs" by (simp add: sorted_filter)
  moreover have "distinct ?xs" using dist by simp
  moreover have "\<forall>x\<in>set ?xs. tp < x" by auto
  moreover have "\<forall>k. tp < k \<and> k \<le> j \<longrightarrow> k \<in> set ?xs"
  proof (intro allI impI, elim conjE)
    fix k assume tk: "tp < k" and kj: "k \<le> j"
    have "(proj v, k) \<in> ooov\<alpha>" using run tk kj by auto
    moreover have "alive_tp fr I obs_ref k" using alive_tp_mono[OF wfobs less_imp_le[OF tk] atp] .
    ultimately have "k \<in> set pseq" using inv by auto
    thus "k \<in> set ?xs" using tk by auto
  qed
  ultimately have "j \<le> tp + length (collect_seq Temporal.Past tp ?xs (\<lambda>i y. i + 1 = y) [])"
    by (rule cs_run_complete)
  thus ?thesis by (simp add: get_pseq_def)
qed

lemma pseq_fn_seq_ready_alive:
  \<comment> \<open>alive analog of pseq_fn_seq_ready: an ALIVE parked Seq's recomputed run over the alive pseq' equals the
     full get_pseq reach, via get_pseq_run_complete_alive.\<close>
  assumes inv': "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>' \<and> alive_tp fr I obs_ref k}"
      and dist': "distinct pseq'"
      and sub:   "ooov\<alpha> \<subseteq> ooov\<alpha>'"
      and run:   "\<forall>k\<in>{beta_tp s0 + 1 .. sequence s0}. (proj v, k) \<in> ooov\<alpha>"
      and aliveb: "alive_tp fr I obs_ref (beta_tp s0)"
      and wfobs: "wf_obs_seq obs_ref"
  shows "sequence (pseq_fn_seq Temporal.Past s0 pseq') = up (get_pseq Temporal.Past (beta_tp s0) pseq')"
proof -
  let ?b = "beta_tp s0"
  let ?R = "up (get_pseq Temporal.Past ?b pseq')"
  have run': "\<forall>m. ?b < m \<and> m \<le> sequence s0 \<longrightarrow> (proj v, m) \<in> ooov\<alpha>'" using run sub by auto
  have "sequence s0 \<le> ?R"
    using get_pseq_run_complete_alive[where proj=proj and v=v, OF inv' dist' run' aliveb wfobs] .
  hence "max (sequence s0) ?R = ?R" by simp
  thus ?thesis by (simp add: pseq_fn_seq_def Let_def)
qed

lemma get_pseq_run_alpha_alive:
  \<comment> \<open>alive analog of get_pseq_run_alpha: a position in the get_pseq run is still a real \<alpha> (the alive filter
     only drops, so membership in pseq still gives ooov\<alpha>).\<close>
  assumes "set pseq = {j. (proj v, j) \<in> ooov\<alpha> \<and> alive_tp fr I obs_ref j}"
      and "tp < j" and "j \<le> up (get_pseq Temporal.Past tp pseq)"
  shows "(proj v, j) \<in> ooov\<alpha>"
proof -
  have "j \<le> tp + length (collect_seq Temporal.Past tp (filter (\<lambda>i. i > tp) (sort pseq)) (\<lambda>i y. i + 1 = y) [])"
    using assms(3) by (simp add: get_pseq_def)
  from cs_index_mem[OF assms(2) this] have "j \<in> set (filter (\<lambda>i. i > tp) (sort pseq))" .
  then have "j \<in> set pseq" by auto
  with assms(1) show ?thesis by auto
qed

lemma active_beta_imp_fires_alive:
  \<comment> \<open>alive analog of active_beta_imp_fires: an ALIVE \<beta> whose run over the alive pseq' reaches its qualifying
     witness fires a real Sat — via get_pseq_run_complete_alive.\<close>
  assumes inv': "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>' \<and> alive_tp fr I obs k}"
      and dist': "distinct pseq'"
      and seqr: "sequence s = up (get_pseq Temporal.Past (beta_tp s) pseq')"
      and act:  "active_beta proj ooov\<alpha>' ooov\<beta> I obs v (beta_tp s)"
      and aliveb: "alive_tp fr I obs (beta_tp s)"
      and wfobs: "wf_obs_seq obs"
  shows "\<exists>sat_val ov. compute_sat Temporal.Past (beta_tp s) I obs [beta_tp s ..< Suc (sequence s)] = (Inr sat_val, ov)"
proof -
  let ?b = "beta_tp s"
  from act obtain i' where seqt: "(v, i', ?b) \<in> SEQ proj ooov\<alpha>' ooov\<beta>"
    and inr': "tp_qualifies I obs ?b i'" by (auto simp: active_beta_def)
  from seqt have bi': "?b \<le> i'" and run: "\<forall>k\<in>{?b+1..<i'+1}. (proj v, k) \<in> ooov\<alpha>'" by (auto simp: SEQ_def)
  have run': "\<forall>k. ?b < k \<and> k \<le> i' \<longrightarrow> (proj v, k) \<in> ooov\<alpha>'" using run by auto
  have "i' \<le> up (get_pseq Temporal.Past ?b pseq')"
    by (rule get_pseq_run_complete_alive[where proj=proj and v=v, OF inv' dist' run' aliveb wfobs])
  hence i'seq: "i' \<le> sequence s" using seqr by simp
  have bseq: "?b \<le> sequence s" using bi' i'seq by simp
  have gp: "get_pseq Temporal.Past ?b [?b ..< Suc (sequence s)] = Range ?b (sequence s)" by (rule get_pseq_upt[OF bseq])
  have "in_range i' (qual_band I obs ?b (get_pseq Temporal.Past ?b [?b ..< Suc (sequence s)]))"
    unfolding gp using qual_band_in_range[OF wfobs] inr' bi' i'seq by (auto simp: in_range_def)
  hence ne: "qual_band I obs ?b (get_pseq Temporal.Past ?b [?b ..< Suc (sequence s)]) \<noteq> Empty"
    by (cases "qual_band I obs ?b (get_pseq Temporal.Past ?b [?b ..< Suc (sequence s)])") (auto simp: in_range_def)
  thus ?thesis by (auto simp: compute_sat_def Let_def)
qed

lemma active_beta_imp_fires_alive_ref:
  \<comment> \<open>obs'/obs_ref-split active_beta_imp_fires_alive for the TS path: the pseq + its alive set live over the GC reference
     obs_ref (the run-reach via get_pseq_run_complete_alive), while the \<beta> re-fires over the new live obs' (the qualification
     via qual_band).  Two wf_obs_seq premises.\<close>
  assumes inv': "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>' \<and> alive_tp fr I obs_ref k}"
      and dist': "distinct pseq'"
      and seqr: "sequence s = up (get_pseq Temporal.Past (beta_tp s) pseq')"
      and act:  "active_beta proj ooov\<alpha>' ooov\<beta> I obs' v (beta_tp s)"
      and aliveb: "alive_tp fr I obs_ref (beta_tp s)"
      and wfref: "wf_obs_seq obs_ref"
      and wfobs': "wf_obs_seq obs'"
  shows "\<exists>sat_val ov. compute_sat Temporal.Past (beta_tp s) I obs' [beta_tp s ..< Suc (sequence s)] = (Inr sat_val, ov)"
proof -
  let ?b = "beta_tp s"
  from act obtain i' where seqt: "(v, i', ?b) \<in> SEQ proj ooov\<alpha>' ooov\<beta>"
    and inr': "tp_qualifies I obs' ?b i'" by (auto simp: active_beta_def)
  from seqt have bi': "?b \<le> i'" and run: "\<forall>k\<in>{?b+1..<i'+1}. (proj v, k) \<in> ooov\<alpha>'" by (auto simp: SEQ_def)
  have run': "\<forall>k. ?b < k \<and> k \<le> i' \<longrightarrow> (proj v, k) \<in> ooov\<alpha>'" using run by auto
  have "i' \<le> up (get_pseq Temporal.Past ?b pseq')"
    by (rule get_pseq_run_complete_alive[where proj=proj and v=v, OF inv' dist' run' aliveb wfref])
  hence i'seq: "i' \<le> sequence s" using seqr by simp
  have bseq: "?b \<le> sequence s" using bi' i'seq by simp
  have gp: "get_pseq Temporal.Past ?b [?b ..< Suc (sequence s)] = Range ?b (sequence s)" by (rule get_pseq_upt[OF bseq])
  have "in_range i' (qual_band I obs' ?b (get_pseq Temporal.Past ?b [?b ..< Suc (sequence s)]))"
    unfolding gp using qual_band_in_range[OF wfobs'] inr' bi' i'seq by (auto simp: in_range_def)
  hence ne: "qual_band I obs' ?b (get_pseq Temporal.Past ?b [?b ..< Suc (sequence s)]) \<noteq> Empty"
    by (cases "qual_band I obs' ?b (get_pseq Temporal.Past ?b [?b ..< Suc (sequence s)])") (auto simp: in_range_def)
  thus ?thesis by (auto simp: compute_sat_def Let_def)
qed


lemma update_sat_alpha_wf_alive:
  assumes wfobs: "wf_obs_seq obs"
      and old:  "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sat"
      and eok:  "sat_endpoints_ok I obs sat"
      and inv': "set pseq' = {j. (proj v, j) \<in> ooov\<alpha>' \<and> alive_tp fr I obs j}"
      and aht: "alive_tp fr I obs (highest_tp sat)"
      and dist': "distinct pseq'"
      and sub:  "ooov\<alpha> \<subseteq> ooov\<alpha>'"
  shows "wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v
           (fst (update_sat Temporal.Past (pseq_fn_sat Temporal.Past sat pseq')
                   (qual_band I obs (lowest_tp sat)
                      (Ranges.Range (lowest_tp sat) (seq (pseq_fn_sat Temporal.Past sat pseq'))))
                   (qual_band I obs (highest_tp sat)
                      (Ranges.Range (lowest_tp sat) (seq (pseq_fn_sat Temporal.Past sat pseq'))))))"
proof -
  let ?lt = "lowest_tp sat" let ?ht = "highest_tp sat"
  from eok obtain a1 b1 a2 b2 where
       apl: "qual_band I obs ?lt (Ranges.Range ?lt (seq sat)) = Ranges.Range a1 b1"
   and aph: "qual_band I obs ?ht (Ranges.Range ?lt (seq sat)) = Ranges.Range a2 b2"
   and lo_eq: "lowest_out sat = max a1 ?lt"
   and ho_eq: "highest_out sat = min b2 (seq sat)"
   and a2ho: "a2 \<le> highest_out sat"
    by (auto simp: sat_endpoints_ok_def)
  define R where "R \<equiv> up (get_pseq Temporal.Past ?ht pseq')"
  have a1lo: "a1 \<le> lowest_out sat" using lo_eq by simp
  have preo: "wf_Sat_pre Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sat" using old by (rule wf_Sat'_imp_pre)
  from preo have P:
      "?lt \<le> ?ht" "lowest_out sat \<le> highest_out sat"
      "?lt \<le> seq sat" "?lt \<le> lowest_out sat" "?ht \<le> highest_out sat" "highest_out sat \<le> seq sat"
      "(v, ?lt) \<in> ooov\<beta>" "(v, ?ht) \<in> ooov\<beta>"
      "\<forall>k\<in>{?lt + 1 .. ?ht - 1}. (proj v, k) \<in> ooov\<alpha> \<or> (v, k) \<in> ooov\<beta>"
      "\<forall>k\<in>{?ht + 1 .. seq sat}. (proj v, k) \<in> ooov\<alpha>"
    by (auto simp: wf_Sat_pre_Past_unfold)
  have outo: "\<And>q. q \<in> {lowest_out sat .. highest_out sat} \<Longrightarrow>
      (\<exists>j. (v,q,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> ?lt \<le> j \<and> j \<le> ?ht \<and> tp_qualifies I obs j q)"
    using wf_Sat'_range_reachable old by blast
  have seqR: "seq sat \<le> R"
  proof -
    have "\<forall>k. ?ht < k \<and> k \<le> seq sat \<longrightarrow> (proj v, k) \<in> ooov\<alpha>'" using P(10) sub by auto
    thus ?thesis unfolding R_def by (rule get_pseq_run_complete_alive[where proj=proj and v=v, OF inv' dist' _ aht wfobs])
  qed
  have Smax: "max (seq sat) R = R" by (rule max.absorb2[OF seqR])
  have extR: "\<And>k. ?ht < k \<Longrightarrow> k \<le> R \<Longrightarrow> (proj v, k) \<in> ooov\<alpha>'"
    unfolding R_def using get_pseq_run_alpha_alive[where proj=proj and v=v, OF inv'] by blast
  have s'eq: "pseq_fn_sat Temporal.Past sat pseq' = Sat ?lt ?ht R (lowest_out sat) (highest_out sat)"
    by (simp add: pseq_fn_sat_def Let_def R_def[symmetric] Smax)
  let ?prevB = "qual_band I obs ?lt (Ranges.Range ?lt R)"
  let ?currB = "qual_band I obs ?ht (Ranges.Range ?lt R)"
  from qual_band_extend_up[OF apl seqR] obtain b1' where
    apl': "?prevB = Ranges.Range a1 b1'" by blast
  from qual_band_extend_up[OF aph seqR] obtain b2' where
    aph': "?currB = Ranges.Range a2 b2'" and b2b2': "b2 \<le> b2'" by blast
  have hob2': "highest_out sat \<le> b2'" using ho_eq b2b2' by simp
  have b2'mem: "in_range b2' ?currB" using aph' qual_band_le[OF aph'] by (simp add: in_range_def)
  have b2'q: "tp_qualifies I obs ?ht b2'" and b2'R: "b2' \<le> R"
    using qual_band_in_range[OF wfobs] b2'mem by (auto simp: in_range_def)
  have a2mem: "in_range a2 ?currB" using aph' qual_band_le[OF aph'] by (simp add: in_range_def)
  have a2q: "tp_qualifies I obs ?ht a2" using qual_band_in_range[OF wfobs] a2mem by auto
  note mwf = approximate_ts_mono_wf[OF wfobs]
  let ?res = "Sat ?lt ?ht R (lowest_out sat) b2'"
  have res_eq: "fst (update_sat Temporal.Past (pseq_fn_sat Temporal.Past sat pseq') ?prevB ?currB) = ?res"
  proof -
    have e1: "max (min a1 (lowest_out sat)) ?lt = lowest_out sat"
      using a1lo lo_eq by simp
    have e2: "min (max b2' (highest_out sat)) R = b2'"
      using hob2' b2'R by simp
    show ?thesis by (simp add: update_sat_def Let_def s'eq apl' aph' e1 e2)
  qed
  have bound: "\<And>q tp. ?lt \<le> tp \<Longrightarrow> tp \<le> ?ht \<Longrightarrow> tp \<le> q \<Longrightarrow>
                 tp_qualifies I obs tp q \<Longrightarrow>
                 (\<forall>k\<in>{tp+1..<q+1}. (proj v,k) \<in> ooov\<alpha>') \<Longrightarrow>
                 lowest_out sat \<le> q \<and> q \<le> b2'"
  proof -
    fix q tp assume jlt: "?lt \<le> tp" and jht: "tp \<le> ?ht" and jq: "tp \<le> q"
       and irj: "tp_qualifies I obs tp q"
       and runq: "\<forall>k\<in>{tp+1..<q+1}. (proj v,k) \<in> ooov\<alpha>'"
    have qR: "q \<le> R"
    proof (cases "q \<le> ?ht")
      case True
      thus ?thesis unfolding R_def using up_get_pseq_Past_ge[of ?ht pseq'] by simp
    next
      case False
      have "\<forall>k. ?ht < k \<and> k \<le> q \<longrightarrow> (proj v,k) \<in> ooov\<alpha>'"
      proof (intro allI impI, elim conjE)
        fix k assume hk: "?ht < k" and kq: "k \<le> q"
        have "tp < k" using hk jht by simp
        thus "(proj v,k) \<in> ooov\<alpha>'" using kq runq by auto
      qed
      hence "q \<le> up (get_pseq Temporal.Past ?ht pseq')"
        by (rule get_pseq_run_complete_alive[where proj=proj and v=v, OF inv' dist' _ aht wfobs])
      thus ?thesis unfolding R_def by simp
    qed
    have qmem: "in_range q (qual_band I obs tp (Ranges.Range ?lt R))"
      using qual_band_in_range[OF wfobs] irj jlt jq qR by (auto simp: in_range_def)
    then obtain atp btp where qtp: "qual_band I obs tp (Ranges.Range ?lt R) = Ranges.Range atp btp"
      by (cases "qual_band I obs tp (Ranges.Range ?lt R)") (auto simp: in_range_def)
    have qbnd: "atp \<le> q" "q \<le> btp" using qmem qtp by (auto simp: in_range_def)
    have qge: "lowest_out sat \<le> q"
    proof -
      have "a1 \<le> atp" using qual_band_min_anchor_mono[OF wfobs jlt apl' qtp] .
      hence "a1 \<le> q" using qbnd(1) by simp
      moreover have "?lt \<le> q" using jlt jq by simp
      ultimately show ?thesis using lo_eq by simp
    qed
    have qle: "q \<le> b2'"
    proof -
      have "btp \<le> b2'" using qual_band_max_anchor_mono[OF wfobs jht qtp aph'] .
      thus ?thesis using qbnd(2) by simp
    qed
    from qge qle show "lowest_out sat \<le> q \<and> q \<le> b2'" by simp
  qed
  have outeq: "{lowest_out ?res .. highest_out ?res} =
      {q. \<exists>j. (v,q,j) \<in> SEQ proj ooov\<alpha>' ooov\<beta> \<and> ?lt \<le> j \<and> j \<le> ?ht \<and> tp_qualifies I obs j q}"
      (is "?L = ?Rt")
  proof (rule set_eqI, rule iffI)
    fix q assume "q \<in> ?L"
    hence ql: "lowest_out sat \<le> q" "q \<le> b2'" by simp_all
    show "q \<in> ?Rt"
    proof (cases "q \<le> highest_out sat")
      case True
      hence "q \<in> {lowest_out sat .. highest_out sat}" using ql(1) by simp
      then obtain j where "(v,q,j) \<in> SEQ proj ooov\<alpha> ooov\<beta>" "?lt \<le> j" "j \<le> ?ht"
        "tp_qualifies I obs j q" using outo by blast
      thus ?thesis using SEQ_mono_alpha[OF sub] by blast
    next
      case False
      hence qgt: "highest_out sat < q" by simp
      have "(v,q,?ht) \<in> SEQ proj ooov\<alpha>' ooov\<beta>"
      proof -
        have "?ht \<le> q" using qgt P(5) by simp
        moreover have "\<forall>k\<in>{?ht+1..<q+1}. (proj v,k) \<in> ooov\<alpha>'"
        proof
          fix k assume "k \<in> {?ht+1..<q+1}"
          hence k: "?ht < k" "k \<le> q" by auto
          show "(proj v,k) \<in> ooov\<alpha>'"
          proof (cases "k \<le> seq sat")
            case True thus ?thesis using P(10) sub k(1) by auto
          next
            case False thus ?thesis using extR k ql(2) b2'R by simp
          qed
        qed
        ultimately show ?thesis using P(8) by (auto simp: SEQ_def)
      qed
      moreover have "tp_qualifies I obs ?ht q"
      proof -
        have up: "snd (approximate_ts q obs) \<le> enat (fst (approximate_ts ?ht obs)) + right I"
        proof -
          have "snd (approximate_ts q obs) \<le> snd (approximate_ts b2' obs)"
            using mwf[of q b2'] ql(2) by auto
          moreover have "snd (approximate_ts b2' obs) \<le> enat (fst (approximate_ts ?ht obs)) + right I"
            using b2'q unfolding tp_qualifies_def by auto
          ultimately show ?thesis by (meson order_trans)
        qed
        have low: "left I = 0 \<or> snd (approximate_ts ?ht obs) + enat (left I) \<le> enat (fst (approximate_ts q obs))"
        proof (cases "left I = 0")
          case True thus ?thesis by simp
        next
          case False
          have "snd (approximate_ts ?ht obs) + enat (left I) \<le> enat (fst (approximate_ts a2 obs))"
            using a2q False unfolding tp_qualifies_def by auto
          moreover have "enat (fst (approximate_ts a2 obs)) \<le> enat (fst (approximate_ts q obs))"
            using mwf[of a2 q] a2ho qgt by auto
          ultimately show ?thesis by (meson order_trans)
        qed
        show ?thesis unfolding tp_qualifies_def using low up by simp
      qed
      ultimately show ?thesis using P(1) by auto
    qed
  next
    fix q assume "q \<in> ?Rt"
    then obtain j where sq: "(v,q,j) \<in> SEQ proj ooov\<alpha>' ooov\<beta>" and jl: "?lt \<le> j" and jh: "j \<le> ?ht"
       and ir: "tp_qualifies I obs j q" by blast
    have "j \<le> q" "\<forall>k\<in>{j+1..<q+1}. (proj v,k) \<in> ooov\<alpha>'" using sq by (auto simp: SEQ_def)
    thus "q \<in> ?L" using bound[OF jl jh] ir by auto
  qed
  have rs: "region_subsumes proj I obs ooov\<alpha>' v ?res"
    unfolding region_subsumes_def Sat.sel
  proof (intro allI impI, elim conjE)
    fix tp q assume t1: "?lt \<le> tp" and t2: "tp \<le> ?ht" and t3: "tp \<le> q"
       and ir: "tp_qualifies I obs tp q"
       and run: "\<forall>k\<in>{tp + 1..<q + 1}. (proj v, k) \<in> ooov\<alpha>'"
    show "lowest_out sat \<le> q \<and> q \<le> b2'"
      using bound[OF t1 t2 t3 ir run] by simp
  qed
  have pre': "wf_Sat_pre Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v ?res"
    unfolding wf_Sat_pre_Past_unfold Sat.sel
  proof (intro conjI)
    show "?lt \<le> ?ht" by (rule P(1))
    show "lowest_out sat \<le> b2'" using P(2) hob2' by simp
    show "?lt \<le> R" using P(3) seqR by simp
    show "?lt \<le> lowest_out sat" by (rule P(4))
    show "?ht \<le> b2'" using P(5) hob2' by simp
    show "b2' \<le> R" by (rule b2'R)
    show "(v, ?lt) \<in> ooov\<beta>" by (rule P(7))
    show "(v, ?ht) \<in> ooov\<beta>" by (rule P(8))
    show "\<forall>k\<in>{?lt + 1 .. ?ht - 1}. (proj v, k) \<in> ooov\<alpha>' \<or> (v, k) \<in> ooov\<beta>" using P(9) sub by auto
    show "\<forall>k\<in>{?ht + 1 .. R}. (proj v, k) \<in> ooov\<alpha>'" using extR by auto
  qed
  have "wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v ?res"
    using pre' outeq rs by (simp add: wf_Sat_def)
  thus ?thesis using res_eq s'eq by simp
qed

lemma update_sat_alpha_step_wf_alive:
  assumes wfobs: "wf_obs_seq obs"
      and old:  "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sat"
      and eok:  "sat_endpoints_ok I obs sat"
      and inv': "set pseq' = {j. (proj v, j) \<in> ooov\<alpha>' \<and> alive_tp fr I obs j}"
      and aht: "alive_tp fr I obs (highest_tp sat)"
      and dist': "distinct pseq'"
      and sub:  "ooov\<alpha> \<subseteq> ooov\<alpha>'"
  shows "wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v
           (let s' = pseq_fn_sat Temporal.Past sat pseq';
                prev = qual_band I obs (lowest_tp s') (Ranges.Range (lowest_tp s') (seq s'));
                curr = qual_band I obs (highest_tp s') (Ranges.Range (lowest_tp s') (seq s'))
            in if new_output s' prev \<or> new_output s' curr
               then fst (update_sat Temporal.Past s' prev curr) else s')"
proof -
  let ?lt = "lowest_tp sat" and ?ht = "highest_tp sat"
  let ?s' = "pseq_fn_sat Temporal.Past sat pseq'"
  note key = update_sat_alpha_wf_alive[OF wfobs old eok inv' aht dist' sub]
  from eok obtain a1 b1 a2 b2 where
       apl: "qual_band I obs ?lt (Ranges.Range ?lt (seq sat)) = Ranges.Range a1 b1"
   and aph: "qual_band I obs ?ht (Ranges.Range ?lt (seq sat)) = Ranges.Range a2 b2"
   and lo_eq: "lowest_out sat = max a1 ?lt"
   and ho_eq: "highest_out sat = min b2 (seq sat)"
   and a2ho: "a2 \<le> highest_out sat"
    by (auto simp: sat_endpoints_ok_def)
  define R where "R \<equiv> up (get_pseq Temporal.Past ?ht pseq')"
  have a1lo: "a1 \<le> lowest_out sat" using lo_eq by simp
  have preo: "wf_Sat_pre Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sat" using old by (rule wf_Sat'_imp_pre)
  from preo have P:
      "?lt \<le> ?ht" "?lt \<le> lowest_out sat" "lowest_out sat \<le> highest_out sat" "highest_out sat \<le> seq sat"
      "\<forall>k\<in>{?ht + 1 .. seq sat}. (proj v, k) \<in> ooov\<alpha>"
    by (auto simp: wf_Sat_pre_Past_unfold)
  have seqR: "seq sat \<le> R"
  proof -
    have "\<forall>k. ?ht < k \<and> k \<le> seq sat \<longrightarrow> (proj v, k) \<in> ooov\<alpha>'" using P(5) sub by auto
    thus ?thesis unfolding R_def by (rule get_pseq_run_complete_alive[where proj=proj and v=v, OF inv' dist' _ aht wfobs])
  qed
  have Smax: "max (seq sat) R = R" by (rule max.absorb2[OF seqR])
  have s'eq: "?s' = Sat ?lt ?ht R (lowest_out sat) (highest_out sat)"
    by (simp add: pseq_fn_sat_def Let_def R_def[symmetric] Smax)
  let ?prevB = "qual_band I obs ?lt (Ranges.Range ?lt R)"
  let ?currB = "qual_band I obs ?ht (Ranges.Range ?lt R)"
  from qual_band_extend_up[OF apl seqR] obtain b1' where
    apl': "?prevB = Ranges.Range a1 b1'" by blast
  from qual_band_extend_up[OF aph seqR] obtain b2' where
    aph': "?currB = Ranges.Range a2 b2'" by blast
  have lets: "(let s' = ?s';
                prev = qual_band I obs (lowest_tp s') (Ranges.Range (lowest_tp s') (seq s'));
                curr = qual_band I obs (highest_tp s') (Ranges.Range (lowest_tp s') (seq s'))
            in if new_output s' prev \<or> new_output s' curr
               then fst (update_sat Temporal.Past s' prev curr) else s')
          = (if new_output ?s' ?prevB \<or> new_output ?s' ?currB
             then fst (update_sat Temporal.Past ?s' ?prevB ?currB) else ?s')"
    by (simp add: Let_def s'eq)
  show ?thesis
  proof (cases "new_output ?s' ?prevB \<or> new_output ?s' ?currB")
    case True
    show ?thesis unfolding lets using True key by (simp add: s'eq)
  next
    case False
    hence ncurr: "\<not> new_output ?s' ?currB" by simp
    have a2mem: "in_range a2 ?currB" using aph' qual_band_le[OF aph'] by (simp add: in_range_def)
    have a2lt: "?lt \<le> a2" using qual_band_in_range[OF wfobs] a2mem by (auto simp: in_range_def)
    have b2'mem: "in_range b2' ?currB" using aph' qual_band_le[OF aph'] by (simp add: in_range_def)
    have b2'R: "b2' \<le> R" using qual_band_in_range[OF wfobs] b2'mem by (auto simp: in_range_def)
    have ovc: "overlapping (Ranges.Range a2 b2') (Ranges.Range ?lt R) = Ranges.Range a2 b2'"
      using a2lt b2'R qual_band_le[OF aph']
      by (simp add: overlapping_def Let_def Min_atLeastAtMost_nat Max_atLeastAtMost_nat)
    have nb: "b2' \<le> highest_out sat"
      using ncurr by (simp add: new_output_def s'eq aph' ovc)
    have hoR: "highest_out sat \<le> R" using P(4) seqR by simp
    have res_id: "fst (update_sat Temporal.Past ?s' ?prevB ?currB) = ?s'"
    proof -
      have e1: "max (min a1 (lowest_out sat)) ?lt = lowest_out sat"
        using a1lo lo_eq by simp
      have e2: "min (max b2' (highest_out sat)) R = highest_out sat"
        using nb hoR by simp
      show ?thesis using s'eq apl' aph' e1 e2 by (simp add: update_sat_def Let_def)
    qed
    have wfs': "wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v ?s'"
      using key res_id by (simp add: s'eq)
    show ?thesis unfolding lets using False wfs' by simp
  qed
qed

lemma update_sat_time_wf':
  assumes wfobs:  "wf_obs_seq obs"
      and old:    "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sat"
      and eok:    "sat_endpoints_ok I obs sat"
      and live:   "\<forall>k\<in>{lowest_tp sat + 1 .. lowest_out sat}. (proj v, k) \<in> ooov\<alpha>"
      and seqmax: "(proj v, seq sat + 1) \<notin> ooov\<alpha>"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
  shows "wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v
           (fst (update_sat Temporal.Past sat (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))
                                              (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))))"
proof -
  obtain a1 b1 a2 b2 where
        apl: "qual_band I obs (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)) = Range a1 b1"
    and aph: "qual_band I obs (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)) = Range a2 b2"
    and lo_eq: "lowest_out sat = max a1 (lowest_tp sat)"
    and ho_eq: "highest_out sat = min b2 (seq sat)"
    and a2ho: "a2 \<le> highest_out sat"
    using eok  by (auto simp: sat_endpoints_ok_def)
  have preo: "wf_Sat_pre Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sat" using old by (rule wf_Sat'_imp_pre)
  have outo: "\<And>q. q \<in> {lowest_out sat..highest_out sat} \<Longrightarrow> \<exists>j. (v,q,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> lowest_tp sat \<le> j \<and> j \<le> highest_tp sat \<and> tp_qualifies I obs j q"
    using wf_Sat'_range_reachable[OF old] by blast
  from preo have ltht: "lowest_tp sat \<le> highest_tp sat"
    and loho: "lowest_out sat \<le> highest_out sat"
    and lolt: "lowest_tp sat \<le> lowest_out sat"
    and htho: "highest_tp sat \<le> highest_out sat"
    and hoseq: "highest_out sat \<le> seq sat"
    and ltseq: "lowest_tp sat \<le> seq sat"
    and blt\<beta>: "(v, lowest_tp sat) \<in> ooov\<beta>"
    and bht\<beta>: "(v, highest_tp sat) \<in> ooov\<beta>"
    and ptop: "\<forall>i\<in>{highest_tp sat + 1 .. seq sat}. (proj v, i) \<in> ooov\<alpha>"
    by (auto simp: wf_Sat_pre_Past_unfold)
  have Sobs': "wf_obs_seq obs'" unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  have ab1: "a1 \<le> b1" using qual_band_le[OF apl] .
  have ab2: "a2 \<le> b2" using qual_band_le[OF aph] .
  have a1m: "in_range a1 (qual_band I obs (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using apl ab1 by (simp add: in_range_def)
  have a1q: "tp_qualifies I obs (lowest_tp sat) a1" and a1r: "in_range a1 (Ranges.Range (lowest_tp sat) (seq sat))"
    using qual_band_in_range[OF wfobs] a1m by auto
  have ial: "tp_qualifies I obs' (lowest_tp sat) a1"
    unfolding obs' by (rule approximation_obs_mono[OF wfobs notlit tslo tshi a1q])
  have a1m': "in_range a1 (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using qual_band_in_range[OF Sobs'] ial a1r by auto
  obtain a1' b1' where apl': "qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)) = Range a1' b1'"
    using a1m' by (cases "qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))") (auto simp: in_range_def)
  have a2m: "in_range a2 (qual_band I obs (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using aph ab2 by (simp add: in_range_def)
  have a2q: "tp_qualifies I obs (highest_tp sat) a2" and a2r: "in_range a2 (Ranges.Range (lowest_tp sat) (seq sat))"
    using qual_band_in_range[OF wfobs] a2m by auto
  have iah: "tp_qualifies I obs' (highest_tp sat) a2"
    unfolding obs' by (rule approximation_obs_mono[OF wfobs notlit tslo tshi a2q])
  have a2m': "in_range a2 (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using qual_band_in_range[OF Sobs'] iah a2r by auto
  obtain a2' b2' where aph': "qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)) = Range a2' b2'"
    using a2m' by (cases "qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))") (auto simp: in_range_def)
  have gl: "a1' \<le> a1 \<and> b1 \<le> b1'"
    by (rule qual_band_obs_insert_mono[OF wfobs notlit tslo tshi apl apl'[unfolded obs']])
  have gh: "a2' \<le> a2 \<and> b2 \<le> b2'"
    by (rule qual_band_obs_insert_mono[OF wfobs notlit tslo tshi aph aph'[unfolded obs']])
  have a1lo: "a1' \<le> lowest_out sat" using gl lo_eq by (simp add: max.coboundedI1)
  have b2ho: "highest_out sat \<le> b2'" using gh ho_eq by (simp add: min.coboundedI1)
  have res_eq: "fst (update_sat Temporal.Past sat (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))) (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))))
              = Sat (lowest_tp sat) (highest_tp sat) (seq sat) (max a1' (lowest_tp sat)) (min b2' (seq sat))"
    unfolding apl' aph' using a1lo b2ho by (simp add: update_sat_def Let_def min_def max_def)
  have Sobs': "wf_obs_seq obs'" unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  have flt: "find (inside_tp (lowest_tp sat)) obs' = Some (obs_cover (lowest_tp sat) obs')" by (rule wf_obs_seq_find[OF Sobs'])
  have fht: "find (inside_tp (highest_tp sat)) obs' = Some (obs_cover (highest_tp sat) obs')" by (rule wf_obs_seq_find[OF Sobs'])
  have bound: "\<And>j q. lowest_tp sat \<le> j \<Longrightarrow> j \<le> highest_tp sat \<Longrightarrow> j \<le> q \<Longrightarrow> (\<forall>k\<in>{j+1..q}. (proj v,k) \<in> ooov\<alpha>)
                 \<Longrightarrow> tp_qualifies I obs' j q \<Longrightarrow> q \<in> {max a1' (lowest_tp sat) .. min b2' (seq sat)}"
  proof -
    fix j q assume ltj: "lowest_tp sat \<le> j" and jht: "j \<le> highest_tp sat"
      and jq: "j \<le> q" and runj: "\<forall>k\<in>{j+1..q}. (proj v,k) \<in> ooov\<alpha>" and irq: "tp_qualifies I obs' j q"
    have qseq: "q \<le> seq sat"
    proof (rule ccontr)
      assume "\<not> q \<le> seq sat" hence "seq sat + 1 \<le> q" by simp
      moreover have "j + 1 \<le> seq sat + 1" using jht htho hoseq by simp
      ultimately have "seq sat + 1 \<in> {j+1..q}" by simp
      hence "(proj v, seq sat + 1) \<in> ooov\<alpha>" using runj by blast
      thus False using seqmax by simp
    qed
    have qmem: "in_range q (qual_band I obs' j (Ranges.Range (lowest_tp sat) (seq sat)))"
      using qual_band_in_range[OF Sobs'] irq ltj jq qseq by (auto simp: in_range_def)
    then obtain aj bj where apj: "qual_band I obs' j (Ranges.Range (lowest_tp sat) (seq sat)) = Range aj bj"
      by (cases "qual_band I obs' j (Ranges.Range (lowest_tp sat) (seq sat))") (auto simp: in_range_def)
    have qaj: "aj \<le> q" and qbj: "q \<le> bj" using qmem apj by (auto simp: in_range_def)
    have el: "a1' \<le> aj" by (rule qual_band_min_anchor_mono[OF Sobs' ltj apl' apj])
    have eh: "bj \<le> b2'" by (rule qual_band_max_anchor_mono[OF Sobs' jht apj aph'])
    have "a1' \<le> q" using el qaj by simp
    hence ql: "max a1' (lowest_tp sat) \<le> q" using ltj jq by simp
    have "q \<le> b2'" using eh qbj by simp
    hence "q \<le> min b2' (seq sat)" using qseq by simp
    with ql show "q \<in> {max a1' (lowest_tp sat) .. min b2' (seq sat)}" by simp
  qed
  have reach': "{max a1' (lowest_tp sat) .. min b2' (seq sat)} = {q. \<exists>j. (v,q,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> lowest_tp sat \<le> j \<and> j \<le> highest_tp sat \<and> tp_qualifies I obs' j q}"
  proof (rule equalityI; rule subsetI)
    fix q assume qin: "q \<in> {max a1' (lowest_tp sat) .. min b2' (seq sat)}"
    have qlt: "lowest_tp sat \<le> q" and qa1': "a1' \<le> q" and qseq: "q \<le> seq sat" and qb2': "q \<le> b2'" using qin by auto
    consider (mid) "lowest_out sat \<le> q \<and> q \<le> highest_out sat" | (low) "q < lowest_out sat" | (high) "highest_out sat < q" by linarith
    then show "q \<in> {q. \<exists>j. (v,q,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> lowest_tp sat \<le> j \<and> j \<le> highest_tp sat \<and> tp_qualifies I obs' j q}"
    proof cases
      case mid
      hence "q \<in> {lowest_out sat .. highest_out sat}" by simp
      from outo[OF this] obtain j where j: "(v,q,j) \<in> SEQ proj ooov\<alpha> ooov\<beta>" "lowest_tp sat \<le> j" "j \<le> highest_tp sat" "tp_qualifies I obs j q" by blast
      have "tp_qualifies I obs' j q" using j(4) unfolding obs' by (rule approximation_obs_mono[OF wfobs notlit tslo tshi])
      with j(1,2,3) show ?thesis by blast
    next
      case low
      have lolt: "lowest_tp sat < lowest_out sat" using qlt low by simp
      have loa1: "lowest_out sat = a1" using lo_eq lolt by (simp add: max_def split: if_splits)
      have qb1: "q \<le> b1'" using low loa1 ab1 conjunct2[OF gl] by simp
      have runlt: "\<forall>k\<in>{lowest_tp sat+1..q}. (proj v,k) \<in> ooov\<alpha>" using live low by auto
      have "(v,q,lowest_tp sat) \<in> SEQ proj ooov\<alpha> ooov\<beta>" using qlt blt\<beta> runlt by (auto simp: SEQ_def)
      moreover have "tp_qualifies I obs' (lowest_tp sat) q"
      proof -
        have "in_range q (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
          using qa1' qb1 apl' by (simp add: in_range_def)
        thus ?thesis using qual_band_in_range[OF Sobs'] by auto
      qed
      ultimately show ?thesis using ltht by blast
    next
      case high
      have qa2': "a2' \<le> q" using high a2ho conjunct1[OF gh] by simp
      have runht: "\<forall>k\<in>{highest_tp sat+1..q}. (proj v,k) \<in> ooov\<alpha>" using ptop qseq by auto
      have "(v,q,highest_tp sat) \<in> SEQ proj ooov\<alpha> ooov\<beta>" using high htho bht\<beta> runht by (auto simp: SEQ_def)
      moreover have "tp_qualifies I obs' (highest_tp sat) q"
      proof -
        have "in_range q (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
          using qa2' qb2' aph' by (simp add: in_range_def)
        thus ?thesis using qual_band_in_range[OF Sobs'] by auto
      qed
      ultimately show ?thesis using ltht by blast
    qed
  next
    fix q assume "q \<in> {q. \<exists>j. (v,q,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> lowest_tp sat \<le> j \<and> j \<le> highest_tp sat \<and> tp_qualifies I obs' j q}"
    then obtain j where jb1: "lowest_tp sat \<le> j" and jb2: "j \<le> highest_tp sat" and sqj: "(v,q,j) \<in> SEQ proj ooov\<alpha> ooov\<beta>" and irj: "tp_qualifies I obs' j q" by blast
    have jq: "j \<le> q" and rj: "\<forall>k\<in>{j+1..q}. (proj v,k) \<in> ooov\<alpha>" using sqj by (auto simp: SEQ_def)
    show "q \<in> {max a1' (lowest_tp sat) .. min b2' (seq sat)}" by (rule bound[OF jb1 jb2 jq rj irj])
  qed
  have loslo: "max a1' (lowest_tp sat) \<le> lowest_out sat" using conjunct1[OF gl] lo_eq by (metis max.mono order_refl)
  have hosho: "highest_out sat \<le> min b2' (seq sat)" using conjunct2[OF gh] ho_eq by (metis min.mono order_refl)
  have lo'ho': "max a1' (lowest_tp sat) \<le> min b2' (seq sat)" using loslo hosho loho by linarith
  have rs': "region_subsumes proj I obs' ooov\<alpha> v (Sat (lowest_tp sat) (highest_tp sat) (seq sat) (max a1' (lowest_tp sat)) (min b2' (seq sat)))"
    unfolding region_subsumes_def Sat.sel
  proof (intro allI impI, elim conjE)
    fix tp i assume tlt: "lowest_tp sat \<le> tp" and tht: "tp \<le> highest_tp sat" and ti: "tp \<le> i"
      and iri: "tp_qualifies I obs' tp i" and runi: "\<forall>k\<in>{tp+1..<i+1}. (proj v,k) \<in> ooov\<alpha>"
    have run': "\<forall>k\<in>{tp+1..i}. (proj v,k) \<in> ooov\<alpha>" using runi by auto
    have "i \<in> {max a1' (lowest_tp sat) .. min b2' (seq sat)}" by (rule bound[OF tlt tht ti run' iri])
    thus "max a1' (lowest_tp sat) \<le> i \<and> i \<le> min b2' (seq sat)" by simp
  qed
  have pre': "wf_Sat_pre Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v (Sat (lowest_tp sat) (highest_tp sat) (seq sat) (max a1' (lowest_tp sat)) (min b2' (seq sat)))"
    using preo lo'ho' htho hosho by (auto simp: wf_Sat_pre_Past_unfold)
  show ?thesis unfolding res_eq using pre' reach' rs' by (simp add: wf_Sat_def)
qed

lemma update_sat_time_eok':
  assumes wfobs:  "wf_obs_seq obs"
      and old:    "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sat"
      and eok:    "sat_endpoints_ok I obs sat"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
  shows "sat_endpoints_ok I obs'
           (fst (update_sat Temporal.Past sat (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))
                                              (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))))"
proof -
  obtain a1 b1 a2 b2 where
        apl: "qual_band I obs (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)) = Range a1 b1"
    and aph: "qual_band I obs (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)) = Range a2 b2"
    and lo_eq: "lowest_out sat = max a1 (lowest_tp sat)"
    and ho_eq: "highest_out sat = min b2 (seq sat)"
    and a2ho: "a2 \<le> highest_out sat"
    using eok by (auto simp: sat_endpoints_ok_def)
  from old have preo: "wf_Sat_pre Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sat" by (rule wf_Sat'_imp_pre)
  from preo have loho: "lowest_out sat \<le> highest_out sat" and hoseq: "highest_out sat \<le> seq sat"
    by (auto simp: wf_Sat_pre_Past_unfold)
  have Sobs': "wf_obs_seq obs'" unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  have ab1: "a1 \<le> b1" using qual_band_le[OF apl] .
  have ab2: "a2 \<le> b2" using qual_band_le[OF aph] .
  have a1m: "in_range a1 (qual_band I obs (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using apl ab1 by (simp add: in_range_def)
  have a1q: "tp_qualifies I obs (lowest_tp sat) a1" and a1r: "in_range a1 (Ranges.Range (lowest_tp sat) (seq sat))"
    using qual_band_in_range[OF wfobs] a1m by auto
  have ial: "tp_qualifies I obs' (lowest_tp sat) a1"
    unfolding obs' by (rule approximation_obs_mono[OF wfobs notlit tslo tshi a1q])
  have a1m': "in_range a1 (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using qual_band_in_range[OF Sobs'] ial a1r by auto
  obtain a1' b1' where apl': "qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)) = Range a1' b1'"
    using a1m' by (cases "qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))") (auto simp: in_range_def)
  have a2m: "in_range a2 (qual_band I obs (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using aph ab2 by (simp add: in_range_def)
  have a2q: "tp_qualifies I obs (highest_tp sat) a2" and a2r: "in_range a2 (Ranges.Range (lowest_tp sat) (seq sat))"
    using qual_band_in_range[OF wfobs] a2m by auto
  have iah: "tp_qualifies I obs' (highest_tp sat) a2"
    unfolding obs' by (rule approximation_obs_mono[OF wfobs notlit tslo tshi a2q])
  have a2m': "in_range a2 (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using qual_band_in_range[OF Sobs'] iah a2r by auto
  obtain a2' b2' where aph': "qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)) = Range a2' b2'"
    using a2m' by (cases "qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))") (auto simp: in_range_def)
  have gl: "a1' \<le> a1 \<and> b1 \<le> b1'"
    by (rule qual_band_obs_insert_mono[OF wfobs notlit tslo tshi apl apl'[unfolded obs']])
  have gh: "a2' \<le> a2 \<and> b2 \<le> b2'"
    by (rule qual_band_obs_insert_mono[OF wfobs notlit tslo tshi aph aph'[unfolded obs']])
  have a1lo: "a1' \<le> lowest_out sat" using gl lo_eq by (simp add: max.coboundedI1)
  have b2ho: "highest_out sat \<le> b2'" using gh ho_eq by (simp add: min.coboundedI1)
  have res_eq: "fst (update_sat Temporal.Past sat (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))) (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))))
              = Sat (lowest_tp sat) (highest_tp sat) (seq sat) (max a1' (lowest_tp sat)) (min b2' (seq sat))"
    unfolding apl' aph' using a1lo b2ho by (simp add: update_sat_def Let_def min_def max_def)
  have hosho: "highest_out sat \<le> min b2' (seq sat)" using conjunct2[OF gh] ho_eq by (metis min.mono order_refl)
  have a2'ho': "a2' \<le> min b2' (seq sat)" using conjunct1[OF gh] a2ho hosho by simp
  show ?thesis unfolding res_eq sat_endpoints_ok_def Sat.sel using apl' aph' a2'ho' by auto
qed


lemma update_sat_time_step_wf':
  assumes wfobs:  "wf_obs_seq obs"
      and old:    "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sat"
      and eok:    "sat_endpoints_ok I obs sat"
      and live:   "\<forall>k\<in>{lowest_tp sat + 1 .. lowest_out sat}. (proj v, k) \<in> ooov\<alpha>"
      and seqmax: "(proj v, seq sat + 1) \<notin> ooov\<alpha>"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
  shows "wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v
           (if new_output sat (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))
               \<or> new_output sat (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))
            then fst (update_sat Temporal.Past sat (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))
                                                   (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))))
            else sat)"
proof (cases "new_output sat (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))
               \<or> new_output sat (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))")
  case True
  thus ?thesis using update_sat_time_wf'[OF wfobs old eok live seqmax obs' notlit tslo tshi] by simp
next
  case False
  hence ncurr: "\<not> new_output sat (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))" by simp
  obtain a1 b1 a2 b2 where
        apl: "qual_band I obs (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)) = Range a1 b1"
    and aph: "qual_band I obs (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)) = Range a2 b2"
    and lo_eq: "lowest_out sat = max a1 (lowest_tp sat)"
    and ho_eq: "highest_out sat = min b2 (seq sat)"
    and a2ho: "a2 \<le> highest_out sat"
    using eok by (auto simp: sat_endpoints_ok_def)
  have Sobs': "wf_obs_seq obs'" unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  from old[THEN wf_Sat'_imp_pre] have loho: "lowest_out sat \<le> highest_out sat" and hoseq: "highest_out sat \<le> seq sat"
    and ltlo: "lowest_tp sat \<le> lowest_out sat"
    by (auto simp: wf_Sat_pre_Past_unfold)
  have ab1: "a1 \<le> b1" using qual_band_le[OF apl] .
  have ab2: "a2 \<le> b2" using qual_band_le[OF aph] .
  have a1m: "in_range a1 (qual_band I obs (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using apl ab1 by (simp add: in_range_def)
  have a1q: "tp_qualifies I obs (lowest_tp sat) a1" and a1r: "in_range a1 (Ranges.Range (lowest_tp sat) (seq sat))"
    using qual_band_in_range[OF wfobs] a1m by auto
  have ial: "tp_qualifies I obs' (lowest_tp sat) a1"
    unfolding obs' by (rule approximation_obs_mono[OF wfobs notlit tslo tshi a1q])
  have a1m': "in_range a1 (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using qual_band_in_range[OF Sobs'] ial a1r by auto
  obtain a1' b1' where apl': "qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)) = Range a1' b1'"
    using a1m' by (cases "qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))") (auto simp: in_range_def)
  have a2m: "in_range a2 (qual_band I obs (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using aph ab2 by (simp add: in_range_def)
  have a2q: "tp_qualifies I obs (highest_tp sat) a2" and a2r: "in_range a2 (Ranges.Range (lowest_tp sat) (seq sat))"
    using qual_band_in_range[OF wfobs] a2m by auto
  have iah: "tp_qualifies I obs' (highest_tp sat) a2"
    unfolding obs' by (rule approximation_obs_mono[OF wfobs notlit tslo tshi a2q])
  have a2m': "in_range a2 (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using qual_band_in_range[OF Sobs'] iah a2r by auto
  obtain a2' b2' where aph': "qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)) = Range a2' b2'"
    using a2m' by (cases "qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))") (auto simp: in_range_def)
  have a2'mem: "in_range a2' (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using aph' qual_band_le[OF aph'] by (simp add: in_range_def)
  have b2'mem: "in_range b2' (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using aph' qual_band_le[OF aph'] by (simp add: in_range_def)
  have a2'lt: "lowest_tp sat \<le> a2'"
    using qual_band_in_range[OF Sobs'] a2'mem by (auto simp: in_range_def)
  have b2'seq: "b2' \<le> seq sat"
    using qual_band_in_range[OF Sobs'] b2'mem by (auto simp: in_range_def)
  have ovc: "overlapping (Ranges.Range a2' b2') (Ranges.Range (lowest_tp sat) (seq sat)) = Ranges.Range a2' b2'"
    using a2'lt b2'seq qual_band_le[OF aph']
    by (simp add: overlapping_def Let_def is_empty_def
                  Min_atLeastAtMost_nat Max_atLeastAtMost_nat)
  have nb: "b2' \<le> highest_out sat"
    using ncurr by (simp add: new_output_def aph' ovc)
  have nprev: "\<not> new_output sat (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using False by simp
  have a1'memP: "in_range a1' (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using apl' qual_band_le[OF apl'] by (simp add: in_range_def)
  have b1'memP: "in_range b1' (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using apl' qual_band_le[OF apl'] by (simp add: in_range_def)
  have a1'ltP: "lowest_tp sat \<le> a1'"
    using qual_band_in_range[OF Sobs'] a1'memP by (auto simp: in_range_def)
  have b1'seqP: "b1' \<le> seq sat"
    using qual_band_in_range[OF Sobs'] b1'memP by (auto simp: in_range_def)
  have ovcP: "overlapping (Ranges.Range a1' b1') (Ranges.Range (lowest_tp sat) (seq sat)) = Ranges.Range a1' b1'"
    using a1'ltP b1'seqP qual_band_le[OF apl']
    by (simp add: overlapping_def Let_def is_empty_def
                  Min_atLeastAtMost_nat Max_atLeastAtMost_nat)
  have na: "lowest_out sat \<le> a1'"
    using nprev by (simp add: new_output_def apl' ovcP)
  have gl: "a1' \<le> a1 \<and> b1 \<le> b1'"
    by (rule qual_band_obs_insert_mono[OF wfobs notlit tslo tshi apl apl'[unfolded obs']])
  have a1lo: "a1' \<le> lowest_out sat" using gl lo_eq by (simp add: max.coboundedI1)
  have a1'lo_eq: "a1' = lowest_out sat" using a1lo na by simp
  have e1: "max (min a1' (lowest_out sat)) (lowest_tp sat) = lowest_out sat"
    using a1'lo_eq ltlo by simp
  have e2: "min (max b2' (highest_out sat)) (seq sat) = highest_out sat"
    using nb hoseq by simp
  have rid: "fst (update_sat Temporal.Past sat (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))
                                               (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))) = sat"
    unfolding apl' aph' using e1 e2
    by (cases sat) (simp add: update_sat_def Let_def)
  have "wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v
          (fst (update_sat Temporal.Past sat (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))
                                             (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))))"
    by (rule update_sat_time_wf'[OF wfobs old eok live seqmax obs' notlit tslo tshi])
  hence "wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v sat" using rid by simp
  thus ?thesis using False by simp
qed

lemma update_sat_time_step_eok':
  assumes wfobs:  "wf_obs_seq obs"
      and old:    "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sat"
      and eok:    "sat_endpoints_ok I obs sat"
      and live:   "\<forall>k\<in>{lowest_tp sat + 1 .. lowest_out sat}. (proj v, k) \<in> ooov\<alpha>"
      and seqmax: "(proj v, seq sat + 1) \<notin> ooov\<alpha>"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
  shows "sat_endpoints_ok I obs'
           (if new_output sat (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))
               \<or> new_output sat (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))
            then fst (update_sat Temporal.Past sat (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))
                                                   (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))))
            else sat)"
proof (cases "new_output sat (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))
               \<or> new_output sat (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))")
  case True
  thus ?thesis
    using update_sat_time_eok'[OF wfobs old eok obs' notlit tslo tshi] by simp
next
  case False
  hence ncurr: "\<not> new_output sat (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))" by simp
  obtain a1 b1 a2 b2 where
        apl: "qual_band I obs (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)) = Range a1 b1"
    and aph: "qual_band I obs (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)) = Range a2 b2"
    and lo_eq: "lowest_out sat = max a1 (lowest_tp sat)"
    and ho_eq: "highest_out sat = min b2 (seq sat)"
    and a2ho: "a2 \<le> highest_out sat"
    using eok by (auto simp: sat_endpoints_ok_def)
  have Sobs': "wf_obs_seq obs'" unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  have ab2: "a2 \<le> b2" using qual_band_le[OF aph] .
  have a2m: "in_range a2 (qual_band I obs (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using aph ab2 by (simp add: in_range_def)
  have a2q: "tp_qualifies I obs (highest_tp sat) a2" and a2r: "in_range a2 (Ranges.Range (lowest_tp sat) (seq sat))"
    using qual_band_in_range[OF wfobs] a2m by auto
  have iah: "tp_qualifies I obs' (highest_tp sat) a2"
    unfolding obs' by (rule approximation_obs_mono[OF wfobs notlit tslo tshi a2q])
  have a2m': "in_range a2 (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using qual_band_in_range[OF Sobs'] iah a2r by auto
  obtain a2' b2' where aph': "qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)) = Range a2' b2'"
    using a2m' by (cases "qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))") (auto simp: in_range_def)  have a2'mem: "in_range a2' (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using aph' qual_band_le[OF aph'] by (simp add: in_range_def)
  have b2'mem: "in_range b2' (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
    using aph' qual_band_le[OF aph'] by (simp add: in_range_def)
  have a2'lt: "lowest_tp sat \<le> a2'"
    using qual_band_in_range[OF Sobs'] a2'mem by (auto simp: in_range_def)
  have b2'seq: "b2' \<le> seq sat"
    using qual_band_in_range[OF Sobs'] b2'mem by (auto simp: in_range_def)
  have ovc: "overlapping (Ranges.Range a2' b2') (Ranges.Range (lowest_tp sat) (seq sat)) = Ranges.Range a2' b2'"
    using a2'lt b2'seq qual_band_le[OF aph']
    by (simp add: overlapping_def Let_def is_empty_def
                  Min_atLeastAtMost_nat Max_atLeastAtMost_nat)
  have nb: "b2' \<le> highest_out sat"
    using ncurr by (simp add: new_output_def aph' ovc)
  have gh: "a2' \<le> a2 \<and> b2 \<le> b2'"
    by (rule qual_band_obs_insert_mono[OF wfobs notlit tslo tshi aph aph'[unfolded obs']])
  have hob2': "highest_out sat \<le> b2'" using conjunct2[OF gh] ho_eq
    by (metis min.coboundedI1)
  have "sat_endpoints_ok I obs'
          (fst (update_sat Temporal.Past sat (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))
                                             (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))))"
    by (rule update_sat_time_eok'[OF wfobs old eok obs' notlit tslo tshi])
  moreover have rid: "fst (update_sat Temporal.Past sat (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))
                                             (qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))) = sat"
  proof -
    from old[THEN wf_Sat'_imp_pre] have loho: "lowest_out sat \<le> highest_out sat" and hoseq: "highest_out sat \<le> seq sat"
      and ltlo: "lowest_tp sat \<le> lowest_out sat"
      by (auto simp: wf_Sat_pre_Past_unfold)
    have a1lt: "a1 \<le> b1" using qual_band_le[OF apl] .
    have a1m: "in_range a1 (qual_band I obs (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
      using apl a1lt by (simp add: in_range_def)
    have a1q: "tp_qualifies I obs (lowest_tp sat) a1" and a1r: "in_range a1 (Ranges.Range (lowest_tp sat) (seq sat))"
      using qual_band_in_range[OF wfobs] a1m by auto
    have ial: "tp_qualifies I obs' (lowest_tp sat) a1"
      unfolding obs' by (rule approximation_obs_mono[OF wfobs notlit tslo tshi a1q])
    have a1m': "in_range a1 (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
      using qual_band_in_range[OF Sobs'] ial a1r by auto
    obtain a1' b1' where apl': "qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)) = Range a1' b1'"
      using a1m' by (cases "qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))") (auto simp: in_range_def)
    have gl: "a1' \<le> a1 \<and> b1 \<le> b1'"
      by (rule qual_band_obs_insert_mono[OF wfobs notlit tslo tshi apl apl'[unfolded obs']])
    have a1lo: "a1' \<le> lowest_out sat" using gl lo_eq by (simp add: max.coboundedI1)
    have nprev: "\<not> new_output sat (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
      using False by simp
    have a1'memP: "in_range a1' (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
      using apl' qual_band_le[OF apl'] by (simp add: in_range_def)
    have b1'memP: "in_range b1' (qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat)))"
      using apl' qual_band_le[OF apl'] by (simp add: in_range_def)
    have a1'ltP: "lowest_tp sat \<le> a1'"
      using qual_band_in_range[OF Sobs'] a1'memP by (auto simp: in_range_def)
    have b1'seqP: "b1' \<le> seq sat"
      using qual_band_in_range[OF Sobs'] b1'memP by (auto simp: in_range_def)
    have ovcP: "overlapping (Ranges.Range a1' b1') (Ranges.Range (lowest_tp sat) (seq sat)) = Ranges.Range a1' b1'"
      using a1'ltP b1'seqP qual_band_le[OF apl']
      by (simp add: overlapping_def Let_def is_empty_def
                    Min_atLeastAtMost_nat Max_atLeastAtMost_nat)
    have na: "lowest_out sat \<le> a1'"
      using nprev by (simp add: new_output_def apl' ovcP)
    have a1'lo_eq: "a1' = lowest_out sat" using a1lo na by simp
    have e1: "max (min a1' (lowest_out sat)) (lowest_tp sat) = lowest_out sat"
      using a1'lo_eq ltlo by simp
    have e2: "min (max b2' (highest_out sat)) (seq sat) = highest_out sat"
      using nb hoseq by simp
    show ?thesis unfolding apl' aph' using e1 e2
      by (cases sat) (simp add: update_sat_def Let_def)
  qed
  ultimately have "sat_endpoints_ok I obs' sat" by simp
  thus ?thesis using False by simp
qed


lemma split_active_time_wf':
  assumes wfobs: "wf_obs_seq obs"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and sats0wf: "\<forall>s\<in>set sats0. wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s \<and> sat_endpoints_ok I obs s
                      \<and> (\<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>) \<and> (proj v, seq s + 1) \<notin> ooov\<alpha>"
      and keptwf: "\<forall>s\<in>set kept. wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v s"
      and updwf:  "\<forall>s\<in>set upd.  wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v s"
  shows "\<forall>s \<in> set (fst (split_on_opt_time_active Temporal.Past sats0 kept upd acc obs' I))
              \<union> set (fst (snd (split_on_opt_time_active Temporal.Past sats0 kept upd acc obs' I))).
         wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v s"
proof
  fix s
  assume "s \<in> set (fst (split_on_opt_time_active Temporal.Past sats0 kept upd acc obs' I))
              \<union> set (fst (snd (split_on_opt_time_active Temporal.Past sats0 kept upd acc obs' I)))"
  hence "s \<in> (\<lambda>e. if new_output e (qual_band I obs' (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                      \<or> new_output e (qual_band I obs' (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                  then fst (update_sat Temporal.Past e (qual_band I obs' (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                                                      (qual_band I obs' (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))
                  else e) ` set sats0 \<union> set kept \<union> set upd"
    using split_active_set by blast
  thus "wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v s"
  proof (elim UnE)
    assume "s \<in> (\<lambda>e. if new_output e (qual_band I obs' (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                         \<or> new_output e (qual_band I obs' (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                     then fst (update_sat Temporal.Past e (qual_band I obs' (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                                                         (qual_band I obs' (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))
                     else e) ` set sats0"
    then obtain s0 where s0in: "s0 \<in> set sats0"
      and seq: "s = (if new_output s0 (qual_band I obs' (lowest_tp s0) (Ranges.Range (lowest_tp s0) (seq s0)))
                          \<or> new_output s0 (qual_band I obs' (highest_tp s0) (Ranges.Range (lowest_tp s0) (seq s0)))
                      then fst (update_sat Temporal.Past s0 (qual_band I obs' (lowest_tp s0) (Ranges.Range (lowest_tp s0) (seq s0)))
                                                          (qual_band I obs' (highest_tp s0) (Ranges.Range (lowest_tp s0) (seq s0))))
                      else s0)" by auto
    have sw: "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s0"
     and se: "sat_endpoints_ok I obs s0"
     and sl: "\<forall>k\<in>{lowest_tp s0 + 1 .. lowest_out s0}. (proj v, k) \<in> ooov\<alpha>"
     and sm: "(proj v, seq s0 + 1) \<notin> ooov\<alpha>" using sats0wf s0in by auto
    show "wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v s"
      unfolding seq by (rule update_sat_time_step_wf'[OF wfobs sw se sl sm obs' notlit tslo tshi])
  next
    assume "s \<in> set kept" thus ?thesis using keptwf by blast
  next
    assume "s \<in> set upd" thus ?thesis using updwf by blast
  qed
qed


lemma split_active_time_eok':
  assumes wfobs: "wf_obs_seq obs"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and sats0wf: "\<forall>s\<in>set sats0. wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s \<and> sat_endpoints_ok I obs s
                      \<and> (\<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>) \<and> (proj v, seq s + 1) \<notin> ooov\<alpha>"
      and kepteok: "\<forall>s\<in>set kept. sat_endpoints_ok I obs' s"
      and updeok:  "\<forall>s\<in>set upd.  sat_endpoints_ok I obs' s"
  shows "\<forall>s \<in> set (fst (split_on_opt_time_active Temporal.Past sats0 kept upd acc obs' I))
              \<union> set (fst (snd (split_on_opt_time_active Temporal.Past sats0 kept upd acc obs' I))).
         sat_endpoints_ok I obs' s"
proof
  fix s
  assume "s \<in> set (fst (split_on_opt_time_active Temporal.Past sats0 kept upd acc obs' I))
              \<union> set (fst (snd (split_on_opt_time_active Temporal.Past sats0 kept upd acc obs' I)))"
  hence "s \<in> (\<lambda>e. if new_output e (qual_band I obs' (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                      \<or> new_output e (qual_band I obs' (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                  then fst (update_sat Temporal.Past e (qual_band I obs' (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                                                      (qual_band I obs' (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))
                  else e) ` set sats0 \<union> set kept \<union> set upd"
    using split_active_set by auto
  thus "sat_endpoints_ok I obs' s"
  proof (elim UnE)
    assume "s \<in> (\<lambda>e. if new_output e (qual_band I obs' (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                         \<or> new_output e (qual_band I obs' (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                     then fst (update_sat Temporal.Past e (qual_band I obs' (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                                                         (qual_band I obs' (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))
                     else e) ` set sats0"
    then obtain s0 where s0in: "s0 \<in> set sats0"
      and seq: "s = (if new_output s0 (qual_band I obs' (lowest_tp s0) (Ranges.Range (lowest_tp s0) (seq s0)))
                          \<or> new_output s0 (qual_band I obs' (highest_tp s0) (Ranges.Range (lowest_tp s0) (seq s0)))
                      then fst (update_sat Temporal.Past s0 (qual_band I obs' (lowest_tp s0) (Ranges.Range (lowest_tp s0) (seq s0)))
                                                          (qual_band I obs' (highest_tp s0) (Ranges.Range (lowest_tp s0) (seq s0))))
                      else s0)" by auto
    have sw: "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s0"
     and se: "sat_endpoints_ok I obs s0"
     and sl: "\<forall>k\<in>{lowest_tp s0 + 1 .. lowest_out s0}. (proj v, k) \<in> ooov\<alpha>"
     and sm: "(proj v, seq s0 + 1) \<notin> ooov\<alpha>" using sats0wf s0in by auto
    show "sat_endpoints_ok I obs' s"
      unfolding seq by (rule update_sat_time_step_eok'[OF wfobs sw se sl sm obs' notlit tslo tshi])
  next
    assume "s \<in> set kept" thus ?thesis using kepteok by blast
  next
    assume "s \<in> set upd" thus ?thesis using updeok by blast
  qed
qed


lemma split_active_alpha_wf_alive:
  assumes wfobs: "wf_obs_seq obs"
      and inv': "set pseq' = {j. (proj v, j) \<in> ooov\<alpha>' \<and> alive_tp fr I obs j}"
      and dist': "distinct pseq'"
      and sub: "ooov\<alpha> \<subseteq> ooov\<alpha>'"
      and salive: "\<forall>s\<in>set sats0. alive_tp fr I obs (highest_tp s)"
      and sats0wf: "\<forall>s\<in>set sats0. wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s \<and> sat_endpoints_ok I obs s"
      and keptwf: "\<forall>s\<in>set kept. wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v s"
      and updwf:  "\<forall>s\<in>set upd.  wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v s"
  shows "\<forall>s \<in> set (fst (split_on_opt_time_active Temporal.Past
                          (map (\<lambda>s. pseq_fn_sat Temporal.Past s pseq') sats0) kept upd acc obs I))
              \<union> set (fst (snd (split_on_opt_time_active Temporal.Past
                          (map (\<lambda>s. pseq_fn_sat Temporal.Past s pseq') sats0) kept upd acc obs I))).
         wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v s"
proof
  fix s
  assume "s \<in> set (fst (split_on_opt_time_active Temporal.Past
                          (map (\<lambda>s. pseq_fn_sat Temporal.Past s pseq') sats0) kept upd acc obs I))
              \<union> set (fst (snd (split_on_opt_time_active Temporal.Past
                          (map (\<lambda>s. pseq_fn_sat Temporal.Past s pseq') sats0) kept upd acc obs I)))"
  hence "s \<in> (\<lambda>e. if new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                      \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                  then fst (update_sat Temporal.Past e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                                                      (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))
                  else e) ` set (map (\<lambda>s. pseq_fn_sat Temporal.Past s pseq') sats0) \<union> set kept \<union> set upd"
    using split_active_set by blast
  thus "wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v s"
  proof (elim UnE)
    assume "s \<in> (\<lambda>e. if new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                         \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                     then fst (update_sat Temporal.Past e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                                                         (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))
                     else e) ` set (map (\<lambda>s. pseq_fn_sat Temporal.Past s pseq') sats0)"
    then obtain s0 where s0in: "s0 \<in> set sats0"
      and seq: "s = (\<lambda>e. if new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                             \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                         then fst (update_sat Temporal.Past e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                                                             (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))
                         else e) (pseq_fn_sat Temporal.Past s0 pseq')"
      by auto
    have sw: "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s0"
     and se: "sat_endpoints_ok I obs s0" using sats0wf s0in by auto
    have s_eq: "s = (let s' = pseq_fn_sat Temporal.Past s0 pseq';
                         prev = qual_band I obs (lowest_tp s') (Ranges.Range (lowest_tp s') (seq s'));
                         curr = qual_band I obs (highest_tp s') (Ranges.Range (lowest_tp s') (seq s'))
                     in if new_output s' prev \<or> new_output s' curr
                        then fst (update_sat Temporal.Past s' prev curr) else s')"
      using seq by (simp add: Let_def)
    have aht0: "alive_tp fr I obs (highest_tp s0)" using salive s0in by blast
    show "wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v s"
      unfolding s_eq by (rule update_sat_alpha_step_wf_alive[OF wfobs sw se inv' aht0 dist' sub])
  next
    assume "s \<in> set kept" thus ?thesis using keptwf by blast
  next
    assume "s \<in> set upd" thus ?thesis using updwf by blast
  qed
qed

text \<open>C6 companion of @{thm split_active_alpha_wf}: the same fold also preserves @{const sat_endpoints_ok}
  for every produced Sat — per-element via @{thm update_sat_alpha_step_eok}, accumulators by hypothesis.\<close>

lemma update_sat_alpha_eok_alive:
  assumes wfobs: "wf_obs_seq obs"
      and old:  "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sat"
      and eok:  "sat_endpoints_ok I obs sat"
      and inv': "set pseq' = {j. (proj v, j) \<in> ooov\<alpha>' \<and> alive_tp fr I obs j}"
      and aht: "alive_tp fr I obs (highest_tp sat)"
      and dist': "distinct pseq'"
      and sub:  "ooov\<alpha> \<subseteq> ooov\<alpha>'"
  shows "sat_endpoints_ok I obs
           (fst (update_sat Temporal.Past (pseq_fn_sat Temporal.Past sat pseq')
                   (qual_band I obs (lowest_tp sat)
                      (Ranges.Range (lowest_tp sat) (seq (pseq_fn_sat Temporal.Past sat pseq'))))
                   (qual_band I obs (highest_tp sat)
                      (Ranges.Range (lowest_tp sat) (seq (pseq_fn_sat Temporal.Past sat pseq'))))))"
proof -
  let ?lt = "lowest_tp sat" let ?ht = "highest_tp sat"
  from eok obtain a1 b1 a2 b2 where
       apl: "qual_band I obs ?lt (Ranges.Range ?lt (seq sat)) = Ranges.Range a1 b1"
   and aph: "qual_band I obs ?ht (Ranges.Range ?lt (seq sat)) = Ranges.Range a2 b2"
   and lo_eq: "lowest_out sat = max a1 ?lt"
   and ho_eq: "highest_out sat = min b2 (seq sat)"
   and a2ho: "a2 \<le> highest_out sat"
    by (auto simp: sat_endpoints_ok_def)
  define R where "R \<equiv> up (get_pseq Temporal.Past ?ht pseq')"
  have a1lo: "a1 \<le> lowest_out sat" using lo_eq by simp
  have preo: "wf_Sat_pre Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sat" using old by (rule wf_Sat'_imp_pre)
  from preo have P:
      "?lt \<le> ?ht" "?lt \<le> lowest_out sat" "lowest_out sat \<le> highest_out sat" "highest_out sat \<le> seq sat"
      "\<forall>k\<in>{?ht + 1 .. seq sat}. (proj v, k) \<in> ooov\<alpha>"
    by (auto simp: wf_Sat_pre_Past_unfold)
  have seqR: "seq sat \<le> R"
  proof -
    have "\<forall>k. ?ht < k \<and> k \<le> seq sat \<longrightarrow> (proj v, k) \<in> ooov\<alpha>'" using P(5) sub by auto
    thus ?thesis unfolding R_def by (rule get_pseq_run_complete_alive[where proj=proj and v=v, OF inv' dist' _ aht wfobs])
  qed
  have Smax: "max (seq sat) R = R" by (rule max.absorb2[OF seqR])
  have s'eq: "pseq_fn_sat Temporal.Past sat pseq' = Sat ?lt ?ht R (lowest_out sat) (highest_out sat)"
    by (simp add: pseq_fn_sat_def Let_def R_def[symmetric] Smax)
  let ?prevB = "qual_band I obs ?lt (Ranges.Range ?lt R)"
  let ?currB = "qual_band I obs ?ht (Ranges.Range ?lt R)"
  from qual_band_extend_up[OF apl seqR] obtain b1' where
    apl': "?prevB = Ranges.Range a1 b1'" by blast
  from qual_band_extend_up[OF aph seqR] obtain b2' where
    aph': "?currB = Ranges.Range a2 b2'" and b2b2': "b2 \<le> b2'" by blast
  have hob2': "highest_out sat \<le> b2'" using ho_eq b2b2' by simp
  have b2'mem: "in_range b2' ?currB" using aph' qual_band_le[OF aph'] by (simp add: in_range_def)
  have b2'R: "b2' \<le> R"
    using qual_band_in_range[OF wfobs] b2'mem by (auto simp: in_range_def)
  have res_eq: "fst (update_sat Temporal.Past (pseq_fn_sat Temporal.Past sat pseq') ?prevB ?currB)
                = Sat ?lt ?ht R (lowest_out sat) b2'"
  proof -
    have e1: "max (min a1 (lowest_out sat)) ?lt = lowest_out sat"
      using a1lo lo_eq by simp
    have e2: "min (max b2' (highest_out sat)) R = b2'"
      using hob2' b2'R by simp
    show ?thesis by (simp add: update_sat_def Let_def s'eq apl' aph' e1 e2)
  qed
  have a2le: "a2 \<le> b2'" using a2ho hob2' by simp
  have minb2': "min b2' R = b2'" using b2'R by simp
  show ?thesis
    using res_eq s'eq apl' aph' lo_eq a2le minb2'
    unfolding sat_endpoints_ok_def
    by auto
qed

lemma update_sat_alpha_step_eok_alive:
  assumes wfobs: "wf_obs_seq obs"
      and old:  "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sat"
      and eok:  "sat_endpoints_ok I obs sat"
      and inv': "set pseq' = {j. (proj v, j) \<in> ooov\<alpha>' \<and> alive_tp fr I obs j}"
      and aht: "alive_tp fr I obs (highest_tp sat)"
      and dist': "distinct pseq'"
      and sub:  "ooov\<alpha> \<subseteq> ooov\<alpha>'"
  shows "sat_endpoints_ok I obs
           (let s' = pseq_fn_sat Temporal.Past sat pseq';
                prev = qual_band I obs (lowest_tp s') (Ranges.Range (lowest_tp s') (seq s'));
                curr = qual_band I obs (highest_tp s') (Ranges.Range (lowest_tp s') (seq s'))
            in if new_output s' prev \<or> new_output s' curr
               then fst (update_sat Temporal.Past s' prev curr) else s')"
proof -
  let ?lt = "lowest_tp sat" and ?ht = "highest_tp sat"
  let ?s' = "pseq_fn_sat Temporal.Past sat pseq'"
  note keyeok = update_sat_alpha_eok_alive[OF wfobs old eok inv' aht dist' sub]
  from eok obtain a1 b1 a2 b2 where
       apl: "qual_band I obs ?lt (Ranges.Range ?lt (seq sat)) = Ranges.Range a1 b1"
   and aph: "qual_band I obs ?ht (Ranges.Range ?lt (seq sat)) = Ranges.Range a2 b2"
   and lo_eq: "lowest_out sat = max a1 ?lt"
   and ho_eq: "highest_out sat = min b2 (seq sat)"
   and a2ho: "a2 \<le> highest_out sat"
    by (auto simp: sat_endpoints_ok_def)
  define R where "R \<equiv> up (get_pseq Temporal.Past ?ht pseq')"
  have a1lo: "a1 \<le> lowest_out sat" using lo_eq by simp
  have preo: "wf_Sat_pre Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v sat" using old by (rule wf_Sat'_imp_pre)
  from preo have P:
      "?lt \<le> ?ht" "?lt \<le> lowest_out sat" "lowest_out sat \<le> highest_out sat" "highest_out sat \<le> seq sat"
      "\<forall>k\<in>{?ht + 1 .. seq sat}. (proj v, k) \<in> ooov\<alpha>"
    by (auto simp: wf_Sat_pre_Past_unfold)
  have seqR: "seq sat \<le> R"
  proof -
    have "\<forall>k. ?ht < k \<and> k \<le> seq sat \<longrightarrow> (proj v, k) \<in> ooov\<alpha>'" using P(5) sub by auto
    thus ?thesis unfolding R_def by (rule get_pseq_run_complete_alive[where proj=proj and v=v, OF inv' dist' _ aht wfobs])
  qed
  have Smax: "max (seq sat) R = R" by (rule max.absorb2[OF seqR])
  have s'eq: "?s' = Sat ?lt ?ht R (lowest_out sat) (highest_out sat)"
    by (simp add: pseq_fn_sat_def Let_def R_def[symmetric] Smax)
  let ?prevB = "qual_band I obs ?lt (Ranges.Range ?lt R)"
  let ?currB = "qual_band I obs ?ht (Ranges.Range ?lt R)"
  from qual_band_extend_up[OF apl seqR] obtain b1' where
    apl': "?prevB = Ranges.Range a1 b1'" by blast
  from qual_band_extend_up[OF aph seqR] obtain b2' where
    aph': "?currB = Ranges.Range a2 b2'" and b2b2': "b2 \<le> b2'" by blast
  have hob2': "highest_out sat \<le> b2'" using ho_eq b2b2' by simp
  have b2'mem: "in_range b2' ?currB" using aph' qual_band_le[OF aph'] by (simp add: in_range_def)
  have b2'R: "b2' \<le> R"
    using qual_band_in_range[OF wfobs] b2'mem by (auto simp: in_range_def)
  have lets: "(let s' = ?s';
                prev = qual_band I obs (lowest_tp s') (Ranges.Range (lowest_tp s') (seq s'));
                curr = qual_band I obs (highest_tp s') (Ranges.Range (lowest_tp s') (seq s'))
            in if new_output s' prev \<or> new_output s' curr
               then fst (update_sat Temporal.Past s' prev curr) else s')
          = (if new_output ?s' ?prevB \<or> new_output ?s' ?currB
             then fst (update_sat Temporal.Past ?s' ?prevB ?currB) else ?s')"
    by (simp add: Let_def s'eq)
  show ?thesis
  proof (cases "new_output ?s' ?prevB \<or> new_output ?s' ?currB")
    case True
    show ?thesis unfolding lets using True keyeok by (simp add: s'eq)
  next
    case False
    hence ncurr: "\<not> new_output ?s' ?currB" by simp
    have a2mem: "in_range a2 ?currB" using aph' qual_band_le[OF aph'] by (simp add: in_range_def)
    have a2lt: "?lt \<le> a2" using qual_band_in_range[OF wfobs] a2mem by (auto simp: in_range_def)
    have ovc: "overlapping (Ranges.Range a2 b2') (Ranges.Range ?lt R) = Ranges.Range a2 b2'"
      using a2lt b2'R qual_band_le[OF aph']
      by (simp add: overlapping_def Let_def Min_atLeastAtMost_nat Max_atLeastAtMost_nat)
    have nb: "b2' \<le> highest_out sat"
      using ncurr by (simp add: new_output_def s'eq aph' ovc)
    have hoeq': "highest_out sat = b2'" using nb hob2' by simp
    have minb2': "min b2' R = b2'" using b2'R by simp
    have "sat_endpoints_ok I obs ?s'"
      unfolding sat_endpoints_ok_def s'eq Sat.sel
      using apl' aph' lo_eq hoeq' minb2' a2ho by auto
    thus ?thesis unfolding lets using False by simp
  qed
qed

text \<open>The set of Sats produced by @{const split_on_opt_time_active} (kept @{term old} \<union> updated
  @{term new}) is exactly the per-element transform applied to every input Sat, plus the initial
  accumulators.  Order-/accumulator-independent, no @{const wf_Sat} needed.\<close>
lemma split_active_set:
  "set (fst (split_on_opt_time_active Temporal.Past xs old new acc obs I))
     \<union> set (fst (snd (split_on_opt_time_active Temporal.Past xs old new acc obs I)))
   = (\<lambda>e. if new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
              \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
          then fst (update_sat Temporal.Past e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                                              (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))
          else e) ` set xs \<union> set old \<union> set new"
proof (induction xs arbitrary: old new acc)
  case Nil thus ?case by simp
next
  case (Cons e es)
  show ?case
  proof (cases "new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                  \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))")
    case True
    have sp: "split_on_opt_time_active Temporal.Past (e#es) old new acc obs I
          = split_on_opt_time_active Temporal.Past es old
              (fst (update_sat Temporal.Past e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                                              (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))) # new)
              (remdups (snd (update_sat Temporal.Past e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                                              (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))) @ acc)) obs I"
      using True by (simp add: Let_def case_prod_beta)
    show ?thesis unfolding sp using Cons.IH True by auto
  next
    case False
    have sp: "split_on_opt_time_active Temporal.Past (e#es) old new acc obs I
          = split_on_opt_time_active Temporal.Past es (old @ [e]) new acc obs I"
      using False by (simp add: Let_def)
    show ?thesis unfolding sp using Cons.IH[of "old @ [e]" new acc] False by auto
  qed
qed

text \<open>After the split-order fix (kept accumulated by @{term "old @ [e]"}), the KEPT-active list is
  exactly @{term old} followed by the in-order filter of the non-firing input Sats.  Hence with
  @{term "old = []"} it is a sublist of the input, so it INHERITS sortedness and non-overlap.\<close>
lemma split_active_filter:
  "fst (split_on_opt_time_active Temporal.Past xs old new acc obs I)
     = old @ filter (\<lambda>e. \<not> (new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                            \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))) xs"
proof (induction xs arbitrary: old new acc)
  case Nil thus ?case by simp
next
  case (Cons e es)
  show ?case
  proof (cases "new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                  \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))")
    case True
    have sp: "split_on_opt_time_active Temporal.Past (e#es) old new acc obs I
          = split_on_opt_time_active Temporal.Past es old
              (fst (update_sat Temporal.Past e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                                              (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))) # new)
              (remdups (snd (update_sat Temporal.Past e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                                              (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))) @ acc)) obs I"
      using True by (simp add: Let_def case_prod_beta)
    show ?thesis unfolding sp using Cons.IH True by simp
  next
    case False
    have sp: "split_on_opt_time_active Temporal.Past (e#es) old new acc obs I
          = split_on_opt_time_active Temporal.Past es (old @ [e]) new acc obs I"
      using False by (simp add: Let_def)
    show ?thesis unfolding sp using Cons.IH[of "old @ [e]" new acc] False by simp
  qed
qed

lemma split_active_kept_sublist:
  "fst (split_on_opt_time_active Temporal.Past xs [] new acc obs I)
     = filter (\<lambda>e. \<not> (new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                      \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))) xs"
  by (simp add: split_active_filter)

text \<open>@{const pseq_fn_sat} only rewrites the @{const seq} (reach) field; it preserves all four
  GEOMETRIC fields (tp-region endpoints and output hull), so mapping it over the active list keeps
  C2 region-sortedness and the output hull verbatim.  @{const pseq_fn_seq} keeps @{const beta_tp}.\<close>
lemma pseq_fn_sat_geom:
  "lowest_tp  (pseq_fn_sat mode s p) = lowest_tp s"
  "highest_tp (pseq_fn_sat mode s p) = highest_tp s"
  "lowest_out (pseq_fn_sat mode s p) = lowest_out s"
  "highest_out(pseq_fn_sat mode s p) = highest_out s"
  by (simp_all add: pseq_fn_sat_def Let_def)

lemma pseq_fn_seq_beta_tp:
  "beta_tp (pseq_fn_seq mode s p) = beta_tp s"
  by (simp add: pseq_fn_seq_def Let_def)

lemma sorted_map_pseq_fn_sat:
  "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) xs \<Longrightarrow>
   sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (map (\<lambda>s. pseq_fn_sat mode s p) xs)"
  by (induction xs) (auto simp: pseq_fn_sat_geom)

text \<open>C4 for the kept-active base: the split's kept output on the pseq_fn_sat-mapped active list is a
  filter of that mapped list (split_active_kept_sublist).  The strict output gap of the original active
  list (out_gap_sorted) is preserved by the output-fixing map and by filter, and (with the kept Sats wf
  over the grown alpha-set) re-yields non-overlap via out_gap_imp_no_overlap.\<close>
lemma no_overlap_kept_active:
  assumes wfa:    "\<forall>x\<in>set acts. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x"
      and srt:    "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) acts"
      and nov:    "\<not> overlap acts Temporal.Past"
      and wfobs:  "wf_obs_seq obs"
      and keptwf: "\<forall>x\<in>set (fst (split_on_opt_time_active Temporal.Past
                       (map (\<lambda>s. pseq_fn_sat Temporal.Past s p) acts) [] [] [] obs I)).
                   wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v x"
  shows "\<not> overlap (fst (split_on_opt_time_active Temporal.Past
                     (map (\<lambda>s. pseq_fn_sat Temporal.Past s p) acts) [] [] [] obs I)) Temporal.Past"
proof -
  let ?Q = "\<lambda>e. \<not> (new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                   \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))"
  have keq: "fst (split_on_opt_time_active Temporal.Past
               (map (\<lambda>s. pseq_fn_sat Temporal.Past s p) acts) [] [] [] obs I)
           = filter ?Q (map (\<lambda>s. pseq_fn_sat Temporal.Past s p) acts)"
    by (rule split_active_kept_sublist)
  have ga: "sorted_wrt (\<lambda>a b. highest_out a + 1 < lowest_out b) acts"
    by (rule out_gap_sorted[OF wfa srt nov wfobs])
  have gm: "sorted_wrt (\<lambda>a b. highest_out a + 1 < lowest_out b) (map (\<lambda>s. pseq_fn_sat Temporal.Past s p) acts)"
    using ga by (simp add: sorted_wrt_map pseq_fn_sat_geom)
  have gf: "sorted_wrt (\<lambda>a b. highest_out a + 1 < lowest_out b)
              (filter ?Q (map (\<lambda>s. pseq_fn_sat Temporal.Past s p) acts))"
    by (rule sorted_wrt_filter_keep[OF gm])
  show ?thesis unfolding keq
    by (rule out_gap_imp_no_overlap[OF keptwf[unfolded keq] gf])
qed

lemma wf_Sat'_alive_in_range:
  \<comment> \<open>wf_Sat' covers every ALIVE reachable+qualifying anchor (the relativised reachable\<subseteq>range direction).\<close>
  "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s \<Longrightarrow> (v, q, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<Longrightarrow>
   lowest_tp s \<le> j \<Longrightarrow> j \<le> highest_tp s \<Longrightarrow> tp_qualifies I obs j q \<Longrightarrow> alive_tp fr I obs j \<Longrightarrow>
   q \<in> {lowest_out s..highest_out s}"
  by (auto simp: wf_Sat'_def)

lemma wf_Sat_region_output_order':
  \<comment> \<open>wf_Sat' (alive) version of wf_Sat_region_output_order (Temporal.2681): region-ordered non-connected sats
     have ordered outputs.  Witnesses jA/jB from range\<subseteq>reachable; the contradiction step uses the alive in-range
     direction at highest_tp A, which is alive (ahA, from A's alive_act).\<close>
  assumes wfA: "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v A"
      and wfB: "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v B"
      and wfobs: "wf_obs_seq obs"
      and reg:  "highest_tp A < lowest_tp B"
      and nc:   "\<not> is_connected Temporal.Past A B"
      and ahA:  "alive_tp fr I obs (highest_tp A)"
  shows "highest_out A < lowest_out B"
proof (rule ccontr)
  assume notlt: "\<not> highest_out A < lowest_out B"
  have prA: "lowest_tp A \<le> lowest_out A" "highest_out A \<le> seq A" "lowest_tp A \<le> seq A" "lowest_out A \<le> highest_out A"
    using wfA by (auto simp: wf_Sat'_def wf_Sat_pre_def)
  have prB: "lowest_tp B \<le> lowest_out B" "highest_out B \<le> seq B" "lowest_tp B \<le> seq B" "lowest_out B \<le> highest_out B"
    using wfB by (auto simp: wf_Sat'_def wf_Sat_pre_def)
  from nc is_connected_eq_output_overlap_pre[OF prA(1) prA(2) prA(3) prA(4) prB(1) prB(2) prB(3) prB(4)]
  have "\<not> (lowest_out A \<le> highest_out B \<and> lowest_out B \<le> highest_out A + 1)" by simp
  with notlt have loAgt: "highest_out B < lowest_out A" by simp
  have Abeta: "(v, highest_tp A) \<in> ooov\<beta>" and Aae: "\<forall>k\<in>{highest_tp A+1..seq A}. (proj v,k)\<in>ooov\<alpha>"
    and AlhA: "lowest_out A \<le> highest_out A" and AhseqA: "highest_out A \<le> seq A" and Altht: "lowest_tp A \<le> highest_tp A"
    using wfA by (auto simp: wf_Sat'_def wf_Sat_pre_def)
  have Blh: "lowest_out B \<le> highest_out B" and Bltlo: "lowest_tp B \<le> lowest_out B"
    using wfB by (auto simp: wf_Sat'_def wf_Sat_pre_def)
  have hoBin: "highest_out B \<in> {lowest_out B..highest_out B}" using Blh by simp
  from wf_Sat'_range_reachable[OF wfB hoBin] obtain jB where
    jB: "(v, highest_out B, jB) \<in> SEQ proj ooov\<alpha> ooov\<beta>" "lowest_tp B \<le> jB" "jB \<le> highest_tp B"
        "tp_qualifies I obs jB (highest_out B)" by auto
  have loAin: "lowest_out A \<in> {lowest_out A..highest_out A}" using AlhA by simp
  from wf_Sat'_range_reachable[OF wfA loAin] obtain jA where
    jA: "(v, lowest_out A, jA) \<in> SEQ proj ooov\<alpha> ooov\<beta>" "lowest_tp A \<le> jA" "jA \<le> highest_tp A"
        "tp_qualifies I obs jA (lowest_out A)" by auto
  note mwf = approximate_ts_mono_wf[OF wfobs]
  have jAjB: "jA \<le> jB" using jA(3) reg jB(2) by simp
  have tqjA: "tp_qualifies I obs jA (highest_out B)"
  proof -
    have low: "left I = 0 \<or> snd (approximate_ts jA obs) + enat (left I) \<le> enat (fst (approximate_ts (highest_out B) obs))"
    proof (cases "left I = 0")
      case True thus ?thesis by simp
    next
      case False
      have "snd (approximate_ts jB obs) + enat (left I) \<le> enat (fst (approximate_ts (highest_out B) obs))"
        using jB(4) False unfolding tp_qualifies_def by auto
      moreover have "snd (approximate_ts jA obs) \<le> snd (approximate_ts jB obs)"
        using mwf[of jA jB] jAjB by auto
      ultimately show ?thesis by (meson add_right_mono order_trans)
    qed
    have up: "snd (approximate_ts (highest_out B) obs) \<le> enat (fst (approximate_ts jA obs)) + right I"
    proof -
      have "snd (approximate_ts (highest_out B) obs) \<le> snd (approximate_ts (lowest_out A) obs)"
        using mwf[of "highest_out B" "lowest_out A"] loAgt by auto
      moreover have "snd (approximate_ts (lowest_out A) obs) \<le> enat (fst (approximate_ts jA obs)) + right I"
        using jA(4) unfolding tp_qualifies_def by auto
      ultimately show ?thesis by (meson order_trans)
    qed
    show ?thesis unfolding tp_qualifies_def using low up by simp
  qed
  have htjB: "highest_tp A \<le> jB" using reg jB(2) by simp
  have htA_q: "tp_qualifies I obs (highest_tp A) (highest_out B)"
    using approximation_subsume[OF wfobs jA(3) htjB tqjA jB(4)] .
  have htA_lt: "highest_tp A < highest_out B" using reg Bltlo Blh by linarith
  have hoB_seq: "highest_out B \<le> seq A" using loAgt AlhA AhseqA by linarith
  have areach: "\<forall>k\<in>{highest_tp A+1..<highest_out B+1}. (proj v,k)\<in>ooov\<alpha>" using Aae hoB_seq by auto
  have seqAB: "(v, highest_out B, highest_tp A) \<in> SEQ proj ooov\<alpha> ooov\<beta>"
    using htA_lt Abeta areach by (auto simp: SEQ_def)
  have "highest_out B \<in> {lowest_out A..highest_out A}"
    using wf_Sat'_alive_in_range[OF wfA seqAB Altht order.refl htA_q ahA] .
  thus False using loAgt by simp
qed

lemma active_output_gap':
  \<comment> \<open>wf_Sat' (alive) version of active_output_gap (Temporal.3148): STRICT output gap.\<close>
  assumes "\<forall>x\<in>set xs. wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x"
      and "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) xs"
      and "\<not> overlap xs Temporal.Past"
      and "wf_obs_seq obs"
      and "\<forall>x\<in>set xs. alive_tp fr I obs (highest_tp x)"
  shows "sorted_wrt (\<lambda>x y. Suc (highest_out x) < lowest_out y) xs"
  using assms
proof (induct xs rule: induct_list012)
  case 1 thus ?case by simp
next
  case (2 x) thus ?case by simp
next
  case (3 x y rest)
  have wfx: "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x" using "3.prems"(1) by simp
  have wfy: "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v y" using "3.prems"(1) by simp
  have reg: "highest_tp x < lowest_tp y" using "3.prems"(2) by simp
  have nc: "\<not> is_connected Temporal.Past x y" using "3.prems"(3) by simp
  have ahx: "alive_tp fr I obs (highest_tp x)" using "3.prems"(5) by simp
  have hoxloy: "highest_out x < lowest_out y"
    by (rule wf_Sat_region_output_order'[OF wfx wfy "3.prems"(4) reg nc ahx])
  have wfxlo: "lowest_out x \<le> highest_out x" using wfx by (auto simp: wf_Sat'_def wf_Sat_pre_def)
  have wfylo: "lowest_out y \<le> highest_out y" using wfy by (auto simp: wf_Sat'_def wf_Sat_pre_def)
  have prx: "lowest_tp x \<le> lowest_out x" "highest_out x \<le> seq x" "lowest_tp x \<le> seq x" "lowest_out x \<le> highest_out x"
    using wfx by (auto simp: wf_Sat'_def wf_Sat_pre_def)
  have pry: "lowest_tp y \<le> lowest_out y" "highest_out y \<le> seq y" "lowest_tp y \<le> seq y" "lowest_out y \<le> highest_out y"
    using wfy by (auto simp: wf_Sat'_def wf_Sat_pre_def)
  have e: "is_connected Temporal.Past x y = (lowest_out x \<le> highest_out y \<and> lowest_out y \<le> highest_out x + 1)"
    by (rule is_connected_eq_output_overlap_pre[OF prx(1) prx(2) prx(3) prx(4) pry(1) pry(2) pry(3) pry(4)])
  have gap2: "Suc (highest_out x) < lowest_out y"
  proof -
    from nc e have nco: "\<not> (lowest_out x \<le> highest_out y \<and> lowest_out y \<le> highest_out x + 1)" by simp
    have loxhoy: "lowest_out x \<le> highest_out y" using wfxlo hoxloy wfylo by linarith
    from nco loxhoy have "\<not> (lowest_out y \<le> highest_out x + 1)" by blast
    thus ?thesis by simp
  qed
  have ih: "sorted_wrt (\<lambda>x y. Suc (highest_out x) < lowest_out y) (y # rest)"
  proof (rule "3.hyps")
    show "\<forall>x\<in>set (y#rest). wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x" using "3.prems"(1) by simp
    show "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (y#rest)" using "3.prems"(2) by simp
    show "\<not> overlap (y#rest) Temporal.Past" using "3.prems"(3) by simp
    show "wf_obs_seq obs" using "3.prems"(4) .
    show "\<forall>x\<in>set (y#rest). alive_tp fr I obs (highest_tp x)" using "3.prems"(5) by simp
  qed
  have "\<forall>w\<in>set (y#rest). Suc (highest_out x) < lowest_out w"
  proof
    fix w assume "w \<in> set (y#rest)"
    then consider "w = y" | "w \<in> set rest" by auto
    thus "Suc (highest_out x) < lowest_out w"
    proof cases
      case 1 thus ?thesis using gap2 by simp
    next
      case 2
      have "Suc (highest_out y) < lowest_out w" using ih 2 by auto
      thus ?thesis using gap2 wfylo by linarith
    qed
  qed
  with ih show ?case by simp
qed

text \<open>C2 for the kept-active base: region-sortedness survives the output-preserving pseq_fn map and the filter.\<close>
lemma output_gap_from_ordered':
  \<comment> \<open>STRICT output gap from the output-ORDERING conjunct (highest_out < lowest_out, carried in wf_Sats') + \<not>overlap +
     wf_Sat' pre — NO aht/wf_obs_seq needed (the ordering replaces wf_Sat_region_output_order'/salive).  Lets the TS
     derive the kept non-overlap from the carried ordering without aliveness over the live obs.\<close>
  assumes "\<forall>x\<in>set xs. wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x"
      and "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) xs"
      and "\<not> overlap xs Temporal.Past"
      and "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) xs"
  shows "sorted_wrt (\<lambda>x y. Suc (highest_out x) < lowest_out y) xs"
  using assms
proof (induct xs rule: induct_list012)
  case 1 thus ?case by simp
next
  case (2 x) thus ?case by simp
next
  case (3 x y rest)
  have wfx: "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x" using "3.prems"(1) by simp
  have wfy: "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v y" using "3.prems"(1) by simp
  have nc: "\<not> is_connected Temporal.Past x y" using "3.prems"(3) by simp
  have hoxloy: "highest_out x < lowest_out y" using "3.prems"(4) by simp
  have wfxlo: "lowest_out x \<le> highest_out x" using wfx by (auto simp: wf_Sat'_def wf_Sat_pre_def)
  have wfylo: "lowest_out y \<le> highest_out y" using wfy by (auto simp: wf_Sat'_def wf_Sat_pre_def)
  have prx: "lowest_tp x \<le> lowest_out x" "highest_out x \<le> seq x" "lowest_tp x \<le> seq x" "lowest_out x \<le> highest_out x"
    using wfx by (auto simp: wf_Sat'_def wf_Sat_pre_def)
  have pry: "lowest_tp y \<le> lowest_out y" "highest_out y \<le> seq y" "lowest_tp y \<le> seq y" "lowest_out y \<le> highest_out y"
    using wfy by (auto simp: wf_Sat'_def wf_Sat_pre_def)
  have e: "is_connected Temporal.Past x y = (lowest_out x \<le> highest_out y \<and> lowest_out y \<le> highest_out x + 1)"
    by (rule is_connected_eq_output_overlap_pre[OF prx(1) prx(2) prx(3) prx(4) pry(1) pry(2) pry(3) pry(4)])
  have gap2: "Suc (highest_out x) < lowest_out y"
  proof -
    from nc e have nco: "\<not> (lowest_out x \<le> highest_out y \<and> lowest_out y \<le> highest_out x + 1)" by simp
    have loxhoy: "lowest_out x \<le> highest_out y" using wfxlo hoxloy wfylo by linarith
    from nco loxhoy have "\<not> (lowest_out y \<le> highest_out x + 1)" by blast
    thus ?thesis by simp
  qed
  have ih: "sorted_wrt (\<lambda>x y. Suc (highest_out x) < lowest_out y) (y # rest)"
  proof (rule "3.hyps")
    show "\<forall>x\<in>set (y#rest). wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x" using "3.prems"(1) by simp
    show "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (y#rest)" using "3.prems"(2) by simp
    show "\<not> overlap (y#rest) Temporal.Past" using "3.prems"(3) by simp
    show "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) (y#rest)" using "3.prems"(4) by simp
  qed
  have "\<forall>w\<in>set (y#rest). Suc (highest_out x) < lowest_out w"
  proof
    fix w assume "w \<in> set (y#rest)"
    then consider "w = y" | "w \<in> set rest" by auto
    thus "Suc (highest_out x) < lowest_out w"
    proof cases
      case 1 thus ?thesis using gap2 by simp
    next
      case 2
      have "Suc (highest_out y) < lowest_out w" using ih 2 by auto
      thus ?thesis using gap2 wfylo by linarith
    qed
  qed
  with ih show ?case by simp
qed

lemma no_overlap_kept_active':
  \<comment> \<open>wf_Sat' (alive) version of no_overlap_kept_active: kept-active non-overlap via active_output_gap' (needs salive).\<close>
  assumes wfa:    "\<forall>x\<in>set acts. wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x"
      and srt:    "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) acts"
      and nov:    "\<not> overlap acts Temporal.Past"
      and wfobs:  "wf_obs_seq obs"
      and salive: "\<forall>x\<in>set acts. alive_tp fr I obs (highest_tp x)"
      and keptwf: "\<forall>x\<in>set (fst (split_on_opt_time_active Temporal.Past
                       (map (\<lambda>s. pseq_fn_sat Temporal.Past s p) acts) [] [] [] obs I)).
                   wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v x"
  shows "\<not> overlap (fst (split_on_opt_time_active Temporal.Past
                     (map (\<lambda>s. pseq_fn_sat Temporal.Past s p) acts) [] [] [] obs I)) Temporal.Past"
proof -
  let ?Q = "\<lambda>e. \<not> (new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                   \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))"
  have keq: "fst (split_on_opt_time_active Temporal.Past
               (map (\<lambda>s. pseq_fn_sat Temporal.Past s p) acts) [] [] [] obs I)
           = filter ?Q (map (\<lambda>s. pseq_fn_sat Temporal.Past s p) acts)"
    by (rule split_active_kept_sublist)
  have ga: "sorted_wrt (\<lambda>a b. highest_out a + 1 < lowest_out b) acts"
    using active_output_gap'[OF wfa srt nov wfobs salive] by simp
  have gm: "sorted_wrt (\<lambda>a b. highest_out a + 1 < lowest_out b) (map (\<lambda>s. pseq_fn_sat Temporal.Past s p) acts)"
    using ga by (simp add: sorted_wrt_map pseq_fn_sat_geom)
  have gf: "sorted_wrt (\<lambda>a b. highest_out a + 1 < lowest_out b)
              (filter ?Q (map (\<lambda>s. pseq_fn_sat Temporal.Past s p) acts))"
    by (rule sorted_wrt_filter_keep[OF gm])
  show ?thesis unfolding keq
    by (rule out_gap_imp_no_overlap[OF keptwf[unfolded keq] gf])
qed

lemma sorted_kept_active:
  assumes "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) acts"
  shows "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y)
           (fst (split_on_opt_time_active Temporal.Past (map (\<lambda>s. pseq_fn_sat Temporal.Past s p) acts) [] [] [] obs I))"
proof -
  have "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (map (\<lambda>s. pseq_fn_sat Temporal.Past s p) acts)"
    by (rule sorted_map_pseq_fn_sat[OF assms])
  hence "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y)
           (filter (\<lambda>e. \<not> (new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                           \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))))
            (map (\<lambda>s. pseq_fn_sat Temporal.Past s p) acts))"
    by (rule sorted_wrt_filter_keep)
  thus ?thesis unfolding split_active_kept_sublist .
qed

text \<open>\<alpha>-path active fold: every produced Sat (kept or updated) is @{const wf_Sat} over the grown
  \<alpha>-set, given each ORIGINAL active Sat is @{const wf_Sat} (over the old \<alpha>-set) + @{const sat_endpoints_ok},
  and the accumulators start well-formed.  Per-element via @{thm update_sat_alpha_step_wf}.\<close>

lemma split_active_alpha_eok_alive:
  assumes wfobs: "wf_obs_seq obs"
      and inv': "set pseq' = {j. (proj v, j) \<in> ooov\<alpha>' \<and> alive_tp fr I obs j}"
      and dist': "distinct pseq'"
      and sub: "ooov\<alpha> \<subseteq> ooov\<alpha>'"
      and salive: "\<forall>s\<in>set sats0. alive_tp fr I obs (highest_tp s)"
      and sats0wf: "\<forall>s\<in>set sats0. wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s \<and> sat_endpoints_ok I obs s"
      and kept_eok: "\<forall>s\<in>set kept. sat_endpoints_ok I obs s"
      and upd_eok:  "\<forall>s\<in>set upd.  sat_endpoints_ok I obs s"
  shows "\<forall>s \<in> set (fst (split_on_opt_time_active Temporal.Past
                          (map (\<lambda>s. pseq_fn_sat Temporal.Past s pseq') sats0) kept upd acc obs I))
              \<union> set (fst (snd (split_on_opt_time_active Temporal.Past
                          (map (\<lambda>s. pseq_fn_sat Temporal.Past s pseq') sats0) kept upd acc obs I))).
         sat_endpoints_ok I obs s"
proof
  fix s
  assume "s \<in> set (fst (split_on_opt_time_active Temporal.Past
                          (map (\<lambda>s. pseq_fn_sat Temporal.Past s pseq') sats0) kept upd acc obs I))
              \<union> set (fst (snd (split_on_opt_time_active Temporal.Past
                          (map (\<lambda>s. pseq_fn_sat Temporal.Past s pseq') sats0) kept upd acc obs I)))"
  hence "s \<in> (\<lambda>e. if new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                      \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                  then fst (update_sat Temporal.Past e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                                                      (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))
                  else e) ` set (map (\<lambda>s. pseq_fn_sat Temporal.Past s pseq') sats0) \<union> set kept \<union> set upd"
    using split_active_set by blast
  thus "sat_endpoints_ok I obs s"
  proof (elim UnE)
    assume "s \<in> (\<lambda>e. if new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                         \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                     then fst (update_sat Temporal.Past e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                                                         (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))
                     else e) ` set (map (\<lambda>s. pseq_fn_sat Temporal.Past s pseq') sats0)"
    then obtain s0 where s0in: "s0 \<in> set sats0"
      and seq: "s = (\<lambda>e. if new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                             \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                         then fst (update_sat Temporal.Past e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                                                             (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))
                         else e) (pseq_fn_sat Temporal.Past s0 pseq')"
      by auto
    have sw: "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s0"
     and se: "sat_endpoints_ok I obs s0" using sats0wf s0in by auto
    have s_eq: "s = (let s' = pseq_fn_sat Temporal.Past s0 pseq';
                         prev = qual_band I obs (lowest_tp s') (Ranges.Range (lowest_tp s') (seq s'));
                         curr = qual_band I obs (highest_tp s') (Ranges.Range (lowest_tp s') (seq s'))
                     in if new_output s' prev \<or> new_output s' curr
                        then fst (update_sat Temporal.Past s' prev curr) else s')"
      using seq by (simp add: Let_def)
    have aht0: "alive_tp fr I obs (highest_tp s0)" using salive s0in by blast
    show "sat_endpoints_ok I obs s"
      unfolding s_eq by (rule update_sat_alpha_step_eok_alive[OF wfobs sw se inv' aht0 dist' sub])
  next
    assume "s \<in> set kept" thus ?thesis using kept_eok by blast
  next
    assume "s \<in> set upd" thus ?thesis using upd_eok by blast
  qed
qed

text \<open>@{const collect_seq} over a contiguous block starting at @{term \<open>Suc tp\<close>} collects all of it.\<close>
lemma collect_seq_upt:
  "collect_seq Temporal.Past tp [Suc tp ..< Suc tp + n] (\<lambda>i x. i + 1 = x) acc
   = acc @ [Suc tp ..< Suc tp + n]"
proof (induction n arbitrary: tp acc)
  case 0 thus ?case by simp
next
  case (Suc n)
  have hd: "[Suc tp ..< Suc tp + Suc n] = Suc tp # [Suc (Suc tp) ..< Suc (Suc tp) + n]"
    by (simp add: upt_conv_Cons)
  have "collect_seq Temporal.Past tp [Suc tp ..< Suc tp + Suc n] (\<lambda>i x. i + 1 = x) acc
        = collect_seq Temporal.Past (Suc tp) [Suc (Suc tp) ..< Suc (Suc tp) + n] (\<lambda>i x. i + 1 = x) (acc @ [Suc tp])"
    unfolding hd by simp
  also have "... = (acc @ [Suc tp]) @ [Suc (Suc tp) ..< Suc (Suc tp) + n]" by (rule Suc.IH)
  also have "... = acc @ [Suc tp ..< Suc tp + Suc n]" unfolding hd by simp
  finally show ?case .
qed

text \<open>Bridge: @{const get_pseq} of a contiguous range is the obvious @{const Range}.  Lets
  @{const compute_sat} on the parked-Seq range be matched to the real \<alpha>-pseq once the
  @{const sequence} field equals the reach.\<close>
lemma get_pseq_upt:
  assumes "tp \<le> S"
  shows "get_pseq Temporal.Past tp [tp ..< Suc S] = Range tp S"
proof -
  have srt: "sort [tp ..< Suc S] = [tp ..< Suc S]" by (rule sorted_sort_id[OF sorted_upt])
  have flt: "filter (\<lambda>i. tp < i) [tp ..< Suc S] = [Suc tp ..< Suc S]"
    using assms by (simp add: upt_conv_Cons del: upt_Suc)
  have rw: "[Suc tp ..< Suc S] = [Suc tp ..< Suc tp + (S - tp)]" using assms by simp
  have len: "length (collect_seq Temporal.Past tp [Suc tp ..< Suc S] (\<lambda>i x. i + 1 = x) []) = S - tp"
    unfolding rw using collect_seq_upt[where tp=tp and n="S - tp" and acc="[]"] by (simp del: upt_Suc)
  show ?thesis using assms len by (simp add: get_pseq_def srt flt del: upt_Suc)
qed

text \<open>\<alpha>-path passive fold: every Sat UNPARKED by @{const split_on_opt_time_passive} (the @{const Inr}
  results of @{const compute_sat}) is @{const wf_Sat} over the grown \<alpha>-set.  Each input parked Seq
  carries the SEQ-REACH invariant @{term \<open>sequence s = up (get_pseq Temporal.Past (beta_tp s) pseq')\<close>}
  (its run reaches the ooov\<alpha>'-reach; established by @{const pseq_fn_seq}) and sits at a genuine \<beta>.
  Bridge @{thm get_pseq_upt} matches @{const compute_sat} on the stored range to the real \<alpha>-pseq,
  then @{thm compute_sat_Inr_wf_Sat_mem} applies.  Kept (@{const Inl}) Seqs carry no per-Seq wf
  obligation (their correctness is the C5 completeness clause, handled at compose time).\<close>

lemma compute_sat_Inr_wf_Sat_alive:
  assumes cs:   "compute_sat Temporal.Past i I obs pseq = (Inr lone, ov)"
      and wfobs: "wf_obs_seq obs"
      and inv:  "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> alive_tp fr I obs k}"
      and dist: "distinct pseq"
      and aht:  "alive_tp fr I obs i"
  shows "wf_Sat Temporal.Past proj I obs ooov\<alpha> (insert (v,i) ooov\<beta>) v lone"
proof -
  let ?S  = "up (get_pseq Temporal.Past i pseq)"
  from compute_sat_Inr_shape[OF cs]
  have lone_eq: "lone = Sat i i ?S (low ov) (up ov)"
   and ov_eq:   "ov = qual_band I obs i (get_pseq Temporal.Past i pseq)"
   and lohi:    "low ov \<le> up ov" by auto
  have iS: "i \<le> ?S" by (rule up_get_pseq_Past_ge)
  have gp: "get_pseq Temporal.Past i pseq = Range i ?S" by (simp add: get_pseq_def)
  have ne: "ov \<noteq> Empty" using cs by (auto simp: compute_sat_def Let_def split: if_splits)
  obtain lo hi where ov_R: "ov = Range lo hi" using ne by (cases ov) auto
  have low_ov: "low ov = lo" and up_ov: "up ov = hi" using ov_R by simp_all
  have memiff: "\<And>q. in_range q ov \<longleftrightarrow> (i \<le> q \<and> q \<le> ?S \<and> tp_qualifies I obs i q)"
    unfolding ov_eq using qual_band_in_range[OF wfobs] 
    apply (auto simp: in_range_def)
      apply (metis Ranges.simps(5) gp)
     apply (metis Ranges.case_eq_if)
    by (metis Ranges.simps(5) gp)
  have lo_mem: "in_range lo ov" and hi_mem: "in_range hi ov"
    using ov_R lohi low_ov up_ov by (simp_all add: in_range_def)
  have ilo: "i \<le> low ov" using memiff[of lo] lo_mem low_ov by simp
  have ihi: "i \<le> up ov" using ilo lohi by simp
  have hiS: "up ov \<le> ?S" using memiff[of hi] hi_mem up_ov by simp
  have alpha: "\<And>k. i < k \<Longrightarrow> k \<le> ?S \<Longrightarrow> (proj v, k) \<in> ooov\<alpha>"
    using inv by (rule get_pseq_run_alpha_alive)
  have complete: "\<And>q. i \<le> q \<Longrightarrow> (\<forall>k\<in>{i+1..q}. (proj v, k) \<in> ooov\<alpha>) \<Longrightarrow> q \<le> ?S"
  proof -
    fix q assume "i \<le> q" and run: "\<forall>k\<in>{i+1..q}. (proj v, k) \<in> ooov\<alpha>"
    have "\<forall>k. i < k \<and> k \<le> q \<longrightarrow> (proj v, k) \<in> ooov\<alpha>" using run by auto
    thus "q \<le> ?S" by (rule get_pseq_run_complete_alive[where proj=proj and v=v, OF inv dist _ aht wfobs])
  qed
  have ext: "\<forall>k\<in>{i+1..?S}. (proj v, k) \<in> ooov\<alpha>" using alpha by auto
  have pre: "wf_Sat_pre Temporal.Past proj I obs ooov\<alpha> (insert (v,i) ooov\<beta>) v lone"
    unfolding lone_eq wf_Sat_pre_Past_unfold Sat.sel
    using iS lohi ilo ihi hiS ext by auto
  have out: "{lowest_out lone .. highest_out lone} =
      {q. \<exists>j. (v,q,j) \<in> SEQ proj ooov\<alpha> (insert (v,i) ooov\<beta>) \<and> lowest_tp lone \<le> j \<and> j \<le> highest_tp lone
              \<and> tp_qualifies I obs j q}"
  proof (rule set_eqI)
    fix q
    have sl: "lowest_out lone = low ov" "highest_out lone = up ov"
             "lowest_tp lone = i" "highest_tp lone = i" by (simp_all add: lone_eq)
    show "(q \<in> {lowest_out lone .. highest_out lone})
        = (q \<in> {q. \<exists>j. (v,q,j) \<in> SEQ proj ooov\<alpha> (insert (v,i) ooov\<beta>) \<and> lowest_tp lone \<le> j \<and> j \<le> highest_tp lone
                       \<and> tp_qualifies I obs j q})"
    proof
      assume "q \<in> {lowest_out lone .. highest_out lone}"
      hence "in_range q ov" using sl low_ov up_ov ov_R by (simp add: in_range_def)
      hence iq: "i \<le> q" and qS: "q \<le> ?S" and tq: "tp_qualifies I obs i q" using memiff by auto
      have "(v,q,i) \<in> SEQ proj ooov\<alpha> (insert (v,i) ooov\<beta>)"
        using iq qS alpha by (auto simp: SEQ_def)
      thus "q \<in> {q. \<exists>j. (v,q,j) \<in> SEQ proj ooov\<alpha> (insert (v,i) ooov\<beta>) \<and> lowest_tp lone \<le> j \<and> j \<le> highest_tp lone
                       \<and> tp_qualifies I obs j q}" using sl tq by auto
    next
      assume "q \<in> {q. \<exists>j. (v,q,j) \<in> SEQ proj ooov\<alpha> (insert (v,i) ooov\<beta>) \<and> lowest_tp lone \<le> j \<and> j \<le> highest_tp lone
                       \<and> tp_qualifies I obs j q}"
      then obtain j where seq: "(v,q,j) \<in> SEQ proj ooov\<alpha> (insert (v,i) ooov\<beta>)"
        and ji: "j = i" and tq: "tp_qualifies I obs i q" using sl by auto
      from seq ji have iq: "i \<le> q" and run: "\<forall>k\<in>{i+1..q}. (proj v, k) \<in> ooov\<alpha>"
        by (auto simp: SEQ_def)
      have qS: "q \<le> ?S" using iq run by (rule complete)
      have "in_range q ov" using memiff iq qS tq by auto
      thus "q \<in> {lowest_out lone .. highest_out lone}" using sl ov_R low_ov up_ov by (simp add: in_range_def)
    qed
  qed
  have rs: "region_subsumes proj I obs ooov\<alpha> v lone"
    unfolding region_subsumes_def lone_eq Sat.sel
  proof (intro allI impI, elim conjE)
    fix tp q
    assume tlo: "i \<le> tp" and thi: "tp \<le> i" and tq: "tp \<le> q"
       and ir: "tp_qualifies I obs tp q"
       and run: "\<forall>k\<in>{tp+1..<q+1}. (proj v, k) \<in> ooov\<alpha>"
    have tpi: "tp = i" using tlo thi by simp
    have iq: "i \<le> q" using tq tpi by simp
    have run': "\<forall>k\<in>{i+1..q}. (proj v, k) \<in> ooov\<alpha>" using run tpi by auto
    have qS: "q \<le> ?S" using iq run' by (rule complete)
    have "in_range q ov" using memiff iq qS ir tpi by auto
    thus "low ov \<le> q \<and> q \<le> up ov" using ov_R low_ov up_ov by (simp add: in_range_def)
  qed
  show ?thesis using pre out rs by (rule wf_Sat_pre_imp_wf)
qed

lemma compute_sat_Inr_wf_Sat_alive_ref:
  assumes cs:   "compute_sat Temporal.Past i I obs' pseq = (Inr lone, ov)"
      and wfobs': "wf_obs_seq obs'"
      and wfref: "wf_obs_seq obs_ref"
      and inv:  "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> alive_tp fr I obs_ref k}"
      and dist: "distinct pseq"
      and aht:  "alive_tp fr I obs_ref i"
  shows "wf_Sat Temporal.Past proj I obs' ooov\<alpha> (insert (v,i) ooov\<beta>) v lone"
proof -
  let ?S  = "up (get_pseq Temporal.Past i pseq)"
  from compute_sat_Inr_shape[OF cs]
  have lone_eq: "lone = Sat i i ?S (low ov) (up ov)"
   and ov_eq:   "ov = qual_band I obs' i (get_pseq Temporal.Past i pseq)"
   and lohi:    "low ov \<le> up ov" by auto
  have iS: "i \<le> ?S" by (rule up_get_pseq_Past_ge)
  have gp: "get_pseq Temporal.Past i pseq = Range i ?S" by (simp add: get_pseq_def)
  have ne: "ov \<noteq> Empty" using cs by (auto simp: compute_sat_def Let_def split: if_splits)
  obtain lo hi where ov_R: "ov = Range lo hi" using ne by (cases ov) auto
  have low_ov: "low ov = lo" and up_ov: "up ov = hi" using ov_R by simp_all
  have memiff: "\<And>q. in_range q ov \<longleftrightarrow> (i \<le> q \<and> q \<le> ?S \<and> tp_qualifies I obs' i q)"
    unfolding ov_eq using qual_band_in_range[OF wfobs'] 
    apply (auto simp: in_range_def)
      apply (metis Ranges.simps(5) gp)
     apply (metis Ranges.case_eq_if)
    by (metis Ranges.simps(5) gp)
  have lo_mem: "in_range lo ov" and hi_mem: "in_range hi ov"
    using ov_R lohi low_ov up_ov by (simp_all add: in_range_def)
  have ilo: "i \<le> low ov" using memiff[of lo] lo_mem low_ov by simp
  have ihi: "i \<le> up ov" using ilo lohi by simp
  have hiS: "up ov \<le> ?S" using memiff[of hi] hi_mem up_ov by simp
  have alpha: "\<And>k. i < k \<Longrightarrow> k \<le> ?S \<Longrightarrow> (proj v, k) \<in> ooov\<alpha>"
    using inv by (rule get_pseq_run_alpha_alive)
  have complete: "\<And>q. i \<le> q \<Longrightarrow> (\<forall>k\<in>{i+1..q}. (proj v, k) \<in> ooov\<alpha>) \<Longrightarrow> q \<le> ?S"
  proof -
    fix q assume "i \<le> q" and run: "\<forall>k\<in>{i+1..q}. (proj v, k) \<in> ooov\<alpha>"
    have "\<forall>k. i < k \<and> k \<le> q \<longrightarrow> (proj v, k) \<in> ooov\<alpha>" using run by auto
    thus "q \<le> ?S" by (rule get_pseq_run_complete_alive[where proj=proj and v=v, OF inv dist _ aht wfref])
  qed
  have ext: "\<forall>k\<in>{i+1..?S}. (proj v, k) \<in> ooov\<alpha>" using alpha by auto
  have pre: "wf_Sat_pre Temporal.Past proj I obs' ooov\<alpha> (insert (v,i) ooov\<beta>) v lone"
    unfolding lone_eq wf_Sat_pre_Past_unfold Sat.sel
    using iS lohi ilo ihi hiS ext by auto
  have out: "{lowest_out lone .. highest_out lone} =
      {q. \<exists>j. (v,q,j) \<in> SEQ proj ooov\<alpha> (insert (v,i) ooov\<beta>) \<and> lowest_tp lone \<le> j \<and> j \<le> highest_tp lone
              \<and> tp_qualifies I obs' j q}"
  proof (rule set_eqI)
    fix q
    have sl: "lowest_out lone = low ov" "highest_out lone = up ov"
             "lowest_tp lone = i" "highest_tp lone = i" by (simp_all add: lone_eq)
    show "(q \<in> {lowest_out lone .. highest_out lone})
        = (q \<in> {q. \<exists>j. (v,q,j) \<in> SEQ proj ooov\<alpha> (insert (v,i) ooov\<beta>) \<and> lowest_tp lone \<le> j \<and> j \<le> highest_tp lone
                       \<and> tp_qualifies I obs' j q})"
    proof
      assume "q \<in> {lowest_out lone .. highest_out lone}"
      hence "in_range q ov" using sl low_ov up_ov ov_R by (simp add: in_range_def)
      hence iq: "i \<le> q" and qS: "q \<le> ?S" and tq: "tp_qualifies I obs' i q" using memiff by auto
      have "(v,q,i) \<in> SEQ proj ooov\<alpha> (insert (v,i) ooov\<beta>)"
        using iq qS alpha by (auto simp: SEQ_def)
      thus "q \<in> {q. \<exists>j. (v,q,j) \<in> SEQ proj ooov\<alpha> (insert (v,i) ooov\<beta>) \<and> lowest_tp lone \<le> j \<and> j \<le> highest_tp lone
                       \<and> tp_qualifies I obs' j q}" using sl tq by auto
    next
      assume "q \<in> {q. \<exists>j. (v,q,j) \<in> SEQ proj ooov\<alpha> (insert (v,i) ooov\<beta>) \<and> lowest_tp lone \<le> j \<and> j \<le> highest_tp lone
                       \<and> tp_qualifies I obs' j q}"
      then obtain j where seq: "(v,q,j) \<in> SEQ proj ooov\<alpha> (insert (v,i) ooov\<beta>)"
        and ji: "j = i" and tq: "tp_qualifies I obs' i q" using sl by auto
      from seq ji have iq: "i \<le> q" and run: "\<forall>k\<in>{i+1..q}. (proj v, k) \<in> ooov\<alpha>"
        by (auto simp: SEQ_def)
      have qS: "q \<le> ?S" using iq run by (rule complete)
      have "in_range q ov" using memiff iq qS tq by auto
      thus "q \<in> {lowest_out lone .. highest_out lone}" using sl ov_R low_ov up_ov by (simp add: in_range_def)
    qed
  qed
  have rs: "region_subsumes proj I obs' ooov\<alpha> v lone"
    unfolding region_subsumes_def lone_eq Sat.sel
  proof (intro allI impI, elim conjE)
    fix tp q
    assume tlo: "i \<le> tp" and thi: "tp \<le> i" and tq: "tp \<le> q"
       and ir: "tp_qualifies I obs' tp q"
       and run: "\<forall>k\<in>{tp+1..<q+1}. (proj v, k) \<in> ooov\<alpha>"
    have tpi: "tp = i" using tlo thi by simp
    have iq: "i \<le> q" using tq tpi by simp
    have run': "\<forall>k\<in>{i+1..q}. (proj v, k) \<in> ooov\<alpha>" using run tpi by auto
    have qS: "q \<le> ?S" using iq run' by (rule complete)
    have "in_range q ov" using memiff iq qS ir tpi by auto
    thus "low ov \<le> q \<and> q \<le> up ov" using ov_R low_ov up_ov by (simp add: in_range_def)
  qed
  show ?thesis using pre out rs by (rule wf_Sat_pre_imp_wf)
qed

lemma compute_sat_Inr_wf_Sat_mem_alive:
  assumes cs:   "compute_sat Temporal.Past i I obs pseq = (Inr lone, ov)"
      and wfobs: "wf_obs_seq obs"
      and inv:  "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> alive_tp fr I obs k}"
      and dist: "distinct pseq"
      and aht:  "alive_tp fr I obs i"
      and mem:  "(v, i) \<in> ooov\<beta>"
  shows "wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v lone"
proof -
  have e: "insert (v, i) ooov\<beta> = ooov\<beta>" using mem by blast
  have "wf_Sat Temporal.Past proj I obs ooov\<alpha> (insert (v, i) ooov\<beta>) v lone"
    using cs wfobs inv dist aht by (rule compute_sat_Inr_wf_Sat_alive)
  thus ?thesis using e by simp
qed

lemma compute_sat_Inl_no_out_alive:
  \<comment> \<open>alive analog of compute_sat_Inl_no_out (Temporal.thy:1400): Inl at i \<Longrightarrow> no qualifying output at i,
     via the alive pseq + get_pseq_run_complete_alive (needs aht: alive_tp fr i).\<close>
  assumes cs:   "compute_sat Temporal.Past i I obs pseq = (Inl sq, ov)"
      and wfobs: "wf_obs_seq obs"
      and inv:  "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> alive_tp fr I obs k}"
      and dist: "distinct pseq"
      and aht:  "alive_tp fr I obs i"
  shows "\<not> (\<exists>k. (v,k,i) \<in> SEQ proj ooov\<alpha> (insert (v,i) ooov\<beta>) \<and> tp_qualifies I obs i k)"
proof
  let ?S = "up (get_pseq Temporal.Past i pseq)"
  assume "\<exists>k. (v,k,i) \<in> SEQ proj ooov\<alpha> (insert (v,i) ooov\<beta>) \<and> tp_qualifies I obs i k"
  then obtain k where seqk: "(v,k,i) \<in> SEQ proj ooov\<alpha> (insert (v,i) ooov\<beta>)"
    and tqk: "tp_qualifies I obs i k" by blast
  from seqk have ik: "i \<le> k" and run: "\<forall>m\<in>{i+1..<k+1}. (proj v,m) \<in> ooov\<alpha>"
    by (auto simp: SEQ_def)
  have kS: "k \<le> ?S"
  proof -
    have "\<forall>m. i < m \<and> m \<le> k \<longrightarrow> (proj v,m) \<in> ooov\<alpha>" using run by auto
    thus "k \<le> ?S" by (rule get_pseq_run_complete_alive[where proj=proj and v=v, OF inv dist _ aht wfobs])
  qed
  have gp: "get_pseq Temporal.Past i pseq = Range i ?S" by (simp add: get_pseq_def)
  have ov_emp: "qual_band I obs i (get_pseq Temporal.Past i pseq) = Empty"
    using cs by (auto simp: compute_sat_def Let_def split: if_splits)
  have "in_range k (qual_band I obs i (get_pseq Temporal.Past i pseq))"
    using qual_band_in_range[OF wfobs] ik kS tqk
    apply (auto simp: in_range_def)
    by (metis gp Ranges.simps(5))
  thus False using ov_emp by (simp add: in_range_def)
qed

lemma compute_sat_Inr_wf_Sat_mem_alive_ref:
  assumes cs:   "compute_sat Temporal.Past i I obs' pseq = (Inr lone, ov)"
      and wfobs': "wf_obs_seq obs'"
      and wfref: "wf_obs_seq obs_ref"
      and inv:  "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> alive_tp fr I obs_ref k}"
      and dist: "distinct pseq"
      and aht:  "alive_tp fr I obs_ref i"
      and mem:  "(v, i) \<in> ooov\<beta>"
  shows "wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v lone"
proof -
  have e: "insert (v, i) ooov\<beta> = ooov\<beta>" using mem by blast
  have "wf_Sat Temporal.Past proj I obs' ooov\<alpha> (insert (v, i) ooov\<beta>) v lone"
    using cs wfobs' wfref inv dist aht by (rule compute_sat_Inr_wf_Sat_alive_ref)
  thus ?thesis using e by simp
qed

lemma split_passive_new_wf_ref:
  assumes wfobs': "wf_obs_seq obs'"
      and wfref: "wf_obs_seq obs_ref"
      and inv': "set pseq' = {j. (proj v, j) \<in> ooov\<alpha>' \<and> alive_tp fr I obs_ref j}"
      and dist': "distinct pseq'"
  shows "(\<forall>s\<in>set xs. (v, beta_tp s) \<in> ooov\<beta>
            \<and> sequence s = up (get_pseq Temporal.Past (beta_tp s) pseq') \<and> alive_tp fr I obs_ref (beta_tp s)) \<Longrightarrow>
         (\<forall>s\<in>set new. wf_Sat Temporal.Past proj I obs' ooov\<alpha>' ooov\<beta> v s) \<Longrightarrow>
         (\<forall>s \<in> set (fst (snd (split_on_opt_time_passive Temporal.Past xs old new acc obs' I))).
            wf_Sat Temporal.Past proj I obs' ooov\<alpha>' ooov\<beta> v s)"
proof (induction xs arbitrary: old new acc)
  case Nil thus ?case by simp
next
  case (Cons s xs)
  from Cons.prems(1) have beta\<beta>: "(v, beta_tp s) \<in> ooov\<beta>"
    and seqr: "sequence s = up (get_pseq Temporal.Past (beta_tp s) pseq')"
    and aliveb: "alive_tp fr I obs_ref (beta_tp s)" by auto
  from Cons.prems(1) have restinv: "\<forall>s'\<in>set xs. (v, beta_tp s') \<in> ooov\<beta>
            \<and> sequence s' = up (get_pseq Temporal.Past (beta_tp s') pseq') \<and> alive_tp fr I obs_ref (beta_tp s')" by auto
  have tpS: "beta_tp s \<le> sequence s" using seqr by (simp add: up_get_pseq_Past_ge)
  have gp_eq: "get_pseq Temporal.Past (beta_tp s) [beta_tp s ..< Suc (sequence s)]
             = get_pseq Temporal.Past (beta_tp s) pseq'"
  proof -
    have "get_pseq Temporal.Past (beta_tp s) [beta_tp s ..< Suc (sequence s)] = Range (beta_tp s) (sequence s)"
      by (rule get_pseq_upt[OF tpS])
    also have "... = Range (beta_tp s) (up (get_pseq Temporal.Past (beta_tp s) pseq'))" using seqr by simp
    also have "... = get_pseq Temporal.Past (beta_tp s) pseq'" by (simp add: get_pseq_def)
    finally show ?thesis .
  qed
  have cs_eq: "compute_sat Temporal.Past (beta_tp s) I obs' [beta_tp s ..< Suc (sequence s)]
             = compute_sat Temporal.Past (beta_tp s) I obs' pseq'"
    by (simp add: compute_sat_def gp_eq del: upt_Suc)
  obtain seq_sat out where cs: "compute_sat Temporal.Past (beta_tp s) I obs' [beta_tp s ..< Suc (sequence s)] = (seq_sat, out)"
    by (cases "compute_sat Temporal.Past (beta_tp s) I obs' [beta_tp s ..< Suc (sequence s)]") auto
  show ?case
  proof (cases seq_sat)
    case (Inr sat_val)
    have cs_pseq: "compute_sat Temporal.Past (beta_tp s) I obs' pseq' = (Inr sat_val, out)"
      using cs cs_eq Inr by simp
    have wfval: "wf_Sat Temporal.Past proj I obs' ooov\<alpha>' ooov\<beta> v sat_val"
      using cs_pseq wfobs' wfref inv' dist' aliveb beta\<beta> by (rule compute_sat_Inr_wf_Sat_mem_alive_ref)
    have new': "\<forall>s\<in>set (sat_val # new). wf_Sat Temporal.Past proj I obs' ooov\<alpha>' ooov\<beta> v s"
      using wfval Cons.prems(2) by auto
    show ?thesis using Cons.IH[OF restinv new'] cs Inr by (simp add: Let_def)
  next
    case (Inl seq_val)
    show ?thesis using Cons.IH[OF restinv Cons.prems(2)] cs Inl by (simp add: Let_def)
  qed
qed


lemma split_passive_new_wf_alive:
  assumes wfobs: "wf_obs_seq obs"
      and inv': "set pseq' = {j. (proj v, j) \<in> ooov\<alpha>' \<and> alive_tp fr I obs j}"
      and dist': "distinct pseq'"
  shows "(\<forall>s\<in>set xs. (v, beta_tp s) \<in> ooov\<beta>
            \<and> sequence s = up (get_pseq Temporal.Past (beta_tp s) pseq') \<and> alive_tp fr I obs (beta_tp s)) \<Longrightarrow>
         (\<forall>s\<in>set new. wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v s) \<Longrightarrow>
         (\<forall>s \<in> set (fst (snd (split_on_opt_time_passive Temporal.Past xs old new acc obs I))).
            wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v s)"
proof (induction xs arbitrary: old new acc)
  case Nil thus ?case by simp
next
  case (Cons s xs)
  from Cons.prems(1) have beta\<beta>: "(v, beta_tp s) \<in> ooov\<beta>"
    and seqr: "sequence s = up (get_pseq Temporal.Past (beta_tp s) pseq')"
    and aliveb: "alive_tp fr I obs (beta_tp s)" by auto
  from Cons.prems(1) have restinv: "\<forall>s'\<in>set xs. (v, beta_tp s') \<in> ooov\<beta>
            \<and> sequence s' = up (get_pseq Temporal.Past (beta_tp s') pseq') \<and> alive_tp fr I obs (beta_tp s')" by auto
  have tpS: "beta_tp s \<le> sequence s" using seqr by (simp add: up_get_pseq_Past_ge)
  have gp_eq: "get_pseq Temporal.Past (beta_tp s) [beta_tp s ..< Suc (sequence s)]
             = get_pseq Temporal.Past (beta_tp s) pseq'"
  proof -
    have "get_pseq Temporal.Past (beta_tp s) [beta_tp s ..< Suc (sequence s)] = Range (beta_tp s) (sequence s)"
      by (rule get_pseq_upt[OF tpS])
    also have "... = Range (beta_tp s) (up (get_pseq Temporal.Past (beta_tp s) pseq'))" using seqr by simp
    also have "... = get_pseq Temporal.Past (beta_tp s) pseq'" by (simp add: get_pseq_def)
    finally show ?thesis .
  qed
  have cs_eq: "compute_sat Temporal.Past (beta_tp s) I obs [beta_tp s ..< Suc (sequence s)]
             = compute_sat Temporal.Past (beta_tp s) I obs pseq'"
    by (simp add: compute_sat_def gp_eq del: upt_Suc)
  obtain seq_sat out where cs: "compute_sat Temporal.Past (beta_tp s) I obs [beta_tp s ..< Suc (sequence s)] = (seq_sat, out)"
    by (cases "compute_sat Temporal.Past (beta_tp s) I obs [beta_tp s ..< Suc (sequence s)]") auto
  show ?case
  proof (cases seq_sat)
    case (Inr sat_val)
    have cs_pseq: "compute_sat Temporal.Past (beta_tp s) I obs pseq' = (Inr sat_val, out)"
      using cs cs_eq Inr by simp
    have wfval: "wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v sat_val"
      using cs_pseq inv' dist' beta\<beta> aliveb by (simp add: compute_sat_Inr_wf_Sat_mem_alive wfobs)
    have new': "\<forall>s\<in>set (sat_val # new). wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v s"
      using wfval Cons.prems(2) by auto
    show ?thesis using Cons.IH[OF restinv new'] cs Inr by (simp add: Let_def)
  next
    case (Inl seq_val)
    show ?thesis using Cons.IH[OF restinv Cons.prems(2)] cs Inl by (simp add: Let_def)
  qed
qed

lemma pseq_fn_seq_run_alive:
  assumes inv': "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>' \<and> alive_tp fr I obs k}"
      and sub: "ooov\<alpha> \<subseteq> ooov\<alpha>'"
      and s0run: "\<forall>k\<in>{beta_tp s0 + 1 .. sequence s0}. (proj v, k) \<in> ooov\<alpha>"
  shows "\<forall>k\<in>{beta_tp (pseq_fn_seq Temporal.Past s0 pseq') + 1 .. sequence (pseq_fn_seq Temporal.Past s0 pseq')}.
           (proj v, k) \<in> ooov\<alpha>'"
proof -
  let ?b = "beta_tp s0"
  let ?R = "up (get_pseq Temporal.Past ?b pseq')"
  have seq_eq: "pseq_fn_seq Temporal.Past s0 pseq' = Seq ?b (max (sequence s0) ?R)"
    by (simp add: pseq_fn_seq_def Let_def)
  show ?thesis
    unfolding seq_eq Seq.sel
  proof (intro ballI)
    fix k assume k: "k \<in> {?b + 1 .. max (sequence s0) ?R}"
    hence kb: "?b < k" and kmax: "k \<le> max (sequence s0) ?R" by auto
    show "(proj v, k) \<in> ooov\<alpha>'"
    proof (cases "k \<le> sequence s0")
      case True
      hence "k \<in> {?b + 1 .. sequence s0}" using kb by auto
      thus ?thesis using s0run sub by blast
    next
      case False
      hence kR: "k \<le> ?R" using kmax by simp
      show ?thesis by (rule get_pseq_run_alpha_alive[where proj=proj and v=v, OF inv' kb kR])
    qed
  qed
qed

lemma fires_imp_active_alive:
  assumes inv':  "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>' \<and> alive_tp fr I obs k}"
      and bj:    "(v, beta_tp s) \<in> ooov\<beta>"
      and seqr:  "sequence s = up (get_pseq Temporal.Past (beta_tp s) pseq')"
      and cs:    "compute_sat Temporal.Past (beta_tp s) I obs [beta_tp s ..< Suc (sequence s)] = (Inr sat_val, ov)"
  shows "active_beta proj ooov\<alpha>' ooov\<beta> I obs v (beta_tp s)"
proof -
  let ?b = "beta_tp s"
  have bseq: "?b \<le> sequence s" using seqr up_get_pseq_Past_ge[of ?b pseq'] by simp
  have gp: "get_pseq Temporal.Past ?b [?b ..< Suc (sequence s)] = Range ?b (sequence s)" by (rule get_pseq_upt[OF bseq])
  have ne: "qual_band I obs ?b (get_pseq Temporal.Past ?b [?b ..< Suc (sequence s)]) \<noteq> Empty"
    using cs by (auto simp: compute_sat_def Let_def split: if_splits)
  then obtain lo hi where qb: "qual_band I obs ?b (Ranges.Range ?b (sequence s)) = Ranges.Range lo hi"
    unfolding gp by (cases "qual_band I obs ?b (Ranges.Range ?b (sequence s))") auto
  let ?Q = "{i \<in> {?b..sequence s}. tp_qualifies I obs ?b i}"
  have fin: "finite ?Q" by auto
  have Qne: "?Q \<noteq> {}" and lo_eq: "lo = Min ?Q"
    using qb by (auto simp: qual_band_def Let_def split: if_splits)
  have loQ: "lo \<in> ?Q" using lo_eq Min_in[OF fin Qne] by simp
  hence blo: "?b \<le> lo" "lo \<le> sequence s" and tq: "tp_qualifies I obs ?b lo" by auto
  have run: "\<forall>m\<in>{?b+1..<lo+1}. (proj v, m) \<in> ooov\<alpha>'"
  proof
    fix m assume "m \<in> {?b+1..<lo+1}"
    hence m: "?b < m" "m \<le> lo" by auto
    have "m \<le> up (get_pseq Temporal.Past ?b pseq')" using m(2) blo(2) seqr by simp
    thus "(proj v, m) \<in> ooov\<alpha>'" using get_pseq_run_alpha_alive[where proj=proj and v=v, OF inv'] m(1) by blast
  qed
  have "(v, lo, ?b) \<in> SEQ proj ooov\<alpha>' ooov\<beta>"
    unfolding SEQ_def using blo(1) bj run by auto
  thus ?thesis using tq by (auto simp: active_beta_def)
qed

lemma fires_imp_active_alive_ref:
  assumes inv':  "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>' \<and> alive_tp fr I obs_ref k}"
      and bj:    "(v, beta_tp s) \<in> ooov\<beta>"
      and seqr:  "sequence s = up (get_pseq Temporal.Past (beta_tp s) pseq')"
      and cs:    "compute_sat Temporal.Past (beta_tp s) I obs' [beta_tp s ..< Suc (sequence s)] = (Inr sat_val, ov)"
  shows "active_beta proj ooov\<alpha>' ooov\<beta> I obs' v (beta_tp s)"
proof -
  let ?b = "beta_tp s"
  have bseq: "?b \<le> sequence s" using seqr up_get_pseq_Past_ge[of ?b pseq'] by simp
  have gp: "get_pseq Temporal.Past ?b [?b ..< Suc (sequence s)] = Range ?b (sequence s)" by (rule get_pseq_upt[OF bseq])
  have ne: "qual_band I obs' ?b (get_pseq Temporal.Past ?b [?b ..< Suc (sequence s)]) \<noteq> Empty"
    using cs by (auto simp: compute_sat_def Let_def split: if_splits)
  then obtain lo hi where qb: "qual_band I obs' ?b (Ranges.Range ?b (sequence s)) = Ranges.Range lo hi"
    unfolding gp by (cases "qual_band I obs' ?b (Ranges.Range ?b (sequence s))") auto
  let ?Q = "{i \<in> {?b..sequence s}. tp_qualifies I obs' ?b i}"
  have fin: "finite ?Q" by auto
  have Qne: "?Q \<noteq> {}" and lo_eq: "lo = Min ?Q"
    using qb by (auto simp: qual_band_def Let_def split: if_splits)
  have loQ: "lo \<in> ?Q" using lo_eq Min_in[OF fin Qne] by simp
  hence blo: "?b \<le> lo" "lo \<le> sequence s" and tq: "tp_qualifies I obs' ?b lo" by auto
  have run: "\<forall>m\<in>{?b+1..<lo+1}. (proj v, m) \<in> ooov\<alpha>'"
  proof
    fix m assume "m \<in> {?b+1..<lo+1}"
    hence m: "?b < m" "m \<le> lo" by auto
    have "m \<le> up (get_pseq Temporal.Past ?b pseq')" using m(2) blo(2) seqr by simp
    thus "(proj v, m) \<in> ooov\<alpha>'" using get_pseq_run_alpha_alive[where proj=proj and v=v, OF inv'] m(1) by blast
  qed
  have "(v, lo, ?b) \<in> SEQ proj ooov\<alpha>' ooov\<beta>"
    unfolding SEQ_def using blo(1) bj run by auto
  thus ?thesis using tq by (auto simp: active_beta_def)
qed


lemma clean_up_sats_subset:
  \<comment> \<open>clean_up_sats (Past) only FILTERS active/parked — survivors are a sublist, \<beta> unchanged.  Foundation
     for "GC preserves every wf_Sats conjunct except coverage".\<close>
  assumes "clean_up_sats Temporal.Past f_tp I obs \<beta> sats = Some (\<beta>', sats')"
  shows "set (active sats') \<subseteq> set (active sats) \<and> set (parked sats') \<subseteq> set (parked sats) \<and> \<beta>' = \<beta>"
  using assms unfolding clean_up_sats_def
  by (auto simp: Let_def split: if_splits prod.splits)

lemma clean_up_sats_filter:
  \<comment> \<open>STAGED, engine-UNVERIFIED.  EXACT survivor characterisation: clean_up_sats keeps precisely the
     alive (= drop-complement) Sats.  This is the bridge from clean_up_sats_subset to the relativised
     wf_sincei' (buffer-survival liveness): the surviving structure IS filter alive_*, so the relativised
     conjuncts hold by construction.  case_prod_beta resolves clean_up_sats' (tp_ts,_)=approximate_ts let
     to fst, matching alive_act/alive_park.  [If auto fails on the filter equality, add cong: filter_cong.]\<close>
  assumes "clean_up_sats Temporal.Past f_tp I obs \<beta> sats = Some (\<beta>', sats')"
  shows "active sats' = filter (alive_act f_tp I obs) (active sats)
       \<and> parked sats' = filter (alive_park f_tp I obs) (parked sats) \<and> \<beta>' = \<beta>"
  using assms unfolding clean_up_sats_def alive_act_def alive_park_def alive_tp_def
  by (auto simp: Let_def case_prod_beta split: if_splits)

lemma wf_Sat_imp_wf_Sat':
  \<comment> \<open>the FULL per-sat wf_Sat implies the alive-relativised wf_Sat' (alive coverage is a subset of full,
     and the range\<subseteq>reachable direction is shared) — for lifting kept/buffer sats into the wf_Sats' invariant.\<close>
  "wf_Sat mode proj I obs ooov\<alpha> ooov\<beta> v s \<Longrightarrow> wf_Sat' fr mode proj I obs ooov\<alpha> ooov\<beta> v s"
  unfolding wf_Sat_def wf_Sat'_def region_subsumes_def by (auto split: if_splits)



lemma gap_subsume_dir':
  \<comment> \<open>wf_Sat' (alive) version of gap_subsume_dir (Temporal.1800): a gap output i is covered by neighbour x or y.
     Witnesses jx/jy come from range\<subseteq>reachable; the final in-range step uses the alive direction with highest_tp x
     alive (ahx, from x's alive_act) and lowest_tp y alive (from atp + ordy via alive_tp_mono).\<close>
  assumes wfx:  "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x"
      and wfy:  "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v y"
      and wfobs: "wf_obs_seq obs"
      and ordx: "highest_tp x < tp" and ordy: "tp < lowest_tp y"
      and reach: "tp \<le> seq x"
      and seam:  "lowest_out y \<le> highest_out x + 1"
      and ti: "tp \<le> i" and ir: "tp_qualifies I obs tp i"
      and al: "\<forall>k\<in>{tp+1..<i+1}. (proj v, k) \<in> ooov\<alpha>"
      and ahx: "alive_tp fr I obs (highest_tp x)"
      and atp: "alive_tp fr I obs tp"
  shows "(lowest_out x \<le> i \<and> i \<le> highest_out x) \<or> (lowest_out y \<le> i \<and> i \<le> highest_out y)"
proof -
  note mwf = approximate_ts_mono_wf[OF wfobs]
  from wfx have xbeta: "(v, highest_tp x) \<in> ooov\<beta>"
    and xreach: "\<forall>k\<in>{highest_tp x+1..seq x}. (proj v, k) \<in> ooov\<alpha>"
    and xlohi: "lowest_out x \<le> highest_out x" and xtp: "lowest_tp x \<le> highest_tp x"
    by (auto simp: wf_Sat'_def wf_Sat_pre_def)
  from wfy have ybeta: "(v, lowest_tp y) \<in> ooov\<beta>" and ylohi: "lowest_out y \<le> highest_out y"
    and yltlo: "lowest_tp y \<le> lowest_out y" and ytp: "lowest_tp y \<le> highest_tp y"
    by (auto simp: wf_Sat'_def wf_Sat_pre_def)
  have "highest_out x \<in> {lowest_out x .. highest_out x}" using xlohi by simp
  from wf_Sat'_range_reachable[OF wfx this] obtain jx where jx: "(v, highest_out x, jx) \<in> SEQ proj ooov\<alpha> ooov\<beta>"
      "lowest_tp x \<le> jx" "jx \<le> highest_tp x" "tp_qualifies I obs jx (highest_out x)" by auto
  have "lowest_out y \<in> {lowest_out y .. highest_out y}" using ylohi by simp
  from wf_Sat'_range_reachable[OF wfy this] obtain jy where jy: "(v, lowest_out y, jy) \<in> SEQ proj ooov\<alpha> ooov\<beta>"
      "lowest_tp y \<le> jy" "jy \<le> highest_tp y" "tp_qualifies I obs jy (lowest_out y)" by auto
  show ?thesis
  proof (cases "i \<le> highest_out x")
    case True
    have L: "left I = 0 \<or> snd (approximate_ts (highest_tp x) obs) + enat (left I) \<le> enat (fst (approximate_ts i obs))"
    proof (cases "left I = 0")
      case True thus ?thesis by simp
    next
      case False
      hence irL: "snd (approximate_ts tp obs) + enat (left I) \<le> enat (fst (approximate_ts i obs))"
        using ir unfolding tp_qualifies_def by auto
      have "snd (approximate_ts (highest_tp x) obs) \<le> snd (approximate_ts tp obs)"
        using mwf[of "highest_tp x" tp] ordx by auto
      hence "snd (approximate_ts (highest_tp x) obs) + enat (left I) \<le> snd (approximate_ts tp obs) + enat (left I)"
        by (simp add: add_right_mono)
      thus ?thesis using irL by (meson order_trans)
    qed
    have R: "snd (approximate_ts i obs) \<le> enat (fst (approximate_ts (highest_tp x) obs)) + right I"
    proof -
      have "snd (approximate_ts i obs) \<le> snd (approximate_ts (highest_out x) obs)"
        using mwf[of i "highest_out x"] True by auto
      moreover have "snd (approximate_ts (highest_out x) obs) \<le> enat (fst (approximate_ts jx obs)) + right I"
        using jx(4) unfolding tp_qualifies_def by auto
      moreover have "enat (fst (approximate_ts jx obs)) + right I \<le> enat (fst (approximate_ts (highest_tp x) obs)) + right I"
        using mwf[of jx "highest_tp x"] jx(3) by (auto simp: add_right_mono)
      ultimately show ?thesis by (meson order_trans)
    qed
    have tqx: "tp_qualifies I obs (highest_tp x) i" unfolding tp_qualifies_def using L R by simp
    have areach: "\<forall>k\<in>{highest_tp x+1..<i+1}. (proj v,k)\<in>ooov\<alpha>"
    proof
      fix k assume "k \<in> {highest_tp x+1..<i+1}"
      hence k: "highest_tp x < k" "k \<le> i" by auto
      show "(proj v,k)\<in>ooov\<alpha>" using k xreach al reach by (cases "k \<le> tp") auto
    qed
    have ti': "highest_tp x \<le> i" using ordx ti by simp
    have seqi: "(v,i,highest_tp x) \<in> SEQ proj ooov\<alpha> ooov\<beta>"
      using ti' xbeta areach by (auto simp: SEQ_def)
    have "i \<in> {lowest_out x .. highest_out x}"
      using wf_Sat'_alive_in_range[OF wfx seqi xtp order.refl tqx ahx] .
    thus ?thesis by auto
  next
    case False
    hence hoxi: "highest_out x < i" by simp
    have loyi: "lowest_out y \<le> i" using seam hoxi by simp
    have ltyi: "lowest_tp y \<le> i" using yltlo loyi by simp
    have L: "left I = 0 \<or> snd (approximate_ts (lowest_tp y) obs) + enat (left I) \<le> enat (fst (approximate_ts i obs))"
    proof (cases "left I = 0")
      case True thus ?thesis by simp
    next
      case False
      hence jyL: "snd (approximate_ts jy obs) + enat (left I) \<le> enat (fst (approximate_ts (lowest_out y) obs))"
        using jy(4) unfolding tp_qualifies_def by auto
      have "snd (approximate_ts (lowest_tp y) obs) \<le> snd (approximate_ts jy obs)"
        using mwf[of "lowest_tp y" jy] jy(2) by auto
      hence a: "snd (approximate_ts (lowest_tp y) obs) + enat (left I) \<le> snd (approximate_ts jy obs) + enat (left I)"
        by (simp add: add_right_mono)
      have b: "enat (fst (approximate_ts (lowest_out y) obs)) \<le> enat (fst (approximate_ts i obs))"
        using mwf[of "lowest_out y" i] loyi by auto
      show ?thesis using a jyL b by (meson order_trans)
    qed
    have R: "snd (approximate_ts i obs) \<le> enat (fst (approximate_ts (lowest_tp y) obs)) + right I"
    proof -
      have "snd (approximate_ts i obs) \<le> enat (fst (approximate_ts tp obs)) + right I"
        using ir unfolding tp_qualifies_def by auto
      moreover have "enat (fst (approximate_ts tp obs)) + right I \<le> enat (fst (approximate_ts (lowest_tp y) obs)) + right I"
        using mwf[of tp "lowest_tp y"] ordy by (auto simp: add_right_mono)
      ultimately show ?thesis by (meson order_trans)
    qed
    have tqy: "tp_qualifies I obs (lowest_tp y) i" unfolding tp_qualifies_def using L R by simp
    have areach: "\<forall>k\<in>{lowest_tp y+1..<i+1}. (proj v,k)\<in>ooov\<alpha>"
    proof
      fix k assume "k \<in> {lowest_tp y+1..<i+1}"
      hence "tp < k" "k < i + 1" using ordy by auto
      thus "(proj v,k)\<in>ooov\<alpha>" using al by auto
    qed
    have seqy: "(v,i,lowest_tp y) \<in> SEQ proj ooov\<alpha> ooov\<beta>"
      using ltyi ybeta areach by (auto simp: SEQ_def)
    have aly: "alive_tp fr I obs (lowest_tp y)" by (rule alive_tp_mono[OF wfobs less_imp_le[OF ordy] atp])
    have "i \<in> {lowest_out y .. highest_out y}"
      using wf_Sat'_alive_in_range[OF wfy seqy order.refl ytp tqy aly] .
    thus ?thesis by auto
  qed
qed

lemma wf_Sat'_region_subsumes_alive:
  \<comment> \<open>wf_Sat' subsumes the output for ALIVE anchor tps (the relativised region_subsumes).\<close>
  "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s \<Longrightarrow> lowest_tp s \<le> tp \<Longrightarrow> tp \<le> highest_tp s \<Longrightarrow> tp \<le> i \<Longrightarrow>
   tp_qualifies I obs tp i \<Longrightarrow> (\<forall>k\<in>{tp + 1..<i + 1}. (proj v, k) \<in> ooov\<alpha>) \<Longrightarrow> alive_tp fr I obs tp \<Longrightarrow>
   lowest_out s \<le> i \<and> i \<le> highest_out s"
  by (auto simp: wf_Sat'_def)

lemma chain_merge_wf_cov':
  \<comment> \<open>wf_Sat' (alive) version of chain_merge_wf_cov (Temporal.5079): the chain-merged sat is wf_Sat' from wf_Sat'
     components + an ALIVE cover premise.  Reuses the structural pre/contig; the output clause splits into the full
     range\<subseteq>reachable (\<Longrightarrow>) and the alive reachable\<subseteq>range (\<Longleftarrow>, via alive cover); region_subsumes is alive-guarded
     (gap_subsume_dir' for the gap cases, needing alive_tp of each component's highest_tp = ahts).\<close>
  assumes wf_sat:  "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> B v sat"
      and wf_xs:   "\<forall>x\<in>set xs. wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> B v x"
      and conn:    "\<forall>x\<in>set xs. is_connected Temporal.Past sat x \<or> is_connected Temporal.Past x sat"
      and cover:   "\<forall>j q. fold min (map lowest_tp xs) (lowest_tp sat) \<le> j
                          \<and> j \<le> fold max (map highest_tp xs) (highest_tp sat)
                          \<and> (v,q,j) \<in> SEQ proj ooov\<alpha> B \<and> tp_qualifies I obs j q \<and> alive_tp fr I obs j
                        \<longrightarrow> (\<exists>e\<in>insert sat (set xs). lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
      and ahts:    "\<forall>e\<in>insert sat (set xs). alive_tp fr I obs (highest_tp e)"
      and wfobs:   "wf_obs_seq obs"
  shows "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> B v (fst (chain_merge Temporal.Past sat xs acc))"
proof -
  let ?cc = "fst (chain_merge Temporal.Past sat xs acc)"
  let ?L = "fold min (map lowest_tp xs) (lowest_tp sat)"
  let ?H = "fold max (map highest_tp xs) (highest_tp sat)"
  let ?S = "fold max (map seq xs) (seq sat)"
  let ?LO = "fold min (map lowest_out xs) (lowest_out sat)"
  let ?HO = "fold max (map highest_out xs) (highest_out sat)"
  have fL: "lowest_tp ?cc = ?L" by (rule chain_merge_lowest_tp)
  have fH: "highest_tp ?cc = ?H" by (rule chain_merge_highest_tp)
  have fS: "seq ?cc = ?S" by (rule chain_merge_seq)
  have fLO: "lowest_out ?cc = ?LO" by (rule chain_merge_lowest_out)
  have fHO: "highest_out ?cc = ?HO" by (rule chain_merge_highest_out)
  have wfp: "\<And>e. e \<in> insert sat (set xs) \<Longrightarrow> wf_Sat_pre Temporal.Past proj I obs ooov\<alpha> B v e"
    using wf_sat wf_xs wf_Sat'_imp_pre by blast
  have eb: "\<And>e. e \<in> insert sat (set xs) \<Longrightarrow>
       lowest_tp e \<le> highest_tp e \<and> lowest_out e \<le> highest_out e \<and>
       lowest_tp e \<le> seq e \<and> lowest_tp e \<le> lowest_out e \<and>
       highest_tp e \<le> highest_out e \<and> highest_out e \<le> seq e \<and>
       (v, lowest_tp e) \<in> B \<and> (v, highest_tp e) \<in> B \<and>
       (\<forall>m\<in>{lowest_tp e+1..highest_tp e-1}. (proj v,m)\<in>ooov\<alpha> \<or> (v,m)\<in>B) \<and>
       (\<forall>m\<in>{highest_tp e+1..seq e}. (proj v,m)\<in>ooov\<alpha>)"
    using wfp by (simp add: wf_Sat_pre_Past_unfold)
  have cb: "\<And>x. x \<in> set xs \<Longrightarrow>
       lowest_tp x \<le> seq sat + 1 \<and> lowest_tp sat \<le> seq x + 1
       \<and> lowest_out x \<le> highest_out sat + 1 \<and> lowest_out sat \<le> highest_out x + 1"
  proof -
    fix x assume xin: "x \<in> set xs"
    have wfx': "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> B v x" using wf_xs xin by blast
    have psat: "lowest_tp sat \<le> seq sat" "lowest_out sat \<le> highest_out sat"
      using wf_sat by (auto simp: wf_Sat'_def wf_Sat_pre_def)
    have px: "lowest_tp x \<le> seq x" "lowest_out x \<le> highest_out x"
      using wfx' by (auto simp: wf_Sat'_def wf_Sat_pre_def)
    from conn xin have "is_connected Temporal.Past sat x \<or> is_connected Temporal.Past x sat" by blast
    thus "lowest_tp x \<le> seq sat + 1 \<and> lowest_tp sat \<le> seq x + 1
       \<and> lowest_out x \<le> highest_out sat + 1 \<and> lowest_out sat \<le> highest_out x + 1"
    proof
      assume "is_connected Temporal.Past sat x"
      from is_connected_PastD'[OF psat(1) psat(2) px(1) px(2) this] show ?thesis by auto
    next
      assume "is_connected Temporal.Past x sat"
      from is_connected_PastD'[OF px(1) px(2) psat(1) psat(2) this] show ?thesis by auto
    qed
  qed
  have fmin_le: "\<And>(f::Sat\<Rightarrow>nat) e. e\<in>insert sat (set xs) \<Longrightarrow> fold min (map f xs) (f sat) \<le> f e"
    using fold_min_le_base fold_min_le_elem by (metis insert_iff)
  have fmax_ge: "\<And>(f::Sat\<Rightarrow>nat) e. e\<in>insert sat (set xs) \<Longrightarrow> f e \<le> fold max (map f xs) (f sat)"
    using fold_max_ge_base fold_max_ge_elem by (metis insert_iff)
  have pre: "wf_Sat_pre Temporal.Past proj I obs ooov\<alpha> B v ?cc"
    unfolding wf_Sat_pre_Past_unfold fL fH fS fLO fHO
  proof (intro conjI)
    show "?L \<le> ?H"
      using fold_min_le_base[of "map lowest_tp xs" "lowest_tp sat"]
            fold_max_ge_base[of "highest_tp sat" "map highest_tp xs"] eb[OF insertI1] by linarith
    show "?LO \<le> ?HO"
      using fold_min_le_base[of "map lowest_out xs" "lowest_out sat"]
            fold_max_ge_base[of "highest_out sat" "map highest_out xs"] eb[OF insertI1] by linarith
    show "?L \<le> ?S"
      using fold_min_le_base[of "map lowest_tp xs" "lowest_tp sat"]
            fold_max_ge_base[of "seq sat" "map seq xs"] eb[OF insertI1] by linarith
    show "?L \<le> ?LO"
      unfolding le_fold_min_iff
    proof (intro conjI ballI)
      show "?L \<le> lowest_out sat"
        using fold_min_le_base[of "map lowest_tp xs" "lowest_tp sat"] eb[OF insertI1] by linarith
    next
      fix y assume "y \<in> set (map lowest_out xs)"
      then obtain x where xin: "x\<in>set xs" and yx: "y = lowest_out x" by auto
      thus "?L \<le> y" using fold_min_le_elem[OF xin, of lowest_tp "lowest_tp sat"] eb[OF insertI2[OF xin]] by linarith
    qed
    show "?H \<le> ?HO"
      unfolding fold_max_le_iff
    proof (intro conjI ballI)
      show "highest_tp sat \<le> ?HO"
        using fold_max_ge_base[of "highest_out sat" "map highest_out xs"] eb[OF insertI1] by linarith
    next
      fix y assume "y \<in> set (map highest_tp xs)"
      then obtain x where xin: "x\<in>set xs" and yx: "y = highest_tp x" by auto
      thus "y \<le> ?HO" using fold_max_ge_elem[OF xin, of highest_out "highest_out sat"] eb[OF insertI2[OF xin]] by linarith
    qed
    show "?HO \<le> ?S"
      unfolding fold_max_le_iff
    proof (intro conjI ballI)
      show "highest_out sat \<le> ?S"
        using fold_max_ge_base[of "seq sat" "map seq xs"] eb[OF insertI1] by linarith
    next
      fix y assume "y \<in> set (map highest_out xs)"
      then obtain x where xin: "x\<in>set xs" and yx: "y = highest_out x" by auto
      thus "y \<le> ?S" using fold_max_ge_elem[OF xin, of seq "seq sat"] eb[OF insertI2[OF xin]] by linarith
    qed
    show "(v, ?L) \<in> B"
    proof -
      have "\<exists>e0\<in>insert sat (set xs). lowest_tp e0 = ?L"
        using fold_min_in[of lowest_tp xs "lowest_tp sat"] by auto
      then obtain e0 where e0in: "e0\<in>insert sat (set xs)" and e0L: "lowest_tp e0 = ?L" by blast
      from eb[OF e0in] have "(v, lowest_tp e0) \<in> B" by blast
      thus ?thesis using e0L by simp
    qed
    show "(v, ?H) \<in> B"
    proof -
      have "\<exists>e1\<in>insert sat (set xs). highest_tp e1 = ?H"
        using fold_max_in[of highest_tp xs "highest_tp sat"] by auto
      then obtain e1 where e1in: "e1\<in>insert sat (set xs)" and e1H: "highest_tp e1 = ?H" by blast
      from eb[OF e1in] have "(v, highest_tp e1) \<in> B" by blast
      thus ?thesis using e1H by simp
    qed
    show "\<forall>k\<in>{?L+1..?H-1}. (proj v,k) \<in> ooov\<alpha> \<or> (v,k) \<in> B"
    proof
      fix k assume kin: "k \<in> {?L+1..?H-1}"
      hence kL: "?L < k" and kH: "k < ?H" by auto
      show "(proj v,k) \<in> ooov\<alpha> \<or> (v,k) \<in> B"
      proof (cases "\<exists>e\<in>insert sat (set xs). lowest_tp e \<le> k \<and> k \<le> highest_tp e")
        case True
        then obtain e where ein: "e\<in>insert sat (set xs)" and ek1: "lowest_tp e \<le> k" and ek2: "k \<le> highest_tp e" by blast
        have eint: "\<forall>m\<in>{lowest_tp e+1..highest_tp e-1}. (proj v,m)\<in>ooov\<alpha> \<or> (v,m)\<in>B"
          and eB1: "(v, lowest_tp e)\<in>B" and eB2: "(v, highest_tp e)\<in>B" using eb[OF ein] by blast+
        show ?thesis
        proof (cases "k = lowest_tp e \<or> k = highest_tp e")
          case True thus ?thesis using eB1 eB2 by auto
        next
          case False
          with ek1 ek2 have "k \<in> {lowest_tp e+1..highest_tp e-1}" by auto
          thus ?thesis using eint by blast
        qed
      next
        case False
        hence nogap: "\<forall>e\<in>insert sat (set xs). \<not>(lowest_tp e \<le> k \<and> k \<le> highest_tp e)" by blast
        show ?thesis
        proof (cases "k < lowest_tp sat")
          case True
          have "\<exists>e0\<in>insert sat (set xs). lowest_tp e0 = ?L"
            using fold_min_in[of lowest_tp xs "lowest_tp sat"] by auto
          then obtain e0 where e0in: "e0\<in>insert sat (set xs)" and e0L: "lowest_tp e0 = ?L" by blast
          have e0xs: "e0 \<in> set xs"
          proof (cases "e0 = sat")
            case True
            hence "lowest_tp sat = ?L" using e0L by simp
            with kL \<open>k < lowest_tp sat\<close> have False by linarith
            thus ?thesis ..
          next
            case False thus ?thesis using e0in by simp
          qed
          have e0_below: "highest_tp e0 < k" using nogap e0in e0L kL by force
          have "lowest_tp sat \<le> seq e0 + 1" using cb[OF e0xs] by blast
          hence e0_seq: "k \<le> seq e0" using \<open>k < lowest_tp sat\<close> by linarith
          have "k \<in> {highest_tp e0+1..seq e0}" using e0_below e0_seq by simp
          with eb[OF e0in] have "(proj v,k)\<in>ooov\<alpha>" by blast
          thus ?thesis by simp
        next
          case False
          have ki: "highest_tp sat < k"
          proof -
            have a: "lowest_tp sat \<le> k" using False by simp
            have "\<not>(lowest_tp sat \<le> k \<and> k \<le> highest_tp sat)" using nogap by blast
            with a show ?thesis by auto
          qed
          have "\<exists>e1\<in>insert sat (set xs). highest_tp e1 = ?H"
            using fold_max_in[of highest_tp xs "highest_tp sat"] by auto
          then obtain e1 where e1in: "e1\<in>insert sat (set xs)" and e1H: "highest_tp e1 = ?H" by blast
          have e1xs: "e1 \<in> set xs"
          proof (cases "e1 = sat")
            case True
            hence "highest_tp sat = ?H" using e1H by simp
            with kH ki have False by linarith
            thus ?thesis ..
          next
            case False thus ?thesis using e1in by simp
          qed
          have e1_above: "k < lowest_tp e1" using nogap e1in e1H kH by force
          have "lowest_tp e1 \<le> seq sat + 1" using cb[OF e1xs] by blast
          hence "k \<le> seq sat" using e1_above by linarith
          hence "k \<in> {highest_tp sat+1..seq sat}" using ki by simp
          with eb[OF insertI1] have "(proj v,k)\<in>ooov\<alpha>" by blast
          thus ?thesis by simp
        qed
      qed
    qed
    show "\<forall>k\<in>{?H+1..?S}. (proj v,k) \<in> ooov\<alpha>"
    proof
      fix k assume kin: "k \<in> {?H+1..?S}"
      hence kH: "?H < k" and kS: "k \<le> ?S" by auto
      have "\<exists>es\<in>insert sat (set xs). seq es = ?S"
        using fold_max_in[of seq xs "seq sat"] by auto
      then obtain es where esin: "es\<in>insert sat (set xs)" and esS: "seq es = ?S" by blast
      have "highest_tp es \<le> ?H"
      proof (cases "es = sat")
        case True thus ?thesis using fold_max_ge_base[of "highest_tp sat" "map highest_tp xs"] by simp
      next
        case False
        hence esx: "es\<in>set xs" using esin by simp
        show ?thesis using fold_max_ge_elem[OF esx, of highest_tp "highest_tp sat"] by simp
      qed
      hence "highest_tp es < k" using kH by linarith
      moreover have "k \<le> seq es" using kS esS by simp
      ultimately have "k \<in> {highest_tp es+1..seq es}" by simp
      with eb[OF esin] show "(proj v,k)\<in>ooov\<alpha>" by blast
    qed
  qed
  have contig: "{?LO..?HO} \<subseteq> (\<Union>e\<in>insert sat (set xs). {lowest_out e..highest_out e})"
  proof
    fix q assume "q \<in> {?LO..?HO}"
    hence qlo: "?LO \<le> q" and qho: "q \<le> ?HO" by auto
    show "q \<in> (\<Union>e\<in>insert sat (set xs). {lowest_out e..highest_out e})"
    proof (cases "q < lowest_out sat")
      case True
      from fold_min_map_le_cases[OF qlo] have "lowest_out sat \<le> q \<or> (\<exists>x\<in>set xs. lowest_out x \<le> q)" .
      with True obtain x where xin: "x\<in>set xs" and lx: "lowest_out x \<le> q" by auto
      have "lowest_out sat \<le> highest_out x + 1" using cb[OF xin] by blast
      hence "q \<le> highest_out x" using True by linarith
      with lx have "q \<in> {lowest_out x..highest_out x}" by simp
      with xin show ?thesis by blast
    next
      case False
      show ?thesis
      proof (cases "q \<le> highest_out sat")
        case True
        hence "q \<in> {lowest_out sat..highest_out sat}" using False by simp
        thus ?thesis by blast
      next
        case False
        from le_fold_max_map_cases[OF qho] have "q \<le> highest_out sat \<or> (\<exists>x\<in>set xs. q \<le> highest_out x)" .
        with False obtain x where xin: "x\<in>set xs" and hx: "q \<le> highest_out x" by auto
        have "lowest_out x \<le> highest_out sat + 1" using cb[OF xin] by blast
        hence "lowest_out x \<le> q" using False by linarith
        with hx have "q \<in> {lowest_out x..highest_out x}" by simp
        with xin show ?thesis by blast
      qed
    qed
  qed
  have out_sub: "\<forall>q\<in>{?LO..?HO}. \<exists>j. (v,q,j) \<in> SEQ proj ooov\<alpha> B \<and> ?L \<le> j \<and> j \<le> ?H \<and> tp_qualifies I obs j q"
  proof
    fix q assume "q \<in> {?LO..?HO}"
    with contig obtain e where ein: "e\<in>insert sat (set xs)" and qe: "q\<in>{lowest_out e..highest_out e}" by blast
    have wfe: "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> B v e" using wf_sat wf_xs ein by blast
    from wf_Sat'_range_reachable[OF wfe qe] obtain j where j1: "(v,q,j)\<in>SEQ proj ooov\<alpha> B"
       and j2: "lowest_tp e\<le>j" and j3: "j\<le>highest_tp e" and j4: "tp_qualifies I obs j q" by auto
    have "?L \<le> j" using fmin_le[where f=lowest_tp, OF ein] j2 by linarith
    moreover have "j \<le> ?H" using fmax_ge[where f=highest_tp, OF ein] j3 by linarith
    ultimately show "\<exists>j. (v,q,j)\<in>SEQ proj ooov\<alpha> B \<and> ?L\<le>j \<and> j\<le>?H \<and> tp_qualifies I obs j q" using j1 j4 by blast
  qed
  have out_alive: "\<forall>q j. (v,q,j) \<in> SEQ proj ooov\<alpha> B \<and> ?L\<le>j \<and> j\<le>?H \<and> tp_qualifies I obs j q \<and> alive_tp fr I obs j
                        \<longrightarrow> q \<in> {?LO..?HO}"
  proof (intro allI impI, elim conjE)
    fix q j assume j1: "(v,q,j)\<in>SEQ proj ooov\<alpha> B" and jL: "?L\<le>j" and jH: "j\<le>?H"
       and j4: "tp_qualifies I obs j q" and aj: "alive_tp fr I obs j"
    have "\<exists>e\<in>insert sat (set xs). lowest_tp e \<le> j \<and> j \<le> highest_tp e" using cover jL jH j1 j4 aj by blast
    then obtain e where ein: "e\<in>insert sat (set xs)" and ej1: "lowest_tp e\<le>j" and ej2: "j\<le>highest_tp e" by blast
    have wfe: "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> B v e" using wf_sat wf_xs ein by blast
    have "q \<in> {lowest_out e..highest_out e}" using wf_Sat'_alive_in_range[OF wfe j1 ej1 ej2 j4 aj] .
    hence "lowest_out e \<le> q" and "q \<le> highest_out e" by auto
    moreover have "?LO \<le> lowest_out e" using fmin_le[where f=lowest_out, OF ein] by simp
    moreover have "highest_out e \<le> ?HO" using fmax_ge[where f=highest_out, OF ein] by simp
    ultimately show "q \<in> {?LO..?HO}" by simp
  qed
  have rs: "\<forall>tp i. ?L \<le> tp \<and> tp \<le> ?H \<and> tp \<le> i \<and> tp_qualifies I obs tp i
                  \<and> (\<forall>k\<in>{tp+1..<i+1}. (proj v,k)\<in>ooov\<alpha>) \<and> alive_tp fr I obs tp
              \<longrightarrow> ?LO \<le> i \<and> i \<le> ?HO"
  proof (intro allI impI, elim conjE)
    fix tp q
    assume tlo: "?L \<le> tp" and thi: "tp \<le> ?H" and tq: "tp \<le> q"
       and ir: "tp_qualifies I obs tp q"
       and al: "\<forall>k\<in>{tp+1..<q+1}. (proj v,k)\<in>ooov\<alpha>"
       and atp: "alive_tp fr I obs tp"
    show "?LO \<le> q \<and> q \<le> ?HO"
    proof (cases "\<exists>e\<in>insert sat (set xs). lowest_tp e \<le> tp \<and> tp \<le> highest_tp e")
      case True
      then obtain e where ein: "e\<in>insert sat (set xs)" and et1: "lowest_tp e\<le>tp" and et2: "tp\<le>highest_tp e" by auto
      have wfe: "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> B v e" using wf_sat wf_xs ein by blast
      have "lowest_out e \<le> q \<and> q \<le> highest_out e"
        using wf_Sat'_region_subsumes_alive[OF wfe et1 et2 tq ir al atp] .
      moreover have "?LO \<le> lowest_out e" using fmin_le[where f=lowest_out, OF ein] by simp
      moreover have "highest_out e \<le> ?HO" using fmax_ge[where f=highest_out, OF ein] by simp
      ultimately show ?thesis by simp
    next
      case False
      hence nogap: "\<forall>e\<in>insert sat (set xs). \<not>(lowest_tp e\<le>tp \<and> tp\<le>highest_tp e)" by blast
      show ?thesis
      proof (cases "tp < lowest_tp sat")
        case True
        have "\<exists>e0\<in>insert sat (set xs). lowest_tp e0 = ?L" using fold_min_in[of lowest_tp xs "lowest_tp sat"] by auto
        then obtain e0 where e0in: "e0\<in>insert sat (set xs)" and e0L: "lowest_tp e0 = ?L" by blast
        have e0xs: "e0 \<in> set xs"
        proof (cases "e0 = sat")
          case True hence "lowest_tp sat = ?L" using e0L by simp
          with tlo \<open>tp < lowest_tp sat\<close> have False by linarith
          thus ?thesis ..
        next
          case False thus ?thesis using e0in by simp
        qed
        have e0_below: "highest_tp e0 < tp" using nogap e0in e0L tlo by force
        have wfe0: "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> B v e0" using wf_xs e0xs by blast
        have ahe0: "alive_tp fr I obs (highest_tp e0)" using ahts e0in by blast
        have rch: "tp \<le> seq e0"
        proof - have "lowest_tp sat \<le> seq e0 + 1" using cb[OF e0xs] by blast
          thus ?thesis using \<open>tp < lowest_tp sat\<close> by linarith qed
        have seam: "lowest_out sat \<le> highest_out e0 + 1" using cb[OF e0xs] by blast
        have "(lowest_out e0 \<le> q \<and> q \<le> highest_out e0) \<or> (lowest_out sat \<le> q \<and> q \<le> highest_out sat)"
          using gap_subsume_dir'[OF wfe0 wf_sat wfobs
                  e0_below \<open>tp < lowest_tp sat\<close> rch seam tq ir al ahe0 atp] by blast
        then show ?thesis
        proof
          assume "lowest_out e0 \<le> q \<and> q \<le> highest_out e0"
          thus ?thesis using fmin_le[where f=lowest_out, OF e0in] fmax_ge[where f=highest_out, OF e0in] by simp
        next
          assume "lowest_out sat \<le> q \<and> q \<le> highest_out sat"
          thus ?thesis using fmin_le[where f=lowest_out, OF insertI1] fmax_ge[where f=highest_out, OF insertI1] by simp
        qed
      next
        case False
        have ti': "highest_tp sat < tp"
        proof -
          have "lowest_tp sat \<le> tp" using False by simp
          moreover have "\<not>(lowest_tp sat\<le>tp \<and> tp\<le>highest_tp sat)" using nogap by blast
          ultimately show ?thesis by auto
        qed
        have "\<exists>e1\<in>insert sat (set xs). highest_tp e1 = ?H" using fold_max_in[of highest_tp xs "highest_tp sat"] by auto
        then obtain e1 where e1in: "e1\<in>insert sat (set xs)" and e1H: "highest_tp e1 = ?H" by blast
        have e1xs: "e1 \<in> set xs"
        proof (cases "e1 = sat")
          case True hence "highest_tp sat = ?H" using e1H by simp
          with thi ti' have False by linarith
          thus ?thesis ..
        next
          case False thus ?thesis using e1in by simp
        qed
        have e1_above: "tp < lowest_tp e1" using nogap e1in e1H thi by force
        have wfe1: "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> B v e1" using wf_xs e1xs by blast
        have ahsat: "alive_tp fr I obs (highest_tp sat)" using ahts by blast
        have rch: "tp \<le> seq sat"
        proof - have "lowest_tp e1 \<le> seq sat + 1" using cb[OF e1xs] by blast
          thus ?thesis using e1_above by linarith qed
        have seam: "lowest_out e1 \<le> highest_out sat + 1" using cb[OF e1xs] by blast
        have "(lowest_out sat \<le> q \<and> q \<le> highest_out sat) \<or> (lowest_out e1 \<le> q \<and> q \<le> highest_out e1)"
          using gap_subsume_dir'[OF wf_sat wfe1 wfobs
                  ti' e1_above rch seam tq ir al ahsat atp] by blast
        then show ?thesis
        proof
          assume "lowest_out sat \<le> q \<and> q \<le> highest_out sat"
          thus ?thesis using fmin_le[where f=lowest_out, OF insertI1] fmax_ge[where f=highest_out, OF insertI1] by simp
        next
          assume "lowest_out e1 \<le> q \<and> q \<le> highest_out e1"
          thus ?thesis using fmin_le[where f=lowest_out, OF e1in] fmax_ge[where f=highest_out, OF e1in] by simp
        qed
      qed
    qed
  qed
  show ?thesis
    unfolding wf_Sat'_def
    using pre out_sub out_alive rs by (simp add: fL fH fLO fHO)
qed

lemma sorted_wrt_output_ordered':
  \<comment> \<open>wf_Sat' (alive) version of sorted_wrt_output_ordered (Temporal.2746).\<close>
  assumes "\<forall>x\<in>set xs. wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x"
      and "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) xs"
      and "\<not> overlap xs Temporal.Past"
      and "wf_obs_seq obs"
      and "\<forall>x\<in>set xs. alive_tp fr I obs (highest_tp x)"
  shows "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) xs"
  using assms
proof (induct xs rule: induct_list012)
  case 1 thus ?case by simp
next
  case (2 x) thus ?case by simp
next
  case (3 x y rest)
  have wfx: "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x" using "3.prems"(1) by simp
  have wfy: "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v y" using "3.prems"(1) by simp
  have reg: "highest_tp x < lowest_tp y" using "3.prems"(2) by simp
  have nc: "\<not> is_connected Temporal.Past x y" using "3.prems"(3) by simp
  have ahx: "alive_tp fr I obs (highest_tp x)" using "3.prems"(5) by simp
  have hoxloy: "highest_out x < lowest_out y"
    by (rule wf_Sat_region_output_order'[OF wfx wfy "3.prems"(4) reg nc ahx])
  have ih: "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) (y # rest)"
  proof (rule "3.hyps")
    show "\<forall>x\<in>set (y#rest). wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x" using "3.prems"(1) by simp
    show "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (y#rest)" using "3.prems"(2) by simp
    show "\<not> overlap (y#rest) Temporal.Past" using "3.prems"(3) by simp
    show "wf_obs_seq obs" using "3.prems"(4) .
    show "\<forall>x\<in>set (y#rest). alive_tp fr I obs (highest_tp x)" using "3.prems"(5) by simp
  qed
  have wfylh: "lowest_out y \<le> highest_out y" using wfy by (auto simp: wf_Sat'_def wf_Sat_pre_def)
  have "\<forall>w\<in>set (y#rest). highest_out x < lowest_out w"
  proof
    fix w assume "w \<in> set (y#rest)"
    then consider "w = y" | "w \<in> set rest" by auto
    thus "highest_out x < lowest_out w"
    proof cases
      case 1 thus ?thesis using hoxloy by simp
    next
      case 2
      have "highest_out y < lowest_out w" using ih 2 by auto
      thus ?thesis using hoxloy wfylh by simp
    qed
  qed
  with ih show ?case by simp
qed



lemma active_output_ordered':
  \<comment> \<open>the wf_Sats' active output-ordering conjunct from per-Sat wf_Sat'/sorted/\<not>overlap + alive_act over the SAME
     obs: wraps sorted_wrt_output_ordered', feeding alive_act_def for the highest_tp-alive premise.\<close>
  assumes "\<forall>s\<in>set A. wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s"
      and "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) A"
      and "\<not> overlap A Temporal.Past"
      and "wf_obs_seq obs"
      and "\<forall>s\<in>set A. alive_act fr I obs s"
  shows "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) A"
proof -
  have al: "\<forall>s\<in>set A. alive_tp fr I obs (highest_tp s)" using assms(5) by (simp add: alive_act_def)
  show ?thesis by (rule sorted_wrt_output_ordered'[OF assms(1) assms(2) assms(3) assms(4) al])
qed

lemma wf_Sats_insert_into_active_no_overlap_struct':
  \<comment> \<open>wf_Sat' (alive) version of wf_Sats_insert_into_active_no_overlap_struct (Temporal.2470): the no-connection
     insert.  Coverage-agnostic — bounds via wf_Sat_pre, sorted/nov purely structural; only swap wf_Sat\<rightarrow>wf_Sat'.\<close>
  assumes wf_act:    "\<forall>s\<in>set (active sats). wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s"
      and sorted_tp: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (active sats)"
      and nov:       "\<not> overlap (active sats) Temporal.Past"
      and wf_new:    "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v new_sat"
      and no_conn:   "\<forall>s \<in> set (active sats). \<not> is_connected Temporal.Past new_sat s
                                  \<and> \<not> is_connected Temporal.Past s new_sat"
      and disjoint_reg: "\<forall>s \<in> set (active sats). highest_tp new_sat < lowest_tp s
                                  \<or> highest_tp s < lowest_tp new_sat"
  shows "(\<forall>s\<in>set (sort_key highest_tp (active sats @ [new_sat])). wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s)
       \<and> sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (sort_key highest_tp (active sats @ [new_sat]))
       \<and> \<not> overlap (sort_key highest_tp (active sats @ [new_sat])) Temporal.Past"
proof -
  have bounds_active: "\<forall>s \<in> set (active sats). lowest_tp s \<le> highest_tp s"
    using wf_act by (auto simp: wf_Sat'_def wf_Sat_pre_def)
  have bounds_new: "lowest_tp new_sat \<le> highest_tp new_sat"
    using wf_new by (auto simp: wf_Sat'_def wf_Sat_pre_def)
  have htp_distinct: "\<forall>s \<in> set (active sats). highest_tp s \<noteq> highest_tp new_sat"
    using disjoint_reg bounds_active bounds_new by force
  have s_strict: "sorted_wrt (\<lambda>x y. highest_tp x < highest_tp y) (active sats)"
    using sorted_wrt_lt_implies_strict_highest[OF sorted_tp bounds_active] .
  have sort_eq: "sort_key highest_tp (active sats @ [new_sat]) = insort_key highest_tp new_sat (active sats)"
    using sort_key_snoc_distinct_strict[OF s_strict htp_distinct] .
  have set_eq: "set (sort_key highest_tp (active sats @ [new_sat])) = insert new_sat (set (active sats))" by simp
  have c1: "\<forall>s\<in>set (sort_key highest_tp (active sats @ [new_sat])). wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s"
    using wf_act wf_new set_eq by auto
  have c2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (sort_key highest_tp (active sats @ [new_sat]))"
    unfolding sort_eq using sorted_wrt_lt_insort_key_highest[OF sorted_tp disjoint_reg bounds_new bounds_active] .
  have c4: "\<not> overlap (sort_key highest_tp (active sats @ [new_sat])) Temporal.Past"
    unfolding sort_eq using not_overlap_insort_key[OF nov no_conn] .
  show ?thesis using c1 c2 c4 by blast
qed

lemma conn_band':
  assumes nw: "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v nw"
      and x:  "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x"
      and c:  "is_connected Temporal.Past nw x \<or> is_connected Temporal.Past x nw"
  shows "lowest_out x \<le> highest_out nw + 1 \<and> lowest_out nw \<le> highest_out x + 1"
proof -
  have pnw: "lowest_tp nw \<le> lowest_out nw" "highest_out nw \<le> seq nw" "lowest_tp nw \<le> seq nw" "lowest_out nw \<le> highest_out nw"
    using nw by (auto simp: wf_Sat'_def wf_Sat_pre_def)
  have px: "lowest_tp x \<le> lowest_out x" "highest_out x \<le> seq x" "lowest_tp x \<le> seq x" "lowest_out x \<le> highest_out x"
    using x by (auto simp: wf_Sat'_def wf_Sat_pre_def)
  consider "lowest_out nw \<le> highest_out x \<and> lowest_out x \<le> highest_out nw + 1"
         | "lowest_out x \<le> highest_out nw \<and> lowest_out nw \<le> highest_out x + 1"
    using c is_connected_eq_output_overlap_pre[OF pnw(1) pnw(2) pnw(3) pnw(4) px(1) px(2) px(3) px(4)]
           is_connected_eq_output_overlap_pre[OF px(1) px(2) px(3) px(4) pnw(1) pnw(2) pnw(3) pnw(4)] by auto
  thus ?thesis by cases linarith+
qed

lemma nonconn_dichotomy':
  assumes nw: "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v nw"
      and x:  "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x"
      and nc: "\<not> (is_connected Temporal.Past nw x \<or> is_connected Temporal.Past x nw)"
  shows "highest_out x + 1 < lowest_out nw \<or> highest_out nw + 1 < lowest_out x"
proof (rule ccontr)
  assume "\<not> (highest_out x + 1 < lowest_out nw \<or> highest_out nw + 1 < lowest_out x)"
  hence A: "lowest_out nw \<le> highest_out x + 1" and B: "lowest_out x \<le> highest_out nw + 1" by auto
  have pnw: "lowest_tp nw \<le> lowest_out nw" "highest_out nw \<le> seq nw" "lowest_tp nw \<le> seq nw" "lowest_out nw \<le> highest_out nw"
    using nw by (auto simp: wf_Sat'_def wf_Sat_pre_def)
  have px: "lowest_tp x \<le> lowest_out x" "highest_out x \<le> seq x" "lowest_tp x \<le> seq x" "lowest_out x \<le> highest_out x"
    using x by (auto simp: wf_Sat'_def wf_Sat_pre_def)
  have b1: "lowest_out nw \<le> highest_out nw" using pnw(4) .
  have b2: "lowest_out x \<le> highest_out x" using px(4) .
  have "is_connected Temporal.Past nw x \<or> is_connected Temporal.Past x nw"
  proof (cases "lowest_out nw \<le> highest_out x")
    case True
    hence "is_connected Temporal.Past nw x" using B is_connected_eq_output_overlap_pre[OF pnw(1) pnw(2) pnw(3) pnw(4) px(1) px(2) px(3) px(4)] by simp
    thus ?thesis ..
  next
    case False
    hence "lowest_out x \<le> highest_out nw" using A b1 b2 by linarith
    hence "is_connected Temporal.Past x nw" using A is_connected_eq_output_overlap_pre[OF px(1) px(2) px(3) px(4) pnw(1) pnw(2) pnw(3) pnw(4)] by simp
    thus ?thesis ..
  qed
  with nc show False by simp
qed

lemma conn_false_stays_right':
  assumes wfall: "\<forall>x\<in>set (a#b#cs). wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x"
      and wfnw:  "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v nw"
      and sord:  "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) (a#b#cs)"
      and ca:    "is_connected Temporal.Past nw a \<or> is_connected Temporal.Past a nw"
      and ncb:   "\<not> (is_connected Temporal.Past nw b \<or> is_connected Temporal.Past b nw)"
  shows "\<forall>c\<in>set (b#cs). \<not> (is_connected Temporal.Past nw c \<or> is_connected Temporal.Past c nw)"
proof
  fix c assume cin: "c \<in> set (b#cs)"
  have wfa: "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v a" using wfall by simp
  have wfb: "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v b" using wfall by simp
  have wfc: "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v c" using wfall cin by auto
  have lob: "lowest_out b \<le> highest_out b" using wfb by (auto simp: wf_Sat'_def wf_Sat_pre_def)
  have hoa_lob: "highest_out a < lowest_out b" using sord by simp
  have nwa: "lowest_out nw \<le> highest_out a + 1" using conn_band'[OF wfnw wfa ca] by simp
  have nwb: "highest_out nw + 1 < lowest_out b"
  proof -
    from nonconn_dichotomy'[OF wfnw wfb ncb]
    have "highest_out b + 1 < lowest_out nw \<or> highest_out nw + 1 < lowest_out b" .
    moreover have "\<not> (highest_out b + 1 < lowest_out nw)" using nwa hoa_lob lob by linarith
    ultimately show ?thesis by blast
  qed
  have lobc: "lowest_out b \<le> lowest_out c"
  proof (cases "c = b")
    case True thus ?thesis by simp
  next
    case False
    hence "c \<in> set cs" using cin by simp
    hence "highest_out b < lowest_out c" using sord by auto
    thus ?thesis using lob by simp
  qed
  show "\<not> (is_connected Temporal.Past nw c \<or> is_connected Temporal.Past c nw)"
  proof
    assume "is_connected Temporal.Past nw c \<or> is_connected Temporal.Past c nw"
    from conn_band'[OF wfnw wfc this] have "lowest_out c \<le> highest_out nw + 1" by simp
    with nwb lobc show False by linarith
  qed
qed

lemma wf_Sat_output_region_order':
  assumes wfA: "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v A"
      and wfB: "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v B"
      and wfobs: "wf_obs_seq obs"
      and disj: "highest_tp A < lowest_tp B \<or> highest_tp B < lowest_tp A"
      and out:  "highest_out A < lowest_out B"
      and ahB:  "alive_tp fr I obs (highest_tp B)"
  shows "highest_tp A < lowest_tp B"
proof -
  have prA: "lowest_tp A \<le> lowest_out A" "highest_out A \<le> seq A" "lowest_tp A \<le> seq A" "lowest_out A \<le> highest_out A"
    using wfA by (auto simp: wf_Sat'_def wf_Sat_pre_def)
  have prB: "lowest_tp B \<le> lowest_out B" "highest_out B \<le> seq B" "lowest_tp B \<le> seq B" "lowest_out B \<le> highest_out B"
    using wfB by (auto simp: wf_Sat'_def wf_Sat_pre_def)
  have ncBA: "\<not> is_connected Temporal.Past B A"
    using is_connected_eq_output_overlap_pre[OF prB(1) prB(2) prB(3) prB(4) prA(1) prA(2) prA(3) prA(4)] out by simp
  show ?thesis
  proof (rule ccontr)
    assume "\<not> highest_tp A < lowest_tp B"
    with disj have rba: "highest_tp B < lowest_tp A" by simp
    from wf_Sat_region_output_order'[OF wfB wfA wfobs rba ncBA ahB]
    have "highest_out B < lowest_out A" .
    moreover have "lowest_out B \<le> highest_out B" using prB(4) .
    moreover have "lowest_out A \<le> highest_out A" using prA(4) .
    ultimately show False using out by linarith
  qed
qed

lemma wf_Sat_region_overlap_imp_connected':
  \<comment> \<open>wf_Sat' (alive) version of wf_Sat_region_overlap_imp_connected (Temporal.5551): tp-overlapping sats are
     connected.  The bouteq \<Longleftarrow> step (highest_out a \<in> b's range) uses the alive in-range direction at highest_tp a,
     alive via aha (the per-component alive_act).\<close>
  assumes wf1: "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s1"
      and wf2: "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s2"
      and eok1: "sat_endpoints_ok I obs s1"
      and eok2: "sat_endpoints_ok I obs s2"
      and reg:  "\<not> (highest_tp s1 < lowest_tp s2 \<or> highest_tp s2 < lowest_tp s1)"
      and wfobs: "wf_obs_seq obs"
      and ah1:  "alive_tp fr I obs (highest_tp s1)"
      and ah2:  "alive_tp fr I obs (highest_tp s2)"
  shows "is_connected Temporal.Past s1 s2 \<or> is_connected Temporal.Past s2 s1"
proof -
  have key: "\<And>a b. wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v a \<Longrightarrow>
                   wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v b \<Longrightarrow>
                   sat_endpoints_ok I obs a \<Longrightarrow>
                   highest_tp a \<le> highest_tp b \<Longrightarrow> lowest_tp b \<le> highest_tp a \<Longrightarrow>
                   alive_tp fr I obs (highest_tp a) \<Longrightarrow>
                   is_connected Temporal.Past a b"
  proof -
    fix a b
    assume wfa: "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v a"
       and wfb: "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v b"
       and eoka: "sat_endpoints_ok I obs a"
       and tabh: "highest_tp a \<le> highest_tp b"
       and tlbh: "lowest_tp b \<le> highest_tp a"
       and aha: "alive_tp fr I obs (highest_tp a)"
    from eoka obtain a1 b1 a2 b2 :: nat where
        apx: "qual_band I obs (highest_tp a) (Ranges.Range (lowest_tp a) (seq a)) = Ranges.Range a2 b2"
      and hoa: "highest_out a = min b2 (seq a)"
      and a2le: "a2 \<le> highest_out a"
      unfolding sat_endpoints_ok_def by blast
    have ht\<beta>: "(v, highest_tp a) \<in> ooov\<beta>"
     and run: "\<forall>i\<in>{highest_tp a + 1..seq a}. (proj v, i) \<in> ooov\<alpha>"
     and hoge: "highest_tp a \<le> highest_out a"
     and hole: "highest_out a \<le> seq a"
     and loahoa: "lowest_out a \<le> highest_out a"
      using wfa by (auto simp: wf_Sat'_def wf_Sat_pre_def)
    have seqmem: "(v, highest_out a, highest_tp a) \<in> SEQ proj ooov\<alpha> ooov\<beta>"
      unfolding SEQ_def using ht\<beta> hoge run hole by auto
    have ab2: "a2 \<le> b2" using qual_band_le[OF apx] .
    have b2mem: "in_range b2 (qual_band I obs (highest_tp a) (Ranges.Range (lowest_tp a) (seq a)))"
      using apx ab2 by (simp add: in_range_def)
    have b2q: "tp_qualifies I obs (highest_tp a) b2" and b2le: "b2 \<le> seq a"
      using qual_band_in_range[OF wfobs] b2mem by (auto simp: in_range_def)
    have tq: "tp_qualifies I obs (highest_tp a) (highest_out a)"
      using hoa b2le b2q by simp
    have hoin: "highest_out a \<in> {lowest_out b..highest_out b}"
      using wf_Sat'_alive_in_range[OF wfb seqmem tlbh tabh tq aha] .
    have pa: "lowest_tp a \<le> lowest_out a" "highest_out a \<le> seq a" "lowest_tp a \<le> seq a" "lowest_out a \<le> highest_out a"
      using wfa by (auto simp: wf_Sat'_def wf_Sat_pre_def)
    have pb: "lowest_tp b \<le> lowest_out b" "highest_out b \<le> seq b" "lowest_tp b \<le> seq b" "lowest_out b \<le> highest_out b"
      using wfb by (auto simp: wf_Sat'_def wf_Sat_pre_def)
    have "lowest_out a \<le> highest_out b \<and> lowest_out b \<le> highest_out a + 1"
      using hoin loahoa by auto
    thus "is_connected Temporal.Past a b"
      using is_connected_eq_output_overlap_pre[OF pa(1) pa(2) pa(3) pa(4) pb(1) pb(2) pb(3) pb(4)] by simp
  qed
  from reg have r1: "lowest_tp s2 \<le> highest_tp s1" and r2: "lowest_tp s1 \<le> highest_tp s2" by auto
  show ?thesis
  proof (cases "highest_tp s1 \<le> highest_tp s2")
    case True
    from key[OF wf1 wf2 eok1 True r1 ah1] show ?thesis by simp
  next
    case False
    hence "highest_tp s2 \<le> highest_tp s1" by simp
    from key[OF wf2 wf1 eok2 this r2 ah2] show ?thesis by simp
  qed
qed

lemma merge_block_region_sep':
  \<comment> \<open>wf_Sat' (alive) version of merge_block_region_sep (Temporal.6111): pre-block left of cc, post-block right of cc.
     Same structural argument; each full-wf sub-lemma \<rightarrow> its ' analog (sorted/gap need aht; region/output-order need ah_new / per-elem alive from aht).\<close>
  assumes wf_act:    "\<forall>s\<in>set (active sats). wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s"
      and sorted_tp: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (active sats)"
      and nov:       "\<not> overlap (active sats) Temporal.Past"
      and wf_new:    "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v new_sat"
      and wfobs:     "wf_obs_seq obs"
      and conn_ex:   "\<exists>s\<in>set (active sats). is_connected Temporal.Past new_sat s \<or> is_connected Temporal.Past s new_sat"
      and eok_new:   "sat_endpoints_ok I obs new_sat"
      and eok_act:   "\<forall>s\<in>set (active sats). sat_endpoints_ok I obs s"
      and aht:       "\<forall>s\<in>set (active sats). alive_tp fr I obs (highest_tp s)"
      and ah_new:    "alive_tp fr I obs (highest_tp new_sat)"
  shows "(\<forall>x\<in>set (map snd (takeWhile (\<lambda>(b,s). \<not>b) (zip (map (\<lambda>sa. is_connected Temporal.Past new_sat sa \<or> is_connected Temporal.Past sa new_sat) (active sats)) (active sats)))).
            highest_tp x < lowest_tp (fst (chain_merge Temporal.Past new_sat (map snd (takeWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip (map (\<lambda>sa. is_connected Temporal.Past new_sat sa \<or> is_connected Temporal.Past sa new_sat) (active sats)) (active sats))))) [])))
       \<and> (\<forall>y\<in>set (map snd (dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip (map (\<lambda>sa. is_connected Temporal.Past new_sat sa \<or> is_connected Temporal.Past sa new_sat) (active sats)) (active sats))))).
            highest_tp (fst (chain_merge Temporal.Past new_sat (map snd (takeWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip (map (\<lambda>sa. is_connected Temporal.Past new_sat sa \<or> is_connected Temporal.Past sa new_sat) (active sats)) (active sats))))) [])) < lowest_tp y)"
proof -
  let ?conn = "map (\<lambda>sa. is_connected Temporal.Past new_sat sa \<or> is_connected Temporal.Past sa new_sat) (active sats)"
  let ?z = "zip ?conn (active sats)"
  let ?pre  = "map snd (takeWhile (\<lambda>(b,s). \<not>b) ?z)"
  let ?mid  = "map snd (takeWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) ?z))"
  let ?post = "map snd (dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) ?z))"
  let ?cc   = "fst (chain_merge Temporal.Past new_sat ?mid [])"
  have split: "?pre @ ?mid @ ?post = active sats" using active_split3[of ?conn "active sats"] by simp
  have active_eq: "active sats = ?pre @ ?mid @ ?post" using split by simp
  have seteq: "set (active sats) = set ?pre \<union> set ?mid \<union> set ?post" by (metis active_eq append.assoc set_append)
  have wf_pre: "\<forall>x\<in>set ?pre. wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x" using wf_act seteq by auto
  have wf_mid: "\<forall>x\<in>set ?mid. wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x" using wf_act seteq by auto
  have wf_post: "\<forall>x\<in>set ?post. wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x" using wf_act seteq by auto
  have sorted_out: "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) (active sats)"
    by (rule sorted_wrt_output_ordered'[OF wf_act sorted_tp nov wfobs aht])
  have gap_out: "sorted_wrt (\<lambda>x y. Suc (highest_out x) < lowest_out y) (active sats)"
    by (rule active_output_gap'[OF wf_act sorted_tp nov wfobs aht])
  have mid_conn: "\<forall>m\<in>set ?mid. is_connected Temporal.Past new_sat m \<or> is_connected Temporal.Past m new_sat"
  proof
    fix m assume "m \<in> set ?mid"
    then obtain b where bm: "(b,m) \<in> set (takeWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) ?z))" by auto
    from set_takeWhileD[OF bm] have bt: "b" and ind: "(b,m) \<in> set (dropWhile (\<lambda>(b,s). \<not>b) ?z)" by auto
    from ind set_dropWhile_subset have "(b,m) \<in> set ?z" by fast
    then have "b = (is_connected Temporal.Past new_sat m \<or> is_connected Temporal.Past m new_sat)" by (rule in_zip_map_self)
    with bt show "is_connected Temporal.Past new_sat m \<or> is_connected Temporal.Past m new_sat" by simp
  qed
  have mid_ne: "?mid \<noteq> []"
  proof (rule takeWhile_mid_ne)
    show "length ?conn = length (active sats)" by simp
    show "\<exists>b\<in>set ?conn. b" using conn_ex by auto
  qed
  have cc_lt: "lowest_tp ?cc = fold min (map lowest_tp ?mid) (lowest_tp new_sat)" by (rule chain_merge_lowest_tp)
  have cc_ht: "highest_tp ?cc = fold max (map highest_tp ?mid) (highest_tp new_sat)" by (rule chain_merge_highest_tp)
  have sorted_tp': "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (?pre @ ?mid @ ?post)" unfolding split by (rule sorted_tp)
  have sorted_out': "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) (?pre @ ?mid @ ?post)" unfolding split by (rule sorted_out)
  have gap_out': "sorted_wrt (\<lambda>x y. Suc (highest_out x) < lowest_out y) (?pre @ ?mid @ ?post)" unfolding split by (rule gap_out)
  have tp_pre_mid: "\<forall>x\<in>set ?pre. \<forall>m\<in>set ?mid. highest_tp x < lowest_tp m" using sorted_tp' by (auto simp: sorted_wrt_append)
  have tp_mid_post: "\<forall>m\<in>set ?mid. \<forall>y\<in>set ?post. highest_tp m < lowest_tp y" using sorted_tp' by (auto simp: sorted_wrt_append)
  have gap_pre_mid: "\<forall>x\<in>set ?pre. \<forall>m\<in>set ?mid. Suc (highest_out x) < lowest_out m" using gap_out' by (auto simp: sorted_wrt_append)
  have gap_mid_post: "\<forall>m\<in>set ?mid. \<forall>y\<in>set ?post. Suc (highest_out m) < lowest_out y" using gap_out' by (auto simp: sorted_wrt_append)
  have pre_nonconn: "\<forall>x\<in>set ?pre. \<not> (is_connected Temporal.Past new_sat x \<or> is_connected Temporal.Past x new_sat)"
  proof
    fix x assume "x \<in> set ?pre"
    then obtain b where bx: "(b,x) \<in> set (takeWhile (\<lambda>(b,s). \<not>b) ?z)" by auto
    from set_takeWhileD[OF bx] have bf: "\<not>b" and inz: "(b,x) \<in> set ?z" by auto
    from inz have "b = (is_connected Temporal.Past new_sat x \<or> is_connected Temporal.Past x new_sat)" by (rule in_zip_map_self)
    with bf show "\<not> (is_connected Temporal.Past new_sat x \<or> is_connected Temporal.Past x new_sat)" by simp
  qed
  have post_nonconn: "\<forall>y\<in>set ?post. \<not> (is_connected Temporal.Past new_sat y \<or> is_connected Temporal.Past y new_sat)"
  proof (cases "?post = []")
    case True show ?thesis by (simp add: True)
  next
    case False
    have Dne: "dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) ?z) \<noteq> []" using False by auto
    obtain bh sh ys where dwc: "dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) ?z) = (bh, sh) # ys"
      using Dne by (cases "dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) ?z)") auto
    from dwc have "\<not> (\<lambda>(b::bool,s::Sat). b) (bh, sh)" by (metis (no_types, lifting) dropWhile_eq_Cons_conv)
    hence bhF: "\<not> bh" by simp
    have hd_in: "(bh, sh) \<in> set ?z"
    proof -
      have "(bh,sh) \<in> set (dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) ?z))" using dwc by simp
      thus ?thesis using set_dropWhile_subset by (meson subset_iff)
    qed
    from hd_in have "bh = (is_connected Temporal.Past new_sat sh \<or> is_connected Temporal.Past sh new_sat)" by (rule in_zip_map_self)
    with bhF have ncb: "\<not> (is_connected Temporal.Past new_sat sh \<or> is_connected Temporal.Past sh new_sat)" by simp
    have post_cons: "?post = sh # map snd ys" using dwc by simp
    have lm_in: "last ?mid \<in> set ?mid" by (rule last_in_set[OF mid_ne])
    have ca: "is_connected Temporal.Past new_sat (last ?mid) \<or> is_connected Temporal.Past (last ?mid) new_sat" using mid_conn lm_in by blast
    have wf_lmpost: "\<forall>x\<in>set ((last ?mid) # ?post). wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x" using wf_mid wf_post lm_in by auto
    have sordM: "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) (?mid @ ?post)" using sorted_out' by (auto simp: sorted_wrt_append)
    have sord_lmpost: "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) ((last ?mid) # ?post)"
    proof -
      from sordM have sP: "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) ?post"
        and mp: "\<forall>m\<in>set ?mid. \<forall>y\<in>set ?post. highest_out m < lowest_out y" by (auto simp: sorted_wrt_append)
      have "\<forall>y\<in>set ?post. highest_out (last ?mid) < lowest_out y" using mp lm_in by blast
      with sP show ?thesis by simp
    qed
    have "\<forall>c\<in>set (sh # map snd ys). \<not> (is_connected Temporal.Past new_sat c \<or> is_connected Temporal.Past c new_sat)"
    proof (rule conn_false_stays_right')
      show "\<forall>x\<in>set ((last ?mid) # sh # map snd ys). wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x" using wf_lmpost post_cons by simp
      show "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v new_sat" by (rule wf_new)
      show "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) ((last ?mid) # sh # map snd ys)" using sord_lmpost post_cons by simp
      show "is_connected Temporal.Past new_sat (last ?mid) \<or> is_connected Temporal.Past (last ?mid) new_sat" by (rule ca)
      show "\<not> (is_connected Temporal.Past new_sat sh \<or> is_connected Temporal.Past sh new_sat)" by (rule ncb)
    qed
    thus ?thesis using post_cons by simp
  qed
  have hd_in_mid: "hd ?mid \<in> set ?mid" by (rule hd_in_set[OF mid_ne])
  have last_in_mid: "last ?mid \<in> set ?mid" by (rule last_in_set[OF mid_ne])
  have cl_out: "\<forall>x\<in>set ?pre. highest_out x + 1 < lowest_out new_sat"
  proof
    fix x assume xpre: "x \<in> set ?pre"
    have wfx: "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x" using wf_pre xpre by blast
    have ncx: "\<not> (is_connected Temporal.Past new_sat x \<or> is_connected Temporal.Past x new_sat)" using pre_nonconn xpre by blast
    have wfm: "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v (hd ?mid)" using wf_mid hd_in_mid by blast
    have cm: "is_connected Temporal.Past new_sat (hd ?mid) \<or> is_connected Temporal.Past (hd ?mid) new_sat" using mid_conn hd_in_mid by blast
    have loxhox: "lowest_out x \<le> highest_out x" using wfx by (auto simp: wf_Sat'_def wf_Sat_pre_def)
    from conn_band'[OF wf_new wfm cm] have m_le: "lowest_out (hd ?mid) \<le> highest_out new_sat + 1" by blast
    have gxm: "Suc (highest_out x) < lowest_out (hd ?mid)" using gap_pre_mid xpre hd_in_mid by blast
    from nonconn_dichotomy'[OF wf_new wfx ncx]
    have "highest_out x + 1 < lowest_out new_sat \<or> highest_out new_sat + 1 < lowest_out x" .
    moreover have "\<not> (highest_out new_sat + 1 < lowest_out x)" using loxhox m_le gxm by linarith
    ultimately show "highest_out x + 1 < lowest_out new_sat" by auto
  qed
  have cl_tp: "\<forall>x\<in>set ?pre. highest_tp x < lowest_tp new_sat"
  proof
    fix x assume xpre: "x \<in> set ?pre"
    have wfx: "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x" using wf_pre xpre by blast
    have xact: "x \<in> set (active sats)" using xpre seteq by blast
    have ahx: "alive_tp fr I obs (highest_tp x)" using aht xact by blast
    have "highest_out x + 1 < lowest_out new_sat" using cl_out xpre by blast
    hence outx: "highest_out x < lowest_out new_sat" by linarith
    have eokx: "sat_endpoints_ok I obs x" using eok_act xact by blast
    have ncx: "\<not> (is_connected Temporal.Past new_sat x \<or> is_connected Temporal.Past x new_sat)" using pre_nonconn xpre by blast
    have disjx: "highest_tp x < lowest_tp new_sat \<or> highest_tp new_sat < lowest_tp x"
    proof (rule ccontr)
      assume "\<not> (highest_tp x < lowest_tp new_sat \<or> highest_tp new_sat < lowest_tp x)"
      hence reg: "\<not> (highest_tp new_sat < lowest_tp x \<or> highest_tp x < lowest_tp new_sat)" by auto
      from wf_Sat_region_overlap_imp_connected'[OF wf_new wfx eok_new eokx reg wfobs ah_new ahx]
      have "is_connected Temporal.Past new_sat x \<or> is_connected Temporal.Past x new_sat" .
      with ncx show False by blast
    qed
    show "highest_tp x < lowest_tp new_sat"
      by (rule wf_Sat_output_region_order'[OF wfx wf_new wfobs disjx outx ah_new])
  qed
  have cr_out: "\<forall>y\<in>set ?post. highest_out new_sat + 1 < lowest_out y"
  proof
    fix y assume ypost: "y \<in> set ?post"
    have wfy: "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v y" using wf_post ypost by blast
    have ncy: "\<not> (is_connected Temporal.Past new_sat y \<or> is_connected Temporal.Past y new_sat)" using post_nonconn ypost by blast
    have wfm: "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v (last ?mid)" using wf_mid last_in_mid by blast
    have cm: "is_connected Temporal.Past new_sat (last ?mid) \<or> is_connected Temporal.Past (last ?mid) new_sat" using mid_conn last_in_mid by blast
    have loyhoy: "lowest_out y \<le> highest_out y" using wfy by (auto simp: wf_Sat'_def wf_Sat_pre_def)
    from conn_band'[OF wf_new wfm cm] have m_le: "lowest_out new_sat \<le> highest_out (last ?mid) + 1" by blast
    have gmy: "Suc (highest_out (last ?mid)) < lowest_out y" using gap_mid_post last_in_mid ypost by blast
    from nonconn_dichotomy'[OF wf_new wfy ncy]
    have "highest_out y + 1 < lowest_out new_sat \<or> highest_out new_sat + 1 < lowest_out y" .
    moreover have "\<not> (highest_out y + 1 < lowest_out new_sat)" using loyhoy m_le gmy by linarith
    ultimately show "highest_out new_sat + 1 < lowest_out y" by blast
  qed
  have cr_tp: "\<forall>y\<in>set ?post. highest_tp new_sat < lowest_tp y"
  proof
    fix y assume ypost: "y \<in> set ?post"
    have wfy: "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v y" using wf_post ypost by blast
    have yact: "y \<in> set (active sats)" using ypost seteq by blast
    have ahy: "alive_tp fr I obs (highest_tp y)" using aht yact by blast
    have "highest_out new_sat + 1 < lowest_out y" using cr_out ypost by blast
    hence outy: "highest_out new_sat < lowest_out y" by linarith
    have eoky: "sat_endpoints_ok I obs y" using eok_act yact by blast
    have ncy: "\<not> (is_connected Temporal.Past new_sat y \<or> is_connected Temporal.Past y new_sat)" using post_nonconn ypost by blast
    have disjy: "highest_tp new_sat < lowest_tp y \<or> highest_tp y < lowest_tp new_sat"
    proof (rule ccontr)
      assume "\<not> (highest_tp new_sat < lowest_tp y \<or> highest_tp y < lowest_tp new_sat)"
      hence reg: "\<not> (highest_tp new_sat < lowest_tp y \<or> highest_tp y < lowest_tp new_sat)" by auto
      from wf_Sat_region_overlap_imp_connected'[OF wf_new wfy eok_new eoky reg wfobs ah_new ahy]
      have "is_connected Temporal.Past new_sat y \<or> is_connected Temporal.Past y new_sat" .
      with ncy show False by blast
    qed
    show "highest_tp new_sat < lowest_tp y"
      by (rule wf_Sat_output_region_order'[OF wf_new wfy wfobs disjy outy ahy])
  qed
  have pre_cc: "\<forall>x\<in>set ?pre. highest_tp x < lowest_tp ?cc"
  proof
    fix x assume xpre: "x \<in> set ?pre"
    have "highest_tp x < lowest_tp new_sat" using cl_tp xpre by blast
    moreover have "\<forall>z\<in>set (map lowest_tp ?mid). highest_tp x < z" using tp_pre_mid xpre by auto
    ultimately have "highest_tp x < fold min (map lowest_tp ?mid) (lowest_tp new_sat)" by (simp add: less_fold_min_iff)
    thus "highest_tp x < lowest_tp ?cc" using cc_lt by simp
  qed
  have cc_post: "\<forall>y\<in>set ?post. highest_tp ?cc < lowest_tp y"
  proof
    fix y assume ypost: "y \<in> set ?post"
    have "highest_tp new_sat < lowest_tp y" using cr_tp ypost by blast
    moreover have "\<forall>z\<in>set (map highest_tp ?mid). z < lowest_tp y" using tp_mid_post ypost by auto
    ultimately have "fold max (map highest_tp ?mid) (highest_tp new_sat) < lowest_tp y" by (simp add: fold_max_less_iff)
    thus "highest_tp ?cc < lowest_tp y" using cc_ht by simp
  qed
  from pre_cc cc_post show ?thesis by blast
qed

lemma wf_Sats_insert_into_active_merge_struct':
  \<comment> \<open>wf_Sat' (alive) version of wf_Sats_insert_into_active_merge_struct (Temporal.6298): per-sat wf_Sat' + sorted
     + \<not>overlap of the merge result.  Coverage-agnostic except sorted/nov go through sorted_wrt_output_ordered'/
     active_output_gap' (need aht) and the region/output lemmas (need ah_new + per-component alive from aht).\<close>
  assumes wf_act:    "\<forall>s\<in>set (active sats). wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s"
      and sorted_tp: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (active sats)"
      and nov:       "\<not> overlap (active sats) Temporal.Past"
      and cc_wf:     "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v
                        (fst (chain_merge Temporal.Past new_sat
                           (map snd (takeWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b)
                              (zip (map (\<lambda>sa. is_connected Temporal.Past new_sat sa \<or> is_connected Temporal.Past sa new_sat) (active sats)) (active sats))))) []))"
      and wf_new:    "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v new_sat"
      and wfobs:     "wf_obs_seq obs"
      and conn_ex:   "\<exists>s\<in>set (active sats). is_connected Temporal.Past new_sat s \<or> is_connected Temporal.Past s new_sat"
      and eok_new:   "sat_endpoints_ok I obs new_sat"
      and eok_act:   "\<forall>s\<in>set (active sats). sat_endpoints_ok I obs s"
      and aht:       "\<forall>s\<in>set (active sats). alive_tp fr I obs (highest_tp s)"
      and ah_new:    "alive_tp fr I obs (highest_tp new_sat)"
  shows "(\<forall>s\<in>set (fst (merge_sat_into_active Temporal.Past new_sat (map (\<lambda>sa. is_connected Temporal.Past new_sat sa \<or> is_connected Temporal.Past sa new_sat) (active sats)) (active sats))). wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s)
       \<and> sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (fst (merge_sat_into_active Temporal.Past new_sat (map (\<lambda>sa. is_connected Temporal.Past new_sat sa \<or> is_connected Temporal.Past sa new_sat) (active sats)) (active sats)))
       \<and> \<not> overlap (fst (merge_sat_into_active Temporal.Past new_sat (map (\<lambda>sa. is_connected Temporal.Past new_sat sa \<or> is_connected Temporal.Past sa new_sat) (active sats)) (active sats))) Temporal.Past"
proof -
  let ?conn = "map (\<lambda>sa. is_connected Temporal.Past new_sat sa \<or> is_connected Temporal.Past sa new_sat) (active sats)"
  let ?z = "zip ?conn (active sats)"
  let ?pre  = "map snd (takeWhile (\<lambda>(b,s). \<not>b) ?z)"
  let ?mid  = "map snd (takeWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) ?z))"
  let ?post = "map snd (dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) ?z))"
  let ?cc   = "fst (chain_merge Temporal.Past new_sat ?mid [])"
  have meq: "fst (merge_sat_into_active Temporal.Past new_sat ?conn (active sats)) = ?pre @ [?cc] @ ?post"
    by (simp add: merge_sat_into_active_def Let_def split: prod.split)
  have split: "?pre @ ?mid @ ?post = active sats" using active_split3[of ?conn "active sats"] by simp
  have active_eq: "active sats = ?pre @ ?mid @ ?post" using split by simp
  have seteq: "set (active sats) = set ?pre \<union> set ?mid \<union> set ?post" by (metis active_eq append.assoc set_append)
  have wf_pre: "\<forall>x\<in>set ?pre. wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x" using wf_act seteq by auto
  have wf_mid: "\<forall>x\<in>set ?mid. wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x" using wf_act seteq by auto
  have wf_post: "\<forall>x\<in>set ?post. wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x" using wf_act seteq by auto
  have c1: "\<forall>s\<in>set (?pre @ [?cc] @ ?post). wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s"
    using wf_pre wf_post cc_wf by auto
  have sorted_out: "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) (active sats)"
    by (rule sorted_wrt_output_ordered'[OF wf_act sorted_tp nov wfobs aht])
  have gap_out: "sorted_wrt (\<lambda>x y. Suc (highest_out x) < lowest_out y) (active sats)"
    by (rule active_output_gap'[OF wf_act sorted_tp nov wfobs aht])
  have mid_conn: "\<forall>m\<in>set ?mid. is_connected Temporal.Past new_sat m \<or> is_connected Temporal.Past m new_sat"
  proof
    fix m assume "m \<in> set ?mid"
    then obtain b where bm: "(b,m) \<in> set (takeWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) ?z))" by auto
    from set_takeWhileD[OF bm] have bt: "b" and ind: "(b,m) \<in> set (dropWhile (\<lambda>(b,s). \<not>b) ?z)" by auto
    from ind set_dropWhile_subset have "(b,m) \<in> set ?z" by fast
    then have "b = (is_connected Temporal.Past new_sat m \<or> is_connected Temporal.Past m new_sat)" by (rule in_zip_map_self)
    with bt show "is_connected Temporal.Past new_sat m \<or> is_connected Temporal.Past m new_sat" by simp
  qed
  have mid_ne: "?mid \<noteq> []"
  proof (rule takeWhile_mid_ne)
    show "length ?conn = length (active sats)" by simp
    show "\<exists>b\<in>set ?conn. b" using conn_ex by auto
  qed
  have cc_lt: "lowest_tp ?cc = fold min (map lowest_tp ?mid) (lowest_tp new_sat)" by (rule chain_merge_lowest_tp)
  have cc_ht: "highest_tp ?cc = fold max (map highest_tp ?mid) (highest_tp new_sat)" by (rule chain_merge_highest_tp)
  have cc_lo: "lowest_out ?cc = fold min (map lowest_out ?mid) (lowest_out new_sat)" by (rule chain_merge_lowest_out)
  have cc_ho: "highest_out ?cc = fold max (map highest_out ?mid) (highest_out new_sat)" by (rule chain_merge_highest_out)
  have sorted_tp': "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (?pre @ ?mid @ ?post)" unfolding split by (rule sorted_tp)
  have sorted_out': "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) (?pre @ ?mid @ ?post)" unfolding split by (rule sorted_out)
  have gap_out': "sorted_wrt (\<lambda>x y. Suc (highest_out x) < lowest_out y) (?pre @ ?mid @ ?post)" unfolding split by (rule gap_out)
  have tp_pre_mid: "\<forall>x\<in>set ?pre. \<forall>m\<in>set ?mid. highest_tp x < lowest_tp m"
    using sorted_tp' by (auto simp: sorted_wrt_append)
  have tp_pre_post: "\<forall>x\<in>set ?pre. \<forall>y\<in>set ?post. highest_tp x < lowest_tp y"
    using sorted_tp' by (auto simp: sorted_wrt_append)
  have tp_mid_post: "\<forall>m\<in>set ?mid. \<forall>y\<in>set ?post. highest_tp m < lowest_tp y"
    using sorted_tp' by (auto simp: sorted_wrt_append)
  have gap_pre_mid: "\<forall>x\<in>set ?pre. \<forall>m\<in>set ?mid. Suc (highest_out x) < lowest_out m"
    using gap_out' by (auto simp: sorted_wrt_append)
  have gap_mid_post: "\<forall>m\<in>set ?mid. \<forall>y\<in>set ?post. Suc (highest_out m) < lowest_out y"
    using gap_out' by (auto simp: sorted_wrt_append)
  have pre_nonconn: "\<forall>x\<in>set ?pre. \<not> (is_connected Temporal.Past new_sat x \<or> is_connected Temporal.Past x new_sat)"
  proof
    fix x assume "x \<in> set ?pre"
    then obtain b where bx: "(b,x) \<in> set (takeWhile (\<lambda>(b,s). \<not>b) ?z)" by auto
    from set_takeWhileD[OF bx] have bf: "\<not>b" and inz: "(b,x) \<in> set ?z" by auto
    from inz have "b = (is_connected Temporal.Past new_sat x \<or> is_connected Temporal.Past x new_sat)" by (rule in_zip_map_self)
    with bf show "\<not> (is_connected Temporal.Past new_sat x \<or> is_connected Temporal.Past x new_sat)" by simp
  qed
  have hd_in_mid: "hd ?mid \<in> set ?mid" by (rule hd_in_set[OF mid_ne])
  have last_in_mid: "last ?mid \<in> set ?mid" by (rule last_in_set[OF mid_ne])
  have post_nonconn: "\<forall>y\<in>set ?post. \<not> (is_connected Temporal.Past new_sat y \<or> is_connected Temporal.Past y new_sat)"
  proof (cases "?post = []")
    case True show ?thesis by (simp add: True)
  next
    case False
    have Dne: "dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) ?z) \<noteq> []" using False by auto
    obtain bh sh ys where dwc: "dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) ?z) = (bh, sh) # ys"
      using Dne by (cases "dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) ?z)") auto
    from dwc have "\<not> (\<lambda>(b::bool,s::Sat). b) (bh, sh)" by (metis (no_types, lifting) dropWhile_eq_Cons_conv)
    hence bhF: "\<not> bh" by simp
    have hd_in: "(bh, sh) \<in> set ?z"
    proof -
      have "(bh,sh) \<in> set (dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) ?z))" using dwc by simp
      thus ?thesis using set_dropWhile_subset by (meson subset_iff)
    qed
    from hd_in have "bh = (is_connected Temporal.Past new_sat sh \<or> is_connected Temporal.Past sh new_sat)" by (rule in_zip_map_self)
    with bhF have ncb: "\<not> (is_connected Temporal.Past new_sat sh \<or> is_connected Temporal.Past sh new_sat)" by simp
    have post_cons: "?post = sh # map snd ys" using dwc by simp
    have lm_in: "last ?mid \<in> set ?mid" by (rule last_in_set[OF mid_ne])
    have ca: "is_connected Temporal.Past new_sat (last ?mid) \<or> is_connected Temporal.Past (last ?mid) new_sat"
      using mid_conn lm_in by blast
    have wf_lmpost: "\<forall>x\<in>set ((last ?mid) # ?post). wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x"
      using wf_mid wf_post lm_in by auto
    have sordM: "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) (?mid @ ?post)"
      using sorted_out' by (auto simp: sorted_wrt_append)
    have sord_lmpost: "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) ((last ?mid) # ?post)"
    proof -
      from sordM have sP: "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) ?post"
        and mp: "\<forall>m\<in>set ?mid. \<forall>y\<in>set ?post. highest_out m < lowest_out y" by (auto simp: sorted_wrt_append)
      have "\<forall>y\<in>set ?post. highest_out (last ?mid) < lowest_out y" using mp lm_in by blast
      with sP show ?thesis by simp
    qed
    have "\<forall>c\<in>set (sh # map snd ys). \<not> (is_connected Temporal.Past new_sat c \<or> is_connected Temporal.Past c new_sat)"
    proof (rule conn_false_stays_right')
      show "\<forall>x\<in>set ((last ?mid) # sh # map snd ys). wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x"
        using wf_lmpost post_cons by simp
      show "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v new_sat" by (rule wf_new)
      show "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) ((last ?mid) # sh # map snd ys)"
        using sord_lmpost post_cons by simp
      show "is_connected Temporal.Past new_sat (last ?mid) \<or> is_connected Temporal.Past (last ?mid) new_sat" by (rule ca)
      show "\<not> (is_connected Temporal.Past new_sat sh \<or> is_connected Temporal.Past sh new_sat)" by (rule ncb)
    qed
    thus ?thesis using post_cons by simp
  qed
  have cl_out: "\<forall>x\<in>set ?pre. highest_out x + 1 < lowest_out new_sat"
  proof
    fix x assume xpre: "x \<in> set ?pre"
    have wfx: "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x" using wf_pre xpre by blast
    have ncx: "\<not> (is_connected Temporal.Past new_sat x \<or> is_connected Temporal.Past x new_sat)" using pre_nonconn xpre by blast
    have wfm: "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v (hd ?mid)" using wf_mid hd_in_mid by blast
    have cm: "is_connected Temporal.Past new_sat (hd ?mid) \<or> is_connected Temporal.Past (hd ?mid) new_sat" using mid_conn hd_in_mid by blast
    have loxhox: "lowest_out x \<le> highest_out x" using wfx by (auto simp: wf_Sat'_def wf_Sat_pre_def)
    from conn_band'[OF wf_new wfm cm] have m_le: "lowest_out (hd ?mid) \<le> highest_out new_sat + 1" by blast
    have gxm: "Suc (highest_out x) < lowest_out (hd ?mid)" using gap_pre_mid xpre hd_in_mid by blast
    from nonconn_dichotomy'[OF wf_new wfx ncx]
    have "highest_out x + 1 < lowest_out new_sat \<or> highest_out new_sat + 1 < lowest_out x" .
    moreover have "\<not> (highest_out new_sat + 1 < lowest_out x)" using loxhox m_le gxm by linarith
    ultimately show "highest_out x + 1 < lowest_out new_sat" by auto
  qed
  have cl_tp: "\<forall>x\<in>set ?pre. highest_tp x < lowest_tp new_sat"
  proof
    fix x assume xpre: "x \<in> set ?pre"
    have wfx: "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x" using wf_pre xpre by blast
    have xact: "x \<in> set (active sats)" using xpre seteq by blast
    have ah_x: "alive_tp fr I obs (highest_tp x)" using aht xact by blast
    have "highest_out x + 1 < lowest_out new_sat" using cl_out xpre by blast
    hence outx: "highest_out x < lowest_out new_sat" by linarith
    have eokx: "sat_endpoints_ok I obs x" using eok_act xact by blast
    have disjx: "highest_tp x < lowest_tp new_sat \<or> highest_tp new_sat < lowest_tp x"
      using wf_Sat_region_overlap_imp_connected'[OF wfx wf_new eokx eok_new _ wfobs ah_x ah_new] pre_nonconn xpre by blast
    show "highest_tp x < lowest_tp new_sat"
      by (rule wf_Sat_output_region_order'[OF wfx wf_new wfobs disjx outx ah_new])
  qed
  have cr_out: "\<forall>y\<in>set ?post. highest_out new_sat + 1 < lowest_out y"
  proof
    fix y assume ypost: "y \<in> set ?post"
    have wfy: "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v y" using wf_post ypost by blast
    have ncy: "\<not> (is_connected Temporal.Past new_sat y \<or> is_connected Temporal.Past y new_sat)" using post_nonconn ypost by blast
    have wfm: "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v (last ?mid)" using wf_mid last_in_mid by blast
    have cm: "is_connected Temporal.Past new_sat (last ?mid) \<or> is_connected Temporal.Past (last ?mid) new_sat" using mid_conn last_in_mid by blast
    have loyhoy: "lowest_out y \<le> highest_out y" using wfy by (auto simp: wf_Sat'_def wf_Sat_pre_def)
    from conn_band'[OF wf_new wfm cm] have m_le: "lowest_out new_sat \<le> highest_out (last ?mid) + 1" by blast
    have gmy: "Suc (highest_out (last ?mid)) < lowest_out y" using gap_mid_post last_in_mid ypost by blast
    from nonconn_dichotomy'[OF wf_new wfy ncy]
    have "highest_out y + 1 < lowest_out new_sat \<or> highest_out new_sat + 1 < lowest_out y" .
    moreover have "\<not> (highest_out y + 1 < lowest_out new_sat)" using loyhoy m_le gmy by linarith
    ultimately show "highest_out new_sat + 1 < lowest_out y" by blast
  qed
  have cr_tp: "\<forall>y\<in>set ?post. highest_tp new_sat < lowest_tp y"
  proof
    fix y assume ypost: "y \<in> set ?post"
    have wfy: "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v y" using wf_post ypost by blast
    have yact: "y \<in> set (active sats)" using ypost seteq by blast
    have ah_y: "alive_tp fr I obs (highest_tp y)" using aht yact by blast
    have "highest_out new_sat + 1 < lowest_out y" using cr_out ypost by blast
    hence outy: "highest_out new_sat < lowest_out y" by linarith
    have eoky: "sat_endpoints_ok I obs y" using eok_act yact by blast
    have disjy: "highest_tp new_sat < lowest_tp y \<or> highest_tp y < lowest_tp new_sat"
      using wf_Sat_region_overlap_imp_connected'[OF wf_new wfy eok_new eoky _ wfobs ah_new ah_y] post_nonconn ypost by blast
    show "highest_tp new_sat < lowest_tp y"
      by (rule wf_Sat_output_region_order'[OF wf_new wfy wfobs disjy outy ah_y])
  qed
  have pre_cc: "\<forall>x\<in>set ?pre. highest_tp x < lowest_tp ?cc"
  proof
    fix x assume xpre: "x \<in> set ?pre"
    have "highest_tp x < lowest_tp new_sat" using cl_tp xpre by blast
    moreover have "\<forall>z\<in>set (map lowest_tp ?mid). highest_tp x < z" using tp_pre_mid xpre by auto
    ultimately have "highest_tp x < fold min (map lowest_tp ?mid) (lowest_tp new_sat)" by (simp add: less_fold_min_iff)
    thus "highest_tp x < lowest_tp ?cc" using cc_lt by simp
  qed
  have cc_post: "\<forall>y\<in>set ?post. highest_tp ?cc < lowest_tp y"
  proof
    fix y assume ypost: "y \<in> set ?post"
    have "highest_tp new_sat < lowest_tp y" using cr_tp ypost by blast
    moreover have "\<forall>z\<in>set (map highest_tp ?mid). z < lowest_tp y" using tp_mid_post ypost by auto
    ultimately have "fold max (map highest_tp ?mid) (highest_tp new_sat) < lowest_tp y" by (simp add: fold_max_less_iff)
    thus "highest_tp ?cc < lowest_tp y" using cc_ht by simp
  qed
  have sorted_pre: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) ?pre" using sorted_tp' by (auto simp: sorted_wrt_append)
  have sorted_post: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) ?post" using sorted_tp' by (auto simp: sorted_wrt_append)
  have c2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (?pre @ [?cc] @ ?post)"
    using sorted_pre sorted_post cc_post pre_cc tp_pre_post by (auto simp: sorted_wrt_append)
  have nov': "\<not> overlap (?pre @ ?mid @ ?post) Temporal.Past" using nov split by simp
  have nov_pre: "\<not> overlap ?pre Temporal.Past" using nov' by (rule not_overlap_append1)
  have nov_post: "\<not> overlap ?post Temporal.Past" using nov' not_overlap_append2 by blast
  have ppcc: "lowest_tp ?cc \<le> lowest_out ?cc" "highest_out ?cc \<le> seq ?cc" "lowest_tp ?cc \<le> seq ?cc" "lowest_out ?cc \<le> highest_out ?cc"
    using cc_wf by (auto simp: wf_Sat'_def wf_Sat_pre_def)
  have c4: "\<not> overlap (?pre @ [?cc] @ ?post) Temporal.Past"
  proof -
    have fmsl: "Suc (fold max XS (A::nat)) < B \<longleftrightarrow> Suc A < B \<and> (\<forall>x\<in>set XS. Suc x < B)" for XS A B
      by (induct XS arbitrary: A) (auto simp: max_def)
    have b3: "?pre = [] \<or> \<not> is_connected Temporal.Past (last ?pre) ?cc"
    proof (cases "?pre = []")
      case True thus ?thesis by simp
    next
      case False
      have lp: "last ?pre \<in> set ?pre" by (rule last_in_set[OF False])
      have wflp: "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v (last ?pre)" using wf_pre lp by blast
      have plp: "lowest_tp (last ?pre) \<le> lowest_out (last ?pre)" "highest_out (last ?pre) \<le> seq (last ?pre)" "lowest_tp (last ?pre) \<le> seq (last ?pre)" "lowest_out (last ?pre) \<le> highest_out (last ?pre)"
        using wflp by (auto simp: wf_Sat'_def wf_Sat_pre_def)
      have "highest_out (last ?pre) + 1 < lowest_out new_sat" using cl_out lp by blast
      moreover have "\<forall>m\<in>set ?mid. Suc (highest_out (last ?pre)) < lowest_out m" using gap_pre_mid lp by blast
      ultimately have "Suc (highest_out (last ?pre)) < fold min (map lowest_out ?mid) (lowest_out new_sat)"
        by (simp add: less_fold_min_iff)
      hence lt: "highest_out (last ?pre) + 1 < lowest_out ?cc" using cc_lo by simp
      have "\<not> is_connected Temporal.Past (last ?pre) ?cc"
        using is_connected_eq_output_overlap_pre[OF plp(1) plp(2) plp(3) plp(4) ppcc(1) ppcc(2) ppcc(3) ppcc(4)] lt by simp
      thus ?thesis by blast
    qed
    have b4: "?post = [] \<or> \<not> is_connected Temporal.Past ?cc (hd ?post)"
    proof (cases "?post = []")
      case True thus ?thesis by simp
    next
      case False
      have hp: "hd ?post \<in> set ?post" by (rule hd_in_set[OF False])
      have wfhp: "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v (hd ?post)" using wf_post hp by blast
      have php: "lowest_tp (hd ?post) \<le> lowest_out (hd ?post)" "highest_out (hd ?post) \<le> seq (hd ?post)" "lowest_tp (hd ?post) \<le> seq (hd ?post)" "lowest_out (hd ?post) \<le> highest_out (hd ?post)"
        using wfhp by (auto simp: wf_Sat'_def wf_Sat_pre_def)
      have a4: "highest_out new_sat + 1 < lowest_out (hd ?post)" using cr_out hp by blast
      have b4m: "\<forall>m\<in>set ?mid. Suc (highest_out m) < lowest_out (hd ?post)" using gap_mid_post hp by blast
      have "Suc (fold max (map highest_out ?mid) (highest_out new_sat)) < lowest_out (hd ?post)"
        using a4 b4m by (simp add: fmsl)
      hence gt: "highest_out ?cc + 1 < lowest_out (hd ?post)" using cc_ho by simp
      have "\<not> is_connected Temporal.Past ?cc (hd ?post)"
        using is_connected_eq_output_overlap_pre[OF ppcc(1) ppcc(2) ppcc(3) ppcc(4) php(1) php(2) php(3) php(4)] gt by simp
      thus ?thesis by blast
    qed
    show ?thesis using nov_pre nov_post b3 b4 by (simp add: not_overlap_sandwich)
  qed
  show ?thesis unfolding meq using c1 c2 c4 by blast
qed

lemma wf_Sat'_mono_fr:
  \<comment> \<open>wf_Sat' is MONOTONE in the frontier (larger fr \<Longrightarrow> stricter alive guards \<Longrightarrow> easier): a kept sat that is
     wf_Sat' at fr_old is wf_Sat' at fr_new \<ge> fr_old.  Via alive_tp_antimono_fr.  For clean_up preservation.\<close>
  assumes wfobs: "wf_obs_seq obs" and le: "fr_old \<le> fr_new"
      and wf: "wf_Sat' fr_old Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s"
  shows "wf_Sat' fr_new Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s"
proof -
  have anti: "\<And>j. alive_tp fr_new I obs j \<Longrightarrow> alive_tp fr_old I obs j" using alive_tp_antimono_fr[OF wfobs le] by blast
  have pre: "wf_Sat_pre Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s" using wf by (rule wf_Sat'_imp_pre)
  have c2: "\<forall>q\<in>{lowest_out s..highest_out s}. \<exists>j. (v,q,j)\<in>SEQ proj ooov\<alpha> ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s \<and> tp_qualifies I obs j q"
    using wf wf_Sat'_range_reachable by blast
  have c3: "\<forall>q j. (v,q,j)\<in>SEQ proj ooov\<alpha> ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s \<and> tp_qualifies I obs j q \<and> alive_tp fr_new I obs j \<longrightarrow> q\<in>{lowest_out s..highest_out s}"
  proof (intro allI impI, elim conjE)
    fix q j assume sq: "(v,q,j)\<in>SEQ proj ooov\<alpha> ooov\<beta>" and lj: "lowest_tp s \<le> j" and jh: "j \<le> highest_tp s" and tq: "tp_qualifies I obs j q" and an: "alive_tp fr_new I obs j"
    have ao: "alive_tp fr_old I obs j" using an by (rule anti)
    show "q\<in>{lowest_out s..highest_out s}" by (rule wf_Sat'_alive_in_range[OF wf sq lj jh tq ao])
  qed
  have c4: "\<forall>tp i. lowest_tp s \<le> tp \<and> tp \<le> highest_tp s \<and> tp \<le> i \<and> tp_qualifies I obs tp i \<and> (\<forall>k\<in>{tp+1..<i+1}. (proj v,k)\<in>ooov\<alpha>) \<and> alive_tp fr_new I obs tp \<longrightarrow> lowest_out s \<le> i \<and> i \<le> highest_out s"
  proof (intro allI impI, elim conjE)
    fix tp i assume lt: "lowest_tp s \<le> tp" and th: "tp \<le> highest_tp s" and ti: "tp \<le> i" and tq: "tp_qualifies I obs tp i" and run: "\<forall>k\<in>{tp+1..<i+1}. (proj v,k)\<in>ooov\<alpha>" and an: "alive_tp fr_new I obs tp"
    have ao: "alive_tp fr_old I obs tp" using an by (rule anti)
    show "lowest_out s \<le> i \<and> i \<le> highest_out s" by (rule wf_Sat'_region_subsumes_alive[OF wf lt th ti tq run ao])
  qed
  show ?thesis unfolding wf_Sat'_def using pre c2 c3 c4 by simp
qed

definition "wf_Sats' fr mode proj I obs obs_ref ooov\<alpha> ooov\<beta> v sats \<longleftrightarrow>
  (\<forall>s \<in> set (active sats). wf_Sat' fr mode proj I obs ooov\<alpha> ooov\<beta> v s) \<and>
  sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (active sats) \<and>
  sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) (parked sats) \<and>
  \<not> overlap (active sats) mode \<and>
  sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) (active sats) \<and>
  (\<forall>s \<in> set (active sats). sat_endpoints_ok I obs s) \<and>
  (\<forall>s \<in> set (parked sats). \<forall>k \<in> {beta_tp s + 1 .. sequence s}. (proj v, k) \<in> ooov\<alpha>) \<and>
  (\<forall>s \<in> set (parked sats). (v, beta_tp s) \<in> ooov\<beta>) \<and>
  (\<forall>i j. (v, i, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<longrightarrow> alive_tp fr I obs_ref j \<longrightarrow>
    (if \<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j i' then \<exists>s \<in> set (active sats). j \<in> {lowest_tp s..highest_tp s}
     else \<exists>s \<in> set (parked sats). beta_tp s = j)) \<and>
  (\<forall>s \<in> set (active sats). \<forall>k \<in> {lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>) \<and>
  (\<forall>s \<in> set (active sats). alive_act fr I obs_ref s) \<and>
  (\<forall>s \<in> set (parked sats). alive_park fr I obs_ref s)"

lemma overlap_tl:
  assumes "\<not> overlap xs mode" shows "\<not> overlap (tl xs) mode"
proof (cases xs)
  case Nil thus ?thesis by simp
next
  case (Cons a as) thus ?thesis using assms by (cases as) auto
qed

lemma overlap_drop: "\<not> overlap xs mode \<Longrightarrow> \<not> overlap (drop n xs) mode"
proof (induct n arbitrary: xs)
  case 0 thus ?case by simp
next
  case (Suc n)
  have "\<not> overlap (tl xs) mode" using Suc.prems by (rule overlap_tl)
  from Suc.hyps[OF this] show ?case by (simp add: drop_Suc)
qed

lemma sorted_wrt_filterI: "sorted_wrt R xs \<Longrightarrow> sorted_wrt R (filter P xs)"
  by (induct xs) auto

lemma filter_eq_dropWhile_mono:
  \<comment> \<open>A predicate that is MONOTONE along a list (once true, stays true) filters to a suffix (dropWhile).\<close>
  assumes "sorted_wrt (\<lambda>x y. P x \<longrightarrow> P y) xs"
  shows "filter P xs = dropWhile (\<lambda>x. \<not> P x) xs"
  using assms
proof (induct xs)
  case Nil thus ?case by simp
next
  case (Cons a as)
  show ?case
  proof (cases "P a")
    case True
    have "\<forall>y\<in>set as. P y" using Cons.prems True by auto
    hence "filter P as = as" by (simp add: filter_id_conv)
    thus ?thesis using True by simp
  next
    case False
    have "sorted_wrt (\<lambda>x y. P x \<longrightarrow> P y) as" using Cons.prems by simp
    hence "filter P as = dropWhile (\<lambda>x. \<not> P x) as" by (rule Cons.hyps)
    thus ?thesis using False by simp
  qed
qed

lemma clean_up_sats_preserves_wf_Sats':
  \<comment> \<open>GC preserves the relativised per-mapping invariant.  Structural conjuncts from clean_up_sats_filter
     (survivors \<subseteq> originals); coverage via alive_tp_antimono_fr (drop to fr_old) + pre-state coverage +
     alive_tp_mono (covering Sat survives).  \<not>overlap (suffix argument) still sorried.\<close>
  assumes cu: "clean_up_sats Temporal.Past fr_new I obs \<beta> sats = Some (\<beta>', sats')"
      and wf: "wf_Sats' fr_old Temporal.Past proj I obs obs ooov\<alpha> ooov\<beta> v sats"
      and le: "fr_old \<le> fr_new"
      and wfobs: "wf_obs_seq obs"
  shows "wf_Sats' fr_new Temporal.Past proj I obs obs ooov\<alpha> ooov\<beta> v sats'"
proof -
  from clean_up_sats_filter[OF cu]
  have AF: "active sats' = filter (alive_act fr_new I obs) (active sats)"
   and PF: "parked sats' = filter (alive_park fr_new I obs) (parked sats)" by simp_all
  have Asub: "set (active sats') \<subseteq> set (active sats)" using AF by auto
  have Psub: "set (parked sats') \<subseteq> set (parked sats)" using PF by auto
  note wfd = wf[unfolded wf_Sats'_def]
  have sa: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (active sats)" using wfd by blast
  have sp: "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) (parked sats)" using wfd by blast
  have preCov: "\<And>i j. (v, i, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<Longrightarrow> alive_tp fr_old I obs j \<Longrightarrow>
      (if \<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j i'
       then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
       else \<exists>s\<in>set (parked sats). beta_tp s = j)" using wfd by blast
  have ltleht: "\<And>s. s \<in> set (active sats) \<Longrightarrow> lowest_tp s \<le> highest_tp s"
    using wfd by (auto simp: wf_Sat'_def wf_Sat_pre_def)
  have novl: "\<not> overlap (active sats) Temporal.Past" using wfd by blast
  have monoSort: "sorted_wrt (\<lambda>x y. alive_act fr_new I obs x \<longrightarrow> alive_act fr_new I obs y) (active sats)"
  proof (rule sorted_wrt_mono_rel[OF _ sa])
    fix x y assume xy: "x \<in> set (active sats)" "y \<in> set (active sats)" "highest_tp x < lowest_tp y"
    show "alive_act fr_new I obs x \<longrightarrow> alive_act fr_new I obs y"
    proof
      assume "alive_act fr_new I obs x"
      hence ax: "alive_tp fr_new I obs (highest_tp x)" unfolding alive_act_def by simp
      have "highest_tp x \<le> highest_tp y" using xy(3) ltleht[OF xy(2)] by auto
      from alive_tp_mono[OF wfobs this ax] show "alive_act fr_new I obs y" unfolding alive_act_def by simp
    qed
  qed
  show ?thesis unfolding wf_Sats'_def
  proof (intro conjI)
    show "\<forall>s\<in>set (active sats'). wf_Sat' fr_new Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s"
    proof
      fix s assume "s \<in> set (active sats')"
      hence "s \<in> set (active sats)" using Asub by blast
      hence "wf_Sat' fr_old Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s" using wfd by blast
      thus "wf_Sat' fr_new Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s" by (rule wf_Sat'_mono_fr[OF wfobs le])
    qed
    show "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (active sats')"
      unfolding AF using sa by (rule sorted_wrt_filterI)
    show "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) (parked sats')"
      unfolding PF using sp by (rule sorted_wrt_filterI)
    show "\<not> overlap (active sats') Temporal.Past"
    proof -
      have e: "active sats' = dropWhile (\<lambda>x. \<not> alive_act fr_new I obs x) (active sats)"
        using AF filter_eq_dropWhile_mono[OF monoSort] by simp
      have "\<not> overlap (dropWhile (\<lambda>x. \<not> alive_act fr_new I obs x) (active sats)) Temporal.Past"
        unfolding dropWhile_eq_drop using novl by (rule overlap_drop)
      thus ?thesis using e by simp
    qed
    show "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) (active sats')"
    proof -
      have "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) (active sats)" using wfd by blast
      thus ?thesis unfolding AF by (rule sorted_wrt_filterI)
    qed
    show "\<forall>s\<in>set (active sats'). sat_endpoints_ok I obs s"
      using wfd Asub by blast
    show "\<forall>s\<in>set (parked sats'). \<forall>k\<in>{beta_tp s + 1..sequence s}. (proj v, k) \<in> ooov\<alpha>"
      using wfd Psub by blast
    show "\<forall>s\<in>set (parked sats'). (v, beta_tp s) \<in> ooov\<beta>"
      using wfd Psub by blast
    show "\<forall>i j. (v, i, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<longrightarrow> alive_tp fr_new I obs j \<longrightarrow>
      (if \<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j i'
       then \<exists>s\<in>set (active sats'). j \<in> {lowest_tp s..highest_tp s}
       else \<exists>s\<in>set (parked sats'). beta_tp s = j)"
    proof (intro allI impI)
      fix i j assume seq: "(v, i, j) \<in> SEQ proj ooov\<alpha> ooov\<beta>" and aj: "alive_tp fr_new I obs j"
      have ajold: "alive_tp fr_old I obs j" using alive_tp_antimono_fr[OF wfobs le aj] .
      have pre: "(if \<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j i'
                  then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
                  else \<exists>s\<in>set (parked sats). beta_tp s = j)"
        using preCov[OF seq ajold] .
      show "(if \<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j i'
             then \<exists>s\<in>set (active sats'). j \<in> {lowest_tp s..highest_tp s}
             else \<exists>s\<in>set (parked sats'). beta_tp s = j)"
      proof (cases "\<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j i'")
        case True
        then obtain s where s: "s \<in> set (active sats)" "j \<in> {lowest_tp s..highest_tp s}"
          using pre by auto
        hence jle: "j \<le> highest_tp s" by auto
        have "alive_tp fr_new I obs (highest_tp s)"
          using alive_tp_mono[OF wfobs jle aj] .
        hence "alive_act fr_new I obs s" unfolding alive_act_def by simp
        hence "s \<in> set (active sats')" using AF s by simp
        thus ?thesis using True s by auto
      next
        case False
        with pre have "\<exists>s\<in>set (parked sats). beta_tp s = j" by simp
        then obtain s where s: "s \<in> set (parked sats)" "beta_tp s = j" by auto
        have "alive_tp fr_new I obs (beta_tp s)" using aj s by simp
        hence "alive_park fr_new I obs s" unfolding alive_park_def by simp
        hence "s \<in> set (parked sats')" using PF s by simp
        thus ?thesis using False s by auto
      qed
    qed
    show "\<forall>s\<in>set (active sats'). \<forall>k\<in>{lowest_tp s + 1..lowest_out s}. (proj v, k) \<in> ooov\<alpha>"
      using wfd Asub by blast
    show "\<forall>s\<in>set (active sats'). alive_act fr_new I obs s" using AF by auto
    show "\<forall>s\<in>set (parked sats'). alive_park fr_new I obs s" using PF by auto
  qed
qed

lemma clean_up_pseq_set: "set (clean_up_pseq fr I obs pseq) = {i \<in> set pseq. alive_tp fr I obs i}"
  by (auto simp: clean_up_pseq_def alive_tp_def)

lemma clean_up_pseq_relativised:
  \<comment> \<open>(L49) pseq conjunct PRESERVED across a frontier advance fr_old \<le> fr_new, now ALIVE-relativised: the
     alive-pseq set at fr_old, re-cleaned at fr_new, equals the alive-pseq set at fr_new.  Uses
     alive_tp_antimono_fr (alive at the higher fr_new \<Longrightarrow> alive at fr_old).\<close>
  assumes "set pseq = {i. (a, i) \<in> ooov\<alpha> \<and> alive_tp fr_old I obs i}" and "fr_old \<le> fr_new" and "wf_obs_seq obs"
  shows "set (clean_up_pseq fr_new I obs pseq) = {i. (a, i) \<in> ooov\<alpha> \<and> alive_tp fr_new I obs i}"
proof -
  have "set (clean_up_pseq fr_new I obs pseq) = {i \<in> set pseq. alive_tp fr_new I obs i}"
    by (rule clean_up_pseq_set)
  also have "\<dots> = {i. (a, i) \<in> ooov\<alpha> \<and> alive_tp fr_old I obs i \<and> alive_tp fr_new I obs i}"
    using assms(1) by auto
  also have "\<dots> = {i. (a, i) \<in> ooov\<alpha> \<and> alive_tp fr_new I obs i}"
    using alive_tp_antimono_fr[OF assms(3) assms(2)] by blast
  finally show ?thesis .
qed

lemma clean_up_inner_mapping_preserves:
  \<comment> \<open>Lift clean_up_sats_preserves_wf_Sats' over the \<beta>-iteration: every surviving entry of the cleaned inner
     mapping satisfies wf_Sats' at the new frontier.\<close>
  assumes cu: "clean_up_inner_mapping Temporal.Past fr_new I obs \<beta>s mapping = (\<beta>s', inner')"
      and wf: "\<And>b sats. mapping b = Some sats \<Longrightarrow> wf_Sats' fr_old Temporal.Past proj I obs obs ooov\<alpha> ooov\<beta> b sats"
      and le: "fr_old \<le> fr_new" and wfobs: "wf_obs_seq obs"
      and lk: "inner' b' = Some sats'"
  shows "wf_Sats' fr_new Temporal.Past proj I obs obs ooov\<alpha> ooov\<beta> b' sats'"
proof -
  have inner'_eq: "inner' = map_of (map the (filter (\<lambda>i. i \<noteq> None)
       (map (\<lambda>b. case mapping b of None \<Rightarrow> None | Some sats \<Rightarrow> clean_up_sats Temporal.Past fr_new I obs b sats) \<beta>s)))"
    using cu by (simp add: clean_up_inner_mapping_def Let_def)
  from lk inner'_eq have "map_of (map the (filter (\<lambda>i. i \<noteq> None)
       (map (\<lambda>b. case mapping b of None \<Rightarrow> None | Some sats \<Rightarrow> clean_up_sats Temporal.Past fr_new I obs b sats) \<beta>s))) b' = Some sats'"
    by simp
  from map_of_clean_lookup[OF this] obtain b where b: "b \<in> set \<beta>s"
    and someb: "(case mapping b of None \<Rightarrow> None | Some sats \<Rightarrow> clean_up_sats Temporal.Past fr_new I obs b sats) = Some (b', sats')"
    by auto
  show ?thesis
  proof (cases "mapping b")
    case None with someb show ?thesis by simp
  next
    case (Some sats)
    with someb have cus: "clean_up_sats Temporal.Past fr_new I obs b sats = Some (b', sats')" by simp
    have bb: "b' = b" using clean_up_sats_subset[OF cus] by simp
    with Some have "mapping b' = Some sats" by simp
    hence wfold: "wf_Sats' fr_old Temporal.Past proj I obs obs ooov\<alpha> ooov\<beta> b' sats" by (rule wf)
    from bb cus have cus': "clean_up_sats Temporal.Past fr_new I obs b' sats = Some (b', sats')" by simp
    show ?thesis by (rule clean_up_sats_preserves_wf_Sats'[OF cus' wfold le wfobs])
  qed
qed

lemma clean_up_temporal_mapping_lookup:
  \<comment> \<open>\<alpha>-level extraction: a Some-lookup in the cleaned sats_seqs (snd of clean_up_temporal) traces back to a
     surviving \<alpha> whose pseq was clean_up_pseq'd and whose inner \<beta>-map was clean_up_inner_mapping'd.\<close>
  assumes cu: "clean_up_temporal Temporal.Past f_tp I obs back_index mapping = (back_index', sats_seqs')"
      and lk: "sats_seqs' \<alpha> = Some (inner', pseq')"
  shows "\<exists>inner pseq \<beta>s'. mapping \<alpha> = Some (inner, pseq)
         \<and> pseq' = clean_up_pseq f_tp I obs pseq
         \<and> (\<beta>s', inner') = clean_up_inner_mapping Temporal.Past f_tp I obs (back_index_all_\<beta> \<alpha> back_index) inner"
proof -
  let ?per\<alpha> = "\<lambda>a. case mapping a of None \<Rightarrow> None | Some (inn, ps) \<Rightarrow>
      (let psC = clean_up_pseq f_tp I obs ps;
           (bsC, inC) = clean_up_inner_mapping Temporal.Past f_tp I obs (back_index_all_\<beta> a back_index) inn
       in if bsC = [] \<and> psC = [] then None else Some ((a, bsC), (inC, psC)))"
  have ss_eq: "sats_seqs' = map_of (map (\<lambda>((a,_),x). (a, x))
        (map the (filter (\<lambda>i. i \<noteq> None) (map ?per\<alpha> (back_index_all_\<alpha> back_index)))))"
    using cu by (simp add: clean_up_temporal_def Let_def)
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
    obtain bsC inC where ci: "clean_up_inner_mapping Temporal.Past f_tp I obs (back_index_all_\<beta> \<alpha>0 back_index) inn = (bsC, inC)"
      by fastforce
    from Some ip ci ev have
      "(if bsC = [] \<and> clean_up_pseq f_tp I obs ps = [] then None else Some ((\<alpha>0, bsC), (inC, clean_up_pseq f_tp I obs ps)))
       = Some ((\<alpha>, \<beta>s'), (inner', pseq'))" by (simp add: Let_def)
    hence "Some ((\<alpha>0, bsC), (inC, clean_up_pseq f_tp I obs ps)) = Some ((\<alpha>, \<beta>s'), (inner', pseq'))"
      by (auto split: if_splits)
    hence eqs: "\<alpha>0 = \<alpha>" "bsC = \<beta>s'" "inC = inner'" "clean_up_pseq f_tp I obs ps = pseq'" by auto
    from Some ip eqs(1) have mp: "mapping \<alpha> = Some (inn, ps)" by simp
    have "pseq' = clean_up_pseq f_tp I obs ps" using eqs(4) by simp
    moreover have "(\<beta>s', inner') = clean_up_inner_mapping Temporal.Past f_tp I obs (back_index_all_\<beta> \<alpha> back_index) inn"
      using ci eqs(1,2,3) by simp
    ultimately show ?thesis using mp by blast
  qed
qed

lemma clean_up_temporal_preserves_sats:
  \<comment> \<open>clean_up_temporal preserves the wf_Sats' part of wf_sincei's sats_seqs conjunct: every Sats in the
     cleaned mapping is wf_Sats' at fr_new.  Assembles clean_up_temporal_mapping_lookup (\<alpha>-level) +
     clean_up_inner_mapping_preserves (\<beta>-level).\<close>
  assumes cu: "clean_up_temporal Temporal.Past fr_new I obs back_index mapping = (back_index', sats_seqs')"
      and wf: "\<And>\<alpha> inner pseq b sats. mapping \<alpha> = Some (inner, pseq) \<Longrightarrow> inner b = Some sats
                  \<Longrightarrow> wf_Sats' fr_old Temporal.Past proj I obs obs ooov\<alpha> ooov\<beta> b sats"
      and le: "fr_old \<le> fr_new" and wfobs: "wf_obs_seq obs"
      and lk: "sats_seqs' \<alpha> = Some (inner', pseq')" and lkb: "inner' b' = Some sats'"
  shows "wf_Sats' fr_new Temporal.Past proj I obs obs ooov\<alpha> ooov\<beta> b' sats'"
proof -
  from clean_up_temporal_mapping_lookup[OF cu lk] obtain inner pseq \<beta>s' where
    mp: "mapping \<alpha> = Some (inner, pseq)"
    and ci: "(\<beta>s', inner') = clean_up_inner_mapping Temporal.Past fr_new I obs (back_index_all_\<beta> \<alpha> back_index) inner"
    by blast
  have wfinner: "\<And>b sats. inner b = Some sats \<Longrightarrow> wf_Sats' fr_old Temporal.Past proj I obs obs ooov\<alpha> ooov\<beta> b sats"
    using wf mp by blast
  show ?thesis
    by (rule clean_up_inner_mapping_preserves[OF ci[symmetric] wfinner le wfobs lkb])
qed


lemma clean_up_temporal_back_index_dom:
  \<comment> \<open>clean_up_temporal keeps back_index' and sats_seqs' on the SAME surviving \<alpha>-domain (both are built from
     the same filtered mapping'''), so the back_index domain conjunct relativises structurally.\<close>
  assumes "clean_up_temporal Temporal.Past fr_new I obs back_index mapping = (back_index', sats_seqs')"
  shows "fst ` set back_index' = dom sats_seqs'"
proof -
  let ?per\<alpha> = "\<lambda>a. case mapping a of None \<Rightarrow> None | Some (inn, ps) \<Rightarrow>
      (let psC = clean_up_pseq fr_new I obs ps;
           (bsC, inC) = clean_up_inner_mapping Temporal.Past fr_new I obs (back_index_all_\<beta> a back_index) inn
       in if bsC = [] \<and> psC = [] then None else Some ((a, bsC), (inC, psC)))"
  let ?m3 = "map the (filter (\<lambda>i. i \<noteq> None) (map ?per\<alpha> (back_index_all_\<alpha> back_index)))"
  have bi: "back_index' = map fst ?m3"
    using assms by (simp add: clean_up_temporal_def Let_def)
  have ss: "sats_seqs' = map_of (map (\<lambda>((a,_),x). (a, x)) ?m3)"
    using assms by (simp add: clean_up_temporal_def Let_def)
  show ?thesis unfolding bi ss by (rule back_index_dom_helper)
qed

definition "wf_sincei' fr wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs obs_ref attrs back_index sats_seqs \<longleftrightarrow>
  \<comment> \<open>frontier-RELATIVISED wf_sincei (Since-local).  Identical to wf_sincei EXCEPT: wf_Sats \<rightarrow> wf_Sats' fr;
     pseq conjunct restricted to the not-yet-expired positions (\<and> fr \<le> i); and the two ooov-domain equalities
     (wf_sincei's L43/L44) — which GC breaks — are dropped, the back_index\<leftrightarrow>sats_seqs tie (kept below) carrying
     the domain structure.  All kept conjuncts are GC-preserved (clean_up_temporal_preserves_sats/_pseq/_back_index_dom).\<close>
  f (1 :: 2) = wm_\<alpha> \<and>
  f (2 :: 2) = wm_\<beta> \<and>
  proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) \<and>
  wf_obs_seq obs \<and>
  attrs (1 :: 2) = fv_tra \<alpha> \<and>
  attrs (2 :: 2) = fv_tra \<beta> \<and>
  FV_tra \<alpha> \<subseteq> FV_tra \<beta> \<and>
  length (attrs 1) \<le> length (attrs 2) \<and>
  distinct (attrs 1) \<and> distinct (attrs 2) \<and>
  (\<forall>(a, bs) \<in> set back_index. \<forall>b \<in> set bs. a = proj b) \<and>
  distinct (back_index_all_\<alpha> back_index) \<and>
  (\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
    Some ((inner, pseq)) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some (sats) \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key
                    \<and> wf_Sats' fr Temporal.Past proj I obs obs_ref ooov\<alpha> ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True)
      \<and> \<alpha>_key \<in> fst ` set back_index \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> alive_tp fr I obs_ref i})
  | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> alive_tp fr I obs_ref i} = {}) \<and>
  (\<forall>b j. (b, j) \<in> ooov\<beta> \<and> alive_tp fr I obs j \<longrightarrow>
     (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats))"

lemma clean_up_pseq_distinct: "distinct pseq \<Longrightarrow> distinct (clean_up_pseq fr I obs pseq)"
  unfolding clean_up_pseq_def by (induct pseq) auto

lemma clean_up_inner_mapping_dom_eq:
  \<comment> \<open>the cleaned inner \<beta>-map's DOMAIN is exactly the surviving \<beta>-list \<beta>s' — both are the keys of the same
     filter-then-map list.  Gives the wf_sincei' G1 conjunct (dom inner = back_index_all_\<beta> \<alpha>) under GC.\<close>
  assumes "clean_up_inner_mapping Temporal.Past f_tp I obs \<beta>s mapping = (\<beta>s', inner')"
  shows "dom inner' = set \<beta>s'"
proof -
  define L where "L = map the (filter (\<lambda>i. i \<noteq> None) (map (\<lambda>b. case mapping b of None \<Rightarrow> None
              | Some sats \<Rightarrow> clean_up_sats Temporal.Past f_tp I obs b sats) \<beta>s))"
  have ie: "inner' = map_of L" using assms by (simp add: clean_up_inner_mapping_def Let_def L_def)
  have be: "\<beta>s' = map fst L" using assms by (simp add: clean_up_inner_mapping_def Let_def L_def split_def)
  have "dom inner' = fst ` set L" using ie by (simp add: dom_map_of_conv_image_fst)
  moreover have "set \<beta>s' = fst ` set L" using be by simp
  ultimately show ?thesis by simp
qed

lemma clean_up_inner_mapping_dom:
  \<comment> \<open>a surviving key of the cleaned inner \<beta>-map was present (Some) in the original — for the \<beta>-membership conjuncts.\<close>
  assumes cu: "clean_up_inner_mapping Temporal.Past f_tp I obs \<beta>s mapping = (\<beta>s', inner')"
      and lk: "inner' b' = Some sats'"
  shows "\<exists>sats. mapping b' = Some sats"
proof -
  have inner'_eq: "inner' = map_of (map the (filter (\<lambda>i. i \<noteq> None)
       (map (\<lambda>b. case mapping b of None \<Rightarrow> None | Some sats \<Rightarrow> clean_up_sats Temporal.Past f_tp I obs b sats) \<beta>s)))"
    using cu by (simp add: clean_up_inner_mapping_def Let_def)
  from lk inner'_eq have "map_of (map the (filter (\<lambda>i. i \<noteq> None)
       (map (\<lambda>b. case mapping b of None \<Rightarrow> None | Some sats \<Rightarrow> clean_up_sats Temporal.Past f_tp I obs b sats) \<beta>s))) b' = Some sats'"
    by simp
  from map_of_clean_lookup[OF this] obtain b where
    someb: "(case mapping b of None \<Rightarrow> None | Some sats \<Rightarrow> clean_up_sats Temporal.Past f_tp I obs b sats) = Some (b', sats')"
    by auto
  show ?thesis
  proof (cases "mapping b")
    case None with someb show ?thesis by simp
  next
    case (Some sats)
    with someb have cs: "clean_up_sats Temporal.Past f_tp I obs b sats = Some (b', sats')" by simp
    have "b' = b" using clean_up_sats_subset[OF cs] by simp
    with Some show ?thesis by auto
  qed
qed

lemma clean_up_inner_mapping_betas_subset:
  \<comment> \<open>the surviving \<beta>-keys of the cleaned inner map are a subset of the input \<beta>s (= back_index's \<beta>-list). For L42.\<close>
  assumes "clean_up_inner_mapping Temporal.Past f_tp I obs \<beta>s mapping = (\<beta>s', inner')"
  shows "set \<beta>s' \<subseteq> set \<beta>s"
proof
  fix x assume xin: "x \<in> set \<beta>s'"
  have bs': "\<beta>s' = map (\<lambda>(\<beta>,_). \<beta>) (map the (filter (\<lambda>i. i \<noteq> None)
       (map (\<lambda>\<beta>. case mapping \<beta> of None \<Rightarrow> None | Some sats \<Rightarrow> clean_up_sats Temporal.Past f_tp I obs \<beta> sats) \<beta>s)))"
    using assms by (simp add: clean_up_inner_mapping_def Let_def)
  from xin have "x \<in> set (map (\<lambda>(\<beta>,_). \<beta>) (map the (filter (\<lambda>i. i \<noteq> None)
       (map (\<lambda>\<beta>. case mapping \<beta> of None \<Rightarrow> None | Some sats \<Rightarrow> clean_up_sats Temporal.Past f_tp I obs \<beta> sats) \<beta>s))))"
    using bs' by simp
  from map_clean_fst_some[OF this] obtain e where
    someE: "Some e \<in> set (map (\<lambda>\<beta>. case mapping \<beta> of None \<Rightarrow> None | Some sats \<Rightarrow> clean_up_sats Temporal.Past f_tp I obs \<beta> sats) \<beta>s)"
    and xe: "x = fst e" by blast
  from someE have "Some e \<in> (\<lambda>\<beta>. case mapping \<beta> of None \<Rightarrow> None | Some sats \<Rightarrow> clean_up_sats Temporal.Past f_tp I obs \<beta> sats) ` set \<beta>s" by simp
  then obtain \<beta>0 where \<beta>0: "\<beta>0 \<in> set \<beta>s"
    and ev: "(case mapping \<beta>0 of None \<Rightarrow> None | Some sats \<Rightarrow> clean_up_sats Temporal.Past f_tp I obs \<beta>0 sats) = Some e" by force
  show "x \<in> set \<beta>s"
  proof (cases "mapping \<beta>0")
    case None with ev show ?thesis by simp
  next
    case (Some sats)
    with ev have cs0: "clean_up_sats Temporal.Past f_tp I obs \<beta>0 sats = Some e" by simp
    obtain b s where bs: "e = (b, s)" by (cases e)
    with cs0 have "clean_up_sats Temporal.Past f_tp I obs \<beta>0 sats = Some (b, s)" by simp
    from clean_up_sats_subset[OF this] have "b = \<beta>0" by simp
    with bs xe \<beta>0 show ?thesis by simp
  qed
qed

lemma clean_up_temporal_back_index_lookup:
  \<comment> \<open>back_index' entry lookup (analogous to clean_up_temporal_mapping_lookup, for back_index' = map fst mapping'''). For L42.\<close>
  assumes cu: "clean_up_temporal Temporal.Past f_tp I obs back_index mapping = (back_index', sats_seqs')"
      and mem: "(a, bs) \<in> set back_index'"
  shows "\<exists>inner pseq inner'. mapping a = Some (inner, pseq)
         \<and> (bs, inner') = clean_up_inner_mapping Temporal.Past f_tp I obs (back_index_all_\<beta> a back_index) inner"
proof -
  let ?per\<alpha> = "\<lambda>\<alpha>. case mapping \<alpha> of None \<Rightarrow> None | Some (inn, ps) \<Rightarrow>
      (let psC = clean_up_pseq f_tp I obs ps;
           (bsC, inC) = clean_up_inner_mapping Temporal.Past f_tp I obs (back_index_all_\<beta> \<alpha> back_index) inn
       in if bsC = [] \<and> psC = [] then None else Some ((\<alpha>, bsC), (inC, psC)))"
  have bi_eq: "back_index' = map fst (map the (filter (\<lambda>i. i \<noteq> None) (map ?per\<alpha> (back_index_all_\<alpha> back_index))))"
    using cu by (simp add: clean_up_temporal_def Let_def)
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
    obtain bsC inC where ci: "clean_up_inner_mapping Temporal.Past f_tp I obs (back_index_all_\<beta> \<alpha>0 back_index) inn = (bsC, inC)"
      by fastforce
    from Some ipe ci ev have "(if bsC = [] \<and> clean_up_pseq f_tp I obs ps = [] then None else Some ((\<alpha>0, bsC), (inC, clean_up_pseq f_tp I obs ps))) = Some e"
      by (simp add: Let_def)
    hence "e = ((\<alpha>0, bsC), (inC, clean_up_pseq f_tp I obs ps))" by (auto split: if_splits)
    with fe have "(a, bs) = (\<alpha>0, bsC)" by simp
    hence ab: "a = \<alpha>0" "bs = bsC" by auto
    from Some ipe ci ab show ?thesis by auto
  qed
qed

lemma clean_up_temporal_dropped_pseq_empty:
  \<comment> \<open>a key present in back_index but ABSENT (None) from the cleaned sats_seqs was DROPPED, which (per the
     clean_up_temporal drop condition \<beta>s'=[] \<and> pseq'=[]) forces its cleaned pseq empty.  This is what gives the
     wf_sincei' None-branch "no live \<alpha>-positions" conjunct {i. (\<alpha>,i)\<in>ooov\<alpha> \<and> fr\<le>i} = \<emptyset>.\<close>
  assumes cu: "clean_up_temporal Temporal.Past f_tp I obs back_index mapping = (back_index', sats_seqs')"
      and lk: "sats_seqs' \<alpha> = None"
      and in\<alpha>s: "\<alpha> \<in> set (back_index_all_\<alpha> back_index)"
      and mp: "mapping \<alpha> = Some (inner, pseq)"
  shows "clean_up_pseq f_tp I obs pseq = []"
proof (rule ccontr)
  assume ne: "clean_up_pseq f_tp I obs pseq \<noteq> []"
  let ?per\<alpha> = "\<lambda>a. case mapping a of None \<Rightarrow> None | Some (inn, ps) \<Rightarrow>
      (let psC = clean_up_pseq f_tp I obs ps;
           (bsC, inC) = clean_up_inner_mapping Temporal.Past f_tp I obs (back_index_all_\<beta> a back_index) inn
       in if bsC = [] \<and> psC = [] then None else Some ((a, bsC), (inC, psC)))"
  obtain bsC inC where ci: "clean_up_inner_mapping Temporal.Past f_tp I obs (back_index_all_\<beta> \<alpha> back_index) inner = (bsC, inC)"
    by (cases "clean_up_inner_mapping Temporal.Past f_tp I obs (back_index_all_\<beta> \<alpha> back_index) inner") auto
  have per\<alpha>: "?per\<alpha> \<alpha> = Some ((\<alpha>, bsC), (inC, clean_up_pseq f_tp I obs pseq))"
    using mp ci ne by (simp add: Let_def)
  have ss_eq: "sats_seqs' = map_of (map (\<lambda>((a,_),x). (a, x))
        (map the (filter (\<lambda>i. i \<noteq> None) (map ?per\<alpha> (back_index_all_\<alpha> back_index)))))"
    using cu by (simp add: clean_up_temporal_def Let_def)
  have inSome: "Some ((\<alpha>, bsC), (inC, clean_up_pseq f_tp I obs pseq)) \<in> set (map ?per\<alpha> (back_index_all_\<alpha> back_index))"
    using in\<alpha>s per\<alpha> by (metis (no_types, lifting) image_eqI set_map)
  have inThe: "((\<alpha>, bsC), (inC, clean_up_pseq f_tp I obs pseq))
        \<in> set (map the (filter (\<lambda>i. i \<noteq> None) (map ?per\<alpha> (back_index_all_\<alpha> back_index))))"
    using inSome by auto (smt (verit) image_iff inSome list.set_map mem_Collect_eq option.sel)
  hence "\<alpha> \<in> fst ` set (map (\<lambda>((a,_),x). (a, x))
        (map the (filter (\<lambda>i. i \<noteq> None) (map ?per\<alpha> (back_index_all_\<alpha> back_index)))))"
    by (force simp: image_iff)
  hence "\<alpha> \<in> dom sats_seqs'" using ss_eq by (simp add: dom_map_of_conv_image_fst)
  thus False using lk by (simp add: domIff)
qed

lemma clean_up_inner_mapping_survivor:
  \<comment> \<open>a \<beta> whose Sat survives clean_up_sats (=Some) stays in the cleaned inner map and its \<beta>-list.\<close>
  assumes cu: "clean_up_inner_mapping Temporal.Past f_tp I obs \<beta>s mapping = (\<beta>s', inner')"
      and bin: "b \<in> set \<beta>s"
      and mb:  "mapping b = Some sats"
      and cs:  "clean_up_sats Temporal.Past f_tp I obs b sats = Some (b, sats')"
  shows "b \<in> set \<beta>s' \<and> inner' b \<noteq> None"
proof -
  let ?fm = "map the (filter (\<lambda>i. i \<noteq> None)
      (map (\<lambda>\<beta>. case mapping \<beta> of None \<Rightarrow> None | Some s \<Rightarrow> clean_up_sats Temporal.Past f_tp I obs \<beta> s) \<beta>s))"
  have inSome: "Some (b, sats') \<in> set (map (\<lambda>\<beta>. case mapping \<beta> of None \<Rightarrow> None | Some s \<Rightarrow> clean_up_sats Temporal.Past f_tp I obs \<beta> s) \<beta>s)"
    using bin mb cs by force
  hence fm: "(b, sats') \<in> set ?fm" by (metis (mono_tags, lifting) image_eqI list.set_map mem_Collect_eq
        option.distinct(1) option.sel set_filter)
  have be: "\<beta>s' = map (\<lambda>(\<beta>,_). \<beta>) ?fm" using cu by (simp add: clean_up_inner_mapping_def Let_def)
  have ie: "inner' = map_of ?fm" using cu by (simp add: clean_up_inner_mapping_def Let_def)
  from fm have "b \<in> set \<beta>s'" unfolding be by force
  moreover from fm ie have "inner' b \<noteq> None" by (simp add: weak_map_of_SomeI)
  ultimately show ?thesis by blast
qed

lemma clean_up_temporal_key_survives:
  \<comment> \<open>an \<alpha> whose cleaned inner \<beta>-list is nonempty survives in back_index' (hence in dom sats_seqs').\<close>
  assumes cu: "clean_up_temporal Temporal.Past f_tp I obs back_index mapping = (back_index', sats_seqs')"
      and ain: "\<alpha> \<in> set (back_index_all_\<alpha> back_index)"
      and mp:  "mapping \<alpha> = Some (inner, pseq)"
      and ci:  "clean_up_inner_mapping Temporal.Past f_tp I obs (back_index_all_\<beta> \<alpha> back_index) inner = (\<beta>s', inner')"
      and bsne:"\<beta>s' \<noteq> []"
  shows "\<alpha> \<in> fst ` set back_index'"
proof -
  let ?per\<alpha> = "\<lambda>a. case mapping a of None \<Rightarrow> None | Some (inn, ps) \<Rightarrow>
      (let psC = clean_up_pseq f_tp I obs ps;
           (bsC, inC) = clean_up_inner_mapping Temporal.Past f_tp I obs (back_index_all_\<beta> a back_index) inn
       in if bsC = [] \<and> psC = [] then None else Some ((a, bsC), (inC, psC)))"
  let ?m3 = "map the (filter (\<lambda>i. i \<noteq> None) (map ?per\<alpha> (back_index_all_\<alpha> back_index)))"
  have bi: "back_index' = map fst ?m3" using cu by (simp add: clean_up_temporal_def Let_def)
  have per: "?per\<alpha> \<alpha> = Some ((\<alpha>, \<beta>s'), (inner', clean_up_pseq f_tp I obs pseq))"
    using mp ci bsne by (simp add: case_prod_beta)
  hence "Some ((\<alpha>, \<beta>s'), (inner', clean_up_pseq f_tp I obs pseq)) \<in> set (map ?per\<alpha> (back_index_all_\<alpha> back_index))"
    using ain by force
  hence inm3: "Some ((\<alpha>, \<beta>s'), (inner', clean_up_pseq f_tp I obs pseq)) \<in> set (filter (\<lambda>i. i \<noteq> None) (map ?per\<alpha> (back_index_all_\<alpha> back_index)))" by simp
  have "((\<alpha>, \<beta>s'), (inner', clean_up_pseq f_tp I obs pseq)) \<in> set ?m3" using inm3 by auto
     (smt (verit) \<open>Some ((\<alpha>, \<beta>s'), inner', clean_up_pseq f_tp I obs pseq) \<in> set (map (\<lambda>a. case mapping a of None \<Rightarrow> None | Some (inn, ps) \<Rightarrow> let psC = clean_up_pseq f_tp I obs ps; (bsC, inC) = clean_up_inner_mapping Temporal.Past f_tp I obs (back_index_all_\<beta> a back_index) inn in if bsC = [] \<and> psC = [] then None else Some ((a, bsC), inC, psC)) (back_index_all_\<alpha> back_index))\<close>
        image_set mem_Collect_eq option.sel setcompr_eq_image)
  hence "(\<alpha>, \<beta>s') \<in> set (map fst ?m3)" by force
  thus ?thesis using bi by force
qed

lemma clean_up_temporal_preserves_wf_sincei':
  \<comment> \<open>THE clean-up preservation: clean_up_temporal at fr_new takes a wf_sincei' fr_old state to a wf_sincei' fr_new state.
     Conjuncts 1-10 are unchanged (don't mention back_index/sats_seqs); the back_index/sats_seqs conjuncts assemble the
     verified preservation lemmas.  (L42 + distinct still sorried; sats_seqs conjunct next.)\<close>
  assumes wf: "wf_sincei' fr_old wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs obs attrs back_index sats_seqs"
      and cu: "(back_index', sats_seqs') = clean_up_temporal Temporal.Past fr_new I obs back_index sats_seqs"
      and le: "fr_old \<le> fr_new"
  shows "wf_sincei' fr_new wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs obs attrs back_index' sats_seqs'"
proof -
  note wfd = wf[unfolded wf_sincei'_def]
  have wfobs: "wf_obs_seq obs" using wfd by blast
  have cu': "clean_up_temporal Temporal.Past fr_new I obs back_index sats_seqs = (back_index', sats_seqs')" using cu by simp
  have bdom: "fst ` set back_index' = dom sats_seqs'" by (rule clean_up_temporal_back_index_dom[OF cu'])
  have dba: "distinct (back_index_all_\<alpha> back_index')"
  proof -
    let ?per\<alpha> = "\<lambda>\<alpha>. case sats_seqs \<alpha> of None \<Rightarrow> None | Some (inn, ps) \<Rightarrow>
        (let psC = clean_up_pseq fr_new I obs ps;
             (bsC, inC) = clean_up_inner_mapping Temporal.Past fr_new I obs (back_index_all_\<beta> \<alpha> back_index) inn
         in if bsC = [] \<and> psC = [] then None else Some ((\<alpha>, bsC), (inC, psC)))"
    have bi: "back_index' = map fst (map the (filter (\<lambda>i. i \<noteq> None) (map ?per\<alpha> (back_index_all_\<alpha> back_index))))"
      using cu' by (simp add: clean_up_temporal_def Let_def)
    have cond: "\<And>\<alpha>. \<alpha> \<in> set (back_index_all_\<alpha> back_index) \<Longrightarrow> ?per\<alpha> \<alpha> \<noteq> None \<Longrightarrow> fst (fst (the (?per\<alpha> \<alpha>))) = \<alpha>"
      by (auto split: option.splits prod.splits if_splits simp: Let_def)
    have "back_index_all_\<alpha> back_index' = map (\<lambda>e. fst (fst e)) (map the (filter (\<lambda>i. i \<noteq> None) (map ?per\<alpha> (back_index_all_\<alpha> back_index))))"
      unfolding bi by (simp add: back_index_all_\<alpha>_def o_def case_prod_beta)
    also have "\<dots> = filter (\<lambda>\<alpha>. ?per\<alpha> \<alpha> \<noteq> None) (back_index_all_\<alpha> back_index)"
      by (rule map_fstfst_clean_eq_filter[OF cond])
    finally have eq: "back_index_all_\<alpha> back_index' = filter (\<lambda>\<alpha>. ?per\<alpha> \<alpha> \<noteq> None) (back_index_all_\<alpha> back_index)" .
    have "distinct (back_index_all_\<alpha> back_index)" using wfd by blast
    thus ?thesis unfolding eq by (simp add: distinct_filter)
  qed
  show ?thesis unfolding wf_sincei'_def
  proof (intro conjI)
    show "f (1::2) = wm_\<alpha>" using wfd by blast
    show "f (2::2) = wm_\<beta>" using wfd by blast
    show "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)" using wfd by blast
    show "wf_obs_seq obs" by (rule wfobs)
    show "attrs (1::2) = fv_tra \<alpha>" using wfd by blast
    show "attrs (2::2) = fv_tra \<beta>" using wfd by blast
    show "FV_tra \<alpha> \<subseteq> FV_tra \<beta>" using wfd by blast
    show "length (attrs 1) \<le> length (attrs 2)" using wfd by blast
    show "distinct (attrs 1)" using wfd by blast
    show "distinct (attrs 2)" using wfd by blast
    show "\<forall>(a, bs)\<in>set back_index'. \<forall>b\<in>set bs. a = proj b"
    proof safe
      fix a bs b assume abm: "(a, bs) \<in> set back_index'" and bm: "b \<in> set bs"
      from clean_up_temporal_back_index_lookup[OF cu' abm] obtain inner pseq inner' where
        ci: "(bs, inner') = clean_up_inner_mapping Temporal.Past fr_new I obs (back_index_all_\<beta> a back_index) inner" by blast
      from clean_up_inner_mapping_betas_subset[OF ci[symmetric]] bm have "b \<in> set (back_index_all_\<beta> a back_index)" by auto
      from back_index_all_\<beta>_mem[OF this] obtain vals where abi: "(a, vals) \<in> set back_index" and bvals: "b \<in> set vals" by blast
      have "\<forall>(x, vs)\<in>set back_index. \<forall>v\<in>set vs. x = proj v" using wfd by blast
      with abi bvals show "a = proj b" by fastforce
    qed
    show "distinct (back_index_all_\<alpha> back_index')" by (rule dba)
    show "\<forall>\<alpha>_key \<beta>_key. case sats_seqs' \<alpha>_key of
        Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
            Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats' fr_new Temporal.Past proj I obs obs ooov\<alpha> ooov\<beta> \<beta>_key sats
          | None \<Rightarrow> True)
          \<and> \<alpha>_key \<in> fst ` set back_index' \<and> set (back_index_all_\<beta> \<alpha>_key back_index') = dom inner \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> alive_tp fr_new I obs i})
      | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index' \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> alive_tp fr_new I obs i} = {}"
    proof (intro allI)
      fix \<alpha>_key \<beta>_key
      show "case sats_seqs' \<alpha>_key of
          Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
              Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats' fr_new Temporal.Past proj I obs obs ooov\<alpha> ooov\<beta> \<beta>_key sats
            | None \<Rightarrow> True)
            \<and> \<alpha>_key \<in> fst ` set back_index' \<and> set (back_index_all_\<beta> \<alpha>_key back_index') = dom inner \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> alive_tp fr_new I obs i})
        | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index' \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> alive_tp fr_new I obs i} = {}"
      proof (cases "sats_seqs' \<alpha>_key")
        case None
        note lk = None
        hence "\<alpha>_key \<notin> dom sats_seqs'" by (simp add: domIff)
        hence \<alpha>nbi: "\<alpha>_key \<notin> fst ` set back_index'" using bdom by simp
        from wfd have pk:
          "case sats_seqs \<alpha>_key of
             Some (inn, ps) \<Rightarrow> distinct ps \<and> (case inn \<beta>_key of
                 Some s \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats' fr_old Temporal.Past proj I obs obs ooov\<alpha> ooov\<beta> \<beta>_key s
               | None \<Rightarrow> True)
               \<and> \<alpha>_key \<in> fst ` set back_index \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inn \<and> (set ps = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> alive_tp fr_old I obs i})
           | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> alive_tp fr_old I obs i} = {}"
          by auto
        have empty: "{i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> alive_tp fr_new I obs i} = {}"
        proof (cases "sats_seqs \<alpha>_key")
          case None
          hence "{i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> alive_tp fr_old I obs i} = {}" using pk by simp
          thus ?thesis using alive_tp_antimono_fr[OF wfobs le] by blast
        next
          case (Some ip)
          obtain inner pseq where ipe: "ip = (inner, pseq)" by (cases ip)
          with Some have mp: "sats_seqs \<alpha>_key = Some (inner, pseq)" by simp
          have inbi: "\<alpha>_key \<in> fst ` set back_index" using pk mp by simp
          hence in\<alpha>s: "\<alpha>_key \<in> set (back_index_all_\<alpha> back_index)" by (simp add: set_back_index_all_\<alpha>)
          have setp: "set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> alive_tp fr_old I obs i}" using pk mp by simp
          have "clean_up_pseq fr_new I obs pseq = []"
            by (rule clean_up_temporal_dropped_pseq_empty[OF cu' lk in\<alpha>s mp])
          moreover have "set (clean_up_pseq fr_new I obs pseq) = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> alive_tp fr_new I obs i}"
            by (rule clean_up_pseq_relativised[OF setp le wfobs])
          ultimately show ?thesis by simp
        qed
        from lk \<alpha>nbi empty show ?thesis by simp
      next
        case (Some ip)
        obtain inner' pseq' where ipe: "ip = (inner', pseq')" by (cases ip)
        with Some have lk: "sats_seqs' \<alpha>_key = Some (inner', pseq')" by simp
        from clean_up_temporal_mapping_lookup[OF cu' lk] obtain inner pseq \<beta>s' where
          mp: "sats_seqs \<alpha>_key = Some (inner, pseq)"
          and psq: "pseq' = clean_up_pseq fr_new I obs pseq"
          and ci: "(\<beta>s', inner') = clean_up_inner_mapping Temporal.Past fr_new I obs (back_index_all_\<beta> \<alpha>_key back_index) inner"
          by blast
        from wfd have preall: "\<forall>a b. case sats_seqs a of
            Some (inn, ps) \<Rightarrow> distinct ps \<and> (case inn b of
                Some s \<Rightarrow> b \<in> fst ` ooov\<beta> \<and> a = proj b \<and> wf_Sats' fr_old Temporal.Past proj I obs obs ooov\<alpha> ooov\<beta> b s
              | None \<Rightarrow> True)
              \<and> a \<in> fst ` set back_index \<and> set (back_index_all_\<beta> a back_index) = dom inn \<and> (set ps = {i. (a, i) \<in> ooov\<alpha> \<and> alive_tp fr_old I obs i})
          | None \<Rightarrow> a \<notin> fst ` set back_index \<and> {i. (a, i) \<in> ooov\<alpha> \<and> alive_tp fr_old I obs i} = {}" by auto
        have pre\<alpha>\<beta>: "distinct pseq \<and> (case inner \<beta>_key of
                Some s \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats' fr_old Temporal.Past proj I obs obs ooov\<alpha> ooov\<beta> \<beta>_key s
              | None \<Rightarrow> True)
              \<and> \<alpha>_key \<in> fst ` set back_index \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> alive_tp fr_old I obs i})"
          using preall[rule_format, of \<alpha>_key \<beta>_key] mp by simp
        have wfall: "\<And>a inn ps b s. sats_seqs a = Some (inn, ps) \<Longrightarrow> inn b = Some s
              \<Longrightarrow> wf_Sats' fr_old Temporal.Past proj I obs obs ooov\<alpha> ooov\<beta> b s"
        proof -
          fix a inn ps b s
          assume A: "sats_seqs a = Some (inn, ps)" and B: "inn b = Some s"
          from preall[rule_format, of a b] A B
          show "wf_Sats' fr_old Temporal.Past proj I obs obs ooov\<alpha> ooov\<beta> b s" by simp
        qed
        have dp: "distinct pseq" using pre\<alpha>\<beta> by simp
        have dpseq': "distinct pseq'" using psq dp by (simp add: clean_up_pseq_distinct)
        have inbi: "\<alpha>_key \<in> fst ` set back_index'" using lk bdom by (auto simp: domIff)
        have pseqrel: "set pseq' = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> alive_tp fr_new I obs i}"
        proof -
          have sp: "set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> alive_tp fr_old I obs i}" using pre\<alpha>\<beta> by simp
          have "set (clean_up_pseq fr_new I obs pseq) = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> alive_tp fr_new I obs i}"
            by (rule clean_up_pseq_relativised[OF sp le wfobs])
          thus ?thesis using psq by simp
        qed
        have innercase: "case inner' \<beta>_key of
              Some s \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats' fr_new Temporal.Past proj I obs obs ooov\<alpha> ooov\<beta> \<beta>_key s
            | None \<Rightarrow> True"
        proof (cases "inner' \<beta>_key")
          case None thus ?thesis by simp
        next
          case (Some s)
          from clean_up_inner_mapping_dom[OF ci[symmetric] Some] obtain so where iso: "inner \<beta>_key = Some so" by blast
          have memb: "\<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key" using pre\<alpha>\<beta> iso by (simp split: option.splits)
          have "wf_Sats' fr_new Temporal.Past proj I obs obs ooov\<alpha> ooov\<beta> \<beta>_key s"
            by (rule clean_up_temporal_preserves_sats[OF cu' wfall le wfobs lk Some])
          with memb Some show ?thesis by simp
        qed
        have g1: "set (back_index_all_\<beta> \<alpha>_key back_index') = dom inner'"
        proof -
          from inbi obtain bs0 where mem0: "(\<alpha>_key, bs0) \<in> set back_index'" by (auto simp: image_iff)
          from clean_up_temporal_back_index_lookup[OF cu' mem0] obtain inner0 pseq0 inner'0 where
            mp0: "sats_seqs \<alpha>_key = Some (inner0, pseq0)"
            and ci0: "(bs0, inner'0) = clean_up_inner_mapping Temporal.Past fr_new I obs (back_index_all_\<beta> \<alpha>_key back_index) inner0" by blast
          from mp0 mp have ie0: "inner0 = inner" by simp
          from ci0 have ci0': "(bs0, inner'0) = clean_up_inner_mapping Temporal.Past fr_new I obs (back_index_all_\<beta> \<alpha>_key back_index) inner"
            using ie0 by simp
          have bbs: "bs0 = \<beta>s'" using ci0' ci by (metis Pair_inject)
          have "back_index_all_\<beta> \<alpha>_key back_index' = bs0" by (rule back_index_all_\<beta>_distinct_eq[OF mem0 dba])
          hence "back_index_all_\<beta> \<alpha>_key back_index' = \<beta>s'" using bbs by simp
          moreover have "dom inner' = set \<beta>s'" by (rule clean_up_inner_mapping_dom_eq[OF ci[symmetric]])
          ultimately show ?thesis by simp
        qed
        show ?thesis using lk dpseq' innercase inbi pseqrel g1 by (simp split: option.splits)
      qed
    qed
    show "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> alive_tp fr_new I obs j \<longrightarrow>
        (\<exists>inner pseq sats. sats_seqs' (proj b) = Some (inner, pseq) \<and> inner b = Some sats)"
    proof (intro allI impI, elim conjE)
      fix b j assume bj: "(b, j) \<in> ooov\<beta>" and aj_new: "alive_tp fr_new I obs j"
      have aj_old: "alive_tp fr_old I obs j" using alive_tp_antimono_fr[OF wfobs le] aj_new by blast
      from wfd have OLDdt: "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> alive_tp fr_old I obs j \<longrightarrow>
          (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats)" by blast
      from wfd have preall: "\<forall>a b. case sats_seqs a of
          Some (inn, ps) \<Rightarrow> distinct ps \<and> (case inn b of
              Some s \<Rightarrow> b \<in> fst ` ooov\<beta> \<and> a = proj b \<and> wf_Sats' fr_old Temporal.Past proj I obs obs ooov\<alpha> ooov\<beta> b s
            | None \<Rightarrow> True)
            \<and> a \<in> fst ` set back_index \<and> set (back_index_all_\<beta> a back_index) = dom inn \<and> (set ps = {i. (a, i) \<in> ooov\<alpha> \<and> alive_tp fr_old I obs i})
        | None \<Rightarrow> a \<notin> fst ` set back_index \<and> {i. (a, i) \<in> ooov\<alpha> \<and> alive_tp fr_old I obs i} = {}" by auto
      from OLDdt bj aj_old obtain inner_b pseq_b sats_b where
        sqb: "sats_seqs (proj b) = Some (inner_b, pseq_b)" and innb: "inner_b b = Some sats_b" by blast
      have wfsb: "wf_Sats' fr_old Temporal.Past proj I obs obs ooov\<alpha> ooov\<beta> b sats_b"
        using preall[rule_format, of "proj b" b] sqb innb by (simp split: option.splits)
      have dompk: "set (back_index_all_\<beta> (proj b) back_index) = dom inner_b"
        using preall[rule_format, of "proj b" b] sqb by simp
      have projbi: "proj b \<in> fst ` set back_index"
        using preall[rule_format, of "proj b" b] sqb by simp
      have seqjj: "(b, j, j) \<in> SEQ proj ooov\<alpha> ooov\<beta>" using bj by (auto simp: SEQ_def)
      have cov: "(\<exists>s\<in>set (active sats_b). j \<in> {lowest_tp s..highest_tp s}) \<or> (\<exists>s\<in>set (parked sats_b). beta_tp s = j)"
      proof -
        have c6: "\<forall>i j'. (b, i, j') \<in> SEQ proj ooov\<alpha> ooov\<beta> \<longrightarrow> alive_tp fr_old I obs j' \<longrightarrow>
              (if \<exists>k. (b, k, j') \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j' k
               then \<exists>s\<in>set (active sats_b). j' \<in> {lowest_tp s..highest_tp s}
               else \<exists>s\<in>set (parked sats_b). beta_tp s = j')"
          using wfsb[unfolded wf_Sats'_def] by blast
        have "if \<exists>k. (b, k, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j k
              then \<exists>s\<in>set (active sats_b). j \<in> {lowest_tp s..highest_tp s}
              else \<exists>s\<in>set (parked sats_b). beta_tp s = j"
          using c6 seqjj aj_old by blast
        thus ?thesis by (auto split: if_splits)
      qed
      have alive_sat: "(\<exists>s\<in>set (active sats_b). alive_act fr_new I obs s) \<or> (\<exists>s\<in>set (parked sats_b). alive_park fr_new I obs s)"
        using cov
      proof
        assume "\<exists>s\<in>set (active sats_b). j \<in> {lowest_tp s..highest_tp s}"
        then obtain s where s: "s \<in> set (active sats_b)" and js: "j \<le> highest_tp s" by auto
        have "alive_tp fr_new I obs (highest_tp s)" using alive_tp_mono[OF wfobs js aj_new] .
        thus ?thesis using s by (auto simp: alive_act_def)
      next
        assume "\<exists>s\<in>set (parked sats_b). beta_tp s = j"
        then obtain s where s: "s \<in> set (parked sats_b)" and bs: "beta_tp s = j" by auto
        have "alive_tp fr_new I obs (beta_tp s)" using bs aj_new by simp
        thus ?thesis using s by (auto simp: alive_park_def)
      qed
      from clean_up_sats_alive_survives[OF alive_sat] obtain sats_b' where
        cs: "clean_up_sats Temporal.Past fr_new I obs b sats_b = Some (b, sats_b')" by blast
      have bin: "b \<in> set (back_index_all_\<beta> (proj b) back_index)" using innb dompk by auto
      obtain \<beta>s' inner'_im where ci: "clean_up_inner_mapping Temporal.Past fr_new I obs (back_index_all_\<beta> (proj b) back_index) inner_b = (\<beta>s', inner'_im)"
        by fastforce
      from clean_up_inner_mapping_survivor[OF ci bin innb cs]
      have b\<beta>s': "b \<in> set \<beta>s'" and innim: "inner'_im b \<noteq> None" by auto
      have ain\<alpha>: "proj b \<in> set (back_index_all_\<alpha> back_index)" using projbi by (simp add: set_back_index_all_\<alpha>)
      have bsne: "\<beta>s' \<noteq> []" using b\<beta>s' by auto
      have "proj b \<in> fst ` set back_index'"
        by (rule clean_up_temporal_key_survives[OF cu[symmetric] ain\<alpha> sqb ci bsne])
      hence "proj b \<in> dom sats_seqs'"
        using clean_up_temporal_back_index_dom[OF cu[symmetric]] by simp
      then obtain inner'' pseq'' where ss': "sats_seqs' (proj b) = Some (inner'', pseq'')" by auto
      from clean_up_temporal_mapping_lookup[OF cu[symmetric] ss'] obtain inner2 pseq2 \<beta>s2 where
        mp2: "sats_seqs (proj b) = Some (inner2, pseq2)"
        and ci2: "(\<beta>s2, inner'') = clean_up_inner_mapping Temporal.Past fr_new I obs (back_index_all_\<beta> (proj b) back_index) inner2" by blast
      have "inner2 = inner_b" using mp2 sqb by simp
      with ci2 ci have "inner'' = inner'_im" by (metis Pair_inject)
      hence "inner'' b \<noteq> None" using innim by simp
      then obtain sats'' where "inner'' b = Some sats''" by auto
      thus "\<exists>inner pseq sats. sats_seqs' (proj b) = Some (inner, pseq) \<and> inner b = Some sats" using ss' by blast
    qed
  qed
qed

lemma wf_Sats'_cong:
  \<comment> \<open>relativised analogue of wf_Sats_cong (Temporal.thy:217): wf_Sats' is invariant under ooov changes that
     agree on (proj v,\<sqdot>)/(v,\<sqdot>) — alive_tp is ooov-independent so the relativisation does not affect congruence.\<close>
  assumes a: "\<forall>j. ((proj v, j) \<in> ooov\<alpha>') = ((proj v, j) \<in> ooov\<alpha>)"
      and b: "\<forall>j. ((v, j) \<in> ooov\<beta>') = ((v, j) \<in> ooov\<beta>)"
  shows "wf_Sats' fr mode proj I obs obs ooov\<alpha>' ooov\<beta>' v sats = wf_Sats' fr mode proj I obs obs ooov\<alpha> ooov\<beta> v sats"
  using a b by (simp add: wf_Sats'_def wf_Sat_pre_def wf_Sat'_def active_beta_def SEQ_def region_subsumes_def)

lemma wf_Sats'_empty_no_alive_beta:
  \<comment> \<open>an empty buffer Sats [] [] is wf_Sats' at value v whenever v has NO alive \<beta>: every SEQ point (v,i,j) has
     (v,j)\<in>ooov\<beta> (SEQ_def), so an alive anchor j is ruled out \<Longrightarrow> the alive-guarded coverage c6' holds vacuously;
     all other conjuncts are \<forall> over the empty active/parked lists.  This is the base the \<beta>-heart needs in the
     wf_sincei'_insert_beta None branch (key freshly created / GC-nulled has no alive \<beta> by the wf_sincei' invariant).\<close>
  assumes "\<forall>j. (v, j) \<in> ooov\<beta> \<longrightarrow> \<not> alive_tp fr I obs j"
  shows "wf_Sats' fr Temporal.Past proj I obs obs ooov\<alpha> ooov\<beta> v (Sats [] [])"
  unfolding wf_Sats'_def using assms by (auto simp: SEQ_def)


lemma update_alpha_sats_kept_wf':
  \<comment> \<open>relativised copy of Temporal.update_alpha_sats_kept_wf@8645 — COVERAGE-AGNOSTIC (uses only the per-Sat
     wf_Sat/sorted/\<not>overlap/eok conjuncts, which wf_Sats' shares); proof identical modulo wf_Sats_def\<rightarrow>wf_Sats'_def.\<close>
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats' fr Temporal.Past proj I obs obs ooov\<alpha> ooov\<beta> v sats"
      and inv':  "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>' \<and> alive_tp fr I obs k}"
      and dist': "distinct pseq'"
      and sub:   "ooov\<alpha> \<subseteq> ooov\<alpha>'"
  defines active'_def: "active' \<equiv> map (\<lambda>sat. pseq_fn_sat Temporal.Past sat pseq') (active sats)"
  shows "(\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Past active' [] [] [] obs I)). wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v s)
       \<and> sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (fst (split_on_opt_time_active Temporal.Past active' [] [] [] obs I))
       \<and> \<not> overlap (fst (split_on_opt_time_active Temporal.Past active' [] [] [] obs I)) Temporal.Past
       \<and> (\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Past active' [] [] [] obs I)). sat_endpoints_ok I obs s)"
proof -
  have aC1: "\<forall>s\<in>set (active sats). wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s" using wf by (simp add: wf_Sats'_def)
  have aC2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (active sats)" using wf by (simp add: wf_Sats'_def)
  have aC4: "\<not> overlap (active sats) Temporal.Past" using wf by (simp add: wf_Sats'_def)
  have aC6: "\<forall>s\<in>set (active sats). sat_endpoints_ok I obs s" using wf by (simp add: wf_Sats'_def)
  have sats0wf: "\<forall>s\<in>set (active sats). wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s \<and> sat_endpoints_ok I obs s"
    using aC1 aC6 by blast
  have salive: "\<forall>s\<in>set (active sats). alive_tp fr I obs (highest_tp s)" using wf by (simp add: wf_Sats'_def alive_act_def)
  have keptupd_wf: "\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Past active' [] [] [] obs I)) \<union> set (fst (snd (split_on_opt_time_active Temporal.Past active' [] [] [] obs I))). wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v s"
    unfolding active'_def
    by (rule split_active_alpha_wf_alive[where proj=proj and v=v, OF wfobs inv' dist' sub salive sats0wf]) auto
  have kept_wf: "\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Past active' [] [] [] obs I)). wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v s"
    using keptupd_wf by blast
  have keptupd_eok: "\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Past active' [] [] [] obs I)) \<union> set (fst (snd (split_on_opt_time_active Temporal.Past active' [] [] [] obs I))). sat_endpoints_ok I obs s"
    unfolding active'_def
    by (rule split_active_alpha_eok_alive[where proj=proj and v=v, OF wfobs inv' dist' sub salive sats0wf]) auto
  have kept_eok: "\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Past active' [] [] [] obs I)). sat_endpoints_ok I obs s"
    using keptupd_eok by blast
  have kept_sorted: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (fst (split_on_opt_time_active Temporal.Past active' [] [] [] obs I))"
    unfolding active'_def by (rule sorted_kept_active[OF aC2])
  have kept_nov: "\<not> overlap (fst (split_on_opt_time_active Temporal.Past active' [] [] [] obs I)) Temporal.Past"
    unfolding active'_def by (rule no_overlap_kept_active'[OF aC1 aC2 aC4 wfobs salive]) (rule kept_wf[unfolded active'_def])
  show ?thesis using kept_wf kept_sorted kept_nov kept_eok by blast
qed

lemma update_alpha_parked'_ready':
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats' fr Temporal.Past proj I obs obs ooov\<alpha> ooov\<beta> v sats"
      and inv':  "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>' \<and> alive_tp fr I obs k}"
      and dist': "distinct pseq'"
      and sub:   "ooov\<alpha> \<subseteq> ooov\<alpha>'"
  shows "\<forall>s\<in>set (map (\<lambda>sat. pseq_fn_seq Temporal.Past sat pseq') (parked sats)).
           (v, beta_tp s) \<in> ooov\<beta> \<and> sequence s = up (get_pseq Temporal.Past (beta_tp s) pseq') \<and> alive_tp fr I obs (beta_tp s)"
proof
  fix s assume "s \<in> set (map (\<lambda>sat. pseq_fn_seq Temporal.Past sat pseq') (parked sats))"
  then obtain s0 where s0: "s0 \<in> set (parked sats)"
    and s_eq: "s = pseq_fn_seq Temporal.Past s0 pseq'" by auto
  have btp: "beta_tp s = beta_tp s0" using s_eq by (simp add: pseq_fn_seq_beta_tp)
  have palive: "\<forall>s\<in>set (parked sats). alive_tp fr I obs (beta_tp s)" using wf by (simp add: wf_Sats'_def alive_park_def)
  have aliveb: "alive_tp fr I obs (beta_tp s0)" using palive s0 by blast
  have C8: "\<forall>s\<in>set (parked sats). (v, beta_tp s) \<in> ooov\<beta>" using wf by (simp add: wf_Sats'_def)
  have C7: "\<forall>s\<in>set (parked sats). \<forall>k\<in>{beta_tp s + 1..sequence s}. (proj v, k) \<in> ooov\<alpha>"
    using wf by (simp add: wf_Sats'_def)
  have mem: "(v, beta_tp s0) \<in> ooov\<beta>" using C8 s0 by blast
  have run: "\<forall>k\<in>{beta_tp s0 + 1 .. sequence s0}. (proj v, k) \<in> ooov\<alpha>" using C7 s0 by blast
  have seq: "sequence s = up (get_pseq Temporal.Past (beta_tp s0) pseq')"
    using s_eq pseq_fn_seq_ready_alive[where proj=proj and v=v, OF inv' dist' sub run aliveb wfobs] by simp
  show "(v, beta_tp s) \<in> ooov\<beta> \<and> sequence s = up (get_pseq Temporal.Past (beta_tp s) pseq') \<and> alive_tp fr I obs (beta_tp s)"
    using mem btp seq aliveb by simp
qed

lemma update_alpha_sats_parked_wf':
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats' fr Temporal.Past proj I obs obs ooov\<alpha> ooov\<beta> v sats"
      and inv':  "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>' \<and> alive_tp fr I obs k}"
      and dist': "distinct pseq'"
      and sub:   "ooov\<alpha> \<subseteq> ooov\<alpha>'"
  defines parked'_def: "parked' \<equiv> map (\<lambda>sat. pseq_fn_seq Temporal.Past sat pseq') (parked sats)"
  shows "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) (fst (split_on_opt_time_passive Temporal.Past parked' [] [] [] obs I))
       \<and> (\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Past parked' [] [] [] obs I)). \<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> ooov\<alpha>')
       \<and> (\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Past parked' [] [] [] obs I)). (v, beta_tp s) \<in> ooov\<beta>)"
proof -
  have pC3: "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) (parked sats)" using wf by (simp add: wf_Sats'_def)
  have pC7: "\<forall>s\<in>set (parked sats). \<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> ooov\<alpha>" using wf by (simp add: wf_Sats'_def)
  have pC8: "\<forall>s\<in>set (parked sats). (v, beta_tp s) \<in> ooov\<beta>" using wf by (simp add: wf_Sats'_def)
  have palive: "\<forall>s\<in>set (parked sats). alive_tp fr I obs (beta_tp s)" using wf by (simp add: wf_Sats'_def alive_park_def)
  have parked'_sorted: "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) parked'"
    using pC3 by (simp add: parked'_def sorted_wrt_map pseq_fn_seq_beta_tp)
  have C3: "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) (fst (split_on_opt_time_passive Temporal.Past parked' [] [] [] obs I))"
    by (rule sorted_parked_still[OF parked'_sorted])
  have parked'_ready: "\<forall>s\<in>set parked'. beta_tp s \<le> sequence s \<and> (\<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> ooov\<alpha>')"
  proof
    fix s assume "s \<in> set parked'"
    then obtain s0 where s0: "s0 \<in> set (parked sats)" and s_eq: "s = pseq_fn_seq Temporal.Past s0 pseq'"
      by (auto simp: parked'_def)
    have aliveb: "alive_tp fr I obs (beta_tp s0)" using palive s0 by blast
    have s0run: "\<forall>k\<in>{beta_tp s0 + 1 .. sequence s0}. (proj v, k) \<in> ooov\<alpha>" using pC7 s0 by blast
    have run': "\<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> ooov\<alpha>'"
      using s_eq pseq_fn_seq_run_alive[where proj=proj and v=v, OF inv' sub s0run] by simp
    have ready: "sequence s = up (get_pseq Temporal.Past (beta_tp s0) pseq')"
      using s_eq pseq_fn_seq_ready_alive[where proj=proj and v=v, OF inv' dist' sub s0run aliveb wfobs] by simp
    have bt: "beta_tp s = beta_tp s0" using s_eq by (simp add: pseq_fn_seq_beta_tp)
    have "beta_tp s \<le> sequence s" using ready bt up_get_pseq_Past_ge[of "beta_tp s0" pseq'] by simp
    thus "beta_tp s \<le> sequence s \<and> (\<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> ooov\<alpha>')" using run' by blast
  qed
  have C7: "\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Past parked' [] [] [] obs I)). \<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> ooov\<alpha>'"
    by (rule split_passive_old_run) (simp_all add: parked'_ready)
  have parked'_beta: "\<forall>s\<in>set parked'. (v, beta_tp s) \<in> ooov\<beta>"
  proof
    fix s assume "s \<in> set parked'"
    then obtain s0 where s0: "s0 \<in> set (parked sats)" and s_eq: "s = pseq_fn_seq Temporal.Past s0 pseq'"
      by (auto simp: parked'_def)
    have "(v, beta_tp s0) \<in> ooov\<beta>" using pC8 s0 by blast
    thus "(v, beta_tp s) \<in> ooov\<beta>" using s_eq by (simp add: pseq_fn_seq_beta_tp)
  qed
  have C8: "\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Past parked' [] [] [] obs I)). (v, beta_tp s) \<in> ooov\<beta>"
    by (rule split_passive_old_beta\<beta>) (simp_all add: parked'_beta)
  show ?thesis using C3 C7 C8 by blast
qed

lemma update_alpha_sats_updates_wf':
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats' fr Temporal.Past proj I obs obs ooov\<alpha> ooov\<beta> v sats"
      and inv':  "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>' \<and> alive_tp fr I obs k}"
      and dist': "distinct pseq'"
      and sub:   "ooov\<alpha> \<subseteq> ooov\<alpha>'"
  defines active'_def: "active' \<equiv> map (\<lambda>sat. pseq_fn_sat Temporal.Past sat pseq') (active sats)"
      and parked'_def: "parked' \<equiv> map (\<lambda>sat. pseq_fn_seq Temporal.Past sat pseq') (parked sats)"
  shows "\<forall>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Past parked' [] [] [] obs I))
               @ fst (snd (split_on_opt_time_active Temporal.Past active' [] [] [] obs I))).
           wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v s \<and> sat_endpoints_ok I obs s"
proof -
  have aC1: "\<forall>s\<in>set (active sats). wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s" using wf by (simp add: wf_Sats'_def)
  have aC6: "\<forall>s\<in>set (active sats). sat_endpoints_ok I obs s" using wf by (simp add: wf_Sats'_def)
  have sats0wf: "\<forall>s\<in>set (active sats). wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s \<and> sat_endpoints_ok I obs s"
    using aC1 aC6 by blast
  have salive: "\<forall>s\<in>set (active sats). alive_tp fr I obs (highest_tp s)" using wf by (simp add: wf_Sats'_def alive_act_def)
  have updated_wf: "\<forall>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Past active' [] [] [] obs I))). wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v s"
    unfolding active'_def
    using split_active_alpha_wf_alive[where proj=proj and v=v, OF wfobs inv' dist' sub salive sats0wf, of "[]" "[]" "[]"] by auto
  have updated_eok: "\<forall>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Past active' [] [] [] obs I))). sat_endpoints_ok I obs s"
    unfolding active'_def
    using split_active_alpha_eok_alive[where proj=proj and v=v, OF wfobs inv' dist' sub salive sats0wf, of "[]" "[]" "[]"] by auto
  have ready': "\<forall>s\<in>set parked'. (v, beta_tp s) \<in> ooov\<beta> \<and> sequence s = up (get_pseq Temporal.Past (beta_tp s) pseq') \<and> alive_tp fr I obs (beta_tp s)"
    unfolding parked'_def by (rule update_alpha_parked'_ready'[OF wfobs wf inv' dist' sub])
  have unparked_wf: "\<forall>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Past parked' [] [] [] obs I))). wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v s"
    by (rule split_passive_new_wf_alive[where proj=proj and v=v, OF wfobs inv' dist' ready']) simp
  have unparked_eok: "\<forall>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Past parked' [] [] [] obs I))). sat_endpoints_ok I obs s"
    by (rule split_passive_new_eok) simp
  show ?thesis using updated_wf updated_eok unparked_wf unparked_eok by auto
qed

lemma update_time_parked'_ready':
  \<comment> \<open>alive (wf_Sats') analog of update_time_parked'_ready: the parked seq's stored sequence equals its get_pseq reach
     over the ALIVE pseq' (over obs_ref).  Same maximality argument; uses get_pseq_run_complete_alive / get_pseq_run_
     alpha_alive (the alive anchor beta_tp s is alive over obs_ref by wf_Sats's alive_park).\<close>
  assumes wf:    "wf_Sats' fr Temporal.Past proj I obs obs_ref ooov\<alpha> ooov\<beta> v sats"
      and inv':  "set pseq' = {k. (proj v, k) \<in> ooov\<alpha> \<and> alive_tp fr I obs_ref k}"
      and dist': "distinct pseq'"
      and pmax:  "parked_seq_maximal proj ooov\<alpha> v sats"
      and wfref: "wf_obs_seq obs_ref"
  shows "\<forall>s\<in>set (parked sats). (v, beta_tp s) \<in> ooov\<beta> \<and> sequence s = up (get_pseq Temporal.Past (beta_tp s) pseq')"
proof
  fix s assume sin: "s \<in> set (parked sats)"
  have b: "(v, beta_tp s) \<in> ooov\<beta>" using wf sin by (simp add: wf_Sats'_def)
  have run: "\<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> ooov\<alpha>" using wf sin by (simp add: wf_Sats'_def)
  have aliveb: "alive_tp fr I obs_ref (beta_tp s)" using wf sin by (simp add: wf_Sats'_def alive_park_def)
  have tpS: "beta_tp s \<le> sequence s" and mx: "(proj v, sequence s + 1) \<notin> ooov\<alpha>"
    using pmax sin by (simp_all add: parked_seq_maximal_def)
  have run': "\<forall>k. beta_tp s < k \<and> k \<le> sequence s \<longrightarrow> (proj v, k) \<in> ooov\<alpha>" using run by auto
  have lower: "sequence s \<le> up (get_pseq Temporal.Past (beta_tp s) pseq')"
    by (rule get_pseq_run_complete_alive[where proj=proj and v=v, OF inv' dist' run' aliveb wfref])
  have upper: "up (get_pseq Temporal.Past (beta_tp s) pseq') \<le> sequence s"
  proof (rule ccontr)
    assume "\<not> up (get_pseq Temporal.Past (beta_tp s) pseq') \<le> sequence s"
    hence ge: "sequence s + 1 \<le> up (get_pseq Temporal.Past (beta_tp s) pseq')" by simp
    have "beta_tp s < sequence s + 1" using tpS by simp
    from get_pseq_run_alpha_alive[where proj=proj and v=v, OF inv' this ge] have "(proj v, sequence s + 1) \<in> ooov\<alpha>" .
    thus False using mx by simp
  qed
  show "(v, beta_tp s) \<in> ooov\<beta> \<and> sequence s = up (get_pseq Temporal.Past (beta_tp s) pseq')"
    using b lower upper by simp
qed

lemma update_alpha_union_cover':
  \<comment> \<open>relativised coverage: like update_alpha_union_cover@678 but the goal+C5 carry alive_tp fr (the wf_Sats'
     coverage); the threaded alive_tp fr j feeds the relativised C5 at both branches.\<close>
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats' fr Temporal.Past proj I obs obs ooov\<alpha> ooov\<beta> v sats"
      and inv':  "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>' \<and> alive_tp fr I obs k}"
      and dist': "distinct pseq'"
      and sub:   "ooov\<alpha> \<subseteq> ooov\<alpha>'"
  defines active'_def: "active' \<equiv> map (\<lambda>sat. pseq_fn_sat Temporal.Past sat pseq') (active sats)"
      and parked'_def: "parked' \<equiv> map (\<lambda>sat. pseq_fn_seq Temporal.Past sat pseq') (parked sats)"
  shows "\<forall>j q. (v, q, j) \<in> SEQ proj ooov\<alpha>' ooov\<beta> \<longrightarrow> alive_tp fr I obs j \<longrightarrow> tp_qualifies I obs j q \<longrightarrow>
           (\<exists>e \<in> set (fst (split_on_opt_time_active Temporal.Past active' [] [] [] obs I))
                 \<union> set (fst (snd (split_on_opt_time_passive Temporal.Past parked' [] [] [] obs I)))
                 \<union> set (fst (snd (split_on_opt_time_active Temporal.Past active' [] [] [] obs I))).
                lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
proof (intro allI impI)
  fix j q assume seq: "(v, q, j) \<in> SEQ proj ooov\<alpha>' ooov\<beta>"
    and aj: "alive_tp fr I obs j" and ir: "tp_qualifies I obs j q"
  let ?kept = "fst (split_on_opt_time_active Temporal.Past active' [] [] [] obs I)"
  let ?updated = "fst (snd (split_on_opt_time_active Temporal.Past active' [] [] [] obs I))"
  let ?unparked = "fst (snd (split_on_opt_time_passive Temporal.Past parked' [] [] [] obs I))"
  have actj: "active_beta proj ooov\<alpha>' ooov\<beta> I obs v j" using seq ir by (auto simp: active_beta_def)
  have bj: "(v, j) \<in> ooov\<beta>" using seq by (auto simp: SEQ_def)
  have triv: "(v, j, j) \<in> SEQ proj ooov\<alpha> ooov\<beta>" using bj by (auto simp: SEQ_def)
  from wf[unfolded wf_Sats'_def] have C5: "\<forall>i' j'. (v, i', j') \<in> SEQ proj ooov\<alpha> ooov\<beta> \<longrightarrow> alive_tp fr I obs j' \<longrightarrow>
      (if \<exists>i''. (v, i'', j') \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j' i''
       then \<exists>s\<in>set (active sats). j' \<in> {lowest_tp s..highest_tp s}
       else \<exists>s\<in>set (parked sats). beta_tp s = j')" by blast
  show "\<exists>e \<in> set ?kept \<union> set ?unparked \<union> set ?updated. lowest_tp e \<le> j \<and> j \<le> highest_tp e"
  proof (cases "\<exists>i''. (v, i'', j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j i''")
    case True
    have "\<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}" using C5[rule_format, OF triv aj] True by simp
    then obtain s where s: "s \<in> set (active sats)" and js: "j \<in> {lowest_tp s..highest_tp s}" by blast
    let ?s' = "pseq_fn_sat Temporal.Past s pseq'"
    have s'in: "?s' \<in> set active'" using s by (simp add: active'_def)
    have reg: "lowest_tp ?s' = lowest_tp s \<and> highest_tp ?s' = highest_tp s" by (simp add: pseq_fn_sat_geom)
    let ?img = "(\<lambda>e. if new_output e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e))) \<or> new_output e (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                     then fst (update_sat Temporal.Past e (qual_band I obs (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e))) (qual_band I obs (highest_tp e) (Ranges.Range (lowest_tp e) (seq e)))) else e)"
    have imgin: "?img ?s' \<in> set ?kept \<union> set ?updated"
      using s'in split_active_set[of active' "[]" "[]" "[]" obs I] by auto
    have imgreg: "lowest_tp (?img ?s') = lowest_tp s \<and> highest_tp (?img ?s') = highest_tp s"
      using reg by (auto simp: update_sat_geom)
    show ?thesis
    proof (rule bexI[where x="?img ?s'"])
      show "lowest_tp (?img ?s') \<le> j \<and> j \<le> highest_tp (?img ?s')" using imgreg js by simp
      show "?img ?s' \<in> set ?kept \<union> set ?unparked \<union> set ?updated" using imgin by blast
    qed
  next
    case False
    have "\<exists>s\<in>set (parked sats). beta_tp s = j" using C5[rule_format, OF triv aj] False by simp
    then obtain s0 where s0: "s0 \<in> set (parked sats)" and bt: "beta_tp s0 = j" by blast
    let ?s0' = "pseq_fn_seq Temporal.Past s0 pseq'"
    have s0'in: "?s0' \<in> set parked'" using s0 by (simp add: parked'_def)
    have bt': "beta_tp ?s0' = j" using bt by (simp add: pseq_fn_seq_beta_tp)
    have C7: "\<forall>s\<in>set (parked sats). \<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> ooov\<alpha>" using wf by (simp add: wf_Sats'_def)
    have run: "\<forall>k\<in>{beta_tp s0 + 1 .. sequence s0}. (proj v, k) \<in> ooov\<alpha>" using C7 s0 by blast
    have aliveb: "alive_tp fr I obs (beta_tp s0)" using aj bt by simp
    have aliveb': "alive_tp fr I obs (beta_tp ?s0')" using aj bt' by simp
    have ready: "sequence ?s0' = up (get_pseq Temporal.Past (beta_tp ?s0') pseq')"
      using pseq_fn_seq_ready_alive[where proj=proj and v=v, OF inv' dist' sub run aliveb wfobs] by (simp add: pseq_fn_seq_beta_tp)
    have actj': "active_beta proj ooov\<alpha>' ooov\<beta> I obs v (beta_tp ?s0')" using actj bt' by simp
    from active_beta_imp_fires_alive[where proj=proj and v=v, OF inv' dist' ready actj' aliveb' wfobs] obtain sat_val ov
      where fires: "compute_sat Temporal.Past (beta_tp ?s0') I obs [beta_tp ?s0' ..< Suc (sequence ?s0')] = (Inr sat_val, ov)" by blast
    have covin: "sat_val \<in> set ?unparked" by (rule split_passive_new_covers[OF s0'in fires])
    have satreg: "lowest_tp sat_val = j \<and> highest_tp sat_val = j"
      using compute_sat_Inr_shape[OF fires] bt' by simp
    show ?thesis using covin satreg by auto
  qed
qed

lemma update_time_union_cover':
  \<comment> \<open>relativised update_time_union_cover for the TS step: goal+C5 are guarded by alive_tp fr OVER obs_ref (the GC
     reference — the buffer covers everything not-yet-GC'd).  Qualification + the buffer's active/parked split are over
     the NEW live obs'; the parked readiness + run-reach live over obs_ref.  No antitone bridge: the input C5' guard is
     now itself over obs_ref, fed directly.\<close>
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats' fr Temporal.Past proj I obs obs_ref ooov\<alpha> ooov\<beta> v sats"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and pmax:  "parked_seq_maximal proj ooov\<alpha> v sats"
      and inv':  "set pseq' = {k. (proj v, k) \<in> ooov\<alpha> \<and> alive_tp fr I obs_ref k}"
      and dist': "distinct pseq'"
      and wfref: "wf_obs_seq obs_ref"
  shows "\<forall>j q. (v, q, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<longrightarrow> alive_tp fr I obs_ref j \<longrightarrow> tp_qualifies I obs' j q \<longrightarrow>
           (\<exists>e \<in> set (fst (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I))
                 \<union> set (fst (snd (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I)))
                 \<union> set (fst (snd (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I))).
                lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
proof (intro allI impI)
  fix j q assume seq: "(v, q, j) \<in> SEQ proj ooov\<alpha> ooov\<beta>"
    and aj: "alive_tp fr I obs_ref j" and ir: "tp_qualifies I obs' j q"
  let ?kept = "fst (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I)"
  let ?updated = "fst (snd (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I))"
  let ?unparked = "fst (snd (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I))"
  have wfobs': "wf_obs_seq obs'"
    unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  have actj: "active_beta proj ooov\<alpha> ooov\<beta> I obs' v j" using seq ir by (auto simp: active_beta_def)
  have bj: "(v, j) \<in> ooov\<beta>" using seq by (auto simp: SEQ_def)
  have triv: "(v, j, j) \<in> SEQ proj ooov\<alpha> ooov\<beta>" using bj by (auto simp: SEQ_def)
  from wf[unfolded wf_Sats'_def] have C5: "\<forall>i' j'. (v, i', j') \<in> SEQ proj ooov\<alpha> ooov\<beta> \<longrightarrow> alive_tp fr I obs_ref j' \<longrightarrow>
      (if \<exists>i''. (v, i'', j') \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j' i''
       then \<exists>s\<in>set (active sats). j' \<in> {lowest_tp s..highest_tp s}
       else \<exists>s\<in>set (parked sats). beta_tp s = j')" by blast
  show "\<exists>e \<in> set ?kept \<union> set ?unparked \<union> set ?updated. lowest_tp e \<le> j \<and> j \<le> highest_tp e"
  proof (cases "\<exists>i''. (v, i'', j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j i''")
    case True
    have "\<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}" using C5[rule_format, OF triv aj] True by simp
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
    have "\<exists>s\<in>set (parked sats). beta_tp s = j" using C5[rule_format, OF triv aj] False by simp
    then obtain s0 where s0: "s0 \<in> set (parked sats)" and bt: "beta_tp s0 = j" by blast
    have rdy: "(v, beta_tp s0) \<in> ooov\<beta> \<and> sequence s0 = up (get_pseq Temporal.Past (beta_tp s0) pseq')"
      using update_time_parked'_ready'[OF wf inv' dist' pmax wfref] s0 by blast
    have seqr: "sequence s0 = up (get_pseq Temporal.Past (beta_tp s0) pseq')" using rdy by simp
    have actj': "active_beta proj ooov\<alpha> ooov\<beta> I obs' v (beta_tp s0)" using actj bt by simp
    have aliveb_ref: "alive_tp fr I obs_ref (beta_tp s0)" using wf s0 by (simp add: wf_Sats'_def alive_park_def)
    from active_beta_imp_fires_alive_ref[where proj=proj and v=v, OF inv' dist' seqr actj' aliveb_ref wfref wfobs'] obtain sat_val ov
      where fires: "compute_sat Temporal.Past (beta_tp s0) I obs' [beta_tp s0 ..< Suc (sequence s0)] = (Inr sat_val, ov)" by blast
    have covin: "sat_val \<in> set ?unparked" by (rule split_passive_new_covers[OF s0 fires])
    have satreg: "lowest_tp sat_val = j \<and> highest_tp sat_val = j"
      using compute_sat_Inr_shape[OF fires] bt by simp
    show ?thesis using covin satreg by auto
  qed
qed

lemma cover_per_cluster':
  \<comment> \<open>relativised cover_per_cluster_from_union (Temporal.8814): the FULL per-cluster cover from the ALIVE union
     cover (ucov) + the cluster Sats being alive_act fr.  ALIVE j: between-cluster tp-sep argument (as the
     original).  DEAD j (\<not>alive_tp fr j): self-covered by the MIN-lt cluster Sat e — if ht e < j then j sits
     above a non-expired survivor's ht, forcing alive_tp fr j, contradiction.\<close>
  assumes wfobs: "wf_obs_seq obs"
      and inv: "cl_inv proj I obs ooov\<alpha> ooov\<beta> v Css'"
      and alive: "\<forall>S\<in>set Css'. \<forall>e\<in>S. alive_act fr I obs e"
      and ucov: "\<forall>j q. (v,q,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<longrightarrow> alive_tp fr I obs j \<longrightarrow> tp_qualifies I obs j q
                  \<longrightarrow> (\<exists>e\<in>\<Union> (set Css'). lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
  shows "\<forall>S\<in>set Css'. \<forall>j q. Min (lowest_tp ` S) \<le> j \<longrightarrow> j \<le> Max (highest_tp ` S) \<longrightarrow> (v,q,j) \<in> SEQ proj ooov\<alpha> ooov\<beta>
            \<longrightarrow> tp_qualifies I obs j q \<longrightarrow> (\<exists>e\<in>S. lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
proof (intro ballI allI impI)
  fix S j q assume S: "S \<in> set Css'" and jlo: "Min (lowest_tp ` S) \<le> j" and jhi: "j \<le> Max (highest_tp ` S)"
     and sq: "(v,q,j) \<in> SEQ proj ooov\<alpha> ooov\<beta>" and ir: "tp_qualifies I obs j q"
  have finS: "finite S" and neS: "S \<noteq> {}" using inv S by (auto simp: cl_inv_def)
  show "\<exists>e\<in>S. lowest_tp e \<le> j \<and> j \<le> highest_tp e"
  proof (cases "alive_tp fr I obs j")
    case True
    from ucov sq True ir obtain e where eU: "e \<in> \<Union> (set Css')" and je: "lowest_tp e \<le> j \<and> j \<le> highest_tp e" by blast
    from eU obtain S' where S': "S' \<in> set Css'" and eS': "e \<in> S'" by blast
    have finS': "finite S'" using inv S' by (auto simp: cl_inv_def)
    have jlo': "Min (lowest_tp ` S') \<le> j" using eS' finS' je by (meson Min_le finite_imageI imageI le_trans)
    have jhi': "j \<le> Max (highest_tp ` S')" using eS' finS' je by (meson Max_ge finite_imageI imageI le_trans)
    have tpsep: "\<forall>a b. a < b \<longrightarrow> b < length Css' \<longrightarrow> Max (highest_tp`(Css'!a)) < Min (lowest_tp`(Css'!b))"
      using inv unfolding cl_inv_def by blast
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
    obtain e where eS: "e \<in> S" and elt: "lowest_tp e = Min (lowest_tp ` S)"
      using finS neS by (metis (mono_tags, lifting) Min_in finite_imageI imageE image_is_empty)
    have ale: "alive_act fr I obs e" using alive S eS by blast
    have ltj: "lowest_tp e \<le> j" using elt jlo by simp
    have htj: "highest_tp e \<ge> j"
    proof (rule ccontr)
      assume "\<not> highest_tp e \<ge> j"
      hence hle: "highest_tp e \<le> j" by simp
      have mono: "fst (approximate_ts (highest_tp e) obs) \<le> fst (approximate_ts j obs)"
        using approximate_ts_mono[OF wfobs hle] by simp
      from ale have ale': "highest_tp e < fr \<longrightarrow> enat (fst (approximate_ts fr obs)) \<le> enat (fst (approximate_ts (highest_tp e) obs)) + right I"
        unfolding alive_act_def alive_tp_def by auto
      have key: "enat (fst (approximate_ts fr obs)) \<le> enat (fst (approximate_ts j obs)) + right I"
      proof (cases "highest_tp e < fr")
        case True
        have "enat (fst (approximate_ts fr obs)) \<le> enat (fst (approximate_ts (highest_tp e) obs)) + right I" using ale' True by simp
        also have "\<dots> \<le> enat (fst (approximate_ts j obs)) + right I" using mono by (simp add: add_right_mono)
        finally show ?thesis .
      next
        case False
        hence "fr \<le> highest_tp e" by simp
        hence "fst (approximate_ts fr obs) \<le> fst (approximate_ts (highest_tp e) obs)" using approximate_ts_mono[OF wfobs] by simp
        with mono have "fst (approximate_ts fr obs) \<le> fst (approximate_ts j obs)" by simp
        thus ?thesis by (metis enat_ord_simps(1) le_iff_add order_trans)
      qed
      have "alive_tp fr I obs j" unfolding alive_tp_def using key by auto
      thus False using False by simp
    qed
    show ?thesis using eS ltj htj by blast
  qed
qed

lemma cover_per_cluster'':
  \<comment> \<open>TS analog of cover_per_cluster': the dead-j self-cover reasons over the GC reference obs_ref (cluster Sats
     alive_act over obs_ref, carried from the input wf_Sats'), while the alive-j branch is the alive-over-obs_ref union
     cover ucov whose qualification is over the new live obs'.  A j dead-over-obs_ref is self-covered by the MIN-lt
     cluster Sat (alive-over-obs_ref); cl_inv / tp-separation are obs-independent so cl_inv is taken over obs'.\<close>
  assumes wfref: "wf_obs_seq obs_ref"
      and inv: "cl_inv proj I obs' ooov\<alpha> ooov\<beta> v Css'"
      and alive: "\<forall>S\<in>set Css'. \<forall>e\<in>S. alive_act fr I obs_ref e"
      and ucov: "\<forall>j q. (v,q,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<longrightarrow> alive_tp fr I obs_ref j \<longrightarrow> tp_qualifies I obs' j q
                  \<longrightarrow> (\<exists>e\<in>\<Union> (set Css'). lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
  shows "\<forall>S\<in>set Css'. \<forall>j q. Min (lowest_tp ` S) \<le> j \<longrightarrow> j \<le> Max (highest_tp ` S) \<longrightarrow> (v,q,j) \<in> SEQ proj ooov\<alpha> ooov\<beta>
            \<longrightarrow> tp_qualifies I obs' j q \<longrightarrow> (\<exists>e\<in>S. lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
proof (intro ballI allI impI)
  fix S j q assume S: "S \<in> set Css'" and jlo: "Min (lowest_tp ` S) \<le> j" and jhi: "j \<le> Max (highest_tp ` S)"
     and sq: "(v,q,j) \<in> SEQ proj ooov\<alpha> ooov\<beta>" and ir: "tp_qualifies I obs' j q"
  have finS: "finite S" and neS: "S \<noteq> {}" using inv S by (auto simp: cl_inv_def)
  show "\<exists>e\<in>S. lowest_tp e \<le> j \<and> j \<le> highest_tp e"
  proof (cases "alive_tp fr I obs_ref j")
    case True
    from ucov sq True ir obtain e where eU: "e \<in> \<Union> (set Css')" and je: "lowest_tp e \<le> j \<and> j \<le> highest_tp e" by blast
    from eU obtain S' where S': "S' \<in> set Css'" and eS': "e \<in> S'" by blast
    have finS': "finite S'" using inv S' by (auto simp: cl_inv_def)
    have jlo': "Min (lowest_tp ` S') \<le> j" using eS' finS' je by (meson Min_le finite_imageI imageI le_trans)
    have jhi': "j \<le> Max (highest_tp ` S')" using eS' finS' je by (meson Max_ge finite_imageI imageI le_trans)
    have tpsep: "\<forall>a b. a < b \<longrightarrow> b < length Css' \<longrightarrow> Max (highest_tp`(Css'!a)) < Min (lowest_tp`(Css'!b))"
      using inv unfolding cl_inv_def by blast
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
    obtain e where eS: "e \<in> S" and elt: "lowest_tp e = Min (lowest_tp ` S)"
      using finS neS by (metis (mono_tags, lifting) Min_in finite_imageI imageE image_is_empty)
    have ale: "alive_act fr I obs_ref e" using alive S eS by blast
    have ltj: "lowest_tp e \<le> j" using elt jlo by simp
    have htj: "highest_tp e \<ge> j"
    proof (rule ccontr)
      assume "\<not> highest_tp e \<ge> j"
      hence hle: "highest_tp e \<le> j" by simp
      have mono: "fst (approximate_ts (highest_tp e) obs_ref) \<le> fst (approximate_ts j obs_ref)"
        using approximate_ts_mono[OF wfref hle] by simp
      from ale have ale': "highest_tp e < fr \<longrightarrow> enat (fst (approximate_ts fr obs_ref)) \<le> enat (fst (approximate_ts (highest_tp e) obs_ref)) + right I"
        unfolding alive_act_def alive_tp_def by auto
      have key: "enat (fst (approximate_ts fr obs_ref)) \<le> enat (fst (approximate_ts j obs_ref)) + right I"
      proof (cases "highest_tp e < fr")
        case True
        have "enat (fst (approximate_ts fr obs_ref)) \<le> enat (fst (approximate_ts (highest_tp e) obs_ref)) + right I" using ale' True by simp
        also have "\<dots> \<le> enat (fst (approximate_ts j obs_ref)) + right I" using mono by (simp add: add_right_mono)
        finally show ?thesis .
      next
        case False
        hence "fr \<le> highest_tp e" by simp
        hence "fst (approximate_ts fr obs_ref) \<le> fst (approximate_ts (highest_tp e) obs_ref)" using approximate_ts_mono[OF wfref] by simp
        with mono have "fst (approximate_ts fr obs_ref) \<le> fst (approximate_ts j obs_ref)" by simp
        thus ?thesis by (metis enat_ord_simps(1) le_iff_add order_trans)
      qed
      have "alive_tp fr I obs_ref j" unfolding alive_tp_def using key by auto
      thus False using False by simp
    qed
    show ?thesis using eS ltj htj by blast
  qed
qed

lemma update_time_sats_parked_wf':
  \<comment> \<open>relativised update_time_sats_parked_wf — coverage-agnostic: the still-parked seqs after the TS split keep the
     sorted/run/\<beta> conjuncts, all shared by wf_Sats' (over the input obs).  Proof identical modulo wf_Sats_def\<rightarrow>wf_Sats'_def.\<close>
  assumes wf:    "wf_Sats' fr Temporal.Past proj I obs obs_ref ooov\<alpha> ooov\<beta> v sats"
      and pmax:  "parked_seq_maximal proj ooov\<alpha> v sats"
  shows "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) (fst (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I))
       \<and> (\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I)). \<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> ooov\<alpha>)
       \<and> (\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I)). (v, beta_tp s) \<in> ooov\<beta>)"
proof -
  have pC3: "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) (parked sats)" using wf by (simp add: wf_Sats'_def)
  have pC8: "\<forall>s\<in>set (parked sats). (v, beta_tp s) \<in> ooov\<beta>" using wf by (simp add: wf_Sats'_def)
  have C3: "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) (fst (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I))"
    by (rule sorted_parked_still[OF pC3])
  have ready: "\<forall>s\<in>set (parked sats). beta_tp s \<le> sequence s \<and> (\<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> ooov\<alpha>)"
  proof
    fix s assume sin: "s \<in> set (parked sats)"
    have "\<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> ooov\<alpha>" using wf sin by (simp add: wf_Sats'_def)
    moreover have "beta_tp s \<le> sequence s" using pmax sin by (simp add: parked_seq_maximal_def)
    ultimately show "beta_tp s \<le> sequence s \<and> (\<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> ooov\<alpha>)" by blast
  qed
  have C7: "\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I)). \<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> ooov\<alpha>"
    by (rule split_passive_old_run) (simp_all add: ready)
  have C8: "\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I)). (v, beta_tp s) \<in> ooov\<beta>"
    by (rule split_passive_old_beta\<beta>) (simp_all add: pC8)
  show ?thesis using C3 C7 C8 by blast
qed

lemma update_time_sats_kept_wf':
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats' fr Temporal.Past proj I obs obs_ref ooov\<alpha> ooov\<beta> v sats"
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
  have aC1: "\<forall>s\<in>set (active sats). wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s" using wf by (simp add: wf_Sats'_def)
  have aC2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (active sats)" using wf by (simp add: wf_Sats'_def)
  have aC4: "\<not> overlap (active sats) Temporal.Past" using wf by (simp add: wf_Sats'_def)
  have aC6: "\<forall>s\<in>set (active sats). sat_endpoints_ok I obs s" using wf by (simp add: wf_Sats'_def)
  have aC9: "\<forall>s\<in>set (active sats). \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>" using wf by (simp add: wf_Sats'_def)
  have aC_ord: "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) (active sats)" using wf by (simp add: wf_Sats'_def)
  have aSM: "\<forall>s\<in>set (active sats). (proj v, seq s + 1) \<notin> ooov\<alpha>" using amax by (simp add: active_seq_maximal_def)
  have sats0wf: "\<forall>s\<in>set (active sats). wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s \<and> sat_endpoints_ok I obs s
                  \<and> (\<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>) \<and> (proj v, seq s + 1) \<notin> ooov\<alpha>"
    using aC1 aC6 aC9 aSM by blast
  have keptupd_wf: "\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I)) \<union> set (fst (snd (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I))). wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v s"
    by (rule split_active_time_wf'[where proj=proj and v=v, OF wfobs obs' notlit tslo tshi sats0wf]) auto
  have kept_wf: "\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I)). wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v s"
    using keptupd_wf by blast
  have keptupd_eok: "\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I)) \<union> set (fst (snd (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I))). sat_endpoints_ok I obs' s"
    by (rule split_active_time_eok'[where proj=proj and v=v, OF wfobs obs' notlit tslo tshi sats0wf]) auto
  have kept_eok: "\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I)). sat_endpoints_ok I obs' s"
    using keptupd_eok by blast
  have keq: "fst (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I)
             = filter (\<lambda>e. \<not> (new_output e (qual_band I obs' (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                              \<or> new_output e (qual_band I obs' (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))) (active sats)"
    by (rule split_active_kept_sublist)
  have kept_sorted: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (fst (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I))"
    unfolding keq by (rule sorted_wrt_filter_keep[OF aC2])
  have ga: "sorted_wrt (\<lambda>a b. highest_out a + 1 < lowest_out b) (active sats)"
    using output_gap_from_ordered'[OF aC1 aC2 aC4 aC_ord] by simp
  have gf: "sorted_wrt (\<lambda>a b. highest_out a + 1 < lowest_out b)
              (filter (\<lambda>e. \<not> (new_output e (qual_band I obs' (lowest_tp e) (Ranges.Range (lowest_tp e) (seq e)))
                              \<or> new_output e (qual_band I obs' (highest_tp e) (Ranges.Range (lowest_tp e) (seq e))))) (active sats))"
    by (rule sorted_wrt_filter_keep[OF ga])
  have kept_nov: "\<not> overlap (fst (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I)) Temporal.Past"
    unfolding keq by (rule out_gap_imp_no_overlap[OF kept_wf[unfolded keq] gf])
  show ?thesis using kept_wf kept_sorted kept_nov kept_eok by blast
qed


lemma update_time_sats_updates_wf':
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats' fr Temporal.Past proj I obs obs_ref ooov\<alpha> ooov\<beta> v sats"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and amax:  "active_seq_maximal proj ooov\<alpha> v sats"
      and pmax:  "parked_seq_maximal proj ooov\<alpha> v sats"
      and inv':  "set pseq' = {k. (proj v, k) \<in> ooov\<alpha> \<and> alive_tp fr I obs_ref k}"
      and dist': "distinct pseq'"
      and wfref: "wf_obs_seq obs_ref"
  shows "\<forall>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I))
               @ fst (snd (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I))).
           wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v s \<and> sat_endpoints_ok I obs' s"
proof -
  have aC1: "\<forall>s\<in>set (active sats). wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s" using wf by (simp add: wf_Sats'_def)
  have aC6: "\<forall>s\<in>set (active sats). sat_endpoints_ok I obs s" using wf by (simp add: wf_Sats'_def)
  have aC9: "\<forall>s\<in>set (active sats). \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>" using wf by (simp add: wf_Sats'_def)
  have aSM: "\<forall>s\<in>set (active sats). (proj v, seq s + 1) \<notin> ooov\<alpha>" using amax by (simp add: active_seq_maximal_def)
  have sats0wf: "\<forall>s\<in>set (active sats). wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s \<and> sat_endpoints_ok I obs s
                  \<and> (\<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>) \<and> (proj v, seq s + 1) \<notin> ooov\<alpha>"
    using aC1 aC6 aC9 aSM by blast
  have updated_wf: "\<forall>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I))). wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v s"
    using split_active_time_wf'[where proj=proj and v=v, OF wfobs obs' notlit tslo tshi sats0wf, of "[]" "[]" "[]"] by auto
  have updated_eok: "\<forall>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I))). sat_endpoints_ok I obs' s"
    using split_active_time_eok'[where proj=proj and v=v, OF wfobs obs' notlit tslo tshi sats0wf, of "[]" "[]" "[]"] by auto
  have Sobs': "wf_obs_seq obs'" unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  have ready'0: "\<forall>s\<in>set (parked sats). (v, beta_tp s) \<in> ooov\<beta> \<and> sequence s = up (get_pseq Temporal.Past (beta_tp s) pseq')"
    by (rule update_time_parked'_ready'[OF wf inv' dist' pmax wfref])
  have ready'a: "\<forall>s\<in>set (parked sats). alive_tp fr I obs_ref (beta_tp s)" using wf by (simp add: wf_Sats'_def alive_park_def)
  have ready': "\<forall>s\<in>set (parked sats). (v, beta_tp s) \<in> ooov\<beta> \<and> sequence s = up (get_pseq Temporal.Past (beta_tp s) pseq') \<and> alive_tp fr I obs_ref (beta_tp s)"
    using ready'0 ready'a by blast
  have unparked_wf: "\<forall>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I))). wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v s"
    by (rule split_passive_new_wf_ref[where proj=proj and v=v, OF Sobs' wfref inv' dist' ready']) simp
  have unparked_eok: "\<forall>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I))). sat_endpoints_ok I obs' s"
    by (rule split_passive_new_eok) simp
  show ?thesis using updated_wf updated_eok unparked_wf unparked_eok by auto
qed


lemma foldl_insert_active_alive:
  \<comment> \<open>fold of insert_into_active over alive Sats stays alive: each result Sat's highest_tp is ACHIEVED by
     some input (insert_into_active_inner_tp_achieved), which is alive, and alive_act = alive_tp at highest_tp.\<close>
  assumes "\<forall>s\<in>set A. alive_act fr I obs s" and "\<forall>x\<in>set xs. alive_act fr I obs x"
  shows "\<forall>s\<in>set (foldl (\<lambda>A x. fst (insert_into_active_inner Temporal.Past A x False)) A xs). alive_act fr I obs s"
  using assms
proof (induction xs arbitrary: A)
  case Nil thus ?case by simp
next
  case (Cons x xs)
  have step: "\<forall>s\<in>set (fst (insert_into_active_inner Temporal.Past A x False)). alive_act fr I obs s"
  proof
    fix s assume sin: "s \<in> set (fst (insert_into_active_inner Temporal.Past A x False))"
    then obtain e' where e': "e' \<in> insert x (set A)" and ht: "highest_tp e' = highest_tp s"
      using insert_into_active_inner_tp_achieved[OF sin] by blast
    from e' have "alive_act fr I obs e'" using Cons.prems by auto
    thus "alive_act fr I obs s" using ht by (simp add: alive_act_def)
  qed
  from Cons.prems(2) have "\<forall>x\<in>set xs. alive_act fr I obs x" by simp
  with Cons.IH[OF step] show ?case by simp
qed

lemma wf_Sats'_update_alpha_sats:
  \<comment> \<open>relativised wf_Sats_update_alpha_sats@860: insert_alpha preserves wf_Sats' (GC-clean).  Uses the
     relativised \<alpha>-path sub-lemmas + cover_per_cluster' (full cover = alive union_cover' + dead self-cover).
     SKELETON: ku_alive / C5' / alive_new / alive_stillp are sorried, to be filled next.\<close>
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats' fr Temporal.Past proj I obs obs ooov\<alpha> ooov\<beta> v sats"
      and inv':  "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>' \<and> alive_tp fr I obs k}"
      and dist': "distinct pseq'"
      and sub:   "ooov\<alpha> \<subseteq> ooov\<alpha>'"
  shows "wf_Sats' fr Temporal.Past proj I obs obs ooov\<alpha>' ooov\<beta> v (fst (update_alpha_sats Temporal.Past sats pseq' obs I))"
proof -
  define active' where "active' = map (\<lambda>sat. pseq_fn_sat Temporal.Past sat pseq') (active sats)"
  define parked' where "parked' = map (\<lambda>sat. pseq_fn_seq Temporal.Past sat pseq') (parked sats)"
  let ?kept = "fst (split_on_opt_time_active Temporal.Past active' [] [] [] obs I)"
  let ?updated = "fst (snd (split_on_opt_time_active Temporal.Past active' [] [] [] obs I))"
  let ?unparked = "fst (snd (split_on_opt_time_passive Temporal.Past parked' [] [] [] obs I))"
  let ?stillparked = "fst (split_on_opt_time_passive Temporal.Past parked' [] [] [] obs I)"
  let ?new_active = "fst (apply_updates_list Temporal.Past ?kept (?unparked @ ?updated) [])"
  have result_eq: "fst (update_alpha_sats Temporal.Past sats pseq' obs I) = Sats ?new_active ?stillparked"
    by (simp add: update_alpha_sats_def update_sats_time_def active'_def parked'_def Let_def split: prod.split)
  have nae: "?new_active = foldl (\<lambda>A x. fst (insert_into_active_inner Temporal.Past A x False)) ?kept (?unparked @ ?updated)"
    by (rule apply_updates_list_fst)
  have p3: "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) ?stillparked"
    and p7: "\<forall>s\<in>set ?stillparked. \<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> ooov\<alpha>'"
    and p8: "\<forall>s\<in>set ?stillparked. (v, beta_tp s) \<in> ooov\<beta>"
    using update_alpha_sats_parked_wf'[OF wfobs wf inv' dist' sub] unfolding parked'_def by blast+
  have kc1: "\<forall>s\<in>set ?kept. wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v s"
    and kc2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) ?kept"
    and kc4: "\<not> overlap ?kept Temporal.Past"
    and kc6: "\<forall>s\<in>set ?kept. sat_endpoints_ok I obs s"
    using update_alpha_sats_kept_wf'[OF wfobs wf inv' dist' sub] unfolding active'_def by blast+
  have uwf: "\<forall>s\<in>set (?unparked @ ?updated). wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v s \<and> sat_endpoints_ok I obs s"
    using update_alpha_sats_updates_wf'[OF wfobs wf inv' dist' sub] unfolding active'_def parked'_def by blast
  have src_sorted: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) active'"
    using wf unfolding active'_def by (simp add: sorted_map_pseq_fn_sat wf_Sats'_def)
  have ku_reg: "\<forall>s\<in>set ?kept \<union> set ?updated. \<exists>a\<in>set active'. lowest_tp s = lowest_tp a \<and> highest_tp s = highest_tp a"
  proof
    fix s assume "s \<in> set ?kept \<union> set ?updated"
    then obtain a where a: "a \<in> set active'"
      and seq: "s = (if new_output a (qual_band I obs (lowest_tp a) (Ranges.Range (lowest_tp a) (seq a))) \<or> new_output a (qual_band I obs (highest_tp a) (Ranges.Range (lowest_tp a) (seq a)))
                     then fst (update_sat Temporal.Past a (qual_band I obs (lowest_tp a) (Ranges.Range (lowest_tp a) (seq a))) (qual_band I obs (highest_tp a) (Ranges.Range (lowest_tp a) (seq a)))) else a)"
      using split_active_set[of active' "[]" "[]" "[]" obs I] by auto
    show "\<exists>a\<in>set active'. lowest_tp s = lowest_tp a \<and> highest_tp s = highest_tp a"
      using a seq by (auto simp: update_sat_geom split: if_splits)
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
  have ucov: "\<forall>j q. (v, q, j) \<in> SEQ proj ooov\<alpha>' ooov\<beta> \<longrightarrow> alive_tp fr I obs j \<longrightarrow> tp_qualifies I obs j q \<longrightarrow>
       (\<exists>e\<in>set ?kept \<union> set ?unparked \<union> set ?updated. lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
    using update_alpha_union_cover'[OF wfobs wf inv' dist' sub] unfolding active'_def parked'_def by blast
  have act_alive: "\<forall>s\<in>set (active sats). alive_act fr I obs s" using wf by (simp add: wf_Sats'_def)
  have prk_alive: "\<forall>s\<in>set (parked sats). alive_park fr I obs s" using wf by (simp add: wf_Sats'_def)
  have active'_alive: "\<forall>s\<in>set active'. alive_act fr I obs s"
  proof
    fix s assume "s \<in> set active'"
    then obtain a0 where a0: "a0 \<in> set (active sats)" and s_eq: "s = pseq_fn_sat Temporal.Past a0 pseq'"
      unfolding active'_def by auto
    have "highest_tp s = highest_tp a0" using s_eq by (simp add: pseq_fn_sat_geom)
    thus "alive_act fr I obs s" using a0 act_alive by (simp add: alive_act_def)
  qed
  have parked'_alive: "\<forall>s\<in>set parked'. alive_park fr I obs s"
  proof
    fix s assume "s \<in> set parked'"
    then obtain p0 where p0: "p0 \<in> set (parked sats)" and s_eq: "s = pseq_fn_seq Temporal.Past p0 pseq'"
      unfolding parked'_def by auto
    have "beta_tp s = beta_tp p0" using s_eq by (simp add: pseq_fn_seq_beta_tp)
    thus "alive_park fr I obs s" using p0 prk_alive by (simp add: alive_park_def)
  qed
  have ku_alive: "\<forall>s\<in>set ?kept \<union> set (?unparked @ ?updated). alive_act fr I obs s"
  proof
    fix s assume sin: "s \<in> set ?kept \<union> set (?unparked @ ?updated)"
    show "alive_act fr I obs s"
    proof (cases "s \<in> set ?unparked")
      case True
      then obtain s0 ov where s0: "s0 \<in> set parked'"
        and cs: "compute_sat Temporal.Past (beta_tp s0) I obs [beta_tp s0 ..< Suc (sequence s0)] = (Inr s, ov)"
        using split_passive_new_set[of parked' "[]" "[]" "[]"] by auto
      have ht: "highest_tp s = beta_tp s0" using compute_sat_Inr_shape[OF cs] by auto
      have "alive_park fr I obs s0" using parked'_alive s0 by simp
      thus ?thesis using ht by (simp add: alive_act_def alive_park_def)
    next
      case False
      with sin have "s \<in> set ?kept \<union> set ?updated" by auto
      then obtain a where a: "a \<in> set active'" and reg: "highest_tp s = highest_tp a"
        using ku_reg by blast
      have "alive_act fr I obs a" using active'_alive a by simp
      thus ?thesis using reg by (simp add: alive_act_def)
    qed
  qed
  have coverH: "\<And>Css'. cl_inv proj I obs ooov\<alpha>' ooov\<beta> v Css' \<Longrightarrow> \<Union> (set Css') = set ?kept \<union> set (?unparked @ ?updated) \<Longrightarrow>
       (\<forall>S\<in>set Css'. \<forall>j q. Min (lowest_tp ` S) \<le> j \<longrightarrow> j \<le> Max (highest_tp ` S) \<longrightarrow> (v, q, j) \<in> SEQ proj ooov\<alpha>' ooov\<beta>
           \<longrightarrow> tp_qualifies I obs j q \<longrightarrow> (\<exists>e\<in>S. lowest_tp e \<le> j \<and> j \<le> highest_tp e))"
  proof -
    fix Css' assume clinv: "cl_inv proj I obs ooov\<alpha>' ooov\<beta> v Css'"
      and un: "\<Union> (set Css') = set ?kept \<union> set (?unparked @ ?updated)"
    have setU: "\<Union> (set Css') = set ?kept \<union> set ?unparked \<union> set ?updated" using un by auto
    have ucov_a: "\<forall>j q. (v, q, j) \<in> SEQ proj ooov\<alpha>' ooov\<beta> \<longrightarrow> alive_tp fr I obs j \<longrightarrow> tp_qualifies I obs j q
                \<longrightarrow> (\<exists>e\<in>\<Union> (set Css'). lowest_tp e \<le> j \<and> j \<le> highest_tp e)" using ucov setU by simp
    have cl_alive: "\<forall>S\<in>set Css'. \<forall>e\<in>S. alive_act fr I obs e" using un ku_alive by auto
    show "\<forall>S\<in>set Css'. \<forall>j q. Min (lowest_tp ` S) \<le> j \<longrightarrow> j \<le> Max (highest_tp ` S) \<longrightarrow> (v, q, j) \<in> SEQ proj ooov\<alpha>' ooov\<beta>
           \<longrightarrow> tp_qualifies I obs j q \<longrightarrow> (\<exists>e\<in>S. lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
      by (rule cover_per_cluster'[OF wfobs clinv cl_alive ucov_a])
  qed
  have a1: "\<forall>s\<in>set ?new_active. wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v s"
    and a2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) ?new_active"
    and a4: "\<not> overlap ?new_active Temporal.Past"
    and a6: "\<forall>s\<in>set ?new_active. sat_endpoints_ok I obs s"
    using fold_preserves_active_wf[where ooov\<alpha> = ooov\<alpha>', OF wfobs kc1 kc2 kc4 kc6 uwf nopart coverH] by blast+
  from wf[unfolded wf_Sats'_def] have C5in: "\<forall>i j. (v, i, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<longrightarrow> alive_tp fr I obs j \<longrightarrow>
      (if \<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j i'
       then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
       else \<exists>s\<in>set (parked sats). beta_tp s = j)" by blast
  have C5: "\<forall>i j. (v, i, j) \<in> SEQ proj ooov\<alpha>' ooov\<beta> \<longrightarrow> alive_tp fr I obs j \<longrightarrow>
      (if \<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha>' ooov\<beta> \<and> tp_qualifies I obs j i'
       then \<exists>s\<in>set ?new_active. j \<in> {lowest_tp s..highest_tp s}
       else \<exists>s\<in>set ?stillparked. beta_tp s = j)"
  proof (intro allI impI)
    fix i j assume seq: "(v, i, j) \<in> SEQ proj ooov\<alpha>' ooov\<beta>" and aj: "alive_tp fr I obs j"
    show "if \<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha>' ooov\<beta> \<and> tp_qualifies I obs j i'
          then \<exists>s\<in>set ?new_active. j \<in> {lowest_tp s..highest_tp s}
          else \<exists>s\<in>set ?stillparked. beta_tp s = j"
    proof (cases "\<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha>' ooov\<beta> \<and> tp_qualifies I obs j i'")
      case True
      then obtain i' where i': "(v, i', j) \<in> SEQ proj ooov\<alpha>' ooov\<beta>" "tp_qualifies I obs j i'" by blast
      from ucov[rule_format, OF i'(1) aj i'(2)] obtain e where e: "e \<in> set ?kept \<union> set ?unparked \<union> set ?updated"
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
      have bj: "(v, j) \<in> ooov\<beta>" using seq by (auto simp: SEQ_def)
      have triv: "(v, j, j) \<in> SEQ proj ooov\<alpha> ooov\<beta>" using bj by (auto simp: SEQ_def)
      have nact': "\<not> active_beta proj ooov\<alpha>' ooov\<beta> I obs v j" using False by (auto simp: active_beta_def)
      hence nact: "\<not> active_beta proj ooov\<alpha> ooov\<beta> I obs v j" using active_beta_mono[OF sub] by blast
      have noi: "\<not> (\<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j i')"
        using nact by (auto simp: active_beta_def)
      have "\<exists>s\<in>set (parked sats). beta_tp s = j" using C5in[rule_format, OF triv aj] noi by simp
      then obtain s0 where s0: "s0 \<in> set (parked sats)" and bt: "beta_tp s0 = j" by blast
      let ?s0' = "pseq_fn_seq Temporal.Past s0 pseq'"
      have s0'in: "?s0' \<in> set parked'" using s0 by (simp add: parked'_def)
      have bt': "beta_tp ?s0' = j" using bt by (simp add: pseq_fn_seq_beta_tp)
      have bj': "(v, beta_tp ?s0') \<in> ooov\<beta>" using bt' bj by simp
      have ready: "sequence ?s0' = up (get_pseq Temporal.Past (beta_tp ?s0') pseq')"
        using update_alpha_parked'_ready'[OF wfobs wf inv' dist' sub] s0'in unfolding parked'_def by blast
      have notfire: "\<not> (\<exists>sat_val ov. compute_sat Temporal.Past (beta_tp ?s0') I obs [beta_tp ?s0' ..< Suc (sequence ?s0')] = (Inr sat_val, ov))"
      proof
        assume "\<exists>sat_val ov. compute_sat Temporal.Past (beta_tp ?s0') I obs [beta_tp ?s0' ..< Suc (sequence ?s0')] = (Inr sat_val, ov)"
        then obtain sat_val ov where csInr: "compute_sat Temporal.Past (beta_tp ?s0') I obs [beta_tp ?s0' ..< Suc (sequence ?s0')] = (Inr sat_val, ov)" by blast
        have "active_beta proj ooov\<alpha>' ooov\<beta> I obs v (beta_tp ?s0')"
          by (rule fires_imp_active_alive[where proj = proj and v = v, OF inv' bj' ready csInr])
        thus False using nact' bt' by simp
      qed
      have isl: "isl (fst (compute_sat Temporal.Past (beta_tp ?s0') I obs [beta_tp ?s0' ..< Suc (sequence ?s0')]))"
      proof (rule ccontr)
        assume "\<not> isl (fst (compute_sat Temporal.Past (beta_tp ?s0') I obs [beta_tp ?s0' ..< Suc (sequence ?s0')]))"
        then obtain b where "fst (compute_sat Temporal.Past (beta_tp ?s0') I obs [beta_tp ?s0' ..< Suc (sequence ?s0')]) = Inr b"
          by (cases "fst (compute_sat Temporal.Past (beta_tp ?s0') I obs [beta_tp ?s0' ..< Suc (sequence ?s0')])") auto
        hence "compute_sat Temporal.Past (beta_tp ?s0') I obs [beta_tp ?s0' ..< Suc (sequence ?s0')] = (Inr b, snd (compute_sat Temporal.Past (beta_tp ?s0') I obs [beta_tp ?s0' ..< Suc (sequence ?s0')]))"
          by (metis prod.collapse)
        thus False using notfire by blast
      qed
      have "j \<in> set (map beta_tp ?stillparked)"
        unfolding split_passive_old_beta using s0'in isl bt' by auto
      hence "\<exists>s\<in>set ?stillparked. beta_tp s = j" by auto
      thus ?thesis by (simp only: if_not_P[OF False])
    qed
  qed
  have act_live: "\<forall>s\<in>set (active sats). \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>"
    using wf by (simp add: wf_Sats'_def)
  have active'_wf: "\<forall>s\<in>set active'. lowest_tp s \<le> lowest_out s"
    using wf unfolding active'_def by (auto simp: wf_Sats'_def wf_Sat'_def wf_Sat_pre_def pseq_fn_sat_def)
  have active'_live: "\<forall>s\<in>set active'. \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>'"
  proof
    fix s assume "s \<in> set active'"
    then obtain a where a: "a \<in> set (active sats)" and s_eq: "s = pseq_fn_sat Temporal.Past a pseq'"
      unfolding active'_def by auto
    have "lowest_tp s = lowest_tp a \<and> lowest_out s = lowest_out a" using s_eq by (simp add: pseq_fn_sat_def)
    thus "\<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>'" using a act_live sub by auto
  qed
  have ku_live: "\<forall>s\<in>set ?kept \<union> set ?updated. \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>'"
  proof
    fix s assume "s \<in> set ?kept \<union> set ?updated"
    then obtain a where a: "a \<in> set active'"
      and seq: "s = (if new_output a (qual_band I obs (lowest_tp a) (Ranges.Range (lowest_tp a) (seq a))) \<or> new_output a (qual_band I obs (highest_tp a) (Ranges.Range (lowest_tp a) (seq a)))
                     then fst (update_sat Temporal.Past a (qual_band I obs (lowest_tp a) (Ranges.Range (lowest_tp a) (seq a))) (qual_band I obs (highest_tp a) (Ranges.Range (lowest_tp a) (seq a)))) else a)"
      using split_active_set[of active' "[]" "[]" "[]" obs I] by auto
    have alt: "lowest_tp a \<le> lowest_out a" using active'_wf a by blast
    have "lowest_tp s = lowest_tp a \<and> lowest_out s \<le> lowest_out a"
      using seq alt by (auto simp: update_sat_def Let_def split: if_splits prod.split Ranges.split)
    thus "\<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>'" using a active'_live by force
  qed
  have unp_live: "\<forall>s\<in>set ?unparked. \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>'"
  proof
    fix s assume sin: "s \<in> set ?unparked"
    have wfs: "wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v s" using uwf sin by auto
    have pt: "lowest_tp s = highest_tp s" using unp_pts sin by auto
    have reach: "{lowest_out s..highest_out s} = {q. \<exists>j. (v,q,j) \<in> SEQ proj ooov\<alpha>' ooov\<beta> \<and> lowest_tp s \<le> j \<and> j \<le> highest_tp s \<and> tp_qualifies I obs j q}"
      using wfs by (simp add: wf_Sat_def)
    have lohi: "lowest_out s \<le> highest_out s" using wfs by (simp add: wf_Sat_def wf_Sat_pre_def)
    hence "lowest_out s \<in> {lowest_out s..highest_out s}" by simp
    with reach obtain j where seqj: "(v, lowest_out s, j) \<in> SEQ proj ooov\<alpha>' ooov\<beta>" and jb: "lowest_tp s \<le> j" "j \<le> highest_tp s" by blast
    from jb pt have "j = lowest_tp s" by simp
    with seqj have "(v, lowest_out s, lowest_tp s) \<in> SEQ proj ooov\<alpha>' ooov\<beta>" by simp
    thus "\<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>'" by (auto simp: SEQ_def)
  qed
  have kept_live: "\<forall>s\<in>set ?kept. \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>'" using ku_live by auto
  have upd_live: "\<forall>x\<in>set (?unparked @ ?updated). \<forall>k\<in>{lowest_tp x + 1 .. lowest_out x}. (proj v, k) \<in> ooov\<alpha>'"
    using ku_live unp_live by auto
  have a9: "\<forall>s\<in>set ?new_active. \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>'"
    using apply_updates_list_run_covered[where proj=proj and v=v and ooov\<alpha>=ooov\<alpha>', OF kept_live upd_live] by simp
  have kept_al: "\<forall>s\<in>set ?kept. alive_act fr I obs s" using ku_alive by auto
  have upd_al: "\<forall>x\<in>set (?unparked @ ?updated). alive_act fr I obs x" using ku_alive by auto
  have alive_new: "\<forall>s\<in>set ?new_active. alive_act fr I obs s"
    unfolding nae by (rule foldl_insert_active_alive[OF kept_al upd_al])
  have alive_stillp: "\<forall>s\<in>set ?stillparked. alive_park fr I obs s"
  proof
    fix s assume "s \<in> set ?stillparked"
    hence "beta_tp s \<in> set (map beta_tp ?stillparked)" by simp
    also have "set (map beta_tp ?stillparked) \<subseteq> beta_tp ` set parked'"
      unfolding split_passive_old_beta by auto
    finally have "beta_tp s \<in> beta_tp ` set parked'" .
    then obtain p where p: "p \<in> set parked'" and bt: "beta_tp p = beta_tp s" by auto
    have "alive_park fr I obs p" using parked'_alive p by simp
    thus "alive_park fr I obs s" using bt by (simp add: alive_park_def)
  qed
  have a1': "\<forall>s\<in>set ?new_active. wf_Sat' fr Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v s" using a1 wf_Sat_imp_wf_Sat' by blast
  have a_ord: "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) ?new_active" by (rule sorted_wrt_output_ordered[OF a1 a2 a4 wfobs])
  show ?thesis unfolding result_eq
    by (simp only: wf_Sats'_def Sats.sel)
       (intro conjI; (rule a1' | rule a2 | rule p3 | rule a4 | rule a6 | rule p7 | rule p8 | rule C5 | rule a9 | rule alive_new | rule alive_stillp | rule a_ord))
qed

lemma wf_Sats'_update_sats_time:
  assumes wf:     "wf_Sats' fr Temporal.Past proj I obs obs_ref ooov\<alpha> ooov\<beta> v sats"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and wfobs:  "wf_obs_seq obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and seqmax: "active_seq_maximal proj ooov\<alpha> v sats"
      and pseqmax: "parked_seq_maximal proj ooov\<alpha> v sats"
      and inv':   "set pseq' = {k. (proj v, k) \<in> ooov\<alpha> \<and> alive_tp fr I obs_ref k}"
      and dist':  "distinct pseq'"
      and wfref:  "wf_obs_seq obs_ref"
  shows "wf_Sats' fr Temporal.Past proj I obs' obs_ref ooov\<alpha> ooov\<beta> v (fst (update_sats_time Temporal.Past sats obs' I))"
proof -
  let ?kept = "fst (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I)"
  let ?updated = "fst (snd (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I))"
  let ?unparked = "fst (snd (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I))"
  let ?stillparked = "fst (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I)"
  let ?new_active = "fst (apply_updates_list Temporal.Past ?kept (?unparked @ ?updated) [])"
  have Sobs': "wf_obs_seq obs'" unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  have act_alive: "\<forall>s\<in>set (active sats). alive_act fr I obs_ref s" using wf by (simp add: wf_Sats'_def)
  have prk_alive: "\<forall>s\<in>set (parked sats). alive_park fr I obs_ref s" using wf by (simp add: wf_Sats'_def)
  have result_eq: "fst (update_sats_time Temporal.Past sats obs' I) = Sats ?new_active ?stillparked"
    by (simp add: update_sats_time_def Let_def split: prod.split)
  have nae: "?new_active = foldl (\<lambda>A x. fst (insert_into_active_inner Temporal.Past A x False)) ?kept (?unparked @ ?updated)"
    by (rule apply_updates_list_fst)
  have p3: "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) ?stillparked"
    and p7: "\<forall>s\<in>set ?stillparked. \<forall>k\<in>{beta_tp s + 1 .. sequence s}. (proj v, k) \<in> ooov\<alpha>"
    and p8: "\<forall>s\<in>set ?stillparked. (v, beta_tp s) \<in> ooov\<beta>"
    using update_time_sats_parked_wf'[OF wf pseqmax] by blast+
  have kc1: "\<forall>s\<in>set ?kept. wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v s"
    and kc2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) ?kept"
    and kc4: "\<not> overlap ?kept Temporal.Past"
    and kc6: "\<forall>s\<in>set ?kept. sat_endpoints_ok I obs' s"
    using update_time_sats_kept_wf'[OF wfobs wf obs' notlit tslo tshi seqmax] by blast+
  have uwf: "\<forall>s\<in>set (?unparked @ ?updated). wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v s \<and> sat_endpoints_ok I obs' s"
    using update_time_sats_updates_wf'[OF wfobs wf obs' notlit tslo tshi seqmax pseqmax inv' dist' wfref] by blast
  have src_sorted: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (active sats)"
    using wf by (simp add: wf_Sats'_def)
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
      have "alive_park fr I obs_ref s0" using prk_alive s0 by simp
      thus ?thesis using ht by (simp add: alive_act_def alive_park_def)
    next
      case False
      with sin have "s \<in> set ?kept \<union> set ?updated" by auto
      then obtain a where a: "a \<in> set (active sats)" and reg: "highest_tp s = highest_tp a"
        using ku_reg by blast
      have "alive_act fr I obs_ref a" using act_alive a by simp
      thus ?thesis using reg by (simp add: alive_act_def)
    qed
  qed
  have wf_lh: "\<forall>s\<in>set ?kept \<union> set ?updated \<union> set ?unparked. lowest_tp s \<le> highest_tp s"
    using kc1 uwf by (auto simp: wf_Sat_Past_unfold)
  have nopart: "\<forall>a\<in>set ?kept \<union> set (?unparked @ ?updated). \<forall>b\<in>set ?kept \<union> set (?unparked @ ?updated).
       highest_tp a < lowest_tp b \<or> highest_tp b < lowest_tp a
     \<or> (lowest_tp a \<le> lowest_tp b \<and> highest_tp b \<le> highest_tp a)
     \<or> (lowest_tp b \<le> lowest_tp a \<and> highest_tp a \<le> highest_tp b)"
    by (rule nopart_from_pieces[OF ku_reg src_sorted unp_pts wf_lh])
  have ucov: "\<forall>j q. (v, q, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<longrightarrow> alive_tp fr I obs_ref j \<longrightarrow> tp_qualifies I obs' j q \<longrightarrow>
       (\<exists>e\<in>set ?kept \<union> set ?unparked \<union> set ?updated. lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
    using update_time_union_cover'[OF wfobs wf obs' notlit tslo tshi pseqmax inv' dist' wfref] by blast
  have coverH: "\<And>Css'. cl_inv proj I obs' ooov\<alpha> ooov\<beta> v Css' \<Longrightarrow> \<Union> (set Css') = set ?kept \<union> set (?unparked @ ?updated) \<Longrightarrow>
       (\<forall>S\<in>set Css'. \<forall>j q. Min (lowest_tp ` S) \<le> j \<longrightarrow> j \<le> Max (highest_tp ` S) \<longrightarrow> (v, q, j) \<in> SEQ proj ooov\<alpha> ooov\<beta>
           \<longrightarrow> tp_qualifies I obs' j q \<longrightarrow> (\<exists>e\<in>S. lowest_tp e \<le> j \<and> j \<le> highest_tp e))"
  proof -
    fix Css' assume clinv: "cl_inv proj I obs' ooov\<alpha> ooov\<beta> v Css'"
      and un: "\<Union> (set Css') = set ?kept \<union> set (?unparked @ ?updated)"
    have setU: "\<Union> (set Css') = set ?kept \<union> set ?unparked \<union> set ?updated" using un by auto
    have ucov': "\<forall>j q. (v, q, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<longrightarrow> alive_tp fr I obs_ref j \<longrightarrow> tp_qualifies I obs' j q
                \<longrightarrow> (\<exists>e\<in>\<Union> (set Css'). lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
      using ucov setU by simp
    have cl_alive: "\<forall>S\<in>set Css'. \<forall>e\<in>S. alive_act fr I obs_ref e" using un ku_alive by auto
    show "\<forall>S\<in>set Css'. \<forall>j q. Min (lowest_tp ` S) \<le> j \<longrightarrow> j \<le> Max (highest_tp ` S) \<longrightarrow> (v, q, j) \<in> SEQ proj ooov\<alpha> ooov\<beta>
           \<longrightarrow> tp_qualifies I obs' j q \<longrightarrow> (\<exists>e\<in>S. lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
      by (rule cover_per_cluster''[OF wfref clinv cl_alive ucov'])
  qed
  have a1: "\<forall>s\<in>set ?new_active. wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v s"
    and a2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) ?new_active"
    and a4: "\<not> overlap ?new_active Temporal.Past"
    and a6: "\<forall>s\<in>set ?new_active. sat_endpoints_ok I obs' s"
    using fold_preserves_active_wf[where ooov\<alpha> = ooov\<alpha>, OF Sobs' kc1 kc2 kc4 kc6 uwf nopart coverH] by blast+
  from wf[unfolded wf_Sats'_def] have C5in: "\<forall>i j. (v, i, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<longrightarrow> alive_tp fr I obs_ref j \<longrightarrow>
      (if \<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j i'
       then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
       else \<exists>s\<in>set (parked sats). beta_tp s = j)" by blast
  have C5: "\<forall>i j. (v, i, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<longrightarrow> alive_tp fr I obs_ref j \<longrightarrow>
      (if \<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs' j i'
       then \<exists>s\<in>set ?new_active. j \<in> {lowest_tp s..highest_tp s}
       else \<exists>s\<in>set ?stillparked. beta_tp s = j)"
  proof (intro allI impI)
    fix i j assume seqij: "(v, i, j) \<in> SEQ proj ooov\<alpha> ooov\<beta>" and aj: "alive_tp fr I obs_ref j"
    show "if \<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs' j i'
          then \<exists>s\<in>set ?new_active. j \<in> {lowest_tp s..highest_tp s}
          else \<exists>s\<in>set ?stillparked. beta_tp s = j"
    proof (cases "\<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs' j i'")
      case True
      then obtain i' where i': "(v, i', j) \<in> SEQ proj ooov\<alpha> ooov\<beta>" "tp_qualifies I obs' j i'" by blast
      from ucov i' aj obtain e where e: "e \<in> set ?kept \<union> set ?unparked \<union> set ?updated"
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
      have bj: "(v, j) \<in> ooov\<beta>" using seqij by (auto simp: SEQ_def)
      have triv: "(v, j, j) \<in> SEQ proj ooov\<alpha> ooov\<beta>" using bj by (auto simp: SEQ_def)
      have noi: "\<not> (\<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j i')"
      proof
        assume "\<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j i'"
        then obtain i' where si: "(v, i', j) \<in> SEQ proj ooov\<alpha> ooov\<beta>" and iri: "tp_qualifies I obs j i'" by blast
        have "tp_qualifies I obs' j i'" using iri unfolding obs' by (rule approximation_obs_mono[OF wfobs notlit tslo tshi])
        with si False show False by blast
      qed
      have "\<exists>s\<in>set (parked sats). beta_tp s = j" using C5in[rule_format, OF triv aj] noi by simp
      then obtain s0 where s0: "s0 \<in> set (parked sats)" and bt: "beta_tp s0 = j" by blast
      have rdy: "(v, beta_tp s0) \<in> ooov\<beta> \<and> sequence s0 = up (get_pseq Temporal.Past (beta_tp s0) pseq')"
        using update_time_parked'_ready'[OF wf inv' dist' pseqmax wfref] s0 by blast
      have bj0: "(v, beta_tp s0) \<in> ooov\<beta>" and seqr: "sequence s0 = up (get_pseq Temporal.Past (beta_tp s0) pseq')" using rdy by simp_all
      have notfire: "\<not> (\<exists>sat_val ov. compute_sat Temporal.Past (beta_tp s0) I obs' [beta_tp s0 ..< Suc (sequence s0)] = (Inr sat_val, ov))"
      proof
        assume "\<exists>sat_val ov. compute_sat Temporal.Past (beta_tp s0) I obs' [beta_tp s0 ..< Suc (sequence s0)] = (Inr sat_val, ov)"
        then obtain sat_val ov where csInr: "compute_sat Temporal.Past (beta_tp s0) I obs' [beta_tp s0 ..< Suc (sequence s0)] = (Inr sat_val, ov)" by blast
        have "active_beta proj ooov\<alpha> ooov\<beta> I obs' v (beta_tp s0)"
          by (rule fires_imp_active_alive_ref[where proj = proj and v = v, OF inv' bj0 seqr csInr])
        hence "\<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs' j i'" using bt by (auto simp: active_beta_def)
        thus False using False by simp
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
    using wf by (simp add: wf_Sats'_def)
  have ku_live: "\<forall>s\<in>set ?kept \<union> set ?updated. \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>"
  proof
    fix s assume "s \<in> set ?kept \<union> set ?updated"
    then obtain a where a: "a \<in> set (active sats)"
      and seqe: "s = (if new_output a (qual_band I obs' (lowest_tp a) (Ranges.Range (lowest_tp a) (seq a))) \<or> new_output a (qual_band I obs' (highest_tp a) (Ranges.Range (lowest_tp a) (seq a)))
                     then fst (update_sat Temporal.Past a (qual_band I obs' (lowest_tp a) (Ranges.Range (lowest_tp a) (seq a))) (qual_band I obs' (highest_tp a) (Ranges.Range (lowest_tp a) (seq a)))) else a)"
      using split_active_set[of "active sats" "[]" "[]" "[]" obs' I] by auto
    have alt: "lowest_tp a \<le> lowest_out a" using a wf by (auto simp: wf_Sats'_def wf_Sat'_def wf_Sat_pre_def)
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
    have "alive_park fr I obs_ref p" using prk_alive p by simp
    thus "alive_park fr I obs_ref s" using bt by (simp add: alive_park_def)
  qed
  have a1': "\<forall>s\<in>set ?new_active. wf_Sat' fr Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v s" using a1 wf_Sat_imp_wf_Sat' by blast
  have a_ord: "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) ?new_active" by (rule sorted_wrt_output_ordered[OF a1 a2 a4 Sobs'])
  show ?thesis unfolding result_eq
    by (simp only: wf_Sats'_def Sats.sel)
       (intro conjI; (rule a1' | rule a2 | rule p3 | rule a4 | rule a6 | rule p7 | rule p8 | rule C5 | rule a9 | rule alive_new | rule alive_stillp | rule a_ord))
qed

lemma back_index_add_\<alpha>_proj:
  \<comment> \<open>back_index_add_\<alpha> preserves the (a = proj b) conjunct: it only ever appends (v, []) (no new b's).\<close>
  assumes "\<forall>(a, bs)\<in>set back_index. \<forall>b\<in>set bs. a = proj b"
  shows "\<forall>(a, bs)\<in>set (back_index_add_\<alpha> v back_index). \<forall>b\<in>set bs. a = proj b"
  using assms by (cases "find (\<lambda>(val, _). val = v) back_index") (auto simp: back_index_add_\<alpha>_def)

lemma back_index_add_\<beta>_proj:
  \<comment> \<open>back_index_add_\<beta> preserves (a = proj b): the only new b is v under key \<alpha>, and \<alpha> = proj v.\<close>
  assumes "\<forall>(a, bs)\<in>set back_index. \<forall>b\<in>set bs. a = proj b"
      and "\<alpha> = proj v"
  shows "\<forall>(a, bs)\<in>set (back_index_add_\<beta> \<alpha> v back_index). \<forall>b\<in>set bs. a = proj b"
proof (cases "find (\<lambda>(val, _). val = \<alpha>) back_index")
  case None
  have "set (back_index_add_\<beta> \<alpha> v back_index) = insert (\<alpha>,[v]) (set back_index)"
    using None by (simp add: back_index_add_\<beta>_def)
  thus ?thesis using assms by auto
next
  case (Some x)
  hence le: "back_index_add_\<beta> \<alpha> v back_index
           = map (\<lambda>(val,vals). if val=\<alpha> then (val, List.insert v vals) else (val,vals)) back_index"
    by (simp add: back_index_add_\<beta>_def)
  show ?thesis
  proof safe
    fix a bs b assume m: "(a,bs) \<in> set (back_index_add_\<beta> \<alpha> v back_index)" and bin: "b \<in> set bs"
    from m obtain val vals where vv: "(val,vals) \<in> set back_index"
      and eq: "(a,bs) = (if val=\<alpha> then (val, List.insert v vals) else (val,vals))"
      unfolding le by auto
    show "a = proj b"
    proof (cases "val = \<alpha>")
      case True
      hence ab: "a = \<alpha>" "bs = List.insert v vals" using eq by auto
      with bin have "b = v \<or> b \<in> set vals" by (auto simp: set_insert)
      thus ?thesis using assms vv True ab by auto
    next
      case False
      hence "a = val" "bs = vals" using eq by auto
      thus ?thesis using assms vv bin by auto
    qed
  qed
qed

lemma back_index_add_\<beta>_distinct_all_\<alpha>:
  \<comment> \<open>back_index_add_\<beta> preserves distinctness of the \<alpha>-keys: appends a FRESH \<alpha> (find None \<Longrightarrow> \<alpha>\<notin>keys), else
     the map keeps every first-component val unchanged \<Longrightarrow> back_index_all_\<alpha> unchanged.\<close>
  assumes "distinct (back_index_all_\<alpha> back_index)"
  shows "distinct (back_index_all_\<alpha> (back_index_add_\<beta> \<alpha> v back_index))"
proof (cases "find (\<lambda>(val, _). val = \<alpha>) back_index")
  case None
  hence "\<alpha> \<notin> set (back_index_all_\<alpha> back_index)"
    by (auto simp: find_None_iff case_prod_beta set_back_index_all_\<alpha> image_iff)
  thus ?thesis using None assms by (simp add: back_index_add_\<beta>_def back_index_all_\<alpha>_def)
next
  case (Some x)
  have "back_index_all_\<alpha> (back_index_add_\<beta> \<alpha> v back_index) = back_index_all_\<alpha> back_index"
    using Some by (simp add: back_index_add_\<beta>_def back_index_all_\<alpha>_def case_prod_beta cong: map_cong)
  thus ?thesis using assms by simp
qed

lemma back_index_all_\<beta>_add_\<beta>_other:
  \<comment> \<open>adding \<beta> under key a leaves the \<beta>-list of any OTHER key \<alpha>_key unchanged (the map preserves first-components,
     find by \<alpha>_key\<noteq>a picks the same entry, untouched).\<close>
  assumes "\<alpha>_key \<noteq> a"
  shows "back_index_all_\<beta> \<alpha>_key (back_index_add_\<beta> a v back_index) = back_index_all_\<beta> \<alpha>_key back_index"
proof (cases "find (\<lambda>(val,_). val=a) back_index")
  case None
  thus ?thesis using assms by (auto simp: back_index_add_\<beta>_def back_index_all_\<beta>_def)
next
  case (Some x)
  let ?g = "\<lambda>(val,vals). if val=a then (val, List.insert v vals) else (val,vals)"
  have ba: "back_index_add_\<beta> a v back_index = map ?g back_index"
    using Some by (simp add: back_index_add_\<beta>_def)
  have fm: "find (\<lambda>(val,_). val=\<alpha>_key) (map ?g back_index) = find (\<lambda>(val,_). val=\<alpha>_key) back_index"
    using assms by (induct back_index) (auto split: if_splits simp: case_prod_beta)
  show ?thesis unfolding back_index_all_\<beta>_def ba using fm by simp
qed

lemma back_index_all_\<beta>_add_\<beta>_same:
  \<comment> \<open>adding \<beta>=v under key a augments a's \<beta>-list by v (as a set): set (\<beta>-list a after) = insert v (set before).\<close>
  shows "set (back_index_all_\<beta> a (back_index_add_\<beta> a v back_index)) = insert v (set (back_index_all_\<beta> a back_index))"
proof (cases "find (\<lambda>(val,_). val=a) back_index")
  case None
  thus ?thesis by (auto simp: back_index_add_\<beta>_def back_index_all_\<beta>_def)
next
  case (Some x)
  have Px: "(\<lambda>(val,_). val = a) x" using Some by (metis find_Some_iff)
  have px: "fst x = a" using Px by (simp add: case_prod_beta)
  obtain vals0 where xeq: "x = (a, vals0)" using px by (cases x) auto
  let ?g = "\<lambda>(val,vals). if val=a then (val, List.insert v vals) else (val,vals)"
  have ba: "back_index_add_\<beta> a v back_index = map ?g back_index"
    using Some by (simp add: back_index_add_\<beta>_def)
  have fm: "find (\<lambda>(val,_). val=a) (map ?g back_index) = map_option ?g (find (\<lambda>(val,_). val=a) back_index)"
    by (induct back_index) (auto split: if_splits simp: case_prod_beta)
  have lhs: "back_index_all_\<beta> a (back_index_add_\<beta> a v back_index) = List.insert v vals0"
    unfolding back_index_all_\<beta>_def ba using fm Some xeq by simp
  have rhs: "back_index_all_\<beta> a back_index = vals0" using Some xeq by (simp add: back_index_all_\<beta>_def)
  show ?thesis using lhs rhs by (simp add: set_insert)
qed

lemma back_index_add_\<alpha>_distinct_all_\<alpha>:
  \<comment> \<open>back_index_add_\<alpha> preserves distinctness of the \<alpha>-keys: appends a FRESH v (find None \<Longrightarrow> v\<notin>keys), else no-op.\<close>
  assumes "distinct (back_index_all_\<alpha> back_index)"
  shows "distinct (back_index_all_\<alpha> (back_index_add_\<alpha> v back_index))"
proof (cases "find (\<lambda>(val, _). val = v) back_index")
  case None
  hence "v \<notin> set (back_index_all_\<alpha> back_index)"
    by (auto simp: find_None_iff case_prod_beta set_back_index_all_\<alpha> image_iff)
  thus ?thesis using None assms by (simp add: back_index_add_\<alpha>_def back_index_all_\<alpha>_def)
next
  case (Some x)
  thus ?thesis using assms by (simp add: back_index_add_\<alpha>_def)
qed

lemma wf_sincei'I:
  \<comment> \<open>constructor for the frontier-relativised invariant (parallels wf_sinceiI; drops L43/L44, inner-None = True).\<close>
  "f (1 :: 2) = wm_\<alpha> \<Longrightarrow> f (2 :: 2) = wm_\<beta> \<Longrightarrow>
   proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) \<Longrightarrow> wf_obs_seq obs \<Longrightarrow>
   attrs (1 :: 2) = fv_tra \<alpha> \<Longrightarrow> attrs (2 :: 2) = fv_tra \<beta> \<Longrightarrow> FV_tra \<alpha> \<subseteq> FV_tra \<beta> \<Longrightarrow>
   length (attrs 1) \<le> length (attrs 2) \<Longrightarrow> distinct (attrs 1) \<and> distinct (attrs 2) \<Longrightarrow>
   (\<forall>(a, bs) \<in> set back_index. \<forall>b \<in> set bs. a = proj b) \<Longrightarrow>
   distinct (back_index_all_\<alpha> back_index) \<Longrightarrow>
   (\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
     Some ((inner, pseq)) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
         Some (sats) \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key
                     \<and> wf_Sats' fr Temporal.Past proj I obs obs_ref ooov\<alpha> ooov\<beta> \<beta>_key sats
       | None \<Rightarrow> True)
       \<and> \<alpha>_key \<in> fst ` set back_index \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> alive_tp fr I obs_ref i})
   | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> alive_tp fr I obs_ref i} = {}) \<Longrightarrow>
   (\<forall>b j. (b, j) \<in> ooov\<beta> \<and> alive_tp fr I obs j \<longrightarrow>
      (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats)) \<Longrightarrow>
   wf_sincei' fr wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs obs_ref attrs back_index sats_seqs"
  by (auto simp add: wf_sincei'_def)

lemma wf_Sat'_imp_ho:
  \<comment> \<open>alive version of wf_Sat_imp_ho (Temporal.3273): highest_out = min(b2, seq).  Uses wf_Sat' only via
     the \<Longrightarrow> direction (range\<subseteq>reachable, P1) for the witness and the alive \<Longleftarrow> direction (P2) at the alive
     highest_tp for b2\<in>range — so needs aht: alive_tp of highest_tp.\<close>
  assumes wfobs: "wf_obs_seq obs"
      and wf:   "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s"
      and aph:  "qual_band I obs (highest_tp s) (Ranges.Range (lowest_tp s) (seq s)) = Ranges.Range a2 b2"
      and a2ho: "a2 \<le> highest_out s"
      and aht:  "alive_tp fr I obs (highest_tp s)"
  shows "highest_out s = min b2 (seq s)"
proof -
  let ?lt = "lowest_tp s" and ?ht = "highest_tp s" and ?lo = "lowest_out s" and ?ho = "highest_out s"
  have pre: "wf_Sat_pre Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s" using wf by (rule wf_Sat'_imp_pre)
  from pre have P: "?lt \<le> ?ht" "?lo \<le> ?ho" "?ht \<le> ?ho" "?ho \<le> seq s" "(v, ?ht) \<in> ooov\<beta>"
      "\<forall>i\<in>{?ht + 1 .. seq s}. (proj v, i) \<in> ooov\<alpha>"
    by (auto simp: wf_Sat_pre_Past_unfold)
  have ab2: "a2 \<le> b2" using qual_band_le[OF aph] .
  have b2mem: "in_range b2 (qual_band I obs ?ht (Ranges.Range ?lt (seq s)))" using aph ab2 by (simp add: in_range_def)
  have b2q: "tp_qualifies I obs ?ht b2" and b2r: "?lt \<le> b2" "b2 \<le> seq s"
    using qual_band_in_range[OF wfobs] b2mem by (auto simp: in_range_def)
  have a2mem: "in_range a2 (qual_band I obs ?ht (Ranges.Range ?lt (seq s)))" using aph ab2 by (simp add: in_range_def)
  have a2q: "tp_qualifies I obs ?ht a2" using qual_band_in_range[OF wfobs] a2mem by auto
  have hoin: "?ho \<in> {?lo..?ho}" using P(2) by simp
  obtain j where jh: "j \<le> ?ht" and tqj: "tp_qualifies I obs j ?ho"
    using wf_Sat'_range_reachable[OF wf hoin] by blast
  have upper: "snd (approximate_ts ?ho obs) \<le> enat (fst (approximate_ts ?ht obs)) + right I"
  proof -
    have "snd (approximate_ts ?ho obs) \<le> enat (fst (approximate_ts j obs)) + right I"
      using tqj unfolding tp_qualifies_def by auto
    moreover have "enat (fst (approximate_ts j obs)) + right I \<le> enat (fst (approximate_ts ?ht obs)) + right I"
      using approximate_ts_mono_wf[OF wfobs, of j ?ht] jh by (auto simp: add_right_mono)
    ultimately show ?thesis by (meson order_trans)
  qed
  have lower: "left I = 0 \<or> snd (approximate_ts ?ht obs) + enat (left I) \<le> enat (fst (approximate_ts ?ho obs))"
  proof (cases "left I = 0")
    case True thus ?thesis by simp
  next
    case False
    have "snd (approximate_ts ?ht obs) + enat (left I) \<le> enat (fst (approximate_ts a2 obs))"
      using a2q False unfolding tp_qualifies_def by auto
    moreover have "enat (fst (approximate_ts a2 obs)) \<le> enat (fst (approximate_ts ?ho obs))"
      using approximate_ts_mono_wf[OF wfobs, of a2 ?ho] a2ho by auto
    ultimately show ?thesis by (meson order_trans)
  qed
  have tqht: "tp_qualifies I obs ?ht ?ho" unfolding tp_qualifies_def using lower upper by simp
  have ltho: "?lt \<le> ?ho" using P(1) P(3) by simp
  have "in_range ?ho (qual_band I obs ?ht (Ranges.Range ?lt (seq s)))"
    using qual_band_in_range[OF wfobs] tqht ltho P(4) by (auto simp: in_range_def)
  hence hob2: "?ho \<le> b2" using aph by (simp add: in_range_def)
  have htb2: "?ht \<le> b2" using P(3) hob2 by simp
  have seqb2: "(v,b2,?ht) \<in> SEQ proj ooov\<alpha> ooov\<beta>"
    unfolding SEQ_def using htb2 P(5) P(6) b2r(2) by (auto simp: atLeastLessThanSuc_atLeastAtMost)
  have b2in: "b2 \<in> {?lo..?ho}"
    using wf_Sat'_alive_in_range[OF wf seqb2 P(1) order.refl b2q aht] by simp
  hence b2ho: "b2 \<le> ?ho" by simp
  show ?thesis using hob2 b2ho b2r(2) by simp
qed

lemma chain_merge_endpoints':
  \<comment> \<open>alive version of chain_merge_endpoints (Temporal.5459): sat_endpoints_ok of the chain-merge from
     component eok + the fold-field geometry; the lone ho-equation uses wf_Sat'_imp_ho (needs aht of the merge's highest_tp).\<close>
  assumes wfobs:   "wf_obs_seq obs"
      and cc_wf:   "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> B v (fst (chain_merge Temporal.Past sat xs acc))"
      and eok:     "\<forall>e\<in>insert sat (set xs). sat_endpoints_ok I obs e"
      and aht:     "alive_tp fr I obs (highest_tp (fst (chain_merge Temporal.Past sat xs acc)))"
  shows "sat_endpoints_ok I obs (fst (chain_merge Temporal.Past sat xs acc))"
proof -
  let ?cc = "fst (chain_merge Temporal.Past sat xs acc)"
  let ?L = "fold min (map lowest_tp xs) (lowest_tp sat)"
  let ?H = "fold max (map highest_tp xs) (highest_tp sat)"
  let ?LO = "fold min (map lowest_out xs) (lowest_out sat)"
  let ?HO = "fold max (map highest_out xs) (highest_out sat)"
  have fL: "lowest_tp ?cc = ?L" by (rule chain_merge_lowest_tp)
  have fH: "highest_tp ?cc = ?H" by (rule chain_merge_highest_tp)
  have fLO: "lowest_out ?cc = ?LO" by (rule chain_merge_lowest_out)
  have fHO: "highest_out ?cc = ?HO" by (rule chain_merge_highest_out)
  have ord_lo: "\<forall>a\<in>insert sat (set xs). \<forall>b\<in>insert sat (set xs).
                  lowest_tp a \<le> lowest_tp b \<longrightarrow> lowest_out a \<le> lowest_out b"
  proof (intro ballI impI)
    fix a b assume aI: "a \<in> insert sat (set xs)" and bI: "b \<in> insert sat (set xs)"
       and lab: "lowest_tp a \<le> lowest_tp b"
    from eok aI have ea: "sat_endpoints_ok I obs a" by blast
    from eok bI have eb: "sat_endpoints_ok I obs b" by blast
    show "lowest_out a \<le> lowest_out b" by (rule eok_lowest_out_mono[OF wfobs ea eb lab])
  qed
  then obtain e0 where e0in: "e0 \<in> insert sat (set xs)" and e0L: "lowest_tp e0 = ?L"
    by auto (metis (mono_tags, opaque_lifting) fold_min_in imageE insert_iff)
  have e0min: "\<And>x. x \<in> insert sat (set xs) \<Longrightarrow> lowest_tp e0 \<le> lowest_tp x"
  proof -
    fix x assume "x \<in> insert sat (set xs)"
    thus "lowest_tp e0 \<le> lowest_tp x" unfolding e0L
      using fold_min_le_base[of "map lowest_tp xs" "lowest_tp sat"]
            fold_min_le_elem[of x xs lowest_tp "lowest_tp sat"] by auto
  qed
  have lo_e0: "?LO = lowest_out e0"
  proof (rule le_antisym)
    show "?LO \<le> lowest_out e0"
    proof (cases "e0 = sat")
      case True thus ?thesis using fold_min_le_base[of "map lowest_out xs" "lowest_out sat"] by simp
    next
      case False hence "e0 \<in> set xs" using e0in by simp
      thus ?thesis using fold_min_le_elem[of e0 xs lowest_out "lowest_out sat"] by simp
    qed
    show "lowest_out e0 \<le> ?LO" unfolding le_fold_min_iff using ord_lo e0in e0min by auto
  qed
  have "\<exists>e1\<in>insert sat (set xs). highest_tp e1 = ?H"
    using fold_max_in[of highest_tp xs "highest_tp sat"] by (auto simp: image_iff)
  then obtain e1 where e1in: "e1 \<in> insert sat (set xs)" and e1H: "highest_tp e1 = ?H" by blast
  have e1max: "\<And>x. x \<in> insert sat (set xs) \<Longrightarrow> highest_tp x \<le> highest_tp e1"
  proof -
    fix x assume "x \<in> insert sat (set xs)"
    thus "highest_tp x \<le> highest_tp e1" unfolding e1H
      using fold_max_ge_base[of "highest_tp sat" "map highest_tp xs"]
            fold_max_ge_elem[of x xs highest_tp "highest_tp sat"] by auto
  qed
  have hoe1: "highest_out e1 \<le> ?HO"
  proof (cases "e1 = sat")
    case True thus ?thesis using fold_max_ge_base[of "highest_out sat" "map highest_out xs"] by simp
  next
    case False hence "e1 \<in> set xs" using e1in by simp
    thus ?thesis using fold_max_ge_elem[of e1 xs highest_out "highest_out sat"] by simp
  qed
  from eok e0in have eoke0: "sat_endpoints_ok I obs e0" by blast
  then obtain a1 b1 where e0a: "qual_band I obs (lowest_tp e0) (Ranges.Range (lowest_tp e0) (seq e0)) = Ranges.Range a1 b1"
    and e0lo: "lowest_out e0 = max a1 (lowest_tp e0)" by (auto simp: sat_endpoints_ok_def)
  from eok e1in have eoke1: "sat_endpoints_ok I obs e1" by blast
  then obtain a2 b2 where e1a: "qual_band I obs (highest_tp e1) (Ranges.Range (lowest_tp e1) (seq e1)) = Ranges.Range a2 b2"
    and e1a2: "a2 \<le> highest_out e1" by (auto simp: sat_endpoints_ok_def)
  have seqe0: "seq e0 \<le> seq ?cc" using chain_merge_contains[OF e0in] by blast
  have seqe1: "seq e1 \<le> seq ?cc" using chain_merge_contains[OF e1in] by blast
  have lte1: "lowest_tp ?cc \<le> lowest_tp e1" using fL e0L e0min[OF e1in] by simp
  have e0a': "qual_band I obs (lowest_tp ?cc) (Ranges.Range (lowest_tp ?cc) (seq e0)) = Ranges.Range a1 b1"
    using e0a fL e0L by simp
  from qual_band_extend_up[OF e0a' seqe0] obtain b1' where
    apl_cc: "qual_band I obs (lowest_tp ?cc) (Ranges.Range (lowest_tp ?cc) (seq ?cc)) = Ranges.Range a1 b1'" by blast
  have e1a': "qual_band I obs (highest_tp ?cc) (Ranges.Range (lowest_tp e1) (seq e1)) = Ranges.Range a2 b2"
    using e1a fH e1H by simp
  from qual_band_run_mono[OF e1a' lte1 seqe1] obtain a2' b2' where
    aph_cc: "qual_band I obs (highest_tp ?cc) (Ranges.Range (lowest_tp ?cc) (seq ?cc)) = Ranges.Range a2' b2'"
    and a2'le: "a2' \<le> a2" by blast
  have lo_cc: "lowest_out ?cc = max a1 (lowest_tp ?cc)" using fLO lo_e0 e0lo e0L fL by simp
  have a2_cc: "a2' \<le> highest_out ?cc" using fHO hoe1 e1a2 a2'le by linarith
  have ho_cc: "highest_out ?cc = min b2' (seq ?cc)" by (rule wf_Sat'_imp_ho[OF wfobs cc_wf aph_cc a2_cc aht])
  show ?thesis unfolding sat_endpoints_ok_def using apl_cc aph_cc lo_cc ho_cc a2_cc by blast
qed

lemma wf_Sats'_insert_beta_in_sats:
  \<comment> \<open>alive (wf_Sats') version of the on-key \<beta> heart wf_Sats_insert_beta_in_sats (Temporal.6945): same case
     structure; c6\<rightarrow>c6' just ADDS the alive_tp j guard (only helps — threaded into c6_base'); the Inr struct/merge
     go through the ' machinery (wf_Sat'_insert_beta_any, no_overlap_struct', merge_struct', chain_merge_wf_cov',
     merge_block_region_sep', region_overlap_imp_connected' for dr'); alive_act/alive_park reconstructed from aivi.\<close>
  assumes wf:       "wf_Sats' fr Temporal.Past proj I obs obs ooov\<alpha> ooov\<beta> v sats"
      and pseq_inv: "set pseq = {j. (proj v, j) \<in> ooov\<alpha> \<and> alive_tp fr I obs j}"
      and pseq_dst: "distinct pseq"
      and wfobs:    "wf_obs_seq obs"
      and aivi:     "alive_tp fr I obs i"
  shows "wf_Sats' fr Temporal.Past proj I obs obs ooov\<alpha> (insert (v, i) ooov\<beta>) v
           (fst (insert_beta_in_sats sats Temporal.Past i I obs pseq))"
proof -
  let ?\<beta>' = "insert (v, i) ooov\<beta>"
  obtain res ov where cs: "compute_sat Temporal.Past i I obs pseq = (res, ov)"
    by (cases "compute_sat Temporal.Past i I obs pseq") auto
  have wf_act: "\<forall>s\<in>set (active sats). wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s"
    using wf by (simp add: wf_Sats'_def)
  have sorted_tp: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (active sats)" using wf by (simp add: wf_Sats'_def)
  have sorted_p: "sorted_wrt (\<lambda>x y. beta_tp x < beta_tp y) (parked sats)" using wf by (simp add: wf_Sats'_def)
  have nov: "\<not> overlap (active sats) Temporal.Past" using wf by (simp add: wf_Sats'_def)
  have park_beta\<beta>_base: "\<forall>s\<in>set (parked sats). (v, beta_tp s) \<in> ooov\<beta>" using wf by (simp add: wf_Sats'_def)
  have park_beta\<beta>': "\<forall>s\<in>set (parked sats). (v, beta_tp s) \<in> ?\<beta>'" using park_beta\<beta>_base by blast
  have eok_act': "\<forall>s\<in>set (active sats). sat_endpoints_ok I obs s" using wf by (simp add: wf_Sats'_def)
  have run_park': "\<forall>s\<in>set (parked sats). \<forall>k\<in>{beta_tp s + 1..sequence s}. (proj v, k) \<in> ooov\<alpha>" using wf by (simp add: wf_Sats'_def)
  have c9_act: "\<forall>s\<in>set (active sats). \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>" using wf by (simp add: wf_Sats'_def)
  have alive_act_base: "\<forall>s\<in>set (active sats). alive_act fr I obs s" using wf by (simp add: wf_Sats'_def)
  have alive_park_base: "\<forall>s\<in>set (parked sats). alive_park fr I obs s" using wf by (simp add: wf_Sats'_def)
  have aht_base: "\<forall>s\<in>set (active sats). alive_tp fr I obs (highest_tp s)" using alive_act_base by (simp add: alive_act_def)
  have c6_base': "\<forall>i' j. (v,i',j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<longrightarrow> alive_tp fr I obs j \<longrightarrow>
       (if \<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j k
        then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
        else \<exists>s\<in>set (parked sats). beta_tp s = j)"
    using wf[unfolded wf_Sats'_def] by blast
  have wf_act': "\<forall>s\<in>set (active sats). wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ?\<beta>' v s"
    using wf_act wf_Sat'_insert_beta_any by blast
  have seq_eq_off: "\<And>i' j. j \<noteq> i \<Longrightarrow>
      ((v,i',j) \<in> SEQ proj ooov\<alpha> ?\<beta>') = ((v,i',j) \<in> SEQ proj ooov\<alpha> ooov\<beta>)"
    by (auto simp: SEQ_def)

  show ?thesis
  proof (cases res)
    case (Inl seq_val)
    have ov_empty: "ov = Empty" using cs Inl by (auto simp: compute_sat_def Let_def split: if_splits)
    have seq_eq: "seq_val = Seq i (up (get_pseq Temporal.Past i pseq))"
      using cs Inl by (auto simp: compute_sat_def Let_def split: if_splits)
    have beta_seq: "beta_tp seq_val = i" using seq_eq by simp
    let ?parked' = "sort_key beta_tp (parked sats @ [seq_val])"
    show ?thesis
    proof (cases "list_ex (\<lambda>s. beta_tp s = beta_tp seq_val) (parked sats)")
      case True
      then obtain s0 where s0: "s0 \<in> set (parked sats)" "beta_tp s0 = beta_tp seq_val"
        by (auto simp: list_ex_iff)
      have in\<beta>: "(v, i) \<in> ooov\<beta>" using park_beta\<beta>_base s0 beta_seq by metis
      have skip: "fst (insert_beta_in_sats sats Temporal.Past i I obs pseq) = sats"
        using cs Inl True by (simp add: insert_beta_in_sats_def insert_into_parked_def Let_def split: prod.split)
      show ?thesis unfolding skip insert_absorb[OF in\<beta>] by (rule wf)
    next
      case False
      have nd0: "\<not> list_ex (\<lambda>s. beta_tp s = beta_tp seq_val) (parked sats)" using False by simp
    have result_eq: "fst (insert_beta_in_sats sats Temporal.Past i I obs pseq) = Sats (active sats) ?parked'"
      using cs Inl by (simp add: insert_beta_in_sats_def insert_into_parked_def nd0 Let_def split: prod.split)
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
    have cs_Inl: "compute_sat Temporal.Past i I obs pseq = (Inl seq_val, ov)" using cs Inl by simp
    have no_out_i: "\<not> (\<exists>k. (v,k,i) \<in> SEQ proj ooov\<alpha> ?\<beta>' \<and> tp_qualifies I obs i k)"
      using compute_sat_Inl_no_out_alive[where proj=proj and v=v, OF cs_Inl wfobs pseq_inv pseq_dst aivi] by simp
    have c6': "\<forall>i' j. (v,i',j) \<in> SEQ proj ooov\<alpha> ?\<beta>' \<longrightarrow> alive_tp fr I obs j \<longrightarrow>
                (if \<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ?\<beta>' \<and> tp_qualifies I obs j k
                 then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
                 else \<exists>s\<in>set ?parked'. beta_tp s = j)"
    proof (intro allI impI)
      fix i' j assume seqj: "(v,i',j) \<in> SEQ proj ooov\<alpha> ?\<beta>'" and aj: "alive_tp fr I obs j"
      show "(if \<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ?\<beta>' \<and> tp_qualifies I obs j k
             then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
             else \<exists>s\<in>set ?parked'. beta_tp s = j)"
      proof (cases "j = i")
        case True
        have nocond: "\<not> (\<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ?\<beta>' \<and> tp_qualifies I obs j k)"
          using no_out_i True by simp
        have "seq_val \<in> set ?parked' \<and> beta_tp seq_val = j" using set_parked'_eq beta_seq True by simp
        hence "\<exists>s\<in>set ?parked'. beta_tp s = j" by blast
        thus ?thesis by (simp add: if_not_P[OF nocond])
      next
        case False
        have eq_tuple: "(v,i',j) \<in> SEQ proj ooov\<alpha> ooov\<beta>" using seqj seq_eq_off[OF False] by simp
        have cond_eq: "(\<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ?\<beta>' \<and> tp_qualifies I obs j k)
                     = (\<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j k)"
          using seq_eq_off[OF False] by blast
        from c6_base' eq_tuple aj
        have base: "(if \<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j k
                     then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
                     else \<exists>s\<in>set (parked sats). beta_tp s = j)" by blast
        show ?thesis
        proof (cases "\<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j k")
          case True
          with base have "\<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}" by simp
          thus ?thesis using True cond_eq by simp
        next
          case False
          with base have "\<exists>s\<in>set (parked sats). beta_tp s = j" by simp
          hence wpark': "\<exists>s\<in>set ?parked'. beta_tp s = j" using set_parked'_eq by auto
          have ncond': "\<not> (\<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ?\<beta>' \<and> tp_qualifies I obs j k)"
            using False cond_eq by simp
          from wpark' show ?thesis by (simp add: if_not_P[OF ncond'])
        qed
      qed
    qed
    have run_seqval: "\<forall>k\<in>{beta_tp seq_val + 1..sequence seq_val}. (proj v, k) \<in> ooov\<alpha>"
    proof -
      have sq: "seq_val = Seq i (up (get_pseq Temporal.Past i pseq))"
        using cs_Inl by (auto simp: compute_sat_def Let_def split: if_splits)
      show ?thesis unfolding sq Seq.sel using get_pseq_run_alpha_alive[where proj=proj and v=v, OF pseq_inv]
        by (auto simp: Suc_le_eq)
    qed
    have c_run: "\<forall>s\<in>set ?parked'. \<forall>k\<in>{beta_tp s + 1..sequence s}. (proj v, k) \<in> ooov\<alpha>"
      using run_park' run_seqval set_parked'_eq by auto
    have c8_inl: "\<forall>s\<in>set ?parked'. (v, beta_tp s) \<in> ?\<beta>'"
      using park_beta\<beta>' set_parked'_eq beta_seq by auto
    have alive_park_res: "\<forall>s\<in>set ?parked'. alive_park fr I obs s"
    proof -
      have "alive_park fr I obs seq_val" using aivi beta_seq by (simp add: alive_park_def)
      thus ?thesis using alive_park_base set_parked'_eq by auto
    qed
    have ord_act: "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) (active sats)"
      by (rule active_output_ordered'[OF wf_act' sorted_tp nov wfobs alive_act_base])
    show ?thesis
      unfolding result_eq wf_Sats'_def Sats.sel
      using wf_act' sorted_tp c3 nov eok_act' c_run c8_inl c6' c9_act alive_act_base alive_park_res ord_act by blast
    qed
  next
    case (Inr lone)
    have cs_Inr: "compute_sat Temporal.Past i I obs pseq = (Inr lone, ov)" using cs Inr by simp
    have wf_lone': "wf_Sat Temporal.Past proj I obs ooov\<alpha> ?\<beta>' v lone"
      using compute_sat_Inr_wf_Sat_alive[where proj=proj and v=v and fr=fr, OF cs_Inr wfobs pseq_inv pseq_dst aivi] by simp
    have wf_lone'_pr: "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ?\<beta>' v lone"
      using wf_lone' by (rule wf_Sat_imp_wf_Sat')
    from compute_sat_Inr_shape[OF cs_Inr]
    have lone_shape: "lone = Sat i i (up (get_pseq Temporal.Past i pseq)) (low ov) (up ov)" by simp
    have lone_lt: "lowest_tp lone = i" and lone_ht: "highest_tp lone = i" by (simp_all add: lone_shape)
    have single': "highest_tp lone = lowest_tp lone" using lone_lt lone_ht by simp
    have ah_lone: "alive_tp fr I obs (highest_tp lone)" using aivi lone_ht by simp
    have eok_lone: "sat_endpoints_ok I obs lone"
    proof -
      let ?S = "up (get_pseq Temporal.Past i pseq)"
      from compute_sat_Inr_shape[OF cs_Inr]
      have ov_eq: "ov = qual_band I obs i (get_pseq Temporal.Past i pseq)" and lohi: "low ov \<le> up ov" by auto
      have gp: "get_pseq Temporal.Past i pseq = Range i ?S" by (simp add: get_pseq_def)
      have ne: "ov \<noteq> Empty" using cs_Inr by (auto simp: compute_sat_def Let_def split: if_splits)
      obtain lo hi where ov_R: "ov = Range lo hi" using ne by (cases ov) auto
      have qb: "qual_band I obs i (Ranges.Range i ?S) = Ranges.Range lo hi" using ov_eq gp ov_R by simp
      have lomem: "in_range lo (qual_band I obs i (Ranges.Range i ?S))"
        using qb qual_band_le[OF qb] by (simp add: in_range_def)
      have himem: "in_range hi (qual_band I obs i (Ranges.Range i ?S))"
        using qb qual_band_le[OF qb] by (simp add: in_range_def)
      have loi: "i \<le> lo" and hiS: "hi \<le> ?S"
        using qual_band_in_range[OF wfobs] lomem himem by (auto simp: in_range_def)
      show ?thesis unfolding sat_endpoints_ok_def lone_shape Sat.sel using qb ov_R loi hiS lohi by auto
    qed
    have live_lone: "\<forall>k\<in>{lowest_tp lone + 1 .. lowest_out lone}. (proj v, k) \<in> ooov\<alpha>"
    proof -
      have ho_seq: "lowest_out lone \<le> up (get_pseq Temporal.Past i pseq)"
        using wf_lone' lone_shape by (auto simp: wf_Sat_def wf_Sat_pre_def)
      show ?thesis using lone_lt ho_seq get_pseq_run_alpha_alive[where proj=proj and v=v, OF pseq_inv] by (auto simp: Suc_le_eq)
    qed
    have lone_out: "{lowest_out lone..highest_out lone}
          = {q. \<exists>j'. (v,q,j') \<in> SEQ proj ooov\<alpha> ?\<beta>' \<and> lowest_tp lone \<le> j' \<and> j' \<le> highest_tp lone \<and> tp_qualifies I obs j' q}"
      using wf_lone' by (simp add: wf_Sat_def)
    have lone_lohi: "lowest_out lone \<le> highest_out lone"
      using wf_lone' by (simp add: wf_Sat_def wf_Sat_pre_def)
    have cond_i: "\<exists>k. (v,k,i) \<in> SEQ proj ooov\<alpha> ?\<beta>' \<and> tp_qualifies I obs i k"
    proof -
      have "lowest_out lone \<in> {lowest_out lone..highest_out lone}" using lone_lohi by simp
      with lone_out obtain j' where
        H: "(v, lowest_out lone, j') \<in> SEQ proj ooov\<alpha> ?\<beta>' \<and> lowest_tp lone \<le> j' \<and> j' \<le> highest_tp lone \<and> tp_qualifies I obs j' (lowest_out lone)" by blast
      have "j' = i" using H lone_lt lone_ht by simp
      with H show ?thesis by auto
    qed
    have result_eq: "fst (insert_beta_in_sats sats Temporal.Past i I obs pseq)
                   = Sats (fst (insert_into_active_inner Temporal.Past (active sats) lone True)) (parked sats)"
      using cs_Inr by (simp add: insert_beta_in_sats_def insert_into_active_def Let_def split: prod.split)
    let ?conn = "map (\<lambda>sa. is_connected Temporal.Past lone sa \<or> is_connected Temporal.Past sa lone) (active sats)"
    show ?thesis
    proof (cases "list_all Not ?conn")
      case True
      have no_conn: "\<forall>s\<in>set (active sats). \<not> is_connected Temporal.Past lone s \<and> \<not> is_connected Temporal.Past s lone"
        using True by (auto simp: list_all_iff)
      have inner_eq: "fst (insert_into_active_inner Temporal.Past (active sats) lone True)
                    = sort_key highest_tp (active sats @ [lone])"
        using True by (simp add: insert_into_active_inner_def Let_def)
      have set_act'_eq: "set (sort_key highest_tp (active sats @ [lone])) = insert lone (set (active sats))" by simp
      have dr': "\<forall>s\<in>set (active sats). highest_tp lone < lowest_tp s \<or> highest_tp s < lowest_tp lone"
      proof
        fix s assume s_in: "s \<in> set (active sats)"
        have wfs': "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ?\<beta>' v s" using wf_act' s_in by blast
        have eoks: "sat_endpoints_ok I obs s" using eok_act' s_in by blast
        have ahs: "alive_tp fr I obs (highest_tp s)" using aht_base s_in by blast
        have nc: "\<not> is_connected Temporal.Past lone s \<and> \<not> is_connected Temporal.Past s lone" using no_conn s_in by blast
        show "highest_tp lone < lowest_tp s \<or> highest_tp s < lowest_tp lone"
        proof (rule ccontr)
          assume "\<not> (highest_tp lone < lowest_tp s \<or> highest_tp s < lowest_tp lone)"
          hence reg: "\<not> (highest_tp lone < lowest_tp s \<or> highest_tp s < lowest_tp lone)" by simp
          from wf_Sat_region_overlap_imp_connected'[OF wf_lone'_pr wfs' eok_lone eoks reg wfobs ah_lone ahs]
          have "is_connected Temporal.Past lone s \<or> is_connected Temporal.Past s lone" .
          with nc show False by blast
        qed
      qed
      from wf_Sats_insert_into_active_no_overlap_struct'[OF wf_act' sorted_tp nov wf_lone'_pr no_conn dr']
      have c1: "\<forall>s\<in>set (sort_key highest_tp (active sats @ [lone])). wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ?\<beta>' v s"
        and c2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) (sort_key highest_tp (active sats @ [lone]))"
        and c4: "\<not> overlap (sort_key highest_tp (active sats @ [lone])) Temporal.Past" by auto
      have c6': "\<forall>i' j. (v,i',j) \<in> SEQ proj ooov\<alpha> ?\<beta>' \<longrightarrow> alive_tp fr I obs j \<longrightarrow>
                  (if \<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ?\<beta>' \<and> tp_qualifies I obs j k
                   then \<exists>s\<in>set (sort_key highest_tp (active sats @ [lone])). j \<in> {lowest_tp s..highest_tp s}
                   else \<exists>s\<in>set (parked sats). beta_tp s = j)"
      proof (intro allI impI)
        fix i' j assume seqj: "(v,i',j) \<in> SEQ proj ooov\<alpha> ?\<beta>'" and aj: "alive_tp fr I obs j"
        show "(if \<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ?\<beta>' \<and> tp_qualifies I obs j k
               then \<exists>s\<in>set (sort_key highest_tp (active sats @ [lone])). j \<in> {lowest_tp s..highest_tp s}
               else \<exists>s\<in>set (parked sats). beta_tp s = j)"
        proof (cases "j = i")
          case True
          have condj: "\<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ?\<beta>' \<and> tp_qualifies I obs j k" using cond_i True by simp
          have "lone \<in> set (sort_key highest_tp (active sats @ [lone])) \<and> j \<in> {lowest_tp lone..highest_tp lone}"
            using set_act'_eq lone_lt lone_ht True by simp
          hence "\<exists>s\<in>set (sort_key highest_tp (active sats @ [lone])). j \<in> {lowest_tp s..highest_tp s}" by blast
          thus ?thesis using condj by simp
        next
          case False
          have eq_tuple: "(v,i',j) \<in> SEQ proj ooov\<alpha> ooov\<beta>" using seqj seq_eq_off[OF False] by simp
          have cond_eq: "(\<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ?\<beta>' \<and> tp_qualifies I obs j k)
                       = (\<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j k)"
            using seq_eq_off[OF False] by blast
          from c6_base' eq_tuple aj
          have base: "(if \<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j k
                       then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
                       else \<exists>s\<in>set (parked sats). beta_tp s = j)" by blast
          show ?thesis
          proof (cases "\<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j k")
            case True
            with base have "\<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}" by simp
            hence "\<exists>s\<in>set (sort_key highest_tp (active sats @ [lone])). j \<in> {lowest_tp s..highest_tp s}"
              using set_act'_eq by auto
            thus ?thesis using True cond_eq by simp
          next
            case False
            with base have wpark: "\<exists>s\<in>set (parked sats). beta_tp s = j" by simp
            have ncond': "\<not> (\<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ?\<beta>' \<and> tp_qualifies I obs j k)"
              using False cond_eq by simp
            from wpark show ?thesis by (simp add: if_not_P[OF ncond'])
          qed
        qed
      qed
      have c_eok: "\<forall>s\<in>set (sort_key highest_tp (active sats @ [lone])). sat_endpoints_ok I obs s"
        using eok_act' eok_lone set_act'_eq by auto
      have c9no: "\<forall>s\<in>set (sort_key highest_tp (active sats @ [lone])). \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>"
        using c9_act live_lone set_act'_eq by auto
      have alive_act_res: "\<forall>s\<in>set (sort_key highest_tp (active sats @ [lone])). alive_act fr I obs s"
      proof -
        have "alive_act fr I obs lone" using ah_lone by (simp add: alive_act_def)
        thus ?thesis using alive_act_base set_act'_eq by auto
      qed
      have ord_act: "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) (sort_key highest_tp (active sats @ [lone]))"
        by (rule active_output_ordered'[OF c1 c2 c4 wfobs alive_act_res])
      show ?thesis
        unfolding result_eq inner_eq wf_Sats'_def Sats.sel
        using c1 c2 sorted_p c4 c_eok run_park' park_beta\<beta>' c6' c9no alive_act_res alive_park_base ord_act by blast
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
        fix m assume "m \<in> set ?mid"
        then obtain b where "(b,m) \<in> set (takeWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats))))" by auto
        hence "(b,m) \<in> set (zip ?conn (active sats))" by (meson set_dropWhileD set_takeWhileD)
        thus "m \<in> set (active sats)" by (rule set_zip_rightD)
      qed
      have wf_mid': "\<forall>x\<in>set ?mid. wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ?\<beta>' v x" using wf_act' mid_sub by blast
      have conn_mid: "\<forall>x\<in>set ?mid. is_connected Temporal.Past lone x \<or> is_connected Temporal.Past x lone"
      proof
        fix m assume "m \<in> set ?mid"
        then obtain b where bm: "(b,m) \<in> set (takeWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats))))" by auto
        from set_takeWhileD[OF bm] have bt: "b" and ind: "(b,m) \<in> set (dropWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats)))" by auto
        from ind set_dropWhile_subset have "(b,m) \<in> set (zip ?conn (active sats))" by fast
        then have "b = (is_connected Temporal.Past lone m \<or> is_connected Temporal.Past m lone)" by (rule in_zip_map_self)
        with bt show "is_connected Temporal.Past lone m \<or> is_connected Temporal.Past m lone" by simp
      qed
      have cover': "\<forall>j q. fold min (map lowest_tp ?mid) (lowest_tp lone) \<le> j
                          \<and> j \<le> fold max (map highest_tp ?mid) (highest_tp lone)
                          \<and> (v,q,j) \<in> SEQ proj ooov\<alpha> ?\<beta>' \<and> tp_qualifies I obs j q \<and> alive_tp fr I obs j
                        \<longrightarrow> (\<exists>e\<in>insert lone (set ?mid). lowest_tp e \<le> j \<and> j \<le> highest_tp e)"
      proof (intro allI impI, elim conjE)
        fix j q
        assume jL: "fold min (map lowest_tp ?mid) (lowest_tp lone) \<le> j"
           and jH: "j \<le> fold max (map highest_tp ?mid) (highest_tp lone)"
           and seqj: "(v,q,j) \<in> SEQ proj ooov\<alpha> ?\<beta>'"
           and irq: "tp_qualifies I obs j q"
           and aj: "alive_tp fr I obs j"
        show "\<exists>e\<in>insert lone (set ?mid). lowest_tp e \<le> j \<and> j \<le> highest_tp e"
        proof (cases "j = i")
          case True
          have "lowest_tp lone \<le> j \<and> j \<le> highest_tp lone" using lone_lt lone_ht True by simp
          thus ?thesis by blast
        next
          case False
          have seq\<beta>: "(v,q,j) \<in> SEQ proj ooov\<alpha> ooov\<beta>" using seqj seq_eq_off[OF False] by simp
          have cond: "\<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j k" using seq\<beta> irq by blast
          have "\<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}"
          proof -
            from c6_base' seq\<beta> aj
            have "if \<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j k
                  then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
                  else \<exists>s\<in>set (parked sats). beta_tp s = j" by blast
            thus ?thesis using cond by simp
          qed
          then obtain s where sin: "s\<in>set (active sats)" and sj1: "lowest_tp s \<le> j" and sj2: "j \<le> highest_tp s" by auto
          have sep: "(\<forall>x\<in>set (map snd (takeWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats)))).
                        highest_tp x < lowest_tp (fst (chain_merge Temporal.Past lone ?mid [])))
                   \<and> (\<forall>y\<in>set (map snd (dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats))))).
                        highest_tp (fst (chain_merge Temporal.Past lone ?mid [])) < lowest_tp y)"
            by (rule merge_block_region_sep'[OF wf_act' sorted_tp nov wf_lone'_pr wfobs conn_ex eok_lone eok_act' aht_base ah_lone])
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
        qed
      qed
      have ahts: "\<forall>e\<in>insert lone (set ?mid). alive_tp fr I obs (highest_tp e)"
        using ah_lone aht_base mid_sub by auto
      have cc_wf: "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ?\<beta>' v (fst (chain_merge Temporal.Past lone ?mid []))"
        by (rule chain_merge_wf_cov'[OF wf_lone'_pr wf_mid' conn_mid cover' ahts wfobs])
      from wf_Sats_insert_into_active_merge_struct'[OF wf_act' sorted_tp nov cc_wf wf_lone'_pr wfobs conn_ex eok_lone eok_act' aht_base ah_lone]
      have c1: "\<forall>s\<in>set (fst (merge_sat_into_active Temporal.Past lone ?conn (active sats))). wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ?\<beta>' v s"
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
      have alive_cc_ht: "alive_tp fr I obs (highest_tp ?cc)"
      proof -
        have hle: "i \<le> highest_tp ?cc" using cc_ht lone_ht fold_max_ge_base[of "highest_tp lone" "map highest_tp ?mid"] by simp
        show ?thesis using alive_tp_mono[OF wfobs hle aivi] .
      qed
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
          ultimately have "j \<in> {lowest_tp ?cc..highest_tp ?cc}" using \<open>j = i\<close> by simp
          thus ?thesis using cc_in by blast
        qed
      qed
      have c6': "\<forall>i' j. (v,i',j) \<in> SEQ proj ooov\<alpha> ?\<beta>' \<longrightarrow> alive_tp fr I obs j \<longrightarrow>
                  (if \<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ?\<beta>' \<and> tp_qualifies I obs j k
                   then \<exists>s\<in>set ?res. j \<in> {lowest_tp s..highest_tp s}
                   else \<exists>s\<in>set (parked sats). beta_tp s = j)"
      proof (intro allI impI)
        fix i' j assume seqj: "(v,i',j) \<in> SEQ proj ooov\<alpha> ?\<beta>'" and aj: "alive_tp fr I obs j"
        show "(if \<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ?\<beta>' \<and> tp_qualifies I obs j k
               then \<exists>s\<in>set ?res. j \<in> {lowest_tp s..highest_tp s}
               else \<exists>s\<in>set (parked sats). beta_tp s = j)"
        proof (cases "j = i")
          case True
          have condj: "\<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ?\<beta>' \<and> tp_qualifies I obs j k" using cond_i True by simp
          have "\<exists>s\<in>set ?res. j \<in> {lowest_tp s..highest_tp s}" using reg_lift True by blast
          thus ?thesis using condj by simp
        next
          case False
          have eq_tuple: "(v,i',j) \<in> SEQ proj ooov\<alpha> ooov\<beta>" using seqj seq_eq_off[OF False] by simp
          have cond_eq: "(\<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ?\<beta>' \<and> tp_qualifies I obs j k)
                       = (\<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j k)"
            using seq_eq_off[OF False] by blast
          from c6_base' eq_tuple aj
          have base: "(if \<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j k
                       then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
                       else \<exists>s\<in>set (parked sats). beta_tp s = j)" by blast
          show ?thesis
          proof (cases "\<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j k")
            case True
            with base have "\<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}" by simp
            hence "\<exists>s\<in>set ?res. j \<in> {lowest_tp s..highest_tp s}" using reg_lift by auto
            thus ?thesis using True cond_eq by simp
          next
            case False
            with base have wpark: "\<exists>s\<in>set (parked sats). beta_tp s = j" by simp
            have ncond': "\<not> (\<exists>k. (v,k,j) \<in> SEQ proj ooov\<alpha> ?\<beta>' \<and> tp_qualifies I obs j k)"
              using False cond_eq by simp
            from wpark show ?thesis by (simp add: if_not_P[OF ncond'])
          qed
        qed
      qed
      have eok_mid: "\<forall>e\<in>insert lone (set ?mid). sat_endpoints_ok I obs e"
        using eok_lone eok_act' mid_sub by auto
      have eok_cc: "sat_endpoints_ok I obs ?cc"
        by (rule chain_merge_endpoints'[OF wfobs cc_wf eok_mid alive_cc_ht])
      have c_eok: "\<forall>s\<in>set ?res. sat_endpoints_ok I obs s"
        unfolding meq using eok_act' eok_cc
        by (auto dest!: set_zip_rightD set_takeWhileD set_dropWhile_subset[THEN subsetD])
      have c9mrg: "\<forall>s\<in>set (fst (merge_sat_into_active Temporal.Past lone ?conn (active sats))). \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>"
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
        have live_mid: "\<forall>s\<in>set ?mid. \<forall>k\<in>{lowest_tp s + 1 .. lowest_out s}. (proj v, k) \<in> ooov\<alpha>" using c9_act mid_sub by blast
        have live_cc: "\<forall>k\<in>{lowest_tp (fst (chain_merge Temporal.Past lone ?mid [])) + 1 .. lowest_out (fst (chain_merge Temporal.Past lone ?mid []))}. (proj v, k) \<in> ooov\<alpha>"
          by (rule chain_merge_run_covered[where proj=proj and v=v, OF live_lone live_mid])
        show ?thesis unfolding meq_h using c9_act live_cc pre_sub post_sub by auto
      qed
      have alive_act_res: "\<forall>s\<in>set ?res. alive_act fr I obs s"
      proof -
        have alive_cc: "alive_act fr I obs ?cc" using alive_cc_ht by (simp add: alive_act_def)
        let ?preM = "map snd (takeWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats)))"
        let ?postM = "map snd (dropWhile (\<lambda>(b,s). b) (dropWhile (\<lambda>(b,s). \<not>b) (zip ?conn (active sats))))"
        have sp: "?preM @ ?mid @ ?postM = active sats" using active_split3[of ?conn "active sats"] by simp
        have pre_sub: "set ?preM \<subseteq> set (active sats)" using sp
          by (metis map_snd_takeWhile_zip_neg_id set_takeWhileD subsetI)
        have post_sub: "set ?postM \<subseteq> set (active sats)" using sp
          by (metis (no_types, lifting) Un_iff set_append subsetI)
        show ?thesis unfolding meq using alive_act_base alive_cc pre_sub post_sub by auto
      qed
      have ord_act: "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) ?res"
        by (rule active_output_ordered'[OF c1 c2 c4 wfobs alive_act_res])
      show ?thesis
        unfolding result_eq inner_eq wf_Sats'_def Sats.sel
        using c1 c2 sorted_p c4 c_eok run_park' park_beta\<beta>' c6' c9mrg alive_act_res alive_park_base ord_act by blast
    qed
  qed
qed

lemma wf_sincei'_insert_alpha:
  \<comment> \<open>relativised wf_sincei_insert_alpha: insert_alpha preserves wf_sincei' at the SAME frontier fr (needs fr \<le> i
     so the freshly-inserted \<alpha>-position i is alive).  Uses wf_Sats'_update_alpha_sats (alive inv'); the G1
     dom-inner conjunct makes inner_map \<beta>_key = Some for \<beta>_key \<in> back_index_all_\<beta> v, so the base sats come from
     PKin's Some-branch (NOT Sats [] []), and the inner-None branch is just True (no wf_back_index machinery).\<close>
  assumes wf: "wf_sincei' fr wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs obs attrs back_index sats_seqs"
      and fri: "fr \<le> i"
  shows "wf_sincei' fr wm_\<alpha> wm_\<beta> (insert (v, i) ooov\<alpha>) ooov\<beta> \<alpha> \<beta> f proj I obs obs attrs (back_index_add_\<alpha> v back_index)
           (fst (insert_alpha Temporal.Past v i obs I (back_index_add_\<alpha> v back_index) sats_seqs))"
proof -
  let ?\<alpha>' = "insert (v, i) ooov\<alpha>"
  let ?bi' = "back_index_add_\<alpha> v back_index"
  let ?ss' = "fst (insert_alpha Temporal.Past v i obs I ?bi' sats_seqs)"
  from wf[unfolded wf_sincei'_def] have S1: "f 1 = wm_\<alpha>" and S2: "f 2 = wm_\<beta>"
    and S3: "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)" and Sobs: "wf_obs_seq obs"
    and S5: "attrs 1 = fv_tra \<alpha>" and S6: "attrs 2 = fv_tra \<beta>" and S7: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>"
    and S8: "length (attrs 1) \<le> length (attrs 2)" and S9: "distinct (attrs 1) \<and> distinct (attrs 2)"
    and BI1: "\<forall>(a, bs)\<in>set back_index. \<forall>b\<in>set bs. a = proj b"
    and DBA: "distinct (back_index_all_\<alpha> back_index)" by auto+
  have aivi: "alive_tp fr I obs i" using fri by (simp add: alive_tp_def)
  from wf[unfolded wf_sincei'_def] have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats' fr Temporal.Past proj I obs obs ooov\<alpha> ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> alive_tp fr I obs i})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> alive_tp fr I obs i} = {}" by auto
  have BI1': "\<forall>(a, bs)\<in>set ?bi'. \<forall>b\<in>set bs. a = proj b" by (rule back_index_add_\<alpha>_proj[OF BI1])
  have DBA': "distinct (back_index_all_\<alpha> ?bi')" by (rule back_index_add_\<alpha>_distinct_all_\<alpha>[OF DBA])
  have vbi': "v \<in> fst ` set ?bi'" by (simp add: back_index_add_\<alpha>_dom)
  have PK': "\<forall>\<alpha>_key \<beta>_key. case ?ss' \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats' fr Temporal.Past proj I obs obs ?\<alpha>' ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set ?bi'
        \<and> set (back_index_all_\<beta> \<alpha>_key ?bi') = dom inner \<and> (set pseq = {k. (\<alpha>_key, k) \<in> ?\<alpha>' \<and> alive_tp fr I obs k})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set ?bi' \<and> {k. (\<alpha>_key, k) \<in> ?\<alpha>' \<and> alive_tp fr I obs k} = {}"
  proof (intro allI)
    fix \<alpha>_key \<beta>_key
    show "case ?ss' \<alpha>_key of
        Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
          Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats' fr Temporal.Past proj I obs obs ?\<alpha>' ooov\<beta> \<beta>_key sats
        | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set ?bi'
          \<and> set (back_index_all_\<beta> \<alpha>_key ?bi') = dom inner \<and> (set pseq = {k. (\<alpha>_key, k) \<in> ?\<alpha>' \<and> alive_tp fr I obs k})
      | None \<Rightarrow> \<alpha>_key \<notin> fst ` set ?bi' \<and> {k. (\<alpha>_key, k) \<in> ?\<alpha>' \<and> alive_tp fr I obs k} = {}"
    proof (cases "\<alpha>_key = v")
      case False
      have ss'_eq: "?ss' \<alpha>_key = sats_seqs \<alpha>_key"
        using False by (auto simp: insert_alpha_def Let_def case_prod_beta split: option.splits)
      have bieq: "(\<alpha>_key \<in> fst ` set ?bi') = (\<alpha>_key \<in> fst ` set back_index)"
        using False by (simp add: back_index_add_\<alpha>_dom)
      have \<alpha>eq: "{k. (\<alpha>_key, k) \<in> ?\<alpha>' \<and> alive_tp fr I obs k} = {k. (\<alpha>_key, k) \<in> ooov\<alpha> \<and> alive_tp fr I obs k}"
        using False by auto
      show ?thesis
      proof (cases "sats_seqs \<alpha>_key")
        case None
        have pkn: "\<alpha>_key \<notin> fst ` set back_index \<and> {k. (\<alpha>_key, k) \<in> ooov\<alpha> \<and> alive_tp fr I obs k} = {}"
          using PKin[rule_format, of \<alpha>_key \<beta>_key] None by simp
        thus ?thesis using ss'_eq None bieq \<alpha>eq by simp
      next
        case (Some a)
        obtain inner pseq where sq: "sats_seqs \<alpha>_key = Some (inner, pseq)" using Some by (cases a) auto
        have key: "distinct pseq \<and> (case inner \<beta>_key of
            Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats' fr Temporal.Past proj I obs obs ooov\<alpha> ooov\<beta> \<beta>_key sats
          | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
            \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> alive_tp fr I obs i})"
          using PKin[rule_format, of \<alpha>_key \<beta>_key] sq by simp
        have ic': "case inner \<beta>_key of
            Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats' fr Temporal.Past proj I obs obs ?\<alpha>' ooov\<beta> \<beta>_key sats
          | None \<Rightarrow> True"
        proof (cases "inner \<beta>_key")
          case None thus ?thesis by simp
        next
          case (Some sats)
          have base: "\<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats' fr Temporal.Past proj I obs obs ooov\<alpha> ooov\<beta> \<beta>_key sats"
            using key Some by (auto split: option.splits)
          have "wf_Sats' fr Temporal.Past proj I obs obs ?\<alpha>' ooov\<beta> \<beta>_key sats = wf_Sats' fr Temporal.Past proj I obs obs ooov\<alpha> ooov\<beta> \<beta>_key sats"
            using base False by (intro wf_Sats'_cong) auto
          thus ?thesis using base Some by simp
        qed
        show ?thesis using ss'_eq sq key ic' bieq \<alpha>eq by (simp split: option.splits)
      qed
    next
      case True
      show ?thesis
      proof (cases "sats_seqs v")
        case None
        have ss'v: "?ss' v = Some (Map.empty, [i])" using None by (simp add: insert_alpha_def Let_def)
        have vnbi: "v \<notin> fst ` set back_index" and empty\<alpha>: "{k. (v, k) \<in> ooov\<alpha> \<and> alive_tp fr I obs k} = {}"
          using PKin[rule_format, of v \<beta>_key] None by auto
        have setpseq: "set [i] = {k. (v, k) \<in> ?\<alpha>' \<and> alive_tp fr I obs k}"
          using empty\<alpha> aivi by auto
        have all\<beta>: "back_index_all_\<beta> v back_index = []"
        proof -
          have "find (\<lambda>(val, _). val = v) back_index = None"
            using vnbi by (auto simp: find_None_iff case_prod_beta image_iff)
          thus ?thesis by (simp add: back_index_all_\<beta>_def)
        qed
        have g1: "set (back_index_all_\<beta> v ?bi') = {}" using all\<beta> by simp
        show ?thesis using True ss'v setpseq vbi' g1 by simp
      next
        case (Some a)
        obtain inner_map pseq where sq: "sats_seqs v = Some (inner_map, pseq)" using Some by (cases a) auto
        define g where "g = (\<lambda>\<beta>. fst (update_alpha_sats Temporal.Past (case inner_map \<beta> of None \<Rightarrow> Sats [] [] | Some x \<Rightarrow> x) (List.insert i pseq) obs I))"
        have ss'v: "?ss' v = Some (map_of (map (\<lambda>\<beta>. (\<beta>, g \<beta>)) (back_index_all_\<beta> v back_index)), List.insert i pseq)"
          using sq by (simp add: insert_alpha_def Let_def case_prod_beta g_def comp_def)
        have vkey: "distinct pseq \<and> (case inner_map \<beta>_key of
            Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> v = proj \<beta>_key \<and> wf_Sats' fr Temporal.Past proj I obs obs ooov\<alpha> ooov\<beta> \<beta>_key sats
          | None \<Rightarrow> True) \<and> v \<in> fst ` set back_index
            \<and> set (back_index_all_\<beta> v back_index) = dom inner_map \<and> (set pseq = {i. (v, i) \<in> ooov\<alpha> \<and> alive_tp fr I obs i})"
          using PKin[rule_format, of v \<beta>_key] sq by simp
        have dompk: "set (back_index_all_\<beta> v back_index) = dom inner_map" using vkey by simp
        have dpseq: "distinct (List.insert i pseq)" using vkey by simp
        have setpseq: "set (List.insert i pseq) = {k. (v, k) \<in> ?\<alpha>' \<and> alive_tp fr I obs k}"
          using vkey aivi by auto
        have inner_mem: "map_of (map (\<lambda>\<beta>. (\<beta>, g \<beta>)) (back_index_all_\<beta> v back_index)) \<beta>_key
              = (if \<beta>_key \<in> set (back_index_all_\<beta> v back_index) then Some (g \<beta>_key) else None)"
          by (rule map_of_map_self)
        have domnew: "dom (map_of (map (\<lambda>\<beta>. (\<beta>, g \<beta>)) (back_index_all_\<beta> v back_index))) = set (back_index_all_\<beta> v back_index)"
          by (simp add: dom_map_of_conv_image_fst image_image)
        have g1: "set (back_index_all_\<beta> v ?bi') = dom (map_of (map (\<lambda>\<beta>. (\<beta>, g \<beta>)) (back_index_all_\<beta> v back_index)))"
          using domnew by simp
        have innerc: "case map_of (map (\<lambda>\<beta>. (\<beta>, g \<beta>)) (back_index_all_\<beta> v back_index)) \<beta>_key of
            Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> v = proj \<beta>_key \<and> wf_Sats' fr Temporal.Past proj I obs obs ?\<alpha>' ooov\<beta> \<beta>_key sats
          | None \<Rightarrow> True"
        proof (cases "\<beta>_key \<in> set (back_index_all_\<beta> v back_index)")
          case True
          hence "\<beta>_key \<in> dom inner_map" using dompk by simp
          then obtain sats where ims: "inner_map \<beta>_key = Some sats" by auto
          have base: "\<beta>_key \<in> fst ` ooov\<beta> \<and> v = proj \<beta>_key \<and> wf_Sats' fr Temporal.Past proj I obs obs ooov\<alpha> ooov\<beta> \<beta>_key sats"
            using vkey ims by (auto split: option.splits)
          have p\<beta>: "v = proj \<beta>_key" using base by simp
          have wfs: "wf_Sats' fr Temporal.Past proj I obs obs ooov\<alpha> ooov\<beta> \<beta>_key sats" using base by simp
          have invv: "set (List.insert i pseq) = {k. (proj \<beta>_key, k) \<in> ?\<alpha>' \<and> alive_tp fr I obs k}"
            using setpseq p\<beta> by simp
          have gval: "g \<beta>_key = fst (update_alpha_sats Temporal.Past sats (List.insert i pseq) obs I)"
            using ims by (simp add: g_def)
          have "wf_Sats' fr Temporal.Past proj I obs obs ?\<alpha>' ooov\<beta> \<beta>_key (g \<beta>_key)"
            unfolding gval by (rule wf_Sats'_update_alpha_sats[OF Sobs wfs invv dpseq subset_insertI])
          thus ?thesis using True inner_mem base by simp
        next
          case False
          thus ?thesis using inner_mem by simp
        qed
        show ?thesis using True ss'v dpseq setpseq innerc vbi' g1 by auto
      qed
    qed
  qed
  have OLDdt: "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> alive_tp fr I obs j \<longrightarrow>
       (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats)"
    using wf[unfolded wf_sincei'_def] by blast
  have NEW': "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> alive_tp fr I obs j \<longrightarrow>
       (\<exists>inner pseq sats. ?ss' (proj b) = Some (inner, pseq) \<and> inner b = Some sats)"
  proof (intro allI impI, elim conjE)
    fix b j assume bj: "(b, j) \<in> ooov\<beta>" and aj: "alive_tp fr I obs j"
    from OLDdt bj aj obtain inner_b pseq_b sats_b where
      sqb: "sats_seqs (proj b) = Some (inner_b, pseq_b)" and innb: "inner_b b = Some sats_b" by blast
    show "\<exists>inner pseq sats. ?ss' (proj b) = Some (inner, pseq) \<and> inner b = Some sats"
    proof (cases "proj b = v")
      case False
      have "?ss' (proj b) = sats_seqs (proj b)"
        using False by (auto simp: insert_alpha_def Let_def case_prod_beta split: option.splits)
      thus ?thesis using sqb innb by auto
    next
      case True
      have sqv: "sats_seqs v = Some (inner_b, pseq_b)" using sqb True by simp
      define g where "g = (\<lambda>\<beta>. fst (update_alpha_sats Temporal.Past (case inner_b \<beta> of None \<Rightarrow> Sats [] [] | Some x \<Rightarrow> x) (List.insert i pseq_b) obs I))"
      have ss'v: "?ss' v = Some (map_of (map (\<lambda>\<beta>. (\<beta>, g \<beta>)) (back_index_all_\<beta> v back_index)), List.insert i pseq_b)"
        using sqv by (simp add: insert_alpha_def Let_def case_prod_beta g_def comp_def)
      have dompk: "set (back_index_all_\<beta> v back_index) = dom inner_b"
        using PKin[rule_format, of v b] sqv by simp
      have "b \<in> dom inner_b" using innb by auto
      hence bin: "b \<in> set (back_index_all_\<beta> v back_index)" using dompk by simp
      have "map_of (map (\<lambda>\<beta>. (\<beta>, g \<beta>)) (back_index_all_\<beta> v back_index)) b = Some (g b)"
        using bin by (simp add: map_of_map_self)
      thus ?thesis using ss'v True by auto
    qed
  qed
  show ?thesis
    by (rule wf_sincei'I[OF S1 S2 S3 Sobs S5 S6 S7 S8 S9 BI1' DBA' PK' NEW'])
qed

lemma wf_sincei'_insert_beta:
  \<comment> \<open>relativised wf_sincei_insert_beta: insert_beta (v,i) preserves wf_sincei' at the SAME frontier fr (needs fr \<le> i).
     Uses the \<beta>-heart wf_Sats'_insert_beta_in_sats for the affected key proj v / \<beta>-key v (base = the existing buffer,
     or wf_Sats'_empty_no_alive_beta when fresh — sound because the global alive-domain-tie gives NO alive \<beta> at a
     None / non-buffered key), wf_Sats'_cong for \<beta>-keys \<noteq> v, and the back_index_add_\<beta> / back_index_all_\<beta> helpers.\<close>
  assumes wf: "wf_sincei' fr wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs obs attrs back_index sats_seqs"
      and fri: "fr \<le> i"
  shows "wf_sincei' fr wm_\<alpha> wm_\<beta> ooov\<alpha> (insert (v, i) ooov\<beta>) \<alpha> \<beta> f proj I obs obs attrs (back_index_add_\<beta> (proj v) v back_index)
           (fst (insert_beta Temporal.Past (proj v) v i I obs sats_seqs))"
proof -
  let ?\<beta>' = "insert (v, i) ooov\<beta>"
  let ?bi' = "back_index_add_\<beta> (proj v) v back_index"
  let ?ss' = "fst (insert_beta Temporal.Past (proj v) v i I obs sats_seqs)"
  from wf[unfolded wf_sincei'_def] have S1: "f 1 = wm_\<alpha>" and S2: "f 2 = wm_\<beta>"
    and S3: "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)" and Sobs: "wf_obs_seq obs"
    and S5: "attrs 1 = fv_tra \<alpha>" and S6: "attrs 2 = fv_tra \<beta>" and S7: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>"
    and S8: "length (attrs 1) \<le> length (attrs 2)" and S9: "distinct (attrs 1) \<and> distinct (attrs 2)"
    and BI1: "\<forall>(a, bs)\<in>set back_index. \<forall>b\<in>set bs. a = proj b"
    and DBA: "distinct (back_index_all_\<alpha> back_index)" by auto+
  have aivi: "alive_tp fr I obs i" using fri by (simp add: alive_tp_def)
  from wf[unfolded wf_sincei'_def] have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats' fr Temporal.Past proj I obs obs ooov\<alpha> ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> alive_tp fr I obs i})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> alive_tp fr I obs i} = {}" by auto
  have GLB: "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> alive_tp fr I obs j \<longrightarrow>
       (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats)"
    using wf[unfolded wf_sincei'_def] by blast
  have BI1': "\<forall>(a, bs)\<in>set ?bi'. \<forall>b\<in>set bs. a = proj b" by (rule back_index_add_\<beta>_proj[OF BI1 refl])
  have DBA': "distinct (back_index_all_\<alpha> ?bi')" by (rule back_index_add_\<beta>_distinct_all_\<alpha>[OF DBA])
  have vbi': "proj v \<in> fst ` set ?bi'" by (simp add: fst_set_back_index_add_\<beta>)
  have PK': "\<forall>\<alpha>_key \<beta>_key. case ?ss' \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ?\<beta>' \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats' fr Temporal.Past proj I obs obs ooov\<alpha> ?\<beta>' \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set ?bi'
        \<and> set (back_index_all_\<beta> \<alpha>_key ?bi') = dom inner \<and> (set pseq = {k. (\<alpha>_key, k) \<in> ooov\<alpha> \<and> alive_tp fr I obs k})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set ?bi' \<and> {k. (\<alpha>_key, k) \<in> ooov\<alpha> \<and> alive_tp fr I obs k} = {}"
  proof (intro allI)
    fix \<alpha>_key \<beta>_key
    show "case ?ss' \<alpha>_key of
        Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
          Some sats \<Rightarrow> \<beta>_key \<in> fst ` ?\<beta>' \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats' fr Temporal.Past proj I obs obs ooov\<alpha> ?\<beta>' \<beta>_key sats
        | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set ?bi'
          \<and> set (back_index_all_\<beta> \<alpha>_key ?bi') = dom inner \<and> (set pseq = {k. (\<alpha>_key, k) \<in> ooov\<alpha> \<and> alive_tp fr I obs k})
      | None \<Rightarrow> \<alpha>_key \<notin> fst ` set ?bi' \<and> {k. (\<alpha>_key, k) \<in> ooov\<alpha> \<and> alive_tp fr I obs k} = {}"
    proof (cases "\<alpha>_key = proj v")
      case False
      have ss'_eq: "?ss' \<alpha>_key = sats_seqs \<alpha>_key"
        using False by (auto simp: insert_beta_def Let_def case_prod_beta split: option.splits)
      have bieq: "(\<alpha>_key \<in> fst ` set ?bi') = (\<alpha>_key \<in> fst ` set back_index)"
        using False by (simp add: fst_set_back_index_add_\<beta>)
      have g1eq: "back_index_all_\<beta> \<alpha>_key ?bi' = back_index_all_\<beta> \<alpha>_key back_index"
        using False by (rule back_index_all_\<beta>_add_\<beta>_other)
      show ?thesis
      proof (cases "sats_seqs \<alpha>_key")
        case None
        have pkn: "\<alpha>_key \<notin> fst ` set back_index \<and> {k. (\<alpha>_key, k) \<in> ooov\<alpha> \<and> alive_tp fr I obs k} = {}"
          using PKin[rule_format, of \<alpha>_key \<beta>_key] None by simp
        thus ?thesis using ss'_eq None bieq by simp
      next
        case (Some a)
        obtain inner pseq where sq: "sats_seqs \<alpha>_key = Some (inner, pseq)" using Some by (cases a) auto
        have key: "distinct pseq \<and> (case inner \<beta>_key of
            Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats' fr Temporal.Past proj I obs obs ooov\<alpha> ooov\<beta> \<beta>_key sats
          | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
            \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> alive_tp fr I obs i})"
          using PKin[rule_format, of \<alpha>_key \<beta>_key] sq by simp
        have ic': "case inner \<beta>_key of
            Some sats \<Rightarrow> \<beta>_key \<in> fst ` ?\<beta>' \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats' fr Temporal.Past proj I obs obs ooov\<alpha> ?\<beta>' \<beta>_key sats
          | None \<Rightarrow> True"
        proof (cases "inner \<beta>_key")
          case None thus ?thesis by simp
        next
          case (Some sats)
          have base: "\<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats' fr Temporal.Past proj I obs obs ooov\<alpha> ooov\<beta> \<beta>_key sats"
            using key Some by (auto split: option.splits)
          have bne: "\<beta>_key \<noteq> v" using base False by auto
          have "wf_Sats' fr Temporal.Past proj I obs obs ooov\<alpha> ?\<beta>' \<beta>_key sats = wf_Sats' fr Temporal.Past proj I obs obs ooov\<alpha> ooov\<beta> \<beta>_key sats"
            using bne by (intro wf_Sats'_cong) auto
          thus ?thesis using base Some by simp
        qed
        show ?thesis using ss'_eq sq key ic' bieq g1eq by (simp split: option.splits)
      qed
    next
      case True
      note \<alpha>v = True
      show ?thesis
      proof (cases "sats_seqs (proj v)")
        case None
        have nob: "\<forall>j. (v, j) \<in> ooov\<beta> \<longrightarrow> \<not> alive_tp fr I obs j"
        proof (intro allI impI)
          fix j assume "(v, j) \<in> ooov\<beta>"
          show "\<not> alive_tp fr I obs j"
          proof
            assume "alive_tp fr I obs j"
            with GLB \<open>(v, j) \<in> ooov\<beta>\<close> obtain inn ps st where "sats_seqs (proj v) = Some (inn, ps)" by blast
            thus False using None by simp
          qed
        qed
        have wfbase: "wf_Sats' fr Temporal.Past proj I obs obs ooov\<alpha> ooov\<beta> v (Sats [] [])"
          by (rule wf_Sats'_empty_no_alive_beta[OF nob])
        have empty\<alpha>: "{k. (proj v, k) \<in> ooov\<alpha> \<and> alive_tp fr I obs k} = {}"
          using PKin[rule_format, of "proj v" v] None by auto
        have pinv: "set [] = {j. (proj v, j) \<in> ooov\<alpha> \<and> alive_tp fr I obs j}" using empty\<alpha> by simp
        let ?sats' = "fst (insert_beta_in_sats (Sats [] []) Temporal.Past i I obs [])"
        have heart: "wf_Sats' fr Temporal.Past proj I obs obs ooov\<alpha> ?\<beta>' v ?sats'"
          by (rule wf_Sats'_insert_beta_in_sats[OF wfbase pinv _ Sobs aivi]) simp
        have ss'v: "?ss' (proj v) = Some ((Map.empty)(v \<mapsto> ?sats'), [])"
          using None by (simp add: insert_beta_def Let_def case_prod_beta)
        have vnbi: "proj v \<notin> fst ` set back_index" using PKin[rule_format, of "proj v" v] None by auto
        have all\<beta>: "back_index_all_\<beta> (proj v) back_index = []"
        proof -
          have "find (\<lambda>(val, _). val = proj v) back_index = None"
            using vnbi by (auto simp: find_None_iff case_prod_beta image_iff)
          thus ?thesis by (simp add: back_index_all_\<beta>_def)
        qed
        have g1: "set (back_index_all_\<beta> (proj v) ?bi') = dom ((Map.empty)(v \<mapsto> ?sats'))"
          using back_index_all_\<beta>_add_\<beta>_same[of "proj v" v back_index] all\<beta> by simp
        have setp: "set [] = {k. (proj v, k) \<in> ooov\<alpha> \<and> alive_tp fr I obs k}" using empty\<alpha> by simp
        have innerc: "case ((Map.empty)(v \<mapsto> ?sats')) \<beta>_key of
            Some sats \<Rightarrow> \<beta>_key \<in> fst ` ?\<beta>' \<and> proj v = proj \<beta>_key \<and> wf_Sats' fr Temporal.Past proj I obs obs ooov\<alpha> ?\<beta>' \<beta>_key sats
          | None \<Rightarrow> True"
        proof (cases "\<beta>_key = v")
          case True
          have "wf_Sats' fr Temporal.Past proj I obs obs ooov\<alpha> ?\<beta>' v ?sats'" by (rule heart)
          thus ?thesis using True by simp
        next
          case False thus ?thesis by simp
        qed
        show ?thesis unfolding \<alpha>v ss'v option.case prod.case using setp innerc vbi' g1 by simp
      next
        case (Some a)
        obtain inner_map pseq where sq: "sats_seqs (proj v) = Some (inner_map, pseq)" using Some by (cases a) auto
        have vkey: "distinct pseq \<and> (case inner_map v of
            Some sats \<Rightarrow> v \<in> fst ` ooov\<beta> \<and> proj v = proj v \<and> wf_Sats' fr Temporal.Past proj I obs obs ooov\<alpha> ooov\<beta> v sats
          | None \<Rightarrow> True) \<and> proj v \<in> fst ` set back_index
            \<and> set (back_index_all_\<beta> (proj v) back_index) = dom inner_map \<and> (set pseq = {i. (proj v, i) \<in> ooov\<alpha> \<and> alive_tp fr I obs i})"
          using PKin[rule_format, of "proj v" v] sq by simp
        have dpseq: "distinct pseq" using vkey by simp
        have dompk: "set (back_index_all_\<beta> (proj v) back_index) = dom inner_map" using vkey by simp
        have pinv: "set pseq = {j. (proj v, j) \<in> ooov\<alpha> \<and> alive_tp fr I obs j}" using vkey by simp
        let ?base = "case inner_map v of Some s \<Rightarrow> s | None \<Rightarrow> Sats [] []"
        let ?sats' = "fst (insert_beta_in_sats ?base Temporal.Past i I obs pseq)"
        have wfbase: "wf_Sats' fr Temporal.Past proj I obs obs ooov\<alpha> ooov\<beta> v ?base"
        proof (cases "inner_map v")
          case None
          have "\<forall>j. (v, j) \<in> ooov\<beta> \<longrightarrow> \<not> alive_tp fr I obs j"
          proof (intro allI impI)
            fix j assume "(v, j) \<in> ooov\<beta>"
            show "\<not> alive_tp fr I obs j"
            proof
              assume "alive_tp fr I obs j"
              with GLB \<open>(v,j)\<in>ooov\<beta>\<close> obtain inn ps st where "sats_seqs (proj v) = Some (inn, ps)" "inn v = Some st" by blast
              thus False using sq None by simp
            qed
          qed
          hence "wf_Sats' fr Temporal.Past proj I obs obs ooov\<alpha> ooov\<beta> v (Sats [] [])"
            by (rule wf_Sats'_empty_no_alive_beta)
          thus ?thesis using None by simp
        next
          case (Some s)
          have "wf_Sats' fr Temporal.Past proj I obs obs ooov\<alpha> ooov\<beta> v s" using vkey Some by (auto split: option.splits)
          thus ?thesis using Some by simp
        qed
        have heart: "wf_Sats' fr Temporal.Past proj I obs obs ooov\<alpha> ?\<beta>' v ?sats'"
          by (rule wf_Sats'_insert_beta_in_sats[OF wfbase pinv dpseq Sobs aivi])
        have ss'v: "?ss' (proj v) = Some (inner_map(v \<mapsto> ?sats'), pseq)"
          using sq by (simp add: insert_beta_def Let_def case_prod_beta)
        have g1: "set (back_index_all_\<beta> (proj v) ?bi') = dom (inner_map(v \<mapsto> ?sats'))"
        proof -
          have "set (back_index_all_\<beta> (proj v) ?bi') = insert v (set (back_index_all_\<beta> (proj v) back_index))"
            by (rule back_index_all_\<beta>_add_\<beta>_same)
          also have "\<dots> = insert v (dom inner_map)" using dompk by simp
          also have "\<dots> = dom (inner_map(v \<mapsto> ?sats'))" by simp
          finally show ?thesis .
        qed
        have innerc: "case (inner_map(v \<mapsto> ?sats')) \<beta>_key of
            Some sats \<Rightarrow> \<beta>_key \<in> fst ` ?\<beta>' \<and> proj v = proj \<beta>_key \<and> wf_Sats' fr Temporal.Past proj I obs obs ooov\<alpha> ?\<beta>' \<beta>_key sats
          | None \<Rightarrow> True"
        proof (cases "\<beta>_key = v")
          case True
          have "v \<in> fst ` ?\<beta>'" by force
          thus ?thesis using True heart by simp
        next
          case False
          show ?thesis
          proof (cases "inner_map \<beta>_key")
            case None thus ?thesis using False by simp
          next
            case (Some sats)
            have base: "\<beta>_key \<in> fst ` ooov\<beta> \<and> proj v = proj \<beta>_key \<and> wf_Sats' fr Temporal.Past proj I obs obs ooov\<alpha> ooov\<beta> \<beta>_key sats"
              using PKin[rule_format, of "proj v" \<beta>_key] sq Some by (auto split: option.splits)
            have "wf_Sats' fr Temporal.Past proj I obs obs ooov\<alpha> ?\<beta>' \<beta>_key sats = wf_Sats' fr Temporal.Past proj I obs obs ooov\<alpha> ooov\<beta> \<beta>_key sats"
              using False by (intro wf_Sats'_cong) auto
            thus ?thesis using base Some False by simp
          qed
        qed
        show ?thesis unfolding \<alpha>v ss'v option.case prod.case using dpseq pinv innerc vbi' g1 by simp
      qed
    qed
  qed
  have GLB': "\<forall>b j. (b, j) \<in> ?\<beta>' \<and> alive_tp fr I obs j \<longrightarrow>
       (\<exists>inner pseq sats. ?ss' (proj b) = Some (inner, pseq) \<and> inner b = Some sats)"
  proof (intro allI impI, elim conjE)
    fix b j assume bj: "(b, j) \<in> ?\<beta>'" and aj: "alive_tp fr I obs j"
    show "\<exists>inner pseq sats. ?ss' (proj b) = Some (inner, pseq) \<and> inner b = Some sats"
    proof (cases "b = v")
      case True
      have "\<exists>inner pseq. ?ss' (proj v) = Some (inner, pseq) \<and> inner v \<noteq> None"
      proof (cases "sats_seqs (proj v)")
        case None
        thus ?thesis by (simp add: insert_beta_def Let_def case_prod_beta)
      next
        case (Some a)
        obtain inner_map pseq where sq: "sats_seqs (proj v) = Some (inner_map, pseq)" using Some by (cases a) auto
        thus ?thesis by (simp add: insert_beta_def Let_def case_prod_beta)
      qed
      thus ?thesis using True by auto
    next
      case False
      hence bo: "(b, j) \<in> ooov\<beta>" using bj by simp
      from GLB bo aj obtain inner_b pseq_b sats_b where
        sqb: "sats_seqs (proj b) = Some (inner_b, pseq_b)" and innb: "inner_b b = Some sats_b" by blast
      show ?thesis
      proof (cases "proj b = proj v")
        case False
        have "?ss' (proj b) = sats_seqs (proj b)"
          using False by (auto simp: insert_beta_def Let_def case_prod_beta split: option.splits)
        thus ?thesis using sqb innb by auto
      next
        case True
        obtain inner_map pseq where sqv: "sats_seqs (proj v) = Some (inner_map, pseq)"
          using sqb True by auto
        have iev: "inner_map = inner_b" using sqv sqb True by simp
        have ss'v: "?ss' (proj v) = Some (inner_map(v \<mapsto> fst (insert_beta_in_sats (case inner_map v of Some s \<Rightarrow> s | None \<Rightarrow> Sats [] []) Temporal.Past i I obs pseq)), pseq)"
          using sqv by (simp add: insert_beta_def Let_def case_prod_beta)
        have "(inner_map(v \<mapsto> fst (insert_beta_in_sats (case inner_map v of Some s \<Rightarrow> s | None \<Rightarrow> Sats [] []) Temporal.Past i I obs pseq))) b \<noteq> None"
          using innb iev by (cases "b = v") auto
        thus ?thesis using ss'v True by auto
      qed
    qed
  qed
  show ?thesis
    by (rule wf_sincei'I[OF S1 S2 S3 Sobs S5 S6 S7 S8 S9 BI1' DBA' PK' GLB'])
qed

lemma wf_sincei'_insert_time:
  \<comment> \<open>relativised wf_sincei_insert_time: a clean TS step (no clean_up) preserves wf_sincei' at the SAME fr and
     obs_ref — only obs\<rightarrow>obs' and the per-key inner maps via update_sats_time.  Per-key wf_Sats' via wf_Sats'_
     update_sats_time; dom-inner / alive-pseq / global-None carry; G1 bridges alive-over-obs'\<rightarrow>over-obs via
     alive_tp_antimono_obs (exB).\<close>
  assumes wf:     "wf_sincei' fr wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs obs_ref attrs back_index sats_seqs"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and wfref:  "wf_obs_seq obs_ref"
      and exB:    "\<And>p. p < fr \<Longrightarrow> snd (approximate_ts p obs) = enat (fst (approximate_ts p obs))"
      and seqmax: "\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow> active_seq_maximal proj ooov\<alpha> \<beta>_key sats"
      and pseqmax: "\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow> parked_seq_maximal proj ooov\<alpha> \<beta>_key sats"
  shows "wf_sincei' fr wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs' obs_ref attrs back_index
           (fst (insert_time Temporal.Past tp obs' I back_index sats_seqs))"
proof -
  let ?ss' = "fst (insert_time Temporal.Past tp obs' I back_index sats_seqs)"
  from wf[unfolded wf_sincei'_def] have S1: "f 1 = wm_\<alpha>" and S2: "f 2 = wm_\<beta>"
    and S3: "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)" and Sobs: "wf_obs_seq obs"
    and S5: "attrs 1 = fv_tra \<alpha>" and S6: "attrs 2 = fv_tra \<beta>" and S7: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>"
    and S8: "length (attrs 1) \<le> length (attrs 2)" and S9: "distinct (attrs 1) \<and> distinct (attrs 2)"
    and BI1: "\<forall>(a, bs)\<in>set back_index. \<forall>b\<in>set bs. a = proj b"
    and DBA: "distinct (back_index_all_\<alpha> back_index)" by auto+
  from wf[unfolded wf_sincei'_def] have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats' fr Temporal.Past proj I obs obs_ref ooov\<alpha> ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> alive_tp fr I obs_ref i})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> alive_tp fr I obs_ref i} = {}" by auto
  have Sobs': "wf_obs_seq obs'" unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF Sobs notlit tslo tshi])
  have PK': "\<forall>\<alpha>_key \<beta>_key. case ?ss' \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats' fr Temporal.Past proj I obs' obs_ref ooov\<alpha> ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> alive_tp fr I obs_ref i})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> alive_tp fr I obs_ref i} = {}"
  proof (intro allI)
    fix \<alpha>_key \<beta>_key
    show "case ?ss' \<alpha>_key of
        Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
          Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats' fr Temporal.Past proj I obs' obs_ref ooov\<alpha> ooov\<beta> \<beta>_key sats
        | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
          \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> alive_tp fr I obs_ref i})
      | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> alive_tp fr I obs_ref i} = {}"
    proof (cases "sats_seqs \<alpha>_key")
      case None
      have pkn: "\<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> alive_tp fr I obs_ref i} = {}"
        using PKin[rule_format, of \<alpha>_key \<beta>_key] None by simp
      hence "?ss' \<alpha>_key = None" by (simp add: insert_time_dom)
      thus ?thesis using pkn by simp
    next
      case (Some a)
      obtain inner pseq where sq: "sats_seqs \<alpha>_key = Some (inner, pseq)" using Some by (cases a) auto
      have key: "distinct pseq \<and> (case inner \<beta>_key of
          Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats' fr Temporal.Past proj I obs obs_ref ooov\<alpha> ooov\<beta> \<beta>_key sats
        | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
          \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> alive_tp fr I obs_ref i})"
        using PKin[rule_format, of \<alpha>_key \<beta>_key] sq by simp
      have m\<alpha>: "\<alpha>_key \<in> fst ` set back_index" using key by simp
      have dompk: "set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner" using key by simp
      define inn where "inn = map_of (zip (back_index_all_\<beta> \<alpha>_key back_index)
              (map (\<lambda>\<beta>. fst (case inner \<beta> of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Past sats obs' I))
                   (back_index_all_\<beta> \<alpha>_key back_index)))"
      have look: "?ss' \<alpha>_key = Some (inn, pseq)"
        unfolding inn_def by (rule insert_time_lookup[where sats_seqs=sats_seqs and \<alpha>_key=\<alpha>_key, OF sq m\<alpha>])
      have domnew: "set (back_index_all_\<beta> \<alpha>_key back_index) = dom inn"
        unfolding inn_def by (simp add: dom_map_of_zip)
      have innerc: "case inn \<beta>_key of
          Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats' fr Temporal.Past proj I obs' obs_ref ooov\<alpha> ooov\<beta> \<beta>_key sats
        | None \<Rightarrow> True"
      proof (cases "\<beta>_key \<in> set (back_index_all_\<beta> \<alpha>_key back_index)")
        case True
        have iv: "inn \<beta>_key = Some (fst (case inner \<beta>_key of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Past sats obs' I))"
          unfolding inn_def using True by (simp add: map_of_zip_map)
        have "\<beta>_key \<in> dom inner" using True dompk by simp
        then obtain sats where ims: "inner \<beta>_key = Some sats" by auto
        have base: "\<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats' fr Temporal.Past proj I obs obs_ref ooov\<alpha> ooov\<beta> \<beta>_key sats"
          using key ims by (auto split: option.splits)
        have p\<beta>: "\<alpha>_key = proj \<beta>_key" using base by simp
        have wfs: "wf_Sats' fr Temporal.Past proj I obs obs_ref ooov\<alpha> ooov\<beta> \<beta>_key sats" using base by simp
        have iv': "set pseq = {k. (proj \<beta>_key, k) \<in> ooov\<alpha> \<and> alive_tp fr I obs_ref k}" using key p\<beta> by auto
        have dv: "distinct pseq" using key by simp
        have sm: "active_seq_maximal proj ooov\<alpha> \<beta>_key sats" by (rule seqmax[rule_format, OF sq ims])
        have pm: "parked_seq_maximal proj ooov\<alpha> \<beta>_key sats" by (rule pseqmax[rule_format, OF sq ims])
        have wfnew: "wf_Sats' fr Temporal.Past proj I obs' obs_ref ooov\<alpha> ooov\<beta> \<beta>_key (fst (update_sats_time Temporal.Past sats obs' I))"
          by (rule wf_Sats'_update_sats_time[OF wfs obs' Sobs notlit tslo tshi sm pm iv' dv wfref])
        have iv2: "inn \<beta>_key = Some (fst (update_sats_time Temporal.Past sats obs' I))" using iv ims by simp
        show ?thesis using iv2 base wfnew by simp
      next
        case False
        have "inn \<beta>_key = None" unfolding inn_def using False by (simp add: map_of_zip_map)
        thus ?thesis by simp
      qed
      have "distinct pseq \<and> (case inn \<beta>_key of
          Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and> wf_Sats' fr Temporal.Past proj I obs' obs_ref ooov\<alpha> ooov\<beta> \<beta>_key sats
        | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
          \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inn \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> alive_tp fr I obs_ref i})"
        using key innerc m\<alpha> domnew by blast
      thus ?thesis unfolding look by simp
    qed
  qed
  have OLDdt: "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> alive_tp fr I obs j \<longrightarrow>
       (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats)"
    using wf[unfolded wf_sincei'_def] by blast
  have NEW': "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> alive_tp fr I obs' j \<longrightarrow>
       (\<exists>inner pseq sats. ?ss' (proj b) = Some (inner, pseq) \<and> inner b = Some sats)"
  proof (intro allI impI, elim conjE)
    fix b j assume bj: "(b, j) \<in> ooov\<beta>" and aj': "alive_tp fr I obs' j"
    have aj: "alive_tp fr I obs j"
      by (rule alive_tp_antimono_obs[OF Sobs notlit tslo tshi exB aj'[unfolded obs']])
    from OLDdt bj aj obtain inner_b pseq_b sats_b where
      sqb: "sats_seqs (proj b) = Some (inner_b, pseq_b)" and innb: "inner_b b = Some sats_b" by blast
    have m\<alpha>b: "proj b \<in> fst ` set back_index" using PKin[rule_format, of "proj b" b] sqb by simp
    have dompk: "set (back_index_all_\<beta> (proj b) back_index) = dom inner_b" using PKin[rule_format, of "proj b" b] sqb by simp
    define inn where "inn = map_of (zip (back_index_all_\<beta> (proj b) back_index)
            (map (\<lambda>\<beta>. fst (case inner_b \<beta> of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Past sats obs' I))
                 (back_index_all_\<beta> (proj b) back_index)))"
    have look: "?ss' (proj b) = Some (inn, pseq_b)"
      unfolding inn_def by (rule insert_time_lookup[where sats_seqs=sats_seqs and \<alpha>_key="proj b", OF sqb m\<alpha>b])
    have "b \<in> dom inner_b" using innb by auto
    hence bin: "b \<in> set (back_index_all_\<beta> (proj b) back_index)" using dompk by simp
    have "inn b = Some (fst (case inner_b b of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Past sats obs' I))"
      unfolding inn_def using bin by (simp add: map_of_zip_map)
    hence "inn b = Some (fst (update_sats_time Temporal.Past sats_b obs' I))" using innb by simp
    thus "\<exists>inner pseq sats. ?ss' (proj b) = Some (inner, pseq) \<and> inner b = Some sats" using look by auto
  qed
  show ?thesis
    by (rule wf_sincei'I[OF S1 S2 S3 Sobs' S5 S6 S7 S8 S9 BI1 DBA PK' NEW'])
qed

lemma active_out_imp_seq':
  \<comment> \<open>\<Longrightarrow> direction from wf_Sats' (uses only the FULL range\<subseteq>reachable conjunct of wf_Sat', via wf_Sat'_range_reachable).\<close>
  assumes wf: "wf_Sats' fr Temporal.Past proj I obs obs_ref ooov\<alpha> ooov\<beta> v sats"
      and s:  "s \<in> set (active sats)"
      and m1: "lowest_out s \<le> m" and m2: "m \<le> highest_out s"
  shows "\<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j m"
proof -
  have wfs: "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s" using wf s by (simp add: wf_Sats'_def)
  have "m \<in> {lowest_out s..highest_out s}" using m1 m2 by simp
  from wf_Sat'_range_reachable[OF wfs this] show ?thesis by blast
qed

lemma seq_imp_active_out':
  \<comment> \<open>\<Longleftarrow> (alive): an ALIVE SEQ-qualifying m lies in some active Sat's output range.  C5' coverage is over obs_ref
     (fed by the refinement aref: alive-over-obs \<Longrightarrow> alive-over-obs_ref, since the GC reference is coarser than the
     live obs); the per-sat \<Longleftarrow> (wf_Sat' conjunct 2) is alive over obs.\<close>
  assumes wf:  "wf_Sats' fr Temporal.Past proj I obs obs_ref ooov\<alpha> ooov\<beta> v sats"
      and seq: "(v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta>"
      and ir:  "tp_qualifies I obs j m"
      and aj:  "alive_tp fr I obs j"
      and aref: "\<And>p. alive_tp fr I obs p \<Longrightarrow> alive_tp fr I obs_ref p"
  shows "\<exists>s\<in>set (active sats). lowest_out s \<le> m \<and> m \<le> highest_out s"
proof -
  have ajr: "alive_tp fr I obs_ref j" using aj by (rule aref)
  from wf[unfolded wf_Sats'_def]
  have cov: "\<forall>i j. (v, i, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<longrightarrow> alive_tp fr I obs_ref j \<longrightarrow>
      (if \<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j i'
       then \<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}
       else \<exists>s\<in>set (parked sats). beta_tp s = j)" by blast
  have act: "\<exists>i'. (v, i', j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j i'" using seq ir by blast
  have "\<exists>s\<in>set (active sats). j \<in> {lowest_tp s..highest_tp s}"
    using cov[rule_format, OF seq ajr] act by simp
  then obtain s where s: "s \<in> set (active sats)" and jin: "j \<in> {lowest_tp s..highest_tp s}" by blast
  have wfs: "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s" using wf s by (simp add: wf_Sats'_def)
  have cov2: "\<forall>q j'. (v, q, j') \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> lowest_tp s \<le> j' \<and> j' \<le> highest_tp s \<and> tp_qualifies I obs j' q \<and> alive_tp fr I obs j' \<longrightarrow> q \<in> {lowest_out s..highest_out s}"
    using wfs by (simp add: wf_Sat'_def)
  have jb: "lowest_tp s \<le> j \<and> j \<le> highest_tp s" using jin by simp
  have "m \<in> {lowest_out s..highest_out s}" using cov2 seq jb ir aj by blast
  thus ?thesis using s by auto
qed






lemma compute_sat_Inr_out_ge:
  \<comment> \<open>a Past compute_sat at tp yields a Sat whose lowest_out \<ge> tp: its output range = qual_band over
     get_pseq Past tp = Range tp _, and qual_band only retains positions inside that range (\<ge> tp).\<close>
  assumes wfobs: "wf_obs_seq obs"
      and cs:    "compute_sat Temporal.Past tp I obs pseq = (Inr lone, ov)"
  shows "tp \<le> lowest_out lone"
proof -
  from compute_sat_Inr_shape[OF cs]
  have lone: "lone = Sat tp tp (up (get_pseq Temporal.Past tp pseq)) (low ov) (up ov)"
    and rov:  "ov = qual_band I obs tp (get_pseq Temporal.Past tp pseq)"
    and leo:  "low ov \<le> up ov" by auto
  have lo: "lowest_out lone = low ov" using lone by simp
  have ne: "ov \<noteq> Empty" using cs by (auto simp: compute_sat_def Let_def split: if_splits)
  have inov: "in_range (low ov) ov"
  proof (cases ov)
    case Empty thus ?thesis using ne by simp
  next
    case (Range l u) thus ?thesis using leo by (simp add: in_range_def)
  qed
  have inrun: "in_range (low ov) (get_pseq Temporal.Past tp pseq)"
    using inov unfolding rov by (simp add: qual_band_in_range[OF wfobs])
  obtain Y where gp: "get_pseq Temporal.Past tp pseq = Ranges.Range tp Y"
    by (auto simp: get_pseq_def Let_def)
  have "tp \<le> low ov" using inrun gp by (simp add: in_range_def)
  thus ?thesis using lo by simp
qed






lemma compute_sat_Inr_lonef:
  \<comment> \<open>the wf_Sat_pre output/seq bounds for a compute_sat_Inr Sat, WITHOUT needing the ooov\<alpha>-inv:
     lowest_tp = tp \<le> lowest_out (out_ge) \<le> highest_out (lone_output_bounds) \<le> seq (= up get_pseq,
     and qual_band \<subseteq> get_pseq bounds the upper output).\<close>
  assumes wfobs: "wf_obs_seq obs"
      and cs:    "compute_sat Temporal.Past tp I obs pseq = (Inr lone, ov)"
  shows "lowest_tp lone \<le> lowest_out lone \<and> lowest_out lone \<le> highest_out lone \<and> highest_out lone \<le> seq lone"
proof -
  from compute_sat_Inr_shape[OF cs]
  have lone: "lone = Sat tp tp (up (get_pseq Temporal.Past tp pseq)) (low ov) (up ov)"
    and rov:  "ov = qual_band I obs tp (get_pseq Temporal.Past tp pseq)"
    and leo:  "low ov \<le> up ov" by auto
  have lt: "lowest_tp lone = tp" and so: "seq lone = up (get_pseq Temporal.Past tp pseq)"
    and lo: "lowest_out lone = low ov" and ho: "highest_out lone = up ov"
    using lone by simp_all
  have ge: "tp \<le> lowest_out lone" by (rule compute_sat_Inr_out_ge[OF wfobs cs])
  have ne: "ov \<noteq> Empty" using cs by (auto simp: compute_sat_def Let_def split: if_splits)
  have inov_up: "in_range (up ov) ov"
  proof (cases ov)
    case Empty thus ?thesis using ne by simp
  next
    case (Range l u) thus ?thesis using leo by (simp add: in_range_def)
  qed
  have inrun_up: "in_range (up ov) (get_pseq Temporal.Past tp pseq)"
    using inov_up unfolding rov by (simp add: qual_band_in_range[OF wfobs])
  obtain Y where gp: "get_pseq Temporal.Past tp pseq = Ranges.Range tp Y"
    by (auto simp: get_pseq_def Let_def)
  have upY: "up ov \<le> Y" using inrun_up gp by (simp add: in_range_def)
  have c1: "lowest_tp lone \<le> lowest_out lone" using lt ge by simp
  have c2: "lowest_out lone \<le> highest_out lone" using lo ho leo by simp
  have c3: "highest_out lone \<le> seq lone" using ho so gp upY by simp
  show ?thesis using c1 c2 c3 by simp
qed




lemma insert_into_active_inner_snd_is_filter_false:
  \<comment> \<open>the OUTPUT list of insert_into_active_inner (Past, init=True) is ALWAYS a filter (sublist) of the
     fixed base [lowest_out lone ..< highest_out lone + 1]: it is either that base (no overlap) or
     novel_output base _ = filter (\<notin> _) base (overlap).  (Discharged with explicit exI — NEVER metis,
     which loops here.)\<close>
  shows "\<exists>Q. snd (insert_into_active_inner Temporal.Past xs lone False)
           = filter Q [lowest_out lone ..< highest_out lone + 1]"
proof -
  define conn where "conn = (\<lambda>sa. is_connected Temporal.Past lone sa \<or> is_connected Temporal.Past sa lone)"
  show ?thesis
  proof (cases "list_all Not (map conn xs)")
    case True
    have base: "snd (insert_into_active_inner Temporal.Past xs lone False) = []"
      using True by (simp add: insert_into_active_inner_def Let_def conn_def)
    show ?thesis by (rule exI[where x="\<lambda>_. False"]) (simp add: base)
  next
    case False
    have "snd (insert_into_active_inner Temporal.Past xs lone False)
        = snd (merge_sat_into_active Temporal.Past lone (map conn xs) xs)"
      using False by (simp add: insert_into_active_inner_def Let_def conn_def)
    also have "\<dots> = novel_output [lowest_out lone ..< highest_out lone + 1]
            (snd (chain_merge Temporal.Past lone
                 (map snd (takeWhile (\<lambda>(b, s). b) (dropWhile (\<lambda>(b, s). \<not> b) (zip (map conn xs) xs)))) []))"
      by (simp add: merge_sat_into_active_def Let_def case_prod_beta)
    finally have eq: "snd (insert_into_active_inner Temporal.Past xs lone False)
        = filter (\<lambda>i. i \<notin> set (snd (chain_merge Temporal.Past lone
             (map snd (takeWhile (\<lambda>(b, s). b) (dropWhile (\<lambda>(b, s). \<not> b) (zip (map conn xs) xs)))) [])))
            [lowest_out lone ..< highest_out lone + 1]"
      by (simp add: novel_output_def)
    from eq show ?thesis by blast
  qed
qed










lemma overlap_filter_nov:
  \<comment> \<open>\<not>overlap is preserved by FILTERING a wf, region-sorted active list: the strict output gap
     (out_gap_sorted) is an ALL-pairs sorted_wrt property, inherited by filter (sorted_wrt_filter_keep),
     and re-yields \<not>overlap (out_gap_imp_no_overlap).  No new adjacency can be created.\<close>
  assumes wfa:   "\<forall>x\<in>set sats. wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x"
      and srt:   "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) sats"
      and nov:   "\<not> overlap sats Temporal.Past"
      and wfobs: "wf_obs_seq obs"
  shows "\<not> overlap (filter P sats) Temporal.Past"
proof -
  have ga: "sorted_wrt (\<lambda>a b. highest_out a + 1 < lowest_out b) sats"
    by (rule out_gap_sorted[OF wfa srt nov wfobs])
  have gf: "sorted_wrt (\<lambda>a b. highest_out a + 1 < lowest_out b) (filter P sats)"
    by (rule sorted_wrt_filter_keep[OF ga])
  have wff: "\<forall>x\<in>set (filter P sats). wf_Sat Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v x" using wfa by auto
  show ?thesis by (rule out_gap_imp_no_overlap[OF wff gf])
qed









lemma apply_updates_list_out_in_updates:
  \<comment> \<open>each apply_updates_list step emits \<subseteq> the inserted update's own range (insert_into_active_inner_snd_is_filter_false:
     snd = filter Q [lowest_out u..<highest_out u+1]); so the whole fold output \<subseteq> res \<union> \<Union>(updates' ranges).  The
     out'' absorption ingredient: out'' \<subseteq> \<Union>(unparked@updated ranges) \<subseteq> set(out@out') \<union> old_reach.\<close>
  "set (snd (apply_updates_list Temporal.Past base U res))
   \<subseteq> set res \<union> (\<Union>u\<in>set U. {lowest_out u .. highest_out u})"
proof (induction U arbitrary: base res)
  case Nil thus ?case by simp
next
  case (Cons u us)
  obtain b' o' where step: "insert_into_active_inner Temporal.Past base u False = (b', o')" by fastforce
  have o'sub: "set o' \<subseteq> {lowest_out u .. highest_out u}"
  proof -
    from insert_into_active_inner_snd_is_filter_false obtain Q
      where "snd (insert_into_active_inner Temporal.Past base u False) = filter Q [lowest_out u ..< highest_out u + 1]" by blast
    hence "o' = filter Q [lowest_out u ..< highest_out u + 1]" using step by simp
    thus ?thesis by auto
  qed
  have rec: "snd (apply_updates_list Temporal.Past base (u # us) res) = snd (apply_updates_list Temporal.Past b' us (res @ o'))"
    by (simp add: step case_prod_beta)
  have "set (snd (apply_updates_list Temporal.Past b' us (res @ o')))
        \<subseteq> set (res @ o') \<union> (\<Union>x\<in>set us. {lowest_out x .. highest_out x})"
    by (rule Cons.IH)
  also have "\<dots> \<subseteq> set res \<union> (\<Union>x\<in>set (u # us). {lowest_out x .. highest_out x})"
    using o'sub by auto
  finally show ?case using rec by simp
qed


lemma update_sats_time_out''_absorb:
  \<comment> \<open>the apply_updates_list output out'' is ABSORBED by out@out' and the old active reach: unparked ranges =
     set out (split_passive_out_unparked_gen), updated ranges \<subseteq> old reach \<union> set out' (split_active_upd_reach),
     out'' \<subseteq> \<Union>(unparked@updated ranges) (apply_updates_list_out_in_updates).  Parameterized by the active/parked
     LISTS aas/pas (not a Sats record) to avoid selector-mismatch on the cleaned (filtered) instantiation.\<close>
  assumes bnd: "\<forall>s\<in>set aas. lowest_tp s \<le> lowest_out s \<and> lowest_out s \<le> highest_out s \<and> highest_out s \<le> seq s"
      and sp:  "split_on_opt_time_passive Temporal.Past pas [] [] [] obs I = (parked', unparked, out)"
      and sa:  "split_on_opt_time_active Temporal.Past aas [] [] [] obs I = (active', updated, out')"
      and au:  "apply_updates_list Temporal.Past active' (unparked @ updated) [] = (new_active, out'')"
  shows "set out'' \<subseteq> set out \<union> set out' \<union> (\<Union>s\<in>set aas. {lowest_out s..highest_out s})"
proof -
  have unp: "(\<Union>s\<in>set unparked. {lowest_out s..highest_out s}) = set out"
  proof -
    have "set (snd (snd (split_on_opt_time_passive Temporal.Past pas [] [] [] obs I)))
        = (\<Union>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Past pas [] [] [] obs I))). {lowest_out s..highest_out s})"
      by (rule split_passive_out_unparked_gen) simp
    thus ?thesis using sp by simp
  qed
  have upd: "(\<Union>s\<in>set updated. {lowest_out s..highest_out s})
           \<subseteq> (\<Union>s\<in>set aas. {lowest_out s..highest_out s}) \<union> set out'"
  proof -
    have "(\<Union>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Past aas [] [] [] obs I))). {lowest_out s..highest_out s})
        \<subseteq> (\<Union>s\<in>set []. {lowest_out s..highest_out s}) \<union> (\<Union>s\<in>set aas. {lowest_out s..highest_out s})
          \<union> set (snd (snd (split_on_opt_time_active Temporal.Past aas [] [] [] obs I)))"
      by (rule split_active_upd_reach[OF bnd])
    thus ?thesis using sa by simp
  qed
  have "set out'' \<subseteq> (\<Union>s\<in>set (unparked @ updated). {lowest_out s..highest_out s})"
    using apply_updates_list_out_in_updates[of active' "unparked @ updated" "[]"] au by simp
  also have "\<dots> = (\<Union>s\<in>set unparked. {lowest_out s..highest_out s}) \<union> (\<Union>s\<in>set updated. {lowest_out s..highest_out s})" by auto
  also have "\<dots> \<subseteq> set out \<union> set out' \<union> (\<Union>s\<in>set aas. {lowest_out s..highest_out s})"
    using unp upd by auto
  finally show ?thesis .
qed

















































(* need to update obs in the left of tbe output   overall obs needs to updated
*)

lemma SINCE_mono:
  assumes "ooov\<alpha> \<subseteq> ooov\<alpha>'" and "ooov\<beta> \<subseteq> ooov\<beta>'"
  shows "SINCE I obs attrs ooov\<alpha> ooov\<beta> \<subseteq> SINCE I obs attrs ooov\<alpha>' ooov\<beta>'"
  using assms by (fastforce simp: SINCE_def)

lemma SINCE_obs_mono:
  assumes wfobs:  "wf_obs_seq obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
  shows "SINCE I obs attrs ooov\<alpha> ooov\<beta> \<subseteq> SINCE I (insert_into_obsseq tp ts obs) attrs ooov\<alpha> ooov\<beta>"
proof
  fix x assume "x \<in> SINCE I obs attrs ooov\<alpha> ooov\<beta>"
  then obtain v i j where x: "x = (v, i)" and j: "j \<le> i" "(v, j) \<in> ooov\<beta>"
      "\<forall>k\<in>{j+1..<i+1}. (perm_tuple (attrs 2) (attrs 1) v, k) \<in> ooov\<alpha>"
      "tp_qualifies I obs j i"
    by (auto simp: SINCE_def)
  have "tp_qualifies I (insert_into_obsseq tp ts obs) j i"
    using j(4) by (rule approximation_obs_mono[OF wfobs notlit tslo tshi])
  thus "x \<in> SINCE I (insert_into_obsseq tp ts obs) attrs ooov\<alpha> ooov\<beta>"
    using x j by (auto simp: SINCE_def)
qed

lemma get_pseq_run_maximal:
  assumes inv: "set pseq = {k. (proj v, k) \<in> ooov\<alpha>}"
      and dist: "distinct pseq"
  shows "(proj v, up (get_pseq Temporal.Past tp pseq) + 1) \<notin> ooov\<alpha>"
proof
  assume mem: "(proj v, up (get_pseq Temporal.Past tp pseq) + 1) \<in> ooov\<alpha>"
  have run: "\<forall>k. tp < k \<and> k \<le> up (get_pseq Temporal.Past tp pseq) + 1 \<longrightarrow> (proj v, k) \<in> ooov\<alpha>"
  proof (intro allI impI, elim conjE)
    fix k assume tk: "tp < k" and ks: "k \<le> up (get_pseq Temporal.Past tp pseq) + 1"
    show "(proj v, k) \<in> ooov\<alpha>"
    proof (cases "k \<le> up (get_pseq Temporal.Past tp pseq)")
      case True show ?thesis by (rule get_pseq_run_alpha[where proj=proj and v=v, OF inv tk True])
    next
      case False with ks have "k = up (get_pseq Temporal.Past tp pseq) + 1" by simp
      with mem show ?thesis by simp
    qed
  qed
  have "up (get_pseq Temporal.Past tp pseq) + 1 \<le> up (get_pseq Temporal.Past tp pseq)"
    by (rule get_pseq_run_complete[where proj=proj and v=v, OF inv dist run])
  thus False by simp
qed

lemma merge_sat_seqmax:
  assumes "(proj v, seq a + 1) \<notin> ooov\<alpha>" and "(proj v, seq b + 1) \<notin> ooov\<alpha>"
  shows "(proj v, seq (fst (merge_sat Temporal.Past a b)) + 1) \<notin> ooov\<alpha>"
  using assms by (auto simp: merge_sat_def Let_def max_def)

lemma chain_merge_seqmax:
  assumes "(proj v, seq sat + 1) \<notin> ooov\<alpha>"
      and "\<forall>s\<in>set xs. (proj v, seq s + 1) \<notin> ooov\<alpha>"
  shows "(proj v, seq (fst (chain_merge Temporal.Past sat xs acc)) + 1) \<notin> ooov\<alpha>"
  using assms
proof (induct xs arbitrary: sat acc)
  case Nil thus ?case by simp
next
  case (Cons x xs)
  let ?sat' = "fst (merge_sat Temporal.Past sat x)"
  have xm: "(proj v, seq x + 1) \<notin> ooov\<alpha>" using Cons.prems(2) by simp
  have cov': "(proj v, seq ?sat' + 1) \<notin> ooov\<alpha>" by (rule merge_sat_seqmax[where proj=proj and v=v, OF Cons.prems(1) xm])
  have eq: "fst (chain_merge Temporal.Past sat (x # xs) acc) = fst (chain_merge Temporal.Past ?sat' xs (List.union (snd (merge_sat Temporal.Past sat x)) acc))"
    by (simp add: case_prod_beta)
  have xsm: "\<forall>s\<in>set xs. (proj v, seq s + 1) \<notin> ooov\<alpha>" using Cons.prems(2) by simp
  show ?case unfolding eq by (rule Cons.hyps[OF cov' xsm])
qed

lemma merge_sat_into_active_seqmax:
  assumes sats: "\<forall>s\<in>set sats. (proj v, seq s + 1) \<notin> ooov\<alpha>"
      and sat: "(proj v, seq sat + 1) \<notin> ooov\<alpha>"
  shows "\<forall>s\<in>set (fst (merge_sat_into_active Temporal.Past sat connects sats)). (proj v, seq s + 1) \<notin> ooov\<alpha>"
proof -
  have sub: "\<And>P. set (map snd (takeWhile P (zip connects sats))) \<subseteq> set sats"
    by (auto dest!: set_takeWhileD simp: set_zip)
  have subd: "\<And>P Q. set (map snd (takeWhile P (dropWhile Q (zip connects sats)))) \<subseteq> set sats"
    by (auto dest!: set_takeWhileD set_dropWhileD simp: set_zip)
  have subp: "\<And>P Q. set (map snd (dropWhile P (dropWhile Q (zip connects sats)))) \<subseteq> set sats"
    by (auto dest!: set_dropWhileD simp: set_zip)
  let ?connects' = "map snd (takeWhile fst (dropWhile (\<lambda>p. \<not> fst p) (zip connects sats)))"
  have cm: "(proj v, seq (fst (chain_merge Temporal.Past sat ?connects' [])) + 1) \<notin> ooov\<alpha>"
    by (rule chain_merge_seqmax[where proj=proj and v=v, OF sat]) (use sats subd in blast)
  show ?thesis
  proof (intro ballI)
    fix s assume sin: "s \<in> set (fst (merge_sat_into_active Temporal.Past sat connects sats))"
    from sin[unfolded merge_sat_into_active_def Let_def case_prod_beta fst_conv]
    have "s \<in> set (map snd (takeWhile (\<lambda>p. \<not> fst p) (zip connects sats))) \<or> s = fst (chain_merge Temporal.Past sat ?connects' []) \<or> s \<in> set (map snd (dropWhile fst (dropWhile (\<lambda>p. \<not> fst p) (zip connects sats))))"
      by auto
    then consider "s \<in> set sats" | "s = fst (chain_merge Temporal.Past sat ?connects' [])"
      using sub[of "\<lambda>p. \<not> fst p"] subp[of "fst" "\<lambda>p. \<not> fst p"] by blast
    then show "(proj v, seq s + 1) \<notin> ooov\<alpha>"
    proof cases
      case 1 thus ?thesis using sats by simp
    next
      case 2 thus ?thesis using cm by simp
    qed
  qed
qed

lemma insert_into_active_inner_seqmax:
  assumes sats: "\<forall>s\<in>set sats. (proj v, seq s + 1) \<notin> ooov\<alpha>"
      and sat: "(proj v, seq sat + 1) \<notin> ooov\<alpha>"
  shows "\<forall>s\<in>set (fst (insert_into_active_inner Temporal.Past sats sat f)). (proj v, seq s + 1) \<notin> ooov\<alpha>"
proof (cases "list_all Not (map (\<lambda>sa. is_connected Temporal.Past sat sa \<or> is_connected Temporal.Past sa sat) sats)")
  case True
  thus ?thesis unfolding insert_into_active_inner_def Let_def using sats sat by auto
next
  case False
  thus ?thesis unfolding insert_into_active_inner_def Let_def
    using merge_sat_into_active_seqmax[where proj=proj and v=v, OF sats sat] by auto
qed

lemma apply_updates_list_seqmax:
  assumes "\<forall>s\<in>set sats. (proj v, seq s + 1) \<notin> ooov\<alpha>"
      and "\<forall>s\<in>set updates. (proj v, seq s + 1) \<notin> ooov\<alpha>"
  shows "\<forall>s\<in>set (fst (apply_updates_list Temporal.Past sats updates res)). (proj v, seq s + 1) \<notin> ooov\<alpha>"
  using assms
proof (induct updates arbitrary: sats res)
  case Nil thus ?case by simp
next
  case (Cons x xs)
  obtain sats' res' where ii: "insert_into_active_inner Temporal.Past sats x False = (sats', res')" by fastforce
  have sx: "(proj v, seq x + 1) \<notin> ooov\<alpha>" using Cons.prems(2) by simp
  have sats': "\<forall>s\<in>set sats'. (proj v, seq s + 1) \<notin> ooov\<alpha>"
    using insert_into_active_inner_seqmax[where proj=proj and v=v and f=False, OF Cons.prems(1) sx] ii by simp
  have xs: "\<forall>s\<in>set xs. (proj v, seq s + 1) \<notin> ooov\<alpha>" using Cons.prems(2) by simp
  have eq: "fst (apply_updates_list Temporal.Past sats (x # xs) res) = fst (apply_updates_list Temporal.Past sats' xs (res @ res'))"
    using ii by (simp add: case_prod_beta)
  show ?case unfolding eq by (rule Cons.hyps[OF sats' xs])
qed

lemma split_active_time_seqmax:
  assumes "\<forall>s\<in>set sats. (proj v, seq s + 1) \<notin> ooov\<alpha>"
      and "\<forall>s\<in>set old. (proj v, seq s + 1) \<notin> ooov\<alpha>"
      and "\<forall>s\<in>set new. (proj v, seq s + 1) \<notin> ooov\<alpha>"
  shows "(\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Past sats old new acc obs' I)). (proj v, seq s + 1) \<notin> ooov\<alpha>)
       \<and> (\<forall>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Past sats old new acc obs' I))). (proj v, seq s + 1) \<notin> ooov\<alpha>)"
  using assms
proof (induct sats arbitrary: old new acc)
  case Nil thus ?case by simp
next
  case (Cons sat xs)
  let ?prev = "qual_band I obs' (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))"
  let ?curr = "qual_band I obs' (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))"
  have p1: "\<forall>s\<in>set xs. (proj v, seq s + 1) \<notin> ooov\<alpha>" using Cons.prems(1) by simp
  show ?case
  proof (cases "new_output sat ?prev \<or> new_output sat ?curr")
    case True
    obtain sat' out where us: "update_sat Temporal.Past sat ?prev ?curr = (sat', out)" by fastforce
    have ss: "seq sat' = seq sat" using us update_sat_seq[of Temporal.Past sat ?prev ?curr] by simp
    have seq': "(proj v, seq sat' + 1) \<notin> ooov\<alpha>" using ss Cons.prems(1) by simp
    have p3: "\<forall>s\<in>set (sat' # new). (proj v, seq s + 1) \<notin> ooov\<alpha>" using Cons.prems(3) seq' by simp
    have eq: "split_on_opt_time_active Temporal.Past (sat # xs) old new acc obs' I = split_on_opt_time_active Temporal.Past xs old (sat' # new) (List.remdups (out @ acc)) obs' I"
      using True us by (simp add: Let_def case_prod_beta)
    show ?thesis unfolding eq by (rule Cons.hyps[OF p1 Cons.prems(2) p3])
  next
    case False
    have p2: "\<forall>s\<in>set (old @ [sat]). (proj v, seq s + 1) \<notin> ooov\<alpha>" using Cons.prems(1,2) by simp
    have eq: "split_on_opt_time_active Temporal.Past (sat # xs) old new acc obs' I = split_on_opt_time_active Temporal.Past xs (old @ [sat]) new acc obs' I"
      using False by (simp add: Let_def)
    show ?thesis unfolding eq by (rule Cons.hyps[OF p1 p2 Cons.prems(3)])
  qed
qed

lemma compute_sat_Inl_seq:
  assumes "compute_sat Temporal.Past i I obs pseq = (Inl seq_val, r)"
  shows "seq_val = Seq i (up (get_pseq Temporal.Past i pseq))"
  using assms by (auto simp: compute_sat_def Let_def split: if_splits)

lemma split_passive_time_seqmax:
  assumes inv': "set pseq' = {j. (proj v, j) \<in> ooov\<alpha>}"
      and dist': "distinct pseq'"
  shows "(\<forall>s\<in>set xs. sequence s = up (get_pseq Temporal.Past (beta_tp s) pseq')) \<Longrightarrow>
         (\<forall>s\<in>set new. (proj v, seq s + 1) \<notin> ooov\<alpha>) \<Longrightarrow>
         (\<forall>s\<in>set old. beta_tp s \<le> sequence s \<and> (proj v, sequence s + 1) \<notin> ooov\<alpha>) \<Longrightarrow>
         (\<forall>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Past xs old new acc obs I))). (proj v, seq s + 1) \<notin> ooov\<alpha>)
       \<and> (\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Past xs old new acc obs I)). beta_tp s \<le> sequence s \<and> (proj v, sequence s + 1) \<notin> ooov\<alpha>)"
proof (induction xs arbitrary: old new acc)
  case Nil thus ?case by simp
next
  case (Cons s xs)
  from Cons.prems(1) have seqrs: "sequence s = up (get_pseq Temporal.Past (beta_tp s) pseq')"
    and restseqr: "\<forall>s'\<in>set xs. sequence s' = up (get_pseq Temporal.Past (beta_tp s') pseq')" by auto
  have tpS: "beta_tp s \<le> sequence s" using seqrs by (simp add: up_get_pseq_Past_ge)
  have gp_eq: "get_pseq Temporal.Past (beta_tp s) [beta_tp s ..< Suc (sequence s)] = get_pseq Temporal.Past (beta_tp s) pseq'"
  proof -
    have "get_pseq Temporal.Past (beta_tp s) [beta_tp s ..< Suc (sequence s)] = Range (beta_tp s) (sequence s)" by (rule get_pseq_upt[OF tpS])
    also have "... = Range (beta_tp s) (up (get_pseq Temporal.Past (beta_tp s) pseq'))" using seqrs by simp
    also have "... = get_pseq Temporal.Past (beta_tp s) pseq'" by (simp add: get_pseq_def)
    finally show ?thesis .
  qed
  have cs_eq: "compute_sat Temporal.Past (beta_tp s) I obs [beta_tp s ..< Suc (sequence s)] = compute_sat Temporal.Past (beta_tp s) I obs pseq'"
    by (simp add: compute_sat_def gp_eq del: upt_Suc)
  obtain seq_sat out where cs: "compute_sat Temporal.Past (beta_tp s) I obs [beta_tp s ..< Suc (sequence s)] = (seq_sat, out)"
    by (cases "compute_sat Temporal.Past (beta_tp s) I obs [beta_tp s ..< Suc (sequence s)]") auto
  show ?case
  proof (cases seq_sat)
    case (Inr sat_val)
    have cs_pseq: "compute_sat Temporal.Past (beta_tp s) I obs pseq' = (Inr sat_val, out)" using cs cs_eq Inr by simp
    have "seq sat_val = up (get_pseq Temporal.Past (beta_tp s) pseq')" using compute_sat_Inr_shape[OF cs_pseq] by simp
    hence svmax: "(proj v, seq sat_val + 1) \<notin> ooov\<alpha>" using get_pseq_run_maximal[where proj=proj and v=v, OF inv' dist'] by simp
    have new': "\<forall>s\<in>set (sat_val # new). (proj v, seq s + 1) \<notin> ooov\<alpha>" using svmax Cons.prems(2) by auto
    show ?thesis using Cons.IH[OF restseqr new' Cons.prems(3)] cs Inr by (simp add: Let_def)
  next
    case (Inl seq_val)
    have cs_pseq: "compute_sat Temporal.Past (beta_tp s) I obs pseq' = (Inl seq_val, out)" using cs cs_eq Inl by simp
    have sv: "seq_val = Seq (beta_tp s) (up (get_pseq Temporal.Past (beta_tp s) pseq'))" using compute_sat_Inl_seq[OF cs_pseq] by simp
    have svmax: "(proj v, sequence seq_val + 1) \<notin> ooov\<alpha>" using sv get_pseq_run_maximal[where proj=proj and v=v, OF inv' dist'] by simp
    have svtp: "beta_tp seq_val \<le> sequence seq_val" using sv by (simp add: up_get_pseq_Past_ge)
    have old': "\<forall>s\<in>set (old @ [seq_val]). beta_tp s \<le> sequence s \<and> (proj v, sequence s + 1) \<notin> ooov\<alpha>" using svmax svtp Cons.prems(3) by auto
    show ?thesis using Cons.IH[OF restseqr Cons.prems(2) old'] cs Inl by (simp add: Let_def)
  qed
qed

text \<open>Active analogue of @{thm pseq_fn_seq_ready}: when an active Sat's seq is reach-saturated over the OLD
  \<alpha>-set (its wf_Sat_pre reach @{term \<open>{highest_tp s0 + 1 .. seq s0}\<close>} \<subseteq> ooov\<alpha>), the @{const pseq_fn_sat} remap onto
  the grown pseq' pins its new seq to the full pseq'-reach @{term \<open>up (get_pseq Temporal.Past (highest_tp s0) pseq')\<close>}.\<close>
text \<open>The @{const pseq_fn_sat}-remapped active Sat is maximal over the grown \<alpha>-set: its new seq is the pseq'-reach
  (\<open>pseq_fn_sat_ready\<close>), one past which is not in ooov\<alpha>' (@{thm get_pseq_run_maximal}).\<close>
text \<open>Ready-variant of \<open>update_sats_time_seqmax\<close>: takes the active-maximality (aM) and parked-readiness
  (seqr) facts DIRECTLY (rather than deriving them from a wf_Sats + pmax), so it can be fed the post-pseq_fn
  intermediate @{term \<open>Sats active' parked'\<close>} of @{const update_alpha_sats} (where wf over the grown \<alpha>-set is not
  yet to hand).  Body identical to \<open>update_sats_time_seqmax\<close> from the split onwards.\<close>
text \<open>\<alpha>-path maximality core: @{const update_alpha_sats} preserves active/parked-seq-maximality from the OLD
  \<alpha>-set onto the GROWN one ooov\<alpha>'.  Active Sats are re-keyed maximal via \<open>pseq_fn_sat_seqmax\<close> (reach from
  wf_Sat_pre); parked Seqs become reach-ready via @{thm update_alpha_parked'_ready} (C7/C8); then the
  @{const update_sats_time} stage preserves maximality via \<open>update_sats_time_seqmax_ready\<close>.\<close>
lemma since_TS_delta_tp_lb:
  assumes wf: "wf_obs_seq obs"
    and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
    and tslo: "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
    and tshi: "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
    and compl:  "\<forall>p < W. \<exists>t. find (inside_tp p) obs = Some (Literal p t)"
    and compl': "\<forall>p < W. \<exists>t. find (inside_tp p) (insert_into_obsseq tp ts obs) = Some (Literal p t)"
    and mem: "(v, i) \<in> SINCE I (insert_into_obsseq tp ts obs) attrs A B - SINCE I obs attrs A B"
  shows "W \<le> i"
proof (rule ccontr)
  assume "\<not> W \<le> i"
  hence iW: "i < W" by simp
  let ?obs' = "insert_into_obsseq tp ts obs"
  from mem have inS': "(v, i) \<in> SINCE I ?obs' attrs A B" and notinS: "(v, i) \<notin> SINCE I obs attrs A B" by auto
  from inS' have "\<exists>j\<le>i. (v,j)\<in>B \<and> (\<forall>k\<in>{j+1..<i+1}. (perm_tuple (attrs 2) (attrs 1) v, k)\<in>A) \<and> tp_qualifies I ?obs' j i"
    by (simp add: SINCE_def)
  then obtain j where ji: "j\<le>i" and jB: "(v,j)\<in>B"
    and chain: "\<forall>k\<in>{j+1..<i+1}. (perm_tuple (attrs 2) (attrs 1) v, k)\<in>A"
    and ir': "tp_qualifies I ?obs' j i" by blast
  have jW: "j < W" using ji iW by simp
  from compl iW obtain ts_i where lit_i: "find (inside_tp i) obs = Some (Literal i ts_i)" by blast
  from compl' iW obtain ts_i' where lit_i'0: "find (inside_tp i) ?obs' = Some (Literal i ts_i')" by blast
  from compl jW obtain ts_j where lit_j: "find (inside_tp j) obs = Some (Literal j ts_j)" by blast
  have ai: "approximate_ts i obs = to_ts_range (Literal i ts_i)" unfolding approximate_ts_def lit_i by simp
  have exact_i: "snd (approximate_ts i obs) = enat (fst (approximate_ts i obs))" using ai by simp
  have aj: "approximate_ts j obs = to_ts_range (Literal j ts_j)" unfolding approximate_ts_def lit_j by simp
  have exact_j: "snd (approximate_ts j obs) = enat (fst (approximate_ts j obs))" using aj by simp
  have wi: "approximate_ts i ?obs' = approximate_ts i obs" by (rule approximate_ts_insert_exact[OF wf notlit tslo tshi exact_i])
  have ai': "approximate_ts i ?obs' = to_ts_range (Literal i ts_i')" unfolding approximate_ts_def lit_i'0 by simp
  have "to_ts_range (Literal i ts_i') = to_ts_range (Literal i ts_i)" using ai' wi ai by simp
  hence tseq: "ts_i' = ts_i" by simp
  have lit_i': "find (inside_tp i) ?obs' = Some (Literal i ts_i)" using lit_i'0 tseq by simp
  have noflip: "tp_qualifies I ?obs' j i = tp_qualifies I obs j i"
    by (rule tp_qualifies_insert_det[OF wf notlit tslo tshi exact_j exact_i])
  have ir: "tp_qualifies I obs j i" using ir' noflip by simp
  have "(v, i) \<in> SINCE I obs attrs A B" using ji jB chain ir by (auto simp: SINCE_def)
  thus False using notinS by simp
qed

lemma SINCE_Binsert_delta_tp:
  assumes "(v', j') \<in> SINCE I obs attrs A (insert (v, i) B) - SINCE I obs attrs A B"
  shows "i \<le> j'"
proof -
  from assms have inS: "(v', j') \<in> SINCE I obs attrs A (insert (v, i) B)" and notinS: "(v', j') \<notin> SINCE I obs attrs A B" by auto
  from inS obtain j where ji: "j \<le> j'" and jB: "(v', j) \<in> insert (v, i) B"
    and chain: "\<forall>k \<in> {j+1..<j'+1}. (perm_tuple (attrs 2) (attrs 1) v', k) \<in> A"
    and ir: "tp_qualifies I obs j j'" by (auto simp: SINCE_def)
  have "(v', j) = (v, i)"
  proof (rule ccontr)
    assume "(v', j) \<noteq> (v, i)"
    hence "(v', j) \<in> B" using jB by auto
    hence "(v', j') \<in> SINCE I obs attrs A B" using ji chain ir by (auto simp: SINCE_def)
    thus False using notinS by simp
  qed
  hence "j = i" by simp
  thus ?thesis using ji by simp
qed

lemma SINCE_Ainsert_delta_tp:
  assumes "(v', j') \<in> SINCE I obs attrs (insert (v, i) A) B - SINCE I obs attrs A B"
  shows "i \<le> j'"
proof -
  from assms have inS: "(v', j') \<in> SINCE I obs attrs (insert (v, i) A) B" and notinS: "(v', j') \<notin> SINCE I obs attrs A B" by auto
  from inS obtain j where ji: "j \<le> j'" and jB: "(v', j) \<in> B"
    and chain: "\<forall>k \<in> {j+1..<j'+1}. (perm_tuple (attrs 2) (attrs 1) v', k) \<in> insert (v, i) A"
    and ir: "tp_qualifies I obs j j'" by (auto simp: SINCE_def)
  have "\<exists>k \<in> {j+1..<j'+1}. (perm_tuple (attrs 2) (attrs 1) v', k) = (v, i)"
  proof (rule ccontr)
    assume "\<not> (\<exists>k \<in> {j+1..<j'+1}. (perm_tuple (attrs 2) (attrs 1) v', k) = (v, i))"
    hence "\<forall>k \<in> {j+1..<j'+1}. (perm_tuple (attrs 2) (attrs 1) v', k) \<in> A" using chain by auto
    hence "(v', j') \<in> SINCE I obs attrs A B" using ji jB ir by (auto simp: SINCE_def)
    thus False using notinS by simp
  qed
  then obtain k where "k \<in> {j+1..<j'+1}" and "(perm_tuple (attrs 2) (attrs 1) v', k) = (v, i)" by auto
  thus ?thesis by auto
qed

definition sats_maximal :: "('a list \<Rightarrow> 'a list) \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<Rightarrow> ((('a list) \<Rightarrow> Sats option) \<times> nat list) option) \<Rightarrow> bool" where
  "sats_maximal proj ooov\<alpha> sats_seqs \<longleftrightarrow>
    (\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow>
        active_seq_maximal proj ooov\<alpha> \<beta>_key sats \<and> parked_seq_maximal proj ooov\<alpha> \<beta>_key sats)"

lemma sats_maximalI:
  "(\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow> active_seq_maximal proj ooov\<alpha> \<beta>_key sats)
   \<Longrightarrow> (\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow> parked_seq_maximal proj ooov\<alpha> \<beta>_key sats)
   \<Longrightarrow> sats_maximal proj ooov\<alpha> sats_seqs"
  by (auto simp: sats_maximal_def)

text \<open>\<alpha>-mapping maximality (k=1 Val producer): @{const insert_alpha} preserves @{const sats_maximal} onto the
  grown \<alpha>-set @{term \<open>insert (v, i) ooov\<alpha>\<close>}.  Structure mirrors \<open>wf_sincei_insert_alpha\<close>: untouched keys
  (\<alpha>_key \<noteq> v) keep maximality and stay maximal over the grown set since their key proj \<beta>_key = \<alpha>_key \<noteq> v;
  the re-keyed key v drives every \<beta>\<in>back_index_all_\<beta> v through \<open>update_alpha_sats_seqmax\<close>.\<close>
text \<open>\<open>since_op_step_Val\<close> strengthened with the new-state @{const sats_maximal} (needed for the case-2 IH
  of \<open>since_op_steps\<close>).  Output/wf parts reuse \<open>since_op_step_Val\<close>; maximality via the concrete
  producer lemmas \<open>insert_alpha_seqmax\<close> (k=1) / \<open>insert_beta_seqmax\<close> (k\<noteq>1).\<close>
























definition "ooolowertp \<pi> j = Max {i. i \<le> j \<and> ooo\<tau> \<pi> i \<noteq> None}"

lemma ooolowertp_le: "0 < wm_pred \<pi> \<Longrightarrow> ooolowertp \<pi> j \<le> j"
proof - 
  assume somes: "0 < wm_pred \<pi>"
  from somes have has_somes: "ooo\<tau> \<pi> 0 \<noteq> None"
    apply (auto simp: wm_pred_def ooo\<tau>_def)
    by (metis nonzero_wm_pred_ooo\<tau> not_None_eq ooo\<tau>.rep_eq wm_pred.rep_eq) 
  then show ?thesis
    unfolding ooolowertp_def
    by (metis (mono_tags, lifting) Collect_mono_iff Max_in bot_least finite_ooo\<tau> finite_subset le_0_eq mem_Collect_eq)
qed

lemma ooolowertp_not_None: "0 < wm_pred \<pi> \<Longrightarrow> ooo\<tau> \<pi> (ooolowertp \<pi> j) = Some (ooolower \<pi> j)"
proof - 
  assume somes: "0 < wm_pred \<pi>"
  from somes have has_somes: "ooo\<tau> \<pi> 0 \<noteq> None"
    apply (auto simp: wm_pred_def ooo\<tau>_def)
    by (metis nonzero_wm_pred_ooo\<tau> not_None_eq ooo\<tau>.rep_eq wm_pred.rep_eq) 
  then show ?thesis
    unfolding ooolowertp_def ooolower_def Option.these_def
    apply (subst mono_Max_commute_postproc[where f="ooo\<tau> \<pi>" and g = the and h = Some])
        apply (auto simp: mono_on_def ooo\<tau>_Some_mono intro!: Max_eq_if)
    done
qed

lemma extend_pinput_wm: "extend_pinput input \<pi> = Some \<pi>' \<Longrightarrow> wm \<pi> \<alpha> \<le> wm \<pi>' \<alpha>"
proof (induct \<alpha>)
  case (Pred x1 x2)
  then show ?case  using extend_pinput_wm_pred by auto
next
  case (ExtendEq \<alpha> x2 x3)
  then show ?case by auto
next
  case (FilterEq \<alpha> x2 x3 x4)
  then show ?case by auto
next
  case (Equality x1 x2)
  then show ?case by (simp add: extend_pinput_wm_pred)
next
  case (Union \<alpha>1 \<alpha>2)
  then show ?case by auto
next
  case (Join \<alpha>1 \<alpha>2)
  then show ?case by auto
next
  case (AntiJoin \<alpha>1 \<alpha>2)
  then show ?case by auto
next
  case (Exists \<alpha>)
  then show ?case by auto
next
  case (Next x2 \<alpha>2)
  then show ?case by (auto simp: extend_pinput_wm_pred)
next
  case (Prev x1 \<alpha>)
  then show ?case by auto
next
  case (Since \<alpha>1 x2 \<alpha>2)
  then show ?case by auto
next
    case (Until \<alpha>1 x2 \<alpha>2)
  then show ?case
    apply (auto simp: extend_pinput_wm_pred)
    apply (rule cInf_mono)
    subgoal
      apply (subst Set.ex_in_conv[symmetric])
      apply (rule exI[of _ \<open>wm_pred \<pi>'\<close>])
      apply (subst mem_Collect_eq)
      apply (rule allI)
      by (meson add_increasing2 dual_order.trans enat_ord_simps(1) ooolower_le_oooupper wm_pred_ooolower zero_le)
     apply auto
    subgoal premises prems for j
      apply (cases \<open>wm_pred \<pi>\<close>)
       apply fastforce
      using prems
      apply (intro exI[of _ "ooolowertp \<pi> j"])
      apply (rule conjI)
       apply safe
      subgoal for n k
        apply (cases "k < j")
        subgoal
          apply (drule nonzero_wm_pred_ooo\<tau>)
          apply (subst (asm) not_None_eq)
          apply (erule exE)
          subgoal for \<tau>'
            apply (drule (1) ooolower_ge[of k j])
            apply (subgoal_tac \<open>ooolowertp \<pi> j \<le> j\<close>)
             apply (simp add: add_increasing2 ooo\<tau>_Some_eq_oooupper ooolowertp_not_None)
            using ooolowertp_le by force
          done
        apply (drule spec[of _ k])
        apply (frule nonzero_wm_pred_ooo\<tau>)
        apply (subst (asm) not_None_eq)
        apply (erule exE)
        apply (frule extend_pinput_ooo\<tau>_Some, assumption)
        apply simp
        subgoal for \<tau>'
          apply (rule order_trans)
           apply (erule mp)
          using extend_pinput_wm_pred apply fastforce
          apply (subgoal_tac \<open>j \<le> n\<close>)
           apply (metis (no_types) extend_pinput_ooo\<tau>_Some less_Suc_eq_le nonzero_wm_pred_ooo\<tau> ooo\<tau>_Some_eq_ooolower ooo\<tau>_Some_eq_oooupper ooolowertp_not_None option.exhaust_sel order_le_less zero_less_Suc)
          by simp
        done
      using ooolowertp_le by force
    done
next
  case (NegSince \<alpha>1 x2 \<alpha>2)
  then show ?case by auto
next
    case (NegUntil \<alpha>1 x2 \<alpha>2)
  then show ?case
    apply (auto simp: extend_pinput_wm_pred)
    apply (rule cInf_mono)
    subgoal
      apply (subst Set.ex_in_conv[symmetric])
      apply (rule exI[of _ \<open>wm_pred \<pi>'\<close>])
      apply (subst mem_Collect_eq)
      apply (rule allI)
      by (meson add_increasing2 dual_order.trans enat_ord_simps(1) ooolower_le_oooupper wm_pred_ooolower zero_le)
     apply auto
    subgoal premises prems for j
      apply (cases \<open>wm_pred \<pi>\<close>)
       apply fastforce
      using prems
      apply (intro exI[of _ "ooolowertp \<pi> j"])
      apply (rule conjI)
       apply safe
      subgoal for n k
        apply (cases "k < j")
        subgoal
          apply (drule nonzero_wm_pred_ooo\<tau>)
          apply (subst (asm) not_None_eq)
          apply (erule exE)
          subgoal for \<tau>'
            apply (drule (1) ooolower_ge[of k j])
            apply (subgoal_tac \<open>ooolowertp \<pi> j \<le> j\<close>)
             apply (simp add: add_increasing2 ooo\<tau>_Some_eq_oooupper ooolowertp_not_None)
            using ooolowertp_le by force
          done
        apply (drule spec[of _ k])
        apply (frule nonzero_wm_pred_ooo\<tau>)
        apply (subst (asm) not_None_eq)
        apply (erule exE)
        apply (frule extend_pinput_ooo\<tau>_Some, assumption)
        apply simp
        subgoal for \<tau>'
          apply (rule order_trans)
           apply (erule mp)
          using extend_pinput_wm_pred apply fastforce
          apply (subgoal_tac \<open>j \<le> n\<close>)
           apply (metis (no_types) extend_pinput_ooo\<tau>_Some less_Suc_eq_le nonzero_wm_pred_ooo\<tau> ooo\<tau>_Some_eq_ooolower ooo\<tau>_Some_eq_oooupper ooolowertp_not_None option.exhaust_sel order_le_less zero_less_Suc)
          by simp
        done
      using ooolowertp_le by force
    done
qed


lemma extend_pinput_ooomon:
  assumes "extend_pinput input \<pi> = Some \<pi>'"
  shows "ooomon \<pi> v i \<alpha> \<Longrightarrow> ooomon \<pi>' v i \<alpha>"
    "ooomon \<pi>' v i \<alpha> \<Longrightarrow> \<not> ooomon \<pi> v i \<alpha> \<Longrightarrow> i \<ge> wm \<pi> \<alpha>"
  using assms
proof (induct \<alpha> arbitrary: i v)
  case (Pred p ts)
  {
    case 1
    then show ?case by (auto dest: extend_pinput_ooo\<Gamma>)
  next
    case 2
    then show ?case
      unfolding wm.simps ooomon.simps
      apply transfer
      apply (auto simp: Let_def eq_onp_def wm_pred.abs_eq ooo\<tau>.abs_eq ooolength.abs_eq ooo\<Gamma>.abs_eq
    safe_list_update_def nth_append nth_list_update_alt
    split: if_splits pinput.splits)
      done
  }
next
  case (AntiJoin \<alpha>1 \<alpha>2)
  {
    case 1
    with AntiJoin extend_pinput_wm[of input \<pi> \<pi>'] show ?case
      apply auto
      apply (meson linorder_not_less)
      using order_less_le_trans apply blast
      done
  next
    case 2
    with AntiJoin show ?case by (fastforce simp: min_def)
  }
next
  case (Union \<alpha>1 \<alpha>2)
  {
    case 1
    then show ?case
      using extend_pinput_wm[of input \<pi> \<pi>']
      apply auto
      using Union.hyps(1) apply blast
      using Union.hyps(3) by auto
  next
    case 2
    then show ?case
      by (metis Union.hyps(2,4) min_le_iff_disj ooomon.simps(5) wm.simps(5))
  }
next
  case (Since \<alpha> I \<beta>)
  {
    case 1
    then show ?case
      by auto  (meson Since.hyps(1,3) dual_order.trans extend_pinput_ooolower_leq
          extend_pinput_oooupper_leq)
  next
    case 2 
    with Since[where v="v"] show ?case
      apply (auto)
      subgoal for j
        apply (cases "ooomon \<pi> v j \<beta>")
         apply auto
         apply (drule spec)
         apply (drule mp)
          apply assumption
         apply auto
        subgoal for \<tau> \<tau>'
          apply (rule ccontr)
          apply (simp add: not_le)
          by (smt (verit, del_insts) extend_pinput_ooolower_eq
              extend_pinput_oooupper_eq le_trans linorder_not_less
              wm_wm_pred)
        subgoal
          apply (rule ccontr)
          apply (simp add: not_le)
          apply (smt (verit, del_insts) extend_pinput_ooolower_eq
              extend_pinput_oooupper_eq le_trans linorder_not_less
              wm_wm_pred)
          done
        apply (metis greaterThanAtMost_iff linorder_not_le   min.strict_boundedE min_absorb2)
        apply (meson le_trans min.cobounded2)
        done
      done
  }
next
  case (Until \<alpha> I \<beta>)
  {
    case 1
    then show ?case
      by auto (meson Until.hyps(1,3) dual_order.trans extend_pinput_ooolower_leq
          extend_pinput_oooupper_leq)
  next
    case 2
    show ?case
    proof (rule ccontr)
      assume not_wm: "\<not> wm \<pi> (Until \<alpha> I \<beta>) \<le> i"
      hence i_less_wm: "i < wm \<pi> (Until \<alpha> I \<beta>)" by simp
      have i_less_pred: "i < wm_pred \<pi>"
        using i_less_wm wm_wm_pred[of \<pi> "Until \<alpha> I \<beta>"] by (meson order_less_le_trans)
      have i_eqs:
        "ooolower \<pi>' i = ooolower \<pi> i"
        "oooupper \<pi>' i = oooupper \<pi> i"
        using assms i_less_pred extend_pinput_ooolower_eq extend_pinput_oooupper_eq by blast+
      let ?X = "{i. \<forall>k. k < wm_pred \<pi> \<and> k < min (wm \<pi> \<alpha>) (wm \<pi> \<beta>) \<longrightarrow> oooupper \<pi> i + right I \<ge> the (ooo\<tau> \<pi> k)}"
      have "i < \<Sqinter> ?X" using i_less_wm by simp
      hence "i \<notin> ?X" using order.strict_iff_not wellorder_Inf_le1 by meson
      then obtain k where k:
        "k < wm_pred \<pi>"
        "k \<le> min (wm \<pi> \<alpha>) (wm \<pi> \<beta>)"
        "oooupper \<pi> i + right I < the (ooo\<tau> \<pi> k)"
        by auto
      then obtain tk where tk: "ooo\<tau> \<pi> k = Some tk"
        using nonzero_wm_pred_ooo\<tau> by blast
      have tk': "ooo\<tau> \<pi>' k = Some tk"
        using assms tk extend_pinput_ooo\<tau>_Some by blast
      obtain j where j:
        "j \<ge> i"
        "\<forall>\<tau> \<tau>'. ooolower \<pi>' i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> oooupper \<pi>' i \<longrightarrow> ooolower \<pi>' j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> oooupper \<pi>' j \<longrightarrow> mem (\<tau>' - \<tau>) I"
        "ooomon \<pi>' v j \<beta>"
        "\<forall>m\<in>{i..<j}. ooomon \<pi>' v m \<alpha>"
        using 2(1) by auto
      have j_less_k: "j < k"
      proof (rule ccontr)
        assume "\<not> j < k"
        hence k_le_j: "k \<le> j" by simp
        have tk_le_lower_j: "tk \<le> ooolower \<pi>' j"
        proof (cases "k < j")
          case True
          with tk' show ?thesis by (metis ooolower_ge)
        next
          case False
          with k_le_j have "k = j" by simp
          with tk' show ?thesis by (simp add: ooo\<tau>_Some_eq_ooolower)
        qed
        have not_mem: "\<not> mem (ooolower \<pi>' j - ooolower \<pi>' i) I"
        proof
          assume mem: "mem (ooolower \<pi>' j - ooolower \<pi>' i) I"
          have lower_i_le_lower_j: "ooolower \<pi>' i \<le> ooolower \<pi>' j"
          proof -
            have "enat (ooolower \<pi>' i) \<le> oooupper \<pi> i"
              using i_eqs(2) ooolower_le_oooupper[of \<pi>' i] by simp
            also have "... \<le> oooupper \<pi> i + right I" by simp
            also have "... < enat tk" using k(3) tk by simp
            also have "... \<le> enat (ooolower \<pi>' j)" using tk_le_lower_j by simp
            finally show ?thesis by simp
          qed
          have "enat (ooolower \<pi>' j - ooolower \<pi>' i) \<le> right I"
            using mem by auto
          with lower_i_le_lower_j have "enat (ooolower \<pi>' j) \<le> enat (ooolower \<pi>' i) + right I"
            by (simp add: enat_flip)
          also have "... \<le> oooupper \<pi> i + right I"
            using i_eqs(2) ooolower_le_oooupper[of \<pi>' i] by simp
          finally have upper: "enat (ooolower \<pi>' j) \<le> oooupper \<pi> i + right I" .
          have "oooupper \<pi> i + right I < enat tk" using k(3) tk by simp
          moreover have "enat tk \<le> enat (ooolower \<pi>' j)" using tk_le_lower_j by simp
          ultimately have "oooupper \<pi> i + right I < enat (ooolower \<pi>' j)" by (meson dual_order.strict_trans1)
          with upper show False by simp
        qed
        have mem: "mem (ooolower \<pi>' j - ooolower \<pi>' i) I"
          using j(2)[rule_format, of "ooolower \<pi>' i" "ooolower \<pi>' j"] ooolower_le_oooupper[of \<pi>' i] ooolower_le_oooupper[of \<pi>' j]
          by blast
        from not_mem mem show False by contradiction
      qed
      have j_less_wm_beta: "j < wm \<pi> \<beta>"
        using j_less_k k(2) by auto
      have beta_old: "ooomon \<pi> v j \<beta>"
      proof (rule ccontr)
        assume "\<not> ooomon \<pi> v j \<beta>"
        from Until.hyps(4)[of v j, OF j(3) this] j_less_wm_beta show False by (simp add: assms)
      qed
      have alpha_old: "\<forall>m\<in>{i..<j}. ooomon \<pi> v m \<alpha>"
      proof
        fix m
        assume m: "m \<in> {i..<j}"
        have m_old': "ooomon \<pi>' v m \<alpha>" using j(4) m by auto
        show "ooomon \<pi> v m \<alpha>"
        proof (rule ccontr)
          assume m_not_old: "\<not> ooomon \<pi> v m \<alpha>"
          have "m < wm \<pi> \<alpha>"
            using m j_less_k k(2) by auto
          from Until.hyps(2)[of v m, OF m_old' m_not_old] this show False by (simp add: assms)
        qed
      qed
      have j_less_pred: "j < wm_pred \<pi>"
        using j_less_k k(1) by auto
      have j_eqs:
        "ooolower \<pi>' j = ooolower \<pi> j"
        "oooupper \<pi>' j = oooupper \<pi> j"
        using assms j_less_pred extend_pinput_ooolower_eq extend_pinput_oooupper_eq by blast+
      have time_old:
        "\<forall>\<tau> \<tau>'. ooolower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> oooupper \<pi> i \<longrightarrow> ooolower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> oooupper \<pi> j \<longrightarrow> mem (\<tau>' - \<tau>) I"
        using j(2) i_eqs j_eqs by simp
      hence "ooomon \<pi> v i (Until \<alpha> I \<beta>)"
        using j(1) beta_old alpha_old by auto
      with 2(2) show False by contradiction
    qed
  }
next
  case (NegUntil \<alpha> I \<beta>)
  {
    case 1
    then show ?case
      by auto (smt (verit, best) NegUntil.hyps(2,3) dual_order.trans
          extend_pinput_ooolower_leq extend_pinput_oooupper_leq extend_pinput_wm
          nat_less_le nle_le)
  next
    case 2
    show ?case
    proof (rule ccontr)
      assume not_wm: "\<not> wm \<pi> (NegUntil \<alpha> I \<beta>) \<le> i"
      hence i_less_wm: "i < wm \<pi> (NegUntil \<alpha> I \<beta>)" by simp
      have i_less_pred: "i < wm_pred \<pi>"
        using i_less_wm wm_wm_pred[of \<pi> "NegUntil \<alpha> I \<beta>"] by (meson order_less_le_trans)
      have i_eqs:
        "ooolower \<pi>' i = ooolower \<pi> i"
        "oooupper \<pi>' i = oooupper \<pi> i"
        using assms i_less_pred extend_pinput_ooolower_eq extend_pinput_oooupper_eq by blast+
      let ?X = "{i. \<forall>k. k < wm_pred \<pi> \<and> k < min (wm \<pi> \<alpha>) (wm \<pi> \<beta>) \<longrightarrow> oooupper \<pi> i + right I \<ge> the (ooo\<tau> \<pi> k)}"
      have "i < \<Sqinter> ?X" using i_less_wm by simp
      hence "i \<notin> ?X" using order.strict_iff_not wellorder_Inf_le1 by meson
      then obtain k where k:
        "k < wm_pred \<pi>"
        "k \<le> min (wm \<pi> \<alpha>) (wm \<pi> \<beta>)"
        "oooupper \<pi> i + right I < the (ooo\<tau> \<pi> k)"
        by auto
      then obtain tk where tk: "ooo\<tau> \<pi> k = Some tk"
        using nonzero_wm_pred_ooo\<tau> by blast
      have tk': "ooo\<tau> \<pi>' k = Some tk"
        using assms tk extend_pinput_ooo\<tau>_Some by blast
      obtain j where j:
        "j \<ge> i"
        "\<forall>\<tau> \<tau>'. ooolower \<pi>' i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> oooupper \<pi>' i \<longrightarrow> ooolower \<pi>' j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> oooupper \<pi>' j \<longrightarrow> mem (\<tau>' - \<tau>) I"
        "ooomon \<pi>' v j \<beta>"
        "\<forall>m\<in>{i..<j}. \<not> ooomon \<pi>' v m \<alpha>"
        using 2(1) by auto
      have j_less_k: "j < k"
      proof (rule ccontr)
        assume "\<not> j < k"
        hence k_le_j: "k \<le> j" by simp
        have tk_le_lower_j: "tk \<le> ooolower \<pi>' j"
        proof (cases "k < j")
          case True
          with tk' show ?thesis by (metis ooolower_ge)
        next
          case False
          with k_le_j have "k = j" by simp
          with tk' show ?thesis by (simp add: ooo\<tau>_Some_eq_ooolower)
        qed
        have not_mem: "\<not> mem (ooolower \<pi>' j - ooolower \<pi>' i) I"
        proof
          assume mem: "mem (ooolower \<pi>' j - ooolower \<pi>' i) I"
          have lower_i_le_lower_j: "ooolower \<pi>' i \<le> ooolower \<pi>' j"
          proof -
            have "enat (ooolower \<pi>' i) \<le> oooupper \<pi> i"
              using i_eqs(2) ooolower_le_oooupper[of \<pi>' i] by simp
            also have "... \<le> oooupper \<pi> i + right I" by simp
            also have "... < enat tk" using k(3) tk by simp
            also have "... \<le> enat (ooolower \<pi>' j)" using tk_le_lower_j by simp
            finally show ?thesis by simp
          qed
          have "enat (ooolower \<pi>' j - ooolower \<pi>' i) \<le> right I"
            using mem by auto
          with lower_i_le_lower_j have "enat (ooolower \<pi>' j) \<le> enat (ooolower \<pi>' i) + right I"
            by (simp add: enat_flip)
          also have "... \<le> oooupper \<pi> i + right I"
            using i_eqs(2) ooolower_le_oooupper[of \<pi>' i] by simp
          finally have upper: "enat (ooolower \<pi>' j) \<le> oooupper \<pi> i + right I" .
          have "oooupper \<pi> i + right I < enat tk" using k(3) tk by simp
          moreover have "enat tk \<le> enat (ooolower \<pi>' j)" using tk_le_lower_j by simp
          ultimately have "oooupper \<pi> i + right I < enat (ooolower \<pi>' j)" by (meson dual_order.strict_trans1)
          with upper show False by simp
        qed
        have mem: "mem (ooolower \<pi>' j - ooolower \<pi>' i) I"
          using j(2)[rule_format, of "ooolower \<pi>' i" "ooolower \<pi>' j"] ooolower_le_oooupper[of \<pi>' i] ooolower_le_oooupper[of \<pi>' j]
          by blast
        from not_mem mem show False by contradiction
      qed
      have j_less_wm_beta: "j < wm \<pi> \<beta>"
        using j_less_k k(2) by auto
      have beta_old: "ooomon \<pi> v j \<beta>"
      proof (rule ccontr)
        assume "\<not> ooomon \<pi> v j \<beta>"
        from NegUntil.hyps(4)[of v j, OF j(3) this] j_less_wm_beta show False by (simp add: assms)
      qed
      have alpha_old: "\<forall>m\<in>{i..<j}. m < wm \<pi> \<alpha> \<and> \<not> ooomon \<pi> v m \<alpha>"
      proof
        fix m
        assume m: "m \<in> {i..<j}"
        have mw: "m < wm \<pi> \<alpha>"
          using m j_less_k k(2) by auto
        have m_old': "\<not> ooomon \<pi>' v m \<alpha>" using j(4) m by auto
        have mna: "\<not> ooomon \<pi> v m \<alpha>"
        proof
          assume m\<alpha>: "ooomon \<pi> v m \<alpha>"
          from NegUntil.hyps(1)[OF m\<alpha>] m_old' show False by (simp add: assms)
        qed
        from mw mna show "m < wm \<pi> \<alpha> \<and> \<not> ooomon \<pi> v m \<alpha>" ..
      qed
      have j_less_pred: "j < wm_pred \<pi>"
        using j_less_k k(1) by auto
      have j_eqs:
        "ooolower \<pi>' j = ooolower \<pi> j"
        "oooupper \<pi>' j = oooupper \<pi> j"
        using assms j_less_pred extend_pinput_ooolower_eq extend_pinput_oooupper_eq by blast+
      have time_old:
        "\<forall>\<tau> \<tau>'. ooolower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> oooupper \<pi> i \<longrightarrow> ooolower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> oooupper \<pi> j \<longrightarrow> mem (\<tau>' - \<tau>) I"
        using j(2) i_eqs j_eqs by simp
      hence "ooomon \<pi> v i (NegUntil \<alpha> I \<beta>)"
        using j(1) beta_old alpha_old by auto
      with 2(2) show False by contradiction
    qed
  }
next
  case (Prev I \<beta>)
  {
    case 1
    show ?case
    proof (cases i)
      case 0
      then show ?thesis using 1 by simp
    next
      case (Suc j)
      have tc: "\<forall>\<tau> \<tau>'. ooolower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> oooupper \<pi> i \<longrightarrow> ooolower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> oooupper \<pi> j \<longrightarrow> mem (\<tau> - \<tau>') I"
       and b: "ooomon \<pi> v j \<beta>" using 1 Suc by auto
      have tc': "\<forall>\<tau> \<tau>'. ooolower \<pi>' i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> oooupper \<pi>' i \<longrightarrow> ooolower \<pi>' j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> oooupper \<pi>' j \<longrightarrow> mem (\<tau> - \<tau>') I"
        using tc by (meson assms dual_order.trans extend_pinput_ooolower_leq extend_pinput_oooupper_leq)
      have b': "ooomon \<pi>' v j \<beta>" using Prev.hyps(1) b assms by blast
      show ?thesis using Suc tc' b' by auto
    qed
  next
    case 2
    show ?case
    proof (rule ccontr)
      assume "\<not> wm \<pi> (Prev I \<beta>) \<le> i"
      hence i_lt: "i < wm \<pi> \<beta>" by simp
      obtain j where ij: "i = Suc j" using 2(1) by (cases i) auto
      have tc2: "\<forall>\<tau> \<tau>'. ooolower \<pi>' i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> oooupper \<pi>' i \<longrightarrow> ooolower \<pi>' j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> oooupper \<pi>' j \<longrightarrow> mem (\<tau> - \<tau>') I"
       and b3: "ooomon \<pi>' v j \<beta>" using 2(1) ij by auto
      have j_lt: "j < wm \<pi> \<beta>" using i_lt ij by simp
      have i_pred: "i < wm_pred \<pi>" using i_lt wm_wm_pred[of \<pi> \<beta>] by (meson order_less_le_trans)
      have j_pred: "j < wm_pred \<pi>" using j_lt wm_wm_pred[of \<pi> \<beta>] by (meson order_less_le_trans)
      have beta_old: "ooomon \<pi> v j \<beta>"
      proof (rule ccontr)
        assume na: "\<not> ooomon \<pi> v j \<beta>"
        from Prev.hyps(2)[of v j, OF b3 na] j_lt show False by (simp add: assms)
      qed
      have i_eqs: "ooolower \<pi>' i = ooolower \<pi> i" "oooupper \<pi>' i = oooupper \<pi> i"
        using assms i_pred extend_pinput_ooolower_eq extend_pinput_oooupper_eq by blast+
      have j_eqs: "ooolower \<pi>' j = ooolower \<pi> j" "oooupper \<pi>' j = oooupper \<pi> j"
        using assms j_pred extend_pinput_ooolower_eq extend_pinput_oooupper_eq by blast+
      have time_old:
        "\<forall>\<tau> \<tau>'. ooolower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> oooupper \<pi> i \<longrightarrow> ooolower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> oooupper \<pi> j \<longrightarrow> mem (\<tau> - \<tau>') I"
        using tc2 i_eqs j_eqs by simp
      have "ooomon \<pi> v i (Prev I \<beta>)"
        using ij time_old beta_old by auto
      with 2(2) show False by contradiction
    qed
  }
next
  case (NegSince \<alpha> I \<beta>)
  {
    case 1
    then show ?case
      by auto (smt (verit) NegSince.hyps(2,3) dual_order.trans
          extend_pinput_ooolower_leq extend_pinput_oooupper_leq extend_pinput_wm
          nat_less_le nle_le)
  next
    case 2 
    with NegSince[where v="v"] show ?case
      apply (auto)
      subgoal for j
        apply (cases "ooomon \<pi> v j \<beta>")
         apply auto
         apply (drule spec)
         apply (drule mp)
          apply assumption
         apply auto
        subgoal for \<tau> \<tau>'
          apply (rule ccontr)
          apply (simp add: not_le)
          by (smt (verit, del_insts) extend_pinput_ooolower_eq
              extend_pinput_oooupper_eq le_trans linorder_not_less
              wm_wm_pred)
        subgoal
          apply (rule ccontr)
          apply (simp add: not_le)
          apply (smt (verit, del_insts) extend_pinput_ooolower_eq
              extend_pinput_oooupper_eq le_trans linorder_not_less
              wm_wm_pred)
          done
        apply (metis linorder_not_le min.strict_boundedE min_absorb2)
        done
      done
  }
next
  case (Next I \<beta>)
  {
    case 1
    then have tc: "\<forall>\<tau> \<tau>'. ooolower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> oooupper \<pi> i \<longrightarrow> ooolower \<pi> (Suc i) \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> oooupper \<pi> (Suc i) \<longrightarrow> mem (\<tau>' - \<tau>) I"
      and b: "ooomon \<pi> v (Suc i) \<beta>" by auto
    have tc': "\<forall>\<tau> \<tau>'. ooolower \<pi>' i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> oooupper \<pi>' i \<longrightarrow> ooolower \<pi>' (Suc i) \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> oooupper \<pi>' (Suc i) \<longrightarrow> mem (\<tau>' - \<tau>) I"
      using tc by (meson assms dual_order.trans extend_pinput_ooolower_leq extend_pinput_oooupper_leq)
    have b': "ooomon \<pi>' v (Suc i) \<beta>" using Next.hyps(1) b assms by blast
    show ?case using tc' b' by auto
  next
    case 2
    show ?case
    proof (rule ccontr)
      assume not_wm: "\<not> wm \<pi> (Next I \<beta>) \<le> i"
      hence i_less_wm: "i < wm \<pi> (Next I \<beta>)" by simp
      have i_less_pred: "i < wm_pred \<pi>"
        using i_less_wm wm_wm_pred[of \<pi> "Next I \<beta>"] by (meson order_less_le_trans)
      have i_eqs:
        "ooolower \<pi>' i = ooolower \<pi> i"
        "oooupper \<pi>' i = oooupper \<pi> i"
        using assms i_less_pred extend_pinput_ooolower_eq extend_pinput_oooupper_eq by blast+
      have iw: "i < wm \<pi> \<beta> - 1" using i_less_wm by simp
      have siw: "Suc i < wm \<pi> \<beta>" using iw by linarith
      have sip: "Suc i < wm_pred \<pi>"
        using siw wm_wm_pred[of \<pi> \<beta>] by (meson order_less_le_trans)
      have tc2: "\<forall>\<tau> \<tau>'. ooolower \<pi>' i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> oooupper \<pi>' i \<longrightarrow> ooolower \<pi>' (Suc i) \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> oooupper \<pi>' (Suc i) \<longrightarrow> mem (\<tau>' - \<tau>) I"
       and b3: "ooomon \<pi>' v (Suc i) \<beta>" using 2(1) by auto
      have beta_old: "ooomon \<pi> v (Suc i) \<beta>"
      proof (rule ccontr)
        assume "\<not> ooomon \<pi> v (Suc i) \<beta>"
        from Next.hyps(2)[of v "Suc i", OF b3 this] siw show False by (simp add: assms)
      qed
      have j_eqs:
        "ooolower \<pi>' (Suc i) = ooolower \<pi> (Suc i)"
        "oooupper \<pi>' (Suc i) = oooupper \<pi> (Suc i)"
        using assms sip extend_pinput_ooolower_eq extend_pinput_oooupper_eq by blast+
      have time_old:
        "\<forall>\<tau> \<tau>'. ooolower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> oooupper \<pi> i \<longrightarrow> ooolower \<pi> (Suc i) \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> oooupper \<pi> (Suc i) \<longrightarrow> mem (\<tau>' - \<tau>) I"
        using tc2 i_eqs j_eqs by simp
      hence "ooomon \<pi> v i (Next I \<beta>)"
        using beta_old by auto
      with 2(2) show False by contradiction
    qed
  }
next case (Equality t1 t2)
  {
    case 1
    then show ?case 
      using extend_pinput_ooo\<tau>_Some by fastforce
  next
    case 2
    show ?case  using "2.prems"(1,2) linorder_not_less nonzero_wm_pred_ooo\<tau>
      by fastforce
  }
qed fastforce+

definition shift_fvs :: "nat list \<Rightarrow> nat list" where
  "shift_fvs xs = map (\<lambda>x. x - 1) (filter (\<lambda>x. 0 < x) xs)"

lemma shift_fvs_Nil[simp]: "shift_fvs [] = []"
  by (simp add: shift_fvs_def)
lemma shift_fvs_single[simp]: "shift_fvs [x] = (if 0 < x then [x - 1] else [])"
  by (simp add: shift_fvs_def)
lemma shift_fvs_append[simp]: "shift_fvs (xs @ ys) = shift_fvs xs @ shift_fvs ys"
  by (simp add: shift_fvs_def)
lemma shift_fvs_rev[simp]: "shift_fvs (rev xs) = rev (shift_fvs xs)"
  by (simp add: shift_fvs_def rev_map rev_filter)
lemma shift_fvs_concat: "shift_fvs (concat xss) = concat (map shift_fvs xss)"
  apply (simp add: shift_fvs_def filter_concat map_concat o_def)
  by (metis One_nat_def shift_fvs_def)
lemma in_set_shift_fvs_pos: "0 < x \<Longrightarrow> ((x - 1) \<in> set (shift_fvs xs)) = (x \<in> set xs)"
  by (auto simp: shift_fvs_def image_iff) (metis Suc_pred)

lemma shift_fvs_insert:
  "shift_fvs (List.insert x xs)
   = (if 0 < x then List.insert (x - 1) (shift_fvs xs) else shift_fvs xs)"
  apply (auto simp: List.insert_def shift_fvs_def in_set_shift_fvs_pos)
  using Suc_pred by fastforce

lemma shift_fvs_union[simp]:
  "shift_fvs (List.union xs ys) = List.union (shift_fvs xs) (shift_fvs ys)"
  apply (induct xs arbitrary: ys)
  apply (simp_all add: List.union_def shift_fvs_insert shift_fvs_def)
  using One_nat_def shift_fvs_def shift_fvs_insert by presburger

lemma shift_fvs_sane_union[simp]:
  "shift_fvs (sane_union xs ys) = sane_union (shift_fvs xs) (shift_fvs ys)"
  by (simp add: sane_union_def)

lemma shift_fvs_remdups: "shift_fvs (remdups xs) = remdups (shift_fvs xs)"
  unfolding shift_fvs_def
  apply (auto simp: remdups_filter[symmetric] map_remdups_inj inj_on_def)
  by (smt (verit) Suc_pred inj_on_def map_remdups_inj mem_Collect_eq set_filter)

lemma shift_fvs_sane_remdups[simp]:
  "shift_fvs (sane_remdups xs) = sane_remdups (shift_fvs xs)"
  by (simp add: sane_remdups_def shift_fvs_remdups)

lemma fvi_trm_Suc: "fvi_trm (Suc b) t = shift_fvs (fvi_trm b t)"
  by (induct t) (auto simp: Suc_le_eq)

lemma fvi_tra_Suc: "fvi_tra (Suc b) \<alpha> = shift_fvs (fvi_tra b \<alpha>)"
  by (induct \<alpha> arbitrary: b)
     (auto simp: fvi_trm_Suc shift_fvs_concat o_def cong: map_cong)

lemma fv_tra_Exists_shift:
  "fv_tra (Exists \<alpha>) = map (\<lambda>x. x - 1) (filter (\<lambda>x. 0 < x) (fv_tra \<alpha>))"
  using fvi_tra_Suc[of 0 \<alpha>] by (simp add: fv_tra_def shift_fvs_def)


lemma exists_tuple:
  "perm_tuple (fv_tra \<alpha>) (filter (\<lambda>x. 0 < x) (fv_tra \<alpha>)) (map (the \<circ> w) (fv_tra \<alpha>))
   = map (the \<circ> (\<lambda>n. w (Suc n))) (fv_tra (Exists \<alpha>))"
proof -
  have "perm_tuple (fv_tra \<alpha>) (filter (\<lambda>x. 0 < x) (fv_tra \<alpha>)) (map (the \<circ> w) (fv_tra \<alpha>))
      = map (the \<circ> w) (filter (\<lambda>x. 0 < x) (fv_tra \<alpha>))"
      by (simp add: perm_tuple_def comp_def)
  also have "\<dots> = map (the \<circ> (\<lambda>n. w (Suc n))) (fv_tra (Exists \<alpha>))"
    unfolding fv_tra_Exists_shift map_map
    by (intro map_cong[OF refl]) (auto simp: comp_def)
  finally show ?thesis .
qed

lemma card_FV_tra_Exists: "card (FV_tra (Exists \<alpha>)) = length (filter (\<lambda>x. x \<noteq> 0) (fv_tra \<alpha>))"
  using distinct_card[OF distinct_fv_tra, of "Exists \<alpha>"] by (simp add: fv_tra_Exists_shift)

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

lemma oooTsInterval_cong:
  assumes tau: "\<And>k. ooo\<tau> \<pi>' k = ooo\<tau> \<pi> k"
  shows "oooTsInterval \<pi>' j = oooTsInterval \<pi> j"
proof -
  have lo: "ooolower \<pi>' j = ooolower \<pi> j"
    unfolding ooolower_def using tau by (simp cong: image_cong)
  have seteq: "Option.these (ooo\<tau> \<pi>' ` {x. j \<le> x \<and> x < ooolength \<pi>'}) = Option.these (ooo\<tau> \<pi> ` {x. j \<le> x \<and> x < ooolength \<pi>})"
  proof (intro equalityI subsetI)
    fix u assume "u \<in> Option.these (ooo\<tau> \<pi>' ` {x. j \<le> x \<and> x < ooolength \<pi>'})"
    then obtain x where x: "j \<le> x" "x < ooolength \<pi>'" "ooo\<tau> \<pi>' x = Some u" by (auto simp: Option.these_def)
    have "ooo\<tau> \<pi> x = Some u" using x(3) tau by simp
    moreover have "x < ooolength \<pi>" using calculation ooo\<tau>_beyond by (metis linorder_not_less option.distinct(1))
    ultimately show "u \<in> Option.these (ooo\<tau> \<pi> ` {x. j \<le> x \<and> x < ooolength \<pi>})" using x(1) by (auto simp: Option.these_def image_iff)
  next
    fix u assume "u \<in> Option.these (ooo\<tau> \<pi> ` {x. j \<le> x \<and> x < ooolength \<pi>})"
    then obtain x where x: "j \<le> x" "x < ooolength \<pi>" "ooo\<tau> \<pi> x = Some u" by (auto simp: Option.these_def)
    have "ooo\<tau> \<pi>' x = Some u" using x(3) tau by simp
    moreover have "x < ooolength \<pi>'" using calculation ooo\<tau>_beyond by (metis linorder_not_less option.distinct(1))
    ultimately show "u \<in> Option.these (ooo\<tau> \<pi>' ` {x. j \<le> x \<and> x < ooolength \<pi>'})" using x(1) by (auto simp: Option.these_def image_iff)
  qed
  have up: "oooupper \<pi>' j = oooupper \<pi> j" unfolding oooupper_def seteq ..
  show ?thesis unfolding oooTsInterval_def lo up ..
qed


lemma obs_reflects_cong:
  assumes refl: "obs_reflects_trace \<pi> obs" and tau: "\<And>k. ooo\<tau> \<pi>' k = ooo\<tau> \<pi> k"
  shows "obs_reflects_trace \<pi>' obs"
  using refl oooTsInterval_cong[OF tau] unfolding obs_reflects_trace_def 
  by (metis tau)

lemma obs_reflects_Val:
  "obs_reflects_trace \<pi> obs \<Longrightarrow> extend_pinput (pinput.Val p i v) \<pi> = Some \<pi>' \<Longrightarrow> obs_reflects_trace \<pi>' obs"
  by (erule obs_reflects_cong) (rule extend_pinput_Val_ooo\<tau>')

lemma obs_reflects_Adv:
  "obs_reflects_trace \<pi> obs \<Longrightarrow> extend_pinput (pinput.Adv j) \<pi> = Some \<pi>' \<Longrightarrow> obs_reflects_trace \<pi>' obs"
  by (erule obs_reflects_cong) (rule extend_pinput_Adv_ooo\<tau>')

lemma obs_reflects_TS_conditions:
  assumes refl: "obs_reflects_trace \<pi> obs" and wfobs: "wf_obs_seq obs"
      and ext: "extend_pinput (pinput.TS tp t) \<pi> = Some \<pi>'"
  shows "(\<forall>u. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp u)
       \<and> fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> t
       \<and> enat t \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
proof -
  have B: "\<And>k u. find (inside_tp k) obs = Some (Literal k u) \<Longrightarrow> ooo\<tau> \<pi> k = Some u"
    and C: "\<And>k. approximate_ts k obs = oooTsInterval \<pi> k"
    using refl unfolding obs_reflects_trace_def by blast+
  have vnone: "ooo\<tau> \<pi> tp = None" and vlo: "ooolower \<pi> tp \<le> t" and vhi: "enat t \<le> oooupper \<pi> tp"
    using extend_pinput_TS_validD[OF ext] by blast+
  have idx: "obs ! (find_index_obs tp compare_tp obs) = obs_cover tp obs" by (rule find_index_obs_cover[OF wfobs])
  have cvm: "obs_cover tp obs \<in> set obs" and cvi: "inside_tp tp (obs_cover tp obs)"
    using obs_cover_mem_inside[OF wfobs] by auto
  have cvr: "to_ts_range (obs_cover tp obs) = (ooolower \<pi> tp, oooupper \<pi> tp)"
    using approximate_ts_cover[OF wfobs cvi cvm] C[of tp] by (simp add: oooTsInterval_def)
  have notlit: "\<forall>u. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp u"
  proof (intro allI notI)
    fix u assume "obs ! (find_index_obs tp compare_tp obs) = Literal tp u"
    hence "obs_cover tp obs = Literal tp u" using idx by simp
    hence "find (inside_tp tp) obs = Some (Literal tp u)" using wf_obs_seq_find[OF wfobs] by simp
    hence "ooo\<tau> \<pi> tp = Some u" by (rule B)
    thus False using vnone by simp
  qed
  have tslo: "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> t" using idx cvr vlo by simp
  have tshi: "enat t \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))" using idx cvr vhi by simp
  show ?thesis using notlit tslo tshi by blast
qed

lemma obs_reflects_TS:
  assumes refl: "obs_reflects_trace \<pi> obs" and wfobs: "wf_obs_seq obs"
      and ext: "extend_pinput (pinput.TS tp t) \<pi> = Some \<pi>'"
  shows "obs_reflects_trace \<pi>' (insert_into_obsseq tp t obs)"
proof -
  let ?cv = "obs_cover tp obs"
  let ?obs' = "insert_into_obsseq tp t obs"
  have A: "\<And>k u. ooo\<tau> \<pi> k = Some u \<Longrightarrow> find (inside_tp k) obs = Some (Literal k u)"
    and B: "\<And>k u. find (inside_tp k) obs = Some (Literal k u) \<Longrightarrow> ooo\<tau> \<pi> k = Some u"
    and C: "\<And>k. approximate_ts k obs = oooTsInterval \<pi> k"
    using refl unfolding obs_reflects_trace_def by blast+
  have vnone: "ooo\<tau> \<pi> tp = None" and vlo: "ooolower \<pi> tp \<le> t" and vhi: "enat t \<le> oooupper \<pi> tp"
    using extend_pinput_TS_validD[OF ext] by blast+
  have nl: "\<And>u. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp u"
    and lo: "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> t"
    and hi: "enat t \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
    using obs_reflects_TS_conditions[OF refl wfobs ext] by blast+
  have idx: "obs ! (find_index_obs tp compare_tp obs) = ?cv" by (rule find_index_obs_cover[OF wfobs])
  have cvm: "?cv \<in> set obs" and cvi: "inside_tp tp ?cv" using obs_cover_mem_inside[OF wfobs] by auto
  have cvr: "to_ts_range ?cv = (ooolower \<pi> tp, oooupper \<pi> tp)"
    using approximate_ts_cover[OF wfobs cvi cvm] C[of tp] by (simp add: oooTsInterval_def)
  have tau: "\<And>m. ooo\<tau> \<pi>' m = (if m = tp then Some t else ooo\<tau> \<pi> m)" using extend_pinput_TS_ooo\<tau>'[OF ext] .
  have wlo: "\<And>m. ooolower \<pi>' m = (if tp \<le> m then max (ooolower \<pi> m) t else ooolower \<pi> m)"
    using extend_TS_ooolower[OF ext] .
  have wup: "\<And>m. oooupper \<pi>' m = (if m \<le> tp then min (oooupper \<pi> m) (enat t) else oooupper \<pi> m)"
    using extend_TS_oooupper[OF ext] .
  have A': "\<And>k u. ooo\<tau> \<pi>' k = Some u \<Longrightarrow> find (inside_tp k) ?obs' = Some (Literal k u)"
  proof -
    fix k u assume ku: "ooo\<tau> \<pi>' k = Some u"
    show "find (inside_tp k) ?obs' = Some (Literal k u)"
    proof (cases "k = tp")
      case True
      have "u = t" using ku tau True by simp
      thus ?thesis using insert_cover_at[OF wfobs nl lo hi] True by simp
    next
      case False
      have old: "ooo\<tau> \<pi> k = Some u" using ku tau False by simp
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
  have B': "\<And>k u. find (inside_tp k) ?obs' = Some (Literal k u) \<Longrightarrow> ooo\<tau> \<pi>' k = Some u"
  proof -
    fix k u assume F: "find (inside_tp k) ?obs' = Some (Literal k u)"
    show "ooo\<tau> \<pi>' k = Some u"
    proof (cases "k = tp")
      case True
      have "Some (Literal tp t) = Some (Literal k u)" using insert_cover_at[OF wfobs nl lo hi] F True by simp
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
        hence "ooo\<tau> \<pi> k = Some u" by (rule B)
        thus ?thesis using tau False by simp
      qed
    qed
  qed
  have C': "\<And>k. approximate_ts k ?obs' = oooTsInterval \<pi>' k"
  proof -
    fix k
    show "approximate_ts k ?obs' = oooTsInterval \<pi>' k"
    proof (cases "k = tp")
      case True
      have "find (inside_tp tp) ?obs' = Some (Literal tp t)" by (rule insert_cover_at[OF wfobs nl lo hi])
      hence l: "approximate_ts tp ?obs' = (t, enat t)"
        by (simp add: approximate_ts_def del: inside_tp.simps)
      have rlo: "ooolower \<pi>' tp = t" using wlo[of tp] vlo by (simp add: max_absorb2)
      have rup: "oooupper \<pi>' tp = enat t" using wup[of tp] vhi by (simp add: min_absorb2)
      have r: "oooTsInterval \<pi>' tp = (t, enat t)" unfolding oooTsInterval_def rlo rup ..
      show ?thesis using l r True by simp
    next
      case kne: False
      show ?thesis
      proof (cases "inside_tp k ?cv")
        case ik: True
        have samewin: "ooolower \<pi> k = ooolower \<pi> tp \<and> oooupper \<pi> k = oooupper \<pi> tp"
          using approximate_ts_cover[OF wfobs ik cvm] C[of k] cvr by (simp add: oooTsInterval_def)
        show ?thesis
        proof (cases "k < tp")
          case True
          have "find (inside_tp k) ?obs' = Some (Interval (obs_start ?cv) (fst (to_ts_range ?cv)) (tp - 1) t)"
            by (rule insert_cover_inside_lt[OF wfobs nl lo hi ik True])
          hence l: "approximate_ts k ?obs' = (fst (to_ts_range ?cv), enat t)" by (simp add: approximate_ts_def del: inside_tp.simps)
          have lo'': "ooolower \<pi>' k = ooolower \<pi> k" using wlo True by simp
          have kle: "k \<le> tp" using True by simp
          have up'': "oooupper \<pi>' k = enat t"
            using wup[of k] kle samewin vhi by (simp add: min_absorb2)
          show ?thesis using l lo'' up'' samewin cvr by (simp add: oooTsInterval_def)
        next
          case fls: False
          have kgt: "tp < k" using fls kne by simp
          have l: "approximate_ts k ?obs' = (t, snd (to_ts_range ?cv))"
            using insert_cover_inside_gt[OF wfobs nl lo hi ik kgt] by blast
          have kge: "tp \<le> k" using kgt by simp
          have lo'': "ooolower \<pi>' k = t"
            using wlo[of k] kge samewin vlo by (simp add: max_absorb2)
          have up'': "oooupper \<pi>' k = oooupper \<pi> k" using wup kgt by simp
          show ?thesis using l lo'' up'' samewin cvr by (simp add: oooTsInterval_def)
        qed
      next
        case nik: False
        have same: "approximate_ts k ?obs' = approximate_ts k obs"
          using insert_cover_preserve[OF wfobs nl lo hi nik] by (simp add: approximate_ts_def del: inside_tp.simps)
        let ?ck = "obs_cover k obs"
        have ckm: "?ck \<in> set obs" and cki: "inside_tp k ?ck" using obs_cover_mem_inside[OF wfobs] by auto
        have ckr: "to_ts_range ?ck = (ooolower \<pi> k, oooupper \<pi> k)"
          using approximate_ts_cover[OF wfobs cki ckm] C[of k] by (simp add: oooTsInterval_def)
        have nitp: "\<not> inside_tp tp ?ck"
        proof
          assume "inside_tp tp ?ck"
          hence "?ck = ?cv" by (intro cover_entry_unique[OF wfobs ckm cvm _ cvi])
          thus False using nik cki by simp
        qed
        from nik consider (before) "k < obs_start ?cv" | (after) "\<not> is_Inf ?cv \<and> obs_end ?cv < k"
          by (cases "obs_cover tp obs") (auto simp: nat_neq_iff)
        thus "approximate_ts k ?obs' = oooTsInterval \<pi>' k"
        proof cases
          case before
          have klt: "k < tp" using before cvi by (cases "obs_cover tp obs") auto
          have ord: "snd (to_ts_range ?ck) \<le> enat (fst (to_ts_range ?cv))"
            by (rule cover_order[OF wfobs klt nitp])
          have uple: "oooupper \<pi> k \<le> enat t" using ord ckr cvr vlo
            by simp (metis enat_ord_simps(1) order_trans)
          have kle2: "k \<le> tp" using klt by simp
          have up'': "oooupper \<pi>' k = oooupper \<pi> k"
            using wup[of k] kle2 uple by (simp add: min_absorb1)
          have lo'': "ooolower \<pi>' k = ooolower \<pi> k" using wlo klt by simp
          show ?thesis using same C[of k] lo'' up'' by (simp add: oooTsInterval_def)
        next
          case after
          have kgt: "tp < k" using after cvi by (cases "obs_cover tp obs") auto
          have ord: "snd (to_ts_range ?cv) \<le> enat (fst (to_ts_range ?ck))"
            by (rule cover_order[OF wfobs kgt nik])
          have tge: "t \<le> ooolower \<pi> k" using ord ckr cvr vhi
            by simp (metis enat_ord_simps(1) order_trans)
          have kge2: "tp \<le> k" using kgt by simp
          have lo'': "ooolower \<pi>' k = ooolower \<pi> k"
            using wlo[of k] kge2 tge by (simp add: max_absorb1)
          have up'': "oooupper \<pi>' k = oooupper \<pi> k" using wup kgt by simp
          show ?thesis using same C[of k] lo'' up'' by (simp add: oooTsInterval_def)
        qed
      qed
    qed
  qed
  show ?thesis unfolding obs_reflects_trace_def
    using A' B' C' by blast
qed

lemma obs_reflects_compl:
  assumes refl: "obs_reflects_trace \<pi> obs" and W: "W \<le> wm_pred \<pi>"
  shows "\<forall>p < W. \<exists>t. find (inside_tp p) obs = Some (Literal p t)"
proof (intro allI impI)
  fix p assume "p < W"
  hence "p < wm_pred \<pi>" using W by simp
  hence "ooo\<tau> \<pi> p \<noteq> None" by (rule nonzero_wm_pred_ooo\<tau>)
  then obtain t where "ooo\<tau> \<pi> p = Some t" by auto
  thus "\<exists>t. find (inside_tp p) obs = Some (Literal p t)"
    using refl unfolding obs_reflects_trace_def by blast
qed

lemma valid_ts_no_ts_batch:
  assumes refl: "obs_reflects_trace \<pi> obs"
  shows "(\<And>k i. input.Adv k i \<in> set is \<Longrightarrow> i \<le> wm_pred \<pi>) \<Longrightarrow>
         (\<And>tp ts. input.TS tp ts \<notin> set is) \<Longrightarrow> valid_ts f obs is"
proof (induct "is" arbitrary: f)
  case Nil show ?case by simp
next
  case (Cons x xs)
  show ?case
  proof (cases x)
    case (Val k i v)
    have "valid_ts f obs xs" by (rule Cons.hyps) (use Cons.prems in auto)
    thus ?thesis unfolding Val by simp
  next
    case (Adv k i)
    have "i \<le> wm_pred \<pi>" using Cons.prems(1)[of k i] Adv by simp
    hence lit: "\<forall>p < i. \<exists>t. find (inside_tp p) obs = Some (Literal p t)"
      by (rule obs_reflects_compl[OF refl])
    have rest: "valid_ts (f(k := i)) obs xs" by (rule Cons.hyps) (use Cons.prems in auto)
    show ?thesis unfolding Adv using lit rest by simp
  next
    case (TS tp ts)
    thus ?thesis using Cons.prems(2)[of tp ts] by simp
  qed
qed

lemma since_valid_ts_discharge:
  assumes refl: "obs_reflects_trace \<pi> obs"
      and wfobs: "wf_obs_seq obs"
      and ext: "extend_pinput input \<pi> = Some \<pi>'"
      and adv: "\<And>k i. input.Adv k i \<in> set batch \<Longrightarrow> i \<le> wm_pred \<pi>'"
      and nots: "\<And>tp ts. input.TS tp ts \<notin> set batch"
      and fwm: "min (f 1) (f 2) \<le> wm_pred \<pi>"
  shows "valid_ts f obs (ii input @ batch)"
proof (cases input)
  case (Val p i v)
  have refl': "obs_reflects_trace \<pi>' obs" using obs_reflects_Val[OF refl] ext Val by simp
  show ?thesis unfolding Val using valid_ts_no_ts_batch[OF refl' adv nots] by simp
next
  case (Adv i)
  have refl': "obs_reflects_trace \<pi>' obs" using obs_reflects_Adv[OF refl] ext Adv by simp
  show ?thesis unfolding Adv using valid_ts_no_ts_batch[OF refl' adv nots] by simp
next
  case (TS tp t)
  have extTS: "extend_pinput (pinput.TS tp t) \<pi> = Some \<pi>'" using ext TS by simp
  have conds: "(\<forall>u. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp u)
       \<and> fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> t
       \<and> enat t \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
    by (rule obs_reflects_TS_conditions[OF refl wfobs extTS])
  have wmtp: "wm_pred \<pi> \<le> tp" using extend_pinput_TS_validD[OF extTS] by blast
  have mintp: "min (f 1) (f 2) \<le> tp" using fwm wmtp by simp
  have refl': "obs_reflects_trace \<pi>' (insert_into_obsseq tp t obs)"
    by (rule obs_reflects_TS[OF refl wfobs extTS])
  have rest: "valid_ts f (insert_into_obsseq tp t obs) batch"
    by (rule valid_ts_no_ts_batch[OF refl' adv nots])
  show ?thesis unfolding TS using mintp conds rest by simp
qed

text \<open>The spec-side anchor: under the obs\<leftrightarrow>\<pi> reflection, @{const tp_qualifies} is EQUIVALENT to the
  \<forall>-pairs window condition of @{const ooomon}'s Since clause.\<close>
text \<open>THE Since bridge: under the obs-reflection invariant, the ooomon verdicts of Since are exactly
  the (output-normalized) anchored beta-alpha sequences qualified by @{const tp_qualifies}.\<close>
lemma oooverdicts_Since_qualifies:
  assumes refl: "obs_reflects_trace \<pi> obs"
      and fv: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>"
  shows "oooverdicts \<pi> (Since \<alpha> I \<beta>)
       = (\<lambda>(v, i). (perm_tuple (fv_tra \<beta>) (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) v, i)) `
         {(v, i). \<exists>j\<le>i. (v, j) \<in> oooverdicts \<pi> \<beta>
            \<and> (\<forall>k\<in>{j+1..<i+1}. (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<in> oooverdicts \<pi> \<alpha>)
            \<and> tp_qualifies I obs j i}"
proof -
  have setsu: "set (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) = set (fv_tra \<beta>)"
    using fv by (auto simp: sane_union_def)
  have set\<alpha>\<beta>: "set (fv_tra \<alpha>) \<subseteq> set (fv_tra \<beta>)" using fv by simp
  have subsu: "set (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) \<subseteq> set (fv_tra \<beta>)" using setsu by simp
  have fvS: "fv_tra (Since \<alpha> I \<beta>) = sane_union (fv_tra \<alpha>) (fv_tra \<beta>)" by (simp add: fv_tra_def)
  show ?thesis
  proof (intro equalityI subsetI)
    fix x assume "x \<in> oooverdicts \<pi> (Since \<alpha> I \<beta>)"
    then obtain w i where xeq: "x = (map (the \<circ> w) (fv_tra (Since \<alpha> I \<beta>)), i)"
      and mon: "ooomon \<pi> w i (Since \<alpha> I \<beta>)" and dm: "FV_tra (Since \<alpha> I \<beta>) \<subseteq> dom w"
      unfolding oooverdicts_def by blast
    have dm\<beta>: "FV_tra \<beta> \<subseteq> dom w" and dm\<alpha>: "FV_tra \<alpha> \<subseteq> dom w" using dm fv by auto
    from mon obtain j where ji: "j \<le> i"
      and win: "\<forall>\<tau> \<tau>'. ooolower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> oooupper \<pi> i \<longrightarrow>
                 ooolower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> oooupper \<pi> j \<longrightarrow> mem (\<tau> - \<tau>') I"
      and mon\<beta>: "ooomon \<pi> w j \<beta>" and chain: "\<forall>k \<in> {j <.. i}. ooomon \<pi> w k \<alpha>" by auto
    define v where "v = map (the \<circ> w) (fv_tra \<beta>)"
    have v\<beta>: "(v, j) \<in> oooverdicts \<pi> \<beta>" unfolding oooverdicts_def v_def using mon\<beta> dm\<beta> by blast
    have permv: "perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v = map (the \<circ> w) (fv_tra \<alpha>)"
      unfolding v_def by (rule perm_tuple_restrict[OF set\<alpha>\<beta>])
    have chain': "\<forall>k\<in>{j+1..<i+1}. (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<in> oooverdicts \<pi> \<alpha>"
    proof (intro ballI)
      fix k assume "k \<in> {j+1..<i+1}"
      hence "ooomon \<pi> w k \<alpha>" using chain by auto
      thus "(perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<in> oooverdicts \<pi> \<alpha>"
        unfolding permv oooverdicts_def using dm\<alpha> by blast
    qed
    have q: "tp_qualifies I obs j i" using tp_qualifies_window[OF refl] win by blast
    have permu: "perm_tuple (fv_tra \<beta>) (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) v
               = map (the \<circ> w) (fv_tra (Since \<alpha> I \<beta>))"
      unfolding v_def fvS by (rule perm_tuple_restrict[OF subsu])
    show "x \<in> (\<lambda>(v, i). (perm_tuple (fv_tra \<beta>) (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) v, i)) `
         {(v, i). \<exists>j\<le>i. (v, j) \<in> oooverdicts \<pi> \<beta>
            \<and> (\<forall>k\<in>{j+1..<i+1}. (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<in> oooverdicts \<pi> \<alpha>)
            \<and> tp_qualifies I obs j i}"
      unfolding xeq using ji v\<beta> chain' q permu by (auto intro!: image_eqI[of _ _ "(v, i)"])
  next
    fix x assume "x \<in> (\<lambda>(v, i). (perm_tuple (fv_tra \<beta>) (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) v, i)) `
         {(v, i). \<exists>j\<le>i. (v, j) \<in> oooverdicts \<pi> \<beta>
            \<and> (\<forall>k\<in>{j+1..<i+1}. (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<in> oooverdicts \<pi> \<alpha>)
            \<and> tp_qualifies I obs j i}"
    then obtain v i j where xeq: "x = (perm_tuple (fv_tra \<beta>) (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) v, i)"
      and ji: "j \<le> i" and v\<beta>: "(v, j) \<in> oooverdicts \<pi> \<beta>"
      and chain: "\<forall>k\<in>{j+1..<i+1}. (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v, k) \<in> oooverdicts \<pi> \<alpha>"
      and q: "tp_qualifies I obs j i" by auto
    from v\<beta> obtain w' where veq: "v = map (the \<circ> w') (fv_tra \<beta>)"
      and mon\<beta>: "ooomon \<pi> w' j \<beta>" and dm\<beta>: "FV_tra \<beta> \<subseteq> dom w'"
      unfolding oooverdicts_def by blast
    have dm\<alpha>: "FV_tra \<alpha> \<subseteq> dom w'" using dm\<beta> fv by auto
    have permv: "perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) v = map (the \<circ> w') (fv_tra \<alpha>)"
      unfolding veq by (rule perm_tuple_restrict[OF set\<alpha>\<beta>])
    have chainw: "\<forall>k \<in> {j <.. i}. ooomon \<pi> w' k \<alpha>"
    proof (intro ballI)
      fix k assume "k \<in> {j <.. i}"
      hence "(map (the \<circ> w') (fv_tra \<alpha>), k) \<in> oooverdicts \<pi> \<alpha>" using chain permv by auto
      then obtain wk where tup: "map (the \<circ> wk) (fv_tra \<alpha>) = map (the \<circ> w') (fv_tra \<alpha>)"
        and monk: "ooomon \<pi> wk k \<alpha>" and dmk: "FV_tra \<alpha> \<subseteq> dom wk"
        unfolding oooverdicts_def by force
      have agree: "\<forall>y \<in> FV_tra \<alpha>. wk y = w' y"
      proof
        fix y assume yin: "y \<in> FV_tra \<alpha>"
        hence ymem: "y \<in> set (fv_tra \<alpha>)" by simp
        have "the (wk y) = the (w' y)" using tup ymem by auto
        moreover obtain a where "wk y = Some a" using dmk yin by blast
        moreover obtain b where "w' y = Some b" using dm\<alpha> yin by blast
        ultimately show "wk y = w' y" by simp
      qed
      show "ooomon \<pi> w' k \<alpha>" using monk ooomon_cong[OF agree] by blast
    qed
    have win: "\<forall>\<tau> \<tau>'. ooolower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> oooupper \<pi> i \<longrightarrow>
                 ooolower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> oooupper \<pi> j \<longrightarrow> mem (\<tau> - \<tau>') I"
      using tp_qualifies_window[OF refl] q by blast
    have mon: "ooomon \<pi> w' i (Since \<alpha> I \<beta>)" using ji win mon\<beta> chainw by auto
    have dmS: "FV_tra (Since \<alpha> I \<beta>) \<subseteq> dom w'" using dm\<beta> fv by auto
    have permu: "perm_tuple (fv_tra \<beta>) (sane_union (fv_tra \<alpha>) (fv_tra \<beta>)) v
               = map (the \<circ> w') (fv_tra (Since \<alpha> I \<beta>))"
      unfolding veq fvS by (rule perm_tuple_restrict[OF subsu])
    show "x \<in> oooverdicts \<pi> (Since \<alpha> I \<beta>)"
      unfolding xeq permu oooverdicts_def using mon dmS by blast
  qed
qed

text \<open>obs\<leftrightarrow>\<pi> timestamp link (the invariant @{const wf_since} currently lacks): every KNOWN trace timestamp
  @{term \<open>ooo\<tau> \<pi> k = Some t\<close>} is recorded in obs as @{term \<open>Literal k t\<close>}.  This is the foundation for discharging
  \<open>since_op_steps\<close>'s completeness premise (5) and the Adv-cases of its @{const valid_ts} premise (3).\<close>
definition obs_known_lit where
  "obs_known_lit \<pi> obs \<longleftrightarrow> (\<forall>k t. ooo\<tau> \<pi> k = Some t \<longrightarrow> find (inside_tp k) obs = Some (Literal k t))"

lemma obs_known_lit_compl:
  assumes "obs_known_lit \<pi> obs"
  shows "\<forall>p < wm_pred \<pi>. \<exists>t. find (inside_tp p) obs = Some (Literal p t)"
proof (intro allI impI)
  fix p assume "p < wm_pred \<pi>"
  then have "ooo\<tau> \<pi> p \<noteq> None" by (rule nonzero_wm_pred_ooo\<tau>)
  then obtain t where "ooo\<tau> \<pi> p = Some t" by auto
  thus "\<exists>t. find (inside_tp p) obs = Some (Literal p t)" using assms unfolding obs_known_lit_def by blast
qed

text \<open>Premise (1) discharger for \<open>since_op_steps\<close> in the ooomon Since case: the inlined maximality
  conjunct of @{const wf_since} IS @{const sats_maximal} over @{term \<open>oooverdicts \<pi> \<alpha>\<close>}.\<close>


lemma obs_after_append: "obs_after obs (xs @ ys) = obs_after (obs_after obs xs) ys"
proof (induct xs arbitrary: obs)
  case Nil show ?case by simp
next
  case (Cons a xs) thus ?case by (cases a) auto
qed

lemma obs_after_no_TS:
  assumes "\<And>tp ts. input.TS tp ts \<notin> set es"
  shows "obs_after obs es = obs"
  using assms
proof (induct es arbitrary: obs)
  case Nil show ?case by simp
next
  case (Cons a es)
  have IH: "obs_after obs' es = obs'" for obs' by (rule Cons.hyps) (use Cons.prems in auto)
  show ?case using Cons.prems by (cases a) (auto simp: IH)
qed

text \<open>Repackaging: the operator-side invariant at the post-step trace, plus maximality and the
  obs-reflection, yields @{const wf_since} at \<pi>.\<close>
text \<open>The Since bridge in @{const SINCE} form: ooomon's Since verdicts are the perm-wrapped image of
  @{const SINCE} over the children's verdict sets.\<close>
lemma oooverdicts_Since_SINCE:
  assumes refl: "obs_reflects_trace \<pi> obs"
      and fv: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>"
      and a1: "attrs 1 = fv_tra \<alpha>" and a2: "attrs 2 = fv_tra \<beta>"
  shows "oooverdicts \<pi> (Since \<alpha> I \<beta>)
       = (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) ` SINCE I obs attrs (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)"
  unfolding oooverdicts_Since_qualifies[OF refl fv] SINCE_def a1 a2 ..

text \<open>=== merged from SinceGC.thy: the GC'd positive Since operator (since_op) + relativised invariant, cleaner, capstone, and packaging ===\<close>


section \<open>The GC'd positive Since operator: clean-up reflected in the invariant\<close>

text \<open>Sibling of the (already merged) Until redesign, at Past mode.  \<open>since_op\<close> ALREADY runs
  \<open>clean_up_temporal Temporal.Past\<close> at the raw new min-watermark on every Adv — the 2 sorries in
  Since.thy exist because the full-knowledge \<open>wf_sincei\<close> is falsified by that cleanup (the
  commutation route, documented unprovable at the merge case).  This theory finishes the
  frontier-relativised route instead: Since.thy already provides, sory-free, the invariant
  \<open>wf_sincei'\<close> (pseq pinned to the \<open>alive_tp\<close> subset, per-cell \<open>wf_Sats'\<close>, obs_ref-threaded),
  \<open>clean_up_temporal_preserves_wf_sincei'\<close>, the honest Adv step \<open>since_op_step_Adv'\<close>, and all
  three insert-preservation waves \<open>wf_sincei'_insert_alpha/beta/time\<close>.  HERE we add what is
  missing for a capstone: the obs_ref-general Adv machinery (Adv re-syncs obs_ref := obs via
  aliveness antimonotonicity), the out/seqmax legs at \<open>wf_sincei'\<close>, the step assembly, the
  capstone \<open>since_op_steps\<close>, and the trace-level packaging \<open>wf_since_gc\<close>.  \<open>since_op\<close> is a
  copy of \<open>since_op\<close> with ONE change: the Adv branch cleans at \<open>min (f' 1) (f' 2) - 1\<close> instead of
  the raw new min — the NegativeSince convention.  Cleaning strictly BELOW the min watermark keeps
  the frontier inside the literal-complete region, so every timestamp entering \<open>alive_tp fr\<close> is
  exact and FROZEN under later TS refinement: aliveness is stable, \<open>obs_ref\<close> stays \<equiv> \<open>obs\<close>
  throughout, and the pinned (obs_ref = obs) \<open>wf_sincei'\<close> waves of Since.thy apply verbatim.
  (At the raw min, \<open>ts fr\<close> may still be inexact; a later literal can raise it and retro-kill
  obs_ref-alive survivors — the source of the old commutation sorries.)  The copy isolates this
  theory from Since.thy until the eventual merge, exactly as UntilGC did for Until.\<close>

primcorec since_op :: "(2 \<Rightarrow> tp) \<Rightarrow> ('a list \<Rightarrow> 'a list) \<Rightarrow> Interval.\<I> \<Rightarrow> obs_seq \<Rightarrow> (2 \<Rightarrow> nat list) \<Rightarrow> ('a list \<times> 'a list list) list \<Rightarrow> 'a \<alpha>_\<beta>_mapping \<Rightarrow> 'a binary_operator" where
  "since_op f proj I obs attrs back_index sats_seqs = Op (\<lambda>i. case i of 
     input.Val k i v \<Rightarrow> (if k=1 
      then (let back_index = back_index_add_\<alpha> v back_index;
                (sats_seq', output) = insert_alpha Temporal.Past v i obs I back_index sats_seqs
             in (List.maps (\<lambda>(v, is). map (\<lambda>i. output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) output, since_op f proj I obs attrs back_index sats_seq')) 
      else (let \<alpha>_key = proj v;
                back_index = back_index_add_\<beta> \<alpha>_key v back_index;
                (sats_seq', output) = insert_beta Temporal.Past \<alpha>_key v i I obs sats_seqs
             in (map (\<lambda>i. output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) output, since_op f proj I obs attrs back_index sats_seq')))
   | input.TS i t \<Rightarrow> (let obs' = insert_into_obsseq i t obs;
                         (sats_seq', output) = insert_time Temporal.Past i obs' I back_index sats_seqs
                      in (List.maps (\<lambda>(v, is). map (\<lambda>i. output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) output, since_op f proj I obs' attrs back_index sats_seq'))
   | input.Adv k i \<Rightarrow> let f' = f(k := i); m = min (f' 1) (f' 2);
       adv = if min (f 1) (f 2) < m then [output.Adv m] else [];
       (back_index', sats_seqs') = clean_up_temporal Temporal.Past (m - 1) I obs back_index sats_seqs
      in (adv, since_op f' proj I obs attrs back_index' sats_seqs'))"


(* ============================================================================================
   DRAFT: the m-1 stability kernel for SinceGC.thy — append before `end`.
   ARCHITECTURE (the pivot): since_op's Adv branch cleans at fr = min wm - 1 (SinceGC.thy:42),
   NOT the raw min.  Every position feeding alive_tp fr (both n < fr and fr itself) is < min wm,
   i.e. inside the literal-complete region (compl), so approximate_ts is EXACT there
   (compl_imp_exact) and FROZEN under later insert_into_obsseq (approximate_ts_insert_exact):
   aliveness is STABLE (alive_tp_compl_stable), the obs_ref thread of wf_sincei' can be re-pinned
   to obs after every TS step (wf_sincei'_obs_ref_syncD), and the PINNED (obs_ref = obs) Since.thy
   machinery — clean_up_temporal_preserves_wf_sincei' (7599), wf_sincei'_insert_alpha (9804),
   wf_sincei'_insert_beta (9984) — applies verbatim between Advs.  The obs_ref-GENERAL _gen chain
   of the earlier Adv draft is thereby unnecessary; of its 11 lemmas only the two obs_ref-blind
   keepers (clean_up_inner_mapping_lookup_sats, sats_maximal_clean) survive, copied verbatim
   below, and the step lemma is REWRITTEN for the m-1 operator.
   Dependency order: compl_imp_exact (transplant) -> alive_tp_insert_stable ->
   alive_tp_compl_stable -> alive_tp_compl_stable_pred -> wf_Sats'_obs_ref_sync ->
   wf_sincei'_obs_ref_sync -> wf_sincei'_obs_ref_syncD -> clean_up_inner_mapping_lookup_sats ->
   sats_maximal_clean -> since_op_step_Adv.
   ============================================================================================ *)

subsection \<open>Exactness below the literal-complete frontier (transplant)\<close>

lemma compl_imp_exact:
  \<comment> \<open>local copy (third): NegativeSince.thy:5778 and NegativeUntil.thy:163 hold byte-identical
     copies, but neither theory is imported here (SinceGC imports Since only) — same transplant
     convention NegativeUntil already uses.  Below the Literal-certain frontier, approximate_ts is
     EXACT (snd = enat fst).  Supplies exFr (fr < min wm since fr = min wm - 1) and exN (n < fr)
     to the freeze lemmas below.\<close>
  assumes compl: "\<forall>p < L. \<exists>t. find (inside_tp p) obs = Some (Literal p t)"
      and jL: "j < L"
  shows "snd (approximate_ts j obs) = enat (fst (approximate_ts j obs))"
proof -
  from compl jL obtain t where lit: "find (inside_tp j) obs = Some (Literal j t)" by blast
  have "approximate_ts j obs = to_ts_range (Literal j t)" unfolding approximate_ts_def lit by simp
  thus ?thesis by simp
qed

subsection \<open>The freeze: aliveness is STABLE under TS refinement below the complete frontier\<close>

lemma alive_tp_insert_stable:
  \<comment> \<open>the pointwise freeze.  alive_tp fr I obs n reads ONLY fst (approximate_ts n obs) and
     fst (approximate_ts fr obs) (Temporal.thy:10070-10074), and n \<ge> fr is trivially alive; if both
     positions are EXACT in obs, approximate_ts_insert_exact (Temporal.thy:9840) freezes both under
     insert_into_obsseq, so aliveness is literally unchanged — an EQUALITY, upgrading the one-way
     alive_tp_antimono_obs (Since.thy:3617), whose hypothesis bundle (wfobs/notlit/tslo/tshi + exN
     conditional below fr) is reused verbatim, plus exactness AT fr itself (the m-1 dividend: at the
     raw min, ts fr may be inexact and the insert can RAISE it, retro-killing survivors — the old
     commutation sorries).  Same shape as tp_qualifies_insert_det (Temporal.thy:10147).\<close>
  assumes wfobs:  "wf_obs_seq obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and exN:    "n < fr \<Longrightarrow> snd (approximate_ts n obs) = enat (fst (approximate_ts n obs))"
      and exFr:   "snd (approximate_ts fr obs) = enat (fst (approximate_ts fr obs))"
  shows "alive_tp fr I (insert_into_obsseq tp ts obs) n = alive_tp fr I obs n"
proof (cases "n < fr")
  case False thus ?thesis unfolding alive_tp_def by simp
next
  case True
  have eqN: "approximate_ts n (insert_into_obsseq tp ts obs) = approximate_ts n obs"
    by (rule approximate_ts_insert_exact[OF wfobs notlit tslo tshi exN[OF True]])
  have eqFr: "approximate_ts fr (insert_into_obsseq tp ts obs) = approximate_ts fr obs"
    by (rule approximate_ts_insert_exact[OF wfobs notlit tslo tshi exFr])
  show ?thesis unfolding alive_tp_def eqN eqFr by (rule refl)
qed

lemma alive_tp_compl_stable:
  \<comment> \<open>batch form: under literal-completeness below L and fr STRICTLY below L, aliveness at fr is
     stable for ALL n — n < fr gives n < L (exact), n \<ge> fr is trivial, and fr itself is < L (exact).
     The TS side conditions (notlit/tslo/tshi) are the SAME bundle wf_sincei'_insert_time
     (Since.thy:10236-10240) takes, so the capstone discharges both waves from one context.\<close>
  assumes wfobs:  "wf_obs_seq obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and compl:  "\<forall>p < L. \<exists>t. find (inside_tp p) obs = Some (Literal p t)"
      and frL:    "fr < L"
  shows "alive_tp fr I (insert_into_obsseq tp ts obs) n = alive_tp fr I obs n"
proof -
  have exFr: "snd (approximate_ts fr obs) = enat (fst (approximate_ts fr obs))"
    by (rule compl_imp_exact[OF compl frL])
  have exN: "n < fr \<Longrightarrow> snd (approximate_ts n obs) = enat (fst (approximate_ts n obs))"
  proof -
    assume nfr: "n < fr"
    have "n < L" using nfr frL by (rule less_trans)
    thus "snd (approximate_ts n obs) = enat (fst (approximate_ts n obs))"
      by (rule compl_imp_exact[OF compl])
  qed
  show ?thesis by (rule alive_tp_insert_stable[OF wfobs notlit tslo tshi exN exFr])
qed

lemma alive_tp_compl_stable_pred:
  \<comment> \<open>total (monus-safe) interface at the operator's literal frontier fr = L - 1, the form the
     capstone consumes directly (fr = min wm - 1, L = min wm).  At L = 0 the frontier is 0 and
     alive_tp 0 is identically True on nat (no n < 0), so stability is unconditional; at L > 0,
     fr = L - 1 < L routes through alive_tp_compl_stable.\<close>
  assumes wfobs:  "wf_obs_seq obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and compl:  "\<forall>p < L. \<exists>t. find (inside_tp p) obs = Some (Literal p t)"
      and frm:    "fr = L - 1"
  shows "alive_tp fr I (insert_into_obsseq tp ts obs) n = alive_tp fr I obs n"
proof (cases "L = 0")
  case True
  hence fr0: "fr = 0" using frm by simp
  show ?thesis unfolding alive_tp_def fr0 by simp
next
  case False
  hence Lpos: "0 < L" by simp
  have "L - 1 < L" using Lpos by (rule diff_less[OF zero_less_one])
  hence frL: "fr < L" using frm by simp
  show ?thesis by (rule alive_tp_compl_stable[OF wfobs notlit tslo tshi compl frL])
qed

subsection \<open>Re-pinning obs_ref: wf_Sats' / wf_sincei' are aliveness-congruent in obs_ref\<close>

lemma wf_Sats'_obs_ref_sync:
  \<comment> \<open>obs_ref occurs in wf_Sats' (Since.thy:7059-7073) in EXACTLY three conjuncts, all under an
     aliveness head: the coverage guard alive_tp fr I obs_ref j (7068), alive_act fr I obs_ref s
     (7072), alive_park fr I obs_ref s (7073).  Under pointwise aliveness agreement the predicate
     is therefore literally congruent — stated as \<longleftrightarrow> (both directions free).  Proof = lift the
     agreement to function-level equalities and rewrite; everything else in the body is
     obs_ref-blind.\<close>
  assumes ag: "\<And>n. alive_tp fr I obs n = alive_tp fr I obs_ref n"
  shows "wf_Sats' fr mode proj I obs obs_ref ooov\<alpha> ooov\<beta> v sats
     \<longleftrightarrow> wf_Sats' fr mode proj I obs obs ooov\<alpha> ooov\<beta> v sats"
proof -
  have atp: "alive_tp fr I obs_ref = alive_tp fr I obs"
    by (intro ext) (simp add: ag)
  have aact: "alive_act fr I obs_ref = alive_act fr I obs"
    by (intro ext) (simp add: alive_act_def ag)
  have apark: "alive_park fr I obs_ref = alive_park fr I obs"
    by (intro ext) (simp add: alive_park_def ag)
  show ?thesis unfolding wf_Sats'_def atp aact apark by (rule refl)
qed

lemma wf_sincei'_obs_ref_sync:
  \<comment> \<open>global sync.  obs_ref occurs in wf_sincei' (Since.thy:7380-7404) only via: the per-cell
     wf_Sats' at (obs, obs_ref) (7399), the pseq pin {i. (\<alpha>_key,i) \<in> ooov\<alpha> \<and> alive_tp fr I obs_ref i}
     (7401), and the outer-None emptiness of the same set (7402); the global-liveness guard (7403)
     is already at obs.  So the same two rewrites (alive_tp head via ag, wf_Sats' head via the
     per-cell sync) close it.  Stated as \<longleftrightarrow>; consumption form below.\<close>
  assumes ag: "\<And>n. alive_tp fr I obs n = alive_tp fr I obs_ref n"
  shows "wf_sincei' fr wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs obs_ref attrs back_index sats_seqs
     \<longleftrightarrow> wf_sincei' fr wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs obs attrs back_index sats_seqs"
proof -
  have atp: "alive_tp fr I obs_ref = alive_tp fr I obs"
    by (intro ext) (simp add: ag)
  have wfS: "wf_Sats' fr Temporal.Past proj I obs obs_ref = wf_Sats' fr Temporal.Past proj I obs obs"
    by (intro ext) (rule wf_Sats'_obs_ref_sync[OF ag])
  show ?thesis unfolding wf_sincei'_def atp wfS by (rule refl)
qed

lemma wf_sincei'_obs_ref_syncD:
  \<comment> \<open>the capstone's re-pin move, right after each TS wave: wf_sincei'_insert_time leaves the state
     at (obs', obs_ref) with obs_ref = the pre-insert obs; ag is alive_tp_compl_stable_pred's
     conclusion (obs := obs' here, obs_ref := pre-insert obs — orientations match), and the state is
     re-synced to (obs', obs'), where the PINNED Since.thy waves and the Adv step below apply.\<close>
  assumes wf: "wf_sincei' fr wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs obs_ref attrs back_index sats_seqs"
      and ag: "\<And>n. alive_tp fr I obs n = alive_tp fr I obs_ref n"
  shows "wf_sincei' fr wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs obs attrs back_index sats_seqs"
  using wf unfolding wf_sincei'_obs_ref_sync[OF ag] .

subsection \<open>sats_maximal is GC-stable (obs_ref-blind keepers, verbatim from the S2 draft)\<close>

lemma clean_up_inner_mapping_lookup_sats:
  \<comment> \<open>strengthening of clean_up_inner_mapping_dom (Since.thy:7424): a Some-cell of the cleaned inner
     map traces back to an original cell TOGETHER WITH the clean_up_sats equation (so the survivor's
     active/parked are sublists of the original's).  Trace idiom copied from
     clean_up_inner_mapping_preserves (Since.thy:7254-7275).\<close>
  assumes cu: "clean_up_inner_mapping Temporal.Past f_tp I obs \<beta>s mapping = (\<beta>s', inner')"
      and lk: "inner' b' = Some sats'"
  shows "\<exists>sats. mapping b' = Some sats \<and> clean_up_sats Temporal.Past f_tp I obs b' sats = Some (b', sats')"
proof -
  have inner'_eq: "inner' = map_of (map the (filter (\<lambda>i. i \<noteq> None)
       (map (\<lambda>b. case mapping b of None \<Rightarrow> None | Some sats \<Rightarrow> clean_up_sats Temporal.Past f_tp I obs b sats) \<beta>s)))"
    using cu by (simp add: clean_up_inner_mapping_def Let_def)
  from lk inner'_eq have "map_of (map the (filter (\<lambda>i. i \<noteq> None)
       (map (\<lambda>b. case mapping b of None \<Rightarrow> None | Some sats \<Rightarrow> clean_up_sats Temporal.Past f_tp I obs b sats) \<beta>s))) b' = Some sats'"
    by simp
  from map_of_clean_lookup[OF this] obtain b where
    someb: "(case mapping b of None \<Rightarrow> None | Some sats \<Rightarrow> clean_up_sats Temporal.Past f_tp I obs b sats) = Some (b', sats')"
    by auto
  show ?thesis
  proof (cases "mapping b")
    case None with someb show ?thesis by simp
  next
    case (Some sats)
    with someb have cus: "clean_up_sats Temporal.Past f_tp I obs b sats = Some (b', sats')" by simp
    have bb: "b' = b" using clean_up_sats_subset[OF cus] by simp
    with Some cus show ?thesis by auto
  qed
qed

lemma sats_maximal_clean:
  \<comment> \<open>the GC only FILTERS the active/parked lists (clean_up_sats_subset, Since.thy:5788), and
     active/parked_seq_maximal (Since.thy:1920/1923) are \<forall> over exactly those lists — so
     sats_maximal (Since.thy:14004) descends to the cleaned mapping.  New Adv-side conjunct
     for since_op_step_Adv, matching the seqmax/pseqmax hypotheses of
     wf_sincei'_insert_time (Since.thy:10243-10244).  obs- and frontier-generic (m is the m-1
     cleanup frontier at the call site below).\<close>
  assumes sm: "sats_maximal proj ooov\<alpha> sats_seqs"
      and cu: "clean_up_temporal Temporal.Past m I obs back_index sats_seqs = (back_index', sats_seqs')"
  shows "sats_maximal proj ooov\<alpha> sats_seqs'"
  unfolding sats_maximal_def
proof (intro allI impI)
  fix \<alpha>_key inner' pseq' \<beta>_key sats'
  assume lk: "sats_seqs' \<alpha>_key = Some (inner', pseq')" and lkb: "inner' \<beta>_key = Some sats'"
  from clean_up_temporal_mapping_lookup[OF cu lk] obtain inner pseq \<beta>s' where
    mp: "sats_seqs \<alpha>_key = Some (inner, pseq)"
    and ci: "(\<beta>s', inner') = clean_up_inner_mapping Temporal.Past m I obs (back_index_all_\<beta> \<alpha>_key back_index) inner"
    by blast
  from clean_up_inner_mapping_lookup_sats[OF ci[symmetric] lkb] obtain sats where
    ib: "inner \<beta>_key = Some sats" and cs: "clean_up_sats Temporal.Past m I obs \<beta>_key sats = Some (\<beta>_key, sats')"
    by blast
  from clean_up_sats_subset[OF cs] have Asub: "set (active sats') \<subseteq> set (active sats)"
    and Psub: "set (parked sats') \<subseteq> set (parked sats)" by blast+
  have am: "active_seq_maximal proj ooov\<alpha> \<beta>_key sats" and pm: "parked_seq_maximal proj ooov\<alpha> \<beta>_key sats"
    using sm[unfolded sats_maximal_def, rule_format, OF mp ib] by blast+
  have am': "active_seq_maximal proj ooov\<alpha> \<beta>_key sats'"
    unfolding active_seq_maximal_def using am[unfolded active_seq_maximal_def] Asub by blast
  have pm': "parked_seq_maximal proj ooov\<alpha> \<beta>_key sats'"
    unfolding parked_seq_maximal_def using pm[unfolded parked_seq_maximal_def] Psub by blast
  show "active_seq_maximal proj ooov\<alpha> \<beta>_key sats' \<and> parked_seq_maximal proj ooov\<alpha> \<beta>_key sats'"
    using am' pm' by blast
qed

subsection \<open>The Adv step at the m-1 operator\<close>

lemma since_op_step_Adv:
  \<comment> \<open>Adv step at since_op, whose Adv branch cleans at the NEW min - 1 (SinceGC.thy:42) — the
     EMISSION is still min-based, identical to since_op's.  With obs_ref PINNED to obs (the freeze +
     sync lemmas above keep it so across every TS between Advs), the pre-state is the pinned
     wf_sincei' and the PINNED preservation lemma clean_up_temporal_preserves_wf_sincei'
     (Since.thy:7599) applies directly — no obs_ref-general machinery.  Mirror of since_op_step_Adv'
     (Since.thy:7842) with (a) cleanup/post frontier new-min - 1, (b) frle at min wm - 1
     (refl-dischargeable: the capstone's frontier IS min wm - 1), (c) the NEW sats_maximal conjunct
     (sats_maximal_clean), matching wf_sincei'_insert_time's seqmax/pseqmax hypotheses
     (Since.thy:10243-10244).  Frontier arithmetic: wm_gt raises the min (minle, template step),
     monus is monotone (diff_le_mono), so fr \<le> min wm - 1 \<le> new min - 1; at min wm = 0 this reads
     fr \<le> 0 \<le> new min - 1 and stays valid — monus is total, no side condition.\<close>
  assumes wf:    "wf_sincei' fr wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs obs attrs back_index sats_seqs"
      and sm:    "sats_maximal proj ooov\<alpha> sats_seqs"
      and frle:  "fr \<le> min wm_\<alpha> wm_\<beta> - 1"
      and wm_gt: "if k = 1 then wm_\<alpha> < i else wm_\<beta> < i"
      and st:    "step (since_op f proj I obs attrs back_index sats_seqs) (input.Adv k i) = (out, M)"
  shows "\<exists>bi' ss'. M = since_op (f(k := i)) proj I obs attrs bi' ss'
     \<and> (bi', ss') = clean_up_temporal Temporal.Past (min ((f(k := i)) 1) ((f(k := i)) 2) - 1) I obs back_index sats_seqs
     \<and> wf_sincei' (min ((f(k := i)) 1) ((f(k := i)) 2) - 1) (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>)
          ooov\<alpha> ooov\<beta> \<alpha> \<beta> (f(k := i)) proj I obs obs attrs bi' ss'
     \<and> sats_maximal proj ooov\<alpha> ss'
     \<and> out = (if min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>) > min wm_\<alpha> wm_\<beta>
              then [output.Adv (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>))] else [])"
proof -
  from wf[unfolded wf_sincei'_def] have S1: "f 1 = wm_\<alpha>" and S2: "f 2 = wm_\<beta>" by blast+
  obtain bi' ss' where cu: "clean_up_temporal Temporal.Past (min ((f(k := i)) 1) ((f(k := i)) 2) - 1) I obs back_index sats_seqs = (bi', ss')"
    by fastforce
  have stu: "step (since_op f proj I obs attrs back_index sats_seqs) (input.Adv k i)
           = (if min (f 1) (f 2) < min ((f(k := i)) 1) ((f(k := i)) 2)
              then [output.Adv (min ((f(k := i)) 1) ((f(k := i)) 2))] else [],
              since_op (f(k := i)) proj I obs attrs bi' ss')"
    using cu by (simp add: Let_def)
  have outeq: "out = (if min (f 1) (f 2) < min ((f(k := i)) 1) ((f(k := i)) 2)
              then [output.Adv (min ((f(k := i)) 1) ((f(k := i)) 2))] else [])"
    and Meq: "M = since_op (f(k := i)) proj I obs attrs bi' ss'"
    using st stu by auto
  have feq1: "(f(k := i)) 1 = (if k = 1 then i else wm_\<alpha>)" using S1 by simp
  have feq2: "(f(k := i)) 2 = (if k = 2 then i else wm_\<beta>)" using S2 by simp
  have minle: "min wm_\<alpha> wm_\<beta> \<le> min ((f(k := i)) 1) ((f(k := i)) 2)"
    using wm_gt feq1 feq2 by (cases "k = 1") (auto simp: min_def split: if_splits)
  have frle': "fr \<le> min ((f(k := i)) 1) ((f(k := i)) 2) - 1"
  proof -
    have "min wm_\<alpha> wm_\<beta> - 1 \<le> min ((f(k := i)) 1) ((f(k := i)) 2) - 1"
      using minle by (rule diff_le_mono)
    with frle show ?thesis by (rule order_trans)
  qed
  from clean_up_temporal_preserves_wf_sincei'[OF wf cu[symmetric] frle']
  have pres: "wf_sincei' (min ((f(k := i)) 1) ((f(k := i)) 2) - 1) wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs obs attrs bi' ss'" .
  have wf'': "wf_sincei' (min ((f(k := i)) 1) ((f(k := i)) 2) - 1) (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>)
                ooov\<alpha> ooov\<beta> \<alpha> \<beta> (f(k := i)) proj I obs obs attrs bi' ss'"
    unfolding wf_sincei'_def
    by (rule conjI[OF feq1 conjI[OF feq2 pres[unfolded wf_sincei'_def, THEN conjunct2, THEN conjunct2]]])
  have sm': "sats_maximal proj ooov\<alpha> ss'" by (rule sats_maximal_clean[OF sm cu])
  show ?thesis
  proof (intro exI[of _ bi'] exI[of _ ss'] conjI)
    show "M = since_op (f(k := i)) proj I obs attrs bi' ss'" by (rule Meq)
    show "(bi', ss') = clean_up_temporal Temporal.Past (min ((f(k := i)) 1) ((f(k := i)) 2) - 1) I obs back_index sats_seqs"
      by (rule cu[symmetric])
    show "wf_sincei' (min ((f(k := i)) 1) ((f(k := i)) 2) - 1) (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>)
            ooov\<alpha> ooov\<beta> \<alpha> \<beta> (f(k := i)) proj I obs obs attrs bi' ss'" by (rule wf'')
    show "sats_maximal proj ooov\<alpha> ss'" by (rule sm')
    show "out = (if min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>) > min wm_\<alpha> wm_\<beta>
                then [output.Adv (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>))] else [])"
      using outeq feq1 feq2 S1 S2 by simp
  qed
qed

(* ======================================================================================
   SinceGC.thy draft: OUT and SEQMAX legs at wf_sincei', for all three inputs.

   Append-ready for SinceGC.thy (imports Since).  Layout:
     PART 0  generic helpers (aliveness / dead-anchor / bridge wrappers / band geometry
             / emission tracing / geometric insert_into_active_inner out)
     PART 1  \<beta>-input:  compute_sat_Inr_newreach_alive, insert_beta_in_sats_out_gc,
             insert_beta_out_gc
     PART 2  \<alpha>-input:  update_alpha_emit_anchored, update_alpha_out_gc, insert_alpha_out_gc
     PART 3  TS-input:  update_time_emit_anchored, update_time_out_gc, insert_time_out_gc
     PART 4  SEQMAX legs: alive walk-maximality kernel, per-cell lemmas,
             insert_beta_seqmax_gc / insert_alpha_seqmax_gc / insert_time_seqmax_gc

   Convention (mirrors the proven wf_sincei' insert waves): the Val-side lemmas (\<alpha>/\<beta>)
   PIN obs_ref := obs (invariant instance \<open>... I obs obs ...\<close>); the TS-side lemmas also
   pin obs_ref := obs for the OUT leg (the freeze/coverage closures need the per-sat
   alive-over-obs and the stored alive-over-obs_ref sets to coincide; the wave itself is
   obs_ref-general, and only the seqmax TS leg stays general).  See the report.
   ====================================================================================== *)

section \<open>PART 0: helpers\<close>

text \<open>Positions at or above the frontier are alive over ANY obs (the \<open>tp < fr\<close> conjunct of
  the death condition fails).  Inlined as \<open>aivi\<close> in the waves; named here for reuse.\<close>
lemma alive_tp_ge_fr: "fr \<le> k \<Longrightarrow> alive_tp fr I obs k"
  by (simp add: alive_tp_def)

text \<open>A dead anchor cannot qualify any output at or above the frontier — the wrapper of
  @{thm clean_up_sats_drop_dead} used throughout: dead-anchored SINCE witnesses force the
  output position strictly below the frontier.\<close>
lemma not_alive_not_qual_ge:
  assumes wfobs: "wf_obs_seq obs"
      and na:    "\<not> alive_tp fr I obs j"
      and ge:    "fr \<le> (m :: nat)"
  shows "\<not> tp_qualifies I obs j m"
proof -
  have drop: "enat (fst (approximate_ts j obs)) + right I < enat (fst (approximate_ts fr obs))"
    using na unfolding alive_tp_def by auto
  show ?thesis by (rule clean_up_sats_drop_dead[OF wfobs drop ge])
qed

text \<open>Contrapositive form: a qualifying anchor of a super-frontier output is alive.\<close>
lemma qual_ge_imp_alive:
  assumes wfobs: "wf_obs_seq obs"
      and tq:    "tp_qualifies I obs j m"
      and ge:    "fr \<le> (m :: nat)"
  shows "alive_tp fr I obs j"
proof (rule ccontr)
  assume "\<not> alive_tp fr I obs j"
  from not_alive_not_qual_ge[OF wfobs this ge] tq show False by simp
qed

text \<open>A key absent from the back_index has an empty \<beta>-list.  Local copy of the identically
  named Until.thy helper (Since does not import Until); replaces the dropped
  \<open>wf_back_index\<close> image equations in fresh-key branches.\<close>
lemma back_index_all_\<beta>_notin_nil:
  assumes nbi: "a \<notin> fst ` set back_index"
  shows "back_index_all_\<beta> a back_index = []"
proof (cases "find (\<lambda>(val, _). val = a) back_index")
  case None thus ?thesis by (simp add: back_index_all_\<beta>_def)
next
  case (Some z)
  obtain val' vals where zz: "z = (val', vals)" by (cases z)
  with Some have fv: "find (\<lambda>(val, _). val = a) back_index = Some (val', vals)" by simp
  have inbi: "(val', vals) \<in> set back_index" by (metis fv find_Some_iff nth_mem)
  have va: "val' = a" by (metis (mono_tags, lifting) case_prodD find_Some_iff2 fv)
  have "a \<in> fst ` set back_index" using inbi va by force
  with nbi show ?thesis by simp
qed

text \<open>obs_ref := obs instance of @{thm seq_imp_active_out'} — discharges the alive-refinement
  premise by reflexivity.  All Val-path coverage steps go through this wrapper.\<close>
lemma seq_imp_active_out_gc:
  assumes wf:  "wf_Sats' fr Temporal.Past proj I obs obs ooov\<alpha> ooov\<beta> v sats"
      and seq: "(v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta>"
      and ir:  "tp_qualifies I obs j m"
      and aj:  "alive_tp fr I obs j"
  shows "\<exists>s\<in>set (active sats). lowest_out s \<le> m \<and> m \<le> highest_out s"
proof (rule seq_imp_active_out'[OF wf seq ir aj])
  fix p assume "alive_tp fr I obs p"
  then show "alive_tp fr I obs p" .
qed

text \<open>TS instance of @{thm seq_imp_active_out'}: the invariant lives at (obs', obs_ref = obs)
  after the TS insert; the alive-refinement premise is @{thm alive_tp_antimono_obs} fed the
  sub-frontier exactness bundle exB.\<close>
lemma seq_imp_active_out_gc_ts:
  assumes obs':   "obs' = insert_into_obsseq tp ts obs"
      and wf:  "wf_Sats' fr Temporal.Past proj I obs' obs ooov\<alpha> ooov\<beta> v sats"
      and seq: "(v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta>"
      and ir:  "tp_qualifies I obs' j m"
      and aj:  "alive_tp fr I obs' j"
      and wfobs:  "wf_obs_seq obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and exB:    "\<And>p. p < fr \<Longrightarrow> snd (approximate_ts p obs) = enat (fst (approximate_ts p obs))"
  shows "\<exists>s\<in>set (active sats). lowest_out s \<le> m \<and> m \<le> highest_out s"
proof (rule seq_imp_active_out'[OF wf seq ir aj])
  fix p assume a': "alive_tp fr I obs' p"
  show "alive_tp fr I obs p"
    by (rule alive_tp_antimono_obs[OF wfobs notlit tslo tshi exB a'[unfolded obs']])
qed

text \<open>Band geometry (\<alpha>-path): growing ONLY the walk end of a Past qual_band keeps the band
  Min and can only raise the Max — the added candidates all sit strictly above the old walk
  end, hence above the old Max.  Kills lower-side emissions in the \<alpha>-path.\<close>
lemma qual_band_grow:
  assumes r:  "qual_band I obs j (Ranges.Range lo S) = Ranges.Range a b"
      and le: "S \<le> S'"
  shows "\<exists>b'. qual_band I obs j (Ranges.Range lo S') = Ranges.Range a b' \<and> b \<le> b'"
proof -
  let ?Q  = "{q \<in> {lo..S}. tp_qualifies I obs j q}"
  let ?Q' = "{q \<in> {lo..S'}. tp_qualifies I obs j q}"
  have finQ: "finite ?Q" and finQ': "finite ?Q'" by simp_all
  have Qne: "?Q \<noteq> {}" and aMin: "a = Min ?Q" and bMax: "b = Max ?Q"
    using r by (auto simp: qual_band_def Let_def split: if_splits)
  have sub: "?Q \<subseteq> ?Q'" using le by auto
  have Q'ne: "?Q' \<noteq> {}" using Qne sub by auto
  have aQ: "a \<in> ?Q" using aMin Min_in[OF finQ Qne] by simp
  have bQ: "b \<in> ?Q" using bMax Max_in[OF finQ Qne] by simp
  have bS: "b \<le> S" using bQ by auto
  have hi: "\<And>x. x \<in> ?Q' \<Longrightarrow> x \<notin> ?Q \<Longrightarrow> S < x" by auto
  have minQ': "Min ?Q' = a"
  proof (rule Min_eqI[OF finQ'])
    show "a \<in> ?Q'" using aQ sub by auto
  next
    fix y assume yQ': "y \<in> ?Q'"
    show "a \<le> y"
    proof (cases "y \<in> ?Q")
      case True thus ?thesis using aMin Min_le[OF finQ True] by simp
    next
      case False
      have "S < y" using hi[OF yQ' False] .
      moreover have "a \<le> b" using aMin bMax Qne finQ Max.coboundedI aQ by blast
      ultimately show ?thesis using bS by simp
    qed
  qed
  have maxle: "b \<le> Max ?Q'"
    using bQ sub Max_ge[OF finQ'] by blast
  have "qual_band I obs j (Ranges.Range lo S') = Ranges.Range (Min ?Q') (Max ?Q')"
    using Q'ne by (simp add: qual_band_def Let_def)
  thus ?thesis using minQ' maxle by auto
qed

text \<open>Emission shape of a Past @{const update_sat}: every emitted point is a LOWER point
  (from the prev band, strictly below the old lowest_out) or an UPPER point (from the curr
  band, strictly above the old highest_out), and in both cases within the tp/seq frame.\<close>
lemma update_sat_out_cases:
  assumes m: "m \<in> set (snd (update_sat Temporal.Past sat pr cr))"
  shows "((\<exists>aa bb. pr = Ranges.Range aa bb \<and> aa \<le> m \<and> m < lowest_out sat)
        \<or> (\<exists>cc dd. cr = Ranges.Range cc dd \<and> highest_out sat < m \<and> m \<le> dd))
        \<and> lowest_tp sat \<le> m \<and> m \<le> seq sat"
  using m by (cases pr; cases cr) (auto simp: update_sat_def Let_def)

text \<open>Tracing of the active-split accumulator: every emitted point of
  @{const split_on_opt_time_active} came from the initial accumulator or from the
  @{const update_sat} of one of the source Sats (fired with its two current bands).\<close>
lemma split_active_out_trace:
  "m \<in> set (snd (snd (split_on_opt_time_active Temporal.Past xs old new acc obs I))) \<Longrightarrow>
   m \<in> set acc \<or> (\<exists>a\<in>set xs. m \<in> set (snd (update_sat Temporal.Past a
        (qual_band I obs (lowest_tp a) (Ranges.Range (lowest_tp a) (seq a)))
        (qual_band I obs (highest_tp a) (Ranges.Range (lowest_tp a) (seq a))))))"
proof (induction xs arbitrary: old new acc)
  case Nil thus ?case by simp
next
  case (Cons sat xs)
  let ?pa = "qual_band I obs (lowest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))"
  let ?ca = "qual_band I obs (highest_tp sat) (Ranges.Range (lowest_tp sat) (seq sat))"
  show ?case
  proof (cases "new_output sat ?pa \<or> new_output sat ?ca")
    case True
    obtain sat' out where us: "update_sat Temporal.Past sat ?pa ?ca = (sat', out)"
      by (cases "update_sat Temporal.Past sat ?pa ?ca") auto
    have rec: "split_on_opt_time_active Temporal.Past (sat#xs) old new acc obs I
        = split_on_opt_time_active Temporal.Past xs old (sat'#new) (List.remdups (out @ acc)) obs I"
      using True us by (simp add: Let_def)
    have p': "m \<in> set (snd (snd (split_on_opt_time_active Temporal.Past xs old (sat'#new) (List.remdups (out @ acc)) obs I)))"
      using Cons.prems rec by simp
    have "m \<in> set (List.remdups (out @ acc)) \<or> (\<exists>a\<in>set xs. m \<in> set (snd (update_sat Temporal.Past a
          (qual_band I obs (lowest_tp a) (Ranges.Range (lowest_tp a) (seq a)))
          (qual_band I obs (highest_tp a) (Ranges.Range (lowest_tp a) (seq a))))))"
      by (rule Cons.IH[OF p'])
    thus ?thesis using us by auto
  next
    case False
    have rec: "split_on_opt_time_active Temporal.Past (sat#xs) old new acc obs I
        = split_on_opt_time_active Temporal.Past xs (old @ [sat]) new acc obs I"
      using False by (simp add: Let_def)
    show ?thesis using Cons.IH Cons.prems rec by auto
  qed
qed

text \<open>GEOMETRIC form of @{thm insert_into_active_inner_out}: the wf_Sat hypotheses are
  replaced by their only two consequences the proof uses — the per-Sat frame bounds and the
  STRICT output gap (nth form derived from the sorted_wrt form).  Body is the base proof
  verbatim; both the full and the wf_Sats' instantiations factor through this.\<close>
lemma insert_into_active_inner_out_geom:
  assumes fsats0: "\<And>s. s \<in> set sats \<Longrightarrow> lowest_tp s \<le> lowest_out s \<and> lowest_out s \<le> highest_out s \<and> highest_out s \<le> seq s"
      and gap:    "sorted_wrt (\<lambda>x y. Suc (highest_out x) < lowest_out y) sats"
      and lonef:  "lowest_tp lone \<le> lowest_out lone \<and> lowest_out lone \<le> highest_out lone \<and> highest_out lone \<le> seq lone"
  shows "set (snd (insert_into_active_inner Temporal.Past sats lone True))
       = {lowest_out lone..highest_out lone} - (\<Union>s\<in>set sats. {lowest_out s..highest_out s})"
proof -
  define conn where "conn = (\<lambda>sa. is_connected Temporal.Past lone sa \<or> is_connected Temporal.Past sa lone)"
  define DW where "DW = dropWhile (\<lambda>x. \<not> conn x) sats"
  let ?L = "{lowest_out lone..highest_out lone}"
  have fsats: "\<And>s. s \<in> set sats \<Longrightarrow> lowest_tp s \<le> lowest_out s \<and> lowest_out s \<le> highest_out s \<and> highest_out s \<le> seq s"
    using fsats0 by blast
  have ov_conn: "\<And>s. s \<in> set sats \<Longrightarrow> ?L \<inter> {lowest_out s..highest_out s} \<noteq> {} \<Longrightarrow> conn s"
  proof -
    fix s assume s: "s \<in> set sats" and ne: "?L \<inter> {lowest_out s..highest_out s} \<noteq> {}"
    from ne obtain m where "m \<in> ?L" and "m \<in> {lowest_out s..highest_out s}" by blast
    hence "lowest_out lone \<le> highest_out s + 1 \<and> lowest_out s \<le> highest_out lone + 1" by auto
    thus "conn s" using conn_iff_OV[OF lonef fsats[OF s]] by (simp add: conn_def)
  qed
  have nonconn_disj: "\<And>s. s \<in> set sats \<Longrightarrow> \<not> conn s \<Longrightarrow> ?L \<inter> {lowest_out s..highest_out s} = {}"
    using ov_conn by blast
  show ?thesis
  proof (cases "list_all Not (map conn sats)")
    case True
    have allnc: "\<forall>s\<in>set sats. \<not> conn s" using True by (simp add: list_all_iff)
    have out_eq: "snd (insert_into_active_inner Temporal.Past sats lone True) = [lowest_out lone..<highest_out lone + 1]"
      using True by (simp add: insert_into_active_inner_def Let_def conn_def)
    have disj: "?L \<inter> (\<Union>s\<in>set sats. {lowest_out s..highest_out s}) = {}"
      using allnc nonconn_disj by blast
    have "set (snd (insert_into_active_inner Temporal.Past sats lone True)) = ?L"
      using out_eq by auto
    thus ?thesis using disj by auto
  next
    case False
    have out_eq: "snd (insert_into_active_inner Temporal.Past sats lone True)
        = snd (merge_sat_into_active Temporal.Past lone (map conn sats) sats)"
      using False by (simp add: insert_into_active_inner_def Let_def conn_def)
    have connects'_eq: "map snd (takeWhile (\<lambda>(b, s). b) (dropWhile (\<lambda>(b, s). \<not> b) (zip (map conn sats) sats)))
        = takeWhile conn DW"
      unfolding DW_def by (simp add: map_snd_dropWhile_zip_neg_id map_snd_takeWhile_zip_pos_id)
    have merge_snd: "snd (merge_sat_into_active Temporal.Past lone (map conn sats) sats)
        = novel_output [lowest_out lone..<highest_out lone + 1]
            (snd (chain_merge Temporal.Past lone (takeWhile conn DW) []))"
    proof -
      obtain cc oo where co: "chain_merge Temporal.Past lone (takeWhile conn DW) [] = (cc, oo)" by fastforce
      show ?thesis using connects'_eq co by (simp add: merge_sat_into_active_def Let_def)
    qed
    have Lset: "set [lowest_out lone..<highest_out lone + 1] = ?L" by auto
    have setout: "set (snd (insert_into_active_inner Temporal.Past sats lone True))
        = ?L - (\<Union>x\<in>set (takeWhile conn DW). {lowest_out x..highest_out x})"
    proof -
      have "set (snd (insert_into_active_inner Temporal.Past sats lone True))
          = set [lowest_out lone..<highest_out lone + 1] - set (snd (chain_merge Temporal.Past lone (takeWhile conn DW) []))"
        using out_eq merge_snd by (auto simp: novel_output_def)
      also have "\<dots> = ?L - (\<Union>x\<in>set (takeWhile conn DW). {lowest_out x..highest_out x})"
        using Lset by (simp add: chain_merge_out_set)
      finally show ?thesis .
    qed
    have part: "set sats = set (takeWhile (\<lambda>x. \<not> conn x) sats) \<union> set (takeWhile conn DW) \<union> set (dropWhile conn DW)"
    proof -
      have "set sats = set (takeWhile (\<lambda>x. \<not> conn x) sats) \<union> set (dropWhile (\<lambda>x. \<not> conn x) sats)"
        by (metis set_append takeWhile_dropWhile_id)
      also have "set (dropWhile (\<lambda>x. \<not> conn x) sats) = set (takeWhile conn DW) \<union> set (dropWhile conn DW)"
        unfolding DW_def by (metis set_append takeWhile_dropWhile_id)
      finally show ?thesis by auto
    qed
    have pre_nc: "\<forall>s\<in>set (takeWhile (\<lambda>x. \<not> conn x) sats). \<not> conn s"
      by (auto dest: set_takeWhileD)
    have gapnth: "\<forall>i j. i < j \<longrightarrow> j < length sats \<longrightarrow> Suc (highest_out (sats!i)) < lowest_out (sats!j)"
      using gap by (simp add: sorted_wrt_iff_nth_less)
    have ford: "\<forall>x\<in>set sats. lowest_tp x \<le> lowest_out x \<and> lowest_out x \<le> highest_out x \<and> highest_out x \<le> seq x"
      using fsats by blast
    have convex: "\<And>a b c. a \<le> b \<Longrightarrow> b \<le> c \<Longrightarrow> c < length sats \<Longrightarrow> conn (sats!a) \<Longrightarrow> conn (sats!c) \<Longrightarrow> conn (sats!b)"
      unfolding conn_def using conn_convex[OF gapnth ford lonef] by blast
    have post_nc: "\<forall>s\<in>set (dropWhile conn DW). \<not> conn s"
      unfolding DW_def
    proof (rule dropWhile_post_neg)
      fix a b c assume "a \<le> b" and "b \<le> c" and "c < length sats" and "conn (sats ! a)" and "conn (sats ! c)"
      then show "conn (sats ! b)" by (rule convex)
    qed
    have conn_in: "\<And>s. s \<in> set sats \<Longrightarrow> conn s \<Longrightarrow> s \<in> set (takeWhile conn DW)"
      using part pre_nc post_nc by blast
    have inter_eq: "?L \<inter> (\<Union>s\<in>set sats. {lowest_out s..highest_out s})
                  = ?L \<inter> (\<Union>x\<in>set (takeWhile conn DW). {lowest_out x..highest_out x})"
    proof
      show "?L \<inter> (\<Union>s\<in>set sats. {lowest_out s..highest_out s})
          \<subseteq> ?L \<inter> (\<Union>x\<in>set (takeWhile conn DW). {lowest_out x..highest_out x})"
      proof
        fix m assume "m \<in> ?L \<inter> (\<Union>s\<in>set sats. {lowest_out s..highest_out s})"
        then obtain s where mL: "m \<in> ?L" and s: "s \<in> set sats" and ms: "m \<in> {lowest_out s..highest_out s}" by blast
        have "?L \<inter> {lowest_out s..highest_out s} \<noteq> {}" using mL ms by blast
        hence "s \<in> set (takeWhile conn DW)" using conn_in[OF s] ov_conn[OF s] by blast
        thus "m \<in> ?L \<inter> (\<Union>x\<in>set (takeWhile conn DW). {lowest_out x..highest_out x})" using mL ms by blast
      qed
    next
      show "?L \<inter> (\<Union>x\<in>set (takeWhile conn DW). {lowest_out x..highest_out x})
          \<subseteq> ?L \<inter> (\<Union>s\<in>set sats. {lowest_out s..highest_out s})"
        using part by blast
    qed
    have "?L - (\<Union>x\<in>set (takeWhile conn DW). {lowest_out x..highest_out x})
        = ?L - (\<Union>s\<in>set sats. {lowest_out s..highest_out s})"
      using inter_eq by blast
    thus ?thesis using setout by simp
  qed
qed

section \<open>PART 1: \<beta>-input OUT leg\<close>

text \<open>Alive-inventory form of \<open>compute_sat_Inr_newreach\<close>: the fired Sat's output range
  is exactly the new anchor's qualifying reach.  Direct from the FULL @{const wf_Sat} that
  @{thm compute_sat_Inr_wf_Sat_alive} already produces from the alive slot + alive anchor.\<close>
lemma compute_sat_Inr_newreach_alive:
  assumes cs:   "compute_sat Temporal.Past i I obs pseq = (Inr lone, ov)"
      and wfobs: "wf_obs_seq obs"
      and inv:  "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> alive_tp fr I obs k}"
      and dist: "distinct pseq"
      and aht:  "alive_tp fr I obs i"
  shows "{lowest_out lone .. highest_out lone} =
         {m. (v, m, i) \<in> SEQ proj ooov\<alpha> (insert (v, i) ooov\<beta>)
             \<and> tp_qualifies I obs i m}"
proof -
  have wfl: "wf_Sat Temporal.Past proj I obs ooov\<alpha> (insert (v, i) ooov\<beta>) v lone"
    by (rule compute_sat_Inr_wf_Sat_alive[where proj=proj and v=v, OF cs wfobs inv dist aht])
  have lt: "lowest_tp lone = i" and ht: "highest_tp lone = i"
    using lone_output_bounds(1)[OF cs] lone_output_bounds(2)[OF cs] by simp_all
  have "{lowest_out lone..highest_out lone} =
        {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> (insert (v, i) ooov\<beta>) \<and> lowest_tp lone \<le> j \<and> j \<le> highest_tp lone
                \<and> tp_qualifies I obs j m}"
    using wfl by (simp add: wf_Sat_def)
  also have "\<dots> = {m. (v, m, i) \<in> SEQ proj ooov\<alpha> (insert (v, i) ooov\<beta>)
                     \<and> tp_qualifies I obs i m}"
    using lt ht by auto
  finally show ?thesis .
qed

text \<open>Per-cell \<beta> OUT heart at wf_Sats' (obs_ref = obs): the emitted output is EXACTLY the
  full-knowledge delta.  Inl \<Rightarrow> both sides empty (@{thm compute_sat_Inl_no_out_alive});
  Inr \<Rightarrow> geometric @{thm insert_into_active_inner_out_geom} (gap via
  @{thm output_gap_from_ordered'}) yields reach \<setminus> \<Union>(active ranges), which the two
  wf_Sats' bridges convert: soundness via @{thm active_out_imp_seq'} unconditionally, and
  completeness because every already-covered point of the new reach sits at
  \<open>m \<ge> lowest_out lone \<ge> i \<ge> fr\<close> (@{thm compute_sat_Inr_out_ge}), so its old witness is
  ALIVE (@{thm qual_ge_imp_alive}) and @{thm seq_imp_active_out_gc} applies.\<close>
lemma insert_beta_in_sats_out_gc:
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats' fr Temporal.Past proj I obs obs ooov\<alpha> ooov\<beta> v sats"
      and inv:   "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> alive_tp fr I obs k}"
      and dist:  "distinct pseq"
      and fri:   "fr \<le> i"
  shows "set (snd (insert_beta_in_sats sats Temporal.Past i I obs pseq))
       = {m. (v, m, i) \<in> SEQ proj ooov\<alpha> (insert (v, i) ooov\<beta>)
             \<and> tp_qualifies I obs i m
             \<and> \<not> (\<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j m)}"
  (is "_ = ?D")
proof -
  have aivi: "alive_tp fr I obs i" by (rule alive_tp_ge_fr[OF fri])
  obtain result ov where cs: "compute_sat Temporal.Past i I obs pseq = (result, ov)" by fastforce
  show ?thesis
  proof (cases result)
    case (Inl sq)
    have csInl: "compute_sat Temporal.Past i I obs pseq = (Inl sq, ov)" using cs Inl by simp
    have noout: "\<not> (\<exists>k. (v, k, i) \<in> SEQ proj ooov\<alpha> (insert (v, i) ooov\<beta>)
                       \<and> tp_qualifies I obs i k)"
      using compute_sat_Inl_no_out_alive[where proj = proj and v = v, OF csInl wfobs inv dist aivi] by simp
    have out0: "snd (insert_beta_in_sats sats Temporal.Past i I obs pseq) = []"
      using csInl by (simp add: insert_beta_in_sats_def insert_into_parked_def Let_def split: prod.split)
    have "?D = {}" using noout by blast
    thus ?thesis using out0 by simp
  next
    case (Inr lone)
    have csInr: "compute_sat Temporal.Past i I obs pseq = (Inr lone, ov)" using cs Inr by simp
    have out_eq: "snd (insert_beta_in_sats sats Temporal.Past i I obs pseq)
        = snd (insert_into_active_inner Temporal.Past (active sats) lone True)"
      using csInr by (simp add: insert_beta_in_sats_def insert_into_active_def Let_def split: prod.split)
    have lonef: "lowest_tp lone \<le> lowest_out lone \<and> lowest_out lone \<le> highest_out lone \<and> highest_out lone \<le> seq lone"
      by (rule compute_sat_Inr_lonef[OF wfobs csInr])
    from wf[unfolded wf_Sats'_def]
    have wfa: "\<forall>s\<in>set (active sats). wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s"
      and srt: "sorted_wrt (\<lambda>a b. highest_tp a < lowest_tp b) (active sats)"
      and nov: "\<not> overlap (active sats) Temporal.Past"
      and ord: "sorted_wrt (\<lambda>x y. highest_out x < lowest_out y) (active sats)" by blast+
    have fsats: "\<And>s. s \<in> set (active sats) \<Longrightarrow>
        lowest_tp s \<le> lowest_out s \<and> lowest_out s \<le> highest_out s \<and> highest_out s \<le> seq s"
      using wfa by (auto simp: wf_Sat'_def wf_Sat_pre_def)
    have gap: "sorted_wrt (\<lambda>x y. Suc (highest_out x) < lowest_out y) (active sats)"
      by (rule output_gap_from_ordered'[OF wfa srt nov ord])
    have uo: "set (snd (insert_into_active_inner Temporal.Past (active sats) lone True))
        = {lowest_out lone..highest_out lone} - (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
      by (rule insert_into_active_inner_out_geom[OF fsats gap lonef])
    have nr: "{lowest_out lone..highest_out lone}
        = {m. (v, m, i) \<in> SEQ proj ooov\<alpha> (insert (v, i) ooov\<beta>) \<and> tp_qualifies I obs i m}"
      by (rule compute_sat_Inr_newreach_alive[where proj = proj and v = v and ooov\<beta> = ooov\<beta>,
            OF csInr wfobs inv dist aivi])
    have frlo: "fr \<le> lowest_out lone"
      using compute_sat_Inr_out_ge[OF wfobs csInr] fri by simp
    have seteq: "{lowest_out lone..highest_out lone} - (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s}) = ?D"
    proof (rule set_eqI, rule iffI)
      fix m assume "m \<in> {lowest_out lone..highest_out lone} - (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
      hence mr: "m \<in> {lowest_out lone..highest_out lone}"
        and mn: "m \<notin> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})" by auto
      have mNEW: "(v, m, i) \<in> SEQ proj ooov\<alpha> (insert (v, i) ooov\<beta>) \<and> tp_qualifies I obs i m"
        using mr nr by auto
      have frm: "fr \<le> m" using mr frlo by auto
      have nold: "\<not> (\<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j m)"
      proof
        assume "\<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j m"
        then obtain j where seqj: "(v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta>"
          and tqj: "tp_qualifies I obs j m" by blast
        have aj: "alive_tp fr I obs j" by (rule qual_ge_imp_alive[OF wfobs tqj frm])
        from seq_imp_active_out_gc[OF wf seqj tqj aj]
        obtain s where "s \<in> set (active sats)" and "lowest_out s \<le> m \<and> m \<le> highest_out s" by blast
        thus False using mn by auto
      qed
      show "m \<in> ?D" using mNEW nold by blast
    next
      fix m assume "m \<in> ?D"
      hence mNEW: "(v, m, i) \<in> SEQ proj ooov\<alpha> (insert (v, i) ooov\<beta>)"
        and mq: "tp_qualifies I obs i m"
        and nold: "\<not> (\<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j m)" by blast+
      have mr: "m \<in> {lowest_out lone..highest_out lone}" using mNEW mq nr by auto
      have mn: "m \<notin> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
      proof
        assume "m \<in> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
        then obtain s where s: "s \<in> set (active sats)"
          and m1: "lowest_out s \<le> m" and m2: "m \<le> highest_out s" by auto
        from active_out_imp_seq'[OF wf s m1 m2] nold show False by blast
      qed
      show "m \<in> {lowest_out lone..highest_out lone} - (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
        using mr mn by blast
    qed
    show ?thesis using out_eq uo seteq by simp
  qed
qed

text \<open>Operator-level \<beta> OUT leg at wf_sincei' (obs_ref = obs).  Same conclusion as the
  full-knowledge \<open>insert_beta_out\<close>; the dropped domain equations are replaced by the
  invariant's None-branch emptiness (\<open>{alive \<alpha>-slot} = {}\<close>) and the global alive-\<beta>
  cell-existence conjunct, which make the fresh/off-cell buffers wf via
  @{thm wf_Sats'_empty_no_alive_beta}.\<close>
lemma insert_beta_out_gc:
  assumes wf: "wf_sincei' fr wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs obs attrs back_index sats_seqs"
      and fri: "fr \<le> i"
  shows "set (snd (insert_beta Temporal.Past (proj v) v i I obs sats_seqs))
       = {m. (v, m, i) \<in> SEQ proj ooov\<alpha> (insert (v, i) ooov\<beta>)
             \<and> tp_qualifies I obs i m
             \<and> \<not> (\<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j m)}"
  (is "_ = ?D")
proof -
  from wf[unfolded wf_sincei'_def] have wfobs: "wf_obs_seq obs" by blast
  from wf[unfolded wf_sincei'_def] have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key
                    \<and> wf_Sats' fr Temporal.Past proj I obs obs ooov\<alpha> ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
        \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> alive_tp fr I obs i})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> alive_tp fr I obs i} = {}"
    by auto
  from wf[unfolded wf_sincei'_def] have GLB: "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> alive_tp fr I obs j \<longrightarrow>
      (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats)" by blast
  show ?thesis
  proof (cases "sats_seqs (proj v)")
    case None
    have empt: "{k. (proj v, k) \<in> ooov\<alpha> \<and> alive_tp fr I obs k} = {}"
      using PKin[rule_format, of "proj v" v] None by simp
    have nvb: "\<forall>j. (v, j) \<in> ooov\<beta> \<longrightarrow> \<not> alive_tp fr I obs j"
    proof (intro allI impI notI)
      fix j assume "(v, j) \<in> ooov\<beta>" and "alive_tp fr I obs j"
      then obtain inner pseq sats where "sats_seqs (proj v) = Some (inner, pseq)"
        using GLB by blast
      thus False using None by simp
    qed
    have out_eq: "snd (insert_beta Temporal.Past (proj v) v i I obs sats_seqs)
        = snd (insert_beta_in_sats (Sats [] []) Temporal.Past i I obs [])"
      using None by (simp add: insert_beta_def Let_def split: prod.split)
    have wfe: "wf_Sats' fr Temporal.Past proj I obs obs ooov\<alpha> ooov\<beta> v (Sats [] [])"
      by (rule wf_Sats'_empty_no_alive_beta) (use nvb in blast)
    have inv0: "set ([] :: nat list) = {k. (proj v, k) \<in> ooov\<alpha> \<and> alive_tp fr I obs k}"
      using empt by simp
    have dist0: "distinct ([] :: nat list)" by simp
    show ?thesis
      using out_eq insert_beta_in_sats_out_gc[OF wfobs wfe inv0 dist0 fri] by simp
  next
    case (Some a)
    obtain inner pseq where sq: "sats_seqs (proj v) = Some (inner, pseq)" using Some by (cases a) auto
    have key: "distinct pseq \<and> (case inner v of
        Some sats \<Rightarrow> v \<in> fst ` ooov\<beta> \<and> proj v = proj v
                    \<and> wf_Sats' fr Temporal.Past proj I obs obs ooov\<alpha> ooov\<beta> v sats
      | None \<Rightarrow> True) \<and> proj v \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> (proj v) back_index) = dom inner
        \<and> (set pseq = {i. (proj v, i) \<in> ooov\<alpha> \<and> alive_tp fr I obs i})"
      using PKin[rule_format, of "proj v" v] sq by simp
    have dpseq: "distinct pseq" using key by simp
    have invp: "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> alive_tp fr I obs k}" using key by simp
    show ?thesis
    proof (cases "inner v")
      case None
      have nvb: "\<forall>j. (v, j) \<in> ooov\<beta> \<longrightarrow> \<not> alive_tp fr I obs j"
      proof (intro allI impI notI)
        fix j assume "(v, j) \<in> ooov\<beta>" and "alive_tp fr I obs j"
        then obtain inner' pseq' sats' where l1: "sats_seqs (proj v) = Some (inner', pseq')"
          and l2: "inner' v = Some sats'" using GLB by blast
        have "inner' = inner" using l1 sq by simp
        thus False using l2 None by simp
      qed
      have out_eq: "snd (insert_beta Temporal.Past (proj v) v i I obs sats_seqs)
          = snd (insert_beta_in_sats (Sats [] []) Temporal.Past i I obs pseq)"
        using sq None by (simp add: insert_beta_def Let_def split: prod.split)
      have wfe: "wf_Sats' fr Temporal.Past proj I obs obs ooov\<alpha> ooov\<beta> v (Sats [] [])"
        by (rule wf_Sats'_empty_no_alive_beta) (use nvb in blast)
      show ?thesis using out_eq insert_beta_in_sats_out_gc[OF wfobs wfe invp dpseq fri] by simp
    next
      case (Some sats0)
      have wfsats: "wf_Sats' fr Temporal.Past proj I obs obs ooov\<alpha> ooov\<beta> v sats0"
        using key Some by (auto split: option.splits)
      have out_eq: "snd (insert_beta Temporal.Past (proj v) v i I obs sats_seqs)
          = snd (insert_beta_in_sats sats0 Temporal.Past i I obs pseq)"
        using sq Some by (simp add: insert_beta_def Let_def split: prod.split)
      show ?thesis using out_eq insert_beta_in_sats_out_gc[OF wfobs wfsats invp dpseq fri] by simp
    qed
  qed
qed

section \<open>PART 2: \<alpha>-input OUT leg\<close>

text \<open>Alive-anchor characterisation of the \<alpha>-path emissions: every point that
  @{const update_alpha_sats} emits at the wf_Sats' state carries a REAL, obs-qualifying,
  ALIVE-anchored SEQ witness over the grown \<alpha>-set.  The three sources: fired parked Seqs
  (anchor beta_tp, alive by alive_park; full wf_Sat via
  @{thm compute_sat_Inr_wf_Sat_mem_alive} after the interval-walk\<rightarrow>pseq' rewrite),
  @{const update_sat} band extensions (lower side IMPOSSIBLE by @{thm qual_band_grow} +
  sat_endpoints_ok, upper side anchored at the alive highest_tp via
  @{thm qual_band_in_range}), and the merge outputs (absorbed into the other two by
  @{thm update_sats_time_out''_absorb} modulo the old-reach filter).\<close>
lemma update_alpha_emit_anchored:
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats' fr Temporal.Past proj I obs obs ooov\<alpha> ooov\<beta> v sats"
      and inv':  "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>' \<and> alive_tp fr I obs k}"
      and dist': "distinct pseq'"
      and sub:   "ooov\<alpha> \<subseteq> ooov\<alpha>'"
      and m:     "m \<in> set (snd (update_alpha_sats Temporal.Past sats pseq' obs I))"
  shows "\<exists>a. (v, m, a) \<in> SEQ proj ooov\<alpha>' ooov\<beta> \<and> tp_qualifies I obs a m \<and> alive_tp fr I obs a"
proof -
  define active' where "active' = map (\<lambda>sat. pseq_fn_sat Temporal.Past sat pseq') (active sats)"
  define parked' where "parked' = map (\<lambda>sat. pseq_fn_seq Temporal.Past sat pseq') (parked sats)"
  have ua: "update_alpha_sats Temporal.Past sats pseq' obs I = update_sats_time Temporal.Past (Sats active' parked') obs I"
    by (simp add: update_alpha_sats_def Let_def active'_def parked'_def)
  obtain prk unp out where sp: "split_on_opt_time_passive Temporal.Past parked' [] [] [] obs I = (prk, unp, out)"
    by (cases "split_on_opt_time_passive Temporal.Past parked' [] [] [] obs I") auto
  obtain kept upd out' where sa: "split_on_opt_time_active Temporal.Past active' [] [] [] obs I = (kept, upd, out')"
    by (cases "split_on_opt_time_active Temporal.Past active' [] [] [] obs I") auto
  obtain nact out'' where au: "apply_updates_list Temporal.Past kept (unp @ upd) [] = (nact, out'')"
    by (cases "apply_updates_list Temporal.Past kept (unp @ upd) []") auto
  have snd_eq: "snd (update_alpha_sats Temporal.Past sats pseq' obs I)
      = filter (\<lambda>q. q \<notin> set (concat (map (\<lambda>s. [lowest_out s ..< highest_out s + 1]) active'))) (List.remdups (out @ out' @ out''))"
    using ua sp sa au by (simp add: update_sats_time_def Let_def)
  have wfa: "\<forall>s\<in>set (active sats). wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s"
    using wf by (simp add: wf_Sats'_def)
  have act'_bounds: "\<forall>s\<in>set active'. lowest_tp s \<le> lowest_out s \<and> lowest_out s \<le> highest_out s \<and> highest_out s \<le> seq s"
  proof
    fix s assume "s \<in> set active'"
    then obtain s0 where s0: "s0 \<in> set (active sats)" and se: "s = pseq_fn_sat Temporal.Past s0 pseq'"
      unfolding active'_def by auto
    have "lowest_tp s0 \<le> lowest_out s0 \<and> lowest_out s0 \<le> highest_out s0 \<and> highest_out s0 \<le> seq s0"
      using wfa s0 by (auto simp: wf_Sat'_def wf_Sat_pre_def)
    thus "lowest_tp s \<le> lowest_out s \<and> lowest_out s \<le> highest_out s \<and> highest_out s \<le> seq s"
      using se by (auto simp: pseq_fn_sat_def Let_def)
  qed
  have mem: "m \<in> set (out @ out' @ out'')"
    and notold: "m \<notin> (\<Union>s\<in>set active'. {lowest_out s..highest_out s})"
    using m unfolding snd_eq by auto
  have out''_abs: "set out'' \<subseteq> set out \<union> set out' \<union> (\<Union>s\<in>set active'. {lowest_out s..highest_out s})"
    by (rule update_sats_time_out''_absorb[OF act'_bounds sp sa au])
  have mem2: "m \<in> set out \<or> m \<in> set out'"
  proof -
    from mem have m3: "m \<in> set out \<or> m \<in> set out' \<or> m \<in> set out''"
      by (simp only: set_append Un_iff)
    show ?thesis
    proof (cases "m \<in> set out''")
      case True
      from True out''_abs have "m \<in> set out \<union> set out' \<union> (\<Union>s\<in>set active'. {lowest_out s..highest_out s})"
        by (rule rev_subsetD)
      hence "m \<in> set out \<or> m \<in> set out' \<or> m \<in> (\<Union>s\<in>set active'. {lowest_out s..highest_out s})"
        by blast
      thus ?thesis using notold by blast
    next
      case False
      thus ?thesis using m3 by blast
    qed
  qed
  show ?thesis
  proof (cases "m \<in> set out")
    case True
    have unp_out: "set out = (\<Union>s\<in>set unp. {lowest_out s..highest_out s})"
    proof -
      have "set (snd (snd (split_on_opt_time_passive Temporal.Past parked' [] [] [] obs I)))
          = (\<Union>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Past parked' [] [] [] obs I))). {lowest_out s..highest_out s})"
        by (rule split_passive_out_unparked_gen) simp
      thus ?thesis using sp by simp
    qed
    from True unp_out obtain u where u: "u \<in> set unp"
      and mu: "lowest_out u \<le> m" "m \<le> highest_out u" by auto
    have "set unp = set ([] :: Sat list) \<union> {sv. \<exists>s\<in>set parked'. \<exists>ov. compute_sat Temporal.Past (beta_tp s) I obs
             [beta_tp s ..< Suc (sequence s)] = (Inr sv, ov)}"
      using split_passive_new_set[of parked' "[]" "[]" "[]" obs I] sp by simp
    with u obtain s0 ov where s0: "s0 \<in> set parked'"
      and cs: "compute_sat Temporal.Past (beta_tp s0) I obs [beta_tp s0 ..< Suc (sequence s0)] = (Inr u, ov)"
      by auto
    have ready: "(v, beta_tp s0) \<in> ooov\<beta> \<and> sequence s0 = up (get_pseq Temporal.Past (beta_tp s0) pseq')
               \<and> alive_tp fr I obs (beta_tp s0)"
      using update_alpha_parked'_ready'[OF wfobs wf inv' dist' sub] s0
      unfolding parked'_def by blast
    have memb: "(v, beta_tp s0) \<in> ooov\<beta>" and seqr: "sequence s0 = up (get_pseq Temporal.Past (beta_tp s0) pseq')"
      and aliveb: "alive_tp fr I obs (beta_tp s0)" using ready by blast+
    have tpS: "beta_tp s0 \<le> sequence s0" using seqr by (simp add: up_get_pseq_Past_ge)
    have gp_eq: "get_pseq Temporal.Past (beta_tp s0) [beta_tp s0 ..< Suc (sequence s0)] = get_pseq Temporal.Past (beta_tp s0) pseq'"
    proof -
      have "get_pseq Temporal.Past (beta_tp s0) [beta_tp s0 ..< Suc (sequence s0)] = Ranges.Range (beta_tp s0) (sequence s0)"
        by (rule get_pseq_upt[OF tpS])
      also have "... = Ranges.Range (beta_tp s0) (up (get_pseq Temporal.Past (beta_tp s0) pseq'))" using seqr by simp
      also have "... = get_pseq Temporal.Past (beta_tp s0) pseq'" by (simp add: get_pseq_def)
      finally show ?thesis .
    qed
    have cs_pseq: "compute_sat Temporal.Past (beta_tp s0) I obs pseq' = (Inr u, ov)"
      using cs by (simp add: compute_sat_def gp_eq del: upt_Suc)
    have wfu: "wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v u"
      by (rule compute_sat_Inr_wf_Sat_mem_alive[where proj=proj and v=v,
            OF cs_pseq wfobs inv' dist' aliveb memb])
    have lt: "lowest_tp u = beta_tp s0" and ht: "highest_tp u = beta_tp s0"
      using compute_sat_Inr_shape[OF cs_pseq] by simp_all
    have setu: "{lowest_out u..highest_out u} =
        {q. \<exists>j. (v, q, j) \<in> SEQ proj ooov\<alpha>' ooov\<beta> \<and> lowest_tp u \<le> j \<and> j \<le> highest_tp u
                \<and> tp_qualifies I obs j q}"
      using wfu by (simp add: wf_Sat_def)
    have mIn: "m \<in> {lowest_out u..highest_out u}" using mu by simp
    from mIn[unfolded setu] obtain j where seqj: "(v, m, j) \<in> SEQ proj ooov\<alpha>' ooov\<beta>"
      and jb: "lowest_tp u \<le> j" "j \<le> highest_tp u" and tqj: "tp_qualifies I obs j m" by auto
    have jeq: "j = beta_tp s0" using jb lt ht by simp
    show ?thesis using seqj tqj aliveb jeq by auto
  next
    case False
    have mo': "m \<in> set out'" using mem2 False by simp
    have "m \<in> set ([] :: nat list) \<or> (\<exists>a\<in>set active'. m \<in> set (snd (update_sat Temporal.Past a
        (qual_band I obs (lowest_tp a) (Ranges.Range (lowest_tp a) (seq a)))
        (qual_band I obs (highest_tp a) (Ranges.Range (lowest_tp a) (seq a))))))"
      using split_active_out_trace[of m active' "[]" "[]" "[]" obs I] mo' sa by simp
    then obtain a' where a': "a' \<in> set active'"
      and ma': "m \<in> set (snd (update_sat Temporal.Past a'
          (qual_band I obs (lowest_tp a') (Ranges.Range (lowest_tp a') (seq a')))
          (qual_band I obs (highest_tp a') (Ranges.Range (lowest_tp a') (seq a')))))"
      by auto
    from a' obtain s0 where s0: "s0 \<in> set (active sats)"
      and ae: "a' = pseq_fn_sat Temporal.Past s0 pseq'" unfolding active'_def by auto
    have geom: "lowest_tp a' = lowest_tp s0 \<and> highest_tp a' = highest_tp s0"
      using ae by (simp add: pseq_fn_sat_geom)
    have outg: "lowest_out a' = lowest_out s0 \<and> highest_out a' = highest_out s0"
      using ae by (simp add: pseq_fn_sat_out)
    have seqfm: "seq a' = max (seq s0) (up (get_pseq Temporal.Past (highest_tp s0) pseq'))"
      using ae by (simp add: pseq_fn_sat_def Let_def)
    have seqle: "seq s0 \<le> seq a'" using seqfm by simp
    have wfs0: "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s0" using wfa s0 by blast
    have pre0: "wf_Sat_pre Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s0" by (rule wf_Sat'_imp_pre[OF wfs0])
    have htho: "highest_tp s0 \<le> highest_out s0" and hoseq: "highest_out s0 \<le> seq s0"
      and beta_ht: "(v, highest_tp s0) \<in> ooov\<beta>"
      and run_pre: "\<forall>k\<in>{highest_tp s0 + 1..seq s0}. (proj v, k) \<in> ooov\<alpha>"
      using pre0 by (auto simp: wf_Sat_pre_Past_unfold)
    have eok: "sat_endpoints_ok I obs s0"
      using wf s0 by (simp add: wf_Sats'_def)
    from eok obtain a1 b1 a2 b2 where
      pa0: "qual_band I obs (lowest_tp s0) (Ranges.Range (lowest_tp s0) (seq s0)) = Ranges.Range a1 b1"
      and ca0: "qual_band I obs (highest_tp s0) (Ranges.Range (lowest_tp s0) (seq s0)) = Ranges.Range a2 b2"
      and lo_eq: "lowest_out s0 = max a1 (lowest_tp s0)"
      and ho_eq: "highest_out s0 = min b2 (seq s0)"
      and a2ho: "a2 \<le> highest_out s0"
      by (auto simp: sat_endpoints_ok_def)
    from update_sat_out_cases[OF ma']
    have cases: "(\<exists>aa bb. qual_band I obs (lowest_tp a') (Ranges.Range (lowest_tp a') (seq a')) = Ranges.Range aa bb
                    \<and> aa \<le> m \<and> m < lowest_out a')
        \<or> (\<exists>cc dd. qual_band I obs (highest_tp a') (Ranges.Range (lowest_tp a') (seq a')) = Ranges.Range cc dd
                    \<and> highest_out a' < m \<and> m \<le> dd)"
      and mfrm: "lowest_tp a' \<le> m" and mseq: "m \<le> seq a'" by blast+
    show ?thesis
      using cases
    proof (elim disjE exE conjE)
      \<comment> \<open>LOWER side: impossible in the \<alpha> path — the band Min is stable under walk growth
         (qual_band_grow) and sat_endpoints_ok pins the old lowest_out at that Min.\<close>
      fix aa bb assume prE: "qual_band I obs (lowest_tp a') (Ranges.Range (lowest_tp a') (seq a')) = Ranges.Range aa bb"
        and aam: "aa \<le> m" and mlo: "m < lowest_out a'"
      from qual_band_grow[OF pa0 seqle] obtain b1' where
        prE': "qual_band I obs (lowest_tp s0) (Ranges.Range (lowest_tp s0) (seq a')) = Ranges.Range a1 b1'"
        by blast
      have aaeq: "aa = a1" using prE prE' geom by simp
      have "max a1 (lowest_tp s0) \<le> m" using aam aaeq mfrm geom by simp
      hence "lowest_out a' \<le> m" using lo_eq outg by simp
      with mlo have False by simp
      thus ?thesis ..
    next
      \<comment> \<open>UPPER side: the emitted point sits inside the (gapless) highest_tp band, so it
         obs-qualifies from the ALIVE highest_tp, and its run is real (frame + alive walk).\<close>
      fix cc dd assume crE: "qual_band I obs (highest_tp a') (Ranges.Range (lowest_tp a') (seq a')) = Ranges.Range cc dd"
        and hom: "highest_out a' < m" and mdd: "m \<le> dd"
      from qual_band_grow[OF ca0 seqle] obtain b2' where
        crE': "qual_band I obs (highest_tp s0) (Ranges.Range (lowest_tp s0) (seq a')) = Ranges.Range a2 b2'"
        by blast
      have cceq: "cc = a2" and ddeq: "dd = b2'" using crE crE' geom by simp_all
      have a2m: "a2 \<le> m" using a2ho hom outg by simp
      have inb: "in_range m (qual_band I obs (highest_tp s0) (Ranges.Range (lowest_tp s0) (seq a')))"
        using crE' a2m mdd ddeq by (simp add: in_range_def)
      have qm: "tp_qualifies I obs (highest_tp s0) m"
        and inr: "in_range m (Ranges.Range (lowest_tp s0) (seq a'))"
        using qual_band_in_range[OF wfobs] inb by blast+
      have run: "\<forall>k\<in>{highest_tp s0 + 1..<m + 1}. (proj v, k) \<in> ooov\<alpha>'"
      proof
        fix k assume k: "k \<in> {highest_tp s0 + 1..<m + 1}"
        hence htk: "highest_tp s0 < k" and km: "k \<le> m" by auto
        show "(proj v, k) \<in> ooov\<alpha>'"
        proof (cases "k \<le> seq s0")
          case True
          have "(proj v, k) \<in> ooov\<alpha>" using run_pre htk True by auto
          thus ?thesis using sub by blast
        next
          case False
          have kW: "k \<le> up (get_pseq Temporal.Past (highest_tp s0) pseq')"
          proof -
            have "seq s0 < m" using False km by simp
            hence "seq a' = up (get_pseq Temporal.Past (highest_tp s0) pseq')"
              using seqfm mseq by (auto simp: max_def split: if_splits)
            thus ?thesis using km mseq by simp
          qed
          show ?thesis
            by (rule get_pseq_run_alpha_alive[where proj=proj and v=v and fr=fr and I=I and obs_ref=obs,
                  OF inv' htk kW])
        qed
      qed
      have htm: "highest_tp s0 \<le> m" using htho hom outg by simp
      have seqm: "(v, m, highest_tp s0) \<in> SEQ proj ooov\<alpha>' ooov\<beta>"
        using htm beta_ht run by (auto simp: SEQ_def)
      have aht: "alive_tp fr I obs (highest_tp s0)"
        using wf s0 by (simp add: wf_Sats'_def alive_act_def)
      show ?thesis using seqm qm aht by blast
    qed
  qed
qed

text \<open>Per-cell \<alpha> OUT heart at wf_Sats': the emitted output IS the full-knowledge SINCE
  delta over the grown \<alpha>-set.  \<open>newge\<close> ties the growth to the frontier (all new \<alpha>
  positions at this key are \<ge> fr) — instantiated with \<open>\<alpha>' = insert (v, i) ooov\<alpha>\<close>,
  \<open>fr \<le> i\<close> at the operator level.  \<subseteq> via the alive emission anchor (a delta-free
  emitted point would be old news anchored alive, hence inside the old reach, hence
  filtered); \<supseteq> via the result-state coverage (the delta witness's run must use a new
  \<ge>-frontier position, so the witness is alive and the result wf_Sats' covers it).\<close>
lemma update_alpha_out_gc:
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats' fr Temporal.Past proj I obs obs ooov\<alpha> ooov\<beta> v sats"
      and inv':  "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>' \<and> alive_tp fr I obs k}"
      and dist': "distinct pseq'"
      and sub:   "ooov\<alpha> \<subseteq> ooov\<alpha>'"
      and newge: "\<And>k. (proj v, k) \<in> ooov\<alpha>' \<Longrightarrow> (proj v, k) \<notin> ooov\<alpha> \<Longrightarrow> fr \<le> k"
  shows "set (snd (update_alpha_sats Temporal.Past sats pseq' obs I))
       = {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha>' ooov\<beta> \<and> tp_qualifies I obs j m}
         - {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j m}"
proof -
  have wf'': "wf_Sats' fr Temporal.Past proj I obs obs ooov\<alpha>' ooov\<beta> v
                (fst (update_alpha_sats Temporal.Past sats pseq' obs I))"
    by (rule wf_Sats'_update_alpha_sats[OF wfobs wf inv' dist' sub])
  define active' where "active' = map (\<lambda>sat. pseq_fn_sat Temporal.Past sat pseq') (active sats)"
  define parked' where "parked' = map (\<lambda>sat. pseq_fn_seq Temporal.Past sat pseq') (parked sats)"
  have ua: "update_alpha_sats Temporal.Past sats pseq' obs I = update_sats_time Temporal.Past (Sats active' parked') obs I"
    by (simp add: update_alpha_sats_def Let_def active'_def parked'_def)
  obtain prk unp out where sp: "split_on_opt_time_passive Temporal.Past parked' [] [] [] obs I = (prk, unp, out)"
    by (cases "split_on_opt_time_passive Temporal.Past parked' [] [] [] obs I") auto
  obtain kept upd out' where sa: "split_on_opt_time_active Temporal.Past active' [] [] [] obs I = (kept, upd, out')"
    by (cases "split_on_opt_time_active Temporal.Past active' [] [] [] obs I") auto
  obtain nact out'' where au: "apply_updates_list Temporal.Past kept (unp @ upd) [] = (nact, out'')"
    by (cases "apply_updates_list Temporal.Past kept (unp @ upd) []") auto
  have snd_eq: "snd (update_alpha_sats Temporal.Past sats pseq' obs I)
      = filter (\<lambda>q. q \<notin> set (concat (map (\<lambda>s. [lowest_out s ..< highest_out s + 1]) active'))) (List.remdups (out @ out' @ out''))"
    using ua sp sa au by (simp add: update_sats_time_def Let_def)
  have nact_eq: "active (fst (update_alpha_sats Temporal.Past sats pseq' obs I)) = nact"
    using ua sp sa au by (simp add: update_sats_time_def Let_def)
  have av'_out: "(\<Union>s\<in>set active'. {lowest_out s..highest_out s}) = (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
    by (auto simp: active'_def pseq_fn_sat_out)
  show ?thesis
  proof (rule set_eqI, rule iffI)
    fix m assume mo: "m \<in> set (snd (update_alpha_sats Temporal.Past sats pseq' obs I))"
    obtain a where seqa: "(v, m, a) \<in> SEQ proj ooov\<alpha>' ooov\<beta>"
      and tqa: "tp_qualifies I obs a m" and aa: "alive_tp fr I obs a"
      using update_alpha_emit_anchored[OF wfobs wf inv' dist' sub mo] by blast
    have mnc: "m \<notin> set (concat (map (\<lambda>s. [lowest_out s ..< highest_out s + 1]) active'))"
      using mo unfolding snd_eq by simp
    have notold: "m \<notin> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
      using mnc av'_out by fastforce
    have mNEW: "m \<in> {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha>' ooov\<beta> \<and> tp_qualifies I obs j m}"
      using seqa tqa by blast
    have mNOTOLD: "m \<notin> {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j m}"
    proof
      assume "m \<in> {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j m}"
      then obtain j where seqj: "(v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta>"
        and tqj: "tp_qualifies I obs j m" by blast
      show False
      proof (cases "\<forall>k\<in>{a + 1..<m + 1}. (proj v, k) \<in> ooov\<alpha>")
        case True
        have am: "a \<le> m" and abeta: "(v, a) \<in> ooov\<beta>" using seqa by (auto simp: SEQ_def)
        have seqa_old: "(v, m, a) \<in> SEQ proj ooov\<alpha> ooov\<beta>" using am abeta True by (auto simp: SEQ_def)
        from seq_imp_active_out_gc[OF wf seqa_old tqa aa]
        obtain s where "s \<in> set (active sats)" and "lowest_out s \<le> m \<and> m \<le> highest_out s" by blast
        thus False using notold by auto
      next
        case False
        then obtain k where kr: "k \<in> {a + 1..<m + 1}" and knot: "(proj v, k) \<notin> ooov\<alpha>" by blast
        have kin: "(proj v, k) \<in> ooov\<alpha>'" using seqa kr by (auto simp: SEQ_def)
        have frk: "fr \<le> k" using newge[OF kin knot] .
        have frm: "fr \<le> m" using frk kr by auto
        have aj: "alive_tp fr I obs j" by (rule qual_ge_imp_alive[OF wfobs tqj frm])
        from seq_imp_active_out_gc[OF wf seqj tqj aj]
        obtain s where "s \<in> set (active sats)" and "lowest_out s \<le> m \<and> m \<le> highest_out s" by blast
        thus False using notold by auto
      qed
    qed
    show "m \<in> {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha>' ooov\<beta> \<and> tp_qualifies I obs j m}
             - {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j m}"
      using mNEW mNOTOLD by blast
  next
    fix m assume "m \<in> {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha>' ooov\<beta> \<and> tp_qualifies I obs j m}
             - {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j m}"
    then obtain j where seqj: "(v, m, j) \<in> SEQ proj ooov\<alpha>' ooov\<beta>"
      and tqj: "tp_qualifies I obs j m"
      and mold: "m \<notin> {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j m}" by blast
    have frm: "fr \<le> m"
    proof -
      have "\<not> (\<forall>k\<in>{j + 1..<m + 1}. (proj v, k) \<in> ooov\<alpha>)"
      proof
        assume allold: "\<forall>k\<in>{j + 1..<m + 1}. (proj v, k) \<in> ooov\<alpha>"
        have jm: "j \<le> m" and jbeta: "(v, j) \<in> ooov\<beta>" using seqj by (auto simp: SEQ_def)
        have "(v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta>" using jm jbeta allold by (auto simp: SEQ_def)
        thus False using tqj mold by blast
      qed
      then obtain k where kr: "k \<in> {j + 1..<m + 1}" and knot: "(proj v, k) \<notin> ooov\<alpha>" by blast
      have kin: "(proj v, k) \<in> ooov\<alpha>'" using seqj kr by (auto simp: SEQ_def)
      have "fr \<le> k" using newge[OF kin knot] .
      thus ?thesis using kr by auto
    qed
    have aj: "alive_tp fr I obs j" by (rule qual_ge_imp_alive[OF wfobs tqj frm])
    have mnew_cov: "m \<in> (\<Union>s\<in>set nact. {lowest_out s..highest_out s})"
      using seq_imp_active_out_gc[OF wf'' seqj tqj aj] nact_eq by auto
    have mold_cov: "m \<notin> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
    proof
      assume "m \<in> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
      then obtain s where s: "s \<in> set (active sats)"
        and m1: "lowest_out s \<le> m" and m2: "m \<le> highest_out s" by auto
      from active_out_imp_seq'[OF wf s m1 m2] mold show False by blast
    qed
    \<comment> \<open>claimA: new reach \<subseteq> old reach \<union> emitted, via the ' kept/updates machinery\<close>
    have kc: "\<forall>a\<in>set kept. wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v a"
     and kc2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) kept"
     and kc4: "\<not> overlap kept Temporal.Past"
     and kc6: "\<forall>a\<in>set kept. sat_endpoints_ok I obs a"
      using update_alpha_sats_kept_wf'[OF wfobs wf inv' dist' sub] sa by (auto simp: active'_def)
    have uwf: "\<forall>x\<in>set (unp @ upd). wf_Sat Temporal.Past proj I obs ooov\<alpha>' ooov\<beta> v x \<and> sat_endpoints_ok I obs x"
      using update_alpha_sats_updates_wf'[OF wfobs wf inv' dist' sub] sp sa
      by (simp add: active'_def parked'_def)
    have aul_sub: "(\<Union>s\<in>set nact. {lowest_out s..highest_out s})
        \<subseteq> (\<Union>s\<in>set kept. {lowest_out s..highest_out s}) \<union> (\<Union>s\<in>set (unp @ upd). {lowest_out s..highest_out s})"
      using apply_updates_list_reach_subset[OF wfobs kc kc2 kc4 kc6 uwf] au by simp
    have kept_sub: "set kept \<subseteq> set active'"
      using split_active_old_subset[of active' "[]" "[]" "[]" obs I] sa by simp
    have unp_out: "(\<Union>s\<in>set unp. {lowest_out s..highest_out s}) = set out"
    proof -
      have "set (snd (snd (split_on_opt_time_passive Temporal.Past parked' [] [] [] obs I)))
          = (\<Union>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Past parked' [] [] [] obs I))). {lowest_out s..highest_out s})"
        by (rule split_passive_out_unparked_gen) simp
      thus ?thesis using sp by auto
    qed
    have act'_bounds: "\<forall>s\<in>set active'. lowest_tp s \<le> lowest_out s \<and> lowest_out s \<le> highest_out s \<and> highest_out s \<le> seq s"
    proof
      fix s assume "s \<in> set active'"
      then obtain s0 where s0: "s0 \<in> set (active sats)" and se: "s = pseq_fn_sat Temporal.Past s0 pseq'"
        unfolding active'_def by auto
      have "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s0" using wf s0 by (simp add: wf_Sats'_def)
      hence "lowest_tp s0 \<le> lowest_out s0 \<and> lowest_out s0 \<le> highest_out s0 \<and> highest_out s0 \<le> seq s0"
        by (auto simp: wf_Sat'_def wf_Sat_pre_def)
      thus "lowest_tp s \<le> lowest_out s \<and> lowest_out s \<le> highest_out s \<and> highest_out s \<le> seq s"
        using se by (auto simp: pseq_fn_sat_def Let_def)
    qed
    have upd_sub: "(\<Union>s\<in>set upd. {lowest_out s..highest_out s}) \<subseteq> (\<Union>s\<in>set active'. {lowest_out s..highest_out s}) \<union> set out'"
    proof -
      have "(\<Union>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Past active' [] [] [] obs I))). {lowest_out s..highest_out s})
          \<subseteq> (\<Union>s\<in>set ([]::Sat list). {lowest_out s..highest_out s}) \<union> (\<Union>s\<in>set active'. {lowest_out s..highest_out s})
            \<union> set (snd (snd (split_on_opt_time_active Temporal.Past active' [] [] [] obs I)))"
        by (rule split_active_upd_reach[OF act'_bounds])
      thus ?thesis using sa by simp
    qed
    have memout: "m \<in> set (out @ out' @ out'')"
    proof -
      from mnew_cov aul_sub have "m \<in> (\<Union>s\<in>set kept. {lowest_out s..highest_out s})
          \<or> m \<in> (\<Union>s\<in>set unp. {lowest_out s..highest_out s}) \<or> m \<in> (\<Union>s\<in>set upd. {lowest_out s..highest_out s})"
      proof -
        from mnew_cov aul_sub have "m \<in> (\<Union>s\<in>set kept. {lowest_out s..highest_out s})
            \<union> (\<Union>s\<in>set (unp @ upd). {lowest_out s..highest_out s})" by (rule rev_subsetD)
        thus ?thesis by (simp only: set_append UN_Un Un_iff)
      qed
      then show ?thesis
      proof (elim disjE)
        assume "m \<in> (\<Union>s\<in>set kept. {lowest_out s..highest_out s})"
        hence "m \<in> (\<Union>s\<in>set active'. {lowest_out s..highest_out s})" using kept_sub by auto
        hence False using av'_out mold_cov by auto
        thus ?thesis ..
      next
        assume "m \<in> (\<Union>s\<in>set unp. {lowest_out s..highest_out s})"
        thus ?thesis using unp_out by auto
      next
        assume mu2: "m \<in> (\<Union>s\<in>set upd. {lowest_out s..highest_out s})"
        from mu2 upd_sub
        have "m \<in> (\<Union>s\<in>set active'. {lowest_out s..highest_out s}) \<union> set out'" by (rule rev_subsetD)
        hence "m \<in> (\<Union>s\<in>set active'. {lowest_out s..highest_out s}) \<or> m \<in> set out'" by (simp only: Un_iff)
        thus ?thesis using av'_out mold_cov by auto
      qed
    qed
    have notoldc: "m \<notin> set (concat (map (\<lambda>s. [lowest_out s ..< highest_out s + 1]) active'))"
      using mold_cov av'_out by fastforce
    show "m \<in> set (snd (update_alpha_sats Temporal.Past sats pseq' obs I))"
      unfolding snd_eq using memout notoldc by auto
  qed
qed

text \<open>Operator-level \<alpha> OUT leg at wf_sincei' (obs_ref = obs): the packaged SINCE delta.
  The base's wf_back_index legs are replaced: every novel pair's run must use the new
  \<open>(v, i)\<close>, pushing the output \<ge> fr, so the pair's \<beta>-anchor is ALIVE and the invariant's
  cell-existence conjunct provides the stored cell (\<open>novelcell\<close>); the per-key \<beta>-domain
  equation (G1) then locates its \<beta>-key inside \<open>back_index_all_\<beta> v back_index\<close>.\<close>
lemma insert_alpha_out_gc:
  assumes wf: "wf_sincei' fr wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs obs attrs back_index sats_seqs"
      and fri: "fr \<le> i"
  shows "set (List.maps (\<lambda>(w, is). map (\<lambda>m. output.Val m w) is)
              (snd (insert_alpha Temporal.Past v i obs I (back_index_add_\<alpha> v back_index) sats_seqs)))
       = (\<lambda>(w, m). output.Val m w) ` (SINCE I obs attrs (insert (v, i) ooov\<alpha>) ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>)"
proof -
  let ?\<alpha>' = "insert (v, i) ooov\<alpha>"
  let ?bi' = "back_index_add_\<alpha> v back_index"
  from wf[unfolded wf_sincei'_def] have Sobs: "wf_obs_seq obs"
    and S3: "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)"
    and S5: "attrs (1 :: 2) = fv_tra \<alpha>" and S6: "attrs (2 :: 2) = fv_tra \<beta>" by auto
  from wf[unfolded wf_sincei'_def] have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key
                    \<and> wf_Sats' fr Temporal.Past proj I obs obs ooov\<alpha> ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
        \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> alive_tp fr I obs i})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> alive_tp fr I obs i} = {}"
    by auto
  from wf[unfolded wf_sincei'_def] have GLB: "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> alive_tp fr I obs j \<longrightarrow>
      (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats)" by blast
  have pj: "perm_tuple (attrs 2) (attrs 1) = proj" using S3 S5 S6 by simp
  have since_seq: "\<And>w m A. ((w, m) \<in> SINCE I obs attrs A ooov\<beta>)
        = (\<exists>j. (w, m, j) \<in> SEQ proj A ooov\<beta> \<and> tp_qualifies I obs j m)"
    by (auto simp: SINCE_def SEQ_def pj)
  define D where "D = (\<lambda>w. {m. \<exists>j. (w, m, j) \<in> SEQ proj ?\<alpha>' ooov\<beta> \<and> tp_qualifies I obs j m}
                          - {m. \<exists>j. (w, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j m})"
  have Dchar: "\<And>w. D w = {m. (w, m) \<in> SINCE I obs attrs ?\<alpha>' ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>}"
    unfolding D_def using since_seq by auto
  \<comment> \<open>every novel pair's \<beta>-key has a stored cell — the GC replacement of the base's cov\<close>
  have novelcell: "\<And>w m. (w, m) \<in> SINCE I obs attrs ?\<alpha>' ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>
      \<Longrightarrow> proj w = v \<and> (\<exists>inner pseq sats. sats_seqs v = Some (inner, pseq) \<and> inner w = Some sats)"
  proof -
    fix w m assume mem: "(w, m) \<in> SINCE I obs attrs ?\<alpha>' ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>"
    have pin: "(w, m) \<in> SINCE I obs attrs ?\<alpha>' ooov\<beta>"
      and pout: "(w, m) \<notin> SINCE I obs attrs ooov\<alpha> ooov\<beta>" using mem by auto
    from pin obtain j where seqw: "(w, m, j) \<in> SEQ proj ?\<alpha>' ooov\<beta>"
      and tq: "tp_qualifies I obs j m" using since_seq by blast
    have jm: "j \<le> m" and bj: "(w, j) \<in> ooov\<beta>"
      and chain: "\<forall>k\<in>{j + 1..<m + 1}. (proj w, k) \<in> ?\<alpha>'"
      using seqw by (auto simp: SEQ_def)
    have "\<not> (\<forall>k\<in>{j + 1..<m + 1}. (proj w, k) \<in> ooov\<alpha>)"
    proof
      assume "\<forall>k\<in>{j + 1..<m + 1}. (proj w, k) \<in> ooov\<alpha>"
      hence "(w, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta>" using jm bj by (auto simp: SEQ_def)
      hence "(w, m) \<in> SINCE I obs attrs ooov\<alpha> ooov\<beta>" using tq since_seq by blast
      thus False using pout by simp
    qed
    then obtain k where kb: "k \<in> {j + 1..<m + 1}" and knot: "(proj w, k) \<notin> ooov\<alpha>" by blast
    have kin: "(proj w, k) \<in> ?\<alpha>'" using chain kb by blast
    have kvi: "(proj w, k) = (v, i)" using kin knot by auto
    have pwv: "proj w = v" and ki: "k = i" using kvi by auto
    have frm: "fr \<le> m" using fri ki kb by auto
    have aj: "alive_tp fr I obs j" by (rule qual_ge_imp_alive[OF Sobs tq frm])
    from GLB bj aj obtain inner pseq sats where
      cell: "sats_seqs (proj w) = Some (inner, pseq)" and innw: "inner w = Some sats" by blast
    show "proj w = v \<and> (\<exists>inner pseq sats. sats_seqs v = Some (inner, pseq) \<and> inner w = Some sats)"
      using pwv cell innw by auto
  qed
  show ?thesis
  proof (cases "sats_seqs v")
    case None
    have lhs0: "snd (insert_alpha Temporal.Past v i obs I ?bi' sats_seqs) = []"
      using None by (simp add: insert_alpha_def)
    have delta0: "SINCE I obs attrs ?\<alpha>' ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta> = {}"
    proof (rule ccontr)
      assume "SINCE I obs attrs ?\<alpha>' ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta> \<noteq> {}"
      then obtain p where "p \<in> SINCE I obs attrs ?\<alpha>' ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>" by auto
      then obtain w m where "(w, m) \<in> SINCE I obs attrs ?\<alpha>' ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>"
        by (cases p) auto
      from novelcell[OF this] obtain inner pseq sats where "sats_seqs v = Some (inner, pseq)" by blast
      thus False using None by simp
    qed
    show ?thesis by (simp add: lhs0 delta0)
  next
    case (Some a)
    obtain inner_map pseq where sq: "sats_seqs v = Some (inner_map, pseq)" using Some by (cases a) auto
    have keyv: "distinct pseq \<and> v \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> v back_index) = dom inner_map
        \<and> (set pseq = {k. (v, k) \<in> ooov\<alpha> \<and> alive_tp fr I obs k})"
      using PKin[rule_format, of v undefined] sq by (auto split: option.splits)
    have dompseq: "distinct pseq" and dom\<beta>: "set (back_index_all_\<beta> v back_index) = dom inner_map"
      and invp: "set pseq = {k. (v, k) \<in> ooov\<alpha> \<and> alive_tp fr I obs k}"
      using keyv by blast+
    have cov: "\<And>w m. (w, m) \<in> SINCE I obs attrs ?\<alpha>' ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>
                  \<Longrightarrow> w \<in> set (back_index_all_\<beta> v back_index)"
    proof -
      fix w m assume mem: "(w, m) \<in> SINCE I obs attrs ?\<alpha>' ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>"
      from novelcell[OF mem] obtain inner pseq0 sats where
        c1: "sats_seqs v = Some (inner, pseq0)" and c2: "inner w = Some sats" by blast
      have "inner = inner_map" using c1 sq by simp
      hence "w \<in> dom inner_map" using c2 by auto
      thus "w \<in> set (back_index_all_\<beta> v back_index)" using dom\<beta> by simp
    qed
    have RHS_eq: "(\<lambda>(w, m). output.Val m w) ` (SINCE I obs attrs ?\<alpha>' ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>)
        = (\<Union>w\<in>set (back_index_all_\<beta> v back_index). (\<lambda>m. output.Val m w) ` (D w))"
    proof (rule set_eqI, rule iffI)
      fix x assume "x \<in> (\<lambda>(w, m). output.Val m w) ` (SINCE I obs attrs ?\<alpha>' ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>)"
      then obtain p where xp: "x = (\<lambda>(w, m). output.Val m w) p"
        and pin: "p \<in> SINCE I obs attrs ?\<alpha>' ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>" by blast
      obtain w m where pwm: "p = (w, m)" by (cases p)
      have xwm: "x = output.Val m w" using xp pwm by simp
      have d: "(w, m) \<in> SINCE I obs attrs ?\<alpha>' ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>" using pin pwm by simp
      have "w \<in> set (back_index_all_\<beta> v back_index)" using d cov by blast
      moreover have "m \<in> D w" using d by (simp add: Dchar)
      ultimately show "x \<in> (\<Union>w\<in>set (back_index_all_\<beta> v back_index). (\<lambda>m. output.Val m w) ` (D w))"
        using xwm by auto
    next
      fix x assume "x \<in> (\<Union>w\<in>set (back_index_all_\<beta> v back_index). (\<lambda>m. output.Val m w) ` (D w))"
      then obtain w where w: "w \<in> set (back_index_all_\<beta> v back_index)"
        and xw: "x \<in> (\<lambda>m. output.Val m w) ` (D w)" by blast
      obtain m where mD: "m \<in> D w" and xwm: "x = output.Val m w" using xw by blast
      have dm: "(w, m) \<in> SINCE I obs attrs ?\<alpha>' ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>" using mD by (simp add: Dchar)
      have "output.Val m w \<in> (\<lambda>(w, m). output.Val m w) ` (SINCE I obs attrs ?\<alpha>' ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>)"
        by (rule image_eqI[OF _ dm]) simp
      thus "x \<in> (\<lambda>(w, m). output.Val m w) ` (SINCE I obs attrs ?\<alpha>' ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>)"
        using xwm by simp
    qed
    have outp_eq: "snd (insert_alpha Temporal.Past v i obs I ?bi' sats_seqs)
        = map (\<lambda>w. (w, snd (update_alpha_sats Temporal.Past
              (case inner_map w of None \<Rightarrow> Sats [] [] | Some x \<Rightarrow> x) (List.insert i pseq) obs I)))
            (back_index_all_\<beta> v back_index)"
      using sq by (simp add: insert_alpha_def Let_def case_prod_beta comp_def)
    have perw: "\<And>w. w \<in> set (back_index_all_\<beta> v back_index) \<Longrightarrow>
        set (snd (update_alpha_sats Temporal.Past
              (case inner_map w of None \<Rightarrow> Sats [] [] | Some x \<Rightarrow> x) (List.insert i pseq) obs I)) = D w"
    proof -
      fix w assume w: "w \<in> set (back_index_all_\<beta> v back_index)"
      have "w \<in> dom inner_map" using w dom\<beta> by simp
      then obtain sats0 where iw: "inner_map w = Some sats0" by auto
      have keyw: "w \<in> fst ` ooov\<beta> \<and> v = proj w
          \<and> wf_Sats' fr Temporal.Past proj I obs obs ooov\<alpha> ooov\<beta> w sats0"
        using PKin[rule_format, of v w] sq iw by (auto split: option.splits)
      have p\<beta>: "v = proj w" and wfw: "wf_Sats' fr Temporal.Past proj I obs obs ooov\<alpha> ooov\<beta> w sats0"
        using keyw by blast+
      have aivi: "alive_tp fr I obs i" by (rule alive_tp_ge_fr[OF fri])
      have dpseq: "distinct (List.insert i pseq)" using dompseq by simp
      have inv'': "set (List.insert i pseq) = {k. (proj w, k) \<in> ?\<alpha>' \<and> alive_tp fr I obs k}"
      proof -
        have "set (List.insert i pseq) = insert i (set pseq)" by auto
        also have "\<dots> = insert i {k. (v, k) \<in> ooov\<alpha> \<and> alive_tp fr I obs k}" using invp by simp
        also have "\<dots> = {k. (v, k) \<in> ?\<alpha>' \<and> alive_tp fr I obs k}"
          using aivi by auto
        finally show ?thesis using p\<beta> by simp
      qed
      have newge'': "\<And>k. (proj w, k) \<in> ?\<alpha>' \<Longrightarrow> (proj w, k) \<notin> ooov\<alpha> \<Longrightarrow> fr \<le> k"
      proof -
        fix k assume "(proj w, k) \<in> ?\<alpha>'" and "(proj w, k) \<notin> ooov\<alpha>"
        hence "(proj w, k) = (v, i)" by auto
        thus "fr \<le> k" using fri by simp
      qed
      have ce: "(case inner_map w of None \<Rightarrow> Sats [] [] | Some x \<Rightarrow> x) = sats0" using iw by simp
      show "set (snd (update_alpha_sats Temporal.Past
              (case inner_map w of None \<Rightarrow> Sats [] [] | Some x \<Rightarrow> x) (List.insert i pseq) obs I)) = D w"
        unfolding D_def ce
        by (rule update_alpha_out_gc[OF Sobs wfw inv'' dpseq subset_insertI newge''])
    qed
    have lhsS: "set (List.maps (\<lambda>(w, is). map (\<lambda>m. output.Val m w) is)
                  (snd (insert_alpha Temporal.Past v i obs I ?bi' sats_seqs)))
        = (\<Union>w\<in>set (back_index_all_\<beta> v back_index). (\<lambda>m. output.Val m w) ` set (snd (update_alpha_sats Temporal.Past
              (case inner_map w of None \<Rightarrow> Sats [] [] | Some x \<Rightarrow> x) (List.insert i pseq) obs I)))"
      unfolding outp_eq by (auto simp: case_prod_beta)
    have lhsD: "(\<Union>w\<in>set (back_index_all_\<beta> v back_index). (\<lambda>m. output.Val m w) ` set (snd (update_alpha_sats Temporal.Past
              (case inner_map w of None \<Rightarrow> Sats [] [] | Some x \<Rightarrow> x) (List.insert i pseq) obs I)))
        = (\<Union>w\<in>set (back_index_all_\<beta> v back_index). (\<lambda>m. output.Val m w) ` (D w))"
    proof (rule SUP_cong[OF refl])
      fix w assume w: "w \<in> set (back_index_all_\<beta> v back_index)"
      show "(\<lambda>m. output.Val m w) ` set (snd (update_alpha_sats Temporal.Past
              (case inner_map w of None \<Rightarrow> Sats [] [] | Some x \<Rightarrow> x) (List.insert i pseq) obs I))
          = (\<lambda>m. output.Val m w) ` (D w)"
        using perw[OF w] by simp
    qed
    show ?thesis using lhsS lhsD RHS_eq by simp
  qed
qed

section \<open>PART 3: TS-input OUT leg\<close>

text \<open>Alive-anchor characterisation of the TS-path emissions (obs_ref = obs): every point
  emitted by @{const update_sats_time} over the refined obs' carries a real obs'-qualifying
  SEQ witness (over the UNCHANGED \<alpha>-set) with an obs-ALIVE anchor.  Sources: fired parked
  Seqs (anchor beta_tp, alive_park; full obs' wf_Sat via
  @{thm compute_sat_Inr_wf_Sat_mem_alive_ref}); @{const update_sat} band moves — the lower
  side is anchored at lowest_tp whose deadness is EXCLUDED (dead \<Rightarrow> the qualification is
  frozen below the frontier by exB + @{thm tp_qualifies_insert_det}, putting the point back
  inside the old band, contradiction with the emission), the upper side at the alive
  highest_tp; merge outputs absorbed by @{thm update_sats_time_out''_absorb}.\<close>
lemma update_time_emit_anchored:
  assumes wfobs:  "wf_obs_seq obs"
      and wf:     "wf_Sats' fr Temporal.Past proj I obs obs ooov\<alpha> ooov\<beta> v sats"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and pmax:   "parked_seq_maximal proj ooov\<alpha> v sats"
      and inv':   "set pseq' = {k. (proj v, k) \<in> ooov\<alpha> \<and> alive_tp fr I obs k}"
      and dist':  "distinct pseq'"
      and exB:    "\<And>p. p < fr \<Longrightarrow> snd (approximate_ts p obs) = enat (fst (approximate_ts p obs))"
      and m:      "m \<in> set (snd (update_sats_time Temporal.Past sats obs' I))"
  shows "\<exists>a. (v, m, a) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs' a m \<and> alive_tp fr I obs a"
proof -
  have Sobs': "wf_obs_seq obs'" unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  obtain prk unp out where sp: "split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I = (prk, unp, out)"
    by (cases "split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I") auto
  obtain kept upd out' where sa: "split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I = (kept, upd, out')"
    by (cases "split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I") auto
  obtain nact out'' where au: "apply_updates_list Temporal.Past kept (unp @ upd) [] = (nact, out'')"
    by (cases "apply_updates_list Temporal.Past kept (unp @ upd) []") auto
  have snd_eq: "snd (update_sats_time Temporal.Past sats obs' I)
      = filter (\<lambda>q. q \<notin> set (concat (map (\<lambda>s. [lowest_out s ..< highest_out s + 1]) (active sats)))) (List.remdups (out @ out' @ out''))"
    using sp sa au by (simp add: update_sats_time_def Let_def)
  have wfa: "\<forall>s\<in>set (active sats). wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s"
    using wf by (simp add: wf_Sats'_def)
  have act_bounds: "\<forall>s\<in>set (active sats). lowest_tp s \<le> lowest_out s \<and> lowest_out s \<le> highest_out s \<and> highest_out s \<le> seq s"
    using wfa by (auto simp: wf_Sat'_def wf_Sat_pre_def)
  have mem: "m \<in> set (out @ out' @ out'')"
    and notold: "m \<notin> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
    using m unfolding snd_eq by auto
  have out''_abs: "set out'' \<subseteq> set out \<union> set out' \<union> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
    by (rule update_sats_time_out''_absorb[OF act_bounds sp sa au])
  have mem2: "m \<in> set out \<or> m \<in> set out'"
  proof -
    from mem have m3: "m \<in> set out \<or> m \<in> set out' \<or> m \<in> set out''"
      by (simp only: set_append Un_iff)
    show ?thesis
    proof (cases "m \<in> set out''")
      case True
      from True out''_abs have "m \<in> set out \<union> set out' \<union> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
        by (rule rev_subsetD)
      hence "m \<in> set out \<or> m \<in> set out' \<or> m \<in> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
        by blast
      thus ?thesis using notold by blast
    next
      case False
      thus ?thesis using m3 by blast
    qed
  qed
  show ?thesis
  proof (cases "m \<in> set out")
    case True
    have unp_out: "set out = (\<Union>s\<in>set unp. {lowest_out s..highest_out s})"
    proof -
      have "set (snd (snd (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I)))
          = (\<Union>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I))). {lowest_out s..highest_out s})"
        by (rule split_passive_out_unparked_gen) simp
      thus ?thesis using sp by simp
    qed
    from True unp_out obtain u where u: "u \<in> set unp"
      and mu: "lowest_out u \<le> m" "m \<le> highest_out u" by auto
    have "set unp = set ([] :: Sat list) \<union> {sv. \<exists>s\<in>set (parked sats). \<exists>ov. compute_sat Temporal.Past (beta_tp s) I obs'
             [beta_tp s ..< Suc (sequence s)] = (Inr sv, ov)}"
      using split_passive_new_set[of "parked sats" "[]" "[]" "[]" obs' I] sp by simp
    with u obtain s0 ov where s0: "s0 \<in> set (parked sats)"
      and cs: "compute_sat Temporal.Past (beta_tp s0) I obs' [beta_tp s0 ..< Suc (sequence s0)] = (Inr u, ov)"
      by auto
    have ready: "(v, beta_tp s0) \<in> ooov\<beta> \<and> sequence s0 = up (get_pseq Temporal.Past (beta_tp s0) pseq')"
      using update_time_parked'_ready'[OF wf inv' dist' pmax wfobs] s0 by blast
    have memb: "(v, beta_tp s0) \<in> ooov\<beta>"
      and seqr: "sequence s0 = up (get_pseq Temporal.Past (beta_tp s0) pseq')" using ready by blast+
    have aliveb: "alive_tp fr I obs (beta_tp s0)"
      using wf s0 by (simp add: wf_Sats'_def alive_park_def)
    have tpS: "beta_tp s0 \<le> sequence s0" using seqr by (simp add: up_get_pseq_Past_ge)
    have gp_eq: "get_pseq Temporal.Past (beta_tp s0) [beta_tp s0 ..< Suc (sequence s0)] = get_pseq Temporal.Past (beta_tp s0) pseq'"
    proof -
      have "get_pseq Temporal.Past (beta_tp s0) [beta_tp s0 ..< Suc (sequence s0)] = Ranges.Range (beta_tp s0) (sequence s0)"
        by (rule get_pseq_upt[OF tpS])
      also have "... = Ranges.Range (beta_tp s0) (up (get_pseq Temporal.Past (beta_tp s0) pseq'))" using seqr by simp
      also have "... = get_pseq Temporal.Past (beta_tp s0) pseq'" by (simp add: get_pseq_def)
      finally show ?thesis .
    qed
    have cs_pseq: "compute_sat Temporal.Past (beta_tp s0) I obs' pseq' = (Inr u, ov)"
      using cs by (simp add: compute_sat_def gp_eq del: upt_Suc)
    have wfu: "wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v u"
      by (rule compute_sat_Inr_wf_Sat_mem_alive_ref[where proj=proj and v=v,
            OF cs_pseq Sobs' wfobs inv' dist' aliveb memb])
    have lt: "lowest_tp u = beta_tp s0" and ht: "highest_tp u = beta_tp s0"
      using compute_sat_Inr_shape[OF cs_pseq] by simp_all
    have setu: "{lowest_out u..highest_out u} =
        {q. \<exists>j. (v, q, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> lowest_tp u \<le> j \<and> j \<le> highest_tp u
                \<and> tp_qualifies I obs' j q}"
      using wfu by (simp add: wf_Sat_def)
    have mIn: "m \<in> {lowest_out u..highest_out u}" using mu by simp
    from mIn[unfolded setu] obtain j where seqj: "(v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta>"
      and jb: "lowest_tp u \<le> j" "j \<le> highest_tp u" and tqj: "tp_qualifies I obs' j m" by auto
    have jeq: "j = beta_tp s0" using jb lt ht by simp
    show ?thesis using seqj tqj aliveb jeq by auto
  next
    case False
    have mo': "m \<in> set out'" using mem2 False by simp
    have "m \<in> set ([] :: nat list) \<or> (\<exists>a\<in>set (active sats). m \<in> set (snd (update_sat Temporal.Past a
        (qual_band I obs' (lowest_tp a) (Ranges.Range (lowest_tp a) (seq a)))
        (qual_band I obs' (highest_tp a) (Ranges.Range (lowest_tp a) (seq a))))))"
      using split_active_out_trace[of m "active sats" "[]" "[]" "[]" obs' I] mo' sa by simp
    then obtain s0 where s0: "s0 \<in> set (active sats)"
      and ms0: "m \<in> set (snd (update_sat Temporal.Past s0
          (qual_band I obs' (lowest_tp s0) (Ranges.Range (lowest_tp s0) (seq s0)))
          (qual_band I obs' (highest_tp s0) (Ranges.Range (lowest_tp s0) (seq s0)))))"
      by auto
    have wfs0: "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s0" using wfa s0 by blast
    have pre0: "wf_Sat_pre Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s0" by (rule wf_Sat'_imp_pre[OF wfs0])
    have htho: "highest_tp s0 \<le> highest_out s0" and hoseq: "highest_out s0 \<le> seq s0"
      and beta_ht: "(v, highest_tp s0) \<in> ooov\<beta>" and beta_lt: "(v, lowest_tp s0) \<in> ooov\<beta>"
      and run_pre: "\<forall>k\<in>{highest_tp s0 + 1..seq s0}. (proj v, k) \<in> ooov\<alpha>"
      using pre0 by (auto simp: wf_Sat_pre_Past_unfold)
    have eok: "sat_endpoints_ok I obs s0"
      using wf s0 by (simp add: wf_Sats'_def)
    from eok obtain a1 b1 a2 b2 where
      pa0: "qual_band I obs (lowest_tp s0) (Ranges.Range (lowest_tp s0) (seq s0)) = Ranges.Range a1 b1"
      and ca0: "qual_band I obs (highest_tp s0) (Ranges.Range (lowest_tp s0) (seq s0)) = Ranges.Range a2 b2"
      and lo_eq: "lowest_out s0 = max a1 (lowest_tp s0)"
      and ho_eq: "highest_out s0 = min b2 (seq s0)"
      and a2ho: "a2 \<le> highest_out s0"
      by (auto simp: sat_endpoints_ok_def)
    have a1b1: "a1 \<le> b1"
    proof -
      let ?Q = "{q \<in> {lowest_tp s0..seq s0}. tp_qualifies I obs (lowest_tp s0) q}"
      have finQ: "finite ?Q" by simp
      have Qne: "?Q \<noteq> {}" and aMin: "a1 = Min ?Q" and bMax: "b1 = Max ?Q"
        using pa0 by (auto simp: qual_band_def Let_def split: if_splits)
      have "Min ?Q \<le> Max ?Q" by (rule Min_le[OF finQ Max_in[OF finQ Qne]])
      thus ?thesis using aMin bMax by simp
    qed
    have C9: "\<forall>k\<in>{lowest_tp s0 + 1..lowest_out s0}. (proj v, k) \<in> ooov\<alpha>"
      using wf s0 by (simp add: wf_Sats'_def)
    from update_sat_out_cases[OF ms0]
    have cases: "(\<exists>aa bb. qual_band I obs' (lowest_tp s0) (Ranges.Range (lowest_tp s0) (seq s0)) = Ranges.Range aa bb
                    \<and> aa \<le> m \<and> m < lowest_out s0)
        \<or> (\<exists>cc dd. qual_band I obs' (highest_tp s0) (Ranges.Range (lowest_tp s0) (seq s0)) = Ranges.Range cc dd
                    \<and> highest_out s0 < m \<and> m \<le> dd)"
      and mfrm: "lowest_tp s0 \<le> m" and mseq: "m \<le> seq s0" by blast+
    show ?thesis
      using cases
    proof (elim disjE exE conjE)
      \<comment> \<open>LOWER side: anchored at lowest_tp s0; its deadness is excluded by the freeze.\<close>
      fix aa bb assume prE: "qual_band I obs' (lowest_tp s0) (Ranges.Range (lowest_tp s0) (seq s0)) = Ranges.Range aa bb"
        and aam: "aa \<le> m" and mlo: "m < lowest_out s0"
      have bandmono: "aa \<le> a1 \<and> b1 \<le> bb"
        by (rule qual_band_obs_insert_mono[OF wfobs notlit tslo tshi pa0 prE[unfolded obs']])
      have ma1: "m < a1" using mlo mfrm lo_eq by (auto simp: max_def split: if_splits)
      have mbb: "m \<le> bb" using ma1 a1b1 bandmono by simp
      have inb: "in_range m (qual_band I obs' (lowest_tp s0) (Ranges.Range (lowest_tp s0) (seq s0)))"
        using prE aam mbb by (simp add: in_range_def)
      have qm': "tp_qualifies I obs' (lowest_tp s0) m"
        using qual_band_in_range[OF Sobs'] inb by blast
      have alt: "alive_tp fr I obs (lowest_tp s0)"
      proof (rule ccontr)
        assume na: "\<not> alive_tp fr I obs (lowest_tp s0)"
        have ltfr: "lowest_tp s0 < fr"
          and dead1: "enat (fst (approximate_ts (lowest_tp s0) obs)) + right I < enat (fst (approximate_ts fr obs))"
          using na unfolding alive_tp_def by auto
        have exlt: "snd (approximate_ts (lowest_tp s0) obs) = enat (fst (approximate_ts (lowest_tp s0) obs))"
          by (rule exB[OF ltfr])
        have fj: "approximate_ts (lowest_tp s0) obs' = approximate_ts (lowest_tp s0) obs"
          unfolding obs' by (rule approximate_ts_insert_exact[OF wfobs notlit tslo tshi exlt])
        have frle: "fst (approximate_ts fr obs) \<le> fst (approximate_ts fr obs')"
          unfolding obs' using approximate_ts_insert_narrow[OF wfobs notlit tslo tshi] by simp
        have e1: "enat (fst (approximate_ts (lowest_tp s0) obs')) + right I < enat (fst (approximate_ts fr obs))"
          using dead1 fj by simp
        have e2: "enat (fst (approximate_ts fr obs)) \<le> enat (fst (approximate_ts fr obs'))"
          using frle by simp
        have dead': "enat (fst (approximate_ts (lowest_tp s0) obs')) + right I < enat (fst (approximate_ts fr obs'))"
          using e1 e2 by (rule less_le_trans)
        show False
        proof (cases "fr \<le> m")
          case True
          from clean_up_sats_drop_dead[OF Sobs' dead' True] qm' show False by simp
        next
          case False
          hence mfr: "m < fr" by simp
          have exm: "snd (approximate_ts m obs) = enat (fst (approximate_ts m obs))"
            by (rule exB[OF mfr])
          have det: "tp_qualifies I obs' (lowest_tp s0) m = tp_qualifies I obs (lowest_tp s0) m"
            unfolding obs' by (rule tp_qualifies_insert_det[OF wfobs notlit tslo tshi exlt exm])
          have qold: "tp_qualifies I obs (lowest_tp s0) m" using qm' det by simp
          have "in_range m (qual_band I obs (lowest_tp s0) (Ranges.Range (lowest_tp s0) (seq s0)))"
            using qual_band_in_range[OF wfobs] qold mfrm mseq by (auto simp: in_range_def)
          hence "a1 \<le> m" using pa0 by (simp add: in_range_def)
          thus False using ma1 by simp
        qed
      qed
      have run: "\<forall>k\<in>{lowest_tp s0 + 1..<m + 1}. (proj v, k) \<in> ooov\<alpha>"
      proof
        fix k assume "k \<in> {lowest_tp s0 + 1..<m + 1}"
        hence "k \<in> {lowest_tp s0 + 1..lowest_out s0}" using mlo by auto
        thus "(proj v, k) \<in> ooov\<alpha>" using C9 by blast
      qed
      have seqm: "(v, m, lowest_tp s0) \<in> SEQ proj ooov\<alpha> ooov\<beta>"
        using mfrm beta_lt run by (auto simp: SEQ_def)
      show ?thesis using seqm qm' alt by blast
    next
      \<comment> \<open>UPPER side: anchored at the alive highest_tp s0.\<close>
      fix cc dd assume crE: "qual_band I obs' (highest_tp s0) (Ranges.Range (lowest_tp s0) (seq s0)) = Ranges.Range cc dd"
        and hom: "highest_out s0 < m" and mdd: "m \<le> dd"
      have bandmono: "cc \<le> a2 \<and> b2 \<le> dd"
        by (rule qual_band_obs_insert_mono[OF wfobs notlit tslo tshi ca0 crE[unfolded obs']])
      have ccm: "cc \<le> m" using bandmono a2ho hom by simp
      have inb: "in_range m (qual_band I obs' (highest_tp s0) (Ranges.Range (lowest_tp s0) (seq s0)))"
        using crE ccm mdd by (simp add: in_range_def)
      have qm': "tp_qualifies I obs' (highest_tp s0) m"
        using qual_band_in_range[OF Sobs'] inb by blast
      have run: "\<forall>k\<in>{highest_tp s0 + 1..<m + 1}. (proj v, k) \<in> ooov\<alpha>"
      proof
        fix k assume "k \<in> {highest_tp s0 + 1..<m + 1}"
        hence "k \<in> {highest_tp s0 + 1..seq s0}" using mseq by auto
        thus "(proj v, k) \<in> ooov\<alpha>" using run_pre by blast
      qed
      have htm: "highest_tp s0 \<le> m" using htho hom by simp
      have seqm: "(v, m, highest_tp s0) \<in> SEQ proj ooov\<alpha> ooov\<beta>"
        using htm beta_ht run by (auto simp: SEQ_def)
      have aht: "alive_tp fr I obs (highest_tp s0)"
        using wf s0 by (simp add: wf_Sats'_def alive_act_def)
      show ?thesis using seqm qm' aht by blast
    qed
  qed
qed

text \<open>Per-cell TS OUT heart at wf_Sats' (obs_ref = obs): the emitted output IS the
  full-knowledge obs\<rightarrow>obs' SINCE delta.  \<subseteq>: the alive emission anchor either sits at/above
  the frontier (then any old witness would be alive and old-covered — filtered) or below it
  (then exB freezes its qualification, making it old-covered through the anchor itself);
  \<supseteq>: a delta point is \<ge> fr (sub-frontier pairs are frozen), its witness is obs'-alive
  (dead anchors cannot qualify \<ge> fr over obs'), so the RESULT invariant
  (@{thm wf_Sats'_update_sats_time}) covers it via @{thm seq_imp_active_out_gc_ts}.\<close>
lemma update_time_out_gc:
  assumes wfobs:  "wf_obs_seq obs"
      and wf:     "wf_Sats' fr Temporal.Past proj I obs obs ooov\<alpha> ooov\<beta> v sats"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and amax:   "active_seq_maximal proj ooov\<alpha> v sats"
      and pmax:   "parked_seq_maximal proj ooov\<alpha> v sats"
      and inv':   "set pseq' = {k. (proj v, k) \<in> ooov\<alpha> \<and> alive_tp fr I obs k}"
      and dist':  "distinct pseq'"
      and exB:    "\<And>p. p < fr \<Longrightarrow> snd (approximate_ts p obs) = enat (fst (approximate_ts p obs))"
  shows "set (snd (update_sats_time Temporal.Past sats obs' I))
       = {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs' j m}
         - {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j m}"
proof -
  have Sobs': "wf_obs_seq obs'" unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF wfobs notlit tslo tshi])
  have wf'': "wf_Sats' fr Temporal.Past proj I obs' obs ooov\<alpha> ooov\<beta> v (fst (update_sats_time Temporal.Past sats obs' I))"
    by (rule wf_Sats'_update_sats_time[OF wf obs' wfobs notlit tslo tshi amax pmax inv' dist' wfobs])
  obtain prk unp out where sp: "split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I = (prk, unp, out)"
    by (cases "split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I") auto
  obtain kept upd out' where sa: "split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I = (kept, upd, out')"
    by (cases "split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I") auto
  obtain nact out'' where au: "apply_updates_list Temporal.Past kept (unp @ upd) [] = (nact, out'')"
    by (cases "apply_updates_list Temporal.Past kept (unp @ upd) []") auto
  have snd_eq: "snd (update_sats_time Temporal.Past sats obs' I)
      = filter (\<lambda>q. q \<notin> set (concat (map (\<lambda>s. [lowest_out s ..< highest_out s + 1]) (active sats)))) (List.remdups (out @ out' @ out''))"
    using sp sa au by (simp add: update_sats_time_def Let_def)
  have nact_eq: "active (fst (update_sats_time Temporal.Past sats obs' I)) = nact"
    using sp sa au by (simp add: update_sats_time_def Let_def)
  show ?thesis
  proof (rule set_eqI, rule iffI)
    fix m assume mo: "m \<in> set (snd (update_sats_time Temporal.Past sats obs' I))"
    obtain a where seqa: "(v, m, a) \<in> SEQ proj ooov\<alpha> ooov\<beta>"
      and tqa: "tp_qualifies I obs' a m" and aa: "alive_tp fr I obs a"
      using update_time_emit_anchored[OF wfobs wf obs' notlit tslo tshi pmax inv' dist' exB mo] by blast
    have notold: "m \<notin> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
      using mo unfolding snd_eq by auto
    have mNEW: "m \<in> {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs' j m}"
      using seqa tqa by blast
    have mNOTOLD: "m \<notin> {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j m}"
    proof
      assume "m \<in> {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j m}"
      then obtain j where seqj: "(v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta>"
        and tqj: "tp_qualifies I obs j m" by blast
      show False
      proof (cases "fr \<le> m")
        case True
        have aj: "alive_tp fr I obs j" by (rule qual_ge_imp_alive[OF wfobs tqj True])
        from seq_imp_active_out_gc[OF wf seqj tqj aj]
        obtain s where "s \<in> set (active sats)" and "lowest_out s \<le> m \<and> m \<le> highest_out s" by blast
        thus False using notold by auto
      next
        case False
        hence mfr: "m < fr" by simp
        have am: "a \<le> m" using seqa by (auto simp: SEQ_def)
        have afr: "a < fr" using am mfr by simp
        have exa: "snd (approximate_ts a obs) = enat (fst (approximate_ts a obs))" by (rule exB[OF afr])
        have exm: "snd (approximate_ts m obs) = enat (fst (approximate_ts m obs))" by (rule exB[OF mfr])
        have det: "tp_qualifies I obs' a m = tp_qualifies I obs a m"
          unfolding obs' by (rule tp_qualifies_insert_det[OF wfobs notlit tslo tshi exa exm])
        have tqa_old: "tp_qualifies I obs a m" using tqa det by simp
        from seq_imp_active_out_gc[OF wf seqa tqa_old aa]
        obtain s where "s \<in> set (active sats)" and "lowest_out s \<le> m \<and> m \<le> highest_out s" by blast
        thus False using notold by auto
      qed
    qed
    show "m \<in> {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs' j m}
             - {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j m}"
      using mNEW mNOTOLD by blast
  next
    fix m assume "m \<in> {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs' j m}
             - {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j m}"
    then obtain j where seqj: "(v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta>"
      and tqj: "tp_qualifies I obs' j m"
      and mold: "m \<notin> {m. \<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j m}" by blast
    have frm: "fr \<le> m"
    proof (rule ccontr)
      assume "\<not> fr \<le> m"
      hence mfr: "m < fr" by simp
      have jm: "j \<le> m" using seqj by (auto simp: SEQ_def)
      have jfr: "j < fr" using jm mfr by simp
      have exj: "snd (approximate_ts j obs) = enat (fst (approximate_ts j obs))" by (rule exB[OF jfr])
      have exm: "snd (approximate_ts m obs) = enat (fst (approximate_ts m obs))" by (rule exB[OF mfr])
      have det: "tp_qualifies I obs' j m = tp_qualifies I obs j m"
        unfolding obs' by (rule tp_qualifies_insert_det[OF wfobs notlit tslo tshi exj exm])
      have "tp_qualifies I obs j m" using tqj det by simp
      thus False using seqj mold by blast
    qed
    have aj': "alive_tp fr I obs' j"
    proof (rule ccontr)
      assume na: "\<not> alive_tp fr I obs' j"
      from not_alive_not_qual_ge[OF Sobs' na frm] tqj show False by simp
    qed
    have mnew_cov: "m \<in> (\<Union>s\<in>set nact. {lowest_out s..highest_out s})"
      using seq_imp_active_out_gc_ts[OF obs' wf'' seqj tqj aj' wfobs notlit tslo tshi exB] nact_eq by auto
    have mold_cov: "m \<notin> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
    proof
      assume "m \<in> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})"
      then obtain s where s: "s \<in> set (active sats)"
        and m1: "lowest_out s \<le> m" and m2: "m \<le> highest_out s" by auto
      from active_out_imp_seq'[OF wf s m1 m2] mold show False by blast
    qed
    \<comment> \<open>claimA: new reach \<subseteq> old reach \<union> emitted, via the ' TS kept/updates machinery\<close>
    have kc: "\<forall>a\<in>set kept. wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v a"
     and kc2: "sorted_wrt (\<lambda>x y. highest_tp x < lowest_tp y) kept"
     and kc4: "\<not> overlap kept Temporal.Past"
     and kc6: "\<forall>a\<in>set kept. sat_endpoints_ok I obs' a"
      using update_time_sats_kept_wf'[OF wfobs wf obs' notlit tslo tshi amax] sa by auto
    have uwf: "\<forall>x\<in>set (unp @ upd). wf_Sat Temporal.Past proj I obs' ooov\<alpha> ooov\<beta> v x \<and> sat_endpoints_ok I obs' x"
      using update_time_sats_updates_wf'[OF wfobs wf obs' notlit tslo tshi amax pmax inv' dist' wfobs] sp sa by simp
    have aul_sub: "(\<Union>s\<in>set nact. {lowest_out s..highest_out s})
        \<subseteq> (\<Union>s\<in>set kept. {lowest_out s..highest_out s}) \<union> (\<Union>s\<in>set (unp @ upd). {lowest_out s..highest_out s})"
      using apply_updates_list_reach_subset[OF Sobs' kc kc2 kc4 kc6 uwf] au by simp
    have kept_sub: "set kept \<subseteq> set (active sats)"
      using split_active_old_subset[of "active sats" "[]" "[]" "[]" obs' I] sa by simp
    have unp_out: "(\<Union>s\<in>set unp. {lowest_out s..highest_out s}) = set out"
    proof -
      have "set (snd (snd (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I)))
          = (\<Union>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I))). {lowest_out s..highest_out s})"
        by (rule split_passive_out_unparked_gen) simp
      thus ?thesis using sp by auto
    qed
    have act_bounds: "\<forall>s\<in>set (active sats). lowest_tp s \<le> lowest_out s \<and> lowest_out s \<le> highest_out s \<and> highest_out s \<le> seq s"
      using wf by (auto simp: wf_Sats'_def wf_Sat'_def wf_Sat_pre_def)
    have upd_sub: "(\<Union>s\<in>set upd. {lowest_out s..highest_out s}) \<subseteq> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s}) \<union> set out'"
    proof -
      have "(\<Union>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I))). {lowest_out s..highest_out s})
          \<subseteq> (\<Union>s\<in>set ([]::Sat list). {lowest_out s..highest_out s}) \<union> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})
            \<union> set (snd (snd (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I)))"
        by (rule split_active_upd_reach[OF act_bounds])
      thus ?thesis using sa by simp
    qed
    have memout: "m \<in> set (out @ out' @ out'')"
    proof -
      from mnew_cov aul_sub have "m \<in> (\<Union>s\<in>set kept. {lowest_out s..highest_out s})
          \<or> m \<in> (\<Union>s\<in>set unp. {lowest_out s..highest_out s}) \<or> m \<in> (\<Union>s\<in>set upd. {lowest_out s..highest_out s})"
      proof -
        from mnew_cov aul_sub have "m \<in> (\<Union>s\<in>set kept. {lowest_out s..highest_out s})
            \<union> (\<Union>s\<in>set (unp @ upd). {lowest_out s..highest_out s})" by (rule rev_subsetD)
        thus ?thesis by (simp only: set_append UN_Un Un_iff)
      qed
      then show ?thesis
      proof (elim disjE)
        assume "m \<in> (\<Union>s\<in>set kept. {lowest_out s..highest_out s})"
        hence "m \<in> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s})" using kept_sub by auto
        hence False using mold_cov by auto
        thus ?thesis ..
      next
        assume "m \<in> (\<Union>s\<in>set unp. {lowest_out s..highest_out s})"
        thus ?thesis using unp_out by auto
      next
        assume mu2: "m \<in> (\<Union>s\<in>set upd. {lowest_out s..highest_out s})"
        from mu2 upd_sub
        have "m \<in> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s}) \<union> set out'" by (rule rev_subsetD)
        hence "m \<in> (\<Union>s\<in>set (active sats). {lowest_out s..highest_out s}) \<or> m \<in> set out'" by (simp only: Un_iff)
        thus ?thesis using mold_cov by auto
      qed
    qed
    have notoldc: "m \<notin> set (concat (map (\<lambda>s. [lowest_out s ..< highest_out s + 1]) (active sats)))"
      using mold_cov by fastforce
    show "m \<in> set (snd (update_sats_time Temporal.Past sats obs' I))"
      unfolding snd_eq using memout notoldc by auto
  qed
qed

text \<open>Operator-level TS OUT leg at wf_sincei' (obs_ref = obs): the packaged obs\<rightarrow>obs' SINCE
  delta.  The base's sats_dom_ok/wf_back_index legs are replaced by the invariant's
  None-branch (\<open>nn\<close>) and the delta witness isolation: every delta pair sits \<ge> fr (exB
  freeze), its witness is obs- and obs'-alive, so the cell-existence conjunct provides the
  stored cell and the per-key \<beta>-domain equation locates the \<beta>-key.\<close>
lemma insert_time_out_gc:
  assumes wf:     "wf_sincei' fr wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs obs attrs back_index sats_seqs"
      and obs':   "obs' = insert_into_obsseq tp ts obs"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and seqmax: "\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow> active_seq_maximal proj ooov\<alpha> \<beta>_key sats"
      and pseqmax: "\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow> parked_seq_maximal proj ooov\<alpha> \<beta>_key sats"
      and exB:    "\<And>p. p < fr \<Longrightarrow> snd (approximate_ts p obs) = enat (fst (approximate_ts p obs))"
  shows "set (List.maps (\<lambda>(w, is). map (\<lambda>m. output.Val m w) is) (snd (insert_time Temporal.Past tp obs' I back_index sats_seqs)))
       = (\<lambda>(w, m). output.Val m w) ` (SINCE I obs' attrs ooov\<alpha> ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>)"
proof -
  from wf[unfolded wf_sincei'_def] have Sobs: "wf_obs_seq obs"
    and S3: "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)"
    and S5: "attrs (1 :: 2) = fv_tra \<alpha>" and S6: "attrs (2 :: 2) = fv_tra \<beta>" by auto
  from wf[unfolded wf_sincei'_def] have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key
                    \<and> wf_Sats' fr Temporal.Past proj I obs obs ooov\<alpha> ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
        \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> alive_tp fr I obs i})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> alive_tp fr I obs i} = {}"
    by auto
  from wf[unfolded wf_sincei'_def] have GLB: "\<forall>b j. (b, j) \<in> ooov\<beta> \<and> alive_tp fr I obs j \<longrightarrow>
      (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats)" by blast
  have pj: "perm_tuple (attrs 2) (attrs 1) = proj" using S3 S5 S6 by simp
  have Sobs': "wf_obs_seq obs'" unfolding obs' by (rule wf_obs_seq_insert_into_obsseq[OF Sobs notlit tslo tshi])
  have since_seq: "\<And>w m obs0. ((w, m) \<in> SINCE I obs0 attrs ooov\<alpha> ooov\<beta>)
        = (\<exists>j. (w, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs0 j m)"
    by (auto simp: SINCE_def SEQ_def pj)
  define D where "D = (\<lambda>w. {m. \<exists>j. (w, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs' j m}
                          - {m. \<exists>j. (w, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j m})"
  have Dchar: "\<And>w m. (m \<in> D w) = ((w, m) \<in> SINCE I obs' attrs ooov\<alpha> ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>)"
    unfolding D_def using since_seq by auto
  \<comment> \<open>delta-pair witness isolation: the pair is \<ge> fr and its \<beta>-key has a stored cell\<close>
  have deltacell: "\<And>w m. (w, m) \<in> SINCE I obs' attrs ooov\<alpha> ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>
      \<Longrightarrow> \<exists>inner pseq sats. sats_seqs (proj w) = Some (inner, pseq) \<and> inner w = Some sats"
  proof -
    fix w m assume mem: "(w, m) \<in> SINCE I obs' attrs ooov\<alpha> ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>"
    have pin: "(w, m) \<in> SINCE I obs' attrs ooov\<alpha> ooov\<beta>"
      and pout: "(w, m) \<notin> SINCE I obs attrs ooov\<alpha> ooov\<beta>" using mem by auto
    from pin obtain j where seqw: "(w, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta>"
      and tq: "tp_qualifies I obs' j m" using since_seq by blast
    have jm: "j \<le> m" and bj: "(w, j) \<in> ooov\<beta>" using seqw by (auto simp: SEQ_def)
    have frm: "fr \<le> m"
    proof (rule ccontr)
      assume "\<not> fr \<le> m"
      hence mfr: "m < fr" by simp
      have jfr: "j < fr" using jm mfr by simp
      have det: "tp_qualifies I obs' j m = tp_qualifies I obs j m"
        unfolding obs' by (rule tp_qualifies_insert_det[OF Sobs notlit tslo tshi exB[OF jfr] exB[OF mfr]])
      have "tp_qualifies I obs j m" using tq det by simp
      hence "(w, m) \<in> SINCE I obs attrs ooov\<alpha> ooov\<beta>" using seqw since_seq by blast
      thus False using pout by simp
    qed
    have aj': "alive_tp fr I obs' j"
    proof (rule ccontr)
      assume na: "\<not> alive_tp fr I obs' j"
      from not_alive_not_qual_ge[OF Sobs' na frm] tq show False by simp
    qed
    have aj: "alive_tp fr I obs j"
      by (rule alive_tp_antimono_obs[OF Sobs notlit tslo tshi exB aj'[unfolded obs']])
    from GLB bj aj show "\<exists>inner pseq sats. sats_seqs (proj w) = Some (inner, pseq) \<and> inner w = Some sats"
      by blast
  qed
  have covb: "\<And>w m. (w, m) \<in> SINCE I obs' attrs ooov\<alpha> ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta> \<Longrightarrow> w \<in> fst ` ooov\<beta>"
  proof -
    fix w m assume "(w, m) \<in> SINCE I obs' attrs ooov\<alpha> ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>"
    hence "(w, m) \<in> SINCE I obs' attrs ooov\<alpha> ooov\<beta>" by auto
    then obtain j where "(w, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta>" using since_seq by blast
    thus "w \<in> fst ` ooov\<beta>" by (force simp: SEQ_def image_iff)
  qed
  have RHS_eq: "(\<lambda>(w, m). output.Val m w) ` (SINCE I obs' attrs ooov\<alpha> ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>)
      = (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>m. output.Val m w) ` (D w))"
  proof (rule set_eqI, rule iffI)
    fix x assume "x \<in> (\<lambda>(w, m). output.Val m w) ` (SINCE I obs' attrs ooov\<alpha> ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>)"
    then obtain w m where xwm: "x = output.Val m w"
      and d: "(w, m) \<in> SINCE I obs' attrs ooov\<alpha> ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>" by auto
    have "w \<in> fst ` ooov\<beta>" using d covb by blast
    moreover have "m \<in> D w" using d by (simp add: Dchar)
    ultimately show "x \<in> (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>m. output.Val m w) ` (D w))" using xwm by auto
  next
    fix x assume "x \<in> (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>m. output.Val m w) ` (D w))"
    then obtain w m where mD: "m \<in> D w" and xwm: "x = output.Val m w" by blast
    hence "(w, m) \<in> SINCE I obs' attrs ooov\<alpha> ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>" by (simp add: Dchar)
    thus "x \<in> (\<lambda>(w, m). output.Val m w) ` (SINCE I obs' attrs ooov\<alpha> ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>)"
      using xwm by auto
  qed
  have nn: "\<And>\<alpha>k. \<alpha>k \<in> set (back_index_all_\<alpha> back_index) \<Longrightarrow> \<exists>inner pseq. sats_seqs \<alpha>k = Some (inner, pseq)"
  proof -
    fix \<alpha>k assume "\<alpha>k \<in> set (back_index_all_\<alpha> back_index)"
    hence "\<alpha>k \<in> fst ` set back_index" by (simp add: set_back_index_all_\<alpha>)
    hence "sats_seqs \<alpha>k \<noteq> None" using PKin[rule_format, of \<alpha>k undefined] by (cases "sats_seqs \<alpha>k") auto
    thus "\<exists>inner pseq. sats_seqs \<alpha>k = Some (inner, pseq)" by auto
  qed
  have outp_eq: "snd (insert_time Temporal.Past tp obs' I back_index sats_seqs)
      = concat (map (\<lambda>\<alpha>k. case sats_seqs \<alpha>k of None \<Rightarrow> [] | Some (inner, pseq) \<Rightarrow>
                  zip (back_index_all_\<beta> \<alpha>k back_index)
                      (map (\<lambda>\<beta>k. snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Past sats obs' I))
                           (back_index_all_\<beta> \<alpha>k back_index)))
            (back_index_all_\<alpha> back_index))"
    unfolding insert_time_def Let_def prod.sel map_map
    apply (rule arg_cong[where f=concat])
    apply (rule map_cong[OF refl])
    apply (frule nn, elim exE)
    apply (simp add: comp_def)
    done
  have perw: "\<And>\<alpha>k \<beta>k inner pseq sats. sats_seqs \<alpha>k = Some (inner, pseq) \<Longrightarrow> inner \<beta>k = Some sats \<Longrightarrow>
        set (snd (update_sats_time Temporal.Past sats obs' I)) = D \<beta>k"
  proof -
    fix \<alpha>k \<beta>k inner pseq sats assume sq: "sats_seqs \<alpha>k = Some (inner, pseq)" and bs: "inner \<beta>k = Some sats"
    have vkey: "distinct pseq \<and> (case inner \<beta>k of
        Some sats \<Rightarrow> \<beta>k \<in> fst ` ooov\<beta> \<and> \<alpha>k = proj \<beta>k
                    \<and> wf_Sats' fr Temporal.Past proj I obs obs ooov\<alpha> ooov\<beta> \<beta>k sats
      | None \<Rightarrow> True) \<and> \<alpha>k \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>k back_index) = dom inner
        \<and> (set pseq = {i. (\<alpha>k, i) \<in> ooov\<alpha> \<and> alive_tp fr I obs i})"
      using PKin[rule_format, of \<alpha>k \<beta>k] sq by simp
    have wfs: "wf_Sats' fr Temporal.Past proj I obs obs ooov\<alpha> ooov\<beta> \<beta>k sats"
      using vkey bs by (auto split: option.splits)
    have p\<beta>: "\<alpha>k = proj \<beta>k" using vkey bs by (auto split: option.splits)
    have iv: "set pseq = {k. (proj \<beta>k, k) \<in> ooov\<alpha> \<and> alive_tp fr I obs k}" using vkey p\<beta> by auto
    have sm: "active_seq_maximal proj ooov\<alpha> \<beta>k sats" by (rule seqmax[rule_format, OF sq bs])
    have pm: "parked_seq_maximal proj ooov\<alpha> \<beta>k sats" by (rule pseqmax[rule_format, OF sq bs])
    show "set (snd (update_sats_time Temporal.Past sats obs' I)) = D \<beta>k"
      unfolding D_def
      by (rule update_time_out_gc[OF Sobs wfs obs' notlit tslo tshi sm pm iv vkey[THEN conjunct1] exB])
  qed
  have lhs_eq: "set (List.maps (\<lambda>(w, is). map (\<lambda>m. output.Val m w) is) (snd (insert_time Temporal.Past tp obs' I back_index sats_seqs)))
      = (\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index). \<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index).
           (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>m. output.Val m \<beta>k) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Past sats obs' I)) | None \<Rightarrow> {}))"
  proof -
    have "set (List.maps (\<lambda>(w, is). map (\<lambda>m. output.Val m w) is) (snd (insert_time Temporal.Past tp obs' I back_index sats_seqs)))
        = (\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index). set (List.maps (\<lambda>(w, is). map (\<lambda>m. output.Val m w) is) (case sats_seqs \<alpha>k of None \<Rightarrow> [] | Some (inner, pseq) \<Rightarrow> zip (back_index_all_\<beta> \<alpha>k back_index) (map (\<lambda>\<beta>k. snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Past sats obs' I)) (back_index_all_\<beta> \<alpha>k back_index)))))"
      unfolding outp_eq maps_concat by (simp add: image_image)
    also have "... = (\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index). \<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index). (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>m. output.Val m \<beta>k) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Past sats obs' I)) | None \<Rightarrow> {}))"
    proof (rule SUP_cong[OF refl])
      fix \<alpha>k assume "\<alpha>k \<in> set (back_index_all_\<alpha> back_index)"
      show "set (List.maps (\<lambda>(w, is). map (\<lambda>m. output.Val m w) is) (case sats_seqs \<alpha>k of None \<Rightarrow> [] | Some (inner, pseq) \<Rightarrow> zip (back_index_all_\<beta> \<alpha>k back_index) (map (\<lambda>\<beta>k. snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Past sats obs' I)) (back_index_all_\<beta> \<alpha>k back_index))))
          = (\<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index). (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>m. output.Val m \<beta>k) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Past sats obs' I)) | None \<Rightarrow> {}))"
      proof (cases "sats_seqs \<alpha>k")
        case None thus ?thesis by simp
      next
        case (Some ip)
        obtain inner pseq where ip: "ip = (inner, pseq)" by fastforce
        have "set (List.maps (\<lambda>(w, is). map (\<lambda>m. output.Val m w) is) (zip (back_index_all_\<beta> \<alpha>k back_index) (map (\<lambda>\<beta>k. snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Past sats obs' I)) (back_index_all_\<beta> \<alpha>k back_index))))
            = (\<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index). (\<lambda>m. output.Val m \<beta>k) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Past sats obs' I)))"
          by (rule set_maps_zip_map[where g=\<open>\<lambda>w m. output.Val m w\<close> and h=\<open>\<lambda>\<beta>k. snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Past sats obs' I)\<close>])
        thus ?thesis unfolding Some ip by simp
      qed
    qed
    finally show ?thesis .
  qed
  have lhsD: "(\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index). \<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index).
           (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>m. output.Val m \<beta>k) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Past sats obs' I)) | None \<Rightarrow> {}))
      = (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>m. output.Val m w) ` (D w))"
  proof (rule set_eqI, rule iffI)
    fix x assume "x \<in> (\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index). \<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index).
           (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>m. output.Val m \<beta>k) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Past sats obs' I)) | None \<Rightarrow> {}))"
    then obtain \<alpha>k \<beta>k where ak: "\<alpha>k \<in> set (back_index_all_\<alpha> back_index)" and bk: "\<beta>k \<in> set (back_index_all_\<beta> \<alpha>k back_index)"
      and xin: "x \<in> (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>m. output.Val m \<beta>k) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Past sats obs' I)) | None \<Rightarrow> {})" by blast
    then obtain inner pseq where sq: "sats_seqs \<alpha>k = Some (inner, pseq)" by (cases "sats_seqs \<alpha>k") auto
    show "x \<in> (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>m. output.Val m w) ` (D w))"
    proof (cases "inner \<beta>k")
      case None thus ?thesis using xin sq by simp
    next
      case (Some sats)
      have "\<beta>k \<in> fst ` ooov\<beta>" using PKin[rule_format, of \<alpha>k \<beta>k] sq Some by (auto split: option.splits)
      moreover have "x \<in> (\<lambda>m. output.Val m \<beta>k) ` (D \<beta>k)" using xin sq Some perw[OF sq Some] by simp
      ultimately show ?thesis by auto
    qed
  next
    fix x assume "x \<in> (\<Union>w\<in>fst ` ooov\<beta>. (\<lambda>m. output.Val m w) ` (D w))"
    then obtain w m where mD: "m \<in> D w" and xwm: "x = output.Val m w" by blast
    have dm: "(w, m) \<in> SINCE I obs' attrs ooov\<alpha> ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>"
      using mD by (simp add: Dchar)
    from deltacell[OF dm] obtain inner pseq sats where
      sq: "sats_seqs (proj w) = Some (inner, pseq)" and bs: "inner w = Some sats" by blast
    have keyw: "proj w \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> (proj w) back_index) = dom inner"
      using PKin[rule_format, of "proj w" w] sq by (auto split: option.splits)
    have akbi: "proj w \<in> set (back_index_all_\<alpha> back_index)"
      using keyw by (simp add: set_back_index_all_\<alpha>)
    have wbk: "w \<in> set (back_index_all_\<beta> (proj w) back_index)"
      using keyw bs by (auto simp: dom_def)
    have xup: "x \<in> (\<lambda>m. output.Val m w) ` set (snd (update_sats_time Temporal.Past sats obs' I))"
      using mD xwm perw[OF sq bs] by simp
    have xcase: "x \<in> (case sats_seqs (proj w) of Some (inner, pseq) \<Rightarrow> (\<lambda>m. output.Val m w) ` set (snd (case inner w of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Past sats obs' I)) | None \<Rightarrow> {})"
      using xup sq bs by simp
    show "x \<in> (\<Union>\<alpha>k\<in>set (back_index_all_\<alpha> back_index). \<Union>\<beta>k\<in>set (back_index_all_\<beta> \<alpha>k back_index).
           (case sats_seqs \<alpha>k of Some (inner, pseq) \<Rightarrow> (\<lambda>m. output.Val m \<beta>k) ` set (snd (case inner \<beta>k of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Past sats obs' I)) | None \<Rightarrow> {}))"
      using akbi wbk xcase by blast
  qed
  show ?thesis unfolding lhs_eq lhsD by (rule RHS_eq[symmetric])
qed

section \<open>PART 4: SEQMAX legs\<close>

text \<open>Walk maximality at the ALIVE inventory: one past the walk end is no \<alpha> — over the FULL
  \<alpha>-set.  If it were, it would be alive (aliveness is upward closed above the alive anchor,
  @{thm alive_tp_mono} inside @{thm get_pseq_run_complete_alive}), hence stored, hence the
  walk would extend.  The alive analog of @{thm get_pseq_run_maximal}.\<close>
lemma get_pseq_run_maximal_alive:
  assumes inv: "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> alive_tp fr I obs_ref k}"
      and dist: "distinct pseq"
      and atp:  "alive_tp fr I obs_ref tp"
      and wfref: "wf_obs_seq obs_ref"
  shows "(proj v, up (get_pseq Temporal.Past tp pseq) + 1) \<notin> ooov\<alpha>"
proof
  assume mem: "(proj v, up (get_pseq Temporal.Past tp pseq) + 1) \<in> ooov\<alpha>"
  have run: "\<forall>k. tp < k \<and> k \<le> up (get_pseq Temporal.Past tp pseq) + 1 \<longrightarrow> (proj v, k) \<in> ooov\<alpha>"
  proof (intro allI impI, elim conjE)
    fix k assume tk: "tp < k" and ks: "k \<le> up (get_pseq Temporal.Past tp pseq) + 1"
    show "(proj v, k) \<in> ooov\<alpha>"
    proof (cases "k \<le> up (get_pseq Temporal.Past tp pseq)")
      case True show ?thesis by (rule get_pseq_run_alpha_alive[where proj=proj and v=v and fr=fr and I=I and obs_ref=obs_ref, OF inv tk True])
    next
      case False with ks have "k = up (get_pseq Temporal.Past tp pseq) + 1" by simp
      with mem show ?thesis by simp
    qed
  qed
  have "up (get_pseq Temporal.Past tp pseq) + 1 \<le> up (get_pseq Temporal.Past tp pseq)"
    by (rule get_pseq_run_complete_alive[where proj=proj and v=v, OF inv dist run atp wfref])
  thus False by simp
qed

lemma compute_sat_Inr_seqmax_alive:
  assumes inv: "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> alive_tp fr I obs_ref k}"
      and dist: "distinct pseq"
      and atp:  "alive_tp fr I obs_ref i"
      and wfref: "wf_obs_seq obs_ref"
      and cs: "compute_sat Temporal.Past i I obs pseq = (Inr sat, r)"
  shows "(proj v, seq sat + 1) \<notin> ooov\<alpha>"
proof -
  have "seq sat = up (get_pseq Temporal.Past i pseq)" using compute_sat_Inr_shape[OF cs] by simp
  thus ?thesis using get_pseq_run_maximal_alive[where proj=proj and v=v, OF inv dist atp wfref] by simp
qed

lemma compute_sat_Inl_seqmax_alive:
  assumes inv: "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> alive_tp fr I obs_ref k}"
      and dist: "distinct pseq"
      and atp:  "alive_tp fr I obs_ref i"
      and wfref: "wf_obs_seq obs_ref"
      and cs: "compute_sat Temporal.Past i I obs pseq = (Inl seq_val, r)"
  shows "beta_tp seq_val \<le> sequence seq_val \<and> (proj v, sequence seq_val + 1) \<notin> ooov\<alpha>"
proof -
  have sv: "seq_val = Seq i (up (get_pseq Temporal.Past i pseq))" by (rule compute_sat_Inl_seq[OF cs])
  have b1: "beta_tp seq_val \<le> sequence seq_val" using sv by (simp add: up_get_pseq_Past_ge)
  have b2: "(proj v, sequence seq_val + 1) \<notin> ooov\<alpha>"
    using sv get_pseq_run_maximal_alive[where proj=proj and v=v, OF inv dist atp wfref] by simp
  show ?thesis using b1 b2 by simp
qed

text \<open>Per-cell \<beta> SEQMAX heart at the alive inventory (mirror of
  \<open>insert_beta_in_sats_seqmax\<close>; the two compute_sat maximality facts go through the
  alive walk kernel, everything else is inventory-free).\<close>
lemma insert_beta_in_sats_seqmax_gc:
  assumes inv: "set pseq = {k. (proj v, k) \<in> ooov\<alpha> \<and> alive_tp fr I obs_ref k}"
      and dist: "distinct pseq"
      and atp:  "alive_tp fr I obs_ref i"
      and wfref: "wf_obs_seq obs_ref"
      and amax: "\<forall>s\<in>set (active sats). (proj v, seq s + 1) \<notin> ooov\<alpha>"
      and pmax: "\<forall>s\<in>set (parked sats). beta_tp s \<le> sequence s \<and> (proj v, sequence s + 1) \<notin> ooov\<alpha>"
  shows "(\<forall>s\<in>set (active (fst (insert_beta_in_sats sats Temporal.Past i I obs pseq))). (proj v, seq s + 1) \<notin> ooov\<alpha>)
       \<and> (\<forall>s\<in>set (parked (fst (insert_beta_in_sats sats Temporal.Past i I obs pseq))). beta_tp s \<le> sequence s \<and> (proj v, sequence s + 1) \<notin> ooov\<alpha>)"
proof -
  obtain res r where cs: "compute_sat Temporal.Past i I obs pseq = (res, r)" by fastforce
  show ?thesis
  proof (cases res)
    case (Inr sat_val)
    have satmax: "(proj v, seq sat_val + 1) \<notin> ooov\<alpha>"
      by (rule compute_sat_Inr_seqmax_alive[where proj=proj and v=v, OF inv dist atp wfref cs[unfolded Inr]])
    have eq: "insert_beta_in_sats sats Temporal.Past i I obs pseq = insert_into_active Temporal.Past sats sat_val True"
      using cs Inr by (simp add: insert_beta_in_sats_def Let_def case_prod_beta)
    have actmax: "\<forall>s\<in>set (active (fst (insert_into_active Temporal.Past sats sat_val True))). (proj v, seq s + 1) \<notin> ooov\<alpha>"
      using insert_into_active_inner_seqmax[where proj=proj and v=v, OF amax satmax]
      by (simp add: insert_into_active_def case_prod_beta)
    have parkeq: "parked (fst (insert_into_active Temporal.Past sats sat_val True)) = parked sats"
      by (simp add: insert_into_active_def case_prod_beta)
    show ?thesis using eq actmax parkeq pmax by simp
  next
    case (Inl seq_val)
    have svmax: "beta_tp seq_val \<le> sequence seq_val \<and> (proj v, sequence seq_val + 1) \<notin> ooov\<alpha>"
      by (rule compute_sat_Inl_seqmax_alive[where proj=proj and v=v, OF inv dist atp wfref cs[unfolded Inl]])
    have eq: "insert_beta_in_sats sats Temporal.Past i I obs pseq = insert_into_parked sats seq_val"
      using cs Inl by (simp add: insert_beta_in_sats_def Let_def case_prod_beta)
    have acteq: "active (fst (insert_into_parked sats seq_val)) = active sats"
      by (simp add: insert_into_parked_def Let_def split: if_splits)
    have parksub: "set (parked (fst (insert_into_parked sats seq_val))) \<subseteq> insert seq_val (set (parked sats))"
      by (auto simp: insert_into_parked_def Let_def split: if_splits)
    show ?thesis using eq acteq parksub pmax svmax amax by auto
  qed
qed

text \<open>Alive analog of \<open>pseq_fn_sat_ready\<close>: the remapped active Sat's seq is pinned to
  the alive-walk reach from its ALIVE highest_tp (its wf_Sat'-pre reach is real, so the
  walk completes past it).\<close>
lemma pseq_fn_sat_ready_alive:
  assumes inv': "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>' \<and> alive_tp fr I obs_ref k}"
      and dist': "distinct pseq'"
      and sub:   "ooov\<alpha> \<subseteq> ooov\<alpha>'"
      and run:   "\<forall>k\<in>{highest_tp s0 + 1 .. seq s0}. (proj v, k) \<in> ooov\<alpha>"
      and aht:   "alive_tp fr I obs_ref (highest_tp s0)"
      and wfref: "wf_obs_seq obs_ref"
  shows "seq (pseq_fn_sat Temporal.Past s0 pseq') = up (get_pseq Temporal.Past (highest_tp s0) pseq')"
proof -
  let ?b = "highest_tp s0"
  let ?R = "up (get_pseq Temporal.Past ?b pseq')"
  have run': "\<forall>m. ?b < m \<and> m \<le> seq s0 \<longrightarrow> (proj v, m) \<in> ooov\<alpha>'" using run sub by auto
  have "seq s0 \<le> ?R"
    by (rule get_pseq_run_complete_alive[where proj=proj and v=v, OF inv' dist' run' aht wfref])
  hence "max (seq s0) ?R = ?R" by simp
  thus ?thesis by (simp add: pseq_fn_sat_def Let_def)
qed

lemma pseq_fn_sat_seqmax_alive:
  assumes inv': "set pseq' = {k. (proj v, k) \<in> ooov\<alpha>' \<and> alive_tp fr I obs_ref k}"
      and dist': "distinct pseq'"
      and sub:   "ooov\<alpha> \<subseteq> ooov\<alpha>'"
      and run:   "\<forall>k\<in>{highest_tp s0 + 1 .. seq s0}. (proj v, k) \<in> ooov\<alpha>"
      and aht:   "alive_tp fr I obs_ref (highest_tp s0)"
      and wfref: "wf_obs_seq obs_ref"
  shows "(proj v, seq (pseq_fn_sat Temporal.Past s0 pseq') + 1) \<notin> ooov\<alpha>'"
  using pseq_fn_sat_ready_alive[where proj=proj and v=v, OF inv' dist' sub run aht wfref]
        get_pseq_run_maximal_alive[where proj=proj and v=v, OF inv' dist' aht wfref] by simp

text \<open>Alive analog of @{thm split_passive_time_seqmax}: the walk-agreement + maximality of
  the re-fired parked Seqs, at the alive inventory with ALIVE beta anchors (bundled into the
  readiness premise).\<close>
lemma split_passive_time_seqmax_alive:
  assumes inv': "set pseq' = {j. (proj v, j) \<in> ooov\<alpha> \<and> alive_tp fr I obs_ref j}"
      and dist': "distinct pseq'"
      and wfref: "wf_obs_seq obs_ref"
  shows "(\<forall>s\<in>set xs. sequence s = up (get_pseq Temporal.Past (beta_tp s) pseq') \<and> alive_tp fr I obs_ref (beta_tp s)) \<Longrightarrow>
         (\<forall>s\<in>set new. (proj v, seq s + 1) \<notin> ooov\<alpha>) \<Longrightarrow>
         (\<forall>s\<in>set old. beta_tp s \<le> sequence s \<and> (proj v, sequence s + 1) \<notin> ooov\<alpha>) \<Longrightarrow>
         (\<forall>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Past xs old new acc obs I))). (proj v, seq s + 1) \<notin> ooov\<alpha>)
       \<and> (\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Past xs old new acc obs I)). beta_tp s \<le> sequence s \<and> (proj v, sequence s + 1) \<notin> ooov\<alpha>)"
proof (induction xs arbitrary: old new acc)
  case Nil thus ?case by simp
next
  case (Cons s xs)
  from Cons.prems(1) have seqrs: "sequence s = up (get_pseq Temporal.Past (beta_tp s) pseq')"
    and alives: "alive_tp fr I obs_ref (beta_tp s)"
    and restseqr: "\<forall>s'\<in>set xs. sequence s' = up (get_pseq Temporal.Past (beta_tp s') pseq') \<and> alive_tp fr I obs_ref (beta_tp s')"
    by auto
  have tpS: "beta_tp s \<le> sequence s" using seqrs by (simp add: up_get_pseq_Past_ge)
  have gp_eq: "get_pseq Temporal.Past (beta_tp s) [beta_tp s ..< Suc (sequence s)] = get_pseq Temporal.Past (beta_tp s) pseq'"
  proof -
    have "get_pseq Temporal.Past (beta_tp s) [beta_tp s ..< Suc (sequence s)] = Ranges.Range (beta_tp s) (sequence s)"
      by (rule get_pseq_upt[OF tpS])
    also have "... = Ranges.Range (beta_tp s) (up (get_pseq Temporal.Past (beta_tp s) pseq'))" using seqrs by simp
    also have "... = get_pseq Temporal.Past (beta_tp s) pseq'" by (simp add: get_pseq_def)
    finally show ?thesis .
  qed
  have cs_eq: "compute_sat Temporal.Past (beta_tp s) I obs [beta_tp s ..< Suc (sequence s)] = compute_sat Temporal.Past (beta_tp s) I obs pseq'"
    by (simp add: compute_sat_def gp_eq del: upt_Suc)
  obtain seq_sat out where cs: "compute_sat Temporal.Past (beta_tp s) I obs [beta_tp s ..< Suc (sequence s)] = (seq_sat, out)"
    by (cases "compute_sat Temporal.Past (beta_tp s) I obs [beta_tp s ..< Suc (sequence s)]") auto
  show ?case
  proof (cases seq_sat)
    case (Inr sat_val)
    have cs_pseq: "compute_sat Temporal.Past (beta_tp s) I obs pseq' = (Inr sat_val, out)" using cs cs_eq Inr by simp
    have svmax: "(proj v, seq sat_val + 1) \<notin> ooov\<alpha>"
      by (rule compute_sat_Inr_seqmax_alive[where proj=proj and v=v, OF inv' dist' alives wfref cs_pseq])
    have new': "\<forall>s\<in>set (sat_val # new). (proj v, seq s + 1) \<notin> ooov\<alpha>" using svmax Cons.prems(2) by auto
    show ?thesis using Cons.IH[OF restseqr new' Cons.prems(3)] cs Inr by (simp add: Let_def)
  next
    case (Inl seq_val)
    have cs_pseq: "compute_sat Temporal.Past (beta_tp s) I obs pseq' = (Inl seq_val, out)" using cs cs_eq Inl by simp
    have svmax: "beta_tp seq_val \<le> sequence seq_val \<and> (proj v, sequence seq_val + 1) \<notin> ooov\<alpha>"
      by (rule compute_sat_Inl_seqmax_alive[where proj=proj and v=v, OF inv' dist' alives wfref cs_pseq])
    have old': "\<forall>s\<in>set (old @ [seq_val]). beta_tp s \<le> sequence s \<and> (proj v, sequence s + 1) \<notin> ooov\<alpha>"
      using svmax Cons.prems(3) by auto
    show ?thesis using Cons.IH[OF restseqr Cons.prems(2) old'] cs Inl by (simp add: Let_def)
  qed
qed

text \<open>Alive analog of \<open>update_sats_time_seqmax_ready\<close>: maximality preservation through
  the @{const update_sats_time} stage, fed the alive readiness bundle directly.\<close>
lemma update_sats_time_seqmax_ready_alive:
  assumes aM:    "\<forall>s\<in>set (active sats). (proj v, seq s + 1) \<notin> ooov\<alpha>"
      and seqr:  "\<forall>s\<in>set (parked sats). sequence s = up (get_pseq Temporal.Past (beta_tp s) pseq') \<and> alive_tp fr I obs_ref (beta_tp s)"
      and inv':  "set pseq' = {j. (proj v, j) \<in> ooov\<alpha> \<and> alive_tp fr I obs_ref j}"
      and dist': "distinct pseq'"
      and wfref: "wf_obs_seq obs_ref"
  shows "active_seq_maximal proj ooov\<alpha> v (fst (update_sats_time Temporal.Past sats obs' I))
       \<and> parked_seq_maximal proj ooov\<alpha> v (fst (update_sats_time Temporal.Past sats obs' I))"
proof -
  have act: "(\<forall>s\<in>set (fst (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I)). (proj v, seq s + 1) \<notin> ooov\<alpha>)
           \<and> (\<forall>s\<in>set (fst (snd (split_on_opt_time_active Temporal.Past (active sats) [] [] [] obs' I))). (proj v, seq s + 1) \<notin> ooov\<alpha>)"
    by (rule split_active_time_seqmax[where proj=proj and v=v, OF aM]) auto
  have pass: "(\<forall>s\<in>set (fst (snd (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I))). (proj v, seq s + 1) \<notin> ooov\<alpha>)
            \<and> (\<forall>s\<in>set (fst (split_on_opt_time_passive Temporal.Past (parked sats) [] [] [] obs' I)). beta_tp s \<le> sequence s \<and> (proj v, sequence s + 1) \<notin> ooov\<alpha>)"
    by (rule split_passive_time_seqmax_alive[where proj=proj and v=v, OF inv' dist' wfref seqr]) auto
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

text \<open>Per-cell \<alpha> SEQMAX heart at wf_Sats' (obs_ref = obs): @{const update_alpha_sats}
  yields maximality over the GROWN \<alpha>-set — actives via @{thm pseq_fn_sat_seqmax_alive}
  (reach from wf_Sat'-pre, alive highest_tp), parked readiness via
  @{thm update_alpha_parked'_ready'}.\<close>
lemma update_alpha_sats_seqmax_gc:
  assumes wfobs: "wf_obs_seq obs"
      and wf:    "wf_Sats' fr Temporal.Past proj I obs obs ooov\<alpha> ooov\<beta> v sats"
      and inv':  "set pseq' = {j. (proj v, j) \<in> ooov\<alpha>' \<and> alive_tp fr I obs j}"
      and dist': "distinct pseq'"
      and sub:   "ooov\<alpha> \<subseteq> ooov\<alpha>'"
  shows "active_seq_maximal proj ooov\<alpha>' v (fst (update_alpha_sats Temporal.Past sats pseq' obs' I))
       \<and> parked_seq_maximal proj ooov\<alpha>' v (fst (update_alpha_sats Temporal.Past sats pseq' obs' I))"
proof -
  define active' where "active' = map (\<lambda>sat. pseq_fn_sat Temporal.Past sat pseq') (active sats)"
  define parked' where "parked' = map (\<lambda>sat. pseq_fn_seq Temporal.Past sat pseq') (parked sats)"
  have aM': "\<forall>s\<in>set active'. (proj v, seq s + 1) \<notin> ooov\<alpha>'"
    unfolding active'_def
  proof
    fix s assume "s \<in> set (map (\<lambda>sat. pseq_fn_sat Temporal.Past sat pseq') (active sats))"
    then obtain s0 where s0: "s0 \<in> set (active sats)" and seqs: "s = pseq_fn_sat Temporal.Past s0 pseq'" by auto
    have wfs0: "wf_Sat' fr Temporal.Past proj I obs ooov\<alpha> ooov\<beta> v s0" using wf s0 by (simp add: wf_Sats'_def)
    have run: "\<forall>k\<in>{highest_tp s0 + 1..seq s0}. (proj v, k) \<in> ooov\<alpha>"
      using wf_Sat'_imp_pre[OF wfs0] by (simp add: wf_Sat_pre_Past_unfold)
    have aht: "alive_tp fr I obs (highest_tp s0)"
      using wf s0 by (simp add: wf_Sats'_def alive_act_def)
    show "(proj v, seq s + 1) \<notin> ooov\<alpha>'"
      using seqs pseq_fn_sat_seqmax_alive[where proj=proj and v=v, OF inv' dist' sub run aht wfobs] by simp
  qed
  have seqr': "\<forall>s\<in>set parked'. sequence s = up (get_pseq Temporal.Past (beta_tp s) pseq') \<and> alive_tp fr I obs (beta_tp s)"
    unfolding parked'_def using update_alpha_parked'_ready'[OF wfobs wf inv' dist' sub] by auto
  have res: "fst (update_alpha_sats Temporal.Past sats pseq' obs' I) = fst (update_sats_time Temporal.Past (Sats active' parked') obs' I)"
    unfolding active'_def parked'_def by (simp add: update_alpha_sats_def Let_def)
  show ?thesis unfolding res
  proof (rule update_sats_time_seqmax_ready_alive[where ooov\<alpha>=ooov\<alpha>' and v=v and proj=proj and pseq'=pseq'
          and fr=fr and obs_ref=obs, OF _ _ inv' dist' wfobs])
    show "\<forall>s\<in>set (active (Sats active' parked')). (proj v, seq s + 1) \<notin> ooov\<alpha>'" using aM' by simp
    show "\<forall>s\<in>set (parked (Sats active' parked')). sequence s = up (get_pseq Temporal.Past (beta_tp s) pseq') \<and> alive_tp fr I obs (beta_tp s)"
      using seqr' by simp
  qed
qed

text \<open>Per-cell TS SEQMAX heart at wf_Sats' (obs_ref-GENERAL): the parked readiness comes
  from @{thm update_time_parked'_ready'} (maximality pins the stored sequence to the alive
  walk), aliveness from alive_park; the \<alpha>-set is unchanged.\<close>
lemma update_sats_time_seqmax_gc:
  assumes wf:    "wf_Sats' fr Temporal.Past proj I obs obs_ref ooov\<alpha> ooov\<beta> v sats"
      and amax:  "active_seq_maximal proj ooov\<alpha> v sats"
      and pmax:  "parked_seq_maximal proj ooov\<alpha> v sats"
      and inv':  "set pseq' = {j. (proj v, j) \<in> ooov\<alpha> \<and> alive_tp fr I obs_ref j}"
      and dist': "distinct pseq'"
      and wfref: "wf_obs_seq obs_ref"
  shows "active_seq_maximal proj ooov\<alpha> v (fst (update_sats_time Temporal.Past sats obs' I))
       \<and> parked_seq_maximal proj ooov\<alpha> v (fst (update_sats_time Temporal.Past sats obs' I))"
proof -
  have aM: "\<forall>s\<in>set (active sats). (proj v, seq s + 1) \<notin> ooov\<alpha>" using amax by (simp add: active_seq_maximal_def)
  have seqr: "\<forall>s\<in>set (parked sats). sequence s = up (get_pseq Temporal.Past (beta_tp s) pseq') \<and> alive_tp fr I obs_ref (beta_tp s)"
  proof
    fix s assume s: "s \<in> set (parked sats)"
    have "sequence s = up (get_pseq Temporal.Past (beta_tp s) pseq')"
      using update_time_parked'_ready'[OF wf inv' dist' pmax wfref] s by blast
    moreover have "alive_tp fr I obs_ref (beta_tp s)"
      using wf s by (simp add: wf_Sats'_def alive_park_def)
    ultimately show "sequence s = up (get_pseq Temporal.Past (beta_tp s) pseq') \<and> alive_tp fr I obs_ref (beta_tp s)" ..
  qed
  show ?thesis
    by (rule update_sats_time_seqmax_ready_alive[where proj=proj and v=v and ooov\<alpha>=ooov\<alpha>, OF aM seqr inv' dist' wfref])
qed

text \<open>Operator-level \<beta> SEQMAX leg at wf_sincei' (obs_ref = obs): @{const sats_maximal} is
  preserved.  The base's wf_back_index leg in the fresh-key branch is replaced by the
  None-branch emptiness of the alive \<alpha>-slot.\<close>
lemma insert_beta_seqmax_gc:
  assumes wf: "wf_sincei' fr wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs obs attrs back_index sats_seqs"
      and sm: "sats_maximal proj ooov\<alpha> sats_seqs"
      and fri: "fr \<le> i"
  shows "sats_maximal proj ooov\<alpha> (fst (insert_beta Temporal.Past (proj v) v i I obs sats_seqs))"
proof -
  from wf[unfolded wf_sincei'_def] have Sobs: "wf_obs_seq obs" by blast
  from wf[unfolded wf_sincei'_def] have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key
                    \<and> wf_Sats' fr Temporal.Past proj I obs obs ooov\<alpha> ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
        \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> alive_tp fr I obs i})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> alive_tp fr I obs i} = {}"
    by auto
  have aivi: "alive_tp fr I obs i" by (rule alive_tp_ge_fr[OF fri])
  show ?thesis
  proof (cases "sats_seqs (proj v)")
    case None
    obtain s' outp where ibs: "insert_beta_in_sats (Sats [] []) Temporal.Past i I obs [] = (s', outp)" by fastforce
    have res: "fst (insert_beta Temporal.Past (proj v) v i I obs sats_seqs) = sats_seqs(proj v \<mapsto> (Map.empty(v \<mapsto> s'), []))"
      using None ibs by (simp add: insert_beta_def Let_def case_prod_beta)
    have inv0: "set ([] :: nat list) = {k. (proj v, k) \<in> ooov\<alpha> \<and> alive_tp fr I obs k}"
      using PKin[rule_format, of "proj v" v] None by simp
    have "(\<forall>s\<in>set (active (fst (insert_beta_in_sats (Sats [] []) Temporal.Past i I obs []))). (proj v, seq s + 1) \<notin> ooov\<alpha>)
        \<and> (\<forall>s\<in>set (parked (fst (insert_beta_in_sats (Sats [] []) Temporal.Past i I obs []))). beta_tp s \<le> sequence s \<and> (proj v, sequence s + 1) \<notin> ooov\<alpha>)"
      by (rule insert_beta_in_sats_seqmax_gc[where proj=proj and v=v, OF inv0 _ aivi Sobs]; simp)
    hence s'max: "(\<forall>s\<in>set (active s'). (proj v, seq s + 1) \<notin> ooov\<alpha>) \<and> (\<forall>s\<in>set (parked s'). beta_tp s \<le> sequence s \<and> (proj v, sequence s + 1) \<notin> ooov\<alpha>)"
      using ibs by simp
    show ?thesis unfolding res sats_maximal_def
    proof (intro allI impI)
      fix \<alpha>k inn pq \<beta>k sts
      assume a: "(sats_seqs(proj v \<mapsto> (Map.empty(v \<mapsto> s'), []))) \<alpha>k = Some (inn, pq)" and b: "inn \<beta>k = Some sts"
      show "active_seq_maximal proj ooov\<alpha> \<beta>k sts \<and> parked_seq_maximal proj ooov\<alpha> \<beta>k sts"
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
    obtain s' outp where ibs: "insert_beta_in_sats s0 Temporal.Past i I obs pseq0 = (s', outp)" by fastforce
    have res: "fst (insert_beta Temporal.Past (proj v) v i I obs sats_seqs) = sats_seqs(proj v \<mapsto> (inner0(v \<mapsto> s'), pseq0))"
      using spv ibs by (simp add: insert_beta_def Let_def case_prod_beta s0_def)
    have inv: "set pseq0 = {k. (proj v, k) \<in> ooov\<alpha> \<and> alive_tp fr I obs k}"
      and dist: "distinct pseq0"
      using PKin[rule_format, of "proj v" v] spv by simp_all
    have inmax: "active_seq_maximal proj ooov\<alpha> v s0 \<and> parked_seq_maximal proj ooov\<alpha> v s0"
    proof (cases "inner0 v")
      case None thus ?thesis by (simp add: s0_def active_seq_maximal_def parked_seq_maximal_def)
    next
      case (Some s) thus ?thesis using sm spv by (auto simp: s0_def sats_maximal_def)
    qed
    have amax: "\<forall>s\<in>set (active s0). (proj v, seq s + 1) \<notin> ooov\<alpha>" using inmax by (simp add: active_seq_maximal_def)
    have pmax: "\<forall>s\<in>set (parked s0). beta_tp s \<le> sequence s \<and> (proj v, sequence s + 1) \<notin> ooov\<alpha>" using inmax by (simp add: parked_seq_maximal_def)
    have "(\<forall>s\<in>set (active (fst (insert_beta_in_sats s0 Temporal.Past i I obs pseq0))). (proj v, seq s + 1) \<notin> ooov\<alpha>)
        \<and> (\<forall>s\<in>set (parked (fst (insert_beta_in_sats s0 Temporal.Past i I obs pseq0))). beta_tp s \<le> sequence s \<and> (proj v, sequence s + 1) \<notin> ooov\<alpha>)"
      by (rule insert_beta_in_sats_seqmax_gc[where proj=proj and v=v, OF inv dist aivi Sobs amax pmax])
    hence s'max: "(\<forall>s\<in>set (active s'). (proj v, seq s + 1) \<notin> ooov\<alpha>) \<and> (\<forall>s\<in>set (parked s'). beta_tp s \<le> sequence s \<and> (proj v, sequence s + 1) \<notin> ooov\<alpha>)"
      using ibs by simp
    show ?thesis unfolding res sats_maximal_def
    proof (intro allI impI)
      fix \<alpha>k inn pq \<beta>k sts
      assume a: "(sats_seqs(proj v \<mapsto> (inner0(v \<mapsto> s'), pseq0))) \<alpha>k = Some (inn, pq)" and b: "inn \<beta>k = Some sts"
      show "active_seq_maximal proj ooov\<alpha> \<beta>k sts \<and> parked_seq_maximal proj ooov\<alpha> \<beta>k sts"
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

text \<open>Operator-level \<alpha> SEQMAX leg at wf_sincei' (obs_ref = obs): @{const sats_maximal}
  onto the grown \<alpha>-set.  The base's back_index/\<beta>-verdict legs are replaced by the per-key
  \<beta>-domain equation (every listed \<beta>-key has a stored cell, whose PKin branch delivers
  \<open>proj \<beta>_key = v\<close> and the wf_Sats').\<close>
lemma insert_alpha_seqmax_gc:
  assumes wf: "wf_sincei' fr wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs obs attrs back_index sats_seqs"
      and sm: "sats_maximal proj ooov\<alpha> sats_seqs"
      and fri: "fr \<le> i"
  shows "sats_maximal proj (insert (v, i) ooov\<alpha>) (fst (insert_alpha Temporal.Past v i obs I (back_index_add_\<alpha> v back_index) sats_seqs))"
proof -
  let ?\<alpha>' = "insert (v, i) ooov\<alpha>"
  let ?bi' = "back_index_add_\<alpha> v back_index"
  let ?ss' = "fst (insert_alpha Temporal.Past v i obs I ?bi' sats_seqs)"
  from wf[unfolded wf_sincei'_def] have Sobs: "wf_obs_seq obs" by blast
  from wf[unfolded wf_sincei'_def] have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key
                    \<and> wf_Sats' fr Temporal.Past proj I obs obs ooov\<alpha> ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
        \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> alive_tp fr I obs i})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> alive_tp fr I obs i} = {}"
    by auto
  have aivi: "alive_tp fr I obs i" by (rule alive_tp_ge_fr[OF fri])
  show ?thesis unfolding sats_maximal_def
  proof (intro allI impI)
    fix \<alpha>_key inner pseq \<beta>_key sats
    assume look: "?ss' \<alpha>_key = Some (inner, pseq)" and inn: "inner \<beta>_key = Some sats"
    show "active_seq_maximal proj ?\<alpha>' \<beta>_key sats \<and> parked_seq_maximal proj ?\<alpha>' \<beta>_key sats"
    proof (cases "\<alpha>_key = v")
      case False
      have ss'_eq: "?ss' \<alpha>_key = sats_seqs \<alpha>_key"
        using False by (auto simp: insert_alpha_def Let_def case_prod_beta split: option.splits)
      hence sq: "sats_seqs \<alpha>_key = Some (inner, pseq)" using look by simp
      have base: "active_seq_maximal proj ooov\<alpha> \<beta>_key sats \<and> parked_seq_maximal proj ooov\<alpha> \<beta>_key sats"
        using sm sq inn by (auto simp: sats_maximal_def)
      have p\<beta>: "\<alpha>_key = proj \<beta>_key" using PKin[rule_format, of \<alpha>_key \<beta>_key] sq inn by (auto split: option.splits)
      hence "proj \<beta>_key \<noteq> v" using False by simp
      thus ?thesis using base by (auto simp: active_seq_maximal_def parked_seq_maximal_def)
    next
      case True
      show ?thesis
      proof (cases "sats_seqs v")
        case None
        have ss'v: "?ss' v = Some (Map.empty, [i])" using None by (simp add: insert_alpha_def Let_def)
        have "inner = Map.empty" using look True ss'v by simp
        thus ?thesis using inn by simp
      next
        case (Some a)
        obtain inner_map pseq0 where sq: "sats_seqs v = Some (inner_map, pseq0)" using Some by (cases a) auto
        define g where "g = (\<lambda>\<beta>. fst (update_alpha_sats Temporal.Past (case inner_map \<beta> of None \<Rightarrow> Sats [] [] | Some x \<Rightarrow> x) (List.insert i pseq0) obs I))"
        have ss'v: "?ss' v = Some (map_of (map (\<lambda>\<beta>. (\<beta>, g \<beta>)) (back_index_all_\<beta> v back_index)), List.insert i pseq0)"
          using sq by (simp add: insert_alpha_def Let_def case_prod_beta g_def comp_def)
        have inner_eq: "inner = map_of (map (\<lambda>\<beta>. (\<beta>, g \<beta>)) (back_index_all_\<beta> v back_index))" using look True ss'v by simp
        have inner_mem: "inner \<beta>_key = (if \<beta>_key \<in> set (back_index_all_\<beta> v back_index) then Some (g \<beta>_key) else None)"
          unfolding inner_eq by (rule map_of_map_self)
        have \<beta>in_all: "\<beta>_key \<in> set (back_index_all_\<beta> v back_index)" and satg: "sats = g \<beta>_key"
          using inn inner_mem by (auto split: if_splits)
        have keyv: "distinct pseq0 \<and> set (back_index_all_\<beta> v back_index) = dom inner_map
            \<and> (set pseq0 = {k. (v, k) \<in> ooov\<alpha> \<and> alive_tp fr I obs k})"
          using PKin[rule_format, of v undefined] sq by (auto split: option.splits)
        have dom\<beta>: "set (back_index_all_\<beta> v back_index) = dom inner_map" using keyv by blast
        have "\<beta>_key \<in> dom inner_map" using \<beta>in_all dom\<beta> by simp
        then obtain sats1 where iw: "inner_map \<beta>_key = Some sats1" by auto
        have keyw: "v = proj \<beta>_key \<and> wf_Sats' fr Temporal.Past proj I obs obs ooov\<alpha> ooov\<beta> \<beta>_key sats1"
          using PKin[rule_format, of v \<beta>_key] sq iw by (auto split: option.splits)
        have p\<beta>: "v = proj \<beta>_key"
          and wfw: "wf_Sats' fr Temporal.Past proj I obs obs ooov\<alpha> ooov\<beta> \<beta>_key sats1" using keyw by blast+
        have dpseq: "distinct (List.insert i pseq0)" using keyv by simp
        have inv'': "set (List.insert i pseq0) = {k. (proj \<beta>_key, k) \<in> ?\<alpha>' \<and> alive_tp fr I obs k}"
        proof -
          have "set (List.insert i pseq0) = insert i (set pseq0)" by auto
          also have "\<dots> = insert i {k. (v, k) \<in> ooov\<alpha> \<and> alive_tp fr I obs k}" using keyv by simp
          also have "\<dots> = {k. (v, k) \<in> ?\<alpha>' \<and> alive_tp fr I obs k}" using aivi by auto
          finally show ?thesis using p\<beta> by simp
        qed
        have ce: "(case inner_map \<beta>_key of None \<Rightarrow> Sats [] [] | Some x \<Rightarrow> x) = sats1" using iw by simp
        have "active_seq_maximal proj ?\<alpha>' \<beta>_key (g \<beta>_key) \<and> parked_seq_maximal proj ?\<alpha>' \<beta>_key (g \<beta>_key)"
          unfolding g_def ce
          by (rule update_alpha_sats_seqmax_gc[OF Sobs wfw inv'' dpseq subset_insertI])
        thus ?thesis using satg by simp
      qed
    qed
  qed
qed

text \<open>Operator-level TS SEQMAX leg at wf_sincei' (obs_ref GENERAL — the walk lemmas only
  need the stored reference): maximality of every stored cell is preserved by insert_time.
  The base's sats_dom_ok leg is replaced by the invariant's None-branch.\<close>
lemma insert_time_seqmax_gc:
  assumes wf:     "wf_sincei' fr wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs obs_ref attrs back_index sats_seqs"
      and wfref:  "wf_obs_seq obs_ref"
      and seqmax: "\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow> active_seq_maximal proj ooov\<alpha> \<beta>_key sats"
      and pseqmax: "\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow> parked_seq_maximal proj ooov\<alpha> \<beta>_key sats"
  shows "(\<forall>\<alpha>_key inner pseq \<beta>_key sats. (fst (insert_time Temporal.Past tp obs' I back_index sats_seqs)) \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow> active_seq_maximal proj ooov\<alpha> \<beta>_key sats)
       \<and> (\<forall>\<alpha>_key inner pseq \<beta>_key sats. (fst (insert_time Temporal.Past tp obs' I back_index sats_seqs)) \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow> parked_seq_maximal proj ooov\<alpha> \<beta>_key sats)"
proof -
  let ?ss' = "fst (insert_time Temporal.Past tp obs' I back_index sats_seqs)"
  from wf[unfolded wf_sincei'_def] have PKin: "\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
      Some (inner, pseq) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some sats \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key
                    \<and> wf_Sats' fr Temporal.Past proj I obs obs_ref ooov\<alpha> ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True) \<and> \<alpha>_key \<in> fst ` set back_index
        \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
        \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> alive_tp fr I obs_ref i})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> alive_tp fr I obs_ref i} = {}"
    by auto
  have key: "\<And>\<alpha>_key inner pseq \<beta>_key sats. ?ss' \<alpha>_key = Some (inner, pseq) \<Longrightarrow> inner \<beta>_key = Some sats \<Longrightarrow>
               active_seq_maximal proj ooov\<alpha> \<beta>_key sats \<and> parked_seq_maximal proj ooov\<alpha> \<beta>_key sats"
  proof -
    fix \<alpha>_key inner pseq \<beta>_key sats
    assume look': "?ss' \<alpha>_key = Some (inner, pseq)" and inn': "inner \<beta>_key = Some sats"
    have a_some: "sats_seqs \<alpha>_key \<noteq> None"
    proof
      assume "sats_seqs \<alpha>_key = None"
      hence "\<alpha>_key \<notin> fst ` set back_index" using PKin[rule_format, of \<alpha>_key undefined] by simp
      hence "?ss' \<alpha>_key = None" by (simp add: insert_time_dom)
      thus False using look' by simp
    qed
    then obtain old_inner opseq where sq: "sats_seqs \<alpha>_key = Some (old_inner, opseq)" by auto
    have m\<alpha>: "\<alpha>_key \<in> fst ` set back_index"
      using PKin[rule_format, of \<alpha>_key undefined] sq by (auto split: option.splits)
    define inn where "inn = map_of (zip (back_index_all_\<beta> \<alpha>_key back_index)
            (map (\<lambda>\<beta>. fst (case old_inner \<beta> of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Past sats obs' I))
                 (back_index_all_\<beta> \<alpha>_key back_index)))"
    have look: "?ss' \<alpha>_key = Some (inn, opseq)"
      unfolding inn_def by (rule insert_time_lookup[where sats_seqs=sats_seqs and \<alpha>_key=\<alpha>_key, OF sq m\<alpha>])
    have inneq: "inner = inn" using look look' by simp
    have b_in: "\<beta>_key \<in> set (back_index_all_\<beta> \<alpha>_key back_index)"
    proof -
      have "inn \<beta>_key = Some sats" using inn' inneq by simp
      thus ?thesis unfolding inn_def by (metis map_of_SomeD set_zip_leftD)
    qed
    have inn_b: "inn \<beta>_key = Some (fst (case old_inner \<beta>_key of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Past sats obs' I))"
      unfolding inn_def using b_in by (simp add: map_of_zip_map)
    have sats_eq: "sats = fst (case old_inner \<beta>_key of None \<Rightarrow> (Sats [] [], []) | Some sats \<Rightarrow> update_sats_time Temporal.Past sats obs' I)"
      using inn' inneq inn_b by simp
    show "active_seq_maximal proj ooov\<alpha> \<beta>_key sats \<and> parked_seq_maximal proj ooov\<alpha> \<beta>_key sats"
    proof (cases "old_inner \<beta>_key")
      case None thus ?thesis using sats_eq by (simp add: active_seq_maximal_def parked_seq_maximal_def)
    next
      case (Some os)
      have vkey: "distinct opseq \<and> \<alpha>_key = proj \<beta>_key
          \<and> wf_Sats' fr Temporal.Past proj I obs obs_ref ooov\<alpha> ooov\<beta> \<beta>_key os
          \<and> (set opseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> alive_tp fr I obs_ref i})"
        using PKin[rule_format, of \<alpha>_key \<beta>_key] sq Some by (auto split: option.splits)
      have wfos: "wf_Sats' fr Temporal.Past proj I obs obs_ref ooov\<alpha> ooov\<beta> \<beta>_key os"
        and p\<beta>: "\<alpha>_key = proj \<beta>_key" using vkey by blast+
      have amos: "active_seq_maximal proj ooov\<alpha> \<beta>_key os" by (rule seqmax[rule_format, OF sq Some])
      have pmos: "parked_seq_maximal proj ooov\<alpha> \<beta>_key os" by (rule pseqmax[rule_format, OF sq Some])
      have ivos: "set opseq = {j. (proj \<beta>_key, j) \<in> ooov\<alpha> \<and> alive_tp fr I obs_ref j}" using vkey p\<beta> by auto
      have dvos: "distinct opseq" using vkey by blast
      have se: "sats = fst (update_sats_time Temporal.Past os obs' I)" using sats_eq Some by simp
      show ?thesis unfolding se
        by (rule update_sats_time_seqmax_gc[OF wfos amos pmos ivos dvos wfref])
    qed
  qed
  show ?thesis using key by blast
qed

(* ============================================================================================
   DRAFT: SinceGC capstone wave — append to SinceGC.thy AFTER (in this order)
     1. sincegc_kernel_draft.thy   (compl_imp_exact .. since_op_step_Adv)
     2. sincegc_out_draft.thy      (insert_beta/alpha/time_out_gc + the three *_seqmax_gc legs)
   Contents, in dependency order:
     A. since_op_step_Val_max   — unified Val step at wf_sincei' (mirror of
                                     since_op_step_Val_max, Since.thy:14196, fused with the
                                     out-assembly of since_op_step_Val, Since.thy:1812)
     B. since_op_step_TS        — TS step at wf_sincei' (mirror of since_op_step_TS,
                                     Since.thy:3250) + the NEW obs_ref re-pin (syncD after the
                                     obs_ref-general wave) + compl maintenance at obs'
     C. since_op_steps          — THE CAPSTONE (mirror of since_op_steps, Since.thy:14862,
                                     shape of neg_since_op_steps_gc, NegativeSince.thy:5791)
     D. wf_since_gc + packaging    — trace-level invariant (mirror of wf_since tail conjuncts,
                                     Since.thy:52-76, and wf_negsince_gc, NegativeSince.thy:6375)
   External names consumed (grep-verified this session):
     Since.thy:  wf_sincei' (7380), wf_sincei'_insert_alpha (9804), wf_sincei'_insert_beta (9984),
                 wf_sincei'_insert_time (10231), sats_maximal (14004), sats_maximalI (14009),
                 active/parked_seq_maximal (1920/1923), since_delta_via_seq (373),
                 SINCE_mono (13459), SINCE_obs_mono (13464), since_TS_delta_tp_lb (13874),
                 SINCE_Binsert_delta_tp (13913), SINCE_Ainsert_delta_tp (13932)
     Base.thy:   steps_Nil (1728), steps_Cons (1737), not1_2_eq_2 (1755), not2_2_eq_1 (1758),
                 valid_inputs (1831), valid_Adv (1858), insert_Collect_compr (1861),
                 valid_Adv_mono (1871), finite_adv (1926), valid_outputs_append (1945),
                 maps_Val_set (2023), Val_image_eq_iff (2028), valid_outputs_all_Val (2052)
     Temporal.thy: insert_preserves_lit_cover (9906), obs_after (9938), obs_reflects_trace (9950),
                 valid_ts (10056)
     ObservationSequence.thy: wf_obs_seq_insert_into_obsseq (1456)
     kernel wave: compl_imp_exact, alive_tp_compl_stable_pred, wf_sincei'_obs_ref_syncD,
                 since_op_step_Adv
     out wave:   insert_beta_out_gc, insert_alpha_out_gc, insert_time_out_gc,
                 insert_beta_seqmax_gc, insert_alpha_seqmax_gc, insert_time_seqmax_gc
   ============================================================================================ *)

subsection \<open>A. The unified Val step at the GC invariant\<close>

lemma since_op_step_Val_max:
  \<comment> \<open>Mirror of since_op_step_Val_max (Since.thy:14196) at wf_sincei' pinned (obs, obs): Val k i v
     grows the k-side ooov set, obs and the frontier are FIXED.  The base's wm-hypothesis is kept;
     the frontier hypothesis frle (refl-dischargeable in the capstone, where fr IS min wm - 1)
     yields the fri: fr \<le> i the pinned waves and the _gc out/seqmax legs need:
     fr \<le> min wm - 1 \<le> min wm \<le> wm_k \<le> i — monus-total (at min wm = 0: fr \<le> 0 \<le> i).
     Out conjunct assembled EXACTLY as since_op_step_Val (Since.thy:1838-1850 for k=1 via
     maps_Val_set/Val_image_eq_iff, 1868-1901 for k=2 via since_delta_via_seq).  len is carried
     for capstone-callsite mirror fidelity (unused here, as in the _gc leg signatures).\<close>
  assumes wf:   "wf_sincei' fr wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs obs attrs back_index sats_seqs"
      and sm:   "sats_maximal proj ooov\<alpha> sats_seqs"
      and frle: "fr \<le> min wm_\<alpha> wm_\<beta> - 1"
      and wm:   "if k = 1 then wm_\<alpha> \<le> i else wm_\<beta> \<le> i"
      and len:  "length v = length (attrs k)"
      and st:   "step (since_op f proj I obs attrs back_index sats_seqs) (input.Val k i v) = (out, M)"
  shows "\<exists>back_index' sats_seqs'. M = since_op f proj I obs attrs back_index' sats_seqs' \<and>
     wf_sincei' fr wm_\<alpha> wm_\<beta> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)
       (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<alpha> \<beta> f proj I obs obs attrs back_index' sats_seqs' \<and>
     sats_maximal proj (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) sats_seqs' \<and>
     set out = (\<lambda>(v, i). output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) `
       (if k = 1 then SINCE I obs attrs (insert (v, i) ooov\<alpha>) ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta> else SINCE I obs attrs ooov\<alpha> (insert (v, i) ooov\<beta>) - SINCE I obs attrs ooov\<alpha> ooov\<beta>)"
proof -
  have fri: "fr \<le> i"
  proof -
    have m1: "min wm_\<alpha> wm_\<beta> - 1 \<le> min wm_\<alpha> wm_\<beta>" by (rule diff_le_self)
    have frmin: "fr \<le> min wm_\<alpha> wm_\<beta>" using frle m1 by (rule order_trans)
    show ?thesis
    proof (cases "k = 1")
      case True
      have "min wm_\<alpha> wm_\<beta> \<le> wm_\<alpha>" by (rule min.cobounded1)
      moreover have "wm_\<alpha> \<le> i" using wm True by simp
      ultimately show ?thesis using frmin by linarith
    next
      case False
      have "min wm_\<alpha> wm_\<beta> \<le> wm_\<beta>" by (rule min.cobounded2)
      moreover have "wm_\<beta> \<le> i" using wm False by simp
      ultimately show ?thesis using frmin by linarith
    qed
  qed
  show ?thesis
  proof (cases "k = 1")
    case True
    obtain ss' outp where ia: "insert_alpha Temporal.Past v i obs I (back_index_add_\<alpha> v back_index) sats_seqs = (ss', outp)"
      by (cases "insert_alpha Temporal.Past v i obs I (back_index_add_\<alpha> v back_index) sats_seqs") auto
    have stu: "step (since_op f proj I obs attrs back_index sats_seqs) (input.Val k i v)
               = (List.maps (\<lambda>(v, is). map (\<lambda>i. output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) outp,
                  since_op f proj I obs attrs (back_index_add_\<alpha> v back_index) ss')"
      using True ia by (simp add: Let_def case_prod_beta)
    have outeq: "out = List.maps (\<lambda>(v, is). map (\<lambda>i. output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) outp"
      and Meq: "M = since_op f proj I obs attrs (back_index_add_\<alpha> v back_index) ss'"
      using st stu by auto
    have e: "ss' = fst (insert_alpha Temporal.Past v i obs I (back_index_add_\<alpha> v back_index) sats_seqs)" using ia by simp
    have wf': "wf_sincei' fr wm_\<alpha> wm_\<beta> (insert (v, i) ooov\<alpha>) ooov\<beta> \<alpha> \<beta> f proj I obs obs attrs (back_index_add_\<alpha> v back_index) ss'"
      unfolding e by (rule wf_sincei'_insert_alpha[OF wf fri])
    have max': "sats_maximal proj (insert (v, i) ooov\<alpha>) ss'"
      unfolding e by (rule insert_alpha_seqmax_gc[OF wf sm fri])
    have outeq': "set out = (\<lambda>(v, i). output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) ` (SINCE I obs attrs (insert (v, i) ooov\<alpha>) ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>)"
    proof -
      have op: "outp = snd (insert_alpha Temporal.Past v i obs I (back_index_add_\<alpha> v back_index) sats_seqs)"
        using ia by simp
      have base: "(\<lambda>(w, m). output.Val m w) ` {(w, m). \<exists>is. (w, is) \<in> set outp \<and> m \<in> set is}
                = (\<lambda>(w, m). output.Val m w) ` (SINCE I obs attrs (insert (v, i) ooov\<alpha>) ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>)"
        using insert_alpha_out_gc[where v = v, OF wf fri]
        unfolding op[symmetric] maps_Val_set[of "\<lambda>x. x"] .
      hence PD: "{(w, m). \<exists>is. (w, is) \<in> set outp \<and> m \<in> set is}
               = SINCE I obs attrs (insert (v, i) ooov\<alpha>) ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>"
        by (simp add: Val_image_eq_iff)
      show ?thesis unfolding outeq maps_Val_set PD ..
    qed
    show ?thesis using Meq wf' max' outeq' True
      by (auto intro!: exI[where x="back_index_add_\<alpha> v back_index"] exI[where x=ss'])
  next
    case False
    obtain ss' outp where ib: "insert_beta Temporal.Past (proj v) v i I obs sats_seqs = (ss', outp)"
      by (cases "insert_beta Temporal.Past (proj v) v i I obs sats_seqs") auto
    have stu: "step (since_op f proj I obs attrs back_index sats_seqs) (input.Val k i v)
               = (map (\<lambda>i. output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) outp,
                  since_op f proj I obs attrs (back_index_add_\<beta> (proj v) v back_index) ss')"
      using False ib by (simp add: Let_def case_prod_beta)
    have outeq: "out = map (\<lambda>i. output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) outp"
      and Meq: "M = since_op f proj I obs attrs (back_index_add_\<beta> (proj v) v back_index) ss'"
      using st stu by auto
    have e: "ss' = fst (insert_beta Temporal.Past (proj v) v i I obs sats_seqs)" using ib by simp
    have wf': "wf_sincei' fr wm_\<alpha> wm_\<beta> ooov\<alpha> (insert (v, i) ooov\<beta>) \<alpha> \<beta> f proj I obs obs attrs (back_index_add_\<beta> (proj v) v back_index) ss'"
      unfolding e by (rule wf_sincei'_insert_beta[OF wf fri])
    have max': "sats_maximal proj ooov\<alpha> ss'"
      unfolding e by (rule insert_beta_seqmax_gc[OF wf sm fri])
    have outeq': "set out = (\<lambda>(v, i). output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) ` (SINCE I obs attrs ooov\<alpha> (insert (v, i) ooov\<beta>) - SINCE I obs attrs ooov\<alpha> ooov\<beta>)"
    proof -
      from wf[unfolded wf_sincei'_def] have S3: "proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)"
        and S5: "attrs 1 = fv_tra \<alpha>" and S6: "attrs 2 = fv_tra \<beta>" by blast+
      have pj: "perm_tuple (attrs 2) (attrs 1) = proj" using S3 S5 S6 by simp
      have since_seq: "\<And>m. ((v, m) \<in> SINCE I obs attrs ooov\<alpha> ooov\<beta>)
            = (\<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j m)"
        by (auto simp: SINCE_def SEQ_def pj)
      have op: "outp = snd (insert_beta Temporal.Past (proj v) v i I obs sats_seqs)" using ib by simp
      have so: "set outp = {m. (v, m, i) \<in> SEQ proj ooov\<alpha> (insert (v, i) ooov\<beta>)
                  \<and> tp_qualifies I obs i m
                  \<and> \<not> (\<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j m)}"
        using insert_beta_out_gc[where v = v, OF wf fri] op by simp
      have eqD: "{m. (v, m, i) \<in> SEQ proj ooov\<alpha> (insert (v, i) ooov\<beta>)
                  \<and> tp_qualifies I obs i m
                  \<and> \<not> (\<exists>j. (v, m, j) \<in> SEQ proj ooov\<alpha> ooov\<beta> \<and> tp_qualifies I obs j m)}
              = {m. (v, m, i) \<in> SEQ proj ooov\<alpha> (insert (v, i) ooov\<beta>)
                  \<and> tp_qualifies I obs i m
                  \<and> (v, m) \<notin> SINCE I obs attrs ooov\<alpha> ooov\<beta>}"
        using since_seq by auto
      have sd: "SINCE I obs attrs ooov\<alpha> (insert (v, i) ooov\<beta>) - SINCE I obs attrs ooov\<alpha> ooov\<beta>
          = (\<lambda>m. (v, m)) ` {m. (v, m, i) \<in> SEQ proj ooov\<alpha> (insert (v, i) ooov\<beta>)
                  \<and> tp_qualifies I obs i m
                  \<and> (v, m) \<notin> SINCE I obs attrs ooov\<alpha> ooov\<beta>}"
        by (rule since_delta_via_seq[OF pj])
      have "set out = (\<lambda>i. output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) ` set outp" using outeq by simp
      also have "\<dots> = (\<lambda>i. output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) ` {m. (v, m, i) \<in> SEQ proj ooov\<alpha> (insert (v, i) ooov\<beta>)
                  \<and> tp_qualifies I obs i m
                  \<and> (v, m) \<notin> SINCE I obs attrs ooov\<alpha> ooov\<beta>}"
        using so eqD by simp
      also have "\<dots> = (\<lambda>(v, i). output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) ` (SINCE I obs attrs ooov\<alpha> (insert (v, i) ooov\<beta>) - SINCE I obs attrs ooov\<alpha> ooov\<beta>)"
        unfolding sd by (simp add: image_image)
      finally show ?thesis .
    qed
    show ?thesis using Meq wf' max' outeq' False
      by (auto intro!: exI[where x="back_index_add_\<beta> (proj v) v back_index"] exI[where x=ss'])
  qed
qed

subsection \<open>B. The TS step at the GC invariant: wave, re-pin, out, compl maintenance\<close>

lemma since_op_step_TS:
  \<comment> \<open>Mirror of since_op_step_TS (Since.thy:3250) at wf_sincei', with THE new composition: the
     obs_ref-GENERAL wave wf_sincei'_insert_time (10231) takes the pinned pre-state (obs, obs) to
     (obs', obs); the m-1 freeze alive_tp_compl_stable_pred (kernel) certifies aliveness agreement
     between obs' and obs at fr = min wm - 1, and wf_sincei'_obs_ref_syncD (kernel) re-pins to
     (obs', obs').  The SAME notlit/tslo/tshi/compl bundle discharges both the wave and the freeze.
     exB (the wave's sub-frontier exactness) = compl_imp_exact after p < fr \<le> min wm (diff_le_self,
     no case split).  Out via insert_time_out_gc (out wave) + the maps_Val_set bridge (base idiom
     3280-3288).  sats_maximal via insert_time_seqmax_gc (obs_ref-general; obs_ref := obs) +
     sats_maximalI.  Compl re-established at obs' via insert_preserves_lit_cover (Temporal.thy:9906),
     tp \<noteq> 0 from tpc + p < min wm; min wm = 0 makes the \<forall> vacuous — no explicit split needed.
     back_index is UNCHANGED by the TS branch, so only sats_seqs' is existential.\<close>
  assumes wf:     "wf_sincei' fr wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs obs attrs back_index sats_seqs"
      and frm:    "fr = min wm_\<alpha> wm_\<beta> - 1"
      and tpc:    "min wm_\<alpha> wm_\<beta> \<le> tp"
      and notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
      and tslo:   "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
      and tshi:   "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
      and sm:     "sats_maximal proj ooov\<alpha> sats_seqs"
      and compl:  "\<forall>p < min wm_\<alpha> wm_\<beta>. \<exists>t. find (inside_tp p) obs = Some (Literal p t)"
      and st:     "step (since_op f proj I obs attrs back_index sats_seqs) (input.TS tp ts) = (out, M)"
  shows "\<exists>sats_seqs'. M = since_op f proj I (insert_into_obsseq tp ts obs) attrs back_index sats_seqs' \<and>
     wf_sincei' fr wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I (insert_into_obsseq tp ts obs) (insert_into_obsseq tp ts obs) attrs back_index sats_seqs' \<and>
     sats_maximal proj ooov\<alpha> sats_seqs' \<and>
     set out = (\<lambda>(v, i). output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) `
       (SINCE I (insert_into_obsseq tp ts obs) attrs ooov\<alpha> ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>) \<and>
     (\<forall>p < min wm_\<alpha> wm_\<beta>. \<exists>t. find (inside_tp p) (insert_into_obsseq tp ts obs) = Some (Literal p t))"
proof -
  define obs' where "obs' = insert_into_obsseq tp ts obs"
  from wf[unfolded wf_sincei'_def] have wfobs: "wf_obs_seq obs" by blast
  have seqmax: "\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow> active_seq_maximal proj ooov\<alpha> \<beta>_key sats"
    using sm by (auto simp: sats_maximal_def)
  have pseqmax: "\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow> parked_seq_maximal proj ooov\<alpha> \<beta>_key sats"
    using sm by (auto simp: sats_maximal_def)
  have exB: "\<And>p. p < fr \<Longrightarrow> snd (approximate_ts p obs) = enat (fst (approximate_ts p obs))"
  proof -
    fix p assume pfr: "p < fr"
    have "fr \<le> min wm_\<alpha> wm_\<beta>" unfolding frm by (rule diff_le_self)
    hence "p < min wm_\<alpha> wm_\<beta>" using pfr by linarith
    thus "snd (approximate_ts p obs) = enat (fst (approximate_ts p obs))"
      by (rule compl_imp_exact[OF compl])
  qed
  obtain ss' outp where it: "insert_time Temporal.Past tp obs' I back_index sats_seqs = (ss', outp)"
    by (cases "insert_time Temporal.Past tp obs' I back_index sats_seqs") auto
  have stu: "step (since_op f proj I obs attrs back_index sats_seqs) (input.TS tp ts)
             = (List.maps (\<lambda>(v, is). map (\<lambda>i. output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) outp,
                since_op f proj I obs' attrs back_index ss')"
    using it by (simp add: Let_def case_prod_beta obs'_def)
  have outeq: "out = List.maps (\<lambda>(v, is). map (\<lambda>i. output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) is) outp"
    and Meq: "M = since_op f proj I obs' attrs back_index ss'"
    using st stu by auto
  have e: "ss' = fst (insert_time Temporal.Past tp obs' I back_index sats_seqs)" using it by simp
  \<comment> \<open>the wave: (obs, obs) \<rightarrow> (obs', obs)\<close>
  have wfmid: "wf_sincei' fr wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs' obs attrs back_index ss'"
    unfolding e by (rule wf_sincei'_insert_time[OF wf obs'_def notlit tslo tshi wfobs exB seqmax pseqmax])
  \<comment> \<open>the re-pin: aliveness at fr = min wm - 1 is frozen under the insert (m-1 dividend)\<close>
  have ag: "\<And>n. alive_tp fr I obs' n = alive_tp fr I obs n"
    unfolding obs'_def by (rule alive_tp_compl_stable_pred[OF wfobs notlit tslo tshi compl frm])
  have wf': "wf_sincei' fr wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs' obs' attrs back_index ss'"
    by (rule wf_sincei'_obs_ref_syncD[OF wfmid ag])
  \<comment> \<open>maximality (walk lemmas only read the stored reference; obs_ref := obs)\<close>
  have smpair: "(\<forall>\<alpha>_key inner pseq \<beta>_key sats. ss' \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow> active_seq_maximal proj ooov\<alpha> \<beta>_key sats)
              \<and> (\<forall>\<alpha>_key inner pseq \<beta>_key sats. ss' \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow> parked_seq_maximal proj ooov\<alpha> \<beta>_key sats)"
    unfolding e by (rule insert_time_seqmax_gc[OF wf wfobs seqmax pseqmax])
  have sm': "sats_maximal proj ooov\<alpha> ss'"
    by (rule sats_maximalI[OF smpair[THEN conjunct1] smpair[THEN conjunct2]])
  \<comment> \<open>output delta (base bridge idiom, Since.thy:3280-3288)\<close>
  have outeq': "set out = (\<lambda>(v, i). output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) ` (SINCE I obs' attrs ooov\<alpha> ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>)"
  proof -
    have op: "outp = snd (insert_time Temporal.Past tp obs' I back_index sats_seqs)" using it by simp
    have base: "(\<lambda>(w, m). output.Val m w) ` {(w, m). \<exists>is. (w, is) \<in> set outp \<and> m \<in> set is}
              = (\<lambda>(w, m). output.Val m w) ` (SINCE I obs' attrs ooov\<alpha> ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>)"
      using insert_time_out_gc[OF wf obs'_def notlit tslo tshi seqmax pseqmax exB]
      unfolding op[symmetric] maps_Val_set[of "\<lambda>x. x"] .
    hence PD: "{(w, m). \<exists>is. (w, is) \<in> set outp \<and> m \<in> set is}
             = SINCE I obs' attrs ooov\<alpha> ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>"
      by (simp add: Val_image_eq_iff)
    show ?thesis unfolding outeq maps_Val_set PD ..
  qed
  \<comment> \<open>compl maintenance at obs' (base complTS idiom, Since.thy:15181-15188)\<close>
  have compl': "\<forall>p < min wm_\<alpha> wm_\<beta>. \<exists>t. find (inside_tp p) obs' = Some (Literal p t)"
  proof (intro allI impI)
    fix p assume pm: "p < min wm_\<alpha> wm_\<beta>"
    then obtain t where lp: "find (inside_tp p) obs = Some (Literal p t)" using compl by blast
    have tpne: "tp \<noteq> 0" using tpc pm by auto
    have "find (inside_tp p) obs' = Some (Literal p t)"
      unfolding obs'_def by (rule insert_preserves_lit_cover[OF wfobs notlit tslo tshi tpne lp])
    thus "\<exists>t. find (inside_tp p) obs' = Some (Literal p t)" by blast
  qed
  show ?thesis using Meq wf' sm' outeq' compl' unfolding obs'_def by blast
qed

subsection \<open>C. THE CAPSTONE: since_op over a valid input batch\<close>

lemma since_op_steps:
  \<comment> \<open>Mirror of since_op_steps (Since.thy:14862) with the GC deltas: operator since_op; invariant
     wf_sincei' at the frontier min wm - 1, obs_ref PINNED to obs (pre) resp. obs' (post) — the
     re-pin after every TS is inside since_op_step_TS; the sats_maximal premise/conclusion and
     ALL spec-level conjuncts (valid_outputs, output-delta telescoping, SINCE-mono, obs' = obs_after,
     valid_Adv) are IDENTICAL to the base — SINCE sets do not mention the frontier.  Shape precedent:
     neg_since_op_steps_gc (NegativeSince.thy:5791, GREEN).  Case dispatch: Val \<rightarrow>
     since_op_step_Val_max (frle by order_refl: the carried frontier IS min wm - 1); TS \<rightarrow>
     since_op_step_TS (frm by refl; compl' returned by the step); Adv \<rightarrow> since_op_step_Adv
     (kernel; frle by order_refl, frontier re-keyed to the raised min via f 1/f 2 = wm rewrites;
     compl re-supplied at the raised min from valid_ts's \<forall>p<i literals, exactly as the base
     15026-15033).\<close>
  "wf_sincei' (min wm_\<alpha> wm_\<beta> - 1) wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs obs attrs back_index sats_seqs \<and> sats_maximal proj ooov\<alpha> sats_seqs \<Longrightarrow>
   valid_inputs f attrs is \<Longrightarrow> valid_ts f obs is \<Longrightarrow>
   steps (since_op f proj I obs attrs back_index sats_seqs) is = (out, M) \<Longrightarrow>
   (\<forall>p < min wm_\<alpha> wm_\<beta>. \<exists>t. find (inside_tp p) obs = Some (Literal p t)) \<Longrightarrow>
   (\<forall>(v, j)\<in>ooov\<beta>. length v = length (attrs 2)) \<Longrightarrow>
   valid_outputs (min wm_\<alpha> wm_\<beta>) (length (sane_union (attrs 1) (attrs 2))) out \<and>
   (\<exists>f' back_index' sats_seqs' obs'. M = since_op f' proj I obs' attrs back_index' sats_seqs' \<and>
     wf_sincei'
     (min (Max (insert wm_\<alpha> {i. input.Adv 1 i \<in> set is})) (Max (insert wm_\<beta> {i. input.Adv 2 i \<in> set is})) - 1)
     (Max (insert wm_\<alpha> {i. input.Adv 1 i \<in> set is}))
     (Max (insert wm_\<beta> {i. input.Adv 2 i \<in> set is}))
     (ooov\<alpha> \<union> {(v, i). input.Val 1 i v \<in> set is})
     (ooov\<beta> \<union> {(v, i). input.Val 2 i v \<in> set is}) \<alpha> \<beta> f' proj I obs' obs' attrs back_index' sats_seqs' \<and>
     {(v, i). output.Val i v \<in> set out} =
       (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) `
       (SINCE I obs' attrs (ooov\<alpha> \<union> {(v,i). input.Val 1 i v \<in> set is}) (ooov\<beta> \<union> {(v,i). input.Val 2 i v \<in> set is}) -
        SINCE I obs attrs ooov\<alpha> ooov\<beta>) \<and>
     SINCE I obs attrs ooov\<alpha> ooov\<beta> \<subseteq> SINCE I obs' attrs (ooov\<alpha> \<union> {(v, i). input.Val 1 i v \<in> set is}) (ooov\<beta> \<union> {(v, i). input.Val 2 i v \<in> set is}) \<and>
     obs' = obs_after obs is \<and>
     sats_maximal proj (ooov\<alpha> \<union> {(v, i). input.Val 1 i v \<in> set is}) sats_seqs') \<and>
   valid_Adv {i. output.Adv i \<in> set out} (min wm_\<alpha> wm_\<beta>)
     (min (Max (insert wm_\<alpha> {i. input.Adv 1 i \<in> set is})) (Max (insert wm_\<beta> {i. input.Adv 2 i \<in> set is})))"
proof (induct f attrs "is" arbitrary: out M wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> obs back_index sats_seqs rule: valid_inputs.induct)
  case (1 f attrs)
  \<comment> \<open>empty input: state unchanged, obs' = obs, output delta = SINCE - SINCE = {}, watermarks (and
      hence the frontier expression) unchanged.\<close>
  from "1.prems"(4) have o: "out = []" "M = since_op f proj I obs attrs back_index sats_seqs" by auto
  show ?case using o "1.prems"(1)
    by (auto intro!: exI[where x=f] exI[where x=back_index] exI[where x=sats_seqs] exI[where x=obs])
next
  case (2 f attrs k i v "is")
  \<comment> \<open>Val k i v: since_op_step_Val_max (obs FIXED, frontier FIXED, ooov grows by (v,i),
      maximality re-keyed); apply IH; telescope the output delta via SINCE_mono.\<close>
  have wfs2: "wf_sincei' (min wm_\<alpha> wm_\<beta> - 1) wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs obs attrs back_index sats_seqs" using "2.prems"(1) by simp
  have sm2: "sats_maximal proj ooov\<alpha> sats_seqs" using "2.prems"(1) by simp
  from "2.prems"(2) have fki: "f k \<le> i" and lenv: "length v = length (attrs k)" and vis: "valid_inputs f attrs is" by auto
  have wmf2: "f 1 = wm_\<alpha>" "f 2 = wm_\<beta>" using wfs2 by (simp_all add: wf_sincei'_def)
  have wm: "if k = 1 then wm_\<alpha> \<le> i else wm_\<beta> \<le> i" using fki wmf2 by (cases "k = 1") (auto dest!: not1_2_eq_2)
  have frle2: "min wm_\<alpha> wm_\<beta> - 1 \<le> min wm_\<alpha> wm_\<beta> - 1" by (rule order_refl)
  obtain out_v M_v where sv: "step (since_op f proj I obs attrs back_index sats_seqs) (input.Val k i v) = (out_v, M_v)" by fastforce
  obtain bi' ss' where Mv: "M_v = since_op f proj I obs attrs bi' ss'"
    and wf': "wf_sincei' (min wm_\<alpha> wm_\<beta> - 1) wm_\<alpha> wm_\<beta> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<alpha> \<beta> f proj I obs obs attrs bi' ss'"
    and max': "sats_maximal proj (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) ss'"
    and outv: "set out_v = (\<lambda>(v, i). output.Val i (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) ` (if k = 1 then SINCE I obs attrs (insert (v, i) ooov\<alpha>) ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta> else SINCE I obs attrs ooov\<alpha> (insert (v, i) ooov\<beta>) - SINCE I obs attrs ooov\<alpha> ooov\<beta>)"
    using since_op_step_Val_max[OF wfs2 sm2 frle2 wm lenv sv] by blast
  obtain o_r M_r where sr: "steps (since_op f proj I obs attrs bi' ss') is = (o_r, M_r)" by fastforce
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
  note IH = 2(1)[OF conjI[OF wf' max'] vis vts sr compl2 D2']
  from IH have vo_r: "valid_outputs (min wm_\<alpha> wm_\<beta>) (length (sane_union (attrs 1) (attrs 2))) o_r"
    and adv_r: "valid_Adv {ia. output.Adv ia \<in> set o_r} (min wm_\<alpha> wm_\<beta>) (min (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set is})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set is})))" by auto
  from IH obtain f'' bi'' ss'' obs'' where Mr_eq: "M_r = since_op f'' proj I obs'' attrs bi'' ss''"
    and wf_i: "wf_sincei' (min (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set is})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set is})) - 1) (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set is})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set is})) ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). input.Val 1 m w \<in> set is}) ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). input.Val 2 m w \<in> set is}) \<alpha> \<beta> f'' proj I obs'' obs'' attrs bi'' ss''"
    and val_i: "{(w, m). output.Val m w \<in> set o_r} = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) ` (SINCE I obs'' attrs ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). input.Val 1 m w \<in> set is}) ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). input.Val 2 m w \<in> set is}) - SINCE I obs attrs (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>))"
    and mono_i: "SINCE I obs attrs (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<subseteq> SINCE I obs'' attrs ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). input.Val 1 m w \<in> set is}) ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). input.Val 2 m w \<in> set is})"
    and obsp: "obs'' = obs_after obs is"
    and sm_i: "sats_maximal proj ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). input.Val 1 m w \<in> set is}) ss''" by blast
  have advset: "{ia. input.Adv 1 ia \<in> set (input.Val k i v # is)} = {ia. input.Adv 1 ia \<in> set is}"
               "{ia. input.Adv 2 ia \<in> set (input.Val k i v # is)} = {ia. input.Adv 2 ia \<in> set is}" by auto
  have union\<alpha>: "ooov\<alpha> \<union> {(w, m). input.Val 1 m w \<in> set (input.Val k i v # is)} = (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). input.Val 1 m w \<in> set is}"
    by (cases "k = 1") auto
  have union\<beta>: "ooov\<beta> \<union> {(w, m). input.Val 2 m w \<in> set (input.Val k i v # is)} = (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). input.Val 2 m w \<in> set is}"
    by (cases "k = 1") (auto dest!: not1_2_eq_2)
  have sub\<alpha>: "ooov\<alpha> \<subseteq> (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>)" by auto
  have sub\<beta>: "ooov\<beta> \<subseteq> (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>)" by auto
  have BsubA: "SINCE I obs attrs ooov\<alpha> ooov\<beta> \<subseteq> SINCE I obs attrs (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>)" by (rule SINCE_mono[OF sub\<alpha> sub\<beta>])
  have deltaeq: "(if k = 1 then SINCE I obs attrs (insert (v, i) ooov\<alpha>) ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta> else SINCE I obs attrs ooov\<alpha> (insert (v, i) ooov\<beta>) - SINCE I obs attrs ooov\<alpha> ooov\<beta>) = SINCE I obs attrs (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) - SINCE I obs attrs ooov\<alpha> ooov\<beta>"
    by (cases "k = 1") auto
  have valout_v: "{(w, m). output.Val m w \<in> set out_v} = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) ` (SINCE I obs attrs (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) - SINCE I obs attrs ooov\<alpha> ooov\<beta>)"
    unfolding outv deltaeq by (fastforce simp: image_iff split: prod.splits)
  have allvals: "\<forall>x\<in>set out_v. \<exists>w e. x = output.Val e w" using outv by (auto simp: image_iff split: prod.splits)
  have telescope: "{(w, m). output.Val m w \<in> set out} = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) ` (SINCE I obs'' attrs ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). input.Val 1 m w \<in> set is}) ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). input.Val 2 m w \<in> set is}) - SINCE I obs attrs ooov\<alpha> ooov\<beta>)"
  proof -
    have un: "(SINCE I obs attrs (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) - SINCE I obs attrs ooov\<alpha> ooov\<beta>) \<union> (SINCE I obs'' attrs ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). input.Val 1 m w \<in> set is}) ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). input.Val 2 m w \<in> set is}) - SINCE I obs attrs (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>)) = SINCE I obs'' attrs ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). input.Val 1 m w \<in> set is}) ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). input.Val 2 m w \<in> set is}) - SINCE I obs attrs ooov\<alpha> ooov\<beta>"
      using BsubA mono_i by blast
    have "{(w, m). output.Val m w \<in> set out} = {(w, m). output.Val m w \<in> set out_v} \<union> {(w, m). output.Val m w \<in> set o_r}"
      unfolding outM(1) by auto
    also have "... = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) ` ((SINCE I obs attrs (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) - SINCE I obs attrs ooov\<alpha> ooov\<beta>) \<union> (SINCE I obs'' attrs ((if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) \<union> {(w, m). input.Val 1 m w \<in> set is}) ((if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) \<union> {(w, m). input.Val 2 m w \<in> set is}) - SINCE I obs attrs (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>)))"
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
      have "(w, m) \<in> (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) ` (SINCE I obs attrs (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) - SINCE I obs attrs ooov\<alpha> ooov\<beta>)"
      proof -
        have "(w, m) \<in> {(w, m). output.Val m w \<in> set out_v}" using vmem by simp
        thus ?thesis using valout_v by blast
      qed
      then obtain w' where mem: "(w', m) \<in> SINCE I obs attrs (if k = 1 then insert (v, i) ooov\<alpha> else ooov\<alpha>) (if k \<noteq> 1 then insert (v, i) ooov\<beta> else ooov\<beta>) - SINCE I obs attrs ooov\<alpha> ooov\<beta>"
        and weq: "w = perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w'" by auto
      have wj: "min wm_\<alpha> wm_\<beta> \<le> m"
      proof (cases "k = 1")
        case True
        have "(w', m) \<in> SINCE I obs attrs (insert (v, i) ooov\<alpha>) ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>" using mem True by simp
        hence im: "i \<le> m" by (rule SINCE_Ainsert_delta_tp)
        have "wm_\<alpha> \<le> i" using wm True by simp
        hence "wm_\<alpha> \<le> m" using im by simp
        thus ?thesis by (rule min.coboundedI1)
      next
        case False
        have "(w', m) \<in> SINCE I obs attrs ooov\<alpha> (insert (v, i) ooov\<beta>) - SINCE I obs attrs ooov\<alpha> ooov\<beta>" using mem False by simp
        hence im: "i \<le> m" by (rule SINCE_Binsert_delta_tp)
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
    show "\<exists>f' back_index' sats_seqs' obs'. M = since_op f' proj I obs' attrs back_index' sats_seqs' \<and>
       wf_sincei' (min (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Val k i v # is)})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Val k i v # is)})) - 1) (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Val k i v # is)})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Val k i v # is)})) (ooov\<alpha> \<union> {(w, m). input.Val 1 m w \<in> set (input.Val k i v # is)}) (ooov\<beta> \<union> {(w, m). input.Val 2 m w \<in> set (input.Val k i v # is)}) \<alpha> \<beta> f' proj I obs' obs' attrs back_index' sats_seqs' \<and>
       {(w, m). output.Val m w \<in> set out} = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) ` (SINCE I obs' attrs (ooov\<alpha> \<union> {(w, m). input.Val 1 m w \<in> set (input.Val k i v # is)}) (ooov\<beta> \<union> {(w, m). input.Val 2 m w \<in> set (input.Val k i v # is)}) - SINCE I obs attrs ooov\<alpha> ooov\<beta>) \<and>
       SINCE I obs attrs ooov\<alpha> ooov\<beta> \<subseteq> SINCE I obs' attrs (ooov\<alpha> \<union> {(w, m). input.Val 1 m w \<in> set (input.Val k i v # is)}) (ooov\<beta> \<union> {(w, m). input.Val 2 m w \<in> set (input.Val k i v # is)}) \<and>
       obs' = obs_after obs (input.Val k i v # is) \<and>
       sats_maximal proj (ooov\<alpha> \<union> {(w, m). input.Val 1 m w \<in> set (input.Val k i v # is)}) sats_seqs'"
    proof (intro exI[where x=f''] exI[where x=bi''] exI[where x=ss''] exI[where x=obs''] conjI)
      show "M = since_op f'' proj I obs'' attrs bi'' ss''" using outM(2) Mr_eq by simp
      show "wf_sincei' (min (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Val k i v # is)})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Val k i v # is)})) - 1) (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Val k i v # is)})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Val k i v # is)})) (ooov\<alpha> \<union> {(w, m). input.Val 1 m w \<in> set (input.Val k i v # is)}) (ooov\<beta> \<union> {(w, m). input.Val 2 m w \<in> set (input.Val k i v # is)}) \<alpha> \<beta> f'' proj I obs'' obs'' attrs bi'' ss''"
        using wf_i unfolding advset union\<alpha> union\<beta> by simp
      show "{(w, m). output.Val m w \<in> set out} = (\<lambda>(w, m). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w, m)) ` (SINCE I obs'' attrs (ooov\<alpha> \<union> {(w, m). input.Val 1 m w \<in> set (input.Val k i v # is)}) (ooov\<beta> \<union> {(w, m). input.Val 2 m w \<in> set (input.Val k i v # is)}) - SINCE I obs attrs ooov\<alpha> ooov\<beta>)"
        using telescope unfolding union\<alpha> union\<beta> by simp
      show "SINCE I obs attrs ooov\<alpha> ooov\<beta> \<subseteq> SINCE I obs'' attrs (ooov\<alpha> \<union> {(w, m). input.Val 1 m w \<in> set (input.Val k i v # is)}) (ooov\<beta> \<union> {(w, m). input.Val 2 m w \<in> set (input.Val k i v # is)})"
        using BsubA mono_i unfolding union\<alpha> union\<beta> by blast
      show "obs'' = obs_after obs (input.Val k i v # is)" using obsp by simp
      show "sats_maximal proj (ooov\<alpha> \<union> {(w, m). input.Val 1 m w \<in> set (input.Val k i v # is)}) ss''"
        using sm_i unfolding union\<alpha> by simp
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
  \<comment> \<open>Adv k i: since_op_step_Adv (kernel — cleanup at the raised min - 1 REFLECTED in the state);
      frontier re-keyed via f 1/f 2 = wm; apply IH at the raised watermarks with compl re-derived
      from valid_ts's \<forall>p<i literals; valid_outputs/valid_Adv accumulate the Adv.\<close>
  have wf3: "wf_sincei' (min wm_\<alpha> wm_\<beta> - 1) wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs obs attrs back_index sats_seqs" using "3.prems"(1) by simp
  have sm3: "sats_maximal proj ooov\<alpha> sats_seqs" using "3.prems"(1) by simp
  have wmf: "f 1 = wm_\<alpha>" "f 2 = wm_\<beta>" using wf3 by (simp_all add: wf_sincei'_def)
  from "3.prems"(2) have ki: "f k < i" and vis: "valid_inputs (f(k := i)) attrs is" by auto
  have wm_gt: "if k = 1 then wm_\<alpha> < i else wm_\<beta> < i" using ki wmf by (cases "k = 1") (auto dest!: not1_2_eq_2)
  have wle: "wm_\<alpha> \<le> (if k = 1 then i else wm_\<alpha>)" "wm_\<beta> \<le> (if k = 2 then i else wm_\<beta>)" using wm_gt by (auto split: if_splits)
  have frle3: "min wm_\<alpha> wm_\<beta> - 1 \<le> min wm_\<alpha> wm_\<beta> - 1" by (rule order_refl)
  obtain out_a M_a where sa: "step (since_op f proj I obs attrs back_index sats_seqs) (input.Adv k i) = (out_a, M_a)" by fastforce
  from since_op_step_Adv[OF wf3 sm3 frle3 wm_gt sa] obtain bi_a ss_a where
      Ma: "M_a = since_op (f(k := i)) proj I obs attrs bi_a ss_a"
    and wfa0: "wf_sincei' (min ((f(k := i)) 1) ((f(k := i)) 2) - 1) (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>) ooov\<alpha> ooov\<beta> \<alpha> \<beta> (f(k := i)) proj I obs obs attrs bi_a ss_a"
    and maxa: "sats_maximal proj ooov\<alpha> ss_a"
    and outa: "out_a = (if min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>) > min wm_\<alpha> wm_\<beta> then [output.Adv (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>))] else [])"
    by blast
  have feq1: "(f(k := i)) 1 = (if k = 1 then i else wm_\<alpha>)" using wmf(1) by simp
  have feq2: "(f(k := i)) 2 = (if k = 2 then i else wm_\<beta>)" using wmf(2) by simp
  have wfa: "wf_sincei' (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>) - 1) (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>) ooov\<alpha> ooov\<beta> \<alpha> \<beta> (f(k := i)) proj I obs obs attrs bi_a ss_a"
    using wfa0 unfolding feq1 feq2 .
  obtain oi Mi where si: "steps (since_op (f(k := i)) proj I obs attrs bi_a ss_a) is = (oi, Mi)" by fastforce
  have outM: "out = out_a @ oi" "M = Mi" using "3.prems"(4) sa Ma si unfolding steps_Cons by (auto simp: split_beta)
  have vts: "valid_ts (f(k := i)) obs is" using "3.prems"(3) by simp
  have advprec: "\<forall>p < i. \<exists>t. find (inside_tp p) obs = Some (Literal p t)" using "3.prems"(3) by simp
  have minle3: "min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>) \<le> i" using not1_2_eq_2 by (cases "k = 1") auto
  have compl3: "\<forall>p < min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>). \<exists>t. find (inside_tp p) obs = Some (Literal p t)"
  proof (intro allI impI)
    fix p assume "p < min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>)"
    hence "p < i" using minle3 by linarith
    thus "\<exists>t. find (inside_tp p) obs = Some (Literal p t)" using advprec by blast
  qed
  note IH = 3(1)[OF conjI[OF wfa maxa] vis vts si compl3 "3.prems"(6)]
  from IH have vo_i: "valid_outputs (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>)) (length (sane_union (attrs 1) (attrs 2))) oi"
    and adv_i: "valid_Adv {ia. output.Adv ia \<in> set oi} (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>)) (min (Max (insert (if k = 1 then i else wm_\<alpha>) {ia. input.Adv 1 ia \<in> set is})) (Max (insert (if k = 2 then i else wm_\<beta>) {ia. input.Adv 2 ia \<in> set is})))" by auto
  from IH obtain f'' bi' ss' obs' where Mi_eq: "Mi = since_op f'' proj I obs' attrs bi' ss'"
    and wf_i: "wf_sincei' (min (Max (insert (if k = 1 then i else wm_\<alpha>) {ia. input.Adv 1 ia \<in> set is})) (Max (insert (if k = 2 then i else wm_\<beta>) {ia. input.Adv 2 ia \<in> set is})) - 1) (Max (insert (if k = 1 then i else wm_\<alpha>) {ia. input.Adv 1 ia \<in> set is})) (Max (insert (if k = 2 then i else wm_\<beta>) {ia. input.Adv 2 ia \<in> set is})) (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set is}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set is}) \<alpha> \<beta> f'' proj I obs' obs' attrs bi' ss'"
    and val_i: "{(v, ia). output.Val ia v \<in> set oi} = (\<lambda>(v, ia). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, ia)) ` (SINCE I obs' attrs (ooov\<alpha> \<union> {(v,ia). input.Val 1 ia v \<in> set is}) (ooov\<beta> \<union> {(v,ia). input.Val 2 ia v \<in> set is}) - SINCE I obs attrs ooov\<alpha> ooov\<beta>)"
    and mono_i: "SINCE I obs attrs ooov\<alpha> ooov\<beta> \<subseteq> SINCE I obs' attrs (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set is}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set is})"
    and obsp: "obs' = obs_after obs is"
    and sm_i: "sats_maximal proj (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set is}) ss'" by blast
  have fina: "finite {ia. input.Adv 1 ia \<in> set is}" "finite {ia. input.Adv 2 ia \<in> set is}" by (rule finite_adv)+
  have advset: "{ia. input.Adv 1 ia \<in> set (input.Adv k i # is)} = (if k = 1 then insert i {ia. input.Adv 1 ia \<in> set is} else {ia. input.Adv 1 ia \<in> set is})"
               "{ia. input.Adv 2 ia \<in> set (input.Adv k i # is)} = (if k = 2 then insert i {ia. input.Adv 2 ia \<in> set is} else {ia. input.Adv 2 ia \<in> set is})" by auto
  have valset: "{(v, ia). input.Val 1 ia v \<in> set (input.Adv k i # is)} = {(v, ia). input.Val 1 ia v \<in> set is}"
               "{(v, ia). input.Val 2 ia v \<in> set (input.Adv k i # is)} = {(v, ia). input.Val 2 ia v \<in> set is}" by auto
  have mxa: "Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)}) = Max (insert (if k = 1 then i else wm_\<alpha>) {ia. input.Adv 1 ia \<in> set is})"
  proof (cases "k = 1")
    case True
    have "Max (insert wm_\<alpha> (insert i {ia. input.Adv 1 ia \<in> set is})) = max wm_\<alpha> (Max (insert i {ia. input.Adv 1 ia \<in> set is}))"
      using fina(1) by (simp add: Max_insert)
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
    have "Max (insert wm_\<beta> (insert i {ia. input.Adv 2 ia \<in> set is})) = max wm_\<beta> (Max (insert i {ia. input.Adv 2 ia \<in> set is}))"
      using fina(2) by (simp add: Max_insert)
    also have "\<dots> = Max (insert i {ia. input.Adv 2 ia \<in> set is})"
    proof -
      have "i \<le> Max (insert i {ia. input.Adv 2 ia \<in> set is})" by (rule Max_ge[OF finite.insertI[OF fina(2)] insertI1])
      thus ?thesis using True wm_gt by simp
    qed
    finally show ?thesis using True advset(2) by simp
  next
    case False thus ?thesis using not2_2_eq_1 by (auto simp: advset(2))
  qed
  show ?case
  proof (intro conjI)
    show "valid_outputs (min wm_\<alpha> wm_\<beta>) (length (sane_union (attrs 1) (attrs 2))) out"
    proof (cases "min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>) > min wm_\<alpha> wm_\<beta>")
      case True with outa outM(1) vo_i show ?thesis by simp
    next
      case False
      with outa have e: "out_a = []" by simp
      have "min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>) = min wm_\<alpha> wm_\<beta>" using False wle by (auto simp: min_def split: if_splits)
      with e outM(1) vo_i show ?thesis by simp
    qed
  next
    show "\<exists>f' back_index' sats_seqs' obs'. M = since_op f' proj I obs' attrs back_index' sats_seqs' \<and>
       wf_sincei' (min (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Adv k i # is)})) - 1) (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Adv k i # is)}))
         (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.Adv k i # is)}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set (input.Adv k i # is)}) \<alpha> \<beta> f' proj I obs' obs' attrs back_index' sats_seqs' \<and>
       {(v, ia). output.Val ia v \<in> set out} = (\<lambda>(v, ia). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, ia)) ` (SINCE I obs' attrs (ooov\<alpha> \<union> {(v,ia). input.Val 1 ia v \<in> set (input.Adv k i # is)}) (ooov\<beta> \<union> {(v,ia). input.Val 2 ia v \<in> set (input.Adv k i # is)}) - SINCE I obs attrs ooov\<alpha> ooov\<beta>) \<and>
       SINCE I obs attrs ooov\<alpha> ooov\<beta> \<subseteq> SINCE I obs' attrs (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.Adv k i # is)}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set (input.Adv k i # is)}) \<and>
       obs' = obs_after obs (input.Adv k i # is) \<and>
       sats_maximal proj (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.Adv k i # is)}) sats_seqs'"
    proof (intro exI[where x=f''] exI[where x=bi'] exI[where x=ss'] exI[where x=obs'] conjI)
      show "M = since_op f'' proj I obs' attrs bi' ss'" using outM(2) Mi_eq by simp
      show "wf_sincei' (min (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Adv k i # is)})) - 1) (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Adv k i # is)})) (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.Adv k i # is)}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set (input.Adv k i # is)}) \<alpha> \<beta> f'' proj I obs' obs' attrs bi' ss'"
        using wf_i unfolding mxa mxb valset by simp
      show "{(v, ia). output.Val ia v \<in> set out} = (\<lambda>(v, ia). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, ia)) ` (SINCE I obs' attrs (ooov\<alpha> \<union> {(v,ia). input.Val 1 ia v \<in> set (input.Adv k i # is)}) (ooov\<beta> \<union> {(v,ia). input.Val 2 ia v \<in> set (input.Adv k i # is)}) - SINCE I obs attrs ooov\<alpha> ooov\<beta>)"
        using val_i outM(1) outa unfolding valset by (auto split: if_splits)
      show "SINCE I obs attrs ooov\<alpha> ooov\<beta> \<subseteq> SINCE I obs' attrs (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.Adv k i # is)}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set (input.Adv k i # is)})"
        using mono_i unfolding valset by simp
      show "obs' = obs_after obs (input.Adv k i # is)" using obsp by simp
      show "sats_maximal proj (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.Adv k i # is)}) ss'"
        using sm_i unfolding valset by simp
    qed
  next
    show "valid_Adv {ia. output.Adv ia \<in> set out} (min wm_\<alpha> wm_\<beta>) (min (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Adv k i # is)})))"
    proof (cases "min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>) > min wm_\<alpha> wm_\<beta>")
      case True
      have oa: "out_a = [output.Adv (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>))]" using outa True by simp
      have setout: "{ia. output.Adv ia \<in> set out} = insert (min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>)) {ia. output.Adv ia \<in> set oi}"
        unfolding outM(1) oa by auto
      have iAdv: "inj output.Adv" by (simp add: inj_def)
      have finA: "finite {ia. output.Adv ia \<in> set oi}" using finite_vimageI[OF finite_set[of oi] iAdv] by (simp add: vimage_def)
      have nmxa: "Max (insert wm_\<alpha> (insert (if k = 1 then i else wm_\<alpha>) {ia. input.Adv 1 ia \<in> set is})) = Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.Adv k i # is)})"
        by (cases "k = 1") (auto simp: advset(1) insert_commute insert_Collect_compr)
      have nmxb: "Max (insert wm_\<beta> (insert (if k = 2 then i else wm_\<beta>) {ia. input.Adv 2 ia \<in> set is})) = Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.Adv k i # is)})"
        by (cases "k = 2") (auto simp: advset(2) insert_commute insert_Collect_compr dest!: not2_2_eq_1)
      show ?thesis unfolding setout
        using valid_Adv_mono[OF adv_i refl refl finA fina(1) fina(2) True wle(1) wle(2) refl refl refl] nmxa nmxb by simp
    next
      case False
      have oa: "out_a = []" using outa False by simp
      have mineq: "min (if k = 1 then i else wm_\<alpha>) (if k = 2 then i else wm_\<beta>) = min wm_\<alpha> wm_\<beta>" using False wle by (auto simp: min_def split: if_splits)
      have "{ia. output.Adv ia \<in> set out} = {ia. output.Adv ia \<in> set oi}" unfolding outM(1) oa by simp
      thus ?thesis using adv_i mineq mxa mxb by simp
    qed
  qed
next
  case (4 f attrs k i "is")
  \<comment> \<open>TS k i (k=tp, i=ts): obs \<rightarrow> obs' = insert_into_obsseq k i obs, ooov and watermarks (hence
      the frontier) FIXED.  since_op_step_TS packages the wave, the re-pin, maximality, the
      out-delta AND the compl maintenance; IH over is; telescope (B\<subseteq>A via SINCE_obs_mono, A\<subseteq>C via
      IH mono).  TS adds no Adv/Val so Max/ooov sets are unchanged.\<close>
  define obs' where "obs' = insert_into_obsseq k i obs"
  have wfs4: "wf_sincei' (min wm_\<alpha> wm_\<beta> - 1) wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs obs attrs back_index sats_seqs" using "4.prems"(1) by simp
  have sm4: "sats_maximal proj ooov\<alpha> sats_seqs" using "4.prems"(1) by simp
  from wfs4[unfolded wf_sincei'_def] have wfobs: "wf_obs_seq obs" by blast
  have wmf4: "f 1 = wm_\<alpha>" "f 2 = wm_\<beta>" using wfs4 by (simp_all add: wf_sincei'_def)
  from "4.prems"(2) have vis: "valid_inputs f attrs is" by simp
  have C3: "min (f 1) (f 2) \<le> k \<and> (\<forall>t. obs ! (find_index_obs k compare_tp obs) \<noteq> Literal k t)
         \<and> fst (to_ts_range (obs ! (find_index_obs k compare_tp obs))) \<le> i
         \<and> enat i \<le> snd (to_ts_range (obs ! (find_index_obs k compare_tp obs)))
         \<and> valid_ts f (insert_into_obsseq k i obs) is"
    using "4.prems"(3) by simp
  have tpc0: "min (f 1) (f 2) \<le> k" using C3 by simp
  have tpc: "min wm_\<alpha> wm_\<beta> \<le> k" using tpc0 wmf4 by simp
  have notlit: "\<And>t. obs ! (find_index_obs k compare_tp obs) \<noteq> Literal k t" using C3 by simp
  have tslo: "fst (to_ts_range (obs ! (find_index_obs k compare_tp obs))) \<le> i" using C3 by simp
  have tshi: "enat i \<le> snd (to_ts_range (obs ! (find_index_obs k compare_tp obs)))" using C3 by simp
  have vts': "valid_ts f obs' is" using C3 by (simp add: obs'_def)
  obtain out_t M_t where sv: "step (since_op f proj I obs attrs back_index sats_seqs) (input.TS k i) = (out_t, M_t)" by fastforce
  from since_op_step_TS[OF wfs4 refl tpc notlit tslo tshi sm4 "4.prems"(5) sv, folded obs'_def]
  obtain ss_t where
      Mt: "M_t = since_op f proj I obs' attrs back_index ss_t"
    and wf': "wf_sincei' (min wm_\<alpha> wm_\<beta> - 1) wm_\<alpha> wm_\<beta> ooov\<alpha> ooov\<beta> \<alpha> \<beta> f proj I obs' obs' attrs back_index ss_t"
    and sm_t: "sats_maximal proj ooov\<alpha> ss_t"
    and outt: "set out_t = (\<lambda>(v, j). output.Val j (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)) ` (SINCE I obs' attrs ooov\<alpha> ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>)"
    and complTS: "\<forall>p < min wm_\<alpha> wm_\<beta>. \<exists>t. find (inside_tp p) obs' = Some (Literal p t)"
    by blast
  obtain o_r M_r where sr: "steps (since_op f proj I obs' attrs back_index ss_t) is = (o_r, M_r)" by fastforce
  have outM: "out = out_t @ o_r" "M = M_r" using "4.prems"(4) sv Mt sr unfolding steps_Cons by (auto simp: split_beta)
  note IH = 4(1)[OF conjI[OF wf' sm_t] vis vts' sr complTS "4.prems"(6)]
  from IH have vo_i: "valid_outputs (min wm_\<alpha> wm_\<beta>) (length (sane_union (attrs 1) (attrs 2))) o_r"
    and adv_i: "valid_Adv {ia. output.Adv ia \<in> set o_r} (min wm_\<alpha> wm_\<beta>) (min (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set is})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set is})))" by auto
  from IH obtain f'' bi'' ss'' obs'' where Mr_eq: "M_r = since_op f'' proj I obs'' attrs bi'' ss''"
    and wf_i: "wf_sincei' (min (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set is})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set is})) - 1) (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set is})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set is})) (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set is}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set is}) \<alpha> \<beta> f'' proj I obs'' obs'' attrs bi'' ss''"
    and val_i: "{(v, ia). output.Val ia v \<in> set o_r} = (\<lambda>(v, ia). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, ia)) ` (SINCE I obs'' attrs (ooov\<alpha> \<union> {(v,ia). input.Val 1 ia v \<in> set is}) (ooov\<beta> \<union> {(v,ia). input.Val 2 ia v \<in> set is}) - SINCE I obs' attrs ooov\<alpha> ooov\<beta>)"
    and mono_i: "SINCE I obs' attrs ooov\<alpha> ooov\<beta> \<subseteq> SINCE I obs'' attrs (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set is}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set is})"
    and obsp: "obs'' = obs_after obs' is"
    and sm_i: "sats_maximal proj (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set is}) ss''" by blast
  have BsubA: "SINCE I obs attrs ooov\<alpha> ooov\<beta> \<subseteq> SINCE I obs' attrs ooov\<alpha> ooov\<beta>"
    unfolding obs'_def by (rule SINCE_obs_mono[OF wfobs notlit tslo tshi])
  have advset: "{ia. input.Adv 1 ia \<in> set (input.TS k i # is)} = {ia. input.Adv 1 ia \<in> set is}"
               "{ia. input.Adv 2 ia \<in> set (input.TS k i # is)} = {ia. input.Adv 2 ia \<in> set is}" by auto
  have valset: "{(v, ia). input.Val 1 ia v \<in> set (input.TS k i # is)} = {(v, ia). input.Val 1 ia v \<in> set is}"
               "{(v, ia). input.Val 2 ia v \<in> set (input.TS k i # is)} = {(v, ia). input.Val 2 ia v \<in> set is}" by auto
  have valout_t: "{(v, ia). output.Val ia v \<in> set out_t} = (\<lambda>(v, ia). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, ia)) ` (SINCE I obs' attrs ooov\<alpha> ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>)"
    unfolding outt by (fastforce simp: image_iff split: prod.splits)
  have allvals: "\<forall>x\<in>set out_t. \<exists>w e. x = output.Val e w" using outt by (auto simp: image_iff split: prod.splits)
  have telescope: "{(v, ia). output.Val ia v \<in> set out} = (\<lambda>(v, ia). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, ia)) ` (SINCE I obs'' attrs (ooov\<alpha> \<union> {(v,ia). input.Val 1 ia v \<in> set is}) (ooov\<beta> \<union> {(v,ia). input.Val 2 ia v \<in> set is}) - SINCE I obs attrs ooov\<alpha> ooov\<beta>)"
  proof -
    have un: "(SINCE I obs' attrs ooov\<alpha> ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>) \<union> (SINCE I obs'' attrs (ooov\<alpha> \<union> {(v,ia). input.Val 1 ia v \<in> set is}) (ooov\<beta> \<union> {(v,ia). input.Val 2 ia v \<in> set is}) - SINCE I obs' attrs ooov\<alpha> ooov\<beta>) = SINCE I obs'' attrs (ooov\<alpha> \<union> {(v,ia). input.Val 1 ia v \<in> set is}) (ooov\<beta> \<union> {(v,ia). input.Val 2 ia v \<in> set is}) - SINCE I obs attrs ooov\<alpha> ooov\<beta>"
      using BsubA mono_i by blast
    have "{(v, ia). output.Val ia v \<in> set out} = {(v, ia). output.Val ia v \<in> set out_t} \<union> {(v, ia). output.Val ia v \<in> set o_r}"
      unfolding outM(1) by auto
    also have "... = (\<lambda>(v, ia). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, ia)) ` ((SINCE I obs' attrs ooov\<alpha> ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>) \<union> (SINCE I obs'' attrs (ooov\<alpha> \<union> {(v,ia). input.Val 1 ia v \<in> set is}) (ooov\<beta> \<union> {(v,ia). input.Val 2 ia v \<in> set is}) - SINCE I obs' attrs ooov\<alpha> ooov\<beta>))"
      by (simp only: valout_t val_i image_Un)
    finally show ?thesis unfolding un .
  qed
  show ?case
  proof (intro conjI)
    have voa: "valid_outputs (min wm_\<alpha> wm_\<beta>) (length (sane_union (attrs 1) (attrs 2))) out_t"
    proof (rule valid_outputs_all_Val, intro ballI)
      fix x assume xin: "x \<in> set out_t"
      then obtain v j where xeq: "x = output.Val j v" using allvals by auto
      have vmem: "output.Val j v \<in> set out_t" using xin xeq by simp
      have "(v, j) \<in> (\<lambda>(v, ia). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, ia)) ` (SINCE I obs' attrs ooov\<alpha> ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>)"
      proof -
        have "(v, j) \<in> {(v, ia). output.Val ia v \<in> set out_t}" using vmem by simp
        thus ?thesis using valout_t by blast
      qed
      then obtain v' where mem: "(v', j) \<in> SINCE I obs' attrs ooov\<alpha> ooov\<beta> - SINCE I obs attrs ooov\<alpha> ooov\<beta>"
        and veq: "v = perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v'" by auto
      have wj: "min wm_\<alpha> wm_\<beta> \<le> j" using since_TS_delta_tp_lb[OF wfobs notlit tslo tshi "4.prems"(5) complTS[unfolded obs'_def] mem[unfolded obs'_def]] .
      have "length v = length (sane_union (attrs 1) (attrs 2))" using veq by simp
      thus "\<exists>i va. x = output.Val i va \<and> min wm_\<alpha> wm_\<beta> \<le> i \<and> length va = length (sane_union (attrs 1) (attrs 2))" using xeq wj by auto
    qed
    show "valid_outputs (min wm_\<alpha> wm_\<beta>) (length (sane_union (attrs 1) (attrs 2))) out"
      unfolding outM(1) by (rule valid_outputs_append[OF voa vo_i allvals])
  next
    show "\<exists>f' back_index' sats_seqs' obs'. M = since_op f' proj I obs' attrs back_index' sats_seqs' \<and>
       wf_sincei' (min (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.TS k i # is)})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.TS k i # is)})) - 1) (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.TS k i # is)})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.TS k i # is)}))
         (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.TS k i # is)}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set (input.TS k i # is)}) \<alpha> \<beta> f' proj I obs' obs' attrs back_index' sats_seqs' \<and>
       {(v, ia). output.Val ia v \<in> set out} = (\<lambda>(v, ia). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, ia)) ` (SINCE I obs' attrs (ooov\<alpha> \<union> {(v,ia). input.Val 1 ia v \<in> set (input.TS k i # is)}) (ooov\<beta> \<union> {(v,ia). input.Val 2 ia v \<in> set (input.TS k i # is)}) - SINCE I obs attrs ooov\<alpha> ooov\<beta>) \<and>
       SINCE I obs attrs ooov\<alpha> ooov\<beta> \<subseteq> SINCE I obs' attrs (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.TS k i # is)}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set (input.TS k i # is)}) \<and>
       obs' = obs_after obs (input.TS k i # is) \<and>
       sats_maximal proj (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.TS k i # is)}) sats_seqs'"
    proof (intro exI[where x=f''] exI[where x=bi''] exI[where x=ss''] exI[where x=obs''] conjI)
      show "M = since_op f'' proj I obs'' attrs bi'' ss''" using outM(2) Mr_eq by simp
      show "wf_sincei' (min (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.TS k i # is)})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.TS k i # is)})) - 1) (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.TS k i # is)})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.TS k i # is)})) (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.TS k i # is)}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set (input.TS k i # is)}) \<alpha> \<beta> f'' proj I obs'' obs'' attrs bi'' ss''"
        using wf_i unfolding advset valset by simp
      show "{(v, ia). output.Val ia v \<in> set out} = (\<lambda>(v, ia). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, ia)) ` (SINCE I obs'' attrs (ooov\<alpha> \<union> {(v,ia). input.Val 1 ia v \<in> set (input.TS k i # is)}) (ooov\<beta> \<union> {(v,ia). input.Val 2 ia v \<in> set (input.TS k i # is)}) - SINCE I obs attrs ooov\<alpha> ooov\<beta>)"
        using telescope unfolding valset by simp
      show "SINCE I obs attrs ooov\<alpha> ooov\<beta> \<subseteq> SINCE I obs'' attrs (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.TS k i # is)}) (ooov\<beta> \<union> {(v, ia). input.Val 2 ia v \<in> set (input.TS k i # is)})"
        using BsubA mono_i unfolding valset by blast
      show "obs'' = obs_after obs (input.TS k i # is)" using obsp by (simp add: obs'_def)
      show "sats_maximal proj (ooov\<alpha> \<union> {(v, ia). input.Val 1 ia v \<in> set (input.TS k i # is)}) ss''"
        using sm_i unfolding valset by simp
    qed
  next
    show "valid_Adv {ia. output.Adv ia \<in> set out} (min wm_\<alpha> wm_\<beta>) (min (Max (insert wm_\<alpha> {ia. input.Adv 1 ia \<in> set (input.TS k i # is)})) (Max (insert wm_\<beta> {ia. input.Adv 2 ia \<in> set (input.TS k i # is)})))"
    proof -
      have "{ia. output.Adv ia \<in> set out} = {ia. output.Adv ia \<in> set o_r}" unfolding outM(1) using allvals by auto
      thus ?thesis using adv_i unfolding advset by simp
    qed
  qed
qed

subsection \<open>D. Trace-level packaging: the GC'd Since invariant\<close>

\<comment> \<open>Relativised (GC) high-level Since invariant: mirror of wf_since's tail conjuncts
   (Since.thy:52-76 — the inline seqmax/pseqmax conjunct at oooverdicts \<pi> \<alpha> and the three
   obs\<leftrightarrow>trace mirroring conjuncts) over wf_sincei' at the GC frontier min wm - 1, obs_ref PINNED
   to obs; packaging pattern of wf_negsince_gc (NegativeSince.thy:6375-6405).  Survives the
   operator's Adv-branch clean_up_temporal at min - 1 (cf. the FINDING that full wf_sincei
   cannot — the two Since.thy sorries this route replaces).\<close>
definition "wf_since_gc \<pi> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs \<longleftrightarrow>
  wf_sincei' (min (wm \<pi> \<alpha>) (wm \<pi> \<beta>) - 1) (wm \<pi> \<alpha>) (wm \<pi> \<beta>) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>)
        \<alpha> \<beta> f proj I obs obs attrs back_index sats_seqs \<and>
  (\<forall>\<alpha>_key inner pseq \<beta>_key sats. sats_seqs \<alpha>_key = Some (inner, pseq) \<longrightarrow> inner \<beta>_key = Some sats \<longrightarrow>
      (\<forall>s\<in>set (active sats). (proj \<beta>_key, seq s + 1) \<notin> oooverdicts \<pi> \<alpha>)
    \<and> (\<forall>s\<in>set (parked sats). beta_tp s \<le> sequence s \<and> (proj \<beta>_key, sequence s + 1) \<notin> oooverdicts \<pi> \<alpha>)) \<and>
  (\<forall>k t. ooo\<tau> \<pi> k = Some t \<longrightarrow> find (inside_tp k) obs = Some (Literal k t)) \<and>
  (\<forall>k t. find (inside_tp k) obs = Some (Literal k t) \<longrightarrow> ooo\<tau> \<pi> k = Some t) \<and>
  (\<forall>k. approximate_ts k obs = oooTsInterval \<pi> k)"

\<comment> \<open>GC-wiring helpers (mirror wf_negi_gc_init / wf_negsince_gc_imp_* / wf_negsince_gc_repack,
   NegativeSince.thy:6387-6405): project onto since_op_steps' premises and repack its result.\<close>
lemma wf_sincei'_gc_init: "wf_since_gc \<pi> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs \<Longrightarrow>
  wf_sincei' (min (wm \<pi> \<alpha>) (wm \<pi> \<beta>) - 1) (wm \<pi> \<alpha>) (wm \<pi> \<beta>) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>) \<alpha> \<beta> f proj I obs obs attrs back_index sats_seqs"
  unfolding wf_since_gc_def by blast

lemma wf_since_gc_imp_sats_maximal: "wf_since_gc \<pi> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs \<Longrightarrow>
  sats_maximal proj (oooverdicts \<pi> \<alpha>) sats_seqs"
  unfolding wf_since_gc_def sats_maximal_def active_seq_maximal_def parked_seq_maximal_def by blast

lemma wf_since_gc_imp_obs_reflects: "wf_since_gc \<pi> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs \<Longrightarrow> obs_reflects_trace \<pi> obs"
  unfolding wf_since_gc_def obs_reflects_trace_def by blast

lemma wf_since_gc_repack:
  \<comment> \<open>post-run repackaging (mirror wf_since_repack, Since.thy:16729, at the weakened invariant, and
     wf_negsince_gc_repack, NegativeSince.thy:6398): consumes the capstone's post-state at the
     \<pi>'-instantiated slots (after the Max/\<union> rewrites, cf. Correct.thy:2294-2311) plus the
     obs-reflection transported to (\<pi>', obs') via obs_reflects_Val/_Adv/_TS (Correct.thy:2316-2329).\<close>
  assumes wfi: "wf_sincei' (min (wm \<pi> \<alpha>) (wm \<pi> \<beta>) - 1) (wm \<pi> \<alpha>) (wm \<pi> \<beta>) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>) \<alpha> \<beta> f proj I obs obs attrs back_index sats_seqs"
      and sm: "sats_maximal proj (oooverdicts \<pi> \<alpha>) sats_seqs"
      and refl: "obs_reflects_trace \<pi> obs"
  shows "wf_since_gc \<pi> \<alpha> \<beta> f proj I obs attrs back_index sats_seqs"
  using wfi sm refl
  unfolding wf_since_gc_def sats_maximal_def active_seq_maximal_def parked_seq_maximal_def obs_reflects_trace_def
  by fast

lemma wf_since_gc_init_state:
  assumes sub: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>"
  shows "wf_since_gc oooempty \<alpha> \<beta> (\<lambda>_. 0) (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I [InfInterval 0 0]
           (\<lambda>k. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>) [] Map.empty"
proof -
  have lenle: "length (fv_tra \<alpha>) \<le> length (fv_tra \<beta>)" using sub by (simp add: card_mono)
  have wfobs0: "wf_obs_seq [InfInterval 0 0]" by simp
  have len0: "ooolength oooempty = 0" by transfer simp
  have low0: "ooolower oooempty k = 0" for k
  proof -
    have "ooo\<tau> oooempty ` {x. x \<le> k} = {None}" by (auto simp: image_iff)
    hence e: "Option.these (ooo\<tau> oooempty ` {x. x \<le> k}) = {}" by (auto simp: Option.these_def)
    show ?thesis unfolding ooolower_def e by simp
  qed
  have up0: "oooupper oooempty k = \<infinity>" for k
    by (auto simp: oooupper_def len0 Option.these_def)
  have tsint: "approximate_ts k [InfInterval 0 0] = oooTsInterval oooempty k" for k
    by (simp add: approximate_ts_def oooTsInterval_def low0 up0)
  show ?thesis
    unfolding wf_since_gc_def wf_sincei'_def
    using sub lenle
    by (auto simp: wfobs0 tsint back_index_all_\<alpha>_def back_index_all_\<beta>_def)
qed

end
