theory UntilRefined
  imports SinceRefined
begin

section \<open>W-T3, the Until operator on the observation sequence\<close>

text \<open>The future dual of Since: a verdict at \<open>i\<close> needs a witness \<open>j \<ge> i\<close> whose interval window
  is certain, whose \<beta>-verdict holds, and whose \<alpha>-chain covers \<open>{i..<j}\<close>.  The window test at
  \<open>(i, j)\<close> is @{const tp_qualifies} with the earlier point first, so the entire Since certainty
  toolkit applies unchanged.  Settledness is conservative and horizon-driven: a pair \<open>(v, i)\<close>
  is settled once some fully-known, fully-settled horizon \<open>h \<ge> i\<close> lies certainly beyond the
  window's right bound, so no witness at or past \<open>h\<close> can ever qualify.\<close>

subsection \<open>The semantic sets\<close>

lemma ooomon_rt_Until_qual:
  "ooomon_rt S \<pi> v i (Until \<alpha> I \<beta>) = (\<exists>j\<ge>i. since_qual I (r\<tau> \<pi>) i j \<and>
     ooomon_rt S \<pi> v j \<beta> \<and> (\<forall>k \<in> {i..<j}. ooomon_rt S \<pi> v k \<alpha>))"
proof -
  have W: "(\<forall>\<tau> \<tau>'. rlower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> rupper \<pi> i \<longrightarrow>
              rlower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> rupper \<pi> j \<longrightarrow> mem (\<tau>' - \<tau>) I)
         = since_qual I (r\<tau> \<pi>) i j" for j
    unfolding since_qual_def tlower_rt tupper_rt by blast
  have U: "ooomon_rt S \<pi> v i (Until \<alpha> I \<beta>) = (\<exists>j\<ge>i.
      (\<forall>\<tau> \<tau>'. rlower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> rupper \<pi> i \<longrightarrow>
              rlower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> rupper \<pi> j \<longrightarrow> mem (\<tau>' - \<tau>) I) \<and>
      ooomon_rt S \<pi> v j \<beta> \<and> (\<forall>k \<in> {i..<j}. ooomon_rt S \<pi> v k \<alpha>))"
    by simp
  show ?thesis unfolding U using W by blast
qed

definition until_settled ::
  "('a list \<Rightarrow> 'a list) \<Rightarrow> \<I> \<Rightarrow> (tp \<rightharpoonup> nat) \<Rightarrow> nat \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set
   \<Rightarrow> ('a list \<times> nat) set" where
  "until_settled proj I tm n dn\<alpha> dn\<beta> = {(v, i). length v = n \<and>
     (\<exists>h\<ge>i. (\<forall>j \<le> h. tm j \<noteq> None) \<and> (\<forall>j \<le> h. (v, j) \<in> dn\<beta> \<and> (proj v, j) \<in> dn\<alpha>) \<and>
        enat (the (tm i)) + right I < enat (the (tm h)))}"

definition until_emitted ::
  "('a list \<Rightarrow> 'a list) \<Rightarrow> \<I> \<Rightarrow> (tp \<rightharpoonup> nat) \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set
   \<Rightarrow> ('a list \<times> nat) set" where
  "until_emitted proj I tm v\<alpha> v\<beta> = {(v, i) | v i. \<exists>j\<ge>i. since_qual I tm i j \<and>
     (v, j) \<in> v\<beta> \<and> (\<forall>k \<in> {i..<j}. (proj v, k) \<in> v\<alpha>)}"

lemma until_settled_mono_dn:
  "dn\<alpha> \<subseteq> dn\<alpha>' \<Longrightarrow> dn\<beta> \<subseteq> dn\<beta>' \<Longrightarrow>
   until_settled proj I tm n dn\<alpha> dn\<beta> \<subseteq> until_settled proj I tm n dn\<alpha>' dn\<beta>'"
  unfolding until_settled_def by blast

lemma until_settled_mono_tm:
  assumes le: "tm \<subseteq>\<^sub>m tm'"
  shows "until_settled proj I tm n dn\<alpha> dn\<beta> \<subseteq> until_settled proj I tm' n dn\<alpha> dn\<beta>"
proof
  fix p assume "p \<in> until_settled proj I tm n dn\<alpha> dn\<beta>"
  then obtain v i h where p: "p = (v, i)" and lv: "length v = n" and hi: "i \<le> h"
    and kn: "\<forall>j \<le> h. tm j \<noteq> None" and mem: "\<forall>j \<le> h. (v, j) \<in> dn\<beta> \<and> (proj v, j) \<in> dn\<alpha>"
    and ex: "enat (the (tm i)) + right I < enat (the (tm h))"
    unfolding until_settled_def by blast
  have kn': "\<forall>j \<le> h. tm' j \<noteq> None" using kn le unfolding map_le_def by (metis domIff)
  have vi: "the (tm' i) = the (tm i)" using kn hi le unfolding map_le_def by (metis domIff)
  have vh: "the (tm' h) = the (tm h)"
    using kn le unfolding map_le_def by (metis domIff order_refl)
  show "p \<in> until_settled proj I tm' n dn\<alpha> dn\<beta>"
    unfolding until_settled_def p using lv hi kn' mem ex vi vh by auto
qed

lemma until_settled_arity: "(v, i) \<in> until_settled proj I tm n dn\<alpha> dn\<beta> \<Longrightarrow> length v = n"
  by (auto simp: until_settled_def)

lemma until_emitted_mono:
  "v\<alpha> \<subseteq> v\<alpha>' \<Longrightarrow> v\<beta> \<subseteq> v\<beta>' \<Longrightarrow> until_emitted proj I tm v\<alpha> v\<beta> \<subseteq> until_emitted proj I tm v\<alpha>' v\<beta>'"
  unfolding until_emitted_def by fastforce

lemma until_emitted_arity:
  "\<forall>(u, k) \<in> v\<beta>. length u = n \<Longrightarrow> (w, i) \<in> until_emitted proj I tm v\<alpha> v\<beta> \<Longrightarrow> length w = n"
  unfolding until_emitted_def by auto

subsection \<open>Operator-side twins over the observation sequence\<close>

definition until_settled_o ::
  "('a list \<Rightarrow> 'a list) \<Rightarrow> \<I> \<Rightarrow> obs_seq \<Rightarrow> nat \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set
   \<Rightarrow> ('a list \<times> nat) set" where
  "until_settled_o proj I obs n dn\<alpha> dn\<beta> = {(v, i). length v = n \<and>
     (\<exists>h\<ge>i. (\<forall>j \<le> h. obs_known obs j) \<and> (\<forall>j \<le> h. (v, j) \<in> dn\<beta> \<and> (proj v, j) \<in> dn\<alpha>) \<and>
        enat (fst (approximate_ts i obs)) + right I < enat (fst (approximate_ts h obs)))}"

definition until_emitted_o ::
  "('a list \<Rightarrow> 'a list) \<Rightarrow> \<I> \<Rightarrow> obs_seq \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set
   \<Rightarrow> ('a list \<times> nat) set" where
  "until_emitted_o proj I obs v\<alpha> v\<beta> = {(v, i) | v i. \<exists>j\<ge>i. tp_qualifies I obs i j \<and>
     (v, j) \<in> v\<beta> \<and> (\<forall>k \<in> {i..<j}. (proj v, k) \<in> v\<alpha>)}"

subsection \<open>Coupling bridges\<close>

lemma obs_known_val_rt:
  assumes refl: "robs_reflects \<pi> obs" and kn: "obs_known obs k"
  shows "fst (approximate_ts k obs) = the (r\<tau> \<pi> k)"
proof -
  from kn obtain t where f: "find (inside_tp k) obs = Some (Literal k t)"
    unfolding obs_known_def by blast
  have "r\<tau> \<pi> k = Some t" using refl f unfolding robs_reflects_def by blast
  moreover have "approximate_ts k obs = (t, enat t)"
    using f by (simp add: approximate_ts_def del: inside_tp.simps)
  ultimately show ?thesis by simp
qed

lemma until_settled_o_rt:
  assumes refl: "robs_reflects \<pi> obs"
  shows "until_settled_o proj I obs n dn\<alpha> dn\<beta> = until_settled proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta>"
proof (intro set_eqI iffI)
  fix p assume "p \<in> until_settled_o proj I obs n dn\<alpha> dn\<beta>"
  then obtain v i h where p: "p = (v, i)" and lv: "length v = n" and hi: "i \<le> h"
    and kn: "\<forall>j \<le> h. obs_known obs j" and mem: "\<forall>j \<le> h. (v, j) \<in> dn\<beta> \<and> (proj v, j) \<in> dn\<alpha>"
    and ex: "enat (fst (approximate_ts i obs)) + right I < enat (fst (approximate_ts h obs))"
    unfolding until_settled_o_def by blast
  have kn': "\<forall>j \<le> h. r\<tau> \<pi> j \<noteq> None" using kn obs_known_rt[OF refl] by blast
  have vi: "fst (approximate_ts i obs) = the (r\<tau> \<pi> i)"
    by (rule obs_known_val_rt[OF refl]) (use kn hi in blast)
  have vh: "fst (approximate_ts h obs) = the (r\<tau> \<pi> h)"
    by (rule obs_known_val_rt[OF refl]) (use kn in blast)
  show "p \<in> until_settled proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta>"
    unfolding until_settled_def p using lv hi kn' mem ex vi vh by auto
next
  fix p assume "p \<in> until_settled proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta>"
  then obtain v i h where p: "p = (v, i)" and lv: "length v = n" and hi: "i \<le> h"
    and kn: "\<forall>j \<le> h. r\<tau> \<pi> j \<noteq> None" and mem: "\<forall>j \<le> h. (v, j) \<in> dn\<beta> \<and> (proj v, j) \<in> dn\<alpha>"
    and ex: "enat (the (r\<tau> \<pi> i)) + right I < enat (the (r\<tau> \<pi> h))"
    unfolding until_settled_def by blast
  have kn': "\<forall>j \<le> h. obs_known obs j" using kn obs_known_rt[OF refl] by blast
  have vi: "fst (approximate_ts i obs) = the (r\<tau> \<pi> i)"
    by (rule obs_known_val_rt[OF refl]) (use kn' hi in blast)
  have vh: "fst (approximate_ts h obs) = the (r\<tau> \<pi> h)"
    by (rule obs_known_val_rt[OF refl]) (use kn' in blast)
  show "p \<in> until_settled_o proj I obs n dn\<alpha> dn\<beta>"
    unfolding until_settled_o_def p using lv hi kn' mem ex vi vh by auto
qed

lemma until_emitted_o_rt:
  assumes refl: "robs_reflects \<pi> obs"
  shows "until_emitted_o proj I obs v\<alpha> v\<beta> = until_emitted proj I (r\<tau> \<pi>) v\<alpha> v\<beta>"
  unfolding until_emitted_o_def until_emitted_def by (simp add: since_qual_rt[OF refl])

lemma until_settled_o_mono:
  "dn\<alpha> \<subseteq> dn\<alpha>' \<Longrightarrow> dn\<beta> \<subseteq> dn\<beta>' \<Longrightarrow>
   until_settled_o proj I obs n dn\<alpha> dn\<beta> \<subseteq> until_settled_o proj I obs n dn\<alpha>' dn\<beta>'"
  unfolding until_settled_o_def by blast

lemma until_emitted_o_mono:
  "v\<alpha> \<subseteq> v\<alpha>' \<Longrightarrow> v\<beta> \<subseteq> v\<beta>' \<Longrightarrow>
   until_emitted_o proj I obs v\<alpha> v\<beta> \<subseteq> until_emitted_o proj I obs v\<alpha>' v\<beta>'"
  unfolding until_emitted_o_def by fastforce

lemma until_emitted_o_obs_mono:
  assumes q: "\<And>i j. tp_qualifies I obs i j \<Longrightarrow> tp_qualifies I obs' i j"
  shows "until_emitted_o proj I obs v\<alpha> v\<beta> \<subseteq> until_emitted_o proj I obs' v\<alpha> v\<beta>"
  unfolding until_emitted_o_def using q by fastforce

subsection \<open>The horizon certainly excludes late witnesses\<close>

lemma approximate_ts_lo_le_hi:
  assumes wf: "wf_obs_seq obs"
  shows "enat (fst (approximate_ts k obs)) \<le> snd (approximate_ts k obs)"
proof -
  have f: "find (inside_tp k) obs = Some (obs_cover k obs)" by (rule wf_obs_seq_find[OF wf])
  have mem: "obs_cover k obs \<in> set obs" using f by (metis find_Some_iff nth_mem)
  have wfo: "wf_obs (obs_cover k obs)" using wf mem by (auto simp: wf_obs_seq_def list_all_iff)
  have "approximate_ts k obs = to_ts_range (obs_cover k obs)"
    using f by (simp add: approximate_ts_def del: inside_tp.simps)
  then show ?thesis using wfo by (cases "obs_cover k obs") auto
qed

lemma until_excl_qual_contr:
  assumes wf: "wf_obs_seq obs" and hj: "h \<le> j"
    and ex: "enat (fst (approximate_ts i obs)) + right I < enat (fst (approximate_ts h obs))"
    and q: "tp_qualifies I obs i j"
  shows False
proof -
  have q2: "snd (approximate_ts j obs) \<le> enat (fst (approximate_ts i obs)) + right I"
    using q unfolding tp_qualifies_def by blast
  have mono: "fst (approximate_ts h obs) \<le> fst (approximate_ts j obs)"
    using approximate_ts_mono_wf[OF wf hj] by blast
  have ne: "enat (fst (approximate_ts j obs)) \<le> snd (approximate_ts j obs)"
    by (rule approximate_ts_lo_le_hi[OF wf])
  have "enat (fst (approximate_ts h obs)) \<le> enat (fst (approximate_ts i obs)) + right I"
    using mono ne q2 by (metis enat_ord_simps(1) order_trans)
  then show False using ex by simp
qed

subsection \<open>Emission deltas per token\<close>

lemma until_emitted_o_beta_insert:
  "until_emitted_o proj I obs v\<alpha> (insert (v, j) v\<beta>)
   = until_emitted_o proj I obs v\<alpha> v\<beta>
     \<union> {(v, i) | i. i \<le> j \<and> tp_qualifies I obs i j \<and> (\<forall>k \<in> {i..<j}. (proj v, k) \<in> v\<alpha>)}"
  unfolding until_emitted_o_def by blast

lemma until_emitted_o_alpha_insert:
  "until_emitted_o proj I obs (insert (a, k) v\<alpha>) v\<beta>
   = until_emitted_o proj I obs v\<alpha> v\<beta>
     \<union> {(v, i) | v i j. i \<le> j \<and> tp_qualifies I obs i j \<and> (v, j) \<in> v\<beta> \<and> proj v = a \<and> i \<le> k \<and> k < j \<and>
          (\<forall>k' \<in> {i..<j}. (proj v, k') \<in> insert (a, k) v\<alpha>)}"
proof (intro equalityI subsetI)
  fix p assume "p \<in> until_emitted_o proj I obs (insert (a, k) v\<alpha>) v\<beta>"
  then obtain w i j where p: "p = (w, i)" and ij: "i \<le> j" and q: "tp_qualifies I obs i j"
    and wit: "(w, j) \<in> v\<beta>" and ch: "\<forall>k' \<in> {i..<j}. (proj w, k') \<in> insert (a, k) v\<alpha>"
    unfolding until_emitted_o_def by blast
  show "p \<in> until_emitted_o proj I obs v\<alpha> v\<beta>
     \<union> {(v, i) | v i j. i \<le> j \<and> tp_qualifies I obs i j \<and> (v, j) \<in> v\<beta> \<and> proj v = a \<and> i \<le> k \<and> k < j \<and>
          (\<forall>k' \<in> {i..<j}. (proj v, k') \<in> insert (a, k) v\<alpha>)}"
  proof (cases "\<forall>k' \<in> {i..<j}. (proj w, k') \<in> v\<alpha>")
    case True
    then show ?thesis unfolding until_emitted_o_def using p ij q wit by blast
  next
    case False
    then obtain k' where k'ch: "k' \<in> {i..<j}" and k'new: "(proj w, k') = (a, k)" using ch by blast
    have wv: "proj w = a" and kk: "k' = k" using k'new by auto
    have ik: "i \<le> k" and kj: "k < j" using k'ch kk by auto
    show ?thesis using p ij q wit ch wv ik kj by blast
  qed
next
  fix p assume "p \<in> until_emitted_o proj I obs v\<alpha> v\<beta>
     \<union> {(v, i) | v i j. i \<le> j \<and> tp_qualifies I obs i j \<and> (v, j) \<in> v\<beta> \<and> proj v = a \<and> i \<le> k \<and> k < j \<and>
          (\<forall>k' \<in> {i..<j}. (proj v, k') \<in> insert (a, k) v\<alpha>)}"
  then show "p \<in> until_emitted_o proj I obs (insert (a, k) v\<alpha>) v\<beta>"
    unfolding until_emitted_o_def by blast
qed

lemma chain_bound_fut:
  assumes ch: "\<forall>k \<in> {(i::nat)..<j}. (v, k) \<in> set l"
  shows "j \<le> i + length l"
proof (rule ccontr)
  assume "\<not> j \<le> i + length l"
  then have big: "i + length l < j" by simp
  have inj: "inj_on (\<lambda>k. (v, k)) {i..<j}" by (auto simp: inj_on_def)
  have sub: "(\<lambda>k. (v, k)) ` {i..<j} \<subseteq> set l" using ch by auto
  have "card {i..<j} \<le> card (set l)"
    using card_mono[OF finite_set sub] card_image[OF inj] by simp
  then have "j - i \<le> length l" using card_length[of l] by simp
  then show False using big by simp
qed

subsection \<open>The emitted-verdict lists\<close>

definition scan_beta_fut :: "\<I> \<Rightarrow> obs_seq \<Rightarrow> ('a list \<times> nat) list \<Rightarrow> 'a list \<Rightarrow> tp \<Rightarrow> tp list" where
  "scan_beta_fut I obs v\<alpha> a j = filter (\<lambda>i. tp_qualifies I obs i j \<and>
      (\<forall>k \<in> {i..<j}. (a, k) \<in> set v\<alpha>)) [j - length v\<alpha> ..< Suc j]"

lemma scan_beta_fut_set:
  "set (scan_beta_fut I obs v\<alpha> a j)
   = {i. i \<le> j \<and> tp_qualifies I obs i j \<and> (\<forall>k \<in> {i..<j}. (a, k) \<in> set v\<alpha>)}"
proof (intro set_eqI iffI)
  fix i assume "i \<in> set (scan_beta_fut I obs v\<alpha> a j)"
  then show "i \<in> {i. i \<le> j \<and> tp_qualifies I obs i j \<and> (\<forall>k \<in> {i..<j}. (a, k) \<in> set v\<alpha>)}"
    unfolding scan_beta_fut_def by (simp only: set_filter set_upt) auto
next
  fix i assume "i \<in> {i. i \<le> j \<and> tp_qualifies I obs i j \<and> (\<forall>k \<in> {i..<j}. (a, k) \<in> set v\<alpha>)}"
  then have ij: "i \<le> j" and q: "tp_qualifies I obs i j"
    and ch: "\<forall>k \<in> {i..<j}. (a, k) \<in> set v\<alpha>" by auto
  have "j \<le> i + length v\<alpha>" by (rule chain_bound_fut[OF ch])
  then have "j - length v\<alpha> \<le> i" by simp
  then show "i \<in> set (scan_beta_fut I obs v\<alpha> a j)"
    unfolding scan_beta_fut_def using ij q ch
    by (simp only: set_filter set_upt) (auto simp: less_Suc_eq_le)
qed

definition beta_out_fut ::
  "('a list \<Rightarrow> 'a list) \<Rightarrow> \<I> \<Rightarrow> obs_seq \<Rightarrow> ('a list \<times> nat) list \<Rightarrow> ('a list \<times> nat) list
   \<Rightarrow> 'a list \<Rightarrow> tp \<Rightarrow> 'a routput list" where
  "beta_out_fut proj I obs v\<alpha> v\<beta> v j = map (\<lambda>i. routput.Val i v)
     (filter (\<lambda>i. (v, i) \<notin> until_emitted_o proj I obs (set v\<alpha>) (set v\<beta>))
        (scan_beta_fut I obs v\<alpha> (proj v) j))"

lemma beta_out_fut_val_set:
  "{(w, i). routput.Val i w \<in> set (beta_out_fut proj I obs v\<alpha> v\<beta> v j)}
   = until_emitted_o proj I obs (set v\<alpha>) (insert (v, j) (set v\<beta>))
     - until_emitted_o proj I obs (set v\<alpha>) (set v\<beta>)"
proof -
  have lhs: "{(w, i). routput.Val i w \<in> set (beta_out_fut proj I obs v\<alpha> v\<beta> v j)}
     = {(v, i) | i. i \<in> set (scan_beta_fut I obs v\<alpha> (proj v) j) \<and>
          (v, i) \<notin> until_emitted_o proj I obs (set v\<alpha>) (set v\<beta>)}"
    unfolding beta_out_fut_def by auto
  show ?thesis unfolding lhs scan_beta_fut_set until_emitted_o_beta_insert by auto
qed

lemma beta_out_fut_claims: "claims_of (beta_out_fut proj I obs v\<alpha> v\<beta> v j) = {}"
  unfolding beta_out_fut_def by (subst claims_of_all_Val_list) auto

definition alpha_out_fut ::
  "('a list \<Rightarrow> 'a list) \<Rightarrow> \<I> \<Rightarrow> obs_seq \<Rightarrow> ('a list \<times> nat) list \<Rightarrow> ('a list \<times> nat) list
   \<Rightarrow> 'a list \<Rightarrow> tp \<Rightarrow> 'a routput list" where
  "alpha_out_fut proj I obs v\<alpha> v\<beta> a k = remdups (concat (map (\<lambda>(w, j). if proj w = a \<and> k < j
       then map (\<lambda>i. routput.Val i w)
          (filter (\<lambda>i. (w, i) \<notin> until_emitted_o proj I obs (set v\<alpha>) (set v\<beta>))
             (filter (\<lambda>i. i \<le> k) (scan_beta_fut I obs ((a, k) # v\<alpha>) a j)))
       else []) v\<beta>))"

lemma alpha_out_fut_val_set:
  "{(w, i). routput.Val i w \<in> set (alpha_out_fut proj I obs v\<alpha> v\<beta> a k)}
   = until_emitted_o proj I obs (insert (a, k) (set v\<alpha>)) (set v\<beta>)
     - until_emitted_o proj I obs (set v\<alpha>) (set v\<beta>)"
proof -
  have lhs: "{(w, i). routput.Val i w \<in> set (alpha_out_fut proj I obs v\<alpha> v\<beta> a k)}
     = {(w, i) | w i. (\<exists>j. (w, j) \<in> set v\<beta> \<and> proj w = a \<and> k < j \<and> i \<le> k \<and>
          i \<in> set (scan_beta_fut I obs ((a, k) # v\<alpha>) a j)) \<and>
          (w, i) \<notin> until_emitted_o proj I obs (set v\<alpha>) (set v\<beta>)}"
    unfolding alpha_out_fut_def by (auto split: if_splits)
  show ?thesis
    unfolding lhs until_emitted_o_alpha_insert scan_beta_fut_set by auto
qed

lemma alpha_out_fut_claims: "claims_of (alpha_out_fut proj I obs v\<alpha> v\<beta> a k) = {}"
  unfolding alpha_out_fut_def
  by (subst claims_of_all_Val_list) (auto split: if_splits)

definition ts_out_fut ::
  "('a list \<Rightarrow> 'a list) \<Rightarrow> \<I> \<Rightarrow> obs_seq \<Rightarrow> obs_seq \<Rightarrow> ('a list \<times> nat) list
   \<Rightarrow> ('a list \<times> nat) list \<Rightarrow> 'a routput list" where
  "ts_out_fut proj I obs obs' v\<alpha> v\<beta> = remdups (concat (map (\<lambda>(w, j).
       map (\<lambda>i. routput.Val i w)
         (filter (\<lambda>i. (w, i) \<notin> until_emitted_o proj I obs (set v\<alpha>) (set v\<beta>))
            (scan_beta_fut I obs' v\<alpha> (proj w) j))) v\<beta>))"

lemma ts_out_fut_val_set:
  "{(w, i). routput.Val i w \<in> set (ts_out_fut proj I obs obs' v\<alpha> v\<beta>)}
   = until_emitted_o proj I obs' (set v\<alpha>) (set v\<beta>)
     - until_emitted_o proj I obs (set v\<alpha>) (set v\<beta>)"
proof -
  have lhs: "{(w, i). routput.Val i w \<in> set (ts_out_fut proj I obs obs' v\<alpha> v\<beta>)}
     = {(w, i) | w i. (\<exists>j. (w, j) \<in> set v\<beta> \<and> i \<in> set (scan_beta_fut I obs' v\<alpha> (proj w) j)) \<and>
          (w, i) \<notin> until_emitted_o proj I obs (set v\<alpha>) (set v\<beta>)}"
    unfolding ts_out_fut_def by (auto simp: image_iff)
  show ?thesis
    unfolding lhs scan_beta_fut_set until_emitted_o_def by auto
qed

lemma ts_out_fut_claims: "claims_of (ts_out_fut proj I obs obs' v\<alpha> v\<beta>) = {}"
  by (intro claims_of_all_Val_list) (auto simp: ts_out_fut_def)

subsection \<open>The operator and its invariant\<close>

primcorec until_op_r ::
  "('a list \<Rightarrow> 'a list) \<Rightarrow> \<I> \<Rightarrow> nat \<Rightarrow> obs_seq \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set \<Rightarrow>
   ('a list \<times> nat) list \<Rightarrow> ('a list \<times> nat) list \<Rightarrow> 'a rbinary_operator" where
  "until_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta> = Op (\<lambda>y. case y of
     rinput.Val k j v \<Rightarrow>
       (if k = 1
        then (alpha_out_fut proj I obs v\<alpha> v\<beta> v j, until_op_r proj I n obs dn\<alpha> dn\<beta> ((v, j) # v\<alpha>) v\<beta>)
        else (beta_out_fut proj I obs v\<alpha> v\<beta> v j, until_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> ((v, j) # v\<beta>)))
   | rinput.Adv k A \<Rightarrow>
       (if k = 1
        then ([routput.Adv (until_settled_o proj I obs n (dn\<alpha> \<union> A) dn\<beta>
                            - until_settled_o proj I obs n dn\<alpha> dn\<beta>)],
              until_op_r proj I n obs (dn\<alpha> \<union> A) dn\<beta> v\<alpha> v\<beta>)
        else ([routput.Adv (until_settled_o proj I obs n dn\<alpha> (dn\<beta> \<union> A)
                            - until_settled_o proj I obs n dn\<alpha> dn\<beta>)],
              until_op_r proj I n obs dn\<alpha> (dn\<beta> \<union> A) v\<alpha> v\<beta>))
   | rinput.TS i t \<Rightarrow>
       (let obs' = insert_into_obsseq i t obs
        in (ts_out_fut proj I obs obs' v\<alpha> v\<beta>
              @ [routput.Adv (until_settled_o proj I obs' n dn\<alpha> dn\<beta>
                              - until_settled_o proj I obs n dn\<alpha> dn\<beta>)],
            until_op_r proj I n obs' dn\<alpha> dn\<beta> v\<alpha> v\<beta>)))"

definition wf_untili_r ::
  "\<I> \<Rightarrow> obs_seq \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> nat \<Rightarrow>
   ('a list \<times> nat) list \<Rightarrow> ('a list \<times> nat) list \<Rightarrow> bool" where
  "wf_untili_r I obs ooov\<alpha> ooov\<beta> n v\<alpha> v\<beta> \<longleftrightarrow>
     wf_obs_seq obs \<and> set v\<alpha> = ooov\<alpha> \<and> set v\<beta> = ooov\<beta> \<and>
     (\<forall>(v, k) \<in> ooov\<beta>. length v = n)"

subsection \<open>Single-token step lemmas\<close>

lemma until_op_r_step_Vala:
  assumes "step (until_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rinput.Val 1 j v) = (out, M)"
  shows "out = alpha_out_fut proj I obs v\<alpha> v\<beta> v j \<and>
    M = until_op_r proj I n obs dn\<alpha> dn\<beta> ((v, j) # v\<alpha>) v\<beta> \<and> claims_of out = {}"
proof -
  have "out = alpha_out_fut proj I obs v\<alpha> v\<beta> v j \<and>
        M = until_op_r proj I n obs dn\<alpha> dn\<beta> ((v, j) # v\<alpha>) v\<beta>"
    using assms unfolding until_op_r.simps rinput.case by auto
  then show ?thesis by (auto simp: alpha_out_fut_claims)
qed

lemma until_op_r_step_Valb:
  assumes "step (until_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rinput.Val 2 j v) = (out, M)"
  shows "out = beta_out_fut proj I obs v\<alpha> v\<beta> v j \<and>
    M = until_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> ((v, j) # v\<beta>) \<and> claims_of out = {}"
proof -
  have "out = beta_out_fut proj I obs v\<alpha> v\<beta> v j \<and>
        M = until_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> ((v, j) # v\<beta>)"
    using assms unfolding until_op_r.simps rinput.case by auto
  then show ?thesis by (auto simp: beta_out_fut_claims)
qed

lemma until_op_r_step_Adva:
  assumes "step (until_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rinput.Adv 1 A) = (out, M)"
  shows "M = until_op_r proj I n obs (dn\<alpha> \<union> A) dn\<beta> v\<alpha> v\<beta> \<and>
    out = [routput.Adv (until_settled_o proj I obs n (dn\<alpha> \<union> A) dn\<beta>
                        - until_settled_o proj I obs n dn\<alpha> dn\<beta>)] \<and>
    claims_of out = until_settled_o proj I obs n (dn\<alpha> \<union> A) dn\<beta> - until_settled_o proj I obs n dn\<alpha> dn\<beta>"
proof -
  have "out = [routput.Adv (until_settled_o proj I obs n (dn\<alpha> \<union> A) dn\<beta>
                            - until_settled_o proj I obs n dn\<alpha> dn\<beta>)] \<and>
        M = until_op_r proj I n obs (dn\<alpha> \<union> A) dn\<beta> v\<alpha> v\<beta>"
    using assms unfolding until_op_r.simps rinput.case by auto
  then show ?thesis by simp
qed

lemma until_op_r_step_Advb:
  assumes "step (until_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rinput.Adv 2 A) = (out, M)"
  shows "M = until_op_r proj I n obs dn\<alpha> (dn\<beta> \<union> A) v\<alpha> v\<beta> \<and>
    out = [routput.Adv (until_settled_o proj I obs n dn\<alpha> (dn\<beta> \<union> A)
                        - until_settled_o proj I obs n dn\<alpha> dn\<beta>)] \<and>
    claims_of out = until_settled_o proj I obs n dn\<alpha> (dn\<beta> \<union> A) - until_settled_o proj I obs n dn\<alpha> dn\<beta>"
proof -
  have "out = [routput.Adv (until_settled_o proj I obs n dn\<alpha> (dn\<beta> \<union> A)
                            - until_settled_o proj I obs n dn\<alpha> dn\<beta>)] \<and>
        M = until_op_r proj I n obs dn\<alpha> (dn\<beta> \<union> A) v\<alpha> v\<beta>"
    using assms unfolding until_op_r.simps rinput.case by auto
  then show ?thesis by simp
qed

lemma until_op_r_step_TS:
  assumes "step (until_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rinput.TS i t) = (out, M)"
  shows "M = until_op_r proj I n (insert_into_obsseq i t obs) dn\<alpha> dn\<beta> v\<alpha> v\<beta> \<and>
    out = ts_out_fut proj I obs (insert_into_obsseq i t obs) v\<alpha> v\<beta>
          @ [routput.Adv (until_settled_o proj I (insert_into_obsseq i t obs) n dn\<alpha> dn\<beta>
                          - until_settled_o proj I obs n dn\<alpha> dn\<beta>)] \<and>
    claims_of out = until_settled_o proj I (insert_into_obsseq i t obs) n dn\<alpha> dn\<beta>
                    - until_settled_o proj I obs n dn\<alpha> dn\<beta>"
proof -
  have peq: "out = ts_out_fut proj I obs (insert_into_obsseq i t obs) v\<alpha> v\<beta>
          @ [routput.Adv (until_settled_o proj I (insert_into_obsseq i t obs) n dn\<alpha> dn\<beta>
                          - until_settled_o proj I obs n dn\<alpha> dn\<beta>)] \<and>
        M = until_op_r proj I n (insert_into_obsseq i t obs) dn\<alpha> dn\<beta> v\<alpha> v\<beta>"
    using assms unfolding until_op_r.simps rinput.case Let_def by auto
  have "claims_of out = until_settled_o proj I (insert_into_obsseq i t obs) n dn\<alpha> dn\<beta>
                    - until_settled_o proj I obs n dn\<alpha> dn\<beta>"
    unfolding conjunct1[OF peq] claims_of_append ts_out_fut_claims by simp
  with peq show ?thesis by simp
qed

subsection \<open>Freshness of the emitted lists against the announced settled set\<close>

lemma beta_out_fut_fresh:
  assumes wf: "wf_obs_seq obs" and hv: "(v, j) \<notin> dn\<beta>" and lv: "length v = n"
  shows "\<forall>z \<in> set (beta_out_fut proj I obs v\<alpha> v\<beta> v j). \<exists>i' w. z = routput.Val i' w \<and>
      (w, i') \<notin> until_settled_o proj I obs n dn\<alpha> dn\<beta> \<and> length w = n"
proof
  fix z assume "z \<in> set (beta_out_fut proj I obs v\<alpha> v\<beta> v j)"
  then obtain i' where z: "z = routput.Val i' v"
    and sc: "i' \<in> set (scan_beta_fut I obs v\<alpha> (proj v) j)"
    unfolding beta_out_fut_def by auto
  have ij: "i' \<le> j" and q: "tp_qualifies I obs i' j"
    using sc unfolding scan_beta_fut_set by auto
  have "(v, i') \<notin> until_settled_o proj I obs n dn\<alpha> dn\<beta>"
  proof
    assume "(v, i') \<in> until_settled_o proj I obs n dn\<alpha> dn\<beta>"
    then obtain h where hi: "i' \<le> h" and kn: "\<forall>j' \<le> h. obs_known obs j'"
      and mem: "\<forall>j' \<le> h. (v, j') \<in> dn\<beta> \<and> (proj v, j') \<in> dn\<alpha>"
      and ex: "enat (fst (approximate_ts i' obs)) + right I < enat (fst (approximate_ts h obs))"
      unfolding until_settled_o_def by blast
    show False
    proof (cases "j \<le> h")
      case True
      then have "(v, j) \<in> dn\<beta>" using mem by blast
      then show False using hv by simp
    next
      case False
      then have hj: "h \<le> j" by simp
      show False by (rule until_excl_qual_contr[OF wf hj ex q])
    qed
  qed
  then show "\<exists>i'' w. z = routput.Val i'' w \<and>
      (w, i'') \<notin> until_settled_o proj I obs n dn\<alpha> dn\<beta> \<and> length w = n"
    using z lv by blast
qed

lemma alpha_out_fut_fresh:
  assumes wf: "wf_obs_seq obs" and hv: "(a, k) \<notin> dn\<alpha>" and ln: "\<forall>(w, k') \<in> set v\<beta>. length w = n"
  shows "\<forall>z \<in> set (alpha_out_fut proj I obs v\<alpha> v\<beta> a k). \<exists>i' w. z = routput.Val i' w \<and>
      (w, i') \<notin> until_settled_o proj I obs n dn\<alpha> dn\<beta> \<and> length w = n"
proof
  fix z assume "z \<in> set (alpha_out_fut proj I obs v\<alpha> v\<beta> a k)"
  then obtain w j i' where z: "z = routput.Val i' w" and w\<beta>: "(w, j) \<in> set v\<beta>"
    and wa: "proj w = a" and kj: "k < j" and ik: "i' \<le> k"
    and sc: "i' \<in> set (scan_beta_fut I obs ((a, k) # v\<alpha>) a j)"
    unfolding alpha_out_fut_def by (auto split: if_splits)
  have q: "tp_qualifies I obs i' j" using sc unfolding scan_beta_fut_set by auto
  have lw: "length w = n" using w\<beta> ln by auto
  have "(w, i') \<notin> until_settled_o proj I obs n dn\<alpha> dn\<beta>"
  proof
    assume "(w, i') \<in> until_settled_o proj I obs n dn\<alpha> dn\<beta>"
    then obtain h where hi: "i' \<le> h" and kn: "\<forall>j' \<le> h. obs_known obs j'"
      and mem: "\<forall>j' \<le> h. (w, j') \<in> dn\<beta> \<and> (proj w, j') \<in> dn\<alpha>"
      and ex: "enat (fst (approximate_ts i' obs)) + right I < enat (fst (approximate_ts h obs))"
      unfolding until_settled_o_def by blast
    show False
    proof (cases "k \<le> h")
      case True
      then have "(proj w, k) \<in> dn\<alpha>" using mem by blast
      then show False using hv wa by simp
    next
      case False
      then have hj: "h \<le> j" using kj by simp
      show False by (rule until_excl_qual_contr[OF wf hj ex q])
    qed
  qed
  then show "\<exists>i'' w'. z = routput.Val i'' w' \<and>
      (w', i'') \<notin> until_settled_o proj I obs n dn\<alpha> dn\<beta> \<and> length w' = n"
    using z lw by blast
qed

lemma wf_untili_r_TS:
  assumes wf: "wf_untili_r I obs ooov\<alpha> ooov\<beta> n v\<alpha> v\<beta>"
      and refl: "robs_reflects \<pi> obs"
      and ext: "extend_rt (rpin.TS i t) \<pi> = Some \<pi>'"
  shows "wf_untili_r I (insert_into_obsseq i t obs) ooov\<alpha> ooov\<beta> n v\<alpha> v\<beta>"
proof -
  have wfobs: "wf_obs_seq obs" using wf unfolding wf_untili_r_def by blast
  have nl: "\<And>u. obs ! (find_index_obs i compare_tp obs) \<noteq> Literal i u"
    and lo: "fst (to_ts_range (obs ! (find_index_obs i compare_tp obs))) \<le> t"
    and hi: "enat t \<le> snd (to_ts_range (obs ! (find_index_obs i compare_tp obs)))"
    using robs_reflects_TS_conditions[OF refl wfobs ext] by blast+
  have "wf_obs_seq (insert_into_obsseq i t obs)"
    by (rule wf_obs_seq_insert_into_obsseq[OF wfobs nl lo hi])
  then show ?thesis using wf unfolding wf_untili_r_def by simp
qed

lemma ts_out_fut_fresh:
  assumes refl: "robs_reflects \<pi> obs" and wfobs: "wf_obs_seq obs"
      and ext: "extend_rt (rpin.TS i0 t) \<pi> = Some \<pi>'"
      and ln: "\<forall>(v, k) \<in> set v\<beta>. length v = n"
  shows "\<forall>z \<in> set (ts_out_fut proj I obs (insert_into_obsseq i0 t obs) v\<alpha> v\<beta>).
      \<exists>i' w. z = routput.Val i' w \<and>
      (w, i') \<notin> until_settled_o proj I obs n dn\<alpha> dn\<beta> \<and> length w = n"
proof
  fix z assume "z \<in> set (ts_out_fut proj I obs (insert_into_obsseq i0 t obs) v\<alpha> v\<beta>)"
  then obtain w j i' where z: "z = routput.Val i' w" and wit: "(w, j) \<in> set v\<beta>"
    and sc: "i' \<in> set (scan_beta_fut I (insert_into_obsseq i0 t obs) v\<alpha> (proj w) j)"
    and ne: "(w, i') \<notin> until_emitted_o proj I obs (set v\<alpha>) (set v\<beta>)"
    unfolding ts_out_fut_def by auto
  have ij: "i' \<le> j" and q': "tp_qualifies I (insert_into_obsseq i0 t obs) i' j"
    and ch: "\<forall>k \<in> {i'..<j}. (proj w, k) \<in> set v\<alpha>"
    using sc unfolding scan_beta_fut_set by auto
  have lw: "length w = n" using wit ln by auto
  have nl: "\<And>u. obs ! (find_index_obs i0 compare_tp obs) \<noteq> Literal i0 u"
    and lo: "fst (to_ts_range (obs ! (find_index_obs i0 compare_tp obs))) \<le> t"
    and hi: "enat t \<le> snd (to_ts_range (obs ! (find_index_obs i0 compare_tp obs)))"
    using robs_reflects_TS_conditions[OF refl wfobs ext] by blast+
  have "(w, i') \<notin> until_settled_o proj I obs n dn\<alpha> dn\<beta>"
  proof
    assume "(w, i') \<in> until_settled_o proj I obs n dn\<alpha> dn\<beta>"
    then obtain h where hi': "i' \<le> h" and kn: "\<forall>j' \<le> h. obs_known obs j'"
      and mem: "\<forall>j' \<le> h. (w, j') \<in> dn\<beta> \<and> (proj w, j') \<in> dn\<alpha>"
      and ex: "enat (fst (approximate_ts i' obs)) + right I < enat (fst (approximate_ts h obs))"
      unfolding until_settled_o_def by blast
    show False
    proof (cases "j \<le> h")
      case True
      have ki': "obs_known obs i'" using kn hi' by blast
      have kj: "obs_known obs j" using kn True by blast
      have q: "tp_qualifies I obs i' j"
        using tp_qualifies_TS_det[OF refl wfobs ext ki' kj] q' by simp
      have "(w, i') \<in> until_emitted_o proj I obs (set v\<alpha>) (set v\<beta>)"
        unfolding until_emitted_o_def using ij q wit ch by blast
      then show False using ne by simp
    next
      case False
      then have hj: "h \<le> j" by simp
      have ki': "obs_known obs i'" using kn hi' by blast
      have kh: "obs_known obs h" using kn by blast
      have e1: "approximate_ts i' (insert_into_obsseq i0 t obs) = approximate_ts i' obs"
        by (rule approximate_ts_insert_exact[OF wfobs nl lo hi obs_known_exact[OF ki']])
      have e2: "approximate_ts h (insert_into_obsseq i0 t obs) = approximate_ts h obs"
        by (rule approximate_ts_insert_exact[OF wfobs nl lo hi obs_known_exact[OF kh]])
      have wf': "wf_obs_seq (insert_into_obsseq i0 t obs)"
        by (rule wf_obs_seq_insert_into_obsseq[OF wfobs nl lo hi])
      have ex': "enat (fst (approximate_ts i' (insert_into_obsseq i0 t obs))) + right I
               < enat (fst (approximate_ts h (insert_into_obsseq i0 t obs)))"
        unfolding e1 e2 by (rule ex)
      show False by (rule until_excl_qual_contr[OF wf' hj ex' q'])
    qed
  qed
  then show "\<exists>i'' w'. z = routput.Val i'' w' \<and>
      (w', i'') \<notin> until_settled_o proj I obs n dn\<alpha> dn\<beta> \<and> length w' = n"
    using z lw by blast
qed

subsection \<open>Batch capstones over one channel\<close>

lemma until_op_r_steps_beta:
  "wf_untili_r I obs ooov\<alpha> ooov\<beta> n v\<alpha> v\<beta> \<Longrightarrow> rvalid_outputs dn\<beta> n o\<beta> \<Longrightarrow>
   steps (until_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (map (roi (2::2)) o\<beta>) = (out, M) \<Longrightarrow>
   (\<exists>v\<beta>'. M = until_op_r proj I n obs dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>) v\<alpha> v\<beta>' \<and>
      wf_untili_r I obs ooov\<alpha> (ooov\<beta> \<union> {(v, i). routput.Val i v \<in> set o\<beta>}) n v\<alpha> v\<beta>') \<and>
   rvalid_outputs (until_settled_o proj I obs n dn\<alpha> dn\<beta>) n out \<and>
   {(v, i). routput.Val i v \<in> set out}
     = until_emitted_o proj I obs ooov\<alpha> (ooov\<beta> \<union> {(v, i). routput.Val i v \<in> set o\<beta>})
       - until_emitted_o proj I obs ooov\<alpha> ooov\<beta> \<and>
   claims_of out = until_settled_o proj I obs n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>)
                   - until_settled_o proj I obs n dn\<alpha> dn\<beta>"
proof (induct o\<beta> arbitrary: dn\<beta> ooov\<beta> v\<beta> out M)
  case Nil
  then have "out = []" "M = until_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>" by simp_all
  then show ?case using Nil.prems(1) by auto
next
  case (Cons z os)
  obtain o1 M1 where s1: "step (until_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (roi (2::2) z) = (o1, M1)"
    by (metis surj_pair)
  obtain o2 M2 where s2: "steps M1 (map (roi (2::2)) os) = (o2, M2)" by (metis surj_pair)
  have decomp: "steps (until_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (map (roi (2::2)) (z # os))
              = (o1 @ o2, M2)"
    by (simp only: list.map steps_Cons Let_def prod.case s1 s2)
  have OUT: "out = o1 @ o2" and MM: "M = M2" using Cons.prems(3) decomp by simp_all
  have inv: "set v\<alpha> = ooov\<alpha>" "set v\<beta> = ooov\<beta>"
    using Cons.prems(1) unfolding wf_untili_r_def by auto
  have wfobs: "wf_obs_seq obs" using Cons.prems(1) unfolding wf_untili_r_def by blast
  show ?case
  proof (cases z)
    case (Val i v)
    have hv: "(v, i) \<notin> dn\<beta>" and lv: "length v = n" and vo': "rvalid_outputs dn\<beta> n os"
      using Cons.prems(2) unfolding Val by auto
    have s1v: "step (until_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rinput.Val 2 i v) = (o1, M1)"
      using s1 unfolding Val roi.simps .
    from until_op_r_step_Valb[OF s1v] have
      o1eq: "o1 = beta_out_fut proj I obs v\<alpha> v\<beta> v i" and
      M1eq: "M1 = until_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> ((v, i) # v\<beta>)" and
      cl1: "claims_of o1 = {}" by auto
    have wf1: "wf_untili_r I obs ooov\<alpha> (insert (v, i) ooov\<beta>) n v\<alpha> ((v, i) # v\<beta>)"
      using Cons.prems(1) lv unfolding wf_untili_r_def by auto
    from Cons.hyps[OF wf1 vo' s2[unfolded M1eq]] obtain v\<beta>2 where
      IHstate: "M2 = until_op_r proj I n obs dn\<alpha> (dn\<beta> \<union> claims_of os) v\<alpha> v\<beta>2"
        "wf_untili_r I obs ooov\<alpha>
           (insert (v, i) ooov\<beta> \<union> {(w, k). routput.Val k w \<in> set os}) n v\<alpha> v\<beta>2" and
      IHvo: "rvalid_outputs (until_settled_o proj I obs n dn\<alpha> dn\<beta>) n o2" and
      IHvd: "{(w, k). routput.Val k w \<in> set o2}
           = until_emitted_o proj I obs ooov\<alpha>
               (insert (v, i) ooov\<beta> \<union> {(w, k). routput.Val k w \<in> set os})
             - until_emitted_o proj I obs ooov\<alpha> (insert (v, i) ooov\<beta>)" and
      IHcl: "claims_of o2 = until_settled_o proj I obs n dn\<alpha> (dn\<beta> \<union> claims_of os)
             - until_settled_o proj I obs n dn\<alpha> dn\<beta>" by blast
    show ?thesis
    proof (intro conjI)
      have setq: "insert (v, i) ooov\<beta> \<union> {(w, k). routput.Val k w \<in> set os}
                = ooov\<beta> \<union> {(w, k). routput.Val k w \<in> set (z # os)}" unfolding Val by auto
      show "\<exists>v\<beta>'. M = until_op_r proj I n obs dn\<alpha> (dn\<beta> \<union> claims_of (z # os)) v\<alpha> v\<beta>' \<and>
          wf_untili_r I obs ooov\<alpha> (ooov\<beta> \<union> {(w, k). routput.Val k w \<in> set (z # os)}) n v\<alpha> v\<beta>'"
        using IHstate MM setq unfolding Val by auto
      have vo_o1: "rvalid_outputs (until_settled_o proj I obs n dn\<alpha> dn\<beta>) n o1"
        unfolding o1eq
        by (rule rvalid_outputs_all_Val_gen[OF beta_out_fut_fresh[OF wfobs hv lv]])
      have rd: "rout_D (until_settled_o proj I obs n dn\<alpha> dn\<beta>) o1
              = until_settled_o proj I obs n dn\<alpha> dn\<beta>"
        unfolding rout_D_conv cl1 by simp
      show "rvalid_outputs (until_settled_o proj I obs n dn\<alpha> dn\<beta>) n out"
        unfolding OUT rvalid_outputs_append_iff rd using vo_o1 IHvo by simp
      have o1set: "{(w, k). routput.Val k w \<in> set o1}
                 = until_emitted_o proj I obs ooov\<alpha> (insert (v, i) ooov\<beta>)
                   - until_emitted_o proj I obs ooov\<alpha> ooov\<beta>"
        unfolding o1eq beta_out_fut_val_set inv ..
      have m01: "until_emitted_o proj I obs ooov\<alpha> ooov\<beta>
               \<subseteq> until_emitted_o proj I obs ooov\<alpha> (insert (v, i) ooov\<beta>)"
        by (intro until_emitted_o_mono) auto
      have m12: "until_emitted_o proj I obs ooov\<alpha> (insert (v, i) ooov\<beta>)
               \<subseteq> until_emitted_o proj I obs ooov\<alpha>
                   (insert (v, i) ooov\<beta> \<union> {(w, k). routput.Val k w \<in> set os})"
        by (intro until_emitted_o_mono) auto
      show "{(w, k). routput.Val k w \<in> set out}
          = until_emitted_o proj I obs ooov\<alpha> (ooov\<beta> \<union> {(w, k). routput.Val k w \<in> set (z # os)})
            - until_emitted_o proj I obs ooov\<alpha> ooov\<beta>"
        unfolding OUT val_set_append o1set IHvd setq[symmetric] using m01 m12 by blast
      show "claims_of out = until_settled_o proj I obs n dn\<alpha> (dn\<beta> \<union> claims_of (z # os))
            - until_settled_o proj I obs n dn\<alpha> dn\<beta>"
        unfolding OUT Val claims_of_append cl1 IHcl by simp
    qed
  next
    case (Adv A)
    have fr: "A \<inter> dn\<beta> = {}" and vo': "rvalid_outputs (dn\<beta> \<union> A) n os"
      using Cons.prems(2) unfolding Adv by auto
    have s1a: "step (until_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rinput.Adv 2 A) = (o1, M1)"
      using s1 unfolding Adv roi.simps .
    from until_op_r_step_Advb[OF s1a] have
      M1eq: "M1 = until_op_r proj I n obs dn\<alpha> (dn\<beta> \<union> A) v\<alpha> v\<beta>" and
      o1eq: "o1 = [routput.Adv (until_settled_o proj I obs n dn\<alpha> (dn\<beta> \<union> A)
                                - until_settled_o proj I obs n dn\<alpha> dn\<beta>)]" and
      cl1: "claims_of o1 = until_settled_o proj I obs n dn\<alpha> (dn\<beta> \<union> A)
                           - until_settled_o proj I obs n dn\<alpha> dn\<beta>" by auto
    from Cons.hyps[OF Cons.prems(1) vo' s2[unfolded M1eq]] obtain v\<beta>2 where
      IHstate: "M2 = until_op_r proj I n obs dn\<alpha> ((dn\<beta> \<union> A) \<union> claims_of os) v\<alpha> v\<beta>2"
        "wf_untili_r I obs ooov\<alpha> (ooov\<beta> \<union> {(w, k). routput.Val k w \<in> set os}) n v\<alpha> v\<beta>2" and
      IHvo: "rvalid_outputs (until_settled_o proj I obs n dn\<alpha> (dn\<beta> \<union> A)) n o2" and
      IHvd: "{(w, k). routput.Val k w \<in> set o2}
           = until_emitted_o proj I obs ooov\<alpha> (ooov\<beta> \<union> {(w, k). routput.Val k w \<in> set os})
             - until_emitted_o proj I obs ooov\<alpha> ooov\<beta>" and
      IHcl: "claims_of o2 = until_settled_o proj I obs n dn\<alpha> ((dn\<beta> \<union> A) \<union> claims_of os)
             - until_settled_o proj I obs n dn\<alpha> (dn\<beta> \<union> A)" by blast
    have sub1: "until_settled_o proj I obs n dn\<alpha> dn\<beta> \<subseteq> until_settled_o proj I obs n dn\<alpha> (dn\<beta> \<union> A)"
      by (intro until_settled_o_mono) auto
    have sub2: "until_settled_o proj I obs n dn\<alpha> (dn\<beta> \<union> A)
              \<subseteq> until_settled_o proj I obs n dn\<alpha> ((dn\<beta> \<union> A) \<union> claims_of os)"
      by (intro until_settled_o_mono) auto
    show ?thesis
    proof (intro conjI)
      show "\<exists>v\<beta>'. M = until_op_r proj I n obs dn\<alpha> (dn\<beta> \<union> claims_of (z # os)) v\<alpha> v\<beta>' \<and>
          wf_untili_r I obs ooov\<alpha> (ooov\<beta> \<union> {(w, k). routput.Val k w \<in> set (z # os)}) n v\<alpha> v\<beta>'"
        using IHstate MM unfolding Adv by (auto simp: claims_of_append Un_assoc)
      have rd: "rout_D (until_settled_o proj I obs n dn\<alpha> dn\<beta>) o1
              = until_settled_o proj I obs n dn\<alpha> (dn\<beta> \<union> A)"
        unfolding o1eq using sub1 by (auto simp: rout_D_conv)
      have vo_o1: "rvalid_outputs (until_settled_o proj I obs n dn\<alpha> dn\<beta>) n o1"
        unfolding o1eq by auto
      show "rvalid_outputs (until_settled_o proj I obs n dn\<alpha> dn\<beta>) n out"
        unfolding OUT rvalid_outputs_append_iff rd using vo_o1 IHvo by simp
      show "{(w, k). routput.Val k w \<in> set out}
          = until_emitted_o proj I obs ooov\<alpha> (ooov\<beta> \<union> {(w, k). routput.Val k w \<in> set (z # os)})
            - until_emitted_o proj I obs ooov\<alpha> ooov\<beta>"
        unfolding OUT Adv using IHvd o1eq by auto
      have "claims_of out = (until_settled_o proj I obs n dn\<alpha> (dn\<beta> \<union> A)
              - until_settled_o proj I obs n dn\<alpha> dn\<beta>)
              \<union> (until_settled_o proj I obs n dn\<alpha> ((dn\<beta> \<union> A) \<union> claims_of os)
                 - until_settled_o proj I obs n dn\<alpha> (dn\<beta> \<union> A))"
        unfolding OUT claims_of_append cl1 IHcl by simp
      also have "\<dots> = until_settled_o proj I obs n dn\<alpha> ((dn\<beta> \<union> A) \<union> claims_of os)
                     - until_settled_o proj I obs n dn\<alpha> dn\<beta>"
        using sub1 sub2 by blast
      finally show "claims_of out = until_settled_o proj I obs n dn\<alpha> (dn\<beta> \<union> claims_of (z # os))
            - until_settled_o proj I obs n dn\<alpha> dn\<beta>"
        unfolding Adv by (simp add: claims_of_append Un_assoc)
    qed
  qed
qed

lemma until_op_r_steps_alpha:
  "wf_untili_r I obs ooov\<alpha> ooov\<beta> n v\<alpha> v\<beta> \<Longrightarrow> rvalid_outputs dn\<alpha> m o\<alpha> \<Longrightarrow>
   steps (until_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (map (roi (1::2)) o\<alpha>) = (out, M) \<Longrightarrow>
   (\<exists>v\<alpha>'. M = until_op_r proj I n obs (dn\<alpha> \<union> claims_of o\<alpha>) dn\<beta> v\<alpha>' v\<beta> \<and>
      wf_untili_r I obs (ooov\<alpha> \<union> {(v, i). routput.Val i v \<in> set o\<alpha>}) ooov\<beta> n v\<alpha>' v\<beta>) \<and>
   rvalid_outputs (until_settled_o proj I obs n dn\<alpha> dn\<beta>) n out \<and>
   {(v, i). routput.Val i v \<in> set out}
     = until_emitted_o proj I obs (ooov\<alpha> \<union> {(v, i). routput.Val i v \<in> set o\<alpha>}) ooov\<beta>
       - until_emitted_o proj I obs ooov\<alpha> ooov\<beta> \<and>
   claims_of out = until_settled_o proj I obs n (dn\<alpha> \<union> claims_of o\<alpha>) dn\<beta>
                   - until_settled_o proj I obs n dn\<alpha> dn\<beta>"
proof (induct o\<alpha> arbitrary: dn\<alpha> ooov\<alpha> v\<alpha> out M)
  case Nil
  then have "out = []" "M = until_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>" by simp_all
  then show ?case using Nil.prems(1) by auto
next
  case (Cons z os)
  obtain o1 M1 where s1: "step (until_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (roi (1::2) z) = (o1, M1)"
    by (metis surj_pair)
  obtain o2 M2 where s2: "steps M1 (map (roi (1::2)) os) = (o2, M2)" by (metis surj_pair)
  have decomp: "steps (until_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (map (roi (1::2)) (z # os))
              = (o1 @ o2, M2)"
    by (simp only: list.map steps_Cons Let_def prod.case s1 s2)
  have OUT: "out = o1 @ o2" and MM: "M = M2" using Cons.prems(3) decomp by simp_all
  have inv: "set v\<alpha> = ooov\<alpha>" "set v\<beta> = ooov\<beta>"
    using Cons.prems(1) unfolding wf_untili_r_def by auto
  have wfobs: "wf_obs_seq obs" using Cons.prems(1) unfolding wf_untili_r_def by blast
  have ln: "\<forall>(w, k) \<in> set v\<beta>. length w = n"
    using Cons.prems(1) unfolding wf_untili_r_def by auto
  show ?case
  proof (cases z)
    case (Val i v)
    have hv: "(v, i) \<notin> dn\<alpha>" and vo': "rvalid_outputs dn\<alpha> m os"
      using Cons.prems(2) unfolding Val by auto
    have s1v: "step (until_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rinput.Val 1 i v) = (o1, M1)"
      using s1 unfolding Val roi.simps .
    from until_op_r_step_Vala[OF s1v] have
      o1eq: "o1 = alpha_out_fut proj I obs v\<alpha> v\<beta> v i" and
      M1eq: "M1 = until_op_r proj I n obs dn\<alpha> dn\<beta> ((v, i) # v\<alpha>) v\<beta>" and
      cl1: "claims_of o1 = {}" by auto
    have wf1: "wf_untili_r I obs (insert (v, i) ooov\<alpha>) ooov\<beta> n ((v, i) # v\<alpha>) v\<beta>"
      using Cons.prems(1) unfolding wf_untili_r_def by auto
    from Cons.hyps[OF wf1 vo' s2[unfolded M1eq]] obtain v\<alpha>2 where
      IHstate: "M2 = until_op_r proj I n obs (dn\<alpha> \<union> claims_of os) dn\<beta> v\<alpha>2 v\<beta>"
        "wf_untili_r I obs
           (insert (v, i) ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set os}) ooov\<beta> n v\<alpha>2 v\<beta>" and
      IHvo: "rvalid_outputs (until_settled_o proj I obs n dn\<alpha> dn\<beta>) n o2" and
      IHvd: "{(w, k). routput.Val k w \<in> set o2}
           = until_emitted_o proj I obs
               (insert (v, i) ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set os}) ooov\<beta>
             - until_emitted_o proj I obs (insert (v, i) ooov\<alpha>) ooov\<beta>" and
      IHcl: "claims_of o2 = until_settled_o proj I obs n (dn\<alpha> \<union> claims_of os) dn\<beta>
             - until_settled_o proj I obs n dn\<alpha> dn\<beta>" by blast
    show ?thesis
    proof (intro conjI)
      have setq: "insert (v, i) ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set os}
                = ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set (z # os)}" unfolding Val by auto
      show "\<exists>v\<alpha>'. M = until_op_r proj I n obs (dn\<alpha> \<union> claims_of (z # os)) dn\<beta> v\<alpha>' v\<beta> \<and>
          wf_untili_r I obs (ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set (z # os)}) ooov\<beta> n v\<alpha>' v\<beta>"
        using IHstate MM setq unfolding Val by auto
      have vo_o1: "rvalid_outputs (until_settled_o proj I obs n dn\<alpha> dn\<beta>) n o1"
        unfolding o1eq
        by (rule rvalid_outputs_all_Val_gen[OF alpha_out_fut_fresh[OF wfobs hv ln]])
      have rd: "rout_D (until_settled_o proj I obs n dn\<alpha> dn\<beta>) o1
              = until_settled_o proj I obs n dn\<alpha> dn\<beta>"
        unfolding rout_D_conv cl1 by simp
      show "rvalid_outputs (until_settled_o proj I obs n dn\<alpha> dn\<beta>) n out"
        unfolding OUT rvalid_outputs_append_iff rd using vo_o1 IHvo by simp
      have o1set: "{(w, k). routput.Val k w \<in> set o1}
                 = until_emitted_o proj I obs (insert (v, i) ooov\<alpha>) ooov\<beta>
                   - until_emitted_o proj I obs ooov\<alpha> ooov\<beta>"
        unfolding o1eq alpha_out_fut_val_set inv ..
      have m01: "until_emitted_o proj I obs ooov\<alpha> ooov\<beta>
               \<subseteq> until_emitted_o proj I obs (insert (v, i) ooov\<alpha>) ooov\<beta>"
        by (intro until_emitted_o_mono) auto
      have m12: "until_emitted_o proj I obs (insert (v, i) ooov\<alpha>) ooov\<beta>
               \<subseteq> until_emitted_o proj I obs
                   (insert (v, i) ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set os}) ooov\<beta>"
        by (intro until_emitted_o_mono) auto
      show "{(w, k). routput.Val k w \<in> set out}
          = until_emitted_o proj I obs (ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set (z # os)}) ooov\<beta>
            - until_emitted_o proj I obs ooov\<alpha> ooov\<beta>"
        unfolding OUT val_set_append o1set IHvd setq[symmetric] using m01 m12 by blast
      show "claims_of out = until_settled_o proj I obs n (dn\<alpha> \<union> claims_of (z # os)) dn\<beta>
            - until_settled_o proj I obs n dn\<alpha> dn\<beta>"
        unfolding OUT Val claims_of_append cl1 IHcl by simp
    qed
  next
    case (Adv A)
    have fr: "A \<inter> dn\<alpha> = {}" and vo': "rvalid_outputs (dn\<alpha> \<union> A) m os"
      using Cons.prems(2) unfolding Adv by auto
    have s1a: "step (until_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rinput.Adv 1 A) = (o1, M1)"
      using s1 unfolding Adv roi.simps .
    from until_op_r_step_Adva[OF s1a] have
      M1eq: "M1 = until_op_r proj I n obs (dn\<alpha> \<union> A) dn\<beta> v\<alpha> v\<beta>" and
      o1eq: "o1 = [routput.Adv (until_settled_o proj I obs n (dn\<alpha> \<union> A) dn\<beta>
                                - until_settled_o proj I obs n dn\<alpha> dn\<beta>)]" and
      cl1: "claims_of o1 = until_settled_o proj I obs n (dn\<alpha> \<union> A) dn\<beta>
                           - until_settled_o proj I obs n dn\<alpha> dn\<beta>" by auto
    from Cons.hyps[OF Cons.prems(1) vo' s2[unfolded M1eq]] obtain v\<alpha>2 where
      IHstate: "M2 = until_op_r proj I n obs ((dn\<alpha> \<union> A) \<union> claims_of os) dn\<beta> v\<alpha>2 v\<beta>"
        "wf_untili_r I obs (ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set os}) ooov\<beta> n v\<alpha>2 v\<beta>" and
      IHvo: "rvalid_outputs (until_settled_o proj I obs n (dn\<alpha> \<union> A) dn\<beta>) n o2" and
      IHvd: "{(w, k). routput.Val k w \<in> set o2}
           = until_emitted_o proj I obs (ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set os}) ooov\<beta>
             - until_emitted_o proj I obs ooov\<alpha> ooov\<beta>" and
      IHcl: "claims_of o2 = until_settled_o proj I obs n ((dn\<alpha> \<union> A) \<union> claims_of os) dn\<beta>
             - until_settled_o proj I obs n (dn\<alpha> \<union> A) dn\<beta>" by blast
    have sub1: "until_settled_o proj I obs n dn\<alpha> dn\<beta> \<subseteq> until_settled_o proj I obs n (dn\<alpha> \<union> A) dn\<beta>"
      by (intro until_settled_o_mono) auto
    have sub2: "until_settled_o proj I obs n (dn\<alpha> \<union> A) dn\<beta>
              \<subseteq> until_settled_o proj I obs n ((dn\<alpha> \<union> A) \<union> claims_of os) dn\<beta>"
      by (intro until_settled_o_mono) auto
    show ?thesis
    proof (intro conjI)
      show "\<exists>v\<alpha>'. M = until_op_r proj I n obs (dn\<alpha> \<union> claims_of (z # os)) dn\<beta> v\<alpha>' v\<beta> \<and>
          wf_untili_r I obs (ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set (z # os)}) ooov\<beta> n v\<alpha>' v\<beta>"
        using IHstate MM unfolding Adv by (auto simp: claims_of_append Un_assoc)
      have rd: "rout_D (until_settled_o proj I obs n dn\<alpha> dn\<beta>) o1
              = until_settled_o proj I obs n (dn\<alpha> \<union> A) dn\<beta>"
        unfolding o1eq using sub1 by (auto simp: rout_D_conv)
      have vo_o1: "rvalid_outputs (until_settled_o proj I obs n dn\<alpha> dn\<beta>) n o1"
        unfolding o1eq by auto
      show "rvalid_outputs (until_settled_o proj I obs n dn\<alpha> dn\<beta>) n out"
        unfolding OUT rvalid_outputs_append_iff rd using vo_o1 IHvo by simp
      show "{(w, k). routput.Val k w \<in> set out}
          = until_emitted_o proj I obs (ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set (z # os)}) ooov\<beta>
            - until_emitted_o proj I obs ooov\<alpha> ooov\<beta>"
        unfolding OUT Adv using IHvd o1eq by auto
      have "claims_of out = (until_settled_o proj I obs n (dn\<alpha> \<union> A) dn\<beta>
              - until_settled_o proj I obs n dn\<alpha> dn\<beta>)
              \<union> (until_settled_o proj I obs n ((dn\<alpha> \<union> A) \<union> claims_of os) dn\<beta>
                 - until_settled_o proj I obs n (dn\<alpha> \<union> A) dn\<beta>)"
        unfolding OUT claims_of_append cl1 IHcl by simp
      also have "\<dots> = until_settled_o proj I obs n ((dn\<alpha> \<union> A) \<union> claims_of os) dn\<beta>
                     - until_settled_o proj I obs n dn\<alpha> dn\<beta>"
        using sub1 sub2 by blast
      finally show "claims_of out = until_settled_o proj I obs n (dn\<alpha> \<union> claims_of (z # os)) dn\<beta>
            - until_settled_o proj I obs n dn\<alpha> dn\<beta>"
        unfolding Adv by (simp add: claims_of_append Un_assoc)
    qed
  qed
qed

subsection \<open>The full composite: prefix, \<beta>-batch, \<alpha>-batch\<close>

lemma until_op_r_steps_full:
  assumes wf: "wf_untili_r I obs ooov\<alpha> ooov\<beta> n v\<alpha> v\<beta>"
      and refl: "robs_reflects \<pi> obs"
      and ext: "extend_rt x \<pi> = Some \<pi>'"
      and vo\<beta>: "rvalid_outputs dn\<beta> n o\<beta>"
      and vo\<alpha>: "rvalid_outputs dn\<alpha> m o\<alpha>"
      and st: "steps (until_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                 (rii x @ map (roi (2::2)) o\<beta> @ map (roi (1::2)) o\<alpha>) = (out, M)"
      and obs2: "obs2 = (case x of rpin.TS i t \<Rightarrow> insert_into_obsseq i t obs | _ \<Rightarrow> obs)"
  shows "(\<exists>v\<alpha>' v\<beta>'. M = until_op_r proj I n obs2 (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>) v\<alpha>' v\<beta>' \<and>
      wf_untili_r I obs2 (ooov\<alpha> \<union> {(v, k). routput.Val k v \<in> set o\<alpha>})
        (ooov\<beta> \<union> {(v, k). routput.Val k v \<in> set o\<beta>}) n v\<alpha>' v\<beta>') \<and>
   robs_reflects \<pi>' obs2 \<and>
   rvalid_outputs (until_settled_o proj I obs n dn\<alpha> dn\<beta>) n out \<and>
   {(v, k). routput.Val k v \<in> set out}
     = until_emitted_o proj I obs2 (ooov\<alpha> \<union> {(v, k). routput.Val k v \<in> set o\<alpha>})
         (ooov\<beta> \<union> {(v, k). routput.Val k v \<in> set o\<beta>})
       - until_emitted_o proj I obs ooov\<alpha> ooov\<beta> \<and>
   claims_of out = until_settled_o proj I obs2 n (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>)
                 - until_settled_o proj I obs n dn\<alpha> dn\<beta>"
proof -
  let ?new\<beta> = "{(v, k). routput.Val k v \<in> set o\<beta>}"
  let ?new\<alpha> = "{(v, k). routput.Val k v \<in> set o\<alpha>}"
  have wfobs: "wf_obs_seq obs" using wf unfolding wf_untili_r_def by blast
  have MAIN: "?thesis"
    if riie: "rii x = ([] :: (2, 'a) rinput list)" and refl': "robs_reflects \<pi>' obs"
       and obs2eq: "obs2 = obs"
  proof -
    obtain o1 M1 where s1:
      "steps (until_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (map (roi (2::2)) o\<beta>) = (o1, M1)"
      by (metis surj_pair)
    obtain o2 M2 where s2: "steps M1 (map (roi (1::2)) o\<alpha>) = (o2, M2)" by (metis surj_pair)
    have OUT: "out = o1 @ o2" and MM: "M = M2"
      using st riie s1 s2 by (auto simp: steps_append split: prod.splits)
    from until_op_r_steps_beta[OF wf vo\<beta> s1] obtain v\<beta>2 where
      B1: "M1 = until_op_r proj I n obs dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>) v\<alpha> v\<beta>2"
        "wf_untili_r I obs ooov\<alpha> (ooov\<beta> \<union> ?new\<beta>) n v\<alpha> v\<beta>2" and
      B2: "rvalid_outputs (until_settled_o proj I obs n dn\<alpha> dn\<beta>) n o1" and
      B3: "{(v, k). routput.Val k v \<in> set o1}
         = until_emitted_o proj I obs ooov\<alpha> (ooov\<beta> \<union> ?new\<beta>)
           - until_emitted_o proj I obs ooov\<alpha> ooov\<beta>" and
      B4: "claims_of o1 = until_settled_o proj I obs n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>)
         - until_settled_o proj I obs n dn\<alpha> dn\<beta>" by blast
    from until_op_r_steps_alpha[OF B1(2) vo\<alpha> s2[unfolded B1(1)]] obtain v\<alpha>2 where
      A1: "M2 = until_op_r proj I n obs (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>) v\<alpha>2 v\<beta>2"
        "wf_untili_r I obs (ooov\<alpha> \<union> ?new\<alpha>) (ooov\<beta> \<union> ?new\<beta>) n v\<alpha>2 v\<beta>2" and
      A2: "rvalid_outputs (until_settled_o proj I obs n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>)) n o2" and
      A3: "{(v, k). routput.Val k v \<in> set o2}
         = until_emitted_o proj I obs (ooov\<alpha> \<union> ?new\<alpha>) (ooov\<beta> \<union> ?new\<beta>)
           - until_emitted_o proj I obs ooov\<alpha> (ooov\<beta> \<union> ?new\<beta>)" and
      A4: "claims_of o2 = until_settled_o proj I obs n (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>)
         - until_settled_o proj I obs n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>)" by blast
    have sub1: "until_settled_o proj I obs n dn\<alpha> dn\<beta>
              \<subseteq> until_settled_o proj I obs n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>)"
      by (intro until_settled_o_mono) auto
    have sub2: "until_settled_o proj I obs n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>)
              \<subseteq> until_settled_o proj I obs n (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>)"
      by (intro until_settled_o_mono) auto
    have e01: "until_emitted_o proj I obs ooov\<alpha> ooov\<beta>
             \<subseteq> until_emitted_o proj I obs ooov\<alpha> (ooov\<beta> \<union> ?new\<beta>)"
      by (intro until_emitted_o_mono) auto
    have e12: "until_emitted_o proj I obs ooov\<alpha> (ooov\<beta> \<union> ?new\<beta>)
             \<subseteq> until_emitted_o proj I obs (ooov\<alpha> \<union> ?new\<alpha>) (ooov\<beta> \<union> ?new\<beta>)"
      by (intro until_emitted_o_mono) auto
    show ?thesis
    proof (intro conjI)
      show "\<exists>v\<alpha>' v\<beta>'. M = until_op_r proj I n obs2 (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>) v\<alpha>' v\<beta>' \<and>
          wf_untili_r I obs2 (ooov\<alpha> \<union> ?new\<alpha>) (ooov\<beta> \<union> ?new\<beta>) n v\<alpha>' v\<beta>'"
        using A1 MM obs2eq by auto
      show "robs_reflects \<pi>' obs2" using refl' obs2eq by simp
      have rd: "rout_D (until_settled_o proj I obs n dn\<alpha> dn\<beta>) o1
              = until_settled_o proj I obs n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>)"
        unfolding rout_D_conv B4 using sub1 by auto
      show "rvalid_outputs (until_settled_o proj I obs n dn\<alpha> dn\<beta>) n out"
        unfolding OUT rvalid_outputs_append_iff rd using B2 A2 by simp
      show "{(v, k). routput.Val k v \<in> set out}
          = until_emitted_o proj I obs2 (ooov\<alpha> \<union> ?new\<alpha>) (ooov\<beta> \<union> ?new\<beta>)
            - until_emitted_o proj I obs ooov\<alpha> ooov\<beta>"
        unfolding OUT val_set_append B3 A3 obs2eq using e01 e12 by blast
      have "claims_of out = (until_settled_o proj I obs n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>)
              - until_settled_o proj I obs n dn\<alpha> dn\<beta>)
            \<union> (until_settled_o proj I obs n (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>)
              - until_settled_o proj I obs n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>))"
        unfolding OUT claims_of_append B4 A4 by simp
      also have "\<dots> = until_settled_o proj I obs n (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>)
              - until_settled_o proj I obs n dn\<alpha> dn\<beta>"
        using sub1 sub2 by blast
      finally show "claims_of out
          = until_settled_o proj I obs2 n (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>)
            - until_settled_o proj I obs n dn\<alpha> dn\<beta>" unfolding obs2eq .
    qed
  qed
  show ?thesis
  proof (cases x)
    case (Val p i v)
    have e: "extend_rt (rpin.Val p i v) \<pi> = Some \<pi>'" using ext Val by simp
    show ?thesis using MAIN[OF _ robs_reflects_Val[OF refl e]] Val obs2 by simp
  next
    case (Adv A)
    have e: "extend_rt (rpin.Adv A) \<pi> = Some \<pi>'" using ext Adv by simp
    show ?thesis using MAIN[OF _ robs_reflects_Adv[OF refl e]] Adv obs2 by simp
  next
    case (TS i t)
    let ?obs' = "insert_into_obsseq i t obs"
    have extTS: "extend_rt (rpin.TS i t) \<pi> = Some \<pi>'" using ext TS by simp
    have obs2': "obs2 = ?obs'" using obs2 TS by simp
    have refl': "robs_reflects \<pi>' ?obs'" by (rule robs_reflects_TS[OF refl wfobs extTS])
    obtain o0 M0 where s0: "step (until_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rinput.TS i t) = (o0, M0)"
      by (metis surj_pair)
    obtain o1 M1 where s1: "steps M0 (map (roi (2::2)) o\<beta>) = (o1, M1)" by (metis surj_pair)
    obtain o2 M2 where s2: "steps M1 (map (roi (1::2)) o\<alpha>) = (o2, M2)" by (metis surj_pair)
    have riiTS: "rii x = [rinput.TS i t]" unfolding TS by simp
    have s\<beta>\<alpha>: "steps M0 (map (roi (2::2)) o\<beta> @ map (roi (1::2)) o\<alpha>) = (o1 @ o2, M2)"
      by (simp add: steps_append s1 s2)
    have stfull: "steps (until_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
        (rii x @ map (roi (2::2)) o\<beta> @ map (roi (1::2)) o\<alpha>) = (o0 @ (o1 @ o2), M2)"
      unfolding riiTS
      by (simp only: append_Cons append_Nil steps_Cons Let_def prod.case s0 s\<beta>\<alpha>)
    have OUT: "out = o0 @ o1 @ o2" and MM: "M = M2"
      using st stfull by auto
    from until_op_r_step_TS[OF s0] have
      M0eq: "M0 = until_op_r proj I n ?obs' dn\<alpha> dn\<beta> v\<alpha> v\<beta>" and
      o0eq: "o0 = ts_out_fut proj I obs ?obs' v\<alpha> v\<beta>
             @ [routput.Adv (until_settled_o proj I ?obs' n dn\<alpha> dn\<beta>
                             - until_settled_o proj I obs n dn\<alpha> dn\<beta>)]" and
      cl0: "claims_of o0 = until_settled_o proj I ?obs' n dn\<alpha> dn\<beta>
                           - until_settled_o proj I obs n dn\<alpha> dn\<beta>" by auto
    have wf': "wf_untili_r I ?obs' ooov\<alpha> ooov\<beta> n v\<alpha> v\<beta>" by (rule wf_untili_r_TS[OF wf refl extTS])
    from until_op_r_steps_beta[OF wf' vo\<beta> s1[unfolded M0eq]] obtain v\<beta>2 where
      B1: "M1 = until_op_r proj I n ?obs' dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>) v\<alpha> v\<beta>2"
        "wf_untili_r I ?obs' ooov\<alpha> (ooov\<beta> \<union> ?new\<beta>) n v\<alpha> v\<beta>2" and
      B2: "rvalid_outputs (until_settled_o proj I ?obs' n dn\<alpha> dn\<beta>) n o1" and
      B3: "{(v, k). routput.Val k v \<in> set o1}
         = until_emitted_o proj I ?obs' ooov\<alpha> (ooov\<beta> \<union> ?new\<beta>)
           - until_emitted_o proj I ?obs' ooov\<alpha> ooov\<beta>" and
      B4: "claims_of o1 = until_settled_o proj I ?obs' n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>)
         - until_settled_o proj I ?obs' n dn\<alpha> dn\<beta>" by blast
    from until_op_r_steps_alpha[OF B1(2) vo\<alpha> s2[unfolded B1(1)]] obtain v\<alpha>2 where
      A1: "M2 = until_op_r proj I n ?obs' (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>) v\<alpha>2 v\<beta>2"
        "wf_untili_r I ?obs' (ooov\<alpha> \<union> ?new\<alpha>) (ooov\<beta> \<union> ?new\<beta>) n v\<alpha>2 v\<beta>2" and
      A2: "rvalid_outputs (until_settled_o proj I ?obs' n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>)) n o2" and
      A3: "{(v, k). routput.Val k v \<in> set o2}
         = until_emitted_o proj I ?obs' (ooov\<alpha> \<union> ?new\<alpha>) (ooov\<beta> \<union> ?new\<beta>)
           - until_emitted_o proj I ?obs' ooov\<alpha> (ooov\<beta> \<union> ?new\<beta>)" and
      A4: "claims_of o2 = until_settled_o proj I ?obs' n (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>)
         - until_settled_o proj I ?obs' n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>)" by blast
    have smono: "until_settled_o proj I obs n dn\<alpha> dn\<beta> \<subseteq> until_settled_o proj I ?obs' n dn\<alpha> dn\<beta>"
      unfolding until_settled_o_rt[OF refl] until_settled_o_rt[OF refl']
      by (rule until_settled_mono_tm[OF extend_rt_TS_r\<tau>_le[OF extTS]])
    have sub1: "until_settled_o proj I ?obs' n dn\<alpha> dn\<beta>
              \<subseteq> until_settled_o proj I ?obs' n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>)"
      by (intro until_settled_o_mono) auto
    have sub2: "until_settled_o proj I ?obs' n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>)
              \<subseteq> until_settled_o proj I ?obs' n (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>)"
      by (intro until_settled_o_mono) auto
    have qm: "\<And>j k. tp_qualifies I obs j k \<Longrightarrow> tp_qualifies I ?obs' j k"
      using tp_qualifies_TS_mono[OF refl wfobs extTS] by blast
    have e0: "until_emitted_o proj I obs ooov\<alpha> ooov\<beta> \<subseteq> until_emitted_o proj I ?obs' ooov\<alpha> ooov\<beta>"
      by (rule until_emitted_o_obs_mono[OF qm])
    have e01: "until_emitted_o proj I ?obs' ooov\<alpha> ooov\<beta>
             \<subseteq> until_emitted_o proj I ?obs' ooov\<alpha> (ooov\<beta> \<union> ?new\<beta>)"
      by (intro until_emitted_o_mono) auto
    have e12: "until_emitted_o proj I ?obs' ooov\<alpha> (ooov\<beta> \<union> ?new\<beta>)
             \<subseteq> until_emitted_o proj I ?obs' (ooov\<alpha> \<union> ?new\<alpha>) (ooov\<beta> \<union> ?new\<beta>)"
      by (intro until_emitted_o_mono) auto
    have inv: "set v\<alpha> = ooov\<alpha>" "set v\<beta> = ooov\<beta>" and ln: "\<forall>(v, k) \<in> set v\<beta>. length v = n"
      using wf unfolding wf_untili_r_def by auto
    show ?thesis
    proof (intro conjI)
      show "\<exists>v\<alpha>' v\<beta>'. M = until_op_r proj I n obs2 (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>) v\<alpha>' v\<beta>' \<and>
          wf_untili_r I obs2 (ooov\<alpha> \<union> ?new\<alpha>) (ooov\<beta> \<union> ?new\<beta>) n v\<alpha>' v\<beta>'"
        using A1 MM obs2' by auto
      show "robs_reflects \<pi>' obs2" using refl' obs2' by simp
      have vo_ts: "rvalid_outputs (until_settled_o proj I obs n dn\<alpha> dn\<beta>) n
                     (ts_out_fut proj I obs ?obs' v\<alpha> v\<beta>)"
        by (rule rvalid_outputs_all_Val_gen[OF ts_out_fut_fresh[OF refl wfobs extTS ln]])
      have rd_ts: "rout_D (until_settled_o proj I obs n dn\<alpha> dn\<beta>) (ts_out_fut proj I obs ?obs' v\<alpha> v\<beta>)
                 = until_settled_o proj I obs n dn\<alpha> dn\<beta>"
        unfolding rout_D_conv ts_out_fut_claims by simp
      have vo_o0: "rvalid_outputs (until_settled_o proj I obs n dn\<alpha> dn\<beta>) n o0"
        unfolding o0eq rvalid_outputs_append_iff rd_ts using vo_ts by auto
      have rd0: "rout_D (until_settled_o proj I obs n dn\<alpha> dn\<beta>) o0
               = until_settled_o proj I ?obs' n dn\<alpha> dn\<beta>"
        unfolding rout_D_conv cl0 using smono by auto
      have rd1: "rout_D (until_settled_o proj I ?obs' n dn\<alpha> dn\<beta>) o1
               = until_settled_o proj I ?obs' n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>)"
        unfolding rout_D_conv B4 using sub1 by auto
      show "rvalid_outputs (until_settled_o proj I obs n dn\<alpha> dn\<beta>) n out"
        unfolding OUT rvalid_outputs_append_iff rd0 rd1 using vo_o0 B2 A2 by simp
      have o0set: "{(v, k). routput.Val k v \<in> set o0}
                 = until_emitted_o proj I ?obs' ooov\<alpha> ooov\<beta>
                   - until_emitted_o proj I obs ooov\<alpha> ooov\<beta>"
        unfolding o0eq val_set_append using ts_out_fut_val_set[of proj I obs ?obs' v\<alpha> v\<beta>] inv
        by auto
      show "{(v, k). routput.Val k v \<in> set out}
          = until_emitted_o proj I obs2 (ooov\<alpha> \<union> ?new\<alpha>) (ooov\<beta> \<union> ?new\<beta>)
            - until_emitted_o proj I obs ooov\<alpha> ooov\<beta>"
        unfolding OUT val_set_append o0set B3 A3 obs2' using e0 e01 e12 by blast
      have "claims_of out = (until_settled_o proj I ?obs' n dn\<alpha> dn\<beta>
            - until_settled_o proj I obs n dn\<alpha> dn\<beta>)
            \<union> ((until_settled_o proj I ?obs' n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>)
                - until_settled_o proj I ?obs' n dn\<alpha> dn\<beta>)
            \<union> (until_settled_o proj I ?obs' n (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>)
               - until_settled_o proj I ?obs' n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>)))"
        unfolding OUT claims_of_append cl0 B4 A4 by simp
      also have "\<dots> = until_settled_o proj I ?obs' n (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>)
                     - until_settled_o proj I obs n dn\<alpha> dn\<beta>"
        using smono sub1 sub2 by blast
      finally show "claims_of out
          = until_settled_o proj I obs2 n (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>)
            - until_settled_o proj I obs n dn\<alpha> dn\<beta>" unfolding obs2' .
    qed
  qed
qed

end
