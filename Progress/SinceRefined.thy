theory SinceRefined
  imports TemporalRefined
begin

section \<open>W-T2, the Since operator on the observation sequence\<close>

text \<open>The declarative clause picks a witness \<open>j \<le> i\<close> whose interval window is decided, whose
  \<beta>-verdict holds, and whose \<alpha>-chain covers \<open>{j<..i}\<close>.  The window test is exactly
  @{const tp_qualifies} under the coupling, so the whole certainty toolkit applies.  A pair
  \<open>(v, i)\<close> is settled conservatively once every timestamp up to \<open>i\<close> is known (pinning every
  window box) and both children are settled at \<open>v\<close> on all of \<open>0..i\<close>.\<close>

subsection \<open>The semantic sets\<close>

definition since_qual :: "\<I> \<Rightarrow> (tp \<rightharpoonup> nat) \<Rightarrow> tp \<Rightarrow> tp \<Rightarrow> bool" where
  "since_qual I tm j i = (\<forall>\<tau> \<tau>'. tlower tm i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> tupper tm i \<longrightarrow>
      tlower tm j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> tupper tm j \<longrightarrow> mem (\<tau> - \<tau>') I)"

text \<open>The children have different attribute lists: only \<open>FV \<alpha> \<subseteq> FV \<beta>\<close> is required, so the
  \<alpha>-side conditions go through the projection \<open>proj\<close> (fixed to
  @{term "perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)"} at the wiring), exactly as in the frozen Since.\<close>

definition since_settled ::
  "('a list \<Rightarrow> 'a list) \<Rightarrow> \<I> \<Rightarrow> (tp \<rightharpoonup> nat) \<Rightarrow> nat \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set
   \<Rightarrow> ('a list \<times> nat) set" where
  "since_settled proj I tm n dn\<alpha> dn\<beta> = {(v, i). length v = n \<and> tm i \<noteq> None \<and>
     (\<forall>j \<le> i. \<not> tfail I tm i j \<longrightarrow>
        tm j \<noteq> None \<and> (v, j) \<in> dn\<beta> \<and> (\<forall>k \<in> {j<..i}. (proj v, k) \<in> dn\<alpha>))}"

definition since_emitted ::
  "('a list \<Rightarrow> 'a list) \<Rightarrow> \<I> \<Rightarrow> (tp \<rightharpoonup> nat) \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set
   \<Rightarrow> ('a list \<times> nat) set" where
  "since_emitted proj I tm v\<alpha> v\<beta> = {(v, i) | v i. \<exists>j \<le> i. since_qual I tm j i \<and>
     (v, j) \<in> v\<beta> \<and> (\<forall>k \<in> {j<..i}. (proj v, k) \<in> v\<alpha>)}"

lemma ooomon_rt_Since_qual:
  "ooomon_rt S \<pi> v i (Since \<alpha> I \<beta>) = (\<exists>j\<le>i. since_qual I (r\<tau> \<pi>) j i \<and>
     ooomon_rt S \<pi> v j \<beta> \<and> (\<forall>k \<in> {j<..i}. ooomon_rt S \<pi> v k \<alpha>))"
  by (simp add: since_qual_def tlower_rt tupper_rt)

lemma since_settled_mono_dn:
  "dn\<alpha> \<subseteq> dn\<alpha>' \<Longrightarrow> dn\<beta> \<subseteq> dn\<beta>' \<Longrightarrow> since_settled proj I tm n dn\<alpha> dn\<beta> \<subseteq> since_settled proj I tm n dn\<alpha>' dn\<beta>'"
  unfolding since_settled_def by fast

lemma since_settled_rextends:
  assumes e: "rextends \<pi>' \<pi>"
  shows "since_settled proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta> \<subseteq> since_settled proj I (r\<tau> \<pi>') n dn\<alpha> dn\<beta>"
proof
  fix p assume "p \<in> since_settled proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta>"
  then obtain v i where p: "p = (v, i)" and lv: "length v = n"
    and ti: "r\<tau> \<pi> i \<noteq> None"
    and W: "\<forall>j \<le> i. \<not> tfail I (r\<tau> \<pi>) i j \<longrightarrow>
              r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> dn\<beta> \<and> (\<forall>k \<in> {j<..i}. (proj v, k) \<in> dn\<alpha>)"
    unfolding since_settled_def by (cases p) auto
  have ti': "r\<tau> \<pi>' i \<noteq> None" using ti e by (auto dest: rextends_r\<tau>)
  have W': "\<forall>j \<le> i. \<not> tfail I (r\<tau> \<pi>') i j \<longrightarrow>
              r\<tau> \<pi>' j \<noteq> None \<and> (v, j) \<in> dn\<beta> \<and> (\<forall>k \<in> {j<..i}. (proj v, k) \<in> dn\<alpha>)"
  proof (intro allI impI)
    fix j assume ji: "j \<le> i" and nf': "\<not> tfail I (r\<tau> \<pi>') i j"
    have "\<not> all_gaps \<pi>' i j (\<lambda>d. \<not> mem d I)" using nf' by (simp add: tfail_rt)
    then have "\<not> all_gaps \<pi> i j (\<lambda>d. \<not> mem d I)" using all_gaps_rextends[OF e] by blast
    then have nf: "\<not> tfail I (r\<tau> \<pi>) i j" by (simp add: tfail_rt)
    from W ji nf have tj: "r\<tau> \<pi> j \<noteq> None" and b: "(v, j) \<in> dn\<beta>"
      and a: "\<forall>k \<in> {j<..i}. (proj v, k) \<in> dn\<alpha>" by auto
    have "r\<tau> \<pi>' j \<noteq> None" using tj e by (auto dest: rextends_r\<tau>)
    then show "r\<tau> \<pi>' j \<noteq> None \<and> (v, j) \<in> dn\<beta> \<and> (\<forall>k \<in> {j<..i}. (proj v, k) \<in> dn\<alpha>)"
      using b a by auto
  qed
  show "p \<in> since_settled proj I (r\<tau> \<pi>') n dn\<alpha> dn\<beta>"
    unfolding p since_settled_def using lv ti' W' by auto
qed

lemma since_settled_arity: "(v, i) \<in> since_settled proj I tm n dn\<alpha> dn\<beta> \<Longrightarrow> length v = n"
  by (auto simp: since_settled_def)

lemma since_emitted_mono:
  "v\<alpha> \<subseteq> v\<alpha>' \<Longrightarrow> v\<beta> \<subseteq> v\<beta>' \<Longrightarrow> since_emitted proj I tm v\<alpha> v\<beta> \<subseteq> since_emitted proj I tm v\<alpha>' v\<beta>'"
  unfolding since_emitted_def by fastforce

subsection \<open>Operator-side twins over the observation sequence\<close>

definition since_settled_o ::
  "('a list \<Rightarrow> 'a list) \<Rightarrow> \<I> \<Rightarrow> obs_seq \<Rightarrow> nat \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set
   \<Rightarrow> ('a list \<times> nat) set" where
  "since_settled_o proj I obs n dn\<alpha> dn\<beta> = {(v, i). length v = n \<and> obs_known obs i \<and>
     (\<forall>j \<le> i. \<not> ofail I obs i j \<longrightarrow>
        obs_known obs j \<and> (v, j) \<in> dn\<beta> \<and> (\<forall>k \<in> {j<..i}. (proj v, k) \<in> dn\<alpha>))}"

definition since_emitted_o ::
  "('a list \<Rightarrow> 'a list) \<Rightarrow> \<I> \<Rightarrow> obs_seq \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set
   \<Rightarrow> ('a list \<times> nat) set" where
  "since_emitted_o proj I obs v\<alpha> v\<beta> = {(v, i) | v i. \<exists>j \<le> i. tp_qualifies I obs j i \<and>
     (v, j) \<in> v\<beta> \<and> (\<forall>k \<in> {j<..i}. (proj v, k) \<in> v\<alpha>)}"

subsection \<open>Coupling bridges\<close>

lemma since_qual_rt:
  assumes refl: "robs_reflects \<pi> obs"
  shows "tp_qualifies I obs j i = since_qual I (r\<tau> \<pi>) j i"
  unfolding tp_qualifies_window_rt[OF refl] since_qual_def tlower_rt tupper_rt ..

lemma since_settled_o_rt:
  "robs_reflects \<pi> obs \<Longrightarrow> since_settled_o proj I obs n dn\<alpha> dn\<beta> = since_settled proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta>"
  unfolding since_settled_o_def since_settled_def
  by (simp add: obs_known_rt ofail_rt tfail_rt)

lemma since_emitted_o_rt:
  "robs_reflects \<pi> obs \<Longrightarrow> since_emitted_o proj I obs v\<alpha> v\<beta> = since_emitted proj I (r\<tau> \<pi>) v\<alpha> v\<beta>"
  unfolding since_emitted_o_def since_emitted_def by (simp add: since_qual_rt)

lemma since_emitted_o_mono:
  "v\<alpha> \<subseteq> v\<alpha>' \<Longrightarrow> v\<beta> \<subseteq> v\<beta>' \<Longrightarrow> since_emitted_o proj I obs v\<alpha> v\<beta> \<subseteq> since_emitted_o proj I obs v\<alpha>' v\<beta>'"
  unfolding since_emitted_o_def by fastforce

lemma since_emitted_o_obs_mono:
  assumes q: "\<And>j i. tp_qualifies I obs j i \<Longrightarrow> tp_qualifies I obs' j i"
  shows "since_emitted_o proj I obs v\<alpha> v\<beta> \<subseteq> since_emitted_o proj I obs' v\<alpha> v\<beta>"
  unfolding since_emitted_o_def using q by fastforce

subsection \<open>Emission deltas per token\<close>

lemma since_emitted_o_beta_insert:
  "since_emitted_o proj I obs v\<alpha> (insert (v, j) v\<beta>)
   = since_emitted_o proj I obs v\<alpha> v\<beta>
     \<union> {(v, i) | i. j \<le> i \<and> tp_qualifies I obs j i \<and> (\<forall>k \<in> {j<..i}. (proj v, k) \<in> v\<alpha>)}"
  unfolding since_emitted_o_def by blast

lemma since_emitted_o_alpha_insert:
  "since_emitted_o proj I obs (insert (a, k) v\<alpha>) v\<beta>
   = since_emitted_o proj I obs v\<alpha> v\<beta>
     \<union> {(v, i) | v i j. j \<le> i \<and> tp_qualifies I obs j i \<and> (v, j) \<in> v\<beta> \<and> proj v = a \<and> j < k \<and> k \<le> i \<and>
          (\<forall>k' \<in> {j<..i}. (proj v, k') \<in> insert (a, k) v\<alpha>)}"
proof (intro equalityI subsetI)
  fix p assume "p \<in> since_emitted_o proj I obs (insert (a, k) v\<alpha>) v\<beta>"
  then obtain w i j where p: "p = (w, i)" and ji: "j \<le> i" and q: "tp_qualifies I obs j i"
    and wit: "(w, j) \<in> v\<beta>" and ch: "\<forall>k' \<in> {j<..i}. (proj w, k') \<in> insert (a, k) v\<alpha>"
    unfolding since_emitted_o_def by blast
  show "p \<in> since_emitted_o proj I obs v\<alpha> v\<beta>
     \<union> {(v, i) | v i j. j \<le> i \<and> tp_qualifies I obs j i \<and> (v, j) \<in> v\<beta> \<and> proj v = a \<and> j < k \<and> k \<le> i \<and>
          (\<forall>k' \<in> {j<..i}. (proj v, k') \<in> insert (a, k) v\<alpha>)}"
  proof (cases "\<forall>k' \<in> {j<..i}. (proj w, k') \<in> v\<alpha>")
    case True
    then show ?thesis unfolding since_emitted_o_def using p ji q wit by blast
  next
    case False
    then obtain k' where k'ch: "k' \<in> {j<..i}" and k'new: "(proj w, k') = (a, k)" using ch by blast
    have wv: "proj w = a" and kk: "k' = k" using k'new by auto
    have jk: "j < k" and ki: "k \<le> i" using k'ch kk by auto
    show ?thesis using p ji q wit ch wv jk ki by blast
  qed
next
  fix p assume "p \<in> since_emitted_o proj I obs v\<alpha> v\<beta>
     \<union> {(v, i) | v i j. j \<le> i \<and> tp_qualifies I obs j i \<and> (v, j) \<in> v\<beta> \<and> proj v = a \<and> j < k \<and> k \<le> i \<and>
          (\<forall>k' \<in> {j<..i}. (proj v, k') \<in> insert (a, k) v\<alpha>)}"
  then show "p \<in> since_emitted_o proj I obs (insert (a, k) v\<alpha>) v\<beta>"
    unfolding since_emitted_o_def by blast
qed

lemma chain_bound:
  assumes ch: "\<forall>k \<in> {j<..(i::nat)}. (v, k) \<in> set l"
  shows "i \<le> j + length l"
proof (rule ccontr)
  assume "\<not> i \<le> j + length l"
  then have big: "j + length l < i" by simp
  have inj: "inj_on (\<lambda>k. (v, k)) {j<..i}" by (auto simp: inj_on_def)
  have sub: "(\<lambda>k. (v, k)) ` {j<..i} \<subseteq> set l" using ch by auto
  have "card {j<..i} \<le> card (set l)"
    using card_mono[OF finite_set sub] card_image[OF inj] by simp
  then have "i - j \<le> length l" using card_length[of l] by simp
  then show False using big by simp
qed

subsection \<open>The emitted-verdict lists\<close>

definition scan_beta :: "\<I> \<Rightarrow> obs_seq \<Rightarrow> ('a list \<times> nat) list \<Rightarrow> 'a list \<Rightarrow> tp \<Rightarrow> tp list" where
  "scan_beta I obs v\<alpha> v j = filter (\<lambda>i. tp_qualifies I obs j i \<and>
      (\<forall>k \<in> {j<..i}. (v, k) \<in> set v\<alpha>)) [j ..< Suc (j + length v\<alpha>)]"

lemma scan_beta_set:
  "set (scan_beta I obs v\<alpha> v j)
   = {i. j \<le> i \<and> tp_qualifies I obs j i \<and> (\<forall>k \<in> {j<..i}. (v, k) \<in> set v\<alpha>)}"
proof (intro set_eqI iffI)
  fix i assume "i \<in> set (scan_beta I obs v\<alpha> v j)"
  then show "i \<in> {i. j \<le> i \<and> tp_qualifies I obs j i \<and> (\<forall>k \<in> {j<..i}. (v, k) \<in> set v\<alpha>)}"
    unfolding scan_beta_def by (simp only: set_filter set_upt) auto
next
  fix i assume "i \<in> {i. j \<le> i \<and> tp_qualifies I obs j i \<and> (\<forall>k \<in> {j<..i}. (v, k) \<in> set v\<alpha>)}"
  then have ji: "j \<le> i" and q: "tp_qualifies I obs j i"
    and ch: "\<forall>k \<in> {j<..i}. (v, k) \<in> set v\<alpha>" by auto
  have "i \<le> j + length v\<alpha>" by (rule chain_bound[OF ch])
  then show "i \<in> set (scan_beta I obs v\<alpha> v j)"
    unfolding scan_beta_def using ji q ch
    by (simp only: set_filter set_upt) (auto simp: less_Suc_eq_le)
qed

definition beta_out ::
  "('a list \<Rightarrow> 'a list) \<Rightarrow> \<I> \<Rightarrow> obs_seq \<Rightarrow> ('a list \<times> nat) list \<Rightarrow> ('a list \<times> nat) list
   \<Rightarrow> 'a list \<Rightarrow> tp \<Rightarrow> 'a routput list" where
  "beta_out proj I obs v\<alpha> v\<beta> v j = map (\<lambda>i. routput.Val i v)
     (filter (\<lambda>i. (v, i) \<notin> since_emitted_o proj I obs (set v\<alpha>) (set v\<beta>))
        (scan_beta I obs v\<alpha> (proj v) j))"

lemma beta_out_val_set:
  "{(w, i). routput.Val i w \<in> set (beta_out proj I obs v\<alpha> v\<beta> v j)}
   = since_emitted_o proj I obs (set v\<alpha>) (insert (v, j) (set v\<beta>))
     - since_emitted_o proj I obs (set v\<alpha>) (set v\<beta>)"
proof -
  have lhs: "{(w, i). routput.Val i w \<in> set (beta_out proj I obs v\<alpha> v\<beta> v j)}
     = {(v, i) | i. i \<in> set (scan_beta I obs v\<alpha> (proj v) j) \<and>
          (v, i) \<notin> since_emitted_o proj I obs (set v\<alpha>) (set v\<beta>)}"
    unfolding beta_out_def by auto
  show ?thesis unfolding lhs scan_beta_set since_emitted_o_beta_insert by auto
qed

lemma beta_out_claims: "claims_of (beta_out proj I obs v\<alpha> v\<beta> v j) = {}"
  unfolding beta_out_def by (subst claims_of_all_Val_list) auto

definition alpha_out ::
  "('a list \<Rightarrow> 'a list) \<Rightarrow> \<I> \<Rightarrow> obs_seq \<Rightarrow> ('a list \<times> nat) list \<Rightarrow> ('a list \<times> nat) list
   \<Rightarrow> 'a list \<Rightarrow> tp \<Rightarrow> 'a routput list" where
  "alpha_out proj I obs v\<alpha> v\<beta> a k = remdups (concat (map (\<lambda>(w, j). if proj w = a \<and> j < k
       then map (\<lambda>i. routput.Val i w)
          (filter (\<lambda>i. (w, i) \<notin> since_emitted_o proj I obs (set v\<alpha>) (set v\<beta>))
             (filter (\<lambda>i. k \<le> i) (scan_beta I obs ((a, k) # v\<alpha>) a j)))
       else []) v\<beta>))"

lemma alpha_out_val_set:
  "{(w, i). routput.Val i w \<in> set (alpha_out proj I obs v\<alpha> v\<beta> a k)}
   = since_emitted_o proj I obs (insert (a, k) (set v\<alpha>)) (set v\<beta>)
     - since_emitted_o proj I obs (set v\<alpha>) (set v\<beta>)"
proof -
  have lhs: "{(w, i). routput.Val i w \<in> set (alpha_out proj I obs v\<alpha> v\<beta> a k)}
     = {(w, i) | w i. (\<exists>j. (w, j) \<in> set v\<beta> \<and> proj w = a \<and> j < k \<and> k \<le> i \<and>
          i \<in> set (scan_beta I obs ((a, k) # v\<alpha>) a j)) \<and>
          (w, i) \<notin> since_emitted_o proj I obs (set v\<alpha>) (set v\<beta>)}"
    unfolding alpha_out_def by (auto split: if_splits)
  show ?thesis
    unfolding lhs since_emitted_o_alpha_insert scan_beta_set by auto
qed

lemma alpha_out_claims: "claims_of (alpha_out proj I obs v\<alpha> v\<beta> a k) = {}"
  unfolding alpha_out_def
  by (subst claims_of_all_Val_list) (auto split: if_splits)

definition ts_out ::
  "('a list \<Rightarrow> 'a list) \<Rightarrow> \<I> \<Rightarrow> obs_seq \<Rightarrow> obs_seq \<Rightarrow> ('a list \<times> nat) list
   \<Rightarrow> ('a list \<times> nat) list \<Rightarrow> 'a routput list" where
  "ts_out proj I obs obs' v\<alpha> v\<beta> = remdups (concat (map (\<lambda>(w, j).
       map (\<lambda>i. routput.Val i w)
         (filter (\<lambda>i. (w, i) \<notin> since_emitted_o proj I obs (set v\<alpha>) (set v\<beta>))
            (scan_beta I obs' v\<alpha> (proj w) j))) v\<beta>))"

lemma ts_out_val_set:
  "{(w, i). routput.Val i w \<in> set (ts_out proj I obs obs' v\<alpha> v\<beta>)}
   = since_emitted_o proj I obs' (set v\<alpha>) (set v\<beta>)
     - since_emitted_o proj I obs (set v\<alpha>) (set v\<beta>)"
proof -
  have lhs: "{(w, i). routput.Val i w \<in> set (ts_out proj I obs obs' v\<alpha> v\<beta>)}
     = {(w, i) | w i. (\<exists>j. (w, j) \<in> set v\<beta> \<and> i \<in> set (scan_beta I obs' v\<alpha> (proj w) j)) \<and>
          (w, i) \<notin> since_emitted_o proj I obs (set v\<alpha>) (set v\<beta>)}"
    unfolding ts_out_def by (auto simp: image_iff)
  show ?thesis
    unfolding lhs scan_beta_set since_emitted_o_def by auto
qed

lemma ts_out_claims: "claims_of (ts_out proj I obs obs' v\<alpha> v\<beta>) = {}"
  by (intro claims_of_all_Val_list) (auto simp: ts_out_def)

subsection \<open>The operator and its invariant\<close>

primcorec since_op_r ::
  "('a list \<Rightarrow> 'a list) \<Rightarrow> \<I> \<Rightarrow> nat \<Rightarrow> obs_seq \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set \<Rightarrow>
   ('a list \<times> nat) list \<Rightarrow> ('a list \<times> nat) list \<Rightarrow> 'a rbinary_operator" where
  "since_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta> = Op (\<lambda>y. case y of
     rinput.Val k j v \<Rightarrow>
       (if k = 1
        then (alpha_out proj I obs v\<alpha> v\<beta> v j, since_op_r proj I n obs dn\<alpha> dn\<beta> ((v, j) # v\<alpha>) v\<beta>)
        else (beta_out proj I obs v\<alpha> v\<beta> v j, since_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> ((v, j) # v\<beta>)))
   | rinput.Adv k A \<Rightarrow>
       (if k = 1
        then ([routput.Adv (since_settled_o proj I obs n (dn\<alpha> \<union> A) dn\<beta>
                            - since_settled_o proj I obs n dn\<alpha> dn\<beta>)],
              since_op_r proj I n obs (dn\<alpha> \<union> A) dn\<beta> v\<alpha> v\<beta>)
        else ([routput.Adv (since_settled_o proj I obs n dn\<alpha> (dn\<beta> \<union> A)
                            - since_settled_o proj I obs n dn\<alpha> dn\<beta>)],
              since_op_r proj I n obs dn\<alpha> (dn\<beta> \<union> A) v\<alpha> v\<beta>))
   | rinput.TS i t \<Rightarrow>
       (let obs' = insert_into_obsseq i t obs
        in (ts_out proj I obs obs' v\<alpha> v\<beta>
              @ [routput.Adv (since_settled_o proj I obs' n dn\<alpha> dn\<beta>
                              - since_settled_o proj I obs n dn\<alpha> dn\<beta>)],
            since_op_r proj I n obs' dn\<alpha> dn\<beta> v\<alpha> v\<beta>)))"

definition wf_sincei_r ::
  "\<I> \<Rightarrow> obs_seq \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> nat \<Rightarrow>
   ('a list \<times> nat) list \<Rightarrow> ('a list \<times> nat) list \<Rightarrow> bool" where
  "wf_sincei_r I obs ooov\<alpha> ooov\<beta> n v\<alpha> v\<beta> \<longleftrightarrow>
     wf_obs_seq obs \<and> set v\<alpha> = ooov\<alpha> \<and> set v\<beta> = ooov\<beta> \<and>
     (\<forall>(v, _) \<in> ooov\<beta>. length v = n)"

subsection \<open>Single-token step lemmas\<close>

lemma since_op_r_step_Vala:
  assumes "step (since_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rinput.Val 1 j v) = (out, M)"
  shows "out = alpha_out proj I obs v\<alpha> v\<beta> v j \<and>
    M = since_op_r proj I n obs dn\<alpha> dn\<beta> ((v, j) # v\<alpha>) v\<beta> \<and> claims_of out = {}"
proof -
  have "out = alpha_out proj I obs v\<alpha> v\<beta> v j \<and>
        M = since_op_r proj I n obs dn\<alpha> dn\<beta> ((v, j) # v\<alpha>) v\<beta>"
    using assms unfolding since_op_r.simps rinput.case by auto
  then show ?thesis by (auto simp: alpha_out_claims)
qed

lemma since_op_r_step_Valb:
  assumes "step (since_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rinput.Val 2 j v) = (out, M)"
  shows "out = beta_out proj I obs v\<alpha> v\<beta> v j \<and>
    M = since_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> ((v, j) # v\<beta>) \<and> claims_of out = {}"
proof -
  have "out = beta_out proj I obs v\<alpha> v\<beta> v j \<and>
        M = since_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> ((v, j) # v\<beta>)"
    using assms unfolding since_op_r.simps rinput.case by auto
  then show ?thesis by (auto simp: beta_out_claims)
qed

lemma since_op_r_step_Adva:
  assumes "step (since_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rinput.Adv 1 A) = (out, M)"
  shows "M = since_op_r proj I n obs (dn\<alpha> \<union> A) dn\<beta> v\<alpha> v\<beta> \<and>
    out = [routput.Adv (since_settled_o proj I obs n (dn\<alpha> \<union> A) dn\<beta>
                        - since_settled_o proj I obs n dn\<alpha> dn\<beta>)] \<and>
    claims_of out = since_settled_o proj I obs n (dn\<alpha> \<union> A) dn\<beta> - since_settled_o proj I obs n dn\<alpha> dn\<beta>"
proof -
  have "out = [routput.Adv (since_settled_o proj I obs n (dn\<alpha> \<union> A) dn\<beta>
                            - since_settled_o proj I obs n dn\<alpha> dn\<beta>)] \<and>
        M = since_op_r proj I n obs (dn\<alpha> \<union> A) dn\<beta> v\<alpha> v\<beta>"
    using assms unfolding since_op_r.simps rinput.case by auto
  then show ?thesis by simp
qed

lemma since_op_r_step_Advb:
  assumes "step (since_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rinput.Adv 2 A) = (out, M)"
  shows "M = since_op_r proj I n obs dn\<alpha> (dn\<beta> \<union> A) v\<alpha> v\<beta> \<and>
    out = [routput.Adv (since_settled_o proj I obs n dn\<alpha> (dn\<beta> \<union> A)
                        - since_settled_o proj I obs n dn\<alpha> dn\<beta>)] \<and>
    claims_of out = since_settled_o proj I obs n dn\<alpha> (dn\<beta> \<union> A) - since_settled_o proj I obs n dn\<alpha> dn\<beta>"
proof -
  have "out = [routput.Adv (since_settled_o proj I obs n dn\<alpha> (dn\<beta> \<union> A)
                            - since_settled_o proj I obs n dn\<alpha> dn\<beta>)] \<and>
        M = since_op_r proj I n obs dn\<alpha> (dn\<beta> \<union> A) v\<alpha> v\<beta>"
    using assms unfolding since_op_r.simps rinput.case by auto
  then show ?thesis by simp
qed

lemma since_op_r_step_TS:
  assumes "step (since_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rinput.TS i t) = (out, M)"
  shows "M = since_op_r proj I n (insert_into_obsseq i t obs) dn\<alpha> dn\<beta> v\<alpha> v\<beta> \<and>
    out = ts_out proj I obs (insert_into_obsseq i t obs) v\<alpha> v\<beta>
          @ [routput.Adv (since_settled_o proj I (insert_into_obsseq i t obs) n dn\<alpha> dn\<beta>
                          - since_settled_o proj I obs n dn\<alpha> dn\<beta>)] \<and>
    claims_of out = since_settled_o proj I (insert_into_obsseq i t obs) n dn\<alpha> dn\<beta>
                    - since_settled_o proj I obs n dn\<alpha> dn\<beta>"
proof -
  have peq: "out = ts_out proj I obs (insert_into_obsseq i t obs) v\<alpha> v\<beta>
          @ [routput.Adv (since_settled_o proj I (insert_into_obsseq i t obs) n dn\<alpha> dn\<beta>
                          - since_settled_o proj I obs n dn\<alpha> dn\<beta>)] \<and>
        M = since_op_r proj I n (insert_into_obsseq i t obs) dn\<alpha> dn\<beta> v\<alpha> v\<beta>"
    using assms unfolding since_op_r.simps rinput.case Let_def by auto
  have "claims_of out = since_settled_o proj I (insert_into_obsseq i t obs) n dn\<alpha> dn\<beta>
                    - since_settled_o proj I obs n dn\<alpha> dn\<beta>"
    unfolding conjunct1[OF peq] claims_of_append ts_out_claims by simp
  with peq show ?thesis by simp
qed

subsection \<open>Freshness of the emitted lists against the announced settled set\<close>

lemma since_settled_o_mono:
  "dn\<alpha> \<subseteq> dn\<alpha>' \<Longrightarrow> dn\<beta> \<subseteq> dn\<beta>' \<Longrightarrow>
   since_settled_o proj I obs n dn\<alpha> dn\<beta> \<subseteq> since_settled_o proj I obs n dn\<alpha>' dn\<beta>'"
  unfolding since_settled_o_def by fast

lemma beta_out_fresh:
  assumes hv: "(v, j) \<notin> dn\<beta>" and lv: "length v = n"
      and refl: "robs_reflects \<pi> obs"
  shows "\<forall>z \<in> set (beta_out proj I obs v\<alpha> v\<beta> v j). \<exists>i' w. z = routput.Val i' w \<and>
      (w, i') \<notin> since_settled_o proj I obs n dn\<alpha> dn\<beta> \<and> length w = n"
proof
  fix z assume "z \<in> set (beta_out proj I obs v\<alpha> v\<beta> v j)"
  then obtain i' where z: "z = routput.Val i' v"
    and sc: "i' \<in> set (scan_beta I obs v\<alpha> (proj v) j)"
    unfolding beta_out_def by auto
  have ji: "j \<le> i'" and q: "tp_qualifies I obs j i'"
    using sc unfolding scan_beta_set by auto
  have "(v, i') \<notin> since_settled_o proj I obs n dn\<alpha> dn\<beta>"
  proof
    assume "(v, i') \<in> since_settled_o proj I obs n dn\<alpha> dn\<beta>"
    moreover have "\<not> ofail I obs i' j" by (rule tp_qualifies_not_ofail[OF refl q])
    ultimately have "(v, j) \<in> dn\<beta>" using ji unfolding since_settled_o_def by auto
    then show False using hv by simp
  qed
  then show "\<exists>i'' w. z = routput.Val i'' w \<and>
      (w, i'') \<notin> since_settled_o proj I obs n dn\<alpha> dn\<beta> \<and> length w = n"
    using z lv by blast
qed

lemma alpha_out_fresh:
  assumes hv: "(a, k) \<notin> dn\<alpha>" and ln: "\<forall>(w, _) \<in> set v\<beta>. length w = n"
      and refl: "robs_reflects \<pi> obs"
  shows "\<forall>z \<in> set (alpha_out proj I obs v\<alpha> v\<beta> a k). \<exists>i' w. z = routput.Val i' w \<and>
      (w, i') \<notin> since_settled_o proj I obs n dn\<alpha> dn\<beta> \<and> length w = n"
proof
  fix z assume "z \<in> set (alpha_out proj I obs v\<alpha> v\<beta> a k)"
  then obtain w j i' where z: "z = routput.Val i' w" and w\<beta>: "(w, j) \<in> set v\<beta>"
    and wa: "proj w = a" and jk: "j < k" and ki: "k \<le> i'"
    and sc: "i' \<in> set (scan_beta I obs ((a, k) # v\<alpha>) a j)"
    unfolding alpha_out_def by (auto split: if_splits)
  have lw: "length w = n" using w\<beta> ln by auto
  have ji: "j \<le> i'" and q: "tp_qualifies I obs j i'"
    using sc unfolding scan_beta_set by auto
  have "(w, i') \<notin> since_settled_o proj I obs n dn\<alpha> dn\<beta>"
  proof
    assume "(w, i') \<in> since_settled_o proj I obs n dn\<alpha> dn\<beta>"
    moreover have "\<not> ofail I obs i' j" by (rule tp_qualifies_not_ofail[OF refl q])
    ultimately have "\<forall>m \<in> {j<..i'}. (proj w, m) \<in> dn\<alpha>"
      using ji unfolding since_settled_o_def by auto
    then have "(proj w, k) \<in> dn\<alpha>" using jk ki by auto
    then show False using hv wa by simp
  qed
  then show "\<exists>i'' w'. z = routput.Val i'' w' \<and>
      (w', i'') \<notin> since_settled_o proj I obs n dn\<alpha> dn\<beta> \<and> length w' = n"
    using z lw by blast
qed

subsection \<open>Batch capstones over one channel\<close>

lemma since_op_r_steps_beta:
  "wf_sincei_r I obs ooov\<alpha> ooov\<beta> n v\<alpha> v\<beta> \<Longrightarrow> rvalid_outputs dn\<beta> n o\<beta> \<Longrightarrow>
   steps (since_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (map (roi (2::2)) o\<beta>) = (out, M) \<Longrightarrow>
   robs_reflects \<pi> obs \<Longrightarrow>
   (\<exists>v\<beta>'. M = since_op_r proj I n obs dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>) v\<alpha> v\<beta>' \<and>
      wf_sincei_r I obs ooov\<alpha> (ooov\<beta> \<union> {(v, i). routput.Val i v \<in> set o\<beta>}) n v\<alpha> v\<beta>') \<and>
   rvalid_outputs (since_settled_o proj I obs n dn\<alpha> dn\<beta>) n out \<and>
   {(v, i). routput.Val i v \<in> set out}
     = since_emitted_o proj I obs ooov\<alpha> (ooov\<beta> \<union> {(v, i). routput.Val i v \<in> set o\<beta>})
       - since_emitted_o proj I obs ooov\<alpha> ooov\<beta> \<and>
   claims_of out = since_settled_o proj I obs n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>)
                   - since_settled_o proj I obs n dn\<alpha> dn\<beta>"
proof (induct o\<beta> arbitrary: dn\<beta> ooov\<beta> v\<beta> out M)
  case Nil
  then have "out = []" "M = since_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>" by simp_all
  then show ?case using Nil.prems(1) by auto
next
  case (Cons z os)
  obtain o1 M1 where s1: "step (since_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (roi (2::2) z) = (o1, M1)"
    by (metis surj_pair)
  obtain o2 M2 where s2: "steps M1 (map (roi (2::2)) os) = (o2, M2)" by (metis surj_pair)
  have decomp: "steps (since_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (map (roi (2::2)) (z # os))
              = (o1 @ o2, M2)"
    by (simp only: list.map steps_Cons Let_def prod.case s1 s2)
  have OUT: "out = o1 @ o2" and MM: "M = M2" using Cons.prems(3) decomp by simp_all
  have inv: "set v\<alpha> = ooov\<alpha>" "set v\<beta> = ooov\<beta>"
    using Cons.prems(1) unfolding wf_sincei_r_def by auto
  show ?case
  proof (cases z)
    case (Val i v)
    have hv: "(v, i) \<notin> dn\<beta>" and lv: "length v = n" and vo': "rvalid_outputs dn\<beta> n os"
      using Cons.prems(2) unfolding Val by auto
    have s1v: "step (since_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rinput.Val 2 i v) = (o1, M1)"
      using s1 unfolding Val roi.simps .
    from since_op_r_step_Valb[OF s1v] have
      o1eq: "o1 = beta_out proj I obs v\<alpha> v\<beta> v i" and
      M1eq: "M1 = since_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> ((v, i) # v\<beta>)" and
      cl1: "claims_of o1 = {}" by auto
    have wf1: "wf_sincei_r I obs ooov\<alpha> (insert (v, i) ooov\<beta>) n v\<alpha> ((v, i) # v\<beta>)"
      using Cons.prems(1) lv unfolding wf_sincei_r_def by auto
    from Cons.hyps[OF wf1 vo' s2[unfolded M1eq] Cons.prems(4)] obtain v\<beta>2 where
      IHstate: "M2 = since_op_r proj I n obs dn\<alpha> (dn\<beta> \<union> claims_of os) v\<alpha> v\<beta>2"
        "wf_sincei_r I obs ooov\<alpha>
           (insert (v, i) ooov\<beta> \<union> {(w, k). routput.Val k w \<in> set os}) n v\<alpha> v\<beta>2" and
      IHvo: "rvalid_outputs (since_settled_o proj I obs n dn\<alpha> dn\<beta>) n o2" and
      IHvd: "{(w, k). routput.Val k w \<in> set o2}
           = since_emitted_o proj I obs ooov\<alpha>
               (insert (v, i) ooov\<beta> \<union> {(w, k). routput.Val k w \<in> set os})
             - since_emitted_o proj I obs ooov\<alpha> (insert (v, i) ooov\<beta>)" and
      IHcl: "claims_of o2 = since_settled_o proj I obs n dn\<alpha> (dn\<beta> \<union> claims_of os)
             - since_settled_o proj I obs n dn\<alpha> dn\<beta>" by blast
    show ?thesis
    proof (intro conjI)
      have setq: "insert (v, i) ooov\<beta> \<union> {(w, k). routput.Val k w \<in> set os}
                = ooov\<beta> \<union> {(w, k). routput.Val k w \<in> set (z # os)}" unfolding Val by auto
      show "\<exists>v\<beta>'. M = since_op_r proj I n obs dn\<alpha> (dn\<beta> \<union> claims_of (z # os)) v\<alpha> v\<beta>' \<and>
          wf_sincei_r I obs ooov\<alpha> (ooov\<beta> \<union> {(w, k). routput.Val k w \<in> set (z # os)}) n v\<alpha> v\<beta>'"
        using IHstate MM setq unfolding Val by auto
      have vo_o1: "rvalid_outputs (since_settled_o proj I obs n dn\<alpha> dn\<beta>) n o1"
        unfolding o1eq by (rule rvalid_outputs_all_Val_gen[OF beta_out_fresh[OF hv lv Cons.prems(4)]])
      have rd: "rout_D (since_settled_o proj I obs n dn\<alpha> dn\<beta>) o1 = since_settled_o proj I obs n dn\<alpha> dn\<beta>"
        unfolding rout_D_conv cl1 by simp
      show "rvalid_outputs (since_settled_o proj I obs n dn\<alpha> dn\<beta>) n out"
        unfolding OUT rvalid_outputs_append_iff rd using vo_o1 IHvo by simp
      have o1set: "{(w, k). routput.Val k w \<in> set o1}
                 = since_emitted_o proj I obs ooov\<alpha> (insert (v, i) ooov\<beta>)
                   - since_emitted_o proj I obs ooov\<alpha> ooov\<beta>"
        unfolding o1eq beta_out_val_set inv ..
      have m01: "since_emitted_o proj I obs ooov\<alpha> ooov\<beta>
               \<subseteq> since_emitted_o proj I obs ooov\<alpha> (insert (v, i) ooov\<beta>)"
        by (intro since_emitted_o_mono) auto
      have m12: "since_emitted_o proj I obs ooov\<alpha> (insert (v, i) ooov\<beta>)
               \<subseteq> since_emitted_o proj I obs ooov\<alpha>
                   (insert (v, i) ooov\<beta> \<union> {(w, k). routput.Val k w \<in> set os})"
        by (intro since_emitted_o_mono) auto
      show "{(w, k). routput.Val k w \<in> set out}
          = since_emitted_o proj I obs ooov\<alpha> (ooov\<beta> \<union> {(w, k). routput.Val k w \<in> set (z # os)})
            - since_emitted_o proj I obs ooov\<alpha> ooov\<beta>"
        unfolding OUT val_set_append o1set IHvd setq[symmetric] using m01 m12 by blast
      show "claims_of out = since_settled_o proj I obs n dn\<alpha> (dn\<beta> \<union> claims_of (z # os))
            - since_settled_o proj I obs n dn\<alpha> dn\<beta>"
        unfolding OUT Val claims_of_append cl1 IHcl by simp
    qed
  next
    case (Adv A)
    have fr: "A \<inter> dn\<beta> = {}" and vo': "rvalid_outputs (dn\<beta> \<union> A) n os"
      using Cons.prems(2) unfolding Adv by auto
    have s1a: "step (since_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rinput.Adv 2 A) = (o1, M1)"
      using s1 unfolding Adv roi.simps .
    from since_op_r_step_Advb[OF s1a] have
      M1eq: "M1 = since_op_r proj I n obs dn\<alpha> (dn\<beta> \<union> A) v\<alpha> v\<beta>" and
      o1eq: "o1 = [routput.Adv (since_settled_o proj I obs n dn\<alpha> (dn\<beta> \<union> A)
                                - since_settled_o proj I obs n dn\<alpha> dn\<beta>)]" and
      cl1: "claims_of o1 = since_settled_o proj I obs n dn\<alpha> (dn\<beta> \<union> A)
                           - since_settled_o proj I obs n dn\<alpha> dn\<beta>" by auto
    from Cons.hyps[OF Cons.prems(1) vo' s2[unfolded M1eq] Cons.prems(4)] obtain v\<beta>2 where
      IHstate: "M2 = since_op_r proj I n obs dn\<alpha> ((dn\<beta> \<union> A) \<union> claims_of os) v\<alpha> v\<beta>2"
        "wf_sincei_r I obs ooov\<alpha> (ooov\<beta> \<union> {(w, k). routput.Val k w \<in> set os}) n v\<alpha> v\<beta>2" and
      IHvo: "rvalid_outputs (since_settled_o proj I obs n dn\<alpha> (dn\<beta> \<union> A)) n o2" and
      IHvd: "{(w, k). routput.Val k w \<in> set o2}
           = since_emitted_o proj I obs ooov\<alpha> (ooov\<beta> \<union> {(w, k). routput.Val k w \<in> set os})
             - since_emitted_o proj I obs ooov\<alpha> ooov\<beta>" and
      IHcl: "claims_of o2 = since_settled_o proj I obs n dn\<alpha> ((dn\<beta> \<union> A) \<union> claims_of os)
             - since_settled_o proj I obs n dn\<alpha> (dn\<beta> \<union> A)" by blast
    have sub1: "since_settled_o proj I obs n dn\<alpha> dn\<beta> \<subseteq> since_settled_o proj I obs n dn\<alpha> (dn\<beta> \<union> A)"
      by (intro since_settled_o_mono) auto
    have sub2: "since_settled_o proj I obs n dn\<alpha> (dn\<beta> \<union> A)
              \<subseteq> since_settled_o proj I obs n dn\<alpha> ((dn\<beta> \<union> A) \<union> claims_of os)"
      by (intro since_settled_o_mono) auto
    show ?thesis
    proof (intro conjI)
      show "\<exists>v\<beta>'. M = since_op_r proj I n obs dn\<alpha> (dn\<beta> \<union> claims_of (z # os)) v\<alpha> v\<beta>' \<and>
          wf_sincei_r I obs ooov\<alpha> (ooov\<beta> \<union> {(w, k). routput.Val k w \<in> set (z # os)}) n v\<alpha> v\<beta>'"
        using IHstate MM unfolding Adv by (auto simp: claims_of_append Un_assoc)
      have rd: "rout_D (since_settled_o proj I obs n dn\<alpha> dn\<beta>) o1
              = since_settled_o proj I obs n dn\<alpha> (dn\<beta> \<union> A)"
        unfolding o1eq using sub1 by (auto simp: rout_D_conv)
      have vo_o1: "rvalid_outputs (since_settled_o proj I obs n dn\<alpha> dn\<beta>) n o1"
        unfolding o1eq by auto
      show "rvalid_outputs (since_settled_o proj I obs n dn\<alpha> dn\<beta>) n out"
        unfolding OUT rvalid_outputs_append_iff rd using vo_o1 IHvo by simp
      show "{(w, k). routput.Val k w \<in> set out}
          = since_emitted_o proj I obs ooov\<alpha> (ooov\<beta> \<union> {(w, k). routput.Val k w \<in> set (z # os)})
            - since_emitted_o proj I obs ooov\<alpha> ooov\<beta>"
        unfolding OUT Adv using IHvd o1eq by auto
      have "claims_of out = (since_settled_o proj I obs n dn\<alpha> (dn\<beta> \<union> A)
              - since_settled_o proj I obs n dn\<alpha> dn\<beta>)
              \<union> (since_settled_o proj I obs n dn\<alpha> ((dn\<beta> \<union> A) \<union> claims_of os)
                 - since_settled_o proj I obs n dn\<alpha> (dn\<beta> \<union> A))"
        unfolding OUT claims_of_append cl1 IHcl by simp
      also have "\<dots> = since_settled_o proj I obs n dn\<alpha> ((dn\<beta> \<union> A) \<union> claims_of os)
                     - since_settled_o proj I obs n dn\<alpha> dn\<beta>"
        using sub1 sub2 by blast
      finally show "claims_of out = since_settled_o proj I obs n dn\<alpha> (dn\<beta> \<union> claims_of (z # os))
            - since_settled_o proj I obs n dn\<alpha> dn\<beta>"
        unfolding Adv by (simp add: claims_of_append Un_assoc)
    qed
  qed
qed

lemma since_op_r_steps_alpha:
  "wf_sincei_r I obs ooov\<alpha> ooov\<beta> n v\<alpha> v\<beta> \<Longrightarrow> rvalid_outputs dn\<alpha> m o\<alpha> \<Longrightarrow>
   steps (since_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (map (roi (1::2)) o\<alpha>) = (out, M) \<Longrightarrow>
   robs_reflects \<pi> obs \<Longrightarrow>
   (\<exists>v\<alpha>'. M = since_op_r proj I n obs (dn\<alpha> \<union> claims_of o\<alpha>) dn\<beta> v\<alpha>' v\<beta> \<and>
      wf_sincei_r I obs (ooov\<alpha> \<union> {(v, i). routput.Val i v \<in> set o\<alpha>}) ooov\<beta> n v\<alpha>' v\<beta>) \<and>
   rvalid_outputs (since_settled_o proj I obs n dn\<alpha> dn\<beta>) n out \<and>
   {(v, i). routput.Val i v \<in> set out}
     = since_emitted_o proj I obs (ooov\<alpha> \<union> {(v, i). routput.Val i v \<in> set o\<alpha>}) ooov\<beta>
       - since_emitted_o proj I obs ooov\<alpha> ooov\<beta> \<and>
   claims_of out = since_settled_o proj I obs n (dn\<alpha> \<union> claims_of o\<alpha>) dn\<beta>
                   - since_settled_o proj I obs n dn\<alpha> dn\<beta>"
proof (induct o\<alpha> arbitrary: dn\<alpha> ooov\<alpha> v\<alpha> out M)
  case Nil
  then have "out = []" "M = since_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>" by simp_all
  then show ?case using Nil.prems(1) by auto
next
  case (Cons z os)
  obtain o1 M1 where s1: "step (since_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (roi (1::2) z) = (o1, M1)"
    by (metis surj_pair)
  obtain o2 M2 where s2: "steps M1 (map (roi (1::2)) os) = (o2, M2)" by (metis surj_pair)
  have decomp: "steps (since_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (map (roi (1::2)) (z # os))
              = (o1 @ o2, M2)"
    by (simp only: list.map steps_Cons Let_def prod.case s1 s2)
  have OUT: "out = o1 @ o2" and MM: "M = M2" using Cons.prems(3) decomp by simp_all
  have inv: "set v\<alpha> = ooov\<alpha>" "set v\<beta> = ooov\<beta>"
    using Cons.prems(1) unfolding wf_sincei_r_def by auto
  have ln: "\<forall>(w, _) \<in> set v\<beta>. length w = n"
    using Cons.prems(1) unfolding wf_sincei_r_def by auto
  show ?case
  proof (cases z)
    case (Val i v)
    have hv: "(v, i) \<notin> dn\<alpha>" and vo': "rvalid_outputs dn\<alpha> m os"
      using Cons.prems(2) unfolding Val by auto
    have s1v: "step (since_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rinput.Val 1 i v) = (o1, M1)"
      using s1 unfolding Val roi.simps .
    from since_op_r_step_Vala[OF s1v] have
      o1eq: "o1 = alpha_out proj I obs v\<alpha> v\<beta> v i" and
      M1eq: "M1 = since_op_r proj I n obs dn\<alpha> dn\<beta> ((v, i) # v\<alpha>) v\<beta>" and
      cl1: "claims_of o1 = {}" by auto
    have wf1: "wf_sincei_r I obs (insert (v, i) ooov\<alpha>) ooov\<beta> n ((v, i) # v\<alpha>) v\<beta>"
      using Cons.prems(1) unfolding wf_sincei_r_def by auto
    from Cons.hyps[OF wf1 vo' s2[unfolded M1eq] Cons.prems(4)] obtain v\<alpha>2 where
      IHstate: "M2 = since_op_r proj I n obs (dn\<alpha> \<union> claims_of os) dn\<beta> v\<alpha>2 v\<beta>"
        "wf_sincei_r I obs
           (insert (v, i) ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set os}) ooov\<beta> n v\<alpha>2 v\<beta>" and
      IHvo: "rvalid_outputs (since_settled_o proj I obs n dn\<alpha> dn\<beta>) n o2" and
      IHvd: "{(w, k). routput.Val k w \<in> set o2}
           = since_emitted_o proj I obs
               (insert (v, i) ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set os}) ooov\<beta>
             - since_emitted_o proj I obs (insert (v, i) ooov\<alpha>) ooov\<beta>" and
      IHcl: "claims_of o2 = since_settled_o proj I obs n (dn\<alpha> \<union> claims_of os) dn\<beta>
             - since_settled_o proj I obs n dn\<alpha> dn\<beta>" by blast
    show ?thesis
    proof (intro conjI)
      have setq: "insert (v, i) ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set os}
                = ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set (z # os)}" unfolding Val by auto
      show "\<exists>v\<alpha>'. M = since_op_r proj I n obs (dn\<alpha> \<union> claims_of (z # os)) dn\<beta> v\<alpha>' v\<beta> \<and>
          wf_sincei_r I obs (ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set (z # os)}) ooov\<beta> n v\<alpha>' v\<beta>"
        using IHstate MM setq unfolding Val by auto
      have vo_o1: "rvalid_outputs (since_settled_o proj I obs n dn\<alpha> dn\<beta>) n o1"
        unfolding o1eq by (rule rvalid_outputs_all_Val_gen[OF alpha_out_fresh[OF hv ln Cons.prems(4)]])
      have rd: "rout_D (since_settled_o proj I obs n dn\<alpha> dn\<beta>) o1 = since_settled_o proj I obs n dn\<alpha> dn\<beta>"
        unfolding rout_D_conv cl1 by simp
      show "rvalid_outputs (since_settled_o proj I obs n dn\<alpha> dn\<beta>) n out"
        unfolding OUT rvalid_outputs_append_iff rd using vo_o1 IHvo by simp
      have o1set: "{(w, k). routput.Val k w \<in> set o1}
                 = since_emitted_o proj I obs (insert (v, i) ooov\<alpha>) ooov\<beta>
                   - since_emitted_o proj I obs ooov\<alpha> ooov\<beta>"
        unfolding o1eq alpha_out_val_set inv ..
      have m01: "since_emitted_o proj I obs ooov\<alpha> ooov\<beta>
               \<subseteq> since_emitted_o proj I obs (insert (v, i) ooov\<alpha>) ooov\<beta>"
        by (intro since_emitted_o_mono) auto
      have m12: "since_emitted_o proj I obs (insert (v, i) ooov\<alpha>) ooov\<beta>
               \<subseteq> since_emitted_o proj I obs
                   (insert (v, i) ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set os}) ooov\<beta>"
        by (intro since_emitted_o_mono) auto
      show "{(w, k). routput.Val k w \<in> set out}
          = since_emitted_o proj I obs (ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set (z # os)}) ooov\<beta>
            - since_emitted_o proj I obs ooov\<alpha> ooov\<beta>"
        unfolding OUT val_set_append o1set IHvd setq[symmetric] using m01 m12 by blast
      show "claims_of out = since_settled_o proj I obs n (dn\<alpha> \<union> claims_of (z # os)) dn\<beta>
            - since_settled_o proj I obs n dn\<alpha> dn\<beta>"
        unfolding OUT Val claims_of_append cl1 IHcl by simp
    qed
  next
    case (Adv A)
    have fr: "A \<inter> dn\<alpha> = {}" and vo': "rvalid_outputs (dn\<alpha> \<union> A) m os"
      using Cons.prems(2) unfolding Adv by auto
    have s1a: "step (since_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rinput.Adv 1 A) = (o1, M1)"
      using s1 unfolding Adv roi.simps .
    from since_op_r_step_Adva[OF s1a] have
      M1eq: "M1 = since_op_r proj I n obs (dn\<alpha> \<union> A) dn\<beta> v\<alpha> v\<beta>" and
      o1eq: "o1 = [routput.Adv (since_settled_o proj I obs n (dn\<alpha> \<union> A) dn\<beta>
                                - since_settled_o proj I obs n dn\<alpha> dn\<beta>)]" and
      cl1: "claims_of o1 = since_settled_o proj I obs n (dn\<alpha> \<union> A) dn\<beta>
                           - since_settled_o proj I obs n dn\<alpha> dn\<beta>" by auto
    from Cons.hyps[OF Cons.prems(1) vo' s2[unfolded M1eq] Cons.prems(4)] obtain v\<alpha>2 where
      IHstate: "M2 = since_op_r proj I n obs ((dn\<alpha> \<union> A) \<union> claims_of os) dn\<beta> v\<alpha>2 v\<beta>"
        "wf_sincei_r I obs (ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set os}) ooov\<beta> n v\<alpha>2 v\<beta>" and
      IHvo: "rvalid_outputs (since_settled_o proj I obs n (dn\<alpha> \<union> A) dn\<beta>) n o2" and
      IHvd: "{(w, k). routput.Val k w \<in> set o2}
           = since_emitted_o proj I obs (ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set os}) ooov\<beta>
             - since_emitted_o proj I obs ooov\<alpha> ooov\<beta>" and
      IHcl: "claims_of o2 = since_settled_o proj I obs n ((dn\<alpha> \<union> A) \<union> claims_of os) dn\<beta>
             - since_settled_o proj I obs n (dn\<alpha> \<union> A) dn\<beta>" by blast
    have sub1: "since_settled_o proj I obs n dn\<alpha> dn\<beta> \<subseteq> since_settled_o proj I obs n (dn\<alpha> \<union> A) dn\<beta>"
      by (intro since_settled_o_mono) auto
    have sub2: "since_settled_o proj I obs n (dn\<alpha> \<union> A) dn\<beta>
              \<subseteq> since_settled_o proj I obs n ((dn\<alpha> \<union> A) \<union> claims_of os) dn\<beta>"
      by (intro since_settled_o_mono) auto
    show ?thesis
    proof (intro conjI)
      show "\<exists>v\<alpha>'. M = since_op_r proj I n obs (dn\<alpha> \<union> claims_of (z # os)) dn\<beta> v\<alpha>' v\<beta> \<and>
          wf_sincei_r I obs (ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set (z # os)}) ooov\<beta> n v\<alpha>' v\<beta>"
        using IHstate MM unfolding Adv by (auto simp: claims_of_append Un_assoc)
      have rd: "rout_D (since_settled_o proj I obs n dn\<alpha> dn\<beta>) o1
              = since_settled_o proj I obs n (dn\<alpha> \<union> A) dn\<beta>"
        unfolding o1eq using sub1 by (auto simp: rout_D_conv)
      have vo_o1: "rvalid_outputs (since_settled_o proj I obs n dn\<alpha> dn\<beta>) n o1"
        unfolding o1eq by auto
      show "rvalid_outputs (since_settled_o proj I obs n dn\<alpha> dn\<beta>) n out"
        unfolding OUT rvalid_outputs_append_iff rd using vo_o1 IHvo by simp
      show "{(w, k). routput.Val k w \<in> set out}
          = since_emitted_o proj I obs (ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set (z # os)}) ooov\<beta>
            - since_emitted_o proj I obs ooov\<alpha> ooov\<beta>"
        unfolding OUT Adv using IHvd o1eq by auto
      have "claims_of out = (since_settled_o proj I obs n (dn\<alpha> \<union> A) dn\<beta>
              - since_settled_o proj I obs n dn\<alpha> dn\<beta>)
              \<union> (since_settled_o proj I obs n ((dn\<alpha> \<union> A) \<union> claims_of os) dn\<beta>
                 - since_settled_o proj I obs n (dn\<alpha> \<union> A) dn\<beta>)"
        unfolding OUT claims_of_append cl1 IHcl by simp
      also have "\<dots> = since_settled_o proj I obs n ((dn\<alpha> \<union> A) \<union> claims_of os) dn\<beta>
                     - since_settled_o proj I obs n dn\<alpha> dn\<beta>"
        using sub1 sub2 by blast
      finally show "claims_of out = since_settled_o proj I obs n (dn\<alpha> \<union> claims_of (z # os)) dn\<beta>
            - since_settled_o proj I obs n dn\<alpha> dn\<beta>"
        unfolding Adv by (simp add: claims_of_append Un_assoc)
    qed
  qed
qed

subsection \<open>The TS transition under the coupling\<close>

lemma wf_sincei_r_TS:
  assumes wf: "wf_sincei_r I obs ooov\<alpha> ooov\<beta> n v\<alpha> v\<beta>"
      and refl: "robs_reflects \<pi> obs"
      and ext: "extend_rt (rpin.TS i t) \<pi> = Some \<pi>'"
  shows "wf_sincei_r I (insert_into_obsseq i t obs) ooov\<alpha> ooov\<beta> n v\<alpha> v\<beta>"
proof -
  have wfobs: "wf_obs_seq obs" using wf unfolding wf_sincei_r_def by blast
  have nl: "\<And>u. obs ! (find_index_obs i compare_tp obs) \<noteq> Literal i u"
    and lo: "fst (to_ts_range (obs ! (find_index_obs i compare_tp obs))) \<le> t"
    and hi: "enat t \<le> snd (to_ts_range (obs ! (find_index_obs i compare_tp obs)))"
    using robs_reflects_TS_conditions[OF refl wfobs ext] by blast+
  have "wf_obs_seq (insert_into_obsseq i t obs)"
    by (rule wf_obs_seq_insert_into_obsseq[OF wfobs nl lo hi])
  then show ?thesis using wf unfolding wf_sincei_r_def by simp
qed

lemma ts_out_fresh:
  assumes refl: "robs_reflects \<pi> obs" and wfobs: "wf_obs_seq obs"
      and ext: "extend_rt (rpin.TS i0 t) \<pi> = Some \<pi>'"
      and ln: "\<forall>(v, _) \<in> set v\<beta>. length v = n"
  shows "\<forall>z \<in> set (ts_out proj I obs (insert_into_obsseq i0 t obs) v\<alpha> v\<beta>).
      \<exists>i' w. z = routput.Val i' w \<and>
      (w, i') \<notin> since_settled_o proj I obs n dn\<alpha> dn\<beta> \<and> length w = n"
proof
  fix z assume "z \<in> set (ts_out proj I obs (insert_into_obsseq i0 t obs) v\<alpha> v\<beta>)"
  then obtain w j i' where z: "z = routput.Val i' w" and wit: "(w, j) \<in> set v\<beta>"
    and sc: "i' \<in> set (scan_beta I (insert_into_obsseq i0 t obs) v\<alpha> (proj w) j)"
    and ne: "(w, i') \<notin> since_emitted_o proj I obs (set v\<alpha>) (set v\<beta>)"
    unfolding ts_out_def by auto
  have ji: "j \<le> i'" and q': "tp_qualifies I (insert_into_obsseq i0 t obs) j i'"
    and ch: "\<forall>k \<in> {j<..i'}. (proj w, k) \<in> set v\<alpha>"
    using sc unfolding scan_beta_set by auto
  have lw: "length w = n" using wit ln by auto
  have "(w, i') \<notin> since_settled_o proj I obs n dn\<alpha> dn\<beta>"
  proof
    assume mem: "(w, i') \<in> since_settled_o proj I obs n dn\<alpha> dn\<beta>"
    have nf: "\<not> ofail I obs i' j"
      by (rule tp_qualifies_TS_not_ofail[OF refl wfobs ext q'])
    have kj: "obs_known obs j" and ki: "obs_known obs i'"
      using mem ji nf unfolding since_settled_o_def by auto
    have q: "tp_qualifies I obs j i'"
      using tp_qualifies_TS_det[OF refl wfobs ext kj ki] q' by simp
    have "(w, i') \<in> since_emitted_o proj I obs (set v\<alpha>) (set v\<beta>)"
      unfolding since_emitted_o_def using ji q wit ch by blast
    then show False using ne by simp
  qed
  then show "\<exists>i'' w'. z = routput.Val i'' w' \<and>
      (w', i'') \<notin> since_settled_o proj I obs n dn\<alpha> dn\<beta> \<and> length w' = n"
    using z lw by blast
qed

subsection \<open>The full composite: prefix, \<beta>-batch, \<alpha>-batch\<close>

lemma since_op_r_steps_full:
  assumes wf: "wf_sincei_r I obs ooov\<alpha> ooov\<beta> n v\<alpha> v\<beta>"
      and refl: "robs_reflects \<pi> obs"
      and ext: "extend_rt x \<pi> = Some \<pi>'"
      and vo\<beta>: "rvalid_outputs dn\<beta> n o\<beta>"
      and vo\<alpha>: "rvalid_outputs dn\<alpha> m o\<alpha>"
      and st: "steps (since_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                 (rii x @ map (roi (2::2)) o\<beta> @ map (roi (1::2)) o\<alpha>) = (out, M)"
      and obs2: "obs2 = (case x of rpin.TS i t \<Rightarrow> insert_into_obsseq i t obs | _ \<Rightarrow> obs)"
  shows "(\<exists>v\<alpha>' v\<beta>'. M = since_op_r proj I n obs2 (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>) v\<alpha>' v\<beta>' \<and>
      wf_sincei_r I obs2 (ooov\<alpha> \<union> {(v, k). routput.Val k v \<in> set o\<alpha>})
        (ooov\<beta> \<union> {(v, k). routput.Val k v \<in> set o\<beta>}) n v\<alpha>' v\<beta>') \<and>
   robs_reflects \<pi>' obs2 \<and>
   rvalid_outputs (since_settled_o proj I obs n dn\<alpha> dn\<beta>) n out \<and>
   {(v, k). routput.Val k v \<in> set out}
     = since_emitted_o proj I obs2 (ooov\<alpha> \<union> {(v, k). routput.Val k v \<in> set o\<alpha>})
         (ooov\<beta> \<union> {(v, k). routput.Val k v \<in> set o\<beta>})
       - since_emitted_o proj I obs ooov\<alpha> ooov\<beta> \<and>
   claims_of out = since_settled_o proj I obs2 n (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>)
                 - since_settled_o proj I obs n dn\<alpha> dn\<beta>"
proof -
  let ?new\<beta> = "{(v, k). routput.Val k v \<in> set o\<beta>}"
  let ?new\<alpha> = "{(v, k). routput.Val k v \<in> set o\<alpha>}"
  have wfobs: "wf_obs_seq obs" using wf unfolding wf_sincei_r_def by blast
  have MAIN: "?thesis"
    if riie: "rii x = ([] :: (2, 'a) rinput list)" and refl': "robs_reflects \<pi>' obs"
       and obs2eq: "obs2 = obs"
  proof -
    obtain o1 M1 where s1:
      "steps (since_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (map (roi (2::2)) o\<beta>) = (o1, M1)"
      by (metis surj_pair)
    obtain o2 M2 where s2: "steps M1 (map (roi (1::2)) o\<alpha>) = (o2, M2)" by (metis surj_pair)
    have OUT: "out = o1 @ o2" and MM: "M = M2"
      using st riie s1 s2 by (auto simp: steps_append split: prod.splits)
    from since_op_r_steps_beta[OF wf vo\<beta> s1 refl] obtain v\<beta>2 where
      B1: "M1 = since_op_r proj I n obs dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>) v\<alpha> v\<beta>2"
        "wf_sincei_r I obs ooov\<alpha> (ooov\<beta> \<union> ?new\<beta>) n v\<alpha> v\<beta>2" and
      B2: "rvalid_outputs (since_settled_o proj I obs n dn\<alpha> dn\<beta>) n o1" and
      B3: "{(v, k). routput.Val k v \<in> set o1}
         = since_emitted_o proj I obs ooov\<alpha> (ooov\<beta> \<union> ?new\<beta>)
           - since_emitted_o proj I obs ooov\<alpha> ooov\<beta>" and
      B4: "claims_of o1 = since_settled_o proj I obs n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>)
         - since_settled_o proj I obs n dn\<alpha> dn\<beta>" by blast
    from since_op_r_steps_alpha[OF B1(2) vo\<alpha> s2[unfolded B1(1)] refl] obtain v\<alpha>2 where
      A1: "M2 = since_op_r proj I n obs (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>) v\<alpha>2 v\<beta>2"
        "wf_sincei_r I obs (ooov\<alpha> \<union> ?new\<alpha>) (ooov\<beta> \<union> ?new\<beta>) n v\<alpha>2 v\<beta>2" and
      A2: "rvalid_outputs (since_settled_o proj I obs n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>)) n o2" and
      A3: "{(v, k). routput.Val k v \<in> set o2}
         = since_emitted_o proj I obs (ooov\<alpha> \<union> ?new\<alpha>) (ooov\<beta> \<union> ?new\<beta>)
           - since_emitted_o proj I obs ooov\<alpha> (ooov\<beta> \<union> ?new\<beta>)" and
      A4: "claims_of o2 = since_settled_o proj I obs n (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>)
         - since_settled_o proj I obs n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>)" by blast
    have sub1: "since_settled_o proj I obs n dn\<alpha> dn\<beta>
              \<subseteq> since_settled_o proj I obs n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>)"
      by (intro since_settled_o_mono) auto
    have sub2: "since_settled_o proj I obs n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>)
              \<subseteq> since_settled_o proj I obs n (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>)"
      by (intro since_settled_o_mono) auto
    have e01: "since_emitted_o proj I obs ooov\<alpha> ooov\<beta>
             \<subseteq> since_emitted_o proj I obs ooov\<alpha> (ooov\<beta> \<union> ?new\<beta>)"
      by (intro since_emitted_o_mono) auto
    have e12: "since_emitted_o proj I obs ooov\<alpha> (ooov\<beta> \<union> ?new\<beta>)
             \<subseteq> since_emitted_o proj I obs (ooov\<alpha> \<union> ?new\<alpha>) (ooov\<beta> \<union> ?new\<beta>)"
      by (intro since_emitted_o_mono) auto
    show ?thesis
    proof (intro conjI)
      show "\<exists>v\<alpha>' v\<beta>'. M = since_op_r proj I n obs2 (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>) v\<alpha>' v\<beta>' \<and>
          wf_sincei_r I obs2 (ooov\<alpha> \<union> ?new\<alpha>) (ooov\<beta> \<union> ?new\<beta>) n v\<alpha>' v\<beta>'"
        using A1 MM obs2eq by auto
      show "robs_reflects \<pi>' obs2" using refl' obs2eq by simp
      have rd: "rout_D (since_settled_o proj I obs n dn\<alpha> dn\<beta>) o1
              = since_settled_o proj I obs n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>)"
        unfolding rout_D_conv B4 using sub1 by auto
      show "rvalid_outputs (since_settled_o proj I obs n dn\<alpha> dn\<beta>) n out"
        unfolding OUT rvalid_outputs_append_iff rd using B2 A2 by simp
      show "{(v, k). routput.Val k v \<in> set out}
          = since_emitted_o proj I obs2 (ooov\<alpha> \<union> ?new\<alpha>) (ooov\<beta> \<union> ?new\<beta>)
            - since_emitted_o proj I obs ooov\<alpha> ooov\<beta>"
        unfolding OUT val_set_append B3 A3 obs2eq using e01 e12 by blast
      have "claims_of out = (since_settled_o proj I obs n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>)
              - since_settled_o proj I obs n dn\<alpha> dn\<beta>)
            \<union> (since_settled_o proj I obs n (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>)
              - since_settled_o proj I obs n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>))"
        unfolding OUT claims_of_append B4 A4 by simp
      also have "\<dots> = since_settled_o proj I obs n (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>)
              - since_settled_o proj I obs n dn\<alpha> dn\<beta>"
        using sub1 sub2 by blast
      finally show "claims_of out
          = since_settled_o proj I obs2 n (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>)
            - since_settled_o proj I obs n dn\<alpha> dn\<beta>" unfolding obs2eq .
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
    obtain o0 M0 where s0: "step (since_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rinput.TS i t) = (o0, M0)"
      by (metis surj_pair)
    obtain o1 M1 where s1: "steps M0 (map (roi (2::2)) o\<beta>) = (o1, M1)" by (metis surj_pair)
    obtain o2 M2 where s2: "steps M1 (map (roi (1::2)) o\<alpha>) = (o2, M2)" by (metis surj_pair)
    have riiTS: "rii x = [rinput.TS i t]" unfolding TS by simp
    have s\<beta>\<alpha>: "steps M0 (map (roi (2::2)) o\<beta> @ map (roi (1::2)) o\<alpha>) = (o1 @ o2, M2)"
      by (simp add: steps_append s1 s2)
    have stfull: "steps (since_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
        (rii x @ map (roi (2::2)) o\<beta> @ map (roi (1::2)) o\<alpha>) = (o0 @ (o1 @ o2), M2)"
      unfolding riiTS
      by (simp only: append_Cons append_Nil steps_Cons Let_def prod.case s0 s\<beta>\<alpha>)
    have OUT: "out = o0 @ o1 @ o2" and MM: "M = M2"
      using st stfull by auto
    from since_op_r_step_TS[OF s0] have
      M0eq: "M0 = since_op_r proj I n ?obs' dn\<alpha> dn\<beta> v\<alpha> v\<beta>" and
      o0eq: "o0 = ts_out proj I obs ?obs' v\<alpha> v\<beta>
             @ [routput.Adv (since_settled_o proj I ?obs' n dn\<alpha> dn\<beta>
                             - since_settled_o proj I obs n dn\<alpha> dn\<beta>)]" and
      cl0: "claims_of o0 = since_settled_o proj I ?obs' n dn\<alpha> dn\<beta>
                           - since_settled_o proj I obs n dn\<alpha> dn\<beta>" by auto
    have wf': "wf_sincei_r I ?obs' ooov\<alpha> ooov\<beta> n v\<alpha> v\<beta>" by (rule wf_sincei_r_TS[OF wf refl extTS])
    from since_op_r_steps_beta[OF wf' vo\<beta> s1[unfolded M0eq] refl'] obtain v\<beta>2 where
      B1: "M1 = since_op_r proj I n ?obs' dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>) v\<alpha> v\<beta>2"
        "wf_sincei_r I ?obs' ooov\<alpha> (ooov\<beta> \<union> ?new\<beta>) n v\<alpha> v\<beta>2" and
      B2: "rvalid_outputs (since_settled_o proj I ?obs' n dn\<alpha> dn\<beta>) n o1" and
      B3: "{(v, k). routput.Val k v \<in> set o1}
         = since_emitted_o proj I ?obs' ooov\<alpha> (ooov\<beta> \<union> ?new\<beta>)
           - since_emitted_o proj I ?obs' ooov\<alpha> ooov\<beta>" and
      B4: "claims_of o1 = since_settled_o proj I ?obs' n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>)
         - since_settled_o proj I ?obs' n dn\<alpha> dn\<beta>" by blast
    from since_op_r_steps_alpha[OF B1(2) vo\<alpha> s2[unfolded B1(1)] refl'] obtain v\<alpha>2 where
      A1: "M2 = since_op_r proj I n ?obs' (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>) v\<alpha>2 v\<beta>2"
        "wf_sincei_r I ?obs' (ooov\<alpha> \<union> ?new\<alpha>) (ooov\<beta> \<union> ?new\<beta>) n v\<alpha>2 v\<beta>2" and
      A2: "rvalid_outputs (since_settled_o proj I ?obs' n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>)) n o2" and
      A3: "{(v, k). routput.Val k v \<in> set o2}
         = since_emitted_o proj I ?obs' (ooov\<alpha> \<union> ?new\<alpha>) (ooov\<beta> \<union> ?new\<beta>)
           - since_emitted_o proj I ?obs' ooov\<alpha> (ooov\<beta> \<union> ?new\<beta>)" and
      A4: "claims_of o2 = since_settled_o proj I ?obs' n (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>)
         - since_settled_o proj I ?obs' n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>)" by blast
    have smono: "since_settled_o proj I obs n dn\<alpha> dn\<beta> \<subseteq> since_settled_o proj I ?obs' n dn\<alpha> dn\<beta>"
      unfolding since_settled_o_rt[OF refl] since_settled_o_rt[OF refl']
      by (rule since_settled_rextends[OF extend_rt_rextends[OF extTS]])
    have sub1: "since_settled_o proj I ?obs' n dn\<alpha> dn\<beta>
              \<subseteq> since_settled_o proj I ?obs' n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>)"
      by (intro since_settled_o_mono) auto
    have sub2: "since_settled_o proj I ?obs' n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>)
              \<subseteq> since_settled_o proj I ?obs' n (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>)"
      by (intro since_settled_o_mono) auto
    have qm: "\<And>j k. tp_qualifies I obs j k \<Longrightarrow> tp_qualifies I ?obs' j k"
      using tp_qualifies_TS_mono[OF refl wfobs extTS] by blast
    have e0: "since_emitted_o proj I obs ooov\<alpha> ooov\<beta> \<subseteq> since_emitted_o proj I ?obs' ooov\<alpha> ooov\<beta>"
      by (rule since_emitted_o_obs_mono[OF qm])
    have e01: "since_emitted_o proj I ?obs' ooov\<alpha> ooov\<beta>
             \<subseteq> since_emitted_o proj I ?obs' ooov\<alpha> (ooov\<beta> \<union> ?new\<beta>)"
      by (intro since_emitted_o_mono) auto
    have e12: "since_emitted_o proj I ?obs' ooov\<alpha> (ooov\<beta> \<union> ?new\<beta>)
             \<subseteq> since_emitted_o proj I ?obs' (ooov\<alpha> \<union> ?new\<alpha>) (ooov\<beta> \<union> ?new\<beta>)"
      by (intro since_emitted_o_mono) auto
    have inv: "set v\<alpha> = ooov\<alpha>" "set v\<beta> = ooov\<beta>" and ln: "\<forall>(v, _) \<in> set v\<beta>. length v = n"
      using wf unfolding wf_sincei_r_def by auto
    show ?thesis
    proof (intro conjI)
      show "\<exists>v\<alpha>' v\<beta>'. M = since_op_r proj I n obs2 (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>) v\<alpha>' v\<beta>' \<and>
          wf_sincei_r I obs2 (ooov\<alpha> \<union> ?new\<alpha>) (ooov\<beta> \<union> ?new\<beta>) n v\<alpha>' v\<beta>'"
        using A1 MM obs2' by auto
      show "robs_reflects \<pi>' obs2" using refl' obs2' by simp
      have vo_ts: "rvalid_outputs (since_settled_o proj I obs n dn\<alpha> dn\<beta>) n
                     (ts_out proj I obs ?obs' v\<alpha> v\<beta>)"
        by (rule rvalid_outputs_all_Val_gen[OF ts_out_fresh[OF refl wfobs extTS ln]])
      have rd_ts: "rout_D (since_settled_o proj I obs n dn\<alpha> dn\<beta>) (ts_out proj I obs ?obs' v\<alpha> v\<beta>)
                 = since_settled_o proj I obs n dn\<alpha> dn\<beta>"
        unfolding rout_D_conv ts_out_claims by simp
      have vo_o0: "rvalid_outputs (since_settled_o proj I obs n dn\<alpha> dn\<beta>) n o0"
        unfolding o0eq rvalid_outputs_append_iff rd_ts using vo_ts by auto
      have rd0: "rout_D (since_settled_o proj I obs n dn\<alpha> dn\<beta>) o0
               = since_settled_o proj I ?obs' n dn\<alpha> dn\<beta>"
        unfolding rout_D_conv cl0 using smono by auto
      have rd1: "rout_D (since_settled_o proj I ?obs' n dn\<alpha> dn\<beta>) o1
               = since_settled_o proj I ?obs' n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>)"
        unfolding rout_D_conv B4 using sub1 by auto
      show "rvalid_outputs (since_settled_o proj I obs n dn\<alpha> dn\<beta>) n out"
        unfolding OUT rvalid_outputs_append_iff rd0 rd1 using vo_o0 B2 A2 by simp
      have o0set: "{(v, k). routput.Val k v \<in> set o0}
                 = since_emitted_o proj I ?obs' ooov\<alpha> ooov\<beta>
                   - since_emitted_o proj I obs ooov\<alpha> ooov\<beta>"
        unfolding o0eq val_set_append using ts_out_val_set[of proj I obs ?obs' v\<alpha> v\<beta>] inv by auto
      show "{(v, k). routput.Val k v \<in> set out}
          = since_emitted_o proj I obs2 (ooov\<alpha> \<union> ?new\<alpha>) (ooov\<beta> \<union> ?new\<beta>)
            - since_emitted_o proj I obs ooov\<alpha> ooov\<beta>"
        unfolding OUT val_set_append o0set B3 A3 obs2' using e0 e01 e12 by blast
      have "claims_of out = (since_settled_o proj I ?obs' n dn\<alpha> dn\<beta>
            - since_settled_o proj I obs n dn\<alpha> dn\<beta>)
            \<union> ((since_settled_o proj I ?obs' n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>)
                - since_settled_o proj I ?obs' n dn\<alpha> dn\<beta>)
            \<union> (since_settled_o proj I ?obs' n (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>)
               - since_settled_o proj I ?obs' n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>)))"
        unfolding OUT claims_of_append cl0 B4 A4 by simp
      also have "\<dots> = since_settled_o proj I ?obs' n (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>)
                     - since_settled_o proj I obs n dn\<alpha> dn\<beta>"
        using smono sub1 sub2 by blast
      finally show "claims_of out
          = since_settled_o proj I obs2 n (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>)
            - since_settled_o proj I obs n dn\<alpha> dn\<beta>" unfolding obs2' .
    qed
  qed
qed

subsection \<open>Output re-layout to the node's attribute list\<close>

text \<open>The operator works throughout in the \<beta>-child's tuple layout, but the node's own layout is
  \<open>fv_tra (Since \<alpha> I \<beta>) = sane_union (fv_tra \<alpha>) (fv_tra \<beta>)\<close>, a permutation of the \<beta> list under
  \<open>FV \<alpha> \<subseteq> FV \<beta>\<close>.  A generic wrapper applies the re-layout at the output boundary, so the operator
  and its capstones stay untouched; the wiring announces the image sets.\<close>

fun rout_map :: "('a list \<Rightarrow> 'a list) \<Rightarrow> 'a routput \<Rightarrow> 'a routput" where
  "rout_map f (routput.Val i v) = routput.Val i (f v)"
| "rout_map f (routput.Adv A) = routput.Adv (apfst f ` A)"

lemma claims_of_rout_map:
  "claims_of (map (rout_map f) out) = apfst f ` claims_of out"
  by (induct out rule: claims_of.induct) (auto simp: image_Un)

lemma val_set_rout_map:
  "{(w, i). routput.Val i w \<in> set (map (rout_map f) out)}
   = apfst f ` {(v, i). routput.Val i v \<in> set out}"
proof (intro set_eqI iffI)
  fix p :: "'a list \<times> nat"
  assume "p \<in> {(w, i). routput.Val i w \<in> set (map (rout_map f) out)}"
  then obtain w i where p: "p = (w, i)" and m: "routput.Val i w \<in> set (map (rout_map f) out)"
    by auto
  from m obtain z where z: "z \<in> set out" and rz: "rout_map f z = routput.Val i w" by auto
  obtain v where zv: "z = routput.Val i v" and wv: "w = f v"
    using rz by (cases z) auto
  show "p \<in> apfst f ` {(v, i). routput.Val i v \<in> set out}"
    using z zv unfolding p wv by (force simp: image_iff)
next
  fix p :: "'a list \<times> nat"
  assume "p \<in> apfst f ` {(v, i). routput.Val i v \<in> set out}"
  then obtain v i where p: "p = (f v, i)" and m: "routput.Val i v \<in> set out" by auto
  have "rout_map f (routput.Val i v) \<in> set (map (rout_map f) out)" using m by force
  then show "p \<in> {(w, i). routput.Val i w \<in> set (map (rout_map f) out)}"
    unfolding p by auto
qed

primcorec relayout_op :: "('a list \<Rightarrow> 'a list) \<Rightarrow> ('i, 'a routput) op \<Rightarrow> ('i, 'a routput) op" where
  "relayout_op f M = Op (\<lambda>x. (map (rout_map f) (fst (step M x)), relayout_op f (snd (step M x))))"

lemma relayout_op_step:
  assumes "step M x = (out, M')"
  shows "step (relayout_op f M) x = (map (rout_map f) out, relayout_op f M')"
  using assms unfolding relayout_op.simps by simp

lemma relayout_op_steps:
  "steps M xs = (out, M') \<Longrightarrow>
   steps (relayout_op f M) xs = (map (rout_map f) out, relayout_op f M')"
proof (induct xs arbitrary: M out M')
  case Nil
  then show ?case by simp
next
  case (Cons x xs)
  obtain o1 M1 where s1: "step M x = (o1, M1)" by (metis surj_pair)
  obtain o2 M2 where s2: "steps M1 xs = (o2, M2)" by (metis surj_pair)
  have dec: "steps M (x # xs) = (o1 @ o2, M2)"
    by (simp only: steps_Cons Let_def prod.case s1 s2)
  have OUT: "out = o1 @ o2" and MM: "M' = M2" using Cons.prems dec by auto
  have rs1: "step (relayout_op f M) x = (map (rout_map f) o1, relayout_op f M1)"
    by (rule relayout_op_step[OF s1])
  have rs2: "steps (relayout_op f M1) xs = (map (rout_map f) o2, relayout_op f M2)"
    by (rule Cons.hyps[OF s2])
  show ?case
    unfolding OUT MM by (simp only: steps_Cons Let_def prod.case rs1 rs2 map_append)
qed

lemma rvalid_outputs_rout_map:
  assumes injn: "\<And>u w. length u = n \<Longrightarrow> length w = n \<Longrightarrow> f u = f w \<Longrightarrow> u = w"
      and lenf: "\<And>u. length u = n \<Longrightarrow> length (f u) = n"
  shows "rvalid_outputs D n out \<Longrightarrow> \<forall>(u, k) \<in> D. length u = n \<Longrightarrow>
     (\<forall>A. routput.Adv A \<in> set out \<longrightarrow> (\<forall>(u, k) \<in> A. length u = n)) \<Longrightarrow>
     rvalid_outputs (apfst f ` D) n (map (rout_map f) out)"
proof (induct out arbitrary: D)
  case Nil
  show ?case by simp
next
  case (Cons z os)
  show ?case
  proof (cases z)
    case (Val i v)
    have hv: "(v, i) \<notin> D" and lv: "length v = n" and rec: "rvalid_outputs D n os"
      using Cons.prems(1) unfolding Val by auto
    have fresh: "(f v, i) \<notin> apfst f ` D"
    proof
      assume "(f v, i) \<in> apfst f ` D"
      then obtain u j where uj: "(u, j) \<in> D" and e: "(f v, i) = (f u, j)" by auto
      have lu: "length u = n" using Cons.prems(2) uj by auto
      have "v = u" using injn[OF lv lu] e by simp
      then show False using hv uj e by auto
    qed
    have IH: "rvalid_outputs (apfst f ` D) n (map (rout_map f) os)"
      using Cons.hyps[OF rec Cons.prems(2)] Cons.prems(3) by auto
    show ?thesis unfolding Val using fresh lenf[OF lv] IH by simp
  next
    case (Adv A)
    have dis: "A \<inter> D = {}" and rec: "rvalid_outputs (D \<union> A) n os"
      using Cons.prems(1) unfolding Adv by auto
    have Aar: "\<forall>(u, k) \<in> A. length u = n" using Cons.prems(3) unfolding Adv by auto
    have dis': "apfst f ` A \<inter> apfst f ` D = {}"
    proof (rule ccontr)
      assume "apfst f ` A \<inter> apfst f ` D \<noteq> {}"
      then obtain va ia vb ib where aA: "(va, ia) \<in> A" and bD: "(vb, ib) \<in> D"
        and e: "apfst f (va, ia) = apfst f (vb, ib)" by fastforce
      have la: "length va = n" and lb: "length vb = n" using Aar Cons.prems(2) aA bD by auto
      have "va = vb" "ia = ib" using injn[OF la lb] e by auto
      then show False using dis aA bD by auto
    qed
    have Dar': "\<forall>(u, k) \<in> D \<union> A. length u = n" using Cons.prems(2) Aar by auto
    have IH: "rvalid_outputs (apfst f ` (D \<union> A)) n (map (rout_map f) os)"
      using Cons.hyps[OF rec Dar'] Cons.prems(3) unfolding Adv by auto
    show ?thesis unfolding Adv using dis' IH by (simp add: image_Un)
  qed
qed

lemma since_emitted_arity:
  "\<forall>(u, k) \<in> v\<beta>. length u = n \<Longrightarrow> (w, i) \<in> since_emitted proj I tm v\<alpha> v\<beta> \<Longrightarrow> length w = n"
  unfolding since_emitted_def by auto

lemma perm_tuple_inj_on:
  assumes dB: "distinct B" and sAB: "set A = set B"
      and lu: "length u = length B" and lw: "length w = length B"
      and e: "perm_tuple B A u = perm_tuple B A w"
  shows "u = w"
proof (rule nth_equalityI)
  show "length u = length w" using lu lw by simp
  fix k assume kl: "k < length u"
  have pos: "\<forall>a \<in> set A. u ! index B a = w ! index B a"
    using e unfolding perm_tuple_def by (auto simp: map_eq_conv)
  have Bk: "B ! k \<in> set A" using sAB kl lu by simp
  have idx: "index B (B ! k) = k" using dB kl lu by (simp add: index_nth_id)
  show "u ! k = w ! k" using pos Bk idx by metis
qed

end
