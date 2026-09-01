theory NegTemporalAtomRefined
  imports NegTemporalRefined AntiJoinAtomRefined
begin

section \<open>The negated windows over an atomic killer\<close>

text \<open>The licence at a negated window admits the kill escape: a pair is settled once every
  candidate anchor's stretch contains a point where the record decides the negated child.  For
  a COMPOUND child the network cannot take it, because its verdict tokens carry no provenance.
  At an ATOMIC child every \<open>\<alpha>\<close>-verdict is a record decision, so the operator can evaluate the
  kill test against its own verdict log and claim the killed pairs.  These are the atomic-killer
  variants of the two negated window operators: the same verdicts, one more claim channel,
  chosen at compile time by @{text build_r} on the shape of the negated child.\<close>

subsection \<open>The kill sets, on both sides of the coupling\<close>

definition nkill_past ::
  "('a list \<Rightarrow> 'a list) \<Rightarrow> \<I> \<Rightarrow> (tp \<rightharpoonup> nat) \<Rightarrow> nat \<Rightarrow> ('a list \<times> nat) set
   \<Rightarrow> ('a list \<times> nat) set" where
  "nkill_past proj I tm n A\<alpha> = {(v, i). length v = n \<and> tm i \<noteq> None \<and>
     (\<forall>j. j \<le> i \<longrightarrow> \<not> tfail I tm i j \<longrightarrow> (\<exists>k \<in> {j<..i}. (proj v, k) \<in> A\<alpha>))}"

definition nkill_past_o ::
  "('a list \<Rightarrow> 'a list) \<Rightarrow> \<I> \<Rightarrow> obs_seq \<Rightarrow> nat \<Rightarrow> ('a list \<times> nat) set
   \<Rightarrow> ('a list \<times> nat) set" where
  "nkill_past_o proj I obs n A\<alpha> = {(v, i). length v = n \<and> obs_known obs i \<and>
     (\<forall>j. j \<le> i \<longrightarrow> \<not> ofail I obs i j \<longrightarrow> (\<exists>k \<in> {j<..i}. (proj v, k) \<in> A\<alpha>))}"

definition nkill_fut ::
  "('a list \<Rightarrow> 'a list) \<Rightarrow> \<I> \<Rightarrow> (tp \<rightharpoonup> nat) \<Rightarrow> nat \<Rightarrow> ('a list \<times> nat) set
   \<Rightarrow> ('a list \<times> nat) set" where
  "nkill_fut proj I tm n A\<alpha> = {(v, i). length v = n \<and> tm i \<noteq> None \<and>
     (\<forall>j. i \<le> j \<longrightarrow> \<not> tufail I tm i j \<longrightarrow> (\<exists>k \<in> {i..<j}. (proj v, k) \<in> A\<alpha>))}"

definition nkill_fut_o ::
  "('a list \<Rightarrow> 'a list) \<Rightarrow> \<I> \<Rightarrow> obs_seq \<Rightarrow> nat \<Rightarrow> ('a list \<times> nat) set
   \<Rightarrow> ('a list \<times> nat) set" where
  "nkill_fut_o proj I obs n A\<alpha> = {(v, i). length v = n \<and> obs_known obs i \<and>
     (\<forall>j. i \<le> j \<longrightarrow> \<not> oufail I obs i j \<longrightarrow> (\<exists>k \<in> {i..<j}. (proj v, k) \<in> A\<alpha>))}"

lemma nkill_past_o_rt:
  "robs_reflects \<pi> obs \<Longrightarrow> nkill_past_o proj I obs n A\<alpha> = nkill_past proj I (r\<tau> \<pi>) n A\<alpha>"
  unfolding nkill_past_o_def nkill_past_def by (simp add: obs_known_rt ofail_rt tfail_rt)

lemma nkill_fut_o_rt:
  "robs_reflects \<pi> obs \<Longrightarrow> nkill_fut_o proj I obs n A\<alpha> = nkill_fut proj I (r\<tau> \<pi>) n A\<alpha>"
  unfolding nkill_fut_o_def nkill_fut_def by (simp add: obs_known_rt oufail_rt tufail_rt)

lemma nkill_past_mono:
  "A\<alpha> \<subseteq> A\<alpha>' \<Longrightarrow> nkill_past proj I tm n A\<alpha> \<subseteq> nkill_past proj I tm n A\<alpha>'"
  unfolding nkill_past_def by fast

lemma nkill_past_o_mono:
  "A\<alpha> \<subseteq> A\<alpha>' \<Longrightarrow> nkill_past_o proj I obs n A\<alpha> \<subseteq> nkill_past_o proj I obs n A\<alpha>'"
  unfolding nkill_past_o_def by fast

lemma nkill_fut_mono:
  "A\<alpha> \<subseteq> A\<alpha>' \<Longrightarrow> nkill_fut proj I tm n A\<alpha> \<subseteq> nkill_fut proj I tm n A\<alpha>'"
  unfolding nkill_fut_def by fast

lemma nkill_fut_o_mono:
  "A\<alpha> \<subseteq> A\<alpha>' \<Longrightarrow> nkill_fut_o proj I obs n A\<alpha> \<subseteq> nkill_fut_o proj I obs n A\<alpha>'"
  unfolding nkill_fut_o_def by fast

lemma nkill_past_rextends:
  assumes e: "rextends \<pi>' \<pi>"
  shows "nkill_past proj I (r\<tau> \<pi>) n A\<alpha> \<subseteq> nkill_past proj I (r\<tau> \<pi>') n A\<alpha>"
proof
  fix p assume "p \<in> nkill_past proj I (r\<tau> \<pi>) n A\<alpha>"
  then obtain v i where p: "p = (v, i)" and lv: "length v = n" and ti: "r\<tau> \<pi> i \<noteq> None"
    and W: "\<forall>j. j \<le> i \<longrightarrow> \<not> tfail I (r\<tau> \<pi>) i j \<longrightarrow> (\<exists>k \<in> {j<..i}. (proj v, k) \<in> A\<alpha>)"
    unfolding nkill_past_def by (cases p) auto
  have W': "\<forall>j. j \<le> i \<longrightarrow> \<not> tfail I (r\<tau> \<pi>') i j \<longrightarrow> (\<exists>k \<in> {j<..i}. (proj v, k) \<in> A\<alpha>)"
  proof (intro allI impI)
    fix j assume ji: "j \<le> i" and nf': "\<not> tfail I (r\<tau> \<pi>') i j"
    have "\<not> ifail \<pi>' i j I" using nf' by (simp add: tfail_rt)
    then have "\<not> ifail \<pi> i j I" using ifail_rextends[OF e] by blast
    then have "\<not> tfail I (r\<tau> \<pi>) i j" by (simp add: tfail_rt)
    then show "\<exists>k \<in> {j<..i}. (proj v, k) \<in> A\<alpha>" using W ji by blast
  qed
  have ti': "r\<tau> \<pi>' i \<noteq> None" using ti e by (auto dest: rextends_r\<tau>)
  show "p \<in> nkill_past proj I (r\<tau> \<pi>') n A\<alpha>"
    unfolding nkill_past_def p using lv ti' W' by auto
qed

lemma nkill_fut_rextends:
  assumes e: "rextends \<pi>' \<pi>"
  shows "nkill_fut proj I (r\<tau> \<pi>) n A\<alpha> \<subseteq> nkill_fut proj I (r\<tau> \<pi>') n A\<alpha>"
proof
  fix p assume "p \<in> nkill_fut proj I (r\<tau> \<pi>) n A\<alpha>"
  then obtain v i where p: "p = (v, i)" and lv: "length v = n" and ti: "r\<tau> \<pi> i \<noteq> None"
    and W: "\<forall>j. i \<le> j \<longrightarrow> \<not> tufail I (r\<tau> \<pi>) i j \<longrightarrow> (\<exists>k \<in> {i..<j}. (proj v, k) \<in> A\<alpha>)"
    unfolding nkill_fut_def by (cases p) auto
  have W': "\<forall>j. i \<le> j \<longrightarrow> \<not> tufail I (r\<tau> \<pi>') i j \<longrightarrow> (\<exists>k \<in> {i..<j}. (proj v, k) \<in> A\<alpha>)"
  proof (intro allI impI)
    fix j assume ji: "i \<le> j" and nf': "\<not> tufail I (r\<tau> \<pi>') i j"
    have "\<not> ufail \<pi>' i j I" using nf' by (simp add: tufail_rt)
    then have "\<not> ufail \<pi> i j I" using ufail_rextends[OF e] by blast
    then have "\<not> tufail I (r\<tau> \<pi>) i j" by (simp add: tufail_rt)
    then show "\<exists>k \<in> {i..<j}. (proj v, k) \<in> A\<alpha>" using W ji by blast
  qed
  have ti': "r\<tau> \<pi>' i \<noteq> None" using ti e by (auto dest: rextends_r\<tau>)
  show "p \<in> nkill_fut proj I (r\<tau> \<pi>') n A\<alpha>"
    unfolding nkill_fut_def p using lv ti' W' by auto
qed

lemma nkill_past_arity: "(v, i) \<in> nkill_past proj I tm n A\<alpha> \<Longrightarrow> length v = n"
  by (auto simp: nkill_past_def)

lemma nkill_fut_arity: "(v, i) \<in> nkill_fut proj I tm n A\<alpha> \<Longrightarrow> length v = n"
  by (auto simp: nkill_fut_def)

subsection \<open>The kill test lists no point past the record\<close>

text \<open>The escape must stay position-bounded.  With @{term "mem 0 I"} the query point is its
  own unkilled candidate; without it, a point past the record has its predecessor (successor)
  as an undated candidate whose one-element stretch would need a verdict the log cannot hold.\<close>

lemma mem_left: "mem (left I) I"
  by transfer auto

lemma nkill_past_index_rlength:
  assumes k: "(v, i) \<in> nkill_past proj I (r\<tau> \<pi>) n A\<alpha>"
      and bnd: "\<forall>(a, m) \<in> A\<alpha>. m < rlength \<pi>"
  shows "i \<le> rlength \<pi>"
proof -
  have "r\<tau> \<pi> i \<noteq> None" using k unfolding nkill_past_def by auto
  then show ?thesis using r\<tau>_rlength by fastforce
qed

lemma nkill_fut_index_rlength:
  assumes k: "(v, i) \<in> nkill_fut proj I (r\<tau> \<pi>) n A\<alpha>"
      and bnd: "\<forall>(a, m) \<in> A\<alpha>. m < rlength \<pi>"
  shows "i \<le> rlength \<pi>"
proof -
  have "r\<tau> \<pi> i \<noteq> None" using k unfolding nkill_fut_def by auto
  then show ?thesis using r\<tau>_rlength by fastforce
qed

subsection \<open>The announced sets\<close>

definition nssn ::
  "('a list \<Rightarrow> 'a list) \<Rightarrow> \<I> \<Rightarrow> (tp \<rightharpoonup> nat) \<Rightarrow> nat \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set
   \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set" where
  "nssn proj I tm n dn\<alpha> dn\<beta> A\<alpha> = since_settled proj I tm n dn\<alpha> dn\<beta> \<union> nkill_past proj I tm n A\<alpha>"

definition nssn_o ::
  "('a list \<Rightarrow> 'a list) \<Rightarrow> \<I> \<Rightarrow> obs_seq \<Rightarrow> nat \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set
   \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set" where
  "nssn_o proj I obs n dn\<alpha> dn\<beta> A\<alpha> = since_settled_o proj I obs n dn\<alpha> dn\<beta> \<union> nkill_past_o proj I obs n A\<alpha>"

definition nusn ::
  "('a list \<Rightarrow> 'a list) \<Rightarrow> \<I> \<Rightarrow> (tp \<rightharpoonup> nat) \<Rightarrow> nat \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set
   \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set" where
  "nusn proj I tm n dn\<alpha> dn\<beta> A\<alpha> = until_settled proj I tm n dn\<alpha> dn\<beta> \<union> nkill_fut proj I tm n A\<alpha>"

definition nusn_o ::
  "('a list \<Rightarrow> 'a list) \<Rightarrow> \<I> \<Rightarrow> obs_seq \<Rightarrow> nat \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set
   \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set" where
  "nusn_o proj I obs n dn\<alpha> dn\<beta> A\<alpha> = until_settled_o proj I obs n dn\<alpha> dn\<beta> \<union> nkill_fut_o proj I obs n A\<alpha>"

lemma nssn_o_rt:
  "robs_reflects \<pi> obs \<Longrightarrow> nssn_o proj I obs n dn\<alpha> dn\<beta> A\<alpha> = nssn proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta> A\<alpha>"
  unfolding nssn_o_def nssn_def by (simp add: since_settled_o_rt nkill_past_o_rt)

lemma nusn_o_rt:
  "robs_reflects \<pi> obs \<Longrightarrow> nusn_o proj I obs n dn\<alpha> dn\<beta> A\<alpha> = nusn proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta> A\<alpha>"
  unfolding nusn_o_def nusn_def by (simp add: until_settled_o_rt nkill_fut_o_rt)

lemma nssn_o_mono:
  "dn\<alpha> \<subseteq> dn\<alpha>' \<Longrightarrow> dn\<beta> \<subseteq> dn\<beta>' \<Longrightarrow> A\<alpha> \<subseteq> A\<alpha>' \<Longrightarrow>
   nssn_o proj I obs n dn\<alpha> dn\<beta> A\<alpha> \<subseteq> nssn_o proj I obs n dn\<alpha>' dn\<beta>' A\<alpha>'"
  unfolding nssn_o_def
  using since_settled_o_mono[of dn\<alpha> dn\<alpha>' dn\<beta> dn\<beta>' proj I obs n]
        nkill_past_o_mono[of A\<alpha> A\<alpha>' proj I obs n] by blast

lemma nusn_o_mono:
  "dn\<alpha> \<subseteq> dn\<alpha>' \<Longrightarrow> dn\<beta> \<subseteq> dn\<beta>' \<Longrightarrow> A\<alpha> \<subseteq> A\<alpha>' \<Longrightarrow>
   nusn_o proj I obs n dn\<alpha> dn\<beta> A\<alpha> \<subseteq> nusn_o proj I obs n dn\<alpha>' dn\<beta>' A\<alpha>'"
  unfolding nusn_o_def
  using until_settled_o_mono[of dn\<alpha> dn\<alpha>' dn\<beta> dn\<beta>' proj I obs n]
        nkill_fut_o_mono[of A\<alpha> A\<alpha>' proj I obs n] by blast

lemma nssn_rextends:
  assumes e: "rextends \<pi>' \<pi>"
  shows "nssn proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta> A\<alpha> \<subseteq> nssn proj I (r\<tau> \<pi>') n dn\<alpha> dn\<beta> A\<alpha>"
  unfolding nssn_def
  using since_settled_rextends[OF e] nkill_past_rextends[OF e] by blast

lemma nusn_rextends:
  assumes e: "rextends \<pi>' \<pi>"
  shows "nusn proj I (r\<tau> \<pi>) n dn\<alpha> dn\<beta> A\<alpha> \<subseteq> nusn proj I (r\<tau> \<pi>') n dn\<alpha> dn\<beta> A\<alpha>"
  unfolding nusn_def
  using until_settled_rextends[OF e] nkill_fut_rextends[OF e] by blast

lemma nssn_arity: "(v, i) \<in> nssn proj I tm n dn\<alpha> dn\<beta> A\<alpha> \<Longrightarrow> length v = n"
  unfolding nssn_def using since_settled_arity nkill_past_arity by blast

lemma nusn_arity: "(v, i) \<in> nusn proj I tm n dn\<alpha> dn\<beta> A\<alpha> \<Longrightarrow> length v = n"
  unfolding nusn_def using until_settled_arity nkill_fut_arity by blast

lemma nssn_mono:
  "dn\<alpha> \<subseteq> dn\<alpha>' \<Longrightarrow> dn\<beta> \<subseteq> dn\<beta>' \<Longrightarrow> A\<alpha> \<subseteq> A\<alpha>' \<Longrightarrow>
   nssn proj I tm n dn\<alpha> dn\<beta> A\<alpha> \<subseteq> nssn proj I tm n dn\<alpha>' dn\<beta>' A\<alpha>'"
  unfolding nssn_def
  using since_settled_mono_dn[of dn\<alpha> dn\<alpha>' dn\<beta> dn\<beta>' proj I tm n]
        nkill_past_mono[of A\<alpha> A\<alpha>' proj I tm n] by blast

lemma nusn_mono:
  "dn\<alpha> \<subseteq> dn\<alpha>' \<Longrightarrow> dn\<beta> \<subseteq> dn\<beta>' \<Longrightarrow> A\<alpha> \<subseteq> A\<alpha>' \<Longrightarrow>
   nusn proj I tm n dn\<alpha> dn\<beta> A\<alpha> \<subseteq> nusn proj I tm n dn\<alpha>' dn\<beta>' A\<alpha>'"
  unfolding nusn_def
  using until_settled_mono_dn[of dn\<alpha> dn\<alpha>' dn\<beta> dn\<beta>' proj I tm n]
        nkill_fut_mono[of A\<alpha> A\<alpha>' proj I tm n] by blast

subsection \<open>The operators\<close>

primcorec negsince_atom_op_r ::
  "('a list \<Rightarrow> 'a list) \<Rightarrow> \<I> \<Rightarrow> nat \<Rightarrow> obs_seq \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set \<Rightarrow>
   ('a list \<times> nat) list \<Rightarrow> ('a list \<times> nat) list \<Rightarrow> 'a rbinary_operator" where
  "negsince_atom_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta> = Op (\<lambda>y. case y of
     rinput.Val k j v \<Rightarrow>
       (if k = 1
        then (emit_delta (negsince_emitted_o proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>))
                (negsince_emitted_o proj I obs dn\<alpha> (set ((v, j) # v\<alpha>)) (set v\<beta>))
              @ [routput.Adv (nssn_o proj I obs n dn\<alpha> dn\<beta> (set ((v, j) # v\<alpha>))
                              - nssn_o proj I obs n dn\<alpha> dn\<beta> (set v\<alpha>))],
              negsince_atom_op_r proj I n obs dn\<alpha> dn\<beta> ((v, j) # v\<alpha>) v\<beta>)
        else (emit_delta (negsince_emitted_o proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>))
                (negsince_emitted_o proj I obs dn\<alpha> (set v\<alpha>) (set ((v, j) # v\<beta>))),
              negsince_atom_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> ((v, j) # v\<beta>)))
   | rinput.Adv k A \<Rightarrow>
       (if k = 1
        then (emit_delta (negsince_emitted_o proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>))
                (negsince_emitted_o proj I obs (dn\<alpha> \<union> A) (set v\<alpha>) (set v\<beta>))
              @ [routput.Adv (nssn_o proj I obs n (dn\<alpha> \<union> A) dn\<beta> (set v\<alpha>)
                              - nssn_o proj I obs n dn\<alpha> dn\<beta> (set v\<alpha>))],
              negsince_atom_op_r proj I n obs (dn\<alpha> \<union> A) dn\<beta> v\<alpha> v\<beta>)
        else ([routput.Adv (nssn_o proj I obs n dn\<alpha> (dn\<beta> \<union> A) (set v\<alpha>)
                            - nssn_o proj I obs n dn\<alpha> dn\<beta> (set v\<alpha>))],
              negsince_atom_op_r proj I n obs dn\<alpha> (dn\<beta> \<union> A) v\<alpha> v\<beta>))
   | rinput.TS i t \<Rightarrow>
       (let obs' = insert_into_obsseq i t obs
        in (emit_delta (negsince_emitted_o proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>))
              (negsince_emitted_o proj I obs' dn\<alpha> (set v\<alpha>) (set v\<beta>))
              @ [routput.Adv (nssn_o proj I obs' n dn\<alpha> dn\<beta> (set v\<alpha>)
                              - nssn_o proj I obs n dn\<alpha> dn\<beta> (set v\<alpha>))],
            negsince_atom_op_r proj I n obs' dn\<alpha> dn\<beta> v\<alpha> v\<beta>)))"

primcorec neguntil_atom_op_r ::
  "('a list \<Rightarrow> 'a list) \<Rightarrow> \<I> \<Rightarrow> nat \<Rightarrow> obs_seq \<Rightarrow> ('a list \<times> nat) set \<Rightarrow> ('a list \<times> nat) set \<Rightarrow>
   ('a list \<times> nat) list \<Rightarrow> ('a list \<times> nat) list \<Rightarrow> 'a rbinary_operator" where
  "neguntil_atom_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta> = Op (\<lambda>y. case y of
     rinput.Val k j v \<Rightarrow>
       (if k = 1
        then (emit_delta (neguntil_emitted_o proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>))
                (neguntil_emitted_o proj I obs dn\<alpha> (set ((v, j) # v\<alpha>)) (set v\<beta>))
              @ [routput.Adv (nusn_o proj I obs n dn\<alpha> dn\<beta> (set ((v, j) # v\<alpha>))
                              - nusn_o proj I obs n dn\<alpha> dn\<beta> (set v\<alpha>))],
              neguntil_atom_op_r proj I n obs dn\<alpha> dn\<beta> ((v, j) # v\<alpha>) v\<beta>)
        else (emit_delta (neguntil_emitted_o proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>))
                (neguntil_emitted_o proj I obs dn\<alpha> (set v\<alpha>) (set ((v, j) # v\<beta>))),
              neguntil_atom_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> ((v, j) # v\<beta>)))
   | rinput.Adv k A \<Rightarrow>
       (if k = 1
        then (emit_delta (neguntil_emitted_o proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>))
                (neguntil_emitted_o proj I obs (dn\<alpha> \<union> A) (set v\<alpha>) (set v\<beta>))
              @ [routput.Adv (nusn_o proj I obs n (dn\<alpha> \<union> A) dn\<beta> (set v\<alpha>)
                              - nusn_o proj I obs n dn\<alpha> dn\<beta> (set v\<alpha>))],
              neguntil_atom_op_r proj I n obs (dn\<alpha> \<union> A) dn\<beta> v\<alpha> v\<beta>)
        else ([routput.Adv (nusn_o proj I obs n dn\<alpha> (dn\<beta> \<union> A) (set v\<alpha>)
                            - nusn_o proj I obs n dn\<alpha> dn\<beta> (set v\<alpha>))],
              neguntil_atom_op_r proj I n obs dn\<alpha> (dn\<beta> \<union> A) v\<alpha> v\<beta>))
   | rinput.TS i t \<Rightarrow>
       (let obs' = insert_into_obsseq i t obs
        in (emit_delta (neguntil_emitted_o proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>))
              (neguntil_emitted_o proj I obs' dn\<alpha> (set v\<alpha>) (set v\<beta>))
              @ [routput.Adv (nusn_o proj I obs' n dn\<alpha> dn\<beta> (set v\<alpha>)
                              - nusn_o proj I obs n dn\<alpha> dn\<beta> (set v\<alpha>))],
            neguntil_atom_op_r proj I n obs' dn\<alpha> dn\<beta> v\<alpha> v\<beta>)))"

subsection \<open>Single-token step lemmas\<close>

lemma negsince_atom_op_r_step_Vala:
  assumes "step (negsince_atom_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rinput.Val 1 j v) = (out, M)"
  shows "out = emit_delta (negsince_emitted_o proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>))
                 (negsince_emitted_o proj I obs dn\<alpha> (set ((v, j) # v\<alpha>)) (set v\<beta>))
               @ [routput.Adv (nssn_o proj I obs n dn\<alpha> dn\<beta> (set ((v, j) # v\<alpha>))
                               - nssn_o proj I obs n dn\<alpha> dn\<beta> (set v\<alpha>))] \<and>
    M = negsince_atom_op_r proj I n obs dn\<alpha> dn\<beta> ((v, j) # v\<alpha>) v\<beta> \<and>
    claims_of out = nssn_o proj I obs n dn\<alpha> dn\<beta> (set ((v, j) # v\<alpha>))
                    - nssn_o proj I obs n dn\<alpha> dn\<beta> (set v\<alpha>)"
proof -
  have peq: "out = emit_delta (negsince_emitted_o proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>))
                 (negsince_emitted_o proj I obs dn\<alpha> (set ((v, j) # v\<alpha>)) (set v\<beta>))
               @ [routput.Adv (nssn_o proj I obs n dn\<alpha> dn\<beta> (set ((v, j) # v\<alpha>))
                               - nssn_o proj I obs n dn\<alpha> dn\<beta> (set v\<alpha>))] \<and>
        M = negsince_atom_op_r proj I n obs dn\<alpha> dn\<beta> ((v, j) # v\<alpha>) v\<beta>"
    using assms unfolding negsince_atom_op_r.simps rinput.case by auto
  have "claims_of out = nssn_o proj I obs n dn\<alpha> dn\<beta> (set ((v, j) # v\<alpha>))
                    - nssn_o proj I obs n dn\<alpha> dn\<beta> (set v\<alpha>)"
    unfolding conjunct1[OF peq] claims_of_append emit_delta_claims by simp
  with peq show ?thesis by simp
qed

lemma negsince_atom_op_r_step_Valb:
  assumes "step (negsince_atom_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rinput.Val 2 j v) = (out, M)"
  shows "out = emit_delta (negsince_emitted_o proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>))
                 (negsince_emitted_o proj I obs dn\<alpha> (set v\<alpha>) (set ((v, j) # v\<beta>))) \<and>
    M = negsince_atom_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> ((v, j) # v\<beta>) \<and> claims_of out = {}"
proof -
  have "out = emit_delta (negsince_emitted_o proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>))
                 (negsince_emitted_o proj I obs dn\<alpha> (set v\<alpha>) (set ((v, j) # v\<beta>))) \<and>
        M = negsince_atom_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> ((v, j) # v\<beta>)"
    using assms unfolding negsince_atom_op_r.simps rinput.case by auto
  then show ?thesis by (auto simp: emit_delta_claims)
qed

lemma negsince_atom_op_r_step_Adva:
  assumes "step (negsince_atom_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rinput.Adv 1 A) = (out, M)"
  shows "M = negsince_atom_op_r proj I n obs (dn\<alpha> \<union> A) dn\<beta> v\<alpha> v\<beta> \<and>
    out = emit_delta (negsince_emitted_o proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>))
            (negsince_emitted_o proj I obs (dn\<alpha> \<union> A) (set v\<alpha>) (set v\<beta>))
          @ [routput.Adv (nssn_o proj I obs n (dn\<alpha> \<union> A) dn\<beta> (set v\<alpha>)
                          - nssn_o proj I obs n dn\<alpha> dn\<beta> (set v\<alpha>))] \<and>
    claims_of out = nssn_o proj I obs n (dn\<alpha> \<union> A) dn\<beta> (set v\<alpha>)
                    - nssn_o proj I obs n dn\<alpha> dn\<beta> (set v\<alpha>)"
proof -
  have peq: "out = emit_delta (negsince_emitted_o proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>))
            (negsince_emitted_o proj I obs (dn\<alpha> \<union> A) (set v\<alpha>) (set v\<beta>))
          @ [routput.Adv (nssn_o proj I obs n (dn\<alpha> \<union> A) dn\<beta> (set v\<alpha>)
                          - nssn_o proj I obs n dn\<alpha> dn\<beta> (set v\<alpha>))] \<and>
        M = negsince_atom_op_r proj I n obs (dn\<alpha> \<union> A) dn\<beta> v\<alpha> v\<beta>"
    using assms unfolding negsince_atom_op_r.simps rinput.case by auto
  have "claims_of out = nssn_o proj I obs n (dn\<alpha> \<union> A) dn\<beta> (set v\<alpha>)
                    - nssn_o proj I obs n dn\<alpha> dn\<beta> (set v\<alpha>)"
    unfolding conjunct1[OF peq] claims_of_append emit_delta_claims by simp
  with peq show ?thesis by simp
qed

lemma negsince_atom_op_r_step_Advb:
  assumes "step (negsince_atom_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rinput.Adv 2 A) = (out, M)"
  shows "M = negsince_atom_op_r proj I n obs dn\<alpha> (dn\<beta> \<union> A) v\<alpha> v\<beta> \<and>
    out = [routput.Adv (nssn_o proj I obs n dn\<alpha> (dn\<beta> \<union> A) (set v\<alpha>)
                        - nssn_o proj I obs n dn\<alpha> dn\<beta> (set v\<alpha>))] \<and>
    claims_of out = nssn_o proj I obs n dn\<alpha> (dn\<beta> \<union> A) (set v\<alpha>)
                    - nssn_o proj I obs n dn\<alpha> dn\<beta> (set v\<alpha>)"
proof -
  have "out = [routput.Adv (nssn_o proj I obs n dn\<alpha> (dn\<beta> \<union> A) (set v\<alpha>)
                            - nssn_o proj I obs n dn\<alpha> dn\<beta> (set v\<alpha>))] \<and>
        M = negsince_atom_op_r proj I n obs dn\<alpha> (dn\<beta> \<union> A) v\<alpha> v\<beta>"
    using assms unfolding negsince_atom_op_r.simps rinput.case by auto
  then show ?thesis by simp
qed

lemma negsince_atom_op_r_step_TS:
  assumes "step (negsince_atom_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rinput.TS i t) = (out, M)"
  shows "M = negsince_atom_op_r proj I n (insert_into_obsseq i t obs) dn\<alpha> dn\<beta> v\<alpha> v\<beta> \<and>
    out = emit_delta (negsince_emitted_o proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>))
            (negsince_emitted_o proj I (insert_into_obsseq i t obs) dn\<alpha> (set v\<alpha>) (set v\<beta>))
          @ [routput.Adv (nssn_o proj I (insert_into_obsseq i t obs) n dn\<alpha> dn\<beta> (set v\<alpha>)
                          - nssn_o proj I obs n dn\<alpha> dn\<beta> (set v\<alpha>))] \<and>
    claims_of out = nssn_o proj I (insert_into_obsseq i t obs) n dn\<alpha> dn\<beta> (set v\<alpha>)
                    - nssn_o proj I obs n dn\<alpha> dn\<beta> (set v\<alpha>)"
proof -
  have peq: "out = emit_delta (negsince_emitted_o proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>))
            (negsince_emitted_o proj I (insert_into_obsseq i t obs) dn\<alpha> (set v\<alpha>) (set v\<beta>))
          @ [routput.Adv (nssn_o proj I (insert_into_obsseq i t obs) n dn\<alpha> dn\<beta> (set v\<alpha>)
                          - nssn_o proj I obs n dn\<alpha> dn\<beta> (set v\<alpha>))] \<and>
        M = negsince_atom_op_r proj I n (insert_into_obsseq i t obs) dn\<alpha> dn\<beta> v\<alpha> v\<beta>"
    using assms unfolding negsince_atom_op_r.simps rinput.case Let_def by auto
  have "claims_of out = nssn_o proj I (insert_into_obsseq i t obs) n dn\<alpha> dn\<beta> (set v\<alpha>)
                    - nssn_o proj I obs n dn\<alpha> dn\<beta> (set v\<alpha>)"
    unfolding conjunct1[OF peq] claims_of_append emit_delta_claims by simp
  with peq show ?thesis by simp
qed

lemma neguntil_atom_op_r_step_Vala:
  assumes "step (neguntil_atom_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rinput.Val 1 j v) = (out, M)"
  shows "out = emit_delta (neguntil_emitted_o proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>))
                 (neguntil_emitted_o proj I obs dn\<alpha> (set ((v, j) # v\<alpha>)) (set v\<beta>))
               @ [routput.Adv (nusn_o proj I obs n dn\<alpha> dn\<beta> (set ((v, j) # v\<alpha>))
                               - nusn_o proj I obs n dn\<alpha> dn\<beta> (set v\<alpha>))] \<and>
    M = neguntil_atom_op_r proj I n obs dn\<alpha> dn\<beta> ((v, j) # v\<alpha>) v\<beta> \<and>
    claims_of out = nusn_o proj I obs n dn\<alpha> dn\<beta> (set ((v, j) # v\<alpha>))
                    - nusn_o proj I obs n dn\<alpha> dn\<beta> (set v\<alpha>)"
proof -
  have peq: "out = emit_delta (neguntil_emitted_o proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>))
                 (neguntil_emitted_o proj I obs dn\<alpha> (set ((v, j) # v\<alpha>)) (set v\<beta>))
               @ [routput.Adv (nusn_o proj I obs n dn\<alpha> dn\<beta> (set ((v, j) # v\<alpha>))
                               - nusn_o proj I obs n dn\<alpha> dn\<beta> (set v\<alpha>))] \<and>
        M = neguntil_atom_op_r proj I n obs dn\<alpha> dn\<beta> ((v, j) # v\<alpha>) v\<beta>"
    using assms unfolding neguntil_atom_op_r.simps rinput.case by auto
  have "claims_of out = nusn_o proj I obs n dn\<alpha> dn\<beta> (set ((v, j) # v\<alpha>))
                    - nusn_o proj I obs n dn\<alpha> dn\<beta> (set v\<alpha>)"
    unfolding conjunct1[OF peq] claims_of_append emit_delta_claims by simp
  with peq show ?thesis by simp
qed

lemma neguntil_atom_op_r_step_Valb:
  assumes "step (neguntil_atom_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rinput.Val 2 j v) = (out, M)"
  shows "out = emit_delta (neguntil_emitted_o proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>))
                 (neguntil_emitted_o proj I obs dn\<alpha> (set v\<alpha>) (set ((v, j) # v\<beta>))) \<and>
    M = neguntil_atom_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> ((v, j) # v\<beta>) \<and> claims_of out = {}"
proof -
  have "out = emit_delta (neguntil_emitted_o proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>))
                 (neguntil_emitted_o proj I obs dn\<alpha> (set v\<alpha>) (set ((v, j) # v\<beta>))) \<and>
        M = neguntil_atom_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> ((v, j) # v\<beta>)"
    using assms unfolding neguntil_atom_op_r.simps rinput.case by auto
  then show ?thesis by (auto simp: emit_delta_claims)
qed

lemma neguntil_atom_op_r_step_Adva:
  assumes "step (neguntil_atom_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rinput.Adv 1 A) = (out, M)"
  shows "M = neguntil_atom_op_r proj I n obs (dn\<alpha> \<union> A) dn\<beta> v\<alpha> v\<beta> \<and>
    out = emit_delta (neguntil_emitted_o proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>))
            (neguntil_emitted_o proj I obs (dn\<alpha> \<union> A) (set v\<alpha>) (set v\<beta>))
          @ [routput.Adv (nusn_o proj I obs n (dn\<alpha> \<union> A) dn\<beta> (set v\<alpha>)
                          - nusn_o proj I obs n dn\<alpha> dn\<beta> (set v\<alpha>))] \<and>
    claims_of out = nusn_o proj I obs n (dn\<alpha> \<union> A) dn\<beta> (set v\<alpha>)
                    - nusn_o proj I obs n dn\<alpha> dn\<beta> (set v\<alpha>)"
proof -
  have peq: "out = emit_delta (neguntil_emitted_o proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>))
            (neguntil_emitted_o proj I obs (dn\<alpha> \<union> A) (set v\<alpha>) (set v\<beta>))
          @ [routput.Adv (nusn_o proj I obs n (dn\<alpha> \<union> A) dn\<beta> (set v\<alpha>)
                          - nusn_o proj I obs n dn\<alpha> dn\<beta> (set v\<alpha>))] \<and>
        M = neguntil_atom_op_r proj I n obs (dn\<alpha> \<union> A) dn\<beta> v\<alpha> v\<beta>"
    using assms unfolding neguntil_atom_op_r.simps rinput.case by auto
  have "claims_of out = nusn_o proj I obs n (dn\<alpha> \<union> A) dn\<beta> (set v\<alpha>)
                    - nusn_o proj I obs n dn\<alpha> dn\<beta> (set v\<alpha>)"
    unfolding conjunct1[OF peq] claims_of_append emit_delta_claims by simp
  with peq show ?thesis by simp
qed

lemma neguntil_atom_op_r_step_Advb:
  assumes "step (neguntil_atom_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rinput.Adv 2 A) = (out, M)"
  shows "M = neguntil_atom_op_r proj I n obs dn\<alpha> (dn\<beta> \<union> A) v\<alpha> v\<beta> \<and>
    out = [routput.Adv (nusn_o proj I obs n dn\<alpha> (dn\<beta> \<union> A) (set v\<alpha>)
                        - nusn_o proj I obs n dn\<alpha> dn\<beta> (set v\<alpha>))] \<and>
    claims_of out = nusn_o proj I obs n dn\<alpha> (dn\<beta> \<union> A) (set v\<alpha>)
                    - nusn_o proj I obs n dn\<alpha> dn\<beta> (set v\<alpha>)"
proof -
  have "out = [routput.Adv (nusn_o proj I obs n dn\<alpha> (dn\<beta> \<union> A) (set v\<alpha>)
                            - nusn_o proj I obs n dn\<alpha> dn\<beta> (set v\<alpha>))] \<and>
        M = neguntil_atom_op_r proj I n obs dn\<alpha> (dn\<beta> \<union> A) v\<alpha> v\<beta>"
    using assms unfolding neguntil_atom_op_r.simps rinput.case by auto
  then show ?thesis by simp
qed

lemma neguntil_atom_op_r_step_TS:
  assumes "step (neguntil_atom_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rinput.TS i t) = (out, M)"
  shows "M = neguntil_atom_op_r proj I n (insert_into_obsseq i t obs) dn\<alpha> dn\<beta> v\<alpha> v\<beta> \<and>
    out = emit_delta (neguntil_emitted_o proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>))
            (neguntil_emitted_o proj I (insert_into_obsseq i t obs) dn\<alpha> (set v\<alpha>) (set v\<beta>))
          @ [routput.Adv (nusn_o proj I (insert_into_obsseq i t obs) n dn\<alpha> dn\<beta> (set v\<alpha>)
                          - nusn_o proj I obs n dn\<alpha> dn\<beta> (set v\<alpha>))] \<and>
    claims_of out = nusn_o proj I (insert_into_obsseq i t obs) n dn\<alpha> dn\<beta> (set v\<alpha>)
                    - nusn_o proj I obs n dn\<alpha> dn\<beta> (set v\<alpha>)"
proof -
  have peq: "out = emit_delta (neguntil_emitted_o proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>))
            (neguntil_emitted_o proj I (insert_into_obsseq i t obs) dn\<alpha> (set v\<alpha>) (set v\<beta>))
          @ [routput.Adv (nusn_o proj I (insert_into_obsseq i t obs) n dn\<alpha> dn\<beta> (set v\<alpha>)
                          - nusn_o proj I obs n dn\<alpha> dn\<beta> (set v\<alpha>))] \<and>
        M = neguntil_atom_op_r proj I n (insert_into_obsseq i t obs) dn\<alpha> dn\<beta> v\<alpha> v\<beta>"
    using assms unfolding neguntil_atom_op_r.simps rinput.case Let_def by auto
  have "claims_of out = nusn_o proj I (insert_into_obsseq i t obs) n dn\<alpha> dn\<beta> (set v\<alpha>)
                    - nusn_o proj I obs n dn\<alpha> dn\<beta> (set v\<alpha>)"
    unfolding conjunct1[OF peq] claims_of_append emit_delta_claims by simp
  with peq show ?thesis by simp
qed

subsection \<open>Freshness of the emitted verdicts against the widened settled sets\<close>

text \<open>Each verdict emission carries a witness whose kill chain is verdict-free, and the witness
  is a window candidate by qualification, so the same pair cannot be killed: the kill at that
  candidate would demand a chain verdict the emission has just denied.\<close>

lemma negsince_beta_fresh_a:
  assumes bnd: "pbnd dn\<alpha>" and hv: "(v, j) \<notin> dn\<beta>" and lv: "length v = n"
      and refl: "robs_reflects \<pi> obs"
  shows "\<forall>z \<in> set (emit_delta (negsince_emitted_o proj I obs dn\<alpha> v\<alpha> (set v\<beta>))
                    (negsince_emitted_o proj I obs dn\<alpha> v\<alpha> (set ((v, j) # v\<beta>)))).
      \<exists>i' w. z = routput.Val i' w \<and> (w, i') \<notin> nssn_o proj I obs n dn\<alpha> dn\<beta> v\<alpha> \<and> length w = n"
proof
  fix z assume zin: "z \<in> set (emit_delta (negsince_emitted_o proj I obs dn\<alpha> v\<alpha> (set v\<beta>))
                    (negsince_emitted_o proj I obs dn\<alpha> v\<alpha> (set ((v, j) # v\<beta>))))"
  obtain N where N: "\<forall>(a, k) \<in> dn\<alpha>. k < N" using bnd unfolding pbnd_def by blast
  have fin: "finite (negsince_emitted_o proj I obs dn\<alpha> v\<alpha> (set ((v, j) # v\<beta>))
                     - negsince_emitted_o proj I obs dn\<alpha> v\<alpha> (set v\<beta>))"
    by (rule finite_subset[OF Diff_subset negsince_emitted_o_finite[OF N]])
  from emit_delta_val_mem[OF fin zin] obtain w i' where z: "z = routput.Val i' w"
    and mem: "(w, i') \<in> negsince_emitted_o proj I obs dn\<alpha> v\<alpha> (set ((v, j) # v\<beta>))"
    and old: "(w, i') \<notin> negsince_emitted_o proj I obs dn\<alpha> v\<alpha> (set v\<beta>)" .
  have mem': "(w, i') \<in> negsince_emitted_o proj I obs dn\<alpha> v\<alpha> (insert (v, j) (set v\<beta>))"
    using mem by simp
  have del: "(w, i') \<in> {(v, i) | i. j \<le> i \<and> tp_qualifies I obs j i \<and>
       (\<forall>k \<in> {j<..i}. (proj v, k) \<in> dn\<alpha> \<and> (proj v, k) \<notin> v\<alpha>)}"
    using mem'[unfolded negsince_emitted_o_beta_insert] old by blast
  have wv: "w = v" and ji: "j \<le> i'" and q: "tp_qualifies I obs j i'"
    and ch: "\<forall>k \<in> {j<..i'}. (proj w, k) \<in> dn\<alpha> \<and> (proj w, k) \<notin> v\<alpha>" using del by auto
  have nf: "\<not> ofail I obs i' j" by (rule tp_qualifies_not_ofail[OF refl q])
  have "(w, i') \<notin> nssn_o proj I obs n dn\<alpha> dn\<beta> v\<alpha>"
  proof
    assume "(w, i') \<in> nssn_o proj I obs n dn\<alpha> dn\<beta> v\<alpha>"
    then consider "(w, i') \<in> since_settled_o proj I obs n dn\<alpha> dn\<beta>"
      | "(w, i') \<in> nkill_past_o proj I obs n v\<alpha>" unfolding nssn_o_def by blast
    then show False
    proof cases
      case 1
      then have "(w, j) \<in> dn\<beta>" using ji nf unfolding since_settled_o_def by auto
      then show False using hv wv by simp
    next
      case 2
      then have "\<exists>k \<in> {j<..i'}. (proj w, k) \<in> v\<alpha>"
        using ji nf unfolding nkill_past_o_def by auto
      then show False using ch by auto
    qed
  qed
  then show "\<exists>i'' w'. z = routput.Val i'' w' \<and>
      (w', i'') \<notin> nssn_o proj I obs n dn\<alpha> dn\<beta> v\<alpha> \<and> length w' = n"
    using z wv lv by blast
qed

lemma negsince_adva_fresh_a:
  assumes bnd: "pbnd (dn\<alpha> \<union> A)" and fr: "A \<inter> dn\<alpha> = {}"
      and ln: "\<forall>(w, k) \<in> set v\<beta>. length w = n"
      and refl: "robs_reflects \<pi> obs"
  shows "\<forall>z \<in> set (emit_delta (negsince_emitted_o proj I obs dn\<alpha> v\<alpha> (set v\<beta>))
                    (negsince_emitted_o proj I obs (dn\<alpha> \<union> A) v\<alpha> (set v\<beta>))).
      \<exists>i' w. z = routput.Val i' w \<and> (w, i') \<notin> nssn_o proj I obs n dn\<alpha> dn\<beta> v\<alpha> \<and> length w = n"
proof
  fix z assume zin: "z \<in> set (emit_delta (negsince_emitted_o proj I obs dn\<alpha> v\<alpha> (set v\<beta>))
                    (negsince_emitted_o proj I obs (dn\<alpha> \<union> A) v\<alpha> (set v\<beta>)))"
  obtain N where N: "\<forall>(a, k) \<in> dn\<alpha> \<union> A. k < N" using bnd unfolding pbnd_def by blast
  have fin: "finite (negsince_emitted_o proj I obs (dn\<alpha> \<union> A) v\<alpha> (set v\<beta>)
                     - negsince_emitted_o proj I obs dn\<alpha> v\<alpha> (set v\<beta>))"
    by (rule finite_subset[OF Diff_subset negsince_emitted_o_finite[OF N]])
  from emit_delta_val_mem[OF fin zin] obtain w i' where z: "z = routput.Val i' w"
    and mem: "(w, i') \<in> negsince_emitted_o proj I obs (dn\<alpha> \<union> A) v\<alpha> (set v\<beta>)"
    and old: "(w, i') \<notin> negsince_emitted_o proj I obs dn\<alpha> v\<alpha> (set v\<beta>)" .
  from mem obtain j where ji: "j \<le> i'" and q: "tp_qualifies I obs j i'"
    and wit: "(w, j) \<in> set v\<beta>"
    and ch: "\<forall>k \<in> {j<..i'}. (proj w, k) \<in> dn\<alpha> \<union> A \<and> (proj w, k) \<notin> v\<alpha>"
    unfolding negsince_emitted_o_def by blast
  have lw: "length w = n" using wit ln by auto
  have nf: "\<not> ofail I obs i' j" by (rule tp_qualifies_not_ofail[OF refl q])
  have "(w, i') \<notin> nssn_o proj I obs n dn\<alpha> dn\<beta> v\<alpha>"
  proof
    assume "(w, i') \<in> nssn_o proj I obs n dn\<alpha> dn\<beta> v\<alpha>"
    then consider "(w, i') \<in> since_settled_o proj I obs n dn\<alpha> dn\<beta>"
      | "(w, i') \<in> nkill_past_o proj I obs n v\<alpha>" unfolding nssn_o_def by blast
    then show False
    proof cases
      case 1
      have "\<not> (\<forall>k \<in> {j<..i'}. (proj w, k) \<in> dn\<alpha> \<and> (proj w, k) \<notin> v\<alpha>)"
      proof
        assume "\<forall>k \<in> {j<..i'}. (proj w, k) \<in> dn\<alpha> \<and> (proj w, k) \<notin> v\<alpha>"
        then have "(w, i') \<in> negsince_emitted_o proj I obs dn\<alpha> v\<alpha> (set v\<beta>)"
          unfolding negsince_emitted_o_def using ji q wit by blast
        then show False using old by simp
      qed
      then obtain k where kw: "k \<in> {j<..i'}"
        and knot: "\<not> ((proj w, k) \<in> dn\<alpha> \<and> (proj w, k) \<notin> v\<alpha>)" by blast
      have kd: "(proj w, k) \<notin> dn\<alpha>" using ch kw knot by auto
      have "\<forall>m \<in> {j<..i'}. (proj w, m) \<in> dn\<alpha>"
        using 1 ji nf unfolding since_settled_o_def by auto
      then have "(proj w, k) \<in> dn\<alpha>" using kw by auto
      then show False using kd by simp
    next
      case 2
      then have "\<exists>k \<in> {j<..i'}. (proj w, k) \<in> v\<alpha>"
        using ji nf unfolding nkill_past_o_def by auto
      then show False using ch by auto
    qed
  qed
  then show "\<exists>i'' w'. z = routput.Val i'' w' \<and>
      (w', i'') \<notin> nssn_o proj I obs n dn\<alpha> dn\<beta> v\<alpha> \<and> length w' = n"
    using z lw by blast
qed

lemma negsince_ts_fresh_a:
  assumes refl: "robs_reflects \<pi> obs" and wfobs: "wf_obs_seq obs"
      and ext: "extend_rt (rpin.TS i0 t) \<pi> = Some \<pi>'"
      and bnd: "pbnd dn\<alpha>" and ln: "\<forall>(w, k) \<in> set v\<beta>. length w = n"
  shows "\<forall>z \<in> set (emit_delta (negsince_emitted_o proj I obs dn\<alpha> v\<alpha> (set v\<beta>))
                    (negsince_emitted_o proj I (insert_into_obsseq i0 t obs) dn\<alpha> v\<alpha> (set v\<beta>))).
      \<exists>i' w. z = routput.Val i' w \<and> (w, i') \<notin> nssn_o proj I obs n dn\<alpha> dn\<beta> v\<alpha> \<and> length w = n"
proof
  fix z assume zin: "z \<in> set (emit_delta (negsince_emitted_o proj I obs dn\<alpha> v\<alpha> (set v\<beta>))
                    (negsince_emitted_o proj I (insert_into_obsseq i0 t obs) dn\<alpha> v\<alpha> (set v\<beta>)))"
  obtain N where N: "\<forall>(a, k) \<in> dn\<alpha>. k < N" using bnd unfolding pbnd_def by blast
  have fin: "finite (negsince_emitted_o proj I (insert_into_obsseq i0 t obs) dn\<alpha> v\<alpha> (set v\<beta>)
                     - negsince_emitted_o proj I obs dn\<alpha> v\<alpha> (set v\<beta>))"
    by (rule finite_subset[OF Diff_subset negsince_emitted_o_finite[OF N]])
  from emit_delta_val_mem[OF fin zin] obtain w i' where z: "z = routput.Val i' w"
    and mem: "(w, i') \<in> negsince_emitted_o proj I (insert_into_obsseq i0 t obs) dn\<alpha> v\<alpha> (set v\<beta>)"
    and old: "(w, i') \<notin> negsince_emitted_o proj I obs dn\<alpha> v\<alpha> (set v\<beta>)" .
  from mem obtain j where ji: "j \<le> i'"
    and q': "tp_qualifies I (insert_into_obsseq i0 t obs) j i'"
    and wit: "(w, j) \<in> set v\<beta>"
    and ch: "\<forall>k \<in> {j<..i'}. (proj w, k) \<in> dn\<alpha> \<and> (proj w, k) \<notin> v\<alpha>"
    unfolding negsince_emitted_o_def by blast
  have lw: "length w = n" using wit ln by auto
  have nf: "\<not> ofail I obs i' j"
    by (rule tp_qualifies_TS_not_ofail[OF refl wfobs ext q'])
  have "(w, i') \<notin> nssn_o proj I obs n dn\<alpha> dn\<beta> v\<alpha>"
  proof
    assume "(w, i') \<in> nssn_o proj I obs n dn\<alpha> dn\<beta> v\<alpha>"
    then consider "(w, i') \<in> since_settled_o proj I obs n dn\<alpha> dn\<beta>"
      | "(w, i') \<in> nkill_past_o proj I obs n v\<alpha>" unfolding nssn_o_def by blast
    then show False
    proof cases
      case 1
      have kj: "obs_known obs j" and ki: "obs_known obs i'"
        using 1 ji nf unfolding since_settled_o_def by auto
      have q: "tp_qualifies I obs j i'"
        using tp_qualifies_TS_det[OF refl wfobs ext kj ki] q' by simp
      have "(w, i') \<in> negsince_emitted_o proj I obs dn\<alpha> v\<alpha> (set v\<beta>)"
        unfolding negsince_emitted_o_def using ji q wit ch by blast
      then show False using old by simp
    next
      case 2
      then have "\<exists>k \<in> {j<..i'}. (proj w, k) \<in> v\<alpha>"
        using ji nf unfolding nkill_past_o_def by auto
      then show False using ch by auto
    qed
  qed
  then show "\<exists>i'' w'. z = routput.Val i'' w' \<and>
      (w', i'') \<notin> nssn_o proj I obs n dn\<alpha> dn\<beta> v\<alpha> \<and> length w' = n"
    using z lw by blast
qed

lemma neguntil_beta_fresh_a:
  assumes bnd: "pbnd dn\<alpha>" and hv: "(v, j) \<notin> dn\<beta>" and lv: "length v = n"
      and refl: "robs_reflects \<pi> obs"
  shows "\<forall>z \<in> set (emit_delta (neguntil_emitted_o proj I obs dn\<alpha> v\<alpha> (set v\<beta>))
                    (neguntil_emitted_o proj I obs dn\<alpha> v\<alpha> (set ((v, j) # v\<beta>)))).
      \<exists>i' w. z = routput.Val i' w \<and> (w, i') \<notin> nusn_o proj I obs n dn\<alpha> dn\<beta> v\<alpha> \<and> length w = n"
proof
  fix z assume zin: "z \<in> set (emit_delta (neguntil_emitted_o proj I obs dn\<alpha> v\<alpha> (set v\<beta>))
                    (neguntil_emitted_o proj I obs dn\<alpha> v\<alpha> (set ((v, j) # v\<beta>))))"
  obtain N where N: "\<forall>(a, k) \<in> dn\<alpha>. k < N" using bnd unfolding pbnd_def by blast
  have fin: "finite (neguntil_emitted_o proj I obs dn\<alpha> v\<alpha> (set ((v, j) # v\<beta>))
                     - neguntil_emitted_o proj I obs dn\<alpha> v\<alpha> (set v\<beta>))"
    by (rule finite_subset[OF Diff_subset neguntil_emitted_o_finite[OF N]])
  from emit_delta_val_mem[OF fin zin] obtain w i' where z: "z = routput.Val i' w"
    and mem: "(w, i') \<in> neguntil_emitted_o proj I obs dn\<alpha> v\<alpha> (set ((v, j) # v\<beta>))"
    and old: "(w, i') \<notin> neguntil_emitted_o proj I obs dn\<alpha> v\<alpha> (set v\<beta>)" .
  have mem': "(w, i') \<in> neguntil_emitted_o proj I obs dn\<alpha> v\<alpha> (insert (v, j) (set v\<beta>))"
    using mem by simp
  have del: "(w, i') \<in> {(v, i) | i. i \<le> j \<and> tp_qualifies I obs i j \<and>
       (\<forall>k \<in> {i..<j}. (proj v, k) \<in> dn\<alpha> \<and> (proj v, k) \<notin> v\<alpha>)}"
    using mem'[unfolded neguntil_emitted_o_beta_insert] old by blast
  have wv: "w = v" and ji: "i' \<le> j" and q: "tp_qualifies I obs i' j"
    and ch: "\<forall>k \<in> {i'..<j}. (proj w, k) \<in> dn\<alpha> \<and> (proj w, k) \<notin> v\<alpha>" using del by auto
  have nf: "\<not> oufail I obs i' j" by (rule tp_qualifies_not_oufail[OF refl q])
  have "(w, i') \<notin> nusn_o proj I obs n dn\<alpha> dn\<beta> v\<alpha>"
  proof
    assume "(w, i') \<in> nusn_o proj I obs n dn\<alpha> dn\<beta> v\<alpha>"
    then consider "(w, i') \<in> until_settled_o proj I obs n dn\<alpha> dn\<beta>"
      | "(w, i') \<in> nkill_fut_o proj I obs n v\<alpha>" unfolding nusn_o_def by blast
    then show False
    proof cases
      case 1
      then have "(w, j) \<in> dn\<beta>" using ji nf unfolding until_settled_o_def by auto
      then show False using hv wv by simp
    next
      case 2
      then have "\<exists>k \<in> {i'..<j}. (proj w, k) \<in> v\<alpha>"
        using ji nf unfolding nkill_fut_o_def by auto
      then show False using ch by auto
    qed
  qed
  then show "\<exists>i'' w'. z = routput.Val i'' w' \<and>
      (w', i'') \<notin> nusn_o proj I obs n dn\<alpha> dn\<beta> v\<alpha> \<and> length w' = n"
    using z wv lv by blast
qed

lemma neguntil_adva_fresh_a:
  assumes bnd: "pbnd (dn\<alpha> \<union> A)" and fr: "A \<inter> dn\<alpha> = {}"
      and ln: "\<forall>(w, k) \<in> set v\<beta>. length w = n"
      and refl: "robs_reflects \<pi> obs"
  shows "\<forall>z \<in> set (emit_delta (neguntil_emitted_o proj I obs dn\<alpha> v\<alpha> (set v\<beta>))
                    (neguntil_emitted_o proj I obs (dn\<alpha> \<union> A) v\<alpha> (set v\<beta>))).
      \<exists>i' w. z = routput.Val i' w \<and> (w, i') \<notin> nusn_o proj I obs n dn\<alpha> dn\<beta> v\<alpha> \<and> length w = n"
proof
  fix z assume zin: "z \<in> set (emit_delta (neguntil_emitted_o proj I obs dn\<alpha> v\<alpha> (set v\<beta>))
                    (neguntil_emitted_o proj I obs (dn\<alpha> \<union> A) v\<alpha> (set v\<beta>)))"
  obtain N where N: "\<forall>(a, k) \<in> dn\<alpha> \<union> A. k < N" using bnd unfolding pbnd_def by blast
  have fin: "finite (neguntil_emitted_o proj I obs (dn\<alpha> \<union> A) v\<alpha> (set v\<beta>)
                     - neguntil_emitted_o proj I obs dn\<alpha> v\<alpha> (set v\<beta>))"
    by (rule finite_subset[OF Diff_subset neguntil_emitted_o_finite[OF N]])
  from emit_delta_val_mem[OF fin zin] obtain w i' where z: "z = routput.Val i' w"
    and mem: "(w, i') \<in> neguntil_emitted_o proj I obs (dn\<alpha> \<union> A) v\<alpha> (set v\<beta>)"
    and old: "(w, i') \<notin> neguntil_emitted_o proj I obs dn\<alpha> v\<alpha> (set v\<beta>)" .
  from mem obtain j where ji: "i' \<le> j" and q: "tp_qualifies I obs i' j"
    and wit: "(w, j) \<in> set v\<beta>"
    and ch: "\<forall>k \<in> {i'..<j}. (proj w, k) \<in> dn\<alpha> \<union> A \<and> (proj w, k) \<notin> v\<alpha>"
    unfolding neguntil_emitted_o_def by blast
  have lw: "length w = n" using wit ln by auto
  have nf: "\<not> oufail I obs i' j" by (rule tp_qualifies_not_oufail[OF refl q])
  have "(w, i') \<notin> nusn_o proj I obs n dn\<alpha> dn\<beta> v\<alpha>"
  proof
    assume "(w, i') \<in> nusn_o proj I obs n dn\<alpha> dn\<beta> v\<alpha>"
    then consider "(w, i') \<in> until_settled_o proj I obs n dn\<alpha> dn\<beta>"
      | "(w, i') \<in> nkill_fut_o proj I obs n v\<alpha>" unfolding nusn_o_def by blast
    then show False
    proof cases
      case 1
      have "\<not> (\<forall>k \<in> {i'..<j}. (proj w, k) \<in> dn\<alpha> \<and> (proj w, k) \<notin> v\<alpha>)"
      proof
        assume "\<forall>k \<in> {i'..<j}. (proj w, k) \<in> dn\<alpha> \<and> (proj w, k) \<notin> v\<alpha>"
        then have "(w, i') \<in> neguntil_emitted_o proj I obs dn\<alpha> v\<alpha> (set v\<beta>)"
          unfolding neguntil_emitted_o_def using ji q wit by blast
        then show False using old by simp
      qed
      then obtain k where kw: "k \<in> {i'..<j}"
        and knot: "\<not> ((proj w, k) \<in> dn\<alpha> \<and> (proj w, k) \<notin> v\<alpha>)" by blast
      have kd: "(proj w, k) \<notin> dn\<alpha>" using ch kw knot by auto
      have "\<forall>m \<in> {i'..<j}. (proj w, m) \<in> dn\<alpha>"
        using 1 ji nf unfolding until_settled_o_def by auto
      then have "(proj w, k) \<in> dn\<alpha>" using kw by auto
      then show False using kd by simp
    next
      case 2
      then have "\<exists>k \<in> {i'..<j}. (proj w, k) \<in> v\<alpha>"
        using ji nf unfolding nkill_fut_o_def by auto
      then show False using ch by auto
    qed
  qed
  then show "\<exists>i'' w'. z = routput.Val i'' w' \<and>
      (w', i'') \<notin> nusn_o proj I obs n dn\<alpha> dn\<beta> v\<alpha> \<and> length w' = n"
    using z lw by blast
qed

lemma neguntil_ts_fresh_a:
  assumes refl: "robs_reflects \<pi> obs" and wfobs: "wf_obs_seq obs"
      and ext: "extend_rt (rpin.TS i0 t) \<pi> = Some \<pi>'"
      and bnd: "pbnd dn\<alpha>" and ln: "\<forall>(w, k) \<in> set v\<beta>. length w = n"
  shows "\<forall>z \<in> set (emit_delta (neguntil_emitted_o proj I obs dn\<alpha> v\<alpha> (set v\<beta>))
                    (neguntil_emitted_o proj I (insert_into_obsseq i0 t obs) dn\<alpha> v\<alpha> (set v\<beta>))).
      \<exists>i' w. z = routput.Val i' w \<and> (w, i') \<notin> nusn_o proj I obs n dn\<alpha> dn\<beta> v\<alpha> \<and> length w = n"
proof
  fix z assume zin: "z \<in> set (emit_delta (neguntil_emitted_o proj I obs dn\<alpha> v\<alpha> (set v\<beta>))
                    (neguntil_emitted_o proj I (insert_into_obsseq i0 t obs) dn\<alpha> v\<alpha> (set v\<beta>)))"
  obtain N where N: "\<forall>(a, k) \<in> dn\<alpha>. k < N" using bnd unfolding pbnd_def by blast
  have fin: "finite (neguntil_emitted_o proj I (insert_into_obsseq i0 t obs) dn\<alpha> v\<alpha> (set v\<beta>)
                     - neguntil_emitted_o proj I obs dn\<alpha> v\<alpha> (set v\<beta>))"
    by (rule finite_subset[OF Diff_subset neguntil_emitted_o_finite[OF N]])
  from emit_delta_val_mem[OF fin zin] obtain w i' where z: "z = routput.Val i' w"
    and mem: "(w, i') \<in> neguntil_emitted_o proj I (insert_into_obsseq i0 t obs) dn\<alpha> v\<alpha> (set v\<beta>)"
    and old: "(w, i') \<notin> neguntil_emitted_o proj I obs dn\<alpha> v\<alpha> (set v\<beta>)" .
  from mem obtain j where ji: "i' \<le> j"
    and q': "tp_qualifies I (insert_into_obsseq i0 t obs) i' j"
    and wit: "(w, j) \<in> set v\<beta>"
    and ch: "\<forall>k \<in> {i'..<j}. (proj w, k) \<in> dn\<alpha> \<and> (proj w, k) \<notin> v\<alpha>"
    unfolding neguntil_emitted_o_def by blast
  have lw: "length w = n" using wit ln by auto
  have nf: "\<not> oufail I obs i' j"
    by (rule tp_qualifies_TS_not_oufail[OF refl wfobs ext q'])
  have "(w, i') \<notin> nusn_o proj I obs n dn\<alpha> dn\<beta> v\<alpha>"
  proof
    assume "(w, i') \<in> nusn_o proj I obs n dn\<alpha> dn\<beta> v\<alpha>"
    then consider "(w, i') \<in> until_settled_o proj I obs n dn\<alpha> dn\<beta>"
      | "(w, i') \<in> nkill_fut_o proj I obs n v\<alpha>" unfolding nusn_o_def by blast
    then show False
    proof cases
      case 1
      have ki': "obs_known obs i'" and kj: "obs_known obs j"
        using 1 ji nf unfolding until_settled_o_def by auto
      have q: "tp_qualifies I obs i' j"
        using tp_qualifies_TS_det[OF refl wfobs ext ki' kj] q' by simp
      have "(w, i') \<in> neguntil_emitted_o proj I obs dn\<alpha> v\<alpha> (set v\<beta>)"
        unfolding neguntil_emitted_o_def using ji q wit ch by blast
      then show False using old by simp
    next
      case 2
      then have "\<exists>k \<in> {i'..<j}. (proj w, k) \<in> v\<alpha>"
        using ji nf unfolding nkill_fut_o_def by auto
      then show False using ch by auto
    qed
  qed
  then show "\<exists>i'' w'. z = routput.Val i'' w' \<and>
      (w', i'') \<notin> nusn_o proj I obs n dn\<alpha> dn\<beta> v\<alpha> \<and> length w' = n"
    using z lw by blast
qed

subsection \<open>Batch capstone over the \<beta>-channel of the atomic negated Since\<close>

lemma negsince_atom_op_r_steps_beta:
  "wf_negi_r I obs ooov\<alpha> ooov\<beta> n v\<alpha> v\<beta> \<Longrightarrow> rvalid_outputs dn\<beta> n o\<beta> \<Longrightarrow> pbnd dn\<alpha> \<Longrightarrow>
   steps (negsince_atom_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (map (roi (2::2)) o\<beta>) = (out, M) \<Longrightarrow>
   robs_reflects \<pi> obs \<Longrightarrow>
   (\<exists>v\<beta>'. M = negsince_atom_op_r proj I n obs dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>) v\<alpha> v\<beta>' \<and>
      wf_negi_r I obs ooov\<alpha> (ooov\<beta> \<union> {(v, i). routput.Val i v \<in> set o\<beta>}) n v\<alpha> v\<beta>') \<and>
   rvalid_outputs (nssn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>) n out \<and>
   {(v, i). routput.Val i v \<in> set out}
     = negsince_emitted_o proj I obs dn\<alpha> ooov\<alpha> (ooov\<beta> \<union> {(v, i). routput.Val i v \<in> set o\<beta>})
       - negsince_emitted_o proj I obs dn\<alpha> ooov\<alpha> ooov\<beta> \<and>
   claims_of out = nssn_o proj I obs n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>) ooov\<alpha>
                   - nssn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>"
proof (induct o\<beta> arbitrary: dn\<beta> ooov\<beta> v\<beta> out M)
  case Nil
  then have "out = []" "M = negsince_atom_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>" by simp_all
  then show ?case using Nil.prems(1) by auto
next
  case (Cons z os)
  obtain o1 M1 where s1: "step (negsince_atom_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (roi (2::2) z) = (o1, M1)"
    by (metis surj_pair)
  obtain o2 M2 where s2: "steps M1 (map (roi (2::2)) os) = (o2, M2)" by (metis surj_pair)
  have decomp: "steps (negsince_atom_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (map (roi (2::2)) (z # os))
              = (o1 @ o2, M2)"
    by (simp only: list.map steps_Cons Let_def prod.case s1 s2)
  have OUT: "out = o1 @ o2" and MM: "M = M2" using Cons.prems(4) decomp by simp_all
  have inv: "set v\<alpha> = ooov\<alpha>" "set v\<beta> = ooov\<beta>"
    using Cons.prems(1) unfolding wf_negi_r_def by auto
  obtain N where N: "\<forall>(a, k) \<in> dn\<alpha>. k < N" using Cons.prems(3) unfolding pbnd_def by blast
  show ?case
  proof (cases z)
    case (Val i v)
    have hv: "(v, i) \<notin> dn\<beta>" and lv: "length v = n" and vo': "rvalid_outputs dn\<beta> n os"
      using Cons.prems(2) unfolding Val by auto
    have s1v: "step (negsince_atom_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rinput.Val 2 i v) = (o1, M1)"
      using s1 unfolding Val roi.simps .
    from negsince_atom_op_r_step_Valb[OF s1v] have
      o1eq: "o1 = emit_delta (negsince_emitted_o proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>))
                    (negsince_emitted_o proj I obs dn\<alpha> (set v\<alpha>) (set ((v, i) # v\<beta>)))" and
      M1eq: "M1 = negsince_atom_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> ((v, i) # v\<beta>)" and
      cl1: "claims_of o1 = {}" by auto
    have wf1: "wf_negi_r I obs ooov\<alpha> (insert (v, i) ooov\<beta>) n v\<alpha> ((v, i) # v\<beta>)"
      using Cons.prems(1) lv unfolding wf_negi_r_def by auto
    from Cons.hyps[OF wf1 vo' Cons.prems(3) s2[unfolded M1eq] Cons.prems(5)] obtain v\<beta>2 where
      IHstate: "M2 = negsince_atom_op_r proj I n obs dn\<alpha> (dn\<beta> \<union> claims_of os) v\<alpha> v\<beta>2"
        "wf_negi_r I obs ooov\<alpha>
           (insert (v, i) ooov\<beta> \<union> {(w, k). routput.Val k w \<in> set os}) n v\<alpha> v\<beta>2" and
      IHvo: "rvalid_outputs (nssn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>) n o2" and
      IHvd: "{(w, k). routput.Val k w \<in> set o2}
           = negsince_emitted_o proj I obs dn\<alpha> ooov\<alpha>
               (insert (v, i) ooov\<beta> \<union> {(w, k). routput.Val k w \<in> set os})
             - negsince_emitted_o proj I obs dn\<alpha> ooov\<alpha> (insert (v, i) ooov\<beta>)" and
      IHcl: "claims_of o2 = nssn_o proj I obs n dn\<alpha> (dn\<beta> \<union> claims_of os) ooov\<alpha>
             - nssn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>" by blast
    have fin1: "finite (negsince_emitted_o proj I obs dn\<alpha> (set v\<alpha>) (set ((v, i) # v\<beta>))
                        - negsince_emitted_o proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>))"
      by (rule finite_subset[OF Diff_subset negsince_emitted_o_finite[OF N]])
    have o1set: "{(w, k). routput.Val k w \<in> set o1}
               = negsince_emitted_o proj I obs dn\<alpha> ooov\<alpha> (insert (v, i) ooov\<beta>)
                 - negsince_emitted_o proj I obs dn\<alpha> ooov\<alpha> ooov\<beta>"
      unfolding o1eq emit_delta_val_set[OF fin1] using inv by simp
    show ?thesis
    proof (intro conjI)
      have setq: "insert (v, i) ooov\<beta> \<union> {(w, k). routput.Val k w \<in> set os}
                = ooov\<beta> \<union> {(w, k). routput.Val k w \<in> set (z # os)}" unfolding Val by auto
      show "\<exists>v\<beta>'. M = negsince_atom_op_r proj I n obs dn\<alpha> (dn\<beta> \<union> claims_of (z # os)) v\<alpha> v\<beta>' \<and>
          wf_negi_r I obs ooov\<alpha> (ooov\<beta> \<union> {(w, k). routput.Val k w \<in> set (z # os)}) n v\<alpha> v\<beta>'"
        using IHstate MM setq unfolding Val by auto
      have vo_o1: "rvalid_outputs (nssn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>) n o1"
        unfolding o1eq inv(1)[symmetric]
        by (rule rvalid_outputs_all_Val_gen[OF negsince_beta_fresh_a[OF Cons.prems(3) hv lv Cons.prems(5)]])
      have rd: "rout_D (nssn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>) o1
              = nssn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>"
        unfolding rout_D_conv cl1 by simp
      show "rvalid_outputs (nssn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>) n out"
        unfolding OUT rvalid_outputs_append_iff rd using vo_o1 IHvo by simp
      have m01: "negsince_emitted_o proj I obs dn\<alpha> ooov\<alpha> ooov\<beta>
               \<subseteq> negsince_emitted_o proj I obs dn\<alpha> ooov\<alpha> (insert (v, i) ooov\<beta>)"
        by (intro negsince_emitted_o_mono_\<beta>) auto
      have m12: "negsince_emitted_o proj I obs dn\<alpha> ooov\<alpha> (insert (v, i) ooov\<beta>)
               \<subseteq> negsince_emitted_o proj I obs dn\<alpha> ooov\<alpha>
                   (insert (v, i) ooov\<beta> \<union> {(w, k). routput.Val k w \<in> set os})"
        by (intro negsince_emitted_o_mono_\<beta>) auto
      show "{(w, k). routput.Val k w \<in> set out}
          = negsince_emitted_o proj I obs dn\<alpha> ooov\<alpha> (ooov\<beta> \<union> {(w, k). routput.Val k w \<in> set (z # os)})
            - negsince_emitted_o proj I obs dn\<alpha> ooov\<alpha> ooov\<beta>"
        unfolding OUT val_set_append o1set IHvd setq[symmetric] using m01 m12 by blast
      show "claims_of out = nssn_o proj I obs n dn\<alpha> (dn\<beta> \<union> claims_of (z # os)) ooov\<alpha>
            - nssn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>"
        unfolding OUT Val claims_of_append cl1 IHcl by simp
    qed
  next
    case (Adv A)
    have fr: "A \<inter> dn\<beta> = {}" and vo': "rvalid_outputs (dn\<beta> \<union> A) n os"
      using Cons.prems(2) unfolding Adv by auto
    have s1a: "step (negsince_atom_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rinput.Adv 2 A) = (o1, M1)"
      using s1 unfolding Adv roi.simps .
    from negsince_atom_op_r_step_Advb[OF s1a] have
      M1eq: "M1 = negsince_atom_op_r proj I n obs dn\<alpha> (dn\<beta> \<union> A) v\<alpha> v\<beta>" and
      o1eq0: "o1 = [routput.Adv (nssn_o proj I obs n dn\<alpha> (dn\<beta> \<union> A) (set v\<alpha>)
                                - nssn_o proj I obs n dn\<alpha> dn\<beta> (set v\<alpha>))]" and
      cl10: "claims_of o1 = nssn_o proj I obs n dn\<alpha> (dn\<beta> \<union> A) (set v\<alpha>)
                           - nssn_o proj I obs n dn\<alpha> dn\<beta> (set v\<alpha>)" by auto
    have o1eq: "o1 = [routput.Adv (nssn_o proj I obs n dn\<alpha> (dn\<beta> \<union> A) ooov\<alpha>
                                - nssn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>)]"
      using o1eq0 unfolding inv(1) .
    have cl1: "claims_of o1 = nssn_o proj I obs n dn\<alpha> (dn\<beta> \<union> A) ooov\<alpha>
                           - nssn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>"
      using cl10 unfolding inv(1) .
    from Cons.hyps[OF Cons.prems(1) vo' Cons.prems(3) s2[unfolded M1eq] Cons.prems(5)] obtain v\<beta>2 where
      IHstate: "M2 = negsince_atom_op_r proj I n obs dn\<alpha> ((dn\<beta> \<union> A) \<union> claims_of os) v\<alpha> v\<beta>2"
        "wf_negi_r I obs ooov\<alpha> (ooov\<beta> \<union> {(w, k). routput.Val k w \<in> set os}) n v\<alpha> v\<beta>2" and
      IHvo: "rvalid_outputs (nssn_o proj I obs n dn\<alpha> (dn\<beta> \<union> A) ooov\<alpha>) n o2" and
      IHvd: "{(w, k). routput.Val k w \<in> set o2}
           = negsince_emitted_o proj I obs dn\<alpha> ooov\<alpha> (ooov\<beta> \<union> {(w, k). routput.Val k w \<in> set os})
             - negsince_emitted_o proj I obs dn\<alpha> ooov\<alpha> ooov\<beta>" and
      IHcl: "claims_of o2 = nssn_o proj I obs n dn\<alpha> ((dn\<beta> \<union> A) \<union> claims_of os) ooov\<alpha>
             - nssn_o proj I obs n dn\<alpha> (dn\<beta> \<union> A) ooov\<alpha>" by blast
    have sub1: "nssn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha> \<subseteq> nssn_o proj I obs n dn\<alpha> (dn\<beta> \<union> A) ooov\<alpha>"
      by (intro nssn_o_mono) auto
    have sub2: "nssn_o proj I obs n dn\<alpha> (dn\<beta> \<union> A) ooov\<alpha>
              \<subseteq> nssn_o proj I obs n dn\<alpha> ((dn\<beta> \<union> A) \<union> claims_of os) ooov\<alpha>"
      by (intro nssn_o_mono) auto
    show ?thesis
    proof (intro conjI)
      show "\<exists>v\<beta>'. M = negsince_atom_op_r proj I n obs dn\<alpha> (dn\<beta> \<union> claims_of (z # os)) v\<alpha> v\<beta>' \<and>
          wf_negi_r I obs ooov\<alpha> (ooov\<beta> \<union> {(w, k). routput.Val k w \<in> set (z # os)}) n v\<alpha> v\<beta>'"
        using IHstate MM unfolding Adv by (auto simp: claims_of_append Un_assoc)
      have rd: "rout_D (nssn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>) o1
              = nssn_o proj I obs n dn\<alpha> (dn\<beta> \<union> A) ooov\<alpha>"
        unfolding rout_D_conv cl1 using sub1 by auto
      have vo_o1: "rvalid_outputs (nssn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>) n o1"
        unfolding o1eq by auto
      show "rvalid_outputs (nssn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>) n out"
        unfolding OUT rvalid_outputs_append_iff rd using vo_o1 IHvo by simp
      show "{(w, k). routput.Val k w \<in> set out}
          = negsince_emitted_o proj I obs dn\<alpha> ooov\<alpha> (ooov\<beta> \<union> {(w, k). routput.Val k w \<in> set (z # os)})
            - negsince_emitted_o proj I obs dn\<alpha> ooov\<alpha> ooov\<beta>"
        unfolding OUT Adv using IHvd o1eq by auto
      have "claims_of out = (nssn_o proj I obs n dn\<alpha> (dn\<beta> \<union> A) ooov\<alpha>
              - nssn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>)
              \<union> (nssn_o proj I obs n dn\<alpha> ((dn\<beta> \<union> A) \<union> claims_of os) ooov\<alpha>
                 - nssn_o proj I obs n dn\<alpha> (dn\<beta> \<union> A) ooov\<alpha>)"
        unfolding OUT claims_of_append cl1 IHcl by simp
      also have "\<dots> = nssn_o proj I obs n dn\<alpha> ((dn\<beta> \<union> A) \<union> claims_of os) ooov\<alpha>
                     - nssn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>"
        using sub1 sub2 by blast
      finally show "claims_of out = nssn_o proj I obs n dn\<alpha> (dn\<beta> \<union> claims_of (z # os)) ooov\<alpha>
            - nssn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>"
        unfolding Adv by (simp add: claims_of_append Un_assoc)
    qed
  qed
qed

subsection \<open>Batch capstone over the \<alpha>-channel of the atomic negated Since\<close>

lemma negsince_atom_op_r_steps_alpha:
  "wf_negi_r I obs ooov\<alpha> ooov\<beta> n v\<alpha> v\<beta> \<Longrightarrow> rvalid_outputs dn\<alpha> m o\<alpha> \<Longrightarrow> pbnd dn\<alpha> \<Longrightarrow>
   (\<forall>A. routput.Adv A \<in> set o\<alpha> \<longrightarrow> pbnd A) \<Longrightarrow>
   steps (negsince_atom_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (map (roi (1::2)) o\<alpha>) = (out, M) \<Longrightarrow>
   robs_reflects \<pi> obs \<Longrightarrow>
   (\<exists>v\<alpha>'. M = negsince_atom_op_r proj I n obs (dn\<alpha> \<union> claims_of o\<alpha>) dn\<beta> v\<alpha>' v\<beta> \<and>
      wf_negi_r I obs (ooov\<alpha> \<union> {(v, i). routput.Val i v \<in> set o\<alpha>}) ooov\<beta> n v\<alpha>' v\<beta>) \<and>
   rvalid_outputs (nssn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>) n out \<and>
   {(v, i). routput.Val i v \<in> set out}
     = negsince_emitted_o proj I obs (dn\<alpha> \<union> claims_of o\<alpha>)
         (ooov\<alpha> \<union> {(v, i). routput.Val i v \<in> set o\<alpha>}) ooov\<beta>
       - negsince_emitted_o proj I obs dn\<alpha> ooov\<alpha> ooov\<beta> \<and>
   claims_of out = nssn_o proj I obs n (dn\<alpha> \<union> claims_of o\<alpha>) dn\<beta>
                     (ooov\<alpha> \<union> {(v, i). routput.Val i v \<in> set o\<alpha>})
                   - nssn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha> \<and>
   pbnd (dn\<alpha> \<union> claims_of o\<alpha>)"
proof (induct o\<alpha> arbitrary: dn\<alpha> ooov\<alpha> v\<alpha> out M)
  case Nil
  then have "out = []" "M = negsince_atom_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>" by simp_all
  then show ?case using Nil.prems(1,3) by auto
next
  case (Cons z os)
  obtain o1 M1 where s1: "step (negsince_atom_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (roi (1::2) z) = (o1, M1)"
    by (metis surj_pair)
  obtain o2 M2 where s2: "steps M1 (map (roi (1::2)) os) = (o2, M2)" by (metis surj_pair)
  have decomp: "steps (negsince_atom_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (map (roi (1::2)) (z # os))
              = (o1 @ o2, M2)"
    by (simp only: list.map steps_Cons Let_def prod.case s1 s2)
  have OUT: "out = o1 @ o2" and MM: "M = M2" using Cons.prems(5) decomp by simp_all
  have inv: "set v\<alpha> = ooov\<alpha>" "set v\<beta> = ooov\<beta>"
    using Cons.prems(1) unfolding wf_negi_r_def by auto
  have ln\<beta>: "\<forall>(w, k) \<in> set v\<beta>. length w = n"
    using Cons.prems(1) unfolding wf_negi_r_def by auto
  show ?case
  proof (cases z)
    case (Val i v)
    have hv: "(v, i) \<notin> dn\<alpha>" and vo': "rvalid_outputs dn\<alpha> m os"
      using Cons.prems(2) unfolding Val by auto
    have advs': "\<forall>A. routput.Adv A \<in> set os \<longrightarrow> pbnd A"
      using Cons.prems(4) unfolding Val by auto
    have s1v: "step (negsince_atom_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rinput.Val 1 i v) = (o1, M1)"
      using s1 unfolding Val roi.simps .
    from negsince_atom_op_r_step_Vala[OF s1v] have
      o1eq0: "o1 = emit_delta (negsince_emitted_o proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>))
                    (negsince_emitted_o proj I obs dn\<alpha> (set ((v, i) # v\<alpha>)) (set v\<beta>))
                  @ [routput.Adv (nssn_o proj I obs n dn\<alpha> dn\<beta> (set ((v, i) # v\<alpha>))
                                  - nssn_o proj I obs n dn\<alpha> dn\<beta> (set v\<alpha>))]" and
      M1eq: "M1 = negsince_atom_op_r proj I n obs dn\<alpha> dn\<beta> ((v, i) # v\<alpha>) v\<beta>" and
      cl10: "claims_of o1 = nssn_o proj I obs n dn\<alpha> dn\<beta> (set ((v, i) # v\<alpha>))
                            - nssn_o proj I obs n dn\<alpha> dn\<beta> (set v\<alpha>)" by auto
    have setins: "set ((v, i) # v\<alpha>) = insert (v, i) ooov\<alpha>" using inv(1) by simp
    have neut: "negsince_emitted_o proj I obs dn\<alpha> (set ((v, i) # v\<alpha>)) (set v\<beta>)
              = negsince_emitted_o proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>)"
      using negsince_emitted_o_alphaval_neutral[OF hv] by simp
    have neutI: "negsince_emitted_o proj I obs dn\<alpha> (insert (v, i) ooov\<alpha>) (set v\<beta>)
              = negsince_emitted_o proj I obs dn\<alpha> ooov\<alpha> (set v\<beta>)"
      using neut unfolding setins inv(1) .
    have o1eq: "o1 = [routput.Adv (nssn_o proj I obs n dn\<alpha> dn\<beta> (insert (v, i) ooov\<alpha>)
                                  - nssn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>)]"
      using o1eq0 unfolding setins inv(1) neutI by simp
    have cl1: "claims_of o1 = nssn_o proj I obs n dn\<alpha> dn\<beta> (insert (v, i) ooov\<alpha>)
                            - nssn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>"
      using cl10 unfolding setins inv(1) .
    have neutS: "negsince_emitted_o proj I obs dn\<alpha> (insert (v, i) ooov\<alpha>) ooov\<beta>
               = negsince_emitted_o proj I obs dn\<alpha> ooov\<alpha> ooov\<beta>"
      by (rule negsince_emitted_o_alphaval_neutral[OF hv])
    have wf1: "wf_negi_r I obs (insert (v, i) ooov\<alpha>) ooov\<beta> n ((v, i) # v\<alpha>) v\<beta>"
      using Cons.prems(1) unfolding wf_negi_r_def by auto
    from Cons.hyps[OF wf1 vo' Cons.prems(3) advs' s2[unfolded M1eq] Cons.prems(6)] obtain v\<alpha>2 where
      IHstate: "M2 = negsince_atom_op_r proj I n obs (dn\<alpha> \<union> claims_of os) dn\<beta> v\<alpha>2 v\<beta>"
        "wf_negi_r I obs
           (insert (v, i) ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set os}) ooov\<beta> n v\<alpha>2 v\<beta>" and
      IHvo: "rvalid_outputs (nssn_o proj I obs n dn\<alpha> dn\<beta> (insert (v, i) ooov\<alpha>)) n o2" and
      IHvd: "{(w, k). routput.Val k w \<in> set o2}
           = negsince_emitted_o proj I obs (dn\<alpha> \<union> claims_of os)
               (insert (v, i) ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set os}) ooov\<beta>
             - negsince_emitted_o proj I obs dn\<alpha> (insert (v, i) ooov\<alpha>) ooov\<beta>" and
      IHcl: "claims_of o2 = nssn_o proj I obs n (dn\<alpha> \<union> claims_of os) dn\<beta>
               (insert (v, i) ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set os})
             - nssn_o proj I obs n dn\<alpha> dn\<beta> (insert (v, i) ooov\<alpha>)" and
      IHpb: "pbnd (dn\<alpha> \<union> claims_of os)" by blast
    have sub1: "nssn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>
              \<subseteq> nssn_o proj I obs n dn\<alpha> dn\<beta> (insert (v, i) ooov\<alpha>)"
      by (intro nssn_o_mono) auto
    have sub2: "nssn_o proj I obs n dn\<alpha> dn\<beta> (insert (v, i) ooov\<alpha>)
              \<subseteq> nssn_o proj I obs n (dn\<alpha> \<union> claims_of os) dn\<beta>
                  (insert (v, i) ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set os})"
      by (intro nssn_o_mono) auto
    show ?thesis
    proof (intro conjI)
      have setq: "insert (v, i) ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set os}
                = ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set (z # os)}" unfolding Val by auto
      show "\<exists>v\<alpha>'. M = negsince_atom_op_r proj I n obs (dn\<alpha> \<union> claims_of (z # os)) dn\<beta> v\<alpha>' v\<beta> \<and>
          wf_negi_r I obs (ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set (z # os)}) ooov\<beta> n v\<alpha>' v\<beta>"
        using IHstate MM setq unfolding Val by auto
      have rd: "rout_D (nssn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>) o1
              = nssn_o proj I obs n dn\<alpha> dn\<beta> (insert (v, i) ooov\<alpha>)"
        unfolding rout_D_conv cl1 using sub1 by auto
      have vo_o1: "rvalid_outputs (nssn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>) n o1"
        unfolding o1eq by auto
      show "rvalid_outputs (nssn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>) n out"
        unfolding OUT rvalid_outputs_append_iff rd using vo_o1 IHvo by simp
      have o1nilv: "{(w, k). routput.Val k w \<in> set o1} = {}" unfolding o1eq by simp
      show "{(w, k). routput.Val k w \<in> set out}
          = negsince_emitted_o proj I obs (dn\<alpha> \<union> claims_of (z # os))
              (ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set (z # os)}) ooov\<beta>
            - negsince_emitted_o proj I obs dn\<alpha> ooov\<alpha> ooov\<beta>"
        unfolding OUT val_set_append o1nilv using IHvd unfolding neutS setq unfolding Val by simp
      have "claims_of out = (nssn_o proj I obs n dn\<alpha> dn\<beta> (insert (v, i) ooov\<alpha>)
              - nssn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>)
              \<union> (nssn_o proj I obs n (dn\<alpha> \<union> claims_of os) dn\<beta>
                   (insert (v, i) ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set os})
                 - nssn_o proj I obs n dn\<alpha> dn\<beta> (insert (v, i) ooov\<alpha>))"
        unfolding OUT claims_of_append cl1 IHcl by simp
      also have "\<dots> = nssn_o proj I obs n (dn\<alpha> \<union> claims_of os) dn\<beta>
                        (insert (v, i) ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set os})
                     - nssn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>"
        using sub1 sub2 by blast
      finally have C: "claims_of out = nssn_o proj I obs n (dn\<alpha> \<union> claims_of os) dn\<beta>
            (insert (v, i) ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set os})
            - nssn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>" .
      show "claims_of out = nssn_o proj I obs n (dn\<alpha> \<union> claims_of (z # os)) dn\<beta>
            (ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set (z # os)})
            - nssn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>"
        using C unfolding setq Val by simp
      show "pbnd (dn\<alpha> \<union> claims_of (z # os))" using IHpb unfolding Val by simp
    qed
  next
    case (Adv A)
    have fr: "A \<inter> dn\<alpha> = {}" and vo': "rvalid_outputs (dn\<alpha> \<union> A) m os"
      using Cons.prems(2) unfolding Adv by auto
    have pbA: "pbnd A" and advs': "\<forall>A'. routput.Adv A' \<in> set os \<longrightarrow> pbnd A'"
      using Cons.prems(4) unfolding Adv by auto
    have pb': "pbnd (dn\<alpha> \<union> A)" by (rule pbnd_Un[OF Cons.prems(3) pbA])
    obtain N where N: "\<forall>(a, k) \<in> dn\<alpha> \<union> A. k < N" using pb' unfolding pbnd_def by blast
    have s1a: "step (negsince_atom_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rinput.Adv 1 A) = (o1, M1)"
      using s1 unfolding Adv roi.simps .
    from negsince_atom_op_r_step_Adva[OF s1a] have
      M1eq: "M1 = negsince_atom_op_r proj I n obs (dn\<alpha> \<union> A) dn\<beta> v\<alpha> v\<beta>" and
      o1eq0: "o1 = emit_delta (negsince_emitted_o proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>))
                    (negsince_emitted_o proj I obs (dn\<alpha> \<union> A) (set v\<alpha>) (set v\<beta>))
                  @ [routput.Adv (nssn_o proj I obs n (dn\<alpha> \<union> A) dn\<beta> (set v\<alpha>)
                                  - nssn_o proj I obs n dn\<alpha> dn\<beta> (set v\<alpha>))]" and
      cl10: "claims_of o1 = nssn_o proj I obs n (dn\<alpha> \<union> A) dn\<beta> (set v\<alpha>)
                           - nssn_o proj I obs n dn\<alpha> dn\<beta> (set v\<alpha>)" by auto
    have o1eq: "o1 = emit_delta (negsince_emitted_o proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>))
                    (negsince_emitted_o proj I obs (dn\<alpha> \<union> A) (set v\<alpha>) (set v\<beta>))
                  @ [routput.Adv (nssn_o proj I obs n (dn\<alpha> \<union> A) dn\<beta> ooov\<alpha>
                                  - nssn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>)]"
      using o1eq0 unfolding inv(1) .
    have cl1: "claims_of o1 = nssn_o proj I obs n (dn\<alpha> \<union> A) dn\<beta> ooov\<alpha>
                           - nssn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>"
      using cl10 unfolding inv(1) .
    from Cons.hyps[OF Cons.prems(1) vo' pb' advs' s2[unfolded M1eq] Cons.prems(6)] obtain v\<alpha>2 where
      IHstate: "M2 = negsince_atom_op_r proj I n obs ((dn\<alpha> \<union> A) \<union> claims_of os) dn\<beta> v\<alpha>2 v\<beta>"
        "wf_negi_r I obs (ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set os}) ooov\<beta> n v\<alpha>2 v\<beta>" and
      IHvo: "rvalid_outputs (nssn_o proj I obs n (dn\<alpha> \<union> A) dn\<beta> ooov\<alpha>) n o2" and
      IHvd: "{(w, k). routput.Val k w \<in> set o2}
           = negsince_emitted_o proj I obs ((dn\<alpha> \<union> A) \<union> claims_of os)
               (ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set os}) ooov\<beta>
             - negsince_emitted_o proj I obs (dn\<alpha> \<union> A) ooov\<alpha> ooov\<beta>" and
      IHcl: "claims_of o2 = nssn_o proj I obs n ((dn\<alpha> \<union> A) \<union> claims_of os) dn\<beta>
               (ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set os})
             - nssn_o proj I obs n (dn\<alpha> \<union> A) dn\<beta> ooov\<alpha>" and
      IHpb: "pbnd ((dn\<alpha> \<union> A) \<union> claims_of os)" by blast
    have fin1: "finite (negsince_emitted_o proj I obs (dn\<alpha> \<union> A) (set v\<alpha>) (set v\<beta>)
                        - negsince_emitted_o proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>))"
      by (rule finite_subset[OF Diff_subset negsince_emitted_o_finite[OF N]])
    have o1set: "{(w, k). routput.Val k w \<in> set o1}
               = negsince_emitted_o proj I obs (dn\<alpha> \<union> A) ooov\<alpha> ooov\<beta>
                 - negsince_emitted_o proj I obs dn\<alpha> ooov\<alpha> ooov\<beta>"
      unfolding o1eq val_set_append emit_delta_val_set[OF fin1] using inv by auto
    have sub1: "nssn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha> \<subseteq> nssn_o proj I obs n (dn\<alpha> \<union> A) dn\<beta> ooov\<alpha>"
      by (intro nssn_o_mono) auto
    have sub2: "nssn_o proj I obs n (dn\<alpha> \<union> A) dn\<beta> ooov\<alpha>
              \<subseteq> nssn_o proj I obs n ((dn\<alpha> \<union> A) \<union> claims_of os) dn\<beta>
                  (ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set os})"
      by (intro nssn_o_mono) auto
    have freshV: "\<And>w k. routput.Val k w \<in> set os \<Longrightarrow> (w, k) \<notin> dn\<alpha> \<union> A"
      using rvalid_outputs_val_fresh[OF vo'] by blast
    have e1: "negsince_emitted_o proj I obs dn\<alpha> ooov\<alpha> ooov\<beta>
            \<subseteq> negsince_emitted_o proj I obs (dn\<alpha> \<union> A) ooov\<alpha> ooov\<beta>"
      by (intro negsince_emitted_o_mono_dn) auto
    have e2: "negsince_emitted_o proj I obs (dn\<alpha> \<union> A) ooov\<alpha> ooov\<beta>
            \<subseteq> negsince_emitted_o proj I obs ((dn\<alpha> \<union> A) \<union> claims_of os)
                (ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set os}) ooov\<beta>"
    proof
      fix p assume "p \<in> negsince_emitted_o proj I obs (dn\<alpha> \<union> A) ooov\<alpha> ooov\<beta>"
      then obtain w i j where p: "p = (w, i)" and ji: "j \<le> i"
        and q: "tp_qualifies I obs j i" and wit: "(w, j) \<in> ooov\<beta>"
        and ch: "\<forall>k \<in> {j<..i}. (proj w, k) \<in> dn\<alpha> \<union> A \<and> (proj w, k) \<notin> ooov\<alpha>"
        unfolding negsince_emitted_o_def by blast
      have ch': "\<forall>k \<in> {j<..i}. (proj w, k) \<in> (dn\<alpha> \<union> A) \<union> claims_of os \<and>
          (proj w, k) \<notin> ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set os}"
      proof
        fix k assume k: "k \<in> {j<..i}"
        have inD: "(proj w, k) \<in> dn\<alpha> \<union> A" and nv: "(proj w, k) \<notin> ooov\<alpha>" using ch k by auto
        have "(proj w, k) \<notin> {(w, k). routput.Val k w \<in> set os}"
          using freshV inD by fastforce
        then show "(proj w, k) \<in> (dn\<alpha> \<union> A) \<union> claims_of os \<and>
            (proj w, k) \<notin> ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set os}"
          using inD nv by blast
      qed
      show "p \<in> negsince_emitted_o proj I obs ((dn\<alpha> \<union> A) \<union> claims_of os)
              (ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set os}) ooov\<beta>"
        unfolding negsince_emitted_o_def p using ji q wit ch' by blast
    qed
    show ?thesis
    proof (intro conjI)
      show "\<exists>v\<alpha>'. M = negsince_atom_op_r proj I n obs (dn\<alpha> \<union> claims_of (z # os)) dn\<beta> v\<alpha>' v\<beta> \<and>
          wf_negi_r I obs (ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set (z # os)}) ooov\<beta> n v\<alpha>' v\<beta>"
        using IHstate MM unfolding Adv by (auto simp: claims_of_append Un_assoc)
      have vo_del: "rvalid_outputs (nssn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>) n
             (emit_delta (negsince_emitted_o proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>))
                (negsince_emitted_o proj I obs (dn\<alpha> \<union> A) (set v\<alpha>) (set v\<beta>)))"
        unfolding inv(1)
        by (rule rvalid_outputs_all_Val_gen[OF negsince_adva_fresh_a[OF pb' fr ln\<beta> Cons.prems(6)]])
      have vo_o1: "rvalid_outputs (nssn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>) n o1"
        unfolding o1eq rvalid_outputs_append_iff
        by (auto simp: vo_del rout_D_conv emit_delta_claims)
      have rd: "rout_D (nssn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>) o1
              = nssn_o proj I obs n (dn\<alpha> \<union> A) dn\<beta> ooov\<alpha>"
        unfolding rout_D_conv cl1 using sub1 by auto
      show "rvalid_outputs (nssn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>) n out"
        unfolding OUT rvalid_outputs_append_iff rd using vo_o1 IHvo by simp
      show "{(w, k). routput.Val k w \<in> set out}
          = negsince_emitted_o proj I obs (dn\<alpha> \<union> claims_of (z # os))
              (ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set (z # os)}) ooov\<beta>
            - negsince_emitted_o proj I obs dn\<alpha> ooov\<alpha> ooov\<beta>"
        unfolding OUT val_set_append o1set IHvd unfolding Adv
        using e1 e2 by (auto simp: claims_of_append Un_assoc)
      have "claims_of out = (nssn_o proj I obs n (dn\<alpha> \<union> A) dn\<beta> ooov\<alpha>
              - nssn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>)
              \<union> (nssn_o proj I obs n ((dn\<alpha> \<union> A) \<union> claims_of os) dn\<beta>
                   (ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set os})
                 - nssn_o proj I obs n (dn\<alpha> \<union> A) dn\<beta> ooov\<alpha>)"
        unfolding OUT claims_of_append cl1 IHcl by simp
      also have "\<dots> = nssn_o proj I obs n ((dn\<alpha> \<union> A) \<union> claims_of os) dn\<beta>
                        (ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set os})
                     - nssn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>"
        using sub1 sub2 by blast
      finally show "claims_of out = nssn_o proj I obs n (dn\<alpha> \<union> claims_of (z # os)) dn\<beta>
            (ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set (z # os)})
            - nssn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>"
        unfolding Adv by (simp add: claims_of_append Un_assoc)
      show "pbnd (dn\<alpha> \<union> claims_of (z # os))"
        using IHpb unfolding Adv by (simp add: claims_of_append Un_assoc)
    qed
  qed
qed

subsection \<open>The full atomic negated-Since composite: prefix, \<beta>-batch, \<alpha>-batch\<close>

lemma negsince_atom_op_r_steps_full:
  assumes wf: "wf_negi_r I obs ooov\<alpha> ooov\<beta> n v\<alpha> v\<beta>"
      and refl: "robs_reflects \<pi> obs"
      and ext: "extend_rt x \<pi> = Some \<pi>'"
      and vo\<beta>: "rvalid_outputs dn\<beta> n o\<beta>"
      and vo\<alpha>: "rvalid_outputs dn\<alpha> m o\<alpha>"
      and pb\<alpha>: "pbnd dn\<alpha>"
      and advs: "\<forall>A. routput.Adv A \<in> set o\<alpha> \<longrightarrow> pbnd A"
      and st: "steps (negsince_atom_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                 (rii x @ map (roi (2::2)) o\<beta> @ map (roi (1::2)) o\<alpha>) = (out, M)"
      and obs2: "obs2 = (case x of rpin.TS i t \<Rightarrow> insert_into_obsseq i t obs | _ \<Rightarrow> obs)"
  shows "(\<exists>v\<alpha>' v\<beta>'. M = negsince_atom_op_r proj I n obs2 (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>) v\<alpha>' v\<beta>' \<and>
      wf_negi_r I obs2 (ooov\<alpha> \<union> {(v, k). routput.Val k v \<in> set o\<alpha>})
        (ooov\<beta> \<union> {(v, k). routput.Val k v \<in> set o\<beta>}) n v\<alpha>' v\<beta>') \<and>
   robs_reflects \<pi>' obs2 \<and>
   rvalid_outputs (nssn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>) n out \<and>
   {(v, k). routput.Val k v \<in> set out}
     = negsince_emitted_o proj I obs2 (dn\<alpha> \<union> claims_of o\<alpha>)
         (ooov\<alpha> \<union> {(v, k). routput.Val k v \<in> set o\<alpha>})
         (ooov\<beta> \<union> {(v, k). routput.Val k v \<in> set o\<beta>})
       - negsince_emitted_o proj I obs dn\<alpha> ooov\<alpha> ooov\<beta> \<and>
   claims_of out = nssn_o proj I obs2 n (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>)
                     (ooov\<alpha> \<union> {(v, k). routput.Val k v \<in> set o\<alpha>})
                 - nssn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha> \<and>
   pbnd (dn\<alpha> \<union> claims_of o\<alpha>)"
proof -
  let ?new\<beta> = "{(v, k). routput.Val k v \<in> set o\<beta>}"
  let ?new\<alpha> = "{(v, k). routput.Val k v \<in> set o\<alpha>}"
  have wfobs: "wf_obs_seq obs" using wf unfolding wf_negi_r_def by blast
  have fresh\<alpha>: "\<And>w k. routput.Val k w \<in> set o\<alpha> \<Longrightarrow> (w, k) \<notin> dn\<alpha>"
    using rvalid_outputs_val_fresh[OF vo\<alpha>] by blast
  have MAIN: "?thesis"
    if riie: "rii x = ([] :: (2, 'a) rinput list)" and refl': "robs_reflects \<pi>' obs"
       and obs2eq: "obs2 = obs"
  proof -
    obtain o1 M1 where s1:
      "steps (negsince_atom_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (map (roi (2::2)) o\<beta>) = (o1, M1)"
      by (metis surj_pair)
    obtain o2 M2 where s2: "steps M1 (map (roi (1::2)) o\<alpha>) = (o2, M2)" by (metis surj_pair)
    have OUT: "out = o1 @ o2" and MM: "M = M2"
      using st riie s1 s2 by (auto simp: steps_append split: prod.splits)
    from negsince_atom_op_r_steps_beta[OF wf vo\<beta> pb\<alpha> s1 refl] obtain v\<beta>2 where
      B1: "M1 = negsince_atom_op_r proj I n obs dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>) v\<alpha> v\<beta>2"
        "wf_negi_r I obs ooov\<alpha> (ooov\<beta> \<union> ?new\<beta>) n v\<alpha> v\<beta>2" and
      B2: "rvalid_outputs (nssn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>) n o1" and
      B3: "{(v, k). routput.Val k v \<in> set o1}
         = negsince_emitted_o proj I obs dn\<alpha> ooov\<alpha> (ooov\<beta> \<union> ?new\<beta>)
           - negsince_emitted_o proj I obs dn\<alpha> ooov\<alpha> ooov\<beta>" and
      B4: "claims_of o1 = nssn_o proj I obs n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>) ooov\<alpha>
         - nssn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>" by blast
    from negsince_atom_op_r_steps_alpha[OF B1(2) vo\<alpha> pb\<alpha> advs s2[unfolded B1(1)] refl] obtain v\<alpha>2 where
      A1: "M2 = negsince_atom_op_r proj I n obs (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>) v\<alpha>2 v\<beta>2"
        "wf_negi_r I obs (ooov\<alpha> \<union> ?new\<alpha>) (ooov\<beta> \<union> ?new\<beta>) n v\<alpha>2 v\<beta>2" and
      A2: "rvalid_outputs (nssn_o proj I obs n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>) ooov\<alpha>) n o2" and
      A3: "{(v, k). routput.Val k v \<in> set o2}
         = negsince_emitted_o proj I obs (dn\<alpha> \<union> claims_of o\<alpha>) (ooov\<alpha> \<union> ?new\<alpha>) (ooov\<beta> \<union> ?new\<beta>)
           - negsince_emitted_o proj I obs dn\<alpha> ooov\<alpha> (ooov\<beta> \<union> ?new\<beta>)" and
      A4: "claims_of o2 = nssn_o proj I obs n (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>)
             (ooov\<alpha> \<union> ?new\<alpha>)
         - nssn_o proj I obs n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>) ooov\<alpha>" and
      A5: "pbnd (dn\<alpha> \<union> claims_of o\<alpha>)" by blast
    have sub1: "nssn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>
              \<subseteq> nssn_o proj I obs n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>) ooov\<alpha>"
      by (intro nssn_o_mono) auto
    have sub2: "nssn_o proj I obs n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>) ooov\<alpha>
              \<subseteq> nssn_o proj I obs n (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>) (ooov\<alpha> \<union> ?new\<alpha>)"
      by (intro nssn_o_mono) auto
    have e01: "negsince_emitted_o proj I obs dn\<alpha> ooov\<alpha> ooov\<beta>
             \<subseteq> negsince_emitted_o proj I obs dn\<alpha> ooov\<alpha> (ooov\<beta> \<union> ?new\<beta>)"
      by (intro negsince_emitted_o_mono_\<beta>) auto
    have e12: "negsince_emitted_o proj I obs dn\<alpha> ooov\<alpha> (ooov\<beta> \<union> ?new\<beta>)
             \<subseteq> negsince_emitted_o proj I obs (dn\<alpha> \<union> claims_of o\<alpha>) (ooov\<alpha> \<union> ?new\<alpha>) (ooov\<beta> \<union> ?new\<beta>)"
    proof
      fix p assume "p \<in> negsince_emitted_o proj I obs dn\<alpha> ooov\<alpha> (ooov\<beta> \<union> ?new\<beta>)"
      then obtain w i j where p: "p = (w, i)" and ji: "j \<le> i"
        and q: "tp_qualifies I obs j i" and wit: "(w, j) \<in> ooov\<beta> \<union> ?new\<beta>"
        and ch: "\<forall>k \<in> {j<..i}. (proj w, k) \<in> dn\<alpha> \<and> (proj w, k) \<notin> ooov\<alpha>"
        unfolding negsince_emitted_o_def by blast
      have ch': "\<forall>k \<in> {j<..i}. (proj w, k) \<in> dn\<alpha> \<union> claims_of o\<alpha> \<and>
          (proj w, k) \<notin> ooov\<alpha> \<union> ?new\<alpha>"
      proof
        fix k assume k: "k \<in> {j<..i}"
        have inD: "(proj w, k) \<in> dn\<alpha>" and nv: "(proj w, k) \<notin> ooov\<alpha>" using ch k by auto
        have "(proj w, k) \<notin> ?new\<alpha>" using fresh\<alpha> inD by fastforce
        then show "(proj w, k) \<in> dn\<alpha> \<union> claims_of o\<alpha> \<and> (proj w, k) \<notin> ooov\<alpha> \<union> ?new\<alpha>"
          using inD nv by blast
      qed
      show "p \<in> negsince_emitted_o proj I obs (dn\<alpha> \<union> claims_of o\<alpha>) (ooov\<alpha> \<union> ?new\<alpha>) (ooov\<beta> \<union> ?new\<beta>)"
        unfolding negsince_emitted_o_def p using ji q wit ch' by blast
    qed
    show ?thesis
    proof (intro conjI)
      show "\<exists>v\<alpha>' v\<beta>'. M = negsince_atom_op_r proj I n obs2 (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>) v\<alpha>' v\<beta>' \<and>
          wf_negi_r I obs2 (ooov\<alpha> \<union> ?new\<alpha>) (ooov\<beta> \<union> ?new\<beta>) n v\<alpha>' v\<beta>'"
        using A1 MM obs2eq by auto
      show "robs_reflects \<pi>' obs2" using refl' obs2eq by simp
      have rd: "rout_D (nssn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>) o1
              = nssn_o proj I obs n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>) ooov\<alpha>"
        unfolding rout_D_conv B4 using sub1 by auto
      show "rvalid_outputs (nssn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>) n out"
        unfolding OUT rvalid_outputs_append_iff rd using B2 A2 by simp
      show "{(v, k). routput.Val k v \<in> set out}
          = negsince_emitted_o proj I obs2 (dn\<alpha> \<union> claims_of o\<alpha>) (ooov\<alpha> \<union> ?new\<alpha>) (ooov\<beta> \<union> ?new\<beta>)
            - negsince_emitted_o proj I obs dn\<alpha> ooov\<alpha> ooov\<beta>"
        unfolding OUT val_set_append B3 A3 obs2eq using e01 e12 by blast
      have "claims_of out = (nssn_o proj I obs n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>) ooov\<alpha>
              - nssn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>)
            \<union> (nssn_o proj I obs n (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>) (ooov\<alpha> \<union> ?new\<alpha>)
              - nssn_o proj I obs n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>) ooov\<alpha>)"
        unfolding OUT claims_of_append B4 A4 by simp
      also have "\<dots> = nssn_o proj I obs n (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>) (ooov\<alpha> \<union> ?new\<alpha>)
              - nssn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>"
        using sub1 sub2 by blast
      finally show "claims_of out
          = nssn_o proj I obs2 n (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>) (ooov\<alpha> \<union> ?new\<alpha>)
            - nssn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>" unfolding obs2eq .
      show "pbnd (dn\<alpha> \<union> claims_of o\<alpha>)" by (rule A5)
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
    obtain o0 M0 where s0: "step (negsince_atom_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rinput.TS i t) = (o0, M0)"
      by (metis surj_pair)
    obtain o1 M1 where s1: "steps M0 (map (roi (2::2)) o\<beta>) = (o1, M1)" by (metis surj_pair)
    obtain o2 M2 where s2: "steps M1 (map (roi (1::2)) o\<alpha>) = (o2, M2)" by (metis surj_pair)
    have riiTS: "rii x = [rinput.TS i t]" unfolding TS by simp
    have s\<beta>\<alpha>: "steps M0 (map (roi (2::2)) o\<beta> @ map (roi (1::2)) o\<alpha>) = (o1 @ o2, M2)"
      by (simp add: steps_append s1 s2)
    have stfull: "steps (negsince_atom_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
        (rii x @ map (roi (2::2)) o\<beta> @ map (roi (1::2)) o\<alpha>) = (o0 @ (o1 @ o2), M2)"
      unfolding riiTS
      by (simp only: append_Cons append_Nil steps_Cons Let_def prod.case s0 s\<beta>\<alpha>)
    have OUT: "out = o0 @ o1 @ o2" and MM: "M = M2"
      using st stfull by auto
    have ln\<beta>: "\<forall>(w, k) \<in> set v\<beta>. length w = n" using wf unfolding wf_negi_r_def by auto
    have inv: "set v\<alpha> = ooov\<alpha>" "set v\<beta> = ooov\<beta>"
      using wf unfolding wf_negi_r_def by auto
    from negsince_atom_op_r_step_TS[OF s0] have
      M0eq: "M0 = negsince_atom_op_r proj I n ?obs' dn\<alpha> dn\<beta> v\<alpha> v\<beta>" and
      o0eq0: "o0 = emit_delta (negsince_emitted_o proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>))
               (negsince_emitted_o proj I ?obs' dn\<alpha> (set v\<alpha>) (set v\<beta>))
             @ [routput.Adv (nssn_o proj I ?obs' n dn\<alpha> dn\<beta> (set v\<alpha>)
                             - nssn_o proj I obs n dn\<alpha> dn\<beta> (set v\<alpha>))]" and
      cl00: "claims_of o0 = nssn_o proj I ?obs' n dn\<alpha> dn\<beta> (set v\<alpha>)
                           - nssn_o proj I obs n dn\<alpha> dn\<beta> (set v\<alpha>)" by auto
    have o0eq: "o0 = emit_delta (negsince_emitted_o proj I obs dn\<alpha> ooov\<alpha> (set v\<beta>))
               (negsince_emitted_o proj I ?obs' dn\<alpha> ooov\<alpha> (set v\<beta>))
             @ [routput.Adv (nssn_o proj I ?obs' n dn\<alpha> dn\<beta> ooov\<alpha>
                             - nssn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>)]"
      using o0eq0 unfolding inv(1) .
    have cl0: "claims_of o0 = nssn_o proj I ?obs' n dn\<alpha> dn\<beta> ooov\<alpha>
                           - nssn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>"
      using cl00 unfolding inv(1) .
    have wf': "wf_negi_r I ?obs' ooov\<alpha> ooov\<beta> n v\<alpha> v\<beta>" by (rule wf_negi_r_TS[OF wf refl extTS])
    from negsince_atom_op_r_steps_beta[OF wf' vo\<beta> pb\<alpha> s1[unfolded M0eq] refl'] obtain v\<beta>2 where
      B1: "M1 = negsince_atom_op_r proj I n ?obs' dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>) v\<alpha> v\<beta>2"
        "wf_negi_r I ?obs' ooov\<alpha> (ooov\<beta> \<union> ?new\<beta>) n v\<alpha> v\<beta>2" and
      B2: "rvalid_outputs (nssn_o proj I ?obs' n dn\<alpha> dn\<beta> ooov\<alpha>) n o1" and
      B3: "{(v, k). routput.Val k v \<in> set o1}
         = negsince_emitted_o proj I ?obs' dn\<alpha> ooov\<alpha> (ooov\<beta> \<union> ?new\<beta>)
           - negsince_emitted_o proj I ?obs' dn\<alpha> ooov\<alpha> ooov\<beta>" and
      B4: "claims_of o1 = nssn_o proj I ?obs' n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>) ooov\<alpha>
         - nssn_o proj I ?obs' n dn\<alpha> dn\<beta> ooov\<alpha>" by blast
    from negsince_atom_op_r_steps_alpha[OF B1(2) vo\<alpha> pb\<alpha> advs s2[unfolded B1(1)] refl'] obtain v\<alpha>2 where
      A1: "M2 = negsince_atom_op_r proj I n ?obs' (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>) v\<alpha>2 v\<beta>2"
        "wf_negi_r I ?obs' (ooov\<alpha> \<union> ?new\<alpha>) (ooov\<beta> \<union> ?new\<beta>) n v\<alpha>2 v\<beta>2" and
      A2: "rvalid_outputs (nssn_o proj I ?obs' n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>) ooov\<alpha>) n o2" and
      A3: "{(v, k). routput.Val k v \<in> set o2}
         = negsince_emitted_o proj I ?obs' (dn\<alpha> \<union> claims_of o\<alpha>) (ooov\<alpha> \<union> ?new\<alpha>) (ooov\<beta> \<union> ?new\<beta>)
           - negsince_emitted_o proj I ?obs' dn\<alpha> ooov\<alpha> (ooov\<beta> \<union> ?new\<beta>)" and
      A4: "claims_of o2 = nssn_o proj I ?obs' n (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>)
             (ooov\<alpha> \<union> ?new\<alpha>)
         - nssn_o proj I ?obs' n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>) ooov\<alpha>" and
      A5: "pbnd (dn\<alpha> \<union> claims_of o\<alpha>)" by blast
    have smono: "nssn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha> \<subseteq> nssn_o proj I ?obs' n dn\<alpha> dn\<beta> ooov\<alpha>"
      unfolding nssn_o_rt[OF refl] nssn_o_rt[OF refl']
      by (rule nssn_rextends[OF extend_rt_rextends[OF extTS]])
    have sub1: "nssn_o proj I ?obs' n dn\<alpha> dn\<beta> ooov\<alpha>
              \<subseteq> nssn_o proj I ?obs' n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>) ooov\<alpha>"
      by (intro nssn_o_mono) auto
    have sub2: "nssn_o proj I ?obs' n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>) ooov\<alpha>
              \<subseteq> nssn_o proj I ?obs' n (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>) (ooov\<alpha> \<union> ?new\<alpha>)"
      by (intro nssn_o_mono) auto
    have qm: "\<And>j k. tp_qualifies I obs j k \<Longrightarrow> tp_qualifies I ?obs' j k"
      using tp_qualifies_TS_mono[OF refl wfobs extTS] by blast
    have e0: "negsince_emitted_o proj I obs dn\<alpha> ooov\<alpha> ooov\<beta>
            \<subseteq> negsince_emitted_o proj I ?obs' dn\<alpha> ooov\<alpha> ooov\<beta>"
      by (rule negsince_emitted_o_obs_mono[OF qm])
    have e01: "negsince_emitted_o proj I ?obs' dn\<alpha> ooov\<alpha> ooov\<beta>
             \<subseteq> negsince_emitted_o proj I ?obs' dn\<alpha> ooov\<alpha> (ooov\<beta> \<union> ?new\<beta>)"
      by (intro negsince_emitted_o_mono_\<beta>) auto
    have e12: "negsince_emitted_o proj I ?obs' dn\<alpha> ooov\<alpha> (ooov\<beta> \<union> ?new\<beta>)
             \<subseteq> negsince_emitted_o proj I ?obs' (dn\<alpha> \<union> claims_of o\<alpha>) (ooov\<alpha> \<union> ?new\<alpha>) (ooov\<beta> \<union> ?new\<beta>)"
    proof
      fix p assume "p \<in> negsince_emitted_o proj I ?obs' dn\<alpha> ooov\<alpha> (ooov\<beta> \<union> ?new\<beta>)"
      then obtain w i' j where p: "p = (w, i')" and ji: "j \<le> i'"
        and q: "tp_qualifies I ?obs' j i'" and wit: "(w, j) \<in> ooov\<beta> \<union> ?new\<beta>"
        and ch: "\<forall>k \<in> {j<..i'}. (proj w, k) \<in> dn\<alpha> \<and> (proj w, k) \<notin> ooov\<alpha>"
        unfolding negsince_emitted_o_def by blast
      have ch': "\<forall>k \<in> {j<..i'}. (proj w, k) \<in> dn\<alpha> \<union> claims_of o\<alpha> \<and>
          (proj w, k) \<notin> ooov\<alpha> \<union> ?new\<alpha>"
      proof
        fix k assume k: "k \<in> {j<..i'}"
        have inD: "(proj w, k) \<in> dn\<alpha>" and nv: "(proj w, k) \<notin> ooov\<alpha>" using ch k by auto
        have "(proj w, k) \<notin> ?new\<alpha>" using fresh\<alpha> inD by fastforce
        then show "(proj w, k) \<in> dn\<alpha> \<union> claims_of o\<alpha> \<and> (proj w, k) \<notin> ooov\<alpha> \<union> ?new\<alpha>"
          using inD nv by blast
      qed
      show "p \<in> negsince_emitted_o proj I ?obs' (dn\<alpha> \<union> claims_of o\<alpha>) (ooov\<alpha> \<union> ?new\<alpha>) (ooov\<beta> \<union> ?new\<beta>)"
        unfolding negsince_emitted_o_def p using ji q wit ch' by blast
    qed
    obtain N where N: "\<forall>(a, k) \<in> dn\<alpha>. k < N" using pb\<alpha> unfolding pbnd_def by blast
    have fin0: "finite (negsince_emitted_o proj I ?obs' dn\<alpha> ooov\<alpha> (set v\<beta>)
                        - negsince_emitted_o proj I obs dn\<alpha> ooov\<alpha> (set v\<beta>))"
      by (rule finite_subset[OF Diff_subset negsince_emitted_o_finite[OF N]])
    show ?thesis
    proof (intro conjI)
      show "\<exists>v\<alpha>' v\<beta>'. M = negsince_atom_op_r proj I n obs2 (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>) v\<alpha>' v\<beta>' \<and>
          wf_negi_r I obs2 (ooov\<alpha> \<union> ?new\<alpha>) (ooov\<beta> \<union> ?new\<beta>) n v\<alpha>' v\<beta>'"
        using A1 MM obs2' by auto
      show "robs_reflects \<pi>' obs2" using refl' obs2' by simp
      have vo_ts: "rvalid_outputs (nssn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>) n
                     (emit_delta (negsince_emitted_o proj I obs dn\<alpha> ooov\<alpha> (set v\<beta>))
                       (negsince_emitted_o proj I ?obs' dn\<alpha> ooov\<alpha> (set v\<beta>)))"
        by (rule rvalid_outputs_all_Val_gen[OF negsince_ts_fresh_a[OF refl wfobs extTS pb\<alpha> ln\<beta>]])
      have vo_o0: "rvalid_outputs (nssn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>) n o0"
        unfolding o0eq rvalid_outputs_append_iff
        by (auto simp: vo_ts rout_D_conv emit_delta_claims)
      have rd0: "rout_D (nssn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>) o0
               = nssn_o proj I ?obs' n dn\<alpha> dn\<beta> ooov\<alpha>"
        unfolding rout_D_conv cl0 using smono by auto
      have rd1: "rout_D (nssn_o proj I ?obs' n dn\<alpha> dn\<beta> ooov\<alpha>) o1
               = nssn_o proj I ?obs' n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>) ooov\<alpha>"
        unfolding rout_D_conv B4 using sub1 by auto
      show "rvalid_outputs (nssn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>) n out"
        unfolding OUT rvalid_outputs_append_iff rd0 rd1 using vo_o0 B2 A2 by simp
      have o0set: "{(v, k). routput.Val k v \<in> set o0}
                 = negsince_emitted_o proj I ?obs' dn\<alpha> ooov\<alpha> ooov\<beta>
                   - negsince_emitted_o proj I obs dn\<alpha> ooov\<alpha> ooov\<beta>"
        unfolding o0eq val_set_append emit_delta_val_set[OF fin0] using inv by auto
      show "{(v, k). routput.Val k v \<in> set out}
          = negsince_emitted_o proj I obs2 (dn\<alpha> \<union> claims_of o\<alpha>) (ooov\<alpha> \<union> ?new\<alpha>) (ooov\<beta> \<union> ?new\<beta>)
            - negsince_emitted_o proj I obs dn\<alpha> ooov\<alpha> ooov\<beta>"
        unfolding OUT val_set_append o0set B3 A3 obs2' using e0 e01 e12 by blast
      have "claims_of out = (nssn_o proj I ?obs' n dn\<alpha> dn\<beta> ooov\<alpha>
            - nssn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>)
            \<union> ((nssn_o proj I ?obs' n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>) ooov\<alpha>
                - nssn_o proj I ?obs' n dn\<alpha> dn\<beta> ooov\<alpha>)
            \<union> (nssn_o proj I ?obs' n (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>) (ooov\<alpha> \<union> ?new\<alpha>)
               - nssn_o proj I ?obs' n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>) ooov\<alpha>))"
        unfolding OUT claims_of_append cl0 B4 A4 by (simp add: emit_delta_claims)
      also have "\<dots> = nssn_o proj I ?obs' n (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>) (ooov\<alpha> \<union> ?new\<alpha>)
                     - nssn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>"
        using smono sub1 sub2 by blast
      finally show "claims_of out
          = nssn_o proj I obs2 n (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>) (ooov\<alpha> \<union> ?new\<alpha>)
            - nssn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>" unfolding obs2' .
      show "pbnd (dn\<alpha> \<union> claims_of o\<alpha>)" by (rule A5)
    qed
  qed
qed

subsection \<open>Batch capstone over the \<beta>-channel of the atomic negated Until\<close>

lemma neguntil_atom_op_r_steps_beta:
  "wf_negi_r I obs ooov\<alpha> ooov\<beta> n v\<alpha> v\<beta> \<Longrightarrow> rvalid_outputs dn\<beta> n o\<beta> \<Longrightarrow> pbnd dn\<alpha> \<Longrightarrow>
   steps (neguntil_atom_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (map (roi (2::2)) o\<beta>) = (out, M) \<Longrightarrow>
   robs_reflects \<pi> obs \<Longrightarrow>
   (\<exists>v\<beta>'. M = neguntil_atom_op_r proj I n obs dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>) v\<alpha> v\<beta>' \<and>
      wf_negi_r I obs ooov\<alpha> (ooov\<beta> \<union> {(v, i). routput.Val i v \<in> set o\<beta>}) n v\<alpha> v\<beta>') \<and>
   rvalid_outputs (nusn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>) n out \<and>
   {(v, i). routput.Val i v \<in> set out}
     = neguntil_emitted_o proj I obs dn\<alpha> ooov\<alpha> (ooov\<beta> \<union> {(v, i). routput.Val i v \<in> set o\<beta>})
       - neguntil_emitted_o proj I obs dn\<alpha> ooov\<alpha> ooov\<beta> \<and>
   claims_of out = nusn_o proj I obs n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>) ooov\<alpha>
                   - nusn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>"
proof (induct o\<beta> arbitrary: dn\<beta> ooov\<beta> v\<beta> out M)
  case Nil
  then have "out = []" "M = neguntil_atom_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>" by simp_all
  then show ?case using Nil.prems(1) by auto
next
  case (Cons z os)
  obtain o1 M1 where s1: "step (neguntil_atom_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (roi (2::2) z) = (o1, M1)"
    by (metis surj_pair)
  obtain o2 M2 where s2: "steps M1 (map (roi (2::2)) os) = (o2, M2)" by (metis surj_pair)
  have decomp: "steps (neguntil_atom_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (map (roi (2::2)) (z # os))
              = (o1 @ o2, M2)"
    by (simp only: list.map steps_Cons Let_def prod.case s1 s2)
  have OUT: "out = o1 @ o2" and MM: "M = M2" using Cons.prems(4) decomp by simp_all
  have inv: "set v\<alpha> = ooov\<alpha>" "set v\<beta> = ooov\<beta>"
    using Cons.prems(1) unfolding wf_negi_r_def by auto
  obtain N where N: "\<forall>(a, k) \<in> dn\<alpha>. k < N" using Cons.prems(3) unfolding pbnd_def by blast
  show ?case
  proof (cases z)
    case (Val i v)
    have hv: "(v, i) \<notin> dn\<beta>" and lv: "length v = n" and vo': "rvalid_outputs dn\<beta> n os"
      using Cons.prems(2) unfolding Val by auto
    have s1v: "step (neguntil_atom_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rinput.Val 2 i v) = (o1, M1)"
      using s1 unfolding Val roi.simps .
    from neguntil_atom_op_r_step_Valb[OF s1v] have
      o1eq: "o1 = emit_delta (neguntil_emitted_o proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>))
                    (neguntil_emitted_o proj I obs dn\<alpha> (set v\<alpha>) (set ((v, i) # v\<beta>)))" and
      M1eq: "M1 = neguntil_atom_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> ((v, i) # v\<beta>)" and
      cl1: "claims_of o1 = {}" by auto
    have wf1: "wf_negi_r I obs ooov\<alpha> (insert (v, i) ooov\<beta>) n v\<alpha> ((v, i) # v\<beta>)"
      using Cons.prems(1) lv unfolding wf_negi_r_def by auto
    from Cons.hyps[OF wf1 vo' Cons.prems(3) s2[unfolded M1eq] Cons.prems(5)] obtain v\<beta>2 where
      IHstate: "M2 = neguntil_atom_op_r proj I n obs dn\<alpha> (dn\<beta> \<union> claims_of os) v\<alpha> v\<beta>2"
        "wf_negi_r I obs ooov\<alpha>
           (insert (v, i) ooov\<beta> \<union> {(w, k). routput.Val k w \<in> set os}) n v\<alpha> v\<beta>2" and
      IHvo: "rvalid_outputs (nusn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>) n o2" and
      IHvd: "{(w, k). routput.Val k w \<in> set o2}
           = neguntil_emitted_o proj I obs dn\<alpha> ooov\<alpha>
               (insert (v, i) ooov\<beta> \<union> {(w, k). routput.Val k w \<in> set os})
             - neguntil_emitted_o proj I obs dn\<alpha> ooov\<alpha> (insert (v, i) ooov\<beta>)" and
      IHcl: "claims_of o2 = nusn_o proj I obs n dn\<alpha> (dn\<beta> \<union> claims_of os) ooov\<alpha>
             - nusn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>" by blast
    have fin1: "finite (neguntil_emitted_o proj I obs dn\<alpha> (set v\<alpha>) (set ((v, i) # v\<beta>))
                        - neguntil_emitted_o proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>))"
      by (rule finite_subset[OF Diff_subset neguntil_emitted_o_finite[OF N]])
    have o1set: "{(w, k). routput.Val k w \<in> set o1}
               = neguntil_emitted_o proj I obs dn\<alpha> ooov\<alpha> (insert (v, i) ooov\<beta>)
                 - neguntil_emitted_o proj I obs dn\<alpha> ooov\<alpha> ooov\<beta>"
      unfolding o1eq emit_delta_val_set[OF fin1] using inv by simp
    show ?thesis
    proof (intro conjI)
      have setq: "insert (v, i) ooov\<beta> \<union> {(w, k). routput.Val k w \<in> set os}
                = ooov\<beta> \<union> {(w, k). routput.Val k w \<in> set (z # os)}" unfolding Val by auto
      show "\<exists>v\<beta>'. M = neguntil_atom_op_r proj I n obs dn\<alpha> (dn\<beta> \<union> claims_of (z # os)) v\<alpha> v\<beta>' \<and>
          wf_negi_r I obs ooov\<alpha> (ooov\<beta> \<union> {(w, k). routput.Val k w \<in> set (z # os)}) n v\<alpha> v\<beta>'"
        using IHstate MM setq unfolding Val by auto
      have vo_o1: "rvalid_outputs (nusn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>) n o1"
        unfolding o1eq inv(1)[symmetric]
        by (rule rvalid_outputs_all_Val_gen[OF neguntil_beta_fresh_a[OF Cons.prems(3) hv lv Cons.prems(5)]])
      have rd: "rout_D (nusn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>) o1
              = nusn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>"
        unfolding rout_D_conv cl1 by simp
      show "rvalid_outputs (nusn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>) n out"
        unfolding OUT rvalid_outputs_append_iff rd using vo_o1 IHvo by simp
      have m01: "neguntil_emitted_o proj I obs dn\<alpha> ooov\<alpha> ooov\<beta>
               \<subseteq> neguntil_emitted_o proj I obs dn\<alpha> ooov\<alpha> (insert (v, i) ooov\<beta>)"
        by (intro neguntil_emitted_o_mono_\<beta>) auto
      have m12: "neguntil_emitted_o proj I obs dn\<alpha> ooov\<alpha> (insert (v, i) ooov\<beta>)
               \<subseteq> neguntil_emitted_o proj I obs dn\<alpha> ooov\<alpha>
                   (insert (v, i) ooov\<beta> \<union> {(w, k). routput.Val k w \<in> set os})"
        by (intro neguntil_emitted_o_mono_\<beta>) auto
      show "{(w, k). routput.Val k w \<in> set out}
          = neguntil_emitted_o proj I obs dn\<alpha> ooov\<alpha> (ooov\<beta> \<union> {(w, k). routput.Val k w \<in> set (z # os)})
            - neguntil_emitted_o proj I obs dn\<alpha> ooov\<alpha> ooov\<beta>"
        unfolding OUT val_set_append o1set IHvd setq[symmetric] using m01 m12 by blast
      show "claims_of out = nusn_o proj I obs n dn\<alpha> (dn\<beta> \<union> claims_of (z # os)) ooov\<alpha>
            - nusn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>"
        unfolding OUT Val claims_of_append cl1 IHcl by simp
    qed
  next
    case (Adv A)
    have fr: "A \<inter> dn\<beta> = {}" and vo': "rvalid_outputs (dn\<beta> \<union> A) n os"
      using Cons.prems(2) unfolding Adv by auto
    have s1a: "step (neguntil_atom_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rinput.Adv 2 A) = (o1, M1)"
      using s1 unfolding Adv roi.simps .
    from neguntil_atom_op_r_step_Advb[OF s1a] have
      M1eq: "M1 = neguntil_atom_op_r proj I n obs dn\<alpha> (dn\<beta> \<union> A) v\<alpha> v\<beta>" and
      o1eq0: "o1 = [routput.Adv (nusn_o proj I obs n dn\<alpha> (dn\<beta> \<union> A) (set v\<alpha>)
                                - nusn_o proj I obs n dn\<alpha> dn\<beta> (set v\<alpha>))]" and
      cl10: "claims_of o1 = nusn_o proj I obs n dn\<alpha> (dn\<beta> \<union> A) (set v\<alpha>)
                           - nusn_o proj I obs n dn\<alpha> dn\<beta> (set v\<alpha>)" by auto
    have o1eq: "o1 = [routput.Adv (nusn_o proj I obs n dn\<alpha> (dn\<beta> \<union> A) ooov\<alpha>
                                - nusn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>)]"
      using o1eq0 unfolding inv(1) .
    have cl1: "claims_of o1 = nusn_o proj I obs n dn\<alpha> (dn\<beta> \<union> A) ooov\<alpha>
                           - nusn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>"
      using cl10 unfolding inv(1) .
    from Cons.hyps[OF Cons.prems(1) vo' Cons.prems(3) s2[unfolded M1eq] Cons.prems(5)] obtain v\<beta>2 where
      IHstate: "M2 = neguntil_atom_op_r proj I n obs dn\<alpha> ((dn\<beta> \<union> A) \<union> claims_of os) v\<alpha> v\<beta>2"
        "wf_negi_r I obs ooov\<alpha> (ooov\<beta> \<union> {(w, k). routput.Val k w \<in> set os}) n v\<alpha> v\<beta>2" and
      IHvo: "rvalid_outputs (nusn_o proj I obs n dn\<alpha> (dn\<beta> \<union> A) ooov\<alpha>) n o2" and
      IHvd: "{(w, k). routput.Val k w \<in> set o2}
           = neguntil_emitted_o proj I obs dn\<alpha> ooov\<alpha> (ooov\<beta> \<union> {(w, k). routput.Val k w \<in> set os})
             - neguntil_emitted_o proj I obs dn\<alpha> ooov\<alpha> ooov\<beta>" and
      IHcl: "claims_of o2 = nusn_o proj I obs n dn\<alpha> ((dn\<beta> \<union> A) \<union> claims_of os) ooov\<alpha>
             - nusn_o proj I obs n dn\<alpha> (dn\<beta> \<union> A) ooov\<alpha>" by blast
    have sub1: "nusn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha> \<subseteq> nusn_o proj I obs n dn\<alpha> (dn\<beta> \<union> A) ooov\<alpha>"
      by (intro nusn_o_mono) auto
    have sub2: "nusn_o proj I obs n dn\<alpha> (dn\<beta> \<union> A) ooov\<alpha>
              \<subseteq> nusn_o proj I obs n dn\<alpha> ((dn\<beta> \<union> A) \<union> claims_of os) ooov\<alpha>"
      by (intro nusn_o_mono) auto
    show ?thesis
    proof (intro conjI)
      show "\<exists>v\<beta>'. M = neguntil_atom_op_r proj I n obs dn\<alpha> (dn\<beta> \<union> claims_of (z # os)) v\<alpha> v\<beta>' \<and>
          wf_negi_r I obs ooov\<alpha> (ooov\<beta> \<union> {(w, k). routput.Val k w \<in> set (z # os)}) n v\<alpha> v\<beta>'"
        using IHstate MM unfolding Adv by (auto simp: claims_of_append Un_assoc)
      have rd: "rout_D (nusn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>) o1
              = nusn_o proj I obs n dn\<alpha> (dn\<beta> \<union> A) ooov\<alpha>"
        unfolding rout_D_conv cl1 using sub1 by auto
      have vo_o1: "rvalid_outputs (nusn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>) n o1"
        unfolding o1eq by auto
      show "rvalid_outputs (nusn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>) n out"
        unfolding OUT rvalid_outputs_append_iff rd using vo_o1 IHvo by simp
      show "{(w, k). routput.Val k w \<in> set out}
          = neguntil_emitted_o proj I obs dn\<alpha> ooov\<alpha> (ooov\<beta> \<union> {(w, k). routput.Val k w \<in> set (z # os)})
            - neguntil_emitted_o proj I obs dn\<alpha> ooov\<alpha> ooov\<beta>"
        unfolding OUT Adv using IHvd o1eq by auto
      have "claims_of out = (nusn_o proj I obs n dn\<alpha> (dn\<beta> \<union> A) ooov\<alpha>
              - nusn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>)
              \<union> (nusn_o proj I obs n dn\<alpha> ((dn\<beta> \<union> A) \<union> claims_of os) ooov\<alpha>
                 - nusn_o proj I obs n dn\<alpha> (dn\<beta> \<union> A) ooov\<alpha>)"
        unfolding OUT claims_of_append cl1 IHcl by simp
      also have "\<dots> = nusn_o proj I obs n dn\<alpha> ((dn\<beta> \<union> A) \<union> claims_of os) ooov\<alpha>
                     - nusn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>"
        using sub1 sub2 by blast
      finally show "claims_of out = nusn_o proj I obs n dn\<alpha> (dn\<beta> \<union> claims_of (z # os)) ooov\<alpha>
            - nusn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>"
        unfolding Adv by (simp add: claims_of_append Un_assoc)
    qed
  qed
qed

subsection \<open>Batch capstone over the \<alpha>-channel of the atomic negated Until\<close>

lemma neguntil_atom_op_r_steps_alpha:
  "wf_negi_r I obs ooov\<alpha> ooov\<beta> n v\<alpha> v\<beta> \<Longrightarrow> rvalid_outputs dn\<alpha> m o\<alpha> \<Longrightarrow> pbnd dn\<alpha> \<Longrightarrow>
   (\<forall>A. routput.Adv A \<in> set o\<alpha> \<longrightarrow> pbnd A) \<Longrightarrow>
   steps (neguntil_atom_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (map (roi (1::2)) o\<alpha>) = (out, M) \<Longrightarrow>
   robs_reflects \<pi> obs \<Longrightarrow>
   (\<exists>v\<alpha>'. M = neguntil_atom_op_r proj I n obs (dn\<alpha> \<union> claims_of o\<alpha>) dn\<beta> v\<alpha>' v\<beta> \<and>
      wf_negi_r I obs (ooov\<alpha> \<union> {(v, i). routput.Val i v \<in> set o\<alpha>}) ooov\<beta> n v\<alpha>' v\<beta>) \<and>
   rvalid_outputs (nusn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>) n out \<and>
   {(v, i). routput.Val i v \<in> set out}
     = neguntil_emitted_o proj I obs (dn\<alpha> \<union> claims_of o\<alpha>)
         (ooov\<alpha> \<union> {(v, i). routput.Val i v \<in> set o\<alpha>}) ooov\<beta>
       - neguntil_emitted_o proj I obs dn\<alpha> ooov\<alpha> ooov\<beta> \<and>
   claims_of out = nusn_o proj I obs n (dn\<alpha> \<union> claims_of o\<alpha>) dn\<beta>
                     (ooov\<alpha> \<union> {(v, i). routput.Val i v \<in> set o\<alpha>})
                   - nusn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha> \<and>
   pbnd (dn\<alpha> \<union> claims_of o\<alpha>)"
proof (induct o\<alpha> arbitrary: dn\<alpha> ooov\<alpha> v\<alpha> out M)
  case Nil
  then have "out = []" "M = neguntil_atom_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>" by simp_all
  then show ?case using Nil.prems(1,3) by auto
next
  case (Cons z os)
  obtain o1 M1 where s1: "step (neguntil_atom_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (roi (1::2) z) = (o1, M1)"
    by (metis surj_pair)
  obtain o2 M2 where s2: "steps M1 (map (roi (1::2)) os) = (o2, M2)" by (metis surj_pair)
  have decomp: "steps (neguntil_atom_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (map (roi (1::2)) (z # os))
              = (o1 @ o2, M2)"
    by (simp only: list.map steps_Cons Let_def prod.case s1 s2)
  have OUT: "out = o1 @ o2" and MM: "M = M2" using Cons.prems(5) decomp by simp_all
  have inv: "set v\<alpha> = ooov\<alpha>" "set v\<beta> = ooov\<beta>"
    using Cons.prems(1) unfolding wf_negi_r_def by auto
  have ln\<beta>: "\<forall>(w, k) \<in> set v\<beta>. length w = n"
    using Cons.prems(1) unfolding wf_negi_r_def by auto
  show ?case
  proof (cases z)
    case (Val i v)
    have hv: "(v, i) \<notin> dn\<alpha>" and vo': "rvalid_outputs dn\<alpha> m os"
      using Cons.prems(2) unfolding Val by auto
    have advs': "\<forall>A. routput.Adv A \<in> set os \<longrightarrow> pbnd A"
      using Cons.prems(4) unfolding Val by auto
    have s1v: "step (neguntil_atom_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rinput.Val 1 i v) = (o1, M1)"
      using s1 unfolding Val roi.simps .
    from neguntil_atom_op_r_step_Vala[OF s1v] have
      o1eq0: "o1 = emit_delta (neguntil_emitted_o proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>))
                    (neguntil_emitted_o proj I obs dn\<alpha> (set ((v, i) # v\<alpha>)) (set v\<beta>))
                  @ [routput.Adv (nusn_o proj I obs n dn\<alpha> dn\<beta> (set ((v, i) # v\<alpha>))
                                  - nusn_o proj I obs n dn\<alpha> dn\<beta> (set v\<alpha>))]" and
      M1eq: "M1 = neguntil_atom_op_r proj I n obs dn\<alpha> dn\<beta> ((v, i) # v\<alpha>) v\<beta>" and
      cl10: "claims_of o1 = nusn_o proj I obs n dn\<alpha> dn\<beta> (set ((v, i) # v\<alpha>))
                            - nusn_o proj I obs n dn\<alpha> dn\<beta> (set v\<alpha>)" by auto
    have setins: "set ((v, i) # v\<alpha>) = insert (v, i) ooov\<alpha>" using inv(1) by simp
    have neut: "neguntil_emitted_o proj I obs dn\<alpha> (set ((v, i) # v\<alpha>)) (set v\<beta>)
              = neguntil_emitted_o proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>)"
      using neguntil_emitted_o_alphaval_neutral[OF hv] by simp
    have neutI: "neguntil_emitted_o proj I obs dn\<alpha> (insert (v, i) ooov\<alpha>) (set v\<beta>)
              = neguntil_emitted_o proj I obs dn\<alpha> ooov\<alpha> (set v\<beta>)"
      using neut unfolding setins inv(1) .
    have o1eq: "o1 = [routput.Adv (nusn_o proj I obs n dn\<alpha> dn\<beta> (insert (v, i) ooov\<alpha>)
                                  - nusn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>)]"
      using o1eq0 unfolding setins inv(1) neutI by simp
    have cl1: "claims_of o1 = nusn_o proj I obs n dn\<alpha> dn\<beta> (insert (v, i) ooov\<alpha>)
                            - nusn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>"
      using cl10 unfolding setins inv(1) .
    have neutS: "neguntil_emitted_o proj I obs dn\<alpha> (insert (v, i) ooov\<alpha>) ooov\<beta>
               = neguntil_emitted_o proj I obs dn\<alpha> ooov\<alpha> ooov\<beta>"
      by (rule neguntil_emitted_o_alphaval_neutral[OF hv])
    have wf1: "wf_negi_r I obs (insert (v, i) ooov\<alpha>) ooov\<beta> n ((v, i) # v\<alpha>) v\<beta>"
      using Cons.prems(1) unfolding wf_negi_r_def by auto
    from Cons.hyps[OF wf1 vo' Cons.prems(3) advs' s2[unfolded M1eq] Cons.prems(6)] obtain v\<alpha>2 where
      IHstate: "M2 = neguntil_atom_op_r proj I n obs (dn\<alpha> \<union> claims_of os) dn\<beta> v\<alpha>2 v\<beta>"
        "wf_negi_r I obs
           (insert (v, i) ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set os}) ooov\<beta> n v\<alpha>2 v\<beta>" and
      IHvo: "rvalid_outputs (nusn_o proj I obs n dn\<alpha> dn\<beta> (insert (v, i) ooov\<alpha>)) n o2" and
      IHvd: "{(w, k). routput.Val k w \<in> set o2}
           = neguntil_emitted_o proj I obs (dn\<alpha> \<union> claims_of os)
               (insert (v, i) ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set os}) ooov\<beta>
             - neguntil_emitted_o proj I obs dn\<alpha> (insert (v, i) ooov\<alpha>) ooov\<beta>" and
      IHcl: "claims_of o2 = nusn_o proj I obs n (dn\<alpha> \<union> claims_of os) dn\<beta>
               (insert (v, i) ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set os})
             - nusn_o proj I obs n dn\<alpha> dn\<beta> (insert (v, i) ooov\<alpha>)" and
      IHpb: "pbnd (dn\<alpha> \<union> claims_of os)" by blast
    have sub1: "nusn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>
              \<subseteq> nusn_o proj I obs n dn\<alpha> dn\<beta> (insert (v, i) ooov\<alpha>)"
      by (intro nusn_o_mono) auto
    have sub2: "nusn_o proj I obs n dn\<alpha> dn\<beta> (insert (v, i) ooov\<alpha>)
              \<subseteq> nusn_o proj I obs n (dn\<alpha> \<union> claims_of os) dn\<beta>
                  (insert (v, i) ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set os})"
      by (intro nusn_o_mono) auto
    show ?thesis
    proof (intro conjI)
      have setq: "insert (v, i) ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set os}
                = ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set (z # os)}" unfolding Val by auto
      show "\<exists>v\<alpha>'. M = neguntil_atom_op_r proj I n obs (dn\<alpha> \<union> claims_of (z # os)) dn\<beta> v\<alpha>' v\<beta> \<and>
          wf_negi_r I obs (ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set (z # os)}) ooov\<beta> n v\<alpha>' v\<beta>"
        using IHstate MM setq unfolding Val by auto
      have rd: "rout_D (nusn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>) o1
              = nusn_o proj I obs n dn\<alpha> dn\<beta> (insert (v, i) ooov\<alpha>)"
        unfolding rout_D_conv cl1 using sub1 by auto
      have vo_o1: "rvalid_outputs (nusn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>) n o1"
        unfolding o1eq by auto
      show "rvalid_outputs (nusn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>) n out"
        unfolding OUT rvalid_outputs_append_iff rd using vo_o1 IHvo by simp
      have o1nilv: "{(w, k). routput.Val k w \<in> set o1} = {}" unfolding o1eq by simp
      show "{(w, k). routput.Val k w \<in> set out}
          = neguntil_emitted_o proj I obs (dn\<alpha> \<union> claims_of (z # os))
              (ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set (z # os)}) ooov\<beta>
            - neguntil_emitted_o proj I obs dn\<alpha> ooov\<alpha> ooov\<beta>"
        unfolding OUT val_set_append o1nilv using IHvd unfolding neutS setq unfolding Val by simp
      have "claims_of out = (nusn_o proj I obs n dn\<alpha> dn\<beta> (insert (v, i) ooov\<alpha>)
              - nusn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>)
              \<union> (nusn_o proj I obs n (dn\<alpha> \<union> claims_of os) dn\<beta>
                   (insert (v, i) ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set os})
                 - nusn_o proj I obs n dn\<alpha> dn\<beta> (insert (v, i) ooov\<alpha>))"
        unfolding OUT claims_of_append cl1 IHcl by simp
      also have "\<dots> = nusn_o proj I obs n (dn\<alpha> \<union> claims_of os) dn\<beta>
                        (insert (v, i) ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set os})
                     - nusn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>"
        using sub1 sub2 by blast
      finally have C: "claims_of out = nusn_o proj I obs n (dn\<alpha> \<union> claims_of os) dn\<beta>
            (insert (v, i) ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set os})
            - nusn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>" .
      show "claims_of out = nusn_o proj I obs n (dn\<alpha> \<union> claims_of (z # os)) dn\<beta>
            (ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set (z # os)})
            - nusn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>"
        using C unfolding setq Val by simp
      show "pbnd (dn\<alpha> \<union> claims_of (z # os))" using IHpb unfolding Val by simp
    qed
  next
    case (Adv A)
    have fr: "A \<inter> dn\<alpha> = {}" and vo': "rvalid_outputs (dn\<alpha> \<union> A) m os"
      using Cons.prems(2) unfolding Adv by auto
    have pbA: "pbnd A" and advs': "\<forall>A'. routput.Adv A' \<in> set os \<longrightarrow> pbnd A'"
      using Cons.prems(4) unfolding Adv by auto
    have pb': "pbnd (dn\<alpha> \<union> A)" by (rule pbnd_Un[OF Cons.prems(3) pbA])
    obtain N where N: "\<forall>(a, k) \<in> dn\<alpha> \<union> A. k < N" using pb' unfolding pbnd_def by blast
    have s1a: "step (neguntil_atom_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rinput.Adv 1 A) = (o1, M1)"
      using s1 unfolding Adv roi.simps .
    from neguntil_atom_op_r_step_Adva[OF s1a] have
      M1eq: "M1 = neguntil_atom_op_r proj I n obs (dn\<alpha> \<union> A) dn\<beta> v\<alpha> v\<beta>" and
      o1eq0: "o1 = emit_delta (neguntil_emitted_o proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>))
                    (neguntil_emitted_o proj I obs (dn\<alpha> \<union> A) (set v\<alpha>) (set v\<beta>))
                  @ [routput.Adv (nusn_o proj I obs n (dn\<alpha> \<union> A) dn\<beta> (set v\<alpha>)
                                  - nusn_o proj I obs n dn\<alpha> dn\<beta> (set v\<alpha>))]" and
      cl10: "claims_of o1 = nusn_o proj I obs n (dn\<alpha> \<union> A) dn\<beta> (set v\<alpha>)
                           - nusn_o proj I obs n dn\<alpha> dn\<beta> (set v\<alpha>)" by auto
    have o1eq: "o1 = emit_delta (neguntil_emitted_o proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>))
                    (neguntil_emitted_o proj I obs (dn\<alpha> \<union> A) (set v\<alpha>) (set v\<beta>))
                  @ [routput.Adv (nusn_o proj I obs n (dn\<alpha> \<union> A) dn\<beta> ooov\<alpha>
                                  - nusn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>)]"
      using o1eq0 unfolding inv(1) .
    have cl1: "claims_of o1 = nusn_o proj I obs n (dn\<alpha> \<union> A) dn\<beta> ooov\<alpha>
                           - nusn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>"
      using cl10 unfolding inv(1) .
    from Cons.hyps[OF Cons.prems(1) vo' pb' advs' s2[unfolded M1eq] Cons.prems(6)] obtain v\<alpha>2 where
      IHstate: "M2 = neguntil_atom_op_r proj I n obs ((dn\<alpha> \<union> A) \<union> claims_of os) dn\<beta> v\<alpha>2 v\<beta>"
        "wf_negi_r I obs (ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set os}) ooov\<beta> n v\<alpha>2 v\<beta>" and
      IHvo: "rvalid_outputs (nusn_o proj I obs n (dn\<alpha> \<union> A) dn\<beta> ooov\<alpha>) n o2" and
      IHvd: "{(w, k). routput.Val k w \<in> set o2}
           = neguntil_emitted_o proj I obs ((dn\<alpha> \<union> A) \<union> claims_of os)
               (ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set os}) ooov\<beta>
             - neguntil_emitted_o proj I obs (dn\<alpha> \<union> A) ooov\<alpha> ooov\<beta>" and
      IHcl: "claims_of o2 = nusn_o proj I obs n ((dn\<alpha> \<union> A) \<union> claims_of os) dn\<beta>
               (ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set os})
             - nusn_o proj I obs n (dn\<alpha> \<union> A) dn\<beta> ooov\<alpha>" and
      IHpb: "pbnd ((dn\<alpha> \<union> A) \<union> claims_of os)" by blast
    have fin1: "finite (neguntil_emitted_o proj I obs (dn\<alpha> \<union> A) (set v\<alpha>) (set v\<beta>)
                        - neguntil_emitted_o proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>))"
      by (rule finite_subset[OF Diff_subset neguntil_emitted_o_finite[OF N]])
    have o1set: "{(w, k). routput.Val k w \<in> set o1}
               = neguntil_emitted_o proj I obs (dn\<alpha> \<union> A) ooov\<alpha> ooov\<beta>
                 - neguntil_emitted_o proj I obs dn\<alpha> ooov\<alpha> ooov\<beta>"
      unfolding o1eq val_set_append emit_delta_val_set[OF fin1] using inv by auto
    have sub1: "nusn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha> \<subseteq> nusn_o proj I obs n (dn\<alpha> \<union> A) dn\<beta> ooov\<alpha>"
      by (intro nusn_o_mono) auto
    have sub2: "nusn_o proj I obs n (dn\<alpha> \<union> A) dn\<beta> ooov\<alpha>
              \<subseteq> nusn_o proj I obs n ((dn\<alpha> \<union> A) \<union> claims_of os) dn\<beta>
                  (ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set os})"
      by (intro nusn_o_mono) auto
    have freshV: "\<And>w k. routput.Val k w \<in> set os \<Longrightarrow> (w, k) \<notin> dn\<alpha> \<union> A"
      using rvalid_outputs_val_fresh[OF vo'] by blast
    have e1: "neguntil_emitted_o proj I obs dn\<alpha> ooov\<alpha> ooov\<beta>
            \<subseteq> neguntil_emitted_o proj I obs (dn\<alpha> \<union> A) ooov\<alpha> ooov\<beta>"
      by (intro neguntil_emitted_o_mono_dn) auto
    have e2: "neguntil_emitted_o proj I obs (dn\<alpha> \<union> A) ooov\<alpha> ooov\<beta>
            \<subseteq> neguntil_emitted_o proj I obs ((dn\<alpha> \<union> A) \<union> claims_of os)
                (ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set os}) ooov\<beta>"
    proof
      fix p assume "p \<in> neguntil_emitted_o proj I obs (dn\<alpha> \<union> A) ooov\<alpha> ooov\<beta>"
      then obtain w i j where p: "p = (w, i)" and ji: "i \<le> j"
        and q: "tp_qualifies I obs i j" and wit: "(w, j) \<in> ooov\<beta>"
        and ch: "\<forall>k \<in> {i..<j}. (proj w, k) \<in> dn\<alpha> \<union> A \<and> (proj w, k) \<notin> ooov\<alpha>"
        unfolding neguntil_emitted_o_def by blast
      have ch': "\<forall>k \<in> {i..<j}. (proj w, k) \<in> (dn\<alpha> \<union> A) \<union> claims_of os \<and>
          (proj w, k) \<notin> ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set os}"
      proof
        fix k assume k: "k \<in> {i..<j}"
        have inD: "(proj w, k) \<in> dn\<alpha> \<union> A" and nv: "(proj w, k) \<notin> ooov\<alpha>" using ch k by auto
        have "(proj w, k) \<notin> {(w, k). routput.Val k w \<in> set os}"
          using freshV inD by fastforce
        then show "(proj w, k) \<in> (dn\<alpha> \<union> A) \<union> claims_of os \<and>
            (proj w, k) \<notin> ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set os}"
          using inD nv by blast
      qed
      show "p \<in> neguntil_emitted_o proj I obs ((dn\<alpha> \<union> A) \<union> claims_of os)
              (ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set os}) ooov\<beta>"
        unfolding neguntil_emitted_o_def p using ji q wit ch' by blast
    qed
    show ?thesis
    proof (intro conjI)
      show "\<exists>v\<alpha>'. M = neguntil_atom_op_r proj I n obs (dn\<alpha> \<union> claims_of (z # os)) dn\<beta> v\<alpha>' v\<beta> \<and>
          wf_negi_r I obs (ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set (z # os)}) ooov\<beta> n v\<alpha>' v\<beta>"
        using IHstate MM unfolding Adv by (auto simp: claims_of_append Un_assoc)
      have vo_del: "rvalid_outputs (nusn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>) n
             (emit_delta (neguntil_emitted_o proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>))
                (neguntil_emitted_o proj I obs (dn\<alpha> \<union> A) (set v\<alpha>) (set v\<beta>)))"
        unfolding inv(1)
        by (rule rvalid_outputs_all_Val_gen[OF neguntil_adva_fresh_a[OF pb' fr ln\<beta> Cons.prems(6)]])
      have vo_o1: "rvalid_outputs (nusn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>) n o1"
        unfolding o1eq rvalid_outputs_append_iff
        by (auto simp: vo_del rout_D_conv emit_delta_claims)
      have rd: "rout_D (nusn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>) o1
              = nusn_o proj I obs n (dn\<alpha> \<union> A) dn\<beta> ooov\<alpha>"
        unfolding rout_D_conv cl1 using sub1 by auto
      show "rvalid_outputs (nusn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>) n out"
        unfolding OUT rvalid_outputs_append_iff rd using vo_o1 IHvo by simp
      show "{(w, k). routput.Val k w \<in> set out}
          = neguntil_emitted_o proj I obs (dn\<alpha> \<union> claims_of (z # os))
              (ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set (z # os)}) ooov\<beta>
            - neguntil_emitted_o proj I obs dn\<alpha> ooov\<alpha> ooov\<beta>"
        unfolding OUT val_set_append o1set IHvd unfolding Adv
        using e1 e2 by (auto simp: claims_of_append Un_assoc)
      have "claims_of out = (nusn_o proj I obs n (dn\<alpha> \<union> A) dn\<beta> ooov\<alpha>
              - nusn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>)
              \<union> (nusn_o proj I obs n ((dn\<alpha> \<union> A) \<union> claims_of os) dn\<beta>
                   (ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set os})
                 - nusn_o proj I obs n (dn\<alpha> \<union> A) dn\<beta> ooov\<alpha>)"
        unfolding OUT claims_of_append cl1 IHcl by simp
      also have "\<dots> = nusn_o proj I obs n ((dn\<alpha> \<union> A) \<union> claims_of os) dn\<beta>
                        (ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set os})
                     - nusn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>"
        using sub1 sub2 by blast
      finally show "claims_of out = nusn_o proj I obs n (dn\<alpha> \<union> claims_of (z # os)) dn\<beta>
            (ooov\<alpha> \<union> {(w, k). routput.Val k w \<in> set (z # os)})
            - nusn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>"
        unfolding Adv by (simp add: claims_of_append Un_assoc)
      show "pbnd (dn\<alpha> \<union> claims_of (z # os))"
        using IHpb unfolding Adv by (simp add: claims_of_append Un_assoc)
    qed
  qed
qed

subsection \<open>The full atomic negated-Until composite: prefix, \<beta>-batch, \<alpha>-batch\<close>

lemma neguntil_atom_op_r_steps_full:
  assumes wf: "wf_negi_r I obs ooov\<alpha> ooov\<beta> n v\<alpha> v\<beta>"
      and refl: "robs_reflects \<pi> obs"
      and ext: "extend_rt x \<pi> = Some \<pi>'"
      and vo\<beta>: "rvalid_outputs dn\<beta> n o\<beta>"
      and vo\<alpha>: "rvalid_outputs dn\<alpha> m o\<alpha>"
      and pb\<alpha>: "pbnd dn\<alpha>"
      and advs: "\<forall>A. routput.Adv A \<in> set o\<alpha> \<longrightarrow> pbnd A"
      and st: "steps (neguntil_atom_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                 (rii x @ map (roi (2::2)) o\<beta> @ map (roi (1::2)) o\<alpha>) = (out, M)"
      and obs2: "obs2 = (case x of rpin.TS i t \<Rightarrow> insert_into_obsseq i t obs | _ \<Rightarrow> obs)"
  shows "(\<exists>v\<alpha>' v\<beta>'. M = neguntil_atom_op_r proj I n obs2 (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>) v\<alpha>' v\<beta>' \<and>
      wf_negi_r I obs2 (ooov\<alpha> \<union> {(v, k). routput.Val k v \<in> set o\<alpha>})
        (ooov\<beta> \<union> {(v, k). routput.Val k v \<in> set o\<beta>}) n v\<alpha>' v\<beta>') \<and>
   robs_reflects \<pi>' obs2 \<and>
   rvalid_outputs (nusn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>) n out \<and>
   {(v, k). routput.Val k v \<in> set out}
     = neguntil_emitted_o proj I obs2 (dn\<alpha> \<union> claims_of o\<alpha>)
         (ooov\<alpha> \<union> {(v, k). routput.Val k v \<in> set o\<alpha>})
         (ooov\<beta> \<union> {(v, k). routput.Val k v \<in> set o\<beta>})
       - neguntil_emitted_o proj I obs dn\<alpha> ooov\<alpha> ooov\<beta> \<and>
   claims_of out = nusn_o proj I obs2 n (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>)
                     (ooov\<alpha> \<union> {(v, k). routput.Val k v \<in> set o\<alpha>})
                 - nusn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha> \<and>
   pbnd (dn\<alpha> \<union> claims_of o\<alpha>)"
proof -
  let ?new\<beta> = "{(v, k). routput.Val k v \<in> set o\<beta>}"
  let ?new\<alpha> = "{(v, k). routput.Val k v \<in> set o\<alpha>}"
  have wfobs: "wf_obs_seq obs" using wf unfolding wf_negi_r_def by blast
  have fresh\<alpha>: "\<And>w k. routput.Val k w \<in> set o\<alpha> \<Longrightarrow> (w, k) \<notin> dn\<alpha>"
    using rvalid_outputs_val_fresh[OF vo\<alpha>] by blast
  have MAIN: "?thesis"
    if riie: "rii x = ([] :: (2, 'a) rinput list)" and refl': "robs_reflects \<pi>' obs"
       and obs2eq: "obs2 = obs"
  proof -
    obtain o1 M1 where s1:
      "steps (neguntil_atom_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (map (roi (2::2)) o\<beta>) = (o1, M1)"
      by (metis surj_pair)
    obtain o2 M2 where s2: "steps M1 (map (roi (1::2)) o\<alpha>) = (o2, M2)" by (metis surj_pair)
    have OUT: "out = o1 @ o2" and MM: "M = M2"
      using st riie s1 s2 by (auto simp: steps_append split: prod.splits)
    from neguntil_atom_op_r_steps_beta[OF wf vo\<beta> pb\<alpha> s1 refl] obtain v\<beta>2 where
      B1: "M1 = neguntil_atom_op_r proj I n obs dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>) v\<alpha> v\<beta>2"
        "wf_negi_r I obs ooov\<alpha> (ooov\<beta> \<union> ?new\<beta>) n v\<alpha> v\<beta>2" and
      B2: "rvalid_outputs (nusn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>) n o1" and
      B3: "{(v, k). routput.Val k v \<in> set o1}
         = neguntil_emitted_o proj I obs dn\<alpha> ooov\<alpha> (ooov\<beta> \<union> ?new\<beta>)
           - neguntil_emitted_o proj I obs dn\<alpha> ooov\<alpha> ooov\<beta>" and
      B4: "claims_of o1 = nusn_o proj I obs n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>) ooov\<alpha>
         - nusn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>" by blast
    from neguntil_atom_op_r_steps_alpha[OF B1(2) vo\<alpha> pb\<alpha> advs s2[unfolded B1(1)] refl] obtain v\<alpha>2 where
      A1: "M2 = neguntil_atom_op_r proj I n obs (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>) v\<alpha>2 v\<beta>2"
        "wf_negi_r I obs (ooov\<alpha> \<union> ?new\<alpha>) (ooov\<beta> \<union> ?new\<beta>) n v\<alpha>2 v\<beta>2" and
      A2: "rvalid_outputs (nusn_o proj I obs n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>) ooov\<alpha>) n o2" and
      A3: "{(v, k). routput.Val k v \<in> set o2}
         = neguntil_emitted_o proj I obs (dn\<alpha> \<union> claims_of o\<alpha>) (ooov\<alpha> \<union> ?new\<alpha>) (ooov\<beta> \<union> ?new\<beta>)
           - neguntil_emitted_o proj I obs dn\<alpha> ooov\<alpha> (ooov\<beta> \<union> ?new\<beta>)" and
      A4: "claims_of o2 = nusn_o proj I obs n (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>)
             (ooov\<alpha> \<union> ?new\<alpha>)
         - nusn_o proj I obs n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>) ooov\<alpha>" and
      A5: "pbnd (dn\<alpha> \<union> claims_of o\<alpha>)" by blast
    have sub1: "nusn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>
              \<subseteq> nusn_o proj I obs n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>) ooov\<alpha>"
      by (intro nusn_o_mono) auto
    have sub2: "nusn_o proj I obs n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>) ooov\<alpha>
              \<subseteq> nusn_o proj I obs n (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>) (ooov\<alpha> \<union> ?new\<alpha>)"
      by (intro nusn_o_mono) auto
    have e01: "neguntil_emitted_o proj I obs dn\<alpha> ooov\<alpha> ooov\<beta>
             \<subseteq> neguntil_emitted_o proj I obs dn\<alpha> ooov\<alpha> (ooov\<beta> \<union> ?new\<beta>)"
      by (intro neguntil_emitted_o_mono_\<beta>) auto
    have e12: "neguntil_emitted_o proj I obs dn\<alpha> ooov\<alpha> (ooov\<beta> \<union> ?new\<beta>)
             \<subseteq> neguntil_emitted_o proj I obs (dn\<alpha> \<union> claims_of o\<alpha>) (ooov\<alpha> \<union> ?new\<alpha>) (ooov\<beta> \<union> ?new\<beta>)"
    proof
      fix p assume "p \<in> neguntil_emitted_o proj I obs dn\<alpha> ooov\<alpha> (ooov\<beta> \<union> ?new\<beta>)"
      then obtain w i j where p: "p = (w, i)" and ji: "i \<le> j"
        and q: "tp_qualifies I obs i j" and wit: "(w, j) \<in> ooov\<beta> \<union> ?new\<beta>"
        and ch: "\<forall>k \<in> {i..<j}. (proj w, k) \<in> dn\<alpha> \<and> (proj w, k) \<notin> ooov\<alpha>"
        unfolding neguntil_emitted_o_def by blast
      have ch': "\<forall>k \<in> {i..<j}. (proj w, k) \<in> dn\<alpha> \<union> claims_of o\<alpha> \<and>
          (proj w, k) \<notin> ooov\<alpha> \<union> ?new\<alpha>"
      proof
        fix k assume k: "k \<in> {i..<j}"
        have inD: "(proj w, k) \<in> dn\<alpha>" and nv: "(proj w, k) \<notin> ooov\<alpha>" using ch k by auto
        have "(proj w, k) \<notin> ?new\<alpha>" using fresh\<alpha> inD by fastforce
        then show "(proj w, k) \<in> dn\<alpha> \<union> claims_of o\<alpha> \<and> (proj w, k) \<notin> ooov\<alpha> \<union> ?new\<alpha>"
          using inD nv by blast
      qed
      show "p \<in> neguntil_emitted_o proj I obs (dn\<alpha> \<union> claims_of o\<alpha>) (ooov\<alpha> \<union> ?new\<alpha>) (ooov\<beta> \<union> ?new\<beta>)"
        unfolding neguntil_emitted_o_def p using ji q wit ch' by blast
    qed
    show ?thesis
    proof (intro conjI)
      show "\<exists>v\<alpha>' v\<beta>'. M = neguntil_atom_op_r proj I n obs2 (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>) v\<alpha>' v\<beta>' \<and>
          wf_negi_r I obs2 (ooov\<alpha> \<union> ?new\<alpha>) (ooov\<beta> \<union> ?new\<beta>) n v\<alpha>' v\<beta>'"
        using A1 MM obs2eq by auto
      show "robs_reflects \<pi>' obs2" using refl' obs2eq by simp
      have rd: "rout_D (nusn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>) o1
              = nusn_o proj I obs n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>) ooov\<alpha>"
        unfolding rout_D_conv B4 using sub1 by auto
      show "rvalid_outputs (nusn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>) n out"
        unfolding OUT rvalid_outputs_append_iff rd using B2 A2 by simp
      show "{(v, k). routput.Val k v \<in> set out}
          = neguntil_emitted_o proj I obs2 (dn\<alpha> \<union> claims_of o\<alpha>) (ooov\<alpha> \<union> ?new\<alpha>) (ooov\<beta> \<union> ?new\<beta>)
            - neguntil_emitted_o proj I obs dn\<alpha> ooov\<alpha> ooov\<beta>"
        unfolding OUT val_set_append B3 A3 obs2eq using e01 e12 by blast
      have "claims_of out = (nusn_o proj I obs n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>) ooov\<alpha>
              - nusn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>)
            \<union> (nusn_o proj I obs n (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>) (ooov\<alpha> \<union> ?new\<alpha>)
              - nusn_o proj I obs n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>) ooov\<alpha>)"
        unfolding OUT claims_of_append B4 A4 by simp
      also have "\<dots> = nusn_o proj I obs n (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>) (ooov\<alpha> \<union> ?new\<alpha>)
              - nusn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>"
        using sub1 sub2 by blast
      finally show "claims_of out
          = nusn_o proj I obs2 n (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>) (ooov\<alpha> \<union> ?new\<alpha>)
            - nusn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>" unfolding obs2eq .
      show "pbnd (dn\<alpha> \<union> claims_of o\<alpha>)" by (rule A5)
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
    obtain o0 M0 where s0: "step (neguntil_atom_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rinput.TS i t) = (o0, M0)"
      by (metis surj_pair)
    obtain o1 M1 where s1: "steps M0 (map (roi (2::2)) o\<beta>) = (o1, M1)" by (metis surj_pair)
    obtain o2 M2 where s2: "steps M1 (map (roi (1::2)) o\<alpha>) = (o2, M2)" by (metis surj_pair)
    have riiTS: "rii x = [rinput.TS i t]" unfolding TS by simp
    have s\<beta>\<alpha>: "steps M0 (map (roi (2::2)) o\<beta> @ map (roi (1::2)) o\<alpha>) = (o1 @ o2, M2)"
      by (simp add: steps_append s1 s2)
    have stfull: "steps (neguntil_atom_op_r proj I n obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
        (rii x @ map (roi (2::2)) o\<beta> @ map (roi (1::2)) o\<alpha>) = (o0 @ (o1 @ o2), M2)"
      unfolding riiTS
      by (simp only: append_Cons append_Nil steps_Cons Let_def prod.case s0 s\<beta>\<alpha>)
    have OUT: "out = o0 @ o1 @ o2" and MM: "M = M2"
      using st stfull by auto
    have ln\<beta>: "\<forall>(w, k) \<in> set v\<beta>. length w = n" using wf unfolding wf_negi_r_def by auto
    have inv: "set v\<alpha> = ooov\<alpha>" "set v\<beta> = ooov\<beta>"
      using wf unfolding wf_negi_r_def by auto
    from neguntil_atom_op_r_step_TS[OF s0] have
      M0eq: "M0 = neguntil_atom_op_r proj I n ?obs' dn\<alpha> dn\<beta> v\<alpha> v\<beta>" and
      o0eq0: "o0 = emit_delta (neguntil_emitted_o proj I obs dn\<alpha> (set v\<alpha>) (set v\<beta>))
               (neguntil_emitted_o proj I ?obs' dn\<alpha> (set v\<alpha>) (set v\<beta>))
             @ [routput.Adv (nusn_o proj I ?obs' n dn\<alpha> dn\<beta> (set v\<alpha>)
                             - nusn_o proj I obs n dn\<alpha> dn\<beta> (set v\<alpha>))]" and
      cl00: "claims_of o0 = nusn_o proj I ?obs' n dn\<alpha> dn\<beta> (set v\<alpha>)
                           - nusn_o proj I obs n dn\<alpha> dn\<beta> (set v\<alpha>)" by auto
    have o0eq: "o0 = emit_delta (neguntil_emitted_o proj I obs dn\<alpha> ooov\<alpha> (set v\<beta>))
               (neguntil_emitted_o proj I ?obs' dn\<alpha> ooov\<alpha> (set v\<beta>))
             @ [routput.Adv (nusn_o proj I ?obs' n dn\<alpha> dn\<beta> ooov\<alpha>
                             - nusn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>)]"
      using o0eq0 unfolding inv(1) .
    have cl0: "claims_of o0 = nusn_o proj I ?obs' n dn\<alpha> dn\<beta> ooov\<alpha>
                           - nusn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>"
      using cl00 unfolding inv(1) .
    have wf': "wf_negi_r I ?obs' ooov\<alpha> ooov\<beta> n v\<alpha> v\<beta>" by (rule wf_negi_r_TS[OF wf refl extTS])
    from neguntil_atom_op_r_steps_beta[OF wf' vo\<beta> pb\<alpha> s1[unfolded M0eq] refl'] obtain v\<beta>2 where
      B1: "M1 = neguntil_atom_op_r proj I n ?obs' dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>) v\<alpha> v\<beta>2"
        "wf_negi_r I ?obs' ooov\<alpha> (ooov\<beta> \<union> ?new\<beta>) n v\<alpha> v\<beta>2" and
      B2: "rvalid_outputs (nusn_o proj I ?obs' n dn\<alpha> dn\<beta> ooov\<alpha>) n o1" and
      B3: "{(v, k). routput.Val k v \<in> set o1}
         = neguntil_emitted_o proj I ?obs' dn\<alpha> ooov\<alpha> (ooov\<beta> \<union> ?new\<beta>)
           - neguntil_emitted_o proj I ?obs' dn\<alpha> ooov\<alpha> ooov\<beta>" and
      B4: "claims_of o1 = nusn_o proj I ?obs' n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>) ooov\<alpha>
         - nusn_o proj I ?obs' n dn\<alpha> dn\<beta> ooov\<alpha>" by blast
    from neguntil_atom_op_r_steps_alpha[OF B1(2) vo\<alpha> pb\<alpha> advs s2[unfolded B1(1)] refl'] obtain v\<alpha>2 where
      A1: "M2 = neguntil_atom_op_r proj I n ?obs' (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>) v\<alpha>2 v\<beta>2"
        "wf_negi_r I ?obs' (ooov\<alpha> \<union> ?new\<alpha>) (ooov\<beta> \<union> ?new\<beta>) n v\<alpha>2 v\<beta>2" and
      A2: "rvalid_outputs (nusn_o proj I ?obs' n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>) ooov\<alpha>) n o2" and
      A3: "{(v, k). routput.Val k v \<in> set o2}
         = neguntil_emitted_o proj I ?obs' (dn\<alpha> \<union> claims_of o\<alpha>) (ooov\<alpha> \<union> ?new\<alpha>) (ooov\<beta> \<union> ?new\<beta>)
           - neguntil_emitted_o proj I ?obs' dn\<alpha> ooov\<alpha> (ooov\<beta> \<union> ?new\<beta>)" and
      A4: "claims_of o2 = nusn_o proj I ?obs' n (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>)
             (ooov\<alpha> \<union> ?new\<alpha>)
         - nusn_o proj I ?obs' n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>) ooov\<alpha>" and
      A5: "pbnd (dn\<alpha> \<union> claims_of o\<alpha>)" by blast
    have smono: "nusn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha> \<subseteq> nusn_o proj I ?obs' n dn\<alpha> dn\<beta> ooov\<alpha>"
      unfolding nusn_o_rt[OF refl] nusn_o_rt[OF refl']
      by (rule nusn_rextends[OF extend_rt_rextends[OF extTS]])
    have sub1: "nusn_o proj I ?obs' n dn\<alpha> dn\<beta> ooov\<alpha>
              \<subseteq> nusn_o proj I ?obs' n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>) ooov\<alpha>"
      by (intro nusn_o_mono) auto
    have sub2: "nusn_o proj I ?obs' n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>) ooov\<alpha>
              \<subseteq> nusn_o proj I ?obs' n (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>) (ooov\<alpha> \<union> ?new\<alpha>)"
      by (intro nusn_o_mono) auto
    have qm: "\<And>j k. tp_qualifies I obs j k \<Longrightarrow> tp_qualifies I ?obs' j k"
      using tp_qualifies_TS_mono[OF refl wfobs extTS] by blast
    have e0: "neguntil_emitted_o proj I obs dn\<alpha> ooov\<alpha> ooov\<beta>
            \<subseteq> neguntil_emitted_o proj I ?obs' dn\<alpha> ooov\<alpha> ooov\<beta>"
      by (rule neguntil_emitted_o_obs_mono[OF qm])
    have e01: "neguntil_emitted_o proj I ?obs' dn\<alpha> ooov\<alpha> ooov\<beta>
             \<subseteq> neguntil_emitted_o proj I ?obs' dn\<alpha> ooov\<alpha> (ooov\<beta> \<union> ?new\<beta>)"
      by (intro neguntil_emitted_o_mono_\<beta>) auto
    have e12: "neguntil_emitted_o proj I ?obs' dn\<alpha> ooov\<alpha> (ooov\<beta> \<union> ?new\<beta>)
             \<subseteq> neguntil_emitted_o proj I ?obs' (dn\<alpha> \<union> claims_of o\<alpha>) (ooov\<alpha> \<union> ?new\<alpha>) (ooov\<beta> \<union> ?new\<beta>)"
    proof
      fix p assume "p \<in> neguntil_emitted_o proj I ?obs' dn\<alpha> ooov\<alpha> (ooov\<beta> \<union> ?new\<beta>)"
      then obtain w i' j where p: "p = (w, i')" and ji: "i' \<le> j"
        and q: "tp_qualifies I ?obs' i' j" and wit: "(w, j) \<in> ooov\<beta> \<union> ?new\<beta>"
        and ch: "\<forall>k \<in> {i'..<j}. (proj w, k) \<in> dn\<alpha> \<and> (proj w, k) \<notin> ooov\<alpha>"
        unfolding neguntil_emitted_o_def by blast
      have ch': "\<forall>k \<in> {i'..<j}. (proj w, k) \<in> dn\<alpha> \<union> claims_of o\<alpha> \<and>
          (proj w, k) \<notin> ooov\<alpha> \<union> ?new\<alpha>"
      proof
        fix k assume k: "k \<in> {i'..<j}"
        have inD: "(proj w, k) \<in> dn\<alpha>" and nv: "(proj w, k) \<notin> ooov\<alpha>" using ch k by auto
        have "(proj w, k) \<notin> ?new\<alpha>" using fresh\<alpha> inD by fastforce
        then show "(proj w, k) \<in> dn\<alpha> \<union> claims_of o\<alpha> \<and> (proj w, k) \<notin> ooov\<alpha> \<union> ?new\<alpha>"
          using inD nv by blast
      qed
      show "p \<in> neguntil_emitted_o proj I ?obs' (dn\<alpha> \<union> claims_of o\<alpha>) (ooov\<alpha> \<union> ?new\<alpha>) (ooov\<beta> \<union> ?new\<beta>)"
        unfolding neguntil_emitted_o_def p using ji q wit ch' by blast
    qed
    obtain N where N: "\<forall>(a, k) \<in> dn\<alpha>. k < N" using pb\<alpha> unfolding pbnd_def by blast
    have fin0: "finite (neguntil_emitted_o proj I ?obs' dn\<alpha> ooov\<alpha> (set v\<beta>)
                        - neguntil_emitted_o proj I obs dn\<alpha> ooov\<alpha> (set v\<beta>))"
      by (rule finite_subset[OF Diff_subset neguntil_emitted_o_finite[OF N]])
    show ?thesis
    proof (intro conjI)
      show "\<exists>v\<alpha>' v\<beta>'. M = neguntil_atom_op_r proj I n obs2 (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>) v\<alpha>' v\<beta>' \<and>
          wf_negi_r I obs2 (ooov\<alpha> \<union> ?new\<alpha>) (ooov\<beta> \<union> ?new\<beta>) n v\<alpha>' v\<beta>'"
        using A1 MM obs2' by auto
      show "robs_reflects \<pi>' obs2" using refl' obs2' by simp
      have vo_ts: "rvalid_outputs (nusn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>) n
                     (emit_delta (neguntil_emitted_o proj I obs dn\<alpha> ooov\<alpha> (set v\<beta>))
                       (neguntil_emitted_o proj I ?obs' dn\<alpha> ooov\<alpha> (set v\<beta>)))"
        by (rule rvalid_outputs_all_Val_gen[OF neguntil_ts_fresh_a[OF refl wfobs extTS pb\<alpha> ln\<beta>]])
      have vo_o0: "rvalid_outputs (nusn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>) n o0"
        unfolding o0eq rvalid_outputs_append_iff
        by (auto simp: vo_ts rout_D_conv emit_delta_claims)
      have rd0: "rout_D (nusn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>) o0
               = nusn_o proj I ?obs' n dn\<alpha> dn\<beta> ooov\<alpha>"
        unfolding rout_D_conv cl0 using smono by auto
      have rd1: "rout_D (nusn_o proj I ?obs' n dn\<alpha> dn\<beta> ooov\<alpha>) o1
               = nusn_o proj I ?obs' n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>) ooov\<alpha>"
        unfolding rout_D_conv B4 using sub1 by auto
      show "rvalid_outputs (nusn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>) n out"
        unfolding OUT rvalid_outputs_append_iff rd0 rd1 using vo_o0 B2 A2 by simp
      have o0set: "{(v, k). routput.Val k v \<in> set o0}
                 = neguntil_emitted_o proj I ?obs' dn\<alpha> ooov\<alpha> ooov\<beta>
                   - neguntil_emitted_o proj I obs dn\<alpha> ooov\<alpha> ooov\<beta>"
        unfolding o0eq val_set_append emit_delta_val_set[OF fin0] using inv by auto
      show "{(v, k). routput.Val k v \<in> set out}
          = neguntil_emitted_o proj I obs2 (dn\<alpha> \<union> claims_of o\<alpha>) (ooov\<alpha> \<union> ?new\<alpha>) (ooov\<beta> \<union> ?new\<beta>)
            - neguntil_emitted_o proj I obs dn\<alpha> ooov\<alpha> ooov\<beta>"
        unfolding OUT val_set_append o0set B3 A3 obs2' using e0 e01 e12 by blast
      have "claims_of out = (nusn_o proj I ?obs' n dn\<alpha> dn\<beta> ooov\<alpha>
            - nusn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>)
            \<union> ((nusn_o proj I ?obs' n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>) ooov\<alpha>
                - nusn_o proj I ?obs' n dn\<alpha> dn\<beta> ooov\<alpha>)
            \<union> (nusn_o proj I ?obs' n (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>) (ooov\<alpha> \<union> ?new\<alpha>)
               - nusn_o proj I ?obs' n dn\<alpha> (dn\<beta> \<union> claims_of o\<beta>) ooov\<alpha>))"
        unfolding OUT claims_of_append cl0 B4 A4 by (simp add: emit_delta_claims)
      also have "\<dots> = nusn_o proj I ?obs' n (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>) (ooov\<alpha> \<union> ?new\<alpha>)
                     - nusn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>"
        using smono sub1 sub2 by blast
      finally show "claims_of out
          = nusn_o proj I obs2 n (dn\<alpha> \<union> claims_of o\<alpha>) (dn\<beta> \<union> claims_of o\<beta>) (ooov\<alpha> \<union> ?new\<alpha>)
            - nusn_o proj I obs n dn\<alpha> dn\<beta> ooov\<alpha>" unfolding obs2' .
      show "pbnd (dn\<alpha> \<union> claims_of o\<alpha>)" by (rule A5)
    qed
  qed
qed

end
