(*  The polarity-free window-completion toolkit shared by the binary temporal range
    operators.  Everything in this theory is generic over the binary temporal wire:
    a channel map \<open>dn :: 2 \<Rightarrow> tpset\<close>, an observation sequence, the range
    token types and an interval.  Nothing here mentions either operator's semantics.
    Hoisted verbatim out of \<open>Since.thy\<close> so that \<open>Since\<close> and
    \<open>Until\<close> import it as siblings, matching the ancestor design in which
    \<open>Until\<close> did not depend on \<open>Since\<close>.
*)

theory TemporalCommon
  imports PrevNext
begin

section \<open>The shared completion toolkit of the binary temporal operators\<close>

text \<open>Each item below is stated on two arbitrary time-points of the wire and is read by
  \<open>Since\<close> and \<open>Until\<close> at their own positions.  The statements and proofs
  are verbatim relocations; only the home changed.\<close>

lemma approximate_ts_lo_le_hi:
  assumes wf: "wf_obs_seq obs"
  shows "enat (fst (approximate_ts i obs)) \<le> snd (approximate_ts i obs)"
proof -
  have m: "obs_cover i obs \<in> set obs" by (rule obs_cover_mem_inside(1)[OF wf])
  have ins: "inside_tp i (obs_cover i obs)" by (rule obs_cover_mem_inside(2)[OF wf])
  have eq: "approximate_ts i obs = to_ts_range (obs_cover i obs)" by (rule approximate_ts_cover[OF wf ins m])
  have wfe: "wf_obs (obs_cover i obs)" using wf m by (auto simp: wf_obs_seq_def list_all_iff)
  show ?thesis unfolding eq by (rule wf_obs_ts_le[OF wfe])
qed

lemma compl_imp_exact:
  \<comment> \<open>Below the literal-complete frontier the approximation is exact.\<close>
  assumes compl: "\<forall>p < L. \<exists>t. find (inside_tp p) obs = Some (Literal p t)"
      and jL: "j < L"
  shows "snd (approximate_ts j obs) = enat (fst (approximate_ts j obs))"
proof -
  from compl jL obtain t where lit: "find (inside_tp j) obs = Some (Literal j t)" by blast
  have "approximate_ts j obs = to_ts_range (Literal j t)" unfolding approximate_ts_def lit by simp
  thus ?thesis by simp
qed

definition tp_fails :: "\<I> \<Rightarrow> obs_seq \<Rightarrow> tp \<Rightarrow> tp \<Rightarrow> bool" where
  "tp_fails I obs j i \<longleftrightarrow> (i = j \<and> \<not> mem 0 I) \<or>
     (\<forall>t t'. fst (approximate_ts i obs) \<le> t \<longrightarrow> enat t \<le> snd (approximate_ts i obs) \<longrightarrow>
             fst (approximate_ts j obs) \<le> t' \<longrightarrow> enat t' \<le> snd (approximate_ts j obs) \<longrightarrow>
             \<not> mem (t - t') I)"

text \<open>\<^bold>\<open>The bridge.\<close>  \<^const>\<open>tp_fails\<close> is the failure test \<^const>\<open>all_gaps\<close> read on
  the observation sequence instead of the trace, so the third clause of \<^const>\<open>obs_reflects\<close>
  -- the one saying \<^const>\<open>approximate_ts\<close> IS the bound pair -- turns one into the other by
  rewriting.  This is what the bounds form of \<^const>\<open>tp_fails\<close> was chosen for; a closed endpoint
  form would need the equivalence proved by interval arithmetic in both directions, and an
  IMPLICATION would not do, since the completion conjunct of \<open>step_ok\<close> is an EQUALITY and a
  conservative failure test would make the announced set a strict subset of the specified delta.
  The past operators read it with the witness first, the future ones with the time-point first.\<close>

lemma tp_fails_all_gaps:
  assumes refl: "obs_reflects \<pi> obs"
  shows "tp_fails I obs j i \<longleftrightarrow> all_gaps \<pi> i j (\<lambda>d. \<not> mem d I)"
proof -
  have ats: "\<And>k. approximate_ts k obs = (lower \<pi> k, upper \<pi> k)"
    using refl unfolding obs_reflects_def by simp
  show ?thesis unfolding tp_fails_def all_gaps_def ats by auto
qed

text \<open>A timestamp narrows the admissible boxes, so \<^const>\<open>tp_fails\<close> -- a universal
  statement over those boxes -- only ever becomes MORE true, the live-candidate set shrinks, and the
  completed set grows again.  This is the \<open>compl_set_pTS\<close> casualty realised in the
  operator: a timestamp is a completion event here, not a neutral one.\<close>

lemma tp_fails_mono_obs:
  assumes narrow: "\<And>p. fst (approximate_ts p obs) \<le> fst (approximate_ts p obs')
                      \<and> snd (approximate_ts p obs') \<le> snd (approximate_ts p obs)"
      and f: "tp_fails I obs j i"
  shows "tp_fails I obs' j i"
proof -
  from f consider (diag) "i = j" "\<not> mem 0 I"
    | (bnd) "\<forall>t t'. fst (approximate_ts i obs) \<le> t \<longrightarrow> enat t \<le> snd (approximate_ts i obs) \<longrightarrow>
             fst (approximate_ts j obs) \<le> t' \<longrightarrow> enat t' \<le> snd (approximate_ts j obs) \<longrightarrow>
             \<not> mem (t - t') I"
    unfolding tp_fails_def by blast
  thus ?thesis
  proof cases
    case diag thus ?thesis unfolding tp_fails_def by blast
  next
    case bnd
    have "\<forall>t t'. fst (approximate_ts i obs') \<le> t \<longrightarrow> enat t \<le> snd (approximate_ts i obs') \<longrightarrow>
             fst (approximate_ts j obs') \<le> t' \<longrightarrow> enat t' \<le> snd (approximate_ts j obs') \<longrightarrow>
             \<not> mem (t - t') I"
    proof (intro allI impI)
      fix t t'
      assume a1: "fst (approximate_ts i obs') \<le> t" and a2: "enat t \<le> snd (approximate_ts i obs')"
         and a3: "fst (approximate_ts j obs') \<le> t'" and a4: "enat t' \<le> snd (approximate_ts j obs')"
      have n1: "fst (approximate_ts i obs) \<le> fst (approximate_ts i obs')" using narrow[of i] by blast
      have n2: "snd (approximate_ts i obs') \<le> snd (approximate_ts i obs)" using narrow[of i] by blast
      have n3: "fst (approximate_ts j obs) \<le> fst (approximate_ts j obs')" using narrow[of j] by blast
      have n4: "snd (approximate_ts j obs') \<le> snd (approximate_ts j obs)" using narrow[of j] by blast
      have b1: "fst (approximate_ts i obs) \<le> t" using n1 a1 by (rule order_trans)
      have b2: "enat t \<le> snd (approximate_ts i obs)" using a2 n2 by (rule order_trans)
      have b3: "fst (approximate_ts j obs) \<le> t'" using n3 a3 by (rule order_trans)
      have b4: "enat t' \<le> snd (approximate_ts j obs)" using a4 n4 by (rule order_trans)
      show "\<not> mem (t - t') I" using bnd b1 b2 b3 b4 by blast
    qed
    thus ?thesis unfolding tp_fails_def by blast
  qed
qed

lemma set_of_fun_upd_mono:
  "set_of (dn k') \<subseteq> set_of ((dn(k := tps_insert c (dn k))) k')"
  by (cases "k' = k") auto

section \<open>When the interval test is settled\<close>

text \<open>The two tests are exclusive: the box is never empty, so a pair that is determined to HOLD
  cannot also be determined to FAIL.  This is the operator twin of \<open>all_gaps_neg_False\<close>
  (Spec), and it is what freezes a completed time-point against the verdicts of a FACT.\<close>

lemma tp_qualifies_not_fails:
  assumes wfobs: "wf_obs_seq obs" and q: "tp_qualifies I obs j i"
  shows "\<not> tp_fails I obs j i"
proof
  assume fl: "tp_fails I obs j i"
  have bi: "enat (fst (approximate_ts i obs)) \<le> snd (approximate_ts i obs)"
    by (rule approximate_ts_lo_le_hi[OF wfobs])
  have bj: "enat (fst (approximate_ts j obs)) \<le> snd (approximate_ts j obs)"
    by (rule approximate_ts_lo_le_hi[OF wfobs])
  have memq: "mem (fst (approximate_ts i obs) - fst (approximate_ts j obs)) I"
  proof (cases "i = j \<and> mem 0 I")
    case True thus ?thesis by simp
  next
    case ndiag: False
  from q ndiag have L: "left I = 0 \<or> snd (approximate_ts j obs) + enat (left I) \<le> enat (fst (approximate_ts i obs))"
    and R: "snd (approximate_ts i obs) \<le> enat (fst (approximate_ts j obs)) + right I"
    unfolding tp_qualifies_def by blast+
  have up: "enat (fst (approximate_ts i obs) - fst (approximate_ts j obs)) \<le> right I"
  proof -
    have "enat (fst (approximate_ts i obs)) \<le> enat (fst (approximate_ts j obs)) + right I"
      using bi R by simp
    thus ?thesis by (cases "right I") auto
  qed
  have lo: "left I \<le> fst (approximate_ts i obs) - fst (approximate_ts j obs)"
  proof (cases "left I = 0")
    case True thus ?thesis by simp
  next
    case False
    have L2: "snd (approximate_ts j obs) + enat (left I) \<le> enat (fst (approximate_ts i obs))"
    proof (rule disjE[OF L])
      assume "left I = 0"
      thus ?thesis using False by simp
    next
      assume "snd (approximate_ts j obs) + enat (left I) \<le> enat (fst (approximate_ts i obs))"
      thus ?thesis .
    qed
    have step: "enat (fst (approximate_ts j obs)) + enat (left I) \<le> snd (approximate_ts j obs) + enat (left I)"
      using bj by (rule add_right_mono)
    have "enat (fst (approximate_ts j obs)) + enat (left I) \<le> enat (fst (approximate_ts i obs))"
      using step L2 by (rule order_trans)
    hence "enat (fst (approximate_ts j obs) + left I) \<le> enat (fst (approximate_ts i obs))" by simp
    thus ?thesis by simp
  qed
  show ?thesis using up lo by simp
  qed
  from fl consider (diag) "i = j" "\<not> mem 0 I"
    | (bnd) "\<forall>t t'. fst (approximate_ts i obs) \<le> t \<longrightarrow> enat t \<le> snd (approximate_ts i obs) \<longrightarrow>
             fst (approximate_ts j obs) \<le> t' \<longrightarrow> enat t' \<le> snd (approximate_ts j obs) \<longrightarrow>
             \<not> mem (t - t') I"
    unfolding tp_fails_def by blast
  thus False
  proof cases
    case diag thus False using memq by simp
  next
    case bnd
    have "\<not> mem (fst (approximate_ts i obs) - fst (approximate_ts j obs)) I"
      using bnd bi bj by blast
    thus False using memq by blast
  qed
qed

text \<open>\<^bold>\<open>A pinned time-point is one whose timestamp is known\<close>, stated on the bounds
  rather than on the \<^const>\<open>Literal\<close> entry, because that is the form both directions need:
  it SURVIVES narrowing (a singleton box cannot shrink further), and it makes the interval test
  DECIDED -- exactly one of the two tests holds.  The completed sets are pinned in the real system,
  since a completed time-point is dated, and that is what freezes a completed time-point against
  the verdicts a TIMESTAMP releases.\<close>

definition pinned :: "obs_seq \<Rightarrow> tp \<Rightarrow> bool" where
  "pinned obs p \<longleftrightarrow> snd (approximate_ts p obs) = enat (fst (approximate_ts p obs))"


lemma tp_pinned_decided:
  assumes pj: "pinned obs j" and pi: "pinned obs i" and nf: "\<not> tp_fails I obs j i"
  shows "tp_qualifies I obs j i"
proof -
  have memq: "mem (fst (approximate_ts i obs) - fst (approximate_ts j obs)) I"
  proof (rule ccontr)
    assume nm: "\<not> mem (fst (approximate_ts i obs) - fst (approximate_ts j obs)) I"
    have "\<forall>t t'. fst (approximate_ts i obs) \<le> t \<longrightarrow> enat t \<le> snd (approximate_ts i obs) \<longrightarrow>
             fst (approximate_ts j obs) \<le> t' \<longrightarrow> enat t' \<le> snd (approximate_ts j obs) \<longrightarrow>
             \<not> mem (t - t') I"
    proof (intro allI impI)
      fix t t'
      assume a1: "fst (approximate_ts i obs) \<le> t" and a2: "enat t \<le> snd (approximate_ts i obs)"
         and a3: "fst (approximate_ts j obs) \<le> t'" and a4: "enat t' \<le> snd (approximate_ts j obs)"
      have "enat t \<le> enat (fst (approximate_ts i obs))" using a2 pi unfolding pinned_def by simp
      hence ti: "t = fst (approximate_ts i obs)" using a1 by simp
      have "enat t' \<le> enat (fst (approximate_ts j obs))" using a4 pj unfolding pinned_def by simp
      hence tj: "t' = fst (approximate_ts j obs)" using a3 by simp
      show "\<not> mem (t - t') I" unfolding ti tj by (rule nm)
    qed
    hence "tp_fails I obs j i" unfolding tp_fails_def by blast
    thus False using nf by simp
  qed
  have lo: "left I \<le> fst (approximate_ts i obs) - fst (approximate_ts j obs)"
    and up: "enat (fst (approximate_ts i obs) - fst (approximate_ts j obs)) \<le> right I"
    using memq by simp_all
  have R: "snd (approximate_ts i obs) \<le> enat (fst (approximate_ts j obs)) + right I"
  proof -
    have "enat (fst (approximate_ts i obs)) \<le> enat (fst (approximate_ts j obs)) + right I"
      using up by (cases "right I") auto
    thus ?thesis using pi unfolding pinned_def by simp
  qed
  have L: "left I = 0 \<or> snd (approximate_ts j obs) + enat (left I) \<le> enat (fst (approximate_ts i obs))"
  proof (cases "left I = 0")
    case True thus ?thesis by simp
  next
    case False
    hence "fst (approximate_ts j obs) + left I \<le> fst (approximate_ts i obs)" using lo by simp
    thus ?thesis using pj unfolding pinned_def by simp
  qed
  show ?thesis unfolding tp_qualifies_def using L R by blast
qed

section \<open>Pinnedness along a batch\<close>

text \<open>The one thing the completion channel needs that the wire does not already carry: the
  time-points a channel has DECIDED are dated.  It is true in the real system for the same reason
  \<open>wf_temporal_shape_compl\<close> is -- a completed time-point lies in \<^const>\<open>dset\<close>, hence
  carries a timestamp, hence is a \<^const>\<open>Literal\<close> in an observation sequence that
  reflects the trace -- but neither \<^const>\<open>valid_inputs\<close> nor
  \<open>valid_ts\<close> says it, because a claim may land above a gap and
  \<open>valid_ts\<close> only demands literals below the floor the claim produces.  So it
  travels as its own hypothesis, threaded through the batch exactly as
  \<open>valid_ts\<close> is, and is discharged from the invariant at the call site.\<close>

definition pinned_dn :: "(2 \<Rightarrow> tpset) \<Rightarrow> obs_seq \<Rightarrow> bool" where
  "pinned_dn dn obs \<longleftrightarrow> (\<forall>p \<in> set_of (dn 1) \<union> set_of (dn 2). pinned obs p)"

fun pinned_ins :: "(2 \<Rightarrow> tpset) \<Rightarrow> obs_seq \<Rightarrow> (2, 'a) input list \<Rightarrow> bool" where
  "pinned_ins dn obs [] = pinned_dn dn obs"
| "pinned_ins dn obs (Val k i v # is) = pinned_ins dn obs is"
| "pinned_ins dn obs (TS tp ts # is) =
     (pinned_dn dn obs \<and> pinned_ins dn (insert_into_obsseq tp ts obs) is)"
| "pinned_ins dn obs (Stl k c # is) =
     pinned_ins (dn(k := tps_insert c (dn k))) obs is"

lemma pinned_dn_dset:
  assumes refl: "obs_reflects \<pi> obs"
      and sub: "\<And>k. set_of (dn k) \<subseteq> dset \<pi>"
  shows "pinned_dn dn obs"
  unfolding pinned_dn_def
proof (intro ballI)
  fix p assume "p \<in> set_of (dn 1) \<union> set_of (dn 2)"
  hence "p \<in> dset \<pi>" using sub[of 1] sub[of 2] by blast
  then obtain t where t: "r\<tau> \<pi> p = Some t" using dset_complete_has_ts by auto
  have ats: "approximate_ts p obs = (lower \<pi> p, upper \<pi> p)"
    using refl unfolding obs_reflects_def by simp
  have l: "lower \<pi> p = t" by (rule lower_eq_known[OF t])
  have u: "upper \<pi> p = enat t" by (rule upper_eq_known[OF t])
  show "pinned obs p" unfolding pinned_def ats using l u by simp
qed

text \<open>The relayed-batch discharge, with EXACTLY the hypotheses \<open>valid_ts_no_TS\<close> takes:
  everything a relayed claim can add is a decided time-point of the trace, and a decided time-point
  is dated.\<close>

lemma pinned_ins_no_TS:
  assumes obsref: "obs_reflects \<pi> obs"
      and dnsub:  "\<And>k. set_of (dn k) \<subseteq> dset \<pi>"
      and cmpsub: "\<And>k c. Stl k c \<in> set ins \<Longrightarrow> {c} \<subseteq> dset \<pi>"
      and nts:    "\<forall>y \<in> set ins. \<not> is_TS y"
  shows "pinned_ins dn obs ins"
  using dnsub cmpsub nts
proof (induct ins arbitrary: dn)
  case Nil
  show ?case using pinned_dn_dset[OF obsref Nil.prems(1)] by simp
next
  case (Cons x xs)
  have base: "pinned_dn dn obs" by (rule pinned_dn_dset[OF obsref Cons.prems(1)])
  have ntsx: "\<forall>y \<in> set xs. \<not> is_TS y" using Cons.prems(3) by simp
  have cmpx: "{c'} \<subseteq> dset \<pi>" if "Stl k' c' \<in> set xs" for k' c'
    using Cons.prems(2)[of k' c'] that by simp
  show ?case
  proof (cases x)
    case (Val k i v)
    have "pinned_ins dn obs xs" by (rule Cons.hyps[OF Cons.prems(1) cmpx ntsx])
    thus ?thesis unfolding Val using base by simp
  next
    case (TS j u)
    have "is_TS x" unfolding TS by simp
    thus ?thesis using Cons.prems(3) by simp
  next
    case (Stl k c)
    have rng: "{c} \<subseteq> dset \<pi>"
      using Cons.prems(2)[of k c] unfolding Stl by simp
    have sub': "set_of ((dn(k := tps_insert c (dn k))) k') \<subseteq> dset \<pi>" for k'
    proof (cases "k' = k")
      case True
      have "set_of ((dn(k := tps_insert c (dn k))) k') = set_of (dn k) \<union> {c}"
        using True by simp
      thus ?thesis using Cons.prems(1)[of k] rng by blast
    next
      case False
      have "set_of ((dn(k := tps_insert c (dn k))) k') = set_of (dn k')"
        using False by simp
      thus ?thesis using Cons.prems(1)[of k'] by blast
    qed
    have "pinned_ins (dn(k := tps_insert c (dn k))) obs xs"
      by (rule Cons.hyps[OF sub' cmpx ntsx])
    thus ?thesis unfolding Stl using base by simp
  qed
qed

section \<open>Range-wire scaffolding for the batch statement\<close>

text \<open>The two facts about the \<open>output\<close> token algebra that the batch statement needs,
  and the only ones it needs about the token type: the emission is a \<open>List.maps\<close> of
  \<^const>\<open>oVal\<close>s, so its SET is the image of the flattened pair set, and that image
  determines the pair set because the constructor is injective.\<close>

lemma maps_oVal_set:
  "set (List.maps (\<lambda>(v, is). map (\<lambda>i. oVal i (g v)) is) xs)
   = (\<lambda>(v, i). oVal i (g v)) ` {(v, i). \<exists>is. (v, is) \<in> set xs \<and> i \<in> set is}"
  by force

lemma oVal_image_eq_iff:
  "((\<lambda>(v, i). oVal i v) ` A = (\<lambda>(v, i). oVal i v) ` B) \<longleftrightarrow> A = B"
proof -
  have "inj_on (\<lambda>(v, i). oVal i v) (A \<union> B)"
    by (auto intro!: inj_onI split: prod.splits)
  thus ?thesis by (rule inj_on_Un_image_eq_iff)
qed

text \<open>A batch that consists of \<^const>\<open>oVal\<close> tokens only is legal against the EMPTY
  announced set, and announces nothing.  Neither is enough for this operator any more -- it emits
  claims, and its completed set is not empty -- but both remain exactly right for the operators
  whose completed set still is (\<open>Until\<close>, \<open>NegSince\<close>, \<open>NegUntil\<close>), which
  is why they stay here.\<close>


lemma announced_oVal_shape:
  assumes "\<forall>x \<in> set os. \<exists>j w. x = oVal j (g w)"
  shows "announced os = {}"
  using assms
proof (induct os)
  case Nil thus ?case by simp
next
  case (Cons x xs)
  obtain j w where xeq: "x = oVal j (g w)" using Cons.prems by auto
  have "announced xs = {}" using Cons by simp
  thus ?case unfolding xeq by simp
qed

text \<open>The observation sequence a batch leaves behind.  Same fold as \<open>obs_after\<close>
  (Temporal.thy) on the range token type: only an \<^const>\<open>TS\<close> contributes, and a claim
  never does -- a completion carries no timestamp, which is exactly why a temporal operator has
  to route "there is a Literal below the floor" through its completed set AND
  \<^const>\<open>obs_reflects\<close> rather than off the token stream.\<close>

definition obs_after :: "obs_seq \<Rightarrow> ('k, 'a) input list \<Rightarrow> obs_seq" where
  "obs_after obs ins =
     foldl (\<lambda>ob ip. case ip of TS tp ts \<Rightarrow> insert_into_obsseq tp ts ob | _ \<Rightarrow> ob) obs ins"

lemma obs_after_Nil [simp]: "obs_after obs [] = obs"
  by (simp add: obs_after_def)

lemma obs_after_Cons [simp]:
  "obs_after obs (Val k i v # ins) = obs_after obs ins"
  "obs_after obs (TS tp ts # ins) = obs_after (insert_into_obsseq tp ts obs) ins"
  "obs_after obs (Stl k c # ins) = obs_after obs ins"
  by (simp_all add: obs_after_def)

text \<open>\<^bold>\<open>Timestamp legality on the range wire.\<close>  The twin of \<open>valid_ts\<close>
  (Temporal.thy), with the two frontier reads replaced by the completed sets' prefix floor.  The
  \<^const>\<open>TS\<close> clause is unchanged apart from that: a timestamp may only land at a
  time-point at or above the floor, may not overwrite a \<^const>\<open>Literal\<close>, and must lie
  inside the bounds already known for that point.

  The \<^const>\<open>Stl\<close> clause is where the two wires differ.  \<open>valid_ts\<close> demands
  literals below the point an \<open>Adv\<close> moves to; here the claim may land ABOVE a gap and
  move the floor by an unbounded amount or not at all, so the demand is stated on the floor the
  claim actually produces, \<open>hull_of\<close> of the widened set.  This is the hypothesis the
  garbage collector consumes, and it is exactly the "two enforcement points" obligation: a caller
  discharges it from \<open>set_of (dn k) = compl_set \<pi> child\<close> together with
  \<^const>\<open>obs_reflects\<close>, never from the token stream alone.\<close>

fun valid_ts :: "obs_seq \<Rightarrow> (2, 'a) input list \<Rightarrow> bool" where
  "valid_ts obs [] = True"
| "valid_ts obs (Val k i v # is) = valid_ts obs is"
| "valid_ts obs (TS tp ts # is) =
     ((\<forall>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t) \<and>
      fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts \<and>
      enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<and>
      valid_ts (insert_into_obsseq tp ts obs) is)"
| "valid_ts obs (Stl k c # is) =
     ((\<forall>p \<in> {c}. \<exists>t. find (inside_tp p) obs = Some (Literal p t)) \<and>
      valid_ts obs is)"

text \<open>\<^bold>\<open>Discharging the two obligations for a RELAYED batch.\<close>  The wire hands this
  operator its own broadcast first and the children's batches after, and a relayed batch never
  carries an \<^const>\<open>TS\<close> -- \<^const>\<open>oi\<close> tags verdicts and claims only.  So the whole
  of \<^const>\<open>valid_ts\<close> on that segment reduces to the \<^const>\<open>Stl\<close> clause, and the
  two lemmas below say what a caller must supply for it.

  The first is bookkeeping: a batch with no timestamp leaves the observation sequence where it
  was.  The second is the real content, and it is the "two enforcement points" argument in its
  reusable form.  Every time-point a claim in the batch can push below the floor is one of the
  trace's DECIDED time-points, either because it was already in a completed set or because the
  claim announces it; a decided time-point carries a timestamp, and
  \<^const>\<open>obs_reflects\<close> turns that timestamp into the \<^const>\<open>Literal\<close> the
  collector's precondition asks for.  Neither hypothesis gives it alone, which is why both the
  completed-set containments and the reflection appear.\<close>

lemma obs_after_no_TS:
  "\<forall>y \<in> set ins. \<not> is_TS y \<Longrightarrow> obs_after obs ins = obs"
proof (induct ins arbitrary: obs)
  case Nil
  show ?case by simp
next
  case (Cons x xs)
  have nts: "\<forall>y \<in> set xs. \<not> is_TS y" using Cons.prems by simp
  have ih: "obs_after obs xs = obs" by (rule Cons.hyps[OF nts])
  have nx: "\<not> is_TS x" using Cons.prems by simp
  show ?case using nx ih by (cases x) simp_all
qed

text \<open>The observation sequence stays well formed across a whole batch: \<^const>\<open>valid_ts\<close>
  hands the insertion lemma its three side conditions at every \<^const>\<open>TS\<close>, and the other
  input forms do not move \<open>obs\<close>.  This is the wire's replacement for reading
  well-formedness out of the operator invariants, which no longer carry it.\<close>

lemma wf_obs_seq_obs_after:
  "valid_ts obs ins \<Longrightarrow> wf_obs_seq obs \<Longrightarrow> wf_obs_seq (obs_after obs ins)"
proof (induct obs ins rule: valid_ts.induct)
  case (1 obs)
  thus ?case by simp
next
  case (2 obs k i v "is")
  have vts: "valid_ts obs is" using "2.prems"(1) by simp
  have oa: "obs_after obs (Val k i v # is) = obs_after obs is" by (simp add: obs_after_def)
  show ?case unfolding oa by (rule "2.hyps"[OF vts "2.prems"(2)])
next
  case (3 obs tp ts "is")
  from "3.prems"(1) have notlit: "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
    and tslo: "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
    and tshi: "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
    and vts': "valid_ts (insert_into_obsseq tp ts obs) is" by simp_all
  have wf': "wf_obs_seq (insert_into_obsseq tp ts obs)"
    by (rule wf_obs_seq_insert_into_obsseq[OF "3.prems"(2) notlit tslo tshi])
  have oa: "obs_after obs (TS tp ts # is) = obs_after (insert_into_obsseq tp ts obs) is"
    by (simp add: obs_after_def)
  show ?case unfolding oa by (rule "3.hyps"[OF vts' wf'])
next
  case (4 obs k c "is")
  have vts: "valid_ts obs is" using "4.prems"(1) by simp
  have oa: "obs_after obs (Stl k c # is) = obs_after obs is" by (simp add: obs_after_def)
  show ?case unfolding oa by (rule "4.hyps"[OF vts "4.prems"(2)])
qed

lemma valid_ts_no_TS:
  assumes obsref: "obs_reflects \<pi> obs"
      and cmpsub: "\<And>k c. Stl k c \<in> set ins \<Longrightarrow> {c} \<subseteq> dset \<pi>"
      and nts:    "\<forall>y \<in> set ins. \<not> is_TS y"
  shows "valid_ts obs ins"
proof -
  have lit: "\<exists>t. find (inside_tp p) obs = Some (Literal p t)" if p: "p \<in> dset \<pi>" for p
  proof -
    obtain t where t: "r\<tau> \<pi> p = Some t" using dset_complete_has_ts[OF p] by auto
    have "find (inside_tp p) obs = Some (Literal p t)"
      using t obsref unfolding obs_reflects_def by blast
    thus ?thesis by blast
  qed
  show ?thesis using cmpsub nts
  proof (induct ins)
    case Nil
    show ?case by simp
  next
    case (Cons x xs)
    have ntsx: "\<forall>y \<in> set xs. \<not> is_TS y" using Cons.prems(2) by simp
    have cmpx: "{c'} \<subseteq> dset \<pi>" if "Stl k' c' \<in> set xs" for k' c'
    proof (rule Cons.prems(1)[of k' c'])
      show "Stl k' c' \<in> set (x # xs)" using that by simp
    qed
    show ?case
    proof (cases x)
      case (Val k i v)
      have "valid_ts obs xs" by (rule Cons.hyps[OF cmpx ntsx])
      thus ?thesis unfolding Val by simp
    next
      case (TS j u)
      have "is_TS x" unfolding TS by simp
      thus ?thesis using Cons.prems(2) by simp
    next
      case (Stl k c)
      have rng: "{c} \<subseteq> dset \<pi>"
      proof (rule Cons.prems(1)[of k c])
        show "Stl k c \<in> set (x # xs)" unfolding Stl by simp
      qed
      have rcov: "\<forall>p \<in> {c}. \<exists>t. find (inside_tp p) obs = Some (Literal p t)"
      proof
        fix p assume "p \<in> {c}"
        hence "p \<in> dset \<pi>" using rng by blast
        thus "\<exists>t. find (inside_tp p) obs = Some (Literal p t)" by (rule lit)
      qed
      have tail: "valid_ts obs xs" by (rule Cons.hyps[OF cmpx ntsx])
      show ?thesis unfolding Stl using rcov tail by simp
    qed
  qed
qed

lemma inj_on_perm_pair:
  assumes d2:  "distinct (attrs (2 :: 2))"
      and sub: "set (attrs 2) \<subseteq> set (sane_union (attrs 1) (attrs 2))"
      and len: "\<And>w m. (w, m) \<in> S \<Longrightarrow> length w = length (attrs 2)"
  shows "inj_on (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) S"
proof (rule inj_onI)
  fix x y assume xS: "x \<in> S" and yS: "y \<in> S"
    and eq: "(\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) x
           = (\<lambda>(v, i). (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v, i)) y"
  obtain v i where x: "x = (v, i)" by (cases x)
  obtain w j where y: "y = (w, j)" by (cases y)
  from eq x y have pe: "perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v
                      = perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w"
    and ij: "i = j" by auto
  have lv: "length v = length (attrs 2)" using len xS x by simp
  have lw: "length w = length (attrs 2)" using len yS y by simp
  have "v = perm_tuple (sane_union (attrs 1) (attrs 2)) (attrs 2)
              (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) v)"
    by (rule perm_tuple_cancel[OF d2 sub lv, symmetric])
  also have "\<dots> = perm_tuple (sane_union (attrs 1) (attrs 2)) (attrs 2)
              (perm_tuple (attrs 2) (sane_union (attrs 1) (attrs 2)) w)"
    unfolding pe ..
  also have "\<dots> = w" by (rule perm_tuple_cancel[OF d2 sub lw])
  finally show "x = y" using x y ij by simp
qed

section \<open>The shape the four binary temporal invariants share\<close>

text \<open>\<open>wf_since\<close>, \<open>wf_until\<close>, \<open>wf_NegSince\<close> and
  \<open>wf_NegUntil\<close> each carry the same five conjuncts beside their own core and their own
  maximality conjunct.  Two couple the channel map to the children's completed sets, one is the
  free-variable inclusion every binary temporal formula is built with, and two say the observation
  sequence is well formed and reflects the trace.  Not one of them mentions the operator, its
  polarity or its mode, which is exactly why they factor: they describe the CARRIER the four
  operators share, not anything a particular operator computes.\<close>

definition wf_temporal_shape ::
  "(Formula.name \<times> event_data list) rtrace \<Rightarrow> tra \<Rightarrow> tra \<Rightarrow>
   (2 \<Rightarrow> tpset) \<Rightarrow> obs_seq \<Rightarrow> bool" where
  "wf_temporal_shape \<pi> \<alpha> \<beta> dn obs \<longleftrightarrow>
     set_of (dn 1) = compl_set \<pi> \<alpha> \<and>
     set_of (dn 2) = compl_set \<pi> \<beta> \<and>
     FV_tra \<alpha> \<subseteq> FV_tra \<beta> \<and>
     obs_reflects \<pi> obs \<and>
     wf_obs_seq obs"

lemma wf_temporal_shapeD_dn:
  "wf_temporal_shape \<pi> \<alpha> \<beta> dn obs \<Longrightarrow>
     set_of (dn 1) = compl_set \<pi> \<alpha> \<and> set_of (dn 2) = compl_set \<pi> \<beta>"
  unfolding wf_temporal_shape_def by blast

lemma wf_temporal_shapeD_fv:
  "wf_temporal_shape \<pi> \<alpha> \<beta> dn obs \<Longrightarrow> FV_tra \<alpha> \<subseteq> FV_tra \<beta>"
  unfolding wf_temporal_shape_def by blast

lemma wf_temporal_shapeD_obs:
  "wf_temporal_shape \<pi> \<alpha> \<beta> dn obs \<Longrightarrow>
     obs_reflects \<pi> obs \<and> wf_obs_seq obs"
  unfolding wf_temporal_shape_def by blast

text \<open>Two helpers for the GC cores.  A beta key stored in an alpha key's cell projects onto that alpha
  key, by the back index; and a conjunction whose conjuncts agree except one, which agrees under
  another conjunct, is unchanged.\<close>

lemma back_index_cell_proj:
  assumes bi: "\<forall>(a, bs) \<in> set back_index. \<forall>b \<in> set bs. a = proj b"
      and dom: "set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner"
      and lk: "inner \<beta>_key = Some sats"
  shows "\<alpha>_key = proj \<beta>_key"
proof -
  have "\<beta>_key \<in> set (back_index_all_\<beta> \<alpha>_key back_index)" using dom lk by auto
  then obtain vals where av: "(\<alpha>_key, vals) \<in> set back_index" and bv: "\<beta>_key \<in> set vals"
    using back_index_all_\<beta>_mem by blast
  show ?thesis using bi av bv by fastforce
qed

lemma conj_cong_cells:
  assumes "B \<Longrightarrow> C = C'"
  shows "(P1 \<and> P2 \<and> P3 \<and> B \<and> D \<and> C \<and> E) = (P1 \<and> P2 \<and> P3 \<and> B \<and> D \<and> C' \<and> E)"
  using assms by blast

section \<open>The GC core the two positive temporal invariants share\<close>

text \<open>\<open>wf_since\<close> and \<open>wf_until\<close> keep the same state, the retained alpha time-points per
  alpha key and the satisfaction records per beta key, and their invariants on it differ in exactly
  three places.  Those are the places \<open>mode\<close> dispatches on: the mode handed to
  \<^const>\<open>wf_Sats\<close>; which alpha time-points the frontier retains (the live ones in the past,
  the ones that can still reach the frontier in the future); and which beta verdicts must own a
  record (the live ones in the past, the ones at or above the frontier in the future).  The negated
  operators' core \<open>rwf_negi_gc\<close> dispatches on its mode in the same way.\<close>

definition "wf_temporal_gc mode m ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs back_index sats_seqs \<longleftrightarrow>
  proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) \<and>
  attrs (1 :: 2) = fv_tra \<alpha> \<and>
  attrs (2 :: 2) = fv_tra \<beta> \<and>
  (\<forall>(a, bs) \<in> set back_index. \<forall>b \<in> set bs. a = proj b) \<and>
  distinct (back_index_all_\<alpha> back_index) \<and>
  (\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
    Some ((inner, pseq)) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some (sats) \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and>
                    wf_Sats mode m proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True)
      \<and> \<alpha>_key \<in> fst ` set back_index
      \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
      \<and> (set pseq = (if mode = Temporal.Past
                       then {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i}
                       else {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> (\<forall>k. i < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ooov\<alpha>))}))
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and>
              (if mode = Temporal.Past
               then {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i}
               else {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> (\<forall>k. i < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ooov\<alpha>))}) = {}) \<and>
  (\<forall>b j. (b, j) \<in> ooov\<beta> \<and> (if mode = Temporal.Future then m \<le> j else live_tp m I obs j) \<longrightarrow>
     (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats))"

text \<open>The definition leaves out \<open>\<alpha>_key = proj \<beta>_key\<close> in each cell: it follows from the
  back index, since a stored beta key lies in its alpha key's slot, and every beta filed there projects
  to that key.  This lemma states the body with the conjunct, so proofs that read the invariant through
  it see every cell's projection as a fact.\<close>

lemma wf_temporal_gc_unfold:
  "wf_temporal_gc mode m ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs back_index sats_seqs \<longleftrightarrow>
  proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) \<and>
  attrs (1 :: 2) = fv_tra \<alpha> \<and>
  attrs (2 :: 2) = fv_tra \<beta> \<and>
  (\<forall>(a, bs) \<in> set back_index. \<forall>b \<in> set bs. a = proj b) \<and>
  distinct (back_index_all_\<alpha> back_index) \<and>
  (\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
    Some ((inner, pseq)) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some (sats) \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
                    wf_Sats mode m proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True)
      \<and> \<alpha>_key \<in> fst ` set back_index
      \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
      \<and> (set pseq = (if mode = Temporal.Past
                       then {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i}
                       else {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> (\<forall>k. i < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ooov\<alpha>))}))
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and>
              (if mode = Temporal.Past
               then {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i}
               else {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> (\<forall>k. i < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ooov\<alpha>))}) = {}) \<and>
  (\<forall>b j. (b, j) \<in> ooov\<beta> \<and> (if mode = Temporal.Future then m \<le> j else live_tp m I obs j) \<longrightarrow>
     (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats))"
proof -
  have cell: "(case sats_seqs \<alpha>_key of
    Some ((inner, pseq)) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some (sats) \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and>
                    wf_Sats mode m proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True)
      \<and> \<alpha>_key \<in> fst ` set back_index
      \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
      \<and> (set pseq = (if mode = Temporal.Past
                       then {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i}
                       else {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> (\<forall>k. i < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ooov\<alpha>))}))
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and>
              (if mode = Temporal.Past
               then {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i}
               else {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> (\<forall>k. i < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ooov\<alpha>))}) = {}) = (case sats_seqs \<alpha>_key of
    Some ((inner, pseq)) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some (sats) \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
                    wf_Sats mode m proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True)
      \<and> \<alpha>_key \<in> fst ` set back_index
      \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
      \<and> (set pseq = (if mode = Temporal.Past
                       then {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i}
                       else {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> (\<forall>k. i < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ooov\<alpha>))}))
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and>
              (if mode = Temporal.Past
               then {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i}
               else {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> (\<forall>k. i < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ooov\<alpha>))}) = {})"
    if bi: "\<forall>(a, bs) \<in> set back_index. \<forall>b \<in> set bs. a = proj b" for \<alpha>_key \<beta>_key
  proof (cases "sats_seqs \<alpha>_key")
    case None
    thus ?thesis by (simp only: None option.case)
  next
    case (Some x)
    then obtain inner pseq where sq: "sats_seqs \<alpha>_key = Some (inner, pseq)" by (cases x) auto
    show ?thesis
    proof (cases "inner \<beta>_key")
      case None
      thus ?thesis by (simp only: sq None option.case prod.case)
    next
      case (Some sats)
      have pr: "set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner \<Longrightarrow> \<alpha>_key = proj \<beta>_key"
        by (rule back_index_cell_proj[where inner = inner and \<beta>_key = \<beta>_key, OF bi _ Some])
      show ?thesis by (simp only: sq Some option.case prod.case) (use pr in blast)
    qed
  qed
  have cells: "(\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
    Some ((inner, pseq)) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some (sats) \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and>
                    wf_Sats mode m proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True)
      \<and> \<alpha>_key \<in> fst ` set back_index
      \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
      \<and> (set pseq = (if mode = Temporal.Past
                       then {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i}
                       else {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> (\<forall>k. i < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ooov\<alpha>))}))
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and>
              (if mode = Temporal.Past
               then {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i}
               else {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> (\<forall>k. i < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ooov\<alpha>))}) = {}) = (\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
    Some ((inner, pseq)) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some (sats) \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
                    wf_Sats mode m proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True)
      \<and> \<alpha>_key \<in> fst ` set back_index
      \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
      \<and> (set pseq = (if mode = Temporal.Past
                       then {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i}
                       else {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> (\<forall>k. i < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ooov\<alpha>))}))
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and>
              (if mode = Temporal.Past
               then {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp m I obs i}
               else {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> (\<forall>k. i < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ooov\<alpha>))}) = {})"
    if bi: "\<forall>(a, bs) \<in> set back_index. \<forall>b \<in> set bs. a = proj b"
    by (simp only: cell[OF bi])
  show ?thesis unfolding wf_temporal_gc_def by (rule conj_cong_cells[OF cells])
qed

text \<open>The two literal instances, stated as exactly the bodies the Past and Future preservation
  developments were written against, so their proof texts read the core unchanged.\<close>

lemma wf_temporal_gc_Past_unfold:
  "wf_temporal_gc Temporal.Past fr ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs back_index sats_seqs \<longleftrightarrow>
  proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) \<and>
  attrs (1 :: 2) = fv_tra \<alpha> \<and>
  attrs (2 :: 2) = fv_tra \<beta> \<and>
  (\<forall>(a, bs) \<in> set back_index. \<forall>b \<in> set bs. a = proj b) \<and>
  distinct (back_index_all_\<alpha> back_index) \<and>
  (\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
    Some ((inner, pseq)) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some (sats) \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key
                    \<and> wf_Sats Temporal.Past fr proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True)
      \<and> \<alpha>_key \<in> fst ` set back_index \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp fr I obs i})
  | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and> {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> live_tp fr I obs i} = {}) \<and>
  (\<forall>b j. (b, j) \<in> ooov\<beta> \<and> live_tp fr I obs j \<longrightarrow>
     (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats))"
proof -
  have c1: "(Temporal.Past = Temporal.Past) = True" by simp
  have c2: "(Temporal.Past = Temporal.Future) = False" by simp
  show ?thesis unfolding wf_temporal_gc_unfold c1 c2 if_True if_False by (rule refl)
qed

lemma wf_temporal_gc_Future_unfold:
  "wf_temporal_gc Temporal.Future m ooov\<alpha> ooov\<beta> \<alpha> \<beta> proj I obs attrs back_index sats_seqs \<longleftrightarrow>
  proj = perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>) \<and>
  attrs (1 :: 2) = fv_tra \<alpha> \<and>
  attrs (2 :: 2) = fv_tra \<beta> \<and>
  (\<forall>(a, bs) \<in> set back_index. \<forall>b \<in> set bs. a = proj b) \<and>
  distinct (back_index_all_\<alpha> back_index) \<and>
  (\<forall>\<alpha>_key \<beta>_key. case sats_seqs \<alpha>_key of
    Some ((inner, pseq)) \<Rightarrow> distinct pseq \<and> (case inner \<beta>_key of
        Some (sats) \<Rightarrow> \<beta>_key \<in> fst ` ooov\<beta> \<and> \<alpha>_key = proj \<beta>_key \<and>
                    wf_Sats Temporal.Future m proj I obs ooov\<alpha> ooov\<beta> \<beta>_key sats
      | None \<Rightarrow> True)
      \<and> \<alpha>_key \<in> fst ` set back_index
      \<and> set (back_index_all_\<beta> \<alpha>_key back_index) = dom inner
      \<and> (set pseq = {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> (\<forall>k. i < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ooov\<alpha>))})
    | None \<Rightarrow> \<alpha>_key \<notin> fst ` set back_index \<and>
              {i. (\<alpha>_key, i) \<in> ooov\<alpha> \<and> (m \<le> i \<or> (\<forall>k. i < k \<and> k < m \<longrightarrow> (\<alpha>_key, k) \<in> ooov\<alpha>))} = {}) \<and>
  (\<forall>b j. (b, j) \<in> ooov\<beta> \<and> m \<le> j \<longrightarrow>
     (\<exists>inner pseq sats. sats_seqs (proj b) = Some (inner, pseq) \<and> inner b = Some sats))"
proof -
  have c1: "(Temporal.Future = Temporal.Past) = False" by simp
  have c2: "(Temporal.Future = Temporal.Future) = True" by simp
  show ?thesis unfolding wf_temporal_gc_unfold c1 c2 if_True if_False by (rule refl)
qed

text \<open>The literal coverage below the joint floor, and it is a consequence of the shape alone.
  A point below the floor is covered on the alpha channel, hence lies in that child's completed set,
  hence in \<^const>\<open>dset\<close>, hence carries a timestamp, which
  \<^const>\<open>obs_reflects\<close> turns into the \<^const>\<open>Literal\<close> the collector
  asks for.  The four operators used to prove this separately, with only the two destructors
  renamed.\<close>

lemma wf_temporal_shape_compl:
  assumes wf: "wf_temporal_shape \<pi> \<alpha> \<beta> dn obs"
  shows "\<forall>p < min (hull_of (dn 1)) (hull_of (dn 2)). \<exists>t. find (inside_tp p) obs = Some (Literal p t)"
proof (intro allI impI)
  fix p assume pm: "p < min (hull_of (dn 1)) (hull_of (dn 2))"
  have "p < hull_of (dn 1)" using pm by simp
  hence cov: "covered (dn 1) p" by (rule covered_hull)
  have pin: "p \<in> set_of (dn 1)" using cov unfolding covered_def .
  have d1: "set_of (dn 1) = compl_set \<pi> \<alpha>" using wf_temporal_shapeD_dn[OF wf] by blast
  have "p \<in> compl_set \<pi> \<alpha>" using pin unfolding d1 .
  hence "p \<in> dset \<pi>" using compl_set_subset_dset by blast
  then obtain t where t: "r\<tau> \<pi> p = Some t" using dset_complete_has_ts by auto
  have "find (inside_tp p) obs = Some (Literal p t)"
    using t wf_temporal_shapeD_obs[OF wf] unfolding obs_reflects_def by blast
  thus "\<exists>t. find (inside_tp p) obs = Some (Literal p t)" by blast
qed

text \<open>\<^bold>\<open>The set-form coverage, discharged the same way and without the floor.\<close>
  Every time-point either channel has decided lies in that child's completed set, hence is dated and
  appears as a literal.  This is the hypothesis that lets a batch theorem cross a completion claim
  without asking where the floor moved.\<close>

lemma wf_temporal_shape_complS:
  assumes wf: "wf_temporal_shape \<pi> \<alpha> \<beta> dn obs"
  shows "\<forall>p \<in> set_of (dn 1) \<union> set_of (dn 2). \<exists>t. find (inside_tp p) obs = Some (Literal p t)"
proof
  fix p assume pm: "p \<in> set_of (dn 1) \<union> set_of (dn 2)"
  have d: "set_of (dn 1) = compl_set \<pi> \<alpha> \<and> set_of (dn 2) = compl_set \<pi> \<beta>"
    using wf_temporal_shapeD_dn[OF wf] by blast
  have "p \<in> compl_set \<pi> \<alpha> \<or> p \<in> compl_set \<pi> \<beta>" using pm d by blast
  hence "p \<in> dset \<pi>" using compl_set_subset_dset by blast
  then obtain t where t: "r\<tau> \<pi> p = Some t" using dset_complete_has_ts by auto
  have "find (inside_tp p) obs = Some (Literal p t)"
    using t wf_temporal_shapeD_obs[OF wf] unfolding obs_reflects_def by blast
  thus "\<exists>t. find (inside_tp p) obs = Some (Literal p t)" by blast
qed

text \<open>\<^bold>\<open>And the pinnedness hypothesis, derived the same way.\<close>  Same three steps,
  with \<^const>\<open>obs_reflects\<close> read on the BOUNDS clause rather than on the
  \<^const>\<open>Literal\<close> clauses.  This is the fact \<open>valid_ts\<close> does NOT carry: it
  demands literals only below the floor a claim produces, and a claim landing above a gap dates
  nothing there.\<close>

lemma wf_temporal_shape_pinned:
  assumes wf: "wf_temporal_shape \<pi> \<alpha> \<beta> dn obs"
  shows "pinned_dn dn obs"
proof (rule pinned_dn_dset)
  show "obs_reflects \<pi> obs" using wf_temporal_shapeD_obs[OF wf] by blast
  fix k :: 2
  show "set_of (dn k) \<subseteq> dset \<pi>"
  proof (cases "k = 1")
    case True
    have "set_of (dn 1) = compl_set \<pi> \<alpha>" using wf_temporal_shapeD_dn[OF wf] by blast
    thus ?thesis unfolding True using compl_set_subset_dset by blast
  next
    case False
    hence k2: "k = 2" by (rule not1_2_eq_2)
    have "set_of (dn 2) = compl_set \<pi> \<beta>" using wf_temporal_shapeD_dn[OF wf] by blast
    thus ?thesis unfolding k2 using compl_set_subset_dset by blast
  qed
qed

text \<open>A pure list fact about the \<open>map the o filter (\<noteq> None)\<close> idiom the
  clean-up functions are written in.  \<open>Since\<close>, \<open>Until\<close> and the negated pair
  each rebuilt it inline, which is why the same one-line justification appeared three times.\<close>

lemma the_Some_mem:
  "Some y \<in> set zs \<Longrightarrow> y \<in> set (map the zs)"
  by force

lemma the_filter_Some_mem:
  "Some y \<in> set xs \<Longrightarrow> y \<in> set (map the (filter (\<lambda>i. i \<noteq> None) xs))"
  by (rule the_Some_mem) simp

subsection \<open>The collector's structure, once for every pseq cleaner\<close>

text \<open>The collectors of the four window operators are \<^const>\<open>clean_up_temporal_gen\<close> at three
  pseq cleaners (\<open>clean_up_temporal\<close>, \<open>clean_up_temporal_fut_pos\<close> and
  \<open>clean_up_temporal_fut_reach\<close> are abbreviations).  The structural facts below read the cleaner
  only through its result, so they are proved once here.\<close>

lemma clean_up_temporal_mapping_lookup:
  assumes cu: "clean_up_temporal_gen cl mode f_tp I obs back_index mapping = (back_index', sats_seqs')"
      and lk: "sats_seqs' \<alpha> = Some (inner', pseq')"
  shows "\<exists>inner pseq \<beta>s'. mapping \<alpha> = Some (inner, pseq)
         \<and> pseq' = cl pseq
         \<and> (\<beta>s', inner') = clean_up_inner_mapping mode f_tp I obs (back_index_all_\<beta> \<alpha> back_index) inner"
proof -
  let ?per\<alpha> = "\<lambda>a. case mapping a of None \<Rightarrow> None | Some (inn, ps) \<Rightarrow>
      (let psC = cl ps;
           (bsC, inC) = clean_up_inner_mapping mode f_tp I obs (back_index_all_\<beta> a back_index) inn
       in if bsC = [] \<and> psC = [] then None else Some ((a, bsC), (inC, psC)))"
  have ss_eq: "sats_seqs' = map_of (map (\<lambda>((a,_),x). (a, x))
        (map the (filter (\<lambda>i. i \<noteq> None) (map ?per\<alpha> (back_index_all_\<alpha> back_index)))))"
    using cu by (simp add: clean_up_temporal_gen_def Let_def)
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
    obtain bsC inC where ci: "clean_up_inner_mapping mode f_tp I obs (back_index_all_\<beta> \<alpha>0 back_index) inn = (bsC, inC)"
      by fastforce
    from Some ip ci ev have
      "(if bsC = [] \<and> cl ps = [] then None else Some ((\<alpha>0, bsC), (inC, cl ps)))
       = Some ((\<alpha>, \<beta>s'), (inner', pseq'))" by (simp add: Let_def)
    hence "Some ((\<alpha>0, bsC), (inC, cl ps)) = Some ((\<alpha>, \<beta>s'), (inner', pseq'))"
      by (auto split: if_splits)
    hence eqs: "\<alpha>0 = \<alpha>" "bsC = \<beta>s'" "inC = inner'" "cl ps = pseq'" by auto
    from Some ip eqs(1) have mp: "mapping \<alpha> = Some (inn, ps)" by simp
    have "pseq' = cl ps" using eqs(4) by simp
    moreover have "(\<beta>s', inner') = clean_up_inner_mapping mode f_tp I obs (back_index_all_\<beta> \<alpha> back_index) inn"
      using ci eqs(1,2,3) by simp
    ultimately show ?thesis using mp by blast
  qed
qed

lemma clean_up_temporal_back_index_dom:
  assumes "clean_up_temporal_gen cl mode fr_new I obs back_index mapping = (back_index', sats_seqs')"
  shows "fst ` set back_index' = dom sats_seqs'"
proof -
  let ?per\<alpha> = "\<lambda>a. case mapping a of None \<Rightarrow> None | Some (inn, ps) \<Rightarrow>
      (let psC = cl ps;
           (bsC, inC) = clean_up_inner_mapping mode fr_new I obs (back_index_all_\<beta> a back_index) inn
       in if bsC = [] \<and> psC = [] then None else Some ((a, bsC), (inC, psC)))"
  let ?m3 = "map the (filter (\<lambda>i. i \<noteq> None) (map ?per\<alpha> (back_index_all_\<alpha> back_index)))"
  have bi: "back_index' = map fst ?m3"
    using assms by (simp add: clean_up_temporal_gen_def Let_def)
  have ss: "sats_seqs' = map_of (map (\<lambda>((a,_),x). (a, x)) ?m3)"
    using assms by (simp add: clean_up_temporal_gen_def Let_def)
  show ?thesis unfolding bi ss by (rule back_index_dom_helper)
qed

lemma clean_up_temporal_back_index_lookup:
  assumes cu: "clean_up_temporal_gen cl mode f_tp I obs back_index mapping = (back_index', sats_seqs')"
      and mem: "(a, bs) \<in> set back_index'"
  shows "\<exists>inner pseq inner'. mapping a = Some (inner, pseq)
         \<and> (bs, inner') = clean_up_inner_mapping mode f_tp I obs (back_index_all_\<beta> a back_index) inner"
proof -
  let ?per\<alpha> = "\<lambda>\<alpha>. case mapping \<alpha> of None \<Rightarrow> None | Some (inn, ps) \<Rightarrow>
      (let psC = cl ps;
           (bsC, inC) = clean_up_inner_mapping mode f_tp I obs (back_index_all_\<beta> \<alpha> back_index) inn
       in if bsC = [] \<and> psC = [] then None else Some ((\<alpha>, bsC), (inC, psC)))"
  have bi_eq: "back_index' = map fst (map the (filter (\<lambda>i. i \<noteq> None) (map ?per\<alpha> (back_index_all_\<alpha> back_index))))"
    using cu by (simp add: clean_up_temporal_gen_def Let_def)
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
    obtain bsC inC where ci: "clean_up_inner_mapping mode f_tp I obs (back_index_all_\<beta> \<alpha>0 back_index) inn = (bsC, inC)"
      by fastforce
    from Some ipe ci ev have "(if bsC = [] \<and> cl ps = [] then None else Some ((\<alpha>0, bsC), (inC, cl ps))) = Some e"
      by (simp add: Let_def)
    hence "e = ((\<alpha>0, bsC), (inC, cl ps))" by (auto split: if_splits)
    with fe have "(a, bs) = (\<alpha>0, bsC)" by simp
    hence ab: "a = \<alpha>0" "bs = bsC" by auto
    from Some ipe ci ab show ?thesis by auto
  qed
qed

lemma clean_up_temporal_dropped_pseq_empty:
  assumes cu: "clean_up_temporal_gen cl mode f_tp I obs back_index mapping = (back_index', sats_seqs')"
      and lk: "sats_seqs' \<alpha> = None"
      and in\<alpha>s: "\<alpha> \<in> set (back_index_all_\<alpha> back_index)"
      and mp: "mapping \<alpha> = Some (inner, pseq)"
  shows "cl pseq = []"
proof (rule ccontr)
  assume ne: "cl pseq \<noteq> []"
  let ?per\<alpha> = "\<lambda>a. case mapping a of None \<Rightarrow> None | Some (inn, ps) \<Rightarrow>
      (let psC = cl ps;
           (bsC, inC) = clean_up_inner_mapping mode f_tp I obs (back_index_all_\<beta> a back_index) inn
       in if bsC = [] \<and> psC = [] then None else Some ((a, bsC), (inC, psC)))"
  obtain bsC inC where ci: "clean_up_inner_mapping mode f_tp I obs (back_index_all_\<beta> \<alpha> back_index) inner = (bsC, inC)"
    by (cases "clean_up_inner_mapping mode f_tp I obs (back_index_all_\<beta> \<alpha> back_index) inner") auto
  have per\<alpha>: "?per\<alpha> \<alpha> = Some ((\<alpha>, bsC), (inC, cl pseq))"
    using mp ci ne by (simp add: Let_def)
  have ss_eq: "sats_seqs' = map_of (map (\<lambda>((a,_),x). (a, x))
        (map the (filter (\<lambda>i. i \<noteq> None) (map ?per\<alpha> (back_index_all_\<alpha> back_index)))))"
    using cu by (simp add: clean_up_temporal_gen_def Let_def)
  have inSome: "Some ((\<alpha>, bsC), (inC, cl pseq)) \<in> set (map ?per\<alpha> (back_index_all_\<alpha> back_index))"
    using in\<alpha>s per\<alpha> by (metis (no_types, lifting) image_eqI set_map)
  have inThe: "((\<alpha>, bsC), (inC, cl pseq))
        \<in> set (map the (filter (\<lambda>i. i \<noteq> None) (map ?per\<alpha> (back_index_all_\<alpha> back_index))))"
    using inSome by (rule the_filter_Some_mem)
  hence "\<alpha> \<in> fst ` set (map (\<lambda>((a,_),x). (a, x))
        (map the (filter (\<lambda>i. i \<noteq> None) (map ?per\<alpha> (back_index_all_\<alpha> back_index)))))"
    by (force simp: image_iff)
  hence "\<alpha> \<in> dom sats_seqs'" using ss_eq by (simp add: dom_map_of_conv_image_fst)
  thus False using lk by (simp add: domIff)
qed

lemma clean_up_temporal_key_survives:
  assumes cu: "clean_up_temporal_gen cl mode f_tp I obs back_index mapping = (back_index', sats_seqs')"
      and ain: "\<alpha> \<in> set (back_index_all_\<alpha> back_index)"
      and mp:  "mapping \<alpha> = Some (inner, pseq)"
      and ci:  "clean_up_inner_mapping mode f_tp I obs (back_index_all_\<beta> \<alpha> back_index) inner = (\<beta>s', inner')"
      and bsne:"\<beta>s' \<noteq> []"
  shows "\<alpha> \<in> fst ` set back_index'"
proof -
  let ?per\<alpha> = "\<lambda>a. case mapping a of None \<Rightarrow> None | Some (inn, ps) \<Rightarrow>
      (let psC = cl ps;
           (bsC, inC) = clean_up_inner_mapping mode f_tp I obs (back_index_all_\<beta> a back_index) inn
       in if bsC = [] \<and> psC = [] then None else Some ((a, bsC), (inC, psC)))"
  let ?m3 = "map the (filter (\<lambda>i. i \<noteq> None) (map ?per\<alpha> (back_index_all_\<alpha> back_index)))"
  have bi: "back_index' = map fst ?m3" using cu by (simp add: clean_up_temporal_gen_def Let_def)
  have per: "?per\<alpha> \<alpha> = Some ((\<alpha>, \<beta>s'), (inner', cl pseq))"
    using mp ci bsne by (simp add: case_prod_beta)
  hence "Some ((\<alpha>, \<beta>s'), (inner', cl pseq)) \<in> set (map ?per\<alpha> (back_index_all_\<alpha> back_index))"
    using ain by force
  hence inm3: "Some ((\<alpha>, \<beta>s'), (inner', cl pseq)) \<in> set (filter (\<lambda>i. i \<noteq> None) (map ?per\<alpha> (back_index_all_\<alpha> back_index)))" by simp
  have "((\<alpha>, \<beta>s'), (inner', cl pseq)) \<in> set ?m3"
    using inm3 by (rule the_Some_mem)
  hence "(\<alpha>, \<beta>s') \<in> set (map fst ?m3)" by force
  thus ?thesis using bi by force
qed

end
