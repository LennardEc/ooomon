theory EndToEndRefined
  imports AdequacyRefined RefinedTruth
begin

section \<open>End-to-end soundness and completeness of the refined monitor against \<open>ooosat\<close>\<close>

text \<open>This theory closes the loop for the refined per-valuation monitor.  The adequacy
  layer (@{thm [source] rstate_adequate}) equates the monitor's announced verdict and settled
  sets with the semantic sets @{term "rverdicts (RSS \<pi>) \<pi>"} / @{term "rsettled_tuples (RSS \<pi>)"}.
  The refined truth bridge (@{thm [source] ooomon_rt_sound}, @{thm [source] ooomon_rt_complete})
  relates @{term ooomon_rt} at any coherent family to MFODL truth @{term ooosat} on a real
  trace.  The one missing connective is that the monitor's achieved family @{term "RSS \<pi>"} is
  coherent; once that is established the two halves compose into a soundness and completeness
  statement of the compiled network against @{term ooosat}.\<close>

subsection \<open>Two purely trace-side timestamp facts\<close>

text \<open>At a known time-point the upper bound cannot exceed the timestamp, and the lower bound at
  a later point is at least any earlier known timestamp.  Both are read off the finite
  minimum/maximum over the known timestamps and need no complete trace.\<close>

lemma rupper_le_r\<tau>:
  assumes t: "r\<tau> \<pi> i = Some u"
  shows "rupper \<pi> i \<le> enat u"
proof -
  have len: "i < rlength \<pi>" using r\<tau>_rlength[of \<pi> i] t by simp
  have "{x. i \<le> x \<and> x < rlength \<pi>} = {i ..< rlength \<pi>}" by auto
  hence fin: "finite (insert \<infinity> (enat ` (Option.these (r\<tau> \<pi> ` {x. x \<ge> i \<and> x < rlength \<pi>}))))"
    by (simp add: Option.these_def)
  have mem: "enat u \<in> insert \<infinity> (enat ` (Option.these (r\<tau> \<pi> ` {x. x \<ge> i \<and> x < rlength \<pi>})))"
    using t len by (force simp: Option.these_def)
  show ?thesis unfolding rupper_def using fin mem by (rule Min_le)
qed

lemma r\<tau>_le_rlower:
  assumes t: "r\<tau> \<pi> h = Some u" and hj: "h \<le> j"
  shows "u \<le> rlower \<pi> j"
proof -
  have fin: "finite (insert 0 (Option.these (r\<tau> \<pi> ` {x. x \<le> j})))"
    by (simp add: Option.these_def)
  have mem: "u \<in> insert 0 (Option.these (r\<tau> \<pi> ` {x. x \<le> j}))"
    using t hj by (force simp: Option.these_def)
  show ?thesis unfolding rlower_def using fin mem by (rule Max_ge)
qed

subsection \<open>The reachability horizon bounds the future window\<close>

text \<open>If a known horizon @{term h} carries a timestamp strictly beyond everything @{term i}
  can reach through the interval, then no reachable point lies past @{term h}.  This is the
  reachability bound of the progress development, here stated for an arbitrary refined trace and
  driven only by the two facts above.\<close>

lemma rreach_RSS_bound:
  assumes jr: "j \<in> rreach \<pi> I i"
      and hi: "i \<le> h"
      and kn: "\<forall>k \<le> h. r\<tau> \<pi> k \<noteq> None"
      and ex: "enat (the (r\<tau> \<pi> i)) + right I < enat (the (r\<tau> \<pi> h))"
  shows "j \<le> h"
proof (rule ccontr)
  assume "\<not> j \<le> h"
  then have hj: "h \<le> j" by simp
  have "r\<tau> \<pi> i \<noteq> None" using kn hi by simp
  then obtain ti where ti: "r\<tau> \<pi> i = Some ti" by blast
  have "r\<tau> \<pi> h \<noteq> None" using kn by simp
  then obtain th where th: "r\<tau> \<pi> h = Some th" by blast
  have rj: "enat (rlower \<pi> j) \<le> rupper \<pi> i + right I"
    using jr unfolding rreach_def by simp
  have p1: "rupper \<pi> i \<le> enat ti" by (rule rupper_le_r\<tau>[OF ti])
  have p2: "th \<le> rlower \<pi> j" by (rule r\<tau>_le_rlower[OF th hj])
  have "enat th \<le> enat (rlower \<pi> j)" using p2 by simp
  also have "\<dots> \<le> rupper \<pi> i + right I" using rj by simp
  also have "\<dots> \<le> enat ti + right I" by (rule add_right_mono[OF p1])
  finally have le: "enat th \<le> enat ti + right I" .
  have "enat ti + right I < enat th" using ex ti th by simp
  with le show False by simp
qed

subsection \<open>The achieved family is coherent\<close>

text \<open>The future windows are now released on the reachability test itself, so the two
  obligations of coherence at the future operators are the definitions read back.\<close>

lemma RSS_Until_coherent_n:
  "RSS \<pi> (Until \<alpha> I \<beta>) \<subseteq>
     {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
              (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> RSS \<pi> \<beta> \<and>
                 (\<forall>k \<in> {i ..< j}. (v, k) \<in> RSS \<pi> \<alpha>))}"
  by auto



text \<open>The negated window conditions admit the kill escape.  With an ATOMIC negated child the
  network now takes it, since the child's verdicts are record decisions and the kill test is
  computable against the verdict log; with a compound child the escape stays untaken and the
  obligations are discharged on the left of the union.\<close>

lemma RSS_NegUntil_coherent_u:
  "RSS \<pi> (NegUntil \<alpha> I \<beta>) \<subseteq>
     {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
              (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> RSS \<pi> \<beta> \<and>
                 (\<forall>k \<in> {i ..< j}. (v, k) \<in> RSS \<pi> \<alpha>))} \<union>
     {(v, i). killed_fut \<pi> v i \<alpha> I}"
  by (cases \<alpha>) (auto simp: killed_fut_def)

lemma RSS_NegSince_coherent_u:
  "RSS \<pi> (NegSince \<alpha> I \<beta>) \<subseteq>
     {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
              (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> RSS \<pi> \<beta> \<and>
                 (\<forall>k \<in> {j <.. i}. (v, k) \<in> RSS \<pi> \<alpha>))} \<union>
     {(v, i). killed_past \<pi> v i \<alpha> I}"
  by (cases \<alpha>) (auto simp: killed_past_def)

theorem coherent_rt_RSS: "coherent_rt \<pi> (RSS \<pi>)"
  unfolding coherent_rt_def
proof (intro conjI allI, goal_cases)
  case (7 \<alpha> \<beta>) show ?case by (cases \<beta>) auto
next
  case (11 \<alpha> I \<beta>) show ?case by (auto simp: nreach_past_def)
next
  case (12 \<alpha> I \<beta>) show ?case using RSS_NegSince_coherent_u by blast
next
  case (13 \<alpha> I \<beta>) show ?case using RSS_Until_coherent_n by blast
next
  case (14 \<alpha> I \<beta>) show ?case using RSS_NegUntil_coherent_u by blast
qed auto

subsection \<open>Where the implemented monitor sits in the licence\<close>

text \<open>The family the operator network threads is coherent, so it is contained in the finest
  family the trace admits.  This is what places the implemented monitor inside the hierarchy
  rather than beside it, and it is immediate from the two results above.\<close>

corollary RSS_le_finest: "RSS \<pi> \<phi> \<subseteq> finest_rt \<pi> \<phi>"
  by (rule coherent_rt_le_finest[OF coherent_rt_RSS])

text \<open>The containment is not an equality, and what remains of the gap is a single family of
  sources, catalogued and witnessed in RefinedExamples: the record channels the licence admits
  at the escape-carrying constructors when the relevant child is COMPOUND.  At an atomic child
  every negation guard now takes its channel.  The anti-join claims the full cylinder over each
  guard verdict, and the negated windows claim the killed pairs their verdict logs certify, so
  all the former atomic-child witnesses have become memberships.  The window-shaped sources are
  closed.  All four window operators release on the reach of the interval, the same question the
  licence asks, so a gap outside a window blocks neither artefact.  The leaf claims a fact's
  verdicts on arrival as well as on settlement, and the @{const ExtendEq} operator emits the
  full cylinder over its new column, so @{const Pred} and @{const ExtendEq} are congruences
  beside @{const Equality}, @{const FilterEq} and @{const Join}.\<close>

text \<open>Both artefacts agree at the one corner where the licence is empty.  A right-unbounded
  eventuality is settled by no coherent family, so in particular by neither the finest one nor
  the one the network computes.\<close>

lemma RSS_Until_unbounded:
  assumes I: "right I = \<infinity>"
  shows "RSS \<pi> (Until \<alpha> I \<beta>) = {}"
proof (intro equalityI subsetI)
  fix p assume "p \<in> RSS \<pi> (Until \<alpha> I \<beta>)"
  then obtain v i where p: "p = (v, i)" and mem: "(v, i) \<in> RSS \<pi> (Until \<alpha> I \<beta>)"
    by (cases p) auto
  have jn: "max (Suc i) (rlength \<pi>) \<in> nreach \<pi> I i"
    by (rule nreach_unbounded[OF I]) simp_all
  have "r\<tau> \<pi> (max (Suc i) (rlength \<pi>)) \<noteq> None" using mem jn by auto
  then have "max (Suc i) (rlength \<pi>) < rlength \<pi>" by (rule r\<tau>_rlength)
  then show "p \<in> {}" by simp
qed simp

text \<open>At a COMPOUND negated child the network still settles nothing at an unbounded negated
  eventuality, and now it has to be shown directly: the licence no longer forces it, because a
  derived claim could decide one, and at compound children the network makes none.\<close>

lemma RSS_NegUntil_unbounded:
  assumes I: "right I = \<infinity>" and na: "\<not> atomic_tra \<alpha>"
  shows "RSS \<pi> (NegUntil \<alpha> I \<beta>) = {}"
proof (intro equalityI subsetI)
  fix p assume "p \<in> RSS \<pi> (NegUntil \<alpha> I \<beta>)"
  then obtain v i where p: "p = (v, i)" and mem: "(v, i) \<in> RSS \<pi> (NegUntil \<alpha> I \<beta>)"
    by (cases p) auto
  have RSSeq: "RSS \<pi> (NegUntil \<alpha> I \<beta>) = {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
     (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> RSS \<pi> \<beta> \<and>
        (\<forall>k \<in> {i ..< j}. (v, k) \<in> RSS \<pi> \<alpha>))}"
    using na by (cases \<alpha>) auto
  have jn: "max (Suc i) (rlength \<pi>) \<in> nreach \<pi> I i"
    by (rule nreach_unbounded[OF I]) simp_all
  have "r\<tau> \<pi> (max (Suc i) (rlength \<pi>)) \<noteq> None" using mem jn unfolding RSSeq by auto
  then have "max (Suc i) (rlength \<pi>) < rlength \<pi>" by (rule r\<tau>_rlength)
  then show "p \<in> {}" by simp
qed simp

text \<open>At an ATOMIC negated child the unbounded negated eventuality is no longer empty for the
  network: the kill escape is record-computable, so what the licence admits there the network
  now claims, and nothing else.\<close>

lemma RSS_NegUntil_unbounded_atom:
  assumes I: "right I = \<infinity>"
  shows "RSS \<pi> (NegUntil (Pred r ts) I \<beta>) \<subseteq> {(v, i). killed_fut \<pi> v i (Pred r ts) I}"
proof
  fix p assume "p \<in> RSS \<pi> (NegUntil (Pred r ts) I \<beta>)"
  then obtain v i where p: "p = (v, i)" and mem: "(v, i) \<in> RSS \<pi> (NegUntil (Pred r ts) I \<beta>)"
    by (cases p) auto
  have jn: "max (Suc i) (rlength \<pi>) \<in> nreach \<pi> I i"
    by (rule nreach_unbounded[OF I]) simp_all
  from mem consider
    (win) "r\<tau> \<pi> (max (Suc i) (rlength \<pi>)) \<noteq> None"
    | (kill) "killed_fut \<pi> v i (Pred r ts) I"
    using jn by (auto simp: killed_fut_def)
  then show "p \<in> {(v, i). killed_fut \<pi> v i (Pred r ts) I}"
  proof cases
    case win
    then have "max (Suc i) (rlength \<pi>) < rlength \<pi>" by (rule r\<tau>_rlength)
    then show ?thesis by simp
  next
    case kill
    then show ?thesis unfolding p by simp
  qed
qed

subsection \<open>The empty trace settles and verdicts nothing\<close>

lemma rlength_rempty [simp]: "rlength rempty = 0" by transfer auto
lemma r\<tau>_rempty [simp]: "r\<tau> rempty i = None" by transfer auto
lemma r\<Gamma>_rempty [simp]: "r\<Gamma> rempty i = {}" by transfer auto
lemma rsettled_rempty [simp]: "rsettled rempty = {}" by transfer auto
lemma pred_present_rempty [simp]: "pred_present p ts rempty = {}"
  by (auto simp: pred_present_def)

lemma rlower_rempty [simp]: "rlower rempty k = 0"
proof -
  have "Option.these (r\<tau> rempty ` {x. x \<le> k}) = {}" by (auto simp: Option.these_def)
  thus ?thesis unfolding rlower_def by simp
qed

lemma rupper_rempty [simp]: "rupper rempty k = \<infinity>"
  unfolding rupper_def by (simp add: Option.these_def)

lemma RSS_rempty [simp]: "RSS rempty \<alpha> = {}"
  by (induct \<alpha>) (auto split: tra.splits)

lemma ooomon_rt_rempty: "\<not> ooomon_rt (RSS rempty) rempty v i \<alpha>"
  by (induct \<alpha> arbitrary: v i) (auto split: nat.splits)

lemma rverdicts_rempty [simp]: "rverdicts (RSS rempty) rempty \<alpha> = {}"
  unfolding rverdicts_def using ooomon_rt_rempty by auto

lemma rsettled_tuples_rempty [simp]: "rsettled_tuples (RSS rempty) \<alpha> = {}"
  unfolding rsettled_tuples_def by simp

subsection \<open>The compiled network, run from the empty trace, computes exactly the verdict set\<close>

text \<open>Combining the run correctness of the operator network with semantic adequacy: after
  consuming a token list that drives the empty trace to @{term \<pi>}, the multiset of value
  outputs produced across the whole run is exactly the semantic verdict set
  @{term "rverdicts (RSS \<pi>) \<pi> \<phi>"} of the formula at @{term \<pi>}, and the surviving network is a
  well-formed state announcing the verdict and settled sets at @{term \<pi>}.\<close>

theorem monitor_correct_r:
  assumes wf:  "wf_rstate rempty M \<phi> SS VV"
      and leg: "extend_rts xs rempty = Some \<pi>"
      and run: "steps M xs = (out, M')"
  shows "{(v, i). routput.Val i v \<in> set out} = rverdicts (RSS \<pi>) \<pi> \<phi> \<and>
         wf_rstate \<pi> M' \<phi> (rsettled_tuples (RSS \<pi>) \<phi>) (rverdicts (RSS \<pi>) \<pi> \<phi>)"
proof -
  obtain SS' VV' where
    wf': "wf_rstate \<pi> M' \<phi> SS' VV'" and
    vd: "{(v, i). routput.Val i v \<in> set out} = VV' - VV"
    using steps_correct_r[OF wf leg run] by blast
  have V0: "VV = {}"
    using conjunct1[OF rstate_adequate[OF wf]] by simp
  have adq': "VV' = rverdicts (RSS \<pi>) \<pi> \<phi> \<and> SS' = rsettled_tuples (RSS \<pi>) \<phi>"
    by (rule rstate_adequate[OF wf'])
  have "{(v, i). routput.Val i v \<in> set out} = rverdicts (RSS \<pi>) \<pi> \<phi>"
    using vd V0 adq' by simp
  moreover have "wf_rstate \<pi> M' \<phi> (rsettled_tuples (RSS \<pi>) \<phi>) (rverdicts (RSS \<pi>) \<pi> \<phi>)"
    using wf' adq' by simp
  ultimately show ?thesis by blast
qed

subsection \<open>Soundness and completeness against \<open>ooosat\<close>\<close>

text \<open>The end-to-end statements.  Soundness holds unconditionally: every value the network emits
  is true of every complete trace @{term \<sigma>} the input embeds into.  Completeness holds under the
  per-key progress condition @{term "(m, i) \<in> RSS \<pi> \<phi>"}, the refinement of the prefix
  watermark \<open>i < wm \<pi> \<phi>\<close>: once THIS valuation at THIS time-point is settled, a true
  verdict is reported.  The scatter relation @{term "\<forall>p < length (fv_tra \<phi>). v ! (fv_tra \<phi> ! p) = t ! p"}
  relates an output tuple (values listed in @{term "fv_tra \<phi>"} order) to a de Bruijn environment.\<close>

theorem monitor_sound_wrt_trace_r:
  assumes wf:  "wf_rstate rempty M \<phi> SS VV"
      and leg: "extend_rts xs rempty = Some \<pi>"
      and run: "steps M xs = (out, M')"
      and emb: "rembed \<pi> \<sigma>"
      and o:   "routput.Val i t \<in> set out"
      and v:   "\<forall>p < length (fv_tra \<phi>). v ! (fv_tra \<phi> ! p) = t ! p"
  shows "ooosat \<sigma> v i \<phi>"
proof -
  have "(t, i) \<in> rverdicts (RSS \<pi>) \<pi> \<phi>"
    using monitor_correct_r[OF wf leg run] o by blast
  then obtain m where tm: "t = map (the o m) (fv_tra \<phi>)"
    and mon: "ooomon_rt (RSS \<pi>) \<pi> m i \<phi>" and dm: "FV_tra \<phi> \<subseteq> dom m"
    unfolding rverdicts_def by blast
  have ag: "env_agree (FV_tra \<phi>) m v"
    unfolding env_agree_def
  proof
    fix x assume "x \<in> FV_tra \<phi>"
    then obtain p where p: "p < length (fv_tra \<phi>)" and px: "fv_tra \<phi> ! p = x"
      by (metis in_set_conv_nth)
    have "v ! x = t ! p" using v p px by auto
    also have "\<dots> = the (m x)" using tm p px by simp
    finally show "v ! x = the (m x)" .
  qed
  show ?thesis using ooomon_rt_sound[OF mon emb coherent_rt_RSS ag] .
qed

theorem monitor_complete_wrt_trace_r:
  assumes wf:  "wf_rstate rempty M \<phi> SS VV"
      and leg: "extend_rts xs rempty = Some \<pi>"
      and run: "steps M xs = (out, M')"
      and emb: "rembed \<pi> \<sigma>"
      and cov: "(\<lambda>x. Some (v ! x), i) \<in> RSS \<pi> \<phi>"
      and sat: "ooosat \<sigma> v i \<phi>"
  shows "routput.Val i (map (\<lambda>x. v ! x) (fv_tra \<phi>)) \<in> set out"
proof -
  let ?m = "\<lambda>x. Some (v ! x)"
  have ag: "env_agree (FV_tra \<phi>) ?m v" by (simp add: env_agree_def)
  have dm: "FV_tra \<phi> \<subseteq> dom ?m" by auto
  have mon: "ooomon_rt (RSS \<pi>) \<pi> ?m i \<phi>"
    using ooomon_rt_complete[OF sat cov emb coherent_rt_RSS ag] .
  have "(map (the o ?m) (fv_tra \<phi>), i) \<in> rverdicts (RSS \<pi>) \<pi> \<phi>"
    unfolding rverdicts_def using mon dm by blast
  hence "(map (\<lambda>x. v ! x) (fv_tra \<phi>), i) \<in> rverdicts (RSS \<pi>) \<pi> \<phi>" by (simp add: comp_def)
  thus ?thesis using monitor_correct_r[OF wf leg run] by blast
qed

section \<open>The compiled network as a concrete function of the formula\<close>

text \<open>A recursive compiler @{term build_r} from a formula to its initial operator network, the
  refined analogue of the frozen build.  Each leaf becomes its atomic operator; each
  compound composes the children under @{const comp_op_r} with the corresponding node operator,
  initialised with empty state (empty buffers/verdict lists, the trivial observation sequence
  @{term "[InfInterval 0 0]"}, empty settled/verdict sets).\<close>

fun build_r :: "tra \<Rightarrow> event_data rpoperator" where
  "build_r (Pred p ts) = pred_op_r p ts {}"
| "build_r (Equality t1 t2) = equality_op_r t1 t2 0"
| "build_r (Exists \<alpha>) = comp_op_r (\<lambda>k::1. build_r \<alpha>) (exists_op_r (fv_tra \<alpha>) {} Map.empty)"
| "build_r (FilterEq \<alpha> neg t1 t2) =
     comp_op_r (\<lambda>k::1. build_r \<alpha>) (filtereq_op_r (fv_tra \<alpha>) neg t1 t2)"
| "build_r (ExtendEq \<alpha> x t) =
     comp_op_r (\<lambda>k::1. build_r \<alpha>) (extendeq_op_r (fv_tra \<alpha>) (fv_tra (ExtendEq \<alpha> x t)) x t)"
| "build_r (Union \<alpha> \<beta>) =
     comp_op_r (\<lambda>k. if k = 1 then build_r \<alpha> else build_r \<beta>)
       (union_op_r (\<lambda>_. {}) (\<lambda>k. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>) Map.empty)"
| "build_r (Join \<alpha> \<beta>) =
     comp_op_r (\<lambda>k. if k = 1 then build_r \<alpha> else build_r \<beta>)
       (join_op_r (\<lambda>_. {}) (\<lambda>k. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>) (\<lambda>_. Map.empty))"
| "build_r (AntiJoin \<alpha> \<beta>) =
     comp_op_r (\<lambda>k. if k = 1 then build_r \<alpha> else build_r \<beta>)
       (if atomic_tra \<beta>
        then antijoin_atom_op_r (length (fv_tra \<alpha>)) (\<lambda>_. {}) (perm_tuple (fv_tra \<alpha>) (fv_tra \<beta>)) {} (\<lambda>_. Map.empty)
        else antijoin_op_r (\<lambda>_. {}) (perm_tuple (fv_tra \<alpha>) (fv_tra \<beta>)) (\<lambda>_. Map.empty))"
| "build_r (Prev I \<beta>) =
     comp_op_r (\<lambda>k::1. build_r \<beta>) (prev_op_r I (card (FV_tra \<beta>)) [InfInterval 0 0] {} [])"
| "build_r (Next I \<beta>) =
     comp_op_r (\<lambda>k::1. build_r \<beta>) (next_op_r I (card (FV_tra \<beta>)) [InfInterval 0 0] {} [])"
| "build_r (Since \<alpha> I \<beta>) =
     comp_op_r (\<lambda>k. if k = 1 then build_r \<alpha> else build_r \<beta>)
       (relayout_op (perm_tuple (fv_tra \<beta>) (fv_tra (Since \<alpha> I \<beta>)))
         (since_op_r (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (card (FV_tra \<beta>))
            [InfInterval 0 0] {} {} [] []))"
| "build_r (Until \<alpha> I \<beta>) =
     comp_op_r (\<lambda>k. if k = 1 then build_r \<alpha> else build_r \<beta>)
       (relayout_op (perm_tuple (fv_tra \<beta>) (fv_tra (Until \<alpha> I \<beta>)))
         (until_op_r (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (card (FV_tra \<beta>))
            [InfInterval 0 0] {} {} [] []))"
| "build_r (NegSince \<alpha> I \<beta>) =
     comp_op_r (\<lambda>k. if k = 1 then build_r \<alpha> else build_r \<beta>)
       (relayout_op (perm_tuple (fv_tra \<beta>) (fv_tra (NegSince \<alpha> I \<beta>)))
         (if atomic_tra \<alpha>
          then negsince_atom_op_r (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (card (FV_tra \<beta>))
                 [InfInterval 0 0] {} {} [] []
          else negsince_op_r (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (card (FV_tra \<beta>))
                 [InfInterval 0 0] {} {} [] []))"
| "build_r (NegUntil \<alpha> I \<beta>) =
     comp_op_r (\<lambda>k. if k = 1 then build_r \<alpha> else build_r \<beta>)
       (relayout_op (perm_tuple (fv_tra \<beta>) (fv_tra (NegUntil \<alpha> I \<beta>)))
         (if atomic_tra \<alpha>
          then neguntil_atom_op_r (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (card (FV_tra \<beta>))
                 [InfInterval 0 0] {} {} [] []
          else neguntil_op_r (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (card (FV_tra \<beta>))
                 [InfInterval 0 0] {} {} [] []))"

text \<open>At the empty trace every well-formed child announces empty settled and verdict sets, which
  is exactly the empty state the node operators are initialised with.\<close>

lemma build_r_child_empty:
  assumes "wf_rstate rempty M \<chi> SS\<chi> VV\<chi>"
  shows "wf_rstate rempty M \<chi> {} {}"
  using assms rstate_adequate[OF assms] by simp

lemma wf_obs_seq_InfInterval [simp]: "wf_obs_seq [InfInterval 0 0]"
  unfolding wf_obs_seq_def by auto

lemma approximate_ts_InfInterval [simp]: "approximate_ts k [InfInterval 0 0] = (0, \<infinity>)"
  by (simp add: approximate_ts_def)

lemma robs_reflects_rempty_init: "robs_reflects rempty [InfInterval 0 0]"
  unfolding robs_reflects_def by auto

lemma EXISTS_empty [simp]: "ExistsRefined.EXISTS attrs {} = {}"
  by (simp add: ExistsRefined.EXISTS_def)

text \<open>Bind the @{const wf_rstate} constructor rules to short names @{text wf_Pred} etc. for the
  build proof below.\<close>

lemmas wf_Pred = wf_rstate.wf_Pred
  and wf_ExtendEq = wf_rstate.wf_ExtendEq
  and wf_FilterEq = wf_rstate.wf_FilterEq
  and wf_Equality = wf_rstate.wf_Equality
  and wf_Union = wf_rstate.wf_Union
  and wf_Join = wf_rstate.wf_Join
  and wf_AntiJoin = wf_rstate.wf_AntiJoin
  and wf_AntiJoinAtom = wf_rstate.wf_AntiJoinAtom
  and wf_Exists = wf_rstate.wf_Exists
  and wf_Next = wf_rstate.wf_Next
  and wf_Prev = wf_rstate.wf_Prev
  and wf_Since = wf_rstate.wf_Since
  and wf_Until = wf_rstate.wf_Until
  and wf_NegSince = wf_rstate.wf_NegSince
  and wf_NegSinceAtom = wf_rstate.wf_NegSinceAtom
  and wf_NegUntil = wf_rstate.wf_NegUntil
  and wf_NegUntilAtom = wf_rstate.wf_NegUntilAtom

text \<open>The compiled network is a well-formed refined state at the empty trace, for every
  well-formed formula.  The refined analogue of the prefix development's state-build lemma.  Each
  case applies the corresponding @{const wf_rstate} constructor; the children's announced sets are
  reduced to @{term "{}"} by @{thm build_r_child_empty}, and each operator's well-formedness
  predicate collapses at the empty state to @{thm wf_obs_seq_InfInterval}, empty-set facts, and
  the formula-structural side conditions carried by @{const wf_tra}.\<close>

lemma wf_rstate_build_r:
  "wf_tra \<phi> \<Longrightarrow> \<exists>SS VV. wf_rstate rempty (build_r \<phi>) \<phi> SS VV"
proof (induct \<phi> rule: wf_tra.induct)
  case (1 p ts)
  then have tv: "\<forall>t \<in> set ts. Formula.is_Const t \<or> Formula.is_Var t" by simp
  have mEq: "build_r (Pred p ts) = pred_op_r p ts (pred_present p ts rempty)" by simp
  show ?case using wf_Pred[OF mEq tv] by blast
next
  case (2 \<alpha> x t)
  then have IH\<alpha>: "\<exists>SS VV. wf_rstate rempty (build_r \<alpha>) \<alpha> SS VV"
    and fvt: "Formula.fv_trm t \<subseteq> FV_tra \<alpha>" by auto
  from IH\<alpha> obtain SS\<alpha> VV\<alpha> where wf\<alpha>: "wf_rstate rempty (build_r \<alpha>) \<alpha> SS\<alpha> VV\<alpha>" by blast
  have mEq: "build_r (ExtendEq \<alpha> x t) =
      comp_op_r (\<lambda>k::1. build_r \<alpha>) (extendeq_op_r (fv_tra \<alpha>) (fv_tra (ExtendEq \<alpha> x t)) x t)" by simp
  show ?case
    using wf_ExtendEq[OF mEq build_r_child_empty[OF wf\<alpha>] refl refl fvt] by blast
next
  case (3 \<alpha> neg t1 t2)
  then have IH\<alpha>: "\<exists>SS VV. wf_rstate rempty (build_r \<alpha>) \<alpha> SS VV"
    and fvt1: "Formula.fv_trm t1 \<subseteq> FV_tra \<alpha>" and fvt2: "Formula.fv_trm t2 \<subseteq> FV_tra \<alpha>" by auto
  from IH\<alpha> obtain SS\<alpha> VV\<alpha> where wf\<alpha>: "wf_rstate rempty (build_r \<alpha>) \<alpha> SS\<alpha> VV\<alpha>" by blast
  have mEq: "build_r (FilterEq \<alpha> neg t1 t2) =
      comp_op_r (\<lambda>k::1. build_r \<alpha>) (filtereq_op_r (fv_tra \<alpha>) neg t1 t2)" by simp
  show ?case
    using wf_FilterEq[OF mEq build_r_child_empty[OF wf\<alpha>] refl fvt1 fvt2] by blast
next
  case (4 t1 t2)
  then have wfe: "wf_tra (Equality t1 t2)" by simp
  have mEq: "build_r (Equality t1 t2) = equality_op_r t1 t2 0" by simp
  have inv0: "\<forall>j. known rempty j = (j < 0)" by simp
  show ?case using wf_Equality[OF mEq wfe inv0] by blast
next
  case (5 \<alpha> \<beta>)
  then have IH\<alpha>: "\<exists>SS VV. wf_rstate rempty (build_r \<alpha>) \<alpha> SS VV"
    and IH\<beta>: "\<exists>SS VV. wf_rstate rempty (build_r \<beta>) \<beta> SS VV"
    and fveq: "FV_tra \<alpha> = FV_tra \<beta>" by auto
  from IH\<alpha> obtain SS\<alpha> VV\<alpha> where wf\<alpha>: "wf_rstate rempty (build_r \<alpha>) \<alpha> SS\<alpha> VV\<alpha>" by blast
  from IH\<beta> obtain SS\<beta> VV\<beta> where wf\<beta>: "wf_rstate rempty (build_r \<beta>) \<beta> SS\<beta> VV\<beta>" by blast
  have leneq: "length (fv_tra \<alpha>) = length (fv_tra \<beta>)"
    using fveq by (metis distinct_card distinct_fv_tra)
  have mEq: "build_r (Union \<alpha> \<beta>) = comp_op_r (\<lambda>k. if k = 1 then build_r \<alpha> else build_r \<beta>)
      (union_op_r (\<lambda>_. {}) (\<lambda>k. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>) Map.empty)" by simp
  have side: "wf_unioni_r {} {} (UnionRefined.UNION (\<lambda>k. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>) {} {}) \<alpha> \<beta>
      (\<lambda>_. {}) (\<lambda>k. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>) Map.empty"
    using fveq leneq by (auto simp: wf_unioni_r_def)
  show ?case
    using wf_Union[OF mEq build_r_child_empty[OF wf\<alpha>] build_r_child_empty[OF wf\<beta>] side] by auto
next
  case (6 \<alpha> \<beta>)
  then have IH\<alpha>: "\<exists>SS VV. wf_rstate rempty (build_r \<alpha>) \<alpha> SS VV"
    and IH\<beta>: "\<exists>SS VV. wf_rstate rempty (build_r \<beta>) \<beta> SS VV" by auto
  from IH\<alpha> obtain SS\<alpha> VV\<alpha> where wf\<alpha>: "wf_rstate rempty (build_r \<alpha>) \<alpha> SS\<alpha> VV\<alpha>" by blast
  from IH\<beta> obtain SS\<beta> VV\<beta> where wf\<beta>: "wf_rstate rempty (build_r \<beta>) \<beta> SS\<beta> VV\<beta>" by blast
  have mEq: "build_r (Join \<alpha> \<beta>) = comp_op_r (\<lambda>k. if k = 1 then build_r \<alpha> else build_r \<beta>)
      (join_op_r (\<lambda>_. {}) (\<lambda>k. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>) (\<lambda>_. Map.empty))" by simp
  have side: "wf_joini_r {} {} {} {} \<alpha> \<beta>
      (\<lambda>_. {}) (\<lambda>k. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>) (\<lambda>_. Map.empty)"
    by (auto simp: wf_joini_r_def)
  show ?case
    using wf_Join[OF mEq build_r_child_empty[OF wf\<alpha>] build_r_child_empty[OF wf\<beta>] side] by blast
next
  case (7 \<alpha> \<beta>)
  then have IH\<alpha>: "\<exists>SS VV. wf_rstate rempty (build_r \<alpha>) \<alpha> SS VV"
    and IH\<beta>: "\<exists>SS VV. wf_rstate rempty (build_r \<beta>) \<beta> SS VV"
    and sub: "FV_tra \<beta> \<subseteq> FV_tra \<alpha>" by auto
  from IH\<alpha> obtain SS\<alpha> VV\<alpha> where wf\<alpha>: "wf_rstate rempty (build_r \<alpha>) \<alpha> SS\<alpha> VV\<alpha>" by blast
  from IH\<beta> obtain SS\<beta> VV\<beta> where wf\<beta>: "wf_rstate rempty (build_r \<beta>) \<beta> SS\<beta> VV\<beta>" by blast
  show ?case
  proof (cases "atomic_tra \<beta>")
    case True
    then obtain r ts where \<beta>eq: "\<beta> = Pred r ts" by (cases \<beta>) auto
    have mEq: "build_r (AntiJoin \<alpha> (Pred r ts)) = comp_op_r (\<lambda>k. if k = 1 then build_r \<alpha> else build_r (Pred r ts))
        (antijoin_atom_op_r (length (fv_tra \<alpha>)) (\<lambda>_. {}) (perm_tuple (fv_tra \<alpha>) (fv_tra (Pred r ts))) {} (\<lambda>_. Map.empty))"
      by simp
    have side: "wf_antijoin_atomi_r {} {} {} {} \<alpha> (Pred r ts) (length (fv_tra \<alpha>))
        (\<lambda>_. {}) (perm_tuple (fv_tra \<alpha>) (fv_tra (Pred r ts)))
        (\<lambda>k. if k = 1 then fv_tra \<alpha> else fv_tra (Pred r ts)) {} (\<lambda>_. Map.empty)"
      using sub \<beta>eq by (auto simp: wf_antijoin_atomi_r_def)
    show ?thesis
      using wf_AntiJoinAtom[OF mEq build_r_child_empty[OF wf\<alpha>]
          build_r_child_empty[OF wf\<beta>[unfolded \<beta>eq]] side] \<beta>eq by blast
  next
    case False
    have mEq: "build_r (AntiJoin \<alpha> \<beta>) = comp_op_r (\<lambda>k. if k = 1 then build_r \<alpha> else build_r \<beta>)
        (antijoin_op_r (\<lambda>_. {}) (perm_tuple (fv_tra \<alpha>) (fv_tra \<beta>)) (\<lambda>_. Map.empty))"
      using False by simp
    have side: "wf_antijoini_r {} {} {} {} \<alpha> \<beta>
        (\<lambda>_. {}) (perm_tuple (fv_tra \<alpha>) (fv_tra \<beta>)) (\<lambda>k. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>)
        (\<lambda>_. Map.empty)"
      using sub by (auto simp: wf_antijoini_r_def)
    show ?thesis
      using wf_AntiJoin[OF mEq build_r_child_empty[OF wf\<alpha>] build_r_child_empty[OF wf\<beta>] side False] by blast
  qed
next
  case (8 \<alpha>)
  then have IH\<alpha>: "\<exists>SS VV. wf_rstate rempty (build_r \<alpha>) \<alpha> SS VV" by auto
  from IH\<alpha> obtain SS\<alpha> VV\<alpha> where wf\<alpha>: "wf_rstate rempty (build_r \<alpha>) \<alpha> SS\<alpha> VV\<alpha>" by blast
  have mEq: "build_r (Exists \<alpha>) = comp_op_r (\<lambda>k::1. build_r \<alpha>) (exists_op_r (fv_tra \<alpha>) {} Map.empty)"
    by simp
  have side: "wf_existsi_r \<alpha> {} (fv_tra \<alpha>) Map.empty"
    by (auto simp: wf_existsi_r_def)
  show ?case
    using wf_Exists[OF mEq build_r_child_empty[OF wf\<alpha>] side] by blast
next
  case (9 I \<beta>)
  then have IH\<beta>: "\<exists>SS VV. wf_rstate rempty (build_r \<beta>) \<beta> SS VV" by auto
  from IH\<beta> obtain SS\<beta> VV\<beta> where wf\<beta>: "wf_rstate rempty (build_r \<beta>) \<beta> SS\<beta> VV\<beta>" by blast
  have mEq: "build_r (Next I \<beta>) =
      comp_op_r (\<lambda>k::1. build_r \<beta>) (next_op_r I (card (FV_tra \<beta>)) [InfInterval 0 0] {} [])" by simp
  have side: "wf_nexti_r I [InfInterval 0 0] {} {} (card (FV_tra \<beta>)) []"
    by (auto simp: wf_nexti_r_def)
  show ?case
    using wf_Next[OF mEq build_r_child_empty[OF wf\<beta>] side robs_reflects_rempty_init refl] by blast
next
  case (10 I \<beta>)
  then have IH\<beta>: "\<exists>SS VV. wf_rstate rempty (build_r \<beta>) \<beta> SS VV" by auto
  from IH\<beta> obtain SS\<beta> VV\<beta> where wf\<beta>: "wf_rstate rempty (build_r \<beta>) \<beta> SS\<beta> VV\<beta>" by blast
  have mEq: "build_r (Prev I \<beta>) =
      comp_op_r (\<lambda>k::1. build_r \<beta>) (prev_op_r I (card (FV_tra \<beta>)) [InfInterval 0 0] {} [])" by simp
  have side: "wf_previ_r I [InfInterval 0 0] {} {} (card (FV_tra \<beta>)) []"
    by (auto simp: wf_previ_r_def)
  show ?case
    using wf_Prev[OF mEq build_r_child_empty[OF wf\<beta>] side robs_reflects_rempty_init refl] by blast
next
  case (11 \<alpha> I \<beta>)
  then have IH\<alpha>: "\<exists>SS VV. wf_rstate rempty (build_r \<alpha>) \<alpha> SS VV"
    and IH\<beta>: "\<exists>SS VV. wf_rstate rempty (build_r \<beta>) \<beta> SS VV"
    and sub: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>" by auto
  from IH\<alpha> obtain SS\<alpha> VV\<alpha> where wf\<alpha>: "wf_rstate rempty (build_r \<alpha>) \<alpha> SS\<alpha> VV\<alpha>" by blast
  from IH\<beta> obtain SS\<beta> VV\<beta> where wf\<beta>: "wf_rstate rempty (build_r \<beta>) \<beta> SS\<beta> VV\<beta>" by blast
  have mEq: "build_r (Since \<alpha> I \<beta>) = comp_op_r (\<lambda>k. if k = 1 then build_r \<alpha> else build_r \<beta>)
      (relayout_op (perm_tuple (fv_tra \<beta>) (fv_tra (Since \<alpha> I \<beta>)))
        (since_op_r (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (card (FV_tra \<beta>))
           [InfInterval 0 0] {} {} [] []))" by simp
  have side: "wf_sincei_r I [InfInterval 0 0] {} {} (card (FV_tra \<beta>)) [] []"
    by (auto simp: wf_sincei_r_def)
  show ?case
    using wf_Since[OF mEq build_r_child_empty[OF wf\<alpha>] build_r_child_empty[OF wf\<beta>] side
        robs_reflects_rempty_init refl refl refl sub] by blast
next
  case (12 \<alpha> I \<beta>)
  then have IH\<alpha>: "\<exists>SS VV. wf_rstate rempty (build_r \<alpha>) \<alpha> SS VV"
    and IH\<beta>: "\<exists>SS VV. wf_rstate rempty (build_r \<beta>) \<beta> SS VV"
    and sub: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>" by auto
  from IH\<alpha> obtain SS\<alpha> VV\<alpha> where wf\<alpha>: "wf_rstate rempty (build_r \<alpha>) \<alpha> SS\<alpha> VV\<alpha>" by blast
  from IH\<beta> obtain SS\<beta> VV\<beta> where wf\<beta>: "wf_rstate rempty (build_r \<beta>) \<beta> SS\<beta> VV\<beta>" by blast
  have mEq: "build_r (Until \<alpha> I \<beta>) = comp_op_r (\<lambda>k. if k = 1 then build_r \<alpha> else build_r \<beta>)
      (relayout_op (perm_tuple (fv_tra \<beta>) (fv_tra (Until \<alpha> I \<beta>)))
        (until_op_r (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (card (FV_tra \<beta>))
           [InfInterval 0 0] {} {} [] []))" by simp
  have side: "wf_untili_r I [InfInterval 0 0] {} {} (card (FV_tra \<beta>)) [] []"
    by (auto simp: wf_untili_r_def)
  show ?case
    using wf_Until[OF mEq build_r_child_empty[OF wf\<alpha>] build_r_child_empty[OF wf\<beta>] side
        robs_reflects_rempty_init refl refl refl sub] by blast
next
  case (13 \<alpha> I \<beta>)
  then have IH\<alpha>: "\<exists>SS VV. wf_rstate rempty (build_r \<alpha>) \<alpha> SS VV"
    and IH\<beta>: "\<exists>SS VV. wf_rstate rempty (build_r \<beta>) \<beta> SS VV"
    and sub: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>" by auto
  from IH\<alpha> obtain SS\<alpha> VV\<alpha> where wf\<alpha>: "wf_rstate rempty (build_r \<alpha>) \<alpha> SS\<alpha> VV\<alpha>" by blast
  from IH\<beta> obtain SS\<beta> VV\<beta> where wf\<beta>: "wf_rstate rempty (build_r \<beta>) \<beta> SS\<beta> VV\<beta>" by blast
  show ?case
  proof (cases "atomic_tra \<alpha>")
    case True
    then obtain r ts where \<alpha>eq: "\<alpha> = Pred r ts" by (cases \<alpha>) auto
    have mEq: "build_r (NegSince (Pred r ts) I \<beta>) = comp_op_r (\<lambda>k. if k = 1 then build_r (Pred r ts) else build_r \<beta>)
        (relayout_op (perm_tuple (fv_tra \<beta>) (fv_tra (NegSince (Pred r ts) I \<beta>)))
          (negsince_atom_op_r (perm_tuple (fv_tra \<beta>) (fv_tra (Pred r ts))) I (card (FV_tra \<beta>))
             [InfInterval 0 0] {} {} [] []))" by simp
    have side: "wf_negi_r I [InfInterval 0 0] {} {} (card (FV_tra \<beta>)) [] []"
      by (auto simp: wf_negi_r_def)
    show ?thesis
      using wf_NegSinceAtom[OF mEq build_r_child_empty[OF wf\<alpha>[unfolded \<alpha>eq]]
          build_r_child_empty[OF wf\<beta>] side robs_reflects_rempty_init refl refl refl
          sub[unfolded \<alpha>eq]] \<alpha>eq by blast
  next
    case False
    have mEq: "build_r (NegSince \<alpha> I \<beta>) = comp_op_r (\<lambda>k. if k = 1 then build_r \<alpha> else build_r \<beta>)
        (relayout_op (perm_tuple (fv_tra \<beta>) (fv_tra (NegSince \<alpha> I \<beta>)))
          (negsince_op_r (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (card (FV_tra \<beta>))
             [InfInterval 0 0] {} {} [] []))" using False by simp
    have side: "wf_negi_r I [InfInterval 0 0] {} {} (card (FV_tra \<beta>)) [] []"
      by (auto simp: wf_negi_r_def)
    show ?thesis
      using wf_NegSince[OF mEq build_r_child_empty[OF wf\<alpha>] build_r_child_empty[OF wf\<beta>] side
          robs_reflects_rempty_init refl refl refl sub False] by blast
  qed
next
  case (14 \<alpha> I \<beta>)
  then have IH\<alpha>: "\<exists>SS VV. wf_rstate rempty (build_r \<alpha>) \<alpha> SS VV"
    and IH\<beta>: "\<exists>SS VV. wf_rstate rempty (build_r \<beta>) \<beta> SS VV"
    and sub: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>" by auto
  from IH\<alpha> obtain SS\<alpha> VV\<alpha> where wf\<alpha>: "wf_rstate rempty (build_r \<alpha>) \<alpha> SS\<alpha> VV\<alpha>" by blast
  from IH\<beta> obtain SS\<beta> VV\<beta> where wf\<beta>: "wf_rstate rempty (build_r \<beta>) \<beta> SS\<beta> VV\<beta>" by blast
  show ?case
  proof (cases "atomic_tra \<alpha>")
    case True
    then obtain r ts where \<alpha>eq: "\<alpha> = Pred r ts" by (cases \<alpha>) auto
    have mEq: "build_r (NegUntil (Pred r ts) I \<beta>) = comp_op_r (\<lambda>k. if k = 1 then build_r (Pred r ts) else build_r \<beta>)
        (relayout_op (perm_tuple (fv_tra \<beta>) (fv_tra (NegUntil (Pred r ts) I \<beta>)))
          (neguntil_atom_op_r (perm_tuple (fv_tra \<beta>) (fv_tra (Pred r ts))) I (card (FV_tra \<beta>))
             [InfInterval 0 0] {} {} [] []))" by simp
    have side: "wf_negi_r I [InfInterval 0 0] {} {} (card (FV_tra \<beta>)) [] []"
      by (auto simp: wf_negi_r_def)
    show ?thesis
      using wf_NegUntilAtom[OF mEq build_r_child_empty[OF wf\<alpha>[unfolded \<alpha>eq]]
          build_r_child_empty[OF wf\<beta>] side robs_reflects_rempty_init refl refl refl
          sub[unfolded \<alpha>eq]] \<alpha>eq by blast
  next
    case False
    have mEq: "build_r (NegUntil \<alpha> I \<beta>) = comp_op_r (\<lambda>k. if k = 1 then build_r \<alpha> else build_r \<beta>)
        (relayout_op (perm_tuple (fv_tra \<beta>) (fv_tra (NegUntil \<alpha> I \<beta>)))
          (neguntil_op_r (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (card (FV_tra \<beta>))
             [InfInterval 0 0] {} {} [] []))" using False by simp
    have side: "wf_negi_r I [InfInterval 0 0] {} {} (card (FV_tra \<beta>)) [] []"
      by (auto simp: wf_negi_r_def)
    show ?thesis
      using wf_NegUntil[OF mEq build_r_child_empty[OF wf\<alpha>] build_r_child_empty[OF wf\<beta>] side
          robs_reflects_rempty_init refl refl refl sub False] by blast
  qed
qed

subsection \<open>End-to-end correctness of the compiled network\<close>

text \<open>The closed statements, with no hypothesis about the monitor beyond the formula being
  well-formed.  Running @{term "build_r \<phi>"} on a token list that drives the empty trace to
  @{term \<pi>} emits exactly the semantic verdict set at @{term \<pi>}; every emitted value is true of
  every complete trace the input embeds into (soundness); and every true verdict whose per-key
  progress condition holds is emitted (completeness).\<close>

corollary monitor_correct_build_r:
  assumes wf:  "wf_tra \<phi>"
      and leg: "extend_rts xs rempty = Some \<pi>"
      and run: "steps (build_r \<phi>) xs = (out, M')"
  shows "{(v, i). routput.Val i v \<in> set out} = rverdicts (RSS \<pi>) \<pi> \<phi>"
proof -
  obtain SS VV where wfst: "wf_rstate rempty (build_r \<phi>) \<phi> SS VV"
    using wf_rstate_build_r[OF wf] by blast
  show ?thesis using monitor_correct_r[OF wfst leg run] by simp
qed

corollary monitor_sound_wrt_trace_build_r:
  assumes wf:  "wf_tra \<phi>"
      and leg: "extend_rts xs rempty = Some \<pi>"
      and run: "steps (build_r \<phi>) xs = (out, M')"
      and emb: "rembed \<pi> \<sigma>"
      and o:   "routput.Val i t \<in> set out"
      and v:   "\<forall>p < length (fv_tra \<phi>). v ! (fv_tra \<phi> ! p) = t ! p"
  shows "ooosat \<sigma> v i \<phi>"
proof -
  obtain SS VV where wfst: "wf_rstate rempty (build_r \<phi>) \<phi> SS VV"
    using wf_rstate_build_r[OF wf] by blast
  show ?thesis by (rule monitor_sound_wrt_trace_r[OF wfst leg run emb o v])
qed

corollary monitor_complete_wrt_trace_build_r:
  assumes wf:  "wf_tra \<phi>"
      and leg: "extend_rts xs rempty = Some \<pi>"
      and run: "steps (build_r \<phi>) xs = (out, M')"
      and emb: "rembed \<pi> \<sigma>"
      and cov: "(\<lambda>x. Some (v ! x), i) \<in> RSS \<pi> \<phi>"
      and sat: "ooosat \<sigma> v i \<phi>"
  shows "routput.Val i (map (\<lambda>x. v ! x) (fv_tra \<phi>)) \<in> set out"
proof -
  obtain SS VV where wfst: "wf_rstate rempty (build_r \<phi>) \<phi> SS VV"
    using wf_rstate_build_r[OF wf] by blast
  show ?thesis by (rule monitor_complete_wrt_trace_r[OF wfst leg run emb cov sat])
qed

end
