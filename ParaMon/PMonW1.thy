theory PMonW1
  imports PAdmit
begin

section \<open>The W1 monitor: admission followed by a predicate station (wave W1, step 6)\<close>

subsection \<open>The leaf contract over a token list\<close>

text \<open>A station run over a list of tokens that legally extends the trace emits, in total,
  exactly the verdicts and settled pairs the whole extension adds, and its outputs are legal
  against what it had claimed before.\<close>

fun fold_step :: "('s \<Rightarrow> 'x \<Rightarrow> pout list \<times> 's) \<Rightarrow> 's \<Rightarrow> 'x list \<Rightarrow> pout list \<times> 's" where
  "fold_step stp s [] = ([], s)"
| "fold_step stp s (x # xs) = (case stp s x of (o1, s1) \<Rightarrow>
     (case fold_step stp s1 xs of (os, s2) \<Rightarrow> (o1 @ os, s2)))"

theorem pleaf_run:
  assumes ok: "pleaf_ok Inv SS VV n stp"
  shows "Inv \<pi> s \<Longrightarrow> pexts xs \<pi> = Some \<pi>' \<Longrightarrow> fold_step stp s xs = (outs, s') \<Longrightarrow>
     Inv \<pi>' s' \<and> pvalid_outputs (SS \<pi>) n outs \<and>
     pverds outs = VV \<pi>' - VV \<pi> \<and> pclaims outs = SS \<pi>' - SS \<pi> \<and>
     VV \<pi> \<subseteq> VV \<pi>' \<and> SS \<pi> \<subseteq> SS \<pi>'"
proof (induct xs arbitrary: \<pi> s outs s')
  case Nil thus ?case by simp
next
  case (Cons x xs)
  obtain \<pi>1 where e1: "pext x \<pi> = Some \<pi>1" and e2: "pexts xs \<pi>1 = Some \<pi>'"
    using Cons.prems(2) by (auto split: option.splits)
  obtain o1 s1 where st: "stp s x = (o1, s1)" by (cases "stp s x")
  obtain os s2 where rn: "fold_step stp s1 xs = (os, s2)" by (cases "fold_step stp s1 xs")
  have eq: "outs = o1 @ os" "s' = s2" using Cons.prems(3) st rn by auto
  have one: "Inv \<pi>1 s1 \<and> pvalid_outputs (SS \<pi>) n o1 \<and> pverds o1 = VV \<pi>1 - VV \<pi> \<and>
      pclaims o1 = SS \<pi>1 - SS \<pi> \<and> VV \<pi> \<subseteq> VV \<pi>1 \<and> SS \<pi> \<subseteq> SS \<pi>1"
    using ok Cons.prems(1) e1 st unfolding pleaf_ok_def by blast
  have rest: "Inv \<pi>' s2 \<and> pvalid_outputs (SS \<pi>1) n os \<and> pverds os = VV \<pi>' - VV \<pi>1 \<and>
      pclaims os = SS \<pi>' - SS \<pi>1 \<and> VV \<pi>1 \<subseteq> VV \<pi>' \<and> SS \<pi>1 \<subseteq> SS \<pi>'"
    by (rule Cons.hyps[OF one[THEN conjunct1] e2 rn])
  have d: "SS \<pi> \<union> pclaims o1 = SS \<pi>1" using one by blast
  have v: "pvalid_outputs (SS \<pi>) n (o1 @ os)" using one rest d by (simp add: pvalid_outputs_append_iff)
  show ?case using eq one rest v by auto
qed

subsection \<open>The monitor\<close>

text \<open>Kernel choice for the predicate leaf (decision D07): claims-only (the default) or presence.
  The kernel state is used only by the presence kernel.\<close>

datatype pkernel = KClaims | KPresence

type_synonym w1state = "astate \<times> pclaim"

definition w1_init :: w1state where
  "w1_init = (adm_init, pc_empty)"

definition w1_step :: "pkernel \<Rightarrow> Formula.name \<Rightarrow> Formula.trm list \<Rightarrow> w1state \<Rightarrow> rawtok \<Rightarrow>
    pout list \<times> areport \<times> w1state" where
  "w1_step k p ts s x = (case s of (sa, P) \<Rightarrow> (case adm_step sa x of (ins, rep, sa') \<Rightarrow>
     (case k of
        KClaims \<Rightarrow> (case fold_step (pred_step_c p ts) () ins of (outs, _) \<Rightarrow> (outs, rep, (sa', P)))
      | KPresence \<Rightarrow> (case fold_step (pred_step_p p ts) P ins of (outs, P') \<Rightarrow> (outs, rep, (sa', P'))))))"

definition w1_inv :: "pkernel \<Rightarrow> Formula.name \<Rightarrow> Formula.trm list \<Rightarrow>
    (Formula.name \<times> event_data list) ptrace \<Rightarrow> w1state \<Rightarrow> bool" where
  "w1_inv k p ts \<pi> s = (case s of (sa, P) \<Rightarrow> adm_inv \<pi> sa \<and>
     (k = KPresence \<longrightarrow> pcset P = pred_present p ts \<pi> - pred_cl p ts \<pi>))"

text \<open>The settled set the node announces: its pull-back of the settled facts, plus, for the
  presence kernel, the pairs of its present facts.\<close>

definition w1_settled :: "pkernel \<Rightarrow> Formula.name \<Rightarrow> Formula.trm list \<Rightarrow>
    (Formula.name \<times> event_data list) ptrace \<Rightarrow> (event_data list \<times> nat) set" where
  "w1_settled k p ts \<pi> = (case k of KClaims \<Rightarrow> pred_cl p ts \<pi> | KPresence \<Rightarrow> pred_cl p ts \<pi> \<union> pred_present p ts \<pi>)"

lemma w1_inv_init: "w1_inv k p ts pempty w1_init"
  by (cases k) (simp_all add: w1_inv_def w1_init_def adm_inv_init)

theorem w1_step_ok:
  assumes vc: "\<forall>t\<in>set ts. trm.is_Var t \<or> trm.is_Const t"
    and inv: "w1_inv k p ts \<pi> s" and st: "w1_step k p ts s x = (outs, rep, s')"
  shows "\<exists>\<pi>'. adm_effect x \<pi> \<pi>' \<and> w1_inv k p ts \<pi>' s' \<and>
           pvalid_outputs (w1_settled k p ts \<pi>) (length (fv_ptra (PPred p ts))) outs \<and>
           pverds outs = pred_present p ts \<pi>' - pred_present p ts \<pi> \<and>
           pclaims outs = w1_settled k p ts \<pi>' - w1_settled k p ts \<pi>"
proof -
  obtain sa P where s: "s = (sa, P)" by (cases s)
  obtain ins rep0 sa' where ad: "adm_step sa x = (ins, rep0, sa')" by (cases "adm_step sa x")
  have ia: "adm_inv \<pi> sa" using inv s by (simp add: w1_inv_def)
  obtain \<pi>' where e: "pexts ins \<pi> = Some \<pi>'" and ia': "adm_inv \<pi>' sa'" and eff: "adm_effect x \<pi> \<pi>'"
    using adm_step_ok[OF ia ad] by blast
  show ?thesis
  proof (cases k)
    case KClaims
    obtain os u where fs: "fold_step (pred_step_c p ts) () ins = (os, u)"
      by (cases "fold_step (pred_step_c p ts) () ins")
    have o: "outs = os" "s' = (sa', P)" using st s ad fs KClaims by (simp_all add: w1_step_def)
    have r: "pvalid_outputs (pred_cl p ts \<pi>) (length (fv_ptra (PPred p ts))) os \<and>
        pverds os = pred_present p ts \<pi>' - pred_present p ts \<pi> \<and> pclaims os = pred_cl p ts \<pi>' - pred_cl p ts \<pi>"
      using pleaf_run[OF pred_c_ok[OF vc] _ e fs] by simp
    show ?thesis using o r eff ia' KClaims by (auto simp: w1_inv_def w1_settled_def)
  next
    case KPresence
    obtain os P' where fs: "fold_step (pred_step_p p ts) P ins = (os, P')"
      by (cases "fold_step (pred_step_p p ts) P ins")
    have o: "outs = os" "s' = (sa', P')" using st s ad fs KPresence by (simp_all add: w1_step_def)
    have iP: "pcset P = pred_present p ts \<pi> - pred_cl p ts \<pi>" using inv s KPresence by (simp add: w1_inv_def)
    have r: "pcset P' = pred_present p ts \<pi>' - pred_cl p ts \<pi>' \<and>
        pvalid_outputs (pred_cl p ts \<pi> \<union> pred_present p ts \<pi>) (length (fv_ptra (PPred p ts))) os \<and>
        pverds os = pred_present p ts \<pi>' - pred_present p ts \<pi> \<and>
        pclaims os = (pred_cl p ts \<pi>' \<union> pred_present p ts \<pi>') - (pred_cl p ts \<pi> \<union> pred_present p ts \<pi>)"
      using pleaf_run[OF pred_p_ok[OF vc] _ e fs] iP by simp
    show ?thesis using o r eff ia' KPresence by (auto simp: w1_inv_def w1_settled_def)
  qed
qed

end
