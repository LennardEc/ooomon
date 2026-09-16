(*  AntiJoin on set progress: the operator whose behaviour actually changes.

    Everything else in the non-temporal fragment relays progress.  AntiJoin CONSUMES it: it
    may only report that no beta matches an alpha-tuple at time-point i once i is known to be
    decided for beta.  In the prefix development that test was "i < f 2", so a single missing
    time-point below i withheld the verdict at i.  Here it is membership, so the verdict is
    available as soon as i itself is complete.

    Two obligations from step_ok (Spec.thy) dictate the two halves of the state:

      the verdict obligation  needs a buffer of alpha-tuples still awaiting a decision,
                              which is bufs, exactly as before;
      the completion obligation needs the operator to know which time-points its OWN formula
                              has decided, which is compl_set pi alpha INTER compl_set pi beta,
                              hence one completed set per channel: dn.

    So dn is not an implementation convenience, it is what the completion obligation forces.
*)

theory AntiJoin
  imports OpsCommon
begin

section \<open>The abstract ANTIJOIN set\<close>

text \<open>The anti-join set, its two \<open>[simp]\<close> congruences, and the point-free
  reformulation \<open>ANTIJOIN_alt\<close> that the batch proof works with.\<close>

definition "ANTIJOIN proj A B = {(v,i). (v,i) \<in> A \<and> (\<forall>w. (w,i) \<in> B \<longrightarrow> w \<noteq> proj v)}"

lemma ANTIJOIN_Un1[simp]: "ANTIJOIN proj (A \<union> B) C = ANTIJOIN proj A C \<union> ANTIJOIN proj B C"
  unfolding ANTIJOIN_def by auto

lemma ANTIJOIN_Un2[simp]: "ANTIJOIN proj A (B \<union> C) = ANTIJOIN proj A B - {a. (proj (fst a), snd a) \<in> C}"
  unfolding ANTIJOIN_def by auto

lemma ANTIJOIN_alt: "ANTIJOIN proj A B = {(v,i). (v,i) \<in> A \<and> (proj v, i) \<notin> B}"
  unfolding ANTIJOIN_def by auto


section \<open>The operator\<close>

text \<open>The Cmp branch is the whole design in miniature.  A claim on channel 2 that
  \<open>[lo, hi)\<close> is decided does three things, and the obligations say which:

    \<^item> RELEASE the pending alpha-tuples at those time-points, because their verdicts are now
      determined.  This is the per-time-point analogue of the prefix release over
      \<open>[f 2 ..< f' 2]\<close>, with the range coming from the token instead of from a frontier
      difference, which is why the existing fold is reused verbatim.
    \<^item> RECORD the claim in \<open>dn 2\<close>, since the guard for later alpha-tuples reads it.
    \<^item> ANNOUNCE the time-points that are now decided for the CONJUNCTION, which by
      \<^const>\<open>compl_set\<close> at AntiJoin is the intersection.  Announcing the incoming range
      unchanged would over-claim: alpha may not have decided those time-points yet.

  The third point is the one a hand-written operator gets wrong, and the completion
  obligation catches it.\<close>

primcorec antijoin_op ::
  "(2 \<Rightarrow> tpset) \<Rightarrow> ('a list \<Rightarrow> 'a list) \<Rightarrow> 'a bufs \<Rightarrow> 'a binary_op" where
  "antijoin_op dn proj bufs = Op (\<lambda>ev. case ev of
     Val k i v \<Rightarrow>
       (if k = 1
        then if covered (dn 2) i
             then (if proj v \<in> set (buf_at bufs 2 i) then [] else [oVal i v],
                   antijoin_op dn proj bufs)
             else ([], antijoin_op dn proj
                     (if proj v \<in> set (buf_at bufs 2 i) then bufs else buf_add 1 i v bufs))
        else ([], antijoin_op dn proj
                ((if covered (dn 1) i then bufs else buf_add 2 i v bufs)
                   (1 := (bufs 1)(i \<mapsto> [v' \<leftarrow> buf_at bufs 1 i. proj v' \<noteq> v])))))
   | TS i t \<Rightarrow> ([], antijoin_op dn proj bufs)
   | Cmp k lo hi \<Rightarrow>
       (let dn' = dn(k := tps_insert_range lo hi (dn k));
            rel = (if k = 2
                   then concat (map (\<lambda>i. map (oVal i)
                          [v \<leftarrow> buf_at bufs 1 i. proj v \<notin> set (buf_at bufs 2 i)]) [lo ..< hi])
                   else []);
            cmp = joint_claim (newly_joint_dn k lo hi dn) lo hi;
            bufs' = (if k = 2 then buf_clear_range 1 lo hi bufs
                     else buf_clear_range 2 lo hi bufs)
        in (rel @ cmp, antijoin_op dn' proj bufs')))"

section \<open>Basic step equations\<close>

lemma antijoin_op_TS: "step (antijoin_op dn proj bufs) (TS i t) = ([], antijoin_op dn proj bufs)"
  by simp

lemma antijoin_op_Val_beta:
  "step (antijoin_op dn proj bufs) (Val 2 i v) =
     ([], antijoin_op dn proj ((if covered (dn 1) i then bufs else buf_add 2 i v bufs)
             (1 := (bufs 1)(i \<mapsto> [v' \<leftarrow> buf_at bufs 1 i. proj v' \<noteq> v]))))"
  by simp

text \<open>An alpha-tuple at a decided time-point is answered at once, which is the payoff: no
  reference to any other time-point appears in this equation.\<close>

lemma antijoin_op_Val_alpha_decided:
  assumes "covered (dn 2) i"
  shows "step (antijoin_op dn proj bufs) (Val 1 i v) =
     ((if proj v \<in> set (buf_at bufs 2 i) then [] else [oVal i v]), antijoin_op dn proj bufs)"
  using assms by simp

text \<open>A pending alpha is filtered against the betas already seen before it is buffered, exactly
  as in the prefix development.  Without this check an alpha arriving AFTER its matching beta would
  sit in the buffer forever, and the pending set would no longer be an \<^const>\<open>ANTIJOIN\<close>.\<close>

lemma antijoin_op_Val_alpha_pending:
  assumes "\<not> covered (dn 2) i"
  shows "step (antijoin_op dn proj bufs) (Val 1 i v) =
     ([], antijoin_op dn proj
            (if proj v \<in> set (buf_at bufs 2 i) then bufs else buf_add 1 i v bufs))"
  using assms by simp


section \<open>What the release-time GC does to the buffers\<close>

text \<open>Clearing a range drops exactly the alpha entries inside it and touches nothing else.  The
  fold is over a finite interval, so this is a straightforward induction, and it is what lets the
  verdict proof treat the released tuples as removed from the pending set.\<close>

lemma buf_at_clear:
  "buf_at (buf_clear k i bufs) k' j = (if k = k' \<and> i = j then [] else buf_at bufs k' j)"
  by (simp add: buf_clear_def buf_at_def)

lemma buf_at_clear_range:
  "buf_at (buf_clear_range k lo hi bufs) k' j
   = (if k = k' \<and> j \<in> {lo ..< hi} then [] else buf_at bufs k' j)"
proof (induct hi arbitrary: bufs rule: less_induct)
  case (less hi)
  show ?case
  proof (cases "hi \<le> lo")
    case True
    hence "[lo ..< hi] = []" by simp
    thus ?thesis using True by (simp add: buf_clear_range_def)
  next
    case False
    then obtain h where h: "hi = Suc h" and lh: "lo \<le> h" by (cases hi) auto
    have "[lo ..< hi] = [lo ..< h] @ [h]" using h lh by (simp add: upt_Suc)
    hence unf: "buf_clear_range k lo hi bufs = buf_clear k h (buf_clear_range k lo h bufs)"
      by (simp add: buf_clear_range_def)
    have ih: "buf_at (buf_clear_range k lo h bufs) k' j
            = (if k = k' \<and> j \<in> {lo ..< h} then [] else buf_at bufs k' j)"
      using less.hyps[of h bufs] h by simp
    show ?thesis unfolding unf buf_at_clear ih using h lh by auto
  qed
qed

section \<open>The pending alpha set\<close>

text \<open>The verdict statement is about the tuples the operator is holding back, so it is phrased on
  \<^const>\<open>buf_set\<close>: channel 1 holds the alphas still awaiting a decision, channel 2 the betas
  seen so far.\<close>

lemma buf_set_clear_range:
  "buf_set (buf_clear_range k lo hi bufs) k'
   = (if k = k' then {(v, i) \<in> buf_set bufs k'. i \<notin> {lo ..< hi}} else buf_set bufs k')"
  by (auto simp: buf_set_def buf_at_clear_range)

section \<open>One alpha-tuple at a decided time-point\<close>

text \<open>The payoff, as a verdict equation rather than an output equation: when beta has decided
  \<open>i\<close>, the arriving alpha-tuple is answered immediately and the answer is exactly the
  ANTIJOIN of that single tuple against the betas at \<open>i\<close>.  No other time-point occurs
  anywhere in the statement, which is what the prefix guard could not achieve.\<close>

lemma antijoin_out_alpha_decided:
  assumes dec: "covered (dn 2) i"
  shows "{(u, j). oVal j u \<in> set (fst (step (antijoin_op dn proj bufs) (Val 1 i v)))}
       = ANTIJOIN proj {(v, i)} (buf_set bufs 2)"
  using dec by (auto simp: ANTIJOIN_alt buf_set_def buf_at_def split: option.splits)

lemma antijoin_out_alpha_pending:
  assumes "\<not> covered (dn 2) i"
  shows "{(u, j). oVal j u \<in> set (fst (step (antijoin_op dn proj bufs) (Val 1 i v)))} = {}"
  using assms by simp

lemma antijoin_out_beta:
  "{(u, j). oVal j u \<in> set (fst (step (antijoin_op dn proj bufs) (Val 2 i v)))} = {}"
  by simp

lemma antijoin_out_TS:
  "{(u, j). oVal j u \<in> set (fst (step (antijoin_op dn proj bufs) (TS i t)))} = {}"
  by simp

section \<open>The release batch on a beta completion\<close>

text \<open>A claim that \<open>[lo, hi)\<close> is decided for beta releases every pending alpha in that
  range whose projection has no beta match, which is the ANTIJOIN of the pending alphas there
  against the betas.  This is the one place the operator emits more than one verdict at a time,
  and the released set is exactly what the pending set loses.\<close>

lemma antijoin_out_Cmp_beta:
  "{(u, j). oVal j u \<in> set (fst (step (antijoin_op dn proj bufs) (Cmp 2 lo hi)))}
   = ANTIJOIN proj {(v, i) \<in> buf_set bufs 1. i \<in> {lo ..< hi}} (buf_set bufs 2)"
proof -
  define rel where "rel = concat (map (\<lambda>i. map (oVal i)
      [v \<leftarrow> buf_at bufs 1 i. proj v \<notin> set (buf_at bufs 2 i)]) [lo ..< hi])"
  define cmp :: "'a output list"
    where "cmp = joint_claim (newly_joint_dn (2::2) lo hi dn) lo hi"
  have out: "fst (step (antijoin_op dn proj bufs) (Cmp 2 lo hi)) = rel @ cmp"
    unfolding rel_def cmp_def by (simp add: Let_def)
  have nocmp: "{(u, j). oVal j u \<in> set cmp} = {}"
    unfolding cmp_def by (rule no_oVal_joint_claim)
  have relset: "{(u, j). oVal j u \<in> set rel}
              = {(u, j). j \<in> {lo ..< hi} \<and> u \<in> set (buf_at bufs 1 j)
                         \<and> proj u \<notin> set (buf_at bufs 2 j)}"
    unfolding rel_def by auto
  have "{(u, j). oVal j u \<in> set (fst (step (antijoin_op dn proj bufs) (Cmp 2 lo hi)))}
      = {(u, j). oVal j u \<in> set rel} \<union> {(u, j). oVal j u \<in> set cmp}"
    unfolding out by auto
  also have "\<dots> = {(u, j). j \<in> {lo ..< hi} \<and> u \<in> set (buf_at bufs 1 j)
                           \<and> proj u \<notin> set (buf_at bufs 2 j)}"
    unfolding relset nocmp by simp
  also have "\<dots> = ANTIJOIN proj {(v, i) \<in> buf_set bufs 1. i \<in> {lo ..< hi}} (buf_set bufs 2)"
    by (auto simp: ANTIJOIN_alt buf_set_def)
  finally show ?thesis .
qed

lemma antijoin_out_Cmp_alpha:
  "{(u, j). oVal j u \<in> set (fst (step (antijoin_op dn proj bufs) (Cmp 1 lo hi)))} = {}"
  by (auto simp: Let_def joint_claim_def split: if_splits)

section \<open>Completion, and the payoff step equations\<close>

lemma antijoin_op_announced_Cmp:
  "announced (fst (step (antijoin_op dn proj bufs) (Cmp k lo hi))) = newly_joint_dn k lo hi dn"
  by (simp add: announced_joint_claim newly_joint_dn_finite)

lemma antijoin_op_completion:
  assumes dn\<alpha>: "set_of (dn 1) = compl_set \<pi> \<alpha>"
      and grow: "compl_set \<pi>' \<beta> = compl_set \<pi> \<beta> \<union> {lo ..< hi}"
      and same: "compl_set \<pi>' \<alpha> = compl_set \<pi> \<alpha>"
      and fresh: "{lo ..< hi} \<inter> compl_set \<pi> \<beta> = {}"
  shows "completion_ok \<pi> \<pi>' (fst (step (antijoin_op dn proj bufs) (Cmp 2 lo hi)))
           (AntiJoin \<alpha> \<beta>)"
proof -
  have a: "announced (fst (step (antijoin_op dn proj bufs) (Cmp 2 lo hi))) = newly_joint_dn 2 lo hi dn"
    by (rule antijoin_op_announced_Cmp)
  have b: "newly_joint_dn 2 lo hi dn =
           (compl_set \<pi>' \<alpha> \<inter> compl_set \<pi>' \<beta>) - (compl_set \<pi> \<alpha> \<inter> compl_set \<pi> \<beta>)"
    unfolding newly_joint_dn_def other_def covered_def using dn\<alpha> grow same fresh by auto
  show ?thesis unfolding completion_ok_def a b by simp
qed

lemma antijoin_op_no_wait:
  assumes "covered (dn 2) i" and "proj v \<notin> set (buf_at bufs 2 i)"
  shows "fst (step (antijoin_op dn proj bufs) (Val 1 i v)) = [oVal i v]"
  using assms by simp

lemma antijoin_op_no_wait_gapped:
  assumes "covered (dn 2) i" and "\<not> covered (dn 2) j" and "j < i"
      and "proj v \<notin> set (buf_at bufs 2 i)"
  shows "fst (step (antijoin_op dn proj bufs) (Val 1 i v)) = [oVal i v]"
  using assms by simp

section \<open>Spec-level verdict law\<close>

lemma oooverdicts_AntiJoin:
  assumes "FV_tra \<beta> \<subseteq> FV_tra \<alpha>"
  shows "oooverdicts \<pi> (AntiJoin \<alpha> \<beta>) =
    {(v,i) \<in> ANTIJOIN (perm_tuple (fv_tra \<alpha>) (fv_tra \<beta>)) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>). i \<in> compl_set \<pi> \<beta>}"
  unfolding oooverdicts_def ANTIJOIN_def
  using assms
proof (auto simp: sane_union_absorb perm_tuple_map perm_tuple_restrict map_upds_map_conv, goal_cases)
  case (1 v i va)
  have "ooomon \<pi> va i \<beta> = ooomon \<pi> v i \<beta>"
  proof (rule ooomon_cong)
    show "\<forall>x \<in> FV_tra \<beta>. va x = v x" using 1 by fastforce
  qed
  then show ?case using 1 by simp
next
  case (2 b v)
  have dom_v: "fv (mfotl_of_tra \<beta>) \<subseteq> dom v" using 2 by simp
  have "\<not> ooomon \<pi> v b \<beta>"
  proof
    assume "ooomon \<pi> v b \<beta>"
    with dom_v 2 have "map (the \<circ> v) (fv_tra \<beta>) \<noteq> map (the \<circ> v) (fv_tra \<beta>)" by blast
    then show False by simp
  qed
  with 2 show ?case by blast
qed

section \<open>Completion over a whole batch: the announcements telescope\<close>

text \<open>Same as Union's and Join's: \<^const>\<open>compl_set\<close> is the intersection at AntiJoin too, so
  the completion side does not distinguish the three binary operators.  What is special about
  AntiJoin is entirely on the verdict side, where the completed set is CONSUMED.\<close>

lemma antijoin_op_announced_steps:
  "steps (antijoin_op dn proj bufs) is = (out, M) \<Longrightarrow>
   announced out \<union> (set_of (dn 1) \<inter> set_of (dn 2))
     = set_of (final_dn dn is 1) \<inter> set_of (final_dn dn is 2)"
proof (induct "is" arbitrary: dn bufs out M)
  case Nil thus ?case by simp
next
  case (Cons a "is")
  obtain o1 M1 where s1: "step (antijoin_op dn proj bufs) a = (o1, M1)" by fastforce
  obtain o2 M2 where s2: "steps M1 is = (o2, M2)" by fastforce
  from Cons.prems s1 s2 have outM: "out = o1 @ o2" by (simp add: steps_Cons)
  show ?case
  proof (cases a)
    case (Val k i v)
    have o1: "announced o1 = {}"
      using s1 Val by (cases "k = 1") (auto simp: Let_def split: if_splits)
    obtain bufs' where M1: "M1 = antijoin_op dn proj bufs'"
      using s1 Val by (cases "k = 1") (auto simp: Let_def split: if_splits)
    from Cons.hyps[OF s2[unfolded M1]] show ?thesis unfolding outM using o1 Val by simp
  next
    case (TS i t)
    have o1: "announced o1 = {}" and M1: "M1 = antijoin_op dn proj bufs"
      using s1 TS by simp_all
    from Cons.hyps[OF s2[unfolded M1]] show ?thesis unfolding outM using o1 TS by simp
  next
    case (Cmp k lo hi)
    define dn' where "dn' = dn(k := tps_insert_range lo hi (dn k))"
    define rel where
      "rel = (if k = 2
              then concat (map (\<lambda>i. map (oVal i)
                     [v \<leftarrow> buf_at bufs 1 i. proj v \<notin> set (buf_at bufs 2 i)]) [lo ..< hi])
              else [])"
    have o1e: "o1 = rel @ joint_claim (newly_joint_dn k lo hi dn) lo hi"
      using s1 Cmp by (simp add: rel_def Let_def)
    have arel: "announced rel = {}" unfolding rel_def by simp
    have o1: "announced o1 = newly_joint_dn k lo hi dn"
      unfolding o1e announced_append arel
      using announced_joint_claim[OF newly_joint_dn_finite] by simp
    obtain bufs' where M1: "M1 = antijoin_op dn' proj bufs'"
      using s1 Cmp by (auto simp: dn'_def Let_def)
    from Cons.hyps[OF s2[unfolded M1]]
    have ih: "announced o2 \<union> (set_of (dn' 1) \<inter> set_of (dn' 2))
            = set_of (final_dn dn' is 1) \<inter> set_of (final_dn dn' is 2)" .
    have step: "newly_joint_dn k lo hi dn \<union> (set_of (dn 1) \<inter> set_of (dn 2))
              = set_of (dn' 1) \<inter> set_of (dn' 2)"
      unfolding dn'_def by (rule newly_joint_dn_step)
    have "announced out \<union> (set_of (dn 1) \<inter> set_of (dn 2))
        = announced o2 \<union> (newly_joint_dn k lo hi dn \<union> (set_of (dn 1) \<inter> set_of (dn 2)))"
      unfolding outM using o1 by auto
    also have "\<dots> = announced o2 \<union> (set_of (dn' 1) \<inter> set_of (dn' 2))" unfolding step ..
    also have "\<dots> = set_of (final_dn dn' is 1) \<inter> set_of (final_dn dn' is 2)" by (rule ih)
    finally show ?thesis using Cmp by (simp add: dn'_def)
  qed
qed

section \<open>Legality over a whole batch\<close>

text \<open>An AntiJoin verdict is an alpha-tuple relayed unchanged, so it has channel 1's width; and it
  is reported either on arrival or on release, at its own time-point, which neither channel has
  completed.  Both facts come from \<^const>\<open>valid_inputs\<close>, and the released batch needs the
  buffer-content bound: a buffered alpha also arrived at an uncompleted time-point.\<close>

text \<open>The invariant the buffer really maintains is sharper than legality needs, and stating the
  sharp form is what makes the proof go: a PENDING alpha-tuple sits at a time-point BETA has not
  decided.  That is immediate from the operator, which buffers an alpha only when the guard fails
  and releases exactly the claimed range when beta decides it.  Legality then follows, since a
  time-point outside beta's set is outside the intersection.\<close>

lemma antijoin_op_legal_steps:
  "valid_inputs dn attrs is \<Longrightarrow>
   (\<And>v i. (v, i) \<in> buf_set bufs 1 \<Longrightarrow>
       length v = length (attrs 1) \<and> i \<notin> set_of (dn 2)) \<Longrightarrow>
   steps (antijoin_op dn proj bufs) is = (out, M) \<Longrightarrow>
   valid_outputs (set_of (dn 1) \<inter> set_of (dn 2)) (length (attrs 1)) out"
proof (induct "is" arbitrary: dn bufs out M)
  case Nil thus ?case by simp
next
  case (Cons a "is")
  obtain o1 M1 where s1: "step (antijoin_op dn proj bufs) a = (o1, M1)" by fastforce
  obtain o2 M2 where s2: "steps M1 is = (o2, M2)" by fastforce
  from Cons.prems(3) s1 s2 have outM: "out = o1 @ o2" by (simp add: steps_Cons)
  have B: "length v = length (attrs 1) \<and> i \<notin> set_of (dn 2)"
    if "(v, i) \<in> buf_set bufs 1" for v i using Cons.prems(2) that by blast
  show ?case
  proof (cases a)
    case (Val k i v)
    from Cons.prems(1) Val have nc: "\<not> covered (dn k) i"
      and lv: "length v = length (attrs k)" and vo: "valid_inputs dn attrs is" by simp_all
    have fresh: "i \<notin> set_of (dn 1) \<inter> set_of (dn 2)"
      using nc exhaust_2'[of k] unfolding covered_def by auto
    have o1: "o1 = [] \<or> (o1 = [oVal i v] \<and> k = 1)"
      using s1 Val by (cases "k = 1") (auto simp: Let_def split: if_splits)
    obtain bufs' where M1: "M1 = antijoin_op dn proj bufs'"
      and B': "\<And>w j. (w, j) \<in> buf_set bufs' 1 \<Longrightarrow>
                  length w = length (attrs 1) \<and> j \<notin> set_of (dn 2)"
    proof (cases "k = 1")
      case True
      show ?thesis
      proof (cases "covered (dn 2) i")
        case True
        hence "M1 = antijoin_op dn proj bufs" using s1 Val \<open>k = 1\<close> by simp
        thus ?thesis using that B by blast
      next
        case False
        hence M: "M1 = antijoin_op dn proj
                    (if proj v \<in> set (buf_at bufs 2 i) then bufs else buf_add 1 i v bufs)"
          using s1 Val \<open>k = 1\<close> by simp
        text \<open>The newly buffered tuple is at a time-point beta has not decided: that failing guard
          is exactly why it was buffered.  If a buffered beta already kills it the tuple is not
          buffered at all, and the bound is inherited unchanged.\<close>
        have "\<And>w j. (w, j) \<in> buf_set (if proj v \<in> set (buf_at bufs 2 i) then bufs
                                          else buf_add 1 i v bufs) 1 \<Longrightarrow>
                 length w = length (attrs 1) \<and> j \<notin> set_of (dn 2)"
          using B lv \<open>k = 1\<close> False unfolding covered_def
          by (auto simp: buf_set_add_same split: if_splits)
        with M show ?thesis using that by blast
      qed
    next
      case False
      hence k2: "k = 2" using exhaust_2'[of k] by simp
      have M: "M1 = antijoin_op dn proj
                 ((if covered (dn 1) i then bufs else buf_add 2 i v bufs)
                    (1 := (bufs 1)(i \<mapsto> [v' \<leftarrow> buf_at bufs 1 i. proj v' \<noteq> v])))"
        using s1 Val k2 by simp
      text \<open>A beta FACT only filters the alpha buffer -- whether or not the beta itself is kept --
        so the bound is inherited.\<close>
      have "\<And>w j. (w, j) \<in> buf_set ((if covered (dn 1) i then bufs else buf_add 2 i v bufs)
                     (1 := (bufs 1)(i \<mapsto> [v' \<leftarrow> buf_at bufs 1 i. proj v' \<noteq> v]))) 1 \<Longrightarrow>
               length w = length (attrs 1) \<and> j \<notin> set_of (dn 2)"
        using B by (auto simp: buf_set_def buf_at_def split: if_splits)
      with M show ?thesis using that by blast
    qed
    from Cons.hyps[OF vo B' s2[unfolded M1]]
    have ih: "valid_outputs (set_of (dn 1) \<inter> set_of (dn 2)) (length (attrs 1)) o2" .
    show ?thesis unfolding outM using o1 ih lv fresh by auto
  next
    case (TS i t)
    have o1: "o1 = []" and M1: "M1 = antijoin_op dn proj bufs" using s1 TS by simp_all
    from Cons.prems(1) TS have vo: "valid_inputs dn attrs is" by simp
    from Cons.hyps[OF vo B s2[unfolded M1]] show ?thesis unfolding outM by (simp add: o1)
  next
    case (Cmp k lo hi)
    define dn' where "dn' = dn(k := tps_insert_range lo hi (dn k))"
    from Cons.prems(1) Cmp have le: "lo \<le> hi" and dj: "{lo ..< hi} \<inter> set_of (dn k) = {}"
      and vo: "valid_inputs dn' attrs is" by (simp_all add: dn'_def)
    define rel where
      "rel = (if k = 2
              then concat (map (\<lambda>i. map (oVal i)
                     [v \<leftarrow> buf_at bufs 1 i. proj v \<notin> set (buf_at bufs 2 i)]) [lo ..< hi])
              else [])"
    have o1e: "o1 = rel @ joint_claim (newly_joint_dn k lo hi dn) lo hi"
      using s1 Cmp by (simp add: rel_def Let_def)
    define bfs where
      "bfs = (if k = 2 then buf_clear_range 1 lo hi bufs else buf_clear_range 2 lo hi bufs)"
    have M1: "M1 = antijoin_op dn' proj bfs"
      using s1 Cmp by (simp add: dn'_def bfs_def Let_def)
    text \<open>The sharp invariant survives a claim: on a BETA claim the buffer loses exactly the
      claimed range, which is exactly what beta's set gains, so pending alphas stay outside it;
      on an ALPHA claim beta's set does not move at all.\<close>
    have B': "\<And>w j. (w, j) \<in> buf_set bfs 1 \<Longrightarrow>
                 length w = length (attrs 1) \<and> j \<notin> set_of (dn' 2)"
    proof -
      fix w j assume inbfs: "(w, j) \<in> buf_set bfs 1"
      show "length w = length (attrs 1) \<and> j \<notin> set_of (dn' 2)"
      proof (cases "k = 2")
        case True
        from inbfs True have inb: "(w, j) \<in> buf_set bufs 1" and outr: "j \<notin> {lo ..< hi}"
          unfolding bfs_def by (simp_all add: buf_set_clear_range)
        from B[OF inb] outr show ?thesis unfolding dn'_def using True by auto
      next
        case False
        hence k1: "k = 1" using exhaust_2'[of k] by simp
        text \<open>An ALPHA claim collects the BETA buffer, so channel 1 is untouched.\<close>
        from inbfs k1 have inb: "(w, j) \<in> buf_set bufs 1"
          unfolding bfs_def by (simp add: buf_set_clear_range)
        from B[OF inb] show ?thesis unfolding dn'_def using k1 by simp
      qed
    qed
    from Cons.hyps[OF vo B' s2[unfolded M1]]
    have ih: "valid_outputs (set_of (dn' 1) \<inter> set_of (dn' 2)) (length (attrs 1)) o2" .
    have jfresh: "newly_joint_dn k lo hi dn \<inter> (set_of (dn 1) \<inter> set_of (dn 2)) = {}"
      using dj exhaust_2'[of k] unfolding newly_joint_dn_def other_def covered_def by auto
    have jgrow: "set_of (dn' 1) \<inter> set_of (dn' 2)
               = (set_of (dn 1) \<inter> set_of (dn 2)) \<union> newly_joint_dn k lo hi dn"
      unfolding dn'_def using newly_joint_dn_step by blast
    have cmpleg: "valid_outputs (set_of (dn 1) \<inter> set_of (dn 2)) (length (attrs 1))
                    (joint_claim (newly_joint_dn k lo hi dn) lo hi @ o2)"
      by (rule joint_claim_legal[OF newly_joint_dn_finite jfresh le ih[unfolded jgrow]])
    text \<open>The released alpha-tuples have channel 1's width and sit outside beta's OLD set, hence
      outside the old intersection, so they prepend legally.\<close>
    have relw: "\<And>u j. oVal j u \<in> set rel \<Longrightarrow>
                  j \<notin> set_of (dn 1) \<inter> set_of (dn 2) \<and> length u = length (attrs 1)"
    proof -
      fix u j assume "oVal j u \<in> set rel"
      hence "(u, j) \<in> buf_set bufs 1" unfolding rel_def
        by (auto simp: buf_set_def split: if_splits)
      thus "j \<notin> set_of (dn 1) \<inter> set_of (dn 2) \<and> length u = length (attrs 1)"
        using B by blast
    qed
    have relnc: "\<And>lo' hi'. oCmp lo' hi' \<notin> set rel" unfolding rel_def by auto
    show ?thesis unfolding outM o1e append_assoc
      by (rule valid_outputs_Val_block[OF cmpleg _ relnc]) (use relw in blast)
  qed
qed

section \<open>The verdict over a whole batch, and the assembly\<close>

text \<open>AntiJoin is the one operator whose verdict is not a function of the two children's verdict
  sets alone: it also reads the completed set, because a negative conclusion at a time-point is
  only licensed once beta has DECIDED that time-point.  \<^const>\<open>compl_set\<close> at AntiJoin is
  therefore consumed rather than relayed, and the specification says so:
  \<open>ooomon \<pi> v i (AntiJoin \<alpha> \<beta>) = (ooomon \<pi> v i \<alpha> \<and> \<not> ooomon \<pi> v i \<beta>
  \<and> i \<in> compl_set \<pi> \<beta>)\<close>.

  The batch statement below is the exact operational counterpart: the tuples emitted are the
  ANTIJOIN of all alphas seen (buffered or arriving) against all betas, RESTRICTED to the
  time-points beta has decided by the end of the batch, minus those already licensed at the
  start.  The restriction is where the range token pays off: it is membership, so a single decided
  time-point is enough, where the prefix guard needed every time-point below it.\<close>

text \<open>Two set equations that read off the two buffers after a beta FACT.  Channel 1 is rebuilt
  from the ORIGINAL buffer in the operator, so it does not matter whether the beta itself was
  kept; channel 2 is untouched by the channel-1 update.\<close>

lemma buf_set_beta_filter1:
  "buf_set (bs(1 := (bufs 1)(i \<mapsto> [v' \<leftarrow> buf_at bufs 1 i. proj v' \<noteq> v]))) 1
     = {(u, j) \<in> buf_set bufs 1. j = i \<longrightarrow> proj u \<noteq> v}"
  by (auto simp: buf_set_def buf_at_def split: if_splits option.splits)

lemma buf_set_beta_filter2:
  "buf_set (bs(1 := f)) 2 = buf_set bs 2"
  by (auto simp: buf_set_def buf_at_def)

lemma antijoin_op_verdict_steps:
  "valid_inputs dn attrs is \<Longrightarrow>
   buf_set bufs 1 \<subseteq> {(u, j). \<not> covered (dn 2) j} \<Longrightarrow>
   ANTIJOIN proj (buf_set bufs 1) (buf_set bufs 2) = buf_set bufs 1 \<Longrightarrow>
   steps (antijoin_op dn proj bufs) is = (out, M) \<Longrightarrow>
   {(u, j). oVal j u \<in> set out}
     = {(u, j) \<in> ANTIJOIN proj (buf_set bufs 1 \<union> {(u, j). Val 1 j u \<in> set is})
                           (buf_set bufs 2 \<union> {(u, j). Val 2 j u \<in> set is}).
          covered (final_dn dn is 2) j}"
proof (induct "is" arbitrary: dn bufs out M)
  case Nil
  from Nil.prems(4) have "out = []" by simp
  thus ?case using Nil.prems(2,3) by auto
next
  case (Cons a "is")
  obtain o1 M1 where s1: "step (antijoin_op dn proj bufs) a = (o1, M1)" by fastforce
  obtain o2 M2 where s2: "steps M1 is = (o2, M2)" by fastforce
  from Cons.prems(4) s1 s2 have outM: "out = o1 @ o2" by (simp add: steps_Cons)
  have split: "{(u, j). oVal j u \<in> set out}
             = {(u, j). oVal j u \<in> set o1} \<union> {(u, j). oVal j u \<in> set o2}"
    unfolding outM by auto
  note H2 = Cons.prems(2) and H4 = Cons.prems(3)
  text \<open>The anti-join invariant in the form the case analysis consumes it: no buffered alpha is
    killed by a buffered beta.\<close>
  have h4D: "(u, j) \<in> buf_set bufs 1 \<Longrightarrow> (proj u, j) \<notin> buf_set bufs 2" for u j
    using H4 unfolding ANTIJOIN_alt by blast
  show ?case
  proof (cases a)
    case (Val k i v)
    from Cons.prems(1) Val have nc: "\<not> covered (dn k) i"
      and vo: "valid_inputs dn attrs is" by simp_all
    have dnsame: "final_dn dn (a # is) = final_dn dn is" unfolding Val by simp
    show ?thesis
    proof (cases "k = 1")
      case True
      note k1 = True
      have NA: "{(u, j). Val (1::2) j u \<in> set (a # is)}
              = insert (v, i) {(u, j). Val 1 j u \<in> set is}"
        unfolding Val k1 by auto
      have NB: "{(u, j). Val (2::2) j u \<in> set (a # is)} = {(u, j). Val 2 j u \<in> set is}"
        unfolding Val k1 by auto
      show ?thesis
      proof (cases "covered (dn 2) i")
        case True
        text \<open>Beta has decided the time-point, so the answer is given now.  No beta can still
          arrive there -- that would be an input at a time-point its own channel has completed --
          so the betas seen so far are already all of them.\<close>
        have o1: "{(u, j). oVal j u \<in> set o1}
                = (if (proj v, i) \<in> buf_set bufs 2 then {} else {(v, i)})"
          using s1 Val k1 True by (auto simp: buf_at_mem)
        have nobeta: "(proj v, i) \<notin> {(u, j). Val (2::2) j u \<in> set is}"
          using valid_inputs_Val_uncovered[OF vo, of 2 i "proj v"] True by auto
        have cov': "covered (final_dn dn is 2) i"
          using True final_dn_mono[of dn 2 "is"] unfolding covered_def by blast
        have M1: "M1 = antijoin_op dn proj bufs" using s1 Val k1 True by simp
        from Cons.hyps[OF vo H2 H4 s2[unfolded M1]]
        have ih: "{(u, j). oVal j u \<in> set o2}
          = {(u, j) \<in> ANTIJOIN proj (buf_set bufs 1 \<union> {(u, j). Val 1 j u \<in> set is})
                                (buf_set bufs 2 \<union> {(u, j). Val 2 j u \<in> set is}).
               covered (final_dn dn is 2) j}" .
        show ?thesis unfolding split dnsame NA NB o1 ih
          using nobeta cov' by (auto simp: ANTIJOIN_alt)
      next
        case False
        text \<open>Beta has not decided the time-point, so nothing is emitted and the tuple is
          buffered unless a beta already kills it.\<close>
        define bufs1 where
          "bufs1 = (if proj v \<in> set (buf_at bufs 2 i) then bufs else buf_add 1 i v bufs)"
        have M1: "M1 = antijoin_op dn proj bufs1"
          using s1 Val k1 False unfolding bufs1_def by simp
        have o1: "{(u, j). oVal j u \<in> set o1} = {}"
          using s1 Val k1 False by simp
        have s1set: "buf_set bufs1 1
                   = (if (proj v, i) \<in> buf_set bufs 2 then buf_set bufs 1
                      else insert (v, i) (buf_set bufs 1))"
          unfolding bufs1_def by (simp add: buf_set_add_same buf_at_mem)
        have s2set: "buf_set bufs1 2 = buf_set bufs 2"
          unfolding bufs1_def by (simp add: buf_set_add_other)
        have h2: "buf_set bufs1 1 \<subseteq> {(u, j). \<not> covered (dn 2) j}"
          unfolding s1set using H2 False by auto
        have h4: "ANTIJOIN proj (buf_set bufs1 1) (buf_set bufs1 2) = buf_set bufs1 1"
          unfolding s1set s2set using H4 unfolding ANTIJOIN_alt by auto
        from Cons.hyps[OF vo h2 h4 s2[unfolded M1]]
        have ih: "{(u, j). oVal j u \<in> set o2}
          = {(u, j) \<in> ANTIJOIN proj (buf_set bufs1 1 \<union> {(u, j). Val 1 j u \<in> set is})
                                (buf_set bufs1 2 \<union> {(u, j). Val 2 j u \<in> set is}).
               covered (final_dn dn is 2) j}" .
        show ?thesis unfolding split dnsame NA NB o1 ih
          by (auto simp: s1set s2set ANTIJOIN_alt split: if_splits)
      qed
    next
      case False
      hence k2: "k = 2" using exhaust_2'[of k] by simp
      have NA: "{(u, j). Val (1::2) j u \<in> set (a # is)} = {(u, j). Val 1 j u \<in> set is}"
        unfolding Val k2 by auto
      have NB: "{(u, j). Val (2::2) j u \<in> set (a # is)}
              = insert (v, i) {(u, j). Val 2 j u \<in> set is}"
        unfolding Val k2 by auto
      define bufs1 where
        "bufs1 = ((if covered (dn 1) i then bufs else buf_add 2 i v bufs)
                    (1 := (bufs 1)(i \<mapsto> [v' \<leftarrow> buf_at bufs 1 i. proj v' \<noteq> v])))"
      have M1: "M1 = antijoin_op dn proj bufs1"
        using s1 Val k2 unfolding bufs1_def by simp
      have o1: "{(u, j). oVal j u \<in> set o1} = {}" using s1 Val k2 by simp
      have s1set: "buf_set bufs1 1 = {(u, j) \<in> buf_set bufs 1. j = i \<longrightarrow> proj u \<noteq> v}"
        unfolding bufs1_def by (rule buf_set_beta_filter1)
      have s2set: "buf_set bufs1 2
                 = (if covered (dn 1) i then buf_set bufs 2 else insert (v, i) (buf_set bufs 2))"
        unfolding bufs1_def buf_set_beta_filter2 by (simp add: buf_set_add_same)
      have h2: "buf_set bufs1 1 \<subseteq> {(u, j). \<not> covered (dn 2) j}"
        unfolding s1set using H2 by auto
      have h4: "ANTIJOIN proj (buf_set bufs1 1) (buf_set bufs1 2) = buf_set bufs1 1"
        unfolding s1set s2set using H4 unfolding ANTIJOIN_alt by auto
      from Cons.hyps[OF vo h2 h4 s2[unfolded M1]]
      have ih: "{(u, j). oVal j u \<in> set o2}
        = {(u, j) \<in> ANTIJOIN proj (buf_set bufs1 1 \<union> {(u, j). Val 1 j u \<in> set is})
                              (buf_set bufs1 2 \<union> {(u, j). Val 2 j u \<in> set is}).
             covered (final_dn dn is 2) j}" .
      text \<open>If the beta was dropped because alpha is decided at its time-point, no alpha can
        arrive there later either, so dropping it changes nothing.\<close>
      have noalpha: "covered (dn 1) i \<Longrightarrow> (u, i) \<notin> {(u, j). Val (1::2) j u \<in> set is}" for u
        using valid_inputs_Val_uncovered[OF vo, of 1 i u] by auto
      show ?thesis unfolding split dnsame NA NB o1 ih
        using noalpha by (auto simp: s1set s2set ANTIJOIN_alt split: if_splits)
    qed
  next
    case (TS i t)
    have M1: "M1 = antijoin_op dn proj bufs" and o1: "{(u, j). oVal j u \<in> set o1} = {}"
      using s1 TS by simp_all
    from Cons.prems(1) TS have vo: "valid_inputs dn attrs is" by simp
    have dnsame: "final_dn dn (a # is) = final_dn dn is" unfolding TS by simp
    have NA: "{(u, j). Val (1::2) j u \<in> set (a # is)} = {(u, j). Val 1 j u \<in> set is}"
      unfolding TS by auto
    have NB: "{(u, j). Val (2::2) j u \<in> set (a # is)} = {(u, j). Val 2 j u \<in> set is}"
      unfolding TS by auto
    from Cons.hyps[OF vo H2 H4 s2[unfolded M1]] show ?thesis
      unfolding split dnsame NA NB o1 by simp
  next
    case (Cmp k lo hi)
    define dn' where "dn' = dn(k := tps_insert_range lo hi (dn k))"
    from Cons.prems(1) Cmp have vo: "valid_inputs dn' attrs is" by (simp add: dn'_def)
    define bfs where
      "bfs = (if k = 2 then buf_clear_range 1 lo hi bufs else buf_clear_range 2 lo hi bufs)"
    have M1: "M1 = antijoin_op dn' proj bfs"
      using s1 Cmp by (simp add: dn'_def bfs_def Let_def)
    have dnsame: "final_dn dn (a # is) = final_dn dn' is" unfolding Cmp dn'_def by simp
    have NA: "{(u, j). Val (1::2) j u \<in> set (a # is)} = {(u, j). Val 1 j u \<in> set is}"
      unfolding Cmp by auto
    have NB: "{(u, j). Val (2::2) j u \<in> set (a # is)} = {(u, j). Val 2 j u \<in> set is}"
      unfolding Cmp by auto
    have k1: "k \<noteq> 2 \<Longrightarrow> k = 1" using exhaust_2'[of k] by simp
    have s1set: "buf_set bfs 1
               = (if k = 2 then {(u, j) \<in> buf_set bufs 1. j \<notin> {lo ..< hi}} else buf_set bufs 1)"
      unfolding bfs_def using k1 by (simp add: buf_set_clear_range)
    have s2set: "buf_set bfs 2
               = (if k = 2 then buf_set bufs 2 else {(u, j) \<in> buf_set bufs 2. j \<notin> {lo ..< hi}})"
      unfolding bfs_def using k1 by (simp add: buf_set_clear_range)
    have dn'1: "set_of (dn' 1) = (if k = 2 then set_of (dn 1) else set_of (dn 1) \<union> {lo ..< hi})"
      unfolding dn'_def using k1 by auto
    have dn'2: "set_of (dn' 2) = (if k = 2 then set_of (dn 2) \<union> {lo ..< hi} else set_of (dn 2))"
      unfolding dn'_def using k1 by auto
    have h2: "buf_set bfs 1 \<subseteq> {(u, j). \<not> covered (dn' 2) j}"
      unfolding s1set using H2 dn'2 unfolding covered_def by auto
    have h4: "ANTIJOIN proj (buf_set bfs 1) (buf_set bfs 2) = buf_set bfs 1"
      unfolding s1set s2set using H4 unfolding ANTIJOIN_alt by auto
    from Cons.hyps[OF vo h2 h4 s2[unfolded M1]]
    have ih: "{(u, j). oVal j u \<in> set o2}
      = {(u, j) \<in> ANTIJOIN proj (buf_set bfs 1 \<union> {(u, j). Val 1 j u \<in> set is})
                            (buf_set bfs 2 \<union> {(u, j). Val 2 j u \<in> set is}).
           covered (final_dn dn' is 2) j}" .
    text \<open>Everything the claim releases is covered at the end, and nothing that is released could
      still be killed: a claimed range admits no further input on the claiming channel.\<close>
    have cvd: "j \<in> {lo ..< hi} \<Longrightarrow> covered (final_dn dn' is k) j" for j
      using final_dn_mono[of dn' k "is"] unfolding covered_def dn'_def by auto
    text \<open>Specialised per channel: stated on the VARIABLE \<open>k\<close> the fact is useless to
      \<open>auto\<close>, which cannot see that \<open>k\<close> is the channel the branch is about.\<close>
    have cvdA: "j \<in> {lo ..< hi} \<Longrightarrow> k \<noteq> 2 \<Longrightarrow> covered (final_dn dn' is 1) j" for j
      using cvd k1 by auto
    have cvdB: "j \<in> {lo ..< hi} \<Longrightarrow> k = 2 \<Longrightarrow> covered (final_dn dn' is 2) j" for j
      using cvd by auto
    have nofreshB: "k = 2 \<Longrightarrow> j \<in> {lo ..< hi} \<Longrightarrow> (u, j) \<notin> {(u, j). Val (2::2) j u \<in> set is}"
      for u j
      using valid_inputs_Val_uncovered[OF vo, of 2 j u] unfolding covered_def dn'_def by auto
    have nofreshA: "k \<noteq> 2 \<Longrightarrow> j \<in> {lo ..< hi} \<Longrightarrow> (u, j) \<notin> {(u, j). Val (1::2) j u \<in> set is}"
      for u j
      using valid_inputs_Val_uncovered[OF vo, of 1 j u] k1 unfolding covered_def dn'_def by auto
    show ?thesis
    proof (cases "k = 2")
      case True
      have o1: "{(u, j). oVal j u \<in> set o1}
              = ANTIJOIN proj {(u, j) \<in> buf_set bufs 1. j \<in> {lo ..< hi}} (buf_set bufs 2)"
        using s1 Cmp True antijoin_out_Cmp_beta[of dn proj bufs lo hi] by simp
      show ?thesis unfolding split dnsame NA NB o1 ih
        using True cvdA cvdB nofreshB H2 by (auto simp: s1set s2set ANTIJOIN_alt)
    next
      case False
      have o1: "{(u, j). oVal j u \<in> set o1} = {}"
        using s1 Cmp False k1 antijoin_out_Cmp_alpha[of dn proj bufs lo hi] by simp
      show ?thesis unfolding split dnsame NA NB o1 ih
        using False cvdA cvdB nofreshA h4D k1 by (auto simp: s1set s2set ANTIJOIN_alt)
    qed
  qed
qed

section \<open>The buffers after a batch\<close>

text \<open>The batch counterpart of the buffer equations, and the last piece the assembly needs: after
  a batch the operator is again an \<^const>\<open>antijoin_op\<close> over the completed sets the batch leaves
  behind, its ALPHA buffer is the anti-join of everything seen against everything seen, cut to the
  time-points beta has still not decided, and its BETA buffer is everything seen, cut to the
  time-points ALPHA has still not decided.  The two cuts are exactly what the two collections
  achieve, and the three hypotheses on the incoming buffers say they already hold -- which is what
  \<open>wf_antijoin\<close> supplies.

  The anti-join on the right is over the WHOLE batch, while the operator filters an arriving alpha
  against only the betas seen SO FAR.  The two agree because a beta arriving later removes the
  alpha when it arrives, and a beta that arrived earlier but was collected sat at an alpha-complete
  time-point, where freshness forbids any alpha from arriving at all.\<close>

lemma antijoin_op_state_steps:
  "valid_inputs dn attrs is \<Longrightarrow>
   buf_set bufs 1 \<subseteq> {(u, j). \<not> covered (dn 2) j} \<Longrightarrow>
   buf_set bufs 2 \<subseteq> {(u, j). \<not> covered (dn 1) j} \<Longrightarrow>
   ANTIJOIN proj (buf_set bufs 1) (buf_set bufs 2) = buf_set bufs 1 \<Longrightarrow>
   steps (antijoin_op dn proj bufs) is = (out, M) \<Longrightarrow>
   (\<exists>bufs'. M = antijoin_op (final_dn dn is) proj bufs' \<and>
      buf_set bufs' 1
        = {(u, j) \<in> ANTIJOIN proj (buf_set bufs 1 \<union> {(u, j). Val 1 j u \<in> set is})
                              (buf_set bufs 2 \<union> {(u, j). Val 2 j u \<in> set is}).
             \<not> covered (final_dn dn is 2) j} \<and>
      buf_set bufs' 2
        = {(u, j) \<in> buf_set bufs 2 \<union> {(u, j). Val 2 j u \<in> set is}.
             \<not> covered (final_dn dn is 1) j})"
proof (induct "is" arbitrary: dn bufs out M)
  case Nil
  from Nil.prems(5) have M: "M = antijoin_op dn proj bufs" by simp
  have b1: "{(u, j) \<in> ANTIJOIN proj (buf_set bufs 1 \<union> {}) (buf_set bufs 2 \<union> {}).
               \<not> covered (dn 2) j} = buf_set bufs 1"
    using Nil.prems(2,4) by auto
  have b2: "{(u, j) \<in> buf_set bufs 2 \<union> {}. \<not> covered (dn 1) j} = buf_set bufs 2"
    using Nil.prems(3) by auto
  show ?case unfolding M by (intro exI[of _ bufs]) (use b1 b2 in simp)
next
  case (Cons a "is")
  obtain o1 M1 where s1: "step (antijoin_op dn proj bufs) a = (o1, M1)" by fastforce
  obtain o2 M2 where s2: "steps M1 is = (o2, M2)" by fastforce
  from Cons.prems(5) s1 s2 have MM: "M = M2" by (simp add: steps_Cons)
  note H2 = Cons.prems(2) and H3 = Cons.prems(3) and H4 = Cons.prems(4)
  text \<open>The anti-join invariant in the form the case analysis consumes it: no buffered alpha is
    killed by a buffered beta.\<close>
  have h4D: "(u, j) \<in> buf_set bufs 1 \<Longrightarrow> (proj u, j) \<notin> buf_set bufs 2" for u j
    using H4 unfolding ANTIJOIN_alt by blast
  show ?case
  proof (cases a)
    case (Val k i v)
    from Cons.prems(1) Val have nc: "\<not> covered (dn k) i"
      and vo: "valid_inputs dn attrs is" by simp_all
    have dnsame: "final_dn dn (a # is) = final_dn dn is" unfolding Val by simp
    show ?thesis
    proof (cases "k = 1")
      case True
      note k1 = True
      have NB: "{(u, j). Val (2::2) j u \<in> set (a # is)} = {(u, j). Val 2 j u \<in> set is}"
        unfolding Val k1 by auto
      have NA: "{(u, j). Val (1::2) j u \<in> set (a # is)}
              = insert (v, i) {(u, j). Val 1 j u \<in> set is}"
        unfolding Val k1 by auto
      show ?thesis
      proof (cases "covered (dn 2) i")
        case True
        text \<open>Beta has decided the time-point, so the tuple is answered and nothing is buffered;
          the final cut drops it because completed sets only grow.\<close>
        hence M1: "M1 = antijoin_op dn proj bufs" using s1 Val k1 by simp
        from Cons.hyps[OF vo H2 H3 H4 s2[unfolded M1]]
        obtain bufs' where B: "M2 = antijoin_op (final_dn dn is) proj bufs'"
          and E1: "buf_set bufs' 1
                 = {(u, j) \<in> ANTIJOIN proj (buf_set bufs 1 \<union> {(u, j). Val 1 j u \<in> set is})
                                       (buf_set bufs 2 \<union> {(u, j). Val 2 j u \<in> set is}).
                      \<not> covered (final_dn dn is 2) j}"
          and E2: "buf_set bufs' 2
                 = {(u, j) \<in> buf_set bufs 2 \<union> {(u, j). Val 2 j u \<in> set is}.
                      \<not> covered (final_dn dn is 1) j}" by blast
        have cov': "covered (final_dn dn is 2) i"
          using True final_dn_mono[of dn 2 "is"] unfolding covered_def by blast
        show ?thesis unfolding MM dnsame NA NB
          by (intro exI[of _ bufs']) (use B E1 E2 cov' in \<open>auto simp: ANTIJOIN_alt\<close>)
      next
        case False
        text \<open>Beta has not decided the time-point, so the tuple is buffered -- unless a beta
          already in the buffer kills it, in which case the anti-join on the right kills it too.\<close>
        define bufs1 where
          "bufs1 = (if proj v \<in> set (buf_at bufs 2 i) then bufs else buf_add 1 i v bufs)"
        have M1: "M1 = antijoin_op dn proj bufs1"
          using s1 Val k1 False unfolding bufs1_def by simp
        have s1set: "buf_set bufs1 1
                   = (if (proj v, i) \<in> buf_set bufs 2 then buf_set bufs 1
                      else insert (v, i) (buf_set bufs 1))"
          unfolding bufs1_def by (simp add: buf_set_add_same buf_at_mem)
        have s2set: "buf_set bufs1 2 = buf_set bufs 2"
          unfolding bufs1_def by (simp add: buf_set_add_other)
        have h2: "buf_set bufs1 1 \<subseteq> {(u, j). \<not> covered (dn 2) j}"
          unfolding s1set using H2 False by auto
        have h3: "buf_set bufs1 2 \<subseteq> {(u, j). \<not> covered (dn 1) j}"
          unfolding s2set by (rule H3)
        have h4: "ANTIJOIN proj (buf_set bufs1 1) (buf_set bufs1 2) = buf_set bufs1 1"
          unfolding s1set s2set using H4 unfolding ANTIJOIN_alt by auto
        from Cons.hyps[OF vo h2 h3 h4 s2[unfolded M1]]
        obtain bufs' where B: "M2 = antijoin_op (final_dn dn is) proj bufs'"
          and E1: "buf_set bufs' 1
                 = {(u, j) \<in> ANTIJOIN proj (buf_set bufs1 1 \<union> {(u, j). Val 1 j u \<in> set is})
                                       (buf_set bufs1 2 \<union> {(u, j). Val 2 j u \<in> set is}).
                      \<not> covered (final_dn dn is 2) j}"
          and E2: "buf_set bufs' 2
                 = {(u, j) \<in> buf_set bufs1 2 \<union> {(u, j). Val 2 j u \<in> set is}.
                      \<not> covered (final_dn dn is 1) j}" by blast
        show ?thesis unfolding MM dnsame NA NB
          by (intro exI[of _ bufs'])
             (use B E1 E2 in \<open>auto simp: s1set s2set ANTIJOIN_alt split: if_splits\<close>)
      qed
    next
      case False
      hence k2: "k = 2" using exhaust_2'[of k] by simp
      text \<open>A beta FACT filters the alpha buffer at its time-point and is itself buffered only
        where alpha is still undecided.  Where alpha IS decided no alpha can arrive any more, so
        dropping the beta is invisible to the anti-join.\<close>
      have NA: "{(u, j). Val (1::2) j u \<in> set (a # is)} = {(u, j). Val 1 j u \<in> set is}"
        unfolding Val k2 by auto
      have NB: "{(u, j). Val (2::2) j u \<in> set (a # is)}
              = insert (v, i) {(u, j). Val 2 j u \<in> set is}"
        unfolding Val k2 by auto
      define bufs1 where
        "bufs1 = ((if covered (dn 1) i then bufs else buf_add 2 i v bufs)
                    (1 := (bufs 1)(i \<mapsto> [v' \<leftarrow> buf_at bufs 1 i. proj v' \<noteq> v])))"
      have M1: "M1 = antijoin_op dn proj bufs1"
        using s1 Val k2 unfolding bufs1_def by simp
      have s1set: "buf_set bufs1 1 = {(u, j) \<in> buf_set bufs 1. j = i \<longrightarrow> proj u \<noteq> v}"
        unfolding bufs1_def by (rule buf_set_beta_filter1)
      have s2set: "buf_set bufs1 2
                 = (if covered (dn 1) i then buf_set bufs 2 else insert (v, i) (buf_set bufs 2))"
        unfolding bufs1_def buf_set_beta_filter2 by (simp add: buf_set_add_same)
      have h2: "buf_set bufs1 1 \<subseteq> {(u, j). \<not> covered (dn 2) j}"
        unfolding s1set using H2 by auto
      have h3: "buf_set bufs1 2 \<subseteq> {(u, j). \<not> covered (dn 1) j}"
        unfolding s2set using H3 nc k2 by auto
      have h4: "ANTIJOIN proj (buf_set bufs1 1) (buf_set bufs1 2) = buf_set bufs1 1"
        unfolding s1set s2set using H4 unfolding ANTIJOIN_alt by auto
      from Cons.hyps[OF vo h2 h3 h4 s2[unfolded M1]]
      obtain bufs' where B: "M2 = antijoin_op (final_dn dn is) proj bufs'"
        and E1: "buf_set bufs' 1
               = {(u, j) \<in> ANTIJOIN proj (buf_set bufs1 1 \<union> {(u, j). Val 1 j u \<in> set is})
                                     (buf_set bufs1 2 \<union> {(u, j). Val 2 j u \<in> set is}).
                    \<not> covered (final_dn dn is 2) j}"
        and E2: "buf_set bufs' 2
               = {(u, j) \<in> buf_set bufs1 2 \<union> {(u, j). Val 2 j u \<in> set is}.
                    \<not> covered (final_dn dn is 1) j}" by blast
      text \<open>The one place freshness is needed: if the beta was dropped because alpha is decided
        at its time-point, then no alpha arrives there later in the batch either.\<close>
      have noalpha: "covered (dn 1) i \<Longrightarrow> (u, i) \<notin> {(u, j). Val (1::2) j u \<in> set is}" for u
        using valid_inputs_Val_uncovered[OF vo, of 1 i u] by auto
      have cov1: "covered (dn 1) i \<Longrightarrow> covered (final_dn dn is 1) i"
        using final_dn_mono[of dn 1 "is"] unfolding covered_def by blast
      show ?thesis unfolding MM dnsame NA NB
        by (intro exI[of _ bufs'])
           (use B E1 E2 noalpha cov1 in
              \<open>auto simp: s1set s2set ANTIJOIN_alt split: if_splits\<close>)
    qed
  next
    case (TS i t)
    have M1: "M1 = antijoin_op dn proj bufs" using s1 TS by simp
    from Cons.prems(1) TS have vo: "valid_inputs dn attrs is" by simp
    have dnsame: "final_dn dn (a # is) = final_dn dn is" unfolding TS by simp
    have NA: "{(u, j). Val (1::2) j u \<in> set (a # is)} = {(u, j). Val 1 j u \<in> set is}"
      unfolding TS by auto
    have NB: "{(u, j). Val (2::2) j u \<in> set (a # is)} = {(u, j). Val 2 j u \<in> set is}"
      unfolding TS by auto
    from Cons.hyps[OF vo H2 H3 H4 s2[unfolded M1]] show ?thesis
      unfolding MM dnsame NA NB by blast
  next
    case (Cmp k lo hi)
    define dn' where "dn' = dn(k := tps_insert_range lo hi (dn k))"
    from Cons.prems(1) Cmp have vo: "valid_inputs dn' attrs is" by (simp add: dn'_def)
    define bfs where
      "bfs = (if k = 2 then buf_clear_range 1 lo hi bufs else buf_clear_range 2 lo hi bufs)"
    have M1: "M1 = antijoin_op dn' proj bfs"
      using s1 Cmp by (simp add: dn'_def bfs_def Let_def)
    have dnsame: "final_dn dn (a # is) = final_dn dn' is" unfolding Cmp dn'_def by simp
    have NA: "{(u, j). Val (1::2) j u \<in> set (a # is)} = {(u, j). Val 1 j u \<in> set is}"
      unfolding Cmp by auto
    have NB: "{(u, j). Val (2::2) j u \<in> set (a # is)} = {(u, j). Val 2 j u \<in> set is}"
      unfolding Cmp by auto
    have k1: "k \<noteq> 2 \<Longrightarrow> k = 1" using exhaust_2'[of k] by simp
    have s1set: "buf_set bfs 1
               = (if k = 2 then {(u, j) \<in> buf_set bufs 1. j \<notin> {lo ..< hi}} else buf_set bufs 1)"
      unfolding bfs_def using k1 by (simp add: buf_set_clear_range)
    have s2set: "buf_set bfs 2
               = (if k = 2 then buf_set bufs 2 else {(u, j) \<in> buf_set bufs 2. j \<notin> {lo ..< hi}})"
      unfolding bfs_def using k1 by (simp add: buf_set_clear_range)
    have dn'1: "set_of (dn' 1) = (if k = 2 then set_of (dn 1) else set_of (dn 1) \<union> {lo ..< hi})"
      unfolding dn'_def using k1 by auto
    have dn'2: "set_of (dn' 2) = (if k = 2 then set_of (dn 2) \<union> {lo ..< hi} else set_of (dn 2))"
      unfolding dn'_def using k1 by auto
    have h2: "buf_set bfs 1 \<subseteq> {(u, j). \<not> covered (dn' 2) j}"
      unfolding s1set using H2 dn'2 unfolding covered_def by auto
    have h3: "buf_set bfs 2 \<subseteq> {(u, j). \<not> covered (dn' 1) j}"
      unfolding s2set using H3 dn'1 unfolding covered_def by auto
    have h4: "ANTIJOIN proj (buf_set bfs 1) (buf_set bfs 2) = buf_set bfs 1"
      unfolding s1set s2set using H4 unfolding ANTIJOIN_alt by auto
    from Cons.hyps[OF vo h2 h3 h4 s2[unfolded M1]]
    obtain bufs' where B: "M2 = antijoin_op (final_dn dn' is) proj bufs'"
      and E1: "buf_set bufs' 1
             = {(u, j) \<in> ANTIJOIN proj (buf_set bfs 1 \<union> {(u, j). Val 1 j u \<in> set is})
                                   (buf_set bfs 2 \<union> {(u, j). Val 2 j u \<in> set is}).
                  \<not> covered (final_dn dn' is 2) j}"
      and E2: "buf_set bufs' 2
             = {(u, j) \<in> buf_set bfs 2 \<union> {(u, j). Val 2 j u \<in> set is}.
                  \<not> covered (final_dn dn' is 1) j}" by blast
    text \<open>A claimed range is covered at the end, so everything the collection dropped is dropped
      by the final cut too.  On an ALPHA claim the collection removes betas, and nothing they could
      have killed survives: buffered alphas were already anti-joined, and no NEW alpha can arrive
      in a range alpha has just declared complete.\<close>
    have cvd: "j \<in> {lo ..< hi} \<Longrightarrow> covered (final_dn dn' is k) j" for j
      using final_dn_mono[of dn' k "is"] unfolding covered_def dn'_def by auto
    text \<open>Specialised per channel: stated on the VARIABLE \<open>k\<close> the fact is useless to
      \<open>auto\<close>, which cannot see that \<open>k\<close> is the channel the branch is about.\<close>
    have cvdA: "j \<in> {lo ..< hi} \<Longrightarrow> k \<noteq> 2 \<Longrightarrow> covered (final_dn dn' is 1) j" for j
      using cvd k1 by auto
    have cvdB: "j \<in> {lo ..< hi} \<Longrightarrow> k = 2 \<Longrightarrow> covered (final_dn dn' is 2) j" for j
      using cvd by auto
    have nofresh: "k \<noteq> 2 \<Longrightarrow> j \<in> {lo ..< hi} \<Longrightarrow> (u, j) \<notin> {(u, j). Val (1::2) j u \<in> set is}"
      for u j
      using valid_inputs_Val_uncovered[OF vo, of 1 j u] k1 unfolding covered_def dn'_def by auto
    show ?thesis unfolding MM dnsame NA NB
      by (intro exI[of _ bufs'])
         (use B E1 E2 cvdA cvdB nofresh h4D in
            \<open>auto simp: s1set s2set ANTIJOIN_alt split: if_splits\<close>)
  qed
qed

text \<open>Well-formedness in the prefix development's shape (\<open>wf_antijoin\<close>): the per-channel
  completed sets, the projection agreement, the free-variable containment, and both buffer contents.
  The alpha buffer is the PENDING set (tuples at time-points beta has not decided), and the beta
  buffer holds the betas at time-points alpha has not decided; both are exactly what the range GC
  leaves behind.  The channel arities are not state: \<^const>\<open>antijoin_op\<close> never reads
  them, so the step theorem states its input legality over the subformulas' free variables.\<close>

definition wf_antijoin ::
  "(Formula.name \<times> event_data list) rtrace \<Rightarrow> tra \<Rightarrow> tra \<Rightarrow> (2 \<Rightarrow> tpset) \<Rightarrow>
   (event_data list \<Rightarrow> event_data list) \<Rightarrow> event_data bufs \<Rightarrow> bool"
  where
  "wf_antijoin \<pi> \<alpha> \<beta> dn proj bufs \<longleftrightarrow>
     set_of (dn 1) = compl_set \<pi> \<alpha> \<and> set_of (dn 2) = compl_set \<pi> \<beta> \<and>
     proj = perm_tuple (fv_tra \<alpha>) (fv_tra \<beta>) \<and>
     FV_tra \<beta> \<subseteq> FV_tra \<alpha> \<and>
     buf_set bufs 1 = {(v, i) \<in> ANTIJOIN proj (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>).
                          i \<notin> compl_set \<pi> \<beta>} \<and>
     buf_set bufs 2 = {(v, i) \<in> oooverdicts \<pi> \<beta>. i \<notin> compl_set \<pi> \<alpha>}"

text \<open>Two immediate consequences of the invariant, in the form the assembly consumes them: the
  pending alphas are the undecided ones, and the released set at a decided time-point is the
  ANTIJOIN there.  Together with \<open>ANTIJOIN_alt\<close> they say the operator withholds a verdict
  for exactly one reason, namely that beta has not decided the time-point yet.\<close>


text \<open>The beta buffer is collected as well: once alpha is decided at a time-point no further
  alpha can arrive there, so the betas at that time-point can never be needed again.  This is the
  range-track form of the prefix development's \<open>\<not> (\<forall>w. (w, tp) \<in> dn\<^sub>\<alpha>)\<close>
  guard.  At a time-point alpha has NOT decided -- which is the only kind an arriving alpha can
  carry, by freshness -- the buffer still holds every beta.\<close>

lemma wf_antijoin_beta:
  assumes "wf_antijoin \<pi> \<alpha> \<beta> dn proj bufs"
  shows "buf_set bufs 2 = {(v, i) \<in> oooverdicts \<pi> \<beta>. i \<notin> compl_set \<pi> \<alpha>}"
  using assms unfolding wf_antijoin_def by simp


text \<open>The specification's verdict set at AntiJoin, in ANTIJOIN form.  This is the spec-level law
  \<open>oooverdicts_AntiJoin\<close> restated so the operator's output can be compared with it directly:
  the licensed tuples are the anti-join RESTRICTED to beta's completed set.\<close>

lemma oooverdicts_AntiJoin_restrict:
  assumes "FV_tra \<beta> \<subseteq> FV_tra \<alpha>"
  shows "oooverdicts \<pi> (AntiJoin \<alpha> \<beta>)
       = {(v, i) \<in> ANTIJOIN (perm_tuple (fv_tra \<alpha>) (fv_tra \<beta>)) (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>).
            i \<in> compl_set \<pi> \<beta>}"
  by (rule oooverdicts_AntiJoin[OF assms])

text \<open>The payoff, as the assembled statement: an alpha-tuple is licensed as soon as its OWN
  time-point is decided for beta.  Read against \<open>oooverdicts_AntiJoin_restrict\<close>, the
  operator's guard \<^const>\<open>covered\<close> is precisely the specification's membership condition, so the
  two agree time-point by time-point with no reference to any other time-point.  Under the prefix
  guard the same equation held only with \<open>i < min (wm \<alpha>) (wm \<beta>)\<close> on the right,
  which is what forced a straggler to block every later verdict.\<close>

theorem antijoin_op_licenses_pointwise:
  assumes inv: "wf_antijoin \<pi> \<alpha> \<beta> dn proj bufs"
      and dec: "covered (dn 2) i"
      and fresh: "\<not> covered (dn 1) i"
      and alpha: "(v, i) \<in> oooverdicts \<pi> \<alpha>"
  shows "{(u, j). oVal j u \<in> set (fst (step (antijoin_op dn proj bufs) (Val 1 i v)))}
       = {(u, j) \<in> oooverdicts \<pi> (AntiJoin \<alpha> \<beta>). (u, j) = (v, i)}"
proof -
  from inv have fv: "FV_tra \<beta> \<subseteq> FV_tra \<alpha>"
    and proj_eq: "proj = perm_tuple (fv_tra \<alpha>) (fv_tra \<beta>)"
    unfolding wf_antijoin_def by simp_all
  from inv fresh have inota: "i \<notin> compl_set \<pi> \<alpha>"
    unfolding wf_antijoin_def covered_def by simp
  have b2i: "((w, i) \<in> buf_set bufs 2) = ((w, i) \<in> oooverdicts \<pi> \<beta>)" for w
    using wf_antijoin_beta[OF inv] inota by simp
  from inv dec have icompl: "i \<in> compl_set \<pi> \<beta>"
    unfolding wf_antijoin_def covered_def by simp
  text \<open>The emitted set is the anti-join of the arriving tuple against the buffered betas; the
    buffer is collected only at alpha-complete time-points, and \<open>i\<close> is not one of those
    because the tuple is arriving there now.\<close>
  have out: "{(u, j). oVal j u \<in> set (fst (step (antijoin_op dn proj bufs) (Val 1 i v)))}
           = ANTIJOIN proj {(v, i)} (oooverdicts \<pi> \<beta>)"
    unfolding antijoin_out_alpha_decided[where dn = dn and proj = proj and bufs = bufs
                and i = i and v = v, OF dec] ANTIJOIN_alt
    using b2i by auto
  text \<open>The projection is rewritten in its own step: folded into one \<open>unfolding\<close> the
    equations rewrite simultaneously, and \<open>proj_eq\<close> would erase the very \<open>proj\<close>
    that \<open>out\<close> matches on.\<close>
  have rhs: "{(u, j) \<in> oooverdicts \<pi> (AntiJoin \<alpha> \<beta>). (u, j) = (v, i)}
           = {(u, j) \<in> ANTIJOIN proj (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>).
                j \<in> compl_set \<pi> \<beta> \<and> (u, j) = (v, i)}"
    unfolding oooverdicts_AntiJoin_restrict[OF fv] proj_eq by auto
  show ?thesis unfolding out rhs ANTIJOIN_alt using alpha icompl by auto
qed

text \<open>And the withheld case, which is the other half of the payoff: a verdict is withheld ONLY
  because beta has not decided that very time-point.  So the operator's latency is exactly the
  latency of the specification, per time-point.\<close>

theorem antijoin_op_withholds_only_undecided:
  assumes "\<not> covered (dn 2) i"
  shows "{(u, j). oVal j u \<in> set (fst (step (antijoin_op dn proj bufs) (Val 1 i v)))} = {}"
  by (rule antijoin_out_alpha_pending[where dn = dn and proj = proj and bufs = bufs
          and i = i and v = v, OF assms])


text \<open>The assembly, in the same shape as \<open>join_op_step_ok\<close>.  The verdict half is where
  AntiJoin differs from every other operator: the emitted set is compared against a specification
  that itself mentions \<^const>\<open>compl_set\<close>, so the batch's final completed set for beta is what
  licenses the delta.  Two freshness facts carry the argument: no beta may arrive at a time-point
  beta has completed, and no alpha verdict may appear at a time-point alpha has completed, which is
  what makes the collected beta buffer as good as the full verdict set.\<close>

theorem antijoin_op_step_ok:
  assumes wf: "wf_antijoin \<pi> \<alpha> \<beta> dn proj bufs"
      and steps: "steps (antijoin_op dn proj bufs) is = (out, M)"
      and legal: "valid_inputs dn (\<lambda>k. if k = (1::2) then fv_tra \<alpha> else fv_tra \<beta>) is"
      and merge1: "{(v, i). Val (1::2) i v \<in> set is} = oooverdicts \<pi>' \<alpha> - oooverdicts \<pi> \<alpha>"
      and merge2: "{(v, i). Val (2::2) i v \<in> set is} = oooverdicts \<pi>' \<beta> - oooverdicts \<pi> \<beta>"
      and fin1: "set_of (final_dn dn is 1) = compl_set \<pi>' \<alpha>"
      and fin2: "set_of (final_dn dn is 2) = compl_set \<pi>' \<beta>"
      and mono1: "oooverdicts \<pi> \<alpha> \<subseteq> oooverdicts \<pi>' \<alpha>"
      and mono2: "oooverdicts \<pi> \<beta> \<subseteq> oooverdicts \<pi>' \<beta>"
      and fvA: "fv_tra (AntiJoin \<alpha> \<beta>) = fv_tra \<alpha>"
  shows "step_ok \<pi> \<pi>' out (AntiJoin \<alpha> \<beta>)"
proof -
  from wf have d1: "set_of (dn 1) = compl_set \<pi> \<alpha>" and d2: "set_of (dn 2) = compl_set \<pi> \<beta>"
    and proj_eq: "proj = perm_tuple (fv_tra \<alpha>) (fv_tra \<beta>)"
    and fv: "FV_tra \<beta> \<subseteq> FV_tra \<alpha>"
    and b1: "buf_set bufs 1 = {(v, i) \<in> ANTIJOIN proj (oooverdicts \<pi> \<alpha>) (oooverdicts \<pi> \<beta>).
                                 i \<notin> compl_set \<pi> \<beta>}"
    and b2: "buf_set bufs 2 = {(v, i) \<in> oooverdicts \<pi> \<beta>. i \<notin> compl_set \<pi> \<alpha>}"
    unfolding wf_antijoin_def by auto
  define attrs :: "2 \<Rightarrow> nat list" where "attrs = (\<lambda>k. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>)"
  have a1: "attrs 1 = fv_tra \<alpha>" unfolding attrs_def by simp
  note legal = legal[folded attrs_def]
  have h2: "buf_set bufs 1 \<subseteq> {(u, j). \<not> covered (dn 2) j}"
    unfolding b1 covered_def d2 by auto
  have h4: "ANTIJOIN proj (buf_set bufs 1) (buf_set bufs 2) = buf_set bufs 1"
    unfolding b1 b2 ANTIJOIN_alt by auto
  have raw: "{(v, i). oVal i v \<in> set out}
           = {(u, j) \<in> ANTIJOIN proj (buf_set bufs 1 \<union> {(u, j). Val 1 j u \<in> set is})
                                 (buf_set bufs 2 \<union> {(u, j). Val 2 j u \<in> set is}).
                covered (final_dn dn is 2) j}"
    by (rule antijoin_op_verdict_steps[OF legal h2 h4 steps])
  text \<open>A NEW alpha verdict cannot land at a time-point alpha has already completed.  This is what
    lets the collected beta buffer stand in for the whole of beta's verdict set: where a beta was
    dropped, no alpha it could have killed can still turn up.\<close>
  have freshA: "j \<notin> compl_set \<pi> \<alpha>" if "(u, j) \<in> oooverdicts \<pi>' \<alpha> - oooverdicts \<pi> \<alpha>" for u j
  proof -
    from that merge1 have "Val (1::2) j u \<in> set is" by auto
    from valid_inputs_Val_uncovered[OF legal this] show ?thesis
      unfolding covered_def d1 .
  qed
  have spec: "oooverdicts \<pi>\<^sub>0 (AntiJoin \<alpha> \<beta>)
            = {(v, i) \<in> ANTIJOIN proj (oooverdicts \<pi>\<^sub>0 \<alpha>) (oooverdicts \<pi>\<^sub>0 \<beta>).
                 i \<in> compl_set \<pi>\<^sub>0 \<beta>}" for \<pi>\<^sub>0
    unfolding proj_eq by (rule oooverdicts_AntiJoin[OF fv])
  have lb1: "length v = length (attrs 1) \<and> i \<notin> set_of (dn 2)" if "(v, i) \<in> buf_set bufs 1"
    for v i
  proof -
    from that b1 have inv: "(v, i) \<in> oooverdicts \<pi> \<alpha>" and nc: "i \<notin> compl_set \<pi> \<beta>"
      unfolding ANTIJOIN_alt by auto
    from inv have "length v = length (fv_tra \<alpha>)" by (rule oooverdicts_length)
    thus ?thesis using a1 nc d2 by simp
  qed
  have ajlegal: "valid_outputs (set_of (dn 1) \<inter> set_of (dn 2)) (length (attrs 1)) out"
    by (rule antijoin_op_legal_steps[OF legal _ steps]) (use lb1 in blast)
  show ?thesis unfolding step_ok_def
  proof (intro conjI)
    show "{(v, i). oVal i v \<in> set out}
        = oooverdicts \<pi>' (AntiJoin \<alpha> \<beta>) - oooverdicts \<pi> (AntiJoin \<alpha> \<beta>)"
      unfolding raw spec[of \<pi>'] spec[of \<pi>] b1 b2 merge1 merge2 covered_def fin2 ANTIJOIN_alt
      using mono1 mono2 freshA by auto
    show "announced out = compl_set \<pi>' (AntiJoin \<alpha> \<beta>) - compl_set \<pi> (AntiJoin \<alpha> \<beta>)"
    proof -
      have tele: "announced out \<union> (set_of (dn 1) \<inter> set_of (dn 2))
                = set_of (final_dn dn is 1) \<inter> set_of (final_dn dn is 2)"
        by (rule antijoin_op_announced_steps[OF steps])
      have disj: "announced out \<inter> (set_of (dn 1) \<inter> set_of (dn 2)) = {}"
        using announced_fresh[OF ajlegal] by blast
      from tele disj show ?thesis unfolding d1 d2 fin1 fin2 by auto
    qed
    show "valid_outputs (compl_set \<pi> (AntiJoin \<alpha> \<beta>))
            (length (fv_tra (AntiJoin \<alpha> \<beta>))) out"
      using ajlegal unfolding d1 d2 fvA a1 by simp
  qed
qed

end
