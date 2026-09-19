theory ClaimGeneric
  imports ClaimInterface
begin

section \<open>Generic message types (phase two)\<close>

text \<open>The stations cannot be written against an arbitrary settledness language while the MESSAGE
  types still name a particular one.  @{typ croutput} mentions @{typ asel} in its advance
  constructor, and so do the node input and the pin type, so every station signature is pinned to
  the tuple selectors no matter how parametric the algebra underneath is.

  This theory introduces the same four types with the selector abstracted, alongside the concrete
  ones rather than in place of them, so that the migration of the stations can proceed one at a
  time and the existing development stays green throughout.  One type parameter suffices for all
  four, because a fact selector is a name selector paired with a tuple selector, so abstracting
  the tuple layer abstracts the fact layer with it.

  The erasures are what force these into the locale.  @{term grout_of} has to send an advance to
  the SET it denotes, which is @{const selector.claimd}, and the key type of that denotation has
  to be a tuple, so they live in @{locale settled_core} rather than at theory level.\<close>

datatype 's gfsel = GFSel nsel 's

datatype 's gcroutput =
    GoVal tp "event_data list"
  | GoAdv "('s \<times> region) list"

datatype ('k, 's) gcrinput =
    GrVal 'k tp "event_data list"
  | GrAdv 'k "('s \<times> region) list"
  | GrTS tp ts

datatype 's gcpin =
    GVal Formula.name tp "event_data list"
  | GAdv "('s gfsel \<times> region) list"
  | GTS tp ts

subsection \<open>A selector-independent fact about matching and substitution\<close>

text \<open>The Pred station has to line its emitted claim up with the reference operator's output,
  which is phrased through @{const Monitor.match}.  That step involves no settledness language at
  all, so it is proved once here for an arbitrary set of facts and reused.\<close>

lemma pred_match_tsubst:
  assumes wf: "\<forall>tm \<in> set ts. Formula.is_Const tm \<or> Formula.is_Var tm"
  shows "(length t = length (fv_tra (Pred p ts))
            \<and> ((p, tsubst (fv_tra (Pred p ts)) ts t), i) \<in> FC)
         \<longleftrightarrow> (\<exists>w f. ((p, w), i) \<in> FC \<and> Monitor.match ts w = Some f
               \<and> t = map (the \<circ> f) (fv_tra (Pred p ts)))"
proof -
  let ?xs = "fv_tra (Pred p ts)"
  have wfd: "\<forall>tm \<in> set ts. Formula.is_Var tm \<or> Formula.is_Const tm" using wf by blast
  have fvs: "\<And>x. Formula.Var x \<in> set ts \<Longrightarrow> x \<in> set ?xs"
    unfolding set_fv_tra_Pred by force
  have fvn: "FV_tra (Pred STR '''' ts) = set ?xs" by simp
  show ?thesis
  proof
    assume a: "length t = length ?xs \<and> ((p, tsubst ?xs ts t), i) \<in> FC"
    hence lt: "length t = length ?xs" and mem: "((p, tsubst ?xs ts t), i) \<in> FC"
      by simp_all
    define f0 where "f0 = (\<lambda>x. if x \<in> set ?xs then Some (t ! index ?xs x) else None)"
    have dom0: "dom f0 = set ?xs" unfolding f0_def dom_def by auto
    have vx0: "the (f0 x) = t ! index ?xs x" if "Formula.Var x \<in> set ts" for x
      using fvs[OF that] by (simp add: f0_def)
    have ev0: "map (eval_trm f0) ts = tsubst ?xs ts t"
      by (rule tsubst_eval_gen[OF wf vx0])
    have mne: "Monitor.match ts (tsubst ?xs ts t) \<noteq> None"
    proof
      assume n: "Monitor.match ts (tsubst ?xs ts t) = None"
      from match_NoneD[OF n wfd]
      consider "length ts \<noteq> length (tsubst ?xs ts t)"
        | "\<forall>f. FV_tra (Pred STR '''' ts) \<subseteq> dom f \<longrightarrow> map (eval_trm f) ts \<noteq> tsubst ?xs ts t"
        by blast
      thus False
      proof cases
        case 1 thus False by simp
      next
        case 2
        have "FV_tra (Pred STR '''' ts) \<subseteq> dom f0" unfolding fvn dom0 by simp
        thus False using 2 ev0 by blast
      qed
    qed
    then obtain f where mf: "Monitor.match ts (tsubst ?xs ts t) = Some f" by blast
    have evf: "map (eval_trm f) ts = tsubst ?xs ts t"
      using match_SomeD[OF mf wfd] by simp
    have tf: "map (the \<circ> f) ?xs = t"
    proof (rule nth_equalityI)
      show "length (map (the \<circ> f) ?xs) = length t" using lt by simp
      fix q assume "q < length (map (the \<circ> f) ?xs)"
      hence q: "q < length ?xs" by simp
      have xm: "?xs ! q \<in> set ?xs" using q by (rule nth_mem)
      have vm: "Formula.Var (?xs ! q) \<in> set ts" by (rule fv_Var_mem[OF wf xm])
      then obtain p' where p': "p' < length ts" and tsp: "ts ! p' = Formula.Var (?xs ! q)"
        by (auto simp: in_set_conv_nth)
      have "map (eval_trm f) ts ! p' = tsubst ?xs ts t ! p'" using evf by simp
      hence "the (f (?xs ! q)) = t ! index ?xs (?xs ! q)"
        using p' tsp by (simp add: tsubst_nth)
      thus "map (the \<circ> f) ?xs ! q = t ! q"
        using q index_nth_id[OF distinct_fv_tra q] by simp
    qed
    show "\<exists>w f. ((p, w), i) \<in> FC \<and> Monitor.match ts w = Some f
            \<and> t = map (the \<circ> f) ?xs"
      using mem mf tf by (intro exI[of _ "tsubst ?xs ts t"]) auto
  next
    assume "\<exists>w f. ((p, w), i) \<in> FC \<and> Monitor.match ts w = Some f
              \<and> t = map (the \<circ> f) ?xs"
    then obtain w f where memw: "((p, w), i) \<in> FC"
      and mf: "Monitor.match ts w = Some f" and te: "t = map (the \<circ> f) ?xs" by blast
    have evf: "map (eval_trm f) ts = w" using match_SomeD[OF mf wfd] by simp
    have lt: "length t = length ?xs" using te by simp
    have vxf: "the (f x) = t ! index ?xs x" if v: "Formula.Var x \<in> set ts" for x
    proof -
      have x: "x \<in> set ?xs" by (rule fvs[OF v])
      have il: "index ?xs x < length ?xs" using x by (simp add: index_less_size_conv)
      have "t ! index ?xs x = the (f (?xs ! index ?xs x))" using te il by simp
      thus ?thesis using x by simp
    qed
    have "map (eval_trm f) ts = tsubst ?xs ts t" by (rule tsubst_eval_gen[OF wf vxf])
    hence "w = tsubst ?xs ts t" using evf by simp
    thus "length t = length ?xs \<and> ((p, tsubst ?xs ts t), i) \<in> FC"
      using memw lt by simp
  qed
qed

subsection \<open>Verdict-only outputs\<close>

text \<open>Two stations relay a batch of reference verdicts rather than building them, and need to
  inject @{typ "event_data routput"} back into the claim output type.  The injection is total
  only because those batches carry no advances, which the two destruction rules below record.\<close>

primrec gco_val :: "event_data routput \<Rightarrow> 's gcroutput" where
  "gco_val (routput.Val i v) = GoVal i v"
| "gco_val (routput.Adv A) = GoAdv []"

lemma gco_val_GoAdvD1: "GoAdv c = gco_val x \<Longrightarrow> c = []"
  by (cases x) auto

lemma gco_val_GoAdvD2: "gco_val x = GoAdv c \<Longrightarrow> c = []"
  by (cases x) auto

context settled_core
begin

subsection \<open>The fact layer, built from the tuple layer\<close>

text \<open>A fact selector names a set of facts, and it is exactly a name selector together with a
  tuple selector.  Only the DENOTATION is needed here, since the pin erasure hands the reference
  monitor a set; the fact layer's own algebra is not required at this level.\<close>

primrec gfdenot :: "'s gfsel \<Rightarrow> (Formula.name \<times> event_data list) set" where
  "gfdenot (GFSel ns s) = {(p, t). p \<in> ndenot ns \<and> t \<in> sdenot s}"

definition gfclaimd ::
  "('s gfsel \<times> region) list \<Rightarrow> ((Formula.name \<times> event_data list) \<times> nat) set" where
  "gfclaimd c = {(x, i). \<exists>p \<in> set c. x \<in> gfdenot (fst p) \<and> i \<in> rdenot (snd p)}"

lemma gfclaimd_Nil [simp]: "gfclaimd [] = {}"
  by (simp add: gfclaimd_def)

lemma gfclaimd_append:
  "gfclaimd (c @ d) = gfclaimd c \<union> gfclaimd d"
  by (auto simp: gfclaimd_def)

subsection \<open>The erasures\<close>

primrec grout_of :: "'s gcroutput \<Rightarrow> event_data routput" where
  "grout_of (GoVal i u) = routput.Val i u"
| "grout_of (GoAdv c) = routput.Adv (claimd c)"

primrec grin_of :: "('k, 's) gcrinput \<Rightarrow> ('k, event_data) rinput" where
  "grin_of (GrVal k i v) = rinput.Val k i v"
| "grin_of (GrAdv k c) = rinput.Adv k (claimd c)"
| "grin_of (GrTS i t) = rinput.TS i t"

primrec gpin_of :: "'s gcpin \<Rightarrow> event_data rpin" where
  "gpin_of (GVal p i v) = rpin.Val p i v"
| "gpin_of (GAdv c) = rpin.Adv (gfclaimd c)"
| "gpin_of (GTS i t) = rpin.TS i t"

lemma GoVal_erase_mem:
  "routput.Val i v \<in> grout_of ` set out \<longleftrightarrow> GoVal i v \<in> set out"
proof
  assume "routput.Val i v \<in> grout_of ` set out"
  then obtain y where yin: "y \<in> set out" and ye: "grout_of y = routput.Val i v" by auto
  have "y = GoVal i v" using ye by (cases y) auto
  thus "GoVal i v \<in> set out" using yin by simp
next
  assume "GoVal i v \<in> set out"
  thus "routput.Val i v \<in> grout_of ` set out" by force
qed

subsection \<open>The station contract, abstractly\<close>

text \<open>The contract is unchanged in content: over every run whose messages satisfy the input
  predicate, the claim operator's outputs erase to the reference operator's outputs, and every
  advance it emits is arity-pure at the node's layout.  What changes is that it no longer mentions
  a particular settledness language.\<close>

definition gcsim ::
  "('ci \<Rightarrow> 'ri) \<Rightarrow> ('ci \<Rightarrow> bool) \<Rightarrow> nat
     \<Rightarrow> ('ci, 's gcroutput) op \<Rightarrow> ('ri, event_data routput) op \<Rightarrow> bool" where
  "gcsim ein P n C R \<longleftrightarrow> (\<forall>ms. (\<forall>m \<in> set ms. P m) \<longrightarrow>
       map grout_of (fst (steps C ms)) = fst (steps R (map ein ms))
     \<and> (\<forall>c. GoAdv c \<in> set (fst (steps C ms)) \<longrightarrow> tpure n c))"

lemma gcsimD_out:
  "gcsim ein P n C R \<Longrightarrow> \<forall>m \<in> set ms. P m \<Longrightarrow>
   map grout_of (fst (steps C ms)) = fst (steps R (map ein ms))"
  unfolding gcsim_def by blast

lemma gcsimD_pure:
  "gcsim ein P n C R \<Longrightarrow> \<forall>m \<in> set ms. P m \<Longrightarrow> GoAdv c \<in> set (fst (steps C ms))
     \<Longrightarrow> tpure n c"
  unfolding gcsim_def by blast

lemma gcsimI:
  assumes "\<And>ms. \<forall>m \<in> set ms. P m \<Longrightarrow>
             map grout_of (fst (steps C ms)) = fst (steps R (map ein ms))"
      and "\<And>ms c. \<forall>m \<in> set ms. P m \<Longrightarrow> GoAdv c \<in> set (fst (steps C ms))
             \<Longrightarrow> tpure n c"
  shows "gcsim ein P n C R"
  unfolding gcsim_def using assms by blast

text \<open>A weaker input predicate gives a stronger statement, which is what lets a station be proved
  once and used wherever the wiring supplies a more specific one.\<close>

lemma gcsim_weaken:
  "gcsim ein P n C R \<Longrightarrow> (\<And>m. Q m \<Longrightarrow> P m) \<Longrightarrow> gcsim ein Q n C R"
  unfolding gcsim_def by blast

subsection \<open>The input purity predicate\<close>

text \<open>The node-level predicate the wiring threads: an advance arriving on a channel is arity-pure
  at that channel's layout, and the other message kinds carry no claim.\<close>

primrec ginP :: "('k \<Rightarrow> nat) \<Rightarrow> ('k, 's) gcrinput \<Rightarrow> bool" where
  "ginP na (GrVal k i v) = True"
| "ginP na (GrAdv k c) = tpure (na k) c"
| "ginP na (GrTS i t) = True"

lemma ginP_tpure: "ginP na m \<Longrightarrow> (case m of GrAdv k c \<Rightarrow> tpure (na k) c | _ \<Rightarrow> True)"
  by (cases m) auto

subsection \<open>The first station, generically: Equality\<close>

text \<open>The high-water-mark operator, written against an arbitrary settledness language.  Its
  advance is one stripe, the arity top of the node's layout over the interval the horizon just
  crossed, which is why the core tier has to be able to name that top: the station needs a
  selector for "every tuple of this width", and no combination of singletons, complements and
  intersections produces one.\<close>

definition geq_batch_c ::
  "Formula.trm \<Rightarrow> Formula.trm \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 's gcroutput list" where
  "geq_batch_c t1 t2 n m =
     concat (map (\<lambda>j. map (GoVal j) (eq_witness t1 t2)) [n ..< m])
     @ [GoAdv (if n < m
          then [(sarity (length (fv_tra (Equality t1 t2))), Region 0 [(n, m - 1)])]
          else [])]"

lemma gclaimd_slab:
  "claimd (if n < m then [(sarity L, Region 0 [(n, m - 1)])] else [])
     = {(v, j). j \<in> {n ..< m} \<and> length v = L}"
proof (cases "n < m")
  case True
  show ?thesis using True by (auto simp: claimd_def sarity_correct rdenot_alt)
next
  case False
  thus ?thesis by auto
qed

lemma geq_batch_c_erase:
  "map grout_of (geq_batch_c t1 t2 n m) = eq_batch_r t1 t2 n m"
proof -
  have v: "map grout_of (concat (map (\<lambda>j. map (GoVal j) (eq_witness t1 t2)) [n ..< m]))
             = concat (map (\<lambda>j. map (routput.Val j) (eq_witness t1 t2)) [n ..< m])"
    by (simp add: map_concat comp_def)
  show ?thesis
    unfolding geq_batch_c_def eq_batch_r_def by (simp add: v gclaimd_slab)
qed

lemma tpure_geq_batch:
  "GoAdv c \<in> set (geq_batch_c t1 t2 n m)
     \<Longrightarrow> tpure (length (fv_tra (Equality t1 t2))) c"
  unfolding geq_batch_c_def tpure_def by (auto simp: gclaimd_slab)

fun geq_step_c ::
  "Formula.trm \<Rightarrow> Formula.trm \<Rightarrow> nat \<Rightarrow> 's gcpin \<Rightarrow> 's gcroutput list \<times> nat" where
  "geq_step_c t1 t2 n (GVal q i v) = (geq_batch_c t1 t2 n (max n (Suc i)), max n (Suc i))"
| "geq_step_c t1 t2 n (GAdv c) = ([], n)"
| "geq_step_c t1 t2 n (GTS i t) = (geq_batch_c t1 t2 n (max n (Suc i)), max n (Suc i))"

primcorec gequality_op_c ::
  "Formula.trm \<Rightarrow> Formula.trm \<Rightarrow> nat \<Rightarrow> ('s gcpin, 's gcroutput) op" where
  "gequality_op_c t1 t2 n = Op (\<lambda>x.
     (fst (geq_step_c t1 t2 n x), gequality_op_c t1 t2 (snd (geq_step_c t1 t2 n x))))"

lemma gequality_op_c_step:
  obtains n' where
    "map grout_of (fst (step (gequality_op_c t1 t2 n) m))
       = fst (step (equality_op_r t1 t2 n) (gpin_of m))"
    and "snd (step (gequality_op_c t1 t2 n) m) = gequality_op_c t1 t2 n'"
    and "snd (step (equality_op_r t1 t2 n) (gpin_of m)) = equality_op_r t1 t2 n'"
proof (cases m)
  case (GVal q i v)
  show ?thesis
    by (rule that[of "max n (Suc i)"]) (simp_all add: GVal geq_batch_c_erase)
next
  case (GAdv c)
  show ?thesis by (rule that[of n]) (simp_all add: GAdv)
next
  case (GTS i t)
  show ?thesis
    by (rule that[of "max n (Suc i)"]) (simp_all add: GTS geq_batch_c_erase)
qed

theorem gequality_op_c_steps:
  "map grout_of (fst (steps (gequality_op_c t1 t2 n) ms))
     = fst (steps (equality_op_r t1 t2 n) (map gpin_of ms))
   \<and> (\<exists>n'. snd (steps (gequality_op_c t1 t2 n) ms) = gequality_op_c t1 t2 n'
         \<and> snd (steps (equality_op_r t1 t2 n) (map gpin_of ms)) = equality_op_r t1 t2 n')"
proof (induct ms arbitrary: n)
  case Nil thus ?case by auto
next
  case (Cons m ms)
  obtain n1 where
    o1: "map grout_of (fst (step (gequality_op_c t1 t2 n) m))
           = fst (step (equality_op_r t1 t2 n) (gpin_of m))"
    and s1: "snd (step (gequality_op_c t1 t2 n) m) = gequality_op_c t1 t2 n1"
    and r1: "snd (step (equality_op_r t1 t2 n) (gpin_of m)) = equality_op_r t1 t2 n1"
    by (rule gequality_op_c_step)
  show ?case
    unfolding steps_Cons[of "gequality_op_c t1 t2 n" m]
              list.map(2) steps_Cons[of "equality_op_r t1 t2 n" "gpin_of m"]
    using o1 s1 r1 Cons.hyps[of n1] by auto
qed

lemma geq_step_c_pure:
  "GoAdv c \<in> set (fst (geq_step_c t1 t2 n m))
     \<Longrightarrow> tpure (length (fv_tra (Equality t1 t2))) c"
  by (cases m) (auto dest: tpure_geq_batch)

lemma gequality_op_c_pure_run:
  "GoAdv c \<in> set (fst (steps (gequality_op_c t1 t2 n) ms))
     \<Longrightarrow> tpure (length (fv_tra (Equality t1 t2))) c"
proof (induct ms arbitrary: n)
  case Nil thus ?case by simp
next
  case (Cons m ms)
  have nx: "snd (step (gequality_op_c t1 t2 n) m)
              = gequality_op_c t1 t2 (snd (geq_step_c t1 t2 n m))" by simp
  from Cons.prems consider
      (hd) "GoAdv c \<in> set (fst (step (gequality_op_c t1 t2 n) m))"
    | (tl) "GoAdv c \<in> set (fst (steps (snd (step (gequality_op_c t1 t2 n) m)) ms))"
    unfolding steps_Cons by auto
  then show ?case
  proof cases
    case hd
    have "GoAdv c \<in> set (fst (geq_step_c t1 t2 n m))" using hd by simp
    thus ?thesis by (rule geq_step_c_pure)
  next
    case tl
    show ?thesis by (rule Cons.hyps[OF tl[unfolded nx]])
  qed
qed

theorem gequality_op_c_csim:
  "gcsim gpin_of P (length (fv_tra (Equality t1 t2)))
     (gequality_op_c t1 t2 n) (equality_op_r t1 t2 n)"
  unfolding gcsim_def
  using gequality_op_c_steps gequality_op_c_pure_run by blast

subsection \<open>The second station, generically: Pred\<close>

text \<open>The leaf, and the station that forced the two remaining core operations into the interface.
  It turns an incoming FACT claim into a TUPLE claim, which is the preimage under the predicate's
  argument terms, and it has to know that the result is arity-pure at the node's layout.\<close>

definition gpred_slice ::
  "Formula.name \<Rightarrow> Formula.trm list \<Rightarrow> ('s gfsel \<times> region) list
     \<Rightarrow> ('s \<times> region) list" where
  "gpred_slice r ts ic = concat (map (\<lambda>p. case fst p of GFSel ns s \<Rightarrow>
       (if r \<in> ndenot ns
        then map (\<lambda>a. (a, snd p)) (spre (fv_tra (Pred r ts)) ts s) else [])) ic)"

lemma gpred_slice_claimd:
  assumes wf: "\<forall>tm \<in> set ts. Formula.is_Const tm \<or> Formula.is_Var tm"
  shows "claimd (gpred_slice p ts ic)
     = {(t, i). length t = length (fv_tra (Pred p ts))
                \<and> ((p, tsubst (fv_tra (Pred p ts)) ts t), i) \<in> gfclaimd ic}"
proof -
  let ?xs = "fv_tra (Pred p ts)"
  have fvs: "\<And>x. Formula.Var x \<in> set ts \<Longrightarrow> x \<in> set ?xs"
    unfolding set_fv_tra_Pred by force
  have dx: "distinct ?xs" by (rule distinct_fv_tra)
  show ?thesis
  proof (intro set_eqI iffI)
    fix y assume yin: "y \<in> claimd (gpred_slice p ts ic)"
    obtain t i where ye: "y = (t, i)" by (cases y) auto
    obtain q where q: "q \<in> set (gpred_slice p ts ic)"
      and tq: "t \<in> sdenot (fst q)" and iq: "i \<in> rdenot (snd q)"
      using yin unfolding ye claimd_def by auto
    from q obtain p0 ns s a' where p0: "p0 \<in> set ic" and fs: "fst p0 = GFSel ns s"
      and rn: "p \<in> ndenot ns" and a': "a' \<in> set (spre ?xs ts s)" and qe: "q = (a', snd p0)"
      unfolding gpred_slice_def by (auto split: gfsel.splits if_splits)
    have ta: "t \<in> sdenot a'" using tq qe by simp
    have lt: "length t = length ?xs" by (rule spre_arity[OF a' ta])
    have "tsubst ?xs ts t \<in> sdenot s"
      using spre_correct[OF wf fvs dx lt] a' ta by blast
    hence "(p, tsubst ?xs ts t) \<in> gfdenot (fst p0)" unfolding fs using rn by simp
    thus "y \<in> {(t, i). length t = length ?xs
                 \<and> ((p, tsubst ?xs ts t), i) \<in> gfclaimd ic}"
      unfolding ye using lt p0 iq qe by (auto simp: gfclaimd_def)
  next
    fix y assume "y \<in> {(t, i). length t = length ?xs
                        \<and> ((p, tsubst ?xs ts t), i) \<in> gfclaimd ic}"
    then obtain t i where ye: "y = (t, i)" and lt: "length t = length ?xs"
      and mem: "((p, tsubst ?xs ts t), i) \<in> gfclaimd ic" by auto
    from mem obtain p0 where p0: "p0 \<in> set ic"
      and gd: "(p, tsubst ?xs ts t) \<in> gfdenot (fst p0)" and iq: "i \<in> rdenot (snd p0)"
      unfolding gfclaimd_def by auto
    obtain ns s where fs: "fst p0 = GFSel ns s" by (cases "fst p0") auto
    have rn: "p \<in> ndenot ns" and ss: "tsubst ?xs ts t \<in> sdenot s"
      using gd unfolding fs by auto
    obtain a' where a': "a' \<in> set (spre ?xs ts s)" and ta: "t \<in> sdenot a'"
      using spre_correct[OF wf fvs dx lt] ss by blast
    have Fx: "(a', snd p0) \<in> set ((\<lambda>q. case fst q of GFSel ns s \<Rightarrow>
                 (if p \<in> ndenot ns
                  then map (\<lambda>a. (a, snd q)) (spre ?xs ts s) else [])) p0)"
      using fs rn a' by simp
    have m: "(a', snd p0) \<in> set (gpred_slice p ts ic)"
      unfolding gpred_slice_def set_concat set_map using p0 Fx by blast
    have t1: "t \<in> sdenot (fst (a', snd p0))" using ta by simp
    have t2: "i \<in> rdenot (snd (a', snd p0))" using iq by simp
    show "y \<in> claimd (gpred_slice p ts ic)"
      unfolding ye claimd_def using m t1 t2 by blast
  qed
qed

lemma tpure_gpred_slice:
  assumes wf: "\<forall>tm \<in> set ts. Formula.is_Const tm \<or> Formula.is_Var tm"
  shows "tpure (length (fv_tra (Pred p ts))) (gpred_slice p ts ic)"
  unfolding tpure_def gpred_slice_claimd[OF wf] by auto

lemma gpred_slice_tuples:
  assumes wf: "\<forall>tm \<in> set ts. Formula.is_Const tm \<or> Formula.is_Var tm"
  shows "claimd (gpred_slice p ts ic)
     = {(u, i). \<exists>w f. ((p, w), i) \<in> gfclaimd ic \<and> Monitor.match ts w = Some f
                 \<and> u = map (the \<circ> f) (fv_tra (Pred p ts))}"
proof (intro set_eqI)
  fix y :: "event_data list \<times> nat"
  let ?xs = "fv_tra (Pred p ts)"
  obtain t i where ye: "y = (t, i)" by (cases y) auto
  have "(t, i) \<in> claimd (gpred_slice p ts ic)
          \<longleftrightarrow> (length t = length ?xs \<and> ((p, tsubst ?xs ts t), i) \<in> gfclaimd ic)"
    unfolding gpred_slice_claimd[OF wf] by simp
  also have "... \<longleftrightarrow> (\<exists>w f. ((p, w), i) \<in> gfclaimd ic
                        \<and> Monitor.match ts w = Some f \<and> t = map (the \<circ> f) ?xs)"
    by (rule pred_match_tsubst[OF wf])
  finally show "y \<in> claimd (gpred_slice p ts ic)
                  \<longleftrightarrow> y \<in> {(u, i). \<exists>w f. ((p, w), i) \<in> gfclaimd ic
                        \<and> Monitor.match ts w = Some f \<and> u = map (the \<circ> f) ?xs}"
    unfolding ye by simp
qed

fun gpred_step_c ::
  "Formula.name \<Rightarrow> Formula.trm list \<Rightarrow> ('s \<times> region) list \<Rightarrow> 's gcpin
     \<Rightarrow> 's gcroutput list \<times> ('s \<times> region) list" where
  "gpred_step_c p ts C (GVal q i v) = (if p = q
     then (map (GoVal i) (match ts v) @ [GoAdv (claim_points i (match ts v))],
           claim_union C (claim_points i (match ts v)))
     else ([], C))"
| "gpred_step_c p ts C (GAdv c) =
     ([GoAdv (claim_minus (cbound (gpred_slice p ts c)) (gpred_slice p ts c) C)], C)"
| "gpred_step_c p ts C (GTS i t) = ([], C)"

primcorec gpred_op_c ::
  "Formula.name \<Rightarrow> Formula.trm list \<Rightarrow> ('s \<times> region) list
     \<Rightarrow> ('s gcpin, 's gcroutput) op" where
  "gpred_op_c p ts C = Op (\<lambda>x.
     (fst (gpred_step_c p ts C x), gpred_op_c p ts (snd (gpred_step_c p ts C x))))"

lemma gpred_op_c_step:
  assumes C: "claimd C = P"
      and wf: "\<forall>tm \<in> set ts. Formula.is_Const tm \<or> Formula.is_Var tm"
  obtains C' where
    "map grout_of (fst (step (gpred_op_c p ts C) m))
       = fst (step (pred_op_r p ts P) (gpin_of m))"
    and "snd (step (gpred_op_c p ts C) m) = gpred_op_c p ts C'"
    and "snd (step (pred_op_r p ts P) (gpin_of m)) = pred_op_r p ts (claimd C')"
proof (cases m)
  case (GVal q i v)
  show ?thesis
  proof (cases "p = q")
    case True
    show ?thesis
    proof (rule that[of "claim_union C (claim_points i (match ts v))"])
      show "map grout_of (fst (step (gpred_op_c p ts C) m))
              = fst (step (pred_op_r p ts P) (gpin_of m))"
        unfolding GVal using True by (simp add: claimd_claim_points comp_def)
      show "snd (step (gpred_op_c p ts C) m)
              = gpred_op_c p ts (claim_union C (claim_points i (match ts v)))"
        unfolding GVal using True by simp
      show "snd (step (pred_op_r p ts P) (gpin_of m))
              = pred_op_r p ts (claimd (claim_union C (claim_points i (match ts v))))"
        unfolding GVal using True
        by (simp add: claim_union_correct claimd_claim_points C)
    qed
  next
    case False
    show ?thesis
    proof (rule that[of C])
      show "map grout_of (fst (step (gpred_op_c p ts C) m))
              = fst (step (pred_op_r p ts P) (gpin_of m))"
        unfolding GVal using False by simp
      show "snd (step (gpred_op_c p ts C) m) = gpred_op_c p ts C"
        unfolding GVal using False by simp
      show "snd (step (pred_op_r p ts P) (gpin_of m)) = pred_op_r p ts (claimd C)"
        unfolding GVal using False by (simp add: C)
    qed
  qed
next
  case (GAdv c)
  show ?thesis
  proof (rule that[of C])
    have "claimd (claim_minus (cbound (gpred_slice p ts c)) (gpred_slice p ts c) C)
            = claimd (gpred_slice p ts c) - P"
      unfolding claim_minus_correct[OF bclaim_cbound] C ..
    also have "... = {(u, i). \<exists>w f. ((p, w), i) \<in> gfclaimd c
                        \<and> Monitor.match ts w = Some f
                        \<and> u = map (the \<circ> f) (fv_tra (Pred p ts))} - P"
      unfolding gpred_slice_tuples[OF wf] ..
    finally show "map grout_of (fst (step (gpred_op_c p ts C) m))
                    = fst (step (pred_op_r p ts P) (gpin_of m))"
      unfolding GAdv by simp
    show "snd (step (gpred_op_c p ts C) m) = gpred_op_c p ts C"
      unfolding GAdv by simp
    show "snd (step (pred_op_r p ts P) (gpin_of m)) = pred_op_r p ts (claimd C)"
      unfolding GAdv by (simp add: C)
  qed
next
  case (GTS i t)
  show ?thesis
  proof (rule that[of C])
    show "map grout_of (fst (step (gpred_op_c p ts C) m))
            = fst (step (pred_op_r p ts P) (gpin_of m))"
      unfolding GTS by simp
    show "snd (step (gpred_op_c p ts C) m) = gpred_op_c p ts C"
      unfolding GTS by simp
    show "snd (step (pred_op_r p ts P) (gpin_of m)) = pred_op_r p ts (claimd C)"
      unfolding GTS by (simp add: C)
  qed
qed

theorem gpred_op_c_steps:
  assumes C: "claimd C = P"
      and wf: "\<forall>tm \<in> set ts. Formula.is_Const tm \<or> Formula.is_Var tm"
  shows "map grout_of (fst (steps (gpred_op_c p ts C) ms))
           = fst (steps (pred_op_r p ts P) (map gpin_of ms))
       \<and> (\<exists>C'. snd (steps (gpred_op_c p ts C) ms) = gpred_op_c p ts C'
             \<and> snd (steps (pred_op_r p ts P) (map gpin_of ms))
                 = pred_op_r p ts (claimd C'))"
  using C
proof (induct ms arbitrary: C P)
  case Nil thus ?case by auto
next
  case (Cons m ms)
  obtain C1 where
    o1: "map grout_of (fst (step (gpred_op_c p ts C) m))
           = fst (step (pred_op_r p ts P) (gpin_of m))"
    and s1: "snd (step (gpred_op_c p ts C) m) = gpred_op_c p ts C1"
    and r1: "snd (step (pred_op_r p ts P) (gpin_of m)) = pred_op_r p ts (claimd C1)"
    using gpred_op_c_step[OF Cons.prems wf] by blast
  have IH: "map grout_of (fst (steps (gpred_op_c p ts C1) ms))
              = fst (steps (pred_op_r p ts (claimd C1)) (map gpin_of ms))
          \<and> (\<exists>C'. snd (steps (gpred_op_c p ts C1) ms) = gpred_op_c p ts C'
                \<and> snd (steps (pred_op_r p ts (claimd C1)) (map gpin_of ms))
                    = pred_op_r p ts (claimd C'))"
    by (rule Cons.hyps[OF refl])
  show ?case
    unfolding steps_Cons[of "gpred_op_c p ts C" m]
              list.map(2) steps_Cons[of "pred_op_r p ts P" "gpin_of m"]
    using o1 s1 r1 IH by auto
qed

lemma gpred_step_c_pure:
  assumes wf: "\<forall>tm \<in> set ts. Formula.is_Const tm \<or> Formula.is_Var tm"
      and mem: "GoAdv c \<in> set (fst (gpred_step_c p ts C m))"
  shows "tpure (length (fv_tra (Pred p ts))) c"
proof (cases m)
  case (GVal q i v)
  have ceq: "c = claim_points i (match ts v)"
    using mem unfolding GVal by (auto split: if_splits)
  show ?thesis unfolding ceq
    by (rule tpure_claim_points) (auto split: option.splits)
next
  case (GAdv c')
  have ceq: "c = claim_minus (cbound (gpred_slice p ts c')) (gpred_slice p ts c') C"
    using mem unfolding GAdv by auto
  show ?thesis unfolding ceq
    by (rule tpure_minus[OF tpure_gpred_slice[OF wf] bclaim_cbound])
next
  case (GTS i t)
  show ?thesis using mem unfolding GTS by simp
qed

lemma gpred_op_c_pure_run:
  assumes wf: "\<forall>tm \<in> set ts. Formula.is_Const tm \<or> Formula.is_Var tm"
  shows "GoAdv c \<in> set (fst (steps (gpred_op_c p ts C) ms))
           \<Longrightarrow> tpure (length (fv_tra (Pred p ts))) c"
proof (induct ms arbitrary: C)
  case Nil thus ?case by simp
next
  case (Cons m ms)
  have nx: "snd (step (gpred_op_c p ts C) m)
              = gpred_op_c p ts (snd (gpred_step_c p ts C m))" by simp
  from Cons.prems consider
      (hd) "GoAdv c \<in> set (fst (step (gpred_op_c p ts C) m))"
    | (tl) "GoAdv c \<in> set (fst (steps (snd (step (gpred_op_c p ts C) m)) ms))"
    unfolding steps_Cons by auto
  then show ?case
  proof cases
    case hd
    have hm: "GoAdv c \<in> set (fst (gpred_step_c p ts C m))" using hd by simp
    show ?thesis by (rule gpred_step_c_pure[OF wf hm])
  next
    case tl
    show ?thesis by (rule Cons.hyps[OF tl[unfolded nx]])
  qed
qed

theorem gpred_op_c_csim:
  assumes C: "claimd C = P"
      and wf: "\<forall>tm \<in> set ts. Formula.is_Const tm \<or> Formula.is_Var tm"
  shows "gcsim gpin_of Q (length (fv_tra (Pred p ts))) (gpred_op_c p ts C) (pred_op_r p ts P)"
  unfolding gcsim_def
  using gpred_op_c_steps[OF C wf] gpred_op_c_pure_run[OF wf] by blast

subsection \<open>The third station, generically: FilterEq\<close>

text \<open>A pass-through: the node filters its own verdicts and relays its child's settledness
  unchanged.  Because the advance it emits is the one it received, its arity purity is exactly the
  input's, which is why the contract carries an input predicate at all.\<close>

fun gfeq_step_c ::
  "nat list \<Rightarrow> bool \<Rightarrow> Formula.trm \<Rightarrow> Formula.trm \<Rightarrow> (1, 's) gcrinput
     \<Rightarrow> 's gcroutput list" where
  "gfeq_step_c attrs neg t1 t2 (GrVal k i v) =
     (if cond_eq neg t1 t2 attrs v then [GoVal i v] else [])"
| "gfeq_step_c attrs neg t1 t2 (GrAdv k c) = [GoAdv c]"
| "gfeq_step_c attrs neg t1 t2 (GrTS i s) = []"

primcorec gfiltereq_op_c ::
  "nat list \<Rightarrow> bool \<Rightarrow> Formula.trm \<Rightarrow> Formula.trm
     \<Rightarrow> ((1, 's) gcrinput, 's gcroutput) op" where
  "gfiltereq_op_c attrs neg t1 t2 = Op (\<lambda>y.
     (gfeq_step_c attrs neg t1 t2 y, gfiltereq_op_c attrs neg t1 t2))"

lemma gfiltereq_op_c_step:
  "map grout_of (fst (step (gfiltereq_op_c attrs neg t1 t2) m))
     = fst (step (filtereq_op_r attrs neg t1 t2) (grin_of m))"
  "snd (step (gfiltereq_op_c attrs neg t1 t2) m) = gfiltereq_op_c attrs neg t1 t2"
  "snd (step (filtereq_op_r attrs neg t1 t2) (grin_of m)) = filtereq_op_r attrs neg t1 t2"
  by (cases m; simp)+

theorem gfiltereq_op_c_steps:
  "map grout_of (fst (steps (gfiltereq_op_c attrs neg t1 t2) ms))
     = fst (steps (filtereq_op_r attrs neg t1 t2) (map grin_of ms))"
proof (induct ms)
  case Nil thus ?case by simp
next
  case (Cons m ms)
  show ?case
    unfolding steps_Cons[of "gfiltereq_op_c attrs neg t1 t2" m]
              list.map(2) steps_Cons[of "filtereq_op_r attrs neg t1 t2" "grin_of m"]
    using gfiltereq_op_c_step[of attrs neg t1 t2 m] Cons.hyps by simp
qed

lemma gfiltereq_op_c_pure_run:
  assumes pms: "\<forall>m \<in> set ms. (case m of GrAdv k c \<Rightarrow> tpure n c | _ \<Rightarrow> True)"
  shows "GoAdv c \<in> set (fst (steps (gfiltereq_op_c attrs neg t1 t2) ms))
           \<Longrightarrow> tpure n c"
  using pms
proof (induct ms)
  case Nil thus ?case by simp
next
  case (Cons m ms)
  have nx: "snd (step (gfiltereq_op_c attrs neg t1 t2) m) = gfiltereq_op_c attrs neg t1 t2"
    by simp
  from Cons.prems(1) consider
      (hd) "GoAdv c \<in> set (fst (step (gfiltereq_op_c attrs neg t1 t2) m))"
    | (tl) "GoAdv c \<in> set (fst (steps (snd (step (gfiltereq_op_c attrs neg t1 t2) m)) ms))"
    unfolding steps_Cons by auto
  then show ?case
  proof cases
    case hd
    have hm: "GoAdv c \<in> set (gfeq_step_c attrs neg t1 t2 m)" using hd by simp
    show ?thesis
    proof (cases m)
      case (GrVal k i v)
      show ?thesis using hm unfolding GrVal by (auto split: if_splits)
    next
      case (GrAdv k c')
      have "c' = c" using hm unfolding GrAdv by simp
      thus ?thesis using Cons.prems(2) unfolding GrAdv by auto
    next
      case (GrTS i s)
      show ?thesis using hm unfolding GrTS by simp
    qed
  next
    case tl
    show ?thesis by (rule Cons.hyps[OF tl[unfolded nx]]) (use Cons.prems(2) in auto)
  qed
qed

theorem gfiltereq_op_c_csim:
  assumes Pex: "\<And>k c. P (GrAdv k c) \<Longrightarrow> tpure n c"
  shows "gcsim grin_of P n (gfiltereq_op_c attrs neg t1 t2) (filtereq_op_r attrs neg t1 t2)"
  unfolding gcsim_def
proof (intro allI impI)
  fix ms :: "(1, 's) gcrinput list"
  assume pms: "\<forall>m \<in> set ms. P m"
  have pms': "\<forall>m \<in> set ms. (case m of GrAdv k c \<Rightarrow> tpure n c | _ \<Rightarrow> True)"
  proof
    fix m assume "m \<in> set ms"
    hence "P m" using pms by blast
    thus "case m of GrAdv k c \<Rightarrow> tpure n c | _ \<Rightarrow> True"
      by (cases m) (auto dest: Pex)
  qed
  show "map grout_of (fst (steps (gfiltereq_op_c attrs neg t1 t2) ms))
          = fst (steps (filtereq_op_r attrs neg t1 t2) (map grin_of ms))
      \<and> (\<forall>c. GoAdv c \<in> set (fst (steps (gfiltereq_op_c attrs neg t1 t2) ms))
           \<longrightarrow> tpure n c)"
  proof (intro conjI allI impI)
    show "map grout_of (fst (steps (gfiltereq_op_c attrs neg t1 t2) ms))
            = fst (steps (filtereq_op_r attrs neg t1 t2) (map grin_of ms))"
      by (rule gfiltereq_op_c_steps)
  next
    fix c assume "GoAdv c \<in> set (fst (steps (gfiltereq_op_c attrs neg t1 t2) ms))"
    thus "tpure n c" by (rule gfiltereq_op_c_pure_run[OF pms'])
  qed
qed

subsection \<open>The fourth and fifth stations, generically: Prev and Next\<close>

text \<open>Neither settled set needs a sweep: each shifts every stripe's region by one under a
  knownness guard.  The concrete station names the universal selector where the shift is
  unconditional, but that stripe sits under the arity restriction anyway, so @{term "sarity n"}
  serves in its place and the interface needs no top element of its own.\<close>

lemma gclaimd_arity_slab:
  "claimd [(sarity L, Region B [])] = {(t, i). length t = L \<and> i < B}"
  by (auto simp: claimd_def sarity_correct)

lemma gmap_co_val_erase:
  assumes "\<And>x. x \<in> set xs \<Longrightarrow> \<exists>i v. x = routput.Val i v"
  shows "map (grout_of \<circ> gco_val) xs = xs"
proof (rule map_idI)
  fix x assume "x \<in> set xs"
  then obtain i v where "x = routput.Val i v" using assms by blast
  thus "(grout_of \<circ> gco_val) x = x" by simp
qed

lemma gbclaim_inter1: "bclaim N c \<Longrightarrow> bclaim N (claim_inter c d)"
proof (unfold bclaim_def, intro ballI)
  fix q assume b: "\<forall>p \<in> set c. rdenot (snd p) \<subseteq> {0 ..< N}"
    and q: "q \<in> set (claim_inter c d)"
  from q obtain p p' where p: "p \<in> set c" and "p' \<in> set d"
    and eq: "snd q = region_inter (snd p) (snd p')"
    by (rule claim_inter_regionsE)
  have "rdenot (snd p) \<subseteq> {0 ..< N}" using b p by blast
  thus "rdenot (snd q) \<subseteq> {0 ..< N}" unfolding eq region_inter_correct by blast
qed

definition gclaim_prev_o ::
  "obs_seq \<Rightarrow> nat \<Rightarrow> ('s \<times> region) list \<Rightarrow> ('s \<times> region) list" where
  "gclaim_prev_o obs n CB = claim_inter [(sarity n, Region (obs_lit_bound obs) [])]
     ((sarity n, region_of_pred (obs_lit_bound obs) (\<lambda>i. i = 0 \<and> obs_known obs i))
      # map (\<lambda>p. (fst p, region_of_pred (obs_lit_bound obs)
           (\<lambda>i. obs_known obs i \<and> (\<exists>j. i = Suc j \<and> obs_known obs j \<and> j \<in> rdenot (snd p))))) CB)"

definition gclaim_next_o ::
  "obs_seq \<Rightarrow> nat \<Rightarrow> ('s \<times> region) list \<Rightarrow> ('s \<times> region) list" where
  "gclaim_next_o obs n CB = claim_inter [(sarity n, Region (obs_lit_bound obs) [])]
     (map (\<lambda>p. (fst p, region_of_pred (obs_lit_bound obs)
          (\<lambda>i. obs_known obs i \<and> obs_known obs (Suc i) \<and> Suc i \<in> rdenot (snd p)))) CB)"

lemma gclaim_prev_o_settled:
  "claimd (gclaim_prev_o obs n CB) = prev_settled_o obs n (claimd CB)"
proof (intro set_eqI)
  fix q :: "event_data list \<times> nat"
  obtain v i where qe: "q = (v, i)" by (cases q) auto
  have "(v, i) \<in> claimd (gclaim_prev_o obs n CB)
          \<longleftrightarrow> (v, i) \<in> prev_settled_o obs n (claimd CB)"
  proof (cases i)
    case 0
    show ?thesis
      unfolding gclaim_prev_o_def claim_inter_correct gclaimd_arity_slab 0
        prev_settled_o_def
      by (auto simp: claimd_def region_of_pred_correct sarity_correct
               dest: obs_known_lt_bound)
  next
    case (Suc j)
    show ?thesis
      unfolding gclaim_prev_o_def claim_inter_correct gclaimd_arity_slab Suc
        prev_settled_o_def
      by (auto simp: claimd_def region_of_pred_correct sarity_correct
               dest: obs_known_lt_bound)
  qed
  thus "q \<in> claimd (gclaim_prev_o obs n CB) \<longleftrightarrow> q \<in> prev_settled_o obs n (claimd CB)"
    unfolding qe .
qed

lemma gclaim_next_o_settled:
  "claimd (gclaim_next_o obs n CB) = next_settled_o obs n (claimd CB)"
proof (intro set_eqI)
  fix q :: "event_data list \<times> nat"
  obtain v i where qe: "q = (v, i)" by (cases q) auto
  have "(v, i) \<in> claimd (gclaim_next_o obs n CB)
          \<longleftrightarrow> (v, i) \<in> next_settled_o obs n (claimd CB)"
    unfolding gclaim_next_o_def claim_inter_correct gclaimd_arity_slab
      next_settled_o_def
    by (auto simp: claimd_def region_of_pred_correct dest: obs_known_lt_bound)
  thus "q \<in> claimd (gclaim_next_o obs n CB) \<longleftrightarrow> q \<in> next_settled_o obs n (claimd CB)"
    unfolding qe .
qed

lemma gbclaim_claim_prev_o: "bclaim (obs_lit_bound obs) (gclaim_prev_o obs n CB)"
  unfolding gclaim_prev_o_def by (intro gbclaim_inter1) (auto simp: bclaim_def)

lemma gbclaim_claim_next_o: "bclaim (obs_lit_bound obs) (gclaim_next_o obs n CB)"
  unfolding gclaim_next_o_def by (intro gbclaim_inter1) (auto simp: bclaim_def)

lemma gprev_delta_erase:
  "claimd (claim_minus (obs_lit_bound obs)
       (gclaim_prev_o obs n (claim_union CB c)) (gclaim_prev_o obs n CB))
     = prev_settled_o obs n (claimd CB \<union> claimd c) - prev_settled_o obs n (claimd CB)"
  unfolding claim_minus_correct[OF gbclaim_claim_prev_o] gclaim_prev_o_settled
    claim_union_correct ..

lemma gprev_delta_erase_ts:
  "claimd (claim_minus (obs_lit_bound obs')
       (gclaim_prev_o obs' n CB) (gclaim_prev_o obs n CB))
     = prev_settled_o obs' n (claimd CB) - prev_settled_o obs n (claimd CB)"
  unfolding claim_minus_correct[OF gbclaim_claim_prev_o] gclaim_prev_o_settled ..

lemma gnext_delta_erase:
  "claimd (claim_minus (obs_lit_bound obs)
       (gclaim_next_o obs n (claim_union CB c)) (gclaim_next_o obs n CB))
     = next_settled_o obs n (claimd CB \<union> claimd c) - next_settled_o obs n (claimd CB)"
  unfolding claim_minus_correct[OF gbclaim_claim_next_o] gclaim_next_o_settled
    claim_union_correct ..

lemma gnext_delta_erase_ts:
  "claimd (claim_minus (obs_lit_bound obs')
       (gclaim_next_o obs' n CB) (gclaim_next_o obs n CB))
     = next_settled_o obs' n (claimd CB) - next_settled_o obs n (claimd CB)"
  unfolding claim_minus_correct[OF gbclaim_claim_next_o] gclaim_next_o_settled ..

lemma gtpure_claim_prev_o: "tpure n (gclaim_prev_o obs n CB)"
  unfolding tpure_def gclaim_prev_o_def claim_inter_correct gclaimd_arity_slab by auto

lemma gtpure_claim_next_o: "tpure n (gclaim_next_o obs n CB)"
  unfolding tpure_def gclaim_next_o_def claim_inter_correct gclaimd_arity_slab by auto

lemma gtpure_prev_minus:
  "tpure n (claim_minus (obs_lit_bound obs) (gclaim_prev_o obs n CB) X)"
  by (rule tpure_minus[OF gtpure_claim_prev_o gbclaim_claim_prev_o])

lemma gtpure_next_minus:
  "tpure n (claim_minus (obs_lit_bound obs) (gclaim_next_o obs n CB) X)"
  by (rule tpure_minus[OF gtpure_claim_next_o gbclaim_claim_next_o])

fun gprev_step_c ::
  "\<I> \<Rightarrow> nat \<Rightarrow> obs_seq \<Rightarrow> ('s \<times> region) list \<Rightarrow> (event_data list \<times> nat) list
     \<Rightarrow> (1, 's) gcrinput
     \<Rightarrow> 's gcroutput list \<times> (obs_seq \<times> ('s \<times> region) list \<times> (event_data list \<times> nat) list)" where
  "gprev_step_c I n obs CB pend (GrVal k j v) =
     (if special_certain Temporal.Past I obs j
      then ([GoVal (Suc j) v], (obs, CB, pend))
      else ([], (obs, CB, pend @ [(v, j)])))"
| "gprev_step_c I n obs CB pend (GrAdv k c) =
     ([GoAdv (claim_minus (obs_lit_bound obs)
         (gclaim_prev_o obs n (claim_union CB c)) (gclaim_prev_o obs n CB))],
      (obs, claim_union CB c, pend))"
| "gprev_step_c I n obs CB pend (GrTS i t) =
     (let obs' = insert_into_obsseq i t obs;
          fp = List.partition (\<lambda>(v, j). special_certain Temporal.Past I obs' j) pend
      in (map gco_val (map (\<lambda>(v, j). routput.Val (Suc j) v) (fst fp))
            @ [GoAdv (claim_minus (obs_lit_bound obs')
                (gclaim_prev_o obs' n CB) (gclaim_prev_o obs n CB))],
          (obs', CB, snd fp)))"

primcorec gprev_op_c ::
  "\<I> \<Rightarrow> nat \<Rightarrow> obs_seq \<Rightarrow> ('s \<times> region) list \<Rightarrow> (event_data list \<times> nat) list
     \<Rightarrow> ((1, 's) gcrinput, 's gcroutput) op" where
  "gprev_op_c I n obs CB pend = Op (\<lambda>y.
     (fst (gprev_step_c I n obs CB pend y),
      (case snd (gprev_step_c I n obs CB pend y) of
        (obs', CB', pend') \<Rightarrow> gprev_op_c I n obs' CB' pend')))"

lemma gprev_op_c_step:
  assumes CBd: "claimd CB = dnB"
  obtains obs' CB' pend' where
    "map grout_of (fst (step (gprev_op_c I n obs CB pend) m))
       = fst (step (prev_op_r I n obs dnB pend) (grin_of m))"
    and "snd (step (gprev_op_c I n obs CB pend) m) = gprev_op_c I n obs' CB' pend'"
    and "snd (step (prev_op_r I n obs dnB pend) (grin_of m))
           = prev_op_r I n obs' (claimd CB') pend'"
proof (cases m)
  case (GrVal k j v)
  show ?thesis
  proof (cases "special_certain Temporal.Past I obs j")
    case True
    show ?thesis
    proof (rule that[of obs CB pend])
      show "map grout_of (fst (step (gprev_op_c I n obs CB pend) m))
              = fst (step (prev_op_r I n obs dnB pend) (grin_of m))"
        unfolding GrVal using True by simp
      show "snd (step (gprev_op_c I n obs CB pend) m) = gprev_op_c I n obs CB pend"
        unfolding GrVal using True by simp
      show "snd (step (prev_op_r I n obs dnB pend) (grin_of m))
              = prev_op_r I n obs (claimd CB) pend"
        unfolding GrVal using True by (simp add: CBd)
    qed
  next
    case False
    show ?thesis
    proof (rule that[of obs CB "pend @ [(v, j)]"])
      show "map grout_of (fst (step (gprev_op_c I n obs CB pend) m))
              = fst (step (prev_op_r I n obs dnB pend) (grin_of m))"
        unfolding GrVal using False by simp
      show "snd (step (gprev_op_c I n obs CB pend) m) = gprev_op_c I n obs CB (pend @ [(v, j)])"
        unfolding GrVal using False by simp
      show "snd (step (prev_op_r I n obs dnB pend) (grin_of m))
              = prev_op_r I n obs (claimd CB) (pend @ [(v, j)])"
        unfolding GrVal using False by (simp add: CBd)
    qed
  qed
next
  case (GrAdv k c)
  show ?thesis
  proof (rule that[of obs "claim_union CB c" pend])
    show "map grout_of (fst (step (gprev_op_c I n obs CB pend) m))
            = fst (step (prev_op_r I n obs dnB pend) (grin_of m))"
      unfolding GrAdv by (simp add: gprev_delta_erase CBd claim_union_correct)
    show "snd (step (gprev_op_c I n obs CB pend) m)
            = gprev_op_c I n obs (claim_union CB c) pend"
      unfolding GrAdv by simp
    show "snd (step (prev_op_r I n obs dnB pend) (grin_of m))
            = prev_op_r I n obs (claimd (claim_union CB c)) pend"
      unfolding GrAdv by (simp add: CBd claim_union_correct)
  qed
next
  case (GrTS i t)
  show ?thesis
  proof (rule that[of "insert_into_obsseq i t obs" CB
      "snd (List.partition (\<lambda>(v, j). special_certain Temporal.Past I
              (insert_into_obsseq i t obs) j) pend)"])
    show "map grout_of (fst (step (gprev_op_c I n obs CB pend) m))
            = fst (step (prev_op_r I n obs dnB pend) (grin_of m))"
      unfolding GrTS
      by (simp add: Let_def gprev_delta_erase_ts CBd
            gmap_co_val_erase[OF pn_out_all_Val])
    show "snd (step (gprev_op_c I n obs CB pend) m)
            = gprev_op_c I n (insert_into_obsseq i t obs) CB
                (snd (List.partition (\<lambda>(v, j). special_certain Temporal.Past I
                   (insert_into_obsseq i t obs) j) pend))"
      unfolding GrTS by (simp add: Let_def)
    show "snd (step (prev_op_r I n obs dnB pend) (grin_of m))
            = prev_op_r I n (insert_into_obsseq i t obs) (claimd CB)
                (snd (List.partition (\<lambda>(v, j). special_certain Temporal.Past I
                   (insert_into_obsseq i t obs) j) pend))"
      unfolding GrTS by (simp add: Let_def CBd)
  qed
qed

theorem gprev_op_c_steps:
  assumes CBd: "claimd CB = dnB"
  shows "map grout_of (fst (steps (gprev_op_c I n obs CB pend) ms))
           = fst (steps (prev_op_r I n obs dnB pend) (map grin_of ms))
       \<and> (\<exists>obs' CB' pend'. snd (steps (gprev_op_c I n obs CB pend) ms)
              = gprev_op_c I n obs' CB' pend'
            \<and> snd (steps (prev_op_r I n obs dnB pend) (map grin_of ms))
                = prev_op_r I n obs' (claimd CB') pend')"
  using CBd
proof (induct ms arbitrary: obs CB pend dnB)
  case Nil
  have st: "snd (steps (gprev_op_c I n obs CB pend) []) = gprev_op_c I n obs CB pend"
    and str: "snd (steps (prev_op_r I n obs dnB pend) (map grin_of []))
                = prev_op_r I n obs (claimd CB) pend"
    by (simp_all add: Nil.prems)
  show ?case using st str by (auto intro!: exI)
next
  case (Cons m ms)
  obtain obs1 CB1 pend1 where
    o1: "map grout_of (fst (step (gprev_op_c I n obs CB pend) m))
           = fst (step (prev_op_r I n obs dnB pend) (grin_of m))"
    and s1: "snd (step (gprev_op_c I n obs CB pend) m) = gprev_op_c I n obs1 CB1 pend1"
    and r1: "snd (step (prev_op_r I n obs dnB pend) (grin_of m))
               = prev_op_r I n obs1 (claimd CB1) pend1"
    using gprev_op_c_step[where CB = CB and obs = obs and pend = pend and dnB = dnB
            and m = m and I = I and n = n, OF Cons.prems] by blast
  have IH: "map grout_of (fst (steps (gprev_op_c I n obs1 CB1 pend1) ms))
              = fst (steps (prev_op_r I n obs1 (claimd CB1) pend1) (map grin_of ms))
          \<and> (\<exists>obs' CB' pend'. snd (steps (gprev_op_c I n obs1 CB1 pend1) ms)
                 = gprev_op_c I n obs' CB' pend'
               \<and> snd (steps (prev_op_r I n obs1 (claimd CB1) pend1) (map grin_of ms))
                   = prev_op_r I n obs' (claimd CB') pend')"
    by (rule Cons.hyps[OF refl])
  show ?case
    unfolding steps_Cons[of "gprev_op_c I n obs CB pend" m]
              list.map(2)
              steps_Cons[of "prev_op_r I n obs dnB pend" "grin_of m"]
    using o1 s1 r1 IH by auto
qed

lemma gprev_step_c_pure:
  "GoAdv c \<in> set (fst (gprev_step_c I n obs CB pend m)) \<Longrightarrow> tpure n c"
  by (cases m)
     (auto simp: Let_def gtpure_prev_minus
           dest!: gco_val_GoAdvD1 gco_val_GoAdvD2 split: if_splits)

lemma gprev_op_c_next:
  obtains obs' CB' pend' where
    "snd (step (gprev_op_c I n obs CB pend) m) = gprev_op_c I n obs' CB' pend'"
proof -
  obtain obs' CB' pend' where e: "snd (gprev_step_c I n obs CB pend m) = (obs', CB', pend')"
    using prod_cases3 by blast
  show thesis by (rule that[of obs' CB' pend']) (simp add: e)
qed

lemma gprev_op_c_pure_run:
  "GoAdv c \<in> set (fst (steps (gprev_op_c I n obs CB pend) ms)) \<Longrightarrow> tpure n c"
proof (induct ms arbitrary: obs CB pend)
  case Nil thus ?case by simp
next
  case (Cons m ms)
  obtain obs' CB' pend' where nx:
    "snd (step (gprev_op_c I n obs CB pend) m) = gprev_op_c I n obs' CB' pend'"
    by (rule gprev_op_c_next)
  from Cons.prems consider
      (hd) "GoAdv c \<in> set (fst (step (gprev_op_c I n obs CB pend) m))"
    | (tl) "GoAdv c \<in> set (fst (steps (snd (step (gprev_op_c I n obs CB pend) m)) ms))"
    unfolding steps_Cons by auto
  then show ?case
  proof cases
    case hd
    hence "GoAdv c \<in> set (fst (gprev_step_c I n obs CB pend m))" by simp
    thus ?thesis by (rule gprev_step_c_pure)
  next
    case tl
    thus ?thesis unfolding nx by (rule Cons.hyps)
  qed
qed

theorem gprev_op_c_csim:
  assumes CBd: "claimd CB = dnB"
  shows "gcsim grin_of P n (gprev_op_c I n obs CB pend) (prev_op_r I n obs dnB pend)"
  unfolding gcsim_def
  using gprev_op_c_steps[OF CBd] gprev_op_c_pure_run by blast

fun gnext_step_c ::
  "\<I> \<Rightarrow> nat \<Rightarrow> obs_seq \<Rightarrow> ('s \<times> region) list \<Rightarrow> (event_data list \<times> nat) list
     \<Rightarrow> (1, 's) gcrinput
     \<Rightarrow> 's gcroutput list \<times> (obs_seq \<times> ('s \<times> region) list \<times> (event_data list \<times> nat) list)" where
  "gnext_step_c I n obs CB pend (GrVal k j v) =
     (if j = 0 then ([], (obs, CB, pend))
      else if special_certain Temporal.Future I obs j
      then ([GoVal (j - 1) v], (obs, CB, pend))
      else ([], (obs, CB, pend @ [(v, j)])))"
| "gnext_step_c I n obs CB pend (GrAdv k c) =
     ([GoAdv (claim_minus (obs_lit_bound obs)
         (gclaim_next_o obs n (claim_union CB c)) (gclaim_next_o obs n CB))],
      (obs, claim_union CB c, pend))"
| "gnext_step_c I n obs CB pend (GrTS i t) =
     (let obs' = insert_into_obsseq i t obs;
          fp = List.partition (\<lambda>(v, j). special_certain Temporal.Future I obs' j) pend
      in (map gco_val (map (\<lambda>(v, j). routput.Val (j - 1) v) (fst fp))
            @ [GoAdv (claim_minus (obs_lit_bound obs')
                (gclaim_next_o obs' n CB) (gclaim_next_o obs n CB))],
          (obs', CB, snd fp)))"

primcorec gnext_op_c ::
  "\<I> \<Rightarrow> nat \<Rightarrow> obs_seq \<Rightarrow> ('s \<times> region) list \<Rightarrow> (event_data list \<times> nat) list
     \<Rightarrow> ((1, 's) gcrinput, 's gcroutput) op" where
  "gnext_op_c I n obs CB pend = Op (\<lambda>y.
     (fst (gnext_step_c I n obs CB pend y),
      (case snd (gnext_step_c I n obs CB pend y) of
        (obs', CB', pend') \<Rightarrow> gnext_op_c I n obs' CB' pend')))"

lemma gnext_op_c_step:
  assumes CBd: "claimd CB = dnB"
  obtains obs' CB' pend' where
    "map grout_of (fst (step (gnext_op_c I n obs CB pend) m))
       = fst (step (next_op_r I n obs dnB pend) (grin_of m))"
    and "snd (step (gnext_op_c I n obs CB pend) m) = gnext_op_c I n obs' CB' pend'"
    and "snd (step (next_op_r I n obs dnB pend) (grin_of m))
           = next_op_r I n obs' (claimd CB') pend'"
proof (cases m)
  case (GrVal k j v)
  show ?thesis
  proof (cases "j = 0")
    case True
    show ?thesis
    proof (rule that[of obs CB pend])
      show "map grout_of (fst (step (gnext_op_c I n obs CB pend) m))
              = fst (step (next_op_r I n obs dnB pend) (grin_of m))"
        unfolding GrVal using True by simp
      show "snd (step (gnext_op_c I n obs CB pend) m) = gnext_op_c I n obs CB pend"
        unfolding GrVal using True by simp
      show "snd (step (next_op_r I n obs dnB pend) (grin_of m))
              = next_op_r I n obs (claimd CB) pend"
        unfolding GrVal using True by (simp add: CBd)
    qed
  next
    case nz: False
    show ?thesis
    proof (cases "special_certain Temporal.Future I obs j")
      case True
      show ?thesis
      proof (rule that[of obs CB pend])
        show "map grout_of (fst (step (gnext_op_c I n obs CB pend) m))
                = fst (step (next_op_r I n obs dnB pend) (grin_of m))"
          unfolding GrVal using nz True by simp
        show "snd (step (gnext_op_c I n obs CB pend) m) = gnext_op_c I n obs CB pend"
          unfolding GrVal using nz True by simp
        show "snd (step (next_op_r I n obs dnB pend) (grin_of m))
                = next_op_r I n obs (claimd CB) pend"
          unfolding GrVal using nz True by (simp add: CBd)
      qed
    next
      case False
      show ?thesis
      proof (rule that[of obs CB "pend @ [(v, j)]"])
        show "map grout_of (fst (step (gnext_op_c I n obs CB pend) m))
                = fst (step (next_op_r I n obs dnB pend) (grin_of m))"
          unfolding GrVal using nz False by simp
        show "snd (step (gnext_op_c I n obs CB pend) m)
                = gnext_op_c I n obs CB (pend @ [(v, j)])"
          unfolding GrVal using nz False by simp
        show "snd (step (next_op_r I n obs dnB pend) (grin_of m))
                = next_op_r I n obs (claimd CB) (pend @ [(v, j)])"
          unfolding GrVal using nz False by (simp add: CBd)
      qed
    qed
  qed
next
  case (GrAdv k c)
  show ?thesis
  proof (rule that[of obs "claim_union CB c" pend])
    show "map grout_of (fst (step (gnext_op_c I n obs CB pend) m))
            = fst (step (next_op_r I n obs dnB pend) (grin_of m))"
      unfolding GrAdv by (simp add: gnext_delta_erase CBd claim_union_correct)
    show "snd (step (gnext_op_c I n obs CB pend) m)
            = gnext_op_c I n obs (claim_union CB c) pend"
      unfolding GrAdv by simp
    show "snd (step (next_op_r I n obs dnB pend) (grin_of m))
            = next_op_r I n obs (claimd (claim_union CB c)) pend"
      unfolding GrAdv by (simp add: CBd claim_union_correct)
  qed
next
  case (GrTS i t)
  show ?thesis
  proof (rule that[of "insert_into_obsseq i t obs" CB
      "snd (List.partition (\<lambda>(v, j). special_certain Temporal.Future I
              (insert_into_obsseq i t obs) j) pend)"])
    show "map grout_of (fst (step (gnext_op_c I n obs CB pend) m))
            = fst (step (next_op_r I n obs dnB pend) (grin_of m))"
      unfolding GrTS
      by (simp add: Let_def gnext_delta_erase_ts CBd
            gmap_co_val_erase[OF pn_out_all_Val])
    show "snd (step (gnext_op_c I n obs CB pend) m)
            = gnext_op_c I n (insert_into_obsseq i t obs) CB
                (snd (List.partition (\<lambda>(v, j). special_certain Temporal.Future I
                   (insert_into_obsseq i t obs) j) pend))"
      unfolding GrTS by (simp add: Let_def)
    show "snd (step (next_op_r I n obs dnB pend) (grin_of m))
            = next_op_r I n (insert_into_obsseq i t obs) (claimd CB)
                (snd (List.partition (\<lambda>(v, j). special_certain Temporal.Future I
                   (insert_into_obsseq i t obs) j) pend))"
      unfolding GrTS by (simp add: Let_def CBd)
  qed
qed

theorem gnext_op_c_steps:
  assumes CBd: "claimd CB = dnB"
  shows "map grout_of (fst (steps (gnext_op_c I n obs CB pend) ms))
           = fst (steps (next_op_r I n obs dnB pend) (map grin_of ms))
       \<and> (\<exists>obs' CB' pend'. snd (steps (gnext_op_c I n obs CB pend) ms)
              = gnext_op_c I n obs' CB' pend'
            \<and> snd (steps (next_op_r I n obs dnB pend) (map grin_of ms))
                = next_op_r I n obs' (claimd CB') pend')"
  using CBd
proof (induct ms arbitrary: obs CB pend dnB)
  case Nil
  have st: "snd (steps (gnext_op_c I n obs CB pend) []) = gnext_op_c I n obs CB pend"
    and str: "snd (steps (next_op_r I n obs dnB pend) (map grin_of []))
                = next_op_r I n obs (claimd CB) pend"
    by (simp_all add: Nil.prems)
  show ?case using st str by (auto intro!: exI)
next
  case (Cons m ms)
  obtain obs1 CB1 pend1 where
    o1: "map grout_of (fst (step (gnext_op_c I n obs CB pend) m))
           = fst (step (next_op_r I n obs dnB pend) (grin_of m))"
    and s1: "snd (step (gnext_op_c I n obs CB pend) m) = gnext_op_c I n obs1 CB1 pend1"
    and r1: "snd (step (next_op_r I n obs dnB pend) (grin_of m))
               = next_op_r I n obs1 (claimd CB1) pend1"
    using gnext_op_c_step[where CB = CB and obs = obs and pend = pend and dnB = dnB
            and m = m and I = I and n = n, OF Cons.prems] by blast
  have IH: "map grout_of (fst (steps (gnext_op_c I n obs1 CB1 pend1) ms))
              = fst (steps (next_op_r I n obs1 (claimd CB1) pend1) (map grin_of ms))
          \<and> (\<exists>obs' CB' pend'. snd (steps (gnext_op_c I n obs1 CB1 pend1) ms)
                 = gnext_op_c I n obs' CB' pend'
               \<and> snd (steps (next_op_r I n obs1 (claimd CB1) pend1) (map grin_of ms))
                   = next_op_r I n obs' (claimd CB') pend')"
    by (rule Cons.hyps[OF refl])
  show ?case
    unfolding steps_Cons[of "gnext_op_c I n obs CB pend" m]
              list.map(2)
              steps_Cons[of "next_op_r I n obs dnB pend" "grin_of m"]
    using o1 s1 r1 IH by auto
qed

lemma gnext_step_c_pure:
  "GoAdv c \<in> set (fst (gnext_step_c I n obs CB pend m)) \<Longrightarrow> tpure n c"
  by (cases m)
     (auto simp: Let_def gtpure_next_minus
           dest!: gco_val_GoAdvD1 gco_val_GoAdvD2 split: if_splits)

lemma gnext_op_c_next:
  obtains obs' CB' pend' where
    "snd (step (gnext_op_c I n obs CB pend) m) = gnext_op_c I n obs' CB' pend'"
proof -
  obtain obs' CB' pend' where e: "snd (gnext_step_c I n obs CB pend m) = (obs', CB', pend')"
    using prod_cases3 by blast
  show thesis by (rule that[of obs' CB' pend']) (simp add: e)
qed

lemma gnext_op_c_pure_run:
  "GoAdv c \<in> set (fst (steps (gnext_op_c I n obs CB pend) ms)) \<Longrightarrow> tpure n c"
proof (induct ms arbitrary: obs CB pend)
  case Nil thus ?case by simp
next
  case (Cons m ms)
  obtain obs' CB' pend' where nx:
    "snd (step (gnext_op_c I n obs CB pend) m) = gnext_op_c I n obs' CB' pend'"
    by (rule gnext_op_c_next)
  from Cons.prems consider
      (hd) "GoAdv c \<in> set (fst (step (gnext_op_c I n obs CB pend) m))"
    | (tl) "GoAdv c \<in> set (fst (steps (snd (step (gnext_op_c I n obs CB pend) m)) ms))"
    unfolding steps_Cons by auto
  then show ?case
  proof cases
    case hd
    hence "GoAdv c \<in> set (fst (gnext_step_c I n obs CB pend m))" by simp
    thus ?thesis by (rule gnext_step_c_pure)
  next
    case tl
    thus ?thesis unfolding nx by (rule Cons.hyps)
  qed
qed

theorem gnext_op_c_csim:
  assumes CBd: "claimd CB = dnB"
  shows "gcsim grin_of P n (gnext_op_c I n obs CB pend) (next_op_r I n obs dnB pend)"
  unfolding gcsim_def
  using gnext_op_c_steps[OF CBd] gnext_op_c_pure_run by blast

end

context settled_relo
begin

subsection \<open>The sixth station, generically: Union\<close>

text \<open>The first station of the relocation tier, and the first binary one.  Its advance
  emission is the incoming claim intersected with the other child's accumulated claim under the
  sibling column permutation, so it consumes @{const claim_relo} and the arity purity that the
  relocation's length guard is absorbed by.\<close>

lemma gclaim_inter_relo:
  assumes sub: "set xs \<subseteq> set zs" and dx: "distinct xs" and dz: "distinct zs"
      and pc: "tpure (length zs) c"
  shows "claimd (claim_inter c (claim_relo xs zs d))
           = {(u, i). (u, i) \<in> claimd c \<and> (perm_tuple zs xs u, i) \<in> claimd d}"
  unfolding claim_inter_correct claim_relo_claimd[OF sub dx dz]
  using pc unfolding tpure_def by auto

fun gunion_step_c ::
  "(2 \<Rightarrow> ('s \<times> region) list) \<Rightarrow> (2 \<Rightarrow> nat list) \<Rightarrow> (tp \<rightharpoonup> event_data list set)
     \<Rightarrow> (2, 's) gcrinput
     \<Rightarrow> 's gcroutput list \<times> ((2 \<Rightarrow> ('s \<times> region) list) \<times> (tp \<rightharpoonup> event_data list set))" where
  "gunion_step_c DN attrs X (GrVal k i v) =
     (let v' = (if k = 1 then v else perm_tuple (attrs 2) (attrs 1) v) in
      ((if v' \<in> (case X i of Some S \<Rightarrow> S | None \<Rightarrow> {}) then [] else [GoVal i v']),
       (DN, X(i \<mapsto> (case X i of Some S \<Rightarrow> insert v' S | None \<Rightarrow> {v'})))))"
| "gunion_step_c DN attrs X (GrAdv k c) =
     ([GoAdv (if k = 1 then claim_inter c (claim_relo (attrs 2) (attrs 1) (DN 2))
              else claim_inter (DN 1) (claim_relo (attrs 2) (attrs 1) c))],
      (DN(k := claim_union (DN k) c), X))"
| "gunion_step_c DN attrs X (GrTS i t) = ([], (DN, X))"

primcorec gunion_op_c ::
  "(2 \<Rightarrow> ('s \<times> region) list) \<Rightarrow> (2 \<Rightarrow> nat list) \<Rightarrow> (tp \<rightharpoonup> event_data list set)
     \<Rightarrow> ((2, 's) gcrinput, 's gcroutput) op" where
  "gunion_op_c DN attrs X = Op (\<lambda>x.
     (fst (gunion_step_c DN attrs X x),
      gunion_op_c (fst (snd (gunion_step_c DN attrs X x))) attrs
                 (snd (snd (gunion_step_c DN attrs X x)))))"

lemma gunion_op_c_step:
  assumes DN: "\<And>k. claimd (DN k) = dn k"
      and sub: "set (attrs 2) \<subseteq> set (attrs 1)"
      and d1: "distinct (attrs 1)" and d2: "distinct (attrs 2)"
      and p1: "tpure (length (attrs 1)) (DN 1)"
      and mb: "\<And>k c. m = GrAdv k c \<Longrightarrow>
                 tpure (length (attrs 1)) c \<or> k \<noteq> 1"
      and mb2: "\<And>k c. m = GrAdv k c \<Longrightarrow> k = 1 \<or> tpure (length (attrs 1)) (claim_relo (attrs 2) (attrs 1) c)"
  obtains DN' X' where
    "map grout_of (fst (step (gunion_op_c DN attrs X) m))
       = fst (step (union_op_r dn attrs X) (grin_of m))"
    and "snd (step (gunion_op_c DN attrs X) m) = gunion_op_c DN' attrs X'"
    and "snd (step (union_op_r dn attrs X) (grin_of m))
           = union_op_r (\<lambda>k. claimd (DN' k)) attrs X'"
    and "tpure (length (attrs 1)) (DN' 1)"
proof -
  have dneq: "dn = (\<lambda>k. claimd (DN k))" using DN by (auto simp: fun_eq_iff)
  show ?thesis
  proof (cases m)
  case (GrVal k i v)
  show ?thesis
  proof (rule that[of DN "X(i \<mapsto> (case X i of Some S \<Rightarrow>
      insert (if k = 1 then v else perm_tuple (attrs 2) (attrs 1) v) S
    | None \<Rightarrow> {if k = 1 then v else perm_tuple (attrs 2) (attrs 1) v}))"])
    show "map grout_of (fst (step (gunion_op_c DN attrs X) m))
            = fst (step (union_op_r dn attrs X) (grin_of m))"
      unfolding GrVal by (simp add: Let_def)
    show "snd (step (gunion_op_c DN attrs X) m) = gunion_op_c DN attrs (X(i \<mapsto> (case X i of
        Some S \<Rightarrow> insert (if k = 1 then v else perm_tuple (attrs 2) (attrs 1) v) S
      | None \<Rightarrow> {if k = 1 then v else perm_tuple (attrs 2) (attrs 1) v})))"
      unfolding GrVal by (simp add: Let_def)
    show "snd (step (union_op_r dn attrs X) (grin_of m))
            = union_op_r (\<lambda>k. claimd (DN k)) attrs (X(i \<mapsto> (case X i of
        Some S \<Rightarrow> insert (if k = 1 then v else perm_tuple (attrs 2) (attrs 1) v) S
      | None \<Rightarrow> {if k = 1 then v else perm_tuple (attrs 2) (attrs 1) v})))"
      unfolding GrVal dneq by (simp add: Let_def)
    show "tpure (length (attrs 1)) (DN 1)" by (rule p1)
  qed
next
  case (GrAdv k c)
  show ?thesis
  proof (cases "k = 1")
    case True
    have pc: "tpure (length (attrs 1)) c" using mb GrAdv True by blast
    show ?thesis
    proof (rule that[of "DN(k := claim_union (DN k) c)" X])
      have "claimd (claim_inter c (claim_relo (attrs 2) (attrs 1) (DN 2)))
              = {(u, i). (u, i) \<in> claimd c
                  \<and> (perm_tuple (attrs 1) (attrs 2) u, i) \<in> claimd (DN 2)}"
        by (rule gclaim_inter_relo[OF sub d2 d1 pc])
      thus "map grout_of (fst (step (gunion_op_c DN attrs X) m))
              = fst (step (union_op_r dn attrs X) (grin_of m))"
        unfolding GrAdv dneq using True by simp
      show "snd (step (gunion_op_c DN attrs X) m)
              = gunion_op_c (DN(k := claim_union (DN k) c)) attrs X"
        unfolding GrAdv by simp
      show "snd (step (union_op_r dn attrs X) (grin_of m))
              = union_op_r (\<lambda>k'. claimd ((DN(k := claim_union (DN k) c)) k')) attrs X"
        unfolding GrAdv dneq
        by (auto simp: fun_eq_iff claim_union_correct
              intro!: arg_cong[where f = "\<lambda>d. union_op_r d attrs X"])
      show "tpure (length (attrs 1)) ((DN(k := claim_union (DN k) c)) 1)"
        using True p1 pc by (simp add: tpure_union)
    qed
  next
    case False
    have pc2: "tpure (length (attrs 1)) (claim_relo (attrs 2) (attrs 1) c)"
      using mb2 GrAdv False by blast
    show ?thesis
    proof (rule that[of "DN(k := claim_union (DN k) c)" X])
      have "claimd (claim_inter (DN 1) (claim_relo (attrs 2) (attrs 1) c))
              = {(u, i). (u, i) \<in> claimd (DN 1)
                  \<and> (perm_tuple (attrs 1) (attrs 2) u, i) \<in> claimd c}"
        by (rule gclaim_inter_relo[OF sub d2 d1 p1])
      thus "map grout_of (fst (step (gunion_op_c DN attrs X) m))
              = fst (step (union_op_r dn attrs X) (grin_of m))"
        unfolding GrAdv dneq using False by simp
      show "snd (step (gunion_op_c DN attrs X) m)
              = gunion_op_c (DN(k := claim_union (DN k) c)) attrs X"
        unfolding GrAdv by simp
      show "snd (step (union_op_r dn attrs X) (grin_of m))
              = union_op_r (\<lambda>k'. claimd ((DN(k := claim_union (DN k) c)) k')) attrs X"
        unfolding GrAdv dneq
        by (auto simp: fun_eq_iff claim_union_correct
              intro!: arg_cong[where f = "\<lambda>d. union_op_r d attrs X"])
      show "tpure (length (attrs 1)) ((DN(k := claim_union (DN k) c)) 1)"
        using False p1 by simp
    qed
  qed
next
  case (GrTS i t)
  show ?thesis
  proof (rule that[of DN X])
    show "map grout_of (fst (step (gunion_op_c DN attrs X) m))
            = fst (step (union_op_r dn attrs X) (grin_of m))"
      unfolding GrTS by simp
    show "snd (step (gunion_op_c DN attrs X) m) = gunion_op_c DN attrs X"
      unfolding GrTS by simp
    show "snd (step (union_op_r dn attrs X) (grin_of m))
            = union_op_r (\<lambda>k. claimd (DN k)) attrs X"
      unfolding GrTS dneq by simp
    show "tpure (length (attrs 1)) (DN 1)" by (rule p1)
  qed
  qed
qed

theorem gunion_op_c_steps:
  assumes DN: "\<And>k. claimd (DN k) = dn k"
      and sub: "set (attrs 2) \<subseteq> set (attrs 1)"
      and d1: "distinct (attrs 1)" and d2: "distinct (attrs 2)"
      and p1: "tpure (length (attrs 1)) (DN 1)"
      and mbs: "\<forall>c. GrAdv 1 c \<in> set ms \<longrightarrow> tpure (length (attrs 1)) c"
      and mbs2: "\<forall>k c. GrAdv k c \<in> set ms \<longrightarrow> k \<noteq> 1 \<longrightarrow>
                   tpure (length (attrs 1)) (claim_relo (attrs 2) (attrs 1) c)"
  shows "map grout_of (fst (steps (gunion_op_c DN attrs X) ms))
           = fst (steps (union_op_r dn attrs X) (map grin_of ms))
       \<and> (\<exists>DN' X'. snd (steps (gunion_op_c DN attrs X) ms) = gunion_op_c DN' attrs X'
             \<and> snd (steps (union_op_r dn attrs X) (map grin_of ms))
                 = union_op_r (\<lambda>k. claimd (DN' k)) attrs X')"
  using DN p1 mbs mbs2
proof (induct ms arbitrary: DN dn X)
  case Nil
  have "union_op_r dn attrs X = union_op_r (\<lambda>k. claimd (DN k)) attrs X"
    by (simp add: fun_eq_iff Nil.prems(1))
  thus ?case by auto
next
  case (Cons m ms)
  have mb: "\<And>k c. m = GrAdv k c \<Longrightarrow> tpure (length (attrs 1)) c \<or> k \<noteq> 1"
    using Cons.prems(3) by auto
  have mb2: "\<And>k c. m = GrAdv k c \<Longrightarrow> k = 1 \<or>
               tpure (length (attrs 1)) (claim_relo (attrs 2) (attrs 1) c)"
    using Cons.prems(4) by auto
  obtain DN1 X1 where
    o1: "map grout_of (fst (step (gunion_op_c DN attrs X) m))
           = fst (step (union_op_r dn attrs X) (grin_of m))"
    and s1: "snd (step (gunion_op_c DN attrs X) m) = gunion_op_c DN1 attrs X1"
    and r1: "snd (step (union_op_r dn attrs X) (grin_of m))
               = union_op_r (\<lambda>k. claimd (DN1 k)) attrs X1"
    and pp1: "tpure (length (attrs 1)) (DN1 1)"
    using gunion_op_c_step[where DN = DN and dn = dn and attrs = attrs and X = X and m = m,
            OF Cons.prems(1) sub d1 d2 Cons.prems(2) mb mb2] by blast
  have tails: "\<forall>c. GrAdv 1 c \<in> set ms \<longrightarrow> tpure (length (attrs 1)) c"
    and tails2: "\<forall>k c. GrAdv k c \<in> set ms \<longrightarrow> k \<noteq> 1 \<longrightarrow>
                   tpure (length (attrs 1)) (claim_relo (attrs 2) (attrs 1) c)"
    using Cons.prems(3,4) by auto
  define dn1 where "dn1 = (\<lambda>k. claimd (DN1 k))"
  have dn1e: "\<And>k. claimd (DN1 k) = dn1 k" by (simp add: dn1_def)
  have IH: "map grout_of (fst (steps (gunion_op_c DN1 attrs X1) ms))
              = fst (steps (union_op_r dn1 attrs X1) (map grin_of ms))
          \<and> (\<exists>DN' X'. snd (steps (gunion_op_c DN1 attrs X1) ms) = gunion_op_c DN' attrs X'
                \<and> snd (steps (union_op_r dn1 attrs X1) (map grin_of ms))
                    = union_op_r (\<lambda>k. claimd (DN' k)) attrs X')"
  proof (rule Cons.hyps)
    show "\<And>k. claimd (DN1 k) = dn1 k" by (rule dn1e)
    show "tpure (length (attrs 1)) (DN1 1)" by (rule pp1)
    show "\<forall>c. GrAdv 1 c \<in> set ms \<longrightarrow> tpure (length (attrs 1)) c"
      by (rule tails)
    show "\<forall>k c. GrAdv k c \<in> set ms \<longrightarrow> k \<noteq> 1 \<longrightarrow>
            tpure (length (attrs 1)) (claim_relo (attrs 2) (attrs 1) c)"
      by (rule tails2)
  qed
  show ?case
    unfolding steps_Cons[of "gunion_op_c DN attrs X" m]
              list.map(2) steps_Cons[of "union_op_r dn attrs X" "grin_of m"]
    using o1 s1 r1 IH by (auto simp: dn1_def)
qed

lemma gunion_step_c_pure:
  assumes p1: "tpure (length (attrs 1)) (DN 1)"
      and mb: "\<And>k c'. m = GrAdv k c' \<Longrightarrow> tpure (length (attrs (k :: 2))) c'"
      and mem: "GoAdv c \<in> set (fst (gunion_step_c DN attrs X m))"
  shows "tpure (length (attrs 1)) c"
proof (cases m)
  case (GrVal k i v)
  show ?thesis using mem unfolding GrVal by (auto simp: Let_def split: if_splits)
next
  case (GrAdv k c')
  show ?thesis
  proof (cases "k = 1")
    case True
    have ceq: "c = claim_inter c' (claim_relo (attrs 2) (attrs 1) (DN 2))"
      using mem unfolding GrAdv using True by auto
    have "tpure (length (attrs 1)) c'" using mb[OF GrAdv] True by simp
    thus ?thesis unfolding ceq by (rule tpure_inter1)
  next
    case False
    have ceq: "c = claim_inter (DN 1) (claim_relo (attrs 2) (attrs 1) c')"
      using mem unfolding GrAdv using False by auto
    show ?thesis unfolding ceq by (rule tpure_inter1[OF p1])
  qed
next
  case (GrTS i t)
  show ?thesis using mem unfolding GrTS by simp
qed

lemma gunion_state_pure:
  assumes p1: "tpure (length (attrs 1)) (DN 1)"
      and mb: "\<And>k c'. m = GrAdv k c' \<Longrightarrow> tpure (length (attrs (k :: 2))) c'"
  shows "tpure (length (attrs 1)) (fst (snd (gunion_step_c DN attrs X m)) 1)"
proof (cases m)
  case (GrVal k i v)
  show ?thesis unfolding GrVal by (simp add: Let_def p1)
next
  case (GrAdv k c')
  show ?thesis
  proof (cases "k = 1")
    case True
    show ?thesis unfolding GrAdv using True
      by (simp add: tpure_union[OF p1 mb[OF GrAdv, unfolded True]])
  next
    case False
    show ?thesis unfolding GrAdv using False by (simp add: p1)
  qed
next
  case (GrTS i t)
  show ?thesis unfolding GrTS by (simp add: p1)
qed

lemma gunion_op_c_pure_run:
  shows "tpure (length (attrs 1)) (DN 1) \<Longrightarrow>
    (\<forall>m \<in> set ms. (case m of GrAdv k c' \<Rightarrow> tpure (length (attrs k)) c' | _ \<Rightarrow> True)) \<Longrightarrow>
    GoAdv c \<in> set (fst (steps (gunion_op_c DN attrs X) ms))
      \<Longrightarrow> tpure (length (attrs 1)) c"
proof (induct ms arbitrary: DN X)
  case Nil thus ?case by simp
next
  case (Cons m ms)
  have mb: "\<And>k c'. m = GrAdv k c' \<Longrightarrow> tpure (length (attrs (k :: 2))) c'"
    using Cons.prems(2) by auto
  have nx: "snd (step (gunion_op_c DN attrs X) m)
              = gunion_op_c (fst (snd (gunion_step_c DN attrs X m))) attrs
                           (snd (snd (gunion_step_c DN attrs X m)))"
    by simp
  from Cons.prems(3) consider
      (hd) "GoAdv c \<in> set (fst (step (gunion_op_c DN attrs X) m))"
    | (tl) "GoAdv c \<in> set (fst (steps (snd (step (gunion_op_c DN attrs X) m)) ms))"
    unfolding steps_Cons by auto
  then show ?case
  proof cases
    case hd
    have memh: "GoAdv c \<in> set (fst (gunion_step_c DN attrs X m))" using hd by simp
    show ?thesis
      by (rule gunion_step_c_pure[where DN = DN and attrs = attrs and X = X and m = m,
            OF Cons.prems(1) mb memh])
  next
    case tl
    show ?thesis
      by (rule Cons.hyps[OF
            gunion_state_pure[where DN = DN and attrs = attrs and X = X and m = m,
              OF Cons.prems(1) mb] _ tl[unfolded nx]])
         (use Cons.prems(2) in auto)
  qed
qed

theorem gunion_op_c_csim:
  assumes DN: "\<And>k. claimd (DN k) = dn k"
      and sub: "set (attrs 2) \<subseteq> set (attrs 1)"
      and d1: "distinct (attrs 1)" and d2: "distinct (attrs 2)"
      and p1: "tpure (length (attrs 1)) (DN 1)"
      and Pex: "\<And>m. P m \<Longrightarrow> (case m of GrAdv k c \<Rightarrow> tpure (length (attrs k)) c | _ \<Rightarrow> True)"
  shows "gcsim grin_of P (length (attrs 1)) (gunion_op_c DN attrs X) (union_op_r dn attrs X)"
  unfolding gcsim_def
proof (intro allI impI)
  fix ms :: "(2, 's) gcrinput list" assume pms: "\<forall>m \<in> set ms. P m"
  have pmsc: "\<forall>m \<in> set ms. (case m of GrAdv k c \<Rightarrow> tpure (length (attrs k)) c | _ \<Rightarrow> True)"
    using pms Pex by blast
  have mbs: "\<forall>c. GrAdv 1 c \<in> set ms \<longrightarrow> tpure (length (attrs 1)) c"
    using pmsc by fastforce
  have mbs2: "\<forall>k c. GrAdv k c \<in> set ms \<longrightarrow> k \<noteq> 1 \<longrightarrow>
                tpure (length (attrs 1)) (claim_relo (attrs 2) (attrs 1) c)"
    using tpure_claim_relo by blast
  show "map grout_of (fst (steps (gunion_op_c DN attrs X) ms))
          = fst (steps (union_op_r dn attrs X) (map grin_of ms))
      \<and> (\<forall>c. GoAdv c \<in> set (fst (steps (gunion_op_c DN attrs X) ms))
           \<longrightarrow> tpure (length (attrs 1)) c)"
  proof (intro conjI allI impI)
    show "map grout_of (fst (steps (gunion_op_c DN attrs X) ms))
            = fst (steps (union_op_r dn attrs X) (map grin_of ms))"
      using gunion_op_c_steps[where DN = DN and dn = dn and attrs = attrs and X = X
              and ms = ms, OF DN sub d1 d2 p1 mbs mbs2] by blast
  next
    fix c assume "GoAdv c \<in> set (fst (steps (gunion_op_c DN attrs X) ms))"
    thus "tpure (length (attrs 1)) c"
      by (rule gunion_op_c_pure_run[where DN = DN and attrs = attrs and X = X and ms = ms,
            OF p1 pmsc])
  qed
qed
subsection \<open>The seventh station, generically: Join\<close>

text \<open>The join's advance emission is the delta of the relational join of the two accumulated
  sets.  At claim level the join relocates both children to the merged layout and intersects,
  the delta is @{const selector.claim_minus}, and the bound that difference needs is the state's
  own @{const bclaim}.\<close>

definition gclaim_join ::
  "(2 \<Rightarrow> nat list) \<Rightarrow> ('s \<times> region) list \<Rightarrow> ('s \<times> region) list
     \<Rightarrow> ('s \<times> region) list" where
  "gclaim_join attrs ca cb =
     claim_inter (claim_relo (attrs 1) (sane_union (attrs 1) (attrs 2)) ca)
                   (claim_relo (attrs 2) (sane_union (attrs 1) (attrs 2)) cb)"

lemma gclaim_join_JOIN:
  assumes d1: "distinct (attrs 1)" and d2: "distinct (attrs 2)"
      and pa: "tpure (length (attrs 1)) ca" and pb: "tpure (length (attrs 2)) cb"
  shows "claimd (gclaim_join attrs ca cb) = JOIN attrs (claimd ca) (claimd cb)"
proof -
  let ?az = "sane_union (attrs 1) (attrs 2)"
  have dz: "distinct ?az" using d1 by simp
  have s1: "set (attrs 1) \<subseteq> set ?az" and s2: "set (attrs 2) \<subseteq> set ?az" by auto
  have pA: "\<And>v i. (v, i) \<in> claimd ca \<Longrightarrow> length v = length (attrs 1)"
    using pa unfolding tpure_def by auto
  have pB: "\<And>w i. (w, i) \<in> claimd cb \<Longrightarrow> length w = length (attrs 2)"
    using pb unfolding tpure_def by auto
  have "claimd (gclaim_join attrs ca cb)
          = {(u, i). length u = length ?az
              \<and> (perm_tuple ?az (attrs 1) u, i) \<in> claimd ca
              \<and> (perm_tuple ?az (attrs 2) u, i) \<in> claimd cb}"
    unfolding gclaim_join_def claim_inter_correct
      claim_relo_claimd[OF s1 d1 dz] claim_relo_claimd[OF s2 d2 dz] by auto
  also have "... = JOIN attrs (claimd ca) (claimd cb)"
    using JOIN_perm[OF d1 d2 pA pB] by simp
  finally show ?thesis .
qed

lemma gbclaim_claim_join: "bclaim N ca \<Longrightarrow> bclaim N (gclaim_join attrs ca cb)"
  unfolding gclaim_join_def by (intro gbclaim_inter1 bclaim_relo)

lemma gtpure_claim_join:
  assumes d1: "distinct (attrs 1)"
  shows "tpure (length (sane_union (attrs 1) (attrs 2))) (gclaim_join attrs ca cb)"
proof -
  let ?az = "sane_union (attrs 1) (attrs 2)"
  have dz: "distinct ?az" using d1 by simp
  have s1: "set (attrs 1) \<subseteq> set ?az" by auto
  show ?thesis
    unfolding tpure_def gclaim_join_def claim_inter_correct
      claim_relo_claimd[OF s1 d1 dz] by auto
qed

fun gjoin_step_c ::
  "(2 \<Rightarrow> ('s \<times> region) list) \<Rightarrow> (2 \<Rightarrow> nat list)
     \<Rightarrow> (2 \<Rightarrow> (tp \<rightharpoonup> event_data list list)) \<Rightarrow> (2, 's) gcrinput
     \<Rightarrow> 's gcroutput list \<times> ((2 \<Rightarrow> ('s \<times> region) list) \<times> (2 \<Rightarrow> (tp \<rightharpoonup> event_data list list)))" where
  "gjoin_step_c DN attrs bufs (GrVal k i v) =
     (let k' = (if k = 1 then 2 else 1);
          join_res = (if k = 1
            then join_with_buffer_rhs (attrs k) v (attrs k') (get_buf_epoch k' i bufs)
            else join_with_buffer_lhs (attrs k') (get_buf_epoch k' i bufs) (attrs k) v)
      in ((if v \<in> case_option {} set (bufs k i) then [] else map (GoVal i) join_res),
          (DN, add_to_buf k i v bufs)))"
| "gjoin_step_c DN attrs bufs (GrAdv k c) =
     ([GoAdv (claim_minus
        (cbound (gclaim_join attrs ((DN(k := claim_union (DN k) c)) 1)
                                  ((DN(k := claim_union (DN k) c)) 2)))
        (gclaim_join attrs ((DN(k := claim_union (DN k) c)) 1)
                          ((DN(k := claim_union (DN k) c)) 2))
        (gclaim_join attrs (DN 1) (DN 2)))],
      (DN(k := claim_union (DN k) c), bufs))"
| "gjoin_step_c DN attrs bufs (GrTS i t) = ([], (DN, bufs))"

primcorec gjoin_op_c ::
  "(2 \<Rightarrow> ('s \<times> region) list) \<Rightarrow> (2 \<Rightarrow> nat list)
     \<Rightarrow> (2 \<Rightarrow> (tp \<rightharpoonup> event_data list list)) \<Rightarrow> ((2, 's) gcrinput, 's gcroutput) op" where
  "gjoin_op_c DN attrs bufs = Op (\<lambda>x.
     (fst (gjoin_step_c DN attrs bufs x),
      gjoin_op_c (fst (snd (gjoin_step_c DN attrs bufs x))) attrs
                (snd (snd (gjoin_step_c DN attrs bufs x)))))"

lemma gjoin_op_c_step:
  assumes DN: "\<And>k. claimd (DN k) = dn k"
      and d1: "distinct (attrs 1)" and d2: "distinct (attrs 2)"
      and p1: "tpure (length (attrs 1)) (DN 1)" and p2: "tpure (length (attrs 2)) (DN 2)"
      and mb: "\<And>k c. m = GrAdv k c \<Longrightarrow> tpure (length (attrs k)) c"
  obtains DN' bufs' where
    "map grout_of (fst (step (gjoin_op_c DN attrs bufs) m))
       = fst (step (join_op_r dn attrs bufs) (grin_of m))"
    and "snd (step (gjoin_op_c DN attrs bufs) m) = gjoin_op_c DN' attrs bufs'"
    and "snd (step (join_op_r dn attrs bufs) (grin_of m))
           = join_op_r (\<lambda>k. claimd (DN' k)) attrs bufs'"
    and "tpure (length (attrs 1)) (DN' 1)" and "tpure (length (attrs 2)) (DN' 2)"
proof -
  have dneq: "dn = (\<lambda>k. claimd (DN k))" using DN by (auto simp: fun_eq_iff)
  show ?thesis
  proof (cases m)
    case (GrVal k i v)
    show ?thesis
    proof (rule that[of DN "add_to_buf k i v bufs"])
      show "map grout_of (fst (step (gjoin_op_c DN attrs bufs) m))
              = fst (step (join_op_r dn attrs bufs) (grin_of m))"
        unfolding GrVal by (simp add: Let_def comp_def)
      show "snd (step (gjoin_op_c DN attrs bufs) m)
              = gjoin_op_c DN attrs (add_to_buf k i v bufs)"
        unfolding GrVal by (simp add: Let_def)
      show "snd (step (join_op_r dn attrs bufs) (grin_of m))
              = join_op_r (\<lambda>k. claimd (DN k)) attrs (add_to_buf k i v bufs)"
        unfolding GrVal dneq by (simp add: Let_def)
    qed (rule p1 p2)+
  next
    case (GrAdv k c)
    have pc: "tpure (length (attrs k)) c" using mb GrAdv by blast
    let ?DN' = "DN(k := claim_union (DN k) c)"
    have p1': "tpure (length (attrs 1)) (?DN' 1)"
      using p1 pc tpure_union by (cases "k = 1") auto
    have p2': "tpure (length (attrs 2)) (?DN' 2)"
      using p2 pc tpure_union by (cases "k = 2") auto
    show ?thesis
    proof (rule that[of ?DN' bufs])
      have "claimd (claim_minus (cbound (gclaim_join attrs (?DN' 1) (?DN' 2)))
              (gclaim_join attrs (?DN' 1) (?DN' 2)) (gclaim_join attrs (DN 1) (DN 2)))
              = JOIN attrs (claimd (?DN' 1)) (claimd (?DN' 2))
                - JOIN attrs (claimd (DN 1)) (claimd (DN 2))"
        unfolding claim_minus_correct[OF bclaim_cbound]
          gclaim_join_JOIN[OF d1 d2 p1' p2'] gclaim_join_JOIN[OF d1 d2 p1 p2] ..
      moreover have "claimd (?DN' 1) = (dn(k := dn k \<union> claimd c)) 1"
        and "claimd (?DN' 2) = (dn(k := dn k \<union> claimd c)) 2"
        by (auto simp: claim_union_correct DN)
      ultimately show "map grout_of (fst (step (gjoin_op_c DN attrs bufs) m))
              = fst (step (join_op_r dn attrs bufs) (grin_of m))"
        unfolding GrAdv dneq by (simp add: claim_union_correct)
      show "snd (step (gjoin_op_c DN attrs bufs) m) = gjoin_op_c ?DN' attrs bufs"
        unfolding GrAdv by simp
      show "snd (step (join_op_r dn attrs bufs) (grin_of m))
              = join_op_r (\<lambda>k'. claimd (?DN' k')) attrs bufs"
        unfolding GrAdv dneq
        by (auto simp: fun_eq_iff claim_union_correct
              intro!: arg_cong[where f = "\<lambda>d. join_op_r d attrs bufs"])
    qed (rule p1' p2')+
  next
    case (GrTS i t)
    show ?thesis
    proof (rule that[of DN bufs])
      show "map grout_of (fst (step (gjoin_op_c DN attrs bufs) m))
              = fst (step (join_op_r dn attrs bufs) (grin_of m))"
        unfolding GrTS by simp
      show "snd (step (gjoin_op_c DN attrs bufs) m) = gjoin_op_c DN attrs bufs"
        unfolding GrTS by simp
      show "snd (step (join_op_r dn attrs bufs) (grin_of m))
              = join_op_r (\<lambda>k. claimd (DN k)) attrs bufs"
        unfolding GrTS dneq by simp
    qed (rule p1 p2)+
  qed
qed

theorem gjoin_op_c_steps:
  assumes DN: "\<And>k. claimd (DN k) = dn k"
      and d1: "distinct (attrs 1)" and d2: "distinct (attrs 2)"
      and p1: "tpure (length (attrs 1)) (DN 1)" and p2: "tpure (length (attrs 2)) (DN 2)"
      and mbs: "\<forall>k c. GrAdv k c \<in> set ms \<longrightarrow> tpure (length (attrs k)) c"
  shows "map grout_of (fst (steps (gjoin_op_c DN attrs bufs) ms))
           = fst (steps (join_op_r dn attrs bufs) (map grin_of ms))
       \<and> (\<exists>DN' bufs'. snd (steps (gjoin_op_c DN attrs bufs) ms) = gjoin_op_c DN' attrs bufs'
             \<and> snd (steps (join_op_r dn attrs bufs) (map grin_of ms))
                 = join_op_r (\<lambda>k. claimd (DN' k)) attrs bufs')"
  using DN p1 p2 mbs
proof (induct ms arbitrary: DN dn bufs)
  case Nil
  have "join_op_r dn attrs bufs = join_op_r (\<lambda>k. claimd (DN k)) attrs bufs"
    by (simp add: fun_eq_iff Nil.prems(1))
  thus ?case by auto
next
  case (Cons m ms)
  have mb: "\<And>k c. m = GrAdv k c \<Longrightarrow> tpure (length (attrs k)) c"
    using Cons.prems(4) by auto
  obtain DN1 bufs1 where
    o1: "map grout_of (fst (step (gjoin_op_c DN attrs bufs) m))
           = fst (step (join_op_r dn attrs bufs) (grin_of m))"
    and s1: "snd (step (gjoin_op_c DN attrs bufs) m) = gjoin_op_c DN1 attrs bufs1"
    and r1: "snd (step (join_op_r dn attrs bufs) (grin_of m))
               = join_op_r (\<lambda>k. claimd (DN1 k)) attrs bufs1"
    and pp1: "tpure (length (attrs 1)) (DN1 1)" and pp2: "tpure (length (attrs 2)) (DN1 2)"
    using gjoin_op_c_step[where DN = DN and dn = dn and attrs = attrs and bufs = bufs and m = m,
            OF Cons.prems(1) d1 d2 Cons.prems(2,3) mb] by blast
  have tails: "\<forall>k c. GrAdv k c \<in> set ms \<longrightarrow> tpure (length (attrs k)) c"
    using Cons.prems(4) by auto
  have IH: "map grout_of (fst (steps (gjoin_op_c DN1 attrs bufs1) ms))
              = fst (steps (join_op_r (\<lambda>k. claimd (DN1 k)) attrs bufs1) (map grin_of ms))
          \<and> (\<exists>DN' bufs'. snd (steps (gjoin_op_c DN1 attrs bufs1) ms)
                = gjoin_op_c DN' attrs bufs'
             \<and> snd (steps (join_op_r (\<lambda>k. claimd (DN1 k)) attrs bufs1) (map grin_of ms))
                 = join_op_r (\<lambda>k. claimd (DN' k)) attrs bufs')"
    by (rule Cons.hyps[OF _ pp1 pp2 tails]) simp
  show ?case
    unfolding steps_Cons[of "gjoin_op_c DN attrs bufs" m]
              list.map(2) steps_Cons[of "join_op_r dn attrs bufs" "grin_of m"]
    using o1 s1 r1 IH by auto
qed

lemma gjoin_step_c_pure:
  assumes d1: "distinct (attrs 1)"
      and mem: "GoAdv c \<in> set (fst (gjoin_step_c DN attrs bufs m))"
  shows "tpure (length (sane_union (attrs 1) (attrs 2))) c"
proof (cases m)
  case (GrVal k i v)
  show ?thesis using mem unfolding GrVal by (auto simp: Let_def split: if_splits)
next
  case (GrAdv k c')
  have ceq: "c = claim_minus
      (cbound (gclaim_join attrs ((DN(k := claim_union (DN k) c')) 1)
                                ((DN(k := claim_union (DN k) c')) 2)))
      (gclaim_join attrs ((DN(k := claim_union (DN k) c')) 1)
                        ((DN(k := claim_union (DN k) c')) 2))
      (gclaim_join attrs (DN 1) (DN 2))"
    using mem unfolding GrAdv by auto
  show ?thesis unfolding ceq
    by (rule tpure_minus[OF gtpure_claim_join[where attrs = attrs, OF d1]
          bclaim_cbound])
next
  case (GrTS i t)
  show ?thesis using mem unfolding GrTS by simp
qed

lemma gjoin_op_c_pure_run:
  assumes d1: "distinct (attrs 1)"
  shows "GoAdv c \<in> set (fst (steps (gjoin_op_c DN attrs bufs) ms))
           \<Longrightarrow> tpure (length (sane_union (attrs 1) (attrs 2))) c"
proof (induct ms arbitrary: DN bufs)
  case Nil thus ?case by simp
next
  case (Cons m ms)
  have nx: "snd (step (gjoin_op_c DN attrs bufs) m)
              = gjoin_op_c (fst (snd (gjoin_step_c DN attrs bufs m))) attrs
                          (snd (snd (gjoin_step_c DN attrs bufs m)))"
    by simp
  from Cons.prems consider
      (hd) "GoAdv c \<in> set (fst (step (gjoin_op_c DN attrs bufs) m))"
    | (tl) "GoAdv c \<in> set (fst (steps (snd (step (gjoin_op_c DN attrs bufs) m)) ms))"
    unfolding steps_Cons by auto
  then show ?case
  proof cases
    case hd
    have memh: "GoAdv c \<in> set (fst (gjoin_step_c DN attrs bufs m))" using hd by simp
    show ?thesis
      by (rule gjoin_step_c_pure[where DN = DN and attrs = attrs and bufs = bufs and m = m,
            OF d1 memh])
  next
    case tl
    show ?thesis by (rule Cons.hyps[OF tl[unfolded nx]])
  qed
qed

theorem gjoin_op_c_csim:
  assumes DN: "\<And>k. claimd (DN k) = dn k"
      and d1: "distinct (attrs 1)" and d2: "distinct (attrs 2)"
      and p1: "tpure (length (attrs 1)) (DN 1)" and p2: "tpure (length (attrs 2)) (DN 2)"
      and Pex: "\<And>m. P m \<Longrightarrow> (case m of GrAdv k c \<Rightarrow> tpure (length (attrs k)) c | _ \<Rightarrow> True)"
  shows "gcsim grin_of P (length (sane_union (attrs 1) (attrs 2)))
           (gjoin_op_c DN attrs bufs) (join_op_r dn attrs bufs)"
  unfolding gcsim_def
proof (intro allI impI)
  fix ms :: "(2, 's) gcrinput list" assume pms: "\<forall>m \<in> set ms. P m"
  have pmsc: "\<forall>m \<in> set ms. (case m of GrAdv k c \<Rightarrow> tpure (length (attrs k)) c | _ \<Rightarrow> True)"
    using pms Pex by blast
  have mbs: "\<forall>k c. GrAdv k c \<in> set ms \<longrightarrow> tpure (length (attrs k)) c"
    using pmsc by fastforce
  show "map grout_of (fst (steps (gjoin_op_c DN attrs bufs) ms))
          = fst (steps (join_op_r dn attrs bufs) (map grin_of ms))
      \<and> (\<forall>c. GoAdv c \<in> set (fst (steps (gjoin_op_c DN attrs bufs) ms))
           \<longrightarrow> tpure (length (sane_union (attrs 1) (attrs 2))) c)"
  proof (intro conjI allI impI)
    show "map grout_of (fst (steps (gjoin_op_c DN attrs bufs) ms))
            = fst (steps (join_op_r dn attrs bufs) (map grin_of ms))"
      using gjoin_op_c_steps[where DN = DN and dn = dn and attrs = attrs and bufs = bufs
              and ms = ms, OF DN d1 d2 p1 p2 mbs] by blast
  next
    fix c assume "GoAdv c \<in> set (fst (steps (gjoin_op_c DN attrs bufs) ms))"
    thus "tpure (length (sane_union (attrs 1) (attrs 2))) c"
      by (rule gjoin_op_c_pure_run[where DN = DN and attrs = attrs and bufs = bufs
            and ms = ms, OF d1])
  qed
qed
subsection \<open>The eighth station, generically: AntiJoin\<close>

text \<open>The anti-join is the first station whose emission scans the buffered domain rather
  than the incoming message alone, and the first that has to DECIDE a settledness question: a
  negative verdict is owed only where the guard's claim covers the whole tuple space at that
  time-point.  The decision is @{const settled_core.sels_cover}, which the interface derives.\<close>

definition gclaim_full_at :: "('s \<times> region) list \<Rightarrow> nat \<Rightarrow> bool" where
  "gclaim_full_at c i = sels_cover (map fst (filter (\<lambda>p. region_mem (snd p) i) c))"

lemma gclaim_full_at_correct: "gclaim_full_at c i \<longleftrightarrow> (\<forall>w. (w, i) \<in> claimd c)"
proof -
  have seteq: "set (map fst (filter (\<lambda>p. region_mem (snd p) i) c))
                 = fst ` {p \<in> set c. i \<in> rdenot (snd p)}"
    by (auto simp: region_mem_correct)
  have "gclaim_full_at c i
          \<longleftrightarrow> (\<Union>a \<in> fst ` {p \<in> set c. i \<in> rdenot (snd p)}. sdenot a) = UNIV"
    unfolding gclaim_full_at_def sels_cover_correct seteq ..
  also have "... \<longleftrightarrow> (\<forall>w. \<exists>p \<in> set c. w \<in> sdenot (fst p) \<and> i \<in> rdenot (snd p))"
  proof (rule iffI)
    assume U: "(\<Union>a \<in> fst ` {p \<in> set c. i \<in> rdenot (snd p)}. sdenot a) = UNIV"
    show "\<forall>w. \<exists>p \<in> set c. w \<in> sdenot (fst p) \<and> i \<in> rdenot (snd p)"
    proof
      fix w
      have "w \<in> (\<Union>a \<in> fst ` {p \<in> set c. i \<in> rdenot (snd p)}. sdenot a)" using U by simp
      then obtain p where "p \<in> set c" and "i \<in> rdenot (snd p)" and "w \<in> sdenot (fst p)"
        by auto
      thus "\<exists>p \<in> set c. w \<in> sdenot (fst p) \<and> i \<in> rdenot (snd p)" by auto
    qed
  next
    assume A: "\<forall>w. \<exists>p \<in> set c. w \<in> sdenot (fst p) \<and> i \<in> rdenot (snd p)"
    show "(\<Union>a \<in> fst ` {p \<in> set c. i \<in> rdenot (snd p)}. sdenot a) = UNIV"
    proof (rule set_eqI)
      fix w
      obtain p where "p \<in> set c" and "w \<in> sdenot (fst p)" and "i \<in> rdenot (snd p)"
        using A by blast
      thus "w \<in> (\<Union>a \<in> fst ` {p \<in> set c. i \<in> rdenot (snd p)}. sdenot a) \<longleftrightarrow> w \<in> UNIV"
        by force
    qed
  qed
  also have "... \<longleftrightarrow> (\<forall>w. (w, i) \<in> claimd c)"
    unfolding claimd_def by auto
  finally show ?thesis .
qed

fun gantijoin_step_c ::
  "(2 \<Rightarrow> ('s \<times> region) list) \<Rightarrow> (2 \<Rightarrow> nat list)
     \<Rightarrow> (2 \<Rightarrow> (tp \<rightharpoonup> event_data list list)) \<Rightarrow> (2, 's) gcrinput
     \<Rightarrow> 's gcroutput list \<times> ((2 \<Rightarrow> ('s \<times> region) list) \<times> (2 \<Rightarrow> (tp \<rightharpoonup> event_data list list)))" where
  "gantijoin_step_c DN attrs bufs (GrVal k i v) =
     (if k = 1 \<and> claim_mem (perm_tuple (attrs 1) (attrs 2) v) i (DN 2)
      then (if perm_tuple (attrs 1) (attrs 2) v \<in> set (get_buf_epoch 2 i bufs)
            then ([], (DN, bufs)) else ([GoVal i v], (DN, bufs)))
      else ([], (DN,
        (if k = 1
         then if perm_tuple (attrs 1) (attrs 2) v \<in> set (get_buf_epoch 2 i bufs)
              then bufs else add_to_buf k i v bufs
         else (if gclaim_full_at (DN 1) i then bufs else add_to_buf k i v bufs)
                (1 := (bufs 1)(i \<mapsto> [v' \<leftarrow> get_buf_epoch 1 i bufs.
                        perm_tuple (attrs 1) (attrs 2) v' \<noteq> v]))))))"
| "gantijoin_step_c DN attrs bufs (GrAdv k c) =
     (if k = 2
      then (concat (map (\<lambda>tp. map (GoVal tp) [v' \<leftarrow> get_buf_epoch 1 tp bufs.
                claim_mem (perm_tuple (attrs 1) (attrs 2) v') tp c])
              [0 ..< cbound c])
            @ [GoAdv (claim_inter (DN 1) (claim_relo (attrs 2) (attrs 1) c))],
            (DN(k := claim_union (DN k) c),
             bufs(1 := (\<lambda>tp. map_option (filter (\<lambda>v'. \<not> claim_mem
                    (perm_tuple (attrs 1) (attrs 2) v') tp c)) (bufs 1 tp)))))
      else ([GoAdv (claim_inter c (claim_relo (attrs 2) (attrs 1) (DN 2)))],
            (DN(k := claim_union (DN k) c),
             bufs(2 := (\<lambda>tp. if gclaim_full_at (claim_union (DN 1) c) tp
                             then None else bufs 2 tp)))))"
| "gantijoin_step_c DN attrs bufs (GrTS i t) = ([], (DN, bufs))"

primcorec gantijoin_op_c ::
  "(2 \<Rightarrow> ('s \<times> region) list) \<Rightarrow> (2 \<Rightarrow> nat list)
     \<Rightarrow> (2 \<Rightarrow> (tp \<rightharpoonup> event_data list list)) \<Rightarrow> ((2, 's) gcrinput, 's gcroutput) op" where
  "gantijoin_op_c DN attrs bufs = Op (\<lambda>x.
     (fst (gantijoin_step_c DN attrs bufs x),
      gantijoin_op_c (fst (snd (gantijoin_step_c DN attrs bufs x))) attrs
                    (snd (snd (gantijoin_step_c DN attrs bufs x)))))"

lemma gantijoin_op_c_step:
  assumes DN: "\<And>k. claimd (DN k) = dn k"
      and sub: "set (attrs 2) \<subseteq> set (attrs 1)"
      and d1: "distinct (attrs 1)" and d2: "distinct (attrs 2)"
      and p1: "tpure (length (attrs 1)) (DN 1)"
      and fin: "finite (dom (bufs (1::2)))"
      and mb: "\<And>k c. m = GrAdv k c \<Longrightarrow>
                 tpure (length (attrs k)) c \<and> (k \<noteq> 2 \<longrightarrow> tpure (length (attrs 1)) c)"
  obtains DN' bufs' where
    "map grout_of (fst (step (gantijoin_op_c DN attrs bufs) m))
       = fst (step (antijoin_op_r dn (perm_tuple (attrs 1) (attrs 2)) bufs) (grin_of m))"
    and "snd (step (gantijoin_op_c DN attrs bufs) m) = gantijoin_op_c DN' attrs bufs'"
    and "snd (step (antijoin_op_r dn (perm_tuple (attrs 1) (attrs 2)) bufs) (grin_of m))
           = antijoin_op_r (\<lambda>k. claimd (DN' k)) (perm_tuple (attrs 1) (attrs 2)) bufs'"
    and "tpure (length (attrs 1)) (DN' 1)"
    and "finite (dom (bufs' (1::2)))"
proof -
  have dneq: "dn = (\<lambda>k. claimd (DN k))" using DN by (auto simp: fun_eq_iff)
  show ?thesis
  proof (cases m)
    case (GrVal k i v)
    let ?bufs' = "(if k = 1
         then if perm_tuple (attrs 1) (attrs 2) v \<in> set (get_buf_epoch 2 i bufs)
              then bufs else add_to_buf k i v bufs
         else (if gclaim_full_at (DN 1) i then bufs else add_to_buf k i v bufs)
                (1 := (bufs 1)(i \<mapsto> [v' \<leftarrow> get_buf_epoch 1 i bufs.
                        perm_tuple (attrs 1) (attrs 2) v' \<noteq> v])))"
    let ?bufsR = "(if k = 1 \<and> claim_mem (perm_tuple (attrs 1) (attrs 2) v) i (DN 2)
                   then bufs else ?bufs')"
    show ?thesis
    proof (rule that[of DN ?bufsR])
      show "map grout_of (fst (step (gantijoin_op_c DN attrs bufs) m))
              = fst (step (antijoin_op_r dn (perm_tuple (attrs 1) (attrs 2)) bufs) (grin_of m))"
        unfolding GrVal dneq
        by (simp add: claim_mem_correct gclaim_full_at_correct)
      show "snd (step (gantijoin_op_c DN attrs bufs) m) = gantijoin_op_c DN attrs ?bufsR"
        unfolding GrVal by (simp add: claim_mem_correct)
      show "snd (step (antijoin_op_r dn (perm_tuple (attrs 1) (attrs 2)) bufs) (grin_of m))
              = antijoin_op_r (\<lambda>k. claimd (DN k)) (perm_tuple (attrs 1) (attrs 2)) ?bufsR"
        unfolding GrVal dneq
        by (simp add: claim_mem_correct gclaim_full_at_correct)
      show "tpure (length (attrs 1)) (DN 1)" by (rule p1)
      show "finite (dom (?bufsR (1::2)))"
        using fin by (auto simp: finite_dom_add_to_buf)
    qed
  next
    case (GrAdv k c)
    have pc: "tpure (length (attrs k)) c"
      and pcx: "k \<noteq> 2 \<Longrightarrow> tpure (length (attrs 1)) c" using mb GrAdv by blast+
    let ?DN' = "DN(k := claim_union (DN k) c)"
    have p1': "tpure (length (attrs 1)) (?DN' 1)"
      using p1 pc tpure_union by (cases "k = 1") auto
    show ?thesis
    proof (cases "k = 2")
      case True
      let ?bufs' = "bufs(1 := (\<lambda>tp. map_option (filter (\<lambda>v'. \<not> claim_mem
                      (perm_tuple (attrs 1) (attrs 2) v') tp c)) (bufs 1 tp)))"
      show ?thesis
      proof (rule that[of ?DN' ?bufs'])
        have e: "claimd (claim_inter (DN 1) (claim_relo (attrs 2) (attrs 1) c))
                   = {(u, i). (u, i) \<in> claimd (DN 1)
                       \<and> (perm_tuple (attrs 1) (attrs 2) u, i) \<in> claimd c}"
          by (rule gclaim_inter_relo[OF sub d2 d1 p1])
        have scan: "concat (map (\<lambda>tp. map (routput.Val tp) (filter (\<lambda>v'.
                       (perm_tuple (attrs 1) (attrs 2) v', tp) \<in> claimd c)
                       (get_buf_epoch 1 tp bufs))) [0 ..< cbound c])
                  = concat (map (\<lambda>tp. map (routput.Val tp) (filter (\<lambda>v'.
                       (perm_tuple (attrs 1) (attrs 2) v', tp) \<in> claimd c)
                       (get_buf_epoch 1 tp bufs))) (sorted_list_of_set (dom (bufs (1::2)))))"
        proof (rule buf_scan_cbound)
          show "finite (dom (bufs (1::2)))" by (rule fin)
        next
          fix tp v'
          assume "v' \<in> set (get_buf_epoch 1 tp bufs)"
            and mem: "(perm_tuple (attrs 1) (attrs 2) v', tp) \<in> claimd c"
          show "tp < cbound c" by (rule claimd_bclaim_lt[OF bclaim_cbound mem])
        qed
        show "map grout_of (fst (step (gantijoin_op_c DN attrs bufs) m))
                = fst (step (antijoin_op_r dn (perm_tuple (attrs 1) (attrs 2)) bufs) (grin_of m))"
          unfolding GrAdv dneq using True
          by (simp add: e claim_mem_correct map_concat comp_def scan)
        show "finite (dom (?bufs' (1::2)))"
          using fin by (simp add: finite_dom_mapopt)
        show "snd (step (gantijoin_op_c DN attrs bufs) m) = gantijoin_op_c ?DN' attrs ?bufs'"
          unfolding GrAdv using True by (simp add: claim_mem_correct)
        have a1: "((\<lambda>k'. claimd (DN k'))(2 := claimd (DN 2) \<union> claimd c))
                    = (\<lambda>k'. claimd (?DN' k'))"
          using True by (auto simp: fun_eq_iff claim_union_correct)
        have a2: "bufs(1 := (\<lambda>tp. map_option (filter (\<lambda>v'.
                     (perm_tuple (attrs 1) (attrs 2) v', tp) \<notin> claimd c)) (bufs 1 tp)))
                    = ?bufs'"
          by (simp add: fun_eq_iff claim_mem_correct)
        show "snd (step (antijoin_op_r dn (perm_tuple (attrs 1) (attrs 2)) bufs) (grin_of m))
                = antijoin_op_r (\<lambda>k'. claimd (?DN' k')) (perm_tuple (attrs 1) (attrs 2)) ?bufs'"
          unfolding GrAdv dneq using True by (simp add: a1 a2)
        show "tpure (length (attrs 1)) (?DN' 1)" by (rule p1')
      qed
    next
      case False
      have pc1: "tpure (length (attrs 1)) c" using pcx False by blast
      let ?bufs' = "bufs(2 := (\<lambda>tp. if gclaim_full_at (claim_union (DN 1) c) tp
                                    then None else bufs 2 tp))"
      show ?thesis
      proof (rule that[of ?DN' ?bufs'])
        have e: "claimd (claim_inter c (claim_relo (attrs 2) (attrs 1) (DN 2)))
                   = {(u, i). (u, i) \<in> claimd c
                       \<and> (perm_tuple (attrs 1) (attrs 2) u, i) \<in> claimd (DN 2)}"
          by (rule gclaim_inter_relo[OF sub d2 d1 pc1])
        show "map grout_of (fst (step (gantijoin_op_c DN attrs bufs) m))
                = fst (step (antijoin_op_r dn (perm_tuple (attrs 1) (attrs 2)) bufs) (grin_of m))"
          unfolding GrAdv dneq using False by (simp add: e)
        show "snd (step (gantijoin_op_c DN attrs bufs) m) = gantijoin_op_c ?DN' attrs ?bufs'"
          unfolding GrAdv using False by simp
        have a1: "((\<lambda>k'. claimd (DN k'))(k := claimd (DN k) \<union> claimd c))
                    = (\<lambda>k'. claimd (?DN' k'))"
          by (auto simp: fun_eq_iff claim_union_correct)
        have a2: "(\<lambda>tp. if \<forall>w. (w, tp) \<in> claimd (DN 1) \<or> (w, tp) \<in> claimd c
                        then None else bufs 2 tp)
                    = (\<lambda>tp. if gclaim_full_at (claim_union (DN 1) c) tp
                            then None else bufs 2 tp)"
          by (simp add: fun_eq_iff gclaim_full_at_correct claim_union_correct)
        show "snd (step (antijoin_op_r dn (perm_tuple (attrs 1) (attrs 2)) bufs) (grin_of m))
                = antijoin_op_r (\<lambda>k'. claimd (?DN' k')) (perm_tuple (attrs 1) (attrs 2)) ?bufs'"
          unfolding GrAdv dneq using False by (simp add: a1 a2)
        show "tpure (length (attrs 1)) (?DN' 1)" by (rule p1')
        show "finite (dom (?bufs' (1::2)))" using fin by simp
      qed
    qed
  next
    case (GrTS i t)
    show ?thesis
    proof (rule that[of DN bufs])
      show "map grout_of (fst (step (gantijoin_op_c DN attrs bufs) m))
              = fst (step (antijoin_op_r dn (perm_tuple (attrs 1) (attrs 2)) bufs) (grin_of m))"
        unfolding GrTS by simp
      show "snd (step (gantijoin_op_c DN attrs bufs) m) = gantijoin_op_c DN attrs bufs"
        unfolding GrTS by simp
      show "snd (step (antijoin_op_r dn (perm_tuple (attrs 1) (attrs 2)) bufs) (grin_of m))
              = antijoin_op_r (\<lambda>k. claimd (DN k)) (perm_tuple (attrs 1) (attrs 2)) bufs"
        unfolding GrTS dneq by simp
      show "tpure (length (attrs 1)) (DN 1)" by (rule p1)
      show "finite (dom (bufs (1::2)))" by (rule fin)
    qed
  qed
qed

theorem gantijoin_op_c_steps:
  assumes DN: "\<And>k. claimd (DN k) = dn k"
      and sub: "set (attrs 2) \<subseteq> set (attrs 1)"
      and d1: "distinct (attrs 1)" and d2: "distinct (attrs 2)"
      and p1: "tpure (length (attrs 1)) (DN 1)"
      and fin: "finite (dom (bufs (1::2)))"
      and mbs: "\<forall>k c. GrAdv k c \<in> set ms \<longrightarrow>
                  tpure (length (attrs k)) c \<and> (k \<noteq> 2 \<longrightarrow> tpure (length (attrs 1)) c)"
  shows "map grout_of (fst (steps (gantijoin_op_c DN attrs bufs) ms))
           = fst (steps (antijoin_op_r dn (perm_tuple (attrs 1) (attrs 2)) bufs)
                        (map grin_of ms))
       \<and> (\<exists>DN' bufs'. snd (steps (gantijoin_op_c DN attrs bufs) ms)
             = gantijoin_op_c DN' attrs bufs'
           \<and> snd (steps (antijoin_op_r dn (perm_tuple (attrs 1) (attrs 2)) bufs)
                        (map grin_of ms))
               = antijoin_op_r (\<lambda>k. claimd (DN' k)) (perm_tuple (attrs 1) (attrs 2)) bufs')"
  using DN p1 fin mbs
proof (induct ms arbitrary: DN dn bufs)
  case Nil
  have "antijoin_op_r dn (perm_tuple (attrs 1) (attrs 2)) bufs
          = antijoin_op_r (\<lambda>k. claimd (DN k)) (perm_tuple (attrs 1) (attrs 2)) bufs"
    by (simp add: fun_eq_iff Nil.prems(1))
  thus ?case by auto
next
  case (Cons m ms)
  have mb: "\<And>k c. m = GrAdv k c \<Longrightarrow>
              tpure (length (attrs k)) c \<and> (k \<noteq> 2 \<longrightarrow> tpure (length (attrs 1)) c)"
    using Cons.prems(4) by auto
  obtain DN1 bufs1 where
    o1: "map grout_of (fst (step (gantijoin_op_c DN attrs bufs) m))
           = fst (step (antijoin_op_r dn (perm_tuple (attrs 1) (attrs 2)) bufs) (grin_of m))"
    and s1: "snd (step (gantijoin_op_c DN attrs bufs) m) = gantijoin_op_c DN1 attrs bufs1"
    and r1: "snd (step (antijoin_op_r dn (perm_tuple (attrs 1) (attrs 2)) bufs) (grin_of m))
               = antijoin_op_r (\<lambda>k. claimd (DN1 k)) (perm_tuple (attrs 1) (attrs 2)) bufs1"
    and pp1: "tpure (length (attrs 1)) (DN1 1)"
    and ff1: "finite (dom (bufs1 (1::2)))"
    using gantijoin_op_c_step[where DN = DN and dn = dn and attrs = attrs
            and bufs = bufs and m = m,
            OF Cons.prems(1) sub d1 d2 Cons.prems(2) Cons.prems(3) mb] by blast
  have tails: "\<forall>k c. GrAdv k c \<in> set ms \<longrightarrow>
                 tpure (length (attrs k)) c \<and> (k \<noteq> 2 \<longrightarrow> tpure (length (attrs 1)) c)"
    using Cons.prems(4) by auto
  have IH: "map grout_of (fst (steps (gantijoin_op_c DN1 attrs bufs1) ms))
              = fst (steps (antijoin_op_r (\<lambda>k. claimd (DN1 k))
                            (perm_tuple (attrs 1) (attrs 2)) bufs1) (map grin_of ms))
          \<and> (\<exists>DN' bufs'. snd (steps (gantijoin_op_c DN1 attrs bufs1) ms)
                = gantijoin_op_c DN' attrs bufs'
             \<and> snd (steps (antijoin_op_r (\<lambda>k. claimd (DN1 k))
                           (perm_tuple (attrs 1) (attrs 2)) bufs1) (map grin_of ms))
                 = antijoin_op_r (\<lambda>k. claimd (DN' k)) (perm_tuple (attrs 1) (attrs 2)) bufs')"
    by (rule Cons.hyps) (rule refl, rule pp1, rule ff1, rule tails)
  show ?case
    unfolding steps_Cons[of "gantijoin_op_c DN attrs bufs" m]
              list.map(2)
              steps_Cons[of "antijoin_op_r dn (perm_tuple (attrs 1) (attrs 2)) bufs" "grin_of m"]
    using o1 s1 r1 IH by auto
qed

lemma gantijoin_step_c_pure:
  assumes p1: "tpure (length (attrs 1)) (DN 1)"
      and mb: "\<And>k c'. m = GrAdv k c' \<Longrightarrow> tpure (length (attrs (k :: 2))) c'"
      and mem: "GoAdv c \<in> set (fst (gantijoin_step_c DN attrs bufs m))"
  shows "tpure (length (attrs 1)) c"
proof (cases m)
  case (GrVal k i v)
  show ?thesis using mem unfolding GrVal by (auto split: if_splits)
next
  case (GrAdv k c')
  show ?thesis
  proof (cases "k = 2")
    case True
    have ceq: "c = claim_inter (DN 1) (claim_relo (attrs 2) (attrs 1) c')"
      using mem unfolding GrAdv using True by auto
    show ?thesis unfolding ceq by (rule tpure_inter1[OF p1])
  next
    case False
    have ceq: "c = claim_inter c' (claim_relo (attrs 2) (attrs 1) (DN 2))"
      using mem unfolding GrAdv using False by auto
    have k1: "k = 1" using exhaust_2'[of k] False by simp
    have "tpure (length (attrs 1)) c'" using mb[OF GrAdv] k1 by simp
    thus ?thesis unfolding ceq by (rule tpure_inter1)
  qed
next
  case (GrTS i t)
  show ?thesis using mem unfolding GrTS by simp
qed

lemma gantijoin_state_pure:
  assumes p1: "tpure (length (attrs 1)) (DN 1)"
      and mb: "\<And>k c'. m = GrAdv k c' \<Longrightarrow> tpure (length (attrs (k :: 2))) c'"
  shows "tpure (length (attrs 1)) (fst (snd (gantijoin_step_c DN attrs bufs m)) 1)"
proof (cases m)
  case (GrVal k i v)
  show ?thesis unfolding GrVal by (simp add: p1)
next
  case (GrAdv k c')
  show ?thesis
  proof (cases "k = 1")
    case True
    show ?thesis unfolding GrAdv using True
      by (simp add: tpure_union[OF p1 mb[OF GrAdv, unfolded True]])
  next
    case False
    show ?thesis unfolding GrAdv using False by (simp add: p1)
  qed
next
  case (GrTS i t)
  show ?thesis unfolding GrTS by (simp add: p1)
qed

lemma gantijoin_op_c_pure_run:
  shows "tpure (length (attrs 1)) (DN 1) \<Longrightarrow>
    (\<forall>m \<in> set ms. (case m of GrAdv k c' \<Rightarrow> tpure (length (attrs k)) c' | _ \<Rightarrow> True)) \<Longrightarrow>
    GoAdv c \<in> set (fst (steps (gantijoin_op_c DN attrs bufs) ms))
      \<Longrightarrow> tpure (length (attrs 1)) c"
proof (induct ms arbitrary: DN bufs)
  case Nil thus ?case by simp
next
  case (Cons m ms)
  have mb: "\<And>k c'. m = GrAdv k c' \<Longrightarrow> tpure (length (attrs (k :: 2))) c'"
    using Cons.prems(2) by auto
  have nx: "snd (step (gantijoin_op_c DN attrs bufs) m)
              = gantijoin_op_c (fst (snd (gantijoin_step_c DN attrs bufs m))) attrs
                              (snd (snd (gantijoin_step_c DN attrs bufs m)))"
    by simp
  from Cons.prems(3) consider
      (hd) "GoAdv c \<in> set (fst (step (gantijoin_op_c DN attrs bufs) m))"
    | (tl) "GoAdv c \<in> set (fst (steps (snd (step (gantijoin_op_c DN attrs bufs) m)) ms))"
    unfolding steps_Cons by auto
  then show ?case
  proof cases
    case hd
    have memh: "GoAdv c \<in> set (fst (gantijoin_step_c DN attrs bufs m))" using hd by simp
    show ?thesis
      by (rule gantijoin_step_c_pure[where DN = DN and attrs = attrs and bufs = bufs
            and m = m, OF Cons.prems(1) mb memh])
  next
    case tl
    show ?thesis
      by (rule Cons.hyps[OF
            gantijoin_state_pure[where DN = DN and attrs = attrs and bufs = bufs and m = m,
              OF Cons.prems(1) mb] _ tl[unfolded nx]])
         (use Cons.prems(2) in auto)
  qed
qed

theorem gantijoin_op_c_csim:
  assumes DN: "\<And>k. claimd (DN k) = dn k"
      and sub: "set (attrs 2) \<subseteq> set (attrs 1)"
      and d1: "distinct (attrs 1)" and d2: "distinct (attrs 2)"
      and p1: "tpure (length (attrs 1)) (DN 1)"
      and fin: "finite (dom (bufs (1::2)))"
      and Pex: "\<And>m. P m \<Longrightarrow> (case m of GrAdv k c \<Rightarrow> tpure (length (attrs k)) c | _ \<Rightarrow> True)"
  shows "gcsim grin_of P (length (attrs 1))
           (gantijoin_op_c DN attrs bufs)
           (antijoin_op_r dn (perm_tuple (attrs 1) (attrs 2)) bufs)"
  unfolding gcsim_def
proof (intro allI impI)
  fix ms :: "(2, 's) gcrinput list" assume pms: "\<forall>m \<in> set ms. P m"
  have pmsc: "\<forall>m \<in> set ms. (case m of GrAdv k c \<Rightarrow> tpure (length (attrs k)) c | _ \<Rightarrow> True)"
    using pms Pex by blast
  have mbs: "\<forall>k c. GrAdv k c \<in> set ms \<longrightarrow>
               tpure (length (attrs k)) c \<and> (k \<noteq> 2 \<longrightarrow> tpure (length (attrs 1)) c)"
  proof (intro allI impI)
    fix k c assume mem: "GrAdv k c \<in> set ms"
    have t: "tpure (length (attrs k)) c" using pmsc mem by fastforce
    have "k \<noteq> 2 \<Longrightarrow> tpure (length (attrs 1)) c"
      using exhaust_2'[of k] t by auto
    thus "tpure (length (attrs k)) c \<and> (k \<noteq> 2 \<longrightarrow> tpure (length (attrs 1)) c)"
      using t by blast
  qed
  show "map grout_of (fst (steps (gantijoin_op_c DN attrs bufs) ms))
          = fst (steps (antijoin_op_r dn (perm_tuple (attrs 1) (attrs 2)) bufs) (map grin_of ms))
      \<and> (\<forall>c. GoAdv c \<in> set (fst (steps (gantijoin_op_c DN attrs bufs) ms))
           \<longrightarrow> tpure (length (attrs 1)) c)"
  proof (intro conjI allI impI)
    show "map grout_of (fst (steps (gantijoin_op_c DN attrs bufs) ms))
            = fst (steps (antijoin_op_r dn (perm_tuple (attrs 1) (attrs 2)) bufs)
                         (map grin_of ms))"
      using gantijoin_op_c_steps[where DN = DN and dn = dn and attrs = attrs
              and bufs = bufs and ms = ms, OF DN sub d1 d2 p1 fin mbs] by blast
  next
    fix c assume "GoAdv c \<in> set (fst (steps (gantijoin_op_c DN attrs bufs) ms))"
    thus "tpure (length (attrs 1)) c"
      by (rule gantijoin_op_c_pure_run[where DN = DN and attrs = attrs and bufs = bufs
            and ms = ms, OF p1 pmsc])
  qed
qed
subsection \<open>The ninth station, generically: ExtendEq\<close>

text \<open>Extension appends a column defined by a term, so its settledness is relocation into
  the wider layout and nothing else.  @{const CYL} is verbatim the right-hand side of the
  relocation law, which is why the station needs no new interface operation.\<close>

lemma gclaim_relo_CYL:
  assumes sub: "set attrs \<subseteq> set out_attrs"
      and da: "distinct attrs" and do_: "distinct out_attrs"
  shows "claimd (claim_relo attrs out_attrs c) = CYL out_attrs attrs (claimd c)"
  unfolding CYL_def claim_relo_claimd[OF sub da do_] ..

fun gexeq_step_c ::
  "nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> Formula.trm \<Rightarrow> (1, 's) gcrinput \<Rightarrow> 's gcroutput list" where
  "gexeq_step_c attrs out_attrs x t (GrVal k i v) =
     (if ext_ok attrs x t v then [GoVal i (ext_tuple attrs out_attrs x t v)] else [])"
| "gexeq_step_c attrs out_attrs x t (GrAdv k c) = [GoAdv (claim_relo attrs out_attrs c)]"
| "gexeq_step_c attrs out_attrs x t (GrTS i s) = []"

primcorec gextendeq_op_c ::
  "nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> Formula.trm \<Rightarrow> ((1, 's) gcrinput, 's gcroutput) op" where
  "gextendeq_op_c attrs out_attrs x t = Op (\<lambda>y.
     (gexeq_step_c attrs out_attrs x t y, gextendeq_op_c attrs out_attrs x t))"

lemma gextendeq_op_c_step:
  assumes sub: "set attrs \<subseteq> set out_attrs"
      and da: "distinct attrs" and do_: "distinct out_attrs"
  shows "map grout_of (fst (step (gextendeq_op_c attrs out_attrs x t) m))
           = fst (step (extendeq_op_r attrs out_attrs x t) (grin_of m))"
    and "snd (step (gextendeq_op_c attrs out_attrs x t) m) = gextendeq_op_c attrs out_attrs x t"
    and "snd (step (extendeq_op_r attrs out_attrs x t) (grin_of m))
           = extendeq_op_r attrs out_attrs x t"
  by (cases m; simp add: gclaim_relo_CYL[OF sub da do_])+

theorem gextendeq_op_c_steps:
  assumes sub: "set attrs \<subseteq> set out_attrs"
      and da: "distinct attrs" and do_: "distinct out_attrs"
  shows "map grout_of (fst (steps (gextendeq_op_c attrs out_attrs x t) ms))
           = fst (steps (extendeq_op_r attrs out_attrs x t) (map grin_of ms))"
proof (induct ms)
  case Nil thus ?case by simp
next
  case (Cons m ms)
  show ?case
    unfolding steps_Cons[of "gextendeq_op_c attrs out_attrs x t" m]
              list.map(2) steps_Cons[of "extendeq_op_r attrs out_attrs x t" "grin_of m"]
    using gextendeq_op_c_step[OF sub da do_, where m = m and x = x and t = t] Cons.hyps by simp
qed

lemma gextendeq_step_c_pure:
  assumes sub: "set attrs \<subseteq> set out_attrs"
      and da: "distinct attrs" and do_: "distinct out_attrs"
  shows "GoAdv c \<in> set (gexeq_step_c attrs out_attrs x t m) \<Longrightarrow> tpure (length out_attrs) c"
  by (cases m) (auto simp: tpure_claim_relo split: if_splits)

lemma gextendeq_op_c_pure_run:
  assumes sub: "set attrs \<subseteq> set out_attrs"
      and da: "distinct attrs" and do_: "distinct out_attrs"
  shows "GoAdv c \<in> set (fst (steps (gextendeq_op_c attrs out_attrs x t) ms))
           \<Longrightarrow> tpure (length out_attrs) c"
proof (induct ms)
  case Nil thus ?case by simp
next
  case (Cons m ms)
  have nx: "snd (step (gextendeq_op_c attrs out_attrs x t) m) = gextendeq_op_c attrs out_attrs x t"
    by simp
  from Cons.prems consider
      (hd) "GoAdv c \<in> set (fst (step (gextendeq_op_c attrs out_attrs x t) m))"
    | (tl) "GoAdv c \<in> set (fst (steps (snd (step (gextendeq_op_c attrs out_attrs x t) m)) ms))"
    unfolding steps_Cons by auto
  then show ?case
  proof cases
    case hd
    hence "GoAdv c \<in> set (gexeq_step_c attrs out_attrs x t m)" by simp
    thus ?thesis by (rule gextendeq_step_c_pure[OF sub da do_])
  next
    case tl
    thus ?thesis unfolding nx by (rule Cons.hyps)
  qed
qed

theorem gextendeq_op_c_csim:
  assumes sub: "set attrs \<subseteq> set out_attrs"
      and da: "distinct attrs" and do_: "distinct out_attrs"
  shows "gcsim grin_of P (length out_attrs)
           (gextendeq_op_c attrs out_attrs x t) (extendeq_op_r attrs out_attrs x t)"
  unfolding gcsim_def
  using gextendeq_op_c_steps[OF assms] gextendeq_op_c_pure_run[OF assms] by blast
subsection \<open>The tenth station, generically: the atomic-guard anti-join\<close>

text \<open>The guard is a single atom here, so the settledness it owes is a finite set of
  points rather than a cover test, and the interface's singleton is all that is needed to
  build it.\<close>

lemma gclaimd_point: "claimd [(spoint v, Region 0 [(i, i)])] = {(v, i)}"
  unfolding claimd_def by (auto simp: spoint_correct)

definition gesc1 :: "(2 \<Rightarrow> nat list) \<Rightarrow> event_data list \<Rightarrow> nat \<Rightarrow> ('s \<times> region) list" where
  "gesc1 attrs v i = claim_relo (attrs 2) (attrs 1) [(spoint v, Region 0 [(i, i)])]"

lemma gesc1_claimd:
  assumes sub: "set (attrs 2) \<subseteq> set (attrs 1)"
      and d1: "distinct (attrs 1)" and d2: "distinct (attrs 2)"
  shows "claimd (gesc1 attrs v i)
       = {(u, j). j = i \<and> length u = length (attrs 1)
            \<and> perm_tuple (attrs 1) (attrs 2) u = v}"
  unfolding gesc1_def claim_relo_claimd[OF sub d2 d1] gclaimd_point by auto

definition gescl ::
  "(2 \<Rightarrow> nat list) \<Rightarrow> (event_data list \<times> nat) list \<Rightarrow> ('s \<times> region) list" where
  "gescl attrs vbl = concat (map (\<lambda>(v, i). gesc1 attrs v i) vbl)"

lemma gescl_claimd:
  assumes sub: "set (attrs 2) \<subseteq> set (attrs 1)"
      and d1: "distinct (attrs 1)" and d2: "distinct (attrs 2)"
  shows "claimd (gescl attrs vbl)
       = ESCA (set vbl) (perm_tuple (attrs 1) (attrs 2)) (length (attrs 1))"
proof -
  have "claimd (gescl attrs vbl) = (\<Union>x \<in> set vbl. claimd (case x of (v, i) \<Rightarrow> gesc1 attrs v i))"
    unfolding gescl_def claimd_concat by simp
  also have "\<dots> = ESCA (set vbl) (perm_tuple (attrs 1) (attrs 2)) (length (attrs 1))"
  proof (intro set_eqI)
    fix q :: "event_data list \<times> nat"
    obtain u j where qe: "q = (u, j)" by (cases q) auto
    show "q \<in> (\<Union>x \<in> set vbl. claimd (case x of (v, i) \<Rightarrow> gesc1 attrs v i))
            \<longleftrightarrow> q \<in> ESCA (set vbl) (perm_tuple (attrs 1) (attrs 2)) (length (attrs 1))"
    proof
      assume "q \<in> (\<Union>x \<in> set vbl. claimd (case x of (v, i) \<Rightarrow> gesc1 attrs v i))"
      then obtain x where x: "x \<in> set vbl"
        and mx: "q \<in> claimd (case x of (v, i) \<Rightarrow> gesc1 attrs v i)" by auto
      obtain v i where xe: "x = (v, i)" by (cases x) auto
      show "q \<in> ESCA (set vbl) (perm_tuple (attrs 1) (attrs 2)) (length (attrs 1))"
        using x mx unfolding xe qe
        by (auto simp: gesc1_claimd[OF sub d1 d2] ESCA_member)
    next
      assume "q \<in> ESCA (set vbl) (perm_tuple (attrs 1) (attrs 2)) (length (attrs 1))"
      hence lu: "length u = length (attrs 1)"
        and mem: "(perm_tuple (attrs 1) (attrs 2) u, j) \<in> set vbl"
        unfolding qe ESCA_member by auto
      have "(u, j) \<in> claimd
              (case (perm_tuple (attrs 1) (attrs 2) u, j) of (v, i) \<Rightarrow> gesc1 attrs v i)"
        by (simp add: gesc1_claimd[OF sub d1 d2] lu)
      thus "q \<in> (\<Union>x \<in> set vbl. claimd (case x of (v, i) \<Rightarrow> gesc1 attrs v i))"
        unfolding qe using mem by blast
    qed
  qed
  finally show ?thesis .
qed

fun gantijoin_atom_step_c ::
  "(2 \<Rightarrow> ('s \<times> region) list) \<Rightarrow> (2 \<Rightarrow> nat list) \<Rightarrow> (event_data list \<times> nat) list
     \<Rightarrow> (2 \<Rightarrow> (tp \<rightharpoonup> event_data list list)) \<Rightarrow> (2, 's) gcrinput
     \<Rightarrow> 's gcroutput list \<times> ((2 \<Rightarrow> ('s \<times> region) list) \<times> (event_data list \<times> nat) list
          \<times> (2 \<Rightarrow> (tp \<rightharpoonup> event_data list list)))" where
  "gantijoin_atom_step_c DN attrs vbl bufs (GrVal k i v) =
     (if k = 1
      then (if (perm_tuple (attrs 1) (attrs 2) v, i) \<in> set vbl
        then ([], (DN, vbl, bufs))
        else if claim_mem (perm_tuple (attrs 1) (attrs 2) v) i (DN 2)
          then ([GoVal i v], (DN, vbl, bufs))
          else ([], (DN, vbl, add_to_buf 1 i v bufs)))
      else ((if (v, i) \<in> set vbl then [] else [GoAdv (gesc1 attrs v i)]),
            (DN, (v, i) # vbl,
             bufs(1 := (bufs 1)(i \<mapsto> [v' \<leftarrow> get_buf_epoch 1 i bufs.
                    perm_tuple (attrs 1) (attrs 2) v' \<noteq> v])))))"
| "gantijoin_atom_step_c DN attrs vbl bufs (GrAdv k c) =
     (if k = 2
      then (concat (map (\<lambda>tp. map (GoVal tp) [v' \<leftarrow> get_buf_epoch 1 tp bufs.
                claim_mem (perm_tuple (attrs 1) (attrs 2) v') tp c])
              [0 ..< cbound c])
            @ [GoAdv (claim_minus
                (cbound (claim_inter (DN 1) (claim_relo (attrs 2) (attrs 1) c)))
                (claim_inter (DN 1) (claim_relo (attrs 2) (attrs 1) c))
                (gescl attrs vbl))],
            (DN(k := claim_union (DN k) c), vbl,
             bufs(1 := (\<lambda>tp. map_option (filter (\<lambda>v'. \<not> claim_mem
                    (perm_tuple (attrs 1) (attrs 2) v') tp c)) (bufs 1 tp)))))
      else ([GoAdv (claim_minus
                (cbound (claim_inter c (claim_relo (attrs 2) (attrs 1) (DN 2))))
                (claim_inter c (claim_relo (attrs 2) (attrs 1) (DN 2)))
                (gescl attrs vbl))],
            (DN(k := claim_union (DN k) c), vbl, bufs)))"
| "gantijoin_atom_step_c DN attrs vbl bufs (GrTS i t) = ([], (DN, vbl, bufs))"

primcorec gantijoin_atom_op_c ::
  "(2 \<Rightarrow> ('s \<times> region) list) \<Rightarrow> (2 \<Rightarrow> nat list) \<Rightarrow> (event_data list \<times> nat) list
     \<Rightarrow> (2 \<Rightarrow> (tp \<rightharpoonup> event_data list list)) \<Rightarrow> ((2, 's) gcrinput, 's gcroutput) op" where
  "gantijoin_atom_op_c DN attrs vbl bufs = Op (\<lambda>y.
     (fst (gantijoin_atom_step_c DN attrs vbl bufs y),
      (case snd (gantijoin_atom_step_c DN attrs vbl bufs y) of
        (DN', vbl', bufs') \<Rightarrow> gantijoin_atom_op_c DN' attrs vbl' bufs')))"

lemma gantijoin_atom_op_c_step:
  assumes DN: "\<And>k. claimd (DN k) = dn k"
      and sub: "set (attrs 2) \<subseteq> set (attrs 1)"
      and d1: "distinct (attrs 1)" and d2: "distinct (attrs 2)"
      and p1: "tpure (length (attrs 1)) (DN 1)"
      and fin: "finite (dom (bufs (1::2)))"
      and mb: "\<And>k c. m = GrAdv k c \<Longrightarrow>
                 tpure (length (attrs k)) c \<and> (k \<noteq> 2 \<longrightarrow> tpure (length (attrs 1)) c)"
  obtains DN' vbl' bufs' where
    "map grout_of (fst (step (gantijoin_atom_op_c DN attrs vbl bufs) m))
       = fst (step (antijoin_atom_op_r (length (attrs 1)) dn
                     (perm_tuple (attrs 1) (attrs 2)) (set vbl) bufs) (grin_of m))"
    and "snd (step (gantijoin_atom_op_c DN attrs vbl bufs) m)
           = gantijoin_atom_op_c DN' attrs vbl' bufs'"
    and "snd (step (antijoin_atom_op_r (length (attrs 1)) dn
                     (perm_tuple (attrs 1) (attrs 2)) (set vbl) bufs) (grin_of m))
           = antijoin_atom_op_r (length (attrs 1)) (\<lambda>k. claimd (DN' k))
               (perm_tuple (attrs 1) (attrs 2)) (set vbl') bufs'"
    and "tpure (length (attrs 1)) (DN' 1)"
    and "finite (dom (bufs' (1::2)))"
proof -
  have dneq: "dn = (\<lambda>k. claimd (DN k))" using DN by (auto simp: fun_eq_iff)
  show ?thesis
  proof (cases m)
    case (GrVal k i v)
    show ?thesis
    proof (cases "k = 1")
      case True
      let ?bufsR = "(if (perm_tuple (attrs 1) (attrs 2) v, i) \<in> set vbl then bufs
                     else if claim_mem (perm_tuple (attrs 1) (attrs 2) v) i (DN 2) then bufs
                     else add_to_buf 1 i v bufs)"
      show ?thesis
      proof (rule that[of DN vbl ?bufsR])
        show "map grout_of (fst (step (gantijoin_atom_op_c DN attrs vbl bufs) m))
                = fst (step (antijoin_atom_op_r (length (attrs 1)) dn
                              (perm_tuple (attrs 1) (attrs 2)) (set vbl) bufs) (grin_of m))"
          unfolding GrVal dneq using True by (simp add: claim_mem_correct)
        show "snd (step (gantijoin_atom_op_c DN attrs vbl bufs) m)
                = gantijoin_atom_op_c DN attrs vbl ?bufsR"
          unfolding GrVal using True by (simp add: claim_mem_correct)
        show "snd (step (antijoin_atom_op_r (length (attrs 1)) dn
                          (perm_tuple (attrs 1) (attrs 2)) (set vbl) bufs) (grin_of m))
                = antijoin_atom_op_r (length (attrs 1)) (\<lambda>k. claimd (DN k))
                    (perm_tuple (attrs 1) (attrs 2)) (set vbl) ?bufsR"
          unfolding GrVal dneq using True by (simp add: claim_mem_correct)
        show "tpure (length (attrs 1)) (DN 1)" by (rule p1)
        show "finite (dom (?bufsR (1::2)))"
          using fin by (auto simp: finite_dom_add_to_buf)
      qed
    next
      case False
      let ?bufs' = "bufs(1 := (bufs 1)(i \<mapsto> [v' \<leftarrow> get_buf_epoch 1 i bufs.
                       perm_tuple (attrs 1) (attrs 2) v' \<noteq> v]))"
      show ?thesis
      proof (rule that[of DN "(v, i) # vbl" ?bufs'])
        show "map grout_of (fst (step (gantijoin_atom_op_c DN attrs vbl bufs) m))
                = fst (step (antijoin_atom_op_r (length (attrs 1)) dn
                              (perm_tuple (attrs 1) (attrs 2)) (set vbl) bufs) (grin_of m))"
          unfolding GrVal dneq using False
          by (simp add: gesc1_claimd[OF sub d1 d2])
        show "snd (step (gantijoin_atom_op_c DN attrs vbl bufs) m)
                = gantijoin_atom_op_c DN attrs ((v, i) # vbl) ?bufs'"
          unfolding GrVal using False by simp
        show "snd (step (antijoin_atom_op_r (length (attrs 1)) dn
                          (perm_tuple (attrs 1) (attrs 2)) (set vbl) bufs) (grin_of m))
                = antijoin_atom_op_r (length (attrs 1)) (\<lambda>k. claimd (DN k))
                    (perm_tuple (attrs 1) (attrs 2)) (set ((v, i) # vbl)) ?bufs'"
          unfolding GrVal dneq using False by simp
        show "tpure (length (attrs 1)) (DN 1)" by (rule p1)
        show "finite (dom (?bufs' (1::2)))" using fin by simp
      qed
    qed
  next
    case (GrAdv k c)
    have pc: "tpure (length (attrs k)) c"
      and pcx: "k \<noteq> 2 \<Longrightarrow> tpure (length (attrs 1)) c" using mb GrAdv by blast+
    let ?DN' = "DN(k := claim_union (DN k) c)"
    have p1': "tpure (length (attrs 1)) (?DN' 1)"
      using p1 pc tpure_union by (cases "k = 1") auto
    show ?thesis
    proof (cases "k = 2")
      case True
      let ?bufs' = "bufs(1 := (\<lambda>tp. map_option (filter (\<lambda>v'. \<not> claim_mem
                      (perm_tuple (attrs 1) (attrs 2) v') tp c)) (bufs 1 tp)))"
      show ?thesis
      proof (rule that[of ?DN' vbl ?bufs'])
        have e: "claimd (claim_minus
                   (cbound (claim_inter (DN 1) (claim_relo (attrs 2) (attrs 1) c)))
                   (claim_inter (DN 1) (claim_relo (attrs 2) (attrs 1) c))
                   (gescl attrs vbl))
               = {(u, i). (u, i) \<in> claimd (DN 1)
                    \<and> (perm_tuple (attrs 1) (attrs 2) u, i) \<in> claimd c}
                 - ESCA (set vbl) (perm_tuple (attrs 1) (attrs 2)) (length (attrs 1))"
          unfolding claim_minus_correct[OF bclaim_cbound]
            gclaim_inter_relo[OF sub d2 d1 p1] gescl_claimd[OF sub d1 d2] ..
        have scan: "concat (map (\<lambda>tp. map (routput.Val tp) (filter (\<lambda>v'.
                       (perm_tuple (attrs 1) (attrs 2) v', tp) \<in> claimd c)
                       (get_buf_epoch 1 tp bufs))) [0 ..< cbound c])
                  = concat (map (\<lambda>tp. map (routput.Val tp) (filter (\<lambda>v'.
                       (perm_tuple (attrs 1) (attrs 2) v', tp) \<in> claimd c)
                       (get_buf_epoch 1 tp bufs))) (sorted_list_of_set (dom (bufs (1::2)))))"
        proof (rule buf_scan_cbound)
          show "finite (dom (bufs (1::2)))" by (rule fin)
        next
          fix tp v'
          assume "v' \<in> set (get_buf_epoch 1 tp bufs)"
            and mem: "(perm_tuple (attrs 1) (attrs 2) v', tp) \<in> claimd c"
          show "tp < cbound c" by (rule claimd_bclaim_lt[OF bclaim_cbound mem])
        qed
        show "map grout_of (fst (step (gantijoin_atom_op_c DN attrs vbl bufs) m))
                = fst (step (antijoin_atom_op_r (length (attrs 1)) dn
                              (perm_tuple (attrs 1) (attrs 2)) (set vbl) bufs) (grin_of m))"
          unfolding GrAdv dneq using True
          by (simp add: e claim_mem_correct map_concat comp_def scan)
        show "finite (dom (?bufs' (1::2)))"
          using fin by (simp add: finite_dom_mapopt)
        show "snd (step (gantijoin_atom_op_c DN attrs vbl bufs) m)
                = gantijoin_atom_op_c ?DN' attrs vbl ?bufs'"
          unfolding GrAdv using True by (simp add: claim_mem_correct)
        have a1: "((\<lambda>k'. claimd (DN k'))(2 := claimd (DN 2) \<union> claimd c))
                    = (\<lambda>k'. claimd (?DN' k'))"
          using True by (auto simp: fun_eq_iff claim_union_correct)
        have a2: "bufs(1 := (\<lambda>tp. map_option (filter (\<lambda>v'.
                     (perm_tuple (attrs 1) (attrs 2) v', tp) \<notin> claimd c)) (bufs 1 tp)))
                    = ?bufs'"
          by (simp add: fun_eq_iff claim_mem_correct)
        show "snd (step (antijoin_atom_op_r (length (attrs 1)) dn
                          (perm_tuple (attrs 1) (attrs 2)) (set vbl) bufs) (grin_of m))
                = antijoin_atom_op_r (length (attrs 1)) (\<lambda>k'. claimd (?DN' k'))
                    (perm_tuple (attrs 1) (attrs 2)) (set vbl) ?bufs'"
          unfolding GrAdv dneq using True by (simp add: a1 a2)
        show "tpure (length (attrs 1)) (?DN' 1)" by (rule p1')
      qed
    next
      case False
      have pc1: "tpure (length (attrs 1)) c" using pcx False by blast
      show ?thesis
      proof (rule that[of ?DN' vbl bufs])
        show "finite (dom (bufs (1::2)))" by (rule fin)
        have e: "claimd (claim_minus
                   (cbound (claim_inter c (claim_relo (attrs 2) (attrs 1) (DN 2))))
                   (claim_inter c (claim_relo (attrs 2) (attrs 1) (DN 2)))
                   (gescl attrs vbl))
               = {(u, i). (u, i) \<in> claimd c
                    \<and> (perm_tuple (attrs 1) (attrs 2) u, i) \<in> claimd (DN 2)}
                 - ESCA (set vbl) (perm_tuple (attrs 1) (attrs 2)) (length (attrs 1))"
          unfolding claim_minus_correct[OF bclaim_cbound]
            gclaim_inter_relo[OF sub d2 d1 pc1] gescl_claimd[OF sub d1 d2] ..
        show "map grout_of (fst (step (gantijoin_atom_op_c DN attrs vbl bufs) m))
                = fst (step (antijoin_atom_op_r (length (attrs 1)) dn
                              (perm_tuple (attrs 1) (attrs 2)) (set vbl) bufs) (grin_of m))"
          unfolding GrAdv dneq using False by (simp add: e)
        show "snd (step (gantijoin_atom_op_c DN attrs vbl bufs) m)
                = gantijoin_atom_op_c ?DN' attrs vbl bufs"
          unfolding GrAdv using False by simp
        have a1: "((\<lambda>k'. claimd (DN k'))(k := claimd (DN k) \<union> claimd c))
                    = (\<lambda>k'. claimd (?DN' k'))"
          by (auto simp: fun_eq_iff claim_union_correct)
        show "snd (step (antijoin_atom_op_r (length (attrs 1)) dn
                          (perm_tuple (attrs 1) (attrs 2)) (set vbl) bufs) (grin_of m))
                = antijoin_atom_op_r (length (attrs 1)) (\<lambda>k'. claimd (?DN' k'))
                    (perm_tuple (attrs 1) (attrs 2)) (set vbl) bufs"
          unfolding GrAdv dneq using False by (simp add: a1)
        show "tpure (length (attrs 1)) (?DN' 1)" by (rule p1')
      qed
    qed
  next
    case (GrTS i t)
    show ?thesis
    proof (rule that[of DN vbl bufs])
      show "map grout_of (fst (step (gantijoin_atom_op_c DN attrs vbl bufs) m))
              = fst (step (antijoin_atom_op_r (length (attrs 1)) dn
                            (perm_tuple (attrs 1) (attrs 2)) (set vbl) bufs) (grin_of m))"
        unfolding GrTS by simp
      show "snd (step (gantijoin_atom_op_c DN attrs vbl bufs) m)
              = gantijoin_atom_op_c DN attrs vbl bufs"
        unfolding GrTS by simp
      show "snd (step (antijoin_atom_op_r (length (attrs 1)) dn
                        (perm_tuple (attrs 1) (attrs 2)) (set vbl) bufs) (grin_of m))
              = antijoin_atom_op_r (length (attrs 1)) (\<lambda>k. claimd (DN k))
                  (perm_tuple (attrs 1) (attrs 2)) (set vbl) bufs"
        unfolding GrTS dneq by simp
      show "tpure (length (attrs 1)) (DN 1)" by (rule p1)
      show "finite (dom (bufs (1::2)))" by (rule fin)
    qed
  qed
qed

theorem gantijoin_atom_op_c_steps:
  assumes DN: "\<And>k. claimd (DN k) = dn k"
      and sub: "set (attrs 2) \<subseteq> set (attrs 1)"
      and d1: "distinct (attrs 1)" and d2: "distinct (attrs 2)"
      and p1: "tpure (length (attrs 1)) (DN 1)"
      and fin: "finite (dom (bufs (1::2)))"
      and mbs: "\<forall>k c. GrAdv k c \<in> set ms \<longrightarrow>
                  tpure (length (attrs k)) c \<and> (k \<noteq> 2 \<longrightarrow> tpure (length (attrs 1)) c)"
  shows "map grout_of (fst (steps (gantijoin_atom_op_c DN attrs vbl bufs) ms))
           = fst (steps (antijoin_atom_op_r (length (attrs 1)) dn
                          (perm_tuple (attrs 1) (attrs 2)) (set vbl) bufs) (map grin_of ms))
       \<and> (\<exists>DN' vbl' bufs'. snd (steps (gantijoin_atom_op_c DN attrs vbl bufs) ms)
             = gantijoin_atom_op_c DN' attrs vbl' bufs'
           \<and> snd (steps (antijoin_atom_op_r (length (attrs 1)) dn
                          (perm_tuple (attrs 1) (attrs 2)) (set vbl) bufs) (map grin_of ms))
               = antijoin_atom_op_r (length (attrs 1)) (\<lambda>k. claimd (DN' k))
                   (perm_tuple (attrs 1) (attrs 2)) (set vbl') bufs')"
  using DN p1 fin mbs
proof (induct ms arbitrary: DN dn vbl bufs)
  case Nil
  have "antijoin_atom_op_r (length (attrs 1)) dn (perm_tuple (attrs 1) (attrs 2)) (set vbl) bufs
          = antijoin_atom_op_r (length (attrs 1)) (\<lambda>k. claimd (DN k))
              (perm_tuple (attrs 1) (attrs 2)) (set vbl) bufs"
    by (simp add: fun_eq_iff Nil.prems(1))
  thus ?case by auto
next
  case (Cons m ms)
  have mb: "\<And>k c. m = GrAdv k c \<Longrightarrow>
              tpure (length (attrs k)) c \<and> (k \<noteq> 2 \<longrightarrow> tpure (length (attrs 1)) c)"
    using Cons.prems(4) by auto
  obtain DN1 vbl1 bufs1 where
    o1: "map grout_of (fst (step (gantijoin_atom_op_c DN attrs vbl bufs) m))
           = fst (step (antijoin_atom_op_r (length (attrs 1)) dn
                         (perm_tuple (attrs 1) (attrs 2)) (set vbl) bufs) (grin_of m))"
    and s1: "snd (step (gantijoin_atom_op_c DN attrs vbl bufs) m)
               = gantijoin_atom_op_c DN1 attrs vbl1 bufs1"
    and r1: "snd (step (antijoin_atom_op_r (length (attrs 1)) dn
                         (perm_tuple (attrs 1) (attrs 2)) (set vbl) bufs) (grin_of m))
               = antijoin_atom_op_r (length (attrs 1)) (\<lambda>k. claimd (DN1 k))
                   (perm_tuple (attrs 1) (attrs 2)) (set vbl1) bufs1"
    and pp1: "tpure (length (attrs 1)) (DN1 1)"
    and ff1: "finite (dom (bufs1 (1::2)))"
    using gantijoin_atom_op_c_step[where DN = DN and dn = dn and attrs = attrs
            and vbl = vbl and bufs = bufs and m = m,
            OF Cons.prems(1) sub d1 d2 Cons.prems(2) Cons.prems(3) mb] by blast
  have tails: "\<forall>k c. GrAdv k c \<in> set ms \<longrightarrow>
                 tpure (length (attrs k)) c \<and> (k \<noteq> 2 \<longrightarrow> tpure (length (attrs 1)) c)"
    using Cons.prems(4) by auto
  have IH: "map grout_of (fst (steps (gantijoin_atom_op_c DN1 attrs vbl1 bufs1) ms))
              = fst (steps (antijoin_atom_op_r (length (attrs 1)) (\<lambda>k. claimd (DN1 k))
                            (perm_tuple (attrs 1) (attrs 2)) (set vbl1) bufs1) (map grin_of ms))
          \<and> (\<exists>DN' vbl' bufs'. snd (steps (gantijoin_atom_op_c DN1 attrs vbl1 bufs1) ms)
                = gantijoin_atom_op_c DN' attrs vbl' bufs'
             \<and> snd (steps (antijoin_atom_op_r (length (attrs 1)) (\<lambda>k. claimd (DN1 k))
                           (perm_tuple (attrs 1) (attrs 2)) (set vbl1) bufs1) (map grin_of ms))
                 = antijoin_atom_op_r (length (attrs 1)) (\<lambda>k. claimd (DN' k))
                     (perm_tuple (attrs 1) (attrs 2)) (set vbl') bufs')"
    by (rule Cons.hyps) (rule refl, rule pp1, rule ff1, rule tails)
  show ?case
    unfolding steps_Cons[of "gantijoin_atom_op_c DN attrs vbl bufs" m]
              list.map(2)
              steps_Cons[of "antijoin_atom_op_r (length (attrs 1)) dn
                              (perm_tuple (attrs 1) (attrs 2)) (set vbl) bufs" "grin_of m"]
    using o1 s1 r1 IH by auto
qed

lemma gtpure_esc1:
  assumes sub: "set (attrs 2) \<subseteq> set (attrs 1)"
      and d1: "distinct (attrs 1)" and d2: "distinct (attrs 2)"
  shows "tpure (length (attrs 1)) (gesc1 attrs v i)"
  unfolding tpure_def gesc1_claimd[OF sub d1 d2] by auto

lemma gantijoin_atom_step_c_pure:
  assumes sub: "set (attrs 2) \<subseteq> set (attrs 1)"
      and d1: "distinct (attrs 1)" and d2: "distinct (attrs 2)"
      and p1: "tpure (length (attrs 1)) (DN 1)"
      and mb: "\<And>k c'. m = GrAdv k c' \<Longrightarrow> tpure (length (attrs (k :: 2))) c'"
      and mem: "GoAdv c \<in> set (fst (gantijoin_atom_step_c DN attrs vbl bufs m))"
  shows "tpure (length (attrs 1)) c"
proof (cases m)
  case (GrVal k i v)
  show ?thesis
  proof (cases "k = 1")
    case True
    show ?thesis using mem unfolding GrVal using True by (auto split: if_splits)
  next
    case False
    have ceq: "c = gesc1 attrs v i"
      using mem unfolding GrVal using False by (auto split: if_splits)
    show ?thesis unfolding ceq by (rule gtpure_esc1[where attrs = attrs, OF sub d1 d2])
  qed
next
  case (GrAdv k c')
  show ?thesis
  proof (cases "k = 2")
    case True
    have ceq: "c = claim_minus
        (cbound (claim_inter (DN 1) (claim_relo (attrs 2) (attrs 1) c')))
        (claim_inter (DN 1) (claim_relo (attrs 2) (attrs 1) c'))
        (gescl attrs vbl)"
      using mem unfolding GrAdv using True by auto
    show ?thesis unfolding ceq
      by (rule tpure_minus[OF tpure_inter1[OF p1] bclaim_cbound])
  next
    case False
    have ceq: "c = claim_minus
        (cbound (claim_inter c' (claim_relo (attrs 2) (attrs 1) (DN 2))))
        (claim_inter c' (claim_relo (attrs 2) (attrs 1) (DN 2)))
        (gescl attrs vbl)"
      using mem unfolding GrAdv using False by auto
    have k1: "k = 1" using exhaust_2'[of k] False by simp
    have "tpure (length (attrs 1)) c'" using mb[OF GrAdv] k1 by simp
    thus ?thesis unfolding ceq
      by (intro tpure_minus[OF tpure_inter1 bclaim_cbound])
  qed
next
  case (GrTS i t)
  show ?thesis using mem unfolding GrTS by simp
qed

lemma gantijoin_atom_state_pure:
  assumes p1: "tpure (length (attrs 1)) (DN 1)"
      and mb: "\<And>k c'. m = GrAdv k c' \<Longrightarrow> tpure (length (attrs (k :: 2))) c'"
  shows "tpure (length (attrs 1)) (fst (snd (gantijoin_atom_step_c DN attrs vbl bufs m)) 1)"
proof (cases m)
  case (GrVal k i v)
  show ?thesis unfolding GrVal by (auto simp: p1 split: if_splits)
next
  case (GrAdv k c')
  show ?thesis
  proof (cases "k = 1")
    case True
    show ?thesis unfolding GrAdv using True
      by (simp add: tpure_union[OF p1 mb[OF GrAdv, unfolded True]])
  next
    case False
    show ?thesis unfolding GrAdv using False by (simp add: p1)
  qed
next
  case (GrTS i t)
  show ?thesis unfolding GrTS by (simp add: p1)
qed

lemma gantijoin_atom_op_c_next:
  obtains DN' vbl' bufs' where
    "snd (step (gantijoin_atom_op_c DN attrs vbl bufs) m)
       = gantijoin_atom_op_c DN' attrs vbl' bufs'"
    and "DN' = fst (snd (gantijoin_atom_step_c DN attrs vbl bufs m))"
proof -
  obtain DN' vbl' bufs' where e:
    "snd (gantijoin_atom_step_c DN attrs vbl bufs m) = (DN', vbl', bufs')"
    using prod_cases3 by blast
  show thesis by (rule that[of DN' vbl' bufs']) (simp_all add: e)
qed

lemma gantijoin_atom_op_c_pure_run:
  assumes sub: "set (attrs 2) \<subseteq> set (attrs 1)"
      and d1: "distinct (attrs 1)" and d2: "distinct (attrs 2)"
  shows "tpure (length (attrs 1)) (DN 1) \<Longrightarrow>
    (\<forall>m \<in> set ms. (case m of GrAdv k c' \<Rightarrow> tpure (length (attrs k)) c' | _ \<Rightarrow> True)) \<Longrightarrow>
    GoAdv c \<in> set (fst (steps (gantijoin_atom_op_c DN attrs vbl bufs) ms))
           \<Longrightarrow> tpure (length (attrs 1)) c"
proof (induct ms arbitrary: DN vbl bufs)
  case Nil thus ?case by simp
next
  case (Cons m ms)
  have mb: "\<And>k c'. m = GrAdv k c' \<Longrightarrow> tpure (length (attrs (k :: 2))) c'"
    using Cons.prems(2) by auto
  obtain DN1 vbl1 bufs1 where nx:
    "snd (step (gantijoin_atom_op_c DN attrs vbl bufs) m)
       = gantijoin_atom_op_c DN1 attrs vbl1 bufs1"
    and DN1: "DN1 = fst (snd (gantijoin_atom_step_c DN attrs vbl bufs m))"
    by (rule gantijoin_atom_op_c_next)
  have pp1: "tpure (length (attrs 1)) (DN1 1)"
    unfolding DN1
    by (rule gantijoin_atom_state_pure[where DN = DN and attrs = attrs and vbl = vbl
          and bufs = bufs and m = m, OF Cons.prems(1) mb])
  from Cons.prems(3) consider
      (hd) "GoAdv c \<in> set (fst (step (gantijoin_atom_op_c DN attrs vbl bufs) m))"
    | (tl) "GoAdv c \<in> set (fst (steps (snd (step (gantijoin_atom_op_c DN attrs vbl bufs) m)) ms))"
    unfolding steps_Cons by auto
  then show ?case
  proof cases
    case hd
    have memh: "GoAdv c \<in> set (fst (gantijoin_atom_step_c DN attrs vbl bufs m))"
      using hd by simp
    show ?thesis
      by (rule gantijoin_atom_step_c_pure[where DN = DN and attrs = attrs and vbl = vbl
            and bufs = bufs and m = m, OF sub d1 d2 Cons.prems(1) mb memh])
  next
    case tl
    show ?thesis
      by (rule Cons.hyps[OF pp1 _ tl[unfolded nx]]) (use Cons.prems(2) in auto)
  qed
qed

theorem gantijoin_atom_op_c_csim:
  assumes DN: "\<And>k. claimd (DN k) = dn k"
      and sub: "set (attrs 2) \<subseteq> set (attrs 1)"
      and d1: "distinct (attrs 1)" and d2: "distinct (attrs 2)"
      and p1: "tpure (length (attrs 1)) (DN 1)"
      and fin: "finite (dom (bufs (1::2)))"
      and Pex: "\<And>m. P m \<Longrightarrow> (case m of GrAdv k c \<Rightarrow> tpure (length (attrs k)) c | _ \<Rightarrow> True)"
  shows "gcsim grin_of P (length (attrs 1))
           (gantijoin_atom_op_c DN attrs vbl bufs)
           (antijoin_atom_op_r (length (attrs 1)) dn
              (perm_tuple (attrs 1) (attrs 2)) (set vbl) bufs)"
  unfolding gcsim_def
proof (intro allI impI)
  fix ms :: "(2, 's) gcrinput list" assume pms: "\<forall>m \<in> set ms. P m"
  have pmsc: "\<forall>m \<in> set ms. (case m of GrAdv k c \<Rightarrow> tpure (length (attrs k)) c | _ \<Rightarrow> True)"
    using pms Pex by blast
  have mbs: "\<forall>k c. GrAdv k c \<in> set ms \<longrightarrow>
               tpure (length (attrs k)) c \<and> (k \<noteq> 2 \<longrightarrow> tpure (length (attrs 1)) c)"
  proof (intro allI impI)
    fix k c assume mem: "GrAdv k c \<in> set ms"
    have t: "tpure (length (attrs k)) c" using pmsc mem by fastforce
    have "k \<noteq> 2 \<Longrightarrow> tpure (length (attrs 1)) c"
      using exhaust_2'[of k] t by auto
    thus "tpure (length (attrs k)) c \<and> (k \<noteq> 2 \<longrightarrow> tpure (length (attrs 1)) c)"
      using t by blast
  qed
  show "map grout_of (fst (steps (gantijoin_atom_op_c DN attrs vbl bufs) ms))
          = fst (steps (antijoin_atom_op_r (length (attrs 1)) dn
                         (perm_tuple (attrs 1) (attrs 2)) (set vbl) bufs) (map grin_of ms))
      \<and> (\<forall>c. GoAdv c \<in> set (fst (steps (gantijoin_atom_op_c DN attrs vbl bufs) ms))
           \<longrightarrow> tpure (length (attrs 1)) c)"
  proof (intro conjI allI impI)
    show "map grout_of (fst (steps (gantijoin_atom_op_c DN attrs vbl bufs) ms))
            = fst (steps (antijoin_atom_op_r (length (attrs 1)) dn
                           (perm_tuple (attrs 1) (attrs 2)) (set vbl) bufs) (map grin_of ms))"
      using gantijoin_atom_op_c_steps[where DN = DN and dn = dn and attrs = attrs
              and vbl = vbl and bufs = bufs and ms = ms,
              OF DN sub d1 d2 p1 fin mbs] by blast
  next
    fix c assume "GoAdv c \<in> set (fst (steps (gantijoin_atom_op_c DN attrs vbl bufs) ms))"
    thus "tpure (length (attrs 1)) c"
      by (rule gantijoin_atom_op_c_pure_run[where DN = DN and attrs = attrs and vbl = vbl
            and bufs = bufs and ms = ms, OF sub d1 d2 p1 pmsc])
  qed
qed
subsection \<open>The tuple-space sweep, generically\<close>

text \<open>The temporal stations all emit through a SWEEP: they partition the accumulated claims
  into branches whose selector lists are pairwise refined, and give each branch the window its
  two regions determine.  Everything the sweep needs is the selector algebra, so it lifts to the
  interface unchanged.\<close>

definition sden :: "'s list \<Rightarrow> event_data list set" where
  "sden ss = (\<Union>s \<in> set ss. sdenot s)"

lemma sden_single [simp]: "sden [a] = sdenot a"
  by (simp add: sden_def)

lemma sden_compl: "sden (scompl a) = - sdenot a"
  by (simp add: sden_def scompl_correct)

lemma sden_inter: "sden (sels_inter as bs) = sden as \<inter> sden bs"
  unfolding sden_def by (rule sels_inter_correct)

lemma sden_sfulls [simp]: "sden sfulls = UNIV"
  unfolding sden_def by (rule sfulls_correct)

definition gtregion :: "event_data list \<Rightarrow> ('s \<times> region) list \<Rightarrow> region" where
  "gtregion t ps = foldr (\<lambda>p R. region_union (snd p) R)
                    (filter (\<lambda>p. t \<in> sdenot (fst p)) ps) (Region 0 [])"

lemma gtregion_Nil [simp]: "gtregion t [] = Region 0 []"
  by (simp add: gtregion_def)

lemma gtregion_Cons_in:
  "t \<in> sdenot (fst p) \<Longrightarrow> gtregion t (p # ps) = region_union (snd p) (gtregion t ps)"
  by (simp add: gtregion_def)

lemma gtregion_Cons_out:
  "t \<notin> sdenot (fst p) \<Longrightarrow> gtregion t (p # ps) = gtregion t ps"
  by (simp add: gtregion_def)

lemma gtregion_denot: "rdenot (gtregion t ps) = {i. (t, i) \<in> claimd ps}"
proof (induct ps)
  case Nil show ?case by simp
next
  case (Cons p ps)
  have C: "claimd (p # ps) = sdenot (fst p) \<times> rdenot (snd p) \<union> claimd ps"
    using claimd_append[of "[p]" ps] claimd_single[of p] by simp
  show ?case
  proof (cases "t \<in> sdenot (fst p)")
    case True
    have "rdenot (gtregion t (p # ps)) = rdenot (snd p) \<union> rdenot (gtregion t ps)"
      by (simp add: gtregion_Cons_in[OF True] region_union_correct)
    also have "... = rdenot (snd p) \<union> {i. (t, i) \<in> claimd ps}" using Cons.hyps by simp
    also have "... = {i. (t, i) \<in> claimd (p # ps)}" using C True by auto
    finally show ?thesis .
  next
    case False
    have "rdenot (gtregion t (p # ps)) = {i. (t, i) \<in> claimd ps}"
      by (simp add: gtregion_Cons_out[OF False] Cons.hyps)
    also have "... = {i. (t, i) \<in> claimd (p # ps)}" using C False by auto
    finally show ?thesis .
  qed
qed

subsubsection \<open>The tuple-space partition\<close>

fun gtbranches :: "('s \<times> region) list \<Rightarrow> ('s list \<times> region) list" where
  "gtbranches [] = [(sfulls, Region 0 [])]"
| "gtbranches (p # ps) = concat (map (\<lambda>(as, R).
     [(sels_inter [fst p] as, region_union (snd p) R),
      (sels_inter (scompl (fst p)) as, R)]) (gtbranches ps))"

lemma gtbranches_ConsI1:
  "(as, R) \<in> set (gtbranches ps) \<Longrightarrow>
   (sels_inter [fst p] as, region_union (snd p) R) \<in> set (gtbranches (p # ps))"
  by force

lemma gtbranches_ConsI2:
  "(as, R) \<in> set (gtbranches ps) \<Longrightarrow>
   (sels_inter (scompl (fst p)) as, R) \<in> set (gtbranches (p # ps))"
  by force

lemma gtbranches_ConsD:
  assumes "(as, R) \<in> set (gtbranches (p # ps))"
  obtains as' R' where "(as', R') \<in> set (gtbranches ps)"
    and "(as, R) = (sels_inter [fst p] as', region_union (snd p) R')
       \<or> (as, R) = (sels_inter (scompl (fst p)) as', R')"
proof -
  from assms obtain x where x: "x \<in> set (gtbranches ps)"
    and m: "(as, R) \<in> set ((\<lambda>(as', R').
        [(sels_inter [fst p] as', region_union (snd p) R'),
         (sels_inter (scompl (fst p)) as', R')]) x)"
    by auto
  obtain as' R' where xeq: "x = (as', R')" by (cases x) auto
  from m have "(as, R) = (sels_inter [fst p] as', region_union (snd p) R')
             \<or> (as, R) = (sels_inter (scompl (fst p)) as', R')"
    unfolding xeq by auto
  thus ?thesis using that[of as' R'] x[unfolded xeq] by blast
qed

declare gtbranches.simps(2) [simp del]

text \<open>The partition property, again for an ARBITRARY branch predicate: a tuple lies in exactly
  the branch of its match vector, and that branch's region is the tuple's @{const gtregion}.\<close>

lemma gtbranches_split:
  "(\<exists>(as, R) \<in> set (gtbranches ps). t \<in> sden as \<and> P R) \<longleftrightarrow> P (gtregion t ps)"
proof (induct ps arbitrary: P)
  case Nil
  have "t \<in> sden sfulls" by simp
  thus ?case by simp
next
  case (Cons p ps)
  show ?case
  proof (cases "t \<in> sdenot (fst p)")
    case True
    have "(\<exists>(as, R) \<in> set (gtbranches (p # ps)). t \<in> sden as \<and> P R)
            \<longleftrightarrow> (\<exists>(as, R) \<in> set (gtbranches ps). t \<in> sden as \<and> P (region_union (snd p) R))"
    proof
      assume "\<exists>(as, R) \<in> set (gtbranches (p # ps)). t \<in> sden as \<and> P R"
      then obtain as R where m: "(as, R) \<in> set (gtbranches (p # ps))"
        and ta: "t \<in> sden as" and PR: "P R" by auto
      from m obtain as' R' where m': "(as', R') \<in> set (gtbranches ps)"
        and disj: "(as, R) = (sels_inter [fst p] as', region_union (snd p) R')
                 \<or> (as, R) = (sels_inter (scompl (fst p)) as', R')"
        by (rule gtbranches_ConsD)
      from disj have "t \<in> sden as' \<and> P (region_union (snd p) R')"
      proof
        assume e: "(as, R) = (sels_inter [fst p] as', region_union (snd p) R')"
        have "t \<in> sden (sels_inter [fst p] as')" using ta e by simp
        hence "t \<in> sden as'" unfolding sden_inter by simp
        thus ?thesis using PR e by simp
      next
        assume e: "(as, R) = (sels_inter (scompl (fst p)) as', R')"
        have "t \<in> sden (sels_inter (scompl (fst p)) as')" using ta e by simp
        hence "t \<in> sden (scompl (fst p))" unfolding sden_inter by simp
        hence False using True by (simp add: sden_compl)
        thus ?thesis ..
      qed
      thus "\<exists>(as, R) \<in> set (gtbranches ps). t \<in> sden as \<and> P (region_union (snd p) R)"
        using m' by auto
    next
      assume "\<exists>(as, R) \<in> set (gtbranches ps). t \<in> sden as \<and> P (region_union (snd p) R)"
      then obtain as' R' where m': "(as', R') \<in> set (gtbranches ps)"
        and ta: "t \<in> sden as'" and PR: "P (region_union (snd p) R')" by auto
      have g: "t \<in> sden (sels_inter [fst p] as')"
        unfolding sden_inter using True ta by simp
      show "\<exists>(as, R) \<in> set (gtbranches (p # ps)). t \<in> sden as \<and> P R"
        using gtbranches_ConsI1[OF m', of p] g PR by auto
    qed
    also have "... \<longleftrightarrow> P (region_union (snd p) (gtregion t ps))" by (rule Cons.hyps)
    finally show ?thesis by (simp add: gtregion_Cons_in[OF True])
  next
    case False
    have "(\<exists>(as, R) \<in> set (gtbranches (p # ps)). t \<in> sden as \<and> P R)
            \<longleftrightarrow> (\<exists>(as, R) \<in> set (gtbranches ps). t \<in> sden as \<and> P R)"
    proof
      assume "\<exists>(as, R) \<in> set (gtbranches (p # ps)). t \<in> sden as \<and> P R"
      then obtain as R where m: "(as, R) \<in> set (gtbranches (p # ps))"
        and ta: "t \<in> sden as" and PR: "P R" by auto
      from m obtain as' R' where m': "(as', R') \<in> set (gtbranches ps)"
        and disj: "(as, R) = (sels_inter [fst p] as', region_union (snd p) R')
                 \<or> (as, R) = (sels_inter (scompl (fst p)) as', R')"
        by (rule gtbranches_ConsD)
      from disj have "t \<in> sden as' \<and> P R'"
      proof
        assume e: "(as, R) = (sels_inter [fst p] as', region_union (snd p) R')"
        have "t \<in> sden (sels_inter [fst p] as')" using ta e by simp
        hence "t \<in> sden [fst p]" unfolding sden_inter by simp
        hence False using False by simp
        thus ?thesis ..
      next
        assume e: "(as, R) = (sels_inter (scompl (fst p)) as', R')"
        have "t \<in> sden (sels_inter (scompl (fst p)) as')" using ta e by simp
        hence "t \<in> sden as'" unfolding sden_inter by simp
        thus ?thesis using PR e by auto
      qed
      thus "\<exists>(as, R) \<in> set (gtbranches ps). t \<in> sden as \<and> P R"
        using m' by auto
    next
      assume "\<exists>(as, R) \<in> set (gtbranches ps). t \<in> sden as \<and> P R"
      then obtain as' R' where m': "(as', R') \<in> set (gtbranches ps)"
        and ta: "t \<in> sden as'" and PR: "P R'" by auto
      have g: "t \<in> sden (sels_inter (scompl (fst p)) as')"
        unfolding sden_inter using False ta by (simp add: sden_compl)
      show "\<exists>(as, R) \<in> set (gtbranches (p # ps)). t \<in> sden as \<and> P R"
        using gtbranches_ConsI2[OF m', of p] g PR by auto
    qed
    also have "... \<longleftrightarrow> P (gtregion t ps)" by (rule Cons.hyps)
    finally show ?thesis by (simp add: gtregion_Cons_out[OF False])
  qed
qed

subsubsection \<open>The generic sweep and its two instances\<close>

definition gclaim_sweep ::
  "(region \<Rightarrow> region \<Rightarrow> region) \<Rightarrow> ('s \<times> region) list \<Rightarrow> ('s \<times> region) list
     \<Rightarrow> ('s \<times> region) list" where
  "gclaim_sweep W ca cb = concat (map (\<lambda>(as, Ra). concat (map (\<lambda>(bs, Rb).
       map (\<lambda>g. (g, W Ra Rb)) (sels_inter as bs)) (gtbranches cb))) (gtbranches ca))"

lemma gclaim_sweep_memD:
  assumes "q \<in> set (gclaim_sweep W ca cb)"
  obtains as Ra bs Rb g where "(as, Ra) \<in> set (gtbranches ca)"
    and "(bs, Rb) \<in> set (gtbranches cb)" and "g \<in> set (sels_inter as bs)"
    and "q = (g, W Ra Rb)"
proof -
  show thesis using assms that unfolding gclaim_sweep_def by auto
qed


lemma gclaim_sweep_memI:
  assumes a: "(as, Ra) \<in> set (gtbranches ca)" and b: "(bs, Rb) \<in> set (gtbranches cb)"
    and g: "g \<in> set (sels_inter as bs)"
  shows "(g, W Ra Rb) \<in> set (gclaim_sweep W ca cb)"
proof -
  have 1: "(g, W Ra Rb) \<in> set (map (\<lambda>g. (g, W Ra Rb)) (sels_inter as bs))"
    using imageI[OF g, of "\<lambda>g. (g, W Ra Rb)"] by simp
  have 2: "(g, W Ra Rb) \<in> set (concat (map (\<lambda>(bs', Rb').
      map (\<lambda>g. (g, W Ra Rb')) (sels_inter as bs')) (gtbranches cb)))"
    by (rule in_set_concat_map[OF b]) (use 1 in simp)
  show ?thesis
    unfolding gclaim_sweep_def
    by (rule in_set_concat_map[OF a]) (use 2 in simp)
qed

theorem gclaim_sweep_correct:
  "claimd (gclaim_sweep W ca cb) = {(t, i). i \<in> rdenot (W (gtregion t ca) (gtregion t cb))}"
proof -
  have main: "(t, i) \<in> claimd (gclaim_sweep W ca cb)
                \<longleftrightarrow> i \<in> rdenot (W (gtregion t ca) (gtregion t cb))" for t i
  proof
    assume "(t, i) \<in> claimd (gclaim_sweep W ca cb)"
    then obtain q where q: "q \<in> set (gclaim_sweep W ca cb)"
      and tq: "t \<in> sdenot (fst q)" and iq: "i \<in> rdenot (snd q)"
      unfolding claimd_def by auto
    from q obtain as Ra bs Rb g where a: "(as, Ra) \<in> set (gtbranches ca)"
      and b: "(bs, Rb) \<in> set (gtbranches cb)" and g: "g \<in> set (sels_inter as bs)"
      and qe: "q = (g, W Ra Rb)" by (rule gclaim_sweep_memD)
    have "t \<in> sden (sels_inter as bs)" using tq qe g unfolding sden_def by auto
    hence ta: "t \<in> sden as" and tb: "t \<in> sden bs"
      unfolding sden_inter by simp_all
    have iq': "i \<in> rdenot (W Ra Rb)" using iq qe by simp
    have "\<exists>(as', R') \<in> set (gtbranches ca). t \<in> sden as' \<and> i \<in> rdenot (W R' Rb)"
      using a ta iq' by auto
    hence "i \<in> rdenot (W (gtregion t ca) Rb)"
      using gtbranches_split[of ca t "\<lambda>R'. i \<in> rdenot (W R' Rb)"] by blast
    hence "\<exists>(bs', R') \<in> set (gtbranches cb). t \<in> sden bs' \<and> i \<in> rdenot (W (gtregion t ca) R')"
      using b tb by auto
    thus "i \<in> rdenot (W (gtregion t ca) (gtregion t cb))"
      using gtbranches_split[of cb t "\<lambda>R'. i \<in> rdenot (W (gtregion t ca) R')"] by blast
  next
    assume i: "i \<in> rdenot (W (gtregion t ca) (gtregion t cb))"
    have "\<exists>(as, R) \<in> set (gtbranches ca). t \<in> sden as \<and> i \<in> rdenot (W R (gtregion t cb))"
      using gtbranches_split[of ca t "\<lambda>R. i \<in> rdenot (W R (gtregion t cb))"] i by blast
    then obtain as Ra where a: "(as, Ra) \<in> set (gtbranches ca)"
      and ta: "t \<in> sden as" and i2: "i \<in> rdenot (W Ra (gtregion t cb))" by auto
    have "\<exists>(bs, R) \<in> set (gtbranches cb). t \<in> sden bs \<and> i \<in> rdenot (W Ra R)"
      using gtbranches_split[of cb t "\<lambda>R. i \<in> rdenot (W Ra R)"] i2 by blast
    then obtain bs Rb where b: "(bs, Rb) \<in> set (gtbranches cb)"
      and tb: "t \<in> sden bs" and i3: "i \<in> rdenot (W Ra Rb)" by auto
    have "t \<in> sden (sels_inter as bs)" unfolding sden_inter using ta tb by simp
    then obtain g where g: "g \<in> set (sels_inter as bs)" and tg: "t \<in> sdenot g"
      unfolding sden_def by auto
    have "(g, W Ra Rb) \<in> set (gclaim_sweep W ca cb)" by (rule gclaim_sweep_memI[OF a b g])
    thus "(t, i) \<in> claimd (gclaim_sweep W ca cb)"
      using tg i3 unfolding claimd_def by force
  qed
  show ?thesis
  proof (rule set_eqI)
    fix x show "x \<in> claimd (gclaim_sweep W ca cb)
                  \<longleftrightarrow> x \<in> {(t, i). i \<in> rdenot (W (gtregion t ca) (gtregion t cb))}"
      by (cases x) (simp add: main)
  qed
qed

definition gclaim_since ::
  "nat \<Rightarrow> (Formula.name \<times> event_data list) rtrace \<Rightarrow> Interval.\<I>
     \<Rightarrow> ('s \<times> region) list \<Rightarrow> ('s \<times> region) list \<Rightarrow> ('s \<times> region) list" where
  "gclaim_since N \<pi> I = gclaim_sweep (region_since N \<pi> I)"

definition gclaim_until ::
  "nat \<Rightarrow> (Formula.name \<times> event_data list) rtrace \<Rightarrow> Interval.\<I>
     \<Rightarrow> ('s \<times> region) list \<Rightarrow> ('s \<times> region) list \<Rightarrow> ('s \<times> region) list" where
  "gclaim_until N \<pi> I = gclaim_sweep (region_until N \<pi> I)"

text \<open>Exactness of both lifts: the right-hand sides are the @{const RSS} clauses for
  @{const Since} and @{const Until} verbatim, with the recursive occurrences replaced by the child
  claims' denotations and the window bound in front.\<close>

theorem gclaim_since_correct:
  "claimd (gclaim_since N \<pi> I ca cb)
     = {(t, i). i < N \<and> r\<tau> \<pi> i \<noteq> None \<and>
         (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (t, j) \<in> claimd cb \<and>
            (\<forall>k \<in> {j <.. i}. (t, k) \<in> claimd ca))}"
proof -
  have "claimd (gclaim_since N \<pi> I ca cb)
          = {(t, i). i \<in> rdenot (region_since N \<pi> I (gtregion t ca) (gtregion t cb))}"
    unfolding gclaim_since_def by (rule gclaim_sweep_correct)
  also have "... = {(t, i). i < N \<and> r\<tau> \<pi> i \<noteq> None \<and>
         (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (t, j) \<in> claimd cb \<and>
            (\<forall>k \<in> {j <.. i}. (t, k) \<in> claimd ca))}"
  proof (rule set_eqI)
    fix x show "x \<in> {(t, i). i \<in> rdenot (region_since N \<pi> I (gtregion t ca) (gtregion t cb))}
                  \<longleftrightarrow> x \<in> {(t, i). i < N \<and> r\<tau> \<pi> i \<noteq> None \<and>
                       (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (t, j) \<in> claimd cb \<and>
                          (\<forall>k \<in> {j <.. i}. (t, k) \<in> claimd ca))}"
      by (cases x) (simp add: region_since_correct gtregion_denot)
  qed
  finally show ?thesis .
qed

theorem gclaim_until_correct:
  "claimd (gclaim_until N \<pi> I ca cb)
     = {(t, i). i < N \<and> r\<tau> \<pi> i \<noteq> None \<and>
         (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (t, j) \<in> claimd cb \<and>
            (\<forall>k \<in> {i ..< j}. (t, k) \<in> claimd ca))}"
proof -
  have "claimd (gclaim_until N \<pi> I ca cb)
          = {(t, i). i \<in> rdenot (region_until N \<pi> I (gtregion t ca) (gtregion t cb))}"
    unfolding gclaim_until_def by (rule gclaim_sweep_correct)
  also have "... = {(t, i). i < N \<and> r\<tau> \<pi> i \<noteq> None \<and>
         (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (t, j) \<in> claimd cb \<and>
            (\<forall>k \<in> {i ..< j}. (t, k) \<in> claimd ca))}"
  proof (rule set_eqI)
    fix x show "x \<in> {(t, i). i \<in> rdenot (region_until N \<pi> I (gtregion t ca) (gtregion t cb))}
                  \<longleftrightarrow> x \<in> {(t, i). i < N \<and> r\<tau> \<pi> i \<noteq> None \<and>
                       (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (t, j) \<in> claimd cb \<and>
                          (\<forall>k \<in> {i ..< j}. (t, k) \<in> claimd ca))}"
      by (cases x) (simp add: region_until_correct gtregion_denot)
  qed
  finally show ?thesis .
qed

lemma gbclaim_sweep:
  assumes W: "\<And>Ra Rb. rdenot (W Ra Rb) \<subseteq> {0 ..< N}"
  shows "bclaim N (gclaim_sweep W ca cb)"
proof (unfold bclaim_def, intro ballI)
  fix q assume "q \<in> set (gclaim_sweep W ca cb)"
  then obtain as Ra bs Rb g where "q = (g, W Ra Rb)" by (rule gclaim_sweep_memD)
  thus "rdenot (snd q) \<subseteq> {0 ..< N}" using W by simp
qed
subsection \<open>The temporal windows over observation sequences, generically\<close>

text \<open>A temporal operator's settled set is a sweep whose window is read off the two
  regions, restricted to the operator's own arity.  Restriction is where the arity top is
  needed, and the sweep is where the selector algebra is.\<close>

definition gregion_since_o :: "\<I> \<Rightarrow> obs_seq \<Rightarrow> region \<Rightarrow> region \<Rightarrow> region" where
  "gregion_since_o I obs Ra Rb = region_of_pred (obs_lit_bound obs)
     (\<lambda>i. obs_known obs i \<and> (\<forall>j \<le> i. \<not> ofail I obs i j \<longrightarrow>
            obs_known obs j \<and> j \<in> rdenot Rb \<and> (\<forall>k \<in> {j<..i}. k \<in> rdenot Ra)))"

definition gregion_until_o :: "\<I> \<Rightarrow> obs_seq \<Rightarrow> region \<Rightarrow> region \<Rightarrow> region" where
  "gregion_until_o I obs Ra Rb = region_of_pred (obs_lit_bound obs)
     (\<lambda>i. obs_known obs i \<and> (\<forall>j. i \<le> j \<longrightarrow> \<not> oufail I obs i j \<longrightarrow>
            obs_known obs j \<and> j \<in> rdenot Rb \<and> (\<forall>k \<in> {i..<j}. k \<in> rdenot Ra)))"

definition gclaim_since_o ::
  "nat list \<Rightarrow> nat list \<Rightarrow> \<I> \<Rightarrow> obs_seq
     \<Rightarrow> ('s \<times> region) list \<Rightarrow> ('s \<times> region) list \<Rightarrow> ('s \<times> region) list" where
  "gclaim_since_o a\<alpha> a\<beta> I obs CA CB =
     claim_inter [(sarity (length a\<beta>), Region (obs_lit_bound obs) [])]
       (gclaim_sweep (gregion_since_o I obs) (claim_relo a\<alpha> a\<beta> CA) CB)"

definition gclaim_until_o ::
  "nat list \<Rightarrow> nat list \<Rightarrow> \<I> \<Rightarrow> obs_seq
     \<Rightarrow> ('s \<times> region) list \<Rightarrow> ('s \<times> region) list \<Rightarrow> ('s \<times> region) list" where
  "gclaim_until_o a\<alpha> a\<beta> I obs CA CB =
     claim_inter [(sarity (length a\<beta>), Region (obs_lit_bound obs) [])]
       (gclaim_sweep (gregion_until_o I obs) (claim_relo a\<alpha> a\<beta> CA) CB)"


theorem gclaim_since_o_settled:
  assumes sub: "set a\<alpha> \<subseteq> set a\<beta>" and da: "distinct a\<alpha>" and db: "distinct a\<beta>"
  shows "claimd (gclaim_since_o a\<alpha> a\<beta> I obs CA CB)
           = since_settled_o (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>)
               (claimd CA) (claimd CB)"
proof -
  have main: "(t, i) \<in> claimd (gclaim_since_o a\<alpha> a\<beta> I obs CA CB)
                \<longleftrightarrow> (t, i) \<in> since_settled_o (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>)
                      (claimd CA) (claimd CB)" for t i
  proof
    assume "(t, i) \<in> claimd (gclaim_since_o a\<alpha> a\<beta> I obs CA CB)"
    hence slab: "(t, i) \<in> claimd [(sarity (length a\<beta>),
                    Region (obs_lit_bound obs) [])]"
      and swp: "(t, i) \<in> claimd (gclaim_sweep (gregion_since_o I obs)
                    (claim_relo a\<alpha> a\<beta> CA) CB)"
      unfolding gclaim_since_o_def claim_inter_correct by auto
    have lt: "length t = length a\<beta>" using slab unfolding gclaimd_arity_slab by simp
    have RA: "rdenot (gtregion t (claim_relo a\<alpha> a\<beta> CA))
                = {k. (perm_tuple a\<beta> a\<alpha> t, k) \<in> claimd CA}"
      unfolding gtregion_denot claim_relo_claimd[OF sub da db] using lt by auto
    have RB: "rdenot (gtregion t CB) = {j. (t, j) \<in> claimd CB}"
      by (rule gtregion_denot)
    have "i \<in> rdenot (gregion_since_o I obs (gtregion t (claim_relo a\<alpha> a\<beta> CA))
                       (gtregion t CB))"
      using swp unfolding gclaim_sweep_correct by simp
    hence P: "obs_known obs i \<and> (\<forall>j \<le> i. \<not> ofail I obs i j \<longrightarrow>
            obs_known obs j \<and> (t, j) \<in> claimd CB
            \<and> (\<forall>k \<in> {j<..i}. (perm_tuple a\<beta> a\<alpha> t, k) \<in> claimd CA))"
      unfolding gregion_since_o_def region_of_pred_correct RA RB by auto
    show "(t, i) \<in> since_settled_o (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>)
            (claimd CA) (claimd CB)"
      unfolding since_settled_o_def using lt P by auto
  next
    assume "(t, i) \<in> since_settled_o (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>)
              (claimd CA) (claimd CB)"
    hence lt: "length t = length a\<beta>"
      and P: "obs_known obs i \<and> (\<forall>j \<le> i. \<not> ofail I obs i j \<longrightarrow>
            obs_known obs j \<and> (t, j) \<in> claimd CB
            \<and> (\<forall>k \<in> {j<..i}. (perm_tuple a\<beta> a\<alpha> t, k) \<in> claimd CA))"
      unfolding since_settled_o_def by auto
    have ib: "i < obs_lit_bound obs" using P obs_known_lt_bound by blast
    have slab: "(t, i) \<in> claimd [(sarity (length a\<beta>),
                    Region (obs_lit_bound obs) [])]"
      unfolding gclaimd_arity_slab using lt ib by simp
    have RA: "rdenot (gtregion t (claim_relo a\<alpha> a\<beta> CA))
                = {k. (perm_tuple a\<beta> a\<alpha> t, k) \<in> claimd CA}"
      unfolding gtregion_denot claim_relo_claimd[OF sub da db] using lt by auto
    have RB: "rdenot (gtregion t CB) = {j. (t, j) \<in> claimd CB}"
      by (rule gtregion_denot)
    have "i \<in> rdenot (gregion_since_o I obs (gtregion t (claim_relo a\<alpha> a\<beta> CA))
                       (gtregion t CB))"
      unfolding gregion_since_o_def region_of_pred_correct RA RB using ib P by auto
    hence "(t, i) \<in> claimd (gclaim_sweep (gregion_since_o I obs)
                    (claim_relo a\<alpha> a\<beta> CA) CB)"
      unfolding gclaim_sweep_correct by simp
    thus "(t, i) \<in> claimd (gclaim_since_o a\<alpha> a\<beta> I obs CA CB)"
      unfolding gclaim_since_o_def claim_inter_correct using slab by auto
  qed
  show ?thesis
  proof (rule set_eqI)
    fix x show "x \<in> claimd (gclaim_since_o a\<alpha> a\<beta> I obs CA CB)
                  \<longleftrightarrow> x \<in> since_settled_o (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>)
                        (claimd CA) (claimd CB)"
    proof (cases x)
      case (Pair t i)
      show ?thesis unfolding Pair using main[of t i] by simp
    qed
  qed
qed

theorem gclaim_until_o_settled:
  assumes sub: "set a\<alpha> \<subseteq> set a\<beta>" and da: "distinct a\<alpha>" and db: "distinct a\<beta>"
  shows "claimd (gclaim_until_o a\<alpha> a\<beta> I obs CA CB)
           = until_settled_o (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>)
               (claimd CA) (claimd CB)"
proof -
  have main: "(t, i) \<in> claimd (gclaim_until_o a\<alpha> a\<beta> I obs CA CB)
                \<longleftrightarrow> (t, i) \<in> until_settled_o (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>)
                      (claimd CA) (claimd CB)" for t i
  proof
    assume "(t, i) \<in> claimd (gclaim_until_o a\<alpha> a\<beta> I obs CA CB)"
    hence slab: "(t, i) \<in> claimd [(sarity (length a\<beta>),
                    Region (obs_lit_bound obs) [])]"
      and swp: "(t, i) \<in> claimd (gclaim_sweep (gregion_until_o I obs)
                    (claim_relo a\<alpha> a\<beta> CA) CB)"
      unfolding gclaim_until_o_def claim_inter_correct by auto
    have lt: "length t = length a\<beta>" using slab unfolding gclaimd_arity_slab by simp
    have RA: "rdenot (gtregion t (claim_relo a\<alpha> a\<beta> CA))
                = {k. (perm_tuple a\<beta> a\<alpha> t, k) \<in> claimd CA}"
      unfolding gtregion_denot claim_relo_claimd[OF sub da db] using lt by auto
    have RB: "rdenot (gtregion t CB) = {j. (t, j) \<in> claimd CB}"
      by (rule gtregion_denot)
    have "i \<in> rdenot (gregion_until_o I obs (gtregion t (claim_relo a\<alpha> a\<beta> CA))
                       (gtregion t CB))"
      using swp unfolding gclaim_sweep_correct by simp
    hence P: "obs_known obs i \<and> (\<forall>j. i \<le> j \<longrightarrow> \<not> oufail I obs i j \<longrightarrow>
            obs_known obs j \<and> (t, j) \<in> claimd CB
            \<and> (\<forall>k \<in> {i..<j}. (perm_tuple a\<beta> a\<alpha> t, k) \<in> claimd CA))"
      unfolding gregion_until_o_def region_of_pred_correct RA RB by auto
    show "(t, i) \<in> until_settled_o (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>)
            (claimd CA) (claimd CB)"
      unfolding until_settled_o_def using lt P by auto
  next
    assume "(t, i) \<in> until_settled_o (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>)
              (claimd CA) (claimd CB)"
    hence lt: "length t = length a\<beta>"
      and P: "obs_known obs i \<and> (\<forall>j. i \<le> j \<longrightarrow> \<not> oufail I obs i j \<longrightarrow>
            obs_known obs j \<and> (t, j) \<in> claimd CB
            \<and> (\<forall>k \<in> {i..<j}. (perm_tuple a\<beta> a\<alpha> t, k) \<in> claimd CA))"
      unfolding until_settled_o_def by auto
    have ib: "i < obs_lit_bound obs" using P obs_known_lt_bound by blast
    have slab: "(t, i) \<in> claimd [(sarity (length a\<beta>),
                    Region (obs_lit_bound obs) [])]"
      unfolding gclaimd_arity_slab using lt ib by simp
    have RA: "rdenot (gtregion t (claim_relo a\<alpha> a\<beta> CA))
                = {k. (perm_tuple a\<beta> a\<alpha> t, k) \<in> claimd CA}"
      unfolding gtregion_denot claim_relo_claimd[OF sub da db] using lt by auto
    have RB: "rdenot (gtregion t CB) = {j. (t, j) \<in> claimd CB}"
      by (rule gtregion_denot)
    have "i \<in> rdenot (gregion_until_o I obs (gtregion t (claim_relo a\<alpha> a\<beta> CA))
                       (gtregion t CB))"
      unfolding gregion_until_o_def region_of_pred_correct RA RB using ib P by auto
    hence "(t, i) \<in> claimd (gclaim_sweep (gregion_until_o I obs)
                    (claim_relo a\<alpha> a\<beta> CA) CB)"
      unfolding gclaim_sweep_correct by simp
    thus "(t, i) \<in> claimd (gclaim_until_o a\<alpha> a\<beta> I obs CA CB)"
      unfolding gclaim_until_o_def claim_inter_correct using slab by auto
  qed
  show ?thesis
  proof (rule set_eqI)
    fix x show "x \<in> claimd (gclaim_until_o a\<alpha> a\<beta> I obs CA CB)
                  \<longleftrightarrow> x \<in> until_settled_o (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>)
                        (claimd CA) (claimd CB)"
    proof (cases x)
      case (Pair t i)
      show ?thesis unfolding Pair using main[of t i] by simp
    qed
  qed
qed

lemma gbclaim_claim_since_o:
  "bclaim (obs_lit_bound obs) (gclaim_since_o a\<alpha> a\<beta> I obs CA CB)"
  unfolding gclaim_since_o_def by (intro gbclaim_inter1) (auto simp: bclaim_def)

lemma gbclaim_claim_until_o:
  "bclaim (obs_lit_bound obs) (gclaim_until_o a\<alpha> a\<beta> I obs CA CB)"
  unfolding gclaim_until_o_def by (intro gbclaim_inter1) (auto simp: bclaim_def)


lemma gtpure_claim_since_o: "tpure (length a\<beta>) (gclaim_since_o a\<alpha> a\<beta> I obs CA CB)"
  unfolding tpure_def gclaim_since_o_def claim_inter_correct gclaimd_arity_slab by auto

lemma gtpure_claim_until_o: "tpure (length a\<beta>) (gclaim_until_o a\<alpha> a\<beta> I obs CA CB)"
  unfolding tpure_def gclaim_until_o_def claim_inter_correct gclaimd_arity_slab by auto

lemma gtpure_since_minus:
  "tpure (length a\<beta>) (claim_minus (obs_lit_bound obs) (gclaim_since_o a\<alpha> a\<beta> I obs CA CB) X)"
  by (rule tpure_minus[OF gtpure_claim_since_o gbclaim_claim_since_o])

lemma gtpure_until_minus:
  "tpure (length a\<beta>) (claim_minus (obs_lit_bound obs) (gclaim_until_o a\<alpha> a\<beta> I obs CA CB) X)"
  by (rule tpure_minus[OF gtpure_claim_until_o gbclaim_claim_until_o])

subsection \<open>The eleventh station, generically: Since\<close>

fun gsince_step_c ::
  "nat list \<Rightarrow> nat list \<Rightarrow> \<I> \<Rightarrow> obs_seq
     \<Rightarrow> ('s \<times> region) list \<Rightarrow> ('s \<times> region) list
     \<Rightarrow> (event_data list \<times> nat) list \<Rightarrow> (event_data list \<times> nat) list \<Rightarrow> (2, 's) gcrinput
     \<Rightarrow> 's gcroutput list \<times> (obs_seq \<times> (('s \<times> region) list \<times> ('s \<times> region) list)
          \<times> (event_data list \<times> nat) list \<times> (event_data list \<times> nat) list)" where
  "gsince_step_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> (GrVal k j v) =
     (if k = 1
      then (map gco_val (alpha_out (perm_tuple a\<beta> a\<alpha>) I obs v\<alpha> v\<beta> v j),
            (obs, (CA, CB), (v, j) # v\<alpha>, v\<beta>))
      else (map gco_val (beta_out (perm_tuple a\<beta> a\<alpha>) I obs v\<alpha> v\<beta> v j),
            (obs, (CA, CB), v\<alpha>, (v, j) # v\<beta>)))"
| "gsince_step_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> (GrAdv k c) =
     (if k = 1
      then ([GoAdv (claim_minus (obs_lit_bound obs)
              (gclaim_since_o a\<alpha> a\<beta> I obs (claim_union CA c) CB)
              (gclaim_since_o a\<alpha> a\<beta> I obs CA CB))],
            (obs, (claim_union CA c, CB), v\<alpha>, v\<beta>))
      else ([GoAdv (claim_minus (obs_lit_bound obs)
              (gclaim_since_o a\<alpha> a\<beta> I obs CA (claim_union CB c))
              (gclaim_since_o a\<alpha> a\<beta> I obs CA CB))],
            (obs, (CA, claim_union CB c), v\<alpha>, v\<beta>)))"
| "gsince_step_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> (GrTS i t) =
     (let obs' = insert_into_obsseq i t obs
      in (map gco_val (ts_out (perm_tuple a\<beta> a\<alpha>) I obs obs' v\<alpha> v\<beta>)
            @ [GoAdv (claim_minus (obs_lit_bound obs')
                (gclaim_since_o a\<alpha> a\<beta> I obs' CA CB)
                (gclaim_since_o a\<alpha> a\<beta> I obs CA CB))],
          (obs', (CA, CB), v\<alpha>, v\<beta>)))"

primcorec gsince_op_c ::
  "nat list \<Rightarrow> nat list \<Rightarrow> \<I> \<Rightarrow> obs_seq
     \<Rightarrow> ('s \<times> region) list \<Rightarrow> ('s \<times> region) list
     \<Rightarrow> (event_data list \<times> nat) list \<Rightarrow> (event_data list \<times> nat) list
     \<Rightarrow> ((2, 's) gcrinput, 's gcroutput) op" where
  "gsince_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> = Op (\<lambda>y.
     (fst (gsince_step_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> y),
      (case snd (gsince_step_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> y) of
        (obs', (CA', CB'), v\<alpha>', v\<beta>') \<Rightarrow> gsince_op_c a\<alpha> a\<beta> I obs' CA' CB' v\<alpha>' v\<beta>')))"

lemma gsince_delta_erase:
  assumes sub: "set a\<alpha> \<subseteq> set a\<beta>" and da: "distinct a\<alpha>" and db: "distinct a\<beta>"
  shows "claimd (claim_minus (obs_lit_bound obs)
           (gclaim_since_o a\<alpha> a\<beta> I obs CA' CB') (gclaim_since_o a\<alpha> a\<beta> I obs CA CB))
       = since_settled_o (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>) (claimd CA') (claimd CB')
         - since_settled_o (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>) (claimd CA) (claimd CB)"
  unfolding claim_minus_correct[OF gbclaim_claim_since_o]
    gclaim_since_o_settled[OF sub da db] ..

lemma gsince_delta_erase_ts:
  assumes sub: "set a\<alpha> \<subseteq> set a\<beta>" and da: "distinct a\<alpha>" and db: "distinct a\<beta>"
  shows "claimd (claim_minus (obs_lit_bound obs')
           (gclaim_since_o a\<alpha> a\<beta> I obs' CA CB) (gclaim_since_o a\<alpha> a\<beta> I obs CA CB))
       = since_settled_o (perm_tuple a\<beta> a\<alpha>) I obs' (length a\<beta>) (claimd CA) (claimd CB)
         - since_settled_o (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>) (claimd CA) (claimd CB)"
  unfolding claim_minus_correct[OF gbclaim_claim_since_o]
    gclaim_since_o_settled[OF sub da db] ..

lemma gsince_op_c_step:
  assumes CAd: "claimd CA = dn\<alpha>" and CBd: "claimd CB = dn\<beta>"
      and sub: "set a\<alpha> \<subseteq> set a\<beta>" and da: "distinct a\<alpha>" and db: "distinct a\<beta>"
  obtains obs' CA' CB' v\<alpha>' v\<beta>' where
    "map grout_of (fst (step (gsince_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m))
       = fst (step (since_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                   (grin_of m))"
    and "snd (step (gsince_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
           = gsince_op_c a\<alpha> a\<beta> I obs' CA' CB' v\<alpha>' v\<beta>'"
    and "snd (step (since_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                   (grin_of m))
           = since_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs'
               (claimd CA') (claimd CB') v\<alpha>' v\<beta>'"
proof (cases m)
  case (GrVal k j v)
  show ?thesis
  proof (cases "k = 1")
    case True
    show ?thesis
    proof (rule that[of obs CA CB "(v, j) # v\<alpha>" v\<beta>])
      show "map grout_of (fst (step (gsince_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m))
              = fst (step (since_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                          (grin_of m))"
        unfolding GrVal using True
        by (simp add: gmap_co_val_erase[OF alpha_out_all_Val])
      show "snd (step (gsince_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
              = gsince_op_c a\<alpha> a\<beta> I obs CA CB ((v, j) # v\<alpha>) v\<beta>"
        unfolding GrVal using True by simp
      show "snd (step (since_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                      (grin_of m))
              = since_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                  (claimd CA) (claimd CB) ((v, j) # v\<alpha>) v\<beta>"
        unfolding GrVal using True by (simp add: CAd CBd)
    qed
  next
    case False
    show ?thesis
    proof (rule that[of obs CA CB v\<alpha> "(v, j) # v\<beta>"])
      show "map grout_of (fst (step (gsince_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m))
              = fst (step (since_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                          (grin_of m))"
        unfolding GrVal using False
        by (simp add: gmap_co_val_erase[OF beta_out_all_Val])
      show "snd (step (gsince_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
              = gsince_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> ((v, j) # v\<beta>)"
        unfolding GrVal using False by simp
      show "snd (step (since_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                      (grin_of m))
              = since_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                  (claimd CA) (claimd CB) v\<alpha> ((v, j) # v\<beta>)"
        unfolding GrVal using False by (simp add: CAd CBd)
    qed
  qed
next
  case (GrAdv k c)
  show ?thesis
  proof (cases "k = 1")
    case True
    show ?thesis
    proof (rule that[of obs "claim_union CA c" CB v\<alpha> v\<beta>])
      have e: "claimd (claim_minus (obs_lit_bound obs)
                 (gclaim_since_o a\<alpha> a\<beta> I obs (claim_union CA c) CB)
                 (gclaim_since_o a\<alpha> a\<beta> I obs CA CB))
             = since_settled_o (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>)
                 (dn\<alpha> \<union> claimd c) dn\<beta>
               - since_settled_o (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>) dn\<alpha> dn\<beta>"
        unfolding gsince_delta_erase[OF sub da db]
        by (simp add: claim_union_correct CAd CBd)
      show "map grout_of (fst (step (gsince_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m))
              = fst (step (since_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                          (grin_of m))"
        unfolding GrAdv using True by (simp add: e)
      show "snd (step (gsince_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
              = gsince_op_c a\<alpha> a\<beta> I obs (claim_union CA c) CB v\<alpha> v\<beta>"
        unfolding GrAdv using True by simp
      show "snd (step (since_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                      (grin_of m))
              = since_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                  (claimd (claim_union CA c)) (claimd CB) v\<alpha> v\<beta>"
        unfolding GrAdv using True by (simp add: claim_union_correct CAd CBd)
    qed
  next
    case False
    show ?thesis
    proof (rule that[of obs CA "claim_union CB c" v\<alpha> v\<beta>])
      have e: "claimd (claim_minus (obs_lit_bound obs)
                 (gclaim_since_o a\<alpha> a\<beta> I obs CA (claim_union CB c))
                 (gclaim_since_o a\<alpha> a\<beta> I obs CA CB))
             = since_settled_o (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>)
                 dn\<alpha> (dn\<beta> \<union> claimd c)
               - since_settled_o (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>) dn\<alpha> dn\<beta>"
        unfolding gsince_delta_erase[OF sub da db]
        by (simp add: claim_union_correct CAd CBd)
      show "map grout_of (fst (step (gsince_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m))
              = fst (step (since_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                          (grin_of m))"
        unfolding GrAdv using False by (simp add: e)
      show "snd (step (gsince_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
              = gsince_op_c a\<alpha> a\<beta> I obs CA (claim_union CB c) v\<alpha> v\<beta>"
        unfolding GrAdv using False by simp
      show "snd (step (since_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                      (grin_of m))
              = since_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                  (claimd CA) (claimd (claim_union CB c)) v\<alpha> v\<beta>"
        unfolding GrAdv using False by (simp add: claim_union_correct CAd CBd)
    qed
  qed
next
  case (GrTS i t)
  show ?thesis
  proof (rule that[of "insert_into_obsseq i t obs" CA CB v\<alpha> v\<beta>])
    have e: "claimd (claim_minus (obs_lit_bound (insert_into_obsseq i t obs))
               (gclaim_since_o a\<alpha> a\<beta> I (insert_into_obsseq i t obs) CA CB)
               (gclaim_since_o a\<alpha> a\<beta> I obs CA CB))
           = since_settled_o (perm_tuple a\<beta> a\<alpha>) I (insert_into_obsseq i t obs)
               (length a\<beta>) dn\<alpha> dn\<beta>
             - since_settled_o (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>) dn\<alpha> dn\<beta>"
      unfolding gsince_delta_erase_ts[OF sub da db] by (simp add: CAd CBd)
    show "map grout_of (fst (step (gsince_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m))
            = fst (step (since_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                        (grin_of m))"
      unfolding GrTS
      by (simp add: Let_def e gmap_co_val_erase[OF ts_out_all_Val])
    show "snd (step (gsince_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
            = gsince_op_c a\<alpha> a\<beta> I (insert_into_obsseq i t obs) CA CB v\<alpha> v\<beta>"
      unfolding GrTS by (simp add: Let_def)
    show "snd (step (since_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                    (grin_of m))
            = since_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) (insert_into_obsseq i t obs)
                (claimd CA) (claimd CB) v\<alpha> v\<beta>"
      unfolding GrTS by (simp add: Let_def CAd CBd)
  qed
qed

theorem gsince_op_c_steps:
  assumes CAd: "claimd CA = dn\<alpha>" and CBd: "claimd CB = dn\<beta>"
      and sub: "set a\<alpha> \<subseteq> set a\<beta>" and da: "distinct a\<alpha>" and db: "distinct a\<beta>"
  shows "map grout_of (fst (steps (gsince_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) ms))
           = fst (steps (since_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                        (map grin_of ms))
       \<and> (\<exists>obs' CA' CB' v\<alpha>' v\<beta>'.
            snd (steps (gsince_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) ms)
              = gsince_op_c a\<alpha> a\<beta> I obs' CA' CB' v\<alpha>' v\<beta>'
          \<and> snd (steps (since_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                       (map grin_of ms))
              = since_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs'
                  (claimd CA') (claimd CB') v\<alpha>' v\<beta>')"
  using CAd CBd
proof (induct ms arbitrary: obs CA CB dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
  case Nil
  have st: "snd (steps (gsince_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) [])
              = gsince_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>"
    and str: "snd (steps (since_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                    (map grin_of []))
              = since_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                  (claimd CA) (claimd CB) v\<alpha> v\<beta>"
    by (simp_all add: Nil.prems)
  show ?case using st str by (auto intro!: exI)
next
  case (Cons m ms)
  obtain obs1 CA1 CB1 va1 vb1 where
    o1: "map grout_of (fst (step (gsince_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m))
           = fst (step (since_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                       (grin_of m))"
    and s1: "snd (step (gsince_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
               = gsince_op_c a\<alpha> a\<beta> I obs1 CA1 CB1 va1 vb1"
    and r1: "snd (step (since_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                       (grin_of m))
               = since_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs1
                   (claimd CA1) (claimd CB1) va1 vb1"
    using gsince_op_c_step[where CA = CA and CB = CB and dn\<alpha> = dn\<alpha> and dn\<beta> = dn\<beta>
            and obs = obs and v\<alpha> = v\<alpha> and v\<beta> = v\<beta> and m = m,
            OF Cons.prems(1) Cons.prems(2) sub da db] by blast
  have IH: "map grout_of (fst (steps (gsince_op_c a\<alpha> a\<beta> I obs1 CA1 CB1 va1 vb1) ms))
              = fst (steps (since_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs1
                            (claimd CA1) (claimd CB1) va1 vb1) (map grin_of ms))
          \<and> (\<exists>obs' CA' CB' v\<alpha>' v\<beta>'.
               snd (steps (gsince_op_c a\<alpha> a\<beta> I obs1 CA1 CB1 va1 vb1) ms)
                 = gsince_op_c a\<alpha> a\<beta> I obs' CA' CB' v\<alpha>' v\<beta>'
             \<and> snd (steps (since_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs1
                           (claimd CA1) (claimd CB1) va1 vb1) (map grin_of ms))
                 = since_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs'
                     (claimd CA') (claimd CB') v\<alpha>' v\<beta>')"
    by (rule Cons.hyps[OF refl refl])
  show ?case
    unfolding steps_Cons[of "gsince_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>" m]
              list.map(2)
              steps_Cons[of "since_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>"
                            "grin_of m"]
    using o1 s1 r1 IH by auto
qed

lemma gsince_step_c_pure:
  "GoAdv c \<in> set (fst (gsince_step_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> m)) \<Longrightarrow> tpure (length a\<beta>) c"
  by (cases m)
     (auto simp: Let_def tpure_empty gtpure_since_minus
           dest!: gco_val_GoAdvD1 gco_val_GoAdvD2 split: if_splits)

lemma gsince_op_c_next:
  obtains obs' CA' CB' v\<alpha>' v\<beta>' where
    "snd (step (gsince_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
       = gsince_op_c a\<alpha> a\<beta> I obs' CA' CB' v\<alpha>' v\<beta>'"
proof -
  obtain obs' r2 va' vb' where e:
    "snd (gsince_step_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> m) = (obs', r2, va', vb')"
    using prod_cases4 by blast
  obtain CA' CB' where r2: "r2 = (CA', CB')" by (cases r2) auto
  show thesis by (rule that[of obs' CA' CB' va' vb']) (simp add: e r2)
qed

lemma gsince_op_c_pure_run:
  "GoAdv c \<in> set (fst (steps (gsince_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) ms))
     \<Longrightarrow> tpure (length a\<beta>) c"
proof (induct ms arbitrary: obs CA CB v\<alpha> v\<beta>)
  case Nil thus ?case by simp
next
  case (Cons m ms)
  obtain obs' CA' CB' va' vb' where nx:
    "snd (step (gsince_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
       = gsince_op_c a\<alpha> a\<beta> I obs' CA' CB' va' vb'"
    by (rule gsince_op_c_next)
  from Cons.prems consider
      (hd) "GoAdv c \<in> set (fst (step (gsince_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m))"
    | (tl) "GoAdv c \<in> set (fst (steps (snd (step (gsince_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)) ms))"
    unfolding steps_Cons by auto
  then show ?case
  proof cases
    case hd
    hence "GoAdv c \<in> set (fst (gsince_step_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> m))" by simp
    thus ?thesis by (rule gsince_step_c_pure)
  next
    case tl
    thus ?thesis unfolding nx by (rule Cons.hyps)
  qed
qed

theorem gsince_op_c_csim:
  assumes CAd: "claimd CA = dn\<alpha>" and CBd: "claimd CB = dn\<beta>"
      and sub: "set a\<alpha> \<subseteq> set a\<beta>" and da: "distinct a\<alpha>" and db: "distinct a\<beta>"
  shows "gcsim grin_of P (length a\<beta>)
           (gsince_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>)
           (since_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)"
  unfolding gcsim_def
  using gsince_op_c_steps[OF assms] gsince_op_c_pure_run by blast
subsection \<open>The twelfth station, generically: Until\<close>

fun guntil_step_c ::
  "nat list \<Rightarrow> nat list \<Rightarrow> \<I> \<Rightarrow> obs_seq
     \<Rightarrow> ('s \<times> region) list \<Rightarrow> ('s \<times> region) list
     \<Rightarrow> (event_data list \<times> nat) list \<Rightarrow> (event_data list \<times> nat) list \<Rightarrow> (2, 's) gcrinput
     \<Rightarrow> 's gcroutput list \<times> (obs_seq \<times> (('s \<times> region) list \<times> ('s \<times> region) list)
          \<times> (event_data list \<times> nat) list \<times> (event_data list \<times> nat) list)" where
  "guntil_step_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> (GrVal k j v) =
     (if k = 1
      then (map gco_val (alpha_out_fut (perm_tuple a\<beta> a\<alpha>) I obs v\<alpha> v\<beta> v j),
            (obs, (CA, CB), (v, j) # v\<alpha>, v\<beta>))
      else (map gco_val (beta_out_fut (perm_tuple a\<beta> a\<alpha>) I obs v\<alpha> v\<beta> v j),
            (obs, (CA, CB), v\<alpha>, (v, j) # v\<beta>)))"
| "guntil_step_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> (GrAdv k c) =
     (if k = 1
      then ([GoAdv (claim_minus (obs_lit_bound obs)
              (gclaim_until_o a\<alpha> a\<beta> I obs (claim_union CA c) CB)
              (gclaim_until_o a\<alpha> a\<beta> I obs CA CB))],
            (obs, (claim_union CA c, CB), v\<alpha>, v\<beta>))
      else ([GoAdv (claim_minus (obs_lit_bound obs)
              (gclaim_until_o a\<alpha> a\<beta> I obs CA (claim_union CB c))
              (gclaim_until_o a\<alpha> a\<beta> I obs CA CB))],
            (obs, (CA, claim_union CB c), v\<alpha>, v\<beta>)))"
| "guntil_step_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> (GrTS i t) =
     (let obs' = insert_into_obsseq i t obs
      in (map gco_val (ts_out_fut (perm_tuple a\<beta> a\<alpha>) I obs obs' v\<alpha> v\<beta>)
            @ [GoAdv (claim_minus (obs_lit_bound obs')
                (gclaim_until_o a\<alpha> a\<beta> I obs' CA CB)
                (gclaim_until_o a\<alpha> a\<beta> I obs CA CB))],
          (obs', (CA, CB), v\<alpha>, v\<beta>)))"

primcorec guntil_op_c ::
  "nat list \<Rightarrow> nat list \<Rightarrow> \<I> \<Rightarrow> obs_seq
     \<Rightarrow> ('s \<times> region) list \<Rightarrow> ('s \<times> region) list
     \<Rightarrow> (event_data list \<times> nat) list \<Rightarrow> (event_data list \<times> nat) list
     \<Rightarrow> ((2, 's) gcrinput, 's gcroutput) op" where
  "guntil_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> = Op (\<lambda>y.
     (fst (guntil_step_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> y),
      (case snd (guntil_step_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> y) of
        (obs', (CA', CB'), v\<alpha>', v\<beta>') \<Rightarrow> guntil_op_c a\<alpha> a\<beta> I obs' CA' CB' v\<alpha>' v\<beta>')))"

lemma guntil_delta_erase:
  assumes sub: "set a\<alpha> \<subseteq> set a\<beta>" and da: "distinct a\<alpha>" and db: "distinct a\<beta>"
  shows "claimd (claim_minus (obs_lit_bound obs)
           (gclaim_until_o a\<alpha> a\<beta> I obs CA' CB') (gclaim_until_o a\<alpha> a\<beta> I obs CA CB))
       = until_settled_o (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>) (claimd CA') (claimd CB')
         - until_settled_o (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>) (claimd CA) (claimd CB)"
  unfolding claim_minus_correct[OF gbclaim_claim_until_o]
    gclaim_until_o_settled[OF sub da db] ..

lemma guntil_delta_erase_ts:
  assumes sub: "set a\<alpha> \<subseteq> set a\<beta>" and da: "distinct a\<alpha>" and db: "distinct a\<beta>"
  shows "claimd (claim_minus (obs_lit_bound obs')
           (gclaim_until_o a\<alpha> a\<beta> I obs' CA CB) (gclaim_until_o a\<alpha> a\<beta> I obs CA CB))
       = until_settled_o (perm_tuple a\<beta> a\<alpha>) I obs' (length a\<beta>) (claimd CA) (claimd CB)
         - until_settled_o (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>) (claimd CA) (claimd CB)"
  unfolding claim_minus_correct[OF gbclaim_claim_until_o]
    gclaim_until_o_settled[OF sub da db] ..

lemma guntil_op_c_step:
  assumes CAd: "claimd CA = dn\<alpha>" and CBd: "claimd CB = dn\<beta>"
      and sub: "set a\<alpha> \<subseteq> set a\<beta>" and da: "distinct a\<alpha>" and db: "distinct a\<beta>"
  obtains obs' CA' CB' v\<alpha>' v\<beta>' where
    "map grout_of (fst (step (guntil_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m))
       = fst (step (until_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                   (grin_of m))"
    and "snd (step (guntil_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
           = guntil_op_c a\<alpha> a\<beta> I obs' CA' CB' v\<alpha>' v\<beta>'"
    and "snd (step (until_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                   (grin_of m))
           = until_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs'
               (claimd CA') (claimd CB') v\<alpha>' v\<beta>'"
proof (cases m)
  case (GrVal k j v)
  show ?thesis
  proof (cases "k = 1")
    case True
    show ?thesis
    proof (rule that[of obs CA CB "(v, j) # v\<alpha>" v\<beta>])
      show "map grout_of (fst (step (guntil_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m))
              = fst (step (until_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                          (grin_of m))"
        unfolding GrVal using True
        by (simp add: gmap_co_val_erase[OF alpha_out_fut_all_Val])
      show "snd (step (guntil_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
              = guntil_op_c a\<alpha> a\<beta> I obs CA CB ((v, j) # v\<alpha>) v\<beta>"
        unfolding GrVal using True by simp
      show "snd (step (until_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                      (grin_of m))
              = until_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                  (claimd CA) (claimd CB) ((v, j) # v\<alpha>) v\<beta>"
        unfolding GrVal using True by (simp add: CAd CBd)
    qed
  next
    case False
    show ?thesis
    proof (rule that[of obs CA CB v\<alpha> "(v, j) # v\<beta>"])
      show "map grout_of (fst (step (guntil_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m))
              = fst (step (until_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                          (grin_of m))"
        unfolding GrVal using False
        by (simp add: gmap_co_val_erase[OF beta_out_fut_all_Val])
      show "snd (step (guntil_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
              = guntil_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> ((v, j) # v\<beta>)"
        unfolding GrVal using False by simp
      show "snd (step (until_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                      (grin_of m))
              = until_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                  (claimd CA) (claimd CB) v\<alpha> ((v, j) # v\<beta>)"
        unfolding GrVal using False by (simp add: CAd CBd)
    qed
  qed
next
  case (GrAdv k c)
  show ?thesis
  proof (cases "k = 1")
    case True
    show ?thesis
    proof (rule that[of obs "claim_union CA c" CB v\<alpha> v\<beta>])
      have e: "claimd (claim_minus (obs_lit_bound obs)
                 (gclaim_until_o a\<alpha> a\<beta> I obs (claim_union CA c) CB)
                 (gclaim_until_o a\<alpha> a\<beta> I obs CA CB))
             = until_settled_o (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>)
                 (dn\<alpha> \<union> claimd c) dn\<beta>
               - until_settled_o (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>) dn\<alpha> dn\<beta>"
        unfolding guntil_delta_erase[OF sub da db]
        by (simp add: claim_union_correct CAd CBd)
      show "map grout_of (fst (step (guntil_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m))
              = fst (step (until_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                          (grin_of m))"
        unfolding GrAdv using True by (simp add: e)
      show "snd (step (guntil_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
              = guntil_op_c a\<alpha> a\<beta> I obs (claim_union CA c) CB v\<alpha> v\<beta>"
        unfolding GrAdv using True by simp
      show "snd (step (until_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                      (grin_of m))
              = until_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                  (claimd (claim_union CA c)) (claimd CB) v\<alpha> v\<beta>"
        unfolding GrAdv using True by (simp add: claim_union_correct CAd CBd)
    qed
  next
    case False
    show ?thesis
    proof (rule that[of obs CA "claim_union CB c" v\<alpha> v\<beta>])
      have e: "claimd (claim_minus (obs_lit_bound obs)
                 (gclaim_until_o a\<alpha> a\<beta> I obs CA (claim_union CB c))
                 (gclaim_until_o a\<alpha> a\<beta> I obs CA CB))
             = until_settled_o (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>)
                 dn\<alpha> (dn\<beta> \<union> claimd c)
               - until_settled_o (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>) dn\<alpha> dn\<beta>"
        unfolding guntil_delta_erase[OF sub da db]
        by (simp add: claim_union_correct CAd CBd)
      show "map grout_of (fst (step (guntil_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m))
              = fst (step (until_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                          (grin_of m))"
        unfolding GrAdv using False by (simp add: e)
      show "snd (step (guntil_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
              = guntil_op_c a\<alpha> a\<beta> I obs CA (claim_union CB c) v\<alpha> v\<beta>"
        unfolding GrAdv using False by simp
      show "snd (step (until_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                      (grin_of m))
              = until_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                  (claimd CA) (claimd (claim_union CB c)) v\<alpha> v\<beta>"
        unfolding GrAdv using False by (simp add: claim_union_correct CAd CBd)
    qed
  qed
next
  case (GrTS i t)
  show ?thesis
  proof (rule that[of "insert_into_obsseq i t obs" CA CB v\<alpha> v\<beta>])
    have e: "claimd (claim_minus (obs_lit_bound (insert_into_obsseq i t obs))
               (gclaim_until_o a\<alpha> a\<beta> I (insert_into_obsseq i t obs) CA CB)
               (gclaim_until_o a\<alpha> a\<beta> I obs CA CB))
           = until_settled_o (perm_tuple a\<beta> a\<alpha>) I (insert_into_obsseq i t obs)
               (length a\<beta>) dn\<alpha> dn\<beta>
             - until_settled_o (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>) dn\<alpha> dn\<beta>"
      unfolding guntil_delta_erase_ts[OF sub da db] by (simp add: CAd CBd)
    show "map grout_of (fst (step (guntil_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m))
            = fst (step (until_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                        (grin_of m))"
      unfolding GrTS
      by (simp add: Let_def e gmap_co_val_erase[OF ts_out_fut_all_Val])
    show "snd (step (guntil_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
            = guntil_op_c a\<alpha> a\<beta> I (insert_into_obsseq i t obs) CA CB v\<alpha> v\<beta>"
      unfolding GrTS by (simp add: Let_def)
    show "snd (step (until_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                    (grin_of m))
            = until_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) (insert_into_obsseq i t obs)
                (claimd CA) (claimd CB) v\<alpha> v\<beta>"
      unfolding GrTS by (simp add: Let_def CAd CBd)
  qed
qed

theorem guntil_op_c_steps:
  assumes CAd: "claimd CA = dn\<alpha>" and CBd: "claimd CB = dn\<beta>"
      and sub: "set a\<alpha> \<subseteq> set a\<beta>" and da: "distinct a\<alpha>" and db: "distinct a\<beta>"
  shows "map grout_of (fst (steps (guntil_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) ms))
           = fst (steps (until_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                        (map grin_of ms))
       \<and> (\<exists>obs' CA' CB' v\<alpha>' v\<beta>'.
            snd (steps (guntil_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) ms)
              = guntil_op_c a\<alpha> a\<beta> I obs' CA' CB' v\<alpha>' v\<beta>'
          \<and> snd (steps (until_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                       (map grin_of ms))
              = until_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs'
                  (claimd CA') (claimd CB') v\<alpha>' v\<beta>')"
  using CAd CBd
proof (induct ms arbitrary: obs CA CB dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
  case Nil
  have st: "snd (steps (guntil_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) [])
              = guntil_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>"
    and str: "snd (steps (until_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                    (map grin_of []))
              = until_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                  (claimd CA) (claimd CB) v\<alpha> v\<beta>"
    by (simp_all add: Nil.prems)
  show ?case using st str by (auto intro!: exI)
next
  case (Cons m ms)
  obtain obs1 CA1 CB1 va1 vb1 where
    o1: "map grout_of (fst (step (guntil_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m))
           = fst (step (until_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                       (grin_of m))"
    and s1: "snd (step (guntil_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
               = guntil_op_c a\<alpha> a\<beta> I obs1 CA1 CB1 va1 vb1"
    and r1: "snd (step (until_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                       (grin_of m))
               = until_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs1
                   (claimd CA1) (claimd CB1) va1 vb1"
    using guntil_op_c_step[where CA = CA and CB = CB and dn\<alpha> = dn\<alpha> and dn\<beta> = dn\<beta>
            and obs = obs and v\<alpha> = v\<alpha> and v\<beta> = v\<beta> and m = m,
            OF Cons.prems(1) Cons.prems(2) sub da db] by blast
  have IH: "map grout_of (fst (steps (guntil_op_c a\<alpha> a\<beta> I obs1 CA1 CB1 va1 vb1) ms))
              = fst (steps (until_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs1
                            (claimd CA1) (claimd CB1) va1 vb1) (map grin_of ms))
          \<and> (\<exists>obs' CA' CB' v\<alpha>' v\<beta>'.
               snd (steps (guntil_op_c a\<alpha> a\<beta> I obs1 CA1 CB1 va1 vb1) ms)
                 = guntil_op_c a\<alpha> a\<beta> I obs' CA' CB' v\<alpha>' v\<beta>'
             \<and> snd (steps (until_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs1
                           (claimd CA1) (claimd CB1) va1 vb1) (map grin_of ms))
                 = until_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs'
                     (claimd CA') (claimd CB') v\<alpha>' v\<beta>')"
    by (rule Cons.hyps[OF refl refl])
  show ?case
    unfolding steps_Cons[of "guntil_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>" m]
              list.map(2)
              steps_Cons[of "until_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>"
                            "grin_of m"]
    using o1 s1 r1 IH by auto
qed

lemma guntil_step_c_pure:
  "GoAdv c \<in> set (fst (guntil_step_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> m)) \<Longrightarrow> tpure (length a\<beta>) c"
  by (cases m)
     (auto simp: Let_def tpure_empty gtpure_until_minus
           dest!: gco_val_GoAdvD1 gco_val_GoAdvD2 split: if_splits)

lemma guntil_op_c_next:
  obtains obs' CA' CB' v\<alpha>' v\<beta>' where
    "snd (step (guntil_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
       = guntil_op_c a\<alpha> a\<beta> I obs' CA' CB' v\<alpha>' v\<beta>'"
proof -
  obtain obs' r2 va' vb' where e:
    "snd (guntil_step_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> m) = (obs', r2, va', vb')"
    using prod_cases4 by blast
  obtain CA' CB' where r2: "r2 = (CA', CB')" by (cases r2) auto
  show thesis by (rule that[of obs' CA' CB' va' vb']) (simp add: e r2)
qed

lemma guntil_op_c_pure_run:
  "GoAdv c \<in> set (fst (steps (guntil_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) ms))
     \<Longrightarrow> tpure (length a\<beta>) c"
proof (induct ms arbitrary: obs CA CB v\<alpha> v\<beta>)
  case Nil thus ?case by simp
next
  case (Cons m ms)
  obtain obs' CA' CB' va' vb' where nx:
    "snd (step (guntil_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
       = guntil_op_c a\<alpha> a\<beta> I obs' CA' CB' va' vb'"
    by (rule guntil_op_c_next)
  from Cons.prems consider
      (hd) "GoAdv c \<in> set (fst (step (guntil_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m))"
    | (tl) "GoAdv c \<in> set (fst (steps (snd (step (guntil_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)) ms))"
    unfolding steps_Cons by auto
  then show ?case
  proof cases
    case hd
    hence "GoAdv c \<in> set (fst (guntil_step_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> m))" by simp
    thus ?thesis by (rule guntil_step_c_pure)
  next
    case tl
    thus ?thesis unfolding nx by (rule Cons.hyps)
  qed
qed

theorem guntil_op_c_csim:
  assumes CAd: "claimd CA = dn\<alpha>" and CBd: "claimd CB = dn\<beta>"
      and sub: "set a\<alpha> \<subseteq> set a\<beta>" and da: "distinct a\<alpha>" and db: "distinct a\<beta>"
  shows "gcsim grin_of P (length a\<beta>)
           (guntil_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>)
           (until_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)"
  unfolding gcsim_def
  using guntil_op_c_steps[OF assms] guntil_op_c_pure_run by blast
subsection \<open>The thirteenth station, generically: the negated temporal operators\<close>

fun gclaim_neg_o ::
  "Temporal \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> \<I> \<Rightarrow> obs_seq
     \<Rightarrow> ('s \<times> region) list \<Rightarrow> ('s \<times> region) list \<Rightarrow> ('s \<times> region) list" where
  "gclaim_neg_o Temporal.Past = gclaim_since_o"
| "gclaim_neg_o Temporal.Future = gclaim_until_o"

lemma gclaim_neg_o_settled:
  assumes sub: "set a\<alpha> \<subseteq> set a\<beta>" and da: "distinct a\<alpha>" and db: "distinct a\<beta>"
  shows "claimd (gclaim_neg_o mode a\<alpha> a\<beta> I obs CA CB)
           = neg_settled_o mode (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>)
               (claimd CA) (claimd CB)"
  by (cases mode)
     (simp_all add: gclaim_since_o_settled[OF assms] gclaim_until_o_settled[OF assms])

lemma gbclaim_claim_neg_o:
  "bclaim (obs_lit_bound obs) (gclaim_neg_o mode a\<alpha> a\<beta> I obs CA CB)"
  by (cases mode) (simp_all add: gbclaim_claim_since_o gbclaim_claim_until_o)

lemma gneg_delta_erase:
  assumes sub: "set a\<alpha> \<subseteq> set a\<beta>" and da: "distinct a\<alpha>" and db: "distinct a\<beta>"
  shows "claimd (claim_minus (obs_lit_bound obs)
           (gclaim_neg_o mode a\<alpha> a\<beta> I obs CA' CB') (gclaim_neg_o mode a\<alpha> a\<beta> I obs CA CB))
       = neg_settled_o mode (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>)
           (claimd CA') (claimd CB')
         - neg_settled_o mode (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>)
           (claimd CA) (claimd CB)"
  unfolding claim_minus_correct[OF gbclaim_claim_neg_o]
    gclaim_neg_o_settled[OF sub da db] ..

lemma gneg_delta_erase_ts:
  assumes sub: "set a\<alpha> \<subseteq> set a\<beta>" and da: "distinct a\<alpha>" and db: "distinct a\<beta>"
  shows "claimd (claim_minus (obs_lit_bound obs')
           (gclaim_neg_o mode a\<alpha> a\<beta> I obs' CA CB) (gclaim_neg_o mode a\<alpha> a\<beta> I obs CA CB))
       = neg_settled_o mode (perm_tuple a\<beta> a\<alpha>) I obs' (length a\<beta>)
           (claimd CA) (claimd CB)
         - neg_settled_o mode (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>)
           (claimd CA) (claimd CB)"
  unfolding claim_minus_correct[OF gbclaim_claim_neg_o]
    gclaim_neg_o_settled[OF sub da db] ..

lemma gemit_delta_all_Val:
  "x \<in> set (emit_delta A B) \<Longrightarrow> \<exists>i v. x = routput.Val i v"
  by (auto simp: emit_delta_def)

subsection \<open>The executable verdict enumeration\<close>

text \<open>The value traffic of the negated stations reads the accumulated \<alpha>-claim only through
  membership, and the emitted anchors are bounded by the claim's own region bound: past of a
  \<beta>-witness at @{term j}, any strictly later anchor needs the \<alpha>-slice settled AT the anchor
  itself, which caps it at @{const cbound}, and towards the future the witness's own time-point
  caps it outright.  So the emission set is one bounded scan over the stored \<beta>-verdicts, and
  the equality against @{const neg_emitted_o} at the claim's denotation is UNCONDITIONAL, with
  no reachability hypothesis: the pathological unbounded settled set is not claim-representable
  in the first place.\<close>


definition gnemit ::
  "Temporal \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> \<I> \<Rightarrow> obs_seq \<Rightarrow> ('s \<times> region) list
     \<Rightarrow> (event_data list \<times> nat) list \<Rightarrow> (event_data list \<times> nat) list
     \<Rightarrow> (event_data list \<times> nat) list" where
  "gnemit mode a\<alpha> a\<beta> I obs CA v\<alpha>l v\<beta>l = concat (map (\<lambda>(v, j).
     map (\<lambda>i. (v, i)) (filter (\<lambda>i. neg_ok mode I obs j i \<and>
        (\<forall>k \<in> set (ninner_list mode j i).
            claim_mem (perm_tuple a\<beta> a\<alpha> v) k CA \<and>
            (perm_tuple a\<beta> a\<alpha> v, k) \<notin> set v\<alpha>l))
        (ncand mode j (cbound CA)))) v\<beta>l)"

lemma gnemit_set:
  "set (gnemit mode a\<alpha> a\<beta> I obs CA v\<alpha>l v\<beta>l)
     = neg_emitted_o mode (perm_tuple a\<beta> a\<alpha>) I obs (claimd CA) (set v\<alpha>l) (set v\<beta>l)"
proof (intro set_eqI)
  fix q :: "event_data list \<times> nat"
  obtain v i where qe: "q = (v, i)" by (cases q) auto
  have bnd: "\<And>t k. (t, k) \<in> claimd CA \<Longrightarrow> k < cbound CA"
    using bclaim_cbound unfolding bclaim_def claimd_def by fastforce
  have L: "(v, i) \<in> set (gnemit mode a\<alpha> a\<beta> I obs CA v\<alpha>l v\<beta>l)
             \<longleftrightarrow> (\<exists>j. (v, j) \<in> set v\<beta>l \<and> i \<in> set (ncand mode j (cbound CA)) \<and>
                    neg_ok mode I obs j i \<and>
                    (\<forall>k \<in> neg_inner mode j i.
                        (perm_tuple a\<beta> a\<alpha> v, k) \<in> claimd CA \<and>
                        (perm_tuple a\<beta> a\<alpha> v, k) \<notin> set v\<alpha>l))"
  proof
    assume "(v, i) \<in> set (gnemit mode a\<alpha> a\<beta> I obs CA v\<alpha>l v\<beta>l)"
    then obtain j where xin: "(v, j) \<in> set v\<beta>l"
      and ii: "i \<in> set (ncand mode j (cbound CA))"
      and ok: "neg_ok mode I obs j i"
      and win: "\<forall>k \<in> set (ninner_list mode j i).
          claim_mem (perm_tuple a\<beta> a\<alpha> v) k CA \<and> (perm_tuple a\<beta> a\<alpha> v, k) \<notin> set v\<alpha>l"
      unfolding gnemit_def by (auto split: prod.splits)
    show "\<exists>j. (v, j) \<in> set v\<beta>l \<and> i \<in> set (ncand mode j (cbound CA)) \<and>
             neg_ok mode I obs j i \<and>
             (\<forall>k \<in> neg_inner mode j i.
                 (perm_tuple a\<beta> a\<alpha> v, k) \<in> claimd CA \<and>
                 (perm_tuple a\<beta> a\<alpha> v, k) \<notin> set v\<alpha>l)"
      using xin ii ok win by (auto simp: claim_mem_correct set_ninner_list)
  next
    assume "\<exists>j. (v, j) \<in> set v\<beta>l \<and> i \<in> set (ncand mode j (cbound CA)) \<and>
             neg_ok mode I obs j i \<and>
             (\<forall>k \<in> neg_inner mode j i.
                 (perm_tuple a\<beta> a\<alpha> v, k) \<in> claimd CA \<and>
                 (perm_tuple a\<beta> a\<alpha> v, k) \<notin> set v\<alpha>l)"
    then obtain j where xin: "(v, j) \<in> set v\<beta>l"
      and ii: "i \<in> set (ncand mode j (cbound CA))"
      and ok: "neg_ok mode I obs j i"
      and win: "\<forall>k \<in> neg_inner mode j i.
          (perm_tuple a\<beta> a\<alpha> v, k) \<in> claimd CA \<and> (perm_tuple a\<beta> a\<alpha> v, k) \<notin> set v\<alpha>l"
      by blast
    have m: "(v, i) \<in> set (map (\<lambda>i. (v, i)) (filter (\<lambda>i. neg_ok mode I obs j i \<and>
        (\<forall>k \<in> set (ninner_list mode j i).
            claim_mem (perm_tuple a\<beta> a\<alpha> v) k CA \<and>
            (perm_tuple a\<beta> a\<alpha> v, k) \<notin> set v\<alpha>l))
        (ncand mode j (cbound CA))))"
      using ii ok win by (auto simp: claim_mem_correct set_ninner_list)
    have Fx: "(v, i) \<in> set ((\<lambda>(v, j). map (\<lambda>i. (v, i)) (filter (\<lambda>i. neg_ok mode I obs j i \<and>
        (\<forall>k \<in> set (ninner_list mode j i).
            claim_mem (perm_tuple a\<beta> a\<alpha> v) k CA \<and>
            (perm_tuple a\<beta> a\<alpha> v, k) \<notin> set v\<alpha>l))
        (ncand mode j (cbound CA)))) (v, j))"
      using m by simp
    show "(v, i) \<in> set (gnemit mode a\<alpha> a\<beta> I obs CA v\<alpha>l v\<beta>l)"
      unfolding gnemit_def set_concat set_map using xin Fx by blast
  qed
  have R: "(v, i) \<in> neg_emitted_o mode (perm_tuple a\<beta> a\<alpha>) I obs (claimd CA)
                      (set v\<alpha>l) (set v\<beta>l)
             \<longleftrightarrow> (\<exists>j. neg_ok mode I obs j i \<and> (v, j) \<in> set v\<beta>l \<and>
                    (\<forall>k \<in> neg_inner mode j i.
                        (perm_tuple a\<beta> a\<alpha> v, k) \<in> claimd CA \<and>
                        (perm_tuple a\<beta> a\<alpha> v, k) \<notin> set v\<alpha>l))"
    unfolding neg_emitted_o_def by auto
  have cand: "i \<in> set (ncand mode j (cbound CA))"
    if ok: "neg_ok mode I obs j i"
    and win: "\<forall>k \<in> neg_inner mode j i.
                (perm_tuple a\<beta> a\<alpha> v, k) \<in> claimd CA \<and>
                (perm_tuple a\<beta> a\<alpha> v, k) \<notin> set v\<alpha>l"
    for j
  proof (cases mode)
    case Past
    have ji: "j \<le> i" using ok unfolding Past by simp
    show ?thesis
    proof (cases "j = i")
      case True
      show ?thesis unfolding Past using True by (simp add: less_max_iff_disj)
    next
      case False
      hence ji': "j < i" using ji by simp
      have "i \<in> neg_inner Temporal.Past j i" using ji' by simp
      hence "(perm_tuple a\<beta> a\<alpha> v, i) \<in> claimd CA" using win unfolding Past by blast
      hence "i < cbound CA" by (rule bnd)
      thus ?thesis unfolding Past using ji by (simp add: less_max_iff_disj)
    qed
  next
    case Future
    have "i \<le> j" using ok unfolding Future by simp
    thus ?thesis unfolding Future by auto
  qed
  show "q \<in> set (gnemit mode a\<alpha> a\<beta> I obs CA v\<alpha>l v\<beta>l)
          \<longleftrightarrow> q \<in> neg_emitted_o mode (perm_tuple a\<beta> a\<alpha>) I obs (claimd CA)
                    (set v\<alpha>l) (set v\<beta>l)"
    unfolding qe L R using cand by blast
qed

fun gneg_step_c ::
  "Temporal \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> \<I> \<Rightarrow> obs_seq
     \<Rightarrow> ('s \<times> region) list \<Rightarrow> ('s \<times> region) list
     \<Rightarrow> (event_data list \<times> nat) list \<Rightarrow> (event_data list \<times> nat) list \<Rightarrow> (2, 's) gcrinput
     \<Rightarrow> 's gcroutput list \<times> (obs_seq \<times> (('s \<times> region) list \<times> ('s \<times> region) list)
          \<times> (event_data list \<times> nat) list \<times> (event_data list \<times> nat) list)" where
  "gneg_step_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> (GrVal k j v) =
     (if k = 1
      then (map gco_val (emit_delta
              (set (gnemit mode a\<alpha> a\<beta> I obs CA v\<alpha> v\<beta>))
              (set (gnemit mode a\<alpha> a\<beta> I obs CA ((v, j) # v\<alpha>) v\<beta>))),
            (obs, (CA, CB), (v, j) # v\<alpha>, v\<beta>))
      else (map gco_val (emit_delta
              (set (gnemit mode a\<alpha> a\<beta> I obs CA v\<alpha> v\<beta>))
              (set (gnemit mode a\<alpha> a\<beta> I obs CA v\<alpha> ((v, j) # v\<beta>)))),
            (obs, (CA, CB), v\<alpha>, (v, j) # v\<beta>)))"
| "gneg_step_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> (GrAdv k c) =
     (if k = 1
      then (map gco_val (emit_delta
              (set (gnemit mode a\<alpha> a\<beta> I obs CA v\<alpha> v\<beta>))
              (set (gnemit mode a\<alpha> a\<beta> I obs (claim_union CA c) v\<alpha> v\<beta>)))
            @ [GoAdv (claim_minus (obs_lit_bound obs)
                (gclaim_neg_o mode a\<alpha> a\<beta> I obs (claim_union CA c) CB)
                (gclaim_neg_o mode a\<alpha> a\<beta> I obs CA CB))],
            (obs, (claim_union CA c, CB), v\<alpha>, v\<beta>))
      else ([GoAdv (claim_minus (obs_lit_bound obs)
                (gclaim_neg_o mode a\<alpha> a\<beta> I obs CA (claim_union CB c))
                (gclaim_neg_o mode a\<alpha> a\<beta> I obs CA CB))],
            (obs, (CA, claim_union CB c), v\<alpha>, v\<beta>)))"
| "gneg_step_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> (GrTS i t) =
     (let obs' = insert_into_obsseq i t obs
      in (map gco_val (emit_delta
              (set (gnemit mode a\<alpha> a\<beta> I obs CA v\<alpha> v\<beta>))
              (set (gnemit mode a\<alpha> a\<beta> I obs' CA v\<alpha> v\<beta>)))
            @ [GoAdv (claim_minus (obs_lit_bound obs')
                (gclaim_neg_o mode a\<alpha> a\<beta> I obs' CA CB)
                (gclaim_neg_o mode a\<alpha> a\<beta> I obs CA CB))],
          (obs', (CA, CB), v\<alpha>, v\<beta>)))"

primcorec gneg_op_c ::
  "Temporal \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> \<I> \<Rightarrow> obs_seq
     \<Rightarrow> ('s \<times> region) list \<Rightarrow> ('s \<times> region) list
     \<Rightarrow> (event_data list \<times> nat) list \<Rightarrow> (event_data list \<times> nat) list
     \<Rightarrow> ((2, 's) gcrinput, 's gcroutput) op" where
  "gneg_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> = Op (\<lambda>y.
     (fst (gneg_step_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> y),
      (case snd (gneg_step_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> y) of
        (obs', (CA', CB'), v\<alpha>', v\<beta>') \<Rightarrow> gneg_op_c mode a\<alpha> a\<beta> I obs' CA' CB' v\<alpha>' v\<beta>')))"

lemma gneg_op_c_step:
  assumes CAd: "claimd CA = dn\<alpha>" and CBd: "claimd CB = dn\<beta>"
      and sub: "set a\<alpha> \<subseteq> set a\<beta>" and da: "distinct a\<alpha>" and db: "distinct a\<beta>"
  obtains obs' CA' CB' v\<alpha>' v\<beta>' where
    "map grout_of (fst (step (gneg_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m))
       = fst (step (neg_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                   (grin_of m))"
    and "snd (step (gneg_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
           = gneg_op_c mode a\<alpha> a\<beta> I obs' CA' CB' v\<alpha>' v\<beta>'"
    and "snd (step (neg_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                   (grin_of m))
           = neg_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs'
               (claimd CA') (claimd CB') v\<alpha>' v\<beta>'"
proof (cases m)
  case (GrVal k j v)
  show ?thesis
  proof (cases "k = 1")
    case True
    show ?thesis
    proof (rule that[of obs CA CB "(v, j) # v\<alpha>" v\<beta>])
      show "map grout_of (fst (step (gneg_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m))
              = fst (step (neg_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                            dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (grin_of m))"
        unfolding GrVal using True
        by (simp add: CAd gnemit_set gmap_co_val_erase[OF gemit_delta_all_Val])
      show "snd (step (gneg_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
              = gneg_op_c mode a\<alpha> a\<beta> I obs CA CB ((v, j) # v\<alpha>) v\<beta>"
        unfolding GrVal using True by simp
      show "snd (step (neg_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                        dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (grin_of m))
              = neg_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                  (claimd CA) (claimd CB) ((v, j) # v\<alpha>) v\<beta>"
        unfolding GrVal using True by (simp add: CAd CBd)
    qed
  next
    case False
    show ?thesis
    proof (rule that[of obs CA CB v\<alpha> "(v, j) # v\<beta>"])
      show "map grout_of (fst (step (gneg_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m))
              = fst (step (neg_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                            dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (grin_of m))"
        unfolding GrVal using False
        by (simp add: CAd gnemit_set gmap_co_val_erase[OF gemit_delta_all_Val])
      show "snd (step (gneg_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
              = gneg_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> ((v, j) # v\<beta>)"
        unfolding GrVal using False by simp
      show "snd (step (neg_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                        dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (grin_of m))
              = neg_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                  (claimd CA) (claimd CB) v\<alpha> ((v, j) # v\<beta>)"
        unfolding GrVal using False by (simp add: CAd CBd)
    qed
  qed
next
  case (GrAdv k c)
  show ?thesis
  proof (cases "k = 1")
    case True
    show ?thesis
    proof (rule that[of obs "claim_union CA c" CB v\<alpha> v\<beta>])
      have e: "claimd (claim_minus (obs_lit_bound obs)
                 (gclaim_neg_o mode a\<alpha> a\<beta> I obs (claim_union CA c) CB)
                 (gclaim_neg_o mode a\<alpha> a\<beta> I obs CA CB))
             = neg_settled_o mode (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>)
                 (dn\<alpha> \<union> claimd c) dn\<beta>
               - neg_settled_o mode (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>) dn\<alpha> dn\<beta>"
        unfolding gneg_delta_erase[OF sub da db]
        by (simp add: claim_union_correct CAd CBd)
      show "map grout_of (fst (step (gneg_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m))
              = fst (step (neg_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                            dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (grin_of m))"
        unfolding GrAdv using True
        by (simp add: e CAd claim_union_correct
              gnemit_set gmap_co_val_erase[OF gemit_delta_all_Val])
      show "snd (step (gneg_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
              = gneg_op_c mode a\<alpha> a\<beta> I obs (claim_union CA c) CB v\<alpha> v\<beta>"
        unfolding GrAdv using True by simp
      show "snd (step (neg_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                        dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (grin_of m))
              = neg_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                  (claimd (claim_union CA c)) (claimd CB) v\<alpha> v\<beta>"
        unfolding GrAdv using True by (simp add: claim_union_correct CAd CBd)
    qed
  next
    case False
    show ?thesis
    proof (rule that[of obs CA "claim_union CB c" v\<alpha> v\<beta>])
      have e: "claimd (claim_minus (obs_lit_bound obs)
                 (gclaim_neg_o mode a\<alpha> a\<beta> I obs CA (claim_union CB c))
                 (gclaim_neg_o mode a\<alpha> a\<beta> I obs CA CB))
             = neg_settled_o mode (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>)
                 dn\<alpha> (dn\<beta> \<union> claimd c)
               - neg_settled_o mode (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>) dn\<alpha> dn\<beta>"
        unfolding gneg_delta_erase[OF sub da db]
        by (simp add: claim_union_correct CAd CBd)
      show "map grout_of (fst (step (gneg_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m))
              = fst (step (neg_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                            dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (grin_of m))"
        unfolding GrAdv using False by (simp add: e)
      show "snd (step (gneg_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
              = gneg_op_c mode a\<alpha> a\<beta> I obs CA (claim_union CB c) v\<alpha> v\<beta>"
        unfolding GrAdv using False by simp
      show "snd (step (neg_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                        dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (grin_of m))
              = neg_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                  (claimd CA) (claimd (claim_union CB c)) v\<alpha> v\<beta>"
        unfolding GrAdv using False by (simp add: claim_union_correct CAd CBd)
    qed
  qed
next
  case (GrTS i t)
  show ?thesis
  proof (rule that[of "insert_into_obsseq i t obs" CA CB v\<alpha> v\<beta>])
    have e: "claimd (claim_minus (obs_lit_bound (insert_into_obsseq i t obs))
               (gclaim_neg_o mode a\<alpha> a\<beta> I (insert_into_obsseq i t obs) CA CB)
               (gclaim_neg_o mode a\<alpha> a\<beta> I obs CA CB))
           = neg_settled_o mode (perm_tuple a\<beta> a\<alpha>) I (insert_into_obsseq i t obs)
               (length a\<beta>) dn\<alpha> dn\<beta>
             - neg_settled_o mode (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>) dn\<alpha> dn\<beta>"
      unfolding gneg_delta_erase_ts[OF sub da db] by (simp add: CAd CBd)
    show "map grout_of (fst (step (gneg_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m))
            = fst (step (neg_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                          dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (grin_of m))"
      unfolding GrTS
      by (simp add: Let_def e CAd gnemit_set gmap_co_val_erase[OF gemit_delta_all_Val])
    show "snd (step (gneg_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
            = gneg_op_c mode a\<alpha> a\<beta> I (insert_into_obsseq i t obs) CA CB v\<alpha> v\<beta>"
      unfolding GrTS by (simp add: Let_def)
    show "snd (step (neg_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                    (grin_of m))
            = neg_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) (insert_into_obsseq i t obs)
                (claimd CA) (claimd CB) v\<alpha> v\<beta>"
      unfolding GrTS by (simp add: Let_def CAd CBd)
  qed
qed

theorem gneg_op_c_steps:
  assumes CAd: "claimd CA = dn\<alpha>" and CBd: "claimd CB = dn\<beta>"
      and sub: "set a\<alpha> \<subseteq> set a\<beta>" and da: "distinct a\<alpha>" and db: "distinct a\<beta>"
  shows "map grout_of (fst (steps (gneg_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) ms))
           = fst (steps (neg_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                        (map grin_of ms))
       \<and> (\<exists>obs' CA' CB' v\<alpha>' v\<beta>'.
            snd (steps (gneg_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) ms)
              = gneg_op_c mode a\<alpha> a\<beta> I obs' CA' CB' v\<alpha>' v\<beta>'
          \<and> snd (steps (neg_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                       (map grin_of ms))
              = neg_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs'
                  (claimd CA') (claimd CB') v\<alpha>' v\<beta>')"
  using CAd CBd
proof (induct ms arbitrary: obs CA CB dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
  case Nil
  have st: "snd (steps (gneg_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) [])
              = gneg_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>"
    and str: "snd (steps (neg_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                    (map grin_of []))
              = neg_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                  (claimd CA) (claimd CB) v\<alpha> v\<beta>"
    by (simp_all add: Nil.prems)
  show ?case using st str by (auto intro!: exI)
next
  case (Cons m ms)
  obtain obs1 CA1 CB1 va1 vb1 where
    o1: "map grout_of (fst (step (gneg_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m))
           = fst (step (neg_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                       (grin_of m))"
    and s1: "snd (step (gneg_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
               = gneg_op_c mode a\<alpha> a\<beta> I obs1 CA1 CB1 va1 vb1"
    and r1: "snd (step (neg_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                       (grin_of m))
               = neg_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs1
                   (claimd CA1) (claimd CB1) va1 vb1"
    using gneg_op_c_step[where CA = CA and CB = CB and dn\<alpha> = dn\<alpha> and dn\<beta> = dn\<beta>
            and obs = obs and v\<alpha> = v\<alpha> and v\<beta> = v\<beta> and m = m and mode = mode,
            OF Cons.prems(1) Cons.prems(2) sub da db] by blast
  have IH: "map grout_of (fst (steps (gneg_op_c mode a\<alpha> a\<beta> I obs1 CA1 CB1 va1 vb1) ms))
              = fst (steps (neg_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs1
                            (claimd CA1) (claimd CB1) va1 vb1) (map grin_of ms))
          \<and> (\<exists>obs' CA' CB' v\<alpha>' v\<beta>'.
               snd (steps (gneg_op_c mode a\<alpha> a\<beta> I obs1 CA1 CB1 va1 vb1) ms)
                 = gneg_op_c mode a\<alpha> a\<beta> I obs' CA' CB' v\<alpha>' v\<beta>'
             \<and> snd (steps (neg_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs1
                           (claimd CA1) (claimd CB1) va1 vb1) (map grin_of ms))
                 = neg_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs'
                     (claimd CA') (claimd CB') v\<alpha>' v\<beta>')"
    by (rule Cons.hyps[OF refl refl])
  show ?case
    unfolding steps_Cons[of "gneg_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>" m]
              list.map(2)
              steps_Cons[of "neg_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                              dn\<alpha> dn\<beta> v\<alpha> v\<beta>" "grin_of m"]
    using o1 s1 r1 IH by auto
qed

lemma gtpure_claim_neg_o: "tpure (length a\<beta>) (gclaim_neg_o mode a\<alpha> a\<beta> I obs CA CB)"
  by (cases mode) (simp_all add: gtpure_claim_since_o gtpure_claim_until_o)


lemma gtpure_neg_minus:
  "tpure (length a\<beta>) (claim_minus (obs_lit_bound obs) (gclaim_neg_o mode a\<alpha> a\<beta> I obs CA CB) X)"
  by (rule tpure_minus[OF gtpure_claim_neg_o gbclaim_claim_neg_o])


lemma gneg_step_c_pure:
  "GoAdv c \<in> set (fst (gneg_step_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> m)) \<Longrightarrow> tpure (length a\<beta>) c"
  by (cases m)
     (auto simp: Let_def tpure_empty gtpure_neg_minus
           dest!: gco_val_GoAdvD1 gco_val_GoAdvD2 split: if_splits)

lemma gneg_op_c_next:
  obtains obs' CA' CB' v\<alpha>' v\<beta>' where
    "snd (step (gneg_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
       = gneg_op_c mode a\<alpha> a\<beta> I obs' CA' CB' v\<alpha>' v\<beta>'"
proof -
  obtain obs' r2 va' vb' where e:
    "snd (gneg_step_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> m) = (obs', r2, va', vb')"
    using prod_cases4 by blast
  obtain CA' CB' where r2: "r2 = (CA', CB')" by (cases r2) auto
  show thesis by (rule that[of obs' CA' CB' va' vb']) (simp add: e r2)
qed

lemma gneg_op_c_pure_run:
  "GoAdv c \<in> set (fst (steps (gneg_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) ms))
     \<Longrightarrow> tpure (length a\<beta>) c"
proof (induct ms arbitrary: obs CA CB v\<alpha> v\<beta>)
  case Nil thus ?case by simp
next
  case (Cons m ms)
  obtain obs' CA' CB' va' vb' where nx:
    "snd (step (gneg_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
       = gneg_op_c mode a\<alpha> a\<beta> I obs' CA' CB' va' vb'"
    by (rule gneg_op_c_next)
  from Cons.prems consider
      (hd) "GoAdv c \<in> set (fst (step (gneg_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m))"
    | (tl) "GoAdv c \<in> set (fst (steps (snd (step (gneg_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)) ms))"
    unfolding steps_Cons by auto
  then show ?case
  proof cases
    case hd
    hence "GoAdv c \<in> set (fst (gneg_step_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> m))" by simp
    thus ?thesis by (rule gneg_step_c_pure)
  next
    case tl
    thus ?thesis unfolding nx by (rule Cons.hyps)
  qed
qed

theorem gneg_op_c_csim:
  assumes CAd: "claimd CA = dn\<alpha>" and CBd: "claimd CB = dn\<beta>"
      and sub: "set a\<alpha> \<subseteq> set a\<beta>" and da: "distinct a\<alpha>" and db: "distinct a\<beta>"
  shows "gcsim grin_of P (length a\<beta>)
           (gneg_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>)
           (neg_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)"
  unfolding gcsim_def
  using gneg_op_c_steps[OF assms] gneg_op_c_pure_run by blast
subsection \<open>The fourteenth station, generically: the negated-temporal atoms\<close>

text \<open>This is the one station whose claim does not transcribe.  The concrete kill claim names
  ONE selector for "any tuple other than these finitely many", and the interface has no such
  element: a complement is a LIST there, and so is an intersection.  The stripe therefore becomes
  a list of stripes with a shared region, which changes the shape of the claim but not its
  denotation, and the interface's fold over complements is exactly what computes it.\<close>

definition snot_points :: "event_data list list \<Rightarrow> 's list" where
  "snot_points ws = fold (\<lambda>a acc. sels_inter (scompl a) acc) (map spoint ws) sfulls"

lemma sden_snot_points: "sden (snot_points ws) = - set ws"
proof -
  have pts: "(\<Union>s \<in> set (map spoint ws). sdenot s) = set ws"
    by (auto simp: spoint_correct)
  have "(\<Union>s \<in> set (fold (\<lambda>a acc. sels_inter (scompl a) acc) (map spoint ws) sfulls).
           sdenot s) = UNIV - set ws"
    using sels_cover_fold[of "map spoint ws" sfulls]
    unfolding pts by (simp add: sfulls_correct)
  thus ?thesis unfolding snot_points_def sden_def by auto
qed

lemma claimd_map_stripe:
  "claimd (map (\<lambda>s. (s, R)) ss) = {(u, i). u \<in> sden ss \<and> i \<in> rdenot R}"
  by (auto simp: claimd_def sden_def)

definition gnkill_claim ::
  "Temporal \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> \<I> \<Rightarrow> obs_seq
     \<Rightarrow> (event_data list \<times> nat) list \<Rightarrow> ('s \<times> region) list" where
  "gnkill_claim mode a\<alpha> a\<beta> I obs val = claim_relo a\<alpha> a\<beta>
     (map (\<lambda>s. (s, region_of_pred (obs_lit_bound obs)
                    (\<lambda>i. obs_known obs i \<and> nkill_pred mode I obs [] i)))
          (snot_points (remdups (map fst val)))
      @ map (\<lambda>w. (spoint w,
           region_of_pred (obs_lit_bound obs) (\<lambda>i. obs_known obs i \<and>
             nkill_pred mode I obs (map snd (filter (\<lambda>p. fst p = w) val)) i)))
          (remdups (map fst val)))"

lemma gkillcore_claimd:
  "(u, i) \<in> claimd
     (map (\<lambda>s. (s, region_of_pred B (\<lambda>i. Q i \<and> P [] i)))
          (snot_points (remdups (map fst val)))
      @ map (\<lambda>w. (spoint w,
           region_of_pred B (\<lambda>i. Q i \<and> P (map snd (filter (\<lambda>p. fst p = w) val)) i)))
          (remdups (map fst val)))
   \<longleftrightarrow> (i < B \<and> Q i \<and> P (map snd (filter (\<lambda>p. fst p = u) val)) i)"
proof -
  have hd: "(u, i) \<in> claimd (map (\<lambda>s. (s, region_of_pred B (\<lambda>i. Q i \<and> P [] i)))
                                 (snot_points (remdups (map fst val))))
              \<longleftrightarrow> u \<notin> set (map fst val) \<and> i < B \<and> Q i \<and> P [] i"
    unfolding claimd_map_stripe sden_snot_points by (auto simp: region_of_pred_correct)
  have tl: "(u, i) \<in> claimd (map (\<lambda>w. (spoint w,
                 region_of_pred B (\<lambda>i. Q i \<and>
                   P (map snd (filter (\<lambda>p. fst p = w) val)) i)))
                 (remdups (map fst val)))
              \<longleftrightarrow> u \<in> set (map fst val) \<and> i < B \<and> Q i \<and>
                    P (map snd (filter (\<lambda>p. fst p = u) val)) i"
    by (auto simp: claimd_def spoint_correct region_of_pred_correct)
  show ?thesis
  proof (cases "u \<in> set (map fst val)")
    case True
    thus ?thesis unfolding claimd_append using hd tl by auto
  next
    case False
    hence e: "filter (\<lambda>p. fst p = u) val = []" by (induct val) auto
    show ?thesis unfolding claimd_append using hd tl False by (simp add: e)
  qed
qed

lemma gbclaim_nkill_claim:
  "bclaim (obs_lit_bound obs) (gnkill_claim mode a\<alpha> a\<beta> I obs val)"
  unfolding gnkill_claim_def
  by (intro bclaim_relo) (auto simp: bclaim_def region_of_pred_correct)

lemma gnkill_claim_settled:
  assumes sub: "set a\<alpha> \<subseteq> set a\<beta>" and da: "distinct a\<alpha>" and db: "distinct a\<beta>"
  shows "claimd (gnkill_claim mode a\<alpha> a\<beta> I obs val)
       = nkill_o mode (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>) (set val)"
proof (intro set_eqI)
  fix q :: "event_data list \<times> nat"
  obtain t i where qe: "q = (t, i)" by (cases q) auto
  have L: "(t, i) \<in> claimd (gnkill_claim mode a\<alpha> a\<beta> I obs val)
             \<longleftrightarrow> (length t = length a\<beta> \<and> (i < obs_lit_bound obs \<and> obs_known obs i \<and>
                  nkill_pred mode I obs
                    (map snd (filter (\<lambda>p. fst p = perm_tuple a\<beta> a\<alpha> t) val)) i))"
    unfolding gnkill_claim_def claim_relo_claimd[OF sub da db]
    by (simp add: gkillcore_claimd)
  show "q \<in> claimd (gnkill_claim mode a\<alpha> a\<beta> I obs val)
          \<longleftrightarrow> q \<in> nkill_o mode (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>) (set val)"
  proof (cases mode)
    case Past
    have R: "(t, i) \<in> nkill_o mode (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>) (set val)
               \<longleftrightarrow> (length t = length a\<beta> \<and> obs_known obs i \<and>
                    (\<forall>j. j \<le> i \<longrightarrow> \<not> ofail I obs i j \<longrightarrow>
                       (\<exists>k \<in> {j<..i}. (perm_tuple a\<beta> a\<alpha> t, k) \<in> set val)))"
      unfolding Past nkill_past_o_mode nkill_past_o_def by auto
    have Pb: "nkill_pred mode I obs
                (map snd (filter (\<lambda>p. fst p = perm_tuple a\<beta> a\<alpha> t) val)) i
               \<longleftrightarrow> (\<forall>j. j \<le> i \<longrightarrow> \<not> ofail I obs i j \<longrightarrow>
                     (\<exists>k \<in> {j<..i}. (perm_tuple a\<beta> a\<alpha> t, k) \<in> set val))"
      unfolding Past by (simp add: in_K_list in_K_img)
    show ?thesis unfolding qe L R Pb by (auto dest: obs_known_lt_bound)
  next
    case Future
    have R: "(t, i) \<in> nkill_o mode (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>) (set val)
               \<longleftrightarrow> (length t = length a\<beta> \<and> obs_known obs i \<and>
                    (\<forall>j. i \<le> j \<longrightarrow> \<not> oufail I obs i j \<longrightarrow>
                       (\<exists>k \<in> {i..<j}. (perm_tuple a\<beta> a\<alpha> t, k) \<in> set val)))"
      unfolding Future nkill_fut_o_mode nkill_fut_o_def by auto
    have Pb: "nkill_pred mode I obs
                (map snd (filter (\<lambda>p. fst p = perm_tuple a\<beta> a\<alpha> t) val)) i
               \<longleftrightarrow> (\<forall>j. i \<le> j \<longrightarrow> \<not> oufail I obs i j \<longrightarrow>
                     (\<exists>k \<in> {i..<j}. (perm_tuple a\<beta> a\<alpha> t, k) \<in> set val))"
      unfolding Future by (simp add: in_K_list in_K_img)
    show ?thesis unfolding qe L R Pb by (auto dest: obs_known_lt_bound)
  qed
qed


definition gnsn_claim ::
  "Temporal \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> \<I> \<Rightarrow> obs_seq
     \<Rightarrow> ('s \<times> region) list \<Rightarrow> ('s \<times> region) list \<Rightarrow> (event_data list \<times> nat) list
     \<Rightarrow> ('s \<times> region) list" where
  "gnsn_claim mode a\<alpha> a\<beta> I obs CA CB val =
     claim_union (gclaim_neg_o mode a\<alpha> a\<beta> I obs CA CB) (gnkill_claim mode a\<alpha> a\<beta> I obs val)"

lemma gnsn_claim_settled:
  assumes sub: "set a\<alpha> \<subseteq> set a\<beta>" and da: "distinct a\<alpha>" and db: "distinct a\<beta>"
  shows "claimd (gnsn_claim mode a\<alpha> a\<beta> I obs CA CB val)
       = nsn_o mode (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>)
           (claimd CA) (claimd CB) (set val)"
  unfolding gnsn_claim_def nsn_o_def claim_union_correct
    gclaim_neg_o_settled[OF assms] gnkill_claim_settled[OF assms] ..

lemma gbclaim_nsn_claim: "bclaim (obs_lit_bound obs) (gnsn_claim mode a\<alpha> a\<beta> I obs CA CB val)"
  unfolding gnsn_claim_def
  by (rule bclaim_union[OF gbclaim_claim_neg_o gbclaim_nkill_claim])

lemma gnsn_delta_erase:
  assumes sub: "set a\<alpha> \<subseteq> set a\<beta>" and da: "distinct a\<alpha>" and db: "distinct a\<beta>"
  shows "claimd (claim_minus (obs_lit_bound obs2)
           (gnsn_claim mode a\<alpha> a\<beta> I obs2 CA2 CB2 val2)
           (gnsn_claim mode a\<alpha> a\<beta> I obs1 CA1 CB1 val1))
       = nsn_o mode (perm_tuple a\<beta> a\<alpha>) I obs2 (length a\<beta>)
           (claimd CA2) (claimd CB2) (set val2)
         - nsn_o mode (perm_tuple a\<beta> a\<alpha>) I obs1 (length a\<beta>)
           (claimd CA1) (claimd CB1) (set val1)"
  unfolding claim_minus_correct[OF gbclaim_nsn_claim] gnsn_claim_settled[OF assms] ..

fun gneg_atom_step_c ::
  "Temporal \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> \<I> \<Rightarrow> obs_seq
     \<Rightarrow> ('s \<times> region) list \<Rightarrow> ('s \<times> region) list
     \<Rightarrow> (event_data list \<times> nat) list \<Rightarrow> (event_data list \<times> nat) list \<Rightarrow> (2, 's) gcrinput
     \<Rightarrow> 's gcroutput list \<times> (obs_seq \<times> (('s \<times> region) list \<times> ('s \<times> region) list)
          \<times> (event_data list \<times> nat) list \<times> (event_data list \<times> nat) list)" where
  "gneg_atom_step_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> (GrVal k j v) =
     (if k = 1
      then (map gco_val (emit_delta
              (set (gnemit mode a\<alpha> a\<beta> I obs CA v\<alpha> v\<beta>))
              (set (gnemit mode a\<alpha> a\<beta> I obs CA ((v, j) # v\<alpha>) v\<beta>)))
            @ [GoAdv (claim_minus (obs_lit_bound obs)
                (gnsn_claim mode a\<alpha> a\<beta> I obs CA CB ((v, j) # v\<alpha>))
                (gnsn_claim mode a\<alpha> a\<beta> I obs CA CB v\<alpha>))],
            (obs, (CA, CB), (v, j) # v\<alpha>, v\<beta>))
      else (map gco_val (emit_delta
              (set (gnemit mode a\<alpha> a\<beta> I obs CA v\<alpha> v\<beta>))
              (set (gnemit mode a\<alpha> a\<beta> I obs CA v\<alpha> ((v, j) # v\<beta>)))),
            (obs, (CA, CB), v\<alpha>, (v, j) # v\<beta>)))"
| "gneg_atom_step_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> (GrAdv k c) =
     (if k = 1
      then (map gco_val (emit_delta
              (set (gnemit mode a\<alpha> a\<beta> I obs CA v\<alpha> v\<beta>))
              (set (gnemit mode a\<alpha> a\<beta> I obs (claim_union CA c) v\<alpha> v\<beta>)))
            @ [GoAdv (claim_minus (obs_lit_bound obs)
                (gnsn_claim mode a\<alpha> a\<beta> I obs (claim_union CA c) CB v\<alpha>)
                (gnsn_claim mode a\<alpha> a\<beta> I obs CA CB v\<alpha>))],
            (obs, (claim_union CA c, CB), v\<alpha>, v\<beta>))
      else ([GoAdv (claim_minus (obs_lit_bound obs)
                (gnsn_claim mode a\<alpha> a\<beta> I obs CA (claim_union CB c) v\<alpha>)
                (gnsn_claim mode a\<alpha> a\<beta> I obs CA CB v\<alpha>))],
            (obs, (CA, claim_union CB c), v\<alpha>, v\<beta>)))"
| "gneg_atom_step_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> (GrTS i t) =
     (let obs' = insert_into_obsseq i t obs
      in (map gco_val (emit_delta
              (set (gnemit mode a\<alpha> a\<beta> I obs CA v\<alpha> v\<beta>))
              (set (gnemit mode a\<alpha> a\<beta> I obs' CA v\<alpha> v\<beta>)))
            @ [GoAdv (claim_minus (obs_lit_bound obs')
                (gnsn_claim mode a\<alpha> a\<beta> I obs' CA CB v\<alpha>)
                (gnsn_claim mode a\<alpha> a\<beta> I obs CA CB v\<alpha>))],
          (obs', (CA, CB), v\<alpha>, v\<beta>)))"

primcorec gneg_atom_op_c ::
  "Temporal \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> \<I> \<Rightarrow> obs_seq
     \<Rightarrow> ('s \<times> region) list \<Rightarrow> ('s \<times> region) list
     \<Rightarrow> (event_data list \<times> nat) list \<Rightarrow> (event_data list \<times> nat) list
     \<Rightarrow> ((2, 's) gcrinput, 's gcroutput) op" where
  "gneg_atom_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> = Op (\<lambda>y.
     (fst (gneg_atom_step_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> y),
      (case snd (gneg_atom_step_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> y) of
        (obs', (CA', CB'), v\<alpha>', v\<beta>') \<Rightarrow> gneg_atom_op_c mode a\<alpha> a\<beta> I obs' CA' CB' v\<alpha>' v\<beta>')))"

lemma gneg_atom_op_c_step:
  assumes CAd: "claimd CA = dn\<alpha>" and CBd: "claimd CB = dn\<beta>"
      and sub: "set a\<alpha> \<subseteq> set a\<beta>" and da: "distinct a\<alpha>" and db: "distinct a\<beta>"
  obtains obs' CA' CB' v\<alpha>' v\<beta>' where
    "map grout_of (fst (step (gneg_atom_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m))
       = fst (step (neg_atom_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                   (grin_of m))"
    and "snd (step (gneg_atom_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
           = gneg_atom_op_c mode a\<alpha> a\<beta> I obs' CA' CB' v\<alpha>' v\<beta>'"
    and "snd (step (neg_atom_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                   (grin_of m))
           = neg_atom_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs'
               (claimd CA') (claimd CB') v\<alpha>' v\<beta>'"
proof (cases m)
  case (GrVal k j v)
  show ?thesis
  proof (cases "k = 1")
    case True
    show ?thesis
    proof (rule that[of obs CA CB "(v, j) # v\<alpha>" v\<beta>])
      have e: "claimd (claim_minus (obs_lit_bound obs)
                 (gnsn_claim mode a\<alpha> a\<beta> I obs CA CB ((v, j) # v\<alpha>))
                 (gnsn_claim mode a\<alpha> a\<beta> I obs CA CB v\<alpha>))
             = nsn_o mode (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>) dn\<alpha> dn\<beta> (set ((v, j) # v\<alpha>))
               - nsn_o mode (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>) dn\<alpha> dn\<beta> (set v\<alpha>)"
        unfolding gnsn_delta_erase[OF sub da db] by (simp add: CAd CBd)
      show "map grout_of (fst (step (gneg_atom_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m))
              = fst (step (neg_atom_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                            dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (grin_of m))"
        unfolding GrVal using True
        by (simp add: e CAd gnemit_set gmap_co_val_erase[OF gemit_delta_all_Val])
      show "snd (step (gneg_atom_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
              = gneg_atom_op_c mode a\<alpha> a\<beta> I obs CA CB ((v, j) # v\<alpha>) v\<beta>"
        unfolding GrVal using True by simp
      show "snd (step (neg_atom_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                        dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (grin_of m))
              = neg_atom_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                  (claimd CA) (claimd CB) ((v, j) # v\<alpha>) v\<beta>"
        unfolding GrVal using True by (simp add: CAd CBd)
    qed
  next
    case False
    show ?thesis
    proof (rule that[of obs CA CB v\<alpha> "(v, j) # v\<beta>"])
      show "map grout_of (fst (step (gneg_atom_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m))
              = fst (step (neg_atom_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                            dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (grin_of m))"
        unfolding GrVal using False
        by (simp add: CAd gnemit_set gmap_co_val_erase[OF gemit_delta_all_Val])
      show "snd (step (gneg_atom_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
              = gneg_atom_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> ((v, j) # v\<beta>)"
        unfolding GrVal using False by simp
      show "snd (step (neg_atom_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                        dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (grin_of m))
              = neg_atom_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                  (claimd CA) (claimd CB) v\<alpha> ((v, j) # v\<beta>)"
        unfolding GrVal using False by (simp add: CAd CBd)
    qed
  qed
next
  case (GrAdv k c)
  show ?thesis
  proof (cases "k = 1")
    case True
    show ?thesis
    proof (rule that[of obs "claim_union CA c" CB v\<alpha> v\<beta>])
      have e: "claimd (claim_minus (obs_lit_bound obs)
                 (gnsn_claim mode a\<alpha> a\<beta> I obs (claim_union CA c) CB v\<alpha>)
                 (gnsn_claim mode a\<alpha> a\<beta> I obs CA CB v\<alpha>))
             = nsn_o mode (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>)
                 (dn\<alpha> \<union> claimd c) dn\<beta> (set v\<alpha>)
               - nsn_o mode (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>) dn\<alpha> dn\<beta> (set v\<alpha>)"
        unfolding gnsn_delta_erase[OF sub da db]
        by (simp add: claim_union_correct CAd CBd)
      show "map grout_of (fst (step (gneg_atom_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m))
              = fst (step (neg_atom_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                            dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (grin_of m))"
        unfolding GrAdv using True
        by (simp add: e CAd claim_union_correct
              gnemit_set gmap_co_val_erase[OF gemit_delta_all_Val])
      show "snd (step (gneg_atom_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
              = gneg_atom_op_c mode a\<alpha> a\<beta> I obs (claim_union CA c) CB v\<alpha> v\<beta>"
        unfolding GrAdv using True by simp
      show "snd (step (neg_atom_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                        dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (grin_of m))
              = neg_atom_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                  (claimd (claim_union CA c)) (claimd CB) v\<alpha> v\<beta>"
        unfolding GrAdv using True by (simp add: claim_union_correct CAd CBd)
    qed
  next
    case False
    show ?thesis
    proof (rule that[of obs CA "claim_union CB c" v\<alpha> v\<beta>])
      have e: "claimd (claim_minus (obs_lit_bound obs)
                 (gnsn_claim mode a\<alpha> a\<beta> I obs CA (claim_union CB c) v\<alpha>)
                 (gnsn_claim mode a\<alpha> a\<beta> I obs CA CB v\<alpha>))
             = nsn_o mode (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>)
                 dn\<alpha> (dn\<beta> \<union> claimd c) (set v\<alpha>)
               - nsn_o mode (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>) dn\<alpha> dn\<beta> (set v\<alpha>)"
        unfolding gnsn_delta_erase[OF sub da db]
        by (simp add: claim_union_correct CAd CBd)
      show "map grout_of (fst (step (gneg_atom_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m))
              = fst (step (neg_atom_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                            dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (grin_of m))"
        unfolding GrAdv using False by (simp add: e)
      show "snd (step (gneg_atom_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
              = gneg_atom_op_c mode a\<alpha> a\<beta> I obs CA (claim_union CB c) v\<alpha> v\<beta>"
        unfolding GrAdv using False by simp
      show "snd (step (neg_atom_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                        dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (grin_of m))
              = neg_atom_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                  (claimd CA) (claimd (claim_union CB c)) v\<alpha> v\<beta>"
        unfolding GrAdv using False by (simp add: claim_union_correct CAd CBd)
    qed
  qed
next
  case (GrTS i t)
  show ?thesis
  proof (rule that[of "insert_into_obsseq i t obs" CA CB v\<alpha> v\<beta>])
    have e: "claimd (claim_minus (obs_lit_bound (insert_into_obsseq i t obs))
               (gnsn_claim mode a\<alpha> a\<beta> I (insert_into_obsseq i t obs) CA CB v\<alpha>)
               (gnsn_claim mode a\<alpha> a\<beta> I obs CA CB v\<alpha>))
           = nsn_o mode (perm_tuple a\<beta> a\<alpha>) I (insert_into_obsseq i t obs) (length a\<beta>)
               dn\<alpha> dn\<beta> (set v\<alpha>)
             - nsn_o mode (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>) dn\<alpha> dn\<beta> (set v\<alpha>)"
      unfolding gnsn_delta_erase[OF sub da db] by (simp add: CAd CBd)
    show "map grout_of (fst (step (gneg_atom_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m))
            = fst (step (neg_atom_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                          dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (grin_of m))"
      unfolding GrTS
      by (simp add: Let_def e CAd gnemit_set gmap_co_val_erase[OF gemit_delta_all_Val])
    show "snd (step (gneg_atom_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
            = gneg_atom_op_c mode a\<alpha> a\<beta> I (insert_into_obsseq i t obs) CA CB v\<alpha> v\<beta>"
      unfolding GrTS by (simp add: Let_def)
    show "snd (step (neg_atom_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                    (grin_of m))
            = neg_atom_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) (insert_into_obsseq i t obs)
                (claimd CA) (claimd CB) v\<alpha> v\<beta>"
      unfolding GrTS by (simp add: Let_def CAd CBd)
  qed
qed

theorem gneg_atom_op_c_steps:
  assumes CAd: "claimd CA = dn\<alpha>" and CBd: "claimd CB = dn\<beta>"
      and sub: "set a\<alpha> \<subseteq> set a\<beta>" and da: "distinct a\<alpha>" and db: "distinct a\<beta>"
  shows "map grout_of (fst (steps (gneg_atom_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) ms))
           = fst (steps (neg_atom_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                          dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (map grin_of ms))
       \<and> (\<exists>obs' CA' CB' v\<alpha>' v\<beta>'.
            snd (steps (gneg_atom_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) ms)
              = gneg_atom_op_c mode a\<alpha> a\<beta> I obs' CA' CB' v\<alpha>' v\<beta>'
          \<and> snd (steps (neg_atom_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                         dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (map grin_of ms))
              = neg_atom_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs'
                  (claimd CA') (claimd CB') v\<alpha>' v\<beta>')"
  using CAd CBd
proof (induct ms arbitrary: obs CA CB dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
  case Nil
  have st: "snd (steps (gneg_atom_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) [])
              = gneg_atom_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>"
    and str: "snd (steps (neg_atom_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                    dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (map grin_of []))
              = neg_atom_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                  (claimd CA) (claimd CB) v\<alpha> v\<beta>"
    by (simp_all add: Nil.prems)
  show ?case using st str by (auto intro!: exI)
next
  case (Cons m ms)
  obtain obs1 CA1 CB1 va1 vb1 where
    o1: "map grout_of (fst (step (gneg_atom_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m))
           = fst (step (neg_atom_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                         dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (grin_of m))"
    and s1: "snd (step (gneg_atom_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
               = gneg_atom_op_c mode a\<alpha> a\<beta> I obs1 CA1 CB1 va1 vb1"
    and r1: "snd (step (neg_atom_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                         dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (grin_of m))
               = neg_atom_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs1
                   (claimd CA1) (claimd CB1) va1 vb1"
    using gneg_atom_op_c_step[where CA = CA and CB = CB and dn\<alpha> = dn\<alpha> and dn\<beta> = dn\<beta>
            and obs = obs and v\<alpha> = v\<alpha> and v\<beta> = v\<beta> and m = m and mode = mode,
            OF Cons.prems(1) Cons.prems(2) sub da db] by blast
  have IH: "map grout_of (fst (steps (gneg_atom_op_c mode a\<alpha> a\<beta> I obs1 CA1 CB1 va1 vb1) ms))
              = fst (steps (neg_atom_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs1
                            (claimd CA1) (claimd CB1) va1 vb1) (map grin_of ms))
          \<and> (\<exists>obs' CA' CB' v\<alpha>' v\<beta>'.
               snd (steps (gneg_atom_op_c mode a\<alpha> a\<beta> I obs1 CA1 CB1 va1 vb1) ms)
                 = gneg_atom_op_c mode a\<alpha> a\<beta> I obs' CA' CB' v\<alpha>' v\<beta>'
             \<and> snd (steps (neg_atom_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs1
                           (claimd CA1) (claimd CB1) va1 vb1) (map grin_of ms))
                 = neg_atom_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs'
                     (claimd CA') (claimd CB') v\<alpha>' v\<beta>')"
    by (rule Cons.hyps[OF refl refl])
  show ?case
    unfolding steps_Cons[of "gneg_atom_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>" m]
              list.map(2)
              steps_Cons[of "neg_atom_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                              dn\<alpha> dn\<beta> v\<alpha> v\<beta>" "grin_of m"]
    using o1 s1 r1 IH by auto
qed

lemma gtpure_nkill_claim:
  assumes sub: "set a\<alpha> \<subseteq> set a\<beta>" and da: "distinct a\<alpha>" and db: "distinct a\<beta>"
  shows "tpure (length a\<beta>) (gnkill_claim mode a\<alpha> a\<beta> I obs val)"
  unfolding gnkill_claim_def by (rule tpure_claim_relo)

lemma gtpure_nsn_claim:
  assumes sub: "set a\<alpha> \<subseteq> set a\<beta>" and da: "distinct a\<alpha>" and db: "distinct a\<beta>"
  shows "tpure (length a\<beta>) (gnsn_claim mode a\<alpha> a\<beta> I obs CA CB val)"
  unfolding gnsn_claim_def
  by (rule tpure_union[OF gtpure_claim_neg_o gtpure_nkill_claim[OF sub da db]])


lemma gtpure_nsn_minus:
  assumes sub: "set a\<alpha> \<subseteq> set a\<beta>" and da: "distinct a\<alpha>" and db: "distinct a\<beta>"
  shows "tpure (length a\<beta>)
           (claim_minus (obs_lit_bound obs) (gnsn_claim mode a\<alpha> a\<beta> I obs CA CB val) X)"
  by (rule tpure_minus[OF gtpure_nsn_claim[OF sub da db] gbclaim_nsn_claim])

lemma gneg_atom_step_c_pure:
  assumes sub: "set a\<alpha> \<subseteq> set a\<beta>" and da: "distinct a\<alpha>" and db: "distinct a\<beta>"
  shows "GoAdv c \<in> set (fst (gneg_atom_step_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> m))
     \<Longrightarrow> tpure (length a\<beta>) c"
  by (cases m)
     (auto simp: Let_def tpure_empty gtpure_nsn_minus[OF sub da db]
           dest!: gco_val_GoAdvD1 gco_val_GoAdvD2 split: if_splits)

lemma gneg_atom_op_c_next:
  obtains obs' CA' CB' v\<alpha>' v\<beta>' where
    "snd (step (gneg_atom_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
       = gneg_atom_op_c mode a\<alpha> a\<beta> I obs' CA' CB' v\<alpha>' v\<beta>'"
proof -
  obtain obs' r2 va' vb' where e:
    "snd (gneg_atom_step_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> m) = (obs', r2, va', vb')"
    using prod_cases4 by blast
  obtain CA' CB' where r2: "r2 = (CA', CB')" by (cases r2) auto
  show thesis by (rule that[of obs' CA' CB' va' vb']) (simp add: e r2)
qed

lemma gneg_atom_op_c_pure_run:
  assumes sub: "set a\<alpha> \<subseteq> set a\<beta>" and da: "distinct a\<alpha>" and db: "distinct a\<beta>"
  shows "GoAdv c \<in> set (fst (steps (gneg_atom_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) ms))
     \<Longrightarrow> tpure (length a\<beta>) c"
proof (induct ms arbitrary: obs CA CB v\<alpha> v\<beta>)
  case Nil thus ?case by simp
next
  case (Cons m ms)
  obtain obs' CA' CB' va' vb' where nx:
    "snd (step (gneg_atom_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
       = gneg_atom_op_c mode a\<alpha> a\<beta> I obs' CA' CB' va' vb'"
    by (rule gneg_atom_op_c_next)
  from Cons.prems consider
      (hd) "GoAdv c \<in> set (fst (step (gneg_atom_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m))"
    | (tl) "GoAdv c \<in> set (fst (steps (snd (step (gneg_atom_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)) ms))"
    unfolding steps_Cons by auto
  then show ?case
  proof cases
    case hd
    hence "GoAdv c \<in> set (fst (gneg_atom_step_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> m))" by simp
    thus ?thesis by (rule gneg_atom_step_c_pure[OF sub da db])
  next
    case tl
    thus ?thesis unfolding nx by (rule Cons.hyps)
  qed
qed

theorem gneg_atom_op_c_csim:
  assumes CAd: "claimd CA = dn\<alpha>" and CBd: "claimd CB = dn\<beta>"
      and sub: "set a\<alpha> \<subseteq> set a\<beta>" and da: "distinct a\<alpha>" and db: "distinct a\<beta>"
  shows "gcsim grin_of P (length a\<beta>)
           (gneg_atom_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>)
           (neg_atom_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)"
  unfolding gcsim_def
  using gneg_atom_op_c_steps[OF assms] gneg_atom_op_c_pure_run[OF sub da db] by blast

end

context settled_full
begin

subsection \<open>The fifteenth station, generically: the existential projection\<close>

text \<open>The only station of the top tier, and the only one that needs the bounded universal
  projection.  It takes the DELTA of two projections, which is where the projection's second
  law, its syntactic bound, is consumed.\<close>

lemma gbclaim_unionD1: "bclaim N (claim_union c d) \<Longrightarrow> bclaim N c"
  by (auto simp: bclaim_def claim_union_def)

subsection \<open>The exact cylinder in tuple space\<close>

lemma nz_cols_ne: "nz_cols xs = filter (\<lambda>x. x \<noteq> 0) xs"
  unfolding nz_cols_def by (rule filter_cong[OF refl]) auto

lemma SSE_alt:
  "SSE xs dn = {(u, i). length u = length (nz_cols xs) \<and>
     (\<forall>t. length t = length xs \<and> cyl_proj xs t = u \<longrightarrow> (t, i) \<in> dn)}"
  unfolding SSE_def cyl_proj_def nz_cols_ne ..

theorem gSSE_acyl_exact:
  assumes bnd: "bclaim N c" and d: "distinct xs"
  shows "claimd (scyl N xs c) = SSE xs (claimd c)"
proof (intro set_eqI)
  fix q :: "event_data list \<times> nat"
  obtain u i where qe: "q = (u, i)" by (cases q) auto
  show "q \<in> claimd (scyl N xs c) \<longleftrightarrow> q \<in> SSE xs (claimd c)"
  proof
    assume "q \<in> claimd (scyl N xs c)"
    thus "q \<in> SSE xs (claimd c)"
      unfolding scyl_correct[OF d] SSE_alt qe by simp
  next
    assume "q \<in> SSE xs (claimd c)"
    hence lu: "length u = length (nz_cols xs)"
      and pre: "\<forall>t. length t = length xs \<and> cyl_proj xs t = u \<longrightarrow> (t, i) \<in> claimd c"
      unfolding qe SSE_alt by auto
    have wit: "(ecyl_wit xs u undefined, i) \<in> claimd c"
    proof -
      have "length (ecyl_wit xs u undefined) = length xs" by simp
      thus ?thesis using pre ecyl_wit_proj[OF d lu] by blast
    qed
    have iN: "i < N" by (rule claimd_bclaim_lt[OF bnd wit])
    show "q \<in> claimd (scyl N xs c)"
      unfolding qe scyl_correct[OF d] using lu iN pre by simp
  qed
qed

lemma gSSE_delta_erase:
  assumes d: "distinct xs"
  shows "claimd (claim_minus (cbound (claim_union C c))
           (scyl (cbound (claim_union C c)) xs (claim_union C c))
           (scyl (cbound (claim_union C c)) xs C))
       = SSE xs (claimd C \<union> claimd c) - SSE xs (claimd C)"
proof -
  have bU: "bclaim (cbound (claim_union C c)) (claim_union C c)" by (rule bclaim_cbound)
  have bC: "bclaim (cbound (claim_union C c)) C" by (rule gbclaim_unionD1[OF bU])
  show ?thesis
    unfolding claim_minus_correct[OF scyl_bounded]
      gSSE_acyl_exact[OF bU d] gSSE_acyl_exact[OF bC d] claim_union_correct ..
qed

subsection \<open>The station\<close>

fun gexists_step_c ::
  "nat list \<Rightarrow> ('s \<times> region) list \<Rightarrow> (tp \<rightharpoonup> event_data list set) \<Rightarrow> (1, 's) gcrinput
     \<Rightarrow> 's gcroutput list \<times> (('s \<times> region) list \<times> (tp \<rightharpoonup> event_data list set))" where
  "gexists_step_c attrs C X (GrVal k i v) =
     (let u = perm_tuple attrs (filter (\<lambda>x. x \<noteq> 0) attrs) v
      in ((if u \<in> (case X i of Some s \<Rightarrow> s | None \<Rightarrow> {}) then [] else [GoVal i u]),
          (C, X(i \<mapsto> (case X i of Some s \<Rightarrow> insert u s | None \<Rightarrow> {u})))))"
| "gexists_step_c attrs C X (GrAdv k c) =
     (let N = cbound (claim_union C c)
      in ([GoAdv (claim_minus N (scyl N attrs (claim_union C c))
                    (scyl N attrs C))],
          (claim_union C c, X)))"
| "gexists_step_c attrs C X (GrTS i t) = ([], (C, X))"

primcorec gexists_op_c ::
  "nat list \<Rightarrow> ('s \<times> region) list \<Rightarrow> (tp \<rightharpoonup> event_data list set)
     \<Rightarrow> ((1, 's) gcrinput, 's gcroutput) op" where
  "gexists_op_c attrs C X = Op (\<lambda>y.
     (fst (gexists_step_c attrs C X y),
      (case snd (gexists_step_c attrs C X y) of (C', X') \<Rightarrow> gexists_op_c attrs C' X')))"

lemma gexists_op_c_step:
  assumes Cd: "claimd C = dn" and d: "distinct attrs"
  obtains C' X' where
    "map grout_of (fst (step (gexists_op_c attrs C X) m))
       = fst (step (exists_op_r attrs dn X) (grin_of m))"
    and "snd (step (gexists_op_c attrs C X) m) = gexists_op_c attrs C' X'"
    and "snd (step (exists_op_r attrs dn X) (grin_of m)) = exists_op_r attrs (claimd C') X'"
proof (cases m)
  case (GrVal k i v)
  let ?u = "perm_tuple attrs (filter (\<lambda>x. x \<noteq> 0) attrs) v"
  show ?thesis
  proof (rule that[of C "X(i \<mapsto> (case X i of Some s \<Rightarrow> insert ?u s | None \<Rightarrow> {?u}))"])
    show "map grout_of (fst (step (gexists_op_c attrs C X) m))
            = fst (step (exists_op_r attrs dn X) (grin_of m))"
      unfolding GrVal by (simp add: Let_def)
    show "snd (step (gexists_op_c attrs C X) m)
            = gexists_op_c attrs C (X(i \<mapsto> (case X i of Some s \<Rightarrow> insert ?u s | None \<Rightarrow> {?u})))"
      unfolding GrVal by (simp add: Let_def cong: option.case_cong)
    show "snd (step (exists_op_r attrs dn X) (grin_of m))
            = exists_op_r attrs (claimd C)
                (X(i \<mapsto> (case X i of Some s \<Rightarrow> insert ?u s | None \<Rightarrow> {?u})))"
      unfolding GrVal by (simp add: Let_def Cd)
  qed
next
  case (GrAdv k c)
  show ?thesis
  proof (rule that[of "claim_union C c" X])
    have e: "claimd (claim_minus (cbound (claim_union C c))
               (scyl (cbound (claim_union C c)) attrs (claim_union C c))
               (scyl (cbound (claim_union C c)) attrs C))
           = SSE attrs (dn \<union> claimd c) - SSE attrs dn"
      unfolding gSSE_delta_erase[OF d] by (simp add: claim_union_correct Cd)
    show "map grout_of (fst (step (gexists_op_c attrs C X) m))
            = fst (step (exists_op_r attrs dn X) (grin_of m))"
      unfolding GrAdv by (simp add: Let_def e)
    show "snd (step (gexists_op_c attrs C X) m) = gexists_op_c attrs (claim_union C c) X"
      unfolding GrAdv by (simp add: Let_def)
    show "snd (step (exists_op_r attrs dn X) (grin_of m))
            = exists_op_r attrs (claimd (claim_union C c)) X"
      unfolding GrAdv by (simp add: claim_union_correct Cd)
  qed
next
  case (GrTS i t)
  show ?thesis
  proof (rule that[of C X])
    show "map grout_of (fst (step (gexists_op_c attrs C X) m))
            = fst (step (exists_op_r attrs dn X) (grin_of m))"
      unfolding GrTS by simp
    show "snd (step (gexists_op_c attrs C X) m) = gexists_op_c attrs C X"
      unfolding GrTS by simp
    show "snd (step (exists_op_r attrs dn X) (grin_of m)) = exists_op_r attrs (claimd C) X"
      unfolding GrTS by (simp add: Cd)
  qed
qed

theorem gexists_op_c_steps:
  assumes Cd: "claimd C = dn" and d: "distinct attrs"
  shows "map grout_of (fst (steps (gexists_op_c attrs C X) ms))
           = fst (steps (exists_op_r attrs dn X) (map grin_of ms))
       \<and> (\<exists>C' X'. snd (steps (gexists_op_c attrs C X) ms) = gexists_op_c attrs C' X'
            \<and> snd (steps (exists_op_r attrs dn X) (map grin_of ms))
                = exists_op_r attrs (claimd C') X')"
  using Cd
proof (induct ms arbitrary: C X dn)
  case Nil
  have st: "snd (steps (gexists_op_c attrs C X) []) = gexists_op_c attrs C X"
    and str: "snd (steps (exists_op_r attrs dn X) (map grin_of []))
                = exists_op_r attrs (claimd C) X"
    by (simp_all add: Nil.prems)
  show ?case using st str by (auto intro!: exI)
next
  case (Cons m ms)
  obtain C1 X1 where
    o1: "map grout_of (fst (step (gexists_op_c attrs C X) m))
           = fst (step (exists_op_r attrs dn X) (grin_of m))"
    and s1: "snd (step (gexists_op_c attrs C X) m) = gexists_op_c attrs C1 X1"
    and r1: "snd (step (exists_op_r attrs dn X) (grin_of m))
               = exists_op_r attrs (claimd C1) X1"
    using gexists_op_c_step[where C = C and X = X and dn = dn and m = m,
            OF Cons.prems d] by blast
  have IH: "map grout_of (fst (steps (gexists_op_c attrs C1 X1) ms))
              = fst (steps (exists_op_r attrs (claimd C1) X1) (map grin_of ms))
          \<and> (\<exists>C' X'. snd (steps (gexists_op_c attrs C1 X1) ms) = gexists_op_c attrs C' X'
               \<and> snd (steps (exists_op_r attrs (claimd C1) X1) (map grin_of ms))
                   = exists_op_r attrs (claimd C') X')"
    by (rule Cons.hyps[OF refl])
  show ?case
    unfolding steps_Cons[of "gexists_op_c attrs C X" m]
              list.map(2)
              steps_Cons[of "exists_op_r attrs dn X" "grin_of m"]
    using o1 s1 r1 IH by auto
qed

lemma gtpure_exists_minus:
  assumes d: "distinct attrs"
  shows "tpure (length (nz_cols attrs))
           (claim_minus N (scyl N attrs U) (scyl N' attrs C))"
  by (rule tpure_minus[OF tpure_scyl[OF d] scyl_bounded])

lemma gexists_step_c_pure:
  assumes d: "distinct attrs"
  shows "GoAdv c \<in> set (fst (gexists_step_c attrs C X m)) \<Longrightarrow> tpure (length (nz_cols attrs)) c"
  by (cases m)
     (auto simp: Let_def gtpure_exists_minus[OF d] split: if_splits)

lemma gexists_op_c_next:
  obtains C' X' where
    "snd (step (gexists_op_c attrs C X) m) = gexists_op_c attrs C' X'"
proof -
  obtain C' X' where e: "snd (gexists_step_c attrs C X m) = (C', X')"
    by (cases "snd (gexists_step_c attrs C X m)") auto
  show thesis by (rule that[of C' X']) (simp add: e)
qed

lemma gexists_op_c_pure_run:
  assumes d: "distinct attrs"
  shows "GoAdv c \<in> set (fst (steps (gexists_op_c attrs C X) ms))
           \<Longrightarrow> tpure (length (nz_cols attrs)) c"
proof (induct ms arbitrary: C X)
  case Nil thus ?case by simp
next
  case (Cons m ms)
  obtain C' X' where nx: "snd (step (gexists_op_c attrs C X) m) = gexists_op_c attrs C' X'"
    by (rule gexists_op_c_next)
  from Cons.prems consider
      (hd) "GoAdv c \<in> set (fst (step (gexists_op_c attrs C X) m))"
    | (tl) "GoAdv c \<in> set (fst (steps (snd (step (gexists_op_c attrs C X) m)) ms))"
    unfolding steps_Cons by auto
  then show ?case
  proof cases
    case hd
    hence "GoAdv c \<in> set (fst (gexists_step_c attrs C X m))" by simp
    thus ?thesis by (rule gexists_step_c_pure[OF d])
  next
    case tl
    thus ?thesis unfolding nx by (rule Cons.hyps)
  qed
qed

theorem gexists_op_c_csim:
  assumes Cd: "claimd C = dn" and d: "distinct attrs"
  shows "gcsim grin_of P (length (nz_cols attrs))
           (gexists_op_c attrs C X) (exists_op_r attrs dn X)"
  unfolding gcsim_def
  using gexists_op_c_steps[OF Cd d] gexists_op_c_pure_run[OF d] by blast

subsection \<open>The leaf stations as gcsim instances\<close>
section \<open>The network wiring, generically\<close>

text \<open>The composition and the relayout node consume their children only through
  @{const gcsim}, so they carry over unchanged: nothing here inspects a selector.\<close>

lemma gcsim_step_out:
  assumes "gcsim ein P n C R" and "P m"
  shows "map grout_of (fst (step C m)) = fst (step R (ein m))"
  using gcsimD_out[OF assms(1), of "[m]"] assms(2) by (simp add: steps_single)

lemma gcsim_step_pure:
  assumes "gcsim ein P n C R" and "P m" and "GoAdv c \<in> set (fst (step C m))"
  shows "tpure n c"
  using gcsimD_pure[OF assms(1), of "[m]"] assms(2,3) by (simp add: steps_single)

lemma gcsim_step:
  assumes sim: "gcsim ein P n C R" and pm: "P m"
  shows "gcsim ein P n (snd (step C m)) (snd (step R (ein m)))"
  unfolding gcsim_def
proof (intro allI impI conjI)
  fix ms assume pms: "\<forall>m' \<in> set ms. P m'"
  have pall: "\<forall>m' \<in> set (m # ms). P m'" using pm pms by simp
  have full: "map grout_of (fst (steps C (m # ms))) = fst (steps R (map ein (m # ms)))"
    by (rule gcsimD_out[OF sim pall])
  have hd: "map grout_of (fst (step C m)) = fst (step R (ein m))"
    by (rule gcsim_step_out[OF sim pm])
  show "map grout_of (fst (steps (snd (step C m)) ms))
          = fst (steps (snd (step R (ein m))) (map ein ms))"
    using full hd unfolding steps_Cons[of C m] list.map(2) steps_Cons[of R "ein m"]
    by (simp add: same_append_eq)
  fix c assume "GoAdv c \<in> set (fst (steps (snd (step C m)) ms))"
  hence "GoAdv c \<in> set (fst (steps C (m # ms)))"
    unfolding steps_Cons[of C m] by simp
  thus "tpure n c" by (rule gcsimD_pure[OF sim pall])
qed

lemma gcsim_steps:
  assumes "gcsim ein P n C R" and "\<forall>m \<in> set ms. P m"
  shows "gcsim ein P n (snd (steps C ms)) (snd (steps R (map ein ms)))"
  using assms
proof (induct ms arbitrary: C R)
  case Nil thus ?case by simp
next
  case (Cons m ms)
  have s: "gcsim ein P n (snd (step C m)) (snd (step R (ein m)))"
    using Cons.prems by (intro gcsim_step) auto
  show ?case
    unfolding steps_Cons[of C m] list.map(2) steps_Cons[of R "ein m"]
    using Cons.hyps[OF s] Cons.prems(2) by simp
qed

fun gcoi :: "'k \<Rightarrow> 's gcroutput \<Rightarrow> ('k, 's) gcrinput" where
  "gcoi k (GoVal i v) = GrVal k i v"
| "gcoi k (GoAdv c) = GrAdv k c"

fun gcii :: "'s gcpin \<Rightarrow> ('k, 's) gcrinput list" where
  "gcii (GTS i t) = [GrTS i t]"
| "gcii _ = []"

lemma grin_of_coi: "grin_of (gcoi k y) = roi k (grout_of y)"
  by (cases y) auto

lemma gcii_erase: "map grin_of (gcii x) = rii (gpin_of x)"
  by (cases x) auto


primcorec gcomp_op_c ::
  "('k :: enum \<Rightarrow> ('s gcpin, 's gcroutput) op) \<Rightarrow> (('k, 's) gcrinput, 's gcroutput) op
     \<Rightarrow> ('s gcpin, 's gcroutput) op" where
  "gcomp_op_c ops op = Op (\<lambda>x. let (vsi, opi) = steps op (gcii x);
     (vs, ops', op') = fold (\<lambda>k (vs, ops, op).
     let (vsk, opk) = step (ops k) x;
         (vs', op') = steps op (map (gcoi k) vsk)
     in (vs @ vs', ops(k := opk), op')) Enum.enum (vsi, ops, opi)
     in (vs, gcomp_op_c ops' op'))"

text \<open>The composite step, computed concretely per child count exactly as on the reference
  side: with @{thm enum_2'} the fold visits channel \<open>2\<close> before \<open>1\<close>, and the unary child sits on
  channel \<open>0\<close>.\<close>

lemma gcomp_op_c_step_2:
  fixes ops :: "2 \<Rightarrow> ('s gcpin, 's gcroutput) op"
  assumes a: "step (ops 1) x = (oa, Ma')"
  assumes b: "step (ops 2) x = (ob, Mb')"
  assumes inner: "steps op (gcii x @ map (gcoi 2) ob @ map (gcoi 1) oa) = (out, op')"
  shows "step (gcomp_op_c ops op) x = (out, gcomp_op_c (ops(1 := Ma', 2 := Mb')) op')"
proof -
  obtain vsi opi where si: "steps op (gcii x) = (vsi, opi)" by (metis surj_pair)
  obtain vs2 op2 where s2: "steps opi (map (gcoi 2) ob) = (vs2, op2)" by (metis surj_pair)
  obtain vs1 op1 where s1: "steps op2 (map (gcoi 1) oa) = (vs1, op1)" by (metis surj_pair)
  have io1: "out = vsi @ vs2 @ vs1" and io2: "op' = op1"
    using inner by (simp_all add: steps_append si s2 s1 Let_def split_beta)
  have fu: "ops(2 := Mb', 1 := Ma') = ops(1 := Ma', 2 := Mb')"
    by (rule ext) (auto simp: fun_upd_def)
  show ?thesis
    unfolding gcomp_op_c.sel
    by (simp add: si enum_2' a b s2 s1 fu io1 io2 Let_def split_beta)
qed

lemma gcomp_op_c_step_1:
  fixes ops :: "1 \<Rightarrow> ('s gcpin, 's gcroutput) op"
  assumes a: "step (ops 0) x = (oa, Ma')"
  assumes inner: "steps op (gcii x @ map (gcoi 0) oa) = (out, op')"
  shows "step (gcomp_op_c ops op) x = (out, gcomp_op_c (ops(0 := Ma')) op')"
proof -
  obtain vsi opi where si: "steps op (gcii x) = (vsi, opi)" by (metis surj_pair)
  obtain vs1 op1 where s1: "steps opi (map (gcoi 0) oa) = (vs1, op1)" by (metis surj_pair)
  have io1: "out = vsi @ vs1" and io2: "op' = op1"
    using inner by (simp_all add: steps_append si s1 Let_def split_beta)
  show ?thesis
    unfolding gcomp_op_c.sel
    by (simp add: si enum_1 a s1 io1 io2 Let_def split_beta)
qed

lemma gcomp_op_c_sim_2_run:
  fixes cops :: "2 \<Rightarrow> ('s gcpin, 's gcroutput) op"
  assumes ch: "\<And>k. gcsim gpin_of PP (na k) (cops k) (rops k)"
      and nd: "gcsim grin_of (ginP na) nn copN ropN"
      and pms: "\<forall>m \<in> set ms. PP m"
  shows "map grout_of (fst (steps (gcomp_op_c cops copN) ms))
           = fst (steps (comp_op_r rops ropN) (map gpin_of ms))
       \<and> (\<forall>c. GoAdv c \<in> set (fst (steps (gcomp_op_c cops copN) ms)) \<longrightarrow> tpure nn c)"
  using ch nd pms
proof (induct ms arbitrary: cops rops copN ropN)
  case Nil thus ?case by simp
next
  case (Cons x ms)
  note ch1 = Cons.prems(1) and nd1 = Cons.prems(2)
  have px: "PP x" and pms': "\<forall>m \<in> set ms. PP m" using Cons.prems(3) by auto
  obtain oaC MaC where sa: "step (cops 1) x = (oaC, MaC)" by fastforce
  obtain obC MbC where sb: "step (cops 2) x = (obC, MbC)" by fastforce
  obtain oaR MaR where sar: "step (rops 1) (gpin_of x) = (oaR, MaR)" by fastforce
  obtain obR MbR where sbr: "step (rops 2) (gpin_of x) = (obR, MbR)" by fastforce
  have oaE: "map grout_of oaC = oaR"
    using gcsim_step_out[OF ch1[of 1] px, unfolded sa sar] by simp
  have obE: "map grout_of obC = obR"
    using gcsim_step_out[OF ch1[of 2] px, unfolded sb sbr] by simp
  have Ma: "gcsim gpin_of PP (na 1) MaC MaR"
    using gcsim_step[OF ch1[of 1] px, unfolded sa sar] by simp
  have Mb: "gcsim gpin_of PP (na 2) MbC MbR"
    using gcsim_step[OF ch1[of 2] px, unfolded sb sbr] by simp
  have oaP: "\<And>c. GoAdv c \<in> set oaC \<Longrightarrow> tpure (na 1) c"
    using gcsim_step_pure[OF ch1[of 1] px, unfolded sa] by simp
  have obP: "\<And>c. GoAdv c \<in> set obC \<Longrightarrow> tpure (na 2) c"
    using gcsim_step_pure[OF ch1[of 2] px, unfolded sb] by simp
  let ?msC = "gcii x @ map (gcoi 2) obC @ map (gcoi 1) oaC :: (2, 's) gcrinput list"
  let ?msR = "rii (gpin_of x) @ map (roi 2) obR @ map (roi 1) oaR
                :: (2, event_data) rinput list"
  have ers: "map grin_of ?msC = ?msR"
    by (simp add: gcii_erase grin_of_coi oaE[symmetric] obE[symmetric] comp_def)
  have prs: "\<forall>m \<in> set ?msC. ginP na m"
  proof
    fix m :: "(2, 's) gcrinput" assume "m \<in> set ?msC"
    then consider (ts) "m \<in> set (gcii x :: (2, 's) gcrinput list)"
      | (bo) y where "y \<in> set obC" "m = gcoi 2 y"
      | (ao) y where "y \<in> set oaC" "m = gcoi 1 y" by auto
    then show "ginP na m"
    proof cases
      case ts thus ?thesis by (cases x) auto
    next
      case bo
      show ?thesis
      proof (cases y)
        case (GoVal i v)
        show ?thesis unfolding bo(2) GoVal by simp
      next
        case (GoAdv c)
        show ?thesis unfolding bo(2) GoAdv using obP[OF bo(1)[unfolded GoAdv]] by simp
      qed
    next
      case ao
      show ?thesis
      proof (cases y)
        case (GoVal i v)
        show ?thesis unfolding ao(2) GoVal by simp
      next
        case (GoAdv c)
        show ?thesis unfolding ao(2) GoAdv using oaP[OF ao(1)[unfolded GoAdv]] by simp
      qed
    qed
  qed
  obtain outC opC' where nsc: "steps copN ?msC = (outC, opC')" by fastforce
  obtain outR opR' where nsr: "steps ropN ?msR = (outR, opR')" by fastforce
  have outE: "map grout_of outC = outR"
    using gcsimD_out[OF nd1 prs, unfolded ers nsc nsr] by simp
  have outP: "\<And>c. GoAdv c \<in> set outC \<Longrightarrow> tpure nn c"
    using gcsimD_pure[OF nd1 prs, unfolded nsc] by simp
  have opN': "gcsim grin_of (ginP na) nn opC' opR'"
    using gcsim_steps[OF nd1 prs, unfolded ers nsc nsr] by simp
  have stC: "step (gcomp_op_c cops copN) x = (outC, gcomp_op_c (cops(1 := MaC, 2 := MbC)) opC')"
    by (rule gcomp_op_c_step_2[OF sa sb nsc])
  have stR: "step (comp_op_r rops ropN) (gpin_of x)
               = (outR, comp_op_r (rops(1 := MaR, 2 := MbR)) opR')"
    by (rule comp_op_r_step_2[OF sar sbr nsr])
  have ch': "\<And>k. gcsim gpin_of PP (na k)
               ((cops(1 := MaC, 2 := MbC)) k) ((rops(1 := MaR, 2 := MbR)) k)"
    using ch1 Ma Mb by (auto simp: fun_upd_def)
  have IH: "map grout_of (fst (steps (gcomp_op_c (cops(1 := MaC, 2 := MbC)) opC') ms))
              = fst (steps (comp_op_r (rops(1 := MaR, 2 := MbR)) opR') (map gpin_of ms))
          \<and> (\<forall>c. GoAdv c \<in> set (fst (steps (gcomp_op_c (cops(1 := MaC, 2 := MbC)) opC') ms))
               \<longrightarrow> tpure nn c)"
    by (rule Cons.hyps[OF ch' opN' pms'])
  show ?case
    unfolding steps_Cons[of "gcomp_op_c cops copN" x] list.map(2)
              steps_Cons[of "comp_op_r rops ropN" "gpin_of x"]
    using stC stR outE outP IH by auto
qed

lemma gcomp_op_c_sim_1_run:
  fixes cops :: "1 \<Rightarrow> ('s gcpin, 's gcroutput) op"
  assumes ch: "\<And>k. gcsim gpin_of PP (na k) (cops k) (rops k)"
      and nd: "gcsim grin_of (ginP na) nn copN ropN"
      and pms: "\<forall>m \<in> set ms. PP m"
  shows "map grout_of (fst (steps (gcomp_op_c cops copN) ms))
           = fst (steps (comp_op_r rops ropN) (map gpin_of ms))
       \<and> (\<forall>c. GoAdv c \<in> set (fst (steps (gcomp_op_c cops copN) ms)) \<longrightarrow> tpure nn c)"
  using ch nd pms
proof (induct ms arbitrary: cops rops copN ropN)
  case Nil thus ?case by simp
next
  case (Cons x ms)
  note ch1 = Cons.prems(1) and nd1 = Cons.prems(2)
  have px: "PP x" and pms': "\<forall>m \<in> set ms. PP m" using Cons.prems(3) by auto
  obtain oaC MaC where sa: "step (cops 0) x = (oaC, MaC)" by fastforce
  obtain oaR MaR where sar: "step (rops 0) (gpin_of x) = (oaR, MaR)" by fastforce
  have oaE: "map grout_of oaC = oaR"
    using gcsim_step_out[OF ch1[of 0] px, unfolded sa sar] by simp
  have Ma: "gcsim gpin_of PP (na 0) MaC MaR"
    using gcsim_step[OF ch1[of 0] px, unfolded sa sar] by simp
  have oaP: "\<And>c. GoAdv c \<in> set oaC \<Longrightarrow> tpure (na 0) c"
    using gcsim_step_pure[OF ch1[of 0] px, unfolded sa] by simp
  let ?msC = "gcii x @ map (gcoi 0) oaC :: (1, 's) gcrinput list"
  let ?msR = "rii (gpin_of x) @ map (roi 0) oaR :: (1, event_data) rinput list"
  have ers: "map grin_of ?msC = ?msR"
    by (simp add: gcii_erase grin_of_coi oaE[symmetric] comp_def)
  have prs: "\<forall>m \<in> set ?msC. ginP na m"
  proof
    fix m :: "(1, 's) gcrinput" assume "m \<in> set ?msC"
    then consider (ts) "m \<in> set (gcii x :: (1, 's) gcrinput list)"
      | (ao) y where "y \<in> set oaC" "m = gcoi 0 y" by auto
    then show "ginP na m"
    proof cases
      case ts thus ?thesis by (cases x) auto
    next
      case ao
      show ?thesis
      proof (cases y)
        case (GoVal i v)
        show ?thesis unfolding ao(2) GoVal by simp
      next
        case (GoAdv c)
        show ?thesis unfolding ao(2) GoAdv using oaP[OF ao(1)[unfolded GoAdv]] by simp
      qed
    qed
  qed
  obtain outC opC' where nsc: "steps copN ?msC = (outC, opC')" by fastforce
  obtain outR opR' where nsr: "steps ropN ?msR = (outR, opR')" by fastforce
  have outE: "map grout_of outC = outR"
    using gcsimD_out[OF nd1 prs, unfolded ers nsc nsr] by simp
  have outP: "\<And>c. GoAdv c \<in> set outC \<Longrightarrow> tpure nn c"
    using gcsimD_pure[OF nd1 prs, unfolded nsc] by simp
  have opN': "gcsim grin_of (ginP na) nn opC' opR'"
    using gcsim_steps[OF nd1 prs, unfolded ers nsc nsr] by simp
  have stC: "step (gcomp_op_c cops copN) x = (outC, gcomp_op_c (cops(0 := MaC)) opC')"
    by (rule gcomp_op_c_step_1[where ops = cops, OF sa nsc])
  have stR: "step (comp_op_r rops ropN) (gpin_of x) = (outR, comp_op_r (rops(0 := MaR)) opR')"
    by (rule comp_op_r_step_1[where ops = rops, OF sar nsr])
  have ch': "\<And>k. gcsim gpin_of PP (na k) ((cops(0 := MaC)) k) ((rops(0 := MaR)) k)"
    using ch1 Ma by (auto simp: fun_upd_def)
  have IH: "map grout_of (fst (steps (gcomp_op_c (cops(0 := MaC)) opC') ms))
              = fst (steps (comp_op_r (rops(0 := MaR)) opR') (map gpin_of ms))
          \<and> (\<forall>c. GoAdv c \<in> set (fst (steps (gcomp_op_c (cops(0 := MaC)) opC') ms))
               \<longrightarrow> tpure nn c)"
    by (rule Cons.hyps[OF ch' opN' pms'])
  show ?case
    unfolding steps_Cons[of "gcomp_op_c cops copN" x] list.map(2)
              steps_Cons[of "comp_op_r rops ropN" "gpin_of x"]
    using stC stR outE outP IH by auto
qed

theorem gcomp_op_c_sim_2:
  fixes cops :: "2 \<Rightarrow> ('s gcpin, 's gcroutput) op"
  assumes "\<And>k. gcsim gpin_of PP (na k) (cops k) (rops k)"
      and "gcsim grin_of (ginP na) nn copN ropN"
  shows "gcsim gpin_of PP nn (gcomp_op_c cops copN) (comp_op_r rops ropN)"
  unfolding gcsim_def using gcomp_op_c_sim_2_run[OF assms] by blast

theorem gcomp_op_c_sim_1:
  fixes cops :: "1 \<Rightarrow> ('s gcpin, 's gcroutput) op"
  assumes "\<And>k. gcsim gpin_of PP (na k) (cops k) (rops k)"
      and "gcsim grin_of (ginP na) nn copN ropN"
  shows "gcsim gpin_of PP nn (gcomp_op_c cops copN) (comp_op_r rops ropN)"
  unfolding gcsim_def using gcomp_op_c_sim_1_run[OF assms] by blast

fun gco_relo :: "nat list \<Rightarrow> nat list \<Rightarrow> 's gcroutput \<Rightarrow> 's gcroutput" where
  "gco_relo src dst (GoVal i v) = GoVal i (perm_tuple src dst v)"
| "gco_relo src dst (GoAdv c) = GoAdv (claim_relo src dst c)"

lemma gclaim_relo_image:
  assumes seq: "set src = set dst" and ds: "distinct src" and dd: "distinct dst"
      and pc: "tpure (length src) c"
  shows "claimd (claim_relo src dst c) = apfst (perm_tuple src dst) ` claimd c"
proof -
  have sub: "set src \<subseteq> set dst" and bus: "set dst \<subseteq> set src" using seq by auto
  show ?thesis
  proof (intro set_eqI)
    fix q :: "event_data list \<times> nat"
    obtain u i where qe: "q = (u, i)" by (cases q) auto
    show "q \<in> claimd (claim_relo src dst c)
            \<longleftrightarrow> q \<in> apfst (perm_tuple src dst) ` claimd c"
    proof
      assume "q \<in> claimd (claim_relo src dst c)"
      hence lu: "length u = length dst"
        and mem: "(perm_tuple dst src u, i) \<in> claimd c"
        unfolding qe claim_relo_claimd[OF sub ds dd] by auto
      have "u = perm_tuple src dst (perm_tuple dst src u)"
        using perm_tuple_cancel[OF dd bus lu] by simp
      thus "q \<in> apfst (perm_tuple src dst) ` claimd c"
        unfolding qe using mem by (metis apfst_conv imageI)
    next
      assume "q \<in> apfst (perm_tuple src dst) ` claimd c"
      then obtain t j where tj: "(t, j) \<in> claimd c"
        and qi: "q = (perm_tuple src dst t, j)" by auto
      have lt: "length t = length src" using pc tj by (auto simp: tpure_def)
      have bk: "perm_tuple dst src (perm_tuple src dst t) = t"
        by (rule perm_tuple_cancel[OF ds sub lt])
      show "q \<in> claimd (claim_relo src dst c)"
        unfolding qi claim_relo_claimd[OF sub ds dd] by (simp add: bk tj)
    qed
  qed
qed


primcorec grelayout_op_c :: "nat list \<Rightarrow> nat list \<Rightarrow> ('i, 's gcroutput) op \<Rightarrow> ('i, 's gcroutput) op" where
  "grelayout_op_c src dst M = Op (\<lambda>x.
     (map (gco_relo src dst) (fst (step M x)), grelayout_op_c src dst (snd (step M x))))"

lemma grelayout_op_c_step:
  assumes "step M x = (out, M')"
  shows "step (grelayout_op_c src dst M) x = (map (gco_relo src dst) out, grelayout_op_c src dst M')"
  using assms unfolding grelayout_op_c.simps by simp

lemma grelayout_op_c_steps:
  "steps M xs = (out, M') \<Longrightarrow>
   steps (grelayout_op_c src dst M) xs
     = (map (gco_relo src dst) out, grelayout_op_c src dst M')"
proof (induct xs arbitrary: M out M')
  case Nil
  then show ?case by simp
next
  case (Cons x xs)
  obtain o1 M1 where s1: "step M x = (o1, M1)" by (metis surj_pair)
  obtain o2 M2 where s2: "steps M1 xs = (o2, M2)" by (metis surj_pair)
  have dec: "steps M (x # xs) = (o1 @ o2, M2)"
    by (simp only: steps_Cons prod.sel s1 s2)
  have OUT: "out = o1 @ o2" and MM: "M' = M2" using Cons.prems dec by auto
  have rs1: "step (grelayout_op_c src dst M) x = (map (gco_relo src dst) o1, grelayout_op_c src dst M1)"
    by (rule grelayout_op_c_step[OF s1])
  have rs2: "steps (grelayout_op_c src dst M1) xs = (map (gco_relo src dst) o2, grelayout_op_c src dst M2)"
    by (rule Cons.hyps[OF s2])
  show ?case
    unfolding OUT MM by (simp only: steps_Cons prod.sel rs1 rs2 map_append)
qed

theorem grelayout_op_c_sim:
  assumes seq: "set src = set dst" and ds: "distinct src" and dd: "distinct dst"
      and sim: "gcsim ein P (length src) C R"
  shows "gcsim ein P (length dst) (grelayout_op_c src dst C)
           (relayout_op (perm_tuple src dst) R)"
  unfolding gcsim_def
proof (intro allI impI conjI)
  fix ms assume pms: "\<forall>m \<in> set ms. P m"
  have sub: "set src \<subseteq> set dst" using seq by auto
  obtain outC C' where sc: "steps C ms = (outC, C')" by fastforce
  obtain outR R' where sr: "steps R (map ein ms) = (outR, R')" by fastforce
  have outE: "map grout_of outC = outR"
    using gcsimD_out[OF sim pms, unfolded sc sr] by simp
  have outP: "\<And>c. GoAdv c \<in> set outC \<Longrightarrow> tpure (length src) c"
    using gcsimD_pure[OF sim pms, unfolded sc] by simp
  have pw: "grout_of (gco_relo src dst y) = rout_map (perm_tuple src dst) (grout_of y)"
    if y: "y \<in> set outC" for y
  proof (cases y)
    case (GoVal i v) thus ?thesis by simp
  next
    case (GoAdv c)
    have "claimd (claim_relo src dst c) = apfst (perm_tuple src dst) ` claimd c"
      by (rule gclaim_relo_image[OF seq ds dd outP[OF y[unfolded GoAdv]]])
    thus ?thesis unfolding GoAdv by simp
  qed
  show "map grout_of (fst (steps (grelayout_op_c src dst C) ms))
          = fst (steps (relayout_op (perm_tuple src dst) R) (map ein ms))"
    unfolding grelayout_op_c_steps[OF sc] relayout_op_steps[OF sr] fst_conv
    unfolding outE[symmetric] map_map
    by (rule map_cong[OF refl]) (simp add: pw)
  fix c assume "GoAdv c \<in> set (fst (steps (grelayout_op_c src dst C) ms))"
  hence "GoAdv c \<in> set (map (gco_relo src dst) outC)"
    unfolding grelayout_op_c_steps[OF sc] by simp
  then obtain y where y: "y \<in> set outC" and ye: "GoAdv c = gco_relo src dst y" by auto
  show "tpure (length dst) c"
  proof (cases y)
    case (GoVal i v) thus ?thesis using ye unfolding GoVal by simp
  next
    case (GoAdv c0)
    have "c = claim_relo src dst c0" using ye unfolding GoAdv by simp
    thus ?thesis using tpure_claim_relo by simp
  qed
qed
section \<open>The claim network, generically\<close>

text \<open>The capstone: a policy compiles to a network of generic stations, the network
  simulates the reference monitor, and the monitor's verdicts are the reference verdicts.  An
  instance of the interface therefore gets the whole chain, not a starting point for one.\<close>

fun gbuild_c :: "tra \<Rightarrow> ('s gcpin, 's gcroutput) op" where
  "gbuild_c (Pred p ts) = gpred_op_c p ts []"
| "gbuild_c (Equality t1 t2) = gequality_op_c t1 t2 0"
| "gbuild_c (Exists \<alpha>) = gcomp_op_c (\<lambda>k::1. gbuild_c \<alpha>) (gexists_op_c (fv_tra \<alpha>) [] Map.empty)"
| "gbuild_c (FilterEq \<alpha> neg t1 t2) =
     gcomp_op_c (\<lambda>k::1. gbuild_c \<alpha>) (gfiltereq_op_c (fv_tra \<alpha>) neg t1 t2)"
| "gbuild_c (ExtendEq \<alpha> x t) =
     gcomp_op_c (\<lambda>k::1. gbuild_c \<alpha>) (gextendeq_op_c (fv_tra \<alpha>) (fv_tra (ExtendEq \<alpha> x t)) x t)"
| "gbuild_c (Union \<alpha> \<beta>) =
     gcomp_op_c (\<lambda>k. if k = 1 then gbuild_c \<alpha> else gbuild_c \<beta>)
       (gunion_op_c (\<lambda>_. []) (\<lambda>k. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>) Map.empty)"
| "gbuild_c (Join \<alpha> \<beta>) =
     gcomp_op_c (\<lambda>k. if k = 1 then gbuild_c \<alpha> else gbuild_c \<beta>)
       (gjoin_op_c (\<lambda>_. []) (\<lambda>k. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>) (\<lambda>_. Map.empty))"
| "gbuild_c (AntiJoin \<alpha> \<beta>) =
     gcomp_op_c (\<lambda>k. if k = 1 then gbuild_c \<alpha> else gbuild_c \<beta>)
       (if atomic_tra \<beta>
        then gantijoin_atom_op_c (\<lambda>_. []) (\<lambda>k. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>) []
               (\<lambda>_. Map.empty)
        else gantijoin_op_c (\<lambda>_. []) (\<lambda>k. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>)
               (\<lambda>_. Map.empty))"
| "gbuild_c (Prev I \<beta>) =
     gcomp_op_c (\<lambda>k::1. gbuild_c \<beta>) (gprev_op_c I (card (FV_tra \<beta>)) [InfInterval 0 0] [] [])"
| "gbuild_c (Next I \<beta>) =
     gcomp_op_c (\<lambda>k::1. gbuild_c \<beta>) (gnext_op_c I (card (FV_tra \<beta>)) [InfInterval 0 0] [] [])"
| "gbuild_c (Since \<alpha> I \<beta>) =
     gcomp_op_c (\<lambda>k. if k = 1 then gbuild_c \<alpha> else gbuild_c \<beta>)
       (grelayout_op_c (fv_tra \<beta>) (fv_tra (Since \<alpha> I \<beta>))
         (gsince_op_c (fv_tra \<alpha>) (fv_tra \<beta>) I [InfInterval 0 0] [] [] [] []))"
| "gbuild_c (Until \<alpha> I \<beta>) =
     gcomp_op_c (\<lambda>k. if k = 1 then gbuild_c \<alpha> else gbuild_c \<beta>)
       (grelayout_op_c (fv_tra \<beta>) (fv_tra (Until \<alpha> I \<beta>))
         (guntil_op_c (fv_tra \<alpha>) (fv_tra \<beta>) I [InfInterval 0 0] [] [] [] []))"
| "gbuild_c (NegSince \<alpha> I \<beta>) =
     gcomp_op_c (\<lambda>k. if k = 1 then gbuild_c \<alpha> else gbuild_c \<beta>)
       (grelayout_op_c (fv_tra \<beta>) (fv_tra (NegSince \<alpha> I \<beta>))
         (if atomic_tra \<alpha>
          then gneg_atom_op_c Temporal.Past (fv_tra \<alpha>) (fv_tra \<beta>) I [InfInterval 0 0] [] [] [] []
          else gneg_op_c Temporal.Past (fv_tra \<alpha>) (fv_tra \<beta>) I [InfInterval 0 0] [] [] [] []))"
| "gbuild_c (NegUntil \<alpha> I \<beta>) =
     gcomp_op_c (\<lambda>k. if k = 1 then gbuild_c \<alpha> else gbuild_c \<beta>)
       (grelayout_op_c (fv_tra \<beta>) (fv_tra (NegUntil \<alpha> I \<beta>))
         (if atomic_tra \<alpha>
          then gneg_atom_op_c Temporal.Future (fv_tra \<alpha>) (fv_tra \<beta>) I [InfInterval 0 0] [] [] [] []
          else gneg_op_c Temporal.Future (fv_tra \<alpha>) (fv_tra \<beta>) I [InfInterval 0 0] [] [] [] []))"

subsection \<open>Case helpers, abstract in the children\<close>

lemma ginP_Pex: "ginP na m \<Longrightarrow> (case m of GrAdv k c \<Rightarrow> tpure (na k) c | _ \<Rightarrow> True)"
  by (cases m) auto


lemma gbuild_c_Exists:
  assumes ch: "gcsim gpin_of PP (length (fv_tra \<alpha>)) Ca Ra"
  shows "gcsim gpin_of PP (length (fv_tra (Exists \<alpha>)))
           (gcomp_op_c (\<lambda>k::1. Ca) (gexists_op_c (fv_tra \<alpha>) [] Map.empty))
           (comp_op_r (\<lambda>k::1. Ra) (exists_op_r (fv_tra \<alpha>) {} Map.empty))"
proof -
  have nd: "gcsim grin_of (ginP (\<lambda>_ :: 1. length (fv_tra \<alpha>))) (length (nz_cols (fv_tra \<alpha>)))
              (gexists_op_c (fv_tra \<alpha>) [] Map.empty) (exists_op_r (fv_tra \<alpha>) {} Map.empty)"
    by (rule gexists_op_c_csim[OF claimd_Nil distinct_fv_tra])
  have main: "gcsim gpin_of PP (length (nz_cols (fv_tra \<alpha>)))
                (gcomp_op_c (\<lambda>k::1. Ca) (gexists_op_c (fv_tra \<alpha>) [] Map.empty))
                (comp_op_r (\<lambda>k::1. Ra) (exists_op_r (fv_tra \<alpha>) {} Map.empty))"
    by (rule gcomp_op_c_sim_1[OF ch nd])
  have aeq: "length (fv_tra (Exists \<alpha>)) = length (nz_cols (fv_tra \<alpha>))"
    by (simp add: fv_tra_Exists_shift nz_cols_def)
  show ?thesis unfolding aeq by (rule main)
qed

lemma gbuild_c_FilterEq:
  assumes wft1: "Formula.fv_trm t1 \<subseteq> FV_tra \<alpha>" and wft2: "Formula.fv_trm t2 \<subseteq> FV_tra \<alpha>"
      and ch: "gcsim gpin_of PP (length (fv_tra \<alpha>)) Ca Ra"
  shows "gcsim gpin_of PP (length (fv_tra (FilterEq \<alpha> neg t1 t2)))
           (gcomp_op_c (\<lambda>k::1. Ca) (gfiltereq_op_c (fv_tra \<alpha>) neg t1 t2))
           (comp_op_r (\<lambda>k::1. Ra) (filtereq_op_r (fv_tra \<alpha>) neg t1 t2))"
proof -
  have fvF: "fv_tra (FilterEq \<alpha> neg t1 t2) = fv_tra \<alpha>"
    by (rule fv_tra_FilterEq[OF wft1 wft2])
  have nd: "gcsim grin_of (ginP (\<lambda>_ :: 1. length (fv_tra \<alpha>))) (length (fv_tra \<alpha>))
              (gfiltereq_op_c (fv_tra \<alpha>) neg t1 t2) (filtereq_op_r (fv_tra \<alpha>) neg t1 t2)"
  proof (rule gfiltereq_op_c_csim)
    fix k :: 1 and c
    assume "ginP (\<lambda>_ :: 1. length (fv_tra \<alpha>)) (GrAdv k c)"
    thus "tpure (length (fv_tra \<alpha>)) c" by simp
  qed
  show ?thesis unfolding fvF by (rule gcomp_op_c_sim_1[OF ch nd])
qed

lemma gbuild_c_ExtendEq:
  assumes sub: "set (fv_tra \<alpha>) \<subseteq> set (fv_tra (ExtendEq \<alpha> x t))"
      and ch: "gcsim gpin_of PP (length (fv_tra \<alpha>)) Ca Ra"
  shows "gcsim gpin_of PP (length (fv_tra (ExtendEq \<alpha> x t)))
           (gcomp_op_c (\<lambda>k::1. Ca) (gextendeq_op_c (fv_tra \<alpha>) (fv_tra (ExtendEq \<alpha> x t)) x t))
           (comp_op_r (\<lambda>k::1. Ra) (extendeq_op_r (fv_tra \<alpha>) (fv_tra (ExtendEq \<alpha> x t)) x t))"
proof -
  have nd: "gcsim grin_of (ginP (\<lambda>_ :: 1. length (fv_tra \<alpha>))) (length (fv_tra (ExtendEq \<alpha> x t)))
              (gextendeq_op_c (fv_tra \<alpha>) (fv_tra (ExtendEq \<alpha> x t)) x t)
              (extendeq_op_r (fv_tra \<alpha>) (fv_tra (ExtendEq \<alpha> x t)) x t)"
    by (rule gextendeq_op_c_csim[OF sub distinct_fv_tra distinct_fv_tra])
  show ?thesis by (rule gcomp_op_c_sim_1[OF ch nd])
qed

lemma gbuild_c_Prev:
  assumes ch: "gcsim gpin_of PP (length (fv_tra \<beta>)) Cb Rb"
  shows "gcsim gpin_of PP (length (fv_tra (Prev I \<beta>)))
           (gcomp_op_c (\<lambda>k::1. Cb) (gprev_op_c I (card (FV_tra \<beta>)) [InfInterval 0 0] [] []))
           (comp_op_r (\<lambda>k::1. Rb) (prev_op_r I (card (FV_tra \<beta>)) [InfInterval 0 0] {} []))"
proof -
  have nd: "gcsim grin_of (ginP (\<lambda>_ :: 1. length (fv_tra \<beta>))) (card (FV_tra \<beta>))
              (gprev_op_c I (card (FV_tra \<beta>)) [InfInterval 0 0] [] [])
              (prev_op_r I (card (FV_tra \<beta>)) [InfInterval 0 0] {} [])"
    by (rule gprev_op_c_csim[OF claimd_Nil])
  have main: "gcsim gpin_of PP (card (FV_tra \<beta>))
                (gcomp_op_c (\<lambda>k::1. Cb) (gprev_op_c I (card (FV_tra \<beta>)) [InfInterval 0 0] [] []))
                (comp_op_r (\<lambda>k::1. Rb) (prev_op_r I (card (FV_tra \<beta>)) [InfInterval 0 0] {} []))"
    by (rule gcomp_op_c_sim_1[OF ch nd])
  have aeq: "length (fv_tra (Prev I \<beta>)) = card (FV_tra \<beta>)"
    unfolding card_FV_len by (simp add: fv_tra_def)
  show ?thesis unfolding aeq by (rule main)
qed

lemma gbuild_c_Next:
  assumes ch: "gcsim gpin_of PP (length (fv_tra \<beta>)) Cb Rb"
  shows "gcsim gpin_of PP (length (fv_tra (Next I \<beta>)))
           (gcomp_op_c (\<lambda>k::1. Cb) (gnext_op_c I (card (FV_tra \<beta>)) [InfInterval 0 0] [] []))
           (comp_op_r (\<lambda>k::1. Rb) (next_op_r I (card (FV_tra \<beta>)) [InfInterval 0 0] {} []))"
proof -
  have nd: "gcsim grin_of (ginP (\<lambda>_ :: 1. length (fv_tra \<beta>))) (card (FV_tra \<beta>))
              (gnext_op_c I (card (FV_tra \<beta>)) [InfInterval 0 0] [] [])
              (next_op_r I (card (FV_tra \<beta>)) [InfInterval 0 0] {} [])"
    by (rule gnext_op_c_csim[OF claimd_Nil])
  have main: "gcsim gpin_of PP (card (FV_tra \<beta>))
                (gcomp_op_c (\<lambda>k::1. Cb) (gnext_op_c I (card (FV_tra \<beta>)) [InfInterval 0 0] [] []))
                (comp_op_r (\<lambda>k::1. Rb) (next_op_r I (card (FV_tra \<beta>)) [InfInterval 0 0] {} []))"
    by (rule gcomp_op_c_sim_1[OF ch nd])
  have aeq: "length (fv_tra (Next I \<beta>)) = card (FV_tra \<beta>)"
    unfolding card_FV_len by (simp add: fv_tra_def)
  show ?thesis unfolding aeq by (rule main)
qed


lemma gbuild_c_Union:
  assumes fveq: "FV_tra \<alpha> = FV_tra \<beta>"
      and cha: "gcsim gpin_of PP (length (fv_tra \<alpha>)) Ca Ra"
      and chb: "gcsim gpin_of PP (length (fv_tra \<beta>)) Cb Rb"
  shows "gcsim gpin_of PP (length (fv_tra (Union \<alpha> \<beta>)))
           (gcomp_op_c (\<lambda>k. if k = 1 then Ca else Cb)
              (gunion_op_c (\<lambda>_. []) (\<lambda>k. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>) Map.empty))
           (comp_op_r (\<lambda>k. if k = 1 then Ra else Rb)
              (union_op_r (\<lambda>_. {}) (\<lambda>k. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>) Map.empty))"
proof -
  let ?fam = "\<lambda>k :: 2. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>"
  have ch: "gcsim gpin_of PP (length (?fam k)) ((\<lambda>k. if k = 1 then Ca else Cb) k)
              ((\<lambda>k. if k = 1 then Ra else Rb) k)" for k
  proof (cases "k = 1")
    case True thus ?thesis using cha by simp
  next
    case False thus ?thesis using chb by simp
  qed
  have nd: "gcsim grin_of (ginP (\<lambda>k. length (?fam k))) (length (?fam 1))
              (gunion_op_c (\<lambda>_. []) ?fam Map.empty) (union_op_r (\<lambda>_. {}) ?fam Map.empty)"
  proof (rule gunion_op_c_csim)
    show "\<And>k. claimd ((\<lambda>_. []) k) = (\<lambda>_. {}) k" by simp
    show "set (?fam 2) \<subseteq> set (?fam 1)" using fveq by simp
    show "distinct (?fam 1)" by simp
    show "distinct (?fam 2)" by simp
    show "tpure (length (?fam 1)) ((\<lambda>_. []) 1)" by (simp add: tpure_empty)
    show "\<And>m. ginP (\<lambda>k. length (?fam k)) m
            \<Longrightarrow> (case m of GrAdv k c \<Rightarrow> tpure (length (?fam k)) c | _ \<Rightarrow> True)"
      by (rule ginP_Pex)
  qed
  have main: "gcsim gpin_of PP (length (?fam 1))
                (gcomp_op_c (\<lambda>k. if k = 1 then Ca else Cb) (gunion_op_c (\<lambda>_. []) ?fam Map.empty))
                (comp_op_r (\<lambda>k. if k = 1 then Ra else Rb) (union_op_r (\<lambda>_. {}) ?fam Map.empty))"
    by (rule gcomp_op_c_sim_2[OF ch nd])
  have absb: "sane_union (fv_tra \<alpha>) (fv_tra \<beta>) = fv_tra \<alpha>"
    using fveq by (intro sane_union_absorb) auto
  have fvU: "fv_tra (Union \<alpha> \<beta>) = fv_tra \<alpha>"
    using absb unfolding fv_tra_def by simp
  show ?thesis unfolding fvU using main by simp
qed

lemma gbuild_c_Join:
  assumes cha: "gcsim gpin_of PP (length (fv_tra \<alpha>)) Ca Ra"
      and chb: "gcsim gpin_of PP (length (fv_tra \<beta>)) Cb Rb"
  shows "gcsim gpin_of PP (length (fv_tra (Join \<alpha> \<beta>)))
           (gcomp_op_c (\<lambda>k. if k = 1 then Ca else Cb)
              (gjoin_op_c (\<lambda>_. []) (\<lambda>k. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>) (\<lambda>_. Map.empty)))
           (comp_op_r (\<lambda>k. if k = 1 then Ra else Rb)
              (join_op_r (\<lambda>_. {}) (\<lambda>k. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>) (\<lambda>_. Map.empty)))"
proof -
  let ?fam = "\<lambda>k :: 2. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>"
  have ch: "gcsim gpin_of PP (length (?fam k)) ((\<lambda>k. if k = 1 then Ca else Cb) k)
              ((\<lambda>k. if k = 1 then Ra else Rb) k)" for k
  proof (cases "k = 1")
    case True thus ?thesis using cha by simp
  next
    case False thus ?thesis using chb by simp
  qed
  have nd: "gcsim grin_of (ginP (\<lambda>k. length (?fam k))) (length (sane_union (?fam 1) (?fam 2)))
              (gjoin_op_c (\<lambda>_. []) ?fam (\<lambda>_. Map.empty))
              (join_op_r (\<lambda>_. {}) ?fam (\<lambda>_. Map.empty))"
  proof (rule gjoin_op_c_csim)
    show "\<And>k. claimd ((\<lambda>_. []) k) = (\<lambda>_. {}) k" by simp
    show "distinct (?fam 1)" by simp
    show "distinct (?fam 2)" by simp
    show "tpure (length (?fam 1)) ((\<lambda>_. []) 1)" by (simp add: tpure_empty)
    show "tpure (length (?fam 2)) ((\<lambda>_. []) 2)" by (simp add: tpure_empty)
    show "\<And>m. ginP (\<lambda>k. length (?fam k)) m
            \<Longrightarrow> (case m of GrAdv k c \<Rightarrow> tpure (length (?fam k)) c | _ \<Rightarrow> True)"
      by (rule ginP_Pex)
  qed
  have main: "gcsim gpin_of PP (length (sane_union (?fam 1) (?fam 2)))
                (gcomp_op_c (\<lambda>k. if k = 1 then Ca else Cb)
                   (gjoin_op_c (\<lambda>_. []) ?fam (\<lambda>_. Map.empty)))
                (comp_op_r (\<lambda>k. if k = 1 then Ra else Rb)
                   (join_op_r (\<lambda>_. {}) ?fam (\<lambda>_. Map.empty)))"
    by (rule gcomp_op_c_sim_2[OF ch nd])
  have fvJ: "fv_tra (Join \<alpha> \<beta>) = sane_union (fv_tra \<alpha>) (fv_tra \<beta>)"
    unfolding fv_tra_def by simp
  show ?thesis unfolding fvJ using main by simp
qed

lemma gbuild_c_AntiJoin:
  assumes fvsub: "FV_tra \<beta> \<subseteq> FV_tra \<alpha>"
      and cha: "gcsim gpin_of PP (length (fv_tra \<alpha>)) Ca Ra"
      and chb: "gcsim gpin_of PP (length (fv_tra \<beta>)) Cb Rb"
  shows "gcsim gpin_of PP (length (fv_tra (AntiJoin \<alpha> \<beta>)))
           (gcomp_op_c (\<lambda>k. if k = 1 then Ca else Cb)
              (if atomic_tra \<beta>
               then gantijoin_atom_op_c (\<lambda>_. []) (\<lambda>k. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>) []
                      (\<lambda>_. Map.empty)
               else gantijoin_op_c (\<lambda>_. []) (\<lambda>k. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>)
                      (\<lambda>_. Map.empty)))
           (comp_op_r (\<lambda>k. if k = 1 then Ra else Rb)
              (if atomic_tra \<beta>
               then antijoin_atom_op_r (length (fv_tra \<alpha>)) (\<lambda>_. {})
                      (perm_tuple (fv_tra \<alpha>) (fv_tra \<beta>)) {} (\<lambda>_. Map.empty)
               else antijoin_op_r (\<lambda>_. {}) (perm_tuple (fv_tra \<alpha>) (fv_tra \<beta>))
                      (\<lambda>_. Map.empty)))"
proof -
  let ?fam = "\<lambda>k :: 2. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>"
  have ch: "gcsim gpin_of PP (length (?fam k)) ((\<lambda>k. if k = 1 then Ca else Cb) k)
              ((\<lambda>k. if k = 1 then Ra else Rb) k)" for k
  proof (cases "k = 1")
    case True thus ?thesis using cha by simp
  next
    case False thus ?thesis using chb by simp
  qed
  have absb: "sane_union (fv_tra \<alpha>) (fv_tra \<beta>) = fv_tra \<alpha>"
    using fvsub by (intro sane_union_absorb) auto
  have fvA: "fv_tra (AntiJoin \<alpha> \<beta>) = fv_tra \<alpha>"
    using absb unfolding fv_tra_def by simp
  show ?thesis
  proof (cases "atomic_tra \<beta>")
    case True
    have nd: "gcsim grin_of (ginP (\<lambda>k. length (?fam k))) (length (?fam 1))
                (gantijoin_atom_op_c (\<lambda>_. []) ?fam [] (\<lambda>_. Map.empty))
                (antijoin_atom_op_r (length (?fam 1)) (\<lambda>_. {})
                   (perm_tuple (?fam 1) (?fam 2)) (set ([] :: (event_data list \<times> nat) list))
                   (\<lambda>_. Map.empty))"
    proof (rule gantijoin_atom_op_c_csim)
      show "\<And>k. claimd ((\<lambda>_. []) k) = (\<lambda>_. {}) k" by simp
      show "set (?fam 2) \<subseteq> set (?fam 1)" using fvsub by simp
      show "distinct (?fam 1)" by simp
      show "distinct (?fam 2)" by simp
      show "tpure (length (?fam 1)) ((\<lambda>_. []) 1)" by (simp add: tpure_empty)
      show "finite (dom (((\<lambda>_. Map.empty) :: 2 \<Rightarrow> (tp \<rightharpoonup> event_data list list)) (1::2)))"
        by simp
      show "\<And>m. ginP (\<lambda>k. length (?fam k)) m
              \<Longrightarrow> (case m of GrAdv k c \<Rightarrow> tpure (length (?fam k)) c | _ \<Rightarrow> True)"
        by (rule ginP_Pex)
    qed
    have main: "gcsim gpin_of PP (length (?fam 1))
                  (gcomp_op_c (\<lambda>k. if k = 1 then Ca else Cb)
                     (gantijoin_atom_op_c (\<lambda>_. []) ?fam [] (\<lambda>_. Map.empty)))
                  (comp_op_r (\<lambda>k. if k = 1 then Ra else Rb)
                     (antijoin_atom_op_r (length (?fam 1)) (\<lambda>_. {})
                        (perm_tuple (?fam 1) (?fam 2)) (set ([] :: (event_data list \<times> nat) list))
                        (\<lambda>_. Map.empty)))"
      by (rule gcomp_op_c_sim_2[OF ch nd])
    show ?thesis unfolding fvA using main True by simp
  next
    case False
    have nd: "gcsim grin_of (ginP (\<lambda>k. length (?fam k))) (length (?fam 1))
                (gantijoin_op_c (\<lambda>_. []) ?fam (\<lambda>_. Map.empty))
                (antijoin_op_r (\<lambda>_. {}) (perm_tuple (?fam 1) (?fam 2)) (\<lambda>_. Map.empty))"
    proof (rule gantijoin_op_c_csim)
      show "\<And>k. claimd ((\<lambda>_. []) k) = (\<lambda>_. {}) k" by simp
      show "set (?fam 2) \<subseteq> set (?fam 1)" using fvsub by simp
      show "distinct (?fam 1)" by simp
      show "distinct (?fam 2)" by simp
      show "tpure (length (?fam 1)) ((\<lambda>_. []) 1)" by (simp add: tpure_empty)
      show "finite (dom (((\<lambda>_. Map.empty) :: 2 \<Rightarrow> (tp \<rightharpoonup> event_data list list)) (1::2)))"
        by simp
      show "\<And>m. ginP (\<lambda>k. length (?fam k)) m
              \<Longrightarrow> (case m of GrAdv k c \<Rightarrow> tpure (length (?fam k)) c | _ \<Rightarrow> True)"
        by (rule ginP_Pex)
    qed
    have main: "gcsim gpin_of PP (length (?fam 1))
                  (gcomp_op_c (\<lambda>k. if k = 1 then Ca else Cb)
                     (gantijoin_op_c (\<lambda>_. []) ?fam (\<lambda>_. Map.empty)))
                  (comp_op_r (\<lambda>k. if k = 1 then Ra else Rb)
                     (antijoin_op_r (\<lambda>_. {}) (perm_tuple (?fam 1) (?fam 2)) (\<lambda>_. Map.empty)))"
      by (rule gcomp_op_c_sim_2[OF ch nd])
    show ?thesis unfolding fvA using main False by simp
  qed
qed


lemma gbuild_c_Since:
  assumes fvsub: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>"
      and cha: "gcsim gpin_of PP (length (fv_tra \<alpha>)) Ca Ra"
      and chb: "gcsim gpin_of PP (length (fv_tra \<beta>)) Cb Rb"
  shows "gcsim gpin_of PP (length (fv_tra (Since \<alpha> I \<beta>)))
           (gcomp_op_c (\<lambda>k. if k = 1 then Ca else Cb)
              (grelayout_op_c (fv_tra \<beta>) (fv_tra (Since \<alpha> I \<beta>))
                (gsince_op_c (fv_tra \<alpha>) (fv_tra \<beta>) I [InfInterval 0 0] [] [] [] [])))
           (comp_op_r (\<lambda>k. if k = 1 then Ra else Rb)
              (relayout_op (perm_tuple (fv_tra \<beta>) (fv_tra (Since \<alpha> I \<beta>)))
                (since_op_r (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (card (FV_tra \<beta>))
                   [InfInterval 0 0] {} {} [] [])))"
proof -
  let ?fam = "\<lambda>k :: 2. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>"
  have ch: "gcsim gpin_of PP (length (?fam k)) ((\<lambda>k. if k = 1 then Ca else Cb) k)
              ((\<lambda>k. if k = 1 then Ra else Rb) k)" for k
  proof (cases "k = 1")
    case True thus ?thesis using cha by simp
  next
    case False thus ?thesis using chb by simp
  qed
  have st: "gcsim grin_of (ginP (\<lambda>k. length (?fam k))) (length (fv_tra \<beta>))
              (gsince_op_c (fv_tra \<alpha>) (fv_tra \<beta>) I [InfInterval 0 0] [] [] [] [])
              (since_op_r (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (length (fv_tra \<beta>))
                 [InfInterval 0 0] {} {} [] [])"
    by (rule gsince_op_c_csim[OF claimd_Nil claimd_Nil fvsub distinct_fv_tra distinct_fv_tra])
  have seteq: "set (fv_tra \<beta>) = set (fv_tra (Since \<alpha> I \<beta>))"
    unfolding fv_tra_def using fvsub by (auto simp: set_sane_union fv_tra_def)
  have rl: "gcsim grin_of (ginP (\<lambda>k. length (?fam k))) (length (fv_tra (Since \<alpha> I \<beta>)))
              (grelayout_op_c (fv_tra \<beta>) (fv_tra (Since \<alpha> I \<beta>))
                (gsince_op_c (fv_tra \<alpha>) (fv_tra \<beta>) I [InfInterval 0 0] [] [] [] []))
              (relayout_op (perm_tuple (fv_tra \<beta>) (fv_tra (Since \<alpha> I \<beta>)))
                (since_op_r (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (length (fv_tra \<beta>))
                   [InfInterval 0 0] {} {} [] []))"
    by (rule grelayout_op_c_sim[OF seteq distinct_fv_tra distinct_fv_tra st])
  show ?thesis unfolding card_FV_len by (rule gcomp_op_c_sim_2[OF ch rl])
qed

lemma gbuild_c_Until:
  assumes fvsub: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>"
      and cha: "gcsim gpin_of PP (length (fv_tra \<alpha>)) Ca Ra"
      and chb: "gcsim gpin_of PP (length (fv_tra \<beta>)) Cb Rb"
  shows "gcsim gpin_of PP (length (fv_tra (Until \<alpha> I \<beta>)))
           (gcomp_op_c (\<lambda>k. if k = 1 then Ca else Cb)
              (grelayout_op_c (fv_tra \<beta>) (fv_tra (Until \<alpha> I \<beta>))
                (guntil_op_c (fv_tra \<alpha>) (fv_tra \<beta>) I [InfInterval 0 0] [] [] [] [])))
           (comp_op_r (\<lambda>k. if k = 1 then Ra else Rb)
              (relayout_op (perm_tuple (fv_tra \<beta>) (fv_tra (Until \<alpha> I \<beta>)))
                (until_op_r (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (card (FV_tra \<beta>))
                   [InfInterval 0 0] {} {} [] [])))"
proof -
  let ?fam = "\<lambda>k :: 2. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>"
  have ch: "gcsim gpin_of PP (length (?fam k)) ((\<lambda>k. if k = 1 then Ca else Cb) k)
              ((\<lambda>k. if k = 1 then Ra else Rb) k)" for k
  proof (cases "k = 1")
    case True thus ?thesis using cha by simp
  next
    case False thus ?thesis using chb by simp
  qed
  have st: "gcsim grin_of (ginP (\<lambda>k. length (?fam k))) (length (fv_tra \<beta>))
              (guntil_op_c (fv_tra \<alpha>) (fv_tra \<beta>) I [InfInterval 0 0] [] [] [] [])
              (until_op_r (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (length (fv_tra \<beta>))
                 [InfInterval 0 0] {} {} [] [])"
    by (rule guntil_op_c_csim[OF claimd_Nil claimd_Nil fvsub distinct_fv_tra distinct_fv_tra])
  have seteq: "set (fv_tra \<beta>) = set (fv_tra (Until \<alpha> I \<beta>))"
    unfolding fv_tra_def using fvsub by (auto simp: set_sane_union fv_tra_def)
  have rl: "gcsim grin_of (ginP (\<lambda>k. length (?fam k))) (length (fv_tra (Until \<alpha> I \<beta>)))
              (grelayout_op_c (fv_tra \<beta>) (fv_tra (Until \<alpha> I \<beta>))
                (guntil_op_c (fv_tra \<alpha>) (fv_tra \<beta>) I [InfInterval 0 0] [] [] [] []))
              (relayout_op (perm_tuple (fv_tra \<beta>) (fv_tra (Until \<alpha> I \<beta>)))
                (until_op_r (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (length (fv_tra \<beta>))
                   [InfInterval 0 0] {} {} [] []))"
    by (rule grelayout_op_c_sim[OF seteq distinct_fv_tra distinct_fv_tra st])
  show ?thesis unfolding card_FV_len by (rule gcomp_op_c_sim_2[OF ch rl])
qed

lemma gbuild_c_NegT:
  fixes NT :: tra
  assumes fvsub: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>"
      and seteq: "set (fv_tra \<beta>) = set (fv_tra NT)"
      and cha: "gcsim gpin_of PP (length (fv_tra \<alpha>)) Ca Ra"
      and chb: "gcsim gpin_of PP (length (fv_tra \<beta>)) Cb Rb"
  shows "gcsim gpin_of PP (length (fv_tra NT))
           (gcomp_op_c (\<lambda>k. if k = 1 then Ca else Cb)
              (grelayout_op_c (fv_tra \<beta>) (fv_tra NT)
                (gneg_op_c mode (fv_tra \<alpha>) (fv_tra \<beta>) I [InfInterval 0 0] [] [] [] [])))
           (comp_op_r (\<lambda>k. if k = 1 then Ra else Rb)
              (relayout_op (perm_tuple (fv_tra \<beta>) (fv_tra NT))
                (neg_op_r mode (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (card (FV_tra \<beta>))
                   [InfInterval 0 0] {} {} [] [])))"
proof -
  let ?fam = "\<lambda>k :: 2. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>"
  have ch: "gcsim gpin_of PP (length (?fam k)) ((\<lambda>k. if k = 1 then Ca else Cb) k)
              ((\<lambda>k. if k = 1 then Ra else Rb) k)" for k
  proof (cases "k = 1")
    case True thus ?thesis using cha by simp
  next
    case False thus ?thesis using chb by simp
  qed
  have st: "gcsim grin_of (ginP (\<lambda>k. length (?fam k))) (length (fv_tra \<beta>))
              (gneg_op_c mode (fv_tra \<alpha>) (fv_tra \<beta>) I [InfInterval 0 0] [] [] [] [])
              (neg_op_r mode (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (length (fv_tra \<beta>))
                 [InfInterval 0 0] {} {} [] [])"
    by (rule gneg_op_c_csim[OF claimd_Nil claimd_Nil fvsub distinct_fv_tra distinct_fv_tra])
  have rl: "gcsim grin_of (ginP (\<lambda>k. length (?fam k))) (length (fv_tra NT))
              (grelayout_op_c (fv_tra \<beta>) (fv_tra NT)
                (gneg_op_c mode (fv_tra \<alpha>) (fv_tra \<beta>) I [InfInterval 0 0] [] [] [] []))
              (relayout_op (perm_tuple (fv_tra \<beta>) (fv_tra NT))
                (neg_op_r mode (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (length (fv_tra \<beta>))
                   [InfInterval 0 0] {} {} [] []))"
    by (rule grelayout_op_c_sim[OF seteq distinct_fv_tra distinct_fv_tra st])
  show ?thesis unfolding card_FV_len by (rule gcomp_op_c_sim_2[OF ch rl])
qed

lemma gbuild_c_NegAtomT:
  fixes NT :: tra
  assumes fvsub: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>"
      and seteq: "set (fv_tra \<beta>) = set (fv_tra NT)"
      and cha: "gcsim gpin_of PP (length (fv_tra \<alpha>)) Ca Ra"
      and chb: "gcsim gpin_of PP (length (fv_tra \<beta>)) Cb Rb"
  shows "gcsim gpin_of PP (length (fv_tra NT))
           (gcomp_op_c (\<lambda>k. if k = 1 then Ca else Cb)
              (grelayout_op_c (fv_tra \<beta>) (fv_tra NT)
                (gneg_atom_op_c mode (fv_tra \<alpha>) (fv_tra \<beta>) I [InfInterval 0 0] [] [] [] [])))
           (comp_op_r (\<lambda>k. if k = 1 then Ra else Rb)
              (relayout_op (perm_tuple (fv_tra \<beta>) (fv_tra NT))
                (neg_atom_op_r mode (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (card (FV_tra \<beta>))
                   [InfInterval 0 0] {} {} [] [])))"
proof -
  let ?fam = "\<lambda>k :: 2. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>"
  have ch: "gcsim gpin_of PP (length (?fam k)) ((\<lambda>k. if k = 1 then Ca else Cb) k)
              ((\<lambda>k. if k = 1 then Ra else Rb) k)" for k
  proof (cases "k = 1")
    case True thus ?thesis using cha by simp
  next
    case False thus ?thesis using chb by simp
  qed
  have st: "gcsim grin_of (ginP (\<lambda>k. length (?fam k))) (length (fv_tra \<beta>))
              (gneg_atom_op_c mode (fv_tra \<alpha>) (fv_tra \<beta>) I [InfInterval 0 0] [] [] [] [])
              (neg_atom_op_r mode (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (length (fv_tra \<beta>))
                 [InfInterval 0 0] {} {} [] [])"
    by (rule gneg_atom_op_c_csim[OF claimd_Nil claimd_Nil fvsub
          distinct_fv_tra distinct_fv_tra])
  have rl: "gcsim grin_of (ginP (\<lambda>k. length (?fam k))) (length (fv_tra NT))
              (grelayout_op_c (fv_tra \<beta>) (fv_tra NT)
                (gneg_atom_op_c mode (fv_tra \<alpha>) (fv_tra \<beta>) I [InfInterval 0 0] [] [] [] []))
              (relayout_op (perm_tuple (fv_tra \<beta>) (fv_tra NT))
                (neg_atom_op_r mode (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (length (fv_tra \<beta>))
                   [InfInterval 0 0] {} {} [] []))"
    by (rule grelayout_op_c_sim[OF seteq distinct_fv_tra distinct_fv_tra st])
  show ?thesis unfolding card_FV_len by (rule gcomp_op_c_sim_2[OF ch rl])
qed

subsection \<open>The network simulation\<close>

theorem gbuild_c_csim:
  "wf_tra \<phi> \<Longrightarrow> gcsim gpin_of PP (length (fv_tra \<phi>)) (gbuild_c \<phi>) (build_r \<phi>)"
proof (induct \<phi>)
  case (Pred p ts)
  have wf: "\<forall>tm \<in> set ts. Formula.is_Const tm \<or> Formula.is_Var tm" using Pred by simp
  show ?case unfolding gbuild_c.simps build_r.simps
    by (rule gpred_op_c_csim[OF claimd_Nil wf])
next
  case (ExtendEq \<alpha> x t)
  have sub: "set (fv_tra \<alpha>) \<subseteq> set (fv_tra (ExtendEq \<alpha> x t))"
    unfolding fv_tra_def by (auto simp: set_sane_union)
  show ?case unfolding gbuild_c.simps build_r.simps
    by (rule gbuild_c_ExtendEq[OF sub ExtendEq.hyps]) (use ExtendEq.prems in simp)
next
  case (FilterEq \<alpha> neg t1 t2)
  have wft1: "Formula.fv_trm t1 \<subseteq> FV_tra \<alpha>" and wft2: "Formula.fv_trm t2 \<subseteq> FV_tra \<alpha>"
    using FilterEq.prems by auto
  show ?case unfolding gbuild_c.simps build_r.simps
    by (rule gbuild_c_FilterEq[OF wft1 wft2 FilterEq.hyps]) (use FilterEq.prems in simp)
next
  case (Equality t1 t2)
  show ?case unfolding gbuild_c.simps build_r.simps by (rule gequality_op_c_csim)
next
  case (Union \<alpha> \<beta>)
  show ?case unfolding gbuild_c.simps build_r.simps
    by (rule gbuild_c_Union[OF _ Union.hyps(1) Union.hyps(2)])
       (use Union.prems in auto)
next
  case (Join \<alpha> \<beta>)
  show ?case unfolding gbuild_c.simps build_r.simps
    by (rule gbuild_c_Join[OF Join.hyps(1) Join.hyps(2)]) (use Join.prems in auto)
next
  case (AntiJoin \<alpha> \<beta>)
  show ?case unfolding gbuild_c.simps build_r.simps
    by (rule gbuild_c_AntiJoin[OF _ AntiJoin.hyps(1) AntiJoin.hyps(2)])
       (use AntiJoin.prems in auto)
next
  case (Exists \<alpha>)
  show ?case unfolding gbuild_c.simps build_r.simps
    by (rule gbuild_c_Exists[OF Exists.hyps]) (use Exists.prems in simp)
next
  case (Next I \<beta>)
  show ?case unfolding gbuild_c.simps build_r.simps
    by (rule gbuild_c_Next[OF Next.hyps]) (use Next.prems in simp)
next
  case (Prev I \<beta>)
  show ?case unfolding gbuild_c.simps build_r.simps
    by (rule gbuild_c_Prev[OF Prev.hyps]) (use Prev.prems in simp)
next
  case (Since \<alpha> I \<beta>)
  show ?case unfolding gbuild_c.simps build_r.simps
    by (rule gbuild_c_Since[OF _ Since.hyps(1) Since.hyps(2)]) (use Since.prems in auto)
next
  case (Until \<alpha> I \<beta>)
  show ?case unfolding gbuild_c.simps build_r.simps
    by (rule gbuild_c_Until[OF _ Until.hyps(1) Until.hyps(2)]) (use Until.prems in auto)
next
  case (NegSince \<alpha> I \<beta>)
  have fvsub: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>" using NegSince.prems by simp
  have seteq: "set (fv_tra \<beta>) = set (fv_tra (NegSince \<alpha> I \<beta>))"
    unfolding fv_tra_def using fvsub by (auto simp: set_sane_union fv_tra_def)
  have cha: "gcsim gpin_of PP (length (fv_tra \<alpha>)) (gbuild_c \<alpha>) (build_r \<alpha>)"
    using NegSince.hyps(1) NegSince.prems by simp
  have chb: "gcsim gpin_of PP (length (fv_tra \<beta>)) (gbuild_c \<beta>) (build_r \<beta>)"
    using NegSince.hyps(2) NegSince.prems by simp
  show ?case
  proof (cases "atomic_tra \<alpha>")
    case True
    show ?thesis unfolding gbuild_c.simps build_r.simps negsince_atom_op_r_def
      using gbuild_c_NegAtomT[OF fvsub seteq cha chb] True by simp
  next
    case False
    show ?thesis unfolding gbuild_c.simps build_r.simps negsince_op_r_def
      using gbuild_c_NegT[OF fvsub seteq cha chb] False by simp
  qed
next
  case (NegUntil \<alpha> I \<beta>)
  have fvsub: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>" using NegUntil.prems by simp
  have seteq: "set (fv_tra \<beta>) = set (fv_tra (NegUntil \<alpha> I \<beta>))"
    unfolding fv_tra_def using fvsub by (auto simp: set_sane_union fv_tra_def)
  have cha: "gcsim gpin_of PP (length (fv_tra \<alpha>)) (gbuild_c \<alpha>) (build_r \<alpha>)"
    using NegUntil.hyps(1) NegUntil.prems by simp
  have chb: "gcsim gpin_of PP (length (fv_tra \<beta>)) (gbuild_c \<beta>) (build_r \<beta>)"
    using NegUntil.hyps(2) NegUntil.prems by simp
  show ?case
  proof (cases "atomic_tra \<alpha>")
    case True
    show ?thesis unfolding gbuild_c.simps build_r.simps neguntil_atom_op_r_def
      using gbuild_c_NegAtomT[OF fvsub seteq cha chb] True by simp
  next
    case False
    show ?thesis unfolding gbuild_c.simps build_r.simps neguntil_op_r_def
      using gbuild_c_NegT[OF fvsub seteq cha chb] False by simp
  qed
qed

subsection \<open>End-to-end correctness of the executable network\<close>

text \<open>Composing the simulation with the reference capstones: running the CLAIM network on any
  finite token list whose erasure drives the empty trace to @{term \<pi>} emits exactly the semantic
  verdict set at @{term \<pi>}, every emitted verdict is true of every complete trace the input
  embeds into, and every true verdict whose @{const RSS} condition holds is emitted.  The
  network's state is claims end to end, its messages are finite, and no hypothesis mentions the
  monitor beyond well-formedness of the formula.\<close>


corollary gmonitor_correct_build_c:
  assumes wf:  "wf_tra \<phi>"
      and leg: "extend_rts (map gpin_of ms) rempty = Some \<pi>"
      and run: "steps (gbuild_c \<phi>) ms = (out, M')"
  shows "{(v, i). GoVal i v \<in> set out} = rverdicts (RSS \<pi>) \<pi> \<phi>"
proof -
  obtain outr Mr where runr: "steps (build_r \<phi>) (map gpin_of ms) = (outr, Mr)" by fastforce
  have sim: "gcsim gpin_of (\<lambda>_. True) (length (fv_tra \<phi>)) (gbuild_c \<phi>) (build_r \<phi>)"
    by (rule gbuild_c_csim[OF wf])
  have er: "map grout_of out = outr"
    using gcsimD_out[OF sim, of ms] run runr by simp
  have vs: "{(v, i). GoVal i v \<in> set out} = {(v, i). routput.Val i v \<in> set outr}"
    unfolding er[symmetric] by (auto simp: GoVal_erase_mem)
  show ?thesis unfolding vs by (rule monitor_correct_build_r[OF wf leg runr])
qed

corollary gmonitor_sound_wrt_trace_build_c:
  assumes wf:  "wf_tra \<phi>"
      and leg: "extend_rts (map gpin_of ms) rempty = Some \<pi>"
      and run: "steps (gbuild_c \<phi>) ms = (out, M')"
      and emb: "rembed \<pi> \<sigma>"
      and o:   "GoVal i t \<in> set out"
      and v:   "\<forall>p < length (fv_tra \<phi>). v ! (fv_tra \<phi> ! p) = t ! p"
  shows "ooosat \<sigma> v i \<phi>"
proof -
  obtain outr Mr where runr: "steps (build_r \<phi>) (map gpin_of ms) = (outr, Mr)" by fastforce
  have sim: "gcsim gpin_of (\<lambda>_. True) (length (fv_tra \<phi>)) (gbuild_c \<phi>) (build_r \<phi>)"
    by (rule gbuild_c_csim[OF wf])
  have er: "map grout_of out = outr"
    using gcsimD_out[OF sim, of ms] run runr by simp
  have o': "routput.Val i t \<in> set outr"
    unfolding er[symmetric] using o by (simp add: GoVal_erase_mem)
  show ?thesis by (rule monitor_sound_wrt_trace_build_r[OF wf leg runr emb o' v])
qed

corollary gmonitor_complete_wrt_trace_build_c:
  assumes wf:  "wf_tra \<phi>"
      and leg: "extend_rts (map gpin_of ms) rempty = Some \<pi>"
      and run: "steps (gbuild_c \<phi>) ms = (out, M')"
      and emb: "rembed \<pi> \<sigma>"
      and cov: "(\<lambda>x. Some (v ! x), i) \<in> RSS \<pi> \<phi>"
      and sat: "ooosat \<sigma> v i \<phi>"
  shows "GoVal i (map (\<lambda>x. v ! x) (fv_tra \<phi>)) \<in> set out"
proof -
  obtain outr Mr where runr: "steps (build_r \<phi>) (map gpin_of ms) = (outr, Mr)" by fastforce
  have sim: "gcsim gpin_of (\<lambda>_. True) (length (fv_tra \<phi>)) (gbuild_c \<phi>) (build_r \<phi>)"
    by (rule gbuild_c_csim[OF wf])
  have er: "map grout_of out = outr"
    using gcsimD_out[OF sim, of ms] run runr by simp
  have "routput.Val i (map (\<lambda>x. v ! x) (fv_tra \<phi>)) \<in> set outr"
    by (rule monitor_complete_wrt_trace_build_r[OF wf leg runr emb cov sat])
  thus ?thesis unfolding er[symmetric] by (simp add: GoVal_erase_mem)
qed
end

section \<open>The tuple instance speaks the generic types\<close>

text \<open>Nothing is assumed about @{typ asel} here beyond its being an instance, which is the point:
  these are the concrete erasures of the existing development, recovered from the generic ones.\<close>

lemma TA_grout_GoAdv: "TA.grout_of (GoAdv c) = routput.Adv (A.claimd c)"
  by simp

lemma TA_grin_GrAdv: "TA.grin_of (GrAdv k c) = rinput.Adv k (A.claimd c)"
  by simp

lemma TA_gpin_GAdv: "TA.gpin_of (GAdv c) = rpin.Adv (TA.gfclaimd c)"
  by simp

text \<open>And the generic fact denotation is the concrete one, once the name selector and the tuple
  selector are read off.\<close>

lemma TA_gfdenot: "TA.gfdenot (GFSel ns s) = fdenot (FSel ns s)"
  by simp

section \<open>What an instance receives\<close>

text \<open>The claim the interface makes is that discharging its laws yields the monitor, not a
  starting point for one.  That claim is checked here at the tuple selectors: the same policies,
  the same input tokens, and the same verdicts as the shipped network, obtained by instantiating
  and nothing else.\<close>

primrec gfsel_inj :: "fsel \<Rightarrow> asel gfsel" where
  "gfsel_inj (FSel ns as) = GFSel ns as"

lemma TA_gfdenot_inj: "TA.gfdenot (gfsel_inj s) = fdenot s"
  by (cases s) simp

primrec gpin_inj :: "cpin \<Rightarrow> asel gcpin" where
  "gpin_inj (CVal p i v) = GVal p i v"
| "gpin_inj (CAdv c) = GAdv (map (\<lambda>p. (gfsel_inj (fst p), snd p)) c)"
| "gpin_inj (CTS i t) = GTS i t"

lemma TA_gfclaimd_inj:
  "TA.gfclaimd (map (\<lambda>p. (gfsel_inj (fst p), snd p)) c) = F.claimd c"
  by (auto simp: TA.gfclaimd_def F.claimd_def TA_gfdenot_inj)

lemma TA_gpin_of_inj: "TA.gpin_of (gpin_inj x) = pin_of x"
  by (cases x) (simp_all add: TA_gfclaimd_inj)

text \<open>The generic capstone, instantiated.  This is the theorem a new settledness language buys
  by discharging the seven laws.\<close>

theorem instance_monitor_correct:
  assumes wf:  "wf_tra \<phi>"
      and leg: "extend_rts (map pin_of ms) rempty = Some \<pi>"
      and run: "steps (TA.gbuild_c \<phi>) (map gpin_inj ms) = (out, M')"
  shows "{(v, i). GoVal i v \<in> set out} = rverdicts (RSS \<pi>) \<pi> \<phi>"
proof -
  have e: "map (TA.gpin_of \<circ> gpin_inj) ms = map pin_of ms"
    by (simp add: TA_gpin_of_inj comp_def)
  show ?thesis
    by (rule TA.gmonitor_correct_build_c[OF wf _ run]) (simp add: e leg)
qed

text \<open>And the instance is not merely correct in isolation: on the same policy and the same
  tokens it emits the same verdicts as the network the tool ships, which is what makes the
  generic layer a replacement rather than a parallel development.\<close>

corollary instance_agrees_with_build_c:
  assumes wf:  "wf_tra \<phi>"
      and leg: "extend_rts (map pin_of ms) rempty = Some \<pi>"
      and rg:  "steps (TA.gbuild_c \<phi>) (map gpin_inj ms) = (outg, Mg)"
      and rc:  "steps (build_c \<phi>) ms = (outc, Mc)"
  shows "{(v, i). GoVal i v \<in> set outg} = {(v, i). CoVal i v \<in> set outc}"
  unfolding instance_monitor_correct[OF wf leg rg] monitor_correct_build_c[OF wf leg rc] ..


end
