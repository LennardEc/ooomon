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

end
