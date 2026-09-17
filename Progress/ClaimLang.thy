theory ClaimLang
  imports AdequacyRefined RefinedTruth
begin

section \<open>A finitely representable claim language\<close>

text \<open>ONE claim language, parameterised by a complement-closed SELECTOR algebra over the key type.
  The input layer and the node layer differ only in that key: the input speaks of FACTS,
  @{typ "Formula.name \<times> event_data list"}, while a node speaks of tuples over its own free
  variables.  Everything else, the stripe structure, the time-point regions, the denotation and the
  closure results, is shared and proved once.

  Three dimensions are wildcardable, and each because its type is infinite: @{typ Formula.name} is
  @{typ String.literal}, @{typ event_data} is infinite, and a completed time-point quantifies over
  facts of EVERY arity, which a fixed-width tuple cannot do.  Each dimension is closed under
  complement, because @{const rvalid_pin} admits a settledness payload only when it is DISJOINT
  from what is already settled, so every payload is a difference of claims.\<close>

subsection \<open>Time-point regions\<close>

text \<open>A contiguous prefix, the compaction floor, plus finitely many intervals above it.  The floor
  is the O(1) high-water mark; the intervals carry the sparsity that out-of-order arrival opens and
  that a floor alone cannot express.  Selectors are prefixed to avoid HOL's infix @{const hull}.\<close>

datatype region = Region (rhull: nat) (rgaps: "(nat \<times> nat) list")

text \<open>The hull is an efficiency device, not a separate dimension.  Writing it as one interval and
  DEFINING the denotation through the interval view removes every special case, so the operations
  below are plain interval arithmetic and no proof has to bridge two shapes.\<close>

definition ivl_set :: "nat \<times> nat \<Rightarrow> nat set" where
  "ivl_set p = {fst p .. snd p}"

definition ivls_set :: "(nat \<times> nat) list \<Rightarrow> nat set" where
  "ivls_set gs = (\<Union>p \<in> set gs. ivl_set p)"

definition reg_ivls :: "region \<Rightarrow> (nat \<times> nat) list" where
  "reg_ivls R = (if rhull R = 0 then [] else [(0, rhull R - 1)]) @ rgaps R"

definition rdenot :: "region \<Rightarrow> nat set" where
  "rdenot R = ivls_set (reg_ivls R)"

lemma ivls_set_Nil [simp]: "ivls_set [] = {}"
  by (simp add: ivls_set_def)

lemma ivls_set_append [simp]: "ivls_set (gs @ hs) = ivls_set gs \<union> ivls_set hs"
  by (auto simp: ivls_set_def)

lemma ivls_set_Cons [simp]: "ivls_set (p # gs) = ivl_set p \<union> ivls_set gs"
  by (auto simp: ivls_set_def)

lemma reg_ivls_Region0 [simp]: "reg_ivls (Region 0 gs) = gs"
  by (simp add: reg_ivls_def)

lemma rdenot_ivls: "rdenot R = ivls_set (reg_ivls R)"
  by (simp add: rdenot_def)

lemma rdenot_alt:
  "rdenot R = {0 ..< rhull R} \<union> {i. \<exists>p \<in> set (rgaps R). fst p \<le> i \<and> i \<le> snd p}"
proof (intro set_eqI iffI)
  fix x assume "x \<in> rdenot R"
  then obtain p where p: "p \<in> set (reg_ivls R)" and x: "fst p \<le> x" "x \<le> snd p"
    unfolding rdenot_def ivls_set_def ivl_set_def by auto
  show "x \<in> {0 ..< rhull R} \<union> {i. \<exists>p \<in> set (rgaps R). fst p \<le> i \<and> i \<le> snd p}"
    using p x unfolding reg_ivls_def by (auto split: if_splits)
next
  fix x assume "x \<in> {0 ..< rhull R} \<union> {i. \<exists>p \<in> set (rgaps R). fst p \<le> i \<and> i \<le> snd p}"
  thus "x \<in> rdenot R"
    unfolding rdenot_def ivls_set_def ivl_set_def reg_ivls_def by (auto split: if_splits)
qed

lemma rdenot_hull: "i < rhull R \<Longrightarrow> i \<in> rdenot R"
  by (auto simp: rdenot_alt)

lemma rdenot_point [simp]: "rdenot (Region 0 [(i, i)]) = {i}"
  by (simp add: rdenot_def reg_ivls_def ivl_set_def)

lemma rdenot_prefix [simp]: "rdenot (Region n []) = {0 ..< n}"
  by (auto simp: rdenot_def reg_ivls_def ivl_set_def)

subsubsection \<open>The region algebra\<close>

text \<open>Union needs no interval work: the hulls merge by @{const max} and the gaps append.\<close>

definition region_union :: "region \<Rightarrow> region \<Rightarrow> region" where
  "region_union R S = Region (max (rhull R) (rhull S)) (rgaps R @ rgaps S)"

lemma region_union_correct: "rdenot (region_union R S) = rdenot R \<union> rdenot S"
  by (auto simp: rdenot_alt region_union_def)

text \<open>Intersection is pairwise, and two intervals meet in a single interval.\<close>

definition ivls_inter :: "(nat \<times> nat) list \<Rightarrow> (nat \<times> nat) list \<Rightarrow> (nat \<times> nat) list" where
  "ivls_inter gs hs =
     concat (map (\<lambda>p. map (\<lambda>q. (max (fst p) (fst q), min (snd p) (snd q))) hs) gs)"

lemma ivls_inter_correct: "ivls_set (ivls_inter gs hs) = ivls_set gs \<inter> ivls_set hs"
proof (intro set_eqI iffI)
  fix x assume "x \<in> ivls_set (ivls_inter gs hs)"
  then obtain p q where pq: "p \<in> set gs" "q \<in> set hs"
    and x: "x \<in> ivl_set (max (fst p) (fst q), min (snd p) (snd q))"
    unfolding ivls_set_def ivls_inter_def by auto
  from x have "x \<in> ivl_set p" and "x \<in> ivl_set q" unfolding ivl_set_def by auto
  thus "x \<in> ivls_set gs \<inter> ivls_set hs" using pq unfolding ivls_set_def by auto
next
  fix x assume "x \<in> ivls_set gs \<inter> ivls_set hs"
  then obtain p q where p: "p \<in> set gs" "x \<in> ivl_set p"
    and q: "q \<in> set hs" "x \<in> ivl_set q" unfolding ivls_set_def by auto
  have "x \<in> ivl_set (max (fst p) (fst q), min (snd p) (snd q))"
    using p q unfolding ivl_set_def by auto
  thus "x \<in> ivls_set (ivls_inter gs hs)"
    using p q unfolding ivls_set_def ivls_inter_def by auto
qed

definition region_inter :: "region \<Rightarrow> region \<Rightarrow> region" where
  "region_inter R S = Region 0 (ivls_inter (reg_ivls R) (reg_ivls S))"

lemma region_inter_correct: "rdenot (region_inter R S) = rdenot R \<inter> rdenot S"
  by (simp add: region_inter_def rdenot_def ivls_inter_correct)

text \<open>The two shifts the @{const Next} and @{const Prev} clauses need.  Shifting up cannot remain
  a hull, so both go through the interval view.  Shifting down needs the guard at
  @{term "snd p = 0"}, where the interval must COLLAPSE rather than wrap under nat subtraction.\<close>

lemma ivl_set_up: "ivl_set (Suc (fst p), Suc (snd p)) = Suc ` ivl_set p"
proof (intro set_eqI iffI)
  fix x assume "x \<in> ivl_set (Suc (fst p), Suc (snd p))"
  hence b: "Suc (fst p) \<le> x" "x \<le> Suc (snd p)" by (auto simp: ivl_set_def)
  then obtain y where xy: "x = Suc y" by (cases x) auto
  thus "x \<in> Suc ` ivl_set p" using b unfolding ivl_set_def by auto
next
  fix x assume "x \<in> Suc ` ivl_set p"
  thus "x \<in> ivl_set (Suc (fst p), Suc (snd p))" unfolding ivl_set_def by auto
qed

definition region_up :: "region \<Rightarrow> region" where
  "region_up R = Region 0 (map (\<lambda>p. (Suc (fst p), Suc (snd p))) (reg_ivls R))"

lemma ivls_set_up: "ivls_set (map (\<lambda>p. (Suc (fst p), Suc (snd p))) gs) = Suc ` ivls_set gs"
  by (induct gs) (auto simp: ivl_set_up)

lemma region_up_correct: "rdenot (region_up R) = Suc ` rdenot R"
  by (simp add: region_up_def rdenot_def ivls_set_up)

definition region_down :: "region \<Rightarrow> region" where
  "region_down R =
     Region 0 (concat (map (\<lambda>p. if snd p = 0 then [] else [(fst p - 1, snd p - 1)])
                           (reg_ivls R)))"

lemma ivls_set_down:
  "ivls_set (concat (map (\<lambda>p. if snd p = 0 then [] else [(fst p - 1, snd p - 1)]) gs))
     = {i. Suc i \<in> ivls_set gs}"
  by (induct gs) (auto simp: ivl_set_def)

lemma region_down_correct: "rdenot (region_down R) = {i. Suc i \<in> rdenot R}"
  by (simp add: region_down_def rdenot_def ivls_set_down)

text \<open>Complement is BOUNDED, and must be: the complement of a finite region is cofinal in
  @{typ nat}, which no finite interval list denotes.  That is not a gap in the representation but
  the protocol showing through, since @{const rvalid_pin} admits a payload only below
  @{const rlength}, so every claim a source may make is bounded.  An unbounded tail on
  @{typ region} is exactly the datatype change a finality notion would need.\<close>

definition region_compl_upto :: "nat \<Rightarrow> region \<Rightarrow> region" where
  "region_compl_upto N R = Region 0 (map (\<lambda>i. (i, i)) (filter (\<lambda>i. i \<notin> rdenot R) [0 ..< N]))"

lemma region_compl_upto_correct: "rdenot (region_compl_upto N R) = {0 ..< N} - rdenot R"
  by (auto simp: region_compl_upto_def rdenot_def ivls_set_def ivl_set_def)

subsection \<open>The selector algebra\<close>

text \<open>A selector denotes a set of keys and has a complement expressible as a FINITE UNION of
  selectors.  That is the only property the claim layer needs, and it is what makes claims closed
  under difference.\<close>

locale selector =
  fixes sdenot :: "'s \<Rightarrow> 'k set"
    and scompl :: "'s \<Rightarrow> 's list"
  assumes scompl_correct: "- sdenot s = (\<Union>t \<in> set (scompl s). sdenot t)"
begin

definition claimd :: "('s \<times> region) list \<Rightarrow> ('k \<times> nat) set" where
  "claimd c = {(x, i). \<exists>p \<in> set c. x \<in> sdenot (fst p) \<and> i \<in> rdenot (snd p)}"

lemma claimd_Nil [simp]: "claimd [] = {}"
  by (simp add: claimd_def)

lemma claimd_append: "claimd (c @ d) = claimd c \<union> claimd d"
  by (auto simp: claimd_def)

lemma claimd_stripe: "claimd [(s, R)] = sdenot s \<times> rdenot R"
  by (auto simp: claimd_def)

lemma claimd_mono: "set c \<subseteq> set d \<Longrightarrow> claimd c \<subseteq> claimd d"
  by (auto simp: claimd_def)

text \<open>The complement of one stripe, as a claim: everything outside the selector over the whole
  region, together with the selector itself outside the region.  This is what the delta discipline
  needs, and it is available at every instantiation because the selector algebra is closed.\<close>

lemma claimd_stripe_compl:
  "claimd (map (\<lambda>t. (t, R)) (scompl s)) = (- sdenot s) \<times> rdenot R"
  by (auto simp: claimd_def scompl_correct)

end

subsection \<open>Column selectors over values\<close>

datatype csel = CAny | CIs event_data | CNot "event_data list"

primrec cdenot :: "csel \<Rightarrow> event_data set" where
  "cdenot CAny = UNIV"
| "cdenot (CIs c) = {c}"
| "cdenot (CNot cs) = - set cs"

primrec csel_compl :: "csel \<Rightarrow> csel list" where
  "csel_compl CAny = []"
| "csel_compl (CIs c) = [CNot [c]]"
| "csel_compl (CNot cs) = map CIs cs"

lemma csel_compl_correct: "- cdenot s = (\<Union>t \<in> set (csel_compl s). cdenot t)"
  by (cases s) auto

interpretation C: selector cdenot csel_compl
  by unfold_locales (rule csel_compl_correct)

subsection \<open>Cells: products of column selectors\<close>

type_synonym cell = "csel list"

definition cell_match :: "cell \<Rightarrow> event_data list \<Rightarrow> bool" where
  "cell_match g t \<longleftrightarrow> length g = length t \<and> (\<forall>k < length t. t ! k \<in> cdenot (g ! k))"

abbreviation any_cell :: "nat \<Rightarrow> cell" where
  "any_cell n \<equiv> replicate n CAny"

lemma cell_match_any [simp]: "cell_match (any_cell n) t \<longleftrightarrow> length t = n"
  by (auto simp: cell_match_def)

lemma cell_match_concrete: "cell_match (map CIs u) t \<longleftrightarrow> t = u"
  by (auto simp: cell_match_def list_eq_iff_nth_eq)

lemma cell_match_key_slice:
  "cell_match (CIs k # any_cell m) u \<longleftrightarrow> length u = Suc m \<and> u ! 0 = k"
proof (intro iffI)
  assume a: "cell_match (CIs k # any_cell m) u"
  from a have len: "length u = Suc m" unfolding cell_match_def by simp
  from a have h: "\<And>j. j < length u \<Longrightarrow> u ! j \<in> cdenot ((CIs k # any_cell m) ! j)"
    unfolding cell_match_def by simp
  have "u ! 0 = k" using h[of 0] len by simp
  with len show "length u = Suc m \<and> u ! 0 = k" by simp
next
  assume a: "length u = Suc m \<and> u ! 0 = k"
  have pt: "u ! j \<in> cdenot ((CIs k # any_cell m) ! j)" if j: "j < length u" for j
  proof (cases j)
    case 0
    thus ?thesis using a by simp
  next
    case (Suc j')
    hence "j' < m" using j a by simp
    thus ?thesis unfolding Suc by simp
  qed
  show "cell_match (CIs k # any_cell m) u"
    unfolding cell_match_def using a pt by simp
qed

subsection \<open>Arity-blind tuple selectors: the NODE layer's keys\<close>

text \<open>@{term AAny} is what a completed time-point needs, since it ranges over tuples of every
  arity, and a fixed-width cell cannot.  @{term ANot} is what the delta discipline needs, since a
  claim must be disjoint from what is already settled.\<close>

datatype asel = AAny | ACell cell | ANot "cell list"

primrec adenot :: "asel \<Rightarrow> event_data list set" where
  "adenot AAny = UNIV"
| "adenot (ACell g) = {t. cell_match g t}"
| "adenot (ANot gs) = {t. \<forall>g \<in> set gs. \<not> cell_match g t}"

primrec asel_compl :: "asel \<Rightarrow> asel list" where
  "asel_compl AAny = []"
| "asel_compl (ACell g) = [ANot [g]]"
| "asel_compl (ANot gs) = map ACell gs"

lemma asel_compl_correct: "- adenot s = (\<Union>t \<in> set (asel_compl s). adenot t)"
  by (cases s) auto

interpretation A: selector adenot asel_compl
  by unfold_locales (rule asel_compl_correct)

subsection \<open>Fact selectors: the INPUT layer's keys\<close>

datatype nsel = NAny | NIs Formula.name | NNot "Formula.name list"

primrec ndenot :: "nsel \<Rightarrow> Formula.name set" where
  "ndenot NAny = UNIV"
| "ndenot (NIs p) = {p}"
| "ndenot (NNot ps) = - set ps"

primrec nsel_compl :: "nsel \<Rightarrow> nsel list" where
  "nsel_compl NAny = []"
| "nsel_compl (NIs p) = [NNot [p]]"
| "nsel_compl (NNot ps) = map NIs ps"

lemma nsel_compl_correct: "- ndenot s = (\<Union>t \<in> set (nsel_compl s). ndenot t)"
  by (cases s) auto

text \<open>A fact selector is the PRODUCT of a name selector and an arity-blind tuple selector, and a
  product of complement-closed algebras is complement-closed, by
  \<open>-(N \<times> A) = (-N \<times> UNIV) \<union> (N \<times> -A)\<close>.\<close>

datatype fsel = FSel nsel asel

primrec fdenot :: "fsel \<Rightarrow> (Formula.name \<times> event_data list) set" where
  "fdenot (FSel ns as) = {(p, t). p \<in> ndenot ns \<and> t \<in> adenot as}"

primrec fsel_compl :: "fsel \<Rightarrow> fsel list" where
  "fsel_compl (FSel ns as) =
     map (\<lambda>n. FSel n AAny) (nsel_compl ns) @ map (\<lambda>a. FSel ns a) (asel_compl as)"

lemma fsel_compl_correct: "- fdenot s = (\<Union>t \<in> set (fsel_compl s). fdenot t)"
proof (cases s)
  case (FSel ns as)
  show ?thesis
    unfolding FSel fsel_compl.simps fdenot.simps
    using nsel_compl_correct[of ns] asel_compl_correct[of as] by auto
qed

interpretation F: selector fdenot fsel_compl
  by unfold_locales (rule fsel_compl_correct)

subsection \<open>The granularity ladder, at the input layer\<close>

text \<open>Each rung is one stripe, and the top rung is the object @{const rt_of_ctrace} produces.\<close>

lemma idenot_single_fact:
  "F.claimd [(FSel (NIs p) (ACell (map CIs u)), Region 0 [(i, i)])] = {((p, u), i)}"
  by (auto simp: F.claimd_def cell_match_concrete)

lemma idenot_key_slice:
  "F.claimd [(FSel (NIs p) (ACell (CIs k # any_cell m)), R)]
     = {((q, u), j). q = p \<and> length u = Suc m \<and> u ! 0 = k \<and> j \<in> rdenot R}"
  by (auto simp: F.claimd_def cell_match_key_slice)

lemma idenot_pred_complete:
  "F.claimd [(FSel (NIs p) AAny, R)] = {((q, u), j). q = p \<and> j \<in> rdenot R}"
  by (auto simp: F.claimd_def)

lemma idenot_tp_complete:
  "F.claimd [(FSel NAny AAny, R)] = {(x, i). i \<in> rdenot R}"
  by (auto simp: F.claimd_def)

lemma rsettled_rt_of_ctrace: "rsettled (rt_of_ctrace \<pi>) = {(x, i). i \<in> cdset \<pi>}"
  by transfer auto

corollary idenot_is_ctrace_slice:
  assumes "cdset \<pi> = rdenot R"
  shows "rsettled (rt_of_ctrace \<pi>) = F.claimd [(FSel NAny AAny, R)]"
  by (simp add: rsettled_rt_of_ctrace idenot_tp_complete assms)

text \<open>And the DELTA the protocol forces: completing a time-point against an already-settled
  predicate slice.  Two stripes, and both need a negative selector.\<close>

lemma idenot_tp_complete_except:
  "F.claimd [(FSel (NNot [A]) AAny, R), (FSel (NIs A) (ANot [g]), R)]
     = {(x, i). i \<in> rdenot R}
       - {(x, i). fst x = A \<and> cell_match g (snd x) \<and> i \<in> rdenot R}"
  by (auto simp: F.claimd_def)

subsection \<open>The node layer: the same claims, lifted to valuations\<close>

text \<open>No domain condition.  @{const RSS} treats a partial valuation through @{const eval_trm},
  which applies @{term the} to @{term None}, so a family demanding totality could never equal
  @{const RSS}.  The domain condition belongs to @{const rsettled_tuples} and @{const rverdicts},
  which impose it themselves.\<close>

type_synonym vslice = "((nat \<rightharpoonup> event_data) \<times> nat) set"

definition nclaim_slice :: "nat list \<Rightarrow> (asel \<times> region) list \<Rightarrow> vslice" where
  "nclaim_slice xs c = {(w, i). (map (the \<circ> w) xs, i) \<in> A.claimd c}"

definition claim_family :: "(tra \<Rightarrow> (asel \<times> region) list) \<Rightarrow> event_data settled" where
  "claim_family C = (\<lambda>\<alpha>. nclaim_slice (fv_tra \<alpha>) (C \<alpha>))"

lemma nclaim_slice_fv:
  assumes "\<forall>x \<in> set xs. v x = v' x"
  shows "(v, i) \<in> nclaim_slice xs c \<longleftrightarrow> (v', i) \<in> nclaim_slice xs c"
proof -
  have eq: "map (the \<circ> v) xs = map (the \<circ> v') xs"
  proof (rule map_cong[OF refl])
    fix x assume "x \<in> set xs"
    thus "(the \<circ> v) x = (the \<circ> v') x" using assms by simp
  qed
  have "(v, i) \<in> nclaim_slice xs c \<longleftrightarrow> (map (the \<circ> v) xs, i) \<in> A.claimd c"
    by (simp add: nclaim_slice_def)
  also have "... \<longleftrightarrow> (map (the \<circ> v') xs, i) \<in> A.claimd c" by (simp only: eq)
  also have "... \<longleftrightarrow> (v', i) \<in> nclaim_slice xs c" by (simp add: nclaim_slice_def)
  finally show ?thesis .
qed

lemma fv_settled_claim_family: "fv_settled (claim_family C)"
  unfolding fv_settled_def claim_family_def using nclaim_slice_fv by blast

subsection \<open>Exactness at the time-point-uniform clauses\<close>

text \<open>The arity now lives in the SELECTOR, so an all-tuples-of-this-arity claim is one stripe and
  needs no separate width parameter.\<close>

lemma nclaim_slice_all:
  "nclaim_slice xs [(ACell (any_cell (length xs)), R)] = {(v, i). i \<in> rdenot R}"
  by (auto simp: nclaim_slice_def A.claimd_def)

corollary claim_family_Equality:
  assumes "rdenot R = {i. known \<pi> i}"
  shows "claim_family (\<lambda>_. [(ACell (any_cell (length (fv_tra (Equality t1 t2)))), R)])
           (Equality t1 t2) = RSS \<pi> (Equality t1 t2)"
proof -
  have "claim_family (\<lambda>_. [(ACell (any_cell (length (fv_tra (Equality t1 t2)))), R)])
          (Equality t1 t2) = {(v, i). i \<in> rdenot R}"
    unfolding claim_family_def by (rule nclaim_slice_all)
  also have "... = {(v, i). known \<pi> i}" using assms by simp
  finally show ?thesis by simp
qed

text \<open>Because being heard of is downward closed (@{thm [source] known_antimono}), the heard-of set
  is a prefix, so the @{const Equality} claim is carried by the hull ALONE, with no gaps.  One
  number represents it exactly, and that number is the operator's high-water mark.\<close>

corollary claim_family_Equality_hull:
  assumes "\<forall>j. known \<pi> j = (j < n)"
  shows "claim_family (\<lambda>_. [(ACell (any_cell (length (fv_tra (Equality t1 t2)))), Region n [])])
           (Equality t1 t2) = RSS \<pi> (Equality t1 t2)"
proof (rule claim_family_Equality)
  have "{0 ..< n} = {i. known \<pi> i}"
  proof (rule set_eqI)
    fix i
    have "known \<pi> i \<longleftrightarrow> i < n" using assms by blast
    thus "i \<in> {0 ..< n} \<longleftrightarrow> i \<in> {i. known \<pi> i}" by simp
  qed
  thus "rdenot (Region n []) = {i. known \<pi> i}" by simp
qed

corollary claim_family_tp_settled:
  assumes "\<And>\<alpha>. rdenot (Rg \<alpha>) = D \<alpha>"
  shows "claim_family (\<lambda>\<alpha>. [(ACell (any_cell (length (fv_tra \<alpha>))), Rg \<alpha>)]) = tp_settled D"
proof (rule ext)
  fix \<alpha>
  have "claim_family (\<lambda>\<alpha>. [(ACell (any_cell (length (fv_tra \<alpha>))), Rg \<alpha>)]) \<alpha>
          = {(v, i). i \<in> rdenot (Rg \<alpha>)}"
    unfolding claim_family_def by (rule nclaim_slice_all)
  also have "... = {(v, i). i \<in> D \<alpha>}" using assms by simp
  also have "... = tp_settled D \<alpha>" by (simp add: tp_settled_def)
  finally show "claim_family (\<lambda>\<alpha>. [(ACell (any_cell (length (fv_tra \<alpha>))), Rg \<alpha>)]) \<alpha>
                  = tp_settled D \<alpha>" .
qed

end
