theory ClaimLang
  imports AdequacyRefined RefinedTruth EndToEndRefined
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
    and sinter :: "'s \<Rightarrow> 's \<Rightarrow> 's list"
  assumes scompl_correct: "- sdenot s = (\<Union>t \<in> set (scompl s). sdenot t)"
      and sinter_correct: "(\<Union>t \<in> set (sinter s s'). sdenot t) = sdenot s \<inter> sdenot s'"
begin

definition claimd :: "('s \<times> region) list \<Rightarrow> ('k \<times> nat) set" where
  "claimd c = {(x, i). \<exists>p \<in> set c. x \<in> sdenot (fst p) \<and> i \<in> rdenot (snd p)}"

lemma claimd_Nil [simp]: "claimd [] = {}"
  by (simp add: claimd_def)

lemma claimd_append: "claimd (c @ d) = claimd c \<union> claimd d"
  by (auto simp: claimd_def)

lemma claimd_single: "claimd [p] = sdenot (fst p) \<times> rdenot (snd p)"
  by (auto simp: claimd_def)

text \<open>The complement of one stripe, as a claim: everything outside the selector over the whole
  region, together with the selector itself outside the region.  This is what the delta discipline
  needs, and it is available at every instantiation because the selector algebra is closed.\<close>

subsubsection \<open>The claim operations\<close>

text \<open>Union is concatenation, by @{thm [source] claimd_append}.  Intersection is pairwise on
  stripes, meeting the selectors with @{term sinter} and the regions with @{const region_inter}.
  Both are proved here, ONCE, and every instantiation inherits them.\<close>

definition claim_union :: "('s \<times> region) list \<Rightarrow> ('s \<times> region) list \<Rightarrow> ('s \<times> region) list" where
  "claim_union c d = c @ d"

lemma claim_union_correct: "claimd (claim_union c d) = claimd c \<union> claimd d"
  by (simp add: claim_union_def claimd_append)

definition claim_inter :: "('s \<times> region) list \<Rightarrow> ('s \<times> region) list \<Rightarrow> ('s \<times> region) list" where
  "claim_inter c d =
     concat (map (\<lambda>p. concat (map (\<lambda>q.
        map (\<lambda>t. (t, region_inter (snd p) (snd q))) (sinter (fst p) (fst q))) d)) c)"

lemma claim_inter_correct: "claimd (claim_inter c d) = claimd c \<inter> claimd d"
proof (intro set_eqI iffI)
  fix y assume "y \<in> claimd (claim_inter c d)"
  then obtain x i p q t where y: "y = (x, i)" and p: "p \<in> set c" and q: "q \<in> set d"
    and t: "t \<in> set (sinter (fst p) (fst q))"
    and xt: "x \<in> sdenot t" and ir: "i \<in> rdenot (region_inter (snd p) (snd q))"
    unfolding claimd_def claim_inter_def by auto
  from xt t have "x \<in> sdenot (fst p) \<inter> sdenot (fst q)" using sinter_correct by blast
  moreover from ir have "i \<in> rdenot (snd p) \<inter> rdenot (snd q)" by (simp add: region_inter_correct)
  ultimately show "y \<in> claimd c \<inter> claimd d" using y p q unfolding claimd_def by auto
next
  fix y assume "y \<in> claimd c \<inter> claimd d"
  then obtain x i p q where y: "y = (x, i)" and p: "p \<in> set c" "x \<in> sdenot (fst p)" "i \<in> rdenot (snd p)"
    and q: "q \<in> set d" "x \<in> sdenot (fst q)" "i \<in> rdenot (snd q)"
    unfolding claimd_def by auto
  from p q have "x \<in> sdenot (fst p) \<inter> sdenot (fst q)" by simp
  then obtain t where t: "t \<in> set (sinter (fst p) (fst q))" and xt: "x \<in> sdenot t"
    using sinter_correct by blast
  have "i \<in> rdenot (region_inter (snd p) (snd q))"
    using p q by (simp add: region_inter_correct)
  thus "y \<in> claimd (claim_inter c d)"
    unfolding y claimd_def claim_inter_def using p q t xt by auto
qed

text \<open>And the DIFFERENCE, which the delta protocol needs.  A stripe minus a stripe splits two ways:
  the part of the selector outside the subtrahend's selector over the whole region, and the part
  inside it over the region's bounded complement.  The bound is not an artefact: a claim's region
  is finite, so the subtraction happens inside a window, and @{const rvalid_pin} admits a payload
  only below @{const rlength} anyway.\<close>

definition stripe_minus ::
  "nat \<Rightarrow> ('s \<times> region) \<Rightarrow> ('s \<times> region) \<Rightarrow> ('s \<times> region) list" where
  "stripe_minus N p q =
     map (\<lambda>u. (u, snd p)) (concat (map (sinter (fst p)) (scompl (fst q))))
   @ map (\<lambda>u. (u, region_inter (snd p) (region_compl_upto N (snd q)))) (sinter (fst p) (fst q))"

lemma claimd_map_same_region:
  "claimd (map (\<lambda>u. (u, R)) us) = (\<Union>u \<in> set us. sdenot u) \<times> rdenot R"
  by (auto simp: claimd_def)

lemma sinter_concat_scompl:
  "(\<Union>u \<in> set (concat (map (sinter s) (scompl s'))). sdenot u) = sdenot s \<inter> - sdenot s'"
proof -
  have "(\<Union>u \<in> set (concat (map (sinter s) (scompl s'))). sdenot u)
          = (\<Union>y \<in> set (scompl s'). \<Union>u \<in> set (sinter s y). sdenot u)" by auto
  also have "... = (\<Union>y \<in> set (scompl s'). sdenot s \<inter> sdenot y)"
    using sinter_correct by simp
  also have "... = sdenot s \<inter> (\<Union>y \<in> set (scompl s'). sdenot y)" by auto
  also have "... = sdenot s \<inter> - sdenot s'" using scompl_correct by simp
  finally show ?thesis .
qed

lemma stripe_minus_correct:
  assumes N: "rdenot (snd p) \<subseteq> {0 ..< N}"
  shows "claimd (stripe_minus N p q) = claimd [p] - claimd [q]"
proof -
  have L: "claimd (map (\<lambda>u. (u, snd p)) (concat (map (sinter (fst p)) (scompl (fst q)))))
             = (sdenot (fst p) \<inter> - sdenot (fst q)) \<times> rdenot (snd p)"
    unfolding claimd_map_same_region sinter_concat_scompl ..
  have R: "claimd (map (\<lambda>u. (u, region_inter (snd p) (region_compl_upto N (snd q))))
                       (sinter (fst p) (fst q)))
             = (sdenot (fst p) \<inter> sdenot (fst q))
                 \<times> (rdenot (snd p) \<inter> ({0 ..< N} - rdenot (snd q)))"
    by (simp add: claimd_map_same_region sinter_correct region_inter_correct
                  region_compl_upto_correct)
  have "claimd (stripe_minus N p q)
          = ((sdenot (fst p) \<inter> - sdenot (fst q)) \<times> rdenot (snd p))
            \<union> ((sdenot (fst p) \<inter> sdenot (fst q))
                 \<times> (rdenot (snd p) \<inter> ({0 ..< N} - rdenot (snd q))))"
    unfolding stripe_minus_def claimd_append L R ..
  also have "... = claimd [p] - claimd [q]"
    unfolding claimd_single[of p] claimd_single[of q] using N by auto
  finally show ?thesis .
qed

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

fun csel_inter :: "csel \<Rightarrow> csel \<Rightarrow> csel list" where
  "csel_inter CAny t = [t]"
| "csel_inter s CAny = [s]"
| "csel_inter (CIs c) (CIs d) = (if c = d then [CIs c] else [])"
| "csel_inter (CIs c) (CNot ds) = (if c \<in> set ds then [] else [CIs c])"
| "csel_inter (CNot cs) (CIs d) = (if d \<in> set cs then [] else [CIs d])"
| "csel_inter (CNot cs) (CNot ds) = [CNot (cs @ ds)]"

lemma csel_inter_correct: "(\<Union>t \<in> set (csel_inter s s'). cdenot t) = cdenot s \<inter> cdenot s'"
  by (cases s; cases s') auto

interpretation C: selector cdenot csel_compl csel_inter
  by unfold_locales (rule csel_compl_correct, rule csel_inter_correct)

subsection \<open>Cells: products of column selectors\<close>

type_synonym cell = "csel list"

definition cell_match :: "cell \<Rightarrow> event_data list \<Rightarrow> bool" where
  "cell_match g t \<longleftrightarrow> length g = length t \<and> (\<forall>k < length t. t ! k \<in> cdenot (g ! k))"

abbreviation any_cell :: "nat \<Rightarrow> cell" where
  "any_cell n \<equiv> replicate n CAny"

lemma cell_match_Nil [simp]: "cell_match [] t \<longleftrightarrow> t = []"
  by (auto simp: cell_match_def)

lemma cell_match_Nil2 [simp]: "cell_match g [] \<longleftrightarrow> g = []"
  by (auto simp: cell_match_def)

lemma cell_match_Cons [simp]:
  "cell_match (a # as) (x # xs) \<longleftrightarrow> x \<in> cdenot a \<and> cell_match as xs"
proof -
  have "(\<forall>k < Suc (length xs). (x # xs) ! k \<in> cdenot ((a # as) ! k))
          \<longleftrightarrow> (x \<in> cdenot a \<and> (\<forall>k < length xs. xs ! k \<in> cdenot (as ! k)))"
    by (auto simp: nth_Cons' less_Suc_eq_0_disj)
  thus ?thesis by (auto simp: cell_match_def)
qed

lemma cell_match_any [simp]: "cell_match (any_cell n) t \<longleftrightarrow> length t = n"
  by (auto simp: cell_match_def)

text \<open>Cells meet column by column.  Because each column selector meets in AT MOST ONE selector,
  a cell meets another in at most one cell, so there is no combinatorial blow-up here.\<close>

fun cell_inter :: "cell \<Rightarrow> cell \<Rightarrow> cell list" where
  "cell_inter [] [] = [[]]"
| "cell_inter (a # as) (b # bs) =
     concat (map (\<lambda>c. map (\<lambda>g. c # g) (cell_inter as bs)) (csel_inter a b))"
| "cell_inter _ _ = []"

lemma cell_inter_correct:
  "{t. \<exists>g \<in> set (cell_inter g1 g2). cell_match g t}
     = {t. cell_match g1 t} \<inter> {t. cell_match g2 t}"
proof (induct g1 g2 rule: cell_inter.induct)
  case 1 show ?case by auto
next
  case (2 a as b bs)
  show ?case
  proof (intro set_eqI iffI)
    fix t assume "t \<in> {t. \<exists>g \<in> set (cell_inter (a # as) (b # bs)). cell_match g t}"
    then obtain c g where c: "c \<in> set (csel_inter a b)" and g: "g \<in> set (cell_inter as bs)"
      and m: "cell_match (c # g) t" by auto
    then obtain x xs where t: "t = x # xs" by (cases t) auto
    from m t have xc: "x \<in> cdenot c" and mg: "cell_match g xs" by simp_all
    from xc c have "x \<in> cdenot a \<inter> cdenot b" using csel_inter_correct by blast
    moreover from mg g have "xs \<in> {t. cell_match as t} \<inter> {t. cell_match bs t}"
      using 2(1)[OF c] by blast
    ultimately show "t \<in> {t. cell_match (a # as) t} \<inter> {t. cell_match (b # bs) t}"
      unfolding t by simp
  next
    fix t assume "t \<in> {t. cell_match (a # as) t} \<inter> {t. cell_match (b # bs) t}"
    then obtain x xs where t: "t = x # xs" by (cases t) auto
    with \<open>t \<in> {t. cell_match (a # as) t} \<inter> {t. cell_match (b # bs) t}\<close>
    have xab: "x \<in> cdenot a \<inter> cdenot b" and mab: "cell_match as xs" "cell_match bs xs"
      by simp_all
    from xab obtain c where c: "c \<in> set (csel_inter a b)" and xc: "x \<in> cdenot c"
      using csel_inter_correct by blast
    from mab have "xs \<in> {t. \<exists>g \<in> set (cell_inter as bs). cell_match g t}"
      using 2(1)[OF c] by blast
    then obtain g where g: "g \<in> set (cell_inter as bs)" and mg: "cell_match g xs" by blast
    show "t \<in> {t. \<exists>g \<in> set (cell_inter (a # as) (b # bs)). cell_match g t}"
      unfolding t using c xc g mg by auto
  qed
qed auto

lemma cell_inter_iff:
  "(\<exists>g \<in> set (cell_inter g1 g2). cell_match g t) \<longleftrightarrow> cell_match g1 t \<and> cell_match g2 t"
  using cell_inter_correct[of g1 g2] by blast

lemma cell_inter_D1: "g \<in> set (cell_inter g1 g2) \<Longrightarrow> cell_match g t \<Longrightarrow> cell_match g1 t"
  using cell_inter_iff by blast

lemma cell_inter_D2: "g \<in> set (cell_inter g1 g2) \<Longrightarrow> cell_match g t \<Longrightarrow> cell_match g2 t"
  using cell_inter_iff by blast

subsection \<open>Arity-blind tuple selectors: the NODE layer's keys\<close>

text \<open>@{term AAny} is what a completed time-point needs, since it ranges over tuples of every
  arity, and a fixed-width cell cannot.  @{term ANot} is what the delta discipline needs, since a
  claim must be disjoint from what is already settled.\<close>

text \<open>@{term ACellNot} is what CLOSES this algebra under intersection: a fixed-arity cell met with
  an arity-blind exclusion is neither a cell nor an exclusion, and without it @{term sinter} could
  not be total.  @{term ACell} and @{term ANot} remain as the cases the ladder uses.\<close>

datatype asel = AAny | ACell cell | ANot "cell list" | ACellNot cell "cell list"

primrec adenot :: "asel \<Rightarrow> event_data list set" where
  "adenot AAny = UNIV"
| "adenot (ACell g) = {t. cell_match g t}"
| "adenot (ANot gs) = {t. \<forall>g \<in> set gs. \<not> cell_match g t}"
| "adenot (ACellNot g gs) = {t. cell_match g t \<and> (\<forall>g' \<in> set gs. \<not> cell_match g' t)}"

primrec asel_compl :: "asel \<Rightarrow> asel list" where
  "asel_compl AAny = []"
| "asel_compl (ACell g) = [ANot [g]]"
| "asel_compl (ANot gs) = map ACell gs"
| "asel_compl (ACellNot g gs) = ANot [g] # map ACell gs"

lemma asel_compl_correct: "- adenot s = (\<Union>t \<in> set (asel_compl s). adenot t)"
  by (cases s) auto

fun asel_inter :: "asel \<Rightarrow> asel \<Rightarrow> asel list" where
  "asel_inter AAny t = [t]"
| "asel_inter s AAny = [s]"
| "asel_inter (ACell g) (ACell h) = map ACell (cell_inter g h)"
| "asel_inter (ACell g) (ANot hs) = [ACellNot g hs]"
| "asel_inter (ANot gs) (ACell h) = [ACellNot h gs]"
| "asel_inter (ANot gs) (ANot hs) = [ANot (gs @ hs)]"
| "asel_inter (ACell g) (ACellNot h hs) = map (\<lambda>k. ACellNot k hs) (cell_inter g h)"
| "asel_inter (ACellNot g gs) (ACell h) = map (\<lambda>k. ACellNot k gs) (cell_inter g h)"
| "asel_inter (ANot gs) (ACellNot h hs) = [ACellNot h (gs @ hs)]"
| "asel_inter (ACellNot g gs) (ANot hs) = [ACellNot g (gs @ hs)]"
| "asel_inter (ACellNot g gs) (ACellNot h hs) =
     map (\<lambda>k. ACellNot k (gs @ hs)) (cell_inter g h)"

lemma asel_inter_correct: "(\<Union>t \<in> set (asel_inter s s'). adenot t) = adenot s \<inter> adenot s'"
  by (cases s; cases s')
     (auto simp: cell_inter_iff dest: cell_inter_D1 cell_inter_D2)

lemma asel_inter_iff:
  "(\<exists>t \<in> set (asel_inter s s'). u \<in> adenot t) \<longleftrightarrow> u \<in> adenot s \<and> u \<in> adenot s'"
  using asel_inter_correct[of s s'] by blast

lemma asel_inter_D: "t \<in> set (asel_inter s s') \<Longrightarrow> u \<in> adenot t
    \<Longrightarrow> u \<in> adenot s \<and> u \<in> adenot s'"
  using asel_inter_iff by blast

interpretation A: selector adenot asel_compl asel_inter
  by unfold_locales (rule asel_compl_correct, rule asel_inter_correct)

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

fun nsel_inter :: "nsel \<Rightarrow> nsel \<Rightarrow> nsel list" where
  "nsel_inter NAny t = [t]"
| "nsel_inter s NAny = [s]"
| "nsel_inter (NIs p) (NIs q) = (if p = q then [NIs p] else [])"
| "nsel_inter (NIs p) (NNot qs) = (if p \<in> set qs then [] else [NIs p])"
| "nsel_inter (NNot ps) (NIs q) = (if q \<in> set ps then [] else [NIs q])"
| "nsel_inter (NNot ps) (NNot qs) = [NNot (ps @ qs)]"

lemma nsel_inter_correct: "(\<Union>t \<in> set (nsel_inter s s'). ndenot t) = ndenot s \<inter> ndenot s'"
  by (cases s; cases s') auto

lemma nsel_inter_iff:
  "(\<exists>t \<in> set (nsel_inter s s'). p \<in> ndenot t) \<longleftrightarrow> p \<in> ndenot s \<and> p \<in> ndenot s'"
  using nsel_inter_correct[of s s'] by blast

lemma nsel_inter_D: "t \<in> set (nsel_inter s s') \<Longrightarrow> p \<in> ndenot t
    \<Longrightarrow> p \<in> ndenot s \<and> p \<in> ndenot s'"
  using nsel_inter_iff by blast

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

primrec fsel_inter :: "fsel \<Rightarrow> fsel \<Rightarrow> fsel list" where
  "fsel_inter (FSel n a) s' =
     (case s' of FSel n' a' \<Rightarrow>
        concat (map (\<lambda>m. map (\<lambda>b. FSel m b) (asel_inter a a')) (nsel_inter n n')))"

lemma fsel_inter_correct: "(\<Union>t \<in> set (fsel_inter s s'). fdenot t) = fdenot s \<inter> fdenot s'"
proof -
  obtain n a where s: "s = FSel n a" by (cases s) auto
  obtain n' a' where s': "s' = FSel n' a'" by (cases s') auto
  show ?thesis unfolding s s'
    by (auto simp: nsel_inter_iff asel_inter_iff dest: nsel_inter_D asel_inter_D)
qed

interpretation F: selector fdenot fsel_compl fsel_inter
  by unfold_locales (rule fsel_compl_correct, rule fsel_inter_correct)

subsection \<open>The granularity ladder, at the input layer\<close>

text \<open>Each rung is one stripe, and the top rung is the object @{const rt_of_ctrace} produces.\<close>

text \<open>And the DELTA the protocol forces: completing a time-point against an already-settled
  predicate slice.  Two stripes, and both need a negative selector.\<close>

subsection \<open>The node layer: the same claims, lifted to valuations\<close>

text \<open>No domain condition.  @{const RSS} treats a partial valuation through @{const eval_trm},
  which applies @{term the} to @{term None}, so a family demanding totality could never equal
  @{const RSS}.  The domain condition belongs to @{const rsettled_tuples} and @{const rverdicts},
  which impose it themselves.\<close>

type_synonym vslice = "((nat \<rightharpoonup> event_data) \<times> nat) set"

definition nclaim_slice :: "nat list \<Rightarrow> (asel \<times> region) list \<Rightarrow> vslice" where
  "nclaim_slice xs c = {(w, i). (map (the \<circ> w) xs, i) \<in> A.claimd c}"

subsection \<open>The @{const Exists} cylinder\<close>

text \<open>The child speaks of the columns @{term "fv_tra \<alpha>"}, the parent of
  @{term "fv_tra (Exists \<alpha>)"}, and @{thm [source] fv_tra_Exists_shift} says the second is the first
  with the bound variable dropped and the rest shifted down.  @{const perm_tuple} is plain column
  selection, so the SAME selection applies to a cell as to a tuple, and
  @{thm [source] exists_tuple} is the bridge.

  A parent pair is cylindrical when EVERY value of the bound variable keeps the child pair claimed.
  A stripe delivers that exactly when its bound column already covers the whole value type, so the
  operation keeps those stripes and projects away that column.  This UNDER-approximates the true
  cylinder, which is sound: @{const coherent_rt}'s conjuncts are inclusions, so a family may claim
  less, and what is lost is exactness against @{const RSS}, not coherence.\<close>

definition nz_cols :: "nat list \<Rightarrow> nat list" where
  "nz_cols xs = filter (\<lambda>x. 0 < x) xs"

text \<open>The projection is POLYMORPHIC, because it is the same column selection whether it is applied
  to a cell or to a tuple.  That is what lets the cylinder argument line the two up.\<close>

definition cyl_proj :: "nat list \<Rightarrow> 'b list \<Rightarrow> 'b list" where
  "cyl_proj xs X = perm_tuple xs (nz_cols xs) X"

primrec csel_univ :: "csel \<Rightarrow> bool" where
  "csel_univ CAny = True"
| "csel_univ (CIs c) = False"
| "csel_univ (CNot cs) = (cs = [])"

lemma csel_univ_UNIV: "csel_univ s \<Longrightarrow> cdenot s = UNIV"
  by (cases s) auto

definition cell_covers0 :: "nat list \<Rightarrow> cell \<Rightarrow> bool" where
  "cell_covers0 xs g \<longleftrightarrow> (\<forall>p < length xs. xs ! p = 0 \<longrightarrow> csel_univ (g ! p))"

text \<open>Splitting a match along the bound columns: a cell accepts a tuple exactly when the
  projected cell accepts the projected tuple AND the bound columns accept the tuple's values there.
  The under-approximating cylinder uses only the right-to-left half; the exact cylinder needs
  both.\<close>

lemma cell_match_proj:
  assumes m: "cell_match g t"
      and lg: "length xs = length g" and lt: "length xs = length t"
  shows "cell_match (cyl_proj xs g) (cyl_proj xs t)"
proof -
  have step: "cyl_proj xs t ! q \<in> cdenot (cyl_proj xs g ! q)"
    if q: "q < length (nz_cols xs)" for q
  proof -
    have mem: "nz_cols xs ! q \<in> set xs"
      using nth_mem[OF q] unfolding nz_cols_def by auto
    have pl: "index xs (nz_cols xs ! q) < length xs"
      using mem by (simp add: index_less_size_conv)
    have gq: "cyl_proj xs g ! q = g ! index xs (nz_cols xs ! q)"
      and tq: "cyl_proj xs t ! q = t ! index xs (nz_cols xs ! q)"
      using q unfolding cyl_proj_def perm_tuple_def by simp_all
    have "t ! index xs (nz_cols xs ! q) \<in> cdenot (g ! index xs (nz_cols xs ! q))"
      using m pl lt unfolding cell_match_def by simp
    thus ?thesis using gq tq by simp
  qed
  have lens: "length (cyl_proj xs g) = length (nz_cols xs)"
             "length (cyl_proj xs t) = length (nz_cols xs)"
    unfolding cyl_proj_def perm_tuple_def by simp_all
  show ?thesis unfolding cell_match_def using step lens by simp
qed

lemma cell_match_unsplit:
  assumes m: "cell_match (cyl_proj xs g) (cyl_proj xs t)"
      and bnd: "\<And>p. p < length xs \<Longrightarrow> xs ! p = 0 \<Longrightarrow> t ! p \<in> cdenot (g ! p)"
      and lg: "length xs = length g" and lt: "length xs = length t"
      and d: "distinct xs"
  shows "cell_match g t"
proof -
  have len: "length g = length t" using lg lt by simp
  have step: "t ! q \<in> cdenot (g ! q)" if q: "q < length t" for q
  proof (cases "xs ! q = 0")
    case True
    thus ?thesis using bnd q lt by simp
  next
    case False
    have qx: "q < length xs" using q lt by simp
    hence mem: "xs ! q \<in> set (nz_cols xs)" using False unfolding nz_cols_def by auto
    define p where "p = index (nz_cols xs) (xs ! q)"
    have pl: "p < length (nz_cols xs)"
      using mem unfolding p_def by (simp add: index_less_size_conv)
    have nthp: "nz_cols xs ! p = xs ! q" using mem unfolding p_def by simp
    have ix: "index xs (xs ! q) = q" using d qx by (rule index_nth_id)
    have "cyl_proj xs t ! p \<in> cdenot (cyl_proj xs g ! p)"
      using m pl unfolding cell_match_def cyl_proj_def perm_tuple_def by simp
    thus ?thesis unfolding cyl_proj_def perm_tuple_def using pl nthp ix by simp
  qed
  show ?thesis unfolding cell_match_def using len step by simp
qed

lemma cell_match_split:
  assumes lg: "length xs = length g" and lt: "length xs = length t" and d: "distinct xs"
  shows "cell_match g t \<longleftrightarrow>
           cell_match (cyl_proj xs g) (cyl_proj xs t)
           \<and> (\<forall>p < length xs. xs ! p = 0 \<longrightarrow> t ! p \<in> cdenot (g ! p))"
proof (rule iffI)
  assume m: "cell_match g t"
  have "cell_match (cyl_proj xs g) (cyl_proj xs t)" by (rule cell_match_proj[OF m lg lt])
  moreover have "\<forall>p < length xs. xs ! p = 0 \<longrightarrow> t ! p \<in> cdenot (g ! p)"
    using m lt unfolding cell_match_def by simp
  ultimately show "cell_match (cyl_proj xs g) (cyl_proj xs t)
      \<and> (\<forall>p < length xs. xs ! p = 0 \<longrightarrow> t ! p \<in> cdenot (g ! p))" ..
next
  assume a: "cell_match (cyl_proj xs g) (cyl_proj xs t)
      \<and> (\<forall>p < length xs. xs ! p = 0 \<longrightarrow> t ! p \<in> cdenot (g ! p))"
  show "cell_match g t"
  proof (rule cell_match_unsplit[OF _ _ lg lt d])
    show "cell_match (cyl_proj xs g) (cyl_proj xs t)" using a by blast
  next
    fix p assume "p < length xs" and "xs ! p = 0"
    thus "t ! p \<in> cdenot (g ! p)" using a by blast
  qed
qed

text \<open>The under-approximation's half: if the bound column covers everything, the split's second
  conjunct is free.\<close>

lemma cell_match_cyl:
  assumes m: "cell_match (cyl_proj xs g) (cyl_proj xs t)"
      and cov: "cell_covers0 xs g"
      and lg: "length xs = length g" and lt: "length xs = length t"
      and d: "distinct xs"
  shows "cell_match g t"
proof (rule cell_match_unsplit[OF m _ lg lt d])
  fix p assume "p < length xs" and "xs ! p = 0"
  hence "csel_univ (g ! p)" using cov unfolding cell_covers0_def by simp
  thus "t ! p \<in> cdenot (g ! p)" using csel_univ_UNIV by auto
qed

definition acyl :: "nat list \<Rightarrow> (asel \<times> region) list \<Rightarrow> (asel \<times> region) list" where
  "acyl xs c = concat (map (\<lambda>p. case fst p of
       AAny \<Rightarrow> [(AAny, snd p)]
     | ACell g \<Rightarrow> (if length g = length xs \<and> cell_covers0 xs g
                   then [(ACell (cyl_proj xs g), snd p)] else [])
     | _ \<Rightarrow> []) c)"

text \<open>Soundness of the cylinder: every pair the projected claim reports is cylindrical.\<close>

theorem acyl_sound:
  assumes p: "(v, i) \<in> nclaim_slice (fv_tra (Exists \<alpha>)) (acyl (fv_tra \<alpha>) c)"
  shows "(case_nat (Some z) v, i) \<in> nclaim_slice (fv_tra \<alpha>) c"
proof -
  let ?xs = "fv_tra \<alpha>"
  let ?w = "case_nat (Some z) v"
  let ?ct = "map (the \<circ> ?w) ?xs"
  have bridge: "cyl_proj ?xs ?ct = map (the \<circ> v) (fv_tra (Exists \<alpha>))"
    unfolding cyl_proj_def nz_cols_def using exists_tuple[of \<alpha> ?w] by simp
  from p obtain q where q: "q \<in> set (acyl ?xs c)"
    and xq: "map (the \<circ> v) (fv_tra (Exists \<alpha>)) \<in> adenot (fst q)" and iq: "i \<in> rdenot (snd q)"
    unfolding nclaim_slice_def A.claimd_def by auto
  from q obtain r where r: "r \<in> set c"
    and qin: "q \<in> set (case fst r of AAny \<Rightarrow> [(AAny, snd r)]
                        | ACell g \<Rightarrow> (if length g = length ?xs \<and> cell_covers0 ?xs g
                                      then [(ACell (cyl_proj ?xs g), snd r)] else [])
                        | _ \<Rightarrow> [])"
    unfolding acyl_def by auto
  show ?thesis
  proof (cases "fst r")
    case AAny
    hence "q = (AAny, snd r)" using qin by simp
    hence "?ct \<in> adenot (fst r)" and "i \<in> rdenot (snd r)" using AAny iq by simp_all
    thus ?thesis using r unfolding nclaim_slice_def A.claimd_def by auto
  next
    case (ACell g)
    with qin obtain lgt: "length g = length ?xs" and cov: "cell_covers0 ?xs g"
      and qeq: "q = (ACell (cyl_proj ?xs g), snd r)" by (auto split: if_splits)
    have mc: "cell_match (cyl_proj ?xs g) (cyl_proj ?xs ?ct)"
      using xq qeq bridge by simp
    have "cell_match g ?ct"
      by (rule cell_match_cyl[OF mc cov _ _ distinct_fv_tra]) (simp_all add: lgt)
    hence "?ct \<in> adenot (fst r)" using ACell by simp
    moreover have "i \<in> rdenot (snd r)" using iq qeq by simp
    ultimately show ?thesis using r unfolding nclaim_slice_def A.claimd_def by auto
  next
    case (ANot gs)
    thus ?thesis using qin by simp
  next
    case (ACellNot g gs)
    thus ?thesis using qin by simp
  qed
qed

subsection \<open>The window sweeps\<close>

text \<open>A sweep is NOT a claim operation: @{const nreach_past} and @{const nreach} read the trace
  through @{const rlower} and @{const rupper}, so the window must take trace data as a parameter.
  Everything else in this theory is trace-free; these four are not, and that is intrinsic.

  The output is bounded, so it is a region.  Every claim's region is finite and
  @{const rvalid_pin} admits a payload only below @{const rlength}, so the sweep is always taken
  inside a window.\<close>

definition region_of_pred :: "nat \<Rightarrow> (nat \<Rightarrow> bool) \<Rightarrow> region" where
  "region_of_pred N P = Region 0 (map (\<lambda>i. (i, i)) (filter P [0 ..< N]))"

lemma region_of_pred_correct: "rdenot (region_of_pred N P) = {i. i < N \<and> P i}"
  by (auto simp: region_of_pred_def rdenot_def ivls_set_def ivl_set_def)

subsubsection \<open>The past direction, which the cofinality objection never reaches\<close>

text \<open>@{const nreach_past} is bounded by construction, since it lists only @{term "j \<le> i"}.\<close>

definition since_pred ::
  "(Formula.name \<times> event_data list) rtrace \<Rightarrow> Interval.\<I> \<Rightarrow> region \<Rightarrow> region \<Rightarrow> nat \<Rightarrow> bool" where
  "since_pred \<pi> I Ra Rb i \<longleftrightarrow>
     r\<tau> \<pi> i \<noteq> None \<and>
     (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> j \<in> rdenot Rb \<and>
        (\<forall>k \<in> {j <.. i}. k \<in> rdenot Ra))"

definition region_since ::
  "nat \<Rightarrow> (Formula.name \<times> event_data list) rtrace \<Rightarrow> Interval.\<I> \<Rightarrow> region \<Rightarrow> region \<Rightarrow> region" where
  "region_since N \<pi> I Ra Rb = region_of_pred N (since_pred \<pi> I Ra Rb)"

lemma region_since_correct:
  "rdenot (region_since N \<pi> I Ra Rb)
     = {i. i < N \<and> r\<tau> \<pi> i \<noteq> None \<and>
           (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> j \<in> rdenot Rb \<and>
              (\<forall>k \<in> {j <.. i}. k \<in> rdenot Ra))}"
  by (simp add: region_since_def since_pred_def region_of_pred_correct)

text \<open>The past sweep is already a FINITE check, because the quantifier ranges below @{term i}.\<close>

subsubsection \<open>The future direction, where the reach set is cofinal\<close>

text \<open>Beyond @{const rlength} every time-point carries the SAME box: the upper bound is
  @{term \<infinity>} by @{thm [source] rupper_beyond}, and the lower bound is constant because every dated
  time-point lies below @{const rlength} by @{thm [source] r\<tau>_rlength}.  So the future test has one
  truth value across the whole tail, and the infinite quantifier collapses to a single check.\<close>

definition tailpt :: "(Formula.name \<times> event_data list) rtrace \<Rightarrow> nat \<Rightarrow> nat" where
  "tailpt \<pi> i = Suc (max i (rlength \<pi>))"

definition until_pred ::
  "(Formula.name \<times> event_data list) rtrace \<Rightarrow> Interval.\<I> \<Rightarrow> region \<Rightarrow> region \<Rightarrow> nat \<Rightarrow> bool" where
  "until_pred \<pi> I Ra Rb i \<longleftrightarrow>
     r\<tau> \<pi> i \<noteq> None \<and>
     (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> j \<in> rdenot Rb \<and>
        (\<forall>k \<in> {i ..< j}. k \<in> rdenot Ra))"

definition region_until ::
  "nat \<Rightarrow> (Formula.name \<times> event_data list) rtrace \<Rightarrow> Interval.\<I> \<Rightarrow> region \<Rightarrow> region \<Rightarrow> region" where
  "region_until N \<pi> I Ra Rb = region_of_pred N (until_pred \<pi> I Ra Rb)"

lemma region_until_correct:
  "rdenot (region_until N \<pi> I Ra Rb)
     = {i. i < N \<and> r\<tau> \<pi> i \<noteq> None \<and>
           (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> j \<in> rdenot Rb \<and>
              (\<forall>k \<in> {i ..< j}. k \<in> rdenot Ra))}"
  by (simp add: region_until_def until_pred_def region_of_pred_correct)

text \<open>THE RESOLUTION of the cofinality objection.  A cofinal reach set contains undated
  time-points, and the clause demands every reached time-point be dated, so cofinality makes the
  condition FALSE rather than making the output unrepresentable.  One test at
  @{const tailpt} therefore replaces the infinite quantifier, and the remaining check is finite.\<close>

corollary acyl_sound_all:
  "nclaim_slice (fv_tra (Exists \<alpha>)) (acyl (fv_tra \<alpha>) c)
     \<subseteq> {(v, i). \<forall>z. (case_nat (Some z) v, i) \<in> nclaim_slice (fv_tra \<alpha>) c}"
  using acyl_sound by auto

subsection \<open>The exact @{const Exists} cylinder\<close>

text \<open>@{const acyl} keeps a stripe only when its bound column ALONE covers the value type.  The
  true cylinder is weaker: the bound columns of SEVERAL stripes may cover jointly, each applying on
  its own part of the parent space and its own region.  The exact operation therefore branches on
  WHICH stripes apply and keeps a branch when the applying stripes' bound columns cover.  The cost
  is exponential in the stripe count, and inherently so: the cylinder is a universal quantifier,
  and eliminating it over a union of stripes is a conjunctive normal form.\<close>

lemma infinite_event_data: "infinite (UNIV :: event_data set)"
proof
  assume fin: "finite (UNIV :: event_data set)"
  have "finite (EString ` (UNIV :: String.literal set))"
    by (rule finite_subset[OF _ fin]) simp
  moreover have "inj EString" by (auto intro: injI)
  ultimately have "finite (UNIV :: String.literal set)" by (rule finite_imageD)
  thus False using infinite_literal by simp
qed

text \<open>Joint coverage of the value type by finitely many column selectors is decidable: a union of
  column selectors is everything exactly when a wildcard occurs, or some exclusion list is itself
  covered point by point.  Only the necessity direction needs
  @{thm [source] infinite_event_data}.\<close>

definition csels_cover :: "csel list \<Rightarrow> bool" where
  "csels_cover ss \<longleftrightarrow> CAny \<in> set ss \<or>
     (\<exists>cs. CNot cs \<in> set ss \<and> (\<forall>x \<in> set cs. \<exists>s \<in> set ss. x \<in> cdenot s))"

lemma csels_cover_correct: "csels_cover ss \<longleftrightarrow> (\<Union>s \<in> set ss. cdenot s) = UNIV"
proof
  assume "csels_cover ss"
  then consider (any) "CAny \<in> set ss"
    | (cnot) cs where "CNot cs \<in> set ss" "\<forall>x \<in> set cs. \<exists>s \<in> set ss. x \<in> cdenot s"
    unfolding csels_cover_def by blast
  thus "(\<Union>s \<in> set ss. cdenot s) = UNIV"
  proof cases
    case any thus ?thesis by force
  next
    case cnot
    have "x \<in> (\<Union>s \<in> set ss. cdenot s)" for x
    proof (cases "x \<in> set cs")
      case True thus ?thesis using cnot(2) by auto
    next
      case False
      show ?thesis by (rule UN_I[OF cnot(1)]) (simp add: False)
    qed
    thus ?thesis by blast
  qed
next
  assume U: "(\<Union>s \<in> set ss. cdenot s) = UNIV"
  show "csels_cover ss"
  proof (cases "CAny \<in> set ss")
    case True thus ?thesis unfolding csels_cover_def by blast
  next
    case False
    have "\<exists>cs. CNot cs \<in> set ss"
    proof (rule ccontr)
      assume n: "\<nexists>cs. CNot cs \<in> set ss"
      have "(\<Union>s \<in> set ss. cdenot s) \<subseteq> (\<lambda>s. case s of CIs c \<Rightarrow> c) ` set ss"
      proof
        fix x assume "x \<in> (\<Union>s \<in> set ss. cdenot s)"
        then obtain s where s: "s \<in> set ss" "x \<in> cdenot s" by blast
        obtain c where "s = CIs c" using False n s(1) by (cases s) auto
        thus "x \<in> (\<lambda>s. case s of CIs c \<Rightarrow> c) ` set ss" using s by force
      qed
      hence "finite (\<Union>s \<in> set ss. cdenot s)"
        using finite_imageI[of "set ss" "\<lambda>s. case s of CIs c \<Rightarrow> c"] finite_subset by blast
      thus False using U infinite_event_data by simp
    qed
    then obtain cs where "CNot cs \<in> set ss" by blast
    moreover have "\<forall>x \<in> set cs. \<exists>s \<in> set ss. x \<in> cdenot s" using U by auto
    ultimately show ?thesis unfolding csels_cover_def by blast
  qed
qed

text \<open>Subtracting one cell from another, column by column: the difference is the union, over the
  columns, of the minuend narrowed to the complement of the subtrahend's selector there.\<close>

definition cell_minus :: "cell \<Rightarrow> cell \<Rightarrow> cell list" where
  "cell_minus g h = concat (map (\<lambda>j. concat (map (\<lambda>s.
       map (\<lambda>u. g[j := u]) (csel_inter (g ! j) s)) (csel_compl (h ! j)))) [0 ..< length g])"

lemma cell_minus_length: "k \<in> set (cell_minus g h) \<Longrightarrow> length k = length g"
  by (auto simp: cell_minus_def)

lemma cell_match_length: "cell_match g t \<Longrightarrow> length t = length g"
  unfolding cell_match_def by simp

lemma cell_minus_correct:
  assumes lh: "length h = length g"
  shows "(\<exists>k \<in> set (cell_minus g h). cell_match k t) \<longleftrightarrow> cell_match g t \<and> \<not> cell_match h t"
proof
  assume "\<exists>k \<in> set (cell_minus g h). cell_match k t"
  then obtain j s u where j: "j < length g" and s: "s \<in> set (csel_compl (h ! j))"
    and u: "u \<in> set (csel_inter (g ! j) s)" and m: "cell_match (g[j := u]) t"
    unfolding cell_minus_def by auto
  have lt: "length t = length g" using m unfolding cell_match_def by simp
  have jt: "j < length t" using j lt by simp
  have tj: "t ! j \<in> cdenot (g[j := u] ! j)"
    using m jt unfolding cell_match_def by blast
  hence tju: "t ! j \<in> cdenot u" using j by simp
  have gj: "t ! j \<in> cdenot (g ! j)" and sj: "t ! j \<in> cdenot s"
    using tju u csel_inter_correct[of "g ! j" s] by blast+
  have hj: "t ! j \<notin> cdenot (h ! j)"
    using sj s csel_compl_correct[of "h ! j"] by blast
  have mg: "cell_match g t"
  proof -
    have "t ! q \<in> cdenot (g ! q)" if q: "q < length t" for q
    proof (cases "q = j")
      case True thus ?thesis using gj by simp
    next
      case False
      have "t ! q \<in> cdenot (g[j := u] ! q)" using m q unfolding cell_match_def by blast
      thus ?thesis using False by simp
    qed
    thus ?thesis using lt unfolding cell_match_def by simp
  qed
  have "\<not> cell_match h t"
    using hj j lt lh unfolding cell_match_def by auto
  thus "cell_match g t \<and> \<not> cell_match h t" using mg by simp
next
  assume a: "cell_match g t \<and> \<not> cell_match h t"
  hence mg: "cell_match g t" and nh: "\<not> cell_match h t" by simp_all
  have lt: "length t = length g" using mg unfolding cell_match_def by simp
  obtain j where j: "j < length t" and hj: "t ! j \<notin> cdenot (h ! j)"
    using nh lt lh unfolding cell_match_def by auto
  have "t ! j \<in> - cdenot (h ! j)" using hj by simp
  then obtain s where s: "s \<in> set (csel_compl (h ! j))" and ts: "t ! j \<in> cdenot s"
    using csel_compl_correct[of "h ! j"] by auto
  have tg: "t ! j \<in> cdenot (g ! j)" using mg j unfolding cell_match_def by blast
  obtain u where u: "u \<in> set (csel_inter (g ! j) s)" and tu: "t ! j \<in> cdenot u"
    using tg ts csel_inter_correct[of "g ! j" s] by auto
  have mk: "cell_match (g[j := u]) t"
  proof -
    have "t ! q \<in> cdenot (g[j := u] ! q)" if q: "q < length t" for q
    proof (cases "q = j")
      case True thus ?thesis using tu j lt by simp
    next
      case False
      have "t ! q \<in> cdenot (g ! q)" using mg q unfolding cell_match_def by blast
      thus ?thesis using False by simp
    qed
    thus ?thesis using lt unfolding cell_match_def by simp
  qed
  have "g[j := u] \<in> set (cell_minus g h)"
    unfolding cell_minus_def using j lt s u by fastforce
  thus "\<exists>k \<in> set (cell_minus g h). cell_match k t" using mk by blast
qed

fun cells_diff :: "cell list \<Rightarrow> cell list \<Rightarrow> cell list" where
  "cells_diff ks [] = ks"
| "cells_diff ks (h # hs) = cells_diff (concat (map (\<lambda>k. cell_minus k h) ks)) hs"

lemma cells_diff_length:
  assumes "k \<in> set (cells_diff ks hs)" and "\<forall>k' \<in> set ks. length k' = m"
  shows "length k = m"
  using assms
proof (induct hs arbitrary: ks)
  case Nil thus ?case by simp
next
  case (Cons h hs)
  show ?case
  proof (rule Cons.hyps)
    show "k \<in> set (cells_diff (concat (map (\<lambda>k. cell_minus k h) ks)) hs)"
      using Cons.prems(1) by simp
    show "\<forall>k' \<in> set (concat (map (\<lambda>k. cell_minus k h) ks)). length k' = m"
      using Cons.prems(2) cell_minus_length by fastforce
  qed
qed

lemma cells_diff_correct:
  assumes lks: "\<forall>k \<in> set ks. length k = m" and lhs: "\<forall>h \<in> set hs. length h = m"
  shows "(\<exists>k \<in> set (cells_diff ks hs). cell_match k t)
           \<longleftrightarrow> (\<exists>k \<in> set ks. cell_match k t) \<and> (\<forall>h \<in> set hs. \<not> cell_match h t)"
  using assms
proof (induct hs arbitrary: ks)
  case Nil thus ?case by simp
next
  case (Cons h hs)
  have lstep: "\<forall>k' \<in> set (concat (map (\<lambda>k. cell_minus k h) ks)). length k' = m"
    using Cons.prems(1) cell_minus_length by fastforce
  have lhs': "\<forall>h' \<in> set hs. length h' = m" using Cons.prems(2) by simp
  have IH: "(\<exists>k \<in> set (cells_diff (concat (map (\<lambda>k. cell_minus k h) ks)) hs). cell_match k t)
              \<longleftrightarrow> (\<exists>k' \<in> set (concat (map (\<lambda>k. cell_minus k h) ks)). cell_match k' t)
                  \<and> (\<forall>h' \<in> set hs. \<not> cell_match h' t)"
    by (rule Cons.hyps[OF lstep lhs'])
  have mid: "(\<exists>k' \<in> set (concat (map (\<lambda>k. cell_minus k h) ks)). cell_match k' t)
               \<longleftrightarrow> (\<exists>k \<in> set ks. cell_match k t) \<and> \<not> cell_match h t"
  proof
    assume "\<exists>k' \<in> set (concat (map (\<lambda>k. cell_minus k h) ks)). cell_match k' t"
    then obtain k k' where k: "k \<in> set ks" and k': "k' \<in> set (cell_minus k h)"
      and m: "cell_match k' t" by auto
    have "length h = length k" using Cons.prems(1) Cons.prems(2) k by simp
    thus "(\<exists>k \<in> set ks. cell_match k t) \<and> \<not> cell_match h t"
      using cell_minus_correct[where g = k and h = h] k k' m by blast
  next
    assume a: "(\<exists>k \<in> set ks. cell_match k t) \<and> \<not> cell_match h t"
    then obtain k where k: "k \<in> set ks" and mk: "cell_match k t" by blast
    have "length h = length k" using Cons.prems(1) Cons.prems(2) k by simp
    hence "\<exists>k' \<in> set (cell_minus k h). cell_match k' t"
      using cell_minus_correct[where g = k and h = h] mk a by blast
    thus "\<exists>k' \<in> set (concat (map (\<lambda>k. cell_minus k h) ks)). cell_match k' t"
      using k by auto
  qed
  show ?case using IH mid by simp
qed

text \<open>Every arity-blind selector, restricted to one arity, is a finite union of CELLS of that
  arity.  This is what lets the exact cylinder assume positive stripes.\<close>

fun anorm :: "nat \<Rightarrow> asel \<Rightarrow> cell list" where
  "anorm m AAny = [any_cell m]"
| "anorm m (ACell g) = (if length g = m then [g] else [])"
| "anorm m (ANot gs) = cells_diff [any_cell m] (filter (\<lambda>h. length h = m) gs)"
| "anorm m (ACellNot g gs) =
     (if length g = m then cells_diff [g] (filter (\<lambda>h. length h = m) gs) else [])"

lemma anorm_length:
  assumes "g \<in> set (anorm m a)"
  shows "length g = m"
proof (cases a)
  case AAny thus ?thesis using assms by simp
next
  case (ACell h) thus ?thesis using assms by (auto split: if_splits)
next
  case (ANot hs)
  have "g \<in> set (cells_diff [any_cell m] (filter (\<lambda>h. length h = m) hs))"
    using assms ANot by simp
  thus ?thesis by (rule cells_diff_length) simp
next
  case (ACellNot h hs)
  have lh: "length h = m" and g: "g \<in> set (cells_diff [h] (filter (\<lambda>h'. length h' = m) hs))"
    using assms ACellNot by (auto split: if_splits)
  from g show ?thesis by (rule cells_diff_length) (simp add: lh)
qed

lemma anorm_correct:
  "(\<exists>g \<in> set (anorm m a). cell_match g t) \<longleftrightarrow> length t = m \<and> t \<in> adenot a"
proof (cases a)
  case AAny thus ?thesis by auto
next
  case (ACell h)
  thus ?thesis using cell_match_length by (auto split: if_splits)
next
  case (ANot hs)
  have A: "(\<exists>k \<in> set (cells_diff [any_cell m] (filter (\<lambda>h. length h = m) hs)). cell_match k t)
         \<longleftrightarrow> (\<exists>k \<in> set [any_cell m]. cell_match k t)
             \<and> (\<forall>h \<in> set (filter (\<lambda>h. length h = m) hs). \<not> cell_match h t)"
    by (rule cells_diff_correct[where m = m]) auto
  have B: "length t = m \<Longrightarrow>
      (\<forall>h \<in> set (filter (\<lambda>h. length h = m) hs). \<not> cell_match h t)
        \<longleftrightarrow> (\<forall>h \<in> set hs. \<not> cell_match h t)"
    by (fastforce dest: cell_match_length)
  show ?thesis unfolding ANot anorm.simps adenot.simps using A B by auto
next
  case (ACellNot h hs)
  show ?thesis
  proof (cases "length h = m")
    case True
    have A: "(\<exists>k \<in> set (cells_diff [h] (filter (\<lambda>h'. length h' = m) hs)). cell_match k t)
           \<longleftrightarrow> (\<exists>k \<in> set [h]. cell_match k t)
               \<and> (\<forall>h' \<in> set (filter (\<lambda>h'. length h' = m) hs). \<not> cell_match h' t)"
      by (rule cells_diff_correct[where m = m]) (auto simp: True)
    have B: "length t = m \<Longrightarrow>
        (\<forall>h' \<in> set (filter (\<lambda>h'. length h' = m) hs). \<not> cell_match h' t)
          \<longleftrightarrow> (\<forall>h' \<in> set hs. \<not> cell_match h' t)"
      by (fastforce dest: cell_match_length)
    have C: "cell_match h t \<Longrightarrow> length t = m" using True cell_match_length by fastforce
    show ?thesis unfolding ACellNot using A B C True by auto
  next
    case False
    hence "\<not> (length t = m \<and> t \<in> adenot (ACellNot h hs))"
      using cell_match_length by fastforce
    thus ?thesis unfolding ACellNot using False by auto
  qed
qed

text \<open>The bound-column selector of a cell.  The bound variable is de Bruijn @{term "0 :: nat"},
  and on a distinct column list it sits at @{term "index xs (0 :: nat)"} if anywhere.\<close>

definition zsel :: "nat list \<Rightarrow> cell \<Rightarrow> csel" where
  "zsel xs g = (if 0 \<in> set xs then g ! index xs 0 else CAny)"

lemma zsel_correct:
  assumes d: "distinct xs"
      and z: "\<And>p. p < length xs \<Longrightarrow> xs ! p = 0 \<Longrightarrow> t ! p = z"
  shows "(\<forall>p < length xs. xs ! p = 0 \<longrightarrow> t ! p \<in> cdenot (g ! p)) \<longleftrightarrow> z \<in> cdenot (zsel xs g)"
proof (cases "0 \<in> set xs")
  case False
  have L: "\<forall>p < length xs. xs ! p = 0 \<longrightarrow> t ! p \<in> cdenot (g ! p)"
  proof (intro allI impI)
    fix p assume p: "p < length xs" and x: "xs ! p = 0"
    have "0 \<in> set xs" using nth_mem[OF p] x by simp
    thus "t ! p \<in> cdenot (g ! p)" using False by simp
  qed
  show ?thesis using L unfolding zsel_def by (simp add: False)
next
  case True
  have p0: "index xs 0 < length xs" using True by (simp add: index_less_size_conv)
  have x0: "xs ! index xs 0 = 0" using True by simp
  show ?thesis
  proof
    assume "\<forall>p < length xs. xs ! p = 0 \<longrightarrow> t ! p \<in> cdenot (g ! p)"
    hence "t ! index xs 0 \<in> cdenot (g ! index xs 0)" using p0 x0 by blast
    moreover have "t ! index xs 0 = z" using z[OF p0 x0] .
    ultimately show "z \<in> cdenot (zsel xs g)" using True unfolding zsel_def by simp
  next
    assume a: "z \<in> cdenot (zsel xs g)"
    show "\<forall>p < length xs. xs ! p = 0 \<longrightarrow> t ! p \<in> cdenot (g ! p)"
    proof (intro allI impI)
      fix p assume p: "p < length xs" and x: "xs ! p = 0"
      have "index xs (xs ! p) = p" using d p by (rule index_nth_id)
      hence "p = index xs 0" using x by simp
      thus "t ! p \<in> cdenot (g ! p)" using a z[OF p x] True unfolding zsel_def by simp
    qed
  qed
qed

context selector
begin

lemma claimd_concat: "claimd (concat cs) = (\<Union>c \<in> set cs. claimd c)"
  by (auto simp: claimd_def)

end

subsubsection \<open>The branch construction\<close>

text \<open>One branch per subset of the normalised, positive stripes: the branch's claim confines a
  parent pair to EXACTLY the pairs whose applying stripes are that subset, and the branch's
  selector list collects the bound columns of the subset.  A branch survives when those bound
  columns jointly cover the value type.\<close>

fun ecyl_branches ::
  "nat \<Rightarrow> nat list \<Rightarrow> (cell \<times> region) list \<Rightarrow> (csel list \<times> (asel \<times> region) list) list" where
  "ecyl_branches N xs [] = [([], [(AAny, Region N [])])]"
| "ecyl_branches N xs (p # ps) = concat (map (\<lambda>(ss, c).
     [(zsel xs (fst p) # ss, A.claim_inter [(ACell (cyl_proj xs (fst p)), snd p)] c),
      (ss, A.claim_inter [(ANot [cyl_proj xs (fst p)], Region N []),
                          (AAny, region_compl_upto N (snd p))] c)])
     (ecyl_branches N xs ps))"

lemma ecyl_branches_ConsI1:
  "(ss', c') \<in> set (ecyl_branches N xs ps) \<Longrightarrow>
   (zsel xs (fst p) # ss', A.claim_inter [(ACell (cyl_proj xs (fst p)), snd p)] c')
     \<in> set (ecyl_branches N xs (p # ps))"
  by force

lemma ecyl_branches_ConsI2:
  "(ss', c') \<in> set (ecyl_branches N xs ps) \<Longrightarrow>
   (ss', A.claim_inter [(ANot [cyl_proj xs (fst p)], Region N []),
         (AAny, region_compl_upto N (snd p))] c')
     \<in> set (ecyl_branches N xs (p # ps))"
  by force

lemma ecyl_branches_ConsD:
  assumes "(ss, c) \<in> set (ecyl_branches N xs (p # ps))"
  obtains ss' c' where "(ss', c') \<in> set (ecyl_branches N xs ps)"
    and "(ss, c) = (zsel xs (fst p) # ss',
           A.claim_inter [(ACell (cyl_proj xs (fst p)), snd p)] c')
       \<or> (ss, c) = (ss', A.claim_inter [(ANot [cyl_proj xs (fst p)], Region N []),
           (AAny, region_compl_upto N (snd p))] c')"
proof -
  from assms obtain x where x: "x \<in> set (ecyl_branches N xs ps)"
    and m: "(ss, c) \<in> set ((\<lambda>(ss', c').
        [(zsel xs (fst p) # ss',
          A.claim_inter [(ACell (cyl_proj xs (fst p)), snd p)] c'),
         (ss', A.claim_inter [(ANot [cyl_proj xs (fst p)], Region N []),
               (AAny, region_compl_upto N (snd p))] c')]) x)"
    by auto
  obtain ss' c' where xeq: "x = (ss', c')" by (cases x) auto
  from m have "(ss, c) = (zsel xs (fst p) # ss',
                  A.claim_inter [(ACell (cyl_proj xs (fst p)), snd p)] c')
             \<or> (ss, c) = (ss', A.claim_inter [(ANot [cyl_proj xs (fst p)], Region N []),
                  (AAny, region_compl_upto N (snd p))] c')"
    unfolding xeq by auto
  thus ?thesis using that[of ss' c'] x[unfolded xeq] by blast
qed

text \<open>The recursion equation leaves the simpset here: inside an elimination premise it unfolds
  into a tuple-pattern existential that no automation re-proves.  Membership is handled ONLY
  through the three lemmas above.\<close>

declare ecyl_branches.simps(2) [simp del]

lemma ecyl_branches_bounded:
  assumes "(ss, c) \<in> set (ecyl_branches N xs ps)" and "(t, i) \<in> A.claimd c"
  shows "i < N"
  using assms
proof (induct ps arbitrary: ss c)
  case Nil
  thus ?case unfolding A.claimd_def by auto
next
  case (Cons p ps)
  from Cons.prems(1) obtain ss' c' where sc': "(ss', c') \<in> set (ecyl_branches N xs ps)"
    and disj: "(ss, c) = (zsel xs (fst p) # ss',
                  A.claim_inter [(ACell (cyl_proj xs (fst p)), snd p)] c')
             \<or> (ss, c) = (ss', A.claim_inter [(ANot [cyl_proj xs (fst p)], Region N []),
                  (AAny, region_compl_upto N (snd p))] c')"
    by (rule ecyl_branches_ConsD)
  from disj have "(t, i) \<in> A.claimd c'"
    using Cons.prems(2) A.claim_inter_correct by auto
  thus ?case using Cons.hyps[OF sc'] by simp
qed

text \<open>The partition property, stated once for an ARBITRARY branch predicate: a parent pair below
  the bound lies in exactly the branch indexed by its applying stripes, so testing any predicate
  over the surviving branches is testing it on that one selector list.\<close>

lemma ecyl_branches_split:
  assumes iN: "i < N"
  shows "(\<exists>(ss, c) \<in> set (ecyl_branches N xs ps). P ss \<and> (t, i) \<in> A.claimd c)
           \<longleftrightarrow> P (map (\<lambda>p. zsel xs (fst p))
                  (filter (\<lambda>p. cell_match (cyl_proj xs (fst p)) t \<and> i \<in> rdenot (snd p)) ps))"
proof (induct ps arbitrary: P)
  case Nil
  have "(t, i) \<in> A.claimd [(AAny, Region N [])]" using iN unfolding A.claimd_def by auto
  thus ?case by simp
next
  case (Cons p ps)
  let ?pos = "[(ACell (cyl_proj xs (fst p)), snd p)]"
  let ?neg = "[(ANot [cyl_proj xs (fst p)], Region N []),
               (AAny, region_compl_upto N (snd p))]"
  have posd: "(t, i) \<in> A.claimd ?pos
                \<longleftrightarrow> cell_match (cyl_proj xs (fst p)) t \<and> i \<in> rdenot (snd p)"
    unfolding A.claimd_def by auto
  have negd: "(t, i) \<in> A.claimd ?neg
                \<longleftrightarrow> \<not> (cell_match (cyl_proj xs (fst p)) t \<and> i \<in> rdenot (snd p))"
    using iN unfolding A.claimd_def by (auto simp: region_compl_upto_correct)
  show ?case
  proof (cases "cell_match (cyl_proj xs (fst p)) t \<and> i \<in> rdenot (snd p)")
    case True
    have "(\<exists>(ss, c) \<in> set (ecyl_branches N xs (p # ps)). P ss \<and> (t, i) \<in> A.claimd c)
            \<longleftrightarrow> (\<exists>(ss, c) \<in> set (ecyl_branches N xs ps).
                   P (zsel xs (fst p) # ss) \<and> (t, i) \<in> A.claimd c)"
    proof
      assume "\<exists>(ss, c) \<in> set (ecyl_branches N xs (p # ps)). P ss \<and> (t, i) \<in> A.claimd c"
      then obtain ss c where sc: "(ss, c) \<in> set (ecyl_branches N xs (p # ps))"
        and Ps: "P ss" and mc: "(t, i) \<in> A.claimd c" by auto
      from sc obtain ss' c' where sc': "(ss', c') \<in> set (ecyl_branches N xs ps)"
        and disj: "(ss, c) = (zsel xs (fst p) # ss', A.claim_inter ?pos c')
                 \<or> (ss, c) = (ss', A.claim_inter ?neg c')"
        by (rule ecyl_branches_ConsD)
      from disj have "P (zsel xs (fst p) # ss') \<and> (t, i) \<in> A.claimd c'"
        using Ps mc True posd negd A.claim_inter_correct by auto
      thus "\<exists>(ss, c) \<in> set (ecyl_branches N xs ps).
              P (zsel xs (fst p) # ss) \<and> (t, i) \<in> A.claimd c"
        using sc' by auto
    next
      assume "\<exists>(ss, c) \<in> set (ecyl_branches N xs ps).
                P (zsel xs (fst p) # ss) \<and> (t, i) \<in> A.claimd c"
      then obtain ss' c' where sc': "(ss', c') \<in> set (ecyl_branches N xs ps)"
        and Ps: "P (zsel xs (fst p) # ss')" and mc: "(t, i) \<in> A.claimd c'" by auto
      have "(t, i) \<in> A.claimd (A.claim_inter ?pos c')"
        using A.claim_inter_correct posd True mc by auto
      moreover have "(zsel xs (fst p) # ss', A.claim_inter ?pos c')
                       \<in> set (ecyl_branches N xs (p # ps))"
        by (rule ecyl_branches_ConsI1[OF sc'])
      ultimately show "\<exists>(ss, c) \<in> set (ecyl_branches N xs (p # ps)).
                         P ss \<and> (t, i) \<in> A.claimd c"
        using Ps by auto
    qed
    also have "... \<longleftrightarrow> P (zsel xs (fst p) # map (\<lambda>p. zsel xs (fst p))
                     (filter (\<lambda>p. cell_match (cyl_proj xs (fst p)) t
                                  \<and> i \<in> rdenot (snd p)) ps))"
      by (rule Cons.hyps)
    finally show ?thesis using True by simp
  next
    case False
    have "(\<exists>(ss, c) \<in> set (ecyl_branches N xs (p # ps)). P ss \<and> (t, i) \<in> A.claimd c)
            \<longleftrightarrow> (\<exists>(ss, c) \<in> set (ecyl_branches N xs ps). P ss \<and> (t, i) \<in> A.claimd c)"
    proof
      assume "\<exists>(ss, c) \<in> set (ecyl_branches N xs (p # ps)). P ss \<and> (t, i) \<in> A.claimd c"
      then obtain ss c where sc: "(ss, c) \<in> set (ecyl_branches N xs (p # ps))"
        and Ps: "P ss" and mc: "(t, i) \<in> A.claimd c" by auto
      from sc obtain ss' c' where sc': "(ss', c') \<in> set (ecyl_branches N xs ps)"
        and disj: "(ss, c) = (zsel xs (fst p) # ss', A.claim_inter ?pos c')
                 \<or> (ss, c) = (ss', A.claim_inter ?neg c')"
        by (rule ecyl_branches_ConsD)
      from disj have "P ss' \<and> (t, i) \<in> A.claimd c'"
        using Ps mc False posd negd A.claim_inter_correct by auto
      thus "\<exists>(ss, c) \<in> set (ecyl_branches N xs ps). P ss \<and> (t, i) \<in> A.claimd c"
        using sc' by auto
    next
      assume "\<exists>(ss, c) \<in> set (ecyl_branches N xs ps). P ss \<and> (t, i) \<in> A.claimd c"
      then obtain ss' c' where sc': "(ss', c') \<in> set (ecyl_branches N xs ps)"
        and Ps: "P ss'" and mc: "(t, i) \<in> A.claimd c'" by auto
      have "(t, i) \<in> A.claimd (A.claim_inter ?neg c')"
        using A.claim_inter_correct negd False mc by auto
      moreover have "(ss', A.claim_inter ?neg c') \<in> set (ecyl_branches N xs (p # ps))"
        by (rule ecyl_branches_ConsI2[OF sc'])
      ultimately show "\<exists>(ss, c) \<in> set (ecyl_branches N xs (p # ps)).
                         P ss \<and> (t, i) \<in> A.claimd c"
        using Ps by auto
    qed
    also have "... \<longleftrightarrow> P (map (\<lambda>p. zsel xs (fst p))
                     (filter (\<lambda>p. cell_match (cyl_proj xs (fst p)) t
                                  \<and> i \<in> rdenot (snd p)) ps))"
      by (rule Cons.hyps)
    finally have C: "(\<exists>(ss, c) \<in> set (ecyl_branches N xs (p # ps)).
                        P ss \<and> (t, i) \<in> A.claimd c)
        \<longleftrightarrow> P (map (\<lambda>q. zsel xs (fst q))
             (filter (\<lambda>q. cell_match (cyl_proj xs (fst q)) t \<and> i \<in> rdenot (snd q)) ps))" .
    have F: "filter (\<lambda>q. cell_match (cyl_proj xs (fst q)) t \<and> i \<in> rdenot (snd q)) (p # ps)
               = filter (\<lambda>q. cell_match (cyl_proj xs (fst q)) t \<and> i \<in> rdenot (snd q)) ps"
      using False by auto
    show ?thesis unfolding F using C by simp
  qed
qed

definition acyl_exact :: "nat \<Rightarrow> nat list \<Rightarrow> (asel \<times> region) list \<Rightarrow> (asel \<times> region) list" where
  "acyl_exact N xs c = concat (map snd (filter (\<lambda>b. csels_cover (fst b))
     (ecyl_branches N xs
        (concat (map (\<lambda>p. map (\<lambda>g. (g, snd p)) (anorm (length xs) (fst p))) c)))))"

text \<open>THE EXACTNESS THEOREM.  Under the window bound that every claim's region respects anyway,
  the operation's output is EQUAL to the true cylinder, the same set that
  @{thm [source] acyl_sound_all} only bounds from above.  What was lost at @{const Exists} by
  under-approximating is recovered; the remaining gaps to @{const finest_rt} are the escapes.\<close>

subsection \<open>The sweeps, lifted to claims\<close>

text \<open>@{const region_since} and @{const region_until} take ONE region per child, but a claim
  gives each TUPLE its own region: the union of the regions of the stripes the tuple matches.  The
  lift therefore partitions the tuple space by the match vector, sweeps once per branch pair with
  the branch's folded regions, and guards each output stripe by the branch.  The cost is again
  exponential in the stripe count, and again inherently so, since the swept region genuinely
  depends on which stripes apply.  For stripes that are pairwise disjoint it degenerates to one
  live branch per tuple.\<close>

definition aden :: "asel list \<Rightarrow> event_data list set" where
  "aden as = (\<Union>a \<in> set as. adenot a)"

lemma aden_single [simp]: "aden [a] = adenot a"
  by (simp add: aden_def)

text \<open>The region a claim assigns to one tuple, as a SYNTACTIC fold, so that the partition lemma
  can speak about it under an arbitrary predicate.\<close>

definition tregion :: "event_data list \<Rightarrow> (asel \<times> region) list \<Rightarrow> region" where
  "tregion t ps = foldr (\<lambda>p R. region_union (snd p) R)
                    (filter (\<lambda>p. t \<in> adenot (fst p)) ps) (Region 0 [])"

lemma tregion_Nil [simp]: "tregion t [] = Region 0 []"
  by (simp add: tregion_def)

subsubsection \<open>The tuple-space partition\<close>

text \<open>The partition property, again for an ARBITRARY branch predicate: a tuple lies in exactly
  the branch of its match vector, and that branch's region is the tuple's @{const tregion}.\<close>

subsubsection \<open>The generic sweep and its two instances\<close>

lemma in_set_concat_map:
  "x \<in> set L \<Longrightarrow> q \<in> set (F x) \<Longrightarrow> q \<in> set (concat (map F L))"
  by (induct L) auto

text \<open>Exactness of both lifts: the right-hand sides are the @{const RSS} clauses for
  @{const Since} and @{const Until} verbatim, with the recursive occurrences replaced by the child
  claims' denotations and the window bound in front.\<close>

subsection \<open>Column relocation\<close>

text \<open>A child of a binary clause speaks over its own free-variable list, the parent over the
  merged one.  Relocation moves a claim from columns @{term xs} to columns @{term zs} with
  @{term "set xs \<subseteq> set zs"}: each cell keeps its selector at the column of the same VARIABLE and
  is wildcard on the new columns.  A cell of the wrong arity denotes nothing on the child's
  tuples, so a positive one drops its stripe and a negated one drops out of its exclusion list,
  the same discipline as @{const anorm}.\<close>

definition cell_relo :: "nat list \<Rightarrow> nat list \<Rightarrow> cell \<Rightarrow> cell" where
  "cell_relo xs zs g = map (\<lambda>y. if y \<in> set xs then g ! index xs y else CAny) zs"

lemma cell_relo_match:
  assumes sub: "set xs \<subseteq> set zs" and dx: "distinct xs" and dz: "distinct zs"
      and lg: "length g = length xs" and lt: "length t = length zs"
  shows "cell_match (cell_relo xs zs g) t
           \<longleftrightarrow> cell_match g (map (\<lambda>x. t ! index zs x) xs)"
proof
  assume m: "cell_match (cell_relo xs zs g) t"
  have step: "map (\<lambda>x. t ! index zs x) xs ! q \<in> cdenot (g ! q)" if q: "q < length xs" for q
  proof -
    have mem: "xs ! q \<in> set zs" using sub q nth_mem by blast
    have pl: "index zs (xs ! q) < length zs" using mem by (simp add: index_less_size_conv)
    have zp: "zs ! index zs (xs ! q) = xs ! q" using mem by simp
    have sel: "cell_relo xs zs g ! index zs (xs ! q) = g ! index xs (xs ! q)"
      unfolding cell_relo_def using pl zp q nth_mem by simp
    have ix: "index xs (xs ! q) = q" using dx q by (rule index_nth_id)
    have "t ! index zs (xs ! q) \<in> cdenot (cell_relo xs zs g ! index zs (xs ! q))"
      using m pl lt unfolding cell_match_def cell_relo_def by simp
    thus ?thesis using sel ix q by simp
  qed
  show "cell_match g (map (\<lambda>x. t ! index zs x) xs)"
    unfolding cell_match_def using lg step by simp
next
  assume m: "cell_match g (map (\<lambda>x. t ! index zs x) xs)"
  have step: "t ! p \<in> cdenot (cell_relo xs zs g ! p)" if p: "p < length zs" for p
  proof (cases "zs ! p \<in> set xs")
    case False
    thus ?thesis unfolding cell_relo_def using p by simp
  next
    case True
    have ql: "index xs (zs ! p) < length xs" using True by (simp add: index_less_size_conv)
    have xq: "xs ! index xs (zs ! p) = zs ! p" using True by simp
    have sel: "cell_relo xs zs g ! p = g ! index xs (zs ! p)"
      unfolding cell_relo_def using p True by simp
    have "map (\<lambda>x. t ! index zs x) xs ! index xs (zs ! p)
            \<in> cdenot (g ! index xs (zs ! p))"
      using m ql unfolding cell_match_def by simp
    hence "t ! index zs (zs ! p) \<in> cdenot (g ! index xs (zs ! p))"
      using ql xq by simp
    thus ?thesis using sel index_nth_id[OF dz p] by simp
  qed
  show "cell_match (cell_relo xs zs g) t"
    unfolding cell_match_def using lt step by (simp add: cell_relo_def)
qed

fun asel_relo :: "nat list \<Rightarrow> nat list \<Rightarrow> asel \<Rightarrow> asel list" where
  "asel_relo xs zs AAny = [ACell (any_cell (length zs))]"
| "asel_relo xs zs (ACell g) =
     (if length g = length xs then [ACell (cell_relo xs zs g)] else [])"
| "asel_relo xs zs (ANot gs) =
     [ACellNot (any_cell (length zs))
        (map (cell_relo xs zs) (filter (\<lambda>h. length h = length xs) gs))]"
| "asel_relo xs zs (ACellNot g gs) =
     (if length g = length xs
      then [ACellNot (cell_relo xs zs g)
              (map (cell_relo xs zs) (filter (\<lambda>h. length h = length xs) gs))]
      else [])"

lemma asel_relo_correct:
  assumes sub: "set xs \<subseteq> set zs" and dx: "distinct xs" and dz: "distinct zs"
      and lt: "length t = length zs"
  shows "(\<exists>a' \<in> set (asel_relo xs zs a). t \<in> adenot a')
           \<longleftrightarrow> map (\<lambda>x. t ! index zs x) xs \<in> adenot a"
proof (cases a)
  case AAny thus ?thesis using lt by simp
next
  case (ACell g)
  show ?thesis
  proof (cases "length g = length xs")
    case True
    thus ?thesis unfolding ACell
      using cell_relo_match[OF sub dx dz True lt] by simp
  next
    case False
    have "\<not> cell_match g (map (\<lambda>x. t ! index zs x) xs)"
      using False cell_match_length by fastforce
    thus ?thesis unfolding ACell using False by simp
  qed
next
  case (ANot gs)
  have per: "\<not> cell_match (cell_relo xs zs h) t \<longleftrightarrow> \<not> cell_match h (map (\<lambda>x. t ! index zs x) xs)"
    if h: "h \<in> set gs" "length h = length xs" for h
    using cell_relo_match[OF sub dx dz that(2) lt] by simp
  have vac: "\<not> cell_match h (map (\<lambda>x. t ! index zs x) xs)"
    if h: "h \<in> set gs" "length h \<noteq> length xs" for h
    using that(2) cell_match_length by fastforce
  show ?thesis unfolding ANot using per vac lt by auto
next
  case (ACellNot g gs)
  have per: "\<not> cell_match (cell_relo xs zs h) t \<longleftrightarrow> \<not> cell_match h (map (\<lambda>x. t ! index zs x) xs)"
    if h: "h \<in> set gs" "length h = length xs" for h
    using cell_relo_match[OF sub dx dz that(2) lt] by simp
  have vac: "\<not> cell_match h (map (\<lambda>x. t ! index zs x) xs)"
    if h: "h \<in> set gs" "length h \<noteq> length xs" for h
    using that(2) cell_match_length by fastforce
  show ?thesis
  proof (cases "length g = length xs")
    case True
    thus ?thesis unfolding ACellNot
      using cell_relo_match[OF sub dx dz True lt] per vac by auto
  next
    case False
    have "\<not> cell_match g (map (\<lambda>x. t ! index zs x) xs)"
      using False cell_match_length by fastforce
    thus ?thesis unfolding ACellNot using False by simp
  qed
qed

definition claim_relo ::
  "nat list \<Rightarrow> nat list \<Rightarrow> (asel \<times> region) list \<Rightarrow> (asel \<times> region) list" where
  "claim_relo xs zs c = concat (map (\<lambda>p. map (\<lambda>a. (a, snd p)) (asel_relo xs zs (fst p))) c)"

lemma asel_relo_arity:
  assumes "a' \<in> set (asel_relo xs zs a)" and "t \<in> adenot a'"
  shows "length t = length zs"
proof (cases a)
  case AAny thus ?thesis using assms by auto
next
  case (ACell g)
  from assms have "cell_match (cell_relo xs zs g) t"
    unfolding ACell by (auto split: if_splits)
  thus ?thesis using cell_match_length by (fastforce simp: cell_relo_def)
next
  case (ANot gs) thus ?thesis using assms by auto
next
  case (ACellNot g gs)
  from assms have "cell_match (cell_relo xs zs g) t"
    unfolding ACellNot by (auto split: if_splits)
  thus ?thesis using cell_match_length by (fastforce simp: cell_relo_def)
qed

lemma claim_relo_claimd:
  assumes sub: "set xs \<subseteq> set zs" and dx: "distinct xs" and dz: "distinct zs"
  shows "A.claimd (claim_relo xs zs c)
     = {(t, i). length t = length zs \<and> (perm_tuple zs xs t, i) \<in> A.claimd c}"
proof -
  have pt: "perm_tuple zs xs t = map (\<lambda>x. t ! index zs x) xs" for t
    by (simp add: perm_tuple_def comp_def)
  have main: "(t, i) \<in> A.claimd (claim_relo xs zs c)
                \<longleftrightarrow> length t = length zs \<and> (perm_tuple zs xs t, i) \<in> A.claimd c" for t i
  proof
    assume "(t, i) \<in> A.claimd (claim_relo xs zs c)"
    then obtain p a' where p: "p \<in> set c" and a': "a' \<in> set (asel_relo xs zs (fst p))"
      and ta: "t \<in> adenot a'" and iq: "i \<in> rdenot (snd p)"
      unfolding A.claimd_def claim_relo_def by auto
    have lt: "length t = length zs" by (rule asel_relo_arity[OF a' ta])
    have "map (\<lambda>x. t ! index zs x) xs \<in> adenot (fst p)"
      using asel_relo_correct[OF sub dx dz lt, of "fst p"] a' ta by auto
    thus "length t = length zs \<and> (perm_tuple zs xs t, i) \<in> A.claimd c"
      using lt p iq unfolding A.claimd_def pt by auto
  next
    assume a: "length t = length zs \<and> (perm_tuple zs xs t, i) \<in> A.claimd c"
    hence lt: "length t = length zs" by simp
    from a obtain p where p: "p \<in> set c"
      and ma: "perm_tuple zs xs t \<in> adenot (fst p)" and iq: "i \<in> rdenot (snd p)"
      unfolding A.claimd_def by auto
    obtain a' where a': "a' \<in> set (asel_relo xs zs (fst p))" and ta: "t \<in> adenot a'"
      using asel_relo_correct[OF sub dx dz lt, of "fst p"] ma unfolding pt by auto
    have "(a', snd p) \<in> set (claim_relo xs zs c)"
      unfolding claim_relo_def
      by (rule in_set_concat_map[OF p])
         (use imageI[OF a', of "\<lambda>a. (a, snd p)"] in simp)
    thus "(t, i) \<in> A.claimd (claim_relo xs zs c)"
      using ta iq by (auto simp: A.claimd_def intro!: bexI[of _ "(a', snd p)"])
  qed
  show ?thesis
  proof (rule set_eqI)
    fix x show "x \<in> A.claimd (claim_relo xs zs c)
                  \<longleftrightarrow> x \<in> {(t, i). length t = length zs \<and> (perm_tuple zs xs t, i) \<in> A.claimd c}"
    proof (cases x)
      case (Pair t i)
      show ?thesis unfolding Pair using main[of t i] by simp
    qed
  qed
qed

subsection \<open>Window bounds, as an invariant\<close>

definition bclaim :: "nat \<Rightarrow> ('s \<times> region) list \<Rightarrow> bool" where
  "bclaim N c \<longleftrightarrow> (\<forall>p \<in> set c. rdenot (snd p) \<subseteq> {0 ..< N})"

lemma bclaim_union: "bclaim N c \<Longrightarrow> bclaim N d \<Longrightarrow> bclaim N (A.claim_union c d)"
  by (auto simp: bclaim_def A.claim_union_def)

lemma fold_max_acc: "(a :: nat) \<le> fold max l a"
proof (induct l arbitrary: a)
  case Nil show ?case by simp
next
  case (Cons x l)
  have "a \<le> max x a" by simp
  also have "\<dots> \<le> fold max l (max x a)" by (rule Cons.hyps)
  finally show ?case by simp
qed

lemma fold_max_elem:
  assumes "x \<in> set l"
  shows "(x :: nat) \<le> fold max l a"
  using assms
proof (induct l arbitrary: a)
  case Nil thus ?case by simp
next
  case (Cons y l)
  show ?case
  proof (cases "x = y")
    case True
    have "x \<le> max y a" using True by simp
    also have "\<dots> \<le> fold max l (max y a)" by (rule fold_max_acc)
    finally show ?thesis by simp
  next
    case False
    hence "x \<in> set l" using Cons.prems by simp
    thus ?thesis using Cons.hyps by simp
  qed
qed

definition rbound :: "region \<Rightarrow> nat" where
  "rbound R = fold max (map (\<lambda>p. Suc (snd p)) (rgaps R)) (rhull R)"

lemma rdenot_rbound: "rdenot R \<subseteq> {0 ..< rbound R}"
proof
  fix i assume "i \<in> rdenot R"
  hence "i < rhull R \<or> (\<exists>p \<in> set (rgaps R). fst p \<le> i \<and> i \<le> snd p)"
    unfolding rdenot_alt by auto
  thus "i \<in> {0 ..< rbound R}"
  proof
    assume "i < rhull R"
    also have "rhull R \<le> rbound R" unfolding rbound_def by (rule fold_max_acc)
    finally show ?thesis by simp
  next
    assume "\<exists>p \<in> set (rgaps R). fst p \<le> i \<and> i \<le> snd p"
    then obtain p where p: "p \<in> set (rgaps R)" and le: "i \<le> snd p" by auto
    have "Suc (snd p) \<in> set (map (\<lambda>p. Suc (snd p)) (rgaps R))" using p by force
    hence "Suc (snd p) \<le> rbound R" unfolding rbound_def by (rule fold_max_elem)
    thus ?thesis using le by simp
  qed
qed

definition cbound :: "('s \<times> region) list \<Rightarrow> nat" where
  "cbound c = fold max (map (\<lambda>p. rbound (snd p)) c) 0"

lemma bclaim_cbound: "bclaim (cbound c) c"
  unfolding bclaim_def
proof (intro ballI)
  fix p assume p: "p \<in> set c"
  have "rbound (snd p) \<in> set (map (\<lambda>q. rbound (snd q)) c)" using p by force
  hence "rbound (snd p) \<le> cbound c" unfolding cbound_def by (rule fold_max_elem)
  thus "rdenot (snd p) \<subseteq> {0 ..< cbound c}" using rdenot_rbound[of "snd p"] by auto
qed

lemma claimd_bclaim_lt:
  assumes "bclaim N c" and "(t, i) \<in> A.claimd c"
  shows "i < N"
  using assms unfolding bclaim_def A.claimd_def by fastforce

context selector
begin

lemma claim_inter_regionsE:
  assumes "q \<in> set (claim_inter c d)"
  obtains p p' where "p \<in> set c" and "p' \<in> set d"
    and "snd q = region_inter (snd p) (snd p')"
proof -
  from assms obtain p p' t where p: "p \<in> set c" and p': "p' \<in> set d"
    and qe: "q = (t, region_inter (snd p) (snd p'))"
    unfolding claim_inter_def by auto
  show thesis using that[OF p p'] qe by simp
qed

end

lemma bclaim_inter2: "bclaim N d \<Longrightarrow> bclaim N (A.claim_inter c d)"
proof (unfold bclaim_def, intro ballI)
  fix q assume b: "\<forall>p \<in> set d. rdenot (snd p) \<subseteq> {0 ..< N}"
    and q: "q \<in> set (A.claim_inter c d)"
  from q obtain p p' where "p \<in> set c" and p: "p' \<in> set d"
    and eq: "snd q = region_inter (snd p) (snd p')"
    by (rule A.claim_inter_regionsE)
  have "rdenot (snd p') \<subseteq> {0 ..< N}" using b p by blast
  thus "rdenot (snd q) \<subseteq> {0 ..< N}" unfolding eq region_inter_correct by blast
qed

lemma bclaim_relo: "bclaim N c \<Longrightarrow> bclaim N (claim_relo xs zs c)"
  by (auto simp: bclaim_def claim_relo_def)

lemma ecyl_branches_bclaim:
  assumes "(ss, cl) \<in> set (ecyl_branches N xs ps)"
  shows "bclaim N cl"
  using assms
proof (induct ps arbitrary: ss cl)
  case Nil
  thus ?case by (auto simp: bclaim_def)
next
  case (Cons p ps)
  from Cons.prems obtain ss' cl' where sc': "(ss', cl') \<in> set (ecyl_branches N xs ps)"
    and disj: "(ss, cl) = (zsel xs (fst p) # ss',
                  A.claim_inter [(ACell (cyl_proj xs (fst p)), snd p)] cl')
             \<or> (ss, cl) = (ss', A.claim_inter [(ANot [cyl_proj xs (fst p)], Region N []),
                  (AAny, region_compl_upto N (snd p))] cl')"
    by (rule ecyl_branches_ConsD)
  from disj show ?case using bclaim_inter2[OF Cons.hyps[OF sc']] by auto
qed

lemma bclaim_acyl_exact: "bclaim N (acyl_exact N xs c)"
proof (unfold bclaim_def, intro ballI)
  fix q assume "q \<in> set (acyl_exact N xs c)"
  then obtain ss cl where "(ss, cl) \<in> set (ecyl_branches N xs
      (concat (map (\<lambda>p. map (\<lambda>g. (g, snd p)) (anorm (length xs) (fst p))) c)))"
    and "q \<in> set cl"
    unfolding acyl_exact_def by auto
  thus "rdenot (snd q) \<subseteq> {0 ..< N}"
    using ecyl_branches_bclaim unfolding bclaim_def by blast
qed

subsection \<open>The clause operations at the slice level\<close>

subsection \<open>The four unary windows\<close>

subsection \<open>Exactness at the time-point-uniform clauses\<close>

text \<open>The arity now lives in the SELECTOR, so an all-tuples-of-this-arity claim is one stripe and
  needs no separate width parameter.\<close>

text \<open>Because being heard of is downward closed (@{thm [source] known_antimono}), the heard-of set
  is a prefix, so the @{const Equality} claim is carried by the hull ALONE, with no gaps.  One
  number represents it exactly, and that number is the operator's high-water mark.\<close>

section \<open>Compiling the atoms\<close>

subsection \<open>Preimage of a cell under a term pattern\<close>

text \<open>Folding column selectors into their meet.  Each @{const csel_inter} has at most one
  element, so the fold has at most one, and an empty fold means an empty meet.\<close>

fun csel_fold :: "csel list \<Rightarrow> csel list" where
  "csel_fold [] = [CAny]"
| "csel_fold (s # ss) = concat (map (csel_inter s) (csel_fold ss))"

lemma csel_fold_correct:
  "(\<exists>u \<in> set (csel_fold ss). x \<in> cdenot u) \<longleftrightarrow> (\<forall>s \<in> set ss. x \<in> cdenot s)"
proof (induct ss)
  case Nil show ?case by simp
next
  case (Cons s ss)
  have per: "(\<exists>u \<in> set (csel_inter s u'). x \<in> cdenot u) \<longleftrightarrow> x \<in> cdenot s \<and> x \<in> cdenot u'"
    for u' using csel_inter_correct[of s u'] by blast
  have "(\<exists>u \<in> set (csel_fold (s # ss)). x \<in> cdenot u)
          \<longleftrightarrow> (\<exists>u' \<in> set (csel_fold ss). \<exists>u \<in> set (csel_inter s u'). x \<in> cdenot u)"
    by auto
  also have "... \<longleftrightarrow> x \<in> cdenot s \<and> (\<exists>u' \<in> set (csel_fold ss). x \<in> cdenot u')"
    unfolding per by blast
  also have "... \<longleftrightarrow> x \<in> cdenot s \<and> (\<forall>s' \<in> set ss. x \<in> cdenot s')"
    unfolding Cons.hyps ..
  finally show ?case by simp
qed

text \<open>The cross product of per-column selector lists, as cells.\<close>

lemma forall_Suc_split: "(\<forall>q < Suc n. P q) \<longleftrightarrow> P 0 \<and> (\<forall>q < n. P (Suc q))"
  using less_Suc_eq_0_disj by auto

fun cells_cross :: "csel list list \<Rightarrow> cell list" where
  "cells_cross [] = [[]]"
| "cells_cross (us # uss) = concat (map (\<lambda>u. map ((#) u) (cells_cross uss)) us)"

lemma cells_cross_correct:
  "(\<exists>h \<in> set (cells_cross uss). cell_match h t)
     \<longleftrightarrow> (length t = length uss \<and> (\<forall>q < length uss. \<exists>u \<in> set (uss ! q). t ! q \<in> cdenot u))"
proof (induct uss arbitrary: t)
  case Nil thus ?case by auto
next
  case (Cons us uss)
  show ?case
  proof (cases t)
    case Nil thus ?thesis by auto
  next
    case (Cons x t')
    have "(\<exists>h \<in> set (cells_cross (us # uss)). cell_match h (x # t'))
            \<longleftrightarrow> ((\<exists>u \<in> set us. x \<in> cdenot u) \<and> (\<exists>h' \<in> set (cells_cross uss). cell_match h' t'))"
      by auto
    also have "... \<longleftrightarrow> ((\<exists>u \<in> set us. x \<in> cdenot u)
        \<and> length t' = length uss \<and> (\<forall>q < length uss. \<exists>u \<in> set (uss ! q). t' ! q \<in> cdenot u))"
      unfolding Cons.hyps ..
    also have "... \<longleftrightarrow> (length (x # t') = length (us # uss)
        \<and> (\<forall>q < length (us # uss). \<exists>u \<in> set ((us # uss) ! q). (x # t') ! q \<in> cdenot u))"
      by (auto simp: forall_Suc_split)
    finally show ?thesis unfolding Cons .
  qed
qed

text \<open>The term substitution on tuples: what the fact-tuple of a valuation looks like as a
  function of the valuation's OWN tuple over the atom's free-variable columns.\<close>

definition tsubst :: "nat list \<Rightarrow> Formula.trm list \<Rightarrow> event_data list \<Rightarrow> event_data list" where
  "tsubst xs ts t = map (\<lambda>tm. case tm of Formula.Var x \<Rightarrow> t ! index xs x
                               | Formula.Const c \<Rightarrow> c | _ \<Rightarrow> undefined) ts"

lemma tsubst_length [simp]: "length (tsubst xs ts t) = length ts"
  by (simp add: tsubst_def)

lemma tsubst_nth: "p < length ts \<Longrightarrow> tsubst xs ts t ! p
    = (case ts ! p of Formula.Var x \<Rightarrow> t ! index xs x | Formula.Const c \<Rightarrow> c | _ \<Rightarrow> undefined)"
  by (simp add: tsubst_def)

definition cell_pre :: "nat list \<Rightarrow> Formula.trm list \<Rightarrow> cell \<Rightarrow> cell list" where
  "cell_pre xs ts g =
     (if length g = length ts
         \<and> (\<forall>p < length ts. \<forall>c. ts ! p = Formula.Const c \<longrightarrow> c \<in> cdenot (g ! p))
      then cells_cross (map (\<lambda>q. csel_fold
             (map ((!) g) (filter (\<lambda>p. ts ! p = Formula.Var (xs ! q)) [0 ..< length ts])))
             [0 ..< length xs])
      else [])"

lemma cell_pre_correct:
  assumes wf: "\<forall>tm \<in> set ts. Formula.is_Const tm \<or> Formula.is_Var tm"
      and fvs: "\<And>x. Formula.Var x \<in> set ts \<Longrightarrow> x \<in> set xs"
      and dx: "distinct xs"
      and lt: "length t = length xs"
  shows "(\<exists>h \<in> set (cell_pre xs ts g). cell_match h t) \<longleftrightarrow> cell_match g (tsubst xs ts t)"
proof (cases "length g = length ts
        \<and> (\<forall>p < length ts. \<forall>c. ts ! p = Formula.Const c \<longrightarrow> c \<in> cdenot (g ! p))")
  case False
  have "\<not> cell_match g (tsubst xs ts t)"
  proof
    assume m: "cell_match g (tsubst xs ts t)"
    have lg: "length g = length ts" using m unfolding cell_match_def by simp
    have all: "\<forall>k < length ts. tsubst xs ts t ! k \<in> cdenot (g ! k)"
      using m unfolding cell_match_def by simp
    have "c \<in> cdenot (g ! p)" if p: "p < length ts" and c: "ts ! p = Formula.Const c" for p c
    proof -
      have "tsubst xs ts t ! p \<in> cdenot (g ! p)" using all p by blast
      thus ?thesis using tsubst_nth[OF p] c by simp
    qed
    thus False using False lg by blast
  qed
  thus ?thesis unfolding cell_pre_def using False by auto
next
  case True
  hence lg: "length g = length ts"
    and cc: "\<And>p c. p < length ts \<Longrightarrow> ts ! p = Formula.Const c \<Longrightarrow> c \<in> cdenot (g ! p)" by blast+
  let ?cols = "\<lambda>q. map ((!) g) (filter (\<lambda>p. ts ! p = Formula.Var (xs ! q)) [0 ..< length ts])"
  have colmem: "s \<in> set (?cols q) \<longleftrightarrow> (\<exists>p < length ts. ts ! p = Formula.Var (xs ! q) \<and> s = g ! p)"
    for s q by auto
  have cpre: "cell_pre xs ts g
                = cells_cross (map (\<lambda>q. csel_fold (?cols q)) [0 ..< length xs])"
    unfolding cell_pre_def using True by simp
  have L: "(\<exists>h \<in> set (cell_pre xs ts g). cell_match h t)
             \<longleftrightarrow> (\<forall>q < length xs. \<forall>s \<in> set (?cols q). t ! q \<in> cdenot s)"
  proof -
    have per: "(\<exists>u \<in> set (csel_fold (?cols q)). t ! q \<in> cdenot u)
                 \<longleftrightarrow> (\<forall>s \<in> set (?cols q). t ! q \<in> cdenot s)" for q
      by (rule csel_fold_correct)
    have "(\<exists>h \<in> set (cell_pre xs ts g). cell_match h t)
            \<longleftrightarrow> (length t = length xs
                 \<and> (\<forall>q < length xs. \<exists>u \<in> set (csel_fold (?cols q)). t ! q \<in> cdenot u))"
      unfolding cpre using cells_cross_correct[of "map (\<lambda>q. csel_fold (?cols q)) [0 ..< length xs]" t]
      by simp
    also have "... \<longleftrightarrow> (\<forall>q < length xs. \<forall>s \<in> set (?cols q). t ! q \<in> cdenot s)"
      using lt per by simp
    finally show ?thesis .
  qed
  have R: "cell_match g (tsubst xs ts t)
             \<longleftrightarrow> (\<forall>p < length ts. \<forall>x. ts ! p = Formula.Var x \<longrightarrow> t ! index xs x \<in> cdenot (g ! p))"
  proof
    assume m: "cell_match g (tsubst xs ts t)"
    have all: "\<forall>k < length ts. tsubst xs ts t ! k \<in> cdenot (g ! k)"
      using m unfolding cell_match_def by simp
    show "\<forall>p < length ts. \<forall>x. ts ! p = Formula.Var x \<longrightarrow> t ! index xs x \<in> cdenot (g ! p)"
    proof (intro allI impI)
      fix p x assume p: "p < length ts" and px: "ts ! p = Formula.Var x"
      have "tsubst xs ts t ! p \<in> cdenot (g ! p)" using all p by blast
      thus "t ! index xs x \<in> cdenot (g ! p)" using tsubst_nth[OF p] px by simp
    qed
  next
    assume vp: "\<forall>p < length ts. \<forall>x. ts ! p = Formula.Var x \<longrightarrow> t ! index xs x \<in> cdenot (g ! p)"
    have step: "tsubst xs ts t ! k \<in> cdenot (g ! k)" if k: "k < length ts" for k
    proof -
      have tk: "ts ! k \<in> set ts" using k by (rule nth_mem)
      show ?thesis
      proof (cases "ts ! k")
        case (Var x)
        have "t ! index xs x \<in> cdenot (g ! k)" using vp k Var by blast
        thus ?thesis using tsubst_nth[OF k] Var by simp
      next
        case (Const c)
        have "c \<in> cdenot (g ! k)" using cc k Const by blast
        thus ?thesis using tsubst_nth[OF k] Const by simp
      qed (use wf tk in auto)
    qed
    show "cell_match g (tsubst xs ts t)"
      unfolding cell_match_def using lg step by simp
  qed
  have bridge: "(\<forall>q < length xs. \<forall>s \<in> set (?cols q). t ! q \<in> cdenot s)
                  \<longleftrightarrow> (\<forall>p < length ts. \<forall>x. ts ! p = Formula.Var x \<longrightarrow> t ! index xs x \<in> cdenot (g ! p))"
  proof (intro iffI allI impI)
    fix p x assume a: "\<forall>q < length xs. \<forall>s \<in> set (?cols q). t ! q \<in> cdenot s"
      and p: "p < length ts" and px: "ts ! p = Formula.Var x"
    have x: "x \<in> set xs" using fvs px p nth_mem by metis
    have ql: "index xs x < length xs" using x by (simp add: index_less_size_conv)
    have xq: "xs ! index xs x = x" using x by simp
    have "g ! p \<in> set (?cols (index xs x))" unfolding colmem using p px xq by auto
    thus "t ! index xs x \<in> cdenot (g ! p)" using a ql by blast
  next
    fix q assume a: "\<forall>p < length ts. \<forall>x. ts ! p = Formula.Var x \<longrightarrow> t ! index xs x \<in> cdenot (g ! p)"
      and q: "q < length xs"
    show "\<forall>s \<in> set (?cols q). t ! q \<in> cdenot s"
    proof
      fix s assume "s \<in> set (?cols q)"
      then obtain p where p: "p < length ts" and px: "ts ! p = Formula.Var (xs ! q)"
        and sg: "s = g ! p" unfolding colmem by blast
      have "t ! index xs (xs ! q) \<in> cdenot (g ! p)" using a p px by blast
      thus "t ! q \<in> cdenot s" using index_nth_id[OF dx q] sg by simp
    qed
  qed
  show ?thesis using L bridge R by simp
qed

subsection \<open>Preimage at the selector and claim level\<close>

fun asel_pre :: "nat list \<Rightarrow> Formula.trm list \<Rightarrow> asel \<Rightarrow> asel list" where
  "asel_pre xs ts AAny = [ACell (any_cell (length xs))]"
| "asel_pre xs ts (ACell g) = map ACell (cell_pre xs ts g)"
| "asel_pre xs ts (ANot gs) =
     [ACellNot (any_cell (length xs)) (concat (map (cell_pre xs ts) gs))]"
| "asel_pre xs ts (ACellNot g gs) =
     map (\<lambda>h. ACellNot h (concat (map (cell_pre xs ts) gs))) (cell_pre xs ts g)"

lemma asel_pre_correct:
  assumes wf: "\<forall>tm \<in> set ts. Formula.is_Const tm \<or> Formula.is_Var tm"
      and fvs: "\<And>x. Formula.Var x \<in> set ts \<Longrightarrow> x \<in> set xs"
      and dx: "distinct xs"
      and lt: "length t = length xs"
  shows "(\<exists>a' \<in> set (asel_pre xs ts a). t \<in> adenot a') \<longleftrightarrow> tsubst xs ts t \<in> adenot a"
proof (cases a)
  case AAny thus ?thesis using lt by simp
next
  case (ACell g)
  thus ?thesis using cell_pre_correct[OF wf fvs dx lt] by simp
next
  case (ANot gs)
  have "(\<forall>h \<in> set (concat (map (cell_pre xs ts) gs)). \<not> cell_match h t)
          \<longleftrightarrow> (\<forall>g \<in> set gs. \<not> cell_match g (tsubst xs ts t))"
    using cell_pre_correct[OF wf fvs dx lt] by auto
  thus ?thesis unfolding ANot using lt by simp
next
  case (ACellNot g gs)
  have neg: "(\<forall>h \<in> set (concat (map (cell_pre xs ts) gs)). \<not> cell_match h t)
          \<longleftrightarrow> (\<forall>g \<in> set gs. \<not> cell_match g (tsubst xs ts t))"
    using cell_pre_correct[OF wf fvs dx lt] by auto
  show ?thesis unfolding ACellNot
    using cell_pre_correct[OF wf fvs dx lt, of g] neg by auto
qed

lemma set_fv_tra_Pred: "set (fv_tra (Pred r ts)) = (\<Union>tm \<in> set ts. Formula.fv_trm tm)"
  by auto

subsection \<open>The tuple-level reading of the preimage\<close>

lemma cells_cross_length: "h \<in> set (cells_cross uss) \<Longrightarrow> length h = length uss"
  by (induct uss arbitrary: h) auto

lemma cell_pre_length: "h \<in> set (cell_pre xs ts g) \<Longrightarrow> length h = length xs"
  unfolding cell_pre_def
  by (auto split: if_splits dest!: cells_cross_length)

lemma asel_pre_arity:
  assumes "a' \<in> set (asel_pre xs ts a)" and "t \<in> adenot a'"
  shows "length t = length xs"
proof (cases a)
  case AAny thus ?thesis using assms by auto
next
  case (ACell g)
  from assms obtain h where "h \<in> set (cell_pre xs ts g)" and "cell_match h t"
    unfolding ACell by auto
  thus ?thesis using cell_match_length cell_pre_length by fastforce
next
  case (ANot gs) thus ?thesis using assms by auto
next
  case (ACellNot g gs)
  from assms obtain h where "h \<in> set (cell_pre xs ts g)" and "cell_match h t"
    unfolding ACellNot by auto
  thus ?thesis using cell_match_length cell_pre_length by fastforce
qed

subsection \<open>The match bridge\<close>

lemma fv_Var_mem:
  assumes wf: "\<forall>tm \<in> set ts. Formula.is_Const tm \<or> Formula.is_Var tm"
      and x: "x \<in> set (fv_tra (Pred p ts))"
  shows "Formula.Var x \<in> set ts"
proof -
  from x obtain tm where tm: "tm \<in> set ts" and xf: "x \<in> Formula.fv_trm tm"
    unfolding set_fv_tra_Pred by auto
  show ?thesis
  proof (cases tm)
    case (Var y)
    thus ?thesis using tm xf by simp
  next
    case (Const c)
    thus ?thesis using xf by simp
  qed (use wf tm in auto)
qed

lemma tsubst_eval_gen:
  assumes wf: "\<forall>tm \<in> set ts. Formula.is_Const tm \<or> Formula.is_Var tm"
      and vx: "\<And>x. Formula.Var x \<in> set ts \<Longrightarrow> the (v x) = t ! index xs x"
  shows "map (eval_trm v) ts = tsubst xs ts t"
  unfolding tsubst_def
proof (rule map_cong[OF refl])
  fix tm assume tm: "tm \<in> set ts"
  show "eval_trm v tm = (case tm of Formula.Var x \<Rightarrow> t ! index xs x
         | Formula.Const c \<Rightarrow> c | _ \<Rightarrow> undefined)"
  proof (cases tm)
    case (Var x) thus ?thesis using vx tm by simp
  next
    case (Const c) thus ?thesis by simp
  qed (use wf tm in auto)
qed

subsection \<open>Claim difference\<close>

context selector
begin

definition cstripe_minus ::
  "nat \<Rightarrow> ('s \<times> region) list \<Rightarrow> ('s \<times> region) \<Rightarrow> ('s \<times> region) list" where
  "cstripe_minus N c q = concat (map (\<lambda>p. stripe_minus N p q) c)"

lemma claimd_UN_single: "claimd c = (\<Union>p \<in> set c. claimd [p])"
  by (auto simp: claimd_def)

lemma cstripe_minus_correct:
  assumes b: "bclaim N c"
  shows "claimd (cstripe_minus N c q) = claimd c - claimd [q]"
proof -
  have "claimd (cstripe_minus N c q) = (\<Union>p \<in> set c. claimd (stripe_minus N p q))"
    unfolding cstripe_minus_def claimd_concat by auto
  also have "... = (\<Union>p \<in> set c. claimd [p] - claimd [q])"
  proof (rule SUP_cong[OF refl])
    fix p assume p: "p \<in> set c"
    have "rdenot (snd p) \<subseteq> {0 ..< N}" using b p unfolding bclaim_def by blast
    thus "claimd (stripe_minus N p q) = claimd [p] - claimd [q]"
      by (rule stripe_minus_correct)
  qed
  also have "... = claimd c - claimd [q]"
    unfolding claimd_UN_single[of c] by auto
  finally show ?thesis .
qed

lemma bclaim_cstripe_minus: "bclaim N c \<Longrightarrow> bclaim N (cstripe_minus N c q)"
  unfolding bclaim_def cstripe_minus_def stripe_minus_def
  by (fastforce simp: region_inter_correct)

fun claim_minus ::
  "nat \<Rightarrow> ('s \<times> region) list \<Rightarrow> ('s \<times> region) list \<Rightarrow> ('s \<times> region) list" where
  "claim_minus N c [] = c"
| "claim_minus N c (q # d) = claim_minus N (cstripe_minus N c q) d"

lemma claim_minus_correct:
  "bclaim N c \<Longrightarrow> claimd (claim_minus N c d) = claimd c - claimd d"
proof (induct d arbitrary: c)
  case Nil thus ?case by simp
next
  case (Cons q d)
  have "claimd (claim_minus N c (q # d)) = claimd (cstripe_minus N c q) - claimd d"
    using Cons.hyps[OF bclaim_cstripe_minus[OF Cons.prems]] by simp
  also have "... = (claimd c - claimd [q]) - claimd d"
    unfolding cstripe_minus_correct[OF Cons.prems] ..
  also have "... = claimd c - claimd (q # d)"
    using claimd_append[of "[q]" d] by auto
  finally show ?case .
qed

end

context selector
begin

end
subsection \<open>The batch relation as an input claim\<close>

subsection \<open>The heard-of region\<close>

section \<open>@{const RSS} as a claim family\<close>

text \<open>The composition.  It is PARAMETRIC in the two atomic suppliers and the heard-of region,
  because they are the only places @{const RSS} reads the trace's CONTENT: @{term CP} represents
  the @{const Pred} clause (settled or in the batch), @{term CB} the bare batch presence that the
  anti-join and the two negated temporal clauses consult, and @{term RE} the heard-of prefix.
  Everything above the atoms is the claim algebra: relocation to the merged columns, intersection,
  union, the exact cylinder, and the six windows.\<close>

lemma nclaim_slice_Nil [simp]: "nclaim_slice zs [] = {}"
  by (auto simp: nclaim_slice_def)

text \<open>THE COMPOSITION THEOREM, conditioned on the term discipline @{const wf_tra} imposes: the
  atomic hypotheses are demanded only for variable-or-constant term lists, which is exactly where
  a predicate's preimage is a claim.\<close>

section \<open>The discharge: monitor traces satisfy the atomic hypotheses\<close>

section \<open>The finite input protocol\<close>

type_synonym presentation =
  "(fsel \<times> region) list \<times> (nat \<Rightarrow> (Formula.name \<times> event_data list) list)"

lemma rsettled_rempty [simp]: "rsettled rempty = {}"
  by transfer simp

lemma r\<Gamma>_rempty [simp]: "r\<Gamma> rempty i = {}"
  by transfer simp

text \<open>THE REACHABILITY CAPSTONE of the input side: after any finite-protocol run from the empty
  trace, the maintained presentation computes @{const RSS} of the reached trace at every
  well-formed formula.  The only residual obligation on the sender is the syntactic window bound
  on its advance claims, since a semantically bounded claim may still carry an empty stripe with
  a stray region.\<close>

section \<open>The claim store\<close>

text \<open>THE TRANSPORTED CAPSTONE: on any reachable trace, the monitor semantics at the STORED
  claims is sound and complete against @{const ooosat}, at every well-formed formula.  The
  settledness notion of the run is now a finite object end to end: received as claims, kept as
  claims, and consulted as claims.\<close>

section \<open>The template operator: @{const Pred} over claims\<close>

datatype croutput = CoVal tp "event_data list" | CoAdv "(asel \<times> region) list"

subsection \<open>Runs\<close>

lemma steps_Nil [simp]: "steps q [] = ([], q)"
  by (simp add: steps_def)

lemma steps_acc:
  "fold (\<lambda>i (vs, op). let (vs', op') = step op i in (vs @ vs', op')) ms (vs0, q)
     = (vs0 @ fst (steps q ms), snd (steps q ms))"
proof (induct ms arbitrary: vs0 q)
  case Nil thus ?case by (simp add: steps_def)
next
  case (Cons m ms)
  obtain vs1 q1 where s1: "step q m = (vs1, q1)" by fastforce
  have "fold (\<lambda>i (vs, op). let (vs', op') = step op i in (vs @ vs', op')) (m # ms) (vs0, q)
          = fold (\<lambda>i (vs, op). let (vs', op') = step op i in (vs @ vs', op')) ms (vs0 @ vs1, q1)"
    by (simp add: s1)
  also have "... = (vs0 @ vs1 @ fst (steps q1 ms), snd (steps q1 ms))"
    using Cons.hyps[of "vs0 @ vs1" q1] by simp
  finally show ?case
    using Cons.hyps[of vs1 q1] by (simp add: steps_def s1)
qed

lemma steps_Cons:
  "steps q (m # ms)
     = (fst (step q m) @ fst (steps (snd (step q m)) ms), snd (steps (snd (step q m)) ms))"
proof -
  obtain vs1 q1 where s1: "step q m = (vs1, q1)" by fastforce
  show ?thesis
    unfolding steps_def using steps_acc[of ms vs1 q1] by (simp add: s1 steps_def)
qed

section \<open>The second station: @{const Equality} over claims\<close>

text \<open>The high-water-mark operator's claim twin.  The stretch batch's advance is ONE stripe: the
  any-cell of the node's arity over the interval the horizon just crossed.  The state is the same
  number on both sides, so the simulation carries no side conditions at all.\<close>

section \<open>The wave manifest\<close>

section \<open>The third station: @{const Union} over claims\<close>

text \<open>The first binary station, and the first consumer of relocation inside an operator: the
  advance emission is the incoming claim intersected with the OTHER child's accumulated claim
  under the sibling column permutation, which is @{const claim_relo} composed with
  @{const selector.claim_inter} through @{thm [source] claim_relo_claimd}.  The station surfaces
  the network's ARITY PURITY invariant: the operators only ever exchange claims whose tuples have
  the speaker's arity, and the length guard the relocation carries is absorbed by exactly that.\<close>

definition tpure :: "nat \<Rightarrow> (asel \<times> region) list \<Rightarrow> bool" where
  "tpure L c \<longleftrightarrow> (\<forall>(t, i) \<in> A.claimd c. length t = L)"

lemma tpure_union: "tpure L c \<Longrightarrow> tpure L d \<Longrightarrow> tpure L (A.claim_union c d)"
  by (auto simp: tpure_def A.claim_union_correct)

datatype 'k crinput =
    CrVal 'k tp "event_data list"
  | CrAdv 'k "(asel \<times> region) list"
  | CrTS tp ts

section \<open>The fourth station: @{const Join} over claims\<close>

text \<open>The join operator's advance emission is the DELTA of the relational join of the two
  accumulated sets.  At claim level the join is relocation of both children to the merged layout
  followed by intersection, the delta is @{const selector.claim_minus}, and the bound the
  difference needs is the state's own @{const bclaim}, threaded from the inputs.  The bridge from
  @{const JOIN}'s map-restriction equations to @{const perm_tuple} is @{thm [source] map_of_zip_nth}
  turned pointwise.\<close>

lemma map_upds_index:
  assumes d: "distinct xs" and l: "length ys = length xs"
  shows "[xs [\<mapsto>] ys] x = (if x \<in> set xs then Some (ys ! index xs x) else None)"
proof (cases "x \<in> set xs")
  case True
  have il: "index xs x < length xs" using True by (simp add: index_less_size_conv)
  have "map_of (zip xs ys) (xs ! index xs x) = Some (ys ! index xs x)"
    by (rule map_of_zip_nth) (use l d il in auto)
  thus ?thesis using True map_upds_eq_map_of_zip[OF d l[symmetric]] by simp
next
  case False
  have "map_of (zip xs ys) x = None"
    using False l by (simp add: map_of_zip_is_None)
  thus ?thesis using False map_upds_eq_map_of_zip[OF d l[symmetric]] by simp
qed

lemma map_upds_restrict_perm:
  assumes da: "distinct a" and dz: "distinct az" and sub: "set a \<subseteq> set az"
      and lu: "length u = length az" and lv: "length v = length a"
  shows "([a [\<mapsto>] v] = ([az [\<mapsto>] u] |` set a)) \<longleftrightarrow> v = perm_tuple az a u"
proof
  assume e: "[a [\<mapsto>] v] = ([az [\<mapsto>] u] |` set a)"
  show "v = perm_tuple az a u"
  proof (rule nth_equalityI)
    show "length v = length (perm_tuple az a u)" using lv by simp
    fix q assume "q < length v"
    hence q: "q < length a" using lv by simp
    have xa: "a ! q \<in> set a" using q by (rule nth_mem)
    have xz: "a ! q \<in> set az" using xa sub by blast
    have lhs: "[a [\<mapsto>] v] (a ! q) = Some (v ! q)"
      using map_upds_index[OF da lv] xa index_nth_id[OF da q] by simp
    have rhs: "([az [\<mapsto>] u] |` set a) (a ! q) = Some (u ! index az (a ! q))"
      using map_upds_index[OF dz lu] xa xz by simp
    have "v ! q = u ! index az (a ! q)" using e lhs rhs by simp
    thus "v ! q = perm_tuple az a u ! q" using q by (simp add: perm_tuple_def)
  qed
next
  assume e: "v = perm_tuple az a u"
  show "[a [\<mapsto>] v] = ([az [\<mapsto>] u] |` set a)"
  proof
    fix x
    show "[a [\<mapsto>] v] x = ([az [\<mapsto>] u] |` set a) x"
    proof (cases "x \<in> set a")
      case True
      have xz: "x \<in> set az" using True sub by blast
      have il: "index a x < length a" using True by (simp add: index_less_size_conv)
      have "v ! index a x = u ! index az (a ! index a x)"
        using e il by (simp add: perm_tuple_def)
      hence vx: "v ! index a x = u ! index az x" using True by simp
      show ?thesis
        using map_upds_index[OF da lv] map_upds_index[OF dz lu] True xz vx by simp
    next
      case False
      thus ?thesis using map_upds_index[OF da lv] by simp
    qed
  qed
qed

lemma JOIN_perm:
  assumes d1: "distinct (attrs 1)" and d2: "distinct (attrs 2)"
      and pA: "\<And>v i. (v, i) \<in> A \<Longrightarrow> length v = length (attrs 1)"
      and pB: "\<And>w i. (w, i) \<in> B \<Longrightarrow> length w = length (attrs 2)"
  shows "JOIN attrs A B
     = {(u, i). length u = length (sane_union (attrs 1) (attrs 2))
         \<and> (perm_tuple (sane_union (attrs 1) (attrs 2)) (attrs 1) u, i) \<in> A
         \<and> (perm_tuple (sane_union (attrs 1) (attrs 2)) (attrs 2) u, i) \<in> B}"
proof -
  let ?az = "sane_union (attrs 1) (attrs 2)"
  have dz: "distinct ?az" using d1 by simp
  have s1: "set (attrs 1) \<subseteq> set ?az" and s2: "set (attrs 2) \<subseteq> set ?az" by auto
  have main: "(u, i) \<in> JOIN attrs A B
                \<longleftrightarrow> length u = length ?az
                    \<and> (perm_tuple ?az (attrs 1) u, i) \<in> A
                    \<and> (perm_tuple ?az (attrs 2) u, i) \<in> B" for u i
  proof
    assume "(u, i) \<in> JOIN attrs A B"
    then obtain v w where lu: "length u = length ?az"
      and vA: "(v, i) \<in> A" and wB: "(w, i) \<in> B"
      and mv: "[attrs 1 [\<mapsto>] v] = ([?az [\<mapsto>] u] |` set (attrs 1))"
      and mw: "[attrs 2 [\<mapsto>] w] = ([?az [\<mapsto>] u] |` set (attrs 2))"
      unfolding JOIN_def by auto
    have "v = perm_tuple ?az (attrs 1) u"
      using map_upds_restrict_perm[OF d1 dz s1 lu pA[OF vA]] mv by simp
    moreover have "w = perm_tuple ?az (attrs 2) u"
      using map_upds_restrict_perm[OF d2 dz s2 lu pB[OF wB]] mw by simp
    ultimately show "length u = length ?az
        \<and> (perm_tuple ?az (attrs 1) u, i) \<in> A \<and> (perm_tuple ?az (attrs 2) u, i) \<in> B"
      using lu vA wB by simp
  next
    assume a: "length u = length ?az
        \<and> (perm_tuple ?az (attrs 1) u, i) \<in> A \<and> (perm_tuple ?az (attrs 2) u, i) \<in> B"
    hence lu: "length u = length ?az" by simp
    have mv: "[attrs 1 [\<mapsto>] perm_tuple ?az (attrs 1) u] = ([?az [\<mapsto>] u] |` set (attrs 1))"
      using map_upds_restrict_perm[OF d1 dz s1 lu] by simp
    have mw: "[attrs 2 [\<mapsto>] perm_tuple ?az (attrs 2) u] = ([?az [\<mapsto>] u] |` set (attrs 2))"
      using map_upds_restrict_perm[OF d2 dz s2 lu] by simp
    show "(u, i) \<in> JOIN attrs A B"
      unfolding JOIN_def using a mv mw by auto
  qed
  show ?thesis
  proof (rule set_eqI)
    fix x show "x \<in> JOIN attrs A B
                  \<longleftrightarrow> x \<in> {(u, i). length u = length ?az
                       \<and> (perm_tuple ?az (attrs 1) u, i) \<in> A
                       \<and> (perm_tuple ?az (attrs 2) u, i) \<in> B}"
    proof (cases x)
      case (Pair u i)
      show ?thesis unfolding Pair using main[of u i] by simp
    qed
  qed
qed

section \<open>Deciding emptiness, and the executable validity of an advance\<close>

text \<open>Column selectors, cells and name selectors are NEVER empty, because their value types are
  infinite; among the tuple selectors only @{const ACellNot} can be empty, exactly when its cell
  is contained in its exclusion union, which @{const cells_diff} decides: its result cells are
  all inhabited, so the difference is empty exactly when the LIST is.  On top sits claim
  normalisation and, through it, the decision of the input protocol's advance validity: the
  disjointness in @{const rvalid_pin} is an emptiness of an intersection, and the window
  obligation is @{const bclaim} of the NORMALISED claim, which on inhabited stripes is exact.\<close>

lemma csel_nonempty: "cdenot s \<noteq> {}"
proof (cases s)
  case (CNot cs)
  have "\<not> UNIV \<subseteq> set cs" using infinite_event_data by (meson finite_subset finite_set)
  thus ?thesis unfolding CNot by auto
qed auto

lemma cell_nonempty: "\<exists>t. cell_match g t"
proof -
  have pt: "(SOME x. x \<in> cdenot s) \<in> cdenot s" for s
  proof -
    have "\<exists>x. x \<in> cdenot s" using csel_nonempty by (simp add: ex_in_conv)
    thus ?thesis by (rule someI_ex)
  qed
  have "cell_match g (map (\<lambda>s. SOME x. x \<in> cdenot s) g)"
    unfolding cell_match_def using pt by simp
  thus ?thesis by blast
qed

lemma cells_diff_empty_iff:
  assumes lks: "\<forall>k \<in> set ks. length k = m" and lhs: "\<forall>h \<in> set hs. length h = m"
  shows "cells_diff ks hs = []
           \<longleftrightarrow> (\<forall>t. (\<exists>k \<in> set ks. cell_match k t) \<longrightarrow> (\<exists>h \<in> set hs. cell_match h t))"
proof
  assume e: "cells_diff ks hs = []"
  show "\<forall>t. (\<exists>k \<in> set ks. cell_match k t) \<longrightarrow> (\<exists>h \<in> set hs. cell_match h t)"
  proof (intro allI impI)
    fix t assume "\<exists>k \<in> set ks. cell_match k t"
    hence "\<not> (\<forall>h \<in> set hs. \<not> cell_match h t)"
      using cells_diff_correct[OF lks lhs, of t] e by auto
    thus "\<exists>h \<in> set hs. cell_match h t" by blast
  qed
next
  assume a: "\<forall>t. (\<exists>k \<in> set ks. cell_match k t) \<longrightarrow> (\<exists>h \<in> set hs. cell_match h t)"
  show "cells_diff ks hs = []"
  proof (rule ccontr)
    assume "cells_diff ks hs \<noteq> []"
    then obtain k where k: "k \<in> set (cells_diff ks hs)"
      by (cases "cells_diff ks hs") auto
    obtain t where t: "cell_match k t" using cell_nonempty by blast
    have "(\<exists>k \<in> set ks. cell_match k t) \<and> (\<forall>h \<in> set hs. \<not> cell_match h t)"
      using cells_diff_correct[OF lks lhs, of t] k t by blast
    thus False using a by blast
  qed
qed

definition asel_empty :: "asel \<Rightarrow> bool" where
  "asel_empty a = (case a of
     ACellNot g gs \<Rightarrow> cells_diff [g] (filter (\<lambda>h. length h = length g) gs) = []
   | _ \<Rightarrow> False)"

lemma asel_empty_correct: "asel_empty a \<longleftrightarrow> adenot a = {}"
proof (cases a)
  case AAny thus ?thesis by (simp add: asel_empty_def)
next
  case (ACell g)
  thus ?thesis using cell_nonempty by (auto simp: asel_empty_def)
next
  case (ANot gs)
  have "\<exists>t. \<forall>g \<in> set gs. \<not> cell_match g t"
  proof -
    define n where "n = Suc (Max (length ` set gs))"
    have "length g \<noteq> n" if "g \<in> set gs" for g
    proof -
      have "length g \<le> Max (length ` set gs)" using that by (simp add: Max_ge)
      thus ?thesis unfolding n_def by simp
    qed
    hence "\<forall>g \<in> set gs. \<not> cell_match g (replicate n undefined)"
      using cell_match_length by fastforce
    thus ?thesis by blast
  qed
  thus ?thesis unfolding ANot by (auto simp: asel_empty_def)
next
  case (ACellNot g gs)
  have lg: "\<forall>k \<in> set [g]. length k = length g" by simp
  have lh: "\<forall>h \<in> set (filter (\<lambda>h. length h = length g) gs). length h = length g" by simp
  have "adenot (ACellNot g gs) = {}
          \<longleftrightarrow> (\<forall>t. cell_match g t \<longrightarrow> (\<exists>h \<in> set gs. cell_match h t))"
    by auto
  also have "... \<longleftrightarrow> (\<forall>t. (\<exists>k \<in> set [g]. cell_match k t)
                       \<longrightarrow> (\<exists>h \<in> set (filter (\<lambda>h. length h = length g) gs). cell_match h t))"
  proof (rule iffI)
    assume L: "\<forall>t. cell_match g t \<longrightarrow> (\<exists>h \<in> set gs. cell_match h t)"
    show "\<forall>t. (\<exists>k \<in> set [g]. cell_match k t)
            \<longrightarrow> (\<exists>h \<in> set (filter (\<lambda>h. length h = length g) gs). cell_match h t)"
    proof (intro allI impI)
      fix t assume "\<exists>k \<in> set [g]. cell_match k t"
      hence mg: "cell_match g t" by simp
      then obtain h where h: "h \<in> set gs" and mh: "cell_match h t" using L by blast
      have "length h = length g"
        using cell_match_length[OF mg] cell_match_length[OF mh] by simp
      thus "\<exists>h \<in> set (filter (\<lambda>h. length h = length g) gs). cell_match h t"
        using h mh by auto
    qed
  next
    assume R: "\<forall>t. (\<exists>k \<in> set [g]. cell_match k t)
                 \<longrightarrow> (\<exists>h \<in> set (filter (\<lambda>h. length h = length g) gs). cell_match h t)"
    show "\<forall>t. cell_match g t \<longrightarrow> (\<exists>h \<in> set gs. cell_match h t)"
    proof (intro allI impI)
      fix t assume "cell_match g t"
      hence "\<exists>h \<in> set (filter (\<lambda>h. length h = length g) gs). cell_match h t"
        using R by auto
      thus "\<exists>h \<in> set gs. cell_match h t" by auto
    qed
  qed
  also have "... \<longleftrightarrow> cells_diff [g] (filter (\<lambda>h. length h = length g) gs) = []"
    using cells_diff_empty_iff[OF lg lh] by blast
  finally show ?thesis unfolding ACellNot by (simp add: asel_empty_def)
qed

text \<open>THE EXECUTABLE VALIDITY of an advance message: disjointness against the accumulated input
  claim is emptiness of an intersection, and the window obligation is the bound of the NORMALISED
  claim, exact because a surviving stripe is inhabited in both dimensions.\<close>

section \<open>The relabeler stations: @{const ExtendEq} and @{const FilterEq} over claims\<close>

text \<open>@{const CYL} is verbatim the right-hand side of @{thm [source] claim_relo_claimd}, so the
  extension operator's advance is ONE relocation, and the filter's advance passes the claim
  through untouched.  Both operators are stateless, so the run simulations need no threading.\<close>

section \<open>Deciding membership and slice fullness\<close>

text \<open>The anti-join tests membership of concrete pairs in its accumulated claims and FULLNESS of
  a time-point slice (\<open>\<forall>w. (w, i) \<in> dn 1\<close>).  Membership is decidable layer by layer; fullness is
  the tuple-space cover of the stripes active at the time-point, decided by intersecting their
  complements and testing every survivor empty, with @{const asel_empty} at the bottom.\<close>

definition region_mem :: "region \<Rightarrow> nat \<Rightarrow> bool" where
  "region_mem R i \<longleftrightarrow> (\<exists>q \<in> set (reg_ivls R). fst q \<le> i \<and> i \<le> snd q)"

lemma region_mem_correct: "region_mem R i \<longleftrightarrow> i \<in> rdenot R"
  by (auto simp: region_mem_def rdenot_def ivls_set_def ivl_set_def)

fun csel_mem :: "event_data \<Rightarrow> csel \<Rightarrow> bool" where
  "csel_mem x CAny = True"
| "csel_mem x (CIs c) = (x = c)"
| "csel_mem x (CNot cs) = (x \<notin> set cs)"

lemma csel_mem_correct: "csel_mem x s \<longleftrightarrow> x \<in> cdenot s"
  by (cases s) auto

definition cell_mem :: "event_data list \<Rightarrow> cell \<Rightarrow> bool" where
  "cell_mem t g \<longleftrightarrow> length g = length t \<and> (\<forall>p < length t. csel_mem (t ! p) (g ! p))"

lemma cell_mem_correct: "cell_mem t g \<longleftrightarrow> cell_match g t"
  by (auto simp: cell_mem_def cell_match_def csel_mem_correct)

fun asel_mem :: "event_data list \<Rightarrow> asel \<Rightarrow> bool" where
  "asel_mem t AAny = True"
| "asel_mem t (ACell g) = cell_mem t g"
| "asel_mem t (ANot gs) = (\<forall>g \<in> set gs. \<not> cell_mem t g)"
| "asel_mem t (ACellNot g gs) = (cell_mem t g \<and> (\<forall>g' \<in> set gs. \<not> cell_mem t g'))"

lemma asel_mem_correct: "asel_mem t a \<longleftrightarrow> t \<in> adenot a"
  by (cases a) (auto simp: cell_mem_correct)

definition claim_mem :: "event_data list \<Rightarrow> nat \<Rightarrow> (asel \<times> region) list \<Rightarrow> bool" where
  "claim_mem t i c \<longleftrightarrow> (\<exists>p \<in> set c. asel_mem t (fst p) \<and> region_mem (snd p) i)"

lemma claim_mem_correct: "claim_mem t i c \<longleftrightarrow> (t, i) \<in> A.claimd c"
  by (auto simp: claim_mem_def A.claimd_def asel_mem_correct region_mem_correct)

section \<open>The seventh station: @{const AntiJoin} over claims\<close>

text \<open>The catch-up scan of the two anti-join stations walks the time-points at which
  \<alpha>-verdicts are buffered, which the reference operator reads off the buffer's DOMAIN.  A domain
  is not computable from a partial function, but it need not be: a time-point contributes to the
  scan only when it carries a buffered tuple that the incoming claim settles, and the claim's own
  @{const cbound} caps those.  Walking @{term "[0 ..< cbound c]"} instead visits a different set
  of time-points but exactly the same CONTRIBUTING ones, in the same order, so the emitted list is
  unchanged.\<close>

lemma sorted_filter_id: "sorted xs \<Longrightarrow> sorted (filter P xs)"
  by (induct xs) auto

lemma concat_map_sorted_cong:
  assumes s1: "sorted L1" and d1: "distinct L1"
      and s2: "sorted L2" and d2: "distinct L2"
      and a1: "\<And>x. f x \<noteq> [] \<Longrightarrow> x \<in> set L1"
      and a2: "\<And>x. f x \<noteq> [] \<Longrightarrow> x \<in> set L2"
  shows "concat (map f L1) = concat (map f L2)"
proof -
  have F: "concat (map f L) = concat (map f (filter (\<lambda>x. f x \<noteq> []) L))" for L
    by (induct L) auto
  have "filter (\<lambda>x. f x \<noteq> []) L1 = filter (\<lambda>x. f x \<noteq> []) L2"
  proof (rule sorted_distinct_set_unique)
    show "sorted (filter (\<lambda>x. f x \<noteq> []) L1)" by (rule sorted_filter_id[OF s1])
    show "distinct (filter (\<lambda>x. f x \<noteq> []) L1)" using d1 by simp
    show "sorted (filter (\<lambda>x. f x \<noteq> []) L2)" by (rule sorted_filter_id[OF s2])
    show "distinct (filter (\<lambda>x. f x \<noteq> []) L2)" using d2 by simp
    show "set (filter (\<lambda>x. f x \<noteq> []) L1) = set (filter (\<lambda>x. f x \<noteq> []) L2)"
      using a1 a2 by auto
  qed
  thus ?thesis using F by metis
qed

lemma buf_scan_cbound:
  assumes fin: "finite (dom (bufs (1::2)))"
      and bnd: "\<And>tp v'. v' \<in> set (get_buf_epoch 1 tp bufs) \<Longrightarrow> P tp v' \<Longrightarrow> tp < N"
  shows "concat (map (\<lambda>tp. map (h tp) (filter (P tp) (get_buf_epoch 1 tp bufs))) [0 ..< N])
       = concat (map (\<lambda>tp. map (h tp) (filter (P tp) (get_buf_epoch 1 tp bufs)))
                     (sorted_list_of_set (dom (bufs (1::2)))))"
proof (rule concat_map_sorted_cong)
  show "sorted [0 ..< N]" by simp
  show "distinct [0 ..< N]" by simp
  show "sorted (sorted_list_of_set (dom (bufs (1::2))))" by simp
  show "distinct (sorted_list_of_set (dom (bufs (1::2))))" by simp
next
  fix x assume "map (h x) (filter (P x) (get_buf_epoch 1 x bufs)) \<noteq> []"
  hence "filter (P x) (get_buf_epoch 1 x bufs) \<noteq> []" by auto
  then obtain v' where v'f: "v' \<in> set (filter (P x) (get_buf_epoch 1 x bufs))"
    by (cases "filter (P x) (get_buf_epoch 1 x bufs)") auto
  have v': "v' \<in> set (get_buf_epoch 1 x bufs)" and pv: "P x v'" using v'f by auto
  show "x \<in> set [0 ..< N]" using bnd[OF v' pv] by simp
next
  fix x assume "map (h x) (filter (P x) (get_buf_epoch 1 x bufs)) \<noteq> []"
  hence "filter (P x) (get_buf_epoch 1 x bufs) \<noteq> []" by auto
  then obtain v' where v'f: "v' \<in> set (filter (P x) (get_buf_epoch 1 x bufs))"
    by (cases "filter (P x) (get_buf_epoch 1 x bufs)") auto
  have vm: "v' \<in> set (get_buf_epoch 1 x bufs)" using v'f by auto
  have "bufs 1 x \<noteq> None"
    by (cases "bufs 1 x") (use vm in \<open>auto simp: get_buf_epoch_def\<close>)
  thus "x \<in> set (sorted_list_of_set (dom (bufs (1::2))))" using fin by (simp add: domIff)
qed

lemma finite_dom_add_to_buf:
  assumes "finite (dom (bufs (1::2)))"
  shows "finite (dom (add_to_buf k i v bufs 1))"
proof (cases "k = (1::2)")
  case True
  have "dom (add_to_buf k i v bufs 1) \<subseteq> insert i (dom (bufs 1))"
    unfolding add_to_buf_def using True by (auto simp: dom_def split: option.splits)
  thus ?thesis using assms by (simp add: finite_subset)
next
  case False
  have "add_to_buf k i v bufs 1 = bufs 1" unfolding add_to_buf_def using False by simp
  thus ?thesis using assms by simp
qed

lemma finite_dom_mapopt:
  assumes "finite (dom f)"
  shows "finite (dom (\<lambda>tp. map_option (g tp) (f tp)))"
proof -
  have "dom (\<lambda>tp. map_option (g tp) (f tp)) \<subseteq> dom f" by (auto simp: dom_def)
  thus ?thesis using assms by (rule finite_subset)
qed

section \<open>The temporal windows over observation sequences\<close>

text \<open>The temporal operators sweep over their OWN record of the trace's timestamps, the
  observation sequence, not over the trace.  @{const obs_known} demands a @{const Literal} hit,
  and an observation sequence holds finitely many literals, so the settled sets are bounded by
  the largest literal time-point and @{const region_of_pred} applies.  The two windows below are
  the bodies of @{const since_settled_o} and @{const until_settled_o} verbatim, and by
  @{const neg_settled_o} they serve all four temporal operators.\<close>

definition obs_lit_bound :: "obs_seq \<Rightarrow> nat" where
  "obs_lit_bound obs = foldr (\<lambda>ob m. case ob of Literal a t \<Rightarrow> max (Suc a) m | _ \<Rightarrow> m) obs 0"

lemma obs_lit_bound_ge: "Literal i t \<in> set obs \<Longrightarrow> Suc i \<le> obs_lit_bound obs"
  by (induction obs) (auto simp: obs_lit_bound_def split: obs.splits)

lemma obs_known_lt_bound:
  assumes "obs_known obs i"
  shows "i < obs_lit_bound obs"
proof -
  from assms obtain t where "find (inside_tp i) obs = Some (Literal i t)"
    unfolding obs_known_def by blast
  hence "Literal i t \<in> set obs" by (metis find_Some_iff nth_mem)
  thus ?thesis using obs_lit_bound_ge by fastforce
qed

definition region_since_o :: "\<I> \<Rightarrow> obs_seq \<Rightarrow> region \<Rightarrow> region \<Rightarrow> region" where
  "region_since_o I obs Ra Rb = region_of_pred (obs_lit_bound obs)
     (\<lambda>i. obs_known obs i \<and> (\<forall>j \<le> i. \<not> ofail I obs i j \<longrightarrow>
            obs_known obs j \<and> j \<in> rdenot Rb \<and> (\<forall>k \<in> {j<..i}. k \<in> rdenot Ra)))"

definition region_until_o :: "\<I> \<Rightarrow> obs_seq \<Rightarrow> region \<Rightarrow> region \<Rightarrow> region" where
  "region_until_o I obs Ra Rb = region_of_pred (obs_lit_bound obs)
     (\<lambda>i. obs_known obs i \<and> (\<forall>j. i \<le> j \<longrightarrow> \<not> oufail I obs i j \<longrightarrow>
            obs_known obs j \<and> j \<in> rdenot Rb \<and> (\<forall>k \<in> {i..<j}. k \<in> rdenot Ra)))"

section \<open>The eighth station: @{const Since} over claims\<close>

text \<open>The state is @{term "(obs, CA, CB, v\<alpha>, v\<beta>)"}: the observation sequence and the verdict
  buffers verbatim, the two accumulated settled sets as claims.  Every branch mirrors
  @{const since_op_r}: the value and timestamp verdicts are the SAME concrete computations,
  converted constructor for constructor, and each advance and timestamp emits the settled DELTA
  as a claim difference of two sweeps, whose bound is the sweep's own.\<close>

lemma alpha_out_all_Val:
  "x \<in> set (alpha_out proj I obs v\<alpha> v\<beta> a k) \<Longrightarrow> \<exists>i v. x = routput.Val i v"
  by (auto simp: alpha_out_def split: if_splits)

lemma beta_out_all_Val:
  "x \<in> set (beta_out proj I obs v\<alpha> v\<beta> v j) \<Longrightarrow> \<exists>i w. x = routput.Val i w"
  by (auto simp: beta_out_def)

lemma ts_out_all_Val:
  "x \<in> set (ts_out proj I obs obs' v\<alpha> v\<beta>) \<Longrightarrow> \<exists>i w. x = routput.Val i w"
  by (auto simp: ts_out_def)

section \<open>The ninth station: @{const Until} over claims\<close>

lemma alpha_out_fut_all_Val:
  "x \<in> set (alpha_out_fut proj I obs v\<alpha> v\<beta> a k) \<Longrightarrow> \<exists>i v. x = routput.Val i v"
  by (auto simp: alpha_out_fut_def split: if_splits)

lemma beta_out_fut_all_Val:
  "x \<in> set (beta_out_fut proj I obs v\<alpha> v\<beta> v j) \<Longrightarrow> \<exists>i w. x = routput.Val i w"
  by (auto simp: beta_out_fut_def)

lemma ts_out_fut_all_Val:
  "x \<in> set (ts_out_fut proj I obs obs' v\<alpha> v\<beta>) \<Longrightarrow> \<exists>i w. x = routput.Val i w"
  by (auto simp: ts_out_fut_def)

section \<open>The tenth station: the negated temporal operators over claims\<close>

text \<open>@{const neg_settled_o} is the positive settled function per mode, so both negated
  operators share the two sweeps through one mode-parametric window.  Their extra verdict
  traffic, the @{const emit_delta} lists over @{const neg_emitted_o}, is concrete and reads the
  accumulated left claim only through its denotation, which the state correspondence supplies.\<close>

subsection \<open>The executable verdict enumeration\<close>

text \<open>The value traffic of the negated stations reads the accumulated \<alpha>-claim only through
  membership, and the emitted anchors are bounded by the claim's own region bound: past of a
  \<beta>-witness at @{term j}, any strictly later anchor needs the \<alpha>-slice settled AT the anchor
  itself, which caps it at @{const cbound}, and towards the future the witness's own time-point
  caps it outright.  So the emission set is one bounded scan over the stored \<beta>-verdicts, and
  the equality against @{const neg_emitted_o} at the claim's denotation is UNCONDITIONAL, with
  no reachability hypothesis: the pathological unbounded settled set is not claim-representable
  in the first place.\<close>

fun ncand :: "Temporal \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list" where
  "ncand Temporal.Past j B = [j ..< max (Suc j) B]"
| "ncand Temporal.Future j B = [0 ..< Suc j]"

fun ninner_list :: "Temporal \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list" where
  "ninner_list Temporal.Past j i = [Suc j ..< Suc i]"
| "ninner_list Temporal.Future j i = [i ..< j]"

lemma set_ninner_list: "set (ninner_list mode j i) = neg_inner mode j i"
  by (cases mode) auto

section \<open>The eleventh station: the existential projection over claims\<close>

subsection \<open>A computable bound for any claim\<close>

subsection \<open>The exact cylinder in tuple space\<close>

definition ecyl_wit :: "nat list \<Rightarrow> 'b list \<Rightarrow> 'b \<Rightarrow> 'b list" where
  "ecyl_wit xs u z = map (\<lambda>x. if x = 0 then z else u ! index (nz_cols xs) x) xs"

lemma ecyl_wit_length[simp]: "length (ecyl_wit xs u z) = length xs"
  by (simp add: ecyl_wit_def)

lemma ecyl_wit_proj:
  assumes d: "distinct xs" and lu: "length u = length (nz_cols xs)"
  shows "cyl_proj xs (ecyl_wit xs u z) = u"
proof (rule nth_equalityI)
  show "length (cyl_proj xs (ecyl_wit xs u z)) = length u"
    by (simp add: cyl_proj_def perm_tuple_def lu)
  fix q assume "q < length (cyl_proj xs (ecyl_wit xs u z))"
  hence q: "q < length (nz_cols xs)" by (simp add: cyl_proj_def perm_tuple_def)
  have dnz: "distinct (nz_cols xs)" using d by (simp add: nz_cols_def)
  have memq: "nz_cols xs ! q \<in> set (nz_cols xs)" using q by (rule nth_mem)
  have memx: "nz_cols xs ! q \<in> set xs" and pos: "0 < nz_cols xs ! q"
    using memq by (auto simp: nz_cols_def)
  have idx: "index xs (nz_cols xs ! q) < length xs"
    using memx by (simp add: index_less_size_conv)
  have "cyl_proj xs (ecyl_wit xs u z) ! q = ecyl_wit xs u z ! index xs (nz_cols xs ! q)"
    unfolding cyl_proj_def perm_tuple_def using q by simp
  also have "\<dots> = u ! index (nz_cols xs) (nz_cols xs ! q)"
    unfolding ecyl_wit_def using idx memx pos by simp
  also have "\<dots> = u ! q"
    using index_nth_id[OF dnz q] by simp
  finally show "cyl_proj xs (ecyl_wit xs u z) ! q = u ! q" .
qed

lemma preimage_eq_wit:
  assumes d: "distinct xs" and lt: "length t = length xs" and pj: "cyl_proj xs t = u"
  shows "t = ecyl_wit xs u (if 0 \<in> set xs then t ! index xs 0 else z0)"
proof (rule nth_equalityI)
  show "length t = length (ecyl_wit xs u (if 0 \<in> set xs then t ! index xs 0 else z0))"
    by (simp add: lt)
  fix p assume "p < length t"
  hence px: "p < length xs" using lt by simp
  show "t ! p = ecyl_wit xs u (if 0 \<in> set xs then t ! index xs 0 else z0) ! p"
  proof (cases "xs ! p = 0")
    case True
    have z: "0 \<in> set xs" using nth_mem[OF px] True by simp
    have "index xs 0 = p" using index_nth_id[OF d px] True by simp
    thus ?thesis using True z px by (simp add: ecyl_wit_def)
  next
    case False
    have mem: "xs ! p \<in> set (nz_cols xs)"
      using nth_mem[OF px] False by (simp add: nz_cols_def)
    have idl: "index (nz_cols xs) (xs ! p) < length (nz_cols xs)"
      using mem by (simp add: index_less_size_conv)
    have "u ! index (nz_cols xs) (xs ! p)
            = t ! index xs (nz_cols xs ! index (nz_cols xs) (xs ! p))"
      unfolding pj[symmetric] cyl_proj_def perm_tuple_def using idl by simp
    also have "nz_cols xs ! index (nz_cols xs) (xs ! p) = xs ! p" using mem by simp
    also have "t ! index xs (xs ! p) = t ! p" using index_nth_id[OF d px] by simp
    finally have "u ! index (nz_cols xs) (xs ! p) = t ! p" .
    thus ?thesis using False px by (simp add: ecyl_wit_def)
  qed
qed

theorem claimd_acyl_exact:
  assumes d: "distinct xs"
  shows "A.claimd (acyl_exact N xs c)
       = {(u, i). length u = length (nz_cols xs) \<and> i < N \<and>
            (\<forall>t. length t = length xs \<and> cyl_proj xs t = u \<longrightarrow> (t, i) \<in> A.claimd c)}"
proof -
  define ps where ps_def:
    "ps = concat (map (\<lambda>p. map (\<lambda>g. (g, snd p)) (anorm (length xs) (fst p))) c)"
  have psL: "length g = length xs" if "(g, R) \<in> set ps" for g R
    using that unfolding ps_def by (auto dest: anorm_length)
  have main: "(u, i) \<in> A.claimd (acyl_exact N xs c)
                \<longleftrightarrow> (length u = length (nz_cols xs) \<and> i < N \<and>
                     (\<forall>t. length t = length xs \<and> cyl_proj xs t = u \<longrightarrow> (t, i) \<in> A.claimd c))"
    for u i
  proof -
    have LHSd: "(u, i) \<in> A.claimd (acyl_exact N xs c)
                  \<longleftrightarrow> (\<exists>(ss, cl) \<in> set (ecyl_branches N xs ps).
                        csels_cover ss \<and> (u, i) \<in> A.claimd cl)"
      unfolding acyl_exact_def A.claimd_concat ps_def[symmetric] by auto
    show ?thesis
    proof (cases "i < N")
      case False
      have L: "(u, i) \<notin> A.claimd (acyl_exact N xs c)"
      proof
        assume "(u, i) \<in> A.claimd (acyl_exact N xs c)"
        then obtain ss cl where "(ss, cl) \<in> set (ecyl_branches N xs ps)"
          and "(u, i) \<in> A.claimd cl" using LHSd by auto
        hence "i < N" by (rule ecyl_branches_bounded)
        thus False using False by simp
      qed
      show ?thesis using L False by simp
    next
      case True
      let ?SS = "map (\<lambda>p. zsel xs (fst p))
                   (filter (\<lambda>p. cell_match (cyl_proj xs (fst p)) u \<and> i \<in> rdenot (snd p)) ps)"
      show ?thesis
      proof (cases "length u = length (nz_cols xs)")
        case lok: True
        have step: "(ecyl_wit xs u z, i) \<in> A.claimd c
                      \<longleftrightarrow> (\<exists>(g, R) \<in> set ps.
                            (cell_match (cyl_proj xs g) u \<and> i \<in> rdenot R)
                            \<and> z \<in> cdenot (zsel xs g))" for z
        proof -
          let ?ct = "ecyl_wit xs u z"
          have lct: "length ?ct = length xs" by simp
          have bridge: "cyl_proj xs ?ct = u" by (rule ecyl_wit_proj[OF d lok])
          have "(?ct, i) \<in> A.claimd c
                  \<longleftrightarrow> (\<exists>p \<in> set c. ?ct \<in> adenot (fst p) \<and> i \<in> rdenot (snd p))"
            unfolding A.claimd_def by auto
          also have "\<dots> \<longleftrightarrow> (\<exists>(g, R) \<in> set ps. cell_match g ?ct \<and> i \<in> rdenot R)"
          proof
            assume "\<exists>p \<in> set c. ?ct \<in> adenot (fst p) \<and> i \<in> rdenot (snd p)"
            then obtain p where p1: "p \<in> set c" and p2: "?ct \<in> adenot (fst p)"
              and p3: "i \<in> rdenot (snd p)" by blast
            obtain g where "g \<in> set (anorm (length xs) (fst p))" and "cell_match g ?ct"
              using anorm_correct[of "length xs" "fst p" ?ct] p2 lct by auto
            thus "\<exists>(g, R) \<in> set ps. cell_match g ?ct \<and> i \<in> rdenot R"
              using p1 p3 unfolding ps_def by force
          next
            assume "\<exists>(g, R) \<in> set ps. cell_match g ?ct \<and> i \<in> rdenot R"
            then obtain g R where gR: "(g, R) \<in> set ps" and mg: "cell_match g ?ct"
              and iR: "i \<in> rdenot R" by force
            from gR[unfolded ps_def] obtain p where p1: "p \<in> set c"
              and p2: "g \<in> set (anorm (length xs) (fst p))" and p3: "R = snd p" by auto
            have "?ct \<in> adenot (fst p)"
              using anorm_correct[of "length xs" "fst p" ?ct] p2 mg by auto
            thus "\<exists>p \<in> set c. ?ct \<in> adenot (fst p) \<and> i \<in> rdenot (snd p)"
              using p1 iR p3 by auto
          qed
          also have "\<dots> \<longleftrightarrow> (\<exists>(g, R) \<in> set ps.
                              (cell_match (cyl_proj xs g) u \<and> i \<in> rdenot R)
                              \<and> z \<in> cdenot (zsel xs g))"
          proof -
            have per: "cell_match g ?ct
                         \<longleftrightarrow> cell_match (cyl_proj xs g) u \<and> z \<in> cdenot (zsel xs g)"
              if gR: "(g, R) \<in> set ps" for g R
            proof -
              have lg: "length xs = length g" using psL[OF gR] by simp
              have zv: "\<And>q. q < length xs \<Longrightarrow> xs ! q = 0 \<Longrightarrow> ?ct ! q = z"
                by (simp add: ecyl_wit_def)
              have "cell_match g ?ct \<longleftrightarrow>
                      cell_match (cyl_proj xs g) (cyl_proj xs ?ct)
                      \<and> (\<forall>q < length xs. xs ! q = 0 \<longrightarrow> ?ct ! q \<in> cdenot (g ! q))"
                by (rule cell_match_split[OF lg lct[symmetric] d])
              also have "\<dots> \<longleftrightarrow> cell_match (cyl_proj xs g) u \<and> z \<in> cdenot (zsel xs g)"
                using bridge zsel_correct[OF d zv] by simp
              finally show ?thesis .
            qed
            show ?thesis
            proof
              assume "\<exists>(g, R) \<in> set ps. cell_match g ?ct \<and> i \<in> rdenot R"
              then obtain g R where gR: "(g, R) \<in> set ps" and mg: "cell_match g ?ct"
                and iR: "i \<in> rdenot R" by force
              show "\<exists>(g, R) \<in> set ps. (cell_match (cyl_proj xs g) u \<and> i \<in> rdenot R)
                      \<and> z \<in> cdenot (zsel xs g)"
                using per[OF gR] mg gR iR by auto
            next
              assume "\<exists>(g, R) \<in> set ps. (cell_match (cyl_proj xs g) u \<and> i \<in> rdenot R)
                        \<and> z \<in> cdenot (zsel xs g)"
              then obtain g R where gR: "(g, R) \<in> set ps"
                and mp: "cell_match (cyl_proj xs g) u" and iR: "i \<in> rdenot R"
                and zz: "z \<in> cdenot (zsel xs g)" by force
              show "\<exists>(g, R) \<in> set ps. cell_match g ?ct \<and> i \<in> rdenot R"
                using per[OF gR] mp zz gR iR by auto
            qed
          qed
          finally show ?thesis .
        qed
        have pre: "(\<forall>t. length t = length xs \<and> cyl_proj xs t = u \<longrightarrow> (t, i) \<in> A.claimd c)
                     \<longleftrightarrow> (\<forall>z. (ecyl_wit xs u z, i) \<in> A.claimd c)"
        proof
          assume A: "\<forall>t. length t = length xs \<and> cyl_proj xs t = u \<longrightarrow> (t, i) \<in> A.claimd c"
          show "\<forall>z. (ecyl_wit xs u z, i) \<in> A.claimd c"
          proof
            fix z
            have "length (ecyl_wit xs u z) = length xs" by simp
            moreover have "cyl_proj xs (ecyl_wit xs u z) = u" by (rule ecyl_wit_proj[OF d lok])
            ultimately show "(ecyl_wit xs u z, i) \<in> A.claimd c" using A by blast
          qed
        next
          assume B: "\<forall>z. (ecyl_wit xs u z, i) \<in> A.claimd c"
          show "\<forall>t. length t = length xs \<and> cyl_proj xs t = u \<longrightarrow> (t, i) \<in> A.claimd c"
          proof (intro allI impI)
            fix t assume "length t = length xs \<and> cyl_proj xs t = u"
            hence lt: "length t = length xs" and pj: "cyl_proj xs t = u" by auto
            have "t = ecyl_wit xs u (if 0 \<in> set xs then t ! index xs 0 else undefined)"
              by (rule preimage_eq_wit[OF d lt pj])
            thus "(t, i) \<in> A.claimd c" using B by metis
          qed
        qed
        have cover: "(\<forall>z. \<exists>(g, R) \<in> set ps.
                         (cell_match (cyl_proj xs g) u \<and> i \<in> rdenot R)
                         \<and> z \<in> cdenot (zsel xs g))
                       \<longleftrightarrow> csels_cover ?SS"
        proof -
          have E: "(\<exists>(g, R) \<in> set ps. (cell_match (cyl_proj xs g) u \<and> i \<in> rdenot R)
                      \<and> z \<in> cdenot (zsel xs g))
                     \<longleftrightarrow> (\<exists>s \<in> set ?SS. z \<in> cdenot s)" for z
          proof
            assume "\<exists>(g, R) \<in> set ps. (cell_match (cyl_proj xs g) u \<and> i \<in> rdenot R)
                      \<and> z \<in> cdenot (zsel xs g)"
            then obtain g R where gR: "(g, R) \<in> set ps"
              and c1: "cell_match (cyl_proj xs g) u" and c2: "i \<in> rdenot R"
              and c3: "z \<in> cdenot (zsel xs g)" by auto
            have "(g, R) \<in> set (filter (\<lambda>p. cell_match (cyl_proj xs (fst p)) u
                                            \<and> i \<in> rdenot (snd p)) ps)"
              using gR c1 c2 by simp
            hence "zsel xs g \<in> set ?SS" by force
            thus "\<exists>s \<in> set ?SS. z \<in> cdenot s" using c3 by blast
          next
            assume "\<exists>s \<in> set ?SS. z \<in> cdenot s"
            then obtain p where pf: "p \<in> set ps"
              and pc1: "cell_match (cyl_proj xs (fst p)) u" and pc2: "i \<in> rdenot (snd p)"
              and zs: "z \<in> cdenot (zsel xs (fst p))" by auto
            thus "\<exists>(g, R) \<in> set ps. (cell_match (cyl_proj xs g) u \<and> i \<in> rdenot R)
                    \<and> z \<in> cdenot (zsel xs g)" by force
          qed
          have "(\<forall>z. \<exists>(g, R) \<in> set ps. (cell_match (cyl_proj xs g) u \<and> i \<in> rdenot R)
                   \<and> z \<in> cdenot (zsel xs g))
                  \<longleftrightarrow> (\<forall>z. \<exists>s \<in> set ?SS. z \<in> cdenot s)" using E by blast
          also have "\<dots> \<longleftrightarrow> (\<Union>s \<in> set ?SS. cdenot s) = UNIV"
          proof
            assume "\<forall>z. \<exists>s \<in> set ?SS. z \<in> cdenot s"
            thus "(\<Union>s \<in> set ?SS. cdenot s) = UNIV" by blast
          next
            assume U: "(\<Union>s \<in> set ?SS. cdenot s) = UNIV"
            show "\<forall>z. \<exists>s \<in> set ?SS. z \<in> cdenot s"
            proof
              fix z
              have "z \<in> (\<Union>s \<in> set ?SS. cdenot s)" unfolding U by simp
              thus "\<exists>s \<in> set ?SS. z \<in> cdenot s" by blast
            qed
          qed
          also have "\<dots> \<longleftrightarrow> csels_cover ?SS" using csels_cover_correct by blast
          finally show ?thesis .
        qed
        have "(u, i) \<in> A.claimd (acyl_exact N xs c)
                \<longleftrightarrow> (\<exists>(ss, cl) \<in> set (ecyl_branches N xs ps).
                      csels_cover ss \<and> (u, i) \<in> A.claimd cl)"
          by (rule LHSd)
        also have "\<dots> \<longleftrightarrow> csels_cover ?SS"
          by (rule ecyl_branches_split[OF True])
        also have "\<dots> \<longleftrightarrow> (\<forall>z. \<exists>(g, R) \<in> set ps.
                            (cell_match (cyl_proj xs g) u \<and> i \<in> rdenot R)
                            \<and> z \<in> cdenot (zsel xs g))"
          by (rule cover[symmetric])
        also have "\<dots> \<longleftrightarrow> (\<forall>z. (ecyl_wit xs u z, i) \<in> A.claimd c)"
          using step by blast
        also have "\<dots> \<longleftrightarrow> (\<forall>t. length t = length xs \<and> cyl_proj xs t = u
                            \<longrightarrow> (t, i) \<in> A.claimd c)"
          by (rule pre[symmetric])
        finally show ?thesis using lok True by simp
      next
        case lbad: False
        have F: "filter (\<lambda>p. cell_match (cyl_proj xs (fst p)) u \<and> i \<in> rdenot (snd p)) ps = []"
        proof (intro filter_False ballI)
          fix p assume "p \<in> set ps"
          show "\<not> (cell_match (cyl_proj xs (fst p)) u \<and> i \<in> rdenot (snd p))"
          proof
            assume "cell_match (cyl_proj xs (fst p)) u \<and> i \<in> rdenot (snd p)"
            hence "length u = length (cyl_proj xs (fst p))" using cell_match_length by auto
            thus False using lbad by (simp add: cyl_proj_def perm_tuple_def)
          qed
        qed
        have "(u, i) \<in> A.claimd (acyl_exact N xs c)
                \<longleftrightarrow> (\<exists>(ss, cl) \<in> set (ecyl_branches N xs ps).
                      csels_cover ss \<and> (u, i) \<in> A.claimd cl)"
          by (rule LHSd)
        also have "\<dots> \<longleftrightarrow> csels_cover ?SS"
          by (rule ecyl_branches_split[OF True])
        finally have "(u, i) \<in> A.claimd (acyl_exact N xs c) \<longleftrightarrow> csels_cover []"
          unfolding F by simp
        thus ?thesis using lbad by (simp add: csels_cover_def)
      qed
    qed
  qed
  show ?thesis
  proof (intro set_eqI)
    fix q :: "event_data list \<times> nat"
    obtain u i where qe: "q = (u, i)" by (cases q) auto
    show "q \<in> A.claimd (acyl_exact N xs c)
            \<longleftrightarrow> q \<in> {(u, i). length u = length (nz_cols xs) \<and> i < N \<and>
                 (\<forall>t. length t = length xs \<and> cyl_proj xs t = u \<longrightarrow> (t, i) \<in> A.claimd c)}"
      unfolding qe using main[of u i] by simp
  qed
qed

lemma nz_cols_ne: "nz_cols xs = filter (\<lambda>x. x \<noteq> 0) xs"
  unfolding nz_cols_def by (rule filter_cong[OF refl]) auto

lemma SSE_alt:
  "SSE xs dn = {(u, i). length u = length (nz_cols xs) \<and>
     (\<forall>t. length t = length xs \<and> cyl_proj xs t = u \<longrightarrow> (t, i) \<in> dn)}"
  unfolding SSE_def cyl_proj_def nz_cols_ne ..

subsection \<open>The station\<close>

section \<open>The twelfth and thirteenth stations: @{const Prev} and @{const Next} over claims\<close>

text \<open>Neither settled set needs a sweep: @{const prev_settled_o} shifts each stripe's region up
  by one under a knownness guard plus a zero slab, and @{const next_settled_o} shifts it down.
  The verdict traffic, gated by @{const special_certain}, is concrete and untouched.\<close>

definition claim_prev_o :: "obs_seq \<Rightarrow> nat \<Rightarrow> (asel \<times> region) list \<Rightarrow> (asel \<times> region) list" where
  "claim_prev_o obs n CB = A.claim_inter [(ACell (any_cell n), Region (obs_lit_bound obs) [])]
     ((AAny, region_of_pred (obs_lit_bound obs) (\<lambda>i. i = 0 \<and> obs_known obs i))
      # map (\<lambda>p. (fst p, region_of_pred (obs_lit_bound obs)
           (\<lambda>i. obs_known obs i \<and> (\<exists>j. i = Suc j \<and> obs_known obs j \<and> j \<in> rdenot (snd p))))) CB)"

definition claim_next_o :: "obs_seq \<Rightarrow> nat \<Rightarrow> (asel \<times> region) list \<Rightarrow> (asel \<times> region) list" where
  "claim_next_o obs n CB = A.claim_inter [(ACell (any_cell n), Region (obs_lit_bound obs) [])]
     (map (\<lambda>p. (fst p, region_of_pred (obs_lit_bound obs)
          (\<lambda>i. obs_known obs i \<and> obs_known obs (Suc i) \<and> Suc i \<in> rdenot (snd p)))) CB)"

lemma pn_out_all_Val: "x \<in> set (map (\<lambda>(v, j). routput.Val (f j) v) l) \<Longrightarrow> \<exists>i v. x = routput.Val i v"
  by auto

section \<open>The fourteenth station: the atomic-guard anti-join over claims\<close>

text \<open>@{const antijoin_atom_op_r} adds one claim channel to the anti-join: the escape cylinder
  over the guard-verdict log.  The log is a concrete list in the station's state, and each
  logged verdict's escape slice is ONE relocated point cell, so the whole escape set
  @{const ESCA} is a claim by construction and every emission subtracts it exactly.\<close>

lemma cell_match_CIs: "cell_match (map CIs v) t \<longleftrightarrow> t = v"
  unfolding cell_match_def by (auto simp: list_eq_iff_nth_eq)

section \<open>The fifteenth station: the negated-temporal atoms over claims\<close>

text \<open>@{const neg_atom_op_r} augments each negated-temporal settled set with the KILL set from
  the \<alpha>-verdict log.  The log is finite and concrete, so tuple space partitions by which logged
  \<alpha>-value the projection hits: each logged value contributes one relocated point cell whose
  region is that value's own window sweep, and the tuples hitting no logged value share the
  empty-log sweep behind one relocated complement stripe.  The kill set is therefore a claim by
  construction, and every emission is again a bounded claim difference.\<close>

lemma in_K_list: "k \<in> set (map snd (filter (\<lambda>p. fst p = w) val)) \<longleftrightarrow> (w, k) \<in> set val"
  by force

lemma in_K_img: "k \<in> snd ` {x \<in> set val. fst x = w} \<longleftrightarrow> (w, k) \<in> set val"
  by force

fun nkill_pred :: "Temporal \<Rightarrow> \<I> \<Rightarrow> obs_seq \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> bool" where
  "nkill_pred Temporal.Past I obs K i =
     (\<forall>j. j \<le> i \<longrightarrow> \<not> ofail I obs i j \<longrightarrow> (\<exists>k \<in> {j<..i}. k \<in> set K))"
| "nkill_pred Temporal.Future I obs K i =
     (\<forall>j. i \<le> j \<longrightarrow> \<not> oufail I obs i j \<longrightarrow> (\<exists>k \<in> {i..<j}. k \<in> set K))"

section \<open>The network wiring: composing station simulations\<close>

text \<open>Every station theorem has the same shape: over any admissible run, the claim operator's
  outputs erase to the reference operator's outputs, and its state stays inside the station
  family.  @{const comp_op_r} composes children with a node operator, so the wiring layer needs
  that shape as ONE predicate, closed under steps, together with the claim twin of the
  composition and a fold invariant: the run-level predicate is transition-closed by prefix
  cancellation, so no coinduction is needed.  The predicate also carries the output PURITY the
  consumers demand: every advance claim a subnetwork emits denotes tuples of its own arity.\<close>

lemma steps_single: "steps q [m] = (fst (step q m), snd (step q m))"
  by (simp add: steps_Cons)

subsection \<open>The claim composition\<close>

text \<open>The composite step, computed concretely per child count exactly as on the reference
  side: with @{thm enum_2'} the fold visits channel \<open>2\<close> before \<open>1\<close>, and the unary child sits on
  channel \<open>0\<close>.\<close>

subsection \<open>The relayout twin\<close>

text \<open>@{const relayout_op} pushes a column permutation over every output; on the claim side the
  permutation of an advance is @{const claim_relo}, exact on arity-pure claims, and the wrapped
  station's own purity IS that hypothesis, so the simulation composes without a side condition.\<close>

lemma tpure_claim_relo:
  assumes sub: "set src \<subseteq> set dst" and ds: "distinct src" and dd: "distinct dst"
  shows "tpure (length dst) (claim_relo src dst c)"
  unfolding tpure_def claim_relo_claimd[OF sub ds dd] by auto

subsection \<open>Station purity and the temporal csim corollaries\<close>

lemma tpure_empty: "tpure n []"
  unfolding tpure_def A.claimd_def by auto

subsection \<open>The light stations as csim instances\<close>

subsection \<open>The leaf stations as csim instances\<close>

subsection \<open>The binary stations as csim instances\<close>

lemma tpure_inter1: "tpure n a \<Longrightarrow> tpure n (A.claim_inter a b)"
  unfolding tpure_def A.claim_inter_correct by auto

subsection \<open>Case helpers, abstract in the children\<close>

lemma card_FV_len: "card (FV_tra \<gamma>) = length (fv_tra \<gamma>)"
  by (simp add: distinct_card)

lemma set_sane_union: "distinct ys \<Longrightarrow> set (sane_union xs ys) = set xs \<union> set ys"
  by (auto simp: sane_union_alt)

subsection \<open>The network simulation\<close>

subsection \<open>End-to-end correctness of the executable network\<close>

text \<open>Composing the simulation with the reference capstones: running the CLAIM network on any
  finite token list whose erasure drives the empty trace to @{term \<pi>} emits exactly the semantic
  verdict set at @{term \<pi>}, every emitted verdict is true of every complete trace the input
  embeds into, and every true verdict whose @{const RSS} condition holds is emitted.  The
  network's state is claims end to end, its messages are finite, and no hypothesis mentions the
  monitor beyond well-formedness of the formula.\<close>

section \<open>Code setup\<close>

text \<open>The stations are exact but not yet executable: three constructs in the reachable graph
  denote rather than compute.  Each is replaced by a @{attribute code} equation proved from the
  existing characterisations, so no statement and no proof of the development changes.\<close>

subsection \<open>The already-emitted sets of the temporal stations\<close>

text \<open>@{const since_emitted_o} and @{const until_emitted_o} are the dedup filters of the
  @{const Since} and @{const Until} verdict traffic.  They are exactly the union, over the stored
  \<beta>-witnesses, of the anchor scans the same operators already use to GENERATE verdicts, and those
  scans are bounded lists.  So the filter is a list membership.\<close>

definition semit :: "('a list \<Rightarrow> 'a list) \<Rightarrow> \<I> \<Rightarrow> obs_seq
     \<Rightarrow> ('a list \<times> nat) list \<Rightarrow> ('a list \<times> nat) list \<Rightarrow> ('a list \<times> nat) list" where
  "semit proj I obs v\<alpha>l v\<beta>l = concat (map (\<lambda>(v, j).
      map (\<lambda>i. (v, i)) (scan_beta I obs v\<alpha>l (proj v) j)) v\<beta>l)"

definition uemit :: "('a list \<Rightarrow> 'a list) \<Rightarrow> \<I> \<Rightarrow> obs_seq
     \<Rightarrow> ('a list \<times> nat) list \<Rightarrow> ('a list \<times> nat) list \<Rightarrow> ('a list \<times> nat) list" where
  "uemit proj I obs v\<alpha>l v\<beta>l = concat (map (\<lambda>(v, j).
      map (\<lambda>i. (v, i)) (scan_beta_fut I obs v\<alpha>l (proj v) j)) v\<beta>l)"

lemma semit_set:
  "set (semit proj I obs v\<alpha>l v\<beta>l) = since_emitted_o proj I obs (set v\<alpha>l) (set v\<beta>l)"
proof (intro set_eqI)
  fix q :: "'a list \<times> nat"
  obtain v i where qe: "q = (v, i)" by (cases q) auto
  have L: "(v, i) \<in> set (semit proj I obs v\<alpha>l v\<beta>l)
             \<longleftrightarrow> (\<exists>j. (v, j) \<in> set v\<beta>l \<and> i \<in> set (scan_beta I obs v\<alpha>l (proj v) j))"
  proof
    assume "(v, i) \<in> set (semit proj I obs v\<alpha>l v\<beta>l)"
    thus "\<exists>j. (v, j) \<in> set v\<beta>l \<and> i \<in> set (scan_beta I obs v\<alpha>l (proj v) j)"
      unfolding semit_def by (auto split: prod.splits)
  next
    assume "\<exists>j. (v, j) \<in> set v\<beta>l \<and> i \<in> set (scan_beta I obs v\<alpha>l (proj v) j)"
    then obtain j where jm: "(v, j) \<in> set v\<beta>l"
      and im: "i \<in> set (scan_beta I obs v\<alpha>l (proj v) j)" by blast
    have Fx: "(v, i) \<in> set ((\<lambda>(w, j). map (\<lambda>i. (w, i))
                 (scan_beta I obs v\<alpha>l (proj w) j)) (v, j))"
      using im by simp
    show "(v, i) \<in> set (semit proj I obs v\<alpha>l v\<beta>l)"
      unfolding semit_def set_concat set_map using jm Fx by blast
  qed
  have R: "(v, i) \<in> since_emitted_o proj I obs (set v\<alpha>l) (set v\<beta>l)
             \<longleftrightarrow> (\<exists>j. j \<le> i \<and> tp_qualifies I obs j i \<and> (v, j) \<in> set v\<beta>l
                    \<and> (\<forall>k \<in> {j<..i}. (proj v, k) \<in> set v\<alpha>l))"
    unfolding since_emitted_o_def by auto
  show "q \<in> set (semit proj I obs v\<alpha>l v\<beta>l)
          \<longleftrightarrow> q \<in> since_emitted_o proj I obs (set v\<alpha>l) (set v\<beta>l)"
    unfolding qe L R scan_beta_set by auto
qed

lemma uemit_set:
  "set (uemit proj I obs v\<alpha>l v\<beta>l) = until_emitted_o proj I obs (set v\<alpha>l) (set v\<beta>l)"
proof (intro set_eqI)
  fix q :: "'a list \<times> nat"
  obtain v i where qe: "q = (v, i)" by (cases q) auto
  have L: "(v, i) \<in> set (uemit proj I obs v\<alpha>l v\<beta>l)
             \<longleftrightarrow> (\<exists>j. (v, j) \<in> set v\<beta>l \<and> i \<in> set (scan_beta_fut I obs v\<alpha>l (proj v) j))"
  proof
    assume "(v, i) \<in> set (uemit proj I obs v\<alpha>l v\<beta>l)"
    thus "\<exists>j. (v, j) \<in> set v\<beta>l \<and> i \<in> set (scan_beta_fut I obs v\<alpha>l (proj v) j)"
      unfolding uemit_def by (auto split: prod.splits)
  next
    assume "\<exists>j. (v, j) \<in> set v\<beta>l \<and> i \<in> set (scan_beta_fut I obs v\<alpha>l (proj v) j)"
    then obtain j where jm: "(v, j) \<in> set v\<beta>l"
      and im: "i \<in> set (scan_beta_fut I obs v\<alpha>l (proj v) j)" by blast
    have Fx: "(v, i) \<in> set ((\<lambda>(w, j). map (\<lambda>i. (w, i))
                 (scan_beta_fut I obs v\<alpha>l (proj w) j)) (v, j))"
      using im by simp
    show "(v, i) \<in> set (uemit proj I obs v\<alpha>l v\<beta>l)"
      unfolding uemit_def set_concat set_map using jm Fx by blast
  qed
  have R: "(v, i) \<in> until_emitted_o proj I obs (set v\<alpha>l) (set v\<beta>l)
             \<longleftrightarrow> (\<exists>j. i \<le> j \<and> tp_qualifies I obs i j \<and> (v, j) \<in> set v\<beta>l
                    \<and> (\<forall>k \<in> {i..<j}. (proj v, k) \<in> set v\<alpha>l))"
    unfolding until_emitted_o_def by auto
  show "q \<in> set (uemit proj I obs v\<alpha>l v\<beta>l)
          \<longleftrightarrow> q \<in> until_emitted_o proj I obs (set v\<alpha>l) (set v\<beta>l)"
    unfolding qe L R scan_beta_fut_set by auto
qed

lemma beta_out_code [code]:
  "beta_out proj I obs v\<alpha> v\<beta> v j = map (\<lambda>i. routput.Val i v)
     (filter (\<lambda>i. (v, i) \<notin> set (semit proj I obs v\<alpha> v\<beta>))
        (scan_beta I obs v\<alpha> (proj v) j))"
  unfolding beta_out_def semit_set ..

lemma alpha_out_code [code]:
  "alpha_out proj I obs v\<alpha> v\<beta> a k = remdups (concat (map (\<lambda>(w, j). if proj w = a \<and> j < k
       then map (\<lambda>i. routput.Val i w)
          (filter (\<lambda>i. (w, i) \<notin> set (semit proj I obs v\<alpha> v\<beta>))
             (filter (\<lambda>i. k \<le> i) (scan_beta I obs ((a, k) # v\<alpha>) a j)))
       else []) v\<beta>))"
  unfolding alpha_out_def semit_set ..

lemma ts_out_code [code]:
  "ts_out proj I obs obs' v\<alpha> v\<beta> = remdups (concat (map (\<lambda>(w, j).
       map (\<lambda>i. routput.Val i w)
         (filter (\<lambda>i. (w, i) \<notin> set (semit proj I obs v\<alpha> v\<beta>))
            (scan_beta I obs' v\<alpha> (proj w) j))) v\<beta>))"
  unfolding ts_out_def semit_set ..

lemma beta_out_fut_code [code]:
  "beta_out_fut proj I obs v\<alpha> v\<beta> v j = map (\<lambda>i. routput.Val i v)
     (filter (\<lambda>i. (v, i) \<notin> set (uemit proj I obs v\<alpha> v\<beta>))
        (scan_beta_fut I obs v\<alpha> (proj v) j))"
  unfolding beta_out_fut_def uemit_set ..

lemma alpha_out_fut_code [code]:
  "alpha_out_fut proj I obs v\<alpha> v\<beta> a k = remdups (concat (map (\<lambda>(w, j). if proj w = a \<and> k < j
       then map (\<lambda>i. routput.Val i w)
          (filter (\<lambda>i. (w, i) \<notin> set (uemit proj I obs v\<alpha> v\<beta>))
             (filter (\<lambda>i. i \<le> k) (scan_beta_fut I obs ((a, k) # v\<alpha>) a j)))
       else []) v\<beta>))"
  unfolding alpha_out_fut_def uemit_set ..

lemma ts_out_fut_code [code]:
  "ts_out_fut proj I obs obs' v\<alpha> v\<beta> = remdups (concat (map (\<lambda>(w, j).
       map (\<lambda>i. routput.Val i w)
         (filter (\<lambda>i. (w, i) \<notin> set (uemit proj I obs v\<alpha> v\<beta>))
            (scan_beta_fut I obs' v\<alpha> (proj w) j))) v\<beta>))"
  unfolding ts_out_fut_def uemit_set ..

subsection \<open>The emission order\<close>

text \<open>@{const set_to_list} is sorted by the comparator wherever one exists, and the choice
  fallback survives only at comparator-less or infinite arguments, which the network never
  produces.  The fallback becomes an explicit abort, so the executable code is total on
  everything the network actually builds.\<close>

lemma set_to_list_code [code]:
  "set_to_list (X :: ('x :: ccompare) set) =
     (if ID CCOMPARE('x) = None \<or> infinite X
      then Code.abort (STR ''set_to_list: no comparator or infinite argument'')
             (\<lambda>_. set_to_list X)
      else csorted_list_of_set X)"
proof (cases "ID CCOMPARE('x) = None \<or> infinite X")
  case True thus ?thesis by (simp add: Code.abort_def)
next
  case False
  then obtain c where c: "ID CCOMPARE('x) = Some c" and f: "finite X" by auto
  show ?thesis unfolding set_to_list_def by (simp add: c f)
qed

subsection \<open>Decidable tests in place of denotations\<close>

text \<open>The remaining reachable definitions phrase their tests as membership in a denotation or as
  a quantifier over a value type.  Each has a decision procedure already proved beside it, so the
  @{attribute code} equations below are the same tests written through those procedures.\<close>

lemma cell_pre_code [code]:
  "cell_pre xs ts g =
     (if length g = length ts
         \<and> (\<forall>p < length ts. (case ts ! p of Formula.Const c \<Rightarrow> csel_mem c (g ! p) | _ \<Rightarrow> True))
      then cells_cross (map (\<lambda>q. csel_fold
             (map ((!) g) (filter (\<lambda>p. ts ! p = Formula.Var (xs ! q)) [0 ..< length ts])))
             [0 ..< length xs])
      else [])"
proof -
  have "(\<forall>c. ts ! p = Formula.Const c \<longrightarrow> c \<in> cdenot (g ! p))
          \<longleftrightarrow> (case ts ! p of Formula.Const c \<Rightarrow> csel_mem c (g ! p) | _ \<Rightarrow> True)" for p
    by (cases "ts ! p") (auto simp: csel_mem_correct)
  thus ?thesis unfolding cell_pre_def by simp
qed

lemma csels_cover_code [code]:
  "csels_cover ss \<longleftrightarrow> CAny \<in> set ss \<or>
     (\<exists>s \<in> set ss. case s of CNot cs \<Rightarrow> (\<forall>x \<in> set cs. \<exists>s' \<in> set ss. csel_mem x s')
        | _ \<Rightarrow> False)"
proof -
  have "(\<exists>cs. CNot cs \<in> set ss \<and> (\<forall>x \<in> set cs. \<exists>s \<in> set ss. x \<in> cdenot s))
          \<longleftrightarrow> (\<exists>s \<in> set ss. case s of CNot cs \<Rightarrow> (\<forall>x \<in> set cs. \<exists>s' \<in> set ss. csel_mem x s')
                 | _ \<Rightarrow> False)"
  proof
    assume "\<exists>cs. CNot cs \<in> set ss \<and> (\<forall>x \<in> set cs. \<exists>s \<in> set ss. x \<in> cdenot s)"
    then obtain cs where m: "CNot cs \<in> set ss"
      and a: "\<forall>x \<in> set cs. \<exists>s \<in> set ss. x \<in> cdenot s" by blast
    have "case CNot cs of CNot cs' \<Rightarrow> (\<forall>x \<in> set cs'. \<exists>s' \<in> set ss. csel_mem x s')
            | _ \<Rightarrow> False"
      using a by (simp add: csel_mem_correct)
    thus "\<exists>s \<in> set ss. case s of CNot cs \<Rightarrow> (\<forall>x \<in> set cs. \<exists>s' \<in> set ss. csel_mem x s')
            | _ \<Rightarrow> False"
      using m by blast
  next
    assume "\<exists>s \<in> set ss. case s of CNot cs \<Rightarrow> (\<forall>x \<in> set cs. \<exists>s' \<in> set ss. csel_mem x s')
              | _ \<Rightarrow> False"
    then obtain s where sm: "s \<in> set ss"
      and sc: "case s of CNot cs \<Rightarrow> (\<forall>x \<in> set cs. \<exists>s' \<in> set ss. csel_mem x s')
                 | _ \<Rightarrow> False" by blast
    obtain cs where se: "s = CNot cs" using sc by (cases s) auto
    show "\<exists>cs. CNot cs \<in> set ss \<and> (\<forall>x \<in> set cs. \<exists>s \<in> set ss. x \<in> cdenot s)"
      using sm sc unfolding se by (auto simp: csel_mem_correct)
  qed
  thus ?thesis unfolding csels_cover_def by simp
qed

lemma region_compl_upto_code [code]:
  "region_compl_upto N R = Region 0 (map (\<lambda>i. (i, i)) (filter (\<lambda>i. \<not> region_mem R i) [0 ..< N]))"
  unfolding region_compl_upto_def by (simp add: region_mem_correct)

lemma region_since_o_code [code]:
  "region_since_o I obs Ra Rb = region_of_pred (obs_lit_bound obs)
     (\<lambda>i. obs_known obs i \<and> (\<forall>j \<le> i. \<not> ofail I obs i j \<longrightarrow>
            obs_known obs j \<and> region_mem Rb j \<and> (\<forall>k \<in> {j<..i}. region_mem Ra k)))"
  unfolding region_since_o_def by (simp add: region_mem_correct)

lemma tregion_code [code]:
  "tregion t ps = foldr (\<lambda>p R. region_union (snd p) R)
                    (filter (\<lambda>p. asel_mem t (fst p)) ps) (Region 0 [])"
  unfolding tregion_def by (simp add: asel_mem_correct)

lemma claim_prev_o_code [code]:
  "claim_prev_o obs n CB = A.claim_inter [(ACell (any_cell n), Region (obs_lit_bound obs) [])]
     ((AAny, region_of_pred (obs_lit_bound obs) (\<lambda>i. i = 0 \<and> obs_known obs i))
      # map (\<lambda>p. (fst p, region_of_pred (obs_lit_bound obs)
           (\<lambda>i. obs_known obs i \<and> (case i of 0 \<Rightarrow> False
                  | Suc j \<Rightarrow> obs_known obs j \<and> region_mem (snd p) j)))) CB)"
proof -
  have pw: "(obs_known obs i \<and> (\<exists>j. i = Suc j \<and> obs_known obs j \<and> j \<in> rdenot R))
              = (obs_known obs i \<and> (case i of 0 \<Rightarrow> False
                   | Suc j \<Rightarrow> obs_known obs j \<and> region_mem R j))" for i R
    by (cases i) (auto simp: region_mem_correct)
  show ?thesis unfolding claim_prev_o_def pw ..
qed

lemma claim_next_o_code [code]:
  "claim_next_o obs n CB = A.claim_inter [(ACell (any_cell n), Region (obs_lit_bound obs) [])]
     (map (\<lambda>p. (fst p, region_of_pred (obs_lit_bound obs)
          (\<lambda>i. obs_known obs i \<and> obs_known obs (Suc i) \<and> region_mem (snd p) (Suc i)))) CB)"
  unfolding claim_next_o_def by (simp add: region_mem_correct)

lemma obs_known_code [code]:
  "obs_known obs i \<longleftrightarrow> (case find (inside_tp i) obs of
      Some (Literal a t) \<Rightarrow> a = i | _ \<Rightarrow> False)"
  unfolding obs_known_def by (auto split: option.splits obs.splits)

subsection \<open>The approximate-timestamp window tests\<close>

text \<open>@{const ofail} and @{const oufail} ask whether NO admissible pair of timestamps puts two
  time-points inside the interval.  Each time-point contributes a box of admissible timestamps,
  and the achievable differences of two boxes form one interval again, whose endpoints are plain
  arithmetic on the box bounds.  The quantifier over timestamps is therefore a disjointness test
  between two intervals.\<close>

definition box_lo :: "enat \<Rightarrow> nat \<Rightarrow> nat" where
  "box_lo b c = (case b of enat bb \<Rightarrow> c - bb | \<infinity> \<Rightarrow> 0)"

definition box_ok :: "nat \<Rightarrow> enat \<Rightarrow> nat \<Rightarrow> enat \<Rightarrow> \<I> \<Rightarrow> bool" where
  "box_ok a b c d I \<longleftrightarrow> \<not> enat a \<le> b \<or> \<not> enat c \<le> d
     \<or> d - enat a < enat (left I) \<or> right I < enat (box_lo b c)"

lemma box_diff_lo:
  assumes "a \<le> sA" and "enat sA \<le> b" and "c \<le> sB"
  shows "box_lo b c \<le> sB - sA"
proof (cases b)
  case (enat bb)
  have tb: "sA \<le> bb" using assms(2) enat by simp
  have "c - bb \<le> sB - bb" using assms(3) by (rule diff_le_mono)
  also have "\<dots> \<le> sB - sA" using tb by (rule diff_le_mono2)
  finally show ?thesis unfolding box_lo_def enat by simp
next
  case infinity
  show ?thesis unfolding box_lo_def infinity by simp
qed

lemma box_diff_hi:
  assumes "a \<le> sA" and "enat sB \<le> d"
  shows "enat (sB - sA) \<le> d - enat a"
proof -
  have "sB - sA \<le> sB - a" using assms(1) by (rule diff_le_mono2)
  hence "enat (sB - sA) \<le> enat (sB - a)" by simp
  also have "enat (sB - a) \<le> d - enat a" using assms(2) by (cases d) auto
  finally show ?thesis .
qed

lemma box_ok_correct:
  "box_ok a b c d I
     \<longleftrightarrow> (\<forall>sA sB. a \<le> sA \<longrightarrow> enat sA \<le> b \<longrightarrow> c \<le> sB \<longrightarrow> enat sB \<le> d
            \<longrightarrow> \<not> mem (sB - sA) I)"
proof (cases "enat a \<le> b \<and> enat c \<le> d")
  case False
  have R: "\<forall>sA sB. a \<le> sA \<longrightarrow> enat sA \<le> b \<longrightarrow> c \<le> sB \<longrightarrow> enat sB \<le> d
             \<longrightarrow> \<not> mem (sB - sA) I"
  proof (intro allI impI)
    fix sA sB
    assume t: "a \<le> sA" and tb: "enat sA \<le> b" and t': "c \<le> sB" and t'd: "enat sB \<le> d"
    have A0: "enat a \<le> enat sA" using t by simp
    have A1: "enat a \<le> b" using A0 tb by (rule order_trans)
    have B0: "enat c \<le> enat sB" using t' by simp
    have A2: "enat c \<le> d" using B0 t'd by (rule order_trans)
    show "\<not> mem (sB - sA) I" using A1 A2 False by simp
  qed
  have "box_ok a b c d I" using False unfolding box_ok_def by auto
  thus ?thesis using R by blast
next
  case True
  hence ab: "enat a \<le> b" and cd: "enat c \<le> d" by auto
  show ?thesis
  proof
    assume "box_ok a b c d I"
    hence D: "d - enat a < enat (left I) \<or> right I < enat (box_lo b c)"
      using True unfolding box_ok_def by simp
    show "\<forall>sA sB. a \<le> sA \<longrightarrow> enat sA \<le> b \<longrightarrow> c \<le> sB \<longrightarrow> enat sB \<le> d
            \<longrightarrow> \<not> mem (sB - sA) I"
    proof (intro allI impI)
      fix sA sB
      assume t: "a \<le> sA" and tb: "enat sA \<le> b" and t': "c \<le> sB" and t'd: "enat sB \<le> d"
      from D show "\<not> mem (sB - sA) I"
      proof
        assume H: "d - enat a < enat (left I)"
        have "enat (sB - sA) \<le> d - enat a" by (rule box_diff_hi[OF t t'd])
        also note H
        finally have "sB - sA < left I" by simp
        thus ?thesis by simp
      next
        assume H: "right I < enat (box_lo b c)"
        have "box_lo b c \<le> sB - sA" by (rule box_diff_lo[OF t tb t'])
        hence "enat (box_lo b c) \<le> enat (sB - sA)" by simp
        with H have "right I < enat (sB - sA)" by (rule less_le_trans)
        thus ?thesis by (simp add: linorder_not_le)
      qed
    qed
  next
    assume R: "\<forall>sA sB. a \<le> sA \<longrightarrow> enat sA \<le> b \<longrightarrow> c \<le> sB \<longrightarrow> enat sB \<le> d
                 \<longrightarrow> \<not> mem (sB - sA) I"
    show "box_ok a b c d I"
    proof (rule ccontr)
      assume NC: "\<not> box_ok a b c d I"
      hence h1: "enat (left I) \<le> d - enat a" and h2: "enat (box_lo b c) \<le> right I"
        unfolding box_ok_def by auto
      define n where "n = max (left I) (box_lo b c)"
      have nleft: "left I \<le> n" and nlo: "box_lo b c \<le> n" unfolding n_def by auto
      have nright: "enat n \<le> right I"
        unfolding n_def using h2 left_right by (simp add: max_def)
      have lohi: "enat (box_lo b c) \<le> d - enat a"
      proof (cases b)
        case (enat bb)
        have abb: "a \<le> bb" using ab enat by simp
        show ?thesis
        proof (cases d)
          case (enat dd)
          have cdd: "c \<le> dd" using cd enat by simp
          have "c - bb \<le> dd - bb" using cdd by (rule diff_le_mono)
          also have "\<dots> \<le> dd - a" using abb by (rule diff_le_mono2)
          finally show ?thesis unfolding box_lo_def \<open>b = enat bb\<close> enat by simp
        next
          case infinity
          show ?thesis unfolding infinity by simp
        qed
      next
        case infinity
        show ?thesis unfolding box_lo_def infinity using zero_enat_def by auto
      qed
      have nhi: "enat n \<le> d - enat a" unfolding n_def using h1 lohi by (simp add: max_def)
      show False
      proof (cases "enat a \<le> d")
        case True
        define t' where "t' = max c (a + n)"
        define t where "t = t' - n"
        have an: "enat (a + n) \<le> d" using nhi True by (cases d) auto
        have tc: "c \<le> t'" unfolding t'_def by simp
        have td: "enat t' \<le> d" unfolding t'_def using an cd by (simp add: max_def)
        have ge: "a + n \<le> t'" unfolding t'_def by simp
        have ta: "a \<le> t" unfolding t_def using ge by simp
        have tb: "enat t \<le> b"
        proof (cases b)
          case (enat bb)
          have abb: "a \<le> bb" using ab enat by simp
          have "t = max (c - n) a" unfolding t_def t'_def by simp
          moreover have "c - n \<le> bb"
          proof -
            have "c - bb \<le> n" using nlo unfolding box_lo_def enat by simp
            thus ?thesis by simp
          qed
          ultimately show ?thesis unfolding enat using abb by simp
        next
          case infinity
          show ?thesis unfolding infinity by simp
        qed
        have diff: "t' - t = n" unfolding t_def using ge by simp
        have "\<not> mem (t' - t) I" using R ta tb tc td by blast
        thus False unfolding diff using nleft nright by simp
      next
        case False
        then obtain dd where dde: "d = enat dd" by (cases d) auto
        have dda: "dd < a" using False dde by simp
        have "d - enat a = 0" unfolding dde using dda by (simp add: zero_enat_def)
        hence n0: "n = 0" using nhi by (simp add: zero_enat_def)
        have cda: "c \<le> a" using cd dde dda by simp
        have "\<not> mem (c - a) I" using R ab cd by blast
        moreover have "c - a = n" unfolding n0 using cda by simp
        ultimately show False using nleft nright by simp
      qed
    qed
  qed
qed

lemma ofail_code [code]:
  "ofail I obs i j \<longleftrightarrow> (i = j \<and> \<not> mem 0 I) \<or>
     box_ok (fst (approximate_ts j obs)) (snd (approximate_ts j obs))
            (fst (approximate_ts i obs)) (snd (approximate_ts i obs)) I"
  unfolding ofail_def box_ok_correct by blast

lemma oufail_code [code]:
  "oufail I obs i j \<longleftrightarrow> (i = j \<and> \<not> mem 0 I) \<or>
     box_ok (fst (approximate_ts i obs)) (snd (approximate_ts i obs))
            (fst (approximate_ts j obs)) (snd (approximate_ts j obs)) I"
  unfolding oufail_def box_ok_correct by blast

subsection \<open>The unbounded future quantifiers\<close>

text \<open>The future-directed window predicates quantify over ALL later time-points.  Two facts make
  that finite.  An observation sequence selects its ranges by a @{const find}, and past the last
  literal and the last finite interval every time-point selects the SAME entry, so the timestamp
  box, and with it @{const oufail}, is stationary there.  And the body is decided beyond that
  point too, because @{const obs_known} fails and a kill witness is either already present or
  never appears.  So each quantifier splits into a bounded scan and one test at the bound.\<close>

definition obs_stat_bound :: "obs_seq \<Rightarrow> nat" where
  "obs_stat_bound obs = foldr (\<lambda>ob m. case ob of
       Literal a _ \<Rightarrow> max (Suc a) m
     | Interval a _ b _ \<Rightarrow> max (Suc b) m
     | InfInterval a _ \<Rightarrow> max a m) obs 0"

lemma obs_stat_bound_Nil [simp]: "obs_stat_bound [] = 0"
  by (simp add: obs_stat_bound_def)

lemma obs_stat_bound_Cons:
  "obs_stat_bound (ob # obs) = (case ob of
       Literal a _ \<Rightarrow> max (Suc a) (obs_stat_bound obs)
     | Interval a _ b _ \<Rightarrow> max (Suc b) (obs_stat_bound obs)
     | InfInterval a _ \<Rightarrow> max a (obs_stat_bound obs))"
  by (cases ob) (simp_all add: obs_stat_bound_def)

lemma approximate_ts_stationary:
  assumes "obs_stat_bound obs \<le> i" and "obs_stat_bound obs \<le> j"
  shows "approximate_ts i obs = approximate_ts j obs"
  using assms
proof (induct obs)
  case Nil
  show ?case by (simp add: approximate_ts_def)
next
  case (Cons ob obs)
  have le: "obs_stat_bound obs \<le> obs_stat_bound (ob # obs)"
    unfolding obs_stat_bound_Cons by (cases ob) auto
  show ?case
  proof (cases ob)
    case (Literal a x)
    have ni: "\<not> inside_tp i ob" and nj: "\<not> inside_tp j ob"
      using Cons.prems unfolding Literal obs_stat_bound_Cons by auto
    have "approximate_ts i obs = approximate_ts j obs"
      by (rule Cons.hyps) (use Cons.prems le in auto)
    thus ?thesis using ni nj unfolding approximate_ts_def by simp
  next
    case (Interval a x b y)
    have ni: "\<not> inside_tp i ob" and nj: "\<not> inside_tp j ob"
      using Cons.prems unfolding Interval obs_stat_bound_Cons by auto
    have "approximate_ts i obs = approximate_ts j obs"
      by (rule Cons.hyps) (use Cons.prems le in auto)
    thus ?thesis using ni nj unfolding approximate_ts_def by simp
  next
    case (InfInterval a x)
    have "inside_tp i ob" and "inside_tp j ob"
      using Cons.prems unfolding InfInterval obs_stat_bound_Cons by auto
    thus ?thesis unfolding approximate_ts_def by simp
  qed
qed

lemma oufail_stationary:
  assumes "obs_stat_bound obs \<le> j" and "obs_stat_bound obs \<le> j'"
      and "i \<noteq> j" and "i \<noteq> j'"
  shows "oufail I obs i j = oufail I obs i j'"
  unfolding oufail_code
  using approximate_ts_stationary[OF assms(1,2)] assms(3,4) by simp

definition until_scan_bound :: "obs_seq \<Rightarrow> nat \<Rightarrow> nat" where
  "until_scan_bound obs i = max (max (obs_lit_bound obs) (obs_stat_bound obs)) (Suc i)"

lemma region_until_o_code [code]:
  "region_until_o I obs Ra Rb = region_of_pred (obs_lit_bound obs)
     (\<lambda>i. obs_known obs i \<and>
        (let B = until_scan_bound obs i in
         (\<forall>j \<in> {i..<B}. \<not> oufail I obs i j \<longrightarrow>
             obs_known obs j \<and> region_mem Rb j \<and> (\<forall>k \<in> {i..<j}. region_mem Ra k))
         \<and> oufail I obs i B))"
proof -
  have key: "(\<forall>j. i \<le> j \<longrightarrow> \<not> oufail I obs i j \<longrightarrow>
                obs_known obs j \<and> j \<in> rdenot Rb \<and> (\<forall>k \<in> {i..<j}. k \<in> rdenot Ra))
           \<longleftrightarrow> (let B = until_scan_bound obs i in
                 (\<forall>j \<in> {i..<B}. \<not> oufail I obs i j \<longrightarrow>
                    obs_known obs j \<and> region_mem Rb j \<and> (\<forall>k \<in> {i..<j}. region_mem Ra k))
                 \<and> oufail I obs i B)" for i
  proof -
    define B where "B = until_scan_bound obs i"
    have Bi: "Suc i \<le> B" and Blit: "obs_lit_bound obs \<le> B"
      and Bstat: "obs_stat_bound obs \<le> B"
      unfolding B_def until_scan_bound_def by auto
    show ?thesis
    proof
      assume L: "\<forall>j. i \<le> j \<longrightarrow> \<not> oufail I obs i j \<longrightarrow>
                   obs_known obs j \<and> j \<in> rdenot Rb \<and> (\<forall>k \<in> {i..<j}. k \<in> rdenot Ra)"
      have bnd: "\<forall>j \<in> {i..<B}. \<not> oufail I obs i j \<longrightarrow>
                   obs_known obs j \<and> region_mem Rb j \<and> (\<forall>k \<in> {i..<j}. region_mem Ra k)"
      proof (intro ballI impI)
        fix j assume jm: "j \<in> {i..<B}" and nf: "\<not> oufail I obs i j"
        have ij: "i \<le> j" using jm by simp
        have H: "obs_known obs j \<and> j \<in> rdenot Rb \<and> (\<forall>k \<in> {i..<j}. k \<in> rdenot Ra)"
          using L ij nf by blast
        thus "obs_known obs j \<and> region_mem Rb j \<and> (\<forall>k \<in> {i..<j}. region_mem Ra k)"
          by (simp add: region_mem_correct)
      qed
      have top: "oufail I obs i B"
      proof (rule ccontr)
        assume nf: "\<not> oufail I obs i B"
        have "i \<le> B" using Bi by simp
        hence "obs_known obs B" using L nf by blast
        hence "B < obs_lit_bound obs" by (rule obs_known_lt_bound)
        thus False using Blit by simp
      qed
      show "let B = until_scan_bound obs i in
              (\<forall>j \<in> {i..<B}. \<not> oufail I obs i j \<longrightarrow>
                 obs_known obs j \<and> region_mem Rb j \<and> (\<forall>k \<in> {i..<j}. region_mem Ra k))
              \<and> oufail I obs i B"
        using bnd top unfolding B_def[symmetric] by (simp add: Let_def)
    next
      assume "let B = until_scan_bound obs i in
                (\<forall>j \<in> {i..<B}. \<not> oufail I obs i j \<longrightarrow>
                   obs_known obs j \<and> region_mem Rb j \<and> (\<forall>k \<in> {i..<j}. region_mem Ra k))
                \<and> oufail I obs i B"
      hence bnd: "\<forall>j \<in> {i..<B}. \<not> oufail I obs i j \<longrightarrow>
                    obs_known obs j \<and> region_mem Rb j \<and> (\<forall>k \<in> {i..<j}. region_mem Ra k)"
        and top: "oufail I obs i B"
        unfolding B_def[symmetric] by (simp_all add: Let_def)
      show "\<forall>j. i \<le> j \<longrightarrow> \<not> oufail I obs i j \<longrightarrow>
              obs_known obs j \<and> j \<in> rdenot Rb \<and> (\<forall>k \<in> {i..<j}. k \<in> rdenot Ra)"
      proof (intro allI impI)
        fix j assume ij: "i \<le> j" and nf: "\<not> oufail I obs i j"
        show "obs_known obs j \<and> j \<in> rdenot Rb \<and> (\<forall>k \<in> {i..<j}. k \<in> rdenot Ra)"
        proof (cases "j < B")
          case True
          have jm: "j \<in> {i..<B}" using ij True by simp
          have "obs_known obs j \<and> region_mem Rb j \<and> (\<forall>k \<in> {i..<j}. region_mem Ra k)"
            using bnd jm nf by blast
          thus ?thesis by (simp add: region_mem_correct)
        next
          case False
          have "oufail I obs i j = oufail I obs i B"
            by (rule oufail_stationary) (use False Bstat Bi in auto)
          thus ?thesis using nf top by simp
        qed
      qed
    qed
  qed
  show ?thesis unfolding region_until_o_def using key by simp
qed

lemma foldr_max_ge: "k \<in> set K \<Longrightarrow> k \<le> foldr max K (0::nat)"
  by (induct K) auto

definition kill_scan_bound :: "obs_seq \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat" where
  "kill_scan_bound obs K i =
     max (max (obs_stat_bound obs) (Suc (foldr max K 0))) (Suc i)"

lemma nkill_pred_Past_code [code]:
  "nkill_pred Temporal.Past I obs K i =
     (\<forall>j \<le> i. \<not> ofail I obs i j \<longrightarrow> (\<exists>k \<in> set K. j < k \<and> k \<le> i))"
proof -
  have "(\<exists>k \<in> {j<..i}. k \<in> set K) \<longleftrightarrow> (\<exists>k \<in> set K. j < k \<and> k \<le> i)" for j
    by auto
  thus ?thesis by simp
qed

lemma nkill_pred_Future_code [code]:
  "nkill_pred Temporal.Future I obs K i =
     (let B = kill_scan_bound obs K i in
      (\<forall>j \<in> {i..<B}. \<not> oufail I obs i j \<longrightarrow> (\<exists>k \<in> set K. i \<le> k \<and> k < j))
      \<and> (\<not> oufail I obs i B \<longrightarrow> (\<exists>k \<in> set K. i \<le> k)))"
proof -
  define B where "B = kill_scan_bound obs K i"
  have Bi: "Suc i \<le> B" and Bstat: "obs_stat_bound obs \<le> B"
    and BK: "Suc (foldr max K 0) \<le> B"
    unfolding B_def kill_scan_bound_def by auto
  have far: "(\<exists>k \<in> {i..<j}. k \<in> set K) \<longleftrightarrow> (\<exists>k \<in> set K. i \<le> k)" if "B \<le> j" for j
  proof
    assume "\<exists>k \<in> {i..<j}. k \<in> set K"
    thus "\<exists>k \<in> set K. i \<le> k" by auto
  next
    assume "\<exists>k \<in> set K. i \<le> k"
    then obtain k where k: "k \<in> set K" and ik: "i \<le> k" by blast
    have "k < B" using foldr_max_ge[OF k] BK by simp
    hence "k < j" using that by simp
    thus "\<exists>k \<in> {i..<j}. k \<in> set K" using k ik by auto
  qed
  show ?thesis
  proof
    assume L: "nkill_pred Temporal.Future I obs K i"
    hence L': "\<forall>j. i \<le> j \<longrightarrow> \<not> oufail I obs i j \<longrightarrow> (\<exists>k \<in> {i..<j}. k \<in> set K)" by simp
    have bnd: "\<forall>j \<in> {i..<B}. \<not> oufail I obs i j \<longrightarrow> (\<exists>k \<in> set K. i \<le> k \<and> k < j)"
    proof (intro ballI impI)
      fix j assume jm: "j \<in> {i..<B}" and nf: "\<not> oufail I obs i j"
      have "\<exists>k \<in> {i..<j}. k \<in> set K" using L' jm nf by auto
      thus "\<exists>k \<in> set K. i \<le> k \<and> k < j" by auto
    qed
    have top: "\<not> oufail I obs i B \<longrightarrow> (\<exists>k \<in> set K. i \<le> k)"
      using L' Bi far[of B] by auto
    show "let B = kill_scan_bound obs K i in
            (\<forall>j \<in> {i..<B}. \<not> oufail I obs i j \<longrightarrow> (\<exists>k \<in> set K. i \<le> k \<and> k < j))
            \<and> (\<not> oufail I obs i B \<longrightarrow> (\<exists>k \<in> set K. i \<le> k))"
      using bnd top unfolding B_def[symmetric] by (simp add: Let_def)
  next
    assume "let B = kill_scan_bound obs K i in
              (\<forall>j \<in> {i..<B}. \<not> oufail I obs i j \<longrightarrow> (\<exists>k \<in> set K. i \<le> k \<and> k < j))
              \<and> (\<not> oufail I obs i B \<longrightarrow> (\<exists>k \<in> set K. i \<le> k))"
    hence bnd: "\<forall>j \<in> {i..<B}. \<not> oufail I obs i j \<longrightarrow> (\<exists>k \<in> set K. i \<le> k \<and> k < j)"
      and top: "\<not> oufail I obs i B \<longrightarrow> (\<exists>k \<in> set K. i \<le> k)"
      unfolding B_def[symmetric] by (simp_all add: Let_def)
    have "\<forall>j. i \<le> j \<longrightarrow> \<not> oufail I obs i j \<longrightarrow> (\<exists>k \<in> {i..<j}. k \<in> set K)"
    proof (intro allI impI)
      fix j assume ij: "i \<le> j" and nf: "\<not> oufail I obs i j"
      show "\<exists>k \<in> {i..<j}. k \<in> set K"
      proof (cases "j < B")
        case True
        have jm: "j \<in> {i..<B}" using ij True by simp
        have "\<exists>k \<in> set K. i \<le> k \<and> k < j" using bnd jm nf by blast
        thus ?thesis by auto
      next
        case False
        have "oufail I obs i j = oufail I obs i B"
          by (rule oufail_stationary) (use False Bstat Bi in auto)
        hence "\<not> oufail I obs i B" using nf by simp
        thus ?thesis using top far[of j] False by auto
      qed
    qed
    thus "nkill_pred Temporal.Future I obs K i" by simp
  qed
qed

subsection \<open>The selector algebra's operations\<close>

text \<open>The claim operations are @{command definition}s inside the @{locale selector} locale,
  which carries assumptions, so the equations exported under the RAW constant name are guarded by
  the locale predicate and are no code equations.  The INTERPRETATION discharges that predicate,
  so the same equations under the @{text A} prefix are unconditional.  Naming the tuple
  instance's operations gives them code equations, and one @{attribute code_unfold} bridge per
  operation rewrites the locale constant away during code preprocessing.\<close>

definition A_claim_union where "A_claim_union = A.claim_union"
definition A_claim_inter where "A_claim_inter = A.claim_inter"
definition A_stripe_minus where "A_stripe_minus = A.stripe_minus"
definition A_cstripe_minus where "A_cstripe_minus = A.cstripe_minus"
definition A_claim_minus where "A_claim_minus = A.claim_minus"

lemma A_claim_union_code [code]: "A_claim_union c d = c @ d"
  unfolding A_claim_union_def by (rule A.claim_union_def)

lemma A_claim_inter_code [code]:
  "A_claim_inter c d =
     concat (map (\<lambda>p. concat (map (\<lambda>q.
        map (\<lambda>t. (t, region_inter (snd p) (snd q))) (asel_inter (fst p) (fst q))) d)) c)"
  unfolding A_claim_inter_def by (rule A.claim_inter_def)

lemma A_stripe_minus_code [code]:
  "A_stripe_minus N p q =
     map (\<lambda>u. (u, snd p)) (concat (map (asel_inter (fst p)) (asel_compl (fst q))))
   @ map (\<lambda>u. (u, region_inter (snd p) (region_compl_upto N (snd q))))
         (asel_inter (fst p) (fst q))"
  unfolding A_stripe_minus_def by (rule A.stripe_minus_def)

lemma A_cstripe_minus_code [code]:
  "A_cstripe_minus N c q = concat (map (\<lambda>p. A_stripe_minus N p q) c)"
  unfolding A_cstripe_minus_def A_stripe_minus_def by (rule A.cstripe_minus_def)

lemma A_claim_minus_Nil_code [code]: "A_claim_minus N c [] = c"
  unfolding A_claim_minus_def by (rule A.claim_minus.simps(1))

lemma A_claim_minus_Cons_code [code]:
  "A_claim_minus N c (q # d) = A_claim_minus N (A_cstripe_minus N c q) d"
  unfolding A_claim_minus_def A_cstripe_minus_def by (rule A.claim_minus.simps(2))

lemma A_ops_unfold [code_unfold]:
  "A.claim_union = A_claim_union"
  "A.claim_inter = A_claim_inter"
  "A.stripe_minus = A_stripe_minus"
  "A.cstripe_minus = A_cstripe_minus"
  "A.claim_minus = A_claim_minus"
  by (simp_all add: A_claim_union_def A_claim_inter_def A_stripe_minus_def
        A_cstripe_minus_def A_claim_minus_def)

end
