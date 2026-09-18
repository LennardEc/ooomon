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

lemma claimd_stripe: "claimd [(s, R)] = sdenot s \<times> rdenot R"
  by (auto simp: claimd_def)

lemma claimd_single: "claimd [p] = sdenot (fst p) \<times> rdenot (snd p)"
  by (auto simp: claimd_def)

lemma claimd_mono: "set c \<subseteq> set d \<Longrightarrow> claimd c \<subseteq> claimd d"
  by (auto simp: claimd_def)

text \<open>The complement of one stripe, as a claim: everything outside the selector over the whole
  region, together with the selector itself outside the region.  This is what the delta discipline
  needs, and it is available at every instantiation because the selector algebra is closed.\<close>

lemma claimd_stripe_compl:
  "claimd (map (\<lambda>t. (t, R)) (scompl s)) = (- sdenot s) \<times> rdenot R"
  by (auto simp: claimd_def scompl_correct)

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

lemma since_pred_finite:
  "since_pred \<pi> I Ra Rb i \<longleftrightarrow>
     r\<tau> \<pi> i \<noteq> None \<and>
     (\<forall>j \<le> i. j \<in> nreach_past \<pi> I i \<longrightarrow> r\<tau> \<pi> j \<noteq> None \<and> j \<in> rdenot Rb \<and>
        (\<forall>k \<in> {j <.. i}. k \<in> rdenot Ra))"
  unfolding since_pred_def nreach_past_def by auto

subsubsection \<open>The future direction, where the reach set is cofinal\<close>

text \<open>Beyond @{const rlength} every time-point carries the SAME box: the upper bound is
  @{term \<infinity>} by @{thm [source] rupper_beyond}, and the lower bound is constant because every dated
  time-point lies below @{const rlength} by @{thm [source] r\<tau>_rlength}.  So the future test has one
  truth value across the whole tail, and the infinite quantifier collapses to a single check.\<close>

lemma rlower_beyond_eq:
  assumes jl: "rlength \<pi> \<le> j" and jl': "rlength \<pi> \<le> j'"
  shows "rlower \<pi> j = rlower \<pi> j'"
proof -
  have "Option.these (r\<tau> \<pi> ` {x. x \<le> j}) = Option.these (r\<tau> \<pi> ` {x. x \<le> j'})"
  proof (intro set_eqI iffI)
    fix u assume "u \<in> Option.these (r\<tau> \<pi> ` {x. x \<le> j})"
    then obtain k where kt: "r\<tau> \<pi> k = Some u" by (auto simp: Option.these_def)
    have "k < rlength \<pi>" using kt by (simp add: r\<tau>_rlength)
    hence "k \<le> j'" using jl' by simp
    thus "u \<in> Option.these (r\<tau> \<pi> ` {x. x \<le> j'})" using kt by (force simp: Option.these_def)
  next
    fix u assume "u \<in> Option.these (r\<tau> \<pi> ` {x. x \<le> j'})"
    then obtain k where kt: "r\<tau> \<pi> k = Some u" by (auto simp: Option.these_def)
    have "k < rlength \<pi>" using kt by (simp add: r\<tau>_rlength)
    hence "k \<le> j" using jl by simp
    thus "u \<in> Option.these (r\<tau> \<pi> ` {x. x \<le> j})" using kt by (force simp: Option.these_def)
  qed
  thus ?thesis unfolding rlower_def by simp
qed

lemma ufail_beyond_eq:
  assumes jl: "rlength \<pi> \<le> j" and jl': "rlength \<pi> \<le> j'"
      and ij: "i < j" and ij': "i < j'"
  shows "ufail \<pi> i j I = ufail \<pi> i j' I"
  using rlower_beyond_eq[OF jl jl'] rupper_beyond[OF jl] rupper_beyond[OF jl'] ij ij'
  unfolding ufail_def by simp

definition tailpt :: "(Formula.name \<times> event_data list) rtrace \<Rightarrow> nat \<Rightarrow> nat" where
  "tailpt \<pi> i = Suc (max i (rlength \<pi>))"

lemma tailpt_gt: "i < tailpt \<pi> i"
  by (simp add: tailpt_def)

lemma tailpt_beyond: "rlength \<pi> \<le> tailpt \<pi> i"
  by (simp add: tailpt_def)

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

theorem until_pred_finite:
  "until_pred \<pi> I Ra Rb i \<longleftrightarrow>
     r\<tau> \<pi> i \<noteq> None \<and> tailpt \<pi> i \<notin> nreach \<pi> I i \<and>
     (\<forall>j < rlength \<pi>. j \<in> nreach \<pi> I i \<longrightarrow>
        r\<tau> \<pi> j \<noteq> None \<and> j \<in> rdenot Rb \<and> (\<forall>k \<in> {i ..< j}. k \<in> rdenot Ra))"
proof (intro iffI conjI)
  assume u: "until_pred \<pi> I Ra Rb i"
  from u show di: "r\<tau> \<pi> i \<noteq> None" unfolding until_pred_def by simp
  show "tailpt \<pi> i \<notin> nreach \<pi> I i"
  proof
    assume t: "tailpt \<pi> i \<in> nreach \<pi> I i"
    hence "r\<tau> \<pi> (tailpt \<pi> i) \<noteq> None" using u unfolding until_pred_def by blast
    hence "tailpt \<pi> i < rlength \<pi>" by (rule r\<tau>_rlength)
    thus False using tailpt_beyond[where \<pi> = \<pi> and i = i] by simp
  qed
  show "\<forall>j < rlength \<pi>. j \<in> nreach \<pi> I i \<longrightarrow>
          r\<tau> \<pi> j \<noteq> None \<and> j \<in> rdenot Rb \<and> (\<forall>k \<in> {i ..< j}. k \<in> rdenot Ra)"
    using u unfolding until_pred_def by blast
next
  assume r: "r\<tau> \<pi> i \<noteq> None \<and> tailpt \<pi> i \<notin> nreach \<pi> I i \<and>
     (\<forall>j < rlength \<pi>. j \<in> nreach \<pi> I i \<longrightarrow>
        r\<tau> \<pi> j \<noteq> None \<and> j \<in> rdenot Rb \<and> (\<forall>k \<in> {i ..< j}. k \<in> rdenot Ra))"
  hence di: "r\<tau> \<pi> i \<noteq> None" and nt: "tailpt \<pi> i \<notin> nreach \<pi> I i"
    and fin: "\<And>j. j < rlength \<pi> \<Longrightarrow> j \<in> nreach \<pi> I i \<Longrightarrow>
        r\<tau> \<pi> j \<noteq> None \<and> j \<in> rdenot Rb \<and> (\<forall>k \<in> {i ..< j}. k \<in> rdenot Ra)" by blast+
  have "r\<tau> \<pi> j \<noteq> None \<and> j \<in> rdenot Rb \<and> (\<forall>k \<in> {i ..< j}. k \<in> rdenot Ra)"
    if jn: "j \<in> nreach \<pi> I i" for j
  proof (cases "j < rlength \<pi>")
    case True thus ?thesis using fin[OF True jn] by simp
  next
    case False
    hence jl: "rlength \<pi> \<le> j" by simp
    have ij: "i \<le> j" using jn unfolding nreach_def by simp
    have "i \<noteq> j" using di jl r\<tau>_rlength by fastforce
    hence ijs: "i < j" using ij by simp
    have "\<not> ufail \<pi> i j I" using jn unfolding nreach_def by simp
    hence "\<not> ufail \<pi> i (tailpt \<pi> i) I"
      using ufail_beyond_eq[OF jl tailpt_beyond ijs tailpt_gt] by simp
    hence "tailpt \<pi> i \<in> nreach \<pi> I i"
      unfolding nreach_def using tailpt_gt[where \<pi> = \<pi> and i = i] by simp
    thus ?thesis using nt by simp
  qed
  thus "until_pred \<pi> I Ra Rb i" unfolding until_pred_def using di by blast
qed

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

theorem acyl_exact_correct:
  assumes bnd: "\<forall>p \<in> set c. rdenot (snd p) \<subseteq> {0 ..< N}"
  shows "nclaim_slice (fv_tra (Exists \<alpha>)) (acyl_exact N (fv_tra \<alpha>) c)
           = {(v, i). \<forall>z. (case_nat (Some z) v, i) \<in> nclaim_slice (fv_tra \<alpha>) c}"
proof -
  let ?xs = "fv_tra \<alpha>"
  let ?m = "length ?xs"
  define ps where ps_def: "ps = concat (map (\<lambda>p. map (\<lambda>g. (g, snd p)) (anorm ?m (fst p))) c)"
  have psL: "length g = ?m" if "(g, R) \<in> set ps" for g R
    using that unfolding ps_def by (auto dest: anorm_length)
  have main: "(v, i) \<in> nclaim_slice (fv_tra (Exists \<alpha>)) (acyl_exact N ?xs c)
                \<longleftrightarrow> (\<forall>z. (case_nat (Some z) v, i) \<in> nclaim_slice ?xs c)" for v i
  proof -
    let ?pt = "map (the \<circ> v) (fv_tra (Exists \<alpha>))"
    have LHSd: "(v, i) \<in> nclaim_slice (fv_tra (Exists \<alpha>)) (acyl_exact N ?xs c)
                  \<longleftrightarrow> (\<exists>(ss, cl) \<in> set (ecyl_branches N ?xs ps).
                        csels_cover ss \<and> (?pt, i) \<in> A.claimd cl)"
      unfolding nclaim_slice_def acyl_exact_def A.claimd_concat ps_def[symmetric] by auto
    show ?thesis
    proof (cases "i < N")
      case False
      have L: "\<not> (v, i) \<in> nclaim_slice (fv_tra (Exists \<alpha>)) (acyl_exact N ?xs c)"
        using LHSd ecyl_branches_bounded False by auto
      have R: "\<not> (\<forall>z. (case_nat (Some z) v, i) \<in> nclaim_slice ?xs c)"
      proof
        assume "\<forall>z. (case_nat (Some z) v, i) \<in> nclaim_slice ?xs c"
        hence "(case_nat (Some undefined) v, i) \<in> nclaim_slice ?xs c" by blast
        then obtain p where p: "p \<in> set c" and ip: "i \<in> rdenot (snd p)"
          unfolding nclaim_slice_def A.claimd_def by auto
        have "rdenot (snd p) \<subseteq> {0 ..< N}" using bnd p by blast
        thus False using ip False by auto
      qed
      show ?thesis using L R by blast
    next
      case True
      have bridge: "cyl_proj ?xs (map (the \<circ> case_nat (Some z) v) ?xs) = ?pt" for z
        unfolding cyl_proj_def nz_cols_def
        using exists_tuple[of \<alpha> "case_nat (Some z) v"] by simp
      have step: "(case_nat (Some z) v, i) \<in> nclaim_slice ?xs c
                    \<longleftrightarrow> (\<exists>(g, R) \<in> set ps.
                          (cell_match (cyl_proj ?xs g) ?pt \<and> i \<in> rdenot R)
                          \<and> z \<in> cdenot (zsel ?xs g))" for z
      proof -
        let ?ct = "map (the \<circ> case_nat (Some z) v) ?xs"
        have lct: "length ?ct = ?m" by simp
        have "(case_nat (Some z) v, i) \<in> nclaim_slice ?xs c
                \<longleftrightarrow> (\<exists>p \<in> set c. ?ct \<in> adenot (fst p) \<and> i \<in> rdenot (snd p))"
          unfolding nclaim_slice_def A.claimd_def by auto
        also have "... \<longleftrightarrow> (\<exists>(g, R) \<in> set ps. cell_match g ?ct \<and> i \<in> rdenot R)"
        proof
          assume "\<exists>p \<in> set c. ?ct \<in> adenot (fst p) \<and> i \<in> rdenot (snd p)"
          then obtain p where p: "p \<in> set c" "?ct \<in> adenot (fst p)" "i \<in> rdenot (snd p)"
            by blast
          obtain g where "g \<in> set (anorm ?m (fst p))" "cell_match g ?ct"
            using anorm_correct[of ?m "fst p" ?ct] p(2) lct by auto
          thus "\<exists>(g, R) \<in> set ps. cell_match g ?ct \<and> i \<in> rdenot R"
            using p unfolding ps_def by force
        next
          assume "\<exists>(g, R) \<in> set ps. cell_match g ?ct \<and> i \<in> rdenot R"
          then obtain g R where gR: "(g, R) \<in> set ps" "cell_match g ?ct" "i \<in> rdenot R"
            by force
          from gR(1)[unfolded ps_def] obtain p
            where p: "p \<in> set c" "g \<in> set (anorm ?m (fst p))" "R = snd p"
            by auto
          have "?ct \<in> adenot (fst p)"
            using anorm_correct[of ?m "fst p" ?ct] p(2) gR(2) by auto
          thus "\<exists>p \<in> set c. ?ct \<in> adenot (fst p) \<and> i \<in> rdenot (snd p)"
            using p gR(3) by auto
        qed
        also have "... \<longleftrightarrow> (\<exists>(g, R) \<in> set ps.
                          (cell_match (cyl_proj ?xs g) ?pt \<and> i \<in> rdenot R)
                          \<and> z \<in> cdenot (zsel ?xs g))"
        proof -
          have per: "cell_match g ?ct
                       \<longleftrightarrow> cell_match (cyl_proj ?xs g) ?pt \<and> z \<in> cdenot (zsel ?xs g)"
            if gR: "(g, R) \<in> set ps" for g R
          proof -
            have lg: "length ?xs = length g" using psL[OF gR] by simp
            have zv: "\<And>q. q < length ?xs \<Longrightarrow> ?xs ! q = 0 \<Longrightarrow> ?ct ! q = z" by simp
            have "cell_match g ?ct \<longleftrightarrow>
                    cell_match (cyl_proj ?xs g) (cyl_proj ?xs ?ct)
                    \<and> (\<forall>q < length ?xs. ?xs ! q = 0 \<longrightarrow> ?ct ! q \<in> cdenot (g ! q))"
              by (rule cell_match_split[OF lg _ distinct_fv_tra]) simp
            also have "... \<longleftrightarrow> cell_match (cyl_proj ?xs g) ?pt \<and> z \<in> cdenot (zsel ?xs g)"
              using bridge zsel_correct[OF distinct_fv_tra zv] by simp
            finally show ?thesis .
          qed
          show ?thesis
          proof
            assume "\<exists>(g, R) \<in> set ps. cell_match g ?ct \<and> i \<in> rdenot R"
            then obtain g R where gR: "(g, R) \<in> set ps"
              and mg: "cell_match g ?ct" and iR: "i \<in> rdenot R" by auto
            have "cell_match (cyl_proj ?xs g) ?pt \<and> z \<in> cdenot (zsel ?xs g)"
              using per[OF gR] mg by simp
            thus "\<exists>(g, R) \<in> set ps. (cell_match (cyl_proj ?xs g) ?pt \<and> i \<in> rdenot R)
                    \<and> z \<in> cdenot (zsel ?xs g)"
              using gR iR by auto
          next
            assume "\<exists>(g, R) \<in> set ps. (cell_match (cyl_proj ?xs g) ?pt \<and> i \<in> rdenot R)
                      \<and> z \<in> cdenot (zsel ?xs g)"
            then obtain g R where gR: "(g, R) \<in> set ps"
              and mp: "cell_match (cyl_proj ?xs g) ?pt" and iR: "i \<in> rdenot R"
              and zz: "z \<in> cdenot (zsel ?xs g)" by auto
            have "cell_match g ?ct" using per[OF gR] mp zz by simp
            thus "\<exists>(g, R) \<in> set ps. cell_match g ?ct \<and> i \<in> rdenot R"
              using gR iR by auto
          qed
        qed
        finally show ?thesis .
      qed
      have cover: "(\<forall>z. \<exists>(g, R) \<in> set ps.
                       (cell_match (cyl_proj ?xs g) ?pt \<and> i \<in> rdenot R)
                       \<and> z \<in> cdenot (zsel ?xs g))
                     \<longleftrightarrow> csels_cover (map (\<lambda>p. zsel ?xs (fst p))
                          (filter (\<lambda>p. cell_match (cyl_proj ?xs (fst p)) ?pt
                                       \<and> i \<in> rdenot (snd p)) ps))"
      proof -
        have E: "(\<exists>(g, R) \<in> set ps. (cell_match (cyl_proj ?xs g) ?pt \<and> i \<in> rdenot R)
                    \<and> z \<in> cdenot (zsel ?xs g))
                   \<longleftrightarrow> (\<exists>s \<in> set (map (\<lambda>p. zsel ?xs (fst p))
                          (filter (\<lambda>p. cell_match (cyl_proj ?xs (fst p)) ?pt
                                       \<and> i \<in> rdenot (snd p)) ps)). z \<in> cdenot s)" for z
        proof
          assume "\<exists>(g, R) \<in> set ps. (cell_match (cyl_proj ?xs g) ?pt \<and> i \<in> rdenot R)
                    \<and> z \<in> cdenot (zsel ?xs g)"
          then obtain g R where gR: "(g, R) \<in> set ps"
            and c1: "cell_match (cyl_proj ?xs g) ?pt" and c2: "i \<in> rdenot R"
            and c3: "z \<in> cdenot (zsel ?xs g)" by auto
          have "(g, R) \<in> set (filter (\<lambda>p. cell_match (cyl_proj ?xs (fst p)) ?pt
                                          \<and> i \<in> rdenot (snd p)) ps)"
            using gR c1 c2 by simp
          hence "zsel ?xs g \<in> set (map (\<lambda>p. zsel ?xs (fst p))
                   (filter (\<lambda>p. cell_match (cyl_proj ?xs (fst p)) ?pt
                                \<and> i \<in> rdenot (snd p)) ps))"
            by force
          thus "\<exists>s \<in> set (map (\<lambda>p. zsel ?xs (fst p))
                  (filter (\<lambda>p. cell_match (cyl_proj ?xs (fst p)) ?pt
                               \<and> i \<in> rdenot (snd p)) ps)). z \<in> cdenot s"
            using c3 by blast
        next
          assume "\<exists>s \<in> set (map (\<lambda>p. zsel ?xs (fst p))
                    (filter (\<lambda>p. cell_match (cyl_proj ?xs (fst p)) ?pt
                                 \<and> i \<in> rdenot (snd p)) ps)). z \<in> cdenot s"
          then obtain p where pf: "p \<in> set ps"
            and pc1: "cell_match (cyl_proj ?xs (fst p)) ?pt" and pc2: "i \<in> rdenot (snd p)"
            and zs: "z \<in> cdenot (zsel ?xs (fst p))" by auto
          thus "\<exists>(g, R) \<in> set ps. (cell_match (cyl_proj ?xs g) ?pt \<and> i \<in> rdenot R)
                  \<and> z \<in> cdenot (zsel ?xs g)"
            by (cases p) auto
        qed
        show ?thesis
        proof (rule iffI)
          assume A: "\<forall>z. \<exists>(g, R) \<in> set ps.
                       (cell_match (cyl_proj ?xs g) ?pt \<and> i \<in> rdenot R)
                       \<and> z \<in> cdenot (zsel ?xs g)"
          have "(\<Union>s \<in> set (map (\<lambda>p. zsel ?xs (fst p))
                   (filter (\<lambda>p. cell_match (cyl_proj ?xs (fst p)) ?pt
                                \<and> i \<in> rdenot (snd p)) ps)). cdenot s) = UNIV"
          proof (rule set_eqI)
            fix z show "z \<in> (\<Union>s \<in> set (map (\<lambda>p. zsel ?xs (fst p))
                     (filter (\<lambda>p. cell_match (cyl_proj ?xs (fst p)) ?pt
                                  \<and> i \<in> rdenot (snd p)) ps)). cdenot s) \<longleftrightarrow> z \<in> UNIV"
              using A[rule_format, of z] E[of z] by auto
          qed
          thus "csels_cover (map (\<lambda>p. zsel ?xs (fst p))
                  (filter (\<lambda>p. cell_match (cyl_proj ?xs (fst p)) ?pt
                               \<and> i \<in> rdenot (snd p)) ps))"
            unfolding csels_cover_correct .
        next
          assume A: "csels_cover (map (\<lambda>p. zsel ?xs (fst p))
                       (filter (\<lambda>p. cell_match (cyl_proj ?xs (fst p)) ?pt
                                    \<and> i \<in> rdenot (snd p)) ps))"
          show "\<forall>z. \<exists>(g, R) \<in> set ps.
                  (cell_match (cyl_proj ?xs g) ?pt \<and> i \<in> rdenot R)
                  \<and> z \<in> cdenot (zsel ?xs g)"
          proof (rule allI)
            fix z
            have "z \<in> (\<Union>s \<in> set (map (\<lambda>p. zsel ?xs (fst p))
                     (filter (\<lambda>p. cell_match (cyl_proj ?xs (fst p)) ?pt
                                  \<and> i \<in> rdenot (snd p)) ps)). cdenot s)"
              using A unfolding csels_cover_correct by simp
            thus "\<exists>(g, R) \<in> set ps. (cell_match (cyl_proj ?xs g) ?pt \<and> i \<in> rdenot R)
                    \<and> z \<in> cdenot (zsel ?xs g)"
              using E[of z] by auto
          qed
        qed
      qed
      have branch: "(\<exists>(ss, cl) \<in> set (ecyl_branches N ?xs ps).
                       csels_cover ss \<and> (?pt, i) \<in> A.claimd cl)
                      \<longleftrightarrow> csels_cover (map (\<lambda>p. zsel ?xs (fst p))
                           (filter (\<lambda>p. cell_match (cyl_proj ?xs (fst p)) ?pt
                                        \<and> i \<in> rdenot (snd p)) ps))"
        by (rule ecyl_branches_split[OF True])
      have X: "(\<exists>(ss, cl) \<in> set (ecyl_branches N ?xs ps).
               csels_cover ss \<and> (?pt, i) \<in> A.claimd cl)
              \<longleftrightarrow> (\<forall>z. \<exists>(g, R) \<in> set ps.
                    (cell_match (cyl_proj ?xs g) ?pt \<and> i \<in> rdenot R)
                    \<and> z \<in> cdenot (zsel ?xs g))"
        using branch cover by simp
      have Y: "(\<forall>z. \<exists>(g, R) \<in> set ps.
                    (cell_match (cyl_proj ?xs g) ?pt \<and> i \<in> rdenot R)
                    \<and> z \<in> cdenot (zsel ?xs g))
              \<longleftrightarrow> (\<forall>z. (case_nat (Some z) v, i) \<in> nclaim_slice ?xs c)"
        by (simp add: step)
      show ?thesis unfolding LHSd X Y ..
    qed
  qed
  show ?thesis
  proof (rule set_eqI)
    fix x show "x \<in> nclaim_slice (fv_tra (Exists \<alpha>)) (acyl_exact N ?xs c)
                  \<longleftrightarrow> x \<in> {(v, i). \<forall>z. (case_nat (Some z) v, i) \<in> nclaim_slice ?xs c}"
      by (cases x) (simp add: main)
  qed
qed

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

lemma aden_compl: "aden (asel_compl a) = - adenot a"
  by (simp add: aden_def asel_compl_correct[symmetric])

definition asels_inter :: "asel list \<Rightarrow> asel list \<Rightarrow> asel list" where
  "asels_inter as bs = concat (map (\<lambda>a. concat (map (asel_inter a) bs)) as)"

lemma asels_inter_correct: "aden (asels_inter as bs) = aden as \<inter> aden bs"
proof (intro set_eqI iffI)
  fix x assume "x \<in> aden (asels_inter as bs)"
  then obtain a b u where a: "a \<in> set as" and b: "b \<in> set bs"
    and u: "u \<in> set (asel_inter a b)" and xu: "x \<in> adenot u"
    unfolding aden_def asels_inter_def by auto
  have "x \<in> adenot a \<inter> adenot b" using u xu asel_inter_correct by blast
  thus "x \<in> aden as \<inter> aden bs" using a b unfolding aden_def by auto
next
  fix x assume "x \<in> aden as \<inter> aden bs"
  then obtain a b where a: "a \<in> set as" "x \<in> adenot a" and b: "b \<in> set bs" "x \<in> adenot b"
    unfolding aden_def by auto
  have "x \<in> adenot a \<inter> adenot b" using a b by simp
  then obtain u where "u \<in> set (asel_inter a b)" and "x \<in> adenot u"
    using asel_inter_correct by blast
  thus "x \<in> aden (asels_inter as bs)" using a b unfolding aden_def asels_inter_def by force
qed

text \<open>The region a claim assigns to one tuple, as a SYNTACTIC fold, so that the partition lemma
  can speak about it under an arbitrary predicate.\<close>

definition tregion :: "event_data list \<Rightarrow> (asel \<times> region) list \<Rightarrow> region" where
  "tregion t ps = foldr (\<lambda>p R. region_union (snd p) R)
                    (filter (\<lambda>p. t \<in> adenot (fst p)) ps) (Region 0 [])"

lemma tregion_Nil [simp]: "tregion t [] = Region 0 []"
  by (simp add: tregion_def)

lemma tregion_Cons_in:
  "t \<in> adenot (fst p) \<Longrightarrow> tregion t (p # ps) = region_union (snd p) (tregion t ps)"
  by (simp add: tregion_def)

lemma tregion_Cons_out:
  "t \<notin> adenot (fst p) \<Longrightarrow> tregion t (p # ps) = tregion t ps"
  by (simp add: tregion_def)

lemma tregion_denot: "rdenot (tregion t ps) = {i. (t, i) \<in> A.claimd ps}"
proof (induct ps)
  case Nil show ?case by simp
next
  case (Cons p ps)
  have C: "A.claimd (p # ps) = adenot (fst p) \<times> rdenot (snd p) \<union> A.claimd ps"
    using A.claimd_append[of "[p]" ps] A.claimd_single[of p] by simp
  show ?case
  proof (cases "t \<in> adenot (fst p)")
    case True
    have "rdenot (tregion t (p # ps)) = rdenot (snd p) \<union> rdenot (tregion t ps)"
      by (simp add: tregion_Cons_in[OF True] region_union_correct)
    also have "... = rdenot (snd p) \<union> {i. (t, i) \<in> A.claimd ps}" using Cons.hyps by simp
    also have "... = {i. (t, i) \<in> A.claimd (p # ps)}" using C True by auto
    finally show ?thesis .
  next
    case False
    have "rdenot (tregion t (p # ps)) = {i. (t, i) \<in> A.claimd ps}"
      by (simp add: tregion_Cons_out[OF False] Cons.hyps)
    also have "... = {i. (t, i) \<in> A.claimd (p # ps)}" using C False by auto
    finally show ?thesis .
  qed
qed

subsubsection \<open>The tuple-space partition\<close>

fun tbranches :: "(asel \<times> region) list \<Rightarrow> (asel list \<times> region) list" where
  "tbranches [] = [([AAny], Region 0 [])]"
| "tbranches (p # ps) = concat (map (\<lambda>(as, R).
     [(asels_inter [fst p] as, region_union (snd p) R),
      (asels_inter (asel_compl (fst p)) as, R)]) (tbranches ps))"

lemma tbranches_ConsI1:
  "(as, R) \<in> set (tbranches ps) \<Longrightarrow>
   (asels_inter [fst p] as, region_union (snd p) R) \<in> set (tbranches (p # ps))"
  by force

lemma tbranches_ConsI2:
  "(as, R) \<in> set (tbranches ps) \<Longrightarrow>
   (asels_inter (asel_compl (fst p)) as, R) \<in> set (tbranches (p # ps))"
  by force

lemma tbranches_ConsD:
  assumes "(as, R) \<in> set (tbranches (p # ps))"
  obtains as' R' where "(as', R') \<in> set (tbranches ps)"
    and "(as, R) = (asels_inter [fst p] as', region_union (snd p) R')
       \<or> (as, R) = (asels_inter (asel_compl (fst p)) as', R')"
proof -
  from assms obtain x where x: "x \<in> set (tbranches ps)"
    and m: "(as, R) \<in> set ((\<lambda>(as', R').
        [(asels_inter [fst p] as', region_union (snd p) R'),
         (asels_inter (asel_compl (fst p)) as', R')]) x)"
    by auto
  obtain as' R' where xeq: "x = (as', R')" by (cases x) auto
  from m have "(as, R) = (asels_inter [fst p] as', region_union (snd p) R')
             \<or> (as, R) = (asels_inter (asel_compl (fst p)) as', R')"
    unfolding xeq by auto
  thus ?thesis using that[of as' R'] x[unfolded xeq] by blast
qed

declare tbranches.simps(2) [simp del]

text \<open>The partition property, again for an ARBITRARY branch predicate: a tuple lies in exactly
  the branch of its match vector, and that branch's region is the tuple's @{const tregion}.\<close>

lemma tbranches_split:
  "(\<exists>(as, R) \<in> set (tbranches ps). t \<in> aden as \<and> P R) \<longleftrightarrow> P (tregion t ps)"
proof (induct ps arbitrary: P)
  case Nil
  have "t \<in> aden [AAny]" by simp
  thus ?case by simp
next
  case (Cons p ps)
  show ?case
  proof (cases "t \<in> adenot (fst p)")
    case True
    have "(\<exists>(as, R) \<in> set (tbranches (p # ps)). t \<in> aden as \<and> P R)
            \<longleftrightarrow> (\<exists>(as, R) \<in> set (tbranches ps). t \<in> aden as \<and> P (region_union (snd p) R))"
    proof
      assume "\<exists>(as, R) \<in> set (tbranches (p # ps)). t \<in> aden as \<and> P R"
      then obtain as R where m: "(as, R) \<in> set (tbranches (p # ps))"
        and ta: "t \<in> aden as" and PR: "P R" by auto
      from m obtain as' R' where m': "(as', R') \<in> set (tbranches ps)"
        and disj: "(as, R) = (asels_inter [fst p] as', region_union (snd p) R')
                 \<or> (as, R) = (asels_inter (asel_compl (fst p)) as', R')"
        by (rule tbranches_ConsD)
      from disj have "t \<in> aden as' \<and> P (region_union (snd p) R')"
      proof
        assume e: "(as, R) = (asels_inter [fst p] as', region_union (snd p) R')"
        have "t \<in> aden (asels_inter [fst p] as')" using ta e by simp
        hence "t \<in> aden as'" unfolding asels_inter_correct by simp
        thus ?thesis using PR e by simp
      next
        assume e: "(as, R) = (asels_inter (asel_compl (fst p)) as', R')"
        have "t \<in> aden (asels_inter (asel_compl (fst p)) as')" using ta e by simp
        hence "t \<in> aden (asel_compl (fst p))" unfolding asels_inter_correct by simp
        hence False using True by (simp add: aden_compl)
        thus ?thesis ..
      qed
      thus "\<exists>(as, R) \<in> set (tbranches ps). t \<in> aden as \<and> P (region_union (snd p) R)"
        using m' by auto
    next
      assume "\<exists>(as, R) \<in> set (tbranches ps). t \<in> aden as \<and> P (region_union (snd p) R)"
      then obtain as' R' where m': "(as', R') \<in> set (tbranches ps)"
        and ta: "t \<in> aden as'" and PR: "P (region_union (snd p) R')" by auto
      have g: "t \<in> aden (asels_inter [fst p] as')"
        unfolding asels_inter_correct using True ta by simp
      show "\<exists>(as, R) \<in> set (tbranches (p # ps)). t \<in> aden as \<and> P R"
        using tbranches_ConsI1[OF m', of p] g PR by auto
    qed
    also have "... \<longleftrightarrow> P (region_union (snd p) (tregion t ps))" by (rule Cons.hyps)
    finally show ?thesis by (simp add: tregion_Cons_in[OF True])
  next
    case False
    have "(\<exists>(as, R) \<in> set (tbranches (p # ps)). t \<in> aden as \<and> P R)
            \<longleftrightarrow> (\<exists>(as, R) \<in> set (tbranches ps). t \<in> aden as \<and> P R)"
    proof
      assume "\<exists>(as, R) \<in> set (tbranches (p # ps)). t \<in> aden as \<and> P R"
      then obtain as R where m: "(as, R) \<in> set (tbranches (p # ps))"
        and ta: "t \<in> aden as" and PR: "P R" by auto
      from m obtain as' R' where m': "(as', R') \<in> set (tbranches ps)"
        and disj: "(as, R) = (asels_inter [fst p] as', region_union (snd p) R')
                 \<or> (as, R) = (asels_inter (asel_compl (fst p)) as', R')"
        by (rule tbranches_ConsD)
      from disj have "t \<in> aden as' \<and> P R'"
      proof
        assume e: "(as, R) = (asels_inter [fst p] as', region_union (snd p) R')"
        have "t \<in> aden (asels_inter [fst p] as')" using ta e by simp
        hence "t \<in> aden [fst p]" unfolding asels_inter_correct by simp
        hence False using False by simp
        thus ?thesis ..
      next
        assume e: "(as, R) = (asels_inter (asel_compl (fst p)) as', R')"
        have "t \<in> aden (asels_inter (asel_compl (fst p)) as')" using ta e by simp
        hence "t \<in> aden as'" unfolding asels_inter_correct by simp
        thus ?thesis using PR e by auto
      qed
      thus "\<exists>(as, R) \<in> set (tbranches ps). t \<in> aden as \<and> P R"
        using m' by auto
    next
      assume "\<exists>(as, R) \<in> set (tbranches ps). t \<in> aden as \<and> P R"
      then obtain as' R' where m': "(as', R') \<in> set (tbranches ps)"
        and ta: "t \<in> aden as'" and PR: "P R'" by auto
      have g: "t \<in> aden (asels_inter (asel_compl (fst p)) as')"
        unfolding asels_inter_correct using False ta by (simp add: aden_compl)
      show "\<exists>(as, R) \<in> set (tbranches (p # ps)). t \<in> aden as \<and> P R"
        using tbranches_ConsI2[OF m', of p] g PR by auto
    qed
    also have "... \<longleftrightarrow> P (tregion t ps)" by (rule Cons.hyps)
    finally show ?thesis by (simp add: tregion_Cons_out[OF False])
  qed
qed

subsubsection \<open>The generic sweep and its two instances\<close>

definition claim_sweep ::
  "(region \<Rightarrow> region \<Rightarrow> region) \<Rightarrow> (asel \<times> region) list \<Rightarrow> (asel \<times> region) list
     \<Rightarrow> (asel \<times> region) list" where
  "claim_sweep W ca cb = concat (map (\<lambda>(as, Ra). concat (map (\<lambda>(bs, Rb).
       map (\<lambda>g. (g, W Ra Rb)) (asels_inter as bs)) (tbranches cb))) (tbranches ca))"

lemma claim_sweep_memD:
  assumes "q \<in> set (claim_sweep W ca cb)"
  obtains as Ra bs Rb g where "(as, Ra) \<in> set (tbranches ca)"
    and "(bs, Rb) \<in> set (tbranches cb)" and "g \<in> set (asels_inter as bs)"
    and "q = (g, W Ra Rb)"
proof -
  show thesis using assms that unfolding claim_sweep_def by auto
qed

lemma in_set_concat_map:
  "x \<in> set L \<Longrightarrow> q \<in> set (F x) \<Longrightarrow> q \<in> set (concat (map F L))"
  by (induct L) auto

lemma claim_sweep_memI:
  assumes a: "(as, Ra) \<in> set (tbranches ca)" and b: "(bs, Rb) \<in> set (tbranches cb)"
    and g: "g \<in> set (asels_inter as bs)"
  shows "(g, W Ra Rb) \<in> set (claim_sweep W ca cb)"
proof -
  have 1: "(g, W Ra Rb) \<in> set (map (\<lambda>g. (g, W Ra Rb)) (asels_inter as bs))"
    using imageI[OF g, of "\<lambda>g. (g, W Ra Rb)"] by simp
  have 2: "(g, W Ra Rb) \<in> set (concat (map (\<lambda>(bs', Rb').
      map (\<lambda>g. (g, W Ra Rb')) (asels_inter as bs')) (tbranches cb)))"
    by (rule in_set_concat_map[OF b]) (use 1 in simp)
  show ?thesis
    unfolding claim_sweep_def
    by (rule in_set_concat_map[OF a]) (use 2 in simp)
qed

theorem claim_sweep_correct:
  "A.claimd (claim_sweep W ca cb) = {(t, i). i \<in> rdenot (W (tregion t ca) (tregion t cb))}"
proof -
  have main: "(t, i) \<in> A.claimd (claim_sweep W ca cb)
                \<longleftrightarrow> i \<in> rdenot (W (tregion t ca) (tregion t cb))" for t i
  proof
    assume "(t, i) \<in> A.claimd (claim_sweep W ca cb)"
    then obtain q where q: "q \<in> set (claim_sweep W ca cb)"
      and tq: "t \<in> adenot (fst q)" and iq: "i \<in> rdenot (snd q)"
      unfolding A.claimd_def by auto
    from q obtain as Ra bs Rb g where a: "(as, Ra) \<in> set (tbranches ca)"
      and b: "(bs, Rb) \<in> set (tbranches cb)" and g: "g \<in> set (asels_inter as bs)"
      and qe: "q = (g, W Ra Rb)" by (rule claim_sweep_memD)
    have "t \<in> aden (asels_inter as bs)" using tq qe g unfolding aden_def by auto
    hence ta: "t \<in> aden as" and tb: "t \<in> aden bs"
      unfolding asels_inter_correct by simp_all
    have iq': "i \<in> rdenot (W Ra Rb)" using iq qe by simp
    have "\<exists>(as', R') \<in> set (tbranches ca). t \<in> aden as' \<and> i \<in> rdenot (W R' Rb)"
      using a ta iq' by auto
    hence "i \<in> rdenot (W (tregion t ca) Rb)"
      using tbranches_split[of ca t "\<lambda>R'. i \<in> rdenot (W R' Rb)"] by blast
    hence "\<exists>(bs', R') \<in> set (tbranches cb). t \<in> aden bs' \<and> i \<in> rdenot (W (tregion t ca) R')"
      using b tb by auto
    thus "i \<in> rdenot (W (tregion t ca) (tregion t cb))"
      using tbranches_split[of cb t "\<lambda>R'. i \<in> rdenot (W (tregion t ca) R')"] by blast
  next
    assume i: "i \<in> rdenot (W (tregion t ca) (tregion t cb))"
    have "\<exists>(as, R) \<in> set (tbranches ca). t \<in> aden as \<and> i \<in> rdenot (W R (tregion t cb))"
      using tbranches_split[of ca t "\<lambda>R. i \<in> rdenot (W R (tregion t cb))"] i by blast
    then obtain as Ra where a: "(as, Ra) \<in> set (tbranches ca)"
      and ta: "t \<in> aden as" and i2: "i \<in> rdenot (W Ra (tregion t cb))" by auto
    have "\<exists>(bs, R) \<in> set (tbranches cb). t \<in> aden bs \<and> i \<in> rdenot (W Ra R)"
      using tbranches_split[of cb t "\<lambda>R. i \<in> rdenot (W Ra R)"] i2 by blast
    then obtain bs Rb where b: "(bs, Rb) \<in> set (tbranches cb)"
      and tb: "t \<in> aden bs" and i3: "i \<in> rdenot (W Ra Rb)" by auto
    have "t \<in> aden (asels_inter as bs)" unfolding asels_inter_correct using ta tb by simp
    then obtain g where g: "g \<in> set (asels_inter as bs)" and tg: "t \<in> adenot g"
      unfolding aden_def by auto
    have "(g, W Ra Rb) \<in> set (claim_sweep W ca cb)" by (rule claim_sweep_memI[OF a b g])
    thus "(t, i) \<in> A.claimd (claim_sweep W ca cb)"
      using tg i3 unfolding A.claimd_def by force
  qed
  show ?thesis
  proof (rule set_eqI)
    fix x show "x \<in> A.claimd (claim_sweep W ca cb)
                  \<longleftrightarrow> x \<in> {(t, i). i \<in> rdenot (W (tregion t ca) (tregion t cb))}"
      by (cases x) (simp add: main)
  qed
qed

definition claim_since ::
  "nat \<Rightarrow> (Formula.name \<times> event_data list) rtrace \<Rightarrow> Interval.\<I>
     \<Rightarrow> (asel \<times> region) list \<Rightarrow> (asel \<times> region) list \<Rightarrow> (asel \<times> region) list" where
  "claim_since N \<pi> I = claim_sweep (region_since N \<pi> I)"

definition claim_until ::
  "nat \<Rightarrow> (Formula.name \<times> event_data list) rtrace \<Rightarrow> Interval.\<I>
     \<Rightarrow> (asel \<times> region) list \<Rightarrow> (asel \<times> region) list \<Rightarrow> (asel \<times> region) list" where
  "claim_until N \<pi> I = claim_sweep (region_until N \<pi> I)"

text \<open>Exactness of both lifts: the right-hand sides are the @{const RSS} clauses for
  @{const Since} and @{const Until} verbatim, with the recursive occurrences replaced by the child
  claims' denotations and the window bound in front.\<close>

theorem claim_since_correct:
  "A.claimd (claim_since N \<pi> I ca cb)
     = {(t, i). i < N \<and> r\<tau> \<pi> i \<noteq> None \<and>
         (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (t, j) \<in> A.claimd cb \<and>
            (\<forall>k \<in> {j <.. i}. (t, k) \<in> A.claimd ca))}"
proof -
  have "A.claimd (claim_since N \<pi> I ca cb)
          = {(t, i). i \<in> rdenot (region_since N \<pi> I (tregion t ca) (tregion t cb))}"
    unfolding claim_since_def by (rule claim_sweep_correct)
  also have "... = {(t, i). i < N \<and> r\<tau> \<pi> i \<noteq> None \<and>
         (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (t, j) \<in> A.claimd cb \<and>
            (\<forall>k \<in> {j <.. i}. (t, k) \<in> A.claimd ca))}"
  proof (rule set_eqI)
    fix x show "x \<in> {(t, i). i \<in> rdenot (region_since N \<pi> I (tregion t ca) (tregion t cb))}
                  \<longleftrightarrow> x \<in> {(t, i). i < N \<and> r\<tau> \<pi> i \<noteq> None \<and>
                       (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (t, j) \<in> A.claimd cb \<and>
                          (\<forall>k \<in> {j <.. i}. (t, k) \<in> A.claimd ca))}"
      by (cases x) (simp add: region_since_correct tregion_denot)
  qed
  finally show ?thesis .
qed

theorem claim_until_correct:
  "A.claimd (claim_until N \<pi> I ca cb)
     = {(t, i). i < N \<and> r\<tau> \<pi> i \<noteq> None \<and>
         (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (t, j) \<in> A.claimd cb \<and>
            (\<forall>k \<in> {i ..< j}. (t, k) \<in> A.claimd ca))}"
proof -
  have "A.claimd (claim_until N \<pi> I ca cb)
          = {(t, i). i \<in> rdenot (region_until N \<pi> I (tregion t ca) (tregion t cb))}"
    unfolding claim_until_def by (rule claim_sweep_correct)
  also have "... = {(t, i). i < N \<and> r\<tau> \<pi> i \<noteq> None \<and>
         (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (t, j) \<in> A.claimd cb \<and>
            (\<forall>k \<in> {i ..< j}. (t, k) \<in> A.claimd ca))}"
  proof (rule set_eqI)
    fix x show "x \<in> {(t, i). i \<in> rdenot (region_until N \<pi> I (tregion t ca) (tregion t cb))}
                  \<longleftrightarrow> x \<in> {(t, i). i < N \<and> r\<tau> \<pi> i \<noteq> None \<and>
                       (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (t, j) \<in> A.claimd cb \<and>
                          (\<forall>k \<in> {i ..< j}. (t, k) \<in> A.claimd ca))}"
      by (cases x) (simp add: region_until_correct tregion_denot)
  qed
  finally show ?thesis .
qed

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

lemma proj_map_the:
  assumes "set xs \<subseteq> set zs"
  shows "map (\<lambda>x. map (the \<circ> v) zs ! index zs x) xs = map (the \<circ> v) xs"
proof (rule map_cong[OF refl])
  fix x assume x: "x \<in> set xs"
  hence xz: "x \<in> set zs" using assms by blast
  have "index zs x < length zs" using xz by (simp add: index_less_size_conv)
  thus "map (the \<circ> v) zs ! index zs x = (the \<circ> v) x" using xz by simp
qed

lemma nclaim_slice_relo:
  assumes sub: "set xs \<subseteq> set zs" and dx: "distinct xs" and dz: "distinct zs"
  shows "nclaim_slice zs (claim_relo xs zs c) = nclaim_slice xs c"
proof -
  have main: "(v, i) \<in> nclaim_slice zs (claim_relo xs zs c)
                \<longleftrightarrow> (v, i) \<in> nclaim_slice xs c" for v i
  proof -
    have lt: "length (map (the \<circ> v) zs) = length zs" by simp
    have "(v, i) \<in> nclaim_slice zs (claim_relo xs zs c)
            \<longleftrightarrow> (\<exists>p \<in> set c. (\<exists>a' \<in> set (asel_relo xs zs (fst p)).
                  map (the \<circ> v) zs \<in> adenot a') \<and> i \<in> rdenot (snd p))"
      unfolding nclaim_slice_def A.claimd_def claim_relo_def by auto
    also have "... \<longleftrightarrow> (\<exists>p \<in> set c. map (the \<circ> v) xs \<in> adenot (fst p) \<and> i \<in> rdenot (snd p))"
    proof -
      have per: "(\<exists>a' \<in> set (asel_relo xs zs a). map (the \<circ> v) zs \<in> adenot a')
                   \<longleftrightarrow> map (the \<circ> v) xs \<in> adenot a" for a
        using asel_relo_correct[OF sub dx dz lt, of a] unfolding proj_map_the[OF sub] .
      show ?thesis by (simp add: per)
    qed
    also have "... \<longleftrightarrow> (v, i) \<in> nclaim_slice xs c"
      unfolding nclaim_slice_def A.claimd_def by auto
    finally show ?thesis .
  qed
  show ?thesis
  proof (rule set_eqI)
    fix x show "x \<in> nclaim_slice zs (claim_relo xs zs c) \<longleftrightarrow> x \<in> nclaim_slice xs c"
      by (cases x) (simp add: main)
  qed
qed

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

lemma bclaim_inter1: "bclaim N c \<Longrightarrow> bclaim N (A.claim_inter c d)"
proof (unfold bclaim_def, intro ballI)
  fix q assume b: "\<forall>p \<in> set c. rdenot (snd p) \<subseteq> {0 ..< N}"
    and q: "q \<in> set (A.claim_inter c d)"
  from q obtain p p' where p: "p \<in> set c" and "p' \<in> set d"
    and eq: "snd q = region_inter (snd p) (snd p')"
    by (rule A.claim_inter_regionsE)
  have "rdenot (snd p) \<subseteq> {0 ..< N}" using b p by blast
  thus "rdenot (snd q) \<subseteq> {0 ..< N}" unfolding eq region_inter_correct by blast
qed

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

lemma bclaim_sweep:
  assumes W: "\<And>Ra Rb. rdenot (W Ra Rb) \<subseteq> {0 ..< N}"
  shows "bclaim N (claim_sweep W ca cb)"
proof (unfold bclaim_def, intro ballI)
  fix q assume "q \<in> set (claim_sweep W ca cb)"
  then obtain as Ra bs Rb g where "q = (g, W Ra Rb)" by (rule claim_sweep_memD)
  thus "rdenot (snd q) \<subseteq> {0 ..< N}" using W by simp
qed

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

lemma nclaim_slice_inter:
  "nclaim_slice zs (A.claim_inter c d) = nclaim_slice zs c \<inter> nclaim_slice zs d"
  by (auto simp: nclaim_slice_def A.claim_inter_correct)

lemma nclaim_slice_union:
  "nclaim_slice zs (A.claim_union c d) = nclaim_slice zs c \<union> nclaim_slice zs d"
  by (auto simp: nclaim_slice_def A.claim_union_correct)

lemma tregion_slice:
  "rdenot (tregion (map (the \<circ> v) zs) c) = {k. (v, k) \<in> nclaim_slice zs c}"
  by (auto simp: tregion_denot nclaim_slice_def)

lemma nclaim_slice_sweep:
  "nclaim_slice zs (claim_sweep W ca cb)
     = {(v, i). i \<in> rdenot (W (tregion (map (the \<circ> v) zs) ca)
                              (tregion (map (the \<circ> v) zs) cb))}"
  by (auto simp: nclaim_slice_def claim_sweep_correct)

lemma nclaim_slice_since:
  "nclaim_slice zs (claim_since N \<pi> I ca cb)
     = {(v, i). i < N \<and> r\<tau> \<pi> i \<noteq> None \<and>
         (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> nclaim_slice zs cb \<and>
            (\<forall>k \<in> {j <.. i}. (v, k) \<in> nclaim_slice zs ca))}"
proof (rule set_eqI)
  fix x show "x \<in> nclaim_slice zs (claim_since N \<pi> I ca cb)
                \<longleftrightarrow> x \<in> {(v, i). i < N \<and> r\<tau> \<pi> i \<noteq> None \<and>
                     (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> nclaim_slice zs cb \<and>
                        (\<forall>k \<in> {j <.. i}. (v, k) \<in> nclaim_slice zs ca))}"
    by (cases x) (simp add: nclaim_slice_def claim_since_correct)
qed

lemma nclaim_slice_until:
  "nclaim_slice zs (claim_until N \<pi> I ca cb)
     = {(v, i). i < N \<and> r\<tau> \<pi> i \<noteq> None \<and>
         (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> nclaim_slice zs cb \<and>
            (\<forall>k \<in> {i ..< j}. (v, k) \<in> nclaim_slice zs ca))}"
proof (rule set_eqI)
  fix x show "x \<in> nclaim_slice zs (claim_until N \<pi> I ca cb)
                \<longleftrightarrow> x \<in> {(v, i). i < N \<and> r\<tau> \<pi> i \<noteq> None \<and>
                     (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> nclaim_slice zs cb \<and>
                        (\<forall>k \<in> {i ..< j}. (v, k) \<in> nclaim_slice zs ca))}"
    by (cases x) (simp add: nclaim_slice_def claim_until_correct)
qed

subsection \<open>The four unary windows\<close>

text \<open>@{const Prev} and @{const Next} settledness reads only the child, so their lifts are the
  unary case of @{const claim_sweep}, one live branch guarded by @{const AAny}.  The two witness
  windows are the batch-hit parts of the @{const NegSince} and @{const NegUntil} clauses.\<close>

definition region_prev ::
  "nat \<Rightarrow> (Formula.name \<times> event_data list) rtrace \<Rightarrow> region \<Rightarrow> region" where
  "region_prev N \<pi> Rb = region_of_pred N (\<lambda>i. r\<tau> \<pi> i \<noteq> None \<and>
     (\<forall>j. i = Suc j \<longrightarrow> r\<tau> \<pi> j \<noteq> None \<and> j \<in> rdenot Rb))"

definition region_next ::
  "nat \<Rightarrow> (Formula.name \<times> event_data list) rtrace \<Rightarrow> region \<Rightarrow> region" where
  "region_next N \<pi> Rb = region_of_pred N (\<lambda>i. r\<tau> \<pi> i \<noteq> None \<and>
     r\<tau> \<pi> (Suc i) \<noteq> None \<and> Suc i \<in> rdenot Rb)"

definition region_wit_since ::
  "nat \<Rightarrow> (Formula.name \<times> event_data list) rtrace \<Rightarrow> Interval.\<I> \<Rightarrow> region \<Rightarrow> region" where
  "region_wit_since N \<pi> I Rb = region_of_pred N (\<lambda>i. r\<tau> \<pi> i \<noteq> None \<and>
     (\<forall>j \<in> nreach_past \<pi> I i. \<exists>k \<in> {j <.. i}. k \<in> rdenot Rb))"

definition region_wit_until ::
  "nat \<Rightarrow> (Formula.name \<times> event_data list) rtrace \<Rightarrow> Interval.\<I> \<Rightarrow> region \<Rightarrow> region" where
  "region_wit_until N \<pi> I Rb = region_of_pred N (\<lambda>i. r\<tau> \<pi> i \<noteq> None \<and>
     (\<forall>j \<in> nreach \<pi> I i. \<exists>k \<in> {i ..< j}. k \<in> rdenot Rb))"

definition claim_prev ::
  "nat \<Rightarrow> (Formula.name \<times> event_data list) rtrace
     \<Rightarrow> (asel \<times> region) list \<Rightarrow> (asel \<times> region) list" where
  "claim_prev N \<pi> cb = claim_sweep (\<lambda>Ra Rb. region_prev N \<pi> Rb) [] cb"

definition claim_next ::
  "nat \<Rightarrow> (Formula.name \<times> event_data list) rtrace
     \<Rightarrow> (asel \<times> region) list \<Rightarrow> (asel \<times> region) list" where
  "claim_next N \<pi> cb = claim_sweep (\<lambda>Ra Rb. region_next N \<pi> Rb) [] cb"

definition claim_wit_since ::
  "nat \<Rightarrow> (Formula.name \<times> event_data list) rtrace \<Rightarrow> Interval.\<I>
     \<Rightarrow> (asel \<times> region) list \<Rightarrow> (asel \<times> region) list" where
  "claim_wit_since N \<pi> I cb = claim_sweep (\<lambda>Ra Rb. region_wit_since N \<pi> I Rb) [] cb"

definition claim_wit_until ::
  "nat \<Rightarrow> (Formula.name \<times> event_data list) rtrace \<Rightarrow> Interval.\<I>
     \<Rightarrow> (asel \<times> region) list \<Rightarrow> (asel \<times> region) list" where
  "claim_wit_until N \<pi> I cb = claim_sweep (\<lambda>Ra Rb. region_wit_until N \<pi> I Rb) [] cb"

lemma nclaim_slice_prev:
  "nclaim_slice zs (claim_prev N \<pi> cb)
     = {(v, i). i < N \<and> r\<tau> \<pi> i \<noteq> None \<and>
         (\<forall>j. i = Suc j \<longrightarrow> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> nclaim_slice zs cb)}"
proof (rule set_eqI)
  fix x show "x \<in> nclaim_slice zs (claim_prev N \<pi> cb)
                \<longleftrightarrow> x \<in> {(v, i). i < N \<and> r\<tau> \<pi> i \<noteq> None \<and>
                     (\<forall>j. i = Suc j \<longrightarrow> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> nclaim_slice zs cb)}"
    by (cases x)
       (simp add: claim_prev_def region_prev_def nclaim_slice_sweep
                  region_of_pred_correct tregion_slice)
qed

lemma nclaim_slice_next:
  "nclaim_slice zs (claim_next N \<pi> cb)
     = {(v, i). i < N \<and> r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> (Suc i) \<noteq> None \<and>
         (v, Suc i) \<in> nclaim_slice zs cb}"
proof (rule set_eqI)
  fix x show "x \<in> nclaim_slice zs (claim_next N \<pi> cb)
                \<longleftrightarrow> x \<in> {(v, i). i < N \<and> r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> (Suc i) \<noteq> None \<and>
                     (v, Suc i) \<in> nclaim_slice zs cb}"
    by (cases x)
       (simp add: claim_next_def region_next_def nclaim_slice_sweep
                  region_of_pred_correct tregion_slice)
qed

lemma nclaim_slice_wit_since:
  "nclaim_slice zs (claim_wit_since N \<pi> I cb)
     = {(v, i). i < N \<and> r\<tau> \<pi> i \<noteq> None \<and>
         (\<forall>j \<in> nreach_past \<pi> I i. \<exists>k \<in> {j <.. i}. (v, k) \<in> nclaim_slice zs cb)}"
proof (rule set_eqI)
  fix x show "x \<in> nclaim_slice zs (claim_wit_since N \<pi> I cb)
                \<longleftrightarrow> x \<in> {(v, i). i < N \<and> r\<tau> \<pi> i \<noteq> None \<and>
                     (\<forall>j \<in> nreach_past \<pi> I i. \<exists>k \<in> {j <.. i}. (v, k) \<in> nclaim_slice zs cb)}"
    by (cases x)
       (simp add: claim_wit_since_def region_wit_since_def nclaim_slice_sweep
                  region_of_pred_correct tregion_slice)
qed

lemma nclaim_slice_wit_until:
  "nclaim_slice zs (claim_wit_until N \<pi> I cb)
     = {(v, i). i < N \<and> r\<tau> \<pi> i \<noteq> None \<and>
         (\<forall>j \<in> nreach \<pi> I i. \<exists>k \<in> {i ..< j}. (v, k) \<in> nclaim_slice zs cb)}"
proof (rule set_eqI)
  fix x show "x \<in> nclaim_slice zs (claim_wit_until N \<pi> I cb)
                \<longleftrightarrow> x \<in> {(v, i). i < N \<and> r\<tau> \<pi> i \<noteq> None \<and>
                     (\<forall>j \<in> nreach \<pi> I i. \<exists>k \<in> {i ..< j}. (v, k) \<in> nclaim_slice zs cb)}"
    by (cases x)
       (simp add: claim_wit_until_def region_wit_until_def nclaim_slice_sweep
                  region_of_pred_correct tregion_slice)
qed

lemma bclaim_region_of_pred_sweep:
  "bclaim N (claim_sweep (\<lambda>Ra Rb. region_of_pred N (P Rb)) ca cb)"
  by (rule bclaim_sweep) (auto simp: region_of_pred_correct)

lemma bclaim_since: "bclaim N (claim_since N \<pi> I ca cb)"
  unfolding claim_since_def
  by (rule bclaim_sweep) (auto simp: region_since_def region_of_pred_correct)

lemma bclaim_until: "bclaim N (claim_until N \<pi> I ca cb)"
  unfolding claim_until_def
  by (rule bclaim_sweep) (auto simp: region_until_def region_of_pred_correct)

lemma bclaim_prev: "bclaim N (claim_prev N \<pi> cb)"
  unfolding claim_prev_def
  by (rule bclaim_sweep) (auto simp: region_prev_def region_of_pred_correct)

lemma bclaim_next: "bclaim N (claim_next N \<pi> cb)"
  unfolding claim_next_def
  by (rule bclaim_sweep) (auto simp: region_next_def region_of_pred_correct)

lemma bclaim_wit_since: "bclaim N (claim_wit_since N \<pi> I cb)"
  unfolding claim_wit_since_def
  by (rule bclaim_sweep) (auto simp: region_wit_since_def region_of_pred_correct)

lemma bclaim_wit_until: "bclaim N (claim_wit_until N \<pi> I cb)"
  unfolding claim_wit_until_def
  by (rule bclaim_sweep) (auto simp: region_wit_until_def region_of_pred_correct)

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

section \<open>Compiling the atoms\<close>

text \<open>The three parameters of the composition, built from finitely presented data.  The heart is
  @{term pred_slice}: the PREIMAGE of an input claim under a predicate's term pattern.  It exists
  exactly for the term discipline @{const wf_tra} imposes on @{const Pred}, every term a variable
  or a constant: an arithmetic term's preimage is not a product of column selectors.\<close>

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

lemma tsubst_eval:
  assumes wf: "\<forall>tm \<in> set ts. Formula.is_Const tm \<or> Formula.is_Var tm"
      and fvs: "\<And>x. Formula.Var x \<in> set ts \<Longrightarrow> x \<in> set xs"
  shows "tsubst xs ts (map (the \<circ> v) xs) = map (eval_trm v) ts"
  unfolding tsubst_def
proof (rule map_cong[OF refl])
  fix tm assume tm: "tm \<in> set ts"
  show "(case tm of Formula.Var x \<Rightarrow> map (the \<circ> v) xs ! index xs x
         | Formula.Const c \<Rightarrow> c | _ \<Rightarrow> undefined) = eval_trm v tm"
  proof (cases tm)
    case (Var x)
    have x: "x \<in> set xs" using fvs tm Var by blast
    have il: "index xs x < length xs" using x by (simp add: index_less_size_conv)
    have "map (the \<circ> v) xs ! index xs x = the (v x)" using il x by simp
    thus ?thesis unfolding Var by simp
  next
    case (Const c) thus ?thesis by simp
  qed (use wf tm in auto)
qed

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

definition pred_slice ::
  "Formula.name \<Rightarrow> Formula.trm list \<Rightarrow> (fsel \<times> region) list \<Rightarrow> (asel \<times> region) list" where
  "pred_slice r ts ic = concat (map (\<lambda>p. case fst p of FSel ns as \<Rightarrow>
       (if r \<in> ndenot ns
        then map (\<lambda>a. (a, snd p)) (asel_pre (fv_tra (Pred r ts)) ts as) else [])) ic)"

lemma set_fv_tra_Pred: "set (fv_tra (Pred r ts)) = (\<Union>tm \<in> set ts. Formula.fv_trm tm)"
  by auto

lemma pred_slice_correct:
  assumes wf: "\<forall>tm \<in> set ts. Formula.is_Const tm \<or> Formula.is_Var tm"
  shows "nclaim_slice (fv_tra (Pred r ts)) (pred_slice r ts ic)
           = {(v, i). ((r, map (eval_trm v) ts), i) \<in> F.claimd ic}"
proof -
  let ?xs = "fv_tra (Pred r ts)"
  have fvs: "\<And>x. Formula.Var x \<in> set ts \<Longrightarrow> x \<in> set ?xs"
    unfolding set_fv_tra_Pred by force
  have main: "(v, i) \<in> nclaim_slice ?xs (pred_slice r ts ic)
                \<longleftrightarrow> ((r, map (eval_trm v) ts), i) \<in> F.claimd ic" for v i
  proof -
    have lt: "length (map (the \<circ> v) ?xs) = length ?xs" by simp
    have subst: "tsubst ?xs ts (map (the \<circ> v) ?xs) = map (eval_trm v) ts"
      by (rule tsubst_eval[OF wf fvs])
    have per: "(\<exists>a' \<in> set (case fst p of FSel ns as \<Rightarrow>
                  (if r \<in> ndenot ns
                   then map (\<lambda>a. (a, snd p)) (asel_pre ?xs ts as) else [])).
                 map (the \<circ> v) ?xs \<in> adenot (fst a') \<and> i \<in> rdenot (snd a'))
                 \<longleftrightarrow> ((r, map (eval_trm v) ts) \<in> fdenot (fst p) \<and> i \<in> rdenot (snd p))" for p
    proof -
      obtain ns as where fs: "fst p = FSel ns as" by (cases "fst p") auto
      show ?thesis
      proof (cases "r \<in> ndenot ns")
        case True
        have "(\<exists>a' \<in> set (asel_pre ?xs ts as). map (the \<circ> v) ?xs \<in> adenot a')
                \<longleftrightarrow> map (eval_trm v) ts \<in> adenot as"
          using asel_pre_correct[OF wf fvs distinct_fv_tra lt, of as] subst by simp
        thus ?thesis unfolding fs using True by auto
      next
        case False
        thus ?thesis unfolding fs by auto
      qed
    qed
    have "(v, i) \<in> nclaim_slice ?xs (pred_slice r ts ic)
            \<longleftrightarrow> (\<exists>p \<in> set ic. \<exists>a' \<in> set (case fst p of FSel ns as \<Rightarrow>
                  (if r \<in> ndenot ns
                   then map (\<lambda>a. (a, snd p)) (asel_pre ?xs ts as) else [])).
                 map (the \<circ> v) ?xs \<in> adenot (fst a') \<and> i \<in> rdenot (snd a'))"
      unfolding nclaim_slice_def A.claimd_def pred_slice_def by force
    also have "... \<longleftrightarrow> (\<exists>p \<in> set ic. (r, map (eval_trm v) ts) \<in> fdenot (fst p)
                          \<and> i \<in> rdenot (snd p))"
      using per by blast
    also have "... \<longleftrightarrow> ((r, map (eval_trm v) ts), i) \<in> F.claimd ic"
      unfolding F.claimd_def by auto
    finally show ?thesis .
  qed
  show ?thesis
  proof (rule set_eqI)
    fix x show "x \<in> nclaim_slice ?xs (pred_slice r ts ic)
                  \<longleftrightarrow> x \<in> {(v, i). ((r, map (eval_trm v) ts), i) \<in> F.claimd ic}"
    proof (cases x)
      case (Pair v i)
      show ?thesis unfolding Pair using main[of v i] by simp
    qed
  qed
qed

lemma bclaim_pred_slice: "bclaim N ic \<Longrightarrow> bclaim N (pred_slice r ts ic)"
  by (auto simp: bclaim_def pred_slice_def split: fsel.splits if_splits)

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

lemma pred_slice_claimd:
  assumes wf: "\<forall>tm \<in> set ts. Formula.is_Const tm \<or> Formula.is_Var tm"
  shows "A.claimd (pred_slice p ts ic)
     = {(t, i). length t = length (fv_tra (Pred p ts))
                \<and> ((p, tsubst (fv_tra (Pred p ts)) ts t), i) \<in> F.claimd ic}"
proof -
  let ?xs = "fv_tra (Pred p ts)"
  have fvs: "\<And>x. Formula.Var x \<in> set ts \<Longrightarrow> x \<in> set ?xs"
    unfolding set_fv_tra_Pred by force
  have main: "(t, i) \<in> A.claimd (pred_slice p ts ic)
                \<longleftrightarrow> length t = length ?xs \<and> ((p, tsubst ?xs ts t), i) \<in> F.claimd ic" for t i
  proof
    assume "(t, i) \<in> A.claimd (pred_slice p ts ic)"
    then obtain q where q: "q \<in> set (pred_slice p ts ic)"
      and tq: "t \<in> adenot (fst q)" and iq: "i \<in> rdenot (snd q)"
      unfolding A.claimd_def by auto
    from q obtain st ns as a' where st: "st \<in> set ic" and fs: "fst st = FSel ns as"
      and rn: "p \<in> ndenot ns" and a': "a' \<in> set (asel_pre ?xs ts as)"
      and qe: "q = (a', snd st)"
      unfolding pred_slice_def by (auto split: fsel.splits if_splits)
    have lt: "length t = length ?xs" using asel_pre_arity[OF a'] tq qe by simp
    have "tsubst ?xs ts t \<in> adenot as"
      using asel_pre_correct[OF wf fvs distinct_fv_tra lt, of as] a' tq qe by auto
    hence "(p, tsubst ?xs ts t) \<in> fdenot (fst st)" unfolding fs using rn by simp
    thus "length t = length ?xs \<and> ((p, tsubst ?xs ts t), i) \<in> F.claimd ic"
      using lt st iq qe unfolding F.claimd_def by auto
  next
    assume a: "length t = length ?xs \<and> ((p, tsubst ?xs ts t), i) \<in> F.claimd ic"
    hence lt: "length t = length ?xs" by simp
    from a obtain st where st: "st \<in> set ic"
      and mem: "(p, tsubst ?xs ts t) \<in> fdenot (fst st)" and iq: "i \<in> rdenot (snd st)"
      unfolding F.claimd_def by auto
    obtain ns as where fs: "fst st = FSel ns as" by (cases "fst st") auto
    have rn: "p \<in> ndenot ns" and ta: "tsubst ?xs ts t \<in> adenot as"
      using mem unfolding fs by auto
    obtain a' where a': "a' \<in> set (asel_pre ?xs ts as)" and tt: "t \<in> adenot a'"
      using asel_pre_correct[OF wf fvs distinct_fv_tra lt, of as] ta by auto
    have "(a', snd st) \<in> set (pred_slice p ts ic)"
      unfolding pred_slice_def
      by (rule in_set_concat_map[OF st])
         (use imageI[OF a', of "\<lambda>a. (a, snd st)"] in \<open>simp add: fs rn\<close>)
    thus "(t, i) \<in> A.claimd (pred_slice p ts ic)"
      using tt iq unfolding A.claimd_def by force
  qed
  show ?thesis
  proof (rule set_eqI)
    fix x show "x \<in> A.claimd (pred_slice p ts ic)
                  \<longleftrightarrow> x \<in> {(t, i). length t = length (fv_tra (Pred p ts))
                       \<and> ((p, tsubst (fv_tra (Pred p ts)) ts t), i) \<in> F.claimd ic}"
    proof (cases x)
      case (Pair t i)
      show ?thesis unfolding Pair using main[of t i] by simp
    qed
  qed
qed

subsection \<open>The match bridge\<close>

lemma map_index_self:
  assumes d: "distinct xs" and l: "length t = length xs"
  shows "map (\<lambda>x. t ! index xs x) xs = t"
proof (rule nth_equalityI)
  show "length (map (\<lambda>x. t ! index xs x) xs) = length t" using l by simp
  fix q assume "q < length (map (\<lambda>x. t ! index xs x) xs)"
  hence q: "q < length xs" by simp
  have "index xs (xs ! q) = q" using d q by (rule index_nth_id)
  thus "map (\<lambda>x. t ! index xs x) xs ! q = t ! q" using q by simp
qed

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

lemma pred_slice_tuples:
  assumes wf: "\<forall>tm \<in> set ts. Formula.is_Const tm \<or> Formula.is_Var tm"
  shows "A.claimd (pred_slice p ts ic)
     = {(u, i). \<exists>w f. ((p, w), i) \<in> F.claimd ic \<and> Monitor.match ts w = Some f
                 \<and> u = map (the \<circ> f) (fv_tra (Pred p ts))}"
proof -
  let ?xs = "fv_tra (Pred p ts)"
  have wfd: "\<forall>tm \<in> set ts. Formula.is_Var tm \<or> Formula.is_Const tm" using wf by blast
  have fvs: "\<And>x. Formula.Var x \<in> set ts \<Longrightarrow> x \<in> set ?xs"
    unfolding set_fv_tra_Pred by force
  have fvn: "FV_tra (Pred STR '''' ts) = set ?xs" by simp
  have main: "(length t = length ?xs \<and> ((p, tsubst ?xs ts t), i) \<in> F.claimd ic)
                \<longleftrightarrow> (\<exists>w f. ((p, w), i) \<in> F.claimd ic \<and> Monitor.match ts w = Some f
                      \<and> t = map (the \<circ> f) ?xs)" for t i
  proof
    assume a: "length t = length ?xs \<and> ((p, tsubst ?xs ts t), i) \<in> F.claimd ic"
    hence lt: "length t = length ?xs" and mem: "((p, tsubst ?xs ts t), i) \<in> F.claimd ic"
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
    show "\<exists>w f. ((p, w), i) \<in> F.claimd ic \<and> Monitor.match ts w = Some f
            \<and> t = map (the \<circ> f) ?xs"
      using mem mf tf by (intro exI[of _ "tsubst ?xs ts t"]) auto
  next
    assume "\<exists>w f. ((p, w), i) \<in> F.claimd ic \<and> Monitor.match ts w = Some f
              \<and> t = map (the \<circ> f) ?xs"
    then obtain w f where memw: "((p, w), i) \<in> F.claimd ic"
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
    thus "length t = length ?xs \<and> ((p, tsubst ?xs ts t), i) \<in> F.claimd ic"
      using memw lt by simp
  qed
  have "A.claimd (pred_slice p ts ic)
          = {(t, i). length t = length ?xs \<and> ((p, tsubst ?xs ts t), i) \<in> F.claimd ic}"
    by (rule pred_slice_claimd[OF wf])
  also have "... = {(u, i). \<exists>w f. ((p, w), i) \<in> F.claimd ic \<and> Monitor.match ts w = Some f
                 \<and> u = map (the \<circ> f) ?xs}"
  proof (rule set_eqI)
    fix x show "x \<in> {(t, i). length t = length ?xs \<and> ((p, tsubst ?xs ts t), i) \<in> F.claimd ic}
                  \<longleftrightarrow> x \<in> {(u, i). \<exists>w f. ((p, w), i) \<in> F.claimd ic
                       \<and> Monitor.match ts w = Some f \<and> u = map (the \<circ> f) ?xs}"
    proof (cases x)
      case (Pair t i)
      show ?thesis unfolding Pair using main[of t i] by simp
    qed
  qed
  finally show ?thesis .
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

lemma bclaim_claim_minus: "bclaim N c \<Longrightarrow> bclaim N (claim_minus N c d)"
  by (induct d arbitrary: c) (auto simp: bclaim_cstripe_minus)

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

lemma bclaim_claim_union: "bclaim N c \<Longrightarrow> bclaim N d \<Longrightarrow> bclaim N (claim_union c d)"
  by (auto simp: bclaim_def claim_union_def)

end

subsection \<open>The batch relation as an input claim\<close>

definition gamma_claim ::
  "(nat \<Rightarrow> (Formula.name \<times> event_data list) list) \<Rightarrow> nat \<Rightarrow> (fsel \<times> region) list" where
  "gamma_claim bs n = concat (map (\<lambda>i. map (\<lambda>f.
       (FSel (NIs (fst f)) (ACell (map CIs (snd f))), Region 0 [(i, i)])) (bs i)) [0 ..< n])"

lemma gamma_claim_correct:
  assumes bs: "\<And>i. i < rlength \<pi> \<Longrightarrow> set (bs i) = r\<Gamma> \<pi> i"
  shows "F.claimd (gamma_claim bs (rlength \<pi>)) = {(f, i). f \<in> r\<Gamma> \<pi> i}"
proof -
  have main: "((r, us), i) \<in> F.claimd (gamma_claim bs (rlength \<pi>)) \<longleftrightarrow> (r, us) \<in> r\<Gamma> \<pi> i"
    for r us i
  proof
    assume "((r, us), i) \<in> F.claimd (gamma_claim bs (rlength \<pi>))"
    then obtain j f where j: "j < rlength \<pi>" and f: "f \<in> set (bs j)"
      and mem: "(r, us) \<in> fdenot (FSel (NIs (fst f)) (ACell (map CIs (snd f))))"
      and i: "i \<in> rdenot (Region 0 [(j, j)])"
      unfolding F.claimd_def gamma_claim_def by auto
    have ij: "i = j" using i by simp
    have "r = fst f" and "us = snd f" using mem by (auto simp: cell_match_concrete)
    hence "f = (r, us)" by (simp add: prod_eq_iff)
    thus "(r, us) \<in> r\<Gamma> \<pi> i" using bs[OF j] f ij by simp
  next
    assume a: "(r, us) \<in> r\<Gamma> \<pi> i"
    have il: "i < rlength \<pi>" by (rule r\<Gamma>_rlength[OF a])
    have fb: "(r, us) \<in> set (bs i)" using bs[OF il] a by simp
    have 1: "(FSel (NIs r) (ACell (map CIs us)), Region 0 [(i, i)])
               \<in> set (map (\<lambda>f. (FSel (NIs (fst f)) (ACell (map CIs (snd f))),
                     Region 0 [(i, i)])) (bs i))"
      using imageI[OF fb, of "\<lambda>f. (FSel (NIs (fst f)) (ACell (map CIs (snd f))),
                     Region 0 [(i, i)])"] by simp
    have il': "i \<in> set [0 ..< rlength \<pi>]" by (simp add: il)
    have "(FSel (NIs r) (ACell (map CIs us)), Region 0 [(i, i)])
            \<in> set (gamma_claim bs (rlength \<pi>))"
      unfolding gamma_claim_def
      by (rule in_set_concat_map[OF il']) (use 1 in simp)
    thus "((r, us), i) \<in> F.claimd (gamma_claim bs (rlength \<pi>))"
      unfolding F.claimd_def by (force simp: cell_match_concrete)
  qed
  show ?thesis
  proof (rule set_eqI)
    fix x show "x \<in> F.claimd (gamma_claim bs (rlength \<pi>)) \<longleftrightarrow> x \<in> {(f, i). f \<in> r\<Gamma> \<pi> i}"
    proof (cases x)
      case (Pair f i)
      show ?thesis unfolding Pair by (cases f) (simp add: main)
    qed
  qed
qed

lemma bclaim_gamma_claim: "n \<le> N \<Longrightarrow> bclaim N (gamma_claim bs n)"
  by (auto simp: bclaim_def gamma_claim_def)

subsection \<open>The heard-of region\<close>

definition known_bound :: "(Formula.name \<times> event_data list) rtrace \<Rightarrow> nat" where
  "known_bound \<pi> = (LEAST n. \<not> known \<pi> n)"

lemma known_bound_iff: "known \<pi> j \<longleftrightarrow> j < known_bound \<pi>"
proof -
  have nk: "\<not> known \<pi> (rlength \<pi>)" using known_rlength by fastforce
  show ?thesis
  proof
    assume k: "known \<pi> j"
    show "j < known_bound \<pi>"
    proof (rule ccontr)
      assume "\<not> j < known_bound \<pi>"
      hence "known_bound \<pi> \<le> j" by simp
      hence "known \<pi> (known_bound \<pi>)" using k known_antimono by blast
      moreover have "\<not> known \<pi> (known_bound \<pi>)"
        unfolding known_bound_def by (rule LeastI_ex) (use nk in blast)
      ultimately show False by simp
    qed
  next
    assume "j < known_bound \<pi>"
    thus "known \<pi> j" unfolding known_bound_def using not_less_Least by blast
  qed
qed

lemma known_bound_rlength: "known_bound \<pi> \<le> rlength \<pi>"
  unfolding known_bound_def using known_rlength by (intro Least_le) fastforce

lemma known_region: "rdenot (Region (known_bound \<pi>) []) = {i. known \<pi> i}"
  by (auto simp: known_bound_iff)

section \<open>@{const RSS} as a claim family\<close>

text \<open>The composition.  It is PARAMETRIC in the two atomic suppliers and the heard-of region,
  because they are the only places @{const RSS} reads the trace's CONTENT: @{term CP} represents
  the @{const Pred} clause (settled or in the batch), @{term CB} the bare batch presence that the
  anti-join and the two negated temporal clauses consult, and @{term RE} the heard-of prefix.
  Everything above the atoms is the claim algebra: relocation to the merged columns, intersection,
  union, the exact cylinder, and the six windows.\<close>

lemma nclaim_slice_Nil [simp]: "nclaim_slice zs [] = {}"
  by (auto simp: nclaim_slice_def)

primrec claim_RSS ::
  "(Formula.name \<Rightarrow> Formula.trm list \<Rightarrow> (asel \<times> region) list)
   \<Rightarrow> (Formula.name \<Rightarrow> Formula.trm list \<Rightarrow> (asel \<times> region) list)
   \<Rightarrow> region \<Rightarrow> nat \<Rightarrow> (Formula.name \<times> event_data list) rtrace \<Rightarrow> tra
   \<Rightarrow> (asel \<times> region) list" where
  "claim_RSS CP CB RE N \<pi> (Pred r ts) = CP r ts"
| "claim_RSS CP CB RE N \<pi> (ExtendEq \<alpha> x t) =
     claim_relo (fv_tra \<alpha>) (fv_tra (ExtendEq \<alpha> x t)) (claim_RSS CP CB RE N \<pi> \<alpha>)"
| "claim_RSS CP CB RE N \<pi> (FilterEq \<alpha> n t1 t2) =
     claim_relo (fv_tra \<alpha>) (fv_tra (FilterEq \<alpha> n t1 t2)) (claim_RSS CP CB RE N \<pi> \<alpha>)"
| "claim_RSS CP CB RE N \<pi> (Equality t1 t2) = [(AAny, RE)]"
| "claim_RSS CP CB RE N \<pi> (Union \<alpha> \<beta>) =
     A.claim_inter
       (claim_relo (fv_tra \<alpha>) (fv_tra (Union \<alpha> \<beta>)) (claim_RSS CP CB RE N \<pi> \<alpha>))
       (claim_relo (fv_tra \<beta>) (fv_tra (Union \<alpha> \<beta>)) (claim_RSS CP CB RE N \<pi> \<beta>))"
| "claim_RSS CP CB RE N \<pi> (Join \<alpha> \<beta>) =
     A.claim_inter
       (claim_relo (fv_tra \<alpha>) (fv_tra (Join \<alpha> \<beta>)) (claim_RSS CP CB RE N \<pi> \<alpha>))
       (claim_relo (fv_tra \<beta>) (fv_tra (Join \<alpha> \<beta>)) (claim_RSS CP CB RE N \<pi> \<beta>))"
| "claim_RSS CP CB RE N \<pi> (AntiJoin \<alpha> \<beta>) =
     A.claim_union
       (A.claim_inter
         (claim_relo (fv_tra \<alpha>) (fv_tra (AntiJoin \<alpha> \<beta>)) (claim_RSS CP CB RE N \<pi> \<alpha>))
         (claim_relo (fv_tra \<beta>) (fv_tra (AntiJoin \<alpha> \<beta>)) (claim_RSS CP CB RE N \<pi> \<beta>)))
       (case \<beta> of Pred r ts \<Rightarrow>
          claim_relo (fv_tra (Pred r ts)) (fv_tra (AntiJoin \<alpha> \<beta>)) (CB r ts) | _ \<Rightarrow> [])"
| "claim_RSS CP CB RE N \<pi> (Exists \<alpha>) = acyl_exact N (fv_tra \<alpha>) (claim_RSS CP CB RE N \<pi> \<alpha>)"
| "claim_RSS CP CB RE N \<pi> (Next I \<beta>) = claim_next N \<pi> (claim_RSS CP CB RE N \<pi> \<beta>)"
| "claim_RSS CP CB RE N \<pi> (Prev I \<beta>) = claim_prev N \<pi> (claim_RSS CP CB RE N \<pi> \<beta>)"
| "claim_RSS CP CB RE N \<pi> (Since \<alpha> I \<beta>) =
     claim_since N \<pi> I
       (claim_relo (fv_tra \<alpha>) (fv_tra (Since \<alpha> I \<beta>)) (claim_RSS CP CB RE N \<pi> \<alpha>))
       (claim_relo (fv_tra \<beta>) (fv_tra (Since \<alpha> I \<beta>)) (claim_RSS CP CB RE N \<pi> \<beta>))"
| "claim_RSS CP CB RE N \<pi> (Until \<alpha> I \<beta>) =
     claim_until N \<pi> I
       (claim_relo (fv_tra \<alpha>) (fv_tra (Until \<alpha> I \<beta>)) (claim_RSS CP CB RE N \<pi> \<alpha>))
       (claim_relo (fv_tra \<beta>) (fv_tra (Until \<alpha> I \<beta>)) (claim_RSS CP CB RE N \<pi> \<beta>))"
| "claim_RSS CP CB RE N \<pi> (NegSince \<alpha> I \<beta>) =
     A.claim_union
       (claim_since N \<pi> I
         (claim_relo (fv_tra \<alpha>) (fv_tra (NegSince \<alpha> I \<beta>)) (claim_RSS CP CB RE N \<pi> \<alpha>))
         (claim_relo (fv_tra \<beta>) (fv_tra (NegSince \<alpha> I \<beta>)) (claim_RSS CP CB RE N \<pi> \<beta>)))
       (case \<alpha> of Pred r ts \<Rightarrow>
          claim_wit_since N \<pi> I
            (claim_relo (fv_tra (Pred r ts)) (fv_tra (NegSince \<alpha> I \<beta>)) (CB r ts)) | _ \<Rightarrow> [])"
| "claim_RSS CP CB RE N \<pi> (NegUntil \<alpha> I \<beta>) =
     A.claim_union
       (claim_until N \<pi> I
         (claim_relo (fv_tra \<alpha>) (fv_tra (NegUntil \<alpha> I \<beta>)) (claim_RSS CP CB RE N \<pi> \<alpha>))
         (claim_relo (fv_tra \<beta>) (fv_tra (NegUntil \<alpha> I \<beta>)) (claim_RSS CP CB RE N \<pi> \<beta>)))
       (case \<alpha> of Pred r ts \<Rightarrow>
          claim_wit_until N \<pi> I
            (claim_relo (fv_tra (Pred r ts)) (fv_tra (NegUntil \<alpha> I \<beta>)) (CB r ts)) | _ \<Rightarrow> [])"

lemma claim_RSS_bounded:
  assumes CPb: "\<And>r ts. \<forall>tm \<in> set ts. Formula.is_Const tm \<or> Formula.is_Var tm \<Longrightarrow>
                  bclaim N (CP r ts)"
      and CBb: "\<And>r ts. \<forall>tm \<in> set ts. Formula.is_Const tm \<or> Formula.is_Var tm \<Longrightarrow>
                  bclaim N (CB r ts)"
      and REb: "rdenot RE \<subseteq> {0 ..< N}"
      and wf: "wf_tra \<alpha>"
  shows "bclaim N (claim_RSS CP CB RE N \<pi> \<alpha>)"
  using wf
proof (induct \<alpha>)
  case (Pred r ts)
  have c: "\<forall>tm \<in> set ts. Formula.is_Const tm \<or> Formula.is_Var tm" using Pred.prems by simp
  show ?case using CPb[OF c] by simp
next
  case (ExtendEq \<alpha> x t)
  have wa: "wf_tra \<alpha>" using ExtendEq.prems by simp
  show ?case by (simp add: bclaim_relo[OF ExtendEq.hyps[OF wa]])
next
  case (FilterEq \<alpha> n t1 t2)
  have wa: "wf_tra \<alpha>" using FilterEq.prems by simp
  show ?case by (simp add: bclaim_relo[OF FilterEq.hyps[OF wa]])
next
  case (Equality t1 t2) show ?case using REb by (simp add: bclaim_def)
next
  case (Union \<alpha> \<beta>)
  have wa: "wf_tra \<alpha>" using Union.prems by simp
  show ?case by (simp add: bclaim_inter1[OF bclaim_relo[OF Union.hyps(1)[OF wa]]])
next
  case (Join \<alpha> \<beta>)
  have wa: "wf_tra \<alpha>" using Join.prems by simp
  show ?case by (simp add: bclaim_inter1[OF bclaim_relo[OF Join.hyps(1)[OF wa]]])
next
  case (AntiJoin \<alpha> \<beta>)
  have wa: "wf_tra \<alpha>" and wb: "wf_tra \<beta>" using AntiJoin.prems by simp_all
  have p2: "bclaim N (case \<beta> of Pred r ts \<Rightarrow>
      claim_relo (fv_tra (Pred r ts)) (fv_tra (AntiJoin \<alpha> \<beta>)) (CB r ts) | _ \<Rightarrow> [])"
  proof (cases \<beta>)
    case (Pred r ts)
    have c: "\<forall>tm \<in> set ts. Formula.is_Const tm \<or> Formula.is_Var tm"
      using wb unfolding Pred by simp
    show ?thesis unfolding Pred by (simp add: bclaim_relo[OF CBb[OF c]])
  qed (auto simp: bclaim_def)
  show ?case
    by (simp add: bclaim_union[OF bclaim_inter1[OF bclaim_relo[OF AntiJoin.hyps(1)[OF wa]]] p2])
next
  case (Exists \<alpha>) show ?case by (simp add: bclaim_acyl_exact)
next
  case (Next I \<beta>) show ?case by (simp add: bclaim_next)
next
  case (Prev I \<beta>) show ?case by (simp add: bclaim_prev)
next
  case (Since \<alpha> I \<beta>) show ?case by (simp add: bclaim_since)
next
  case (Until \<alpha> I \<beta>) show ?case by (simp add: bclaim_until)
next
  case (NegSince \<alpha> I \<beta>)
  have wa: "wf_tra \<alpha>" using NegSince.prems by simp
  have p2: "bclaim N (case \<alpha> of Pred r ts \<Rightarrow>
      claim_wit_since N \<pi> I
        (claim_relo (fv_tra (Pred r ts)) (fv_tra (NegSince \<alpha> I \<beta>)) (CB r ts)) | _ \<Rightarrow> [])"
  proof (cases \<alpha>)
    case (Pred r ts)
    show ?thesis unfolding Pred by (simp add: bclaim_wit_since)
  qed (auto simp: bclaim_def)
  show ?case by (simp add: bclaim_union[OF bclaim_since p2])
next
  case (NegUntil \<alpha> I \<beta>)
  have p2: "bclaim N (case \<alpha> of Pred r ts \<Rightarrow>
      claim_wit_until N \<pi> I
        (claim_relo (fv_tra (Pred r ts)) (fv_tra (NegUntil \<alpha> I \<beta>)) (CB r ts)) | _ \<Rightarrow> [])"
  proof (cases \<alpha>)
    case (Pred r ts)
    show ?thesis unfolding Pred by (simp add: bclaim_wit_until)
  qed (auto simp: bclaim_def)
  show ?case by (simp add: bclaim_union[OF bclaim_until p2])
qed

text \<open>THE COMPOSITION THEOREM, conditioned on the term discipline @{const wf_tra} imposes: the
  atomic hypotheses are demanded only for variable-or-constant term lists, which is exactly where
  a predicate's preimage is a claim.\<close>

theorem claim_RSS_correct:
  assumes CP: "\<And>r ts. \<forall>tm \<in> set ts. Formula.is_Const tm \<or> Formula.is_Var tm \<Longrightarrow>
                  nclaim_slice (fv_tra (Pred r ts)) (CP r ts) = RSS \<pi> (Pred r ts)"
      and CB: "\<And>r ts. \<forall>tm \<in> set ts. Formula.is_Const tm \<or> Formula.is_Var tm \<Longrightarrow>
                  nclaim_slice (fv_tra (Pred r ts)) (CB r ts)
                    = {(v, i). (r, map (eval_trm v) ts) \<in> r\<Gamma> \<pi> i}"
      and RE: "rdenot RE = {i. known \<pi> i}"
      and CPb: "\<And>r ts. \<forall>tm \<in> set ts. Formula.is_Const tm \<or> Formula.is_Var tm \<Longrightarrow>
                  bclaim N (CP r ts)"
      and CBb: "\<And>r ts. \<forall>tm \<in> set ts. Formula.is_Const tm \<or> Formula.is_Var tm \<Longrightarrow>
                  bclaim N (CB r ts)"
      and NL: "rlength \<pi> \<le> N"
      and wf: "wf_tra \<alpha>"
  shows "nclaim_slice (fv_tra \<alpha>) (claim_RSS CP CB RE N \<pi> \<alpha>) = RSS \<pi> \<alpha>"
proof -
  have REb: "rdenot RE \<subseteq> {0 ..< N}" using RE known_rlength NL by fastforce
  have BND: "\<And>\<beta>. wf_tra \<beta> \<Longrightarrow> bclaim N (claim_RSS CP CB RE N \<pi> \<beta>)"
    by (rule claim_RSS_bounded[OF CPb CBb REb])
  have dN: "\<And>i. r\<tau> \<pi> i \<noteq> None \<Longrightarrow> i < N" using NL r\<tau>_rlength by fastforce
  show ?thesis
    using wf
  proof (induct \<alpha>)
    case (Pred r ts)
    have c: "\<forall>tm \<in> set ts. Formula.is_Const tm \<or> Formula.is_Var tm" using Pred.prems by simp
    show ?case using CP[OF c] by simp
  next
    case (ExtendEq \<alpha> x t)
    have wa: "wf_tra \<alpha>" using ExtendEq.prems by simp
    have sub: "set (fv_tra \<alpha>) \<subseteq> set (fv_tra (ExtendEq \<alpha> x t))" by (auto simp: fv_tra_def)
    show ?case
      by (simp del: fv_tra_simps add: nclaim_slice_relo[OF sub distinct_fv_tra distinct_fv_tra]
            ExtendEq.hyps[OF wa])
  next
    case (FilterEq \<alpha> n t1 t2)
    have wa: "wf_tra \<alpha>" using FilterEq.prems by simp
    have sub: "set (fv_tra \<alpha>) \<subseteq> set (fv_tra (FilterEq \<alpha> n t1 t2))" by (auto simp: fv_tra_def)
    show ?case
      by (simp del: fv_tra_simps add: nclaim_slice_relo[OF sub distinct_fv_tra distinct_fv_tra]
            FilterEq.hyps[OF wa])
  next
    case (Equality t1 t2)
    have "nclaim_slice (fv_tra (Equality t1 t2)) [(AAny, RE)] = {(v, i). i \<in> rdenot RE}"
      by (auto simp: nclaim_slice_def A.claimd_def)
    thus ?case by (simp add: RE)
  next
    case (Union \<alpha> \<beta>)
    have wa: "wf_tra \<alpha>" and wb: "wf_tra \<beta>" using Union.prems by simp_all
    have s1: "set (fv_tra \<alpha>) \<subseteq> set (fv_tra (Union \<alpha> \<beta>))"
      and s2: "set (fv_tra \<beta>) \<subseteq> set (fv_tra (Union \<alpha> \<beta>))" by (auto simp: fv_tra_def)
    show ?case
      by (simp del: fv_tra_simps add: nclaim_slice_inter
            nclaim_slice_relo[OF s1 distinct_fv_tra distinct_fv_tra]
            nclaim_slice_relo[OF s2 distinct_fv_tra distinct_fv_tra]
            Union.hyps(1)[OF wa] Union.hyps(2)[OF wb])
  next
    case (Join \<alpha> \<beta>)
    have wa: "wf_tra \<alpha>" and wb: "wf_tra \<beta>" using Join.prems by simp_all
    have s1: "set (fv_tra \<alpha>) \<subseteq> set (fv_tra (Join \<alpha> \<beta>))"
      and s2: "set (fv_tra \<beta>) \<subseteq> set (fv_tra (Join \<alpha> \<beta>))" by (auto simp: fv_tra_def)
    show ?case
      by (simp del: fv_tra_simps add: nclaim_slice_inter
            nclaim_slice_relo[OF s1 distinct_fv_tra distinct_fv_tra]
            nclaim_slice_relo[OF s2 distinct_fv_tra distinct_fv_tra]
            Join.hyps(1)[OF wa] Join.hyps(2)[OF wb])
  next
    case (AntiJoin \<alpha> \<beta>)
    have wa: "wf_tra \<alpha>" and wb: "wf_tra \<beta>" using AntiJoin.prems by simp_all
    have s1: "set (fv_tra \<alpha>) \<subseteq> set (fv_tra (AntiJoin \<alpha> \<beta>))"
      and s2: "set (fv_tra \<beta>) \<subseteq> set (fv_tra (AntiJoin \<alpha> \<beta>))" by (auto simp: fv_tra_def)
    have p2: "nclaim_slice (fv_tra (AntiJoin \<alpha> \<beta>))
        (case \<beta> of Pred r ts \<Rightarrow>
           claim_relo (fv_tra (Pred r ts)) (fv_tra (AntiJoin \<alpha> \<beta>)) (CB r ts) | _ \<Rightarrow> [])
        = (case \<beta> of Pred r ts \<Rightarrow> {(v, i). (r, map (eval_trm v) ts) \<in> r\<Gamma> \<pi> i} | _ \<Rightarrow> {})"
    proof (cases \<beta>)
      case (Pred r ts)
      have c: "\<forall>tm \<in> set ts. Formula.is_Const tm \<or> Formula.is_Var tm"
        using wb unfolding Pred by simp
      have sb: "set (fv_tra (Pred r ts)) \<subseteq> set (fv_tra (AntiJoin \<alpha> (Pred r ts)))"
        using s2 unfolding Pred by simp
      show ?thesis unfolding Pred
        using CB[OF c]
        by (simp del: fv_tra_simps
              add: nclaim_slice_relo[OF sb distinct_fv_tra distinct_fv_tra])
    qed auto
    show ?case
      by (simp del: fv_tra_simps add: nclaim_slice_union nclaim_slice_inter
            nclaim_slice_relo[OF s1 distinct_fv_tra distinct_fv_tra]
            nclaim_slice_relo[OF s2 distinct_fv_tra distinct_fv_tra]
            AntiJoin.hyps(1)[OF wa] AntiJoin.hyps(2)[OF wb] p2)
  next
    case (Exists \<alpha>)
    have wa: "wf_tra \<alpha>" using Exists.prems by simp
    have "nclaim_slice (fv_tra (Exists \<alpha>))
            (acyl_exact N (fv_tra \<alpha>) (claim_RSS CP CB RE N \<pi> \<alpha>))
            = {(v, i). \<forall>z. (case_nat (Some z) v, i)
                 \<in> nclaim_slice (fv_tra \<alpha>) (claim_RSS CP CB RE N \<pi> \<alpha>)}"
      using BND[OF wa] unfolding bclaim_def by (rule acyl_exact_correct)
    thus ?case by (simp add: Exists.hyps[OF wa])
  next
    case (Next I \<beta>)
    have wb: "wf_tra \<beta>" using Next.prems by simp
    have fveq: "fv_tra (Next I \<beta>) = fv_tra \<beta>" by (simp add: fv_tra_def)
    have "nclaim_slice (fv_tra (Next I \<beta>)) (claim_RSS CP CB RE N \<pi> (Next I \<beta>))
            = {(v, i). i < N \<and> r\<tau> \<pi> i \<noteq> None \<and> r\<tau> \<pi> (Suc i) \<noteq> None \<and> (v, Suc i) \<in> RSS \<pi> \<beta>}"
      by (simp del: fv_tra_simps add: nclaim_slice_next fveq Next.hyps[OF wb])
    also have "... = RSS \<pi> (Next I \<beta>)" using dN by auto
    finally show ?case .
  next
    case (Prev I \<beta>)
    have wb: "wf_tra \<beta>" using Prev.prems by simp
    have fveq: "fv_tra (Prev I \<beta>) = fv_tra \<beta>" by (simp add: fv_tra_def)
    have "nclaim_slice (fv_tra (Prev I \<beta>)) (claim_RSS CP CB RE N \<pi> (Prev I \<beta>))
            = {(v, i). i < N \<and> r\<tau> \<pi> i \<noteq> None \<and>
                (\<forall>j. i = Suc j \<longrightarrow> r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> RSS \<pi> \<beta>)}"
      by (simp del: fv_tra_simps add: nclaim_slice_prev fveq Prev.hyps[OF wb])
    also have "... = RSS \<pi> (Prev I \<beta>)" using dN by auto
    finally show ?case .
  next
    case (Since \<alpha> I \<beta>)
    have wa: "wf_tra \<alpha>" and wb: "wf_tra \<beta>" using Since.prems by simp_all
    have s1: "set (fv_tra \<alpha>) \<subseteq> set (fv_tra (Since \<alpha> I \<beta>))"
      and s2: "set (fv_tra \<beta>) \<subseteq> set (fv_tra (Since \<alpha> I \<beta>))" by (auto simp: fv_tra_def)
    have "nclaim_slice (fv_tra (Since \<alpha> I \<beta>)) (claim_RSS CP CB RE N \<pi> (Since \<alpha> I \<beta>))
            = {(v, i). i < N \<and> r\<tau> \<pi> i \<noteq> None \<and>
                (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> RSS \<pi> \<beta> \<and>
                   (\<forall>k \<in> {j <.. i}. (v, k) \<in> RSS \<pi> \<alpha>))}"
      by (simp del: fv_tra_simps add: nclaim_slice_since
            nclaim_slice_relo[OF s1 distinct_fv_tra distinct_fv_tra]
            nclaim_slice_relo[OF s2 distinct_fv_tra distinct_fv_tra]
            Since.hyps(1)[OF wa] Since.hyps(2)[OF wb])
    also have "... = RSS \<pi> (Since \<alpha> I \<beta>)" using dN by auto
    finally show ?case .
  next
    case (Until \<alpha> I \<beta>)
    have wa: "wf_tra \<alpha>" and wb: "wf_tra \<beta>" using Until.prems by simp_all
    have s1: "set (fv_tra \<alpha>) \<subseteq> set (fv_tra (Until \<alpha> I \<beta>))"
      and s2: "set (fv_tra \<beta>) \<subseteq> set (fv_tra (Until \<alpha> I \<beta>))" by (auto simp: fv_tra_def)
    have "nclaim_slice (fv_tra (Until \<alpha> I \<beta>)) (claim_RSS CP CB RE N \<pi> (Until \<alpha> I \<beta>))
            = {(v, i). i < N \<and> r\<tau> \<pi> i \<noteq> None \<and>
                (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> RSS \<pi> \<beta> \<and>
                   (\<forall>k \<in> {i ..< j}. (v, k) \<in> RSS \<pi> \<alpha>))}"
      by (simp del: fv_tra_simps add: nclaim_slice_until
            nclaim_slice_relo[OF s1 distinct_fv_tra distinct_fv_tra]
            nclaim_slice_relo[OF s2 distinct_fv_tra distinct_fv_tra]
            Until.hyps(1)[OF wa] Until.hyps(2)[OF wb])
    also have "... = RSS \<pi> (Until \<alpha> I \<beta>)" using dN by auto
    finally show ?case .
  next
    case (NegSince \<alpha> I \<beta>)
    have wa: "wf_tra \<alpha>" and wb: "wf_tra \<beta>" using NegSince.prems by simp_all
    have s1: "set (fv_tra \<alpha>) \<subseteq> set (fv_tra (NegSince \<alpha> I \<beta>))"
      and s2: "set (fv_tra \<beta>) \<subseteq> set (fv_tra (NegSince \<alpha> I \<beta>))" by (auto simp: fv_tra_def)
    have p1: "nclaim_slice (fv_tra (NegSince \<alpha> I \<beta>)) (claim_since N \<pi> I
        (claim_relo (fv_tra \<alpha>) (fv_tra (NegSince \<alpha> I \<beta>)) (claim_RSS CP CB RE N \<pi> \<alpha>))
        (claim_relo (fv_tra \<beta>) (fv_tra (NegSince \<alpha> I \<beta>)) (claim_RSS CP CB RE N \<pi> \<beta>)))
        = {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
            (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> RSS \<pi> \<beta> \<and>
               (\<forall>k \<in> {j <.. i}. (v, k) \<in> RSS \<pi> \<alpha>))}"
    proof -
      have "nclaim_slice (fv_tra (NegSince \<alpha> I \<beta>)) (claim_since N \<pi> I
          (claim_relo (fv_tra \<alpha>) (fv_tra (NegSince \<alpha> I \<beta>)) (claim_RSS CP CB RE N \<pi> \<alpha>))
          (claim_relo (fv_tra \<beta>) (fv_tra (NegSince \<alpha> I \<beta>)) (claim_RSS CP CB RE N \<pi> \<beta>)))
          = {(v, i). i < N \<and> r\<tau> \<pi> i \<noteq> None \<and>
              (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> RSS \<pi> \<beta> \<and>
                 (\<forall>k \<in> {j <.. i}. (v, k) \<in> RSS \<pi> \<alpha>))}"
        by (simp del: fv_tra_simps add: nclaim_slice_since
              nclaim_slice_relo[OF s1 distinct_fv_tra distinct_fv_tra]
              nclaim_slice_relo[OF s2 distinct_fv_tra distinct_fv_tra]
              NegSince.hyps(1)[OF wa] NegSince.hyps(2)[OF wb])
      also have "... = {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
            (\<forall>j \<in> nreach_past \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> RSS \<pi> \<beta> \<and>
               (\<forall>k \<in> {j <.. i}. (v, k) \<in> RSS \<pi> \<alpha>))}" using dN by auto
      finally show ?thesis .
    qed
    have p2: "nclaim_slice (fv_tra (NegSince \<alpha> I \<beta>))
        (case \<alpha> of Pred r ts \<Rightarrow>
           claim_wit_since N \<pi> I
             (claim_relo (fv_tra (Pred r ts)) (fv_tra (NegSince \<alpha> I \<beta>)) (CB r ts)) | _ \<Rightarrow> [])
        = (case \<alpha> of Pred r ts \<Rightarrow>
             {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                (\<forall>j \<in> nreach_past \<pi> I i. \<exists>k \<in> {j <.. i}. (r, map (eval_trm v) ts) \<in> r\<Gamma> \<pi> k)}
           | _ \<Rightarrow> {})"
    proof (cases \<alpha>)
      case (Pred r ts)
      have c: "\<forall>tm \<in> set ts. Formula.is_Const tm \<or> Formula.is_Var tm"
        using wa unfolding Pred by simp
      have sb: "set (fv_tra (Pred r ts)) \<subseteq> set (fv_tra (NegSince \<alpha> I \<beta>))"
        using s1 unfolding Pred by simp
      have "nclaim_slice (fv_tra (NegSince \<alpha> I \<beta>)) (claim_wit_since N \<pi> I
          (claim_relo (fv_tra (Pred r ts)) (fv_tra (NegSince \<alpha> I \<beta>)) (CB r ts)))
          = {(v, i). i < N \<and> r\<tau> \<pi> i \<noteq> None \<and>
              (\<forall>j \<in> nreach_past \<pi> I i. \<exists>k \<in> {j <.. i}. (r, map (eval_trm v) ts) \<in> r\<Gamma> \<pi> k)}"
        using CB[OF c]
        by (simp del: fv_tra_simps add: nclaim_slice_wit_since
              nclaim_slice_relo[OF sb distinct_fv_tra distinct_fv_tra])
      also have "... = {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
              (\<forall>j \<in> nreach_past \<pi> I i. \<exists>k \<in> {j <.. i}. (r, map (eval_trm v) ts) \<in> r\<Gamma> \<pi> k)}"
        using dN by auto
      finally show ?thesis unfolding Pred by simp
    qed auto
    show ?case by (simp del: fv_tra_simps add: nclaim_slice_union p1 p2)
  next
    case (NegUntil \<alpha> I \<beta>)
    have wa: "wf_tra \<alpha>" and wb: "wf_tra \<beta>" using NegUntil.prems by simp_all
    have s1: "set (fv_tra \<alpha>) \<subseteq> set (fv_tra (NegUntil \<alpha> I \<beta>))"
      and s2: "set (fv_tra \<beta>) \<subseteq> set (fv_tra (NegUntil \<alpha> I \<beta>))" by (auto simp: fv_tra_def)
    have p1: "nclaim_slice (fv_tra (NegUntil \<alpha> I \<beta>)) (claim_until N \<pi> I
        (claim_relo (fv_tra \<alpha>) (fv_tra (NegUntil \<alpha> I \<beta>)) (claim_RSS CP CB RE N \<pi> \<alpha>))
        (claim_relo (fv_tra \<beta>) (fv_tra (NegUntil \<alpha> I \<beta>)) (claim_RSS CP CB RE N \<pi> \<beta>)))
        = {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
            (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> RSS \<pi> \<beta> \<and>
               (\<forall>k \<in> {i ..< j}. (v, k) \<in> RSS \<pi> \<alpha>))}"
    proof -
      have "nclaim_slice (fv_tra (NegUntil \<alpha> I \<beta>)) (claim_until N \<pi> I
          (claim_relo (fv_tra \<alpha>) (fv_tra (NegUntil \<alpha> I \<beta>)) (claim_RSS CP CB RE N \<pi> \<alpha>))
          (claim_relo (fv_tra \<beta>) (fv_tra (NegUntil \<alpha> I \<beta>)) (claim_RSS CP CB RE N \<pi> \<beta>)))
          = {(v, i). i < N \<and> r\<tau> \<pi> i \<noteq> None \<and>
              (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> RSS \<pi> \<beta> \<and>
                 (\<forall>k \<in> {i ..< j}. (v, k) \<in> RSS \<pi> \<alpha>))}"
        by (simp del: fv_tra_simps add: nclaim_slice_until
              nclaim_slice_relo[OF s1 distinct_fv_tra distinct_fv_tra]
              nclaim_slice_relo[OF s2 distinct_fv_tra distinct_fv_tra]
              NegUntil.hyps(1)[OF wa] NegUntil.hyps(2)[OF wb])
      also have "... = {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
            (\<forall>j \<in> nreach \<pi> I i. r\<tau> \<pi> j \<noteq> None \<and> (v, j) \<in> RSS \<pi> \<beta> \<and>
               (\<forall>k \<in> {i ..< j}. (v, k) \<in> RSS \<pi> \<alpha>))}" using dN by auto
      finally show ?thesis .
    qed
    have p2: "nclaim_slice (fv_tra (NegUntil \<alpha> I \<beta>))
        (case \<alpha> of Pred r ts \<Rightarrow>
           claim_wit_until N \<pi> I
             (claim_relo (fv_tra (Pred r ts)) (fv_tra (NegUntil \<alpha> I \<beta>)) (CB r ts)) | _ \<Rightarrow> [])
        = (case \<alpha> of Pred r ts \<Rightarrow>
             {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
                (\<forall>j \<in> nreach \<pi> I i. \<exists>k \<in> {i ..< j}. (r, map (eval_trm v) ts) \<in> r\<Gamma> \<pi> k)}
           | _ \<Rightarrow> {})"
    proof (cases \<alpha>)
      case (Pred r ts)
      have c: "\<forall>tm \<in> set ts. Formula.is_Const tm \<or> Formula.is_Var tm"
        using wa unfolding Pred by simp
      have sb: "set (fv_tra (Pred r ts)) \<subseteq> set (fv_tra (NegUntil \<alpha> I \<beta>))"
        using s1 unfolding Pred by simp
      have "nclaim_slice (fv_tra (NegUntil \<alpha> I \<beta>)) (claim_wit_until N \<pi> I
          (claim_relo (fv_tra (Pred r ts)) (fv_tra (NegUntil \<alpha> I \<beta>)) (CB r ts)))
          = {(v, i). i < N \<and> r\<tau> \<pi> i \<noteq> None \<and>
              (\<forall>j \<in> nreach \<pi> I i. \<exists>k \<in> {i ..< j}. (r, map (eval_trm v) ts) \<in> r\<Gamma> \<pi> k)}"
        using CB[OF c]
        by (simp del: fv_tra_simps add: nclaim_slice_wit_until
              nclaim_slice_relo[OF sb distinct_fv_tra distinct_fv_tra])
      also have "... = {(v, i). r\<tau> \<pi> i \<noteq> None \<and>
              (\<forall>j \<in> nreach \<pi> I i. \<exists>k \<in> {i ..< j}. (r, map (eval_trm v) ts) \<in> r\<Gamma> \<pi> k)}"
        using dN by auto
      finally show ?thesis unfolding Pred by simp
    qed auto
    show ?case by (simp del: fv_tra_simps add: nclaim_slice_union p1 p2)
  qed
qed

corollary claim_RSS_family:
  assumes "\<And>r ts. \<forall>tm \<in> set ts. Formula.is_Const tm \<or> Formula.is_Var tm \<Longrightarrow>
             nclaim_slice (fv_tra (Pred r ts)) (CP r ts) = RSS \<pi> (Pred r ts)"
      and "\<And>r ts. \<forall>tm \<in> set ts. Formula.is_Const tm \<or> Formula.is_Var tm \<Longrightarrow>
             nclaim_slice (fv_tra (Pred r ts)) (CB r ts)
               = {(v, i). (r, map (eval_trm v) ts) \<in> r\<Gamma> \<pi> i}"
      and "rdenot RE = {i. known \<pi> i}"
      and "\<And>r ts. \<forall>tm \<in> set ts. Formula.is_Const tm \<or> Formula.is_Var tm \<Longrightarrow>
             bclaim N (CP r ts)"
      and "\<And>r ts. \<forall>tm \<in> set ts. Formula.is_Const tm \<or> Formula.is_Var tm \<Longrightarrow>
             bclaim N (CB r ts)"
      and "rlength \<pi> \<le> N"
      and "wf_tra \<alpha>"
  shows "claim_family (claim_RSS CP CB RE N \<pi>) \<alpha> = RSS \<pi> \<alpha>"
  unfolding claim_family_def using claim_RSS_correct[OF assms] by simp

section \<open>The discharge: monitor traces satisfy the atomic hypotheses\<close>

text \<open>For a trace whose settled set is an input claim and whose batches are finite, all three
  parameters are BUILT rather than assumed: the @{const Pred} reading is the preimage of the
  input claim joined with the batch claim, the batch reading is the preimage of the batch claim
  alone, and the heard-of region is the prefix at @{const known_bound}.  This turns the
  parametric composition into a statement about the trace's finite presentation.\<close>

theorem claim_RSS_discharged:
  assumes ic: "F.claimd ic = rsettled \<pi>"
      and icb: "bclaim N ic"
      and bs: "\<And>i. i < rlength \<pi> \<Longrightarrow> set (bs i) = r\<Gamma> \<pi> i"
      and NL: "rlength \<pi> \<le> N"
      and wf: "wf_tra \<alpha>"
  shows "nclaim_slice (fv_tra \<alpha>)
           (claim_RSS (\<lambda>r ts. pred_slice r ts (F.claim_union ic (gamma_claim bs (rlength \<pi>))))
                      (\<lambda>r ts. pred_slice r ts (gamma_claim bs (rlength \<pi>)))
                      (Region (known_bound \<pi>) []) N \<pi> \<alpha>)
           = RSS \<pi> \<alpha>"
proof (rule claim_RSS_correct[OF _ _ _ _ _ NL wf])
  have g: "F.claimd (gamma_claim bs (rlength \<pi>)) = {(f, j). f \<in> r\<Gamma> \<pi> j}"
    by (rule gamma_claim_correct[OF bs])
  show "rdenot (Region (known_bound \<pi>) []) = {i. known \<pi> i}" by (rule known_region)
  show "nclaim_slice (fv_tra (Pred r ts))
          (pred_slice r ts (F.claim_union ic (gamma_claim bs (rlength \<pi>))))
          = RSS \<pi> (Pred r ts)"
    if c: "\<forall>tm \<in> set ts. Formula.is_Const tm \<or> Formula.is_Var tm" for r ts
  proof -
    have "nclaim_slice (fv_tra (Pred r ts))
            (pred_slice r ts (F.claim_union ic (gamma_claim bs (rlength \<pi>))))
            = {(v, i). ((r, map (eval_trm v) ts), i)
                 \<in> F.claimd (F.claim_union ic (gamma_claim bs (rlength \<pi>)))}"
      by (rule pred_slice_correct[OF c])
    also have "... = RSS \<pi> (Pred r ts)"
      unfolding F.claim_union_correct ic g by auto
    finally show ?thesis .
  qed
  show "nclaim_slice (fv_tra (Pred r ts)) (pred_slice r ts (gamma_claim bs (rlength \<pi>)))
          = {(v, i). (r, map (eval_trm v) ts) \<in> r\<Gamma> \<pi> i}"
    if c: "\<forall>tm \<in> set ts. Formula.is_Const tm \<or> Formula.is_Var tm" for r ts
  proof -
    have "nclaim_slice (fv_tra (Pred r ts)) (pred_slice r ts (gamma_claim bs (rlength \<pi>)))
            = {(v, i). ((r, map (eval_trm v) ts), i) \<in> F.claimd (gamma_claim bs (rlength \<pi>))}"
      by (rule pred_slice_correct[OF c])
    also have "... = {(v, i). (r, map (eval_trm v) ts) \<in> r\<Gamma> \<pi> i}"
      unfolding g by auto
    finally show ?thesis .
  qed
  show "bclaim N (pred_slice r ts (F.claim_union ic (gamma_claim bs (rlength \<pi>))))" for r ts
    by (rule bclaim_pred_slice[OF F.bclaim_claim_union[OF icb bclaim_gamma_claim[OF NL]]])
  show "bclaim N (pred_slice r ts (gamma_claim bs (rlength \<pi>)))" for r ts
    by (rule bclaim_pred_slice[OF bclaim_gamma_claim[OF NL]])
qed

section \<open>The finite input protocol\<close>

text \<open>@{const rpin.Adv} carries a SET of settled pairs, which no wire can.  The finite protocol
  speaks @{term cpin}: the same fact and timestamp tokens, and an advance token carrying an INPUT
  CLAIM whose denotation is the settled set it announces.  The erasure @{term pin_of} maps it to
  the spec-level token, so every spec-level notion applies verbatim, and a finite PRESENTATION
  (the accumulated input claim and the per-time-point batch lists) is maintained alongside the
  trace: its denotations are exactly @{const rsettled} and @{const r\<Gamma>} at every step.  Through
  @{thm [source] claim_RSS_discharged} that hands every reachable trace its computed
  @{const RSS}.\<close>

datatype cpin =
    CVal Formula.name tp "event_data list"
  | CAdv "(fsel \<times> region) list"
  | CTS tp ts

primrec pin_of :: "cpin \<Rightarrow> event_data rpin" where
  "pin_of (CVal p i v) = rpin.Val p i v"
| "pin_of (CAdv c) = rpin.Adv (F.claimd c)"
| "pin_of (CTS i t) = rpin.TS i t"

type_synonym presentation =
  "(fsel \<times> region) list \<times> (nat \<Rightarrow> (Formula.name \<times> event_data list) list)"

fun pres_step :: "cpin \<Rightarrow> presentation \<Rightarrow> presentation" where
  "pres_step (CVal p i v) P = (fst P, (snd P)(i := (p, v) # snd P i))"
| "pres_step (CAdv c) P = (F.claim_union (fst P) c, snd P)"
| "pres_step (CTS i t) P = P"

fun pres_run :: "cpin list \<Rightarrow> presentation \<Rightarrow> presentation" where
  "pres_run [] P = P"
| "pres_run (m # ms) P = pres_run ms (pres_step m P)"

definition presents :: "presentation \<Rightarrow> (Formula.name \<times> event_data list) rtrace \<Rightarrow> bool" where
  "presents P \<pi> \<longleftrightarrow> F.claimd (fst P) = rsettled \<pi> \<and> (\<forall>i. set (snd P i) = r\<Gamma> \<pi> i)"

lemma rsettled_rempty [simp]: "rsettled rempty = {}"
  by transfer simp

lemma r\<Gamma>_rempty [simp]: "r\<Gamma> rempty i = {}"
  by transfer simp

lemma presents_empty: "presents ([], \<lambda>_. []) rempty"
  by (simp add: presents_def)

lemma presents_step:
  assumes p: "presents P \<pi>" and ext: "extend_rt (pin_of m) \<pi> = Some \<pi>'"
  shows "presents (pres_step m P) \<pi>'"
proof (cases m)
  case (CVal q i v)
  have ext': "extend_rt (rpin.Val q i v) \<pi> = Some \<pi>'" using ext unfolding CVal by simp
  note f = extend_rt_Val_facts[OF ext']
  have "set (((snd P)(i := (q, v) # snd P i)) j) = r\<Gamma> \<pi>' j" for j
    using p unfolding presents_def by (simp add: f(1))
  thus ?thesis using p unfolding CVal presents_def by (simp add: f(3))
next
  case (CAdv c)
  have ext': "extend_rt (rpin.Adv (F.claimd c)) \<pi> = Some \<pi>'" using ext unfolding CAdv by simp
  note f = extend_rt_Adv_facts[OF ext']
  show ?thesis using p unfolding CAdv presents_def
    by (simp add: f(1) f(4) F.claim_union_correct)
next
  case (CTS i t)
  have ext': "extend_rt (rpin.TS i t) \<pi> = Some \<pi>'" using ext unfolding CTS by simp
  note f = extend_rt_TS_facts[OF ext']
  show ?thesis using p unfolding CTS presents_def by (simp add: f(2) f(3))
qed

lemma presents_run:
  assumes "presents P \<pi>" and "extend_rts (map pin_of ms) \<pi> = Some \<pi>'"
  shows "presents (pres_run ms P) \<pi>'"
  using assms
proof (induct ms arbitrary: P \<pi>)
  case Nil thus ?case by simp
next
  case (Cons m ms)
  from Cons.prems(2) obtain \<pi>1 where e1: "extend_rt (pin_of m) \<pi> = Some \<pi>1"
    and es: "extend_rts (map pin_of ms) \<pi>1 = Some \<pi>'"
    by (auto split: option.splits)
  show ?case using Cons.hyps[OF presents_step[OF Cons.prems(1) e1] es] by simp
qed

text \<open>THE REACHABILITY CAPSTONE of the input side: after any finite-protocol run from the empty
  trace, the maintained presentation computes @{const RSS} of the reached trace at every
  well-formed formula.  The only residual obligation on the sender is the syntactic window bound
  on its advance claims, since a semantically bounded claim may still carry an empty stripe with
  a stray region.\<close>

theorem reachable_RSS_computed:
  assumes run: "extend_rts (map pin_of ms) rempty = Some \<pi>"
      and P: "pres_run ms ([], \<lambda>_. []) = (ic, bs)"
      and icb: "bclaim N ic"
      and NL: "rlength \<pi> \<le> N"
      and wf: "wf_tra \<alpha>"
  shows "nclaim_slice (fv_tra \<alpha>)
           (claim_RSS (\<lambda>r ts. pred_slice r ts (F.claim_union ic (gamma_claim bs (rlength \<pi>))))
                      (\<lambda>r ts. pred_slice r ts (gamma_claim bs (rlength \<pi>)))
                      (Region (known_bound \<pi>) []) N \<pi> \<alpha>)
         = RSS \<pi> \<alpha>"
proof -
  have pr: "presents (ic, bs) \<pi>"
    using presents_run[OF presents_empty run] P by simp
  have icd: "F.claimd ic = rsettled \<pi>"
    and bsd: "\<And>i. set (bs i) = r\<Gamma> \<pi> i"
    using pr unfolding presents_def by auto
  show ?thesis
    by (rule claim_RSS_discharged[OF icd icb _ NL wf]) (rule bsd)
qed

section \<open>The claim store\<close>

text \<open>The per-node settledness of a monitor run, STORED as claims: one claim per node, compiled
  by @{const claim_RSS} from the run's presentation.  Because @{const ooomon_rt} consults the
  settledness family only at subformulas, pointwise agreement on well-formed formulas transports
  the whole correctness capstone from @{const RSS} to the store, with no separate coherence proof
  for the store.\<close>

lemma ooomon_rt_family_cong:
  assumes ag: "\<And>\<beta>. wf_tra \<beta> \<Longrightarrow> S \<beta> = S' \<beta>"
      and wf: "wf_tra \<alpha>"
  shows "ooomon_rt S \<pi> v i \<alpha> = ooomon_rt S' \<pi> v i \<alpha>"
  using wf
proof (induct \<alpha> arbitrary: v i)
  case (Pred r ts) show ?case by simp
next
  case (ExtendEq \<alpha> x t)
  have wa: "wf_tra \<alpha>" using ExtendEq.prems by simp
  show ?case by (simp add: ExtendEq.hyps[OF wa])
next
  case (FilterEq \<alpha> n t1 t2)
  have wa: "wf_tra \<alpha>" using FilterEq.prems by simp
  show ?case by (simp add: FilterEq.hyps[OF wa])
next
  case (Equality t1 t2) show ?case by simp
next
  case (Union \<alpha> \<beta>)
  have wa: "wf_tra \<alpha>" and wb: "wf_tra \<beta>" using Union.prems by simp_all
  show ?case by (simp add: Union.hyps(1)[OF wa] Union.hyps(2)[OF wb])
next
  case (Join \<alpha> \<beta>)
  have wa: "wf_tra \<alpha>" and wb: "wf_tra \<beta>" using Join.prems by simp_all
  show ?case by (simp add: Join.hyps(1)[OF wa] Join.hyps(2)[OF wb])
next
  case (AntiJoin \<alpha> \<beta>)
  have wa: "wf_tra \<alpha>" and wb: "wf_tra \<beta>" using AntiJoin.prems by simp_all
  show ?case
    by (simp add: AntiJoin.hyps(1)[OF wa] AntiJoin.hyps(2)[OF wb] ag[OF wb])
next
  case (Exists \<alpha>)
  have wa: "wf_tra \<alpha>" using Exists.prems by simp
  show ?case by (simp add: Exists.hyps[OF wa])
next
  case (Next I \<beta>)
  have wb: "wf_tra \<beta>" using Next.prems by simp
  show ?case by (simp add: Next.hyps[OF wb])
next
  case (Prev I \<beta>)
  have wb: "wf_tra \<beta>" using Prev.prems by simp
  show ?case by (simp add: Prev.hyps[OF wb] split: nat.split)
next
  case (Since \<alpha> I \<beta>)
  have wa: "wf_tra \<alpha>" and wb: "wf_tra \<beta>" using Since.prems by simp_all
  show ?case by (simp add: Since.hyps(1)[OF wa] Since.hyps(2)[OF wb])
next
  case (Until \<alpha> I \<beta>)
  have wa: "wf_tra \<alpha>" and wb: "wf_tra \<beta>" using Until.prems by simp_all
  show ?case by (simp add: Until.hyps(1)[OF wa] Until.hyps(2)[OF wb])
next
  case (NegSince \<alpha> I \<beta>)
  have wa: "wf_tra \<alpha>" and wb: "wf_tra \<beta>" using NegSince.prems by simp_all
  show ?case
    by (simp add: NegSince.hyps(1)[OF wa] NegSince.hyps(2)[OF wb] ag[OF wa])
next
  case (NegUntil \<alpha> I \<beta>)
  have wa: "wf_tra \<alpha>" and wb: "wf_tra \<beta>" using NegUntil.prems by simp_all
  show ?case
    by (simp add: NegUntil.hyps(1)[OF wa] NegUntil.hyps(2)[OF wb] ag[OF wa])
qed

definition claim_store ::
  "presentation \<Rightarrow> nat \<Rightarrow> (Formula.name \<times> event_data list) rtrace \<Rightarrow> tra
     \<Rightarrow> (asel \<times> region) list" where
  "claim_store P N \<pi> = claim_RSS
      (\<lambda>r ts. pred_slice r ts (F.claim_union (fst P) (gamma_claim (snd P) (rlength \<pi>))))
      (\<lambda>r ts. pred_slice r ts (gamma_claim (snd P) (rlength \<pi>)))
      (Region (known_bound \<pi>) []) N \<pi>"

theorem claim_store_RSS:
  assumes run: "extend_rts (map pin_of ms) rempty = Some \<pi>"
      and P: "pres_run ms ([], \<lambda>_. []) = (ic, bs)"
      and icb: "bclaim N ic"
      and NL: "rlength \<pi> \<le> N"
      and wf: "wf_tra \<beta>"
  shows "claim_family (claim_store (ic, bs) N \<pi>) \<beta> = RSS \<pi> \<beta>"
  unfolding claim_family_def claim_store_def
  using reachable_RSS_computed[OF run P icb NL wf] by simp

text \<open>THE TRANSPORTED CAPSTONE: on any reachable trace, the monitor semantics at the STORED
  claims is sound and complete against @{const ooosat}, at every well-formed formula.  The
  settledness notion of the run is now a finite object end to end: received as claims, kept as
  claims, and consulted as claims.\<close>

theorem claim_store_sound_complete:
  assumes run: "extend_rts (map pin_of ms) rempty = Some \<pi>"
      and P: "pres_run ms ([], \<lambda>_. []) = (ic, bs)"
      and icb: "bclaim N ic"
      and NL: "rlength \<pi> \<le> N"
      and emb: "rembed \<pi> \<sigma>"
      and wf: "wf_tra \<alpha>"
      and ag: "env_agree (FV_tra \<alpha>) m v"
  shows "ooomon_rt (claim_family (claim_store (ic, bs) N \<pi>)) \<pi> m i \<alpha> \<Longrightarrow> ooosat \<sigma> v i \<alpha>"
    and "ooosat \<sigma> v i \<alpha> \<Longrightarrow> (m, i) \<in> claim_family (claim_store (ic, bs) N \<pi>) \<alpha> \<Longrightarrow>
           ooomon_rt (claim_family (claim_store (ic, bs) N \<pi>)) \<pi> m i \<alpha>"
proof -
  have ags: "\<And>\<beta>. wf_tra \<beta> \<Longrightarrow> claim_family (claim_store (ic, bs) N \<pi>) \<beta> = RSS \<pi> \<beta>"
    by (rule claim_store_RSS[OF run P icb NL])
  have cong: "ooomon_rt (claim_family (claim_store (ic, bs) N \<pi>)) \<pi> m i \<alpha>
                = ooomon_rt (RSS \<pi>) \<pi> m i \<alpha>"
    by (rule ooomon_rt_family_cong[OF ags wf])
  have mem: "(m, i) \<in> claim_family (claim_store (ic, bs) N \<pi>) \<alpha> \<longleftrightarrow> (m, i) \<in> RSS \<pi> \<alpha>"
    using ags[OF wf] by simp
  show "ooomon_rt (claim_family (claim_store (ic, bs) N \<pi>)) \<pi> m i \<alpha> \<Longrightarrow> ooosat \<sigma> v i \<alpha>"
    unfolding cong by (rule ooomon_rt_sound[OF _ emb coherent_rt_RSS ag])
  show "ooosat \<sigma> v i \<alpha> \<Longrightarrow> (m, i) \<in> claim_family (claim_store (ic, bs) N \<pi>) \<alpha> \<Longrightarrow>
          ooomon_rt (claim_family (claim_store (ic, bs) N \<pi>)) \<pi> m i \<alpha>"
    unfolding cong mem by (rule ooomon_rt_complete[OF _ _ emb coherent_rt_RSS ag])
qed

section \<open>The template operator: @{const Pred} over claims\<close>

text \<open>The first station of the operator wave, as the template the other operators follow: the
  same transducer as @{const pred_op_r}, with the SET state replaced by a claim, the set inputs
  by @{typ cpin}, and the set outputs by claim outputs.  The advance branch answers with a claim
  DIFFERENCE, whose bound sits on the minuend, the freshly compiled preimage of the incoming
  claim, so the accumulated state needs no bound of its own, exactly as in @{const pred_op_r}.\<close>

datatype croutput = CoVal tp "event_data list" | CoAdv "(asel \<times> region) list"

primrec rout_of :: "croutput \<Rightarrow> event_data routput" where
  "rout_of (CoVal i u) = routput.Val i u"
| "rout_of (CoAdv c) = routput.Adv (A.claimd c)"

fun pred_step_c ::
  "Formula.name \<Rightarrow> Formula.trm list \<Rightarrow> (asel \<times> region) list \<Rightarrow> cpin
     \<Rightarrow> croutput list \<times> (asel \<times> region) list" where
  "pred_step_c p ts C (CVal q i v) = (if p = q
     then (map (CoVal i) (match ts v)
             @ [CoAdv (map (\<lambda>u. (ACell (map CIs u), Region 0 [(i, i)])) (match ts v))],
           A.claim_union C (map (\<lambda>u. (ACell (map CIs u), Region 0 [(i, i)])) (match ts v)))
     else ([], C))"
| "pred_step_c p ts C (CAdv c) =
     ([CoAdv (A.claim_minus (cbound (pred_slice p ts c)) (pred_slice p ts c) C)], C)"
| "pred_step_c p ts C (CTS i t) = ([], C)"

primcorec pred_op_c ::
  "Formula.name \<Rightarrow> Formula.trm list \<Rightarrow> (asel \<times> region) list
     \<Rightarrow> (cpin, croutput) op" where
  "pred_op_c p ts C = Op (\<lambda>x.
     (fst (pred_step_c p ts C x), pred_op_c p ts (snd (pred_step_c p ts C x))))"

lemma claimd_points:
  "A.claimd (map (\<lambda>u. (ACell (map CIs u), Region 0 [(i, i)])) us)
     = {(u, i) | u. u \<in> set us}"
  by (auto simp: A.claimd_def cell_match_concrete)

lemma pred_op_c_step:
  assumes C: "A.claimd C = P"
      and wf: "\<forall>tm \<in> set ts. Formula.is_Const tm \<or> Formula.is_Var tm"
  obtains C' where
    "map rout_of (fst (step (pred_op_c p ts C) m))
       = fst (step (pred_op_r p ts P) (pin_of m))"
    and "snd (step (pred_op_c p ts C) m) = pred_op_c p ts C'"
    and "snd (step (pred_op_r p ts P) (pin_of m)) = pred_op_r p ts (A.claimd C')"
proof (cases m)
  case (CVal q i v)
  show ?thesis
  proof (cases "p = q")
    case True
    let ?pts = "map (\<lambda>u. (ACell (map CIs u), Region 0 [(i, i)])) (match ts v)"
    show ?thesis
    proof (rule that[of "A.claim_union C ?pts"])
      show "map rout_of (fst (step (pred_op_c p ts C) m))
              = fst (step (pred_op_r p ts P) (pin_of m))"
        unfolding CVal using True by (simp add: claimd_points comp_def)
      show "snd (step (pred_op_c p ts C) m) = pred_op_c p ts (A.claim_union C ?pts)"
        unfolding CVal using True by simp
      show "snd (step (pred_op_r p ts P) (pin_of m))
              = pred_op_r p ts (A.claimd (A.claim_union C ?pts))"
        unfolding CVal using True
        by (simp add: A.claim_union_correct claimd_points C)
    qed
  next
    case False
    show ?thesis
    proof (rule that[of C])
      show "map rout_of (fst (step (pred_op_c p ts C) m))
              = fst (step (pred_op_r p ts P) (pin_of m))"
        unfolding CVal using False by simp
      show "snd (step (pred_op_c p ts C) m) = pred_op_c p ts C"
        unfolding CVal using False by simp
      show "snd (step (pred_op_r p ts P) (pin_of m)) = pred_op_r p ts (A.claimd C)"
        unfolding CVal using False by (simp add: C)
    qed
  qed
next
  case (CAdv c)
  show ?thesis
  proof (rule that[of C])
    have "A.claimd (A.claim_minus (cbound (pred_slice p ts c)) (pred_slice p ts c) C)
            = A.claimd (pred_slice p ts c) - P"
      unfolding A.claim_minus_correct[OF bclaim_cbound] C ..
    also have "... = {(u, i). \<exists>w f. ((p, w), i) \<in> F.claimd c
                        \<and> Monitor.match ts w = Some f
                        \<and> u = map (the \<circ> f) (fv_tra (Pred p ts))} - P"
      unfolding pred_slice_tuples[OF wf] ..
    finally show "map rout_of (fst (step (pred_op_c p ts C) m))
                    = fst (step (pred_op_r p ts P) (pin_of m))"
      unfolding CAdv by simp
    show "snd (step (pred_op_c p ts C) m) = pred_op_c p ts C"
      unfolding CAdv by simp
    show "snd (step (pred_op_r p ts P) (pin_of m)) = pred_op_r p ts (A.claimd C)"
      unfolding CAdv by (simp add: C)
  qed
next
  case (CTS i t)
  show ?thesis
  proof (rule that[of C])
    show "map rout_of (fst (step (pred_op_c p ts C) m))
            = fst (step (pred_op_r p ts P) (pin_of m))"
      unfolding CTS by simp
    show "snd (step (pred_op_c p ts C) m) = pred_op_c p ts C"
      unfolding CTS by simp
    show "snd (step (pred_op_r p ts P) (pin_of m)) = pred_op_r p ts (A.claimd C)"
      unfolding CTS by (simp add: C)
  qed
qed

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

theorem pred_op_c_steps:
  assumes C: "A.claimd C = P"
      and wf: "\<forall>tm \<in> set ts. Formula.is_Const tm \<or> Formula.is_Var tm"
  shows "map rout_of (fst (steps (pred_op_c p ts C) ms))
           = fst (steps (pred_op_r p ts P) (map pin_of ms))
       \<and> (\<exists>C'. snd (steps (pred_op_c p ts C) ms) = pred_op_c p ts C'
             \<and> snd (steps (pred_op_r p ts P) (map pin_of ms)) = pred_op_r p ts (A.claimd C'))"
  using C
proof (induct ms arbitrary: C P)
  case Nil
  thus ?case by auto
next
  case (Cons m ms)
  obtain C1 where
    o1: "map rout_of (fst (step (pred_op_c p ts C) m))
           = fst (step (pred_op_r p ts P) (pin_of m))"
    and s1: "snd (step (pred_op_c p ts C) m) = pred_op_c p ts C1"
    and r1: "snd (step (pred_op_r p ts P) (pin_of m)) = pred_op_r p ts (A.claimd C1)"
    using pred_op_c_step[OF Cons.prems wf] by blast
  have IH: "map rout_of (fst (steps (pred_op_c p ts C1) ms))
              = fst (steps (pred_op_r p ts (A.claimd C1)) (map pin_of ms))
          \<and> (\<exists>C'. snd (steps (pred_op_c p ts C1) ms) = pred_op_c p ts C'
                \<and> snd (steps (pred_op_r p ts (A.claimd C1)) (map pin_of ms))
                    = pred_op_r p ts (A.claimd C'))"
    by (rule Cons.hyps[OF refl])
  show ?case
    unfolding steps_Cons[of "pred_op_c p ts C" m]
              list.map(2) steps_Cons[of "pred_op_r p ts P" "pin_of m"]
    using o1 s1 r1 IH by auto
qed

section \<open>The second station: @{const Equality} over claims\<close>

text \<open>The high-water-mark operator's claim twin.  The stretch batch's advance is ONE stripe: the
  any-cell of the node's arity over the interval the horizon just crossed.  The state is the same
  number on both sides, so the simulation carries no side conditions at all.\<close>

definition eq_batch_c ::
  "Formula.trm \<Rightarrow> Formula.trm \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> croutput list" where
  "eq_batch_c t1 t2 n m =
     concat (map (\<lambda>j. map (CoVal j) (eq_witness t1 t2)) [n ..< m])
     @ [CoAdv (if n < m
          then [(ACell (any_cell (length (fv_tra (Equality t1 t2)))), Region 0 [(n, m - 1)])]
          else [])]"

lemma claimd_slab:
  "A.claimd (if n < m
       then [(ACell (any_cell L), Region 0 [(n, m - 1)])] else [])
     = {(v, j). j \<in> {n ..< m} \<and> length v = L}"
proof (cases "n < m")
  case True
  show ?thesis using True by (auto simp: A.claimd_def rdenot_alt)
next
  case False
  thus ?thesis by auto
qed

lemma eq_batch_c_erase:
  "map rout_of (eq_batch_c t1 t2 n m) = eq_batch_r t1 t2 n m"
proof -
  have v: "map rout_of (concat (map (\<lambda>j. map (CoVal j) (eq_witness t1 t2)) [n ..< m]))
             = concat (map (\<lambda>j. map (routput.Val j) (eq_witness t1 t2)) [n ..< m])"
    by (simp add: map_concat comp_def)
  show ?thesis
    unfolding eq_batch_c_def eq_batch_r_def
    by (simp add: v claimd_slab)
qed

fun eq_step_c ::
  "Formula.trm \<Rightarrow> Formula.trm \<Rightarrow> nat \<Rightarrow> cpin \<Rightarrow> croutput list \<times> nat" where
  "eq_step_c t1 t2 n (CVal q i v) = (eq_batch_c t1 t2 n (max n (Suc i)), max n (Suc i))"
| "eq_step_c t1 t2 n (CAdv c) = ([], n)"
| "eq_step_c t1 t2 n (CTS i t) = (eq_batch_c t1 t2 n (max n (Suc i)), max n (Suc i))"

primcorec equality_op_c ::
  "Formula.trm \<Rightarrow> Formula.trm \<Rightarrow> nat \<Rightarrow> (cpin, croutput) op" where
  "equality_op_c t1 t2 n = Op (\<lambda>x.
     (fst (eq_step_c t1 t2 n x), equality_op_c t1 t2 (snd (eq_step_c t1 t2 n x))))"

lemma equality_op_c_step:
  obtains n' where
    "map rout_of (fst (step (equality_op_c t1 t2 n) m))
       = fst (step (equality_op_r t1 t2 n) (pin_of m))"
    and "snd (step (equality_op_c t1 t2 n) m) = equality_op_c t1 t2 n'"
    and "snd (step (equality_op_r t1 t2 n) (pin_of m)) = equality_op_r t1 t2 n'"
proof (cases m)
  case (CVal q i v)
  show ?thesis
    by (rule that[of "max n (Suc i)"]) (simp_all add: CVal eq_batch_c_erase)
next
  case (CAdv c)
  show ?thesis by (rule that[of n]) (simp_all add: CAdv)
next
  case (CTS i t)
  show ?thesis
    by (rule that[of "max n (Suc i)"]) (simp_all add: CTS eq_batch_c_erase)
qed

theorem equality_op_c_steps:
  "map rout_of (fst (steps (equality_op_c t1 t2 n) ms))
     = fst (steps (equality_op_r t1 t2 n) (map pin_of ms))
   \<and> (\<exists>n'. snd (steps (equality_op_c t1 t2 n) ms) = equality_op_c t1 t2 n'
         \<and> snd (steps (equality_op_r t1 t2 n) (map pin_of ms)) = equality_op_r t1 t2 n')"
proof (induct ms arbitrary: n)
  case Nil thus ?case by auto
next
  case (Cons m ms)
  obtain n1 where
    o1: "map rout_of (fst (step (equality_op_c t1 t2 n) m))
           = fst (step (equality_op_r t1 t2 n) (pin_of m))"
    and s1: "snd (step (equality_op_c t1 t2 n) m) = equality_op_c t1 t2 n1"
    and r1: "snd (step (equality_op_r t1 t2 n) (pin_of m)) = equality_op_r t1 t2 n1"
    using equality_op_c_step by blast
  show ?case
    unfolding steps_Cons[of "equality_op_c t1 t2 n" m]
              list.map(2) steps_Cons[of "equality_op_r t1 t2 n" "pin_of m"]
    using o1 s1 r1 Cons.hyps[of n1] by auto
qed

section \<open>The wave manifest\<close>

text \<open>What remains of the operator wave is MECHANICAL: two stations are green, and every advance
  emission an operator makes is one of the shapes this theory already handles exactly.

  \<^item> @{const pred_op_r}: preimage of the incoming claim, minus the state.  DONE, via
    @{const pred_slice} and @{const selector.claim_minus} (@{thm [source] pred_op_c_steps}).
  \<^item> @{const equality_op_r}: the arity slab over the crossed stretch.  DONE, via one
    any-cell stripe (@{thm [source] equality_op_c_steps}).
  \<^item> Union and Join: the incoming claim intersected with the OTHER child's accumulated claim,
    under the sibling column permutation.  @{const claim_relo} composed with
    @{const selector.claim_inter}; the relocation needs the same arity purification
    @{const asel_pre} received, and the station introduces the child-indexed finite input type
    mirroring \<open>rinput\<close>.
  \<^item> AntiJoin: the same intersection, plus the batch part as a @{const selector.claim_union}
    with point stripes, exactly as in @{const claim_RSS}'s clause.
  \<^item> ExtendEq and FilterEq: pass-through relocation, @{const claim_relo} alone.
  \<^item> Exists: @{const acyl_exact}.  Prev and Next: @{const claim_prev}, @{const claim_next}.
  \<^item> Since and Until: @{const claim_since}, @{const claim_until} at relocated children;
    NegSince and NegUntil additionally @{const claim_wit_since}, @{const claim_wit_until} over
    the batch claims.
  \<^item> The composed network: \<open>build_c\<close> mirroring \<open>build_r\<close>'s wiring, its run simulation composed
    from the station lemmas, and @{thm [source] claim_store_sound_complete} already waiting at
    the semantic end.

  Code generation needs, beyond this, an executable trace representation with code equations for
  @{const rlower}, @{const rupper} and @{const known_bound}, and executable refinements of the
  membership tests inside @{const csels_cover} and the windows, the infrastructure the frozen
  pipeline's export set up once for the whole stack.\<close>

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

lemma claim_inter_relo:
  assumes sub: "set xs \<subseteq> set zs" and dx: "distinct xs" and dz: "distinct zs"
      and pc: "tpure (length zs) c"
  shows "A.claimd (A.claim_inter c (claim_relo xs zs d))
           = {(u, i). (u, i) \<in> A.claimd c \<and> (perm_tuple zs xs u, i) \<in> A.claimd d}"
  unfolding A.claim_inter_correct claim_relo_claimd[OF sub dx dz]
  using pc unfolding tpure_def by auto

datatype 'k crinput =
    CrVal 'k tp "event_data list"
  | CrAdv 'k "(asel \<times> region) list"
  | CrTS tp ts

primrec rin_of :: "'k crinput \<Rightarrow> ('k, event_data) rinput" where
  "rin_of (CrVal k i v) = rinput.Val k i v"
| "rin_of (CrAdv k c) = rinput.Adv k (A.claimd c)"
| "rin_of (CrTS i t) = rinput.TS i t"

fun union_step_c ::
  "(2 \<Rightarrow> (asel \<times> region) list) \<Rightarrow> (2 \<Rightarrow> nat list) \<Rightarrow> (tp \<rightharpoonup> event_data list set)
     \<Rightarrow> 2 crinput
     \<Rightarrow> croutput list \<times> ((2 \<Rightarrow> (asel \<times> region) list) \<times> (tp \<rightharpoonup> event_data list set))" where
  "union_step_c DN attrs X (CrVal k i v) =
     (let v' = (if k = 1 then v else perm_tuple (attrs 2) (attrs 1) v) in
      ((if v' \<in> (case X i of Some S \<Rightarrow> S | None \<Rightarrow> {}) then [] else [CoVal i v']),
       (DN, X(i \<mapsto> (case X i of Some S \<Rightarrow> insert v' S | None \<Rightarrow> {v'})))))"
| "union_step_c DN attrs X (CrAdv k c) =
     ([CoAdv (if k = 1 then A.claim_inter c (claim_relo (attrs 2) (attrs 1) (DN 2))
              else A.claim_inter (DN 1) (claim_relo (attrs 2) (attrs 1) c))],
      (DN(k := A.claim_union (DN k) c), X))"
| "union_step_c DN attrs X (CrTS i t) = ([], (DN, X))"

primcorec union_op_c ::
  "(2 \<Rightarrow> (asel \<times> region) list) \<Rightarrow> (2 \<Rightarrow> nat list) \<Rightarrow> (tp \<rightharpoonup> event_data list set)
     \<Rightarrow> (2 crinput, croutput) op" where
  "union_op_c DN attrs X = Op (\<lambda>x.
     (fst (union_step_c DN attrs X x),
      union_op_c (fst (snd (union_step_c DN attrs X x))) attrs
                 (snd (snd (union_step_c DN attrs X x)))))"

lemma union_op_c_step:
  assumes DN: "\<And>k. A.claimd (DN k) = dn k"
      and sub: "set (attrs 2) \<subseteq> set (attrs 1)"
      and d1: "distinct (attrs 1)" and d2: "distinct (attrs 2)"
      and p1: "tpure (length (attrs 1)) (DN 1)"
      and mb: "\<And>k c. m = CrAdv k c \<Longrightarrow>
                 tpure (length (attrs 1)) c \<or> k \<noteq> 1"
      and mb2: "\<And>k c. m = CrAdv k c \<Longrightarrow> k = 1 \<or> tpure (length (attrs 1)) (claim_relo (attrs 2) (attrs 1) c)"
  obtains DN' X' where
    "map rout_of (fst (step (union_op_c DN attrs X) m))
       = fst (step (union_op_r dn attrs X) (rin_of m))"
    and "snd (step (union_op_c DN attrs X) m) = union_op_c DN' attrs X'"
    and "snd (step (union_op_r dn attrs X) (rin_of m))
           = union_op_r (\<lambda>k. A.claimd (DN' k)) attrs X'"
    and "tpure (length (attrs 1)) (DN' 1)"
proof -
  have dneq: "dn = (\<lambda>k. A.claimd (DN k))" using DN by (auto simp: fun_eq_iff)
  show ?thesis
  proof (cases m)
  case (CrVal k i v)
  show ?thesis
  proof (rule that[of DN "X(i \<mapsto> (case X i of Some S \<Rightarrow>
      insert (if k = 1 then v else perm_tuple (attrs 2) (attrs 1) v) S
    | None \<Rightarrow> {if k = 1 then v else perm_tuple (attrs 2) (attrs 1) v}))"])
    show "map rout_of (fst (step (union_op_c DN attrs X) m))
            = fst (step (union_op_r dn attrs X) (rin_of m))"
      unfolding CrVal by (simp add: Let_def)
    show "snd (step (union_op_c DN attrs X) m) = union_op_c DN attrs (X(i \<mapsto> (case X i of
        Some S \<Rightarrow> insert (if k = 1 then v else perm_tuple (attrs 2) (attrs 1) v) S
      | None \<Rightarrow> {if k = 1 then v else perm_tuple (attrs 2) (attrs 1) v})))"
      unfolding CrVal by (simp add: Let_def)
    show "snd (step (union_op_r dn attrs X) (rin_of m))
            = union_op_r (\<lambda>k. A.claimd (DN k)) attrs (X(i \<mapsto> (case X i of
        Some S \<Rightarrow> insert (if k = 1 then v else perm_tuple (attrs 2) (attrs 1) v) S
      | None \<Rightarrow> {if k = 1 then v else perm_tuple (attrs 2) (attrs 1) v})))"
      unfolding CrVal dneq by (simp add: Let_def)
    show "tpure (length (attrs 1)) (DN 1)" by (rule p1)
  qed
next
  case (CrAdv k c)
  show ?thesis
  proof (cases "k = 1")
    case True
    have pc: "tpure (length (attrs 1)) c" using mb CrAdv True by blast
    show ?thesis
    proof (rule that[of "DN(k := A.claim_union (DN k) c)" X])
      have "A.claimd (A.claim_inter c (claim_relo (attrs 2) (attrs 1) (DN 2)))
              = {(u, i). (u, i) \<in> A.claimd c
                  \<and> (perm_tuple (attrs 1) (attrs 2) u, i) \<in> A.claimd (DN 2)}"
        by (rule claim_inter_relo[OF sub d2 d1 pc])
      thus "map rout_of (fst (step (union_op_c DN attrs X) m))
              = fst (step (union_op_r dn attrs X) (rin_of m))"
        unfolding CrAdv dneq using True by simp
      show "snd (step (union_op_c DN attrs X) m)
              = union_op_c (DN(k := A.claim_union (DN k) c)) attrs X"
        unfolding CrAdv by simp
      show "snd (step (union_op_r dn attrs X) (rin_of m))
              = union_op_r (\<lambda>k'. A.claimd ((DN(k := A.claim_union (DN k) c)) k')) attrs X"
        unfolding CrAdv dneq
        by (auto simp: fun_eq_iff A.claim_union_correct
              intro!: arg_cong[where f = "\<lambda>d. union_op_r d attrs X"])
      show "tpure (length (attrs 1)) ((DN(k := A.claim_union (DN k) c)) 1)"
        using True p1 pc by (simp add: tpure_union)
    qed
  next
    case False
    have pc2: "tpure (length (attrs 1)) (claim_relo (attrs 2) (attrs 1) c)"
      using mb2 CrAdv False by blast
    show ?thesis
    proof (rule that[of "DN(k := A.claim_union (DN k) c)" X])
      have "A.claimd (A.claim_inter (DN 1) (claim_relo (attrs 2) (attrs 1) c))
              = {(u, i). (u, i) \<in> A.claimd (DN 1)
                  \<and> (perm_tuple (attrs 1) (attrs 2) u, i) \<in> A.claimd c}"
        by (rule claim_inter_relo[OF sub d2 d1 p1])
      thus "map rout_of (fst (step (union_op_c DN attrs X) m))
              = fst (step (union_op_r dn attrs X) (rin_of m))"
        unfolding CrAdv dneq using False by simp
      show "snd (step (union_op_c DN attrs X) m)
              = union_op_c (DN(k := A.claim_union (DN k) c)) attrs X"
        unfolding CrAdv by simp
      show "snd (step (union_op_r dn attrs X) (rin_of m))
              = union_op_r (\<lambda>k'. A.claimd ((DN(k := A.claim_union (DN k) c)) k')) attrs X"
        unfolding CrAdv dneq
        by (auto simp: fun_eq_iff A.claim_union_correct
              intro!: arg_cong[where f = "\<lambda>d. union_op_r d attrs X"])
      show "tpure (length (attrs 1)) ((DN(k := A.claim_union (DN k) c)) 1)"
        using False p1 by simp
    qed
  qed
next
  case (CrTS i t)
  show ?thesis
  proof (rule that[of DN X])
    show "map rout_of (fst (step (union_op_c DN attrs X) m))
            = fst (step (union_op_r dn attrs X) (rin_of m))"
      unfolding CrTS by simp
    show "snd (step (union_op_c DN attrs X) m) = union_op_c DN attrs X"
      unfolding CrTS by simp
    show "snd (step (union_op_r dn attrs X) (rin_of m))
            = union_op_r (\<lambda>k. A.claimd (DN k)) attrs X"
      unfolding CrTS dneq by simp
    show "tpure (length (attrs 1)) (DN 1)" by (rule p1)
  qed
  qed
qed

theorem union_op_c_steps:
  assumes DN: "\<And>k. A.claimd (DN k) = dn k"
      and sub: "set (attrs 2) \<subseteq> set (attrs 1)"
      and d1: "distinct (attrs 1)" and d2: "distinct (attrs 2)"
      and p1: "tpure (length (attrs 1)) (DN 1)"
      and mbs: "\<forall>c. CrAdv 1 c \<in> set ms \<longrightarrow> tpure (length (attrs 1)) c"
      and mbs2: "\<forall>k c. CrAdv k c \<in> set ms \<longrightarrow> k \<noteq> 1 \<longrightarrow>
                   tpure (length (attrs 1)) (claim_relo (attrs 2) (attrs 1) c)"
  shows "map rout_of (fst (steps (union_op_c DN attrs X) ms))
           = fst (steps (union_op_r dn attrs X) (map rin_of ms))
       \<and> (\<exists>DN' X'. snd (steps (union_op_c DN attrs X) ms) = union_op_c DN' attrs X'
             \<and> snd (steps (union_op_r dn attrs X) (map rin_of ms))
                 = union_op_r (\<lambda>k. A.claimd (DN' k)) attrs X')"
  using DN p1 mbs mbs2
proof (induct ms arbitrary: DN dn X)
  case Nil
  have "union_op_r dn attrs X = union_op_r (\<lambda>k. A.claimd (DN k)) attrs X"
    by (simp add: fun_eq_iff Nil.prems(1))
  thus ?case by auto
next
  case (Cons m ms)
  have mb: "\<And>k c. m = CrAdv k c \<Longrightarrow> tpure (length (attrs 1)) c \<or> k \<noteq> 1"
    using Cons.prems(3) by auto
  have mb2: "\<And>k c. m = CrAdv k c \<Longrightarrow> k = 1 \<or>
               tpure (length (attrs 1)) (claim_relo (attrs 2) (attrs 1) c)"
    using Cons.prems(4) by auto
  obtain DN1 X1 where
    o1: "map rout_of (fst (step (union_op_c DN attrs X) m))
           = fst (step (union_op_r dn attrs X) (rin_of m))"
    and s1: "snd (step (union_op_c DN attrs X) m) = union_op_c DN1 attrs X1"
    and r1: "snd (step (union_op_r dn attrs X) (rin_of m))
               = union_op_r (\<lambda>k. A.claimd (DN1 k)) attrs X1"
    and pp1: "tpure (length (attrs 1)) (DN1 1)"
    using union_op_c_step[where DN = DN and dn = dn and attrs = attrs and X = X and m = m,
            OF Cons.prems(1) sub d1 d2 Cons.prems(2) mb mb2] by blast
  have tails: "\<forall>c. CrAdv 1 c \<in> set ms \<longrightarrow> tpure (length (attrs 1)) c"
    and tails2: "\<forall>k c. CrAdv k c \<in> set ms \<longrightarrow> k \<noteq> 1 \<longrightarrow>
                   tpure (length (attrs 1)) (claim_relo (attrs 2) (attrs 1) c)"
    using Cons.prems(3,4) by auto
  have IH: "map rout_of (fst (steps (union_op_c DN1 attrs X1) ms))
              = fst (steps (union_op_r (\<lambda>k. A.claimd (DN1 k)) attrs X1) (map rin_of ms))
          \<and> (\<exists>DN' X'. snd (steps (union_op_c DN1 attrs X1) ms) = union_op_c DN' attrs X'
                \<and> snd (steps (union_op_r (\<lambda>k. A.claimd (DN1 k)) attrs X1) (map rin_of ms))
                    = union_op_r (\<lambda>k. A.claimd (DN' k)) attrs X')"
    by (rule Cons.hyps[where dn = "\<lambda>k. A.claimd (DN1 k)", OF refl pp1 tails tails2])
  show ?case
    unfolding steps_Cons[of "union_op_c DN attrs X" m]
              list.map(2) steps_Cons[of "union_op_r dn attrs X" "rin_of m"]
    using o1 s1 r1 IH by auto
qed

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

definition claim_join ::
  "(2 \<Rightarrow> nat list) \<Rightarrow> (asel \<times> region) list \<Rightarrow> (asel \<times> region) list
     \<Rightarrow> (asel \<times> region) list" where
  "claim_join attrs ca cb =
     A.claim_inter (claim_relo (attrs 1) (sane_union (attrs 1) (attrs 2)) ca)
                   (claim_relo (attrs 2) (sane_union (attrs 1) (attrs 2)) cb)"

lemma claim_join_JOIN:
  assumes d1: "distinct (attrs 1)" and d2: "distinct (attrs 2)"
      and pa: "tpure (length (attrs 1)) ca" and pb: "tpure (length (attrs 2)) cb"
  shows "A.claimd (claim_join attrs ca cb) = JOIN attrs (A.claimd ca) (A.claimd cb)"
proof -
  let ?az = "sane_union (attrs 1) (attrs 2)"
  have dz: "distinct ?az" using d1 by simp
  have s1: "set (attrs 1) \<subseteq> set ?az" and s2: "set (attrs 2) \<subseteq> set ?az" by auto
  have pA: "\<And>v i. (v, i) \<in> A.claimd ca \<Longrightarrow> length v = length (attrs 1)"
    using pa unfolding tpure_def by auto
  have pB: "\<And>w i. (w, i) \<in> A.claimd cb \<Longrightarrow> length w = length (attrs 2)"
    using pb unfolding tpure_def by auto
  have "A.claimd (claim_join attrs ca cb)
          = {(u, i). length u = length ?az
              \<and> (perm_tuple ?az (attrs 1) u, i) \<in> A.claimd ca
              \<and> (perm_tuple ?az (attrs 2) u, i) \<in> A.claimd cb}"
    unfolding claim_join_def A.claim_inter_correct
      claim_relo_claimd[OF s1 d1 dz] claim_relo_claimd[OF s2 d2 dz] by auto
  also have "... = JOIN attrs (A.claimd ca) (A.claimd cb)"
    using JOIN_perm[OF d1 d2 pA pB] by simp
  finally show ?thesis .
qed

lemma bclaim_claim_join: "bclaim N ca \<Longrightarrow> bclaim N (claim_join attrs ca cb)"
  unfolding claim_join_def by (intro bclaim_inter1 bclaim_relo)

lemma tpure_claim_join:
  assumes d1: "distinct (attrs 1)"
  shows "tpure (length (sane_union (attrs 1) (attrs 2))) (claim_join attrs ca cb)"
proof -
  let ?az = "sane_union (attrs 1) (attrs 2)"
  have dz: "distinct ?az" using d1 by simp
  have s1: "set (attrs 1) \<subseteq> set ?az" by auto
  show ?thesis
    unfolding tpure_def claim_join_def A.claim_inter_correct
      claim_relo_claimd[OF s1 d1 dz] by auto
qed

fun join_step_c ::
  "(2 \<Rightarrow> (asel \<times> region) list) \<Rightarrow> (2 \<Rightarrow> nat list)
     \<Rightarrow> (2 \<Rightarrow> (tp \<rightharpoonup> event_data list list)) \<Rightarrow> 2 crinput
     \<Rightarrow> croutput list \<times> ((2 \<Rightarrow> (asel \<times> region) list) \<times> (2 \<Rightarrow> (tp \<rightharpoonup> event_data list list)))" where
  "join_step_c DN attrs bufs (CrVal k i v) =
     (let k' = (if k = 1 then 2 else 1);
          join_res = (if k = 1
            then join_with_buffer_rhs (attrs k) v (attrs k') (get_buf_epoch k' i bufs)
            else join_with_buffer_lhs (attrs k') (get_buf_epoch k' i bufs) (attrs k) v)
      in ((if v \<in> case_option {} set (bufs k i) then [] else map (CoVal i) join_res),
          (DN, add_to_buf k i v bufs)))"
| "join_step_c DN attrs bufs (CrAdv k c) =
     ([CoAdv (A.claim_minus
        (cbound (claim_join attrs ((DN(k := A.claim_union (DN k) c)) 1)
                                  ((DN(k := A.claim_union (DN k) c)) 2)))
        (claim_join attrs ((DN(k := A.claim_union (DN k) c)) 1)
                          ((DN(k := A.claim_union (DN k) c)) 2))
        (claim_join attrs (DN 1) (DN 2)))],
      (DN(k := A.claim_union (DN k) c), bufs))"
| "join_step_c DN attrs bufs (CrTS i t) = ([], (DN, bufs))"

primcorec join_op_c ::
  "(2 \<Rightarrow> (asel \<times> region) list) \<Rightarrow> (2 \<Rightarrow> nat list)
     \<Rightarrow> (2 \<Rightarrow> (tp \<rightharpoonup> event_data list list)) \<Rightarrow> (2 crinput, croutput) op" where
  "join_op_c DN attrs bufs = Op (\<lambda>x.
     (fst (join_step_c DN attrs bufs x),
      join_op_c (fst (snd (join_step_c DN attrs bufs x))) attrs
                (snd (snd (join_step_c DN attrs bufs x)))))"

lemma join_op_c_step:
  assumes DN: "\<And>k. A.claimd (DN k) = dn k"
      and d1: "distinct (attrs 1)" and d2: "distinct (attrs 2)"
      and p1: "tpure (length (attrs 1)) (DN 1)" and p2: "tpure (length (attrs 2)) (DN 2)"
      and mb: "\<And>k c. m = CrAdv k c \<Longrightarrow> tpure (length (attrs k)) c"
  obtains DN' bufs' where
    "map rout_of (fst (step (join_op_c DN attrs bufs) m))
       = fst (step (join_op_r dn attrs bufs) (rin_of m))"
    and "snd (step (join_op_c DN attrs bufs) m) = join_op_c DN' attrs bufs'"
    and "snd (step (join_op_r dn attrs bufs) (rin_of m))
           = join_op_r (\<lambda>k. A.claimd (DN' k)) attrs bufs'"
    and "tpure (length (attrs 1)) (DN' 1)" and "tpure (length (attrs 2)) (DN' 2)"
proof -
  have dneq: "dn = (\<lambda>k. A.claimd (DN k))" using DN by (auto simp: fun_eq_iff)
  show ?thesis
  proof (cases m)
    case (CrVal k i v)
    show ?thesis
    proof (rule that[of DN "add_to_buf k i v bufs"])
      show "map rout_of (fst (step (join_op_c DN attrs bufs) m))
              = fst (step (join_op_r dn attrs bufs) (rin_of m))"
        unfolding CrVal by (simp add: Let_def comp_def)
      show "snd (step (join_op_c DN attrs bufs) m)
              = join_op_c DN attrs (add_to_buf k i v bufs)"
        unfolding CrVal by (simp add: Let_def)
      show "snd (step (join_op_r dn attrs bufs) (rin_of m))
              = join_op_r (\<lambda>k. A.claimd (DN k)) attrs (add_to_buf k i v bufs)"
        unfolding CrVal dneq by (simp add: Let_def)
    qed (rule p1 p2)+
  next
    case (CrAdv k c)
    have pc: "tpure (length (attrs k)) c" using mb CrAdv by blast
    let ?DN' = "DN(k := A.claim_union (DN k) c)"
    have p1': "tpure (length (attrs 1)) (?DN' 1)"
      using p1 pc tpure_union by (cases "k = 1") auto
    have p2': "tpure (length (attrs 2)) (?DN' 2)"
      using p2 pc tpure_union by (cases "k = 2") auto
    show ?thesis
    proof (rule that[of ?DN' bufs])
      have "A.claimd (A.claim_minus (cbound (claim_join attrs (?DN' 1) (?DN' 2)))
              (claim_join attrs (?DN' 1) (?DN' 2)) (claim_join attrs (DN 1) (DN 2)))
              = JOIN attrs (A.claimd (?DN' 1)) (A.claimd (?DN' 2))
                - JOIN attrs (A.claimd (DN 1)) (A.claimd (DN 2))"
        unfolding A.claim_minus_correct[OF bclaim_cbound]
          claim_join_JOIN[OF d1 d2 p1' p2'] claim_join_JOIN[OF d1 d2 p1 p2] ..
      moreover have "A.claimd (?DN' 1) = (dn(k := dn k \<union> A.claimd c)) 1"
        and "A.claimd (?DN' 2) = (dn(k := dn k \<union> A.claimd c)) 2"
        by (auto simp: A.claim_union_correct DN)
      ultimately show "map rout_of (fst (step (join_op_c DN attrs bufs) m))
              = fst (step (join_op_r dn attrs bufs) (rin_of m))"
        unfolding CrAdv dneq by (simp add: A.claim_union_correct)
      show "snd (step (join_op_c DN attrs bufs) m) = join_op_c ?DN' attrs bufs"
        unfolding CrAdv by simp
      show "snd (step (join_op_r dn attrs bufs) (rin_of m))
              = join_op_r (\<lambda>k'. A.claimd (?DN' k')) attrs bufs"
        unfolding CrAdv dneq
        by (auto simp: fun_eq_iff A.claim_union_correct
              intro!: arg_cong[where f = "\<lambda>d. join_op_r d attrs bufs"])
    qed (rule p1' p2')+
  next
    case (CrTS i t)
    show ?thesis
    proof (rule that[of DN bufs])
      show "map rout_of (fst (step (join_op_c DN attrs bufs) m))
              = fst (step (join_op_r dn attrs bufs) (rin_of m))"
        unfolding CrTS by simp
      show "snd (step (join_op_c DN attrs bufs) m) = join_op_c DN attrs bufs"
        unfolding CrTS by simp
      show "snd (step (join_op_r dn attrs bufs) (rin_of m))
              = join_op_r (\<lambda>k. A.claimd (DN k)) attrs bufs"
        unfolding CrTS dneq by simp
    qed (rule p1 p2)+
  qed
qed

theorem join_op_c_steps:
  assumes DN: "\<And>k. A.claimd (DN k) = dn k"
      and d1: "distinct (attrs 1)" and d2: "distinct (attrs 2)"
      and p1: "tpure (length (attrs 1)) (DN 1)" and p2: "tpure (length (attrs 2)) (DN 2)"
      and mbs: "\<forall>k c. CrAdv k c \<in> set ms \<longrightarrow> tpure (length (attrs k)) c"
  shows "map rout_of (fst (steps (join_op_c DN attrs bufs) ms))
           = fst (steps (join_op_r dn attrs bufs) (map rin_of ms))
       \<and> (\<exists>DN' bufs'. snd (steps (join_op_c DN attrs bufs) ms) = join_op_c DN' attrs bufs'
             \<and> snd (steps (join_op_r dn attrs bufs) (map rin_of ms))
                 = join_op_r (\<lambda>k. A.claimd (DN' k)) attrs bufs')"
  using DN p1 p2 mbs
proof (induct ms arbitrary: DN dn bufs)
  case Nil
  have "join_op_r dn attrs bufs = join_op_r (\<lambda>k. A.claimd (DN k)) attrs bufs"
    by (simp add: fun_eq_iff Nil.prems(1))
  thus ?case by auto
next
  case (Cons m ms)
  have mb: "\<And>k c. m = CrAdv k c \<Longrightarrow> tpure (length (attrs k)) c"
    using Cons.prems(4) by auto
  obtain DN1 bufs1 where
    o1: "map rout_of (fst (step (join_op_c DN attrs bufs) m))
           = fst (step (join_op_r dn attrs bufs) (rin_of m))"
    and s1: "snd (step (join_op_c DN attrs bufs) m) = join_op_c DN1 attrs bufs1"
    and r1: "snd (step (join_op_r dn attrs bufs) (rin_of m))
               = join_op_r (\<lambda>k. A.claimd (DN1 k)) attrs bufs1"
    and pp1: "tpure (length (attrs 1)) (DN1 1)" and pp2: "tpure (length (attrs 2)) (DN1 2)"
    using join_op_c_step[where DN = DN and dn = dn and attrs = attrs and bufs = bufs and m = m,
            OF Cons.prems(1) d1 d2 Cons.prems(2,3) mb] by blast
  have tails: "\<forall>k c. CrAdv k c \<in> set ms \<longrightarrow> tpure (length (attrs k)) c"
    using Cons.prems(4) by auto
  have IH: "map rout_of (fst (steps (join_op_c DN1 attrs bufs1) ms))
              = fst (steps (join_op_r (\<lambda>k. A.claimd (DN1 k)) attrs bufs1) (map rin_of ms))
          \<and> (\<exists>DN' bufs'. snd (steps (join_op_c DN1 attrs bufs1) ms)
                = join_op_c DN' attrs bufs'
             \<and> snd (steps (join_op_r (\<lambda>k. A.claimd (DN1 k)) attrs bufs1) (map rin_of ms))
                 = join_op_r (\<lambda>k. A.claimd (DN' k)) attrs bufs')"
    by (rule Cons.hyps[where dn = "\<lambda>k. A.claimd (DN1 k)", OF refl pp1 pp2 tails])
  show ?case
    unfolding steps_Cons[of "join_op_c DN attrs bufs" m]
              list.map(2) steps_Cons[of "join_op_r dn attrs bufs" "rin_of m"]
    using o1 s1 r1 IH by auto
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

lemma nsel_nonempty: "ndenot ns \<noteq> {}"
proof (cases ns)
  case (NNot ps)
  have "\<not> UNIV \<subseteq> set ps" using infinite_literal by (meson finite_subset finite_set)
  thus ?thesis unfolding NNot by auto
qed auto

lemma cells_diff_members_nonempty:
  assumes "k \<in> set (cells_diff ks hs)" and "set (cells_diff ks hs) \<noteq> {}"
  shows "\<exists>t. cell_match k t"
  by (rule cell_nonempty)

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

definition region_inhab :: "region \<Rightarrow> bool" where
  "region_inhab R \<longleftrightarrow> (\<exists>q \<in> set (reg_ivls R). fst q \<le> snd q)"

lemma region_inhab_correct: "region_inhab R \<longleftrightarrow> rdenot R \<noteq> {}"
  unfolding region_inhab_def rdenot_def ivls_set_def ivl_set_def by auto

definition aclaim_norm :: "(asel \<times> region) list \<Rightarrow> (asel \<times> region) list" where
  "aclaim_norm c = filter (\<lambda>p. \<not> asel_empty (fst p) \<and> region_inhab (snd p)) c"

lemma aclaim_norm_claimd: "A.claimd (aclaim_norm c) = A.claimd c"
proof -
  have "(\<exists>p \<in> set (aclaim_norm c). t \<in> adenot (fst p) \<and> i \<in> rdenot (snd p))
          \<longleftrightarrow> (\<exists>p \<in> set c. t \<in> adenot (fst p) \<and> i \<in> rdenot (snd p))" for t i
    unfolding aclaim_norm_def using asel_empty_correct region_inhab_correct by fastforce
  thus ?thesis unfolding A.claimd_def by auto
qed

lemma aclaim_norm_empty_iff: "aclaim_norm c = [] \<longleftrightarrow> A.claimd c = {}"
proof
  assume "aclaim_norm c = []"
  thus "A.claimd c = {}" using aclaim_norm_claimd[of c] by simp
next
  assume e: "A.claimd c = {}"
  show "aclaim_norm c = []"
  proof (rule ccontr)
    assume "aclaim_norm c \<noteq> []"
    then obtain p where p: "p \<in> set (aclaim_norm c)"
      by (cases "aclaim_norm c") auto
    hence pin: "p \<in> set c" and ne: "\<not> asel_empty (fst p)" and ri: "region_inhab (snd p)"
      unfolding aclaim_norm_def by auto
    obtain t where t: "t \<in> adenot (fst p)"
      using ne unfolding asel_empty_correct by auto
    obtain i where i: "i \<in> rdenot (snd p)"
      using ri unfolding region_inhab_correct by auto
    have "(t, i) \<in> A.claimd c" using pin t i unfolding A.claimd_def by auto
    thus False using e by simp
  qed
qed

definition fsel_empty :: "fsel \<Rightarrow> bool" where
  "fsel_empty s = (case s of FSel ns as \<Rightarrow> asel_empty as)"

lemma fsel_empty_correct: "fsel_empty s \<longleftrightarrow> fdenot s = {}"
proof (cases s)
  case (FSel ns as)
  have "fdenot (FSel ns as) = {} \<longleftrightarrow> ndenot ns = {} \<or> adenot as = {}" by auto
  thus ?thesis unfolding FSel
    using nsel_nonempty asel_empty_correct by (simp add: fsel_empty_def)
qed

definition fclaim_norm :: "(fsel \<times> region) list \<Rightarrow> (fsel \<times> region) list" where
  "fclaim_norm c = filter (\<lambda>p. \<not> fsel_empty (fst p) \<and> region_inhab (snd p)) c"

lemma fclaim_norm_claimd: "F.claimd (fclaim_norm c) = F.claimd c"
proof -
  have "(\<exists>p \<in> set (fclaim_norm c). f \<in> fdenot (fst p) \<and> i \<in> rdenot (snd p))
          \<longleftrightarrow> (\<exists>p \<in> set c. f \<in> fdenot (fst p) \<and> i \<in> rdenot (snd p))" for f i
    unfolding fclaim_norm_def using fsel_empty_correct region_inhab_correct by fastforce
  thus ?thesis unfolding F.claimd_def by auto
qed

lemma fclaim_norm_empty_iff: "fclaim_norm c = [] \<longleftrightarrow> F.claimd c = {}"
proof
  assume "fclaim_norm c = []"
  thus "F.claimd c = {}" using fclaim_norm_claimd[of c] by simp
next
  assume e: "F.claimd c = {}"
  show "fclaim_norm c = []"
  proof (rule ccontr)
    assume "fclaim_norm c \<noteq> []"
    then obtain p where p: "p \<in> set (fclaim_norm c)"
      by (cases "fclaim_norm c") auto
    hence pin: "p \<in> set c" and ne: "\<not> fsel_empty (fst p)" and ri: "region_inhab (snd p)"
      unfolding fclaim_norm_def by auto
    obtain f where f: "f \<in> fdenot (fst p)"
      using ne unfolding fsel_empty_correct by auto
    obtain i where i: "i \<in> rdenot (snd p)"
      using ri unfolding region_inhab_correct by auto
    have "(f, i) \<in> F.claimd c" using pin f i unfolding F.claimd_def by auto
    thus False using e by simp
  qed
qed

text \<open>THE EXECUTABLE VALIDITY of an advance message: disjointness against the accumulated input
  claim is emptiness of an intersection, and the window obligation is the bound of the NORMALISED
  claim, exact because a surviving stripe is inhabited in both dimensions.\<close>

theorem CAdv_valid_iff:
  assumes ic: "F.claimd ic = rsettled \<pi>"
  shows "rvalid_pin (pin_of (CAdv c)) \<pi>
           \<longleftrightarrow> fclaim_norm (F.claim_inter c ic) = []
             \<and> bclaim (rlength \<pi>) (fclaim_norm c)"
proof -
  have disj: "F.claimd c \<inter> rsettled \<pi> = {} \<longleftrightarrow> fclaim_norm (F.claim_inter c ic) = []"
    unfolding fclaim_norm_empty_iff F.claim_inter_correct ic ..
  have bnd: "(\<forall>(f, i) \<in> F.claimd c. i < rlength \<pi>)
               \<longleftrightarrow> bclaim (rlength \<pi>) (fclaim_norm c)"
  proof
    assume a: "\<forall>(f, i) \<in> F.claimd c. i < rlength \<pi>"
    show "bclaim (rlength \<pi>) (fclaim_norm c)"
      unfolding bclaim_def
    proof (intro ballI)
      fix p assume p: "p \<in> set (fclaim_norm c)"
      hence pin: "p \<in> set c" and ne: "\<not> fsel_empty (fst p)"
        unfolding fclaim_norm_def by auto
      obtain f where f: "f \<in> fdenot (fst p)"
        using ne unfolding fsel_empty_correct by auto
      show "rdenot (snd p) \<subseteq> {0 ..< rlength \<pi>}"
      proof
        fix i assume i: "i \<in> rdenot (snd p)"
        have "(f, i) \<in> F.claimd c" using pin f i unfolding F.claimd_def by auto
        thus "i \<in> {0 ..< rlength \<pi>}" using a by auto
      qed
    qed
  next
    assume b: "bclaim (rlength \<pi>) (fclaim_norm c)"
    show "\<forall>(f, i) \<in> F.claimd c. i < rlength \<pi>"
    proof (intro ballI)
      fix x assume x: "x \<in> F.claimd c"
      obtain f i where xe: "x = (f, i)" by (cases x) auto
      have "(f, i) \<in> F.claimd (fclaim_norm c)" using x xe by (simp add: fclaim_norm_claimd)
      then obtain p where p: "p \<in> set (fclaim_norm c)" and i: "i \<in> rdenot (snd p)"
        unfolding F.claimd_def by auto
      have "i < rlength \<pi>" using b p i unfolding bclaim_def by fastforce
      thus "case x of (f, i) \<Rightarrow> i < rlength \<pi>" unfolding xe by simp
    qed
  qed
  show ?thesis by (simp add: disj bnd)
qed

section \<open>The relabeler stations: @{const ExtendEq} and @{const FilterEq} over claims\<close>

text \<open>@{const CYL} is verbatim the right-hand side of @{thm [source] claim_relo_claimd}, so the
  extension operator's advance is ONE relocation, and the filter's advance passes the claim
  through untouched.  Both operators are stateless, so the run simulations need no threading.\<close>

lemma claim_relo_CYL:
  assumes sub: "set attrs \<subseteq> set out_attrs"
      and da: "distinct attrs" and do_: "distinct out_attrs"
  shows "A.claimd (claim_relo attrs out_attrs c) = CYL out_attrs attrs (A.claimd c)"
  unfolding CYL_def claim_relo_claimd[OF sub da do_] ..

fun exeq_step_c ::
  "nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> Formula.trm \<Rightarrow> 1 crinput \<Rightarrow> croutput list" where
  "exeq_step_c attrs out_attrs x t (CrVal k i v) =
     (if ext_ok attrs x t v then [CoVal i (ext_tuple attrs out_attrs x t v)] else [])"
| "exeq_step_c attrs out_attrs x t (CrAdv k c) = [CoAdv (claim_relo attrs out_attrs c)]"
| "exeq_step_c attrs out_attrs x t (CrTS i s) = []"

primcorec extendeq_op_c ::
  "nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> Formula.trm \<Rightarrow> (1 crinput, croutput) op" where
  "extendeq_op_c attrs out_attrs x t = Op (\<lambda>y.
     (exeq_step_c attrs out_attrs x t y, extendeq_op_c attrs out_attrs x t))"

lemma extendeq_op_c_step:
  assumes sub: "set attrs \<subseteq> set out_attrs"
      and da: "distinct attrs" and do_: "distinct out_attrs"
  shows "map rout_of (fst (step (extendeq_op_c attrs out_attrs x t) m))
           = fst (step (extendeq_op_r attrs out_attrs x t) (rin_of m))"
    and "snd (step (extendeq_op_c attrs out_attrs x t) m) = extendeq_op_c attrs out_attrs x t"
    and "snd (step (extendeq_op_r attrs out_attrs x t) (rin_of m))
           = extendeq_op_r attrs out_attrs x t"
  by (cases m; simp add: claim_relo_CYL[OF sub da do_])+

theorem extendeq_op_c_steps:
  assumes sub: "set attrs \<subseteq> set out_attrs"
      and da: "distinct attrs" and do_: "distinct out_attrs"
  shows "map rout_of (fst (steps (extendeq_op_c attrs out_attrs x t) ms))
           = fst (steps (extendeq_op_r attrs out_attrs x t) (map rin_of ms))"
proof (induct ms)
  case Nil thus ?case by simp
next
  case (Cons m ms)
  show ?case
    unfolding steps_Cons[of "extendeq_op_c attrs out_attrs x t" m]
              list.map(2) steps_Cons[of "extendeq_op_r attrs out_attrs x t" "rin_of m"]
    using extendeq_op_c_step[OF sub da do_, where m = m and x = x and t = t] Cons.hyps by simp
qed

fun feq_step_c ::
  "nat list \<Rightarrow> bool \<Rightarrow> Formula.trm \<Rightarrow> Formula.trm \<Rightarrow> 1 crinput \<Rightarrow> croutput list" where
  "feq_step_c attrs neg t1 t2 (CrVal k i v) =
     (if cond_eq neg t1 t2 attrs v then [CoVal i v] else [])"
| "feq_step_c attrs neg t1 t2 (CrAdv k c) = [CoAdv c]"
| "feq_step_c attrs neg t1 t2 (CrTS i s) = []"

primcorec filtereq_op_c ::
  "nat list \<Rightarrow> bool \<Rightarrow> Formula.trm \<Rightarrow> Formula.trm \<Rightarrow> (1 crinput, croutput) op" where
  "filtereq_op_c attrs neg t1 t2 = Op (\<lambda>y.
     (feq_step_c attrs neg t1 t2 y, filtereq_op_c attrs neg t1 t2))"

lemma filtereq_op_c_step:
  "map rout_of (fst (step (filtereq_op_c attrs neg t1 t2) m))
     = fst (step (filtereq_op_r attrs neg t1 t2) (rin_of m))"
  "snd (step (filtereq_op_c attrs neg t1 t2) m) = filtereq_op_c attrs neg t1 t2"
  "snd (step (filtereq_op_r attrs neg t1 t2) (rin_of m)) = filtereq_op_r attrs neg t1 t2"
  by (cases m; simp)+

theorem filtereq_op_c_steps:
  "map rout_of (fst (steps (filtereq_op_c attrs neg t1 t2) ms))
     = fst (steps (filtereq_op_r attrs neg t1 t2) (map rin_of ms))"
proof (induct ms)
  case Nil thus ?case by simp
next
  case (Cons m ms)
  show ?case
    unfolding steps_Cons[of "filtereq_op_c attrs neg t1 t2" m]
              list.map(2) steps_Cons[of "filtereq_op_r attrs neg t1 t2" "rin_of m"]
    using filtereq_op_c_step[of attrs neg t1 t2 m] Cons.hyps by simp
qed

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

definition asels_cover :: "asel list \<Rightarrow> bool" where
  "asels_cover as \<longleftrightarrow>
     (\<forall>a' \<in> set (fold (\<lambda>a acc. asels_inter (asel_compl a) acc) as [AAny]). asel_empty a')"

lemma fold_compl_inter_aden:
  "aden (fold (\<lambda>a acc. asels_inter (asel_compl a) acc) as acc0)
     = (\<Inter>a \<in> set as. - adenot a) \<inter> aden acc0"
proof (induct as arbitrary: acc0)
  case Nil thus ?case by simp
next
  case (Cons a as)
  have "aden (fold (\<lambda>a acc. asels_inter (asel_compl a) acc) (a # as) acc0)
          = aden (fold (\<lambda>a acc. asels_inter (asel_compl a) acc) as
              (asels_inter (asel_compl a) acc0))"
    by simp
  also have "... = (\<Inter>a' \<in> set as. - adenot a') \<inter> aden (asels_inter (asel_compl a) acc0)"
    by (rule Cons.hyps)
  also have "... = (\<Inter>a' \<in> set as. - adenot a') \<inter> (- adenot a \<inter> aden acc0)"
    unfolding asels_inter_correct aden_compl ..
  finally show ?case by auto
qed

lemma asels_cover_correct: "asels_cover as \<longleftrightarrow> (\<Union>a \<in> set as. adenot a) = UNIV"
proof -
  have F: "aden (fold (\<lambda>a acc. asels_inter (asel_compl a) acc) as [AAny])
             = - (\<Union>a \<in> set as. adenot a)"
    unfolding fold_compl_inter_aden by (auto simp: aden_def)
  have "asels_cover as
          \<longleftrightarrow> aden (fold (\<lambda>a acc. asels_inter (asel_compl a) acc) as [AAny]) = {}"
    unfolding asels_cover_def aden_def using asel_empty_correct by auto
  also have "... \<longleftrightarrow> (\<Union>a \<in> set as. adenot a) = UNIV"
    unfolding F by auto
  finally show ?thesis .
qed

definition claim_full_at :: "(asel \<times> region) list \<Rightarrow> nat \<Rightarrow> bool" where
  "claim_full_at c i = asels_cover (map fst (filter (\<lambda>p. region_mem (snd p) i) c))"

lemma claim_full_at_correct: "claim_full_at c i \<longleftrightarrow> (\<forall>w. (w, i) \<in> A.claimd c)"
proof -
  have seteq: "set (map fst (filter (\<lambda>p. region_mem (snd p) i) c))
                 = fst ` {p \<in> set c. i \<in> rdenot (snd p)}"
    by (auto simp: region_mem_correct)
  have "claim_full_at c i
          \<longleftrightarrow> (\<Union>a \<in> fst ` {p \<in> set c. i \<in> rdenot (snd p)}. adenot a) = UNIV"
    unfolding claim_full_at_def asels_cover_correct seteq ..
  also have "... \<longleftrightarrow> (\<forall>w. \<exists>p \<in> set c. w \<in> adenot (fst p) \<and> i \<in> rdenot (snd p))"
  proof (rule iffI)
    assume U: "(\<Union>a \<in> fst ` {p \<in> set c. i \<in> rdenot (snd p)}. adenot a) = UNIV"
    show "\<forall>w. \<exists>p \<in> set c. w \<in> adenot (fst p) \<and> i \<in> rdenot (snd p)"
    proof
      fix w
      have "w \<in> (\<Union>a \<in> fst ` {p \<in> set c. i \<in> rdenot (snd p)}. adenot a)" using U by simp
      then obtain p where "p \<in> set c" and "i \<in> rdenot (snd p)" and "w \<in> adenot (fst p)"
        by auto
      thus "\<exists>p \<in> set c. w \<in> adenot (fst p) \<and> i \<in> rdenot (snd p)" by auto
    qed
  next
    assume A: "\<forall>w. \<exists>p \<in> set c. w \<in> adenot (fst p) \<and> i \<in> rdenot (snd p)"
    show "(\<Union>a \<in> fst ` {p \<in> set c. i \<in> rdenot (snd p)}. adenot a) = UNIV"
    proof (rule set_eqI)
      fix w
      obtain p where "p \<in> set c" and "w \<in> adenot (fst p)" and "i \<in> rdenot (snd p)"
        using A by blast
      thus "w \<in> (\<Union>a \<in> fst ` {p \<in> set c. i \<in> rdenot (snd p)}. adenot a) \<longleftrightarrow> w \<in> UNIV"
        by force
    qed
  qed
  also have "... \<longleftrightarrow> (\<forall>w. (w, i) \<in> A.claimd c)"
    unfolding A.claimd_def by auto
  finally show ?thesis .
qed

section \<open>The seventh station: @{const AntiJoin} over claims\<close>

text \<open>The last station before the temporal family.  The projection the network instantiates is
  @{const perm_tuple} between the children's layouts, so both advance emissions are relocated
  intersections; the value branch's tests against the accumulated sets become @{const claim_mem}
  and @{const claim_full_at}, and the buffer surgery is verbatim.  Only the left channel's arity
  purity is threaded: it is the non-relocated side of both intersections.\<close>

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

fun antijoin_step_c ::
  "(2 \<Rightarrow> (asel \<times> region) list) \<Rightarrow> (2 \<Rightarrow> nat list)
     \<Rightarrow> (2 \<Rightarrow> (tp \<rightharpoonup> event_data list list)) \<Rightarrow> 2 crinput
     \<Rightarrow> croutput list \<times> ((2 \<Rightarrow> (asel \<times> region) list) \<times> (2 \<Rightarrow> (tp \<rightharpoonup> event_data list list)))" where
  "antijoin_step_c DN attrs bufs (CrVal k i v) =
     (if k = 1 \<and> claim_mem (perm_tuple (attrs 1) (attrs 2) v) i (DN 2)
      then (if perm_tuple (attrs 1) (attrs 2) v \<in> set (get_buf_epoch 2 i bufs)
            then ([], (DN, bufs)) else ([CoVal i v], (DN, bufs)))
      else ([], (DN,
        (if k = 1
         then if perm_tuple (attrs 1) (attrs 2) v \<in> set (get_buf_epoch 2 i bufs)
              then bufs else add_to_buf k i v bufs
         else (if claim_full_at (DN 1) i then bufs else add_to_buf k i v bufs)
                (1 := (bufs 1)(i \<mapsto> [v' \<leftarrow> get_buf_epoch 1 i bufs.
                        perm_tuple (attrs 1) (attrs 2) v' \<noteq> v]))))))"
| "antijoin_step_c DN attrs bufs (CrAdv k c) =
     (if k = 2
      then (concat (map (\<lambda>tp. map (CoVal tp) [v' \<leftarrow> get_buf_epoch 1 tp bufs.
                claim_mem (perm_tuple (attrs 1) (attrs 2) v') tp c])
              [0 ..< cbound c])
            @ [CoAdv (A.claim_inter (DN 1) (claim_relo (attrs 2) (attrs 1) c))],
            (DN(k := A.claim_union (DN k) c),
             bufs(1 := (\<lambda>tp. map_option (filter (\<lambda>v'. \<not> claim_mem
                    (perm_tuple (attrs 1) (attrs 2) v') tp c)) (bufs 1 tp)))))
      else ([CoAdv (A.claim_inter c (claim_relo (attrs 2) (attrs 1) (DN 2)))],
            (DN(k := A.claim_union (DN k) c),
             bufs(2 := (\<lambda>tp. if claim_full_at (A.claim_union (DN 1) c) tp
                             then None else bufs 2 tp)))))"
| "antijoin_step_c DN attrs bufs (CrTS i t) = ([], (DN, bufs))"

primcorec antijoin_op_c ::
  "(2 \<Rightarrow> (asel \<times> region) list) \<Rightarrow> (2 \<Rightarrow> nat list)
     \<Rightarrow> (2 \<Rightarrow> (tp \<rightharpoonup> event_data list list)) \<Rightarrow> (2 crinput, croutput) op" where
  "antijoin_op_c DN attrs bufs = Op (\<lambda>x.
     (fst (antijoin_step_c DN attrs bufs x),
      antijoin_op_c (fst (snd (antijoin_step_c DN attrs bufs x))) attrs
                    (snd (snd (antijoin_step_c DN attrs bufs x)))))"

lemma antijoin_op_c_step:
  assumes DN: "\<And>k. A.claimd (DN k) = dn k"
      and sub: "set (attrs 2) \<subseteq> set (attrs 1)"
      and d1: "distinct (attrs 1)" and d2: "distinct (attrs 2)"
      and p1: "tpure (length (attrs 1)) (DN 1)"
      and fin: "finite (dom (bufs (1::2)))"
      and mb: "\<And>k c. m = CrAdv k c \<Longrightarrow>
                 tpure (length (attrs k)) c \<and> (k \<noteq> 2 \<longrightarrow> tpure (length (attrs 1)) c)"
  obtains DN' bufs' where
    "map rout_of (fst (step (antijoin_op_c DN attrs bufs) m))
       = fst (step (antijoin_op_r dn (perm_tuple (attrs 1) (attrs 2)) bufs) (rin_of m))"
    and "snd (step (antijoin_op_c DN attrs bufs) m) = antijoin_op_c DN' attrs bufs'"
    and "snd (step (antijoin_op_r dn (perm_tuple (attrs 1) (attrs 2)) bufs) (rin_of m))
           = antijoin_op_r (\<lambda>k. A.claimd (DN' k)) (perm_tuple (attrs 1) (attrs 2)) bufs'"
    and "tpure (length (attrs 1)) (DN' 1)"
    and "finite (dom (bufs' (1::2)))"
proof -
  have dneq: "dn = (\<lambda>k. A.claimd (DN k))" using DN by (auto simp: fun_eq_iff)
  show ?thesis
  proof (cases m)
    case (CrVal k i v)
    let ?bufs' = "(if k = 1
         then if perm_tuple (attrs 1) (attrs 2) v \<in> set (get_buf_epoch 2 i bufs)
              then bufs else add_to_buf k i v bufs
         else (if claim_full_at (DN 1) i then bufs else add_to_buf k i v bufs)
                (1 := (bufs 1)(i \<mapsto> [v' \<leftarrow> get_buf_epoch 1 i bufs.
                        perm_tuple (attrs 1) (attrs 2) v' \<noteq> v])))"
    let ?bufsR = "(if k = 1 \<and> claim_mem (perm_tuple (attrs 1) (attrs 2) v) i (DN 2)
                   then bufs else ?bufs')"
    show ?thesis
    proof (rule that[of DN ?bufsR])
      show "map rout_of (fst (step (antijoin_op_c DN attrs bufs) m))
              = fst (step (antijoin_op_r dn (perm_tuple (attrs 1) (attrs 2)) bufs) (rin_of m))"
        unfolding CrVal dneq
        by (simp add: claim_mem_correct claim_full_at_correct)
      show "snd (step (antijoin_op_c DN attrs bufs) m) = antijoin_op_c DN attrs ?bufsR"
        unfolding CrVal by (simp add: claim_mem_correct)
      show "snd (step (antijoin_op_r dn (perm_tuple (attrs 1) (attrs 2)) bufs) (rin_of m))
              = antijoin_op_r (\<lambda>k. A.claimd (DN k)) (perm_tuple (attrs 1) (attrs 2)) ?bufsR"
        unfolding CrVal dneq
        by (simp add: claim_mem_correct claim_full_at_correct)
      show "tpure (length (attrs 1)) (DN 1)" by (rule p1)
      show "finite (dom (?bufsR (1::2)))"
        using fin by (auto simp: finite_dom_add_to_buf)
    qed
  next
    case (CrAdv k c)
    have pc: "tpure (length (attrs k)) c"
      and pcx: "k \<noteq> 2 \<Longrightarrow> tpure (length (attrs 1)) c" using mb CrAdv by blast+
    let ?DN' = "DN(k := A.claim_union (DN k) c)"
    have p1': "tpure (length (attrs 1)) (?DN' 1)"
      using p1 pc tpure_union by (cases "k = 1") auto
    show ?thesis
    proof (cases "k = 2")
      case True
      let ?bufs' = "bufs(1 := (\<lambda>tp. map_option (filter (\<lambda>v'. \<not> claim_mem
                      (perm_tuple (attrs 1) (attrs 2) v') tp c)) (bufs 1 tp)))"
      show ?thesis
      proof (rule that[of ?DN' ?bufs'])
        have e: "A.claimd (A.claim_inter (DN 1) (claim_relo (attrs 2) (attrs 1) c))
                   = {(u, i). (u, i) \<in> A.claimd (DN 1)
                       \<and> (perm_tuple (attrs 1) (attrs 2) u, i) \<in> A.claimd c}"
          by (rule claim_inter_relo[OF sub d2 d1 p1])
        have scan: "concat (map (\<lambda>tp. map (routput.Val tp) (filter (\<lambda>v'.
                       (perm_tuple (attrs 1) (attrs 2) v', tp) \<in> A.claimd c)
                       (get_buf_epoch 1 tp bufs))) [0 ..< cbound c])
                  = concat (map (\<lambda>tp. map (routput.Val tp) (filter (\<lambda>v'.
                       (perm_tuple (attrs 1) (attrs 2) v', tp) \<in> A.claimd c)
                       (get_buf_epoch 1 tp bufs))) (sorted_list_of_set (dom (bufs (1::2)))))"
        proof (rule buf_scan_cbound)
          show "finite (dom (bufs (1::2)))" by (rule fin)
        next
          fix tp v'
          assume "v' \<in> set (get_buf_epoch 1 tp bufs)"
            and mem: "(perm_tuple (attrs 1) (attrs 2) v', tp) \<in> A.claimd c"
          show "tp < cbound c" by (rule claimd_bclaim_lt[OF bclaim_cbound mem])
        qed
        show "map rout_of (fst (step (antijoin_op_c DN attrs bufs) m))
                = fst (step (antijoin_op_r dn (perm_tuple (attrs 1) (attrs 2)) bufs) (rin_of m))"
          unfolding CrAdv dneq using True
          by (simp add: e claim_mem_correct map_concat comp_def scan)
        show "finite (dom (?bufs' (1::2)))"
          using fin by (simp add: finite_dom_mapopt)
        show "snd (step (antijoin_op_c DN attrs bufs) m) = antijoin_op_c ?DN' attrs ?bufs'"
          unfolding CrAdv using True by (simp add: claim_mem_correct)
        have a1: "((\<lambda>k'. A.claimd (DN k'))(2 := A.claimd (DN 2) \<union> A.claimd c))
                    = (\<lambda>k'. A.claimd (?DN' k'))"
          using True by (auto simp: fun_eq_iff A.claim_union_correct)
        have a2: "bufs(1 := (\<lambda>tp. map_option (filter (\<lambda>v'.
                     (perm_tuple (attrs 1) (attrs 2) v', tp) \<notin> A.claimd c)) (bufs 1 tp)))
                    = ?bufs'"
          by (simp add: fun_eq_iff claim_mem_correct)
        show "snd (step (antijoin_op_r dn (perm_tuple (attrs 1) (attrs 2)) bufs) (rin_of m))
                = antijoin_op_r (\<lambda>k'. A.claimd (?DN' k')) (perm_tuple (attrs 1) (attrs 2)) ?bufs'"
          unfolding CrAdv dneq using True by (simp add: a1 a2)
        show "tpure (length (attrs 1)) (?DN' 1)" by (rule p1')
      qed
    next
      case False
      have pc1: "tpure (length (attrs 1)) c" using pcx False by blast
      let ?bufs' = "bufs(2 := (\<lambda>tp. if claim_full_at (A.claim_union (DN 1) c) tp
                                    then None else bufs 2 tp))"
      show ?thesis
      proof (rule that[of ?DN' ?bufs'])
        have e: "A.claimd (A.claim_inter c (claim_relo (attrs 2) (attrs 1) (DN 2)))
                   = {(u, i). (u, i) \<in> A.claimd c
                       \<and> (perm_tuple (attrs 1) (attrs 2) u, i) \<in> A.claimd (DN 2)}"
          by (rule claim_inter_relo[OF sub d2 d1 pc1])
        show "map rout_of (fst (step (antijoin_op_c DN attrs bufs) m))
                = fst (step (antijoin_op_r dn (perm_tuple (attrs 1) (attrs 2)) bufs) (rin_of m))"
          unfolding CrAdv dneq using False by (simp add: e)
        show "snd (step (antijoin_op_c DN attrs bufs) m) = antijoin_op_c ?DN' attrs ?bufs'"
          unfolding CrAdv using False by simp
        have a1: "((\<lambda>k'. A.claimd (DN k'))(k := A.claimd (DN k) \<union> A.claimd c))
                    = (\<lambda>k'. A.claimd (?DN' k'))"
          by (auto simp: fun_eq_iff A.claim_union_correct)
        have a2: "(\<lambda>tp. if \<forall>w. (w, tp) \<in> A.claimd (DN 1) \<or> (w, tp) \<in> A.claimd c
                        then None else bufs 2 tp)
                    = (\<lambda>tp. if claim_full_at (A.claim_union (DN 1) c) tp
                            then None else bufs 2 tp)"
          by (simp add: fun_eq_iff claim_full_at_correct A.claim_union_correct)
        show "snd (step (antijoin_op_r dn (perm_tuple (attrs 1) (attrs 2)) bufs) (rin_of m))
                = antijoin_op_r (\<lambda>k'. A.claimd (?DN' k')) (perm_tuple (attrs 1) (attrs 2)) ?bufs'"
          unfolding CrAdv dneq using False by (simp add: a1 a2)
        show "tpure (length (attrs 1)) (?DN' 1)" by (rule p1')
        show "finite (dom (?bufs' (1::2)))" using fin by simp
      qed
    qed
  next
    case (CrTS i t)
    show ?thesis
    proof (rule that[of DN bufs])
      show "map rout_of (fst (step (antijoin_op_c DN attrs bufs) m))
              = fst (step (antijoin_op_r dn (perm_tuple (attrs 1) (attrs 2)) bufs) (rin_of m))"
        unfolding CrTS by simp
      show "snd (step (antijoin_op_c DN attrs bufs) m) = antijoin_op_c DN attrs bufs"
        unfolding CrTS by simp
      show "snd (step (antijoin_op_r dn (perm_tuple (attrs 1) (attrs 2)) bufs) (rin_of m))
              = antijoin_op_r (\<lambda>k. A.claimd (DN k)) (perm_tuple (attrs 1) (attrs 2)) bufs"
        unfolding CrTS dneq by simp
      show "tpure (length (attrs 1)) (DN 1)" by (rule p1)
      show "finite (dom (bufs (1::2)))" by (rule fin)
    qed
  qed
qed

theorem antijoin_op_c_steps:
  assumes DN: "\<And>k. A.claimd (DN k) = dn k"
      and sub: "set (attrs 2) \<subseteq> set (attrs 1)"
      and d1: "distinct (attrs 1)" and d2: "distinct (attrs 2)"
      and p1: "tpure (length (attrs 1)) (DN 1)"
      and fin: "finite (dom (bufs (1::2)))"
      and mbs: "\<forall>k c. CrAdv k c \<in> set ms \<longrightarrow>
                  tpure (length (attrs k)) c \<and> (k \<noteq> 2 \<longrightarrow> tpure (length (attrs 1)) c)"
  shows "map rout_of (fst (steps (antijoin_op_c DN attrs bufs) ms))
           = fst (steps (antijoin_op_r dn (perm_tuple (attrs 1) (attrs 2)) bufs)
                        (map rin_of ms))
       \<and> (\<exists>DN' bufs'. snd (steps (antijoin_op_c DN attrs bufs) ms)
             = antijoin_op_c DN' attrs bufs'
           \<and> snd (steps (antijoin_op_r dn (perm_tuple (attrs 1) (attrs 2)) bufs)
                        (map rin_of ms))
               = antijoin_op_r (\<lambda>k. A.claimd (DN' k)) (perm_tuple (attrs 1) (attrs 2)) bufs')"
  using DN p1 fin mbs
proof (induct ms arbitrary: DN dn bufs)
  case Nil
  have "antijoin_op_r dn (perm_tuple (attrs 1) (attrs 2)) bufs
          = antijoin_op_r (\<lambda>k. A.claimd (DN k)) (perm_tuple (attrs 1) (attrs 2)) bufs"
    by (simp add: fun_eq_iff Nil.prems(1))
  thus ?case by auto
next
  case (Cons m ms)
  have mb: "\<And>k c. m = CrAdv k c \<Longrightarrow>
              tpure (length (attrs k)) c \<and> (k \<noteq> 2 \<longrightarrow> tpure (length (attrs 1)) c)"
    using Cons.prems(4) by auto
  obtain DN1 bufs1 where
    o1: "map rout_of (fst (step (antijoin_op_c DN attrs bufs) m))
           = fst (step (antijoin_op_r dn (perm_tuple (attrs 1) (attrs 2)) bufs) (rin_of m))"
    and s1: "snd (step (antijoin_op_c DN attrs bufs) m) = antijoin_op_c DN1 attrs bufs1"
    and r1: "snd (step (antijoin_op_r dn (perm_tuple (attrs 1) (attrs 2)) bufs) (rin_of m))
               = antijoin_op_r (\<lambda>k. A.claimd (DN1 k)) (perm_tuple (attrs 1) (attrs 2)) bufs1"
    and pp1: "tpure (length (attrs 1)) (DN1 1)"
    and ff1: "finite (dom (bufs1 (1::2)))"
    using antijoin_op_c_step[where DN = DN and dn = dn and attrs = attrs
            and bufs = bufs and m = m,
            OF Cons.prems(1) sub d1 d2 Cons.prems(2) Cons.prems(3) mb] by blast
  have tails: "\<forall>k c. CrAdv k c \<in> set ms \<longrightarrow>
                 tpure (length (attrs k)) c \<and> (k \<noteq> 2 \<longrightarrow> tpure (length (attrs 1)) c)"
    using Cons.prems(4) by auto
  have IH: "map rout_of (fst (steps (antijoin_op_c DN1 attrs bufs1) ms))
              = fst (steps (antijoin_op_r (\<lambda>k. A.claimd (DN1 k))
                            (perm_tuple (attrs 1) (attrs 2)) bufs1) (map rin_of ms))
          \<and> (\<exists>DN' bufs'. snd (steps (antijoin_op_c DN1 attrs bufs1) ms)
                = antijoin_op_c DN' attrs bufs'
             \<and> snd (steps (antijoin_op_r (\<lambda>k. A.claimd (DN1 k))
                           (perm_tuple (attrs 1) (attrs 2)) bufs1) (map rin_of ms))
                 = antijoin_op_r (\<lambda>k. A.claimd (DN' k)) (perm_tuple (attrs 1) (attrs 2)) bufs')"
    by (rule Cons.hyps[where dn = "\<lambda>k. A.claimd (DN1 k)" and DN = DN1 and bufs = bufs1,
          OF refl pp1 ff1 tails])
  show ?case
    unfolding steps_Cons[of "antijoin_op_c DN attrs bufs" m]
              list.map(2)
              steps_Cons[of "antijoin_op_r dn (perm_tuple (attrs 1) (attrs 2)) bufs" "rin_of m"]
    using o1 s1 r1 IH by auto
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

definition claim_since_o ::
  "nat list \<Rightarrow> nat list \<Rightarrow> \<I> \<Rightarrow> obs_seq
     \<Rightarrow> (asel \<times> region) list \<Rightarrow> (asel \<times> region) list \<Rightarrow> (asel \<times> region) list" where
  "claim_since_o a\<alpha> a\<beta> I obs CA CB =
     A.claim_inter [(ACell (any_cell (length a\<beta>)), Region (obs_lit_bound obs) [])]
       (claim_sweep (region_since_o I obs) (claim_relo a\<alpha> a\<beta> CA) CB)"

definition claim_until_o ::
  "nat list \<Rightarrow> nat list \<Rightarrow> \<I> \<Rightarrow> obs_seq
     \<Rightarrow> (asel \<times> region) list \<Rightarrow> (asel \<times> region) list \<Rightarrow> (asel \<times> region) list" where
  "claim_until_o a\<alpha> a\<beta> I obs CA CB =
     A.claim_inter [(ACell (any_cell (length a\<beta>)), Region (obs_lit_bound obs) [])]
       (claim_sweep (region_until_o I obs) (claim_relo a\<alpha> a\<beta> CA) CB)"

lemma claimd_arity_slab:
  "A.claimd [(ACell (any_cell L), Region B [])] = {(t, i). length t = L \<and> i < B}"
  by (auto simp: A.claimd_def)

theorem claim_since_o_settled:
  assumes sub: "set a\<alpha> \<subseteq> set a\<beta>" and da: "distinct a\<alpha>" and db: "distinct a\<beta>"
  shows "A.claimd (claim_since_o a\<alpha> a\<beta> I obs CA CB)
           = since_settled_o (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>)
               (A.claimd CA) (A.claimd CB)"
proof -
  have main: "(t, i) \<in> A.claimd (claim_since_o a\<alpha> a\<beta> I obs CA CB)
                \<longleftrightarrow> (t, i) \<in> since_settled_o (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>)
                      (A.claimd CA) (A.claimd CB)" for t i
  proof
    assume "(t, i) \<in> A.claimd (claim_since_o a\<alpha> a\<beta> I obs CA CB)"
    hence slab: "(t, i) \<in> A.claimd [(ACell (any_cell (length a\<beta>)),
                    Region (obs_lit_bound obs) [])]"
      and swp: "(t, i) \<in> A.claimd (claim_sweep (region_since_o I obs)
                    (claim_relo a\<alpha> a\<beta> CA) CB)"
      unfolding claim_since_o_def A.claim_inter_correct by auto
    have lt: "length t = length a\<beta>" using slab unfolding claimd_arity_slab by simp
    have RA: "rdenot (tregion t (claim_relo a\<alpha> a\<beta> CA))
                = {k. (perm_tuple a\<beta> a\<alpha> t, k) \<in> A.claimd CA}"
      unfolding tregion_denot claim_relo_claimd[OF sub da db] using lt by auto
    have RB: "rdenot (tregion t CB) = {j. (t, j) \<in> A.claimd CB}"
      by (rule tregion_denot)
    have "i \<in> rdenot (region_since_o I obs (tregion t (claim_relo a\<alpha> a\<beta> CA))
                       (tregion t CB))"
      using swp unfolding claim_sweep_correct by simp
    hence P: "obs_known obs i \<and> (\<forall>j \<le> i. \<not> ofail I obs i j \<longrightarrow>
            obs_known obs j \<and> (t, j) \<in> A.claimd CB
            \<and> (\<forall>k \<in> {j<..i}. (perm_tuple a\<beta> a\<alpha> t, k) \<in> A.claimd CA))"
      unfolding region_since_o_def region_of_pred_correct RA RB by auto
    show "(t, i) \<in> since_settled_o (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>)
            (A.claimd CA) (A.claimd CB)"
      unfolding since_settled_o_def using lt P by auto
  next
    assume "(t, i) \<in> since_settled_o (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>)
              (A.claimd CA) (A.claimd CB)"
    hence lt: "length t = length a\<beta>"
      and P: "obs_known obs i \<and> (\<forall>j \<le> i. \<not> ofail I obs i j \<longrightarrow>
            obs_known obs j \<and> (t, j) \<in> A.claimd CB
            \<and> (\<forall>k \<in> {j<..i}. (perm_tuple a\<beta> a\<alpha> t, k) \<in> A.claimd CA))"
      unfolding since_settled_o_def by auto
    have ib: "i < obs_lit_bound obs" using P obs_known_lt_bound by blast
    have slab: "(t, i) \<in> A.claimd [(ACell (any_cell (length a\<beta>)),
                    Region (obs_lit_bound obs) [])]"
      unfolding claimd_arity_slab using lt ib by simp
    have RA: "rdenot (tregion t (claim_relo a\<alpha> a\<beta> CA))
                = {k. (perm_tuple a\<beta> a\<alpha> t, k) \<in> A.claimd CA}"
      unfolding tregion_denot claim_relo_claimd[OF sub da db] using lt by auto
    have RB: "rdenot (tregion t CB) = {j. (t, j) \<in> A.claimd CB}"
      by (rule tregion_denot)
    have "i \<in> rdenot (region_since_o I obs (tregion t (claim_relo a\<alpha> a\<beta> CA))
                       (tregion t CB))"
      unfolding region_since_o_def region_of_pred_correct RA RB using ib P by auto
    hence "(t, i) \<in> A.claimd (claim_sweep (region_since_o I obs)
                    (claim_relo a\<alpha> a\<beta> CA) CB)"
      unfolding claim_sweep_correct by simp
    thus "(t, i) \<in> A.claimd (claim_since_o a\<alpha> a\<beta> I obs CA CB)"
      unfolding claim_since_o_def A.claim_inter_correct using slab by auto
  qed
  show ?thesis
  proof (rule set_eqI)
    fix x show "x \<in> A.claimd (claim_since_o a\<alpha> a\<beta> I obs CA CB)
                  \<longleftrightarrow> x \<in> since_settled_o (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>)
                        (A.claimd CA) (A.claimd CB)"
    proof (cases x)
      case (Pair t i)
      show ?thesis unfolding Pair using main[of t i] by simp
    qed
  qed
qed

theorem claim_until_o_settled:
  assumes sub: "set a\<alpha> \<subseteq> set a\<beta>" and da: "distinct a\<alpha>" and db: "distinct a\<beta>"
  shows "A.claimd (claim_until_o a\<alpha> a\<beta> I obs CA CB)
           = until_settled_o (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>)
               (A.claimd CA) (A.claimd CB)"
proof -
  have main: "(t, i) \<in> A.claimd (claim_until_o a\<alpha> a\<beta> I obs CA CB)
                \<longleftrightarrow> (t, i) \<in> until_settled_o (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>)
                      (A.claimd CA) (A.claimd CB)" for t i
  proof
    assume "(t, i) \<in> A.claimd (claim_until_o a\<alpha> a\<beta> I obs CA CB)"
    hence slab: "(t, i) \<in> A.claimd [(ACell (any_cell (length a\<beta>)),
                    Region (obs_lit_bound obs) [])]"
      and swp: "(t, i) \<in> A.claimd (claim_sweep (region_until_o I obs)
                    (claim_relo a\<alpha> a\<beta> CA) CB)"
      unfolding claim_until_o_def A.claim_inter_correct by auto
    have lt: "length t = length a\<beta>" using slab unfolding claimd_arity_slab by simp
    have RA: "rdenot (tregion t (claim_relo a\<alpha> a\<beta> CA))
                = {k. (perm_tuple a\<beta> a\<alpha> t, k) \<in> A.claimd CA}"
      unfolding tregion_denot claim_relo_claimd[OF sub da db] using lt by auto
    have RB: "rdenot (tregion t CB) = {j. (t, j) \<in> A.claimd CB}"
      by (rule tregion_denot)
    have "i \<in> rdenot (region_until_o I obs (tregion t (claim_relo a\<alpha> a\<beta> CA))
                       (tregion t CB))"
      using swp unfolding claim_sweep_correct by simp
    hence P: "obs_known obs i \<and> (\<forall>j. i \<le> j \<longrightarrow> \<not> oufail I obs i j \<longrightarrow>
            obs_known obs j \<and> (t, j) \<in> A.claimd CB
            \<and> (\<forall>k \<in> {i..<j}. (perm_tuple a\<beta> a\<alpha> t, k) \<in> A.claimd CA))"
      unfolding region_until_o_def region_of_pred_correct RA RB by auto
    show "(t, i) \<in> until_settled_o (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>)
            (A.claimd CA) (A.claimd CB)"
      unfolding until_settled_o_def using lt P by auto
  next
    assume "(t, i) \<in> until_settled_o (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>)
              (A.claimd CA) (A.claimd CB)"
    hence lt: "length t = length a\<beta>"
      and P: "obs_known obs i \<and> (\<forall>j. i \<le> j \<longrightarrow> \<not> oufail I obs i j \<longrightarrow>
            obs_known obs j \<and> (t, j) \<in> A.claimd CB
            \<and> (\<forall>k \<in> {i..<j}. (perm_tuple a\<beta> a\<alpha> t, k) \<in> A.claimd CA))"
      unfolding until_settled_o_def by auto
    have ib: "i < obs_lit_bound obs" using P obs_known_lt_bound by blast
    have slab: "(t, i) \<in> A.claimd [(ACell (any_cell (length a\<beta>)),
                    Region (obs_lit_bound obs) [])]"
      unfolding claimd_arity_slab using lt ib by simp
    have RA: "rdenot (tregion t (claim_relo a\<alpha> a\<beta> CA))
                = {k. (perm_tuple a\<beta> a\<alpha> t, k) \<in> A.claimd CA}"
      unfolding tregion_denot claim_relo_claimd[OF sub da db] using lt by auto
    have RB: "rdenot (tregion t CB) = {j. (t, j) \<in> A.claimd CB}"
      by (rule tregion_denot)
    have "i \<in> rdenot (region_until_o I obs (tregion t (claim_relo a\<alpha> a\<beta> CA))
                       (tregion t CB))"
      unfolding region_until_o_def region_of_pred_correct RA RB using ib P by auto
    hence "(t, i) \<in> A.claimd (claim_sweep (region_until_o I obs)
                    (claim_relo a\<alpha> a\<beta> CA) CB)"
      unfolding claim_sweep_correct by simp
    thus "(t, i) \<in> A.claimd (claim_until_o a\<alpha> a\<beta> I obs CA CB)"
      unfolding claim_until_o_def A.claim_inter_correct using slab by auto
  qed
  show ?thesis
  proof (rule set_eqI)
    fix x show "x \<in> A.claimd (claim_until_o a\<alpha> a\<beta> I obs CA CB)
                  \<longleftrightarrow> x \<in> until_settled_o (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>)
                        (A.claimd CA) (A.claimd CB)"
    proof (cases x)
      case (Pair t i)
      show ?thesis unfolding Pair using main[of t i] by simp
    qed
  qed
qed

lemma bclaim_claim_since_o:
  "bclaim (obs_lit_bound obs) (claim_since_o a\<alpha> a\<beta> I obs CA CB)"
  unfolding claim_since_o_def by (intro bclaim_inter1) (auto simp: bclaim_def)

lemma bclaim_claim_until_o:
  "bclaim (obs_lit_bound obs) (claim_until_o a\<alpha> a\<beta> I obs CA CB)"
  unfolding claim_until_o_def by (intro bclaim_inter1) (auto simp: bclaim_def)

section \<open>The eighth station: @{const Since} over claims\<close>

text \<open>The state is @{term "(obs, CA, CB, v\<alpha>, v\<beta>)"}: the observation sequence and the verdict
  buffers verbatim, the two accumulated settled sets as claims.  Every branch mirrors
  @{const since_op_r}: the value and timestamp verdicts are the SAME concrete computations,
  converted constructor for constructor, and each advance and timestamp emits the settled DELTA
  as a claim difference of two sweeps, whose bound is the sweep's own.\<close>

primrec co_val :: "event_data routput \<Rightarrow> croutput" where
  "co_val (routput.Val i v) = CoVal i v"
| "co_val (routput.Adv A) = CoAdv []"

lemma map_co_val_erase:
  assumes "\<And>x. x \<in> set xs \<Longrightarrow> \<exists>i v. x = routput.Val i v"
  shows "map (rout_of \<circ> co_val) xs = xs"
proof (rule map_idI)
  fix x assume "x \<in> set xs"
  then obtain i v where "x = routput.Val i v" using assms by blast
  thus "(rout_of \<circ> co_val) x = x" by simp
qed

lemma alpha_out_all_Val:
  "x \<in> set (alpha_out proj I obs v\<alpha> v\<beta> a k) \<Longrightarrow> \<exists>i v. x = routput.Val i v"
  by (auto simp: alpha_out_def split: if_splits)

lemma beta_out_all_Val:
  "x \<in> set (beta_out proj I obs v\<alpha> v\<beta> v j) \<Longrightarrow> \<exists>i w. x = routput.Val i w"
  by (auto simp: beta_out_def)

lemma ts_out_all_Val:
  "x \<in> set (ts_out proj I obs obs' v\<alpha> v\<beta>) \<Longrightarrow> \<exists>i w. x = routput.Val i w"
  by (auto simp: ts_out_def)

fun since_step_c ::
  "nat list \<Rightarrow> nat list \<Rightarrow> \<I> \<Rightarrow> obs_seq
     \<Rightarrow> (asel \<times> region) list \<Rightarrow> (asel \<times> region) list
     \<Rightarrow> (event_data list \<times> nat) list \<Rightarrow> (event_data list \<times> nat) list \<Rightarrow> 2 crinput
     \<Rightarrow> croutput list \<times> (obs_seq \<times> ((asel \<times> region) list \<times> (asel \<times> region) list)
          \<times> (event_data list \<times> nat) list \<times> (event_data list \<times> nat) list)" where
  "since_step_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> (CrVal k j v) =
     (if k = 1
      then (map co_val (alpha_out (perm_tuple a\<beta> a\<alpha>) I obs v\<alpha> v\<beta> v j),
            (obs, (CA, CB), (v, j) # v\<alpha>, v\<beta>))
      else (map co_val (beta_out (perm_tuple a\<beta> a\<alpha>) I obs v\<alpha> v\<beta> v j),
            (obs, (CA, CB), v\<alpha>, (v, j) # v\<beta>)))"
| "since_step_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> (CrAdv k c) =
     (if k = 1
      then ([CoAdv (A.claim_minus (obs_lit_bound obs)
              (claim_since_o a\<alpha> a\<beta> I obs (A.claim_union CA c) CB)
              (claim_since_o a\<alpha> a\<beta> I obs CA CB))],
            (obs, (A.claim_union CA c, CB), v\<alpha>, v\<beta>))
      else ([CoAdv (A.claim_minus (obs_lit_bound obs)
              (claim_since_o a\<alpha> a\<beta> I obs CA (A.claim_union CB c))
              (claim_since_o a\<alpha> a\<beta> I obs CA CB))],
            (obs, (CA, A.claim_union CB c), v\<alpha>, v\<beta>)))"
| "since_step_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> (CrTS i t) =
     (let obs' = insert_into_obsseq i t obs
      in (map co_val (ts_out (perm_tuple a\<beta> a\<alpha>) I obs obs' v\<alpha> v\<beta>)
            @ [CoAdv (A.claim_minus (obs_lit_bound obs')
                (claim_since_o a\<alpha> a\<beta> I obs' CA CB)
                (claim_since_o a\<alpha> a\<beta> I obs CA CB))],
          (obs', (CA, CB), v\<alpha>, v\<beta>)))"

primcorec since_op_c ::
  "nat list \<Rightarrow> nat list \<Rightarrow> \<I> \<Rightarrow> obs_seq
     \<Rightarrow> (asel \<times> region) list \<Rightarrow> (asel \<times> region) list
     \<Rightarrow> (event_data list \<times> nat) list \<Rightarrow> (event_data list \<times> nat) list
     \<Rightarrow> (2 crinput, croutput) op" where
  "since_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> = Op (\<lambda>y.
     (fst (since_step_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> y),
      (case snd (since_step_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> y) of
        (obs', (CA', CB'), v\<alpha>', v\<beta>') \<Rightarrow> since_op_c a\<alpha> a\<beta> I obs' CA' CB' v\<alpha>' v\<beta>')))"

lemma since_delta_erase:
  assumes sub: "set a\<alpha> \<subseteq> set a\<beta>" and da: "distinct a\<alpha>" and db: "distinct a\<beta>"
  shows "A.claimd (A.claim_minus (obs_lit_bound obs)
           (claim_since_o a\<alpha> a\<beta> I obs CA' CB') (claim_since_o a\<alpha> a\<beta> I obs CA CB))
       = since_settled_o (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>) (A.claimd CA') (A.claimd CB')
         - since_settled_o (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>) (A.claimd CA) (A.claimd CB)"
  unfolding A.claim_minus_correct[OF bclaim_claim_since_o]
    claim_since_o_settled[OF sub da db] ..

lemma since_delta_erase_ts:
  assumes sub: "set a\<alpha> \<subseteq> set a\<beta>" and da: "distinct a\<alpha>" and db: "distinct a\<beta>"
  shows "A.claimd (A.claim_minus (obs_lit_bound obs')
           (claim_since_o a\<alpha> a\<beta> I obs' CA CB) (claim_since_o a\<alpha> a\<beta> I obs CA CB))
       = since_settled_o (perm_tuple a\<beta> a\<alpha>) I obs' (length a\<beta>) (A.claimd CA) (A.claimd CB)
         - since_settled_o (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>) (A.claimd CA) (A.claimd CB)"
  unfolding A.claim_minus_correct[OF bclaim_claim_since_o]
    claim_since_o_settled[OF sub da db] ..

lemma since_op_c_step:
  assumes CAd: "A.claimd CA = dn\<alpha>" and CBd: "A.claimd CB = dn\<beta>"
      and sub: "set a\<alpha> \<subseteq> set a\<beta>" and da: "distinct a\<alpha>" and db: "distinct a\<beta>"
  obtains obs' CA' CB' v\<alpha>' v\<beta>' where
    "map rout_of (fst (step (since_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m))
       = fst (step (since_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                   (rin_of m))"
    and "snd (step (since_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
           = since_op_c a\<alpha> a\<beta> I obs' CA' CB' v\<alpha>' v\<beta>'"
    and "snd (step (since_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                   (rin_of m))
           = since_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs'
               (A.claimd CA') (A.claimd CB') v\<alpha>' v\<beta>'"
proof (cases m)
  case (CrVal k j v)
  show ?thesis
  proof (cases "k = 1")
    case True
    show ?thesis
    proof (rule that[of obs CA CB "(v, j) # v\<alpha>" v\<beta>])
      show "map rout_of (fst (step (since_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m))
              = fst (step (since_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                          (rin_of m))"
        unfolding CrVal using True
        by (simp add: map_co_val_erase[OF alpha_out_all_Val])
      show "snd (step (since_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
              = since_op_c a\<alpha> a\<beta> I obs CA CB ((v, j) # v\<alpha>) v\<beta>"
        unfolding CrVal using True by simp
      show "snd (step (since_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                      (rin_of m))
              = since_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                  (A.claimd CA) (A.claimd CB) ((v, j) # v\<alpha>) v\<beta>"
        unfolding CrVal using True by (simp add: CAd CBd)
    qed
  next
    case False
    show ?thesis
    proof (rule that[of obs CA CB v\<alpha> "(v, j) # v\<beta>"])
      show "map rout_of (fst (step (since_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m))
              = fst (step (since_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                          (rin_of m))"
        unfolding CrVal using False
        by (simp add: map_co_val_erase[OF beta_out_all_Val])
      show "snd (step (since_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
              = since_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> ((v, j) # v\<beta>)"
        unfolding CrVal using False by simp
      show "snd (step (since_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                      (rin_of m))
              = since_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                  (A.claimd CA) (A.claimd CB) v\<alpha> ((v, j) # v\<beta>)"
        unfolding CrVal using False by (simp add: CAd CBd)
    qed
  qed
next
  case (CrAdv k c)
  show ?thesis
  proof (cases "k = 1")
    case True
    show ?thesis
    proof (rule that[of obs "A.claim_union CA c" CB v\<alpha> v\<beta>])
      have e: "A.claimd (A.claim_minus (obs_lit_bound obs)
                 (claim_since_o a\<alpha> a\<beta> I obs (A.claim_union CA c) CB)
                 (claim_since_o a\<alpha> a\<beta> I obs CA CB))
             = since_settled_o (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>)
                 (dn\<alpha> \<union> A.claimd c) dn\<beta>
               - since_settled_o (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>) dn\<alpha> dn\<beta>"
        unfolding since_delta_erase[OF sub da db]
        by (simp add: A.claim_union_correct CAd CBd)
      show "map rout_of (fst (step (since_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m))
              = fst (step (since_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                          (rin_of m))"
        unfolding CrAdv using True by (simp add: e)
      show "snd (step (since_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
              = since_op_c a\<alpha> a\<beta> I obs (A.claim_union CA c) CB v\<alpha> v\<beta>"
        unfolding CrAdv using True by simp
      show "snd (step (since_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                      (rin_of m))
              = since_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                  (A.claimd (A.claim_union CA c)) (A.claimd CB) v\<alpha> v\<beta>"
        unfolding CrAdv using True by (simp add: A.claim_union_correct CAd CBd)
    qed
  next
    case False
    show ?thesis
    proof (rule that[of obs CA "A.claim_union CB c" v\<alpha> v\<beta>])
      have e: "A.claimd (A.claim_minus (obs_lit_bound obs)
                 (claim_since_o a\<alpha> a\<beta> I obs CA (A.claim_union CB c))
                 (claim_since_o a\<alpha> a\<beta> I obs CA CB))
             = since_settled_o (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>)
                 dn\<alpha> (dn\<beta> \<union> A.claimd c)
               - since_settled_o (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>) dn\<alpha> dn\<beta>"
        unfolding since_delta_erase[OF sub da db]
        by (simp add: A.claim_union_correct CAd CBd)
      show "map rout_of (fst (step (since_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m))
              = fst (step (since_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                          (rin_of m))"
        unfolding CrAdv using False by (simp add: e)
      show "snd (step (since_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
              = since_op_c a\<alpha> a\<beta> I obs CA (A.claim_union CB c) v\<alpha> v\<beta>"
        unfolding CrAdv using False by simp
      show "snd (step (since_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                      (rin_of m))
              = since_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                  (A.claimd CA) (A.claimd (A.claim_union CB c)) v\<alpha> v\<beta>"
        unfolding CrAdv using False by (simp add: A.claim_union_correct CAd CBd)
    qed
  qed
next
  case (CrTS i t)
  show ?thesis
  proof (rule that[of "insert_into_obsseq i t obs" CA CB v\<alpha> v\<beta>])
    have e: "A.claimd (A.claim_minus (obs_lit_bound (insert_into_obsseq i t obs))
               (claim_since_o a\<alpha> a\<beta> I (insert_into_obsseq i t obs) CA CB)
               (claim_since_o a\<alpha> a\<beta> I obs CA CB))
           = since_settled_o (perm_tuple a\<beta> a\<alpha>) I (insert_into_obsseq i t obs)
               (length a\<beta>) dn\<alpha> dn\<beta>
             - since_settled_o (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>) dn\<alpha> dn\<beta>"
      unfolding since_delta_erase_ts[OF sub da db] by (simp add: CAd CBd)
    show "map rout_of (fst (step (since_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m))
            = fst (step (since_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                        (rin_of m))"
      unfolding CrTS
      by (simp add: Let_def e map_co_val_erase[OF ts_out_all_Val])
    show "snd (step (since_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
            = since_op_c a\<alpha> a\<beta> I (insert_into_obsseq i t obs) CA CB v\<alpha> v\<beta>"
      unfolding CrTS by (simp add: Let_def)
    show "snd (step (since_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                    (rin_of m))
            = since_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) (insert_into_obsseq i t obs)
                (A.claimd CA) (A.claimd CB) v\<alpha> v\<beta>"
      unfolding CrTS by (simp add: Let_def CAd CBd)
  qed
qed

theorem since_op_c_steps:
  assumes CAd: "A.claimd CA = dn\<alpha>" and CBd: "A.claimd CB = dn\<beta>"
      and sub: "set a\<alpha> \<subseteq> set a\<beta>" and da: "distinct a\<alpha>" and db: "distinct a\<beta>"
  shows "map rout_of (fst (steps (since_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) ms))
           = fst (steps (since_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                        (map rin_of ms))
       \<and> (\<exists>obs' CA' CB' v\<alpha>' v\<beta>'.
            snd (steps (since_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) ms)
              = since_op_c a\<alpha> a\<beta> I obs' CA' CB' v\<alpha>' v\<beta>'
          \<and> snd (steps (since_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                       (map rin_of ms))
              = since_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs'
                  (A.claimd CA') (A.claimd CB') v\<alpha>' v\<beta>')"
  using CAd CBd
proof (induct ms arbitrary: obs CA CB dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
  case Nil
  have st: "snd (steps (since_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) [])
              = since_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>"
    and str: "snd (steps (since_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                    (map rin_of []))
              = since_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                  (A.claimd CA) (A.claimd CB) v\<alpha> v\<beta>"
    by (simp_all add: Nil.prems)
  show ?case using st str by (auto intro!: exI)
next
  case (Cons m ms)
  obtain obs1 CA1 CB1 va1 vb1 where
    o1: "map rout_of (fst (step (since_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m))
           = fst (step (since_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                       (rin_of m))"
    and s1: "snd (step (since_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
               = since_op_c a\<alpha> a\<beta> I obs1 CA1 CB1 va1 vb1"
    and r1: "snd (step (since_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                       (rin_of m))
               = since_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs1
                   (A.claimd CA1) (A.claimd CB1) va1 vb1"
    using since_op_c_step[where CA = CA and CB = CB and dn\<alpha> = dn\<alpha> and dn\<beta> = dn\<beta>
            and obs = obs and v\<alpha> = v\<alpha> and v\<beta> = v\<beta> and m = m,
            OF Cons.prems(1) Cons.prems(2) sub da db] by blast
  have IH: "map rout_of (fst (steps (since_op_c a\<alpha> a\<beta> I obs1 CA1 CB1 va1 vb1) ms))
              = fst (steps (since_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs1
                            (A.claimd CA1) (A.claimd CB1) va1 vb1) (map rin_of ms))
          \<and> (\<exists>obs' CA' CB' v\<alpha>' v\<beta>'.
               snd (steps (since_op_c a\<alpha> a\<beta> I obs1 CA1 CB1 va1 vb1) ms)
                 = since_op_c a\<alpha> a\<beta> I obs' CA' CB' v\<alpha>' v\<beta>'
             \<and> snd (steps (since_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs1
                           (A.claimd CA1) (A.claimd CB1) va1 vb1) (map rin_of ms))
                 = since_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs'
                     (A.claimd CA') (A.claimd CB') v\<alpha>' v\<beta>')"
    by (rule Cons.hyps[OF refl refl])
  show ?case
    unfolding steps_Cons[of "since_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>" m]
              list.map(2)
              steps_Cons[of "since_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>"
                            "rin_of m"]
    using o1 s1 r1 IH by auto
qed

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

fun until_step_c ::
  "nat list \<Rightarrow> nat list \<Rightarrow> \<I> \<Rightarrow> obs_seq
     \<Rightarrow> (asel \<times> region) list \<Rightarrow> (asel \<times> region) list
     \<Rightarrow> (event_data list \<times> nat) list \<Rightarrow> (event_data list \<times> nat) list \<Rightarrow> 2 crinput
     \<Rightarrow> croutput list \<times> (obs_seq \<times> ((asel \<times> region) list \<times> (asel \<times> region) list)
          \<times> (event_data list \<times> nat) list \<times> (event_data list \<times> nat) list)" where
  "until_step_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> (CrVal k j v) =
     (if k = 1
      then (map co_val (alpha_out_fut (perm_tuple a\<beta> a\<alpha>) I obs v\<alpha> v\<beta> v j),
            (obs, (CA, CB), (v, j) # v\<alpha>, v\<beta>))
      else (map co_val (beta_out_fut (perm_tuple a\<beta> a\<alpha>) I obs v\<alpha> v\<beta> v j),
            (obs, (CA, CB), v\<alpha>, (v, j) # v\<beta>)))"
| "until_step_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> (CrAdv k c) =
     (if k = 1
      then ([CoAdv (A.claim_minus (obs_lit_bound obs)
              (claim_until_o a\<alpha> a\<beta> I obs (A.claim_union CA c) CB)
              (claim_until_o a\<alpha> a\<beta> I obs CA CB))],
            (obs, (A.claim_union CA c, CB), v\<alpha>, v\<beta>))
      else ([CoAdv (A.claim_minus (obs_lit_bound obs)
              (claim_until_o a\<alpha> a\<beta> I obs CA (A.claim_union CB c))
              (claim_until_o a\<alpha> a\<beta> I obs CA CB))],
            (obs, (CA, A.claim_union CB c), v\<alpha>, v\<beta>)))"
| "until_step_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> (CrTS i t) =
     (let obs' = insert_into_obsseq i t obs
      in (map co_val (ts_out_fut (perm_tuple a\<beta> a\<alpha>) I obs obs' v\<alpha> v\<beta>)
            @ [CoAdv (A.claim_minus (obs_lit_bound obs')
                (claim_until_o a\<alpha> a\<beta> I obs' CA CB)
                (claim_until_o a\<alpha> a\<beta> I obs CA CB))],
          (obs', (CA, CB), v\<alpha>, v\<beta>)))"

primcorec until_op_c ::
  "nat list \<Rightarrow> nat list \<Rightarrow> \<I> \<Rightarrow> obs_seq
     \<Rightarrow> (asel \<times> region) list \<Rightarrow> (asel \<times> region) list
     \<Rightarrow> (event_data list \<times> nat) list \<Rightarrow> (event_data list \<times> nat) list
     \<Rightarrow> (2 crinput, croutput) op" where
  "until_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> = Op (\<lambda>y.
     (fst (until_step_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> y),
      (case snd (until_step_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> y) of
        (obs', (CA', CB'), v\<alpha>', v\<beta>') \<Rightarrow> until_op_c a\<alpha> a\<beta> I obs' CA' CB' v\<alpha>' v\<beta>')))"

lemma until_delta_erase:
  assumes sub: "set a\<alpha> \<subseteq> set a\<beta>" and da: "distinct a\<alpha>" and db: "distinct a\<beta>"
  shows "A.claimd (A.claim_minus (obs_lit_bound obs)
           (claim_until_o a\<alpha> a\<beta> I obs CA' CB') (claim_until_o a\<alpha> a\<beta> I obs CA CB))
       = until_settled_o (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>) (A.claimd CA') (A.claimd CB')
         - until_settled_o (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>) (A.claimd CA) (A.claimd CB)"
  unfolding A.claim_minus_correct[OF bclaim_claim_until_o]
    claim_until_o_settled[OF sub da db] ..

lemma until_delta_erase_ts:
  assumes sub: "set a\<alpha> \<subseteq> set a\<beta>" and da: "distinct a\<alpha>" and db: "distinct a\<beta>"
  shows "A.claimd (A.claim_minus (obs_lit_bound obs')
           (claim_until_o a\<alpha> a\<beta> I obs' CA CB) (claim_until_o a\<alpha> a\<beta> I obs CA CB))
       = until_settled_o (perm_tuple a\<beta> a\<alpha>) I obs' (length a\<beta>) (A.claimd CA) (A.claimd CB)
         - until_settled_o (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>) (A.claimd CA) (A.claimd CB)"
  unfolding A.claim_minus_correct[OF bclaim_claim_until_o]
    claim_until_o_settled[OF sub da db] ..

lemma until_op_c_step:
  assumes CAd: "A.claimd CA = dn\<alpha>" and CBd: "A.claimd CB = dn\<beta>"
      and sub: "set a\<alpha> \<subseteq> set a\<beta>" and da: "distinct a\<alpha>" and db: "distinct a\<beta>"
  obtains obs' CA' CB' v\<alpha>' v\<beta>' where
    "map rout_of (fst (step (until_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m))
       = fst (step (until_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                   (rin_of m))"
    and "snd (step (until_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
           = until_op_c a\<alpha> a\<beta> I obs' CA' CB' v\<alpha>' v\<beta>'"
    and "snd (step (until_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                   (rin_of m))
           = until_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs'
               (A.claimd CA') (A.claimd CB') v\<alpha>' v\<beta>'"
proof (cases m)
  case (CrVal k j v)
  show ?thesis
  proof (cases "k = 1")
    case True
    show ?thesis
    proof (rule that[of obs CA CB "(v, j) # v\<alpha>" v\<beta>])
      show "map rout_of (fst (step (until_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m))
              = fst (step (until_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                          (rin_of m))"
        unfolding CrVal using True
        by (simp add: map_co_val_erase[OF alpha_out_fut_all_Val])
      show "snd (step (until_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
              = until_op_c a\<alpha> a\<beta> I obs CA CB ((v, j) # v\<alpha>) v\<beta>"
        unfolding CrVal using True by simp
      show "snd (step (until_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                      (rin_of m))
              = until_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                  (A.claimd CA) (A.claimd CB) ((v, j) # v\<alpha>) v\<beta>"
        unfolding CrVal using True by (simp add: CAd CBd)
    qed
  next
    case False
    show ?thesis
    proof (rule that[of obs CA CB v\<alpha> "(v, j) # v\<beta>"])
      show "map rout_of (fst (step (until_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m))
              = fst (step (until_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                          (rin_of m))"
        unfolding CrVal using False
        by (simp add: map_co_val_erase[OF beta_out_fut_all_Val])
      show "snd (step (until_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
              = until_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> ((v, j) # v\<beta>)"
        unfolding CrVal using False by simp
      show "snd (step (until_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                      (rin_of m))
              = until_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                  (A.claimd CA) (A.claimd CB) v\<alpha> ((v, j) # v\<beta>)"
        unfolding CrVal using False by (simp add: CAd CBd)
    qed
  qed
next
  case (CrAdv k c)
  show ?thesis
  proof (cases "k = 1")
    case True
    show ?thesis
    proof (rule that[of obs "A.claim_union CA c" CB v\<alpha> v\<beta>])
      have e: "A.claimd (A.claim_minus (obs_lit_bound obs)
                 (claim_until_o a\<alpha> a\<beta> I obs (A.claim_union CA c) CB)
                 (claim_until_o a\<alpha> a\<beta> I obs CA CB))
             = until_settled_o (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>)
                 (dn\<alpha> \<union> A.claimd c) dn\<beta>
               - until_settled_o (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>) dn\<alpha> dn\<beta>"
        unfolding until_delta_erase[OF sub da db]
        by (simp add: A.claim_union_correct CAd CBd)
      show "map rout_of (fst (step (until_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m))
              = fst (step (until_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                          (rin_of m))"
        unfolding CrAdv using True by (simp add: e)
      show "snd (step (until_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
              = until_op_c a\<alpha> a\<beta> I obs (A.claim_union CA c) CB v\<alpha> v\<beta>"
        unfolding CrAdv using True by simp
      show "snd (step (until_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                      (rin_of m))
              = until_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                  (A.claimd (A.claim_union CA c)) (A.claimd CB) v\<alpha> v\<beta>"
        unfolding CrAdv using True by (simp add: A.claim_union_correct CAd CBd)
    qed
  next
    case False
    show ?thesis
    proof (rule that[of obs CA "A.claim_union CB c" v\<alpha> v\<beta>])
      have e: "A.claimd (A.claim_minus (obs_lit_bound obs)
                 (claim_until_o a\<alpha> a\<beta> I obs CA (A.claim_union CB c))
                 (claim_until_o a\<alpha> a\<beta> I obs CA CB))
             = until_settled_o (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>)
                 dn\<alpha> (dn\<beta> \<union> A.claimd c)
               - until_settled_o (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>) dn\<alpha> dn\<beta>"
        unfolding until_delta_erase[OF sub da db]
        by (simp add: A.claim_union_correct CAd CBd)
      show "map rout_of (fst (step (until_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m))
              = fst (step (until_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                          (rin_of m))"
        unfolding CrAdv using False by (simp add: e)
      show "snd (step (until_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
              = until_op_c a\<alpha> a\<beta> I obs CA (A.claim_union CB c) v\<alpha> v\<beta>"
        unfolding CrAdv using False by simp
      show "snd (step (until_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                      (rin_of m))
              = until_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                  (A.claimd CA) (A.claimd (A.claim_union CB c)) v\<alpha> v\<beta>"
        unfolding CrAdv using False by (simp add: A.claim_union_correct CAd CBd)
    qed
  qed
next
  case (CrTS i t)
  show ?thesis
  proof (rule that[of "insert_into_obsseq i t obs" CA CB v\<alpha> v\<beta>])
    have e: "A.claimd (A.claim_minus (obs_lit_bound (insert_into_obsseq i t obs))
               (claim_until_o a\<alpha> a\<beta> I (insert_into_obsseq i t obs) CA CB)
               (claim_until_o a\<alpha> a\<beta> I obs CA CB))
           = until_settled_o (perm_tuple a\<beta> a\<alpha>) I (insert_into_obsseq i t obs)
               (length a\<beta>) dn\<alpha> dn\<beta>
             - until_settled_o (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>) dn\<alpha> dn\<beta>"
      unfolding until_delta_erase_ts[OF sub da db] by (simp add: CAd CBd)
    show "map rout_of (fst (step (until_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m))
            = fst (step (until_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                        (rin_of m))"
      unfolding CrTS
      by (simp add: Let_def e map_co_val_erase[OF ts_out_fut_all_Val])
    show "snd (step (until_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
            = until_op_c a\<alpha> a\<beta> I (insert_into_obsseq i t obs) CA CB v\<alpha> v\<beta>"
      unfolding CrTS by (simp add: Let_def)
    show "snd (step (until_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                    (rin_of m))
            = until_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) (insert_into_obsseq i t obs)
                (A.claimd CA) (A.claimd CB) v\<alpha> v\<beta>"
      unfolding CrTS by (simp add: Let_def CAd CBd)
  qed
qed

theorem until_op_c_steps:
  assumes CAd: "A.claimd CA = dn\<alpha>" and CBd: "A.claimd CB = dn\<beta>"
      and sub: "set a\<alpha> \<subseteq> set a\<beta>" and da: "distinct a\<alpha>" and db: "distinct a\<beta>"
  shows "map rout_of (fst (steps (until_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) ms))
           = fst (steps (until_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                        (map rin_of ms))
       \<and> (\<exists>obs' CA' CB' v\<alpha>' v\<beta>'.
            snd (steps (until_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) ms)
              = until_op_c a\<alpha> a\<beta> I obs' CA' CB' v\<alpha>' v\<beta>'
          \<and> snd (steps (until_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                       (map rin_of ms))
              = until_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs'
                  (A.claimd CA') (A.claimd CB') v\<alpha>' v\<beta>')"
  using CAd CBd
proof (induct ms arbitrary: obs CA CB dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
  case Nil
  have st: "snd (steps (until_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) [])
              = until_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>"
    and str: "snd (steps (until_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                    (map rin_of []))
              = until_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                  (A.claimd CA) (A.claimd CB) v\<alpha> v\<beta>"
    by (simp_all add: Nil.prems)
  show ?case using st str by (auto intro!: exI)
next
  case (Cons m ms)
  obtain obs1 CA1 CB1 va1 vb1 where
    o1: "map rout_of (fst (step (until_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m))
           = fst (step (until_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                       (rin_of m))"
    and s1: "snd (step (until_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
               = until_op_c a\<alpha> a\<beta> I obs1 CA1 CB1 va1 vb1"
    and r1: "snd (step (until_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                       (rin_of m))
               = until_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs1
                   (A.claimd CA1) (A.claimd CB1) va1 vb1"
    using until_op_c_step[where CA = CA and CB = CB and dn\<alpha> = dn\<alpha> and dn\<beta> = dn\<beta>
            and obs = obs and v\<alpha> = v\<alpha> and v\<beta> = v\<beta> and m = m,
            OF Cons.prems(1) Cons.prems(2) sub da db] by blast
  have IH: "map rout_of (fst (steps (until_op_c a\<alpha> a\<beta> I obs1 CA1 CB1 va1 vb1) ms))
              = fst (steps (until_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs1
                            (A.claimd CA1) (A.claimd CB1) va1 vb1) (map rin_of ms))
          \<and> (\<exists>obs' CA' CB' v\<alpha>' v\<beta>'.
               snd (steps (until_op_c a\<alpha> a\<beta> I obs1 CA1 CB1 va1 vb1) ms)
                 = until_op_c a\<alpha> a\<beta> I obs' CA' CB' v\<alpha>' v\<beta>'
             \<and> snd (steps (until_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs1
                           (A.claimd CA1) (A.claimd CB1) va1 vb1) (map rin_of ms))
                 = until_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs'
                     (A.claimd CA') (A.claimd CB') v\<alpha>' v\<beta>')"
    by (rule Cons.hyps[OF refl refl])
  show ?case
    unfolding steps_Cons[of "until_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>" m]
              list.map(2)
              steps_Cons[of "until_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>"
                            "rin_of m"]
    using o1 s1 r1 IH by auto
qed

section \<open>The tenth station: the negated temporal operators over claims\<close>

text \<open>@{const neg_settled_o} is the positive settled function per mode, so both negated
  operators share the two sweeps through one mode-parametric window.  Their extra verdict
  traffic, the @{const emit_delta} lists over @{const neg_emitted_o}, is concrete and reads the
  accumulated left claim only through its denotation, which the state correspondence supplies.\<close>

fun claim_neg_o ::
  "Temporal \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> \<I> \<Rightarrow> obs_seq
     \<Rightarrow> (asel \<times> region) list \<Rightarrow> (asel \<times> region) list \<Rightarrow> (asel \<times> region) list" where
  "claim_neg_o Temporal.Past = claim_since_o"
| "claim_neg_o Temporal.Future = claim_until_o"

lemma claim_neg_o_settled:
  assumes sub: "set a\<alpha> \<subseteq> set a\<beta>" and da: "distinct a\<alpha>" and db: "distinct a\<beta>"
  shows "A.claimd (claim_neg_o mode a\<alpha> a\<beta> I obs CA CB)
           = neg_settled_o mode (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>)
               (A.claimd CA) (A.claimd CB)"
  by (cases mode)
     (simp_all add: claim_since_o_settled[OF assms] claim_until_o_settled[OF assms])

lemma bclaim_claim_neg_o:
  "bclaim (obs_lit_bound obs) (claim_neg_o mode a\<alpha> a\<beta> I obs CA CB)"
  by (cases mode) (simp_all add: bclaim_claim_since_o bclaim_claim_until_o)

lemma neg_delta_erase:
  assumes sub: "set a\<alpha> \<subseteq> set a\<beta>" and da: "distinct a\<alpha>" and db: "distinct a\<beta>"
  shows "A.claimd (A.claim_minus (obs_lit_bound obs)
           (claim_neg_o mode a\<alpha> a\<beta> I obs CA' CB') (claim_neg_o mode a\<alpha> a\<beta> I obs CA CB))
       = neg_settled_o mode (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>)
           (A.claimd CA') (A.claimd CB')
         - neg_settled_o mode (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>)
           (A.claimd CA) (A.claimd CB)"
  unfolding A.claim_minus_correct[OF bclaim_claim_neg_o]
    claim_neg_o_settled[OF sub da db] ..

lemma neg_delta_erase_ts:
  assumes sub: "set a\<alpha> \<subseteq> set a\<beta>" and da: "distinct a\<alpha>" and db: "distinct a\<beta>"
  shows "A.claimd (A.claim_minus (obs_lit_bound obs')
           (claim_neg_o mode a\<alpha> a\<beta> I obs' CA CB) (claim_neg_o mode a\<alpha> a\<beta> I obs CA CB))
       = neg_settled_o mode (perm_tuple a\<beta> a\<alpha>) I obs' (length a\<beta>)
           (A.claimd CA) (A.claimd CB)
         - neg_settled_o mode (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>)
           (A.claimd CA) (A.claimd CB)"
  unfolding A.claim_minus_correct[OF bclaim_claim_neg_o]
    claim_neg_o_settled[OF sub da db] ..

lemma emit_delta_all_Val:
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

fun ncand :: "Temporal \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list" where
  "ncand Temporal.Past j B = [j ..< max (Suc j) B]"
| "ncand Temporal.Future j B = [0 ..< Suc j]"

fun ninner_list :: "Temporal \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list" where
  "ninner_list Temporal.Past j i = [Suc j ..< Suc i]"
| "ninner_list Temporal.Future j i = [i ..< j]"

lemma set_ninner_list: "set (ninner_list mode j i) = neg_inner mode j i"
  by (cases mode) auto

definition nemit ::
  "Temporal \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> \<I> \<Rightarrow> obs_seq \<Rightarrow> (asel \<times> region) list
     \<Rightarrow> (event_data list \<times> nat) list \<Rightarrow> (event_data list \<times> nat) list
     \<Rightarrow> (event_data list \<times> nat) list" where
  "nemit mode a\<alpha> a\<beta> I obs CA v\<alpha>l v\<beta>l = concat (map (\<lambda>(v, j).
     map (\<lambda>i. (v, i)) (filter (\<lambda>i. neg_ok mode I obs j i \<and>
        (\<forall>k \<in> set (ninner_list mode j i).
            claim_mem (perm_tuple a\<beta> a\<alpha> v) k CA \<and>
            (perm_tuple a\<beta> a\<alpha> v, k) \<notin> set v\<alpha>l))
        (ncand mode j (cbound CA)))) v\<beta>l)"

lemma nemit_set:
  "set (nemit mode a\<alpha> a\<beta> I obs CA v\<alpha>l v\<beta>l)
     = neg_emitted_o mode (perm_tuple a\<beta> a\<alpha>) I obs (A.claimd CA) (set v\<alpha>l) (set v\<beta>l)"
proof (intro set_eqI)
  fix q :: "event_data list \<times> nat"
  obtain v i where qe: "q = (v, i)" by (cases q) auto
  have bnd: "\<And>t k. (t, k) \<in> A.claimd CA \<Longrightarrow> k < cbound CA"
    using bclaim_cbound unfolding bclaim_def A.claimd_def by fastforce
  have L: "(v, i) \<in> set (nemit mode a\<alpha> a\<beta> I obs CA v\<alpha>l v\<beta>l)
             \<longleftrightarrow> (\<exists>j. (v, j) \<in> set v\<beta>l \<and> i \<in> set (ncand mode j (cbound CA)) \<and>
                    neg_ok mode I obs j i \<and>
                    (\<forall>k \<in> neg_inner mode j i.
                        (perm_tuple a\<beta> a\<alpha> v, k) \<in> A.claimd CA \<and>
                        (perm_tuple a\<beta> a\<alpha> v, k) \<notin> set v\<alpha>l))"
  proof
    assume "(v, i) \<in> set (nemit mode a\<alpha> a\<beta> I obs CA v\<alpha>l v\<beta>l)"
    then obtain j where xin: "(v, j) \<in> set v\<beta>l"
      and ii: "i \<in> set (ncand mode j (cbound CA))"
      and ok: "neg_ok mode I obs j i"
      and win: "\<forall>k \<in> set (ninner_list mode j i).
          claim_mem (perm_tuple a\<beta> a\<alpha> v) k CA \<and> (perm_tuple a\<beta> a\<alpha> v, k) \<notin> set v\<alpha>l"
      unfolding nemit_def by (auto split: prod.splits)
    show "\<exists>j. (v, j) \<in> set v\<beta>l \<and> i \<in> set (ncand mode j (cbound CA)) \<and>
             neg_ok mode I obs j i \<and>
             (\<forall>k \<in> neg_inner mode j i.
                 (perm_tuple a\<beta> a\<alpha> v, k) \<in> A.claimd CA \<and>
                 (perm_tuple a\<beta> a\<alpha> v, k) \<notin> set v\<alpha>l)"
      using xin ii ok win by (auto simp: claim_mem_correct set_ninner_list)
  next
    assume "\<exists>j. (v, j) \<in> set v\<beta>l \<and> i \<in> set (ncand mode j (cbound CA)) \<and>
             neg_ok mode I obs j i \<and>
             (\<forall>k \<in> neg_inner mode j i.
                 (perm_tuple a\<beta> a\<alpha> v, k) \<in> A.claimd CA \<and>
                 (perm_tuple a\<beta> a\<alpha> v, k) \<notin> set v\<alpha>l)"
    then obtain j where xin: "(v, j) \<in> set v\<beta>l"
      and ii: "i \<in> set (ncand mode j (cbound CA))"
      and ok: "neg_ok mode I obs j i"
      and win: "\<forall>k \<in> neg_inner mode j i.
          (perm_tuple a\<beta> a\<alpha> v, k) \<in> A.claimd CA \<and> (perm_tuple a\<beta> a\<alpha> v, k) \<notin> set v\<alpha>l"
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
    show "(v, i) \<in> set (nemit mode a\<alpha> a\<beta> I obs CA v\<alpha>l v\<beta>l)"
      unfolding nemit_def set_concat set_map using xin Fx by blast
  qed
  have R: "(v, i) \<in> neg_emitted_o mode (perm_tuple a\<beta> a\<alpha>) I obs (A.claimd CA)
                      (set v\<alpha>l) (set v\<beta>l)
             \<longleftrightarrow> (\<exists>j. neg_ok mode I obs j i \<and> (v, j) \<in> set v\<beta>l \<and>
                    (\<forall>k \<in> neg_inner mode j i.
                        (perm_tuple a\<beta> a\<alpha> v, k) \<in> A.claimd CA \<and>
                        (perm_tuple a\<beta> a\<alpha> v, k) \<notin> set v\<alpha>l))"
    unfolding neg_emitted_o_def by auto
  have cand: "i \<in> set (ncand mode j (cbound CA))"
    if ok: "neg_ok mode I obs j i"
    and win: "\<forall>k \<in> neg_inner mode j i.
                (perm_tuple a\<beta> a\<alpha> v, k) \<in> A.claimd CA \<and>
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
      hence "(perm_tuple a\<beta> a\<alpha> v, i) \<in> A.claimd CA" using win unfolding Past by blast
      hence "i < cbound CA" by (rule bnd)
      thus ?thesis unfolding Past using ji by (simp add: less_max_iff_disj)
    qed
  next
    case Future
    have "i \<le> j" using ok unfolding Future by simp
    thus ?thesis unfolding Future by auto
  qed
  show "q \<in> set (nemit mode a\<alpha> a\<beta> I obs CA v\<alpha>l v\<beta>l)
          \<longleftrightarrow> q \<in> neg_emitted_o mode (perm_tuple a\<beta> a\<alpha>) I obs (A.claimd CA)
                    (set v\<alpha>l) (set v\<beta>l)"
    unfolding qe L R using cand by blast
qed

fun neg_step_c ::
  "Temporal \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> \<I> \<Rightarrow> obs_seq
     \<Rightarrow> (asel \<times> region) list \<Rightarrow> (asel \<times> region) list
     \<Rightarrow> (event_data list \<times> nat) list \<Rightarrow> (event_data list \<times> nat) list \<Rightarrow> 2 crinput
     \<Rightarrow> croutput list \<times> (obs_seq \<times> ((asel \<times> region) list \<times> (asel \<times> region) list)
          \<times> (event_data list \<times> nat) list \<times> (event_data list \<times> nat) list)" where
  "neg_step_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> (CrVal k j v) =
     (if k = 1
      then (map co_val (emit_delta
              (set (nemit mode a\<alpha> a\<beta> I obs CA v\<alpha> v\<beta>))
              (set (nemit mode a\<alpha> a\<beta> I obs CA ((v, j) # v\<alpha>) v\<beta>))),
            (obs, (CA, CB), (v, j) # v\<alpha>, v\<beta>))
      else (map co_val (emit_delta
              (set (nemit mode a\<alpha> a\<beta> I obs CA v\<alpha> v\<beta>))
              (set (nemit mode a\<alpha> a\<beta> I obs CA v\<alpha> ((v, j) # v\<beta>)))),
            (obs, (CA, CB), v\<alpha>, (v, j) # v\<beta>)))"
| "neg_step_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> (CrAdv k c) =
     (if k = 1
      then (map co_val (emit_delta
              (set (nemit mode a\<alpha> a\<beta> I obs CA v\<alpha> v\<beta>))
              (set (nemit mode a\<alpha> a\<beta> I obs (A.claim_union CA c) v\<alpha> v\<beta>)))
            @ [CoAdv (A.claim_minus (obs_lit_bound obs)
                (claim_neg_o mode a\<alpha> a\<beta> I obs (A.claim_union CA c) CB)
                (claim_neg_o mode a\<alpha> a\<beta> I obs CA CB))],
            (obs, (A.claim_union CA c, CB), v\<alpha>, v\<beta>))
      else ([CoAdv (A.claim_minus (obs_lit_bound obs)
                (claim_neg_o mode a\<alpha> a\<beta> I obs CA (A.claim_union CB c))
                (claim_neg_o mode a\<alpha> a\<beta> I obs CA CB))],
            (obs, (CA, A.claim_union CB c), v\<alpha>, v\<beta>)))"
| "neg_step_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> (CrTS i t) =
     (let obs' = insert_into_obsseq i t obs
      in (map co_val (emit_delta
              (set (nemit mode a\<alpha> a\<beta> I obs CA v\<alpha> v\<beta>))
              (set (nemit mode a\<alpha> a\<beta> I obs' CA v\<alpha> v\<beta>)))
            @ [CoAdv (A.claim_minus (obs_lit_bound obs')
                (claim_neg_o mode a\<alpha> a\<beta> I obs' CA CB)
                (claim_neg_o mode a\<alpha> a\<beta> I obs CA CB))],
          (obs', (CA, CB), v\<alpha>, v\<beta>)))"

primcorec neg_op_c ::
  "Temporal \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> \<I> \<Rightarrow> obs_seq
     \<Rightarrow> (asel \<times> region) list \<Rightarrow> (asel \<times> region) list
     \<Rightarrow> (event_data list \<times> nat) list \<Rightarrow> (event_data list \<times> nat) list
     \<Rightarrow> (2 crinput, croutput) op" where
  "neg_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> = Op (\<lambda>y.
     (fst (neg_step_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> y),
      (case snd (neg_step_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> y) of
        (obs', (CA', CB'), v\<alpha>', v\<beta>') \<Rightarrow> neg_op_c mode a\<alpha> a\<beta> I obs' CA' CB' v\<alpha>' v\<beta>')))"

lemma neg_op_c_step:
  assumes CAd: "A.claimd CA = dn\<alpha>" and CBd: "A.claimd CB = dn\<beta>"
      and sub: "set a\<alpha> \<subseteq> set a\<beta>" and da: "distinct a\<alpha>" and db: "distinct a\<beta>"
  obtains obs' CA' CB' v\<alpha>' v\<beta>' where
    "map rout_of (fst (step (neg_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m))
       = fst (step (neg_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                   (rin_of m))"
    and "snd (step (neg_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
           = neg_op_c mode a\<alpha> a\<beta> I obs' CA' CB' v\<alpha>' v\<beta>'"
    and "snd (step (neg_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                   (rin_of m))
           = neg_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs'
               (A.claimd CA') (A.claimd CB') v\<alpha>' v\<beta>'"
proof (cases m)
  case (CrVal k j v)
  show ?thesis
  proof (cases "k = 1")
    case True
    show ?thesis
    proof (rule that[of obs CA CB "(v, j) # v\<alpha>" v\<beta>])
      show "map rout_of (fst (step (neg_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m))
              = fst (step (neg_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                            dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rin_of m))"
        unfolding CrVal using True
        by (simp add: CAd nemit_set map_co_val_erase[OF emit_delta_all_Val])
      show "snd (step (neg_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
              = neg_op_c mode a\<alpha> a\<beta> I obs CA CB ((v, j) # v\<alpha>) v\<beta>"
        unfolding CrVal using True by simp
      show "snd (step (neg_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                        dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rin_of m))
              = neg_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                  (A.claimd CA) (A.claimd CB) ((v, j) # v\<alpha>) v\<beta>"
        unfolding CrVal using True by (simp add: CAd CBd)
    qed
  next
    case False
    show ?thesis
    proof (rule that[of obs CA CB v\<alpha> "(v, j) # v\<beta>"])
      show "map rout_of (fst (step (neg_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m))
              = fst (step (neg_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                            dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rin_of m))"
        unfolding CrVal using False
        by (simp add: CAd nemit_set map_co_val_erase[OF emit_delta_all_Val])
      show "snd (step (neg_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
              = neg_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> ((v, j) # v\<beta>)"
        unfolding CrVal using False by simp
      show "snd (step (neg_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                        dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rin_of m))
              = neg_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                  (A.claimd CA) (A.claimd CB) v\<alpha> ((v, j) # v\<beta>)"
        unfolding CrVal using False by (simp add: CAd CBd)
    qed
  qed
next
  case (CrAdv k c)
  show ?thesis
  proof (cases "k = 1")
    case True
    show ?thesis
    proof (rule that[of obs "A.claim_union CA c" CB v\<alpha> v\<beta>])
      have e: "A.claimd (A.claim_minus (obs_lit_bound obs)
                 (claim_neg_o mode a\<alpha> a\<beta> I obs (A.claim_union CA c) CB)
                 (claim_neg_o mode a\<alpha> a\<beta> I obs CA CB))
             = neg_settled_o mode (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>)
                 (dn\<alpha> \<union> A.claimd c) dn\<beta>
               - neg_settled_o mode (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>) dn\<alpha> dn\<beta>"
        unfolding neg_delta_erase[OF sub da db]
        by (simp add: A.claim_union_correct CAd CBd)
      show "map rout_of (fst (step (neg_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m))
              = fst (step (neg_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                            dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rin_of m))"
        unfolding CrAdv using True
        by (simp add: e CAd A.claim_union_correct
              nemit_set map_co_val_erase[OF emit_delta_all_Val])
      show "snd (step (neg_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
              = neg_op_c mode a\<alpha> a\<beta> I obs (A.claim_union CA c) CB v\<alpha> v\<beta>"
        unfolding CrAdv using True by simp
      show "snd (step (neg_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                        dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rin_of m))
              = neg_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                  (A.claimd (A.claim_union CA c)) (A.claimd CB) v\<alpha> v\<beta>"
        unfolding CrAdv using True by (simp add: A.claim_union_correct CAd CBd)
    qed
  next
    case False
    show ?thesis
    proof (rule that[of obs CA "A.claim_union CB c" v\<alpha> v\<beta>])
      have e: "A.claimd (A.claim_minus (obs_lit_bound obs)
                 (claim_neg_o mode a\<alpha> a\<beta> I obs CA (A.claim_union CB c))
                 (claim_neg_o mode a\<alpha> a\<beta> I obs CA CB))
             = neg_settled_o mode (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>)
                 dn\<alpha> (dn\<beta> \<union> A.claimd c)
               - neg_settled_o mode (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>) dn\<alpha> dn\<beta>"
        unfolding neg_delta_erase[OF sub da db]
        by (simp add: A.claim_union_correct CAd CBd)
      show "map rout_of (fst (step (neg_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m))
              = fst (step (neg_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                            dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rin_of m))"
        unfolding CrAdv using False by (simp add: e)
      show "snd (step (neg_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
              = neg_op_c mode a\<alpha> a\<beta> I obs CA (A.claim_union CB c) v\<alpha> v\<beta>"
        unfolding CrAdv using False by simp
      show "snd (step (neg_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                        dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rin_of m))
              = neg_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                  (A.claimd CA) (A.claimd (A.claim_union CB c)) v\<alpha> v\<beta>"
        unfolding CrAdv using False by (simp add: A.claim_union_correct CAd CBd)
    qed
  qed
next
  case (CrTS i t)
  show ?thesis
  proof (rule that[of "insert_into_obsseq i t obs" CA CB v\<alpha> v\<beta>])
    have e: "A.claimd (A.claim_minus (obs_lit_bound (insert_into_obsseq i t obs))
               (claim_neg_o mode a\<alpha> a\<beta> I (insert_into_obsseq i t obs) CA CB)
               (claim_neg_o mode a\<alpha> a\<beta> I obs CA CB))
           = neg_settled_o mode (perm_tuple a\<beta> a\<alpha>) I (insert_into_obsseq i t obs)
               (length a\<beta>) dn\<alpha> dn\<beta>
             - neg_settled_o mode (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>) dn\<alpha> dn\<beta>"
      unfolding neg_delta_erase_ts[OF sub da db] by (simp add: CAd CBd)
    show "map rout_of (fst (step (neg_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m))
            = fst (step (neg_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                          dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rin_of m))"
      unfolding CrTS
      by (simp add: Let_def e CAd nemit_set map_co_val_erase[OF emit_delta_all_Val])
    show "snd (step (neg_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
            = neg_op_c mode a\<alpha> a\<beta> I (insert_into_obsseq i t obs) CA CB v\<alpha> v\<beta>"
      unfolding CrTS by (simp add: Let_def)
    show "snd (step (neg_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                    (rin_of m))
            = neg_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) (insert_into_obsseq i t obs)
                (A.claimd CA) (A.claimd CB) v\<alpha> v\<beta>"
      unfolding CrTS by (simp add: Let_def CAd CBd)
  qed
qed

theorem neg_op_c_steps:
  assumes CAd: "A.claimd CA = dn\<alpha>" and CBd: "A.claimd CB = dn\<beta>"
      and sub: "set a\<alpha> \<subseteq> set a\<beta>" and da: "distinct a\<alpha>" and db: "distinct a\<beta>"
  shows "map rout_of (fst (steps (neg_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) ms))
           = fst (steps (neg_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                        (map rin_of ms))
       \<and> (\<exists>obs' CA' CB' v\<alpha>' v\<beta>'.
            snd (steps (neg_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) ms)
              = neg_op_c mode a\<alpha> a\<beta> I obs' CA' CB' v\<alpha>' v\<beta>'
          \<and> snd (steps (neg_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                       (map rin_of ms))
              = neg_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs'
                  (A.claimd CA') (A.claimd CB') v\<alpha>' v\<beta>')"
  using CAd CBd
proof (induct ms arbitrary: obs CA CB dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
  case Nil
  have st: "snd (steps (neg_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) [])
              = neg_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>"
    and str: "snd (steps (neg_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                    (map rin_of []))
              = neg_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                  (A.claimd CA) (A.claimd CB) v\<alpha> v\<beta>"
    by (simp_all add: Nil.prems)
  show ?case using st str by (auto intro!: exI)
next
  case (Cons m ms)
  obtain obs1 CA1 CB1 va1 vb1 where
    o1: "map rout_of (fst (step (neg_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m))
           = fst (step (neg_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                       (rin_of m))"
    and s1: "snd (step (neg_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
               = neg_op_c mode a\<alpha> a\<beta> I obs1 CA1 CB1 va1 vb1"
    and r1: "snd (step (neg_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                       (rin_of m))
               = neg_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs1
                   (A.claimd CA1) (A.claimd CB1) va1 vb1"
    using neg_op_c_step[where CA = CA and CB = CB and dn\<alpha> = dn\<alpha> and dn\<beta> = dn\<beta>
            and obs = obs and v\<alpha> = v\<alpha> and v\<beta> = v\<beta> and m = m and mode = mode,
            OF Cons.prems(1) Cons.prems(2) sub da db] by blast
  have IH: "map rout_of (fst (steps (neg_op_c mode a\<alpha> a\<beta> I obs1 CA1 CB1 va1 vb1) ms))
              = fst (steps (neg_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs1
                            (A.claimd CA1) (A.claimd CB1) va1 vb1) (map rin_of ms))
          \<and> (\<exists>obs' CA' CB' v\<alpha>' v\<beta>'.
               snd (steps (neg_op_c mode a\<alpha> a\<beta> I obs1 CA1 CB1 va1 vb1) ms)
                 = neg_op_c mode a\<alpha> a\<beta> I obs' CA' CB' v\<alpha>' v\<beta>'
             \<and> snd (steps (neg_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs1
                           (A.claimd CA1) (A.claimd CB1) va1 vb1) (map rin_of ms))
                 = neg_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs'
                     (A.claimd CA') (A.claimd CB') v\<alpha>' v\<beta>')"
    by (rule Cons.hyps[OF refl refl])
  show ?case
    unfolding steps_Cons[of "neg_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>" m]
              list.map(2)
              steps_Cons[of "neg_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                              dn\<alpha> dn\<beta> v\<alpha> v\<beta>" "rin_of m"]
    using o1 s1 r1 IH by auto
qed

section \<open>The eleventh station: the existential projection over claims\<close>

text \<open>@{const exists_op_r}'s advance emits the growth of @{const SSE}, the pre-image closure of
  the child's settled set under the column projection.  That closure is EXACTLY the set the exact
  cylinder computes: @{thm [source] acyl_exact_correct} states it against valuations of a formula,
  and here the same branch machinery yields the tuple-space form, an unconditional equality
  between @{term "A.claimd (acyl_exact N xs c)"} and @{term "SSE xs (A.claimd c)"} once the
  claim's regions sit below the bound.  The bound itself is computable from the claim, so the
  station needs no window argument at all.\<close>

subsection \<open>A computable bound for any claim\<close>

lemma bclaim_unionD1: "bclaim N (A.claim_union c d) \<Longrightarrow> bclaim N c"
  by (auto simp: bclaim_def A.claim_union_def)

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

theorem SSE_acyl_exact:
  assumes bnd: "bclaim N c" and d: "distinct xs"
  shows "A.claimd (acyl_exact N xs c) = SSE xs (A.claimd c)"
proof (intro set_eqI)
  fix q :: "event_data list \<times> nat"
  obtain u i where qe: "q = (u, i)" by (cases q) auto
  show "q \<in> A.claimd (acyl_exact N xs c) \<longleftrightarrow> q \<in> SSE xs (A.claimd c)"
  proof
    assume "q \<in> A.claimd (acyl_exact N xs c)"
    thus "q \<in> SSE xs (A.claimd c)"
      unfolding claimd_acyl_exact[OF d] SSE_alt qe by simp
  next
    assume "q \<in> SSE xs (A.claimd c)"
    hence lu: "length u = length (nz_cols xs)"
      and pre: "\<forall>t. length t = length xs \<and> cyl_proj xs t = u \<longrightarrow> (t, i) \<in> A.claimd c"
      unfolding qe SSE_alt by auto
    have wit: "(ecyl_wit xs u undefined, i) \<in> A.claimd c"
    proof -
      have "length (ecyl_wit xs u undefined) = length xs" by simp
      thus ?thesis using pre ecyl_wit_proj[OF d lu] by blast
    qed
    have iN: "i < N" by (rule claimd_bclaim_lt[OF bnd wit])
    show "q \<in> A.claimd (acyl_exact N xs c)"
      unfolding qe claimd_acyl_exact[OF d] using lu iN pre by simp
  qed
qed

lemma SSE_delta_erase:
  assumes d: "distinct xs"
  shows "A.claimd (A.claim_minus (cbound (A.claim_union C c))
           (acyl_exact (cbound (A.claim_union C c)) xs (A.claim_union C c))
           (acyl_exact (cbound (A.claim_union C c)) xs C))
       = SSE xs (A.claimd C \<union> A.claimd c) - SSE xs (A.claimd C)"
proof -
  have bU: "bclaim (cbound (A.claim_union C c)) (A.claim_union C c)" by (rule bclaim_cbound)
  have bC: "bclaim (cbound (A.claim_union C c)) C" by (rule bclaim_unionD1[OF bU])
  show ?thesis
    unfolding A.claim_minus_correct[OF bclaim_acyl_exact]
      SSE_acyl_exact[OF bU d] SSE_acyl_exact[OF bC d] A.claim_union_correct ..
qed

subsection \<open>The station\<close>

fun exists_step_c ::
  "nat list \<Rightarrow> (asel \<times> region) list \<Rightarrow> (tp \<rightharpoonup> event_data list set) \<Rightarrow> 1 crinput
     \<Rightarrow> croutput list \<times> ((asel \<times> region) list \<times> (tp \<rightharpoonup> event_data list set))" where
  "exists_step_c attrs C X (CrVal k i v) =
     (let u = perm_tuple attrs (filter (\<lambda>x. x \<noteq> 0) attrs) v
      in ((if u \<in> (case X i of Some s \<Rightarrow> s | None \<Rightarrow> {}) then [] else [CoVal i u]),
          (C, X(i \<mapsto> (case X i of Some s \<Rightarrow> insert u s | None \<Rightarrow> {u})))))"
| "exists_step_c attrs C X (CrAdv k c) =
     (let N = cbound (A.claim_union C c)
      in ([CoAdv (A.claim_minus N (acyl_exact N attrs (A.claim_union C c))
                    (acyl_exact N attrs C))],
          (A.claim_union C c, X)))"
| "exists_step_c attrs C X (CrTS i t) = ([], (C, X))"

primcorec exists_op_c ::
  "nat list \<Rightarrow> (asel \<times> region) list \<Rightarrow> (tp \<rightharpoonup> event_data list set)
     \<Rightarrow> (1 crinput, croutput) op" where
  "exists_op_c attrs C X = Op (\<lambda>y.
     (fst (exists_step_c attrs C X y),
      (case snd (exists_step_c attrs C X y) of (C', X') \<Rightarrow> exists_op_c attrs C' X')))"

lemma exists_op_c_step:
  assumes Cd: "A.claimd C = dn" and d: "distinct attrs"
  obtains C' X' where
    "map rout_of (fst (step (exists_op_c attrs C X) m))
       = fst (step (exists_op_r attrs dn X) (rin_of m))"
    and "snd (step (exists_op_c attrs C X) m) = exists_op_c attrs C' X'"
    and "snd (step (exists_op_r attrs dn X) (rin_of m)) = exists_op_r attrs (A.claimd C') X'"
proof (cases m)
  case (CrVal k i v)
  let ?u = "perm_tuple attrs (filter (\<lambda>x. x \<noteq> 0) attrs) v"
  show ?thesis
  proof (rule that[of C "X(i \<mapsto> (case X i of Some s \<Rightarrow> insert ?u s | None \<Rightarrow> {?u}))"])
    show "map rout_of (fst (step (exists_op_c attrs C X) m))
            = fst (step (exists_op_r attrs dn X) (rin_of m))"
      unfolding CrVal by (simp add: Let_def)
    show "snd (step (exists_op_c attrs C X) m)
            = exists_op_c attrs C (X(i \<mapsto> (case X i of Some s \<Rightarrow> insert ?u s | None \<Rightarrow> {?u})))"
      unfolding CrVal by (simp add: Let_def cong: option.case_cong)
    show "snd (step (exists_op_r attrs dn X) (rin_of m))
            = exists_op_r attrs (A.claimd C)
                (X(i \<mapsto> (case X i of Some s \<Rightarrow> insert ?u s | None \<Rightarrow> {?u})))"
      unfolding CrVal by (simp add: Let_def Cd)
  qed
next
  case (CrAdv k c)
  show ?thesis
  proof (rule that[of "A.claim_union C c" X])
    have e: "A.claimd (A.claim_minus (cbound (A.claim_union C c))
               (acyl_exact (cbound (A.claim_union C c)) attrs (A.claim_union C c))
               (acyl_exact (cbound (A.claim_union C c)) attrs C))
           = SSE attrs (dn \<union> A.claimd c) - SSE attrs dn"
      unfolding SSE_delta_erase[OF d] by (simp add: A.claim_union_correct Cd)
    show "map rout_of (fst (step (exists_op_c attrs C X) m))
            = fst (step (exists_op_r attrs dn X) (rin_of m))"
      unfolding CrAdv by (simp add: Let_def e)
    show "snd (step (exists_op_c attrs C X) m) = exists_op_c attrs (A.claim_union C c) X"
      unfolding CrAdv by (simp add: Let_def)
    show "snd (step (exists_op_r attrs dn X) (rin_of m))
            = exists_op_r attrs (A.claimd (A.claim_union C c)) X"
      unfolding CrAdv by (simp add: A.claim_union_correct Cd)
  qed
next
  case (CrTS i t)
  show ?thesis
  proof (rule that[of C X])
    show "map rout_of (fst (step (exists_op_c attrs C X) m))
            = fst (step (exists_op_r attrs dn X) (rin_of m))"
      unfolding CrTS by simp
    show "snd (step (exists_op_c attrs C X) m) = exists_op_c attrs C X"
      unfolding CrTS by simp
    show "snd (step (exists_op_r attrs dn X) (rin_of m)) = exists_op_r attrs (A.claimd C) X"
      unfolding CrTS by (simp add: Cd)
  qed
qed

theorem exists_op_c_steps:
  assumes Cd: "A.claimd C = dn" and d: "distinct attrs"
  shows "map rout_of (fst (steps (exists_op_c attrs C X) ms))
           = fst (steps (exists_op_r attrs dn X) (map rin_of ms))
       \<and> (\<exists>C' X'. snd (steps (exists_op_c attrs C X) ms) = exists_op_c attrs C' X'
            \<and> snd (steps (exists_op_r attrs dn X) (map rin_of ms))
                = exists_op_r attrs (A.claimd C') X')"
  using Cd
proof (induct ms arbitrary: C X dn)
  case Nil
  have st: "snd (steps (exists_op_c attrs C X) []) = exists_op_c attrs C X"
    and str: "snd (steps (exists_op_r attrs dn X) (map rin_of []))
                = exists_op_r attrs (A.claimd C) X"
    by (simp_all add: Nil.prems)
  show ?case using st str by (auto intro!: exI)
next
  case (Cons m ms)
  obtain C1 X1 where
    o1: "map rout_of (fst (step (exists_op_c attrs C X) m))
           = fst (step (exists_op_r attrs dn X) (rin_of m))"
    and s1: "snd (step (exists_op_c attrs C X) m) = exists_op_c attrs C1 X1"
    and r1: "snd (step (exists_op_r attrs dn X) (rin_of m))
               = exists_op_r attrs (A.claimd C1) X1"
    using exists_op_c_step[where C = C and X = X and dn = dn and m = m,
            OF Cons.prems d] by blast
  have IH: "map rout_of (fst (steps (exists_op_c attrs C1 X1) ms))
              = fst (steps (exists_op_r attrs (A.claimd C1) X1) (map rin_of ms))
          \<and> (\<exists>C' X'. snd (steps (exists_op_c attrs C1 X1) ms) = exists_op_c attrs C' X'
               \<and> snd (steps (exists_op_r attrs (A.claimd C1) X1) (map rin_of ms))
                   = exists_op_r attrs (A.claimd C') X')"
    by (rule Cons.hyps[OF refl])
  show ?case
    unfolding steps_Cons[of "exists_op_c attrs C X" m]
              list.map(2)
              steps_Cons[of "exists_op_r attrs dn X" "rin_of m"]
    using o1 s1 r1 IH by auto
qed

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

lemma claim_prev_o_settled:
  "A.claimd (claim_prev_o obs n CB) = prev_settled_o obs n (A.claimd CB)"
proof (intro set_eqI)
  fix q :: "event_data list \<times> nat"
  obtain v i where qe: "q = (v, i)" by (cases q) auto
  have "(v, i) \<in> A.claimd (claim_prev_o obs n CB)
          \<longleftrightarrow> (v, i) \<in> prev_settled_o obs n (A.claimd CB)"
  proof (cases i)
    case 0
    show ?thesis
      unfolding claim_prev_o_def A.claim_inter_correct claimd_arity_slab 0
        prev_settled_o_def
      by (auto simp: A.claimd_def region_of_pred_correct dest: obs_known_lt_bound)
  next
    case (Suc j)
    show ?thesis
      unfolding claim_prev_o_def A.claim_inter_correct claimd_arity_slab Suc
        prev_settled_o_def
      by (auto simp: A.claimd_def region_of_pred_correct dest: obs_known_lt_bound)
  qed
  thus "q \<in> A.claimd (claim_prev_o obs n CB) \<longleftrightarrow> q \<in> prev_settled_o obs n (A.claimd CB)"
    unfolding qe .
qed

lemma claim_next_o_settled:
  "A.claimd (claim_next_o obs n CB) = next_settled_o obs n (A.claimd CB)"
proof (intro set_eqI)
  fix q :: "event_data list \<times> nat"
  obtain v i where qe: "q = (v, i)" by (cases q) auto
  have "(v, i) \<in> A.claimd (claim_next_o obs n CB)
          \<longleftrightarrow> (v, i) \<in> next_settled_o obs n (A.claimd CB)"
    unfolding claim_next_o_def A.claim_inter_correct claimd_arity_slab
      next_settled_o_def
    by (auto simp: A.claimd_def region_of_pred_correct dest: obs_known_lt_bound)
  thus "q \<in> A.claimd (claim_next_o obs n CB) \<longleftrightarrow> q \<in> next_settled_o obs n (A.claimd CB)"
    unfolding qe .
qed

lemma bclaim_claim_prev_o: "bclaim (obs_lit_bound obs) (claim_prev_o obs n CB)"
  unfolding claim_prev_o_def by (intro bclaim_inter1) (auto simp: bclaim_def)

lemma bclaim_claim_next_o: "bclaim (obs_lit_bound obs) (claim_next_o obs n CB)"
  unfolding claim_next_o_def by (intro bclaim_inter1) (auto simp: bclaim_def)

lemma prev_delta_erase:
  "A.claimd (A.claim_minus (obs_lit_bound obs)
       (claim_prev_o obs n (A.claim_union CB c)) (claim_prev_o obs n CB))
     = prev_settled_o obs n (A.claimd CB \<union> A.claimd c) - prev_settled_o obs n (A.claimd CB)"
  unfolding A.claim_minus_correct[OF bclaim_claim_prev_o] claim_prev_o_settled
    A.claim_union_correct ..

lemma prev_delta_erase_ts:
  "A.claimd (A.claim_minus (obs_lit_bound obs')
       (claim_prev_o obs' n CB) (claim_prev_o obs n CB))
     = prev_settled_o obs' n (A.claimd CB) - prev_settled_o obs n (A.claimd CB)"
  unfolding A.claim_minus_correct[OF bclaim_claim_prev_o] claim_prev_o_settled ..

lemma next_delta_erase:
  "A.claimd (A.claim_minus (obs_lit_bound obs)
       (claim_next_o obs n (A.claim_union CB c)) (claim_next_o obs n CB))
     = next_settled_o obs n (A.claimd CB \<union> A.claimd c) - next_settled_o obs n (A.claimd CB)"
  unfolding A.claim_minus_correct[OF bclaim_claim_next_o] claim_next_o_settled
    A.claim_union_correct ..

lemma next_delta_erase_ts:
  "A.claimd (A.claim_minus (obs_lit_bound obs')
       (claim_next_o obs' n CB) (claim_next_o obs n CB))
     = next_settled_o obs' n (A.claimd CB) - next_settled_o obs n (A.claimd CB)"
  unfolding A.claim_minus_correct[OF bclaim_claim_next_o] claim_next_o_settled ..

lemma pn_out_all_Val: "x \<in> set (map (\<lambda>(v, j). routput.Val (f j) v) l) \<Longrightarrow> \<exists>i v. x = routput.Val i v"
  by auto

fun prev_step_c ::
  "\<I> \<Rightarrow> nat \<Rightarrow> obs_seq \<Rightarrow> (asel \<times> region) list \<Rightarrow> (event_data list \<times> nat) list \<Rightarrow> 1 crinput
     \<Rightarrow> croutput list \<times> (obs_seq \<times> (asel \<times> region) list \<times> (event_data list \<times> nat) list)" where
  "prev_step_c I n obs CB pend (CrVal k j v) =
     (if special_certain Temporal.Past I obs j
      then ([CoVal (Suc j) v], (obs, CB, pend))
      else ([], (obs, CB, pend @ [(v, j)])))"
| "prev_step_c I n obs CB pend (CrAdv k c) =
     ([CoAdv (A.claim_minus (obs_lit_bound obs)
         (claim_prev_o obs n (A.claim_union CB c)) (claim_prev_o obs n CB))],
      (obs, A.claim_union CB c, pend))"
| "prev_step_c I n obs CB pend (CrTS i t) =
     (let obs' = insert_into_obsseq i t obs;
          fp = List.partition (\<lambda>(v, j). special_certain Temporal.Past I obs' j) pend
      in (map co_val (map (\<lambda>(v, j). routput.Val (Suc j) v) (fst fp))
            @ [CoAdv (A.claim_minus (obs_lit_bound obs')
                (claim_prev_o obs' n CB) (claim_prev_o obs n CB))],
          (obs', CB, snd fp)))"

primcorec prev_op_c ::
  "\<I> \<Rightarrow> nat \<Rightarrow> obs_seq \<Rightarrow> (asel \<times> region) list \<Rightarrow> (event_data list \<times> nat) list
     \<Rightarrow> (1 crinput, croutput) op" where
  "prev_op_c I n obs CB pend = Op (\<lambda>y.
     (fst (prev_step_c I n obs CB pend y),
      (case snd (prev_step_c I n obs CB pend y) of
        (obs', CB', pend') \<Rightarrow> prev_op_c I n obs' CB' pend')))"

lemma prev_op_c_step:
  assumes CBd: "A.claimd CB = dn\<beta>"
  obtains obs' CB' pend' where
    "map rout_of (fst (step (prev_op_c I n obs CB pend) m))
       = fst (step (prev_op_r I n obs dn\<beta> pend) (rin_of m))"
    and "snd (step (prev_op_c I n obs CB pend) m) = prev_op_c I n obs' CB' pend'"
    and "snd (step (prev_op_r I n obs dn\<beta> pend) (rin_of m))
           = prev_op_r I n obs' (A.claimd CB') pend'"
proof (cases m)
  case (CrVal k j v)
  show ?thesis
  proof (cases "special_certain Temporal.Past I obs j")
    case True
    show ?thesis
    proof (rule that[of obs CB pend])
      show "map rout_of (fst (step (prev_op_c I n obs CB pend) m))
              = fst (step (prev_op_r I n obs dn\<beta> pend) (rin_of m))"
        unfolding CrVal using True by simp
      show "snd (step (prev_op_c I n obs CB pend) m) = prev_op_c I n obs CB pend"
        unfolding CrVal using True by simp
      show "snd (step (prev_op_r I n obs dn\<beta> pend) (rin_of m))
              = prev_op_r I n obs (A.claimd CB) pend"
        unfolding CrVal using True by (simp add: CBd)
    qed
  next
    case False
    show ?thesis
    proof (rule that[of obs CB "pend @ [(v, j)]"])
      show "map rout_of (fst (step (prev_op_c I n obs CB pend) m))
              = fst (step (prev_op_r I n obs dn\<beta> pend) (rin_of m))"
        unfolding CrVal using False by simp
      show "snd (step (prev_op_c I n obs CB pend) m) = prev_op_c I n obs CB (pend @ [(v, j)])"
        unfolding CrVal using False by simp
      show "snd (step (prev_op_r I n obs dn\<beta> pend) (rin_of m))
              = prev_op_r I n obs (A.claimd CB) (pend @ [(v, j)])"
        unfolding CrVal using False by (simp add: CBd)
    qed
  qed
next
  case (CrAdv k c)
  show ?thesis
  proof (rule that[of obs "A.claim_union CB c" pend])
    show "map rout_of (fst (step (prev_op_c I n obs CB pend) m))
            = fst (step (prev_op_r I n obs dn\<beta> pend) (rin_of m))"
      unfolding CrAdv by (simp add: prev_delta_erase CBd A.claim_union_correct)
    show "snd (step (prev_op_c I n obs CB pend) m) = prev_op_c I n obs (A.claim_union CB c) pend"
      unfolding CrAdv by simp
    show "snd (step (prev_op_r I n obs dn\<beta> pend) (rin_of m))
            = prev_op_r I n obs (A.claimd (A.claim_union CB c)) pend"
      unfolding CrAdv by (simp add: CBd A.claim_union_correct)
  qed
next
  case (CrTS i t)
  show ?thesis
  proof (rule that[of "insert_into_obsseq i t obs" CB
      "snd (List.partition (\<lambda>(v, j). special_certain Temporal.Past I (insert_into_obsseq i t obs) j) pend)"])
    show "map rout_of (fst (step (prev_op_c I n obs CB pend) m))
            = fst (step (prev_op_r I n obs dn\<beta> pend) (rin_of m))"
      unfolding CrTS
      by (simp add: Let_def prev_delta_erase_ts CBd
            map_co_val_erase[OF pn_out_all_Val])
    show "snd (step (prev_op_c I n obs CB pend) m)
            = prev_op_c I n (insert_into_obsseq i t obs) CB
                (snd (List.partition (\<lambda>(v, j). special_certain Temporal.Past I
                   (insert_into_obsseq i t obs) j) pend))"
      unfolding CrTS by (simp add: Let_def)
    show "snd (step (prev_op_r I n obs dn\<beta> pend) (rin_of m))
            = prev_op_r I n (insert_into_obsseq i t obs) (A.claimd CB)
                (snd (List.partition (\<lambda>(v, j). special_certain Temporal.Past I
                   (insert_into_obsseq i t obs) j) pend))"
      unfolding CrTS by (simp add: Let_def CBd)
  qed
qed

theorem prev_op_c_steps:
  assumes CBd: "A.claimd CB = dn\<beta>"
  shows "map rout_of (fst (steps (prev_op_c I n obs CB pend) ms))
           = fst (steps (prev_op_r I n obs dn\<beta> pend) (map rin_of ms))
       \<and> (\<exists>obs' CB' pend'. snd (steps (prev_op_c I n obs CB pend) ms)
              = prev_op_c I n obs' CB' pend'
            \<and> snd (steps (prev_op_r I n obs dn\<beta> pend) (map rin_of ms))
                = prev_op_r I n obs' (A.claimd CB') pend')"
  using CBd
proof (induct ms arbitrary: obs CB pend dn\<beta>)
  case Nil
  have st: "snd (steps (prev_op_c I n obs CB pend) []) = prev_op_c I n obs CB pend"
    and str: "snd (steps (prev_op_r I n obs dn\<beta> pend) (map rin_of []))
                = prev_op_r I n obs (A.claimd CB) pend"
    by (simp_all add: Nil.prems)
  show ?case using st str by (auto intro!: exI)
next
  case (Cons m ms)
  obtain obs1 CB1 pend1 where
    o1: "map rout_of (fst (step (prev_op_c I n obs CB pend) m))
           = fst (step (prev_op_r I n obs dn\<beta> pend) (rin_of m))"
    and s1: "snd (step (prev_op_c I n obs CB pend) m) = prev_op_c I n obs1 CB1 pend1"
    and r1: "snd (step (prev_op_r I n obs dn\<beta> pend) (rin_of m))
               = prev_op_r I n obs1 (A.claimd CB1) pend1"
    using prev_op_c_step[where CB = CB and obs = obs and pend = pend and dn\<beta> = dn\<beta>
            and m = m and I = I and n = n, OF Cons.prems] by blast
  have IH: "map rout_of (fst (steps (prev_op_c I n obs1 CB1 pend1) ms))
              = fst (steps (prev_op_r I n obs1 (A.claimd CB1) pend1) (map rin_of ms))
          \<and> (\<exists>obs' CB' pend'. snd (steps (prev_op_c I n obs1 CB1 pend1) ms)
                 = prev_op_c I n obs' CB' pend'
               \<and> snd (steps (prev_op_r I n obs1 (A.claimd CB1) pend1) (map rin_of ms))
                   = prev_op_r I n obs' (A.claimd CB') pend')"
    by (rule Cons.hyps[OF refl])
  show ?case
    unfolding steps_Cons[of "prev_op_c I n obs CB pend" m]
              list.map(2)
              steps_Cons[of "prev_op_r I n obs dn\<beta> pend" "rin_of m"]
    using o1 s1 r1 IH by auto
qed

fun next_step_c ::
  "\<I> \<Rightarrow> nat \<Rightarrow> obs_seq \<Rightarrow> (asel \<times> region) list \<Rightarrow> (event_data list \<times> nat) list \<Rightarrow> 1 crinput
     \<Rightarrow> croutput list \<times> (obs_seq \<times> (asel \<times> region) list \<times> (event_data list \<times> nat) list)" where
  "next_step_c I n obs CB pend (CrVal k j v) =
     (if j = 0 then ([], (obs, CB, pend))
      else if special_certain Temporal.Future I obs j
      then ([CoVal (j - 1) v], (obs, CB, pend))
      else ([], (obs, CB, pend @ [(v, j)])))"
| "next_step_c I n obs CB pend (CrAdv k c) =
     ([CoAdv (A.claim_minus (obs_lit_bound obs)
         (claim_next_o obs n (A.claim_union CB c)) (claim_next_o obs n CB))],
      (obs, A.claim_union CB c, pend))"
| "next_step_c I n obs CB pend (CrTS i t) =
     (let obs' = insert_into_obsseq i t obs;
          fp = List.partition (\<lambda>(v, j). special_certain Temporal.Future I obs' j) pend
      in (map co_val (map (\<lambda>(v, j). routput.Val (j - 1) v) (fst fp))
            @ [CoAdv (A.claim_minus (obs_lit_bound obs')
                (claim_next_o obs' n CB) (claim_next_o obs n CB))],
          (obs', CB, snd fp)))"

primcorec next_op_c ::
  "\<I> \<Rightarrow> nat \<Rightarrow> obs_seq \<Rightarrow> (asel \<times> region) list \<Rightarrow> (event_data list \<times> nat) list
     \<Rightarrow> (1 crinput, croutput) op" where
  "next_op_c I n obs CB pend = Op (\<lambda>y.
     (fst (next_step_c I n obs CB pend y),
      (case snd (next_step_c I n obs CB pend y) of
        (obs', CB', pend') \<Rightarrow> next_op_c I n obs' CB' pend')))"

lemma next_op_c_step:
  assumes CBd: "A.claimd CB = dn\<beta>"
  obtains obs' CB' pend' where
    "map rout_of (fst (step (next_op_c I n obs CB pend) m))
       = fst (step (next_op_r I n obs dn\<beta> pend) (rin_of m))"
    and "snd (step (next_op_c I n obs CB pend) m) = next_op_c I n obs' CB' pend'"
    and "snd (step (next_op_r I n obs dn\<beta> pend) (rin_of m))
           = next_op_r I n obs' (A.claimd CB') pend'"
proof (cases m)
  case (CrVal k j v)
  show ?thesis
  proof (cases "j = 0 \<or> special_certain Temporal.Future I obs j")
    case True
    show ?thesis
    proof (rule that[of obs CB pend])
      show "map rout_of (fst (step (next_op_c I n obs CB pend) m))
              = fst (step (next_op_r I n obs dn\<beta> pend) (rin_of m))"
        unfolding CrVal using True by auto
      show "snd (step (next_op_c I n obs CB pend) m) = next_op_c I n obs CB pend"
        unfolding CrVal using True by auto
      show "snd (step (next_op_r I n obs dn\<beta> pend) (rin_of m))
              = next_op_r I n obs (A.claimd CB) pend"
        unfolding CrVal using True by (auto simp: CBd)
    qed
  next
    case False
    show ?thesis
    proof (rule that[of obs CB "pend @ [(v, j)]"])
      show "map rout_of (fst (step (next_op_c I n obs CB pend) m))
              = fst (step (next_op_r I n obs dn\<beta> pend) (rin_of m))"
        unfolding CrVal using False by auto
      show "snd (step (next_op_c I n obs CB pend) m) = next_op_c I n obs CB (pend @ [(v, j)])"
        unfolding CrVal using False by auto
      show "snd (step (next_op_r I n obs dn\<beta> pend) (rin_of m))
              = next_op_r I n obs (A.claimd CB) (pend @ [(v, j)])"
        unfolding CrVal using False by (auto simp: CBd)
    qed
  qed
next
  case (CrAdv k c)
  show ?thesis
  proof (rule that[of obs "A.claim_union CB c" pend])
    show "map rout_of (fst (step (next_op_c I n obs CB pend) m))
            = fst (step (next_op_r I n obs dn\<beta> pend) (rin_of m))"
      unfolding CrAdv by (simp add: next_delta_erase CBd A.claim_union_correct)
    show "snd (step (next_op_c I n obs CB pend) m) = next_op_c I n obs (A.claim_union CB c) pend"
      unfolding CrAdv by simp
    show "snd (step (next_op_r I n obs dn\<beta> pend) (rin_of m))
            = next_op_r I n obs (A.claimd (A.claim_union CB c)) pend"
      unfolding CrAdv by (simp add: CBd A.claim_union_correct)
  qed
next
  case (CrTS i t)
  show ?thesis
  proof (rule that[of "insert_into_obsseq i t obs" CB
      "snd (List.partition (\<lambda>(v, j). special_certain Temporal.Future I (insert_into_obsseq i t obs) j) pend)"])
    show "map rout_of (fst (step (next_op_c I n obs CB pend) m))
            = fst (step (next_op_r I n obs dn\<beta> pend) (rin_of m))"
      unfolding CrTS
      by (simp add: Let_def next_delta_erase_ts CBd
            map_co_val_erase[OF pn_out_all_Val])
    show "snd (step (next_op_c I n obs CB pend) m)
            = next_op_c I n (insert_into_obsseq i t obs) CB
                (snd (List.partition (\<lambda>(v, j). special_certain Temporal.Future I
                   (insert_into_obsseq i t obs) j) pend))"
      unfolding CrTS by (simp add: Let_def)
    show "snd (step (next_op_r I n obs dn\<beta> pend) (rin_of m))
            = next_op_r I n (insert_into_obsseq i t obs) (A.claimd CB)
                (snd (List.partition (\<lambda>(v, j). special_certain Temporal.Future I
                   (insert_into_obsseq i t obs) j) pend))"
      unfolding CrTS by (simp add: Let_def CBd)
  qed
qed

theorem next_op_c_steps:
  assumes CBd: "A.claimd CB = dn\<beta>"
  shows "map rout_of (fst (steps (next_op_c I n obs CB pend) ms))
           = fst (steps (next_op_r I n obs dn\<beta> pend) (map rin_of ms))
       \<and> (\<exists>obs' CB' pend'. snd (steps (next_op_c I n obs CB pend) ms)
              = next_op_c I n obs' CB' pend'
            \<and> snd (steps (next_op_r I n obs dn\<beta> pend) (map rin_of ms))
                = next_op_r I n obs' (A.claimd CB') pend')"
  using CBd
proof (induct ms arbitrary: obs CB pend dn\<beta>)
  case Nil
  have st: "snd (steps (next_op_c I n obs CB pend) []) = next_op_c I n obs CB pend"
    and str: "snd (steps (next_op_r I n obs dn\<beta> pend) (map rin_of []))
                = next_op_r I n obs (A.claimd CB) pend"
    by (simp_all add: Nil.prems)
  show ?case using st str by (auto intro!: exI)
next
  case (Cons m ms)
  obtain obs1 CB1 pend1 where
    o1: "map rout_of (fst (step (next_op_c I n obs CB pend) m))
           = fst (step (next_op_r I n obs dn\<beta> pend) (rin_of m))"
    and s1: "snd (step (next_op_c I n obs CB pend) m) = next_op_c I n obs1 CB1 pend1"
    and r1: "snd (step (next_op_r I n obs dn\<beta> pend) (rin_of m))
               = next_op_r I n obs1 (A.claimd CB1) pend1"
    using next_op_c_step[where CB = CB and obs = obs and pend = pend and dn\<beta> = dn\<beta>
            and m = m and I = I and n = n, OF Cons.prems] by blast
  have IH: "map rout_of (fst (steps (next_op_c I n obs1 CB1 pend1) ms))
              = fst (steps (next_op_r I n obs1 (A.claimd CB1) pend1) (map rin_of ms))
          \<and> (\<exists>obs' CB' pend'. snd (steps (next_op_c I n obs1 CB1 pend1) ms)
                 = next_op_c I n obs' CB' pend'
               \<and> snd (steps (next_op_r I n obs1 (A.claimd CB1) pend1) (map rin_of ms))
                   = next_op_r I n obs' (A.claimd CB') pend')"
    by (rule Cons.hyps[OF refl])
  show ?case
    unfolding steps_Cons[of "next_op_c I n obs CB pend" m]
              list.map(2)
              steps_Cons[of "next_op_r I n obs dn\<beta> pend" "rin_of m"]
    using o1 s1 r1 IH by auto
qed

section \<open>The fourteenth station: the atomic-guard anti-join over claims\<close>

text \<open>@{const antijoin_atom_op_r} adds one claim channel to the anti-join: the escape cylinder
  over the guard-verdict log.  The log is a concrete list in the station's state, and each
  logged verdict's escape slice is ONE relocated point cell, so the whole escape set
  @{const ESCA} is a claim by construction and every emission subtracts it exactly.\<close>

lemma cell_match_CIs: "cell_match (map CIs v) t \<longleftrightarrow> t = v"
  unfolding cell_match_def by (auto simp: list_eq_iff_nth_eq)

lemma claimd_point: "A.claimd [(ACell (map CIs v), Region 0 [(i, i)])] = {(v, i)}"
  unfolding A.claimd_def by (auto simp: cell_match_CIs)

definition esc1 :: "(2 \<Rightarrow> nat list) \<Rightarrow> event_data list \<Rightarrow> nat \<Rightarrow> (asel \<times> region) list" where
  "esc1 attrs v i = claim_relo (attrs 2) (attrs 1) [(ACell (map CIs v), Region 0 [(i, i)])]"

lemma esc1_claimd:
  assumes sub: "set (attrs 2) \<subseteq> set (attrs 1)"
      and d1: "distinct (attrs 1)" and d2: "distinct (attrs 2)"
  shows "A.claimd (esc1 attrs v i)
       = {(u, j). j = i \<and> length u = length (attrs 1)
            \<and> perm_tuple (attrs 1) (attrs 2) u = v}"
  unfolding esc1_def claim_relo_claimd[OF sub d2 d1] claimd_point by auto

definition escl ::
  "(2 \<Rightarrow> nat list) \<Rightarrow> (event_data list \<times> nat) list \<Rightarrow> (asel \<times> region) list" where
  "escl attrs vbl = concat (map (\<lambda>(v, i). esc1 attrs v i) vbl)"

lemma escl_claimd:
  assumes sub: "set (attrs 2) \<subseteq> set (attrs 1)"
      and d1: "distinct (attrs 1)" and d2: "distinct (attrs 2)"
  shows "A.claimd (escl attrs vbl)
       = ESCA (set vbl) (perm_tuple (attrs 1) (attrs 2)) (length (attrs 1))"
proof -
  have "A.claimd (escl attrs vbl) = (\<Union>x \<in> set vbl. A.claimd (case x of (v, i) \<Rightarrow> esc1 attrs v i))"
    unfolding escl_def A.claimd_concat by simp
  also have "\<dots> = ESCA (set vbl) (perm_tuple (attrs 1) (attrs 2)) (length (attrs 1))"
  proof (intro set_eqI)
    fix q :: "event_data list \<times> nat"
    obtain u j where qe: "q = (u, j)" by (cases q) auto
    show "q \<in> (\<Union>x \<in> set vbl. A.claimd (case x of (v, i) \<Rightarrow> esc1 attrs v i))
            \<longleftrightarrow> q \<in> ESCA (set vbl) (perm_tuple (attrs 1) (attrs 2)) (length (attrs 1))"
    proof
      assume "q \<in> (\<Union>x \<in> set vbl. A.claimd (case x of (v, i) \<Rightarrow> esc1 attrs v i))"
      then obtain x where x: "x \<in> set vbl"
        and mx: "q \<in> A.claimd (case x of (v, i) \<Rightarrow> esc1 attrs v i)" by auto
      obtain v i where xe: "x = (v, i)" by (cases x) auto
      show "q \<in> ESCA (set vbl) (perm_tuple (attrs 1) (attrs 2)) (length (attrs 1))"
        using x mx unfolding xe qe
        by (auto simp: esc1_claimd[OF sub d1 d2] ESCA_member)
    next
      assume "q \<in> ESCA (set vbl) (perm_tuple (attrs 1) (attrs 2)) (length (attrs 1))"
      hence lu: "length u = length (attrs 1)"
        and mem: "(perm_tuple (attrs 1) (attrs 2) u, j) \<in> set vbl"
        unfolding qe ESCA_member by auto
      have "(u, j) \<in> A.claimd
              (case (perm_tuple (attrs 1) (attrs 2) u, j) of (v, i) \<Rightarrow> esc1 attrs v i)"
        by (simp add: esc1_claimd[OF sub d1 d2] lu)
      thus "q \<in> (\<Union>x \<in> set vbl. A.claimd (case x of (v, i) \<Rightarrow> esc1 attrs v i))"
        unfolding qe using mem by blast
    qed
  qed
  finally show ?thesis .
qed

fun antijoin_atom_step_c ::
  "(2 \<Rightarrow> (asel \<times> region) list) \<Rightarrow> (2 \<Rightarrow> nat list) \<Rightarrow> (event_data list \<times> nat) list
     \<Rightarrow> (2 \<Rightarrow> (tp \<rightharpoonup> event_data list list)) \<Rightarrow> 2 crinput
     \<Rightarrow> croutput list \<times> ((2 \<Rightarrow> (asel \<times> region) list) \<times> (event_data list \<times> nat) list
          \<times> (2 \<Rightarrow> (tp \<rightharpoonup> event_data list list)))" where
  "antijoin_atom_step_c DN attrs vbl bufs (CrVal k i v) =
     (if k = 1
      then (if (perm_tuple (attrs 1) (attrs 2) v, i) \<in> set vbl
        then ([], (DN, vbl, bufs))
        else if claim_mem (perm_tuple (attrs 1) (attrs 2) v) i (DN 2)
          then ([CoVal i v], (DN, vbl, bufs))
          else ([], (DN, vbl, add_to_buf 1 i v bufs)))
      else ((if (v, i) \<in> set vbl then [] else [CoAdv (esc1 attrs v i)]),
            (DN, (v, i) # vbl,
             bufs(1 := (bufs 1)(i \<mapsto> [v' \<leftarrow> get_buf_epoch 1 i bufs.
                    perm_tuple (attrs 1) (attrs 2) v' \<noteq> v])))))"
| "antijoin_atom_step_c DN attrs vbl bufs (CrAdv k c) =
     (if k = 2
      then (concat (map (\<lambda>tp. map (CoVal tp) [v' \<leftarrow> get_buf_epoch 1 tp bufs.
                claim_mem (perm_tuple (attrs 1) (attrs 2) v') tp c])
              [0 ..< cbound c])
            @ [CoAdv (A.claim_minus
                (cbound (A.claim_inter (DN 1) (claim_relo (attrs 2) (attrs 1) c)))
                (A.claim_inter (DN 1) (claim_relo (attrs 2) (attrs 1) c))
                (escl attrs vbl))],
            (DN(k := A.claim_union (DN k) c), vbl,
             bufs(1 := (\<lambda>tp. map_option (filter (\<lambda>v'. \<not> claim_mem
                    (perm_tuple (attrs 1) (attrs 2) v') tp c)) (bufs 1 tp)))))
      else ([CoAdv (A.claim_minus
                (cbound (A.claim_inter c (claim_relo (attrs 2) (attrs 1) (DN 2))))
                (A.claim_inter c (claim_relo (attrs 2) (attrs 1) (DN 2)))
                (escl attrs vbl))],
            (DN(k := A.claim_union (DN k) c), vbl, bufs)))"
| "antijoin_atom_step_c DN attrs vbl bufs (CrTS i t) = ([], (DN, vbl, bufs))"

primcorec antijoin_atom_op_c ::
  "(2 \<Rightarrow> (asel \<times> region) list) \<Rightarrow> (2 \<Rightarrow> nat list) \<Rightarrow> (event_data list \<times> nat) list
     \<Rightarrow> (2 \<Rightarrow> (tp \<rightharpoonup> event_data list list)) \<Rightarrow> (2 crinput, croutput) op" where
  "antijoin_atom_op_c DN attrs vbl bufs = Op (\<lambda>y.
     (fst (antijoin_atom_step_c DN attrs vbl bufs y),
      (case snd (antijoin_atom_step_c DN attrs vbl bufs y) of
        (DN', vbl', bufs') \<Rightarrow> antijoin_atom_op_c DN' attrs vbl' bufs')))"

lemma antijoin_atom_op_c_step:
  assumes DN: "\<And>k. A.claimd (DN k) = dn k"
      and sub: "set (attrs 2) \<subseteq> set (attrs 1)"
      and d1: "distinct (attrs 1)" and d2: "distinct (attrs 2)"
      and p1: "tpure (length (attrs 1)) (DN 1)"
      and fin: "finite (dom (bufs (1::2)))"
      and mb: "\<And>k c. m = CrAdv k c \<Longrightarrow>
                 tpure (length (attrs k)) c \<and> (k \<noteq> 2 \<longrightarrow> tpure (length (attrs 1)) c)"
  obtains DN' vbl' bufs' where
    "map rout_of (fst (step (antijoin_atom_op_c DN attrs vbl bufs) m))
       = fst (step (antijoin_atom_op_r (length (attrs 1)) dn
                     (perm_tuple (attrs 1) (attrs 2)) (set vbl) bufs) (rin_of m))"
    and "snd (step (antijoin_atom_op_c DN attrs vbl bufs) m)
           = antijoin_atom_op_c DN' attrs vbl' bufs'"
    and "snd (step (antijoin_atom_op_r (length (attrs 1)) dn
                     (perm_tuple (attrs 1) (attrs 2)) (set vbl) bufs) (rin_of m))
           = antijoin_atom_op_r (length (attrs 1)) (\<lambda>k. A.claimd (DN' k))
               (perm_tuple (attrs 1) (attrs 2)) (set vbl') bufs'"
    and "tpure (length (attrs 1)) (DN' 1)"
    and "finite (dom (bufs' (1::2)))"
proof -
  have dneq: "dn = (\<lambda>k. A.claimd (DN k))" using DN by (auto simp: fun_eq_iff)
  show ?thesis
  proof (cases m)
    case (CrVal k i v)
    show ?thesis
    proof (cases "k = 1")
      case True
      let ?bufsR = "(if (perm_tuple (attrs 1) (attrs 2) v, i) \<in> set vbl then bufs
                     else if claim_mem (perm_tuple (attrs 1) (attrs 2) v) i (DN 2) then bufs
                     else add_to_buf 1 i v bufs)"
      show ?thesis
      proof (rule that[of DN vbl ?bufsR])
        show "map rout_of (fst (step (antijoin_atom_op_c DN attrs vbl bufs) m))
                = fst (step (antijoin_atom_op_r (length (attrs 1)) dn
                              (perm_tuple (attrs 1) (attrs 2)) (set vbl) bufs) (rin_of m))"
          unfolding CrVal dneq using True by (simp add: claim_mem_correct)
        show "snd (step (antijoin_atom_op_c DN attrs vbl bufs) m)
                = antijoin_atom_op_c DN attrs vbl ?bufsR"
          unfolding CrVal using True by (simp add: claim_mem_correct)
        show "snd (step (antijoin_atom_op_r (length (attrs 1)) dn
                          (perm_tuple (attrs 1) (attrs 2)) (set vbl) bufs) (rin_of m))
                = antijoin_atom_op_r (length (attrs 1)) (\<lambda>k. A.claimd (DN k))
                    (perm_tuple (attrs 1) (attrs 2)) (set vbl) ?bufsR"
          unfolding CrVal dneq using True by (simp add: claim_mem_correct)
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
        show "map rout_of (fst (step (antijoin_atom_op_c DN attrs vbl bufs) m))
                = fst (step (antijoin_atom_op_r (length (attrs 1)) dn
                              (perm_tuple (attrs 1) (attrs 2)) (set vbl) bufs) (rin_of m))"
          unfolding CrVal dneq using False
          by (simp add: esc1_claimd[OF sub d1 d2])
        show "snd (step (antijoin_atom_op_c DN attrs vbl bufs) m)
                = antijoin_atom_op_c DN attrs ((v, i) # vbl) ?bufs'"
          unfolding CrVal using False by simp
        show "snd (step (antijoin_atom_op_r (length (attrs 1)) dn
                          (perm_tuple (attrs 1) (attrs 2)) (set vbl) bufs) (rin_of m))
                = antijoin_atom_op_r (length (attrs 1)) (\<lambda>k. A.claimd (DN k))
                    (perm_tuple (attrs 1) (attrs 2)) (set ((v, i) # vbl)) ?bufs'"
          unfolding CrVal dneq using False by simp
        show "tpure (length (attrs 1)) (DN 1)" by (rule p1)
        show "finite (dom (?bufs' (1::2)))" using fin by simp
      qed
    qed
  next
    case (CrAdv k c)
    have pc: "tpure (length (attrs k)) c"
      and pcx: "k \<noteq> 2 \<Longrightarrow> tpure (length (attrs 1)) c" using mb CrAdv by blast+
    let ?DN' = "DN(k := A.claim_union (DN k) c)"
    have p1': "tpure (length (attrs 1)) (?DN' 1)"
      using p1 pc tpure_union by (cases "k = 1") auto
    show ?thesis
    proof (cases "k = 2")
      case True
      let ?bufs' = "bufs(1 := (\<lambda>tp. map_option (filter (\<lambda>v'. \<not> claim_mem
                      (perm_tuple (attrs 1) (attrs 2) v') tp c)) (bufs 1 tp)))"
      show ?thesis
      proof (rule that[of ?DN' vbl ?bufs'])
        have e: "A.claimd (A.claim_minus
                   (cbound (A.claim_inter (DN 1) (claim_relo (attrs 2) (attrs 1) c)))
                   (A.claim_inter (DN 1) (claim_relo (attrs 2) (attrs 1) c))
                   (escl attrs vbl))
               = {(u, i). (u, i) \<in> A.claimd (DN 1)
                    \<and> (perm_tuple (attrs 1) (attrs 2) u, i) \<in> A.claimd c}
                 - ESCA (set vbl) (perm_tuple (attrs 1) (attrs 2)) (length (attrs 1))"
          unfolding A.claim_minus_correct[OF bclaim_cbound]
            claim_inter_relo[OF sub d2 d1 p1] escl_claimd[OF sub d1 d2] ..
        have scan: "concat (map (\<lambda>tp. map (routput.Val tp) (filter (\<lambda>v'.
                       (perm_tuple (attrs 1) (attrs 2) v', tp) \<in> A.claimd c)
                       (get_buf_epoch 1 tp bufs))) [0 ..< cbound c])
                  = concat (map (\<lambda>tp. map (routput.Val tp) (filter (\<lambda>v'.
                       (perm_tuple (attrs 1) (attrs 2) v', tp) \<in> A.claimd c)
                       (get_buf_epoch 1 tp bufs))) (sorted_list_of_set (dom (bufs (1::2)))))"
        proof (rule buf_scan_cbound)
          show "finite (dom (bufs (1::2)))" by (rule fin)
        next
          fix tp v'
          assume "v' \<in> set (get_buf_epoch 1 tp bufs)"
            and mem: "(perm_tuple (attrs 1) (attrs 2) v', tp) \<in> A.claimd c"
          show "tp < cbound c" by (rule claimd_bclaim_lt[OF bclaim_cbound mem])
        qed
        show "map rout_of (fst (step (antijoin_atom_op_c DN attrs vbl bufs) m))
                = fst (step (antijoin_atom_op_r (length (attrs 1)) dn
                              (perm_tuple (attrs 1) (attrs 2)) (set vbl) bufs) (rin_of m))"
          unfolding CrAdv dneq using True
          by (simp add: e claim_mem_correct map_concat comp_def scan)
        show "finite (dom (?bufs' (1::2)))"
          using fin by (simp add: finite_dom_mapopt)
        show "snd (step (antijoin_atom_op_c DN attrs vbl bufs) m)
                = antijoin_atom_op_c ?DN' attrs vbl ?bufs'"
          unfolding CrAdv using True by (simp add: claim_mem_correct)
        have a1: "((\<lambda>k'. A.claimd (DN k'))(2 := A.claimd (DN 2) \<union> A.claimd c))
                    = (\<lambda>k'. A.claimd (?DN' k'))"
          using True by (auto simp: fun_eq_iff A.claim_union_correct)
        have a2: "bufs(1 := (\<lambda>tp. map_option (filter (\<lambda>v'.
                     (perm_tuple (attrs 1) (attrs 2) v', tp) \<notin> A.claimd c)) (bufs 1 tp)))
                    = ?bufs'"
          by (simp add: fun_eq_iff claim_mem_correct)
        show "snd (step (antijoin_atom_op_r (length (attrs 1)) dn
                          (perm_tuple (attrs 1) (attrs 2)) (set vbl) bufs) (rin_of m))
                = antijoin_atom_op_r (length (attrs 1)) (\<lambda>k'. A.claimd (?DN' k'))
                    (perm_tuple (attrs 1) (attrs 2)) (set vbl) ?bufs'"
          unfolding CrAdv dneq using True by (simp add: a1 a2)
        show "tpure (length (attrs 1)) (?DN' 1)" by (rule p1')
      qed
    next
      case False
      have pc1: "tpure (length (attrs 1)) c" using pcx False by blast
      show ?thesis
      proof (rule that[of ?DN' vbl bufs])
        show "finite (dom (bufs (1::2)))" by (rule fin)
        have e: "A.claimd (A.claim_minus
                   (cbound (A.claim_inter c (claim_relo (attrs 2) (attrs 1) (DN 2))))
                   (A.claim_inter c (claim_relo (attrs 2) (attrs 1) (DN 2)))
                   (escl attrs vbl))
               = {(u, i). (u, i) \<in> A.claimd c
                    \<and> (perm_tuple (attrs 1) (attrs 2) u, i) \<in> A.claimd (DN 2)}
                 - ESCA (set vbl) (perm_tuple (attrs 1) (attrs 2)) (length (attrs 1))"
          unfolding A.claim_minus_correct[OF bclaim_cbound]
            claim_inter_relo[OF sub d2 d1 pc1] escl_claimd[OF sub d1 d2] ..
        show "map rout_of (fst (step (antijoin_atom_op_c DN attrs vbl bufs) m))
                = fst (step (antijoin_atom_op_r (length (attrs 1)) dn
                              (perm_tuple (attrs 1) (attrs 2)) (set vbl) bufs) (rin_of m))"
          unfolding CrAdv dneq using False by (simp add: e)
        show "snd (step (antijoin_atom_op_c DN attrs vbl bufs) m)
                = antijoin_atom_op_c ?DN' attrs vbl bufs"
          unfolding CrAdv using False by simp
        have a1: "((\<lambda>k'. A.claimd (DN k'))(k := A.claimd (DN k) \<union> A.claimd c))
                    = (\<lambda>k'. A.claimd (?DN' k'))"
          by (auto simp: fun_eq_iff A.claim_union_correct)
        show "snd (step (antijoin_atom_op_r (length (attrs 1)) dn
                          (perm_tuple (attrs 1) (attrs 2)) (set vbl) bufs) (rin_of m))
                = antijoin_atom_op_r (length (attrs 1)) (\<lambda>k'. A.claimd (?DN' k'))
                    (perm_tuple (attrs 1) (attrs 2)) (set vbl) bufs"
          unfolding CrAdv dneq using False by (simp add: a1)
        show "tpure (length (attrs 1)) (?DN' 1)" by (rule p1')
      qed
    qed
  next
    case (CrTS i t)
    show ?thesis
    proof (rule that[of DN vbl bufs])
      show "map rout_of (fst (step (antijoin_atom_op_c DN attrs vbl bufs) m))
              = fst (step (antijoin_atom_op_r (length (attrs 1)) dn
                            (perm_tuple (attrs 1) (attrs 2)) (set vbl) bufs) (rin_of m))"
        unfolding CrTS by simp
      show "snd (step (antijoin_atom_op_c DN attrs vbl bufs) m)
              = antijoin_atom_op_c DN attrs vbl bufs"
        unfolding CrTS by simp
      show "snd (step (antijoin_atom_op_r (length (attrs 1)) dn
                        (perm_tuple (attrs 1) (attrs 2)) (set vbl) bufs) (rin_of m))
              = antijoin_atom_op_r (length (attrs 1)) (\<lambda>k. A.claimd (DN k))
                  (perm_tuple (attrs 1) (attrs 2)) (set vbl) bufs"
        unfolding CrTS dneq by simp
      show "tpure (length (attrs 1)) (DN 1)" by (rule p1)
      show "finite (dom (bufs (1::2)))" by (rule fin)
    qed
  qed
qed

theorem antijoin_atom_op_c_steps:
  assumes DN: "\<And>k. A.claimd (DN k) = dn k"
      and sub: "set (attrs 2) \<subseteq> set (attrs 1)"
      and d1: "distinct (attrs 1)" and d2: "distinct (attrs 2)"
      and p1: "tpure (length (attrs 1)) (DN 1)"
      and fin: "finite (dom (bufs (1::2)))"
      and mbs: "\<forall>k c. CrAdv k c \<in> set ms \<longrightarrow>
                  tpure (length (attrs k)) c \<and> (k \<noteq> 2 \<longrightarrow> tpure (length (attrs 1)) c)"
  shows "map rout_of (fst (steps (antijoin_atom_op_c DN attrs vbl bufs) ms))
           = fst (steps (antijoin_atom_op_r (length (attrs 1)) dn
                          (perm_tuple (attrs 1) (attrs 2)) (set vbl) bufs) (map rin_of ms))
       \<and> (\<exists>DN' vbl' bufs'. snd (steps (antijoin_atom_op_c DN attrs vbl bufs) ms)
             = antijoin_atom_op_c DN' attrs vbl' bufs'
           \<and> snd (steps (antijoin_atom_op_r (length (attrs 1)) dn
                          (perm_tuple (attrs 1) (attrs 2)) (set vbl) bufs) (map rin_of ms))
               = antijoin_atom_op_r (length (attrs 1)) (\<lambda>k. A.claimd (DN' k))
                   (perm_tuple (attrs 1) (attrs 2)) (set vbl') bufs')"
  using DN p1 fin mbs
proof (induct ms arbitrary: DN dn vbl bufs)
  case Nil
  have "antijoin_atom_op_r (length (attrs 1)) dn (perm_tuple (attrs 1) (attrs 2)) (set vbl) bufs
          = antijoin_atom_op_r (length (attrs 1)) (\<lambda>k. A.claimd (DN k))
              (perm_tuple (attrs 1) (attrs 2)) (set vbl) bufs"
    by (simp add: fun_eq_iff Nil.prems(1))
  thus ?case by auto
next
  case (Cons m ms)
  have mb: "\<And>k c. m = CrAdv k c \<Longrightarrow>
              tpure (length (attrs k)) c \<and> (k \<noteq> 2 \<longrightarrow> tpure (length (attrs 1)) c)"
    using Cons.prems(4) by auto
  obtain DN1 vbl1 bufs1 where
    o1: "map rout_of (fst (step (antijoin_atom_op_c DN attrs vbl bufs) m))
           = fst (step (antijoin_atom_op_r (length (attrs 1)) dn
                         (perm_tuple (attrs 1) (attrs 2)) (set vbl) bufs) (rin_of m))"
    and s1: "snd (step (antijoin_atom_op_c DN attrs vbl bufs) m)
               = antijoin_atom_op_c DN1 attrs vbl1 bufs1"
    and r1: "snd (step (antijoin_atom_op_r (length (attrs 1)) dn
                         (perm_tuple (attrs 1) (attrs 2)) (set vbl) bufs) (rin_of m))
               = antijoin_atom_op_r (length (attrs 1)) (\<lambda>k. A.claimd (DN1 k))
                   (perm_tuple (attrs 1) (attrs 2)) (set vbl1) bufs1"
    and pp1: "tpure (length (attrs 1)) (DN1 1)"
    and ff1: "finite (dom (bufs1 (1::2)))"
    using antijoin_atom_op_c_step[where DN = DN and dn = dn and attrs = attrs
            and vbl = vbl and bufs = bufs and m = m,
            OF Cons.prems(1) sub d1 d2 Cons.prems(2) Cons.prems(3) mb] by blast
  have tails: "\<forall>k c. CrAdv k c \<in> set ms \<longrightarrow>
                 tpure (length (attrs k)) c \<and> (k \<noteq> 2 \<longrightarrow> tpure (length (attrs 1)) c)"
    using Cons.prems(4) by auto
  have IH: "map rout_of (fst (steps (antijoin_atom_op_c DN1 attrs vbl1 bufs1) ms))
              = fst (steps (antijoin_atom_op_r (length (attrs 1)) (\<lambda>k. A.claimd (DN1 k))
                            (perm_tuple (attrs 1) (attrs 2)) (set vbl1) bufs1) (map rin_of ms))
          \<and> (\<exists>DN' vbl' bufs'. snd (steps (antijoin_atom_op_c DN1 attrs vbl1 bufs1) ms)
                = antijoin_atom_op_c DN' attrs vbl' bufs'
             \<and> snd (steps (antijoin_atom_op_r (length (attrs 1)) (\<lambda>k. A.claimd (DN1 k))
                           (perm_tuple (attrs 1) (attrs 2)) (set vbl1) bufs1) (map rin_of ms))
                 = antijoin_atom_op_r (length (attrs 1)) (\<lambda>k. A.claimd (DN' k))
                     (perm_tuple (attrs 1) (attrs 2)) (set vbl') bufs')"
    by (rule Cons.hyps[where dn = "\<lambda>k. A.claimd (DN1 k)" and DN = DN1
          and vbl = vbl1 and bufs = bufs1, OF refl pp1 ff1 tails])
  show ?case
    unfolding steps_Cons[of "antijoin_atom_op_c DN attrs vbl bufs" m]
              list.map(2)
              steps_Cons[of "antijoin_atom_op_r (length (attrs 1)) dn
                              (perm_tuple (attrs 1) (attrs 2)) (set vbl) bufs" "rin_of m"]
    using o1 s1 r1 IH by auto
qed

section \<open>The fifteenth station: the negated-temporal atoms over claims\<close>

text \<open>@{const neg_atom_op_r} augments each negated-temporal settled set with the KILL set from
  the \<alpha>-verdict log.  The log is finite and concrete, so tuple space partitions by which logged
  \<alpha>-value the projection hits: each logged value contributes one relocated point cell whose
  region is that value's own window sweep, and the tuples hitting no logged value share the
  empty-log sweep behind one relocated complement stripe.  The kill set is therefore a claim by
  construction, and every emission is again a bounded claim difference.\<close>

lemma bclaim_claim_relo: "bclaim N c \<Longrightarrow> bclaim N (claim_relo xs zs c)"
  unfolding bclaim_def claim_relo_def by auto

lemma filter_fst_empty: "u \<notin> set (map fst val) \<Longrightarrow> filter (\<lambda>p. fst p = u) val = []"
  by (induct val) auto

lemma in_K_list: "k \<in> set (map snd (filter (\<lambda>p. fst p = w) val)) \<longleftrightarrow> (w, k) \<in> set val"
  by force

lemma in_K_img: "k \<in> snd ` {x \<in> set val. fst x = w} \<longleftrightarrow> (w, k) \<in> set val"
  by force

fun nkill_pred :: "Temporal \<Rightarrow> \<I> \<Rightarrow> obs_seq \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> bool" where
  "nkill_pred Temporal.Past I obs K i =
     (\<forall>j. j \<le> i \<longrightarrow> \<not> ofail I obs i j \<longrightarrow> (\<exists>k \<in> {j<..i}. k \<in> set K))"
| "nkill_pred Temporal.Future I obs K i =
     (\<forall>j. i \<le> j \<longrightarrow> \<not> oufail I obs i j \<longrightarrow> (\<exists>k \<in> {i..<j}. k \<in> set K))"

definition nkill_claim ::
  "Temporal \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> \<I> \<Rightarrow> obs_seq \<Rightarrow> (event_data list \<times> nat) list
     \<Rightarrow> (asel \<times> region) list" where
  "nkill_claim mode a\<alpha> a\<beta> I obs val = claim_relo a\<alpha> a\<beta>
     ((ANot (map (\<lambda>w. map CIs w) (remdups (map fst val))),
       region_of_pred (obs_lit_bound obs) (\<lambda>i. obs_known obs i \<and> nkill_pred mode I obs [] i))
      # map (\<lambda>w. (ACell (map CIs w),
           region_of_pred (obs_lit_bound obs) (\<lambda>i. obs_known obs i \<and>
             nkill_pred mode I obs (map snd (filter (\<lambda>p. fst p = w) val)) i)))
          (remdups (map fst val)))"

lemma killcore_claimd:
  "(u, i) \<in> A.claimd
     ((ANot (map (\<lambda>w. map CIs w) (remdups (map fst val))),
       region_of_pred B (\<lambda>i. Q i \<and> P [] i))
      # map (\<lambda>w. (ACell (map CIs w),
           region_of_pred B (\<lambda>i. Q i \<and> P (map snd (filter (\<lambda>p. fst p = w) val)) i)))
          (remdups (map fst val)))
   \<longleftrightarrow> (i < B \<and> Q i \<and> P (map snd (filter (\<lambda>p. fst p = u) val)) i)"
proof (cases "u \<in> set (map fst val)")
  case True
  have head: "u \<notin> adenot (ANot (map (\<lambda>w. map CIs w) (remdups (map fst val))))"
    using True by (auto simp: cell_match_CIs)
  show ?thesis
  proof
    assume "(u, i) \<in> A.claimd
       ((ANot (map (\<lambda>w. map CIs w) (remdups (map fst val))),
         region_of_pred B (\<lambda>i. Q i \<and> P [] i))
        # map (\<lambda>w. (ACell (map CIs w),
             region_of_pred B (\<lambda>i. Q i \<and> P (map snd (filter (\<lambda>p. fst p = w) val)) i)))
            (remdups (map fst val)))"
    thus "i < B \<and> Q i \<and> P (map snd (filter (\<lambda>p. fst p = u) val)) i"
      unfolding A.claimd_def using head
      by (auto simp: cell_match_CIs region_of_pred_correct)
  next
    assume R: "i < B \<and> Q i \<and> P (map snd (filter (\<lambda>p. fst p = u) val)) i"
    have m: "(ACell (map CIs u),
        region_of_pred B (\<lambda>i. Q i \<and> P (map snd (filter (\<lambda>p. fst p = u) val)) i))
          \<in> set ((ANot (map (\<lambda>w. map CIs w) (remdups (map fst val))),
              region_of_pred B (\<lambda>i. Q i \<and> P [] i))
             # map (\<lambda>w. (ACell (map CIs w),
                  region_of_pred B (\<lambda>i. Q i \<and> P (map snd (filter (\<lambda>p. fst p = w) val)) i)))
                 (remdups (map fst val)))"
      using True by force
    have wit: "u \<in> adenot (ACell (map CIs u))" by (simp add: cell_match_CIs)
    have reg: "i \<in> rdenot (region_of_pred B
        (\<lambda>i. Q i \<and> P (map snd (filter (\<lambda>p. fst p = u) val)) i))"
      using R by (simp add: region_of_pred_correct)
    have ex: "\<exists>p \<in> set
        ((ANot (map (\<lambda>w. map CIs w) (remdups (map fst val))),
          region_of_pred B (\<lambda>i. Q i \<and> P [] i))
         # map (\<lambda>w. (ACell (map CIs w),
              region_of_pred B (\<lambda>i. Q i \<and> P (map snd (filter (\<lambda>p. fst p = w) val)) i)))
             (remdups (map fst val))).
        u \<in> adenot (fst p) \<and> i \<in> rdenot (snd p)"
      using wit reg by (intro bexI[OF _ m]) simp
    show "(u, i) \<in> A.claimd
       ((ANot (map (\<lambda>w. map CIs w) (remdups (map fst val))),
         region_of_pred B (\<lambda>i. Q i \<and> P [] i))
        # map (\<lambda>w. (ACell (map CIs w),
             region_of_pred B (\<lambda>i. Q i \<and> P (map snd (filter (\<lambda>p. fst p = w) val)) i)))
            (remdups (map fst val)))"
      unfolding A.claimd_def using ex by simp
  qed
next
  case False
  have fe: "filter (\<lambda>p. fst p = u) val = []" using False by (rule filter_fst_empty)
  have nomatch: "\<not> cell_match (map CIs w) u" if "w \<in> set (remdups (map fst val))" for w
    using that False by (auto simp: cell_match_CIs)
  show ?thesis
  proof
    assume "(u, i) \<in> A.claimd
       ((ANot (map (\<lambda>w. map CIs w) (remdups (map fst val))),
         region_of_pred B (\<lambda>i. Q i \<and> P [] i))
        # map (\<lambda>w. (ACell (map CIs w),
             region_of_pred B (\<lambda>i. Q i \<and> P (map snd (filter (\<lambda>p. fst p = w) val)) i)))
            (remdups (map fst val)))"
    thus "i < B \<and> Q i \<and> P (map snd (filter (\<lambda>p. fst p = u) val)) i"
      unfolding A.claimd_def using nomatch
      by (auto simp: cell_match_CIs region_of_pred_correct fe)
  next
    assume R: "i < B \<and> Q i \<and> P (map snd (filter (\<lambda>p. fst p = u) val)) i"
    have hu: "u \<in> adenot (ANot (map (\<lambda>w. map CIs w) (remdups (map fst val))))"
      using nomatch by auto
    show "(u, i) \<in> A.claimd
       ((ANot (map (\<lambda>w. map CIs w) (remdups (map fst val))),
         region_of_pred B (\<lambda>i. Q i \<and> P [] i))
        # map (\<lambda>w. (ACell (map CIs w),
             region_of_pred B (\<lambda>i. Q i \<and> P (map snd (filter (\<lambda>p. fst p = w) val)) i)))
            (remdups (map fst val)))"
      unfolding A.claimd_def using hu R fe by (auto simp: region_of_pred_correct)
  qed
qed

lemma nkill_claim_settled:
  assumes sub: "set a\<alpha> \<subseteq> set a\<beta>" and da: "distinct a\<alpha>" and db: "distinct a\<beta>"
  shows "A.claimd (nkill_claim mode a\<alpha> a\<beta> I obs val)
       = nkill_o mode (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>) (set val)"
proof (intro set_eqI)
  fix q :: "event_data list \<times> nat"
  obtain t i where qe: "q = (t, i)" by (cases q) auto
  have L: "(t, i) \<in> A.claimd (nkill_claim mode a\<alpha> a\<beta> I obs val)
             \<longleftrightarrow> (length t = length a\<beta> \<and> (i < obs_lit_bound obs \<and> obs_known obs i \<and>
                  nkill_pred mode I obs
                    (map snd (filter (\<lambda>p. fst p = perm_tuple a\<beta> a\<alpha> t) val)) i))"
    unfolding nkill_claim_def claim_relo_claimd[OF sub da db]
    by (simp add: killcore_claimd)
  show "q \<in> A.claimd (nkill_claim mode a\<alpha> a\<beta> I obs val)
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

lemma bclaim_nkill_claim: "bclaim (obs_lit_bound obs) (nkill_claim mode a\<alpha> a\<beta> I obs val)"
  unfolding nkill_claim_def
  by (intro bclaim_claim_relo) (auto simp: bclaim_def region_of_pred_correct)

definition nsn_claim ::
  "Temporal \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> \<I> \<Rightarrow> obs_seq
     \<Rightarrow> (asel \<times> region) list \<Rightarrow> (asel \<times> region) list \<Rightarrow> (event_data list \<times> nat) list
     \<Rightarrow> (asel \<times> region) list" where
  "nsn_claim mode a\<alpha> a\<beta> I obs CA CB val =
     A.claim_union (claim_neg_o mode a\<alpha> a\<beta> I obs CA CB) (nkill_claim mode a\<alpha> a\<beta> I obs val)"

lemma nsn_claim_settled:
  assumes sub: "set a\<alpha> \<subseteq> set a\<beta>" and da: "distinct a\<alpha>" and db: "distinct a\<beta>"
  shows "A.claimd (nsn_claim mode a\<alpha> a\<beta> I obs CA CB val)
       = nsn_o mode (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>)
           (A.claimd CA) (A.claimd CB) (set val)"
  unfolding nsn_claim_def nsn_o_def A.claim_union_correct
    claim_neg_o_settled[OF assms] nkill_claim_settled[OF assms] ..

lemma bclaim_nsn_claim: "bclaim (obs_lit_bound obs) (nsn_claim mode a\<alpha> a\<beta> I obs CA CB val)"
  unfolding nsn_claim_def
  by (rule bclaim_union[OF bclaim_claim_neg_o bclaim_nkill_claim])

lemma nsn_delta_erase:
  assumes sub: "set a\<alpha> \<subseteq> set a\<beta>" and da: "distinct a\<alpha>" and db: "distinct a\<beta>"
  shows "A.claimd (A.claim_minus (obs_lit_bound obs2)
           (nsn_claim mode a\<alpha> a\<beta> I obs2 CA2 CB2 val2)
           (nsn_claim mode a\<alpha> a\<beta> I obs1 CA1 CB1 val1))
       = nsn_o mode (perm_tuple a\<beta> a\<alpha>) I obs2 (length a\<beta>)
           (A.claimd CA2) (A.claimd CB2) (set val2)
         - nsn_o mode (perm_tuple a\<beta> a\<alpha>) I obs1 (length a\<beta>)
           (A.claimd CA1) (A.claimd CB1) (set val1)"
  unfolding A.claim_minus_correct[OF bclaim_nsn_claim] nsn_claim_settled[OF assms] ..

fun neg_atom_step_c ::
  "Temporal \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> \<I> \<Rightarrow> obs_seq
     \<Rightarrow> (asel \<times> region) list \<Rightarrow> (asel \<times> region) list
     \<Rightarrow> (event_data list \<times> nat) list \<Rightarrow> (event_data list \<times> nat) list \<Rightarrow> 2 crinput
     \<Rightarrow> croutput list \<times> (obs_seq \<times> ((asel \<times> region) list \<times> (asel \<times> region) list)
          \<times> (event_data list \<times> nat) list \<times> (event_data list \<times> nat) list)" where
  "neg_atom_step_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> (CrVal k j v) =
     (if k = 1
      then (map co_val (emit_delta
              (set (nemit mode a\<alpha> a\<beta> I obs CA v\<alpha> v\<beta>))
              (set (nemit mode a\<alpha> a\<beta> I obs CA ((v, j) # v\<alpha>) v\<beta>)))
            @ [CoAdv (A.claim_minus (obs_lit_bound obs)
                (nsn_claim mode a\<alpha> a\<beta> I obs CA CB ((v, j) # v\<alpha>))
                (nsn_claim mode a\<alpha> a\<beta> I obs CA CB v\<alpha>))],
            (obs, (CA, CB), (v, j) # v\<alpha>, v\<beta>))
      else (map co_val (emit_delta
              (set (nemit mode a\<alpha> a\<beta> I obs CA v\<alpha> v\<beta>))
              (set (nemit mode a\<alpha> a\<beta> I obs CA v\<alpha> ((v, j) # v\<beta>)))),
            (obs, (CA, CB), v\<alpha>, (v, j) # v\<beta>)))"
| "neg_atom_step_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> (CrAdv k c) =
     (if k = 1
      then (map co_val (emit_delta
              (set (nemit mode a\<alpha> a\<beta> I obs CA v\<alpha> v\<beta>))
              (set (nemit mode a\<alpha> a\<beta> I obs (A.claim_union CA c) v\<alpha> v\<beta>)))
            @ [CoAdv (A.claim_minus (obs_lit_bound obs)
                (nsn_claim mode a\<alpha> a\<beta> I obs (A.claim_union CA c) CB v\<alpha>)
                (nsn_claim mode a\<alpha> a\<beta> I obs CA CB v\<alpha>))],
            (obs, (A.claim_union CA c, CB), v\<alpha>, v\<beta>))
      else ([CoAdv (A.claim_minus (obs_lit_bound obs)
                (nsn_claim mode a\<alpha> a\<beta> I obs CA (A.claim_union CB c) v\<alpha>)
                (nsn_claim mode a\<alpha> a\<beta> I obs CA CB v\<alpha>))],
            (obs, (CA, A.claim_union CB c), v\<alpha>, v\<beta>)))"
| "neg_atom_step_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> (CrTS i t) =
     (let obs' = insert_into_obsseq i t obs
      in (map co_val (emit_delta
              (set (nemit mode a\<alpha> a\<beta> I obs CA v\<alpha> v\<beta>))
              (set (nemit mode a\<alpha> a\<beta> I obs' CA v\<alpha> v\<beta>)))
            @ [CoAdv (A.claim_minus (obs_lit_bound obs')
                (nsn_claim mode a\<alpha> a\<beta> I obs' CA CB v\<alpha>)
                (nsn_claim mode a\<alpha> a\<beta> I obs CA CB v\<alpha>))],
          (obs', (CA, CB), v\<alpha>, v\<beta>)))"

primcorec neg_atom_op_c ::
  "Temporal \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> \<I> \<Rightarrow> obs_seq
     \<Rightarrow> (asel \<times> region) list \<Rightarrow> (asel \<times> region) list
     \<Rightarrow> (event_data list \<times> nat) list \<Rightarrow> (event_data list \<times> nat) list
     \<Rightarrow> (2 crinput, croutput) op" where
  "neg_atom_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> = Op (\<lambda>y.
     (fst (neg_atom_step_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> y),
      (case snd (neg_atom_step_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> y) of
        (obs', (CA', CB'), v\<alpha>', v\<beta>') \<Rightarrow> neg_atom_op_c mode a\<alpha> a\<beta> I obs' CA' CB' v\<alpha>' v\<beta>')))"

lemma neg_atom_op_c_step:
  assumes CAd: "A.claimd CA = dn\<alpha>" and CBd: "A.claimd CB = dn\<beta>"
      and sub: "set a\<alpha> \<subseteq> set a\<beta>" and da: "distinct a\<alpha>" and db: "distinct a\<beta>"
  obtains obs' CA' CB' v\<alpha>' v\<beta>' where
    "map rout_of (fst (step (neg_atom_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m))
       = fst (step (neg_atom_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                   (rin_of m))"
    and "snd (step (neg_atom_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
           = neg_atom_op_c mode a\<alpha> a\<beta> I obs' CA' CB' v\<alpha>' v\<beta>'"
    and "snd (step (neg_atom_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                   (rin_of m))
           = neg_atom_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs'
               (A.claimd CA') (A.claimd CB') v\<alpha>' v\<beta>'"
proof (cases m)
  case (CrVal k j v)
  show ?thesis
  proof (cases "k = 1")
    case True
    show ?thesis
    proof (rule that[of obs CA CB "(v, j) # v\<alpha>" v\<beta>])
      have e: "A.claimd (A.claim_minus (obs_lit_bound obs)
                 (nsn_claim mode a\<alpha> a\<beta> I obs CA CB ((v, j) # v\<alpha>))
                 (nsn_claim mode a\<alpha> a\<beta> I obs CA CB v\<alpha>))
             = nsn_o mode (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>) dn\<alpha> dn\<beta> (set ((v, j) # v\<alpha>))
               - nsn_o mode (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>) dn\<alpha> dn\<beta> (set v\<alpha>)"
        unfolding nsn_delta_erase[OF sub da db] by (simp add: CAd CBd)
      show "map rout_of (fst (step (neg_atom_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m))
              = fst (step (neg_atom_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                            dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rin_of m))"
        unfolding CrVal using True
        by (simp add: e CAd nemit_set map_co_val_erase[OF emit_delta_all_Val])
      show "snd (step (neg_atom_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
              = neg_atom_op_c mode a\<alpha> a\<beta> I obs CA CB ((v, j) # v\<alpha>) v\<beta>"
        unfolding CrVal using True by simp
      show "snd (step (neg_atom_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                        dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rin_of m))
              = neg_atom_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                  (A.claimd CA) (A.claimd CB) ((v, j) # v\<alpha>) v\<beta>"
        unfolding CrVal using True by (simp add: CAd CBd)
    qed
  next
    case False
    show ?thesis
    proof (rule that[of obs CA CB v\<alpha> "(v, j) # v\<beta>"])
      show "map rout_of (fst (step (neg_atom_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m))
              = fst (step (neg_atom_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                            dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rin_of m))"
        unfolding CrVal using False
        by (simp add: CAd nemit_set map_co_val_erase[OF emit_delta_all_Val])
      show "snd (step (neg_atom_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
              = neg_atom_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> ((v, j) # v\<beta>)"
        unfolding CrVal using False by simp
      show "snd (step (neg_atom_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                        dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rin_of m))
              = neg_atom_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                  (A.claimd CA) (A.claimd CB) v\<alpha> ((v, j) # v\<beta>)"
        unfolding CrVal using False by (simp add: CAd CBd)
    qed
  qed
next
  case (CrAdv k c)
  show ?thesis
  proof (cases "k = 1")
    case True
    show ?thesis
    proof (rule that[of obs "A.claim_union CA c" CB v\<alpha> v\<beta>])
      have e: "A.claimd (A.claim_minus (obs_lit_bound obs)
                 (nsn_claim mode a\<alpha> a\<beta> I obs (A.claim_union CA c) CB v\<alpha>)
                 (nsn_claim mode a\<alpha> a\<beta> I obs CA CB v\<alpha>))
             = nsn_o mode (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>)
                 (dn\<alpha> \<union> A.claimd c) dn\<beta> (set v\<alpha>)
               - nsn_o mode (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>) dn\<alpha> dn\<beta> (set v\<alpha>)"
        unfolding nsn_delta_erase[OF sub da db]
        by (simp add: A.claim_union_correct CAd CBd)
      show "map rout_of (fst (step (neg_atom_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m))
              = fst (step (neg_atom_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                            dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rin_of m))"
        unfolding CrAdv using True
        by (simp add: e CAd A.claim_union_correct
              nemit_set map_co_val_erase[OF emit_delta_all_Val])
      show "snd (step (neg_atom_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
              = neg_atom_op_c mode a\<alpha> a\<beta> I obs (A.claim_union CA c) CB v\<alpha> v\<beta>"
        unfolding CrAdv using True by simp
      show "snd (step (neg_atom_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                        dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rin_of m))
              = neg_atom_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                  (A.claimd (A.claim_union CA c)) (A.claimd CB) v\<alpha> v\<beta>"
        unfolding CrAdv using True by (simp add: A.claim_union_correct CAd CBd)
    qed
  next
    case False
    show ?thesis
    proof (rule that[of obs CA "A.claim_union CB c" v\<alpha> v\<beta>])
      have e: "A.claimd (A.claim_minus (obs_lit_bound obs)
                 (nsn_claim mode a\<alpha> a\<beta> I obs CA (A.claim_union CB c) v\<alpha>)
                 (nsn_claim mode a\<alpha> a\<beta> I obs CA CB v\<alpha>))
             = nsn_o mode (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>)
                 dn\<alpha> (dn\<beta> \<union> A.claimd c) (set v\<alpha>)
               - nsn_o mode (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>) dn\<alpha> dn\<beta> (set v\<alpha>)"
        unfolding nsn_delta_erase[OF sub da db]
        by (simp add: A.claim_union_correct CAd CBd)
      show "map rout_of (fst (step (neg_atom_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m))
              = fst (step (neg_atom_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                            dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rin_of m))"
        unfolding CrAdv using False by (simp add: e)
      show "snd (step (neg_atom_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
              = neg_atom_op_c mode a\<alpha> a\<beta> I obs CA (A.claim_union CB c) v\<alpha> v\<beta>"
        unfolding CrAdv using False by simp
      show "snd (step (neg_atom_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                        dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rin_of m))
              = neg_atom_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                  (A.claimd CA) (A.claimd (A.claim_union CB c)) v\<alpha> v\<beta>"
        unfolding CrAdv using False by (simp add: A.claim_union_correct CAd CBd)
    qed
  qed
next
  case (CrTS i t)
  show ?thesis
  proof (rule that[of "insert_into_obsseq i t obs" CA CB v\<alpha> v\<beta>])
    have e: "A.claimd (A.claim_minus (obs_lit_bound (insert_into_obsseq i t obs))
               (nsn_claim mode a\<alpha> a\<beta> I (insert_into_obsseq i t obs) CA CB v\<alpha>)
               (nsn_claim mode a\<alpha> a\<beta> I obs CA CB v\<alpha>))
           = nsn_o mode (perm_tuple a\<beta> a\<alpha>) I (insert_into_obsseq i t obs) (length a\<beta>)
               dn\<alpha> dn\<beta> (set v\<alpha>)
             - nsn_o mode (perm_tuple a\<beta> a\<alpha>) I obs (length a\<beta>) dn\<alpha> dn\<beta> (set v\<alpha>)"
      unfolding nsn_delta_erase[OF sub da db] by (simp add: CAd CBd)
    show "map rout_of (fst (step (neg_atom_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m))
            = fst (step (neg_atom_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                          dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rin_of m))"
      unfolding CrTS
      by (simp add: Let_def e CAd nemit_set map_co_val_erase[OF emit_delta_all_Val])
    show "snd (step (neg_atom_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
            = neg_atom_op_c mode a\<alpha> a\<beta> I (insert_into_obsseq i t obs) CA CB v\<alpha> v\<beta>"
      unfolding CrTS by (simp add: Let_def)
    show "snd (step (neg_atom_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
                    (rin_of m))
            = neg_atom_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) (insert_into_obsseq i t obs)
                (A.claimd CA) (A.claimd CB) v\<alpha> v\<beta>"
      unfolding CrTS by (simp add: Let_def CAd CBd)
  qed
qed

theorem neg_atom_op_c_steps:
  assumes CAd: "A.claimd CA = dn\<alpha>" and CBd: "A.claimd CB = dn\<beta>"
      and sub: "set a\<alpha> \<subseteq> set a\<beta>" and da: "distinct a\<alpha>" and db: "distinct a\<beta>"
  shows "map rout_of (fst (steps (neg_atom_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) ms))
           = fst (steps (neg_atom_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                          dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (map rin_of ms))
       \<and> (\<exists>obs' CA' CB' v\<alpha>' v\<beta>'.
            snd (steps (neg_atom_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) ms)
              = neg_atom_op_c mode a\<alpha> a\<beta> I obs' CA' CB' v\<alpha>' v\<beta>'
          \<and> snd (steps (neg_atom_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                         dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (map rin_of ms))
              = neg_atom_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs'
                  (A.claimd CA') (A.claimd CB') v\<alpha>' v\<beta>')"
  using CAd CBd
proof (induct ms arbitrary: obs CA CB dn\<alpha> dn\<beta> v\<alpha> v\<beta>)
  case Nil
  have st: "snd (steps (neg_atom_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) [])
              = neg_atom_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>"
    and str: "snd (steps (neg_atom_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                    dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (map rin_of []))
              = neg_atom_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                  (A.claimd CA) (A.claimd CB) v\<alpha> v\<beta>"
    by (simp_all add: Nil.prems)
  show ?case using st str by (auto intro!: exI)
next
  case (Cons m ms)
  obtain obs1 CA1 CB1 va1 vb1 where
    o1: "map rout_of (fst (step (neg_atom_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m))
           = fst (step (neg_atom_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                         dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rin_of m))"
    and s1: "snd (step (neg_atom_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
               = neg_atom_op_c mode a\<alpha> a\<beta> I obs1 CA1 CB1 va1 vb1"
    and r1: "snd (step (neg_atom_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                         dn\<alpha> dn\<beta> v\<alpha> v\<beta>) (rin_of m))
               = neg_atom_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs1
                   (A.claimd CA1) (A.claimd CB1) va1 vb1"
    using neg_atom_op_c_step[where CA = CA and CB = CB and dn\<alpha> = dn\<alpha> and dn\<beta> = dn\<beta>
            and obs = obs and v\<alpha> = v\<alpha> and v\<beta> = v\<beta> and m = m and mode = mode,
            OF Cons.prems(1) Cons.prems(2) sub da db] by blast
  have IH: "map rout_of (fst (steps (neg_atom_op_c mode a\<alpha> a\<beta> I obs1 CA1 CB1 va1 vb1) ms))
              = fst (steps (neg_atom_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs1
                            (A.claimd CA1) (A.claimd CB1) va1 vb1) (map rin_of ms))
          \<and> (\<exists>obs' CA' CB' v\<alpha>' v\<beta>'.
               snd (steps (neg_atom_op_c mode a\<alpha> a\<beta> I obs1 CA1 CB1 va1 vb1) ms)
                 = neg_atom_op_c mode a\<alpha> a\<beta> I obs' CA' CB' v\<alpha>' v\<beta>'
             \<and> snd (steps (neg_atom_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs1
                           (A.claimd CA1) (A.claimd CB1) va1 vb1) (map rin_of ms))
                 = neg_atom_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs'
                     (A.claimd CA') (A.claimd CB') v\<alpha>' v\<beta>')"
    by (rule Cons.hyps[OF refl refl])
  show ?case
    unfolding steps_Cons[of "neg_atom_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>" m]
              list.map(2)
              steps_Cons[of "neg_atom_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs
                              dn\<alpha> dn\<beta> v\<alpha> v\<beta>" "rin_of m"]
    using o1 s1 r1 IH by auto
qed

section \<open>The network wiring: composing station simulations\<close>

text \<open>Every station theorem has the same shape: over any admissible run, the claim operator's
  outputs erase to the reference operator's outputs, and its state stays inside the station
  family.  @{const comp_op_r} composes children with a node operator, so the wiring layer needs
  that shape as ONE predicate, closed under steps, together with the claim twin of the
  composition and a fold invariant: the run-level predicate is transition-closed by prefix
  cancellation, so no coinduction is needed.  The predicate also carries the output PURITY the
  consumers demand: every advance claim a subnetwork emits denotes tuples of its own arity.\<close>

definition csim ::
  "('ci \<Rightarrow> 'ri) \<Rightarrow> ('ci \<Rightarrow> bool) \<Rightarrow> nat
     \<Rightarrow> ('ci, croutput) op \<Rightarrow> ('ri, event_data routput) op \<Rightarrow> bool" where
  "csim ein P n C R \<longleftrightarrow> (\<forall>ms. (\<forall>m \<in> set ms. P m) \<longrightarrow>
       map rout_of (fst (steps C ms)) = fst (steps R (map ein ms))
     \<and> (\<forall>c. CoAdv c \<in> set (fst (steps C ms)) \<longrightarrow> tpure n c))"

lemma csimD_out:
  "csim ein P n C R \<Longrightarrow> \<forall>m \<in> set ms. P m \<Longrightarrow>
   map rout_of (fst (steps C ms)) = fst (steps R (map ein ms))"
  unfolding csim_def by blast

lemma csimD_pure:
  "csim ein P n C R \<Longrightarrow> \<forall>m \<in> set ms. P m \<Longrightarrow> CoAdv c \<in> set (fst (steps C ms)) \<Longrightarrow> tpure n c"
  unfolding csim_def by blast

lemma steps_single: "steps q [m] = (fst (step q m), snd (step q m))"
  by (simp add: steps_Cons)

lemma csim_step_out:
  assumes "csim ein P n C R" and "P m"
  shows "map rout_of (fst (step C m)) = fst (step R (ein m))"
  using csimD_out[OF assms(1), of "[m]"] assms(2) by (simp add: steps_single)

lemma csim_step_pure:
  assumes "csim ein P n C R" and "P m" and "CoAdv c \<in> set (fst (step C m))"
  shows "tpure n c"
  using csimD_pure[OF assms(1), of "[m]"] assms(2,3) by (simp add: steps_single)

lemma csim_step:
  assumes sim: "csim ein P n C R" and pm: "P m"
  shows "csim ein P n (snd (step C m)) (snd (step R (ein m)))"
  unfolding csim_def
proof (intro allI impI conjI)
  fix ms assume pms: "\<forall>m' \<in> set ms. P m'"
  have pall: "\<forall>m' \<in> set (m # ms). P m'" using pm pms by simp
  have full: "map rout_of (fst (steps C (m # ms))) = fst (steps R (map ein (m # ms)))"
    by (rule csimD_out[OF sim pall])
  have hd: "map rout_of (fst (step C m)) = fst (step R (ein m))"
    by (rule csim_step_out[OF sim pm])
  show "map rout_of (fst (steps (snd (step C m)) ms))
          = fst (steps (snd (step R (ein m))) (map ein ms))"
    using full hd unfolding steps_Cons[of C m] list.map(2) steps_Cons[of R "ein m"]
    by (simp add: same_append_eq)
  fix c assume "CoAdv c \<in> set (fst (steps (snd (step C m)) ms))"
  hence "CoAdv c \<in> set (fst (steps C (m # ms)))"
    unfolding steps_Cons[of C m] by simp
  thus "tpure n c" by (rule csimD_pure[OF sim pall])
qed

lemma csim_steps:
  assumes "csim ein P n C R" and "\<forall>m \<in> set ms. P m"
  shows "csim ein P n (snd (steps C ms)) (snd (steps R (map ein ms)))"
  using assms
proof (induct ms arbitrary: C R)
  case Nil thus ?case by simp
next
  case (Cons m ms)
  have s: "csim ein P n (snd (step C m)) (snd (step R (ein m)))"
    using Cons.prems by (intro csim_step) auto
  show ?case
    unfolding steps_Cons[of C m] list.map(2) steps_Cons[of R "ein m"]
    using Cons.hyps[OF s] Cons.prems(2) by simp
qed

subsection \<open>The claim composition\<close>

fun coi :: "'k \<Rightarrow> croutput \<Rightarrow> 'k crinput" where
  "coi k (CoVal i v) = CrVal k i v"
| "coi k (CoAdv c) = CrAdv k c"

fun cii :: "cpin \<Rightarrow> 'k crinput list" where
  "cii (CTS i t) = [CrTS i t]"
| "cii _ = []"

lemma rin_of_coi: "rin_of (coi k y) = roi k (rout_of y)"
  by (cases y) auto

lemma cii_erase: "map rin_of (cii x) = rii (pin_of x)"
  by (cases x) auto

fun inP :: "('k \<Rightarrow> nat) \<Rightarrow> 'k crinput \<Rightarrow> bool" where
  "inP na (CrVal k i v) = True"
| "inP na (CrAdv k c) = tpure (na k) c"
| "inP na (CrTS i t) = True"

primcorec comp_op_c ::
  "('k :: enum \<Rightarrow> (cpin, croutput) op) \<Rightarrow> ('k crinput, croutput) op
     \<Rightarrow> (cpin, croutput) op" where
  "comp_op_c ops op = Op (\<lambda>x. let (vsi, opi) = steps op (cii x);
     (vs, ops', op') = fold (\<lambda>k (vs, ops, op).
     let (vsk, opk) = step (ops k) x;
         (vs', op') = steps op (map (coi k) vsk)
     in (vs @ vs', ops(k := opk), op')) Enum.enum (vsi, ops, opi)
     in (vs, comp_op_c ops' op'))"

text \<open>The composite step, computed concretely per child count exactly as on the reference
  side: with @{thm enum_2'} the fold visits channel \<open>2\<close> before \<open>1\<close>, and the unary child sits on
  channel \<open>0\<close>.\<close>

lemma comp_op_c_step_2:
  fixes ops :: "2 \<Rightarrow> (cpin, croutput) op"
  assumes a: "step (ops 1) x = (oa, Ma')"
  assumes b: "step (ops 2) x = (ob, Mb')"
  assumes inner: "steps op (cii x @ map (coi 2) ob @ map (coi 1) oa) = (out, op')"
  shows "step (comp_op_c ops op) x = (out, comp_op_c (ops(1 := Ma', 2 := Mb')) op')"
proof -
  obtain vsi opi where si: "steps op (cii x) = (vsi, opi)" by (metis surj_pair)
  obtain vs2 op2 where s2: "steps opi (map (coi 2) ob) = (vs2, op2)" by (metis surj_pair)
  obtain vs1 op1 where s1: "steps op2 (map (coi 1) oa) = (vs1, op1)" by (metis surj_pair)
  have io1: "out = vsi @ vs2 @ vs1" and io2: "op' = op1"
    using inner by (simp_all add: steps_append si s2 s1 Let_def split_beta)
  have fu: "ops(2 := Mb', 1 := Ma') = ops(1 := Ma', 2 := Mb')"
    by (rule ext) (auto simp: fun_upd_def)
  show ?thesis
    unfolding comp_op_c.sel
    by (simp add: si enum_2' a b s2 s1 fu io1 io2 Let_def split_beta)
qed

lemma comp_op_c_step_1:
  fixes ops :: "1 \<Rightarrow> (cpin, croutput) op"
  assumes a: "step (ops 0) x = (oa, Ma')"
  assumes inner: "steps op (cii x @ map (coi 0) oa) = (out, op')"
  shows "step (comp_op_c ops op) x = (out, comp_op_c (ops(0 := Ma')) op')"
proof -
  obtain vsi opi where si: "steps op (cii x) = (vsi, opi)" by (metis surj_pair)
  obtain vs1 op1 where s1: "steps opi (map (coi 0) oa) = (vs1, op1)" by (metis surj_pair)
  have io1: "out = vsi @ vs1" and io2: "op' = op1"
    using inner by (simp_all add: steps_append si s1 Let_def split_beta)
  show ?thesis
    unfolding comp_op_c.sel
    by (simp add: si enum_1 a s1 io1 io2 Let_def split_beta)
qed

lemma comp_op_c_sim_2_run:
  fixes cops :: "2 \<Rightarrow> (cpin, croutput) op"
  assumes ch: "\<And>k. csim pin_of PP (na k) (cops k) (rops k)"
      and nd: "csim rin_of (inP na) nn copN ropN"
      and pms: "\<forall>m \<in> set ms. PP m"
  shows "map rout_of (fst (steps (comp_op_c cops copN) ms))
           = fst (steps (comp_op_r rops ropN) (map pin_of ms))
       \<and> (\<forall>c. CoAdv c \<in> set (fst (steps (comp_op_c cops copN) ms)) \<longrightarrow> tpure nn c)"
  using ch nd pms
proof (induct ms arbitrary: cops rops copN ropN)
  case Nil thus ?case by simp
next
  case (Cons x ms)
  note ch1 = Cons.prems(1) and nd1 = Cons.prems(2)
  have px: "PP x" and pms': "\<forall>m \<in> set ms. PP m" using Cons.prems(3) by auto
  obtain oaC MaC where sa: "step (cops 1) x = (oaC, MaC)" by fastforce
  obtain obC MbC where sb: "step (cops 2) x = (obC, MbC)" by fastforce
  obtain oaR MaR where sar: "step (rops 1) (pin_of x) = (oaR, MaR)" by fastforce
  obtain obR MbR where sbr: "step (rops 2) (pin_of x) = (obR, MbR)" by fastforce
  have oaE: "map rout_of oaC = oaR"
    using csim_step_out[OF ch1[of 1] px, unfolded sa sar] by simp
  have obE: "map rout_of obC = obR"
    using csim_step_out[OF ch1[of 2] px, unfolded sb sbr] by simp
  have Ma: "csim pin_of PP (na 1) MaC MaR"
    using csim_step[OF ch1[of 1] px, unfolded sa sar] by simp
  have Mb: "csim pin_of PP (na 2) MbC MbR"
    using csim_step[OF ch1[of 2] px, unfolded sb sbr] by simp
  have oaP: "\<And>c. CoAdv c \<in> set oaC \<Longrightarrow> tpure (na 1) c"
    using csim_step_pure[OF ch1[of 1] px, unfolded sa] by simp
  have obP: "\<And>c. CoAdv c \<in> set obC \<Longrightarrow> tpure (na 2) c"
    using csim_step_pure[OF ch1[of 2] px, unfolded sb] by simp
  let ?msC = "cii x @ map (coi 2) obC @ map (coi 1) oaC :: 2 crinput list"
  let ?msR = "rii (pin_of x) @ map (roi 2) obR @ map (roi 1) oaR
                :: (2, event_data) rinput list"
  have ers: "map rin_of ?msC = ?msR"
    by (simp add: cii_erase rin_of_coi oaE[symmetric] obE[symmetric] comp_def)
  have prs: "\<forall>m \<in> set ?msC. inP na m"
  proof
    fix m :: "2 crinput" assume "m \<in> set ?msC"
    then consider (ts) "m \<in> set (cii x :: 2 crinput list)"
      | (bo) y where "y \<in> set obC" "m = coi 2 y"
      | (ao) y where "y \<in> set oaC" "m = coi 1 y" by auto
    then show "inP na m"
    proof cases
      case ts thus ?thesis by (cases x) auto
    next
      case bo
      show ?thesis
      proof (cases y)
        case (CoVal i v)
        show ?thesis unfolding bo(2) CoVal by simp
      next
        case (CoAdv c)
        show ?thesis unfolding bo(2) CoAdv using obP[OF bo(1)[unfolded CoAdv]] by simp
      qed
    next
      case ao
      show ?thesis
      proof (cases y)
        case (CoVal i v)
        show ?thesis unfolding ao(2) CoVal by simp
      next
        case (CoAdv c)
        show ?thesis unfolding ao(2) CoAdv using oaP[OF ao(1)[unfolded CoAdv]] by simp
      qed
    qed
  qed
  obtain outC opC' where nsc: "steps copN ?msC = (outC, opC')" by fastforce
  obtain outR opR' where nsr: "steps ropN ?msR = (outR, opR')" by fastforce
  have outE: "map rout_of outC = outR"
    using csimD_out[OF nd1 prs, unfolded ers nsc nsr] by simp
  have outP: "\<And>c. CoAdv c \<in> set outC \<Longrightarrow> tpure nn c"
    using csimD_pure[OF nd1 prs, unfolded nsc] by simp
  have opN': "csim rin_of (inP na) nn opC' opR'"
    using csim_steps[OF nd1 prs, unfolded ers nsc nsr] by simp
  have stC: "step (comp_op_c cops copN) x = (outC, comp_op_c (cops(1 := MaC, 2 := MbC)) opC')"
    by (rule comp_op_c_step_2[OF sa sb nsc])
  have stR: "step (comp_op_r rops ropN) (pin_of x)
               = (outR, comp_op_r (rops(1 := MaR, 2 := MbR)) opR')"
    by (rule comp_op_r_step_2[OF sar sbr nsr])
  have ch': "\<And>k. csim pin_of PP (na k)
               ((cops(1 := MaC, 2 := MbC)) k) ((rops(1 := MaR, 2 := MbR)) k)"
    using ch1 Ma Mb by (auto simp: fun_upd_def)
  have IH: "map rout_of (fst (steps (comp_op_c (cops(1 := MaC, 2 := MbC)) opC') ms))
              = fst (steps (comp_op_r (rops(1 := MaR, 2 := MbR)) opR') (map pin_of ms))
          \<and> (\<forall>c. CoAdv c \<in> set (fst (steps (comp_op_c (cops(1 := MaC, 2 := MbC)) opC') ms))
               \<longrightarrow> tpure nn c)"
    by (rule Cons.hyps[OF ch' opN' pms'])
  show ?case
    unfolding steps_Cons[of "comp_op_c cops copN" x] list.map(2)
              steps_Cons[of "comp_op_r rops ropN" "pin_of x"]
    using stC stR outE outP IH by auto
qed

lemma comp_op_c_sim_1_run:
  fixes cops :: "1 \<Rightarrow> (cpin, croutput) op"
  assumes ch: "\<And>k. csim pin_of PP (na k) (cops k) (rops k)"
      and nd: "csim rin_of (inP na) nn copN ropN"
      and pms: "\<forall>m \<in> set ms. PP m"
  shows "map rout_of (fst (steps (comp_op_c cops copN) ms))
           = fst (steps (comp_op_r rops ropN) (map pin_of ms))
       \<and> (\<forall>c. CoAdv c \<in> set (fst (steps (comp_op_c cops copN) ms)) \<longrightarrow> tpure nn c)"
  using ch nd pms
proof (induct ms arbitrary: cops rops copN ropN)
  case Nil thus ?case by simp
next
  case (Cons x ms)
  note ch1 = Cons.prems(1) and nd1 = Cons.prems(2)
  have px: "PP x" and pms': "\<forall>m \<in> set ms. PP m" using Cons.prems(3) by auto
  obtain oaC MaC where sa: "step (cops 0) x = (oaC, MaC)" by fastforce
  obtain oaR MaR where sar: "step (rops 0) (pin_of x) = (oaR, MaR)" by fastforce
  have oaE: "map rout_of oaC = oaR"
    using csim_step_out[OF ch1[of 0] px, unfolded sa sar] by simp
  have Ma: "csim pin_of PP (na 0) MaC MaR"
    using csim_step[OF ch1[of 0] px, unfolded sa sar] by simp
  have oaP: "\<And>c. CoAdv c \<in> set oaC \<Longrightarrow> tpure (na 0) c"
    using csim_step_pure[OF ch1[of 0] px, unfolded sa] by simp
  let ?msC = "cii x @ map (coi 0) oaC :: 1 crinput list"
  let ?msR = "rii (pin_of x) @ map (roi 0) oaR :: (1, event_data) rinput list"
  have ers: "map rin_of ?msC = ?msR"
    by (simp add: cii_erase rin_of_coi oaE[symmetric] comp_def)
  have prs: "\<forall>m \<in> set ?msC. inP na m"
  proof
    fix m :: "1 crinput" assume "m \<in> set ?msC"
    then consider (ts) "m \<in> set (cii x :: 1 crinput list)"
      | (ao) y where "y \<in> set oaC" "m = coi 0 y" by auto
    then show "inP na m"
    proof cases
      case ts thus ?thesis by (cases x) auto
    next
      case ao
      show ?thesis
      proof (cases y)
        case (CoVal i v)
        show ?thesis unfolding ao(2) CoVal by simp
      next
        case (CoAdv c)
        show ?thesis unfolding ao(2) CoAdv using oaP[OF ao(1)[unfolded CoAdv]] by simp
      qed
    qed
  qed
  obtain outC opC' where nsc: "steps copN ?msC = (outC, opC')" by fastforce
  obtain outR opR' where nsr: "steps ropN ?msR = (outR, opR')" by fastforce
  have outE: "map rout_of outC = outR"
    using csimD_out[OF nd1 prs, unfolded ers nsc nsr] by simp
  have outP: "\<And>c. CoAdv c \<in> set outC \<Longrightarrow> tpure nn c"
    using csimD_pure[OF nd1 prs, unfolded nsc] by simp
  have opN': "csim rin_of (inP na) nn opC' opR'"
    using csim_steps[OF nd1 prs, unfolded ers nsc nsr] by simp
  have stC: "step (comp_op_c cops copN) x = (outC, comp_op_c (cops(0 := MaC)) opC')"
    by (rule comp_op_c_step_1[where ops = cops, OF sa nsc])
  have stR: "step (comp_op_r rops ropN) (pin_of x) = (outR, comp_op_r (rops(0 := MaR)) opR')"
    by (rule comp_op_r_step_1[where ops = rops, OF sar nsr])
  have ch': "\<And>k. csim pin_of PP (na k) ((cops(0 := MaC)) k) ((rops(0 := MaR)) k)"
    using ch1 Ma by (auto simp: fun_upd_def)
  have IH: "map rout_of (fst (steps (comp_op_c (cops(0 := MaC)) opC') ms))
              = fst (steps (comp_op_r (rops(0 := MaR)) opR') (map pin_of ms))
          \<and> (\<forall>c. CoAdv c \<in> set (fst (steps (comp_op_c (cops(0 := MaC)) opC') ms))
               \<longrightarrow> tpure nn c)"
    by (rule Cons.hyps[OF ch' opN' pms'])
  show ?case
    unfolding steps_Cons[of "comp_op_c cops copN" x] list.map(2)
              steps_Cons[of "comp_op_r rops ropN" "pin_of x"]
    using stC stR outE outP IH by auto
qed

theorem comp_op_c_sim_2:
  fixes cops :: "2 \<Rightarrow> (cpin, croutput) op"
  assumes "\<And>k. csim pin_of PP (na k) (cops k) (rops k)"
      and "csim rin_of (inP na) nn copN ropN"
  shows "csim pin_of PP nn (comp_op_c cops copN) (comp_op_r rops ropN)"
  unfolding csim_def using comp_op_c_sim_2_run[OF assms] by blast

theorem comp_op_c_sim_1:
  fixes cops :: "1 \<Rightarrow> (cpin, croutput) op"
  assumes "\<And>k. csim pin_of PP (na k) (cops k) (rops k)"
      and "csim rin_of (inP na) nn copN ropN"
  shows "csim pin_of PP nn (comp_op_c cops copN) (comp_op_r rops ropN)"
  unfolding csim_def using comp_op_c_sim_1_run[OF assms] by blast

subsection \<open>The relayout twin\<close>

text \<open>@{const relayout_op} pushes a column permutation over every output; on the claim side the
  permutation of an advance is @{const claim_relo}, exact on arity-pure claims, and the wrapped
  station's own purity IS that hypothesis, so the simulation composes without a side condition.\<close>

fun co_relo :: "nat list \<Rightarrow> nat list \<Rightarrow> croutput \<Rightarrow> croutput" where
  "co_relo src dst (CoVal i v) = CoVal i (perm_tuple src dst v)"
| "co_relo src dst (CoAdv c) = CoAdv (claim_relo src dst c)"

lemma claim_relo_image:
  assumes seq: "set src = set dst" and ds: "distinct src" and dd: "distinct dst"
      and pc: "tpure (length src) c"
  shows "A.claimd (claim_relo src dst c) = apfst (perm_tuple src dst) ` A.claimd c"
proof -
  have sub: "set src \<subseteq> set dst" and bus: "set dst \<subseteq> set src" using seq by auto
  show ?thesis
  proof (intro set_eqI)
    fix q :: "event_data list \<times> nat"
    obtain u i where qe: "q = (u, i)" by (cases q) auto
    show "q \<in> A.claimd (claim_relo src dst c)
            \<longleftrightarrow> q \<in> apfst (perm_tuple src dst) ` A.claimd c"
    proof
      assume "q \<in> A.claimd (claim_relo src dst c)"
      hence lu: "length u = length dst"
        and mem: "(perm_tuple dst src u, i) \<in> A.claimd c"
        unfolding qe claim_relo_claimd[OF sub ds dd] by auto
      have "u = perm_tuple src dst (perm_tuple dst src u)"
        using perm_tuple_cancel[OF dd bus lu] by simp
      thus "q \<in> apfst (perm_tuple src dst) ` A.claimd c"
        unfolding qe using mem by (metis apfst_conv imageI)
    next
      assume "q \<in> apfst (perm_tuple src dst) ` A.claimd c"
      then obtain t j where tj: "(t, j) \<in> A.claimd c"
        and qi: "q = (perm_tuple src dst t, j)" by auto
      have lt: "length t = length src" using pc tj by (auto simp: tpure_def)
      have bk: "perm_tuple dst src (perm_tuple src dst t) = t"
        by (rule perm_tuple_cancel[OF ds sub lt])
      show "q \<in> A.claimd (claim_relo src dst c)"
        unfolding qi claim_relo_claimd[OF sub ds dd] by (simp add: bk tj)
    qed
  qed
qed

lemma tpure_claim_relo:
  assumes sub: "set src \<subseteq> set dst" and ds: "distinct src" and dd: "distinct dst"
  shows "tpure (length dst) (claim_relo src dst c)"
  unfolding tpure_def claim_relo_claimd[OF sub ds dd] by auto

primcorec relayout_op_c :: "nat list \<Rightarrow> nat list \<Rightarrow> ('i, croutput) op \<Rightarrow> ('i, croutput) op" where
  "relayout_op_c src dst M = Op (\<lambda>x.
     (map (co_relo src dst) (fst (step M x)), relayout_op_c src dst (snd (step M x))))"

lemma relayout_op_c_step:
  assumes "step M x = (out, M')"
  shows "step (relayout_op_c src dst M) x = (map (co_relo src dst) out, relayout_op_c src dst M')"
  using assms unfolding relayout_op_c.simps by simp

lemma relayout_op_c_steps:
  "steps M xs = (out, M') \<Longrightarrow>
   steps (relayout_op_c src dst M) xs
     = (map (co_relo src dst) out, relayout_op_c src dst M')"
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
  have rs1: "step (relayout_op_c src dst M) x = (map (co_relo src dst) o1, relayout_op_c src dst M1)"
    by (rule relayout_op_c_step[OF s1])
  have rs2: "steps (relayout_op_c src dst M1) xs = (map (co_relo src dst) o2, relayout_op_c src dst M2)"
    by (rule Cons.hyps[OF s2])
  show ?case
    unfolding OUT MM by (simp only: steps_Cons prod.sel rs1 rs2 map_append)
qed

theorem relayout_op_c_sim:
  assumes seq: "set src = set dst" and ds: "distinct src" and dd: "distinct dst"
      and sim: "csim ein P (length src) C R"
  shows "csim ein P (length dst) (relayout_op_c src dst C)
           (relayout_op (perm_tuple src dst) R)"
  unfolding csim_def
proof (intro allI impI conjI)
  fix ms assume pms: "\<forall>m \<in> set ms. P m"
  have sub: "set src \<subseteq> set dst" using seq by auto
  obtain outC C' where sc: "steps C ms = (outC, C')" by fastforce
  obtain outR R' where sr: "steps R (map ein ms) = (outR, R')" by fastforce
  have outE: "map rout_of outC = outR"
    using csimD_out[OF sim pms, unfolded sc sr] by simp
  have outP: "\<And>c. CoAdv c \<in> set outC \<Longrightarrow> tpure (length src) c"
    using csimD_pure[OF sim pms, unfolded sc] by simp
  have pw: "rout_of (co_relo src dst y) = rout_map (perm_tuple src dst) (rout_of y)"
    if y: "y \<in> set outC" for y
  proof (cases y)
    case (CoVal i v) thus ?thesis by simp
  next
    case (CoAdv c)
    have "A.claimd (claim_relo src dst c) = apfst (perm_tuple src dst) ` A.claimd c"
      by (rule claim_relo_image[OF seq ds dd outP[OF y[unfolded CoAdv]]])
    thus ?thesis unfolding CoAdv by simp
  qed
  show "map rout_of (fst (steps (relayout_op_c src dst C) ms))
          = fst (steps (relayout_op (perm_tuple src dst) R) (map ein ms))"
    unfolding relayout_op_c_steps[OF sc] relayout_op_steps[OF sr] fst_conv
    unfolding outE[symmetric] map_map
    by (rule map_cong[OF refl]) (simp add: pw)
  fix c assume "CoAdv c \<in> set (fst (steps (relayout_op_c src dst C) ms))"
  hence "CoAdv c \<in> set (map (co_relo src dst) outC)"
    unfolding relayout_op_c_steps[OF sc] by simp
  then obtain y where y: "y \<in> set outC" and ye: "CoAdv c = co_relo src dst y" by auto
  show "tpure (length dst) c"
  proof (cases y)
    case (CoVal i v) thus ?thesis using ye unfolding CoVal by simp
  next
    case (CoAdv c0)
    have "c = claim_relo src dst c0" using ye unfolding CoAdv by simp
    thus ?thesis using tpure_claim_relo[OF sub ds dd] by simp
  qed
qed

subsection \<open>Station purity and the temporal csim corollaries\<close>

text \<open>Each station's advance emissions are bounded claim differences whose minuend carries an
  arity slab or a relocation, so purity is one lemma per sweep plus a run induction that only
  tracks the station's own state shape.  Together with the existing run theorems this packages
  every temporal station as a @{const csim} instance, ready for the composition theorems.\<close>

lemma tpure_empty: "tpure n []"
  unfolding tpure_def A.claimd_def by auto

lemma co_val_CoAdvD1: "CoAdv c = co_val x \<Longrightarrow> c = []"
  by (cases x) auto

lemma co_val_CoAdvD2: "co_val x = CoAdv c \<Longrightarrow> c = []"
  by (cases x) auto

lemma tpure_minus_bounded:
  assumes b: "bclaim N a" and p: "tpure n a"
  shows "tpure n (A.claim_minus N a b')"
proof -
  have "A.claimd (A.claim_minus N a b') = A.claimd a - A.claimd b'"
    by (rule A.claim_minus_correct[OF b])
  thus ?thesis using p unfolding tpure_def by auto
qed

lemma tpure_claim_since_o: "tpure (length a\<beta>) (claim_since_o a\<alpha> a\<beta> I obs CA CB)"
  unfolding tpure_def claim_since_o_def A.claim_inter_correct claimd_arity_slab by auto

lemma tpure_claim_until_o: "tpure (length a\<beta>) (claim_until_o a\<alpha> a\<beta> I obs CA CB)"
  unfolding tpure_def claim_until_o_def A.claim_inter_correct claimd_arity_slab by auto

lemma tpure_claim_neg_o: "tpure (length a\<beta>) (claim_neg_o mode a\<alpha> a\<beta> I obs CA CB)"
  by (cases mode) (simp_all add: tpure_claim_since_o tpure_claim_until_o)

lemma tpure_nkill_claim:
  assumes sub: "set a\<alpha> \<subseteq> set a\<beta>" and da: "distinct a\<alpha>" and db: "distinct a\<beta>"
  shows "tpure (length a\<beta>) (nkill_claim mode a\<alpha> a\<beta> I obs val)"
  unfolding nkill_claim_def by (rule tpure_claim_relo[OF sub da db])

lemma tpure_nsn_claim:
  assumes sub: "set a\<alpha> \<subseteq> set a\<beta>" and da: "distinct a\<alpha>" and db: "distinct a\<beta>"
  shows "tpure (length a\<beta>) (nsn_claim mode a\<alpha> a\<beta> I obs CA CB val)"
  unfolding nsn_claim_def
  by (rule tpure_union[OF tpure_claim_neg_o tpure_nkill_claim[OF sub da db]])

lemma tpure_since_minus:
  "tpure (length a\<beta>) (A.claim_minus (obs_lit_bound obs) (claim_since_o a\<alpha> a\<beta> I obs CA CB) X)"
  by (rule tpure_minus_bounded[OF bclaim_claim_since_o tpure_claim_since_o])

lemma tpure_until_minus:
  "tpure (length a\<beta>) (A.claim_minus (obs_lit_bound obs) (claim_until_o a\<alpha> a\<beta> I obs CA CB) X)"
  by (rule tpure_minus_bounded[OF bclaim_claim_until_o tpure_claim_until_o])

lemma tpure_neg_minus:
  "tpure (length a\<beta>) (A.claim_minus (obs_lit_bound obs) (claim_neg_o mode a\<alpha> a\<beta> I obs CA CB) X)"
  by (rule tpure_minus_bounded[OF bclaim_claim_neg_o tpure_claim_neg_o])

lemma tpure_nsn_minus:
  assumes sub: "set a\<alpha> \<subseteq> set a\<beta>" and da: "distinct a\<alpha>" and db: "distinct a\<beta>"
  shows "tpure (length a\<beta>)
           (A.claim_minus (obs_lit_bound obs) (nsn_claim mode a\<alpha> a\<beta> I obs CA CB val) X)"
  by (rule tpure_minus_bounded[OF bclaim_nsn_claim tpure_nsn_claim[OF sub da db]])

lemma since_step_c_pure:
  "CoAdv c \<in> set (fst (since_step_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> m)) \<Longrightarrow> tpure (length a\<beta>) c"
  by (cases m)
     (auto simp: Let_def tpure_empty tpure_since_minus
           dest!: co_val_CoAdvD1 co_val_CoAdvD2 split: if_splits)

lemma since_op_c_next:
  obtains obs' CA' CB' v\<alpha>' v\<beta>' where
    "snd (step (since_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
       = since_op_c a\<alpha> a\<beta> I obs' CA' CB' v\<alpha>' v\<beta>'"
proof -
  obtain obs' r2 va' vb' where e:
    "snd (since_step_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> m) = (obs', r2, va', vb')"
    using prod_cases4 by blast
  obtain CA' CB' where r2: "r2 = (CA', CB')" by (cases r2) auto
  show thesis by (rule that[of obs' CA' CB' va' vb']) (simp add: e r2)
qed

lemma since_op_c_pure_run:
  "CoAdv c \<in> set (fst (steps (since_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) ms))
     \<Longrightarrow> tpure (length a\<beta>) c"
proof (induct ms arbitrary: obs CA CB v\<alpha> v\<beta>)
  case Nil thus ?case by simp
next
  case (Cons m ms)
  obtain obs' CA' CB' va' vb' where nx:
    "snd (step (since_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
       = since_op_c a\<alpha> a\<beta> I obs' CA' CB' va' vb'"
    by (rule since_op_c_next)
  from Cons.prems consider
      (hd) "CoAdv c \<in> set (fst (step (since_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m))"
    | (tl) "CoAdv c \<in> set (fst (steps (snd (step (since_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)) ms))"
    unfolding steps_Cons by auto
  then show ?case
  proof cases
    case hd
    hence "CoAdv c \<in> set (fst (since_step_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> m))" by simp
    thus ?thesis by (rule since_step_c_pure)
  next
    case tl
    thus ?thesis unfolding nx by (rule Cons.hyps)
  qed
qed

theorem since_op_c_csim:
  assumes CAd: "A.claimd CA = dn\<alpha>" and CBd: "A.claimd CB = dn\<beta>"
      and sub: "set a\<alpha> \<subseteq> set a\<beta>" and da: "distinct a\<alpha>" and db: "distinct a\<beta>"
  shows "csim rin_of P (length a\<beta>)
           (since_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>)
           (since_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)"
  unfolding csim_def
  using since_op_c_steps[OF assms] since_op_c_pure_run by blast

lemma until_step_c_pure:
  "CoAdv c \<in> set (fst (until_step_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> m)) \<Longrightarrow> tpure (length a\<beta>) c"
  by (cases m)
     (auto simp: Let_def tpure_empty tpure_until_minus
           dest!: co_val_CoAdvD1 co_val_CoAdvD2 split: if_splits)

lemma until_op_c_next:
  obtains obs' CA' CB' v\<alpha>' v\<beta>' where
    "snd (step (until_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
       = until_op_c a\<alpha> a\<beta> I obs' CA' CB' v\<alpha>' v\<beta>'"
proof -
  obtain obs' r2 va' vb' where e:
    "snd (until_step_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> m) = (obs', r2, va', vb')"
    using prod_cases4 by blast
  obtain CA' CB' where r2: "r2 = (CA', CB')" by (cases r2) auto
  show thesis by (rule that[of obs' CA' CB' va' vb']) (simp add: e r2)
qed

lemma until_op_c_pure_run:
  "CoAdv c \<in> set (fst (steps (until_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) ms))
     \<Longrightarrow> tpure (length a\<beta>) c"
proof (induct ms arbitrary: obs CA CB v\<alpha> v\<beta>)
  case Nil thus ?case by simp
next
  case (Cons m ms)
  obtain obs' CA' CB' va' vb' where nx:
    "snd (step (until_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
       = until_op_c a\<alpha> a\<beta> I obs' CA' CB' va' vb'"
    by (rule until_op_c_next)
  from Cons.prems consider
      (hd) "CoAdv c \<in> set (fst (step (until_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m))"
    | (tl) "CoAdv c \<in> set (fst (steps (snd (step (until_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)) ms))"
    unfolding steps_Cons by auto
  then show ?case
  proof cases
    case hd
    hence "CoAdv c \<in> set (fst (until_step_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> m))" by simp
    thus ?thesis by (rule until_step_c_pure)
  next
    case tl
    thus ?thesis unfolding nx by (rule Cons.hyps)
  qed
qed

theorem until_op_c_csim:
  assumes CAd: "A.claimd CA = dn\<alpha>" and CBd: "A.claimd CB = dn\<beta>"
      and sub: "set a\<alpha> \<subseteq> set a\<beta>" and da: "distinct a\<alpha>" and db: "distinct a\<beta>"
  shows "csim rin_of P (length a\<beta>)
           (until_op_c a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>)
           (until_op_r (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)"
  unfolding csim_def
  using until_op_c_steps[OF assms] until_op_c_pure_run by blast

lemma neg_step_c_pure:
  "CoAdv c \<in> set (fst (neg_step_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> m)) \<Longrightarrow> tpure (length a\<beta>) c"
  by (cases m)
     (auto simp: Let_def tpure_empty tpure_neg_minus
           dest!: co_val_CoAdvD1 co_val_CoAdvD2 split: if_splits)

lemma neg_op_c_next:
  obtains obs' CA' CB' v\<alpha>' v\<beta>' where
    "snd (step (neg_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
       = neg_op_c mode a\<alpha> a\<beta> I obs' CA' CB' v\<alpha>' v\<beta>'"
proof -
  obtain obs' r2 va' vb' where e:
    "snd (neg_step_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> m) = (obs', r2, va', vb')"
    using prod_cases4 by blast
  obtain CA' CB' where r2: "r2 = (CA', CB')" by (cases r2) auto
  show thesis by (rule that[of obs' CA' CB' va' vb']) (simp add: e r2)
qed

lemma neg_op_c_pure_run:
  "CoAdv c \<in> set (fst (steps (neg_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) ms))
     \<Longrightarrow> tpure (length a\<beta>) c"
proof (induct ms arbitrary: obs CA CB v\<alpha> v\<beta>)
  case Nil thus ?case by simp
next
  case (Cons m ms)
  obtain obs' CA' CB' va' vb' where nx:
    "snd (step (neg_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
       = neg_op_c mode a\<alpha> a\<beta> I obs' CA' CB' va' vb'"
    by (rule neg_op_c_next)
  from Cons.prems consider
      (hd) "CoAdv c \<in> set (fst (step (neg_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m))"
    | (tl) "CoAdv c \<in> set (fst (steps (snd (step (neg_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)) ms))"
    unfolding steps_Cons by auto
  then show ?case
  proof cases
    case hd
    hence "CoAdv c \<in> set (fst (neg_step_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> m))" by simp
    thus ?thesis by (rule neg_step_c_pure)
  next
    case tl
    thus ?thesis unfolding nx by (rule Cons.hyps)
  qed
qed

theorem neg_op_c_csim:
  assumes CAd: "A.claimd CA = dn\<alpha>" and CBd: "A.claimd CB = dn\<beta>"
      and sub: "set a\<alpha> \<subseteq> set a\<beta>" and da: "distinct a\<alpha>" and db: "distinct a\<beta>"
  shows "csim rin_of P (length a\<beta>)
           (neg_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>)
           (neg_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)"
  unfolding csim_def
  using neg_op_c_steps[OF assms] neg_op_c_pure_run by blast

lemma neg_atom_step_c_pure:
  assumes sub: "set a\<alpha> \<subseteq> set a\<beta>" and da: "distinct a\<alpha>" and db: "distinct a\<beta>"
  shows "CoAdv c \<in> set (fst (neg_atom_step_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> m))
     \<Longrightarrow> tpure (length a\<beta>) c"
  by (cases m)
     (auto simp: Let_def tpure_empty tpure_nsn_minus[OF sub da db]
           dest!: co_val_CoAdvD1 co_val_CoAdvD2 split: if_splits)

lemma neg_atom_op_c_next:
  obtains obs' CA' CB' v\<alpha>' v\<beta>' where
    "snd (step (neg_atom_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
       = neg_atom_op_c mode a\<alpha> a\<beta> I obs' CA' CB' v\<alpha>' v\<beta>'"
proof -
  obtain obs' r2 va' vb' where e:
    "snd (neg_atom_step_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> m) = (obs', r2, va', vb')"
    using prod_cases4 by blast
  obtain CA' CB' where r2: "r2 = (CA', CB')" by (cases r2) auto
  show thesis by (rule that[of obs' CA' CB' va' vb']) (simp add: e r2)
qed

lemma neg_atom_op_c_pure_run:
  assumes sub: "set a\<alpha> \<subseteq> set a\<beta>" and da: "distinct a\<alpha>" and db: "distinct a\<beta>"
  shows "CoAdv c \<in> set (fst (steps (neg_atom_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) ms))
     \<Longrightarrow> tpure (length a\<beta>) c"
proof (induct ms arbitrary: obs CA CB v\<alpha> v\<beta>)
  case Nil thus ?case by simp
next
  case (Cons m ms)
  obtain obs' CA' CB' va' vb' where nx:
    "snd (step (neg_atom_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)
       = neg_atom_op_c mode a\<alpha> a\<beta> I obs' CA' CB' va' vb'"
    by (rule neg_atom_op_c_next)
  from Cons.prems consider
      (hd) "CoAdv c \<in> set (fst (step (neg_atom_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m))"
    | (tl) "CoAdv c \<in> set (fst (steps (snd (step (neg_atom_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>) m)) ms))"
    unfolding steps_Cons by auto
  then show ?case
  proof cases
    case hd
    hence "CoAdv c \<in> set (fst (neg_atom_step_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta> m))" by simp
    thus ?thesis by (rule neg_atom_step_c_pure[OF sub da db])
  next
    case tl
    thus ?thesis unfolding nx by (rule Cons.hyps)
  qed
qed

theorem neg_atom_op_c_csim:
  assumes CAd: "A.claimd CA = dn\<alpha>" and CBd: "A.claimd CB = dn\<beta>"
      and sub: "set a\<alpha> \<subseteq> set a\<beta>" and da: "distinct a\<alpha>" and db: "distinct a\<beta>"
  shows "csim rin_of P (length a\<beta>)
           (neg_atom_op_c mode a\<alpha> a\<beta> I obs CA CB v\<alpha> v\<beta>)
           (neg_atom_op_r mode (perm_tuple a\<beta> a\<alpha>) I (length a\<beta>) obs dn\<alpha> dn\<beta> v\<alpha> v\<beta>)"
  unfolding csim_def
  using neg_atom_op_c_steps[OF assms] neg_atom_op_c_pure_run[OF sub da db] by blast

subsection \<open>The light stations as csim instances\<close>

lemma tpure_claim_prev_o: "tpure n (claim_prev_o obs n CB)"
  unfolding tpure_def claim_prev_o_def A.claim_inter_correct claimd_arity_slab by auto

lemma tpure_claim_next_o: "tpure n (claim_next_o obs n CB)"
  unfolding tpure_def claim_next_o_def A.claim_inter_correct claimd_arity_slab by auto

lemma tpure_prev_minus:
  "tpure n (A.claim_minus (obs_lit_bound obs) (claim_prev_o obs n CB) X)"
  by (rule tpure_minus_bounded[OF bclaim_claim_prev_o tpure_claim_prev_o])

lemma tpure_next_minus:
  "tpure n (A.claim_minus (obs_lit_bound obs) (claim_next_o obs n CB) X)"
  by (rule tpure_minus_bounded[OF bclaim_claim_next_o tpure_claim_next_o])

lemma tpure_acyl_exact:
  assumes d: "distinct xs"
  shows "tpure (length (nz_cols xs)) (acyl_exact N xs c)"
  unfolding tpure_def claimd_acyl_exact[OF d] by auto

lemma tpure_exists_minus:
  assumes d: "distinct attrs"
  shows "tpure (length (nz_cols attrs))
           (A.claim_minus N (acyl_exact N attrs U) (acyl_exact N' attrs C))"
  by (rule tpure_minus_bounded[OF bclaim_acyl_exact tpure_acyl_exact[OF d]])

lemma extendeq_step_c_pure:
  assumes sub: "set attrs \<subseteq> set out_attrs"
      and da: "distinct attrs" and do_: "distinct out_attrs"
  shows "CoAdv c \<in> set (exeq_step_c attrs out_attrs x t m) \<Longrightarrow> tpure (length out_attrs) c"
  by (cases m) (auto simp: tpure_claim_relo[OF sub da do_] split: if_splits)

lemma extendeq_op_c_pure_run:
  assumes sub: "set attrs \<subseteq> set out_attrs"
      and da: "distinct attrs" and do_: "distinct out_attrs"
  shows "CoAdv c \<in> set (fst (steps (extendeq_op_c attrs out_attrs x t) ms))
           \<Longrightarrow> tpure (length out_attrs) c"
proof (induct ms)
  case Nil thus ?case by simp
next
  case (Cons m ms)
  have nx: "snd (step (extendeq_op_c attrs out_attrs x t) m) = extendeq_op_c attrs out_attrs x t"
    by simp
  from Cons.prems consider
      (hd) "CoAdv c \<in> set (fst (step (extendeq_op_c attrs out_attrs x t) m))"
    | (tl) "CoAdv c \<in> set (fst (steps (snd (step (extendeq_op_c attrs out_attrs x t) m)) ms))"
    unfolding steps_Cons by auto
  then show ?case
  proof cases
    case hd
    hence "CoAdv c \<in> set (exeq_step_c attrs out_attrs x t m)" by simp
    thus ?thesis by (rule extendeq_step_c_pure[OF sub da do_])
  next
    case tl
    thus ?thesis unfolding nx by (rule Cons.hyps)
  qed
qed

theorem extendeq_op_c_csim:
  assumes sub: "set attrs \<subseteq> set out_attrs"
      and da: "distinct attrs" and do_: "distinct out_attrs"
  shows "csim rin_of P (length out_attrs)
           (extendeq_op_c attrs out_attrs x t) (extendeq_op_r attrs out_attrs x t)"
  unfolding csim_def
  using extendeq_op_c_steps[OF assms] extendeq_op_c_pure_run[OF assms] by blast

lemma filtereq_op_c_pure_run:
  assumes pms: "\<forall>m \<in> set ms. (case m of CrAdv k c \<Rightarrow> tpure n c | _ \<Rightarrow> True)"
  shows "CoAdv c \<in> set (fst (steps (filtereq_op_c attrs neg t1 t2) ms)) \<Longrightarrow> tpure n c"
  using pms
proof (induct ms)
  case Nil thus ?case by simp
next
  case (Cons m ms)
  have nx: "snd (step (filtereq_op_c attrs neg t1 t2) m) = filtereq_op_c attrs neg t1 t2"
    by simp
  from Cons.prems(1) consider
      (hd) "CoAdv c \<in> set (fst (step (filtereq_op_c attrs neg t1 t2) m))"
    | (tl) "CoAdv c \<in> set (fst (steps (snd (step (filtereq_op_c attrs neg t1 t2) m)) ms))"
    unfolding steps_Cons by auto
  then show ?case
  proof cases
    case hd
    hence mem: "CoAdv c \<in> set (feq_step_c attrs neg t1 t2 m)" by simp
    show ?thesis
    proof (cases m)
      case (CrVal k i v) thus ?thesis using mem by (simp split: if_splits)
    next
      case (CrAdv k c')
      have "c' = c" using mem unfolding CrAdv by simp
      thus ?thesis using Cons.prems(2) unfolding CrAdv by auto
    next
      case (CrTS i t) thus ?thesis using mem by simp
    qed
  next
    case tl
    thus ?thesis unfolding nx using Cons.prems(2) by (auto intro: Cons.hyps)
  qed
qed

theorem filtereq_op_c_csim:
  assumes Pex: "\<And>k c. P (CrAdv k c) \<Longrightarrow> tpure n c"
  shows "csim rin_of P n (filtereq_op_c attrs neg t1 t2) (filtereq_op_r attrs neg t1 t2)"
  unfolding csim_def
proof (intro allI impI)
  fix ms :: "1 crinput list" assume pms: "\<forall>m \<in> set ms. P m"
  have pms': "\<forall>m \<in> set ms. (case m of CrAdv k c \<Rightarrow> tpure n c | _ \<Rightarrow> True)"
  proof
    fix m assume "m \<in> set ms"
    hence Pm: "P m" using pms by blast
    show "case m of CrAdv k c \<Rightarrow> tpure n c | _ \<Rightarrow> True"
    proof (cases m)
      case (CrVal k i v) thus ?thesis by simp
    next
      case (CrAdv k c) thus ?thesis using Pex[OF Pm[unfolded CrAdv]] by simp
    next
      case (CrTS i t) thus ?thesis by simp
    qed
  qed
  show "map rout_of (fst (steps (filtereq_op_c attrs neg t1 t2) ms))
          = fst (steps (filtereq_op_r attrs neg t1 t2) (map rin_of ms))
      \<and> (\<forall>c. CoAdv c \<in> set (fst (steps (filtereq_op_c attrs neg t1 t2) ms))
           \<longrightarrow> tpure n c)"
  proof (intro conjI allI impI)
    show "map rout_of (fst (steps (filtereq_op_c attrs neg t1 t2) ms))
            = fst (steps (filtereq_op_r attrs neg t1 t2) (map rin_of ms))"
      by (rule filtereq_op_c_steps)
  next
    fix c assume "CoAdv c \<in> set (fst (steps (filtereq_op_c attrs neg t1 t2) ms))"
    thus "tpure n c" by (rule filtereq_op_c_pure_run[OF pms'])
  qed
qed

lemma prev_step_c_pure:
  "CoAdv c \<in> set (fst (prev_step_c I n obs CB pend m)) \<Longrightarrow> tpure n c"
  by (cases m)
     (auto simp: Let_def tpure_empty tpure_prev_minus
           dest!: co_val_CoAdvD1 co_val_CoAdvD2 split: if_splits)

lemma prev_op_c_next:
  obtains obs' CB' pend' where
    "snd (step (prev_op_c I n obs CB pend) m) = prev_op_c I n obs' CB' pend'"
proof -
  obtain obs' CB' pend' where e: "snd (prev_step_c I n obs CB pend m) = (obs', CB', pend')"
    using prod_cases3 by blast
  show thesis by (rule that[of obs' CB' pend']) (simp add: e)
qed

lemma prev_op_c_pure_run:
  "CoAdv c \<in> set (fst (steps (prev_op_c I n obs CB pend) ms)) \<Longrightarrow> tpure n c"
proof (induct ms arbitrary: obs CB pend)
  case Nil thus ?case by simp
next
  case (Cons m ms)
  obtain obs' CB' pend' where nx:
    "snd (step (prev_op_c I n obs CB pend) m) = prev_op_c I n obs' CB' pend'"
    by (rule prev_op_c_next)
  from Cons.prems consider
      (hd) "CoAdv c \<in> set (fst (step (prev_op_c I n obs CB pend) m))"
    | (tl) "CoAdv c \<in> set (fst (steps (snd (step (prev_op_c I n obs CB pend) m)) ms))"
    unfolding steps_Cons by auto
  then show ?case
  proof cases
    case hd
    hence "CoAdv c \<in> set (fst (prev_step_c I n obs CB pend m))" by simp
    thus ?thesis by (rule prev_step_c_pure)
  next
    case tl
    thus ?thesis unfolding nx by (rule Cons.hyps)
  qed
qed

theorem prev_op_c_csim:
  assumes CBd: "A.claimd CB = dn\<beta>"
  shows "csim rin_of P n (prev_op_c I n obs CB pend) (prev_op_r I n obs dn\<beta> pend)"
  unfolding csim_def
  using prev_op_c_steps[OF CBd] prev_op_c_pure_run by blast

lemma next_step_c_pure:
  "CoAdv c \<in> set (fst (next_step_c I n obs CB pend m)) \<Longrightarrow> tpure n c"
  by (cases m)
     (auto simp: Let_def tpure_empty tpure_next_minus
           dest!: co_val_CoAdvD1 co_val_CoAdvD2 split: if_splits)

lemma next_op_c_next:
  obtains obs' CB' pend' where
    "snd (step (next_op_c I n obs CB pend) m) = next_op_c I n obs' CB' pend'"
proof -
  obtain obs' CB' pend' where e: "snd (next_step_c I n obs CB pend m) = (obs', CB', pend')"
    using prod_cases3 by blast
  show thesis by (rule that[of obs' CB' pend']) (simp add: e)
qed

lemma next_op_c_pure_run:
  "CoAdv c \<in> set (fst (steps (next_op_c I n obs CB pend) ms)) \<Longrightarrow> tpure n c"
proof (induct ms arbitrary: obs CB pend)
  case Nil thus ?case by simp
next
  case (Cons m ms)
  obtain obs' CB' pend' where nx:
    "snd (step (next_op_c I n obs CB pend) m) = next_op_c I n obs' CB' pend'"
    by (rule next_op_c_next)
  from Cons.prems consider
      (hd) "CoAdv c \<in> set (fst (step (next_op_c I n obs CB pend) m))"
    | (tl) "CoAdv c \<in> set (fst (steps (snd (step (next_op_c I n obs CB pend) m)) ms))"
    unfolding steps_Cons by auto
  then show ?case
  proof cases
    case hd
    hence "CoAdv c \<in> set (fst (next_step_c I n obs CB pend m))" by simp
    thus ?thesis by (rule next_step_c_pure)
  next
    case tl
    thus ?thesis unfolding nx by (rule Cons.hyps)
  qed
qed

theorem next_op_c_csim:
  assumes CBd: "A.claimd CB = dn\<beta>"
  shows "csim rin_of P n (next_op_c I n obs CB pend) (next_op_r I n obs dn\<beta> pend)"
  unfolding csim_def
  using next_op_c_steps[OF CBd] next_op_c_pure_run by blast

lemma exists_step_c_pure:
  assumes d: "distinct attrs"
  shows "CoAdv c \<in> set (fst (exists_step_c attrs C X m)) \<Longrightarrow> tpure (length (nz_cols attrs)) c"
  by (cases m)
     (auto simp: Let_def tpure_exists_minus[OF d] split: if_splits)

lemma exists_op_c_next:
  obtains C' X' where
    "snd (step (exists_op_c attrs C X) m) = exists_op_c attrs C' X'"
proof -
  obtain C' X' where e: "snd (exists_step_c attrs C X m) = (C', X')"
    by (cases "snd (exists_step_c attrs C X m)") auto
  show thesis by (rule that[of C' X']) (simp add: e)
qed

lemma exists_op_c_pure_run:
  assumes d: "distinct attrs"
  shows "CoAdv c \<in> set (fst (steps (exists_op_c attrs C X) ms))
           \<Longrightarrow> tpure (length (nz_cols attrs)) c"
proof (induct ms arbitrary: C X)
  case Nil thus ?case by simp
next
  case (Cons m ms)
  obtain C' X' where nx: "snd (step (exists_op_c attrs C X) m) = exists_op_c attrs C' X'"
    by (rule exists_op_c_next)
  from Cons.prems consider
      (hd) "CoAdv c \<in> set (fst (step (exists_op_c attrs C X) m))"
    | (tl) "CoAdv c \<in> set (fst (steps (snd (step (exists_op_c attrs C X) m)) ms))"
    unfolding steps_Cons by auto
  then show ?case
  proof cases
    case hd
    hence "CoAdv c \<in> set (fst (exists_step_c attrs C X m))" by simp
    thus ?thesis by (rule exists_step_c_pure[OF d])
  next
    case tl
    thus ?thesis unfolding nx by (rule Cons.hyps)
  qed
qed

theorem exists_op_c_csim:
  assumes Cd: "A.claimd C = dn" and d: "distinct attrs"
  shows "csim rin_of P (length (nz_cols attrs))
           (exists_op_c attrs C X) (exists_op_r attrs dn X)"
  unfolding csim_def
  using exists_op_c_steps[OF Cd d] exists_op_c_pure_run[OF d] by blast

subsection \<open>The leaf stations as csim instances\<close>

lemma tpure_pred_slice:
  assumes wf: "\<forall>tm \<in> set ts. Formula.is_Const tm \<or> Formula.is_Var tm"
  shows "tpure (length (fv_tra (Pred p ts))) (pred_slice p ts ic)"
  unfolding tpure_def pred_slice_claimd[OF wf] by auto

lemma tpure_pred_minus:
  assumes wf: "\<forall>tm \<in> set ts. Formula.is_Const tm \<or> Formula.is_Var tm"
  shows "tpure (length (fv_tra (Pred p ts)))
           (A.claim_minus (cbound (pred_slice p ts ic)) (pred_slice p ts ic) C)"
  by (rule tpure_minus_bounded[OF bclaim_cbound tpure_pred_slice[OF wf]])

lemma match_length: "u \<in> set (match ts v) \<Longrightarrow> length u = length (fv_tra (Pred p ts))"
  by (auto split: option.splits)

lemma tpure_pred_points:
  "tpure (length (fv_tra (Pred p ts)))
     (map (\<lambda>u. (ACell (map CIs u), Region 0 [(i, i)])) (match ts v))"
  unfolding tpure_def claimd_points using match_length by fastforce

lemma pred_step_c_pure:
  assumes wf: "\<forall>tm \<in> set ts. Formula.is_Const tm \<or> Formula.is_Var tm"
      and mem: "CoAdv c \<in> set (fst (pred_step_c p ts C m))"
  shows "tpure (length (fv_tra (Pred p ts))) c"
proof (cases m)
  case (CVal q i v)
  have ceq: "c = map (\<lambda>u. (ACell (map CIs u), Region 0 [(i, i)])) (match ts v)"
    using mem unfolding CVal by (auto split: if_splits)
  show ?thesis unfolding ceq by (rule tpure_pred_points)
next
  case (CAdv c')
  have ceq: "c = A.claim_minus (cbound (pred_slice p ts c')) (pred_slice p ts c') C"
    using mem unfolding CAdv by auto
  show ?thesis unfolding ceq by (rule tpure_pred_minus[OF wf])
next
  case (CTS i t)
  show ?thesis using mem unfolding CTS by simp
qed

lemma pred_op_c_pure_run:
  assumes wf: "\<forall>tm \<in> set ts. Formula.is_Const tm \<or> Formula.is_Var tm"
  shows "CoAdv c \<in> set (fst (steps (pred_op_c p ts C) ms))
           \<Longrightarrow> tpure (length (fv_tra (Pred p ts))) c"
proof (induct ms arbitrary: C)
  case Nil thus ?case by simp
next
  case (Cons m ms)
  have nx: "snd (step (pred_op_c p ts C) m) = pred_op_c p ts (snd (pred_step_c p ts C m))"
    by simp
  from Cons.prems consider
      (hd) "CoAdv c \<in> set (fst (step (pred_op_c p ts C) m))"
    | (tl) "CoAdv c \<in> set (fst (steps (snd (step (pred_op_c p ts C) m)) ms))"
    unfolding steps_Cons by auto
  then show ?case
  proof cases
    case hd
    hence "CoAdv c \<in> set (fst (pred_step_c p ts C m))" by simp
    thus ?thesis by (rule pred_step_c_pure[OF wf])
  next
    case tl
    thus ?thesis unfolding nx by (rule Cons.hyps)
  qed
qed

theorem pred_op_c_csim:
  assumes C: "A.claimd C = Pd"
      and wf: "\<forall>tm \<in> set ts. Formula.is_Const tm \<or> Formula.is_Var tm"
  shows "csim pin_of P (length (fv_tra (Pred p ts))) (pred_op_c p ts C) (pred_op_r p ts Pd)"
  unfolding csim_def
  using pred_op_c_steps[OF C wf] pred_op_c_pure_run[OF wf] by blast

lemma tpure_eq_batch:
  "CoAdv c \<in> set (eq_batch_c t1 t2 n m) \<Longrightarrow> tpure (length (fv_tra (Equality t1 t2))) c"
  unfolding eq_batch_c_def tpure_def by (auto simp: claimd_slab)

lemma eq_step_c_pure:
  "CoAdv c \<in> set (fst (eq_step_c t1 t2 n m)) \<Longrightarrow> tpure (length (fv_tra (Equality t1 t2))) c"
  by (cases m) (auto dest: tpure_eq_batch)

lemma equality_op_c_pure_run:
  "CoAdv c \<in> set (fst (steps (equality_op_c t1 t2 n) ms))
     \<Longrightarrow> tpure (length (fv_tra (Equality t1 t2))) c"
proof (induct ms arbitrary: n)
  case Nil thus ?case by simp
next
  case (Cons m ms)
  have nx: "snd (step (equality_op_c t1 t2 n) m) = equality_op_c t1 t2 (snd (eq_step_c t1 t2 n m))"
    by simp
  from Cons.prems consider
      (hd) "CoAdv c \<in> set (fst (step (equality_op_c t1 t2 n) m))"
    | (tl) "CoAdv c \<in> set (fst (steps (snd (step (equality_op_c t1 t2 n) m)) ms))"
    unfolding steps_Cons by auto
  then show ?case
  proof cases
    case hd
    hence "CoAdv c \<in> set (fst (eq_step_c t1 t2 n m))" by simp
    thus ?thesis by (rule eq_step_c_pure)
  next
    case tl
    thus ?thesis unfolding nx by (rule Cons.hyps)
  qed
qed

theorem equality_op_c_csim:
  "csim pin_of P (length (fv_tra (Equality t1 t2)))
     (equality_op_c t1 t2 n) (equality_op_r t1 t2 n)"
  unfolding csim_def
  using equality_op_c_steps equality_op_c_pure_run by blast

subsection \<open>The binary stations as csim instances\<close>

lemma tpure_inter1: "tpure n a \<Longrightarrow> tpure n (A.claim_inter a b)"
  unfolding tpure_def A.claim_inter_correct by auto

lemma tpure_esc1:
  assumes sub: "set (attrs 2) \<subseteq> set (attrs 1)"
      and d1: "distinct (attrs 1)" and d2: "distinct (attrs 2)"
  shows "tpure (length (attrs 1)) (esc1 attrs v i)"
  unfolding tpure_def esc1_claimd[OF sub d1 d2] by auto

lemma union_step_c_pure:
  assumes p1: "tpure (length (attrs 1)) (DN 1)"
      and mb: "\<And>k c'. m = CrAdv k c' \<Longrightarrow> tpure (length (attrs (k :: 2))) c'"
      and mem: "CoAdv c \<in> set (fst (union_step_c DN attrs X m))"
  shows "tpure (length (attrs 1)) c"
proof (cases m)
  case (CrVal k i v)
  show ?thesis using mem unfolding CrVal by (auto simp: Let_def split: if_splits)
next
  case (CrAdv k c')
  show ?thesis
  proof (cases "k = 1")
    case True
    have ceq: "c = A.claim_inter c' (claim_relo (attrs 2) (attrs 1) (DN 2))"
      using mem unfolding CrAdv using True by auto
    have "tpure (length (attrs 1)) c'" using mb[OF CrAdv] True by simp
    thus ?thesis unfolding ceq by (rule tpure_inter1)
  next
    case False
    have ceq: "c = A.claim_inter (DN 1) (claim_relo (attrs 2) (attrs 1) c')"
      using mem unfolding CrAdv using False by auto
    show ?thesis unfolding ceq by (rule tpure_inter1[OF p1])
  qed
next
  case (CrTS i t)
  show ?thesis using mem unfolding CrTS by simp
qed

lemma union_state_pure:
  assumes p1: "tpure (length (attrs 1)) (DN 1)"
      and mb: "\<And>k c'. m = CrAdv k c' \<Longrightarrow> tpure (length (attrs (k :: 2))) c'"
  shows "tpure (length (attrs 1)) (fst (snd (union_step_c DN attrs X m)) 1)"
proof (cases m)
  case (CrVal k i v)
  show ?thesis unfolding CrVal by (simp add: Let_def p1)
next
  case (CrAdv k c')
  show ?thesis
  proof (cases "k = 1")
    case True
    show ?thesis unfolding CrAdv using True
      by (simp add: tpure_union[OF p1 mb[OF CrAdv, unfolded True]])
  next
    case False
    show ?thesis unfolding CrAdv using False by (simp add: p1)
  qed
next
  case (CrTS i t)
  show ?thesis unfolding CrTS by (simp add: p1)
qed

lemma union_op_c_pure_run:
  shows "tpure (length (attrs 1)) (DN 1) \<Longrightarrow>
    (\<forall>m \<in> set ms. (case m of CrAdv k c' \<Rightarrow> tpure (length (attrs k)) c' | _ \<Rightarrow> True)) \<Longrightarrow>
    CoAdv c \<in> set (fst (steps (union_op_c DN attrs X) ms))
      \<Longrightarrow> tpure (length (attrs 1)) c"
proof (induct ms arbitrary: DN X)
  case Nil thus ?case by simp
next
  case (Cons m ms)
  have mb: "\<And>k c'. m = CrAdv k c' \<Longrightarrow> tpure (length (attrs (k :: 2))) c'"
    using Cons.prems(2) by auto
  have nx: "snd (step (union_op_c DN attrs X) m)
              = union_op_c (fst (snd (union_step_c DN attrs X m))) attrs
                           (snd (snd (union_step_c DN attrs X m)))"
    by simp
  from Cons.prems(3) consider
      (hd) "CoAdv c \<in> set (fst (step (union_op_c DN attrs X) m))"
    | (tl) "CoAdv c \<in> set (fst (steps (snd (step (union_op_c DN attrs X) m)) ms))"
    unfolding steps_Cons by auto
  then show ?case
  proof cases
    case hd
    have memh: "CoAdv c \<in> set (fst (union_step_c DN attrs X m))" using hd by simp
    show ?thesis
      by (rule union_step_c_pure[where DN = DN and attrs = attrs and X = X and m = m,
            OF Cons.prems(1) mb memh])
  next
    case tl
    show ?thesis
      by (rule Cons.hyps[OF
            union_state_pure[where DN = DN and attrs = attrs and X = X and m = m,
              OF Cons.prems(1) mb] _ tl[unfolded nx]])
         (use Cons.prems(2) in auto)
  qed
qed

theorem union_op_c_csim:
  assumes DN: "\<And>k. A.claimd (DN k) = dn k"
      and sub: "set (attrs 2) \<subseteq> set (attrs 1)"
      and d1: "distinct (attrs 1)" and d2: "distinct (attrs 2)"
      and p1: "tpure (length (attrs 1)) (DN 1)"
      and Pex: "\<And>m. P m \<Longrightarrow> (case m of CrAdv k c \<Rightarrow> tpure (length (attrs k)) c | _ \<Rightarrow> True)"
  shows "csim rin_of P (length (attrs 1)) (union_op_c DN attrs X) (union_op_r dn attrs X)"
  unfolding csim_def
proof (intro allI impI)
  fix ms :: "2 crinput list" assume pms: "\<forall>m \<in> set ms. P m"
  have pmsc: "\<forall>m \<in> set ms. (case m of CrAdv k c \<Rightarrow> tpure (length (attrs k)) c | _ \<Rightarrow> True)"
    using pms Pex by blast
  have mbs: "\<forall>c. CrAdv 1 c \<in> set ms \<longrightarrow> tpure (length (attrs 1)) c"
    using pmsc by fastforce
  have mbs2: "\<forall>k c. CrAdv k c \<in> set ms \<longrightarrow> k \<noteq> 1 \<longrightarrow>
                tpure (length (attrs 1)) (claim_relo (attrs 2) (attrs 1) c)"
    using tpure_claim_relo[OF sub d2 d1] by blast
  show "map rout_of (fst (steps (union_op_c DN attrs X) ms))
          = fst (steps (union_op_r dn attrs X) (map rin_of ms))
      \<and> (\<forall>c. CoAdv c \<in> set (fst (steps (union_op_c DN attrs X) ms))
           \<longrightarrow> tpure (length (attrs 1)) c)"
  proof (intro conjI allI impI)
    show "map rout_of (fst (steps (union_op_c DN attrs X) ms))
            = fst (steps (union_op_r dn attrs X) (map rin_of ms))"
      using union_op_c_steps[where DN = DN and dn = dn and attrs = attrs and X = X
              and ms = ms, OF DN sub d1 d2 p1 mbs mbs2] by blast
  next
    fix c assume "CoAdv c \<in> set (fst (steps (union_op_c DN attrs X) ms))"
    thus "tpure (length (attrs 1)) c"
      by (rule union_op_c_pure_run[where DN = DN and attrs = attrs and X = X and ms = ms,
            OF p1 pmsc])
  qed
qed

lemma join_step_c_pure:
  assumes d1: "distinct (attrs 1)"
      and mem: "CoAdv c \<in> set (fst (join_step_c DN attrs bufs m))"
  shows "tpure (length (sane_union (attrs 1) (attrs 2))) c"
proof (cases m)
  case (CrVal k i v)
  show ?thesis using mem unfolding CrVal by (auto simp: Let_def split: if_splits)
next
  case (CrAdv k c')
  have ceq: "c = A.claim_minus
      (cbound (claim_join attrs ((DN(k := A.claim_union (DN k) c')) 1)
                                ((DN(k := A.claim_union (DN k) c')) 2)))
      (claim_join attrs ((DN(k := A.claim_union (DN k) c')) 1)
                        ((DN(k := A.claim_union (DN k) c')) 2))
      (claim_join attrs (DN 1) (DN 2))"
    using mem unfolding CrAdv by auto
  show ?thesis unfolding ceq
    by (rule tpure_minus_bounded[OF bclaim_cbound
          tpure_claim_join[where attrs = attrs, OF d1]])
next
  case (CrTS i t)
  show ?thesis using mem unfolding CrTS by simp
qed

lemma join_op_c_pure_run:
  assumes d1: "distinct (attrs 1)"
  shows "CoAdv c \<in> set (fst (steps (join_op_c DN attrs bufs) ms))
           \<Longrightarrow> tpure (length (sane_union (attrs 1) (attrs 2))) c"
proof (induct ms arbitrary: DN bufs)
  case Nil thus ?case by simp
next
  case (Cons m ms)
  have nx: "snd (step (join_op_c DN attrs bufs) m)
              = join_op_c (fst (snd (join_step_c DN attrs bufs m))) attrs
                          (snd (snd (join_step_c DN attrs bufs m)))"
    by simp
  from Cons.prems consider
      (hd) "CoAdv c \<in> set (fst (step (join_op_c DN attrs bufs) m))"
    | (tl) "CoAdv c \<in> set (fst (steps (snd (step (join_op_c DN attrs bufs) m)) ms))"
    unfolding steps_Cons by auto
  then show ?case
  proof cases
    case hd
    have memh: "CoAdv c \<in> set (fst (join_step_c DN attrs bufs m))" using hd by simp
    show ?thesis
      by (rule join_step_c_pure[where DN = DN and attrs = attrs and bufs = bufs and m = m,
            OF d1 memh])
  next
    case tl
    show ?thesis by (rule Cons.hyps[OF tl[unfolded nx]])
  qed
qed

theorem join_op_c_csim:
  assumes DN: "\<And>k. A.claimd (DN k) = dn k"
      and d1: "distinct (attrs 1)" and d2: "distinct (attrs 2)"
      and p1: "tpure (length (attrs 1)) (DN 1)" and p2: "tpure (length (attrs 2)) (DN 2)"
      and Pex: "\<And>m. P m \<Longrightarrow> (case m of CrAdv k c \<Rightarrow> tpure (length (attrs k)) c | _ \<Rightarrow> True)"
  shows "csim rin_of P (length (sane_union (attrs 1) (attrs 2)))
           (join_op_c DN attrs bufs) (join_op_r dn attrs bufs)"
  unfolding csim_def
proof (intro allI impI)
  fix ms :: "2 crinput list" assume pms: "\<forall>m \<in> set ms. P m"
  have pmsc: "\<forall>m \<in> set ms. (case m of CrAdv k c \<Rightarrow> tpure (length (attrs k)) c | _ \<Rightarrow> True)"
    using pms Pex by blast
  have mbs: "\<forall>k c. CrAdv k c \<in> set ms \<longrightarrow> tpure (length (attrs k)) c"
    using pmsc by fastforce
  show "map rout_of (fst (steps (join_op_c DN attrs bufs) ms))
          = fst (steps (join_op_r dn attrs bufs) (map rin_of ms))
      \<and> (\<forall>c. CoAdv c \<in> set (fst (steps (join_op_c DN attrs bufs) ms))
           \<longrightarrow> tpure (length (sane_union (attrs 1) (attrs 2))) c)"
  proof (intro conjI allI impI)
    show "map rout_of (fst (steps (join_op_c DN attrs bufs) ms))
            = fst (steps (join_op_r dn attrs bufs) (map rin_of ms))"
      using join_op_c_steps[where DN = DN and dn = dn and attrs = attrs and bufs = bufs
              and ms = ms, OF DN d1 d2 p1 p2 mbs] by blast
  next
    fix c assume "CoAdv c \<in> set (fst (steps (join_op_c DN attrs bufs) ms))"
    thus "tpure (length (sane_union (attrs 1) (attrs 2))) c"
      by (rule join_op_c_pure_run[where DN = DN and attrs = attrs and bufs = bufs
            and ms = ms, OF d1])
  qed
qed

lemma antijoin_step_c_pure:
  assumes p1: "tpure (length (attrs 1)) (DN 1)"
      and mb: "\<And>k c'. m = CrAdv k c' \<Longrightarrow> tpure (length (attrs (k :: 2))) c'"
      and mem: "CoAdv c \<in> set (fst (antijoin_step_c DN attrs bufs m))"
  shows "tpure (length (attrs 1)) c"
proof (cases m)
  case (CrVal k i v)
  show ?thesis using mem unfolding CrVal by (auto split: if_splits)
next
  case (CrAdv k c')
  show ?thesis
  proof (cases "k = 2")
    case True
    have ceq: "c = A.claim_inter (DN 1) (claim_relo (attrs 2) (attrs 1) c')"
      using mem unfolding CrAdv using True by auto
    show ?thesis unfolding ceq by (rule tpure_inter1[OF p1])
  next
    case False
    have ceq: "c = A.claim_inter c' (claim_relo (attrs 2) (attrs 1) (DN 2))"
      using mem unfolding CrAdv using False by auto
    have k1: "k = 1" using exhaust_2'[of k] False by simp
    have "tpure (length (attrs 1)) c'" using mb[OF CrAdv] k1 by simp
    thus ?thesis unfolding ceq by (rule tpure_inter1)
  qed
next
  case (CrTS i t)
  show ?thesis using mem unfolding CrTS by simp
qed

lemma antijoin_state_pure:
  assumes p1: "tpure (length (attrs 1)) (DN 1)"
      and mb: "\<And>k c'. m = CrAdv k c' \<Longrightarrow> tpure (length (attrs (k :: 2))) c'"
  shows "tpure (length (attrs 1)) (fst (snd (antijoin_step_c DN attrs bufs m)) 1)"
proof (cases m)
  case (CrVal k i v)
  show ?thesis unfolding CrVal by (simp add: p1)
next
  case (CrAdv k c')
  show ?thesis
  proof (cases "k = 1")
    case True
    show ?thesis unfolding CrAdv using True
      by (simp add: tpure_union[OF p1 mb[OF CrAdv, unfolded True]])
  next
    case False
    show ?thesis unfolding CrAdv using False by (simp add: p1)
  qed
next
  case (CrTS i t)
  show ?thesis unfolding CrTS by (simp add: p1)
qed

lemma antijoin_op_c_pure_run:
  shows "tpure (length (attrs 1)) (DN 1) \<Longrightarrow>
    (\<forall>m \<in> set ms. (case m of CrAdv k c' \<Rightarrow> tpure (length (attrs k)) c' | _ \<Rightarrow> True)) \<Longrightarrow>
    CoAdv c \<in> set (fst (steps (antijoin_op_c DN attrs bufs) ms))
      \<Longrightarrow> tpure (length (attrs 1)) c"
proof (induct ms arbitrary: DN bufs)
  case Nil thus ?case by simp
next
  case (Cons m ms)
  have mb: "\<And>k c'. m = CrAdv k c' \<Longrightarrow> tpure (length (attrs (k :: 2))) c'"
    using Cons.prems(2) by auto
  have nx: "snd (step (antijoin_op_c DN attrs bufs) m)
              = antijoin_op_c (fst (snd (antijoin_step_c DN attrs bufs m))) attrs
                              (snd (snd (antijoin_step_c DN attrs bufs m)))"
    by simp
  from Cons.prems(3) consider
      (hd) "CoAdv c \<in> set (fst (step (antijoin_op_c DN attrs bufs) m))"
    | (tl) "CoAdv c \<in> set (fst (steps (snd (step (antijoin_op_c DN attrs bufs) m)) ms))"
    unfolding steps_Cons by auto
  then show ?case
  proof cases
    case hd
    have memh: "CoAdv c \<in> set (fst (antijoin_step_c DN attrs bufs m))" using hd by simp
    show ?thesis
      by (rule antijoin_step_c_pure[where DN = DN and attrs = attrs and bufs = bufs
            and m = m, OF Cons.prems(1) mb memh])
  next
    case tl
    show ?thesis
      by (rule Cons.hyps[OF
            antijoin_state_pure[where DN = DN and attrs = attrs and bufs = bufs and m = m,
              OF Cons.prems(1) mb] _ tl[unfolded nx]])
         (use Cons.prems(2) in auto)
  qed
qed

theorem antijoin_op_c_csim:
  assumes DN: "\<And>k. A.claimd (DN k) = dn k"
      and sub: "set (attrs 2) \<subseteq> set (attrs 1)"
      and d1: "distinct (attrs 1)" and d2: "distinct (attrs 2)"
      and p1: "tpure (length (attrs 1)) (DN 1)"
      and fin: "finite (dom (bufs (1::2)))"
      and Pex: "\<And>m. P m \<Longrightarrow> (case m of CrAdv k c \<Rightarrow> tpure (length (attrs k)) c | _ \<Rightarrow> True)"
  shows "csim rin_of P (length (attrs 1))
           (antijoin_op_c DN attrs bufs)
           (antijoin_op_r dn (perm_tuple (attrs 1) (attrs 2)) bufs)"
  unfolding csim_def
proof (intro allI impI)
  fix ms :: "2 crinput list" assume pms: "\<forall>m \<in> set ms. P m"
  have pmsc: "\<forall>m \<in> set ms. (case m of CrAdv k c \<Rightarrow> tpure (length (attrs k)) c | _ \<Rightarrow> True)"
    using pms Pex by blast
  have mbs: "\<forall>k c. CrAdv k c \<in> set ms \<longrightarrow>
               tpure (length (attrs k)) c \<and> (k \<noteq> 2 \<longrightarrow> tpure (length (attrs 1)) c)"
  proof (intro allI impI)
    fix k c assume mem: "CrAdv k c \<in> set ms"
    have t: "tpure (length (attrs k)) c" using pmsc mem by fastforce
    have "k \<noteq> 2 \<Longrightarrow> tpure (length (attrs 1)) c"
      using exhaust_2'[of k] t by auto
    thus "tpure (length (attrs k)) c \<and> (k \<noteq> 2 \<longrightarrow> tpure (length (attrs 1)) c)"
      using t by blast
  qed
  show "map rout_of (fst (steps (antijoin_op_c DN attrs bufs) ms))
          = fst (steps (antijoin_op_r dn (perm_tuple (attrs 1) (attrs 2)) bufs) (map rin_of ms))
      \<and> (\<forall>c. CoAdv c \<in> set (fst (steps (antijoin_op_c DN attrs bufs) ms))
           \<longrightarrow> tpure (length (attrs 1)) c)"
  proof (intro conjI allI impI)
    show "map rout_of (fst (steps (antijoin_op_c DN attrs bufs) ms))
            = fst (steps (antijoin_op_r dn (perm_tuple (attrs 1) (attrs 2)) bufs)
                         (map rin_of ms))"
      using antijoin_op_c_steps[where DN = DN and dn = dn and attrs = attrs
              and bufs = bufs and ms = ms, OF DN sub d1 d2 p1 fin mbs] by blast
  next
    fix c assume "CoAdv c \<in> set (fst (steps (antijoin_op_c DN attrs bufs) ms))"
    thus "tpure (length (attrs 1)) c"
      by (rule antijoin_op_c_pure_run[where DN = DN and attrs = attrs and bufs = bufs
            and ms = ms, OF p1 pmsc])
  qed
qed

lemma antijoin_atom_step_c_pure:
  assumes sub: "set (attrs 2) \<subseteq> set (attrs 1)"
      and d1: "distinct (attrs 1)" and d2: "distinct (attrs 2)"
      and p1: "tpure (length (attrs 1)) (DN 1)"
      and mb: "\<And>k c'. m = CrAdv k c' \<Longrightarrow> tpure (length (attrs (k :: 2))) c'"
      and mem: "CoAdv c \<in> set (fst (antijoin_atom_step_c DN attrs vbl bufs m))"
  shows "tpure (length (attrs 1)) c"
proof (cases m)
  case (CrVal k i v)
  show ?thesis
  proof (cases "k = 1")
    case True
    show ?thesis using mem unfolding CrVal using True by (auto split: if_splits)
  next
    case False
    have ceq: "c = esc1 attrs v i"
      using mem unfolding CrVal using False by (auto split: if_splits)
    show ?thesis unfolding ceq by (rule tpure_esc1[where attrs = attrs, OF sub d1 d2])
  qed
next
  case (CrAdv k c')
  show ?thesis
  proof (cases "k = 2")
    case True
    have ceq: "c = A.claim_minus
        (cbound (A.claim_inter (DN 1) (claim_relo (attrs 2) (attrs 1) c')))
        (A.claim_inter (DN 1) (claim_relo (attrs 2) (attrs 1) c'))
        (escl attrs vbl)"
      using mem unfolding CrAdv using True by auto
    show ?thesis unfolding ceq
      by (rule tpure_minus_bounded[OF bclaim_cbound tpure_inter1[OF p1]])
  next
    case False
    have ceq: "c = A.claim_minus
        (cbound (A.claim_inter c' (claim_relo (attrs 2) (attrs 1) (DN 2))))
        (A.claim_inter c' (claim_relo (attrs 2) (attrs 1) (DN 2)))
        (escl attrs vbl)"
      using mem unfolding CrAdv using False by auto
    have k1: "k = 1" using exhaust_2'[of k] False by simp
    have "tpure (length (attrs 1)) c'" using mb[OF CrAdv] k1 by simp
    thus ?thesis unfolding ceq
      by (intro tpure_minus_bounded[OF bclaim_cbound tpure_inter1])
  qed
next
  case (CrTS i t)
  show ?thesis using mem unfolding CrTS by simp
qed

lemma antijoin_atom_state_pure:
  assumes p1: "tpure (length (attrs 1)) (DN 1)"
      and mb: "\<And>k c'. m = CrAdv k c' \<Longrightarrow> tpure (length (attrs (k :: 2))) c'"
  shows "tpure (length (attrs 1)) (fst (snd (antijoin_atom_step_c DN attrs vbl bufs m)) 1)"
proof (cases m)
  case (CrVal k i v)
  show ?thesis unfolding CrVal by (auto simp: p1 split: if_splits)
next
  case (CrAdv k c')
  show ?thesis
  proof (cases "k = 1")
    case True
    show ?thesis unfolding CrAdv using True
      by (simp add: tpure_union[OF p1 mb[OF CrAdv, unfolded True]])
  next
    case False
    show ?thesis unfolding CrAdv using False by (simp add: p1)
  qed
next
  case (CrTS i t)
  show ?thesis unfolding CrTS by (simp add: p1)
qed

lemma antijoin_atom_op_c_next:
  obtains DN' vbl' bufs' where
    "snd (step (antijoin_atom_op_c DN attrs vbl bufs) m)
       = antijoin_atom_op_c DN' attrs vbl' bufs'"
    and "DN' = fst (snd (antijoin_atom_step_c DN attrs vbl bufs m))"
proof -
  obtain DN' vbl' bufs' where e:
    "snd (antijoin_atom_step_c DN attrs vbl bufs m) = (DN', vbl', bufs')"
    using prod_cases3 by blast
  show thesis by (rule that[of DN' vbl' bufs']) (simp_all add: e)
qed

lemma antijoin_atom_op_c_pure_run:
  assumes sub: "set (attrs 2) \<subseteq> set (attrs 1)"
      and d1: "distinct (attrs 1)" and d2: "distinct (attrs 2)"
  shows "tpure (length (attrs 1)) (DN 1) \<Longrightarrow>
    (\<forall>m \<in> set ms. (case m of CrAdv k c' \<Rightarrow> tpure (length (attrs k)) c' | _ \<Rightarrow> True)) \<Longrightarrow>
    CoAdv c \<in> set (fst (steps (antijoin_atom_op_c DN attrs vbl bufs) ms))
           \<Longrightarrow> tpure (length (attrs 1)) c"
proof (induct ms arbitrary: DN vbl bufs)
  case Nil thus ?case by simp
next
  case (Cons m ms)
  have mb: "\<And>k c'. m = CrAdv k c' \<Longrightarrow> tpure (length (attrs (k :: 2))) c'"
    using Cons.prems(2) by auto
  obtain DN1 vbl1 bufs1 where nx:
    "snd (step (antijoin_atom_op_c DN attrs vbl bufs) m)
       = antijoin_atom_op_c DN1 attrs vbl1 bufs1"
    and DN1: "DN1 = fst (snd (antijoin_atom_step_c DN attrs vbl bufs m))"
    by (rule antijoin_atom_op_c_next)
  have pp1: "tpure (length (attrs 1)) (DN1 1)"
    unfolding DN1
    by (rule antijoin_atom_state_pure[where DN = DN and attrs = attrs and vbl = vbl
          and bufs = bufs and m = m, OF Cons.prems(1) mb])
  from Cons.prems(3) consider
      (hd) "CoAdv c \<in> set (fst (step (antijoin_atom_op_c DN attrs vbl bufs) m))"
    | (tl) "CoAdv c \<in> set (fst (steps (snd (step (antijoin_atom_op_c DN attrs vbl bufs) m)) ms))"
    unfolding steps_Cons by auto
  then show ?case
  proof cases
    case hd
    have memh: "CoAdv c \<in> set (fst (antijoin_atom_step_c DN attrs vbl bufs m))"
      using hd by simp
    show ?thesis
      by (rule antijoin_atom_step_c_pure[where DN = DN and attrs = attrs and vbl = vbl
            and bufs = bufs and m = m, OF sub d1 d2 Cons.prems(1) mb memh])
  next
    case tl
    show ?thesis
      by (rule Cons.hyps[OF pp1 _ tl[unfolded nx]]) (use Cons.prems(2) in auto)
  qed
qed

theorem antijoin_atom_op_c_csim:
  assumes DN: "\<And>k. A.claimd (DN k) = dn k"
      and sub: "set (attrs 2) \<subseteq> set (attrs 1)"
      and d1: "distinct (attrs 1)" and d2: "distinct (attrs 2)"
      and p1: "tpure (length (attrs 1)) (DN 1)"
      and fin: "finite (dom (bufs (1::2)))"
      and Pex: "\<And>m. P m \<Longrightarrow> (case m of CrAdv k c \<Rightarrow> tpure (length (attrs k)) c | _ \<Rightarrow> True)"
  shows "csim rin_of P (length (attrs 1))
           (antijoin_atom_op_c DN attrs vbl bufs)
           (antijoin_atom_op_r (length (attrs 1)) dn
              (perm_tuple (attrs 1) (attrs 2)) (set vbl) bufs)"
  unfolding csim_def
proof (intro allI impI)
  fix ms :: "2 crinput list" assume pms: "\<forall>m \<in> set ms. P m"
  have pmsc: "\<forall>m \<in> set ms. (case m of CrAdv k c \<Rightarrow> tpure (length (attrs k)) c | _ \<Rightarrow> True)"
    using pms Pex by blast
  have mbs: "\<forall>k c. CrAdv k c \<in> set ms \<longrightarrow>
               tpure (length (attrs k)) c \<and> (k \<noteq> 2 \<longrightarrow> tpure (length (attrs 1)) c)"
  proof (intro allI impI)
    fix k c assume mem: "CrAdv k c \<in> set ms"
    have t: "tpure (length (attrs k)) c" using pmsc mem by fastforce
    have "k \<noteq> 2 \<Longrightarrow> tpure (length (attrs 1)) c"
      using exhaust_2'[of k] t by auto
    thus "tpure (length (attrs k)) c \<and> (k \<noteq> 2 \<longrightarrow> tpure (length (attrs 1)) c)"
      using t by blast
  qed
  show "map rout_of (fst (steps (antijoin_atom_op_c DN attrs vbl bufs) ms))
          = fst (steps (antijoin_atom_op_r (length (attrs 1)) dn
                         (perm_tuple (attrs 1) (attrs 2)) (set vbl) bufs) (map rin_of ms))
      \<and> (\<forall>c. CoAdv c \<in> set (fst (steps (antijoin_atom_op_c DN attrs vbl bufs) ms))
           \<longrightarrow> tpure (length (attrs 1)) c)"
  proof (intro conjI allI impI)
    show "map rout_of (fst (steps (antijoin_atom_op_c DN attrs vbl bufs) ms))
            = fst (steps (antijoin_atom_op_r (length (attrs 1)) dn
                           (perm_tuple (attrs 1) (attrs 2)) (set vbl) bufs) (map rin_of ms))"
      using antijoin_atom_op_c_steps[where DN = DN and dn = dn and attrs = attrs
              and vbl = vbl and bufs = bufs and ms = ms,
              OF DN sub d1 d2 p1 fin mbs] by blast
  next
    fix c assume "CoAdv c \<in> set (fst (steps (antijoin_atom_op_c DN attrs vbl bufs) ms))"
    thus "tpure (length (attrs 1)) c"
      by (rule antijoin_atom_op_c_pure_run[where DN = DN and attrs = attrs and vbl = vbl
            and bufs = bufs and ms = ms, OF sub d1 d2 p1 pmsc])
  qed
qed

section \<open>The claim network: @{term build_c} and its simulation\<close>

text \<open>@{term build_c} mirrors @{const build_r} constructor for constructor, with empty claims for
  empty sets and the claim combinators for the reference ones.  One helper lemma per constructor
  lifts the station simulation through the wiring, abstract in the children, and the capstone
  induction instantiates them with the compiled subnetworks.\<close>

fun build_c :: "tra \<Rightarrow> (cpin, croutput) op" where
  "build_c (Pred p ts) = pred_op_c p ts []"
| "build_c (Equality t1 t2) = equality_op_c t1 t2 0"
| "build_c (Exists \<alpha>) = comp_op_c (\<lambda>k::1. build_c \<alpha>) (exists_op_c (fv_tra \<alpha>) [] Map.empty)"
| "build_c (FilterEq \<alpha> neg t1 t2) =
     comp_op_c (\<lambda>k::1. build_c \<alpha>) (filtereq_op_c (fv_tra \<alpha>) neg t1 t2)"
| "build_c (ExtendEq \<alpha> x t) =
     comp_op_c (\<lambda>k::1. build_c \<alpha>) (extendeq_op_c (fv_tra \<alpha>) (fv_tra (ExtendEq \<alpha> x t)) x t)"
| "build_c (Union \<alpha> \<beta>) =
     comp_op_c (\<lambda>k. if k = 1 then build_c \<alpha> else build_c \<beta>)
       (union_op_c (\<lambda>_. []) (\<lambda>k. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>) Map.empty)"
| "build_c (Join \<alpha> \<beta>) =
     comp_op_c (\<lambda>k. if k = 1 then build_c \<alpha> else build_c \<beta>)
       (join_op_c (\<lambda>_. []) (\<lambda>k. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>) (\<lambda>_. Map.empty))"
| "build_c (AntiJoin \<alpha> \<beta>) =
     comp_op_c (\<lambda>k. if k = 1 then build_c \<alpha> else build_c \<beta>)
       (if atomic_tra \<beta>
        then antijoin_atom_op_c (\<lambda>_. []) (\<lambda>k. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>) []
               (\<lambda>_. Map.empty)
        else antijoin_op_c (\<lambda>_. []) (\<lambda>k. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>)
               (\<lambda>_. Map.empty))"
| "build_c (Prev I \<beta>) =
     comp_op_c (\<lambda>k::1. build_c \<beta>) (prev_op_c I (card (FV_tra \<beta>)) [InfInterval 0 0] [] [])"
| "build_c (Next I \<beta>) =
     comp_op_c (\<lambda>k::1. build_c \<beta>) (next_op_c I (card (FV_tra \<beta>)) [InfInterval 0 0] [] [])"
| "build_c (Since \<alpha> I \<beta>) =
     comp_op_c (\<lambda>k. if k = 1 then build_c \<alpha> else build_c \<beta>)
       (relayout_op_c (fv_tra \<beta>) (fv_tra (Since \<alpha> I \<beta>))
         (since_op_c (fv_tra \<alpha>) (fv_tra \<beta>) I [InfInterval 0 0] [] [] [] []))"
| "build_c (Until \<alpha> I \<beta>) =
     comp_op_c (\<lambda>k. if k = 1 then build_c \<alpha> else build_c \<beta>)
       (relayout_op_c (fv_tra \<beta>) (fv_tra (Until \<alpha> I \<beta>))
         (until_op_c (fv_tra \<alpha>) (fv_tra \<beta>) I [InfInterval 0 0] [] [] [] []))"
| "build_c (NegSince \<alpha> I \<beta>) =
     comp_op_c (\<lambda>k. if k = 1 then build_c \<alpha> else build_c \<beta>)
       (relayout_op_c (fv_tra \<beta>) (fv_tra (NegSince \<alpha> I \<beta>))
         (if atomic_tra \<alpha>
          then neg_atom_op_c Temporal.Past (fv_tra \<alpha>) (fv_tra \<beta>) I [InfInterval 0 0] [] [] [] []
          else neg_op_c Temporal.Past (fv_tra \<alpha>) (fv_tra \<beta>) I [InfInterval 0 0] [] [] [] []))"
| "build_c (NegUntil \<alpha> I \<beta>) =
     comp_op_c (\<lambda>k. if k = 1 then build_c \<alpha> else build_c \<beta>)
       (relayout_op_c (fv_tra \<beta>) (fv_tra (NegUntil \<alpha> I \<beta>))
         (if atomic_tra \<alpha>
          then neg_atom_op_c Temporal.Future (fv_tra \<alpha>) (fv_tra \<beta>) I [InfInterval 0 0] [] [] [] []
          else neg_op_c Temporal.Future (fv_tra \<alpha>) (fv_tra \<beta>) I [InfInterval 0 0] [] [] [] []))"

subsection \<open>Case helpers, abstract in the children\<close>

lemma inP_Pex: "inP na m \<Longrightarrow> (case m of CrAdv k c \<Rightarrow> tpure (na k) c | _ \<Rightarrow> True)"
  by (cases m) auto

lemma card_FV_len: "card (FV_tra \<gamma>) = length (fv_tra \<gamma>)"
  by (simp add: distinct_card)

lemma build_c_Exists:
  assumes ch: "csim pin_of PP (length (fv_tra \<alpha>)) Ca Ra"
  shows "csim pin_of PP (length (fv_tra (Exists \<alpha>)))
           (comp_op_c (\<lambda>k::1. Ca) (exists_op_c (fv_tra \<alpha>) [] Map.empty))
           (comp_op_r (\<lambda>k::1. Ra) (exists_op_r (fv_tra \<alpha>) {} Map.empty))"
proof -
  have nd: "csim rin_of (inP (\<lambda>_ :: 1. length (fv_tra \<alpha>))) (length (nz_cols (fv_tra \<alpha>)))
              (exists_op_c (fv_tra \<alpha>) [] Map.empty) (exists_op_r (fv_tra \<alpha>) {} Map.empty)"
    by (rule exists_op_c_csim[OF A.claimd_Nil distinct_fv_tra])
  have main: "csim pin_of PP (length (nz_cols (fv_tra \<alpha>)))
                (comp_op_c (\<lambda>k::1. Ca) (exists_op_c (fv_tra \<alpha>) [] Map.empty))
                (comp_op_r (\<lambda>k::1. Ra) (exists_op_r (fv_tra \<alpha>) {} Map.empty))"
    by (rule comp_op_c_sim_1[OF ch nd])
  have aeq: "length (fv_tra (Exists \<alpha>)) = length (nz_cols (fv_tra \<alpha>))"
    by (simp add: fv_tra_Exists_shift nz_cols_def)
  show ?thesis unfolding aeq by (rule main)
qed

lemma build_c_FilterEq:
  assumes wft1: "Formula.fv_trm t1 \<subseteq> FV_tra \<alpha>" and wft2: "Formula.fv_trm t2 \<subseteq> FV_tra \<alpha>"
      and ch: "csim pin_of PP (length (fv_tra \<alpha>)) Ca Ra"
  shows "csim pin_of PP (length (fv_tra (FilterEq \<alpha> neg t1 t2)))
           (comp_op_c (\<lambda>k::1. Ca) (filtereq_op_c (fv_tra \<alpha>) neg t1 t2))
           (comp_op_r (\<lambda>k::1. Ra) (filtereq_op_r (fv_tra \<alpha>) neg t1 t2))"
proof -
  have fvF: "fv_tra (FilterEq \<alpha> neg t1 t2) = fv_tra \<alpha>"
    by (rule fv_tra_FilterEq[OF wft1 wft2])
  have nd: "csim rin_of (inP (\<lambda>_ :: 1. length (fv_tra \<alpha>))) (length (fv_tra \<alpha>))
              (filtereq_op_c (fv_tra \<alpha>) neg t1 t2) (filtereq_op_r (fv_tra \<alpha>) neg t1 t2)"
  proof (rule filtereq_op_c_csim)
    fix k :: 1 and c
    assume "inP (\<lambda>_ :: 1. length (fv_tra \<alpha>)) (CrAdv k c)"
    thus "tpure (length (fv_tra \<alpha>)) c" by simp
  qed
  show ?thesis unfolding fvF by (rule comp_op_c_sim_1[OF ch nd])
qed

lemma build_c_ExtendEq:
  assumes sub: "set (fv_tra \<alpha>) \<subseteq> set (fv_tra (ExtendEq \<alpha> x t))"
      and ch: "csim pin_of PP (length (fv_tra \<alpha>)) Ca Ra"
  shows "csim pin_of PP (length (fv_tra (ExtendEq \<alpha> x t)))
           (comp_op_c (\<lambda>k::1. Ca) (extendeq_op_c (fv_tra \<alpha>) (fv_tra (ExtendEq \<alpha> x t)) x t))
           (comp_op_r (\<lambda>k::1. Ra) (extendeq_op_r (fv_tra \<alpha>) (fv_tra (ExtendEq \<alpha> x t)) x t))"
proof -
  have nd: "csim rin_of (inP (\<lambda>_ :: 1. length (fv_tra \<alpha>))) (length (fv_tra (ExtendEq \<alpha> x t)))
              (extendeq_op_c (fv_tra \<alpha>) (fv_tra (ExtendEq \<alpha> x t)) x t)
              (extendeq_op_r (fv_tra \<alpha>) (fv_tra (ExtendEq \<alpha> x t)) x t)"
    by (rule extendeq_op_c_csim[OF sub distinct_fv_tra distinct_fv_tra])
  show ?thesis by (rule comp_op_c_sim_1[OF ch nd])
qed

lemma build_c_Prev:
  assumes ch: "csim pin_of PP (length (fv_tra \<beta>)) Cb Rb"
  shows "csim pin_of PP (length (fv_tra (Prev I \<beta>)))
           (comp_op_c (\<lambda>k::1. Cb) (prev_op_c I (card (FV_tra \<beta>)) [InfInterval 0 0] [] []))
           (comp_op_r (\<lambda>k::1. Rb) (prev_op_r I (card (FV_tra \<beta>)) [InfInterval 0 0] {} []))"
proof -
  have nd: "csim rin_of (inP (\<lambda>_ :: 1. length (fv_tra \<beta>))) (card (FV_tra \<beta>))
              (prev_op_c I (card (FV_tra \<beta>)) [InfInterval 0 0] [] [])
              (prev_op_r I (card (FV_tra \<beta>)) [InfInterval 0 0] {} [])"
    by (rule prev_op_c_csim[OF A.claimd_Nil])
  have main: "csim pin_of PP (card (FV_tra \<beta>))
                (comp_op_c (\<lambda>k::1. Cb) (prev_op_c I (card (FV_tra \<beta>)) [InfInterval 0 0] [] []))
                (comp_op_r (\<lambda>k::1. Rb) (prev_op_r I (card (FV_tra \<beta>)) [InfInterval 0 0] {} []))"
    by (rule comp_op_c_sim_1[OF ch nd])
  have aeq: "length (fv_tra (Prev I \<beta>)) = card (FV_tra \<beta>)"
    unfolding card_FV_len by (simp add: fv_tra_def)
  show ?thesis unfolding aeq by (rule main)
qed

lemma build_c_Next:
  assumes ch: "csim pin_of PP (length (fv_tra \<beta>)) Cb Rb"
  shows "csim pin_of PP (length (fv_tra (Next I \<beta>)))
           (comp_op_c (\<lambda>k::1. Cb) (next_op_c I (card (FV_tra \<beta>)) [InfInterval 0 0] [] []))
           (comp_op_r (\<lambda>k::1. Rb) (next_op_r I (card (FV_tra \<beta>)) [InfInterval 0 0] {} []))"
proof -
  have nd: "csim rin_of (inP (\<lambda>_ :: 1. length (fv_tra \<beta>))) (card (FV_tra \<beta>))
              (next_op_c I (card (FV_tra \<beta>)) [InfInterval 0 0] [] [])
              (next_op_r I (card (FV_tra \<beta>)) [InfInterval 0 0] {} [])"
    by (rule next_op_c_csim[OF A.claimd_Nil])
  have main: "csim pin_of PP (card (FV_tra \<beta>))
                (comp_op_c (\<lambda>k::1. Cb) (next_op_c I (card (FV_tra \<beta>)) [InfInterval 0 0] [] []))
                (comp_op_r (\<lambda>k::1. Rb) (next_op_r I (card (FV_tra \<beta>)) [InfInterval 0 0] {} []))"
    by (rule comp_op_c_sim_1[OF ch nd])
  have aeq: "length (fv_tra (Next I \<beta>)) = card (FV_tra \<beta>)"
    unfolding card_FV_len by (simp add: fv_tra_def)
  show ?thesis unfolding aeq by (rule main)
qed

lemma set_sane_union: "distinct ys \<Longrightarrow> set (sane_union xs ys) = set xs \<union> set ys"
  by (auto simp: sane_union_alt)

lemma build_c_Union:
  assumes fveq: "FV_tra \<alpha> = FV_tra \<beta>"
      and cha: "csim pin_of PP (length (fv_tra \<alpha>)) Ca Ra"
      and chb: "csim pin_of PP (length (fv_tra \<beta>)) Cb Rb"
  shows "csim pin_of PP (length (fv_tra (Union \<alpha> \<beta>)))
           (comp_op_c (\<lambda>k. if k = 1 then Ca else Cb)
              (union_op_c (\<lambda>_. []) (\<lambda>k. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>) Map.empty))
           (comp_op_r (\<lambda>k. if k = 1 then Ra else Rb)
              (union_op_r (\<lambda>_. {}) (\<lambda>k. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>) Map.empty))"
proof -
  let ?fam = "\<lambda>k :: 2. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>"
  have ch: "csim pin_of PP (length (?fam k)) ((\<lambda>k. if k = 1 then Ca else Cb) k)
              ((\<lambda>k. if k = 1 then Ra else Rb) k)" for k
  proof (cases "k = 1")
    case True thus ?thesis using cha by simp
  next
    case False thus ?thesis using chb by simp
  qed
  have nd: "csim rin_of (inP (\<lambda>k. length (?fam k))) (length (?fam 1))
              (union_op_c (\<lambda>_. []) ?fam Map.empty) (union_op_r (\<lambda>_. {}) ?fam Map.empty)"
  proof (rule union_op_c_csim)
    show "\<And>k. A.claimd ((\<lambda>_. []) k) = (\<lambda>_. {}) k" by simp
    show "set (?fam 2) \<subseteq> set (?fam 1)" using fveq by simp
    show "distinct (?fam 1)" by simp
    show "distinct (?fam 2)" by simp
    show "tpure (length (?fam 1)) ((\<lambda>_. []) 1)" by (simp add: tpure_empty)
    show "\<And>m. inP (\<lambda>k. length (?fam k)) m
            \<Longrightarrow> (case m of CrAdv k c \<Rightarrow> tpure (length (?fam k)) c | _ \<Rightarrow> True)"
      by (rule inP_Pex)
  qed
  have main: "csim pin_of PP (length (?fam 1))
                (comp_op_c (\<lambda>k. if k = 1 then Ca else Cb) (union_op_c (\<lambda>_. []) ?fam Map.empty))
                (comp_op_r (\<lambda>k. if k = 1 then Ra else Rb) (union_op_r (\<lambda>_. {}) ?fam Map.empty))"
    by (rule comp_op_c_sim_2[OF ch nd])
  have absb: "sane_union (fv_tra \<alpha>) (fv_tra \<beta>) = fv_tra \<alpha>"
    using fveq by (intro sane_union_absorb) auto
  have fvU: "fv_tra (Union \<alpha> \<beta>) = fv_tra \<alpha>"
    using absb unfolding fv_tra_def by simp
  show ?thesis unfolding fvU using main by simp
qed

lemma build_c_Join:
  assumes cha: "csim pin_of PP (length (fv_tra \<alpha>)) Ca Ra"
      and chb: "csim pin_of PP (length (fv_tra \<beta>)) Cb Rb"
  shows "csim pin_of PP (length (fv_tra (Join \<alpha> \<beta>)))
           (comp_op_c (\<lambda>k. if k = 1 then Ca else Cb)
              (join_op_c (\<lambda>_. []) (\<lambda>k. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>) (\<lambda>_. Map.empty)))
           (comp_op_r (\<lambda>k. if k = 1 then Ra else Rb)
              (join_op_r (\<lambda>_. {}) (\<lambda>k. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>) (\<lambda>_. Map.empty)))"
proof -
  let ?fam = "\<lambda>k :: 2. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>"
  have ch: "csim pin_of PP (length (?fam k)) ((\<lambda>k. if k = 1 then Ca else Cb) k)
              ((\<lambda>k. if k = 1 then Ra else Rb) k)" for k
  proof (cases "k = 1")
    case True thus ?thesis using cha by simp
  next
    case False thus ?thesis using chb by simp
  qed
  have nd: "csim rin_of (inP (\<lambda>k. length (?fam k))) (length (sane_union (?fam 1) (?fam 2)))
              (join_op_c (\<lambda>_. []) ?fam (\<lambda>_. Map.empty))
              (join_op_r (\<lambda>_. {}) ?fam (\<lambda>_. Map.empty))"
  proof (rule join_op_c_csim)
    show "\<And>k. A.claimd ((\<lambda>_. []) k) = (\<lambda>_. {}) k" by simp
    show "distinct (?fam 1)" by simp
    show "distinct (?fam 2)" by simp
    show "tpure (length (?fam 1)) ((\<lambda>_. []) 1)" by (simp add: tpure_empty)
    show "tpure (length (?fam 2)) ((\<lambda>_. []) 2)" by (simp add: tpure_empty)
    show "\<And>m. inP (\<lambda>k. length (?fam k)) m
            \<Longrightarrow> (case m of CrAdv k c \<Rightarrow> tpure (length (?fam k)) c | _ \<Rightarrow> True)"
      by (rule inP_Pex)
  qed
  have main: "csim pin_of PP (length (sane_union (?fam 1) (?fam 2)))
                (comp_op_c (\<lambda>k. if k = 1 then Ca else Cb)
                   (join_op_c (\<lambda>_. []) ?fam (\<lambda>_. Map.empty)))
                (comp_op_r (\<lambda>k. if k = 1 then Ra else Rb)
                   (join_op_r (\<lambda>_. {}) ?fam (\<lambda>_. Map.empty)))"
    by (rule comp_op_c_sim_2[OF ch nd])
  have fvJ: "fv_tra (Join \<alpha> \<beta>) = sane_union (fv_tra \<alpha>) (fv_tra \<beta>)"
    unfolding fv_tra_def by simp
  show ?thesis unfolding fvJ using main by simp
qed

lemma build_c_AntiJoin:
  assumes fvsub: "FV_tra \<beta> \<subseteq> FV_tra \<alpha>"
      and cha: "csim pin_of PP (length (fv_tra \<alpha>)) Ca Ra"
      and chb: "csim pin_of PP (length (fv_tra \<beta>)) Cb Rb"
  shows "csim pin_of PP (length (fv_tra (AntiJoin \<alpha> \<beta>)))
           (comp_op_c (\<lambda>k. if k = 1 then Ca else Cb)
              (if atomic_tra \<beta>
               then antijoin_atom_op_c (\<lambda>_. []) (\<lambda>k. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>) []
                      (\<lambda>_. Map.empty)
               else antijoin_op_c (\<lambda>_. []) (\<lambda>k. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>)
                      (\<lambda>_. Map.empty)))
           (comp_op_r (\<lambda>k. if k = 1 then Ra else Rb)
              (if atomic_tra \<beta>
               then antijoin_atom_op_r (length (fv_tra \<alpha>)) (\<lambda>_. {})
                      (perm_tuple (fv_tra \<alpha>) (fv_tra \<beta>)) {} (\<lambda>_. Map.empty)
               else antijoin_op_r (\<lambda>_. {}) (perm_tuple (fv_tra \<alpha>) (fv_tra \<beta>))
                      (\<lambda>_. Map.empty)))"
proof -
  let ?fam = "\<lambda>k :: 2. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>"
  have ch: "csim pin_of PP (length (?fam k)) ((\<lambda>k. if k = 1 then Ca else Cb) k)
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
    have nd: "csim rin_of (inP (\<lambda>k. length (?fam k))) (length (?fam 1))
                (antijoin_atom_op_c (\<lambda>_. []) ?fam [] (\<lambda>_. Map.empty))
                (antijoin_atom_op_r (length (?fam 1)) (\<lambda>_. {})
                   (perm_tuple (?fam 1) (?fam 2)) (set ([] :: (event_data list \<times> nat) list))
                   (\<lambda>_. Map.empty))"
    proof (rule antijoin_atom_op_c_csim)
      show "\<And>k. A.claimd ((\<lambda>_. []) k) = (\<lambda>_. {}) k" by simp
      show "set (?fam 2) \<subseteq> set (?fam 1)" using fvsub by simp
      show "distinct (?fam 1)" by simp
      show "distinct (?fam 2)" by simp
      show "tpure (length (?fam 1)) ((\<lambda>_. []) 1)" by (simp add: tpure_empty)
      show "finite (dom (((\<lambda>_. Map.empty) :: 2 \<Rightarrow> (tp \<rightharpoonup> event_data list list)) (1::2)))"
        by simp
      show "\<And>m. inP (\<lambda>k. length (?fam k)) m
              \<Longrightarrow> (case m of CrAdv k c \<Rightarrow> tpure (length (?fam k)) c | _ \<Rightarrow> True)"
        by (rule inP_Pex)
    qed
    have main: "csim pin_of PP (length (?fam 1))
                  (comp_op_c (\<lambda>k. if k = 1 then Ca else Cb)
                     (antijoin_atom_op_c (\<lambda>_. []) ?fam [] (\<lambda>_. Map.empty)))
                  (comp_op_r (\<lambda>k. if k = 1 then Ra else Rb)
                     (antijoin_atom_op_r (length (?fam 1)) (\<lambda>_. {})
                        (perm_tuple (?fam 1) (?fam 2)) (set ([] :: (event_data list \<times> nat) list))
                        (\<lambda>_. Map.empty)))"
      by (rule comp_op_c_sim_2[OF ch nd])
    show ?thesis unfolding fvA using main True by simp
  next
    case False
    have nd: "csim rin_of (inP (\<lambda>k. length (?fam k))) (length (?fam 1))
                (antijoin_op_c (\<lambda>_. []) ?fam (\<lambda>_. Map.empty))
                (antijoin_op_r (\<lambda>_. {}) (perm_tuple (?fam 1) (?fam 2)) (\<lambda>_. Map.empty))"
    proof (rule antijoin_op_c_csim)
      show "\<And>k. A.claimd ((\<lambda>_. []) k) = (\<lambda>_. {}) k" by simp
      show "set (?fam 2) \<subseteq> set (?fam 1)" using fvsub by simp
      show "distinct (?fam 1)" by simp
      show "distinct (?fam 2)" by simp
      show "tpure (length (?fam 1)) ((\<lambda>_. []) 1)" by (simp add: tpure_empty)
      show "finite (dom (((\<lambda>_. Map.empty) :: 2 \<Rightarrow> (tp \<rightharpoonup> event_data list list)) (1::2)))"
        by simp
      show "\<And>m. inP (\<lambda>k. length (?fam k)) m
              \<Longrightarrow> (case m of CrAdv k c \<Rightarrow> tpure (length (?fam k)) c | _ \<Rightarrow> True)"
        by (rule inP_Pex)
    qed
    have main: "csim pin_of PP (length (?fam 1))
                  (comp_op_c (\<lambda>k. if k = 1 then Ca else Cb)
                     (antijoin_op_c (\<lambda>_. []) ?fam (\<lambda>_. Map.empty)))
                  (comp_op_r (\<lambda>k. if k = 1 then Ra else Rb)
                     (antijoin_op_r (\<lambda>_. {}) (perm_tuple (?fam 1) (?fam 2)) (\<lambda>_. Map.empty)))"
      by (rule comp_op_c_sim_2[OF ch nd])
    show ?thesis unfolding fvA using main False by simp
  qed
qed

lemma fv_bin_seteq:
  assumes "FV_tra \<alpha> \<subseteq> FV_tra \<beta>"
  shows "set (fv_tra \<beta>) = set (sane_union (fv_tra \<alpha>) (fv_tra \<beta>))"
  using assms by (auto simp: set_sane_union)

lemma build_c_Since:
  assumes fvsub: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>"
      and cha: "csim pin_of PP (length (fv_tra \<alpha>)) Ca Ra"
      and chb: "csim pin_of PP (length (fv_tra \<beta>)) Cb Rb"
  shows "csim pin_of PP (length (fv_tra (Since \<alpha> I \<beta>)))
           (comp_op_c (\<lambda>k. if k = 1 then Ca else Cb)
              (relayout_op_c (fv_tra \<beta>) (fv_tra (Since \<alpha> I \<beta>))
                (since_op_c (fv_tra \<alpha>) (fv_tra \<beta>) I [InfInterval 0 0] [] [] [] [])))
           (comp_op_r (\<lambda>k. if k = 1 then Ra else Rb)
              (relayout_op (perm_tuple (fv_tra \<beta>) (fv_tra (Since \<alpha> I \<beta>)))
                (since_op_r (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (card (FV_tra \<beta>))
                   [InfInterval 0 0] {} {} [] [])))"
proof -
  let ?fam = "\<lambda>k :: 2. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>"
  have ch: "csim pin_of PP (length (?fam k)) ((\<lambda>k. if k = 1 then Ca else Cb) k)
              ((\<lambda>k. if k = 1 then Ra else Rb) k)" for k
  proof (cases "k = 1")
    case True thus ?thesis using cha by simp
  next
    case False thus ?thesis using chb by simp
  qed
  have st: "csim rin_of (inP (\<lambda>k. length (?fam k))) (length (fv_tra \<beta>))
              (since_op_c (fv_tra \<alpha>) (fv_tra \<beta>) I [InfInterval 0 0] [] [] [] [])
              (since_op_r (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (length (fv_tra \<beta>))
                 [InfInterval 0 0] {} {} [] [])"
    by (rule since_op_c_csim[OF A.claimd_Nil A.claimd_Nil fvsub distinct_fv_tra distinct_fv_tra])
  have seteq: "set (fv_tra \<beta>) = set (fv_tra (Since \<alpha> I \<beta>))"
    unfolding fv_tra_def using fvsub by (auto simp: set_sane_union fv_tra_def)
  have rl: "csim rin_of (inP (\<lambda>k. length (?fam k))) (length (fv_tra (Since \<alpha> I \<beta>)))
              (relayout_op_c (fv_tra \<beta>) (fv_tra (Since \<alpha> I \<beta>))
                (since_op_c (fv_tra \<alpha>) (fv_tra \<beta>) I [InfInterval 0 0] [] [] [] []))
              (relayout_op (perm_tuple (fv_tra \<beta>) (fv_tra (Since \<alpha> I \<beta>)))
                (since_op_r (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (length (fv_tra \<beta>))
                   [InfInterval 0 0] {} {} [] []))"
    by (rule relayout_op_c_sim[OF seteq distinct_fv_tra distinct_fv_tra st])
  show ?thesis unfolding card_FV_len by (rule comp_op_c_sim_2[OF ch rl])
qed

lemma build_c_Until:
  assumes fvsub: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>"
      and cha: "csim pin_of PP (length (fv_tra \<alpha>)) Ca Ra"
      and chb: "csim pin_of PP (length (fv_tra \<beta>)) Cb Rb"
  shows "csim pin_of PP (length (fv_tra (Until \<alpha> I \<beta>)))
           (comp_op_c (\<lambda>k. if k = 1 then Ca else Cb)
              (relayout_op_c (fv_tra \<beta>) (fv_tra (Until \<alpha> I \<beta>))
                (until_op_c (fv_tra \<alpha>) (fv_tra \<beta>) I [InfInterval 0 0] [] [] [] [])))
           (comp_op_r (\<lambda>k. if k = 1 then Ra else Rb)
              (relayout_op (perm_tuple (fv_tra \<beta>) (fv_tra (Until \<alpha> I \<beta>)))
                (until_op_r (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (card (FV_tra \<beta>))
                   [InfInterval 0 0] {} {} [] [])))"
proof -
  let ?fam = "\<lambda>k :: 2. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>"
  have ch: "csim pin_of PP (length (?fam k)) ((\<lambda>k. if k = 1 then Ca else Cb) k)
              ((\<lambda>k. if k = 1 then Ra else Rb) k)" for k
  proof (cases "k = 1")
    case True thus ?thesis using cha by simp
  next
    case False thus ?thesis using chb by simp
  qed
  have st: "csim rin_of (inP (\<lambda>k. length (?fam k))) (length (fv_tra \<beta>))
              (until_op_c (fv_tra \<alpha>) (fv_tra \<beta>) I [InfInterval 0 0] [] [] [] [])
              (until_op_r (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (length (fv_tra \<beta>))
                 [InfInterval 0 0] {} {} [] [])"
    by (rule until_op_c_csim[OF A.claimd_Nil A.claimd_Nil fvsub distinct_fv_tra distinct_fv_tra])
  have seteq: "set (fv_tra \<beta>) = set (fv_tra (Until \<alpha> I \<beta>))"
    unfolding fv_tra_def using fvsub by (auto simp: set_sane_union fv_tra_def)
  have rl: "csim rin_of (inP (\<lambda>k. length (?fam k))) (length (fv_tra (Until \<alpha> I \<beta>)))
              (relayout_op_c (fv_tra \<beta>) (fv_tra (Until \<alpha> I \<beta>))
                (until_op_c (fv_tra \<alpha>) (fv_tra \<beta>) I [InfInterval 0 0] [] [] [] []))
              (relayout_op (perm_tuple (fv_tra \<beta>) (fv_tra (Until \<alpha> I \<beta>)))
                (until_op_r (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (length (fv_tra \<beta>))
                   [InfInterval 0 0] {} {} [] []))"
    by (rule relayout_op_c_sim[OF seteq distinct_fv_tra distinct_fv_tra st])
  show ?thesis unfolding card_FV_len by (rule comp_op_c_sim_2[OF ch rl])
qed

lemma build_c_NegT:
  fixes NT :: tra
  assumes fvsub: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>"
      and seteq: "set (fv_tra \<beta>) = set (fv_tra NT)"
      and cha: "csim pin_of PP (length (fv_tra \<alpha>)) Ca Ra"
      and chb: "csim pin_of PP (length (fv_tra \<beta>)) Cb Rb"
  shows "csim pin_of PP (length (fv_tra NT))
           (comp_op_c (\<lambda>k. if k = 1 then Ca else Cb)
              (relayout_op_c (fv_tra \<beta>) (fv_tra NT)
                (neg_op_c mode (fv_tra \<alpha>) (fv_tra \<beta>) I [InfInterval 0 0] [] [] [] [])))
           (comp_op_r (\<lambda>k. if k = 1 then Ra else Rb)
              (relayout_op (perm_tuple (fv_tra \<beta>) (fv_tra NT))
                (neg_op_r mode (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (card (FV_tra \<beta>))
                   [InfInterval 0 0] {} {} [] [])))"
proof -
  let ?fam = "\<lambda>k :: 2. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>"
  have ch: "csim pin_of PP (length (?fam k)) ((\<lambda>k. if k = 1 then Ca else Cb) k)
              ((\<lambda>k. if k = 1 then Ra else Rb) k)" for k
  proof (cases "k = 1")
    case True thus ?thesis using cha by simp
  next
    case False thus ?thesis using chb by simp
  qed
  have st: "csim rin_of (inP (\<lambda>k. length (?fam k))) (length (fv_tra \<beta>))
              (neg_op_c mode (fv_tra \<alpha>) (fv_tra \<beta>) I [InfInterval 0 0] [] [] [] [])
              (neg_op_r mode (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (length (fv_tra \<beta>))
                 [InfInterval 0 0] {} {} [] [])"
    by (rule neg_op_c_csim[OF A.claimd_Nil A.claimd_Nil fvsub distinct_fv_tra distinct_fv_tra])
  have rl: "csim rin_of (inP (\<lambda>k. length (?fam k))) (length (fv_tra NT))
              (relayout_op_c (fv_tra \<beta>) (fv_tra NT)
                (neg_op_c mode (fv_tra \<alpha>) (fv_tra \<beta>) I [InfInterval 0 0] [] [] [] []))
              (relayout_op (perm_tuple (fv_tra \<beta>) (fv_tra NT))
                (neg_op_r mode (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (length (fv_tra \<beta>))
                   [InfInterval 0 0] {} {} [] []))"
    by (rule relayout_op_c_sim[OF seteq distinct_fv_tra distinct_fv_tra st])
  show ?thesis unfolding card_FV_len by (rule comp_op_c_sim_2[OF ch rl])
qed

lemma build_c_NegAtomT:
  fixes NT :: tra
  assumes fvsub: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>"
      and seteq: "set (fv_tra \<beta>) = set (fv_tra NT)"
      and cha: "csim pin_of PP (length (fv_tra \<alpha>)) Ca Ra"
      and chb: "csim pin_of PP (length (fv_tra \<beta>)) Cb Rb"
  shows "csim pin_of PP (length (fv_tra NT))
           (comp_op_c (\<lambda>k. if k = 1 then Ca else Cb)
              (relayout_op_c (fv_tra \<beta>) (fv_tra NT)
                (neg_atom_op_c mode (fv_tra \<alpha>) (fv_tra \<beta>) I [InfInterval 0 0] [] [] [] [])))
           (comp_op_r (\<lambda>k. if k = 1 then Ra else Rb)
              (relayout_op (perm_tuple (fv_tra \<beta>) (fv_tra NT))
                (neg_atom_op_r mode (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (card (FV_tra \<beta>))
                   [InfInterval 0 0] {} {} [] [])))"
proof -
  let ?fam = "\<lambda>k :: 2. if k = 1 then fv_tra \<alpha> else fv_tra \<beta>"
  have ch: "csim pin_of PP (length (?fam k)) ((\<lambda>k. if k = 1 then Ca else Cb) k)
              ((\<lambda>k. if k = 1 then Ra else Rb) k)" for k
  proof (cases "k = 1")
    case True thus ?thesis using cha by simp
  next
    case False thus ?thesis using chb by simp
  qed
  have st: "csim rin_of (inP (\<lambda>k. length (?fam k))) (length (fv_tra \<beta>))
              (neg_atom_op_c mode (fv_tra \<alpha>) (fv_tra \<beta>) I [InfInterval 0 0] [] [] [] [])
              (neg_atom_op_r mode (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (length (fv_tra \<beta>))
                 [InfInterval 0 0] {} {} [] [])"
    by (rule neg_atom_op_c_csim[OF A.claimd_Nil A.claimd_Nil fvsub
          distinct_fv_tra distinct_fv_tra])
  have rl: "csim rin_of (inP (\<lambda>k. length (?fam k))) (length (fv_tra NT))
              (relayout_op_c (fv_tra \<beta>) (fv_tra NT)
                (neg_atom_op_c mode (fv_tra \<alpha>) (fv_tra \<beta>) I [InfInterval 0 0] [] [] [] []))
              (relayout_op (perm_tuple (fv_tra \<beta>) (fv_tra NT))
                (neg_atom_op_r mode (perm_tuple (fv_tra \<beta>) (fv_tra \<alpha>)) I (length (fv_tra \<beta>))
                   [InfInterval 0 0] {} {} [] []))"
    by (rule relayout_op_c_sim[OF seteq distinct_fv_tra distinct_fv_tra st])
  show ?thesis unfolding card_FV_len by (rule comp_op_c_sim_2[OF ch rl])
qed

subsection \<open>The network simulation\<close>

theorem build_c_csim:
  "wf_tra \<phi> \<Longrightarrow> csim pin_of PP (length (fv_tra \<phi>)) (build_c \<phi>) (build_r \<phi>)"
proof (induct \<phi>)
  case (Pred p ts)
  have wf: "\<forall>tm \<in> set ts. Formula.is_Const tm \<or> Formula.is_Var tm" using Pred by simp
  show ?case unfolding build_c.simps build_r.simps
    by (rule pred_op_c_csim[OF A.claimd_Nil wf])
next
  case (ExtendEq \<alpha> x t)
  have sub: "set (fv_tra \<alpha>) \<subseteq> set (fv_tra (ExtendEq \<alpha> x t))"
    unfolding fv_tra_def by (auto simp: set_sane_union)
  show ?case unfolding build_c.simps build_r.simps
    by (rule build_c_ExtendEq[OF sub ExtendEq.hyps]) (use ExtendEq.prems in simp)
next
  case (FilterEq \<alpha> neg t1 t2)
  have wft1: "Formula.fv_trm t1 \<subseteq> FV_tra \<alpha>" and wft2: "Formula.fv_trm t2 \<subseteq> FV_tra \<alpha>"
    using FilterEq.prems by auto
  show ?case unfolding build_c.simps build_r.simps
    by (rule build_c_FilterEq[OF wft1 wft2 FilterEq.hyps]) (use FilterEq.prems in simp)
next
  case (Equality t1 t2)
  show ?case unfolding build_c.simps build_r.simps by (rule equality_op_c_csim)
next
  case (Union \<alpha> \<beta>)
  show ?case unfolding build_c.simps build_r.simps
    by (rule build_c_Union[OF _ Union.hyps(1) Union.hyps(2)])
       (use Union.prems in auto)
next
  case (Join \<alpha> \<beta>)
  show ?case unfolding build_c.simps build_r.simps
    by (rule build_c_Join[OF Join.hyps(1) Join.hyps(2)]) (use Join.prems in auto)
next
  case (AntiJoin \<alpha> \<beta>)
  show ?case unfolding build_c.simps build_r.simps
    by (rule build_c_AntiJoin[OF _ AntiJoin.hyps(1) AntiJoin.hyps(2)])
       (use AntiJoin.prems in auto)
next
  case (Exists \<alpha>)
  show ?case unfolding build_c.simps build_r.simps
    by (rule build_c_Exists[OF Exists.hyps]) (use Exists.prems in simp)
next
  case (Next I \<beta>)
  show ?case unfolding build_c.simps build_r.simps
    by (rule build_c_Next[OF Next.hyps]) (use Next.prems in simp)
next
  case (Prev I \<beta>)
  show ?case unfolding build_c.simps build_r.simps
    by (rule build_c_Prev[OF Prev.hyps]) (use Prev.prems in simp)
next
  case (Since \<alpha> I \<beta>)
  show ?case unfolding build_c.simps build_r.simps
    by (rule build_c_Since[OF _ Since.hyps(1) Since.hyps(2)]) (use Since.prems in auto)
next
  case (Until \<alpha> I \<beta>)
  show ?case unfolding build_c.simps build_r.simps
    by (rule build_c_Until[OF _ Until.hyps(1) Until.hyps(2)]) (use Until.prems in auto)
next
  case (NegSince \<alpha> I \<beta>)
  have fvsub: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>" using NegSince.prems by simp
  have seteq: "set (fv_tra \<beta>) = set (fv_tra (NegSince \<alpha> I \<beta>))"
    unfolding fv_tra_def using fvsub by (auto simp: set_sane_union fv_tra_def)
  have cha: "csim pin_of PP (length (fv_tra \<alpha>)) (build_c \<alpha>) (build_r \<alpha>)"
    using NegSince.hyps(1) NegSince.prems by simp
  have chb: "csim pin_of PP (length (fv_tra \<beta>)) (build_c \<beta>) (build_r \<beta>)"
    using NegSince.hyps(2) NegSince.prems by simp
  show ?case
  proof (cases "atomic_tra \<alpha>")
    case True
    show ?thesis unfolding build_c.simps build_r.simps negsince_atom_op_r_def
      using build_c_NegAtomT[OF fvsub seteq cha chb] True by simp
  next
    case False
    show ?thesis unfolding build_c.simps build_r.simps negsince_op_r_def
      using build_c_NegT[OF fvsub seteq cha chb] False by simp
  qed
next
  case (NegUntil \<alpha> I \<beta>)
  have fvsub: "FV_tra \<alpha> \<subseteq> FV_tra \<beta>" using NegUntil.prems by simp
  have seteq: "set (fv_tra \<beta>) = set (fv_tra (NegUntil \<alpha> I \<beta>))"
    unfolding fv_tra_def using fvsub by (auto simp: set_sane_union fv_tra_def)
  have cha: "csim pin_of PP (length (fv_tra \<alpha>)) (build_c \<alpha>) (build_r \<alpha>)"
    using NegUntil.hyps(1) NegUntil.prems by simp
  have chb: "csim pin_of PP (length (fv_tra \<beta>)) (build_c \<beta>) (build_r \<beta>)"
    using NegUntil.hyps(2) NegUntil.prems by simp
  show ?case
  proof (cases "atomic_tra \<alpha>")
    case True
    show ?thesis unfolding build_c.simps build_r.simps neguntil_atom_op_r_def
      using build_c_NegAtomT[OF fvsub seteq cha chb] True by simp
  next
    case False
    show ?thesis unfolding build_c.simps build_r.simps neguntil_op_r_def
      using build_c_NegT[OF fvsub seteq cha chb] False by simp
  qed
qed

subsection \<open>End-to-end correctness of the executable network\<close>

text \<open>Composing the simulation with the reference capstones: running the CLAIM network on any
  finite token list whose erasure drives the empty trace to @{term \<pi>} emits exactly the semantic
  verdict set at @{term \<pi>}, every emitted verdict is true of every complete trace the input
  embeds into, and every true verdict whose @{const RSS} condition holds is emitted.  The
  network's state is claims end to end, its messages are finite, and no hypothesis mentions the
  monitor beyond well-formedness of the formula.\<close>

lemma CoVal_erase_mem: "routput.Val i v \<in> rout_of ` set out \<longleftrightarrow> CoVal i v \<in> set out"
proof
  assume "routput.Val i v \<in> rout_of ` set out"
  then obtain y where yin: "y \<in> set out" and ye: "rout_of y = routput.Val i v" by auto
  have "y = CoVal i v" using ye by (cases y) auto
  thus "CoVal i v \<in> set out" using yin by simp
next
  assume "CoVal i v \<in> set out"
  thus "routput.Val i v \<in> rout_of ` set out" by force
qed

corollary monitor_correct_build_c:
  assumes wf:  "wf_tra \<phi>"
      and leg: "extend_rts (map pin_of ms) rempty = Some \<pi>"
      and run: "steps (build_c \<phi>) ms = (out, M')"
  shows "{(v, i). CoVal i v \<in> set out} = rverdicts (RSS \<pi>) \<pi> \<phi>"
proof -
  obtain outr Mr where runr: "steps (build_r \<phi>) (map pin_of ms) = (outr, Mr)" by fastforce
  have sim: "csim pin_of (\<lambda>_. True) (length (fv_tra \<phi>)) (build_c \<phi>) (build_r \<phi>)"
    by (rule build_c_csim[OF wf])
  have er: "map rout_of out = outr"
    using csimD_out[OF sim, of ms] run runr by simp
  have vs: "{(v, i). CoVal i v \<in> set out} = {(v, i). routput.Val i v \<in> set outr}"
    unfolding er[symmetric] by (auto simp: CoVal_erase_mem)
  show ?thesis unfolding vs by (rule monitor_correct_build_r[OF wf leg runr])
qed

corollary monitor_sound_wrt_trace_build_c:
  assumes wf:  "wf_tra \<phi>"
      and leg: "extend_rts (map pin_of ms) rempty = Some \<pi>"
      and run: "steps (build_c \<phi>) ms = (out, M')"
      and emb: "rembed \<pi> \<sigma>"
      and o:   "CoVal i t \<in> set out"
      and v:   "\<forall>p < length (fv_tra \<phi>). v ! (fv_tra \<phi> ! p) = t ! p"
  shows "ooosat \<sigma> v i \<phi>"
proof -
  obtain outr Mr where runr: "steps (build_r \<phi>) (map pin_of ms) = (outr, Mr)" by fastforce
  have sim: "csim pin_of (\<lambda>_. True) (length (fv_tra \<phi>)) (build_c \<phi>) (build_r \<phi>)"
    by (rule build_c_csim[OF wf])
  have er: "map rout_of out = outr"
    using csimD_out[OF sim, of ms] run runr by simp
  have o': "routput.Val i t \<in> set outr"
    unfolding er[symmetric] using o by (simp add: CoVal_erase_mem)
  show ?thesis by (rule monitor_sound_wrt_trace_build_r[OF wf leg runr emb o' v])
qed

corollary monitor_complete_wrt_trace_build_c:
  assumes wf:  "wf_tra \<phi>"
      and leg: "extend_rts (map pin_of ms) rempty = Some \<pi>"
      and run: "steps (build_c \<phi>) ms = (out, M')"
      and emb: "rembed \<pi> \<sigma>"
      and cov: "(\<lambda>x. Some (v ! x), i) \<in> RSS \<pi> \<phi>"
      and sat: "ooosat \<sigma> v i \<phi>"
  shows "CoVal i (map (\<lambda>x. v ! x) (fv_tra \<phi>)) \<in> set out"
proof -
  obtain outr Mr where runr: "steps (build_r \<phi>) (map pin_of ms) = (outr, Mr)" by fastforce
  have sim: "csim pin_of (\<lambda>_. True) (length (fv_tra \<phi>)) (build_c \<phi>) (build_r \<phi>)"
    by (rule build_c_csim[OF wf])
  have er: "map rout_of out = outr"
    using csimD_out[OF sim, of ms] run runr by simp
  have "routput.Val i (map (\<lambda>x. v ! x) (fv_tra \<phi>)) \<in> set outr"
    by (rule monitor_complete_wrt_trace_build_r[OF wf leg runr emb cov sat])
  thus ?thesis unfolding er[symmetric] by (simp add: CoVal_erase_mem)
qed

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

export_code
  build_c
  nat_of_integer integer_of_nat
  EInt EFloat EString
  Formula.Var Formula.Const
  CVal CAdv CTS CoVal CoAdv
  step steps
  in OCaml module_name TimelyMonClaim file_prefix "timelymon_claim"

end
