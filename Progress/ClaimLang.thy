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

text \<open>The core: if the projected cell accepts the projected tuple and the bound column covers
  everything, then the full cell accepts the full tuple, whatever sits in the bound column.\<close>

lemma cell_match_cyl:
  assumes m: "cell_match (cyl_proj xs g) (cyl_proj xs t)"
      and cov: "cell_covers0 xs g"
      and lg: "length xs = length g" and lt: "length xs = length t"
      and d: "distinct xs"
  shows "cell_match g t"
proof -
  have len: "length g = length t" using lg lt by simp
  have step: "t ! q \<in> cdenot (g ! q)" if q: "q < length t" for q
  proof (cases "xs ! q = 0")
    case True
    hence "csel_univ (g ! q)" using cov q lt unfolding cell_covers0_def by simp
    thus ?thesis using csel_univ_UNIV by simp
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
