theory ClaimInterface
  imports ClaimLang
begin

section \<open>What a settledness language has to supply\<close>

text \<open>The claim algebra is already parametric.  @{locale selector} asks only for a complement and
  an intersection with finite witnesses, and gives back @{const selector.claimd},
  @{const selector.claim_union}, @{const selector.claim_inter}, @{const selector.claim_minus},
  @{const cbound} and their correctness.  The OPERATORS need more than that, and that extra was
  written concretely at @{typ asel}, so a new settledness language could only be had by adapting
  the development rather than by instantiating it.

  This theory writes the extra down, in three tiers that follow the operators' actual
  dependencies, so that a language is only obliged to supply what the fragment it is used with
  actually needs.

    \<^item> @{text settled_core} asks for emptiness, a singleton, and the preimage under a predicate's
      argument terms.  It carries @{const Pred}, @{const Equality}, @{const Prev}, @{const Next}
      and @{const FilterEq}.
    \<^item> @{text settled_relo} adds relocation between two variable lists, which is what the
      operators with two layouts need: @{const Union}, @{const Join}, @{const AntiJoin},
      @{const ExtendEq} and the four temporal operators.
    \<^item> @{text settled_full} adds the bounded universal projection, needed by @{const Exists}
      alone.  It is the hardest of the obligations, and a fragment without @{const Exists} never
      has to discharge it.

  Everything the stations phrase over tuple claims is DERIVED at the tier where it becomes
  available: arity purity, membership in a claim, point claims and the cover test in the core,
  relocation of a whole claim one tier up.  The concrete @{typ asel} layer is exhibited as an
  instance of the top tier, so the interface is machine-checked to be sufficient rather than
  merely plausible.\<close>

subsection \<open>Tier one: the core\<close>

locale settled_core = selector sdenot scompl sinter
  for sdenot :: "'s \<Rightarrow> event_data list set"
    and scompl :: "'s \<Rightarrow> 's list"
    and sinter :: "'s \<Rightarrow> 's \<Rightarrow> 's list" +
  fixes sempty :: "'s \<Rightarrow> bool"
    and spoint :: "event_data list \<Rightarrow> 's"
    and sarity :: "nat \<Rightarrow> 's"
    and spre :: "nat list \<Rightarrow> Formula.trm list \<Rightarrow> 's \<Rightarrow> 's list"
  assumes sempty_correct: "sempty s \<longleftrightarrow> sdenot s = {}"
      and spoint_correct: "sdenot (spoint v) = {v}"
      and sarity_correct: "sdenot (sarity L) = {t. length t = L}"
      and spre_arity: "s' \<in> set (spre xs ts s) \<Longrightarrow> t \<in> sdenot s' \<Longrightarrow> length t = length xs"
      and spre_correct:
        "\<forall>tm \<in> set ts. Formula.is_Const tm \<or> Formula.is_Var tm \<Longrightarrow>
         (\<And>x. Formula.Var x \<in> set ts \<Longrightarrow> x \<in> set xs) \<Longrightarrow>
         distinct xs \<Longrightarrow> length t = length xs \<Longrightarrow>
         (\<exists>s' \<in> set (spre xs ts s). t \<in> sdenot s')
           \<longleftrightarrow> tsubst xs ts t \<in> sdenot s"
begin

subsection \<open>Arity purity\<close>

definition tpure :: "nat \<Rightarrow> ('s \<times> region) list \<Rightarrow> bool" where
  "tpure L c \<longleftrightarrow> (\<forall>(t, i) \<in> claimd c. length t = L)"

lemma tpure_empty [simp]: "tpure L []"
  by (simp add: tpure_def)

lemma tpure_union: "tpure L c \<Longrightarrow> tpure L d \<Longrightarrow> tpure L (claim_union c d)"
  by (auto simp: tpure_def claim_union_correct)

lemma tpure_inter1: "tpure L c \<Longrightarrow> tpure L (claim_inter c d)"
  by (auto simp: tpure_def claim_inter_correct)

lemma tpure_minus: "tpure L c \<Longrightarrow> bclaim N c \<Longrightarrow> tpure L (claim_minus N c d)"
  by (auto simp: tpure_def claim_minus_correct)

lemma claimd_bclaim_lt:
  assumes "bclaim N c" and "(t, i) \<in> claimd c"
  shows "i < N"
  using assms unfolding bclaim_def claimd_def by fastforce

lemma bclaim_union: "bclaim N c \<Longrightarrow> bclaim N d \<Longrightarrow> bclaim N (claim_union c d)"
  by (auto simp: bclaim_def claim_union_def)

subsection \<open>Membership and a top, both derived\<close>

text \<open>Neither membership nor a top element has to be supplied.  A singleton meets a selector
  exactly when their intersection is inhabited, and a singleton together with its complement
  already covers the whole tuple space.\<close>

definition smem :: "event_data list \<Rightarrow> 's \<Rightarrow> bool" where
  "smem t s \<longleftrightarrow> (\<exists>s' \<in> set (sinter (spoint t) s). \<not> sempty s')"

lemma smem_correct: "smem t s \<longleftrightarrow> t \<in> sdenot s"
proof -
  have U: "(\<Union>s' \<in> set (sinter (spoint t) s). sdenot s') = {t} \<inter> sdenot s"
    using sinter_correct[of "spoint t" s] by (simp add: spoint_correct)
  show ?thesis
  proof
    assume "smem t s"
    then obtain s' where s': "s' \<in> set (sinter (spoint t) s)" and ne: "\<not> sempty s'"
      unfolding smem_def by blast
    have "sdenot s' \<noteq> {}" using ne sempty_correct by simp
    then obtain x where "x \<in> sdenot s'" by blast
    hence "x \<in> {t} \<inter> sdenot s" using U s' by blast
    thus "t \<in> sdenot s" by auto
  next
    assume ts: "t \<in> sdenot s"
    hence "t \<in> (\<Union>s' \<in> set (sinter (spoint t) s). sdenot s')" using U by simp
    then obtain s' where s': "s' \<in> set (sinter (spoint t) s)" and ts': "t \<in> sdenot s'"
      by blast
    have "\<not> sempty s'" using ts' sempty_correct by auto
    thus "smem t s" unfolding smem_def using s' by blast
  qed
qed

definition sfulls :: "'s list" where
  "sfulls = spoint [] # scompl (spoint [])"

lemma sfulls_correct: "(\<Union>s \<in> set sfulls. sdenot s) = UNIV"
proof -
  have "(\<Union>s \<in> set (scompl (spoint [])). sdenot s) = - sdenot (spoint [])"
    using scompl_correct[of "spoint []"] by simp
  hence "(\<Union>s \<in> set (scompl (spoint [])). sdenot s) = - {[]}"
    by (simp add: spoint_correct)
  thus ?thesis unfolding sfulls_def by (simp add: spoint_correct)
qed

subsection \<open>Membership in a claim\<close>

definition claim_mem :: "event_data list \<Rightarrow> nat \<Rightarrow> ('s \<times> region) list \<Rightarrow> bool" where
  "claim_mem t i c \<longleftrightarrow> (\<exists>p \<in> set c. smem t (fst p) \<and> region_mem (snd p) i)"

lemma claim_mem_correct: "claim_mem t i c \<longleftrightarrow> (t, i) \<in> claimd c"
  by (auto simp: claim_mem_def claimd_def smem_correct region_mem_correct)

subsection \<open>Point claims: what a value message contributes\<close>

definition claim_points :: "nat \<Rightarrow> event_data list list \<Rightarrow> ('s \<times> region) list" where
  "claim_points i vs = map (\<lambda>v. (spoint v, Region 0 [(i, i)])) vs"

lemma claimd_claim_points: "claimd (claim_points i vs) = {(v, i) | v. v \<in> set vs}"
  by (auto simp: claim_points_def claimd_def spoint_correct)

lemma tpure_claim_points:
  "\<forall>v \<in> set vs. length v = L \<Longrightarrow> tpure L (claim_points i vs)"
  by (auto simp: tpure_def claimd_claim_points)

subsection \<open>The cover test\<close>

text \<open>A list of selectors covers the whole tuple space exactly when intersecting all their
  complements leaves nothing, which the algebra computes and \<open>sempty\<close> decides.\<close>

definition sels_inter :: "'s list \<Rightarrow> 's list \<Rightarrow> 's list" where
  "sels_inter as bs = concat (map (\<lambda>a. concat (map (sinter a) bs)) as)"

lemma sels_inter_correct:
  "(\<Union>s \<in> set (sels_inter as bs). sdenot s)
     = (\<Union>s \<in> set as. sdenot s) \<inter> (\<Union>s \<in> set bs. sdenot s)"
  unfolding sels_inter_def using sinter_correct by auto

definition sels_cover :: "'s list \<Rightarrow> bool" where
  "sels_cover ss \<longleftrightarrow>
     (\<forall>s' \<in> set (fold (\<lambda>a acc. sels_inter (scompl a) acc) ss sfulls). sempty s')"

lemma sels_cover_fold:
  "(\<Union>s \<in> set (fold (\<lambda>a acc. sels_inter (scompl a) acc) ss acc0). sdenot s)
     = (\<Union>s \<in> set acc0. sdenot s) - (\<Union>s \<in> set ss. sdenot s)"
proof (induct ss arbitrary: acc0)
  case Nil thus ?case by simp
next
  case (Cons a ss)
  have "(\<Union>s \<in> set (sels_inter (scompl a) acc0). sdenot s)
          = (\<Union>s \<in> set acc0. sdenot s) - sdenot a"
    unfolding sels_inter_correct using scompl_correct[of a] by auto
  thus ?case using Cons[of "sels_inter (scompl a) acc0"] by auto
qed

lemma sels_cover_correct: "sels_cover ss \<longleftrightarrow> (\<Union>s \<in> set ss. sdenot s) = UNIV"
proof -
  have "(\<Union>s \<in> set (fold (\<lambda>a acc. sels_inter (scompl a) acc) ss sfulls). sdenot s)
          = UNIV - (\<Union>s \<in> set ss. sdenot s)"
    using sels_cover_fold[of ss sfulls] by (simp add: sfulls_correct)
  thus ?thesis unfolding sels_cover_def using sempty_correct by auto
qed
end

subsection \<open>Tier two: relocation between layouts\<close>

locale settled_relo = settled_core sdenot scompl sinter sempty spoint sarity spre
  for sdenot :: "'s \<Rightarrow> event_data list set"
    and scompl :: "'s \<Rightarrow> 's list"
    and sinter :: "'s \<Rightarrow> 's \<Rightarrow> 's list"
    and sempty :: "'s \<Rightarrow> bool"
    and spoint :: "event_data list \<Rightarrow> 's"
    and sarity :: "nat \<Rightarrow> 's"
    and spre :: "nat list \<Rightarrow> Formula.trm list \<Rightarrow> 's \<Rightarrow> 's list" +
  fixes srelo :: "nat list \<Rightarrow> nat list \<Rightarrow> 's \<Rightarrow> 's list"
  assumes srelo_arity: "s' \<in> set (srelo xs zs s) \<Longrightarrow> t \<in> sdenot s' \<Longrightarrow> length t = length zs"
      and srelo_correct:
        "set xs \<subseteq> set zs \<Longrightarrow> distinct xs \<Longrightarrow> distinct zs \<Longrightarrow> length t = length zs \<Longrightarrow>
         (\<exists>s' \<in> set (srelo xs zs s). t \<in> sdenot s')
           \<longleftrightarrow> map (\<lambda>x. t ! index zs x) xs \<in> sdenot s"
begin

subsection \<open>Relocation of a claim between layouts\<close>

definition claim_relo :: "nat list \<Rightarrow> nat list \<Rightarrow> ('s \<times> region) list \<Rightarrow> ('s \<times> region) list" where
  "claim_relo xs zs c = concat (map (\<lambda>p. map (\<lambda>a. (a, snd p)) (srelo xs zs (fst p))) c)"

lemma claim_relo_claimd_idx:
  assumes sub: "set xs \<subseteq> set zs" and dx: "distinct xs" and dz: "distinct zs"
  shows "claimd (claim_relo xs zs c)
           = {(t, i). length t = length zs \<and> (map (\<lambda>x. t ! index zs x) xs, i) \<in> claimd c}"
proof (intro set_eqI iffI)
  fix y :: "event_data list \<times> nat"
  assume "y \<in> claimd (claim_relo xs zs c)"
  then obtain t i p s' where ye: "y = (t, i)" and p: "p \<in> set c"
    and s': "s' \<in> set (srelo xs zs (fst p))" and ts: "t \<in> sdenot s'"
    and ir: "i \<in> rdenot (snd p)"
    unfolding claim_relo_def claimd_def by auto
  have lt: "length t = length zs" by (rule srelo_arity[OF s' ts])
  have "map (\<lambda>x. t ! index zs x) xs \<in> sdenot (fst p)"
    using srelo_correct[OF sub dx dz lt] s' ts by blast
  thus "y \<in> {(t, i). length t = length zs \<and> (map (\<lambda>x. t ! index zs x) xs, i) \<in> claimd c}"
    unfolding ye using lt p ir by (auto simp: claimd_def)
next
  fix y :: "event_data list \<times> nat"
  assume "y \<in> {(t, i). length t = length zs \<and> (map (\<lambda>x. t ! index zs x) xs, i) \<in> claimd c}"
  then obtain t i where ye: "y = (t, i)" and lt: "length t = length zs"
    and mem: "(map (\<lambda>x. t ! index zs x) xs, i) \<in> claimd c" by auto
  from mem obtain p where p: "p \<in> set c"
    and ps: "map (\<lambda>x. t ! index zs x) xs \<in> sdenot (fst p)" and ir: "i \<in> rdenot (snd p)"
    unfolding claimd_def by auto
  obtain s' where s': "s' \<in> set (srelo xs zs (fst p))" and ts: "t \<in> sdenot s'"
    using srelo_correct[OF sub dx dz lt] ps by blast
  show "y \<in> claimd (claim_relo xs zs c)"
    unfolding ye claim_relo_def claimd_def using p s' ts ir by auto
qed

text \<open>The stations phrase relocation with @{const perm_tuple}, so that is the form the
  interface exports; the indexed form above is what the law is proved in.\<close>

lemma claim_relo_claimd:
  assumes sub: "set xs \<subseteq> set zs" and dx: "distinct xs" and dz: "distinct zs"
  shows "claimd (claim_relo xs zs c)
           = {(t, i). length t = length zs \<and> (perm_tuple zs xs t, i) \<in> claimd c}"
proof -
  have pt: "perm_tuple zs xs t = map (\<lambda>x. t ! index zs x) xs" for t
    by (simp add: perm_tuple_def comp_def)
  show ?thesis unfolding claim_relo_claimd_idx[OF sub dx dz] pt ..
qed

lemma tpure_claim_relo: "tpure (length zs) (claim_relo xs zs c)"
  unfolding tpure_def claim_relo_def claimd_def using srelo_arity by auto

lemma bclaim_relo: "bclaim N c \<Longrightarrow> bclaim N (claim_relo xs zs c)"
  by (auto simp: bclaim_def claim_relo_def)

end

subsection \<open>Tier three: the bounded universal projection\<close>

locale settled_full = settled_relo sdenot scompl sinter sempty spoint sarity spre srelo
  for sdenot :: "'s \<Rightarrow> event_data list set"
    and scompl :: "'s \<Rightarrow> 's list"
    and sinter :: "'s \<Rightarrow> 's \<Rightarrow> 's list"
    and sempty :: "'s \<Rightarrow> bool"
    and spoint :: "event_data list \<Rightarrow> 's"
    and sarity :: "nat \<Rightarrow> 's"
    and spre :: "nat list \<Rightarrow> Formula.trm list \<Rightarrow> 's \<Rightarrow> 's list"
    and srelo :: "nat list \<Rightarrow> nat list \<Rightarrow> 's \<Rightarrow> 's list" +
  fixes scyl :: "nat \<Rightarrow> nat list \<Rightarrow> ('s \<times> region) list \<Rightarrow> ('s \<times> region) list"
  assumes scyl_correct:
        "distinct xs \<Longrightarrow>
         claimd (scyl N xs c)
           = {(u, i). length u = length (nz_cols xs) \<and> i < N \<and>
                (\<forall>t. length t = length xs \<and> cyl_proj xs t = u \<longrightarrow> (t, i) \<in> claimd c)}"
      and scyl_bounded: "bclaim N (scyl N xs c)"
begin

text \<open>The projection needs a SECOND law, and only this operation does.  Its denotation is
  confined to @{term "{0 ..< N}"} by @{thm [source] scyl_correct}, but the stations take the
  delta of two projections, and the difference is only correct against a SYNTACTIC bound on the
  regions.  A projection that computed the right set with an unbounded region would pass the
  first law and break the operators.\<close>

lemma tpure_scyl:
  assumes d: "distinct xs"
  shows "tpure (length (nz_cols xs)) (scyl N xs c)"
  unfolding tpure_def scyl_correct[OF d] by auto

end

section \<open>The tuple selectors are an instance of the top tier\<close>

text \<open>Discharging the nine remaining laws at @{typ asel} is exactly nine correctness lemmas the development
  already proves, which is the point: the interface is the interface the operators were already
  using, now named and graded.\<close>

lemma adenot_point: "adenot (ACell (map CIs v)) = {v}"
  by (auto simp: cell_match_CIs)

interpretation TA: settled_full
  adenot asel_compl asel_inter
  asel_empty "\<lambda>v. ACell (map CIs v)" "\<lambda>L. ACell (any_cell L)"
  asel_pre asel_relo acyl_exact
proof
  show "\<And>s. asel_empty s = (adenot s = {})" by (rule asel_empty_correct)
  show "\<And>v. adenot (ACell (map CIs v)) = {v}" by (rule adenot_point)
  show "\<And>L. adenot (ACell (any_cell L)) = {t. length t = L}"
    by (auto simp: cell_match_def)
  show "\<And>a' xs ts a t. a' \<in> set (asel_pre xs ts a) \<Longrightarrow> t \<in> adenot a'
          \<Longrightarrow> length t = length xs"
    by (rule asel_pre_arity)
  show "\<And>ts xs t a. \<forall>tm \<in> set ts. Formula.is_Const tm \<or> Formula.is_Var tm
          \<Longrightarrow> (\<And>x. Formula.Var x \<in> set ts \<Longrightarrow> x \<in> set xs)
          \<Longrightarrow> distinct xs \<Longrightarrow> length t = length xs
          \<Longrightarrow> (\<exists>a' \<in> set (asel_pre xs ts a). t \<in> adenot a')
              = (tsubst xs ts t \<in> adenot a)"
    by (rule asel_pre_correct)
  show "\<And>a' xs zs a t. a' \<in> set (asel_relo xs zs a) \<Longrightarrow> t \<in> adenot a'
          \<Longrightarrow> length t = length zs"
    by (rule asel_relo_arity)
  show "\<And>xs zs t a. set xs \<subseteq> set zs \<Longrightarrow> distinct xs \<Longrightarrow> distinct zs
          \<Longrightarrow> length t = length zs
          \<Longrightarrow> (\<exists>a' \<in> set (asel_relo xs zs a). t \<in> adenot a')
              = (map (\<lambda>x. t ! index zs x) xs \<in> adenot a)"
    by (rule asel_relo_correct)
  show "\<And>xs N c. distinct xs \<Longrightarrow> A.claimd (acyl_exact N xs c)
          = {(u, i). length u = length (nz_cols xs) \<and> i < N \<and>
               (\<forall>t. length t = length xs \<and> cyl_proj xs t = u \<longrightarrow> (t, i) \<in> A.claimd c)}"
    by (rule claimd_acyl_exact)
  show "\<And>N xs c. bclaim N (acyl_exact N xs c)" by (rule bclaim_acyl_exact)
qed

subsection \<open>The instance's derived notions ARE the ones the stations use\<close>

text \<open>This is what makes the interface more than a plausible wish list.  Every tuple-level notion
  the fifteen stations are stated over coincides, definitionally, with the one the locale derives
  from the eleven laws.  So a language that discharges those laws supplies exactly the vocabulary
  the stations already speak, and nothing further is hiding in @{typ asel}.\<close>

lemma TA_tpure: "TA.tpure = tpure"
  by (rule ext)+ (simp add: TA.tpure_def tpure_def)

lemma TA_claim_mem: "TA.claim_mem = claim_mem"
  by (rule ext)+ (simp add: TA.claim_mem_correct claim_mem_correct)

lemma TA_claim_relo: "TA.claim_relo = claim_relo"
  by (rule ext)+ (simp add: TA.claim_relo_def claim_relo_def)

lemma TA_claim_points:
  "TA.claim_points i us = map (\<lambda>u. (ACell (map CIs u), Region 0 [(i, i)])) us"
  by (simp add: TA.claim_points_def)

section \<open>Recipe: making an instance executable, and checking it\<close>

text \<open>Discharging the laws makes an instance CORRECT; it does not yet make it RUN.  Definitions
  made inside a locale that carries assumptions export with the locale predicate on their
  equations, so none of the derived operations above is a code equation as it stands.  The fix is
  the same four lines per operation, shown here on the tuple instance so the pattern can be
  copied verbatim: name the instance's operation at the top level, then prove the instance's own
  defining equation, which the interpretation has already discharged, as a @{attribute code}
  equation.

  Note what does NOT appear here.  @{text tpure} quantifies over a claim's denotation, which is
  an infinite set; it is a specification-level predicate that the operators only ever carry as a
  hypothesis, never compute, so it needs no code.\<close>

definition a_smem :: "event_data list \<Rightarrow> asel \<Rightarrow> bool" where
  "a_smem = TA.smem"

lemma a_smem_code [code]:
  "a_smem t s = (\<exists>s' \<in> set (asel_inter (ACell (map CIs t)) s). \<not> asel_empty s')"
  unfolding a_smem_def by (rule TA.smem_def)

definition a_sfulls :: "asel list" where
  "a_sfulls = TA.sfulls"

lemma a_sfulls_code [code]:
  "a_sfulls = ACell (map CIs []) # asel_compl (ACell (map CIs []))"
  unfolding a_sfulls_def by (rule TA.sfulls_def)

definition a_sels_inter :: "asel list \<Rightarrow> asel list \<Rightarrow> asel list" where
  "a_sels_inter = TA.sels_inter"

lemma a_sels_inter_code [code]:
  "a_sels_inter as bs = concat (map (\<lambda>a. concat (map (asel_inter a) bs)) as)"
  unfolding a_sels_inter_def by (rule TA.sels_inter_def)

definition a_sels_cover :: "asel list \<Rightarrow> bool" where
  "a_sels_cover = TA.sels_cover"

lemma a_sels_cover_code [code]:
  "a_sels_cover ss =
     (\<forall>s' \<in> set (fold (\<lambda>a acc. a_sels_inter (asel_compl a) acc) ss a_sfulls). asel_empty s')"
  unfolding a_sels_cover_def a_sels_inter_def a_sfulls_def by (rule TA.sels_cover_def)

definition a_claim_mem :: "event_data list \<Rightarrow> nat \<Rightarrow> (asel \<times> region) list \<Rightarrow> bool" where
  "a_claim_mem = TA.claim_mem"

lemma a_claim_mem_code [code]:
  "a_claim_mem t i c = (\<exists>p \<in> set c. a_smem t (fst p) \<and> region_mem (snd p) i)"
  unfolding a_claim_mem_def a_smem_def by (rule TA.claim_mem_def)

definition a_claim_points :: "nat \<Rightarrow> event_data list list \<Rightarrow> (asel \<times> region) list" where
  "a_claim_points = TA.claim_points"

lemma a_claim_points_code [code]:
  "a_claim_points i vs = map (\<lambda>v. (ACell (map CIs v), Region 0 [(i, i)])) vs"
  unfolding a_claim_points_def by (rule TA.claim_points_def)

definition a_claim_relo ::
  "nat list \<Rightarrow> nat list \<Rightarrow> (asel \<times> region) list \<Rightarrow> (asel \<times> region) list" where
  "a_claim_relo = TA.claim_relo"

lemma a_claim_relo_code [code]:
  "a_claim_relo xs zs c =
     concat (map (\<lambda>p. map (\<lambda>a. (a, snd p)) (asel_relo xs zs (fst p))) c)"
  unfolding a_claim_relo_def by (rule TA.claim_relo_def)

subsection \<open>A conformance battery\<close>

text \<open>These are the checks worth running against a new instance BEFORE attempting the laws,
  because every one of them is a consequence of a law and a mistake shows up here as a failed
  @{method eval} rather than as a stuck proof.  Copy them and re-point them at your own type.\<close>

text \<open>A singleton contains its own tuple and nothing else.\<close>

lemma conformance_point_self: "a_smem [EInt 1] (ACell (map CIs [EInt 1]))"
  by eval

lemma conformance_point_other: "\<not> a_smem [EInt 2] (ACell (map CIs [EInt 1]))"
  by eval

text \<open>A point claim is settled exactly at its own tuple and its own time-point.\<close>

lemma conformance_points_hit: "a_claim_mem [EInt 1] 0 (a_claim_points 0 [[EInt 1]])"
  by eval

lemma conformance_points_other_tp: "\<not> a_claim_mem [EInt 1] 1 (a_claim_points 0 [[EInt 1]])"
  by eval

lemma conformance_points_other_tuple: "\<not> a_claim_mem [EInt 2] 0 (a_claim_points 0 [[EInt 1]])"
  by eval

text \<open>The top covers, a single point does not, and a point together with its complement does.\<close>

lemma conformance_cover_top: "a_sels_cover [AAny]"
  by eval

lemma conformance_cover_point: "\<not> a_sels_cover [ACell (map CIs [EInt 1])]"
  by eval

lemma conformance_cover_split:
  "a_sels_cover (ACell (map CIs [EInt 1]) # asel_compl (ACell (map CIs [EInt 1])))"
  by eval

text \<open>Relocation is a preimage: widening a one-column claim to two columns keeps the tuples whose
  first column matches and leaves the second free.\<close>

lemma conformance_relo_hit:
  "a_claim_mem [EInt 1, EInt 9] 0
     (a_claim_relo [0] [0, 1] (a_claim_points 0 [[EInt 1]]))"
  by eval

lemma conformance_relo_miss:
  "\<not> a_claim_mem [EInt 2, EInt 9] 0
        (a_claim_relo [0] [0, 1] (a_claim_points 0 [[EInt 1]]))"
  by eval

text \<open>A language whose preimages are not representable cannot be an instance, and this is the
  cheapest place to find that out.  Finite-or-cofinite sets of tuples, for example, satisfy the
  two algebra laws and have singletons, yet fail here: the preimage of a finite set under a
  column map that drops a column is infinite and not cofinite.  Closure under the preimage laws
  is what forces a selector language to be built column-wise rather than tuple-wise.\<close>

end
