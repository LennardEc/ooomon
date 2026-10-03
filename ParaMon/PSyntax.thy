theory PSyntax
  imports "Progress.Base"
begin

section \<open>The formula language\<close>

text \<open>Progress's fragment @{typ tra} with two further constructors, @{text POnce} and
  @{text PEventually}, the alpha-free special cases of @{text PSince} and @{text PUntil}
  (decision D09/D50).  Every constructor carries a "P" prefix so that nothing clashes with
  @{typ tra}, which stays visible from the parent session.  Terms, their evaluation and their
  free-variable lists are reused from Progress unchanged.\<close>

datatype (discs_sels) ptra = PPred Formula.name "Formula.trm list"
  | PExtendEq ptra nat Formula.trm
  | PFilterEq ptra bool Formula.trm Formula.trm
  | PEquality Formula.trm Formula.trm
  | PUnion ptra ptra
  | PJoin ptra ptra
  | PAntiJoin ptra ptra
  | PExists ptra
  | PNext \<I> ptra
  | PPrev \<I> ptra
  | PSince ptra \<I> ptra
  | PUntil ptra \<I> ptra
  | PNegSince ptra \<I> ptra
  | PNegUntil ptra \<I> ptra
  | POnce \<I> ptra
  | PEventually \<I> ptra

fun mfotl_of_ptra where
  "mfotl_of_ptra (PPred r ts) = Formula.Pred r ts"
| "mfotl_of_ptra (PExtendEq \<alpha> x t) = Formula.And (mfotl_of_ptra \<alpha>) (Formula.Eq (Formula.Var x) t)"
| "mfotl_of_ptra (PFilterEq \<alpha> neg t1 t2) = Formula.And (mfotl_of_ptra \<alpha>) ((if neg then Formula.Neg else id) (Formula.Eq t1 t2))"
| "mfotl_of_ptra (PEquality t1 t2) = (Formula.Eq t1 t2)"
| "mfotl_of_ptra (PUnion \<alpha> \<beta>) = Formula.Or (mfotl_of_ptra \<alpha>) (mfotl_of_ptra \<beta>)"
| "mfotl_of_ptra (PJoin \<alpha> \<beta>) = Formula.And (mfotl_of_ptra \<alpha>) (mfotl_of_ptra \<beta>)"
| "mfotl_of_ptra (PAntiJoin \<alpha> \<beta>) = Formula.And (mfotl_of_ptra \<alpha>) (Formula.Neg (mfotl_of_ptra \<beta>))"
| "mfotl_of_ptra (PExists \<alpha>) = Formula.Exists (mfotl_of_ptra \<alpha>)"
| "mfotl_of_ptra (PNext I \<beta>) = Formula.Next I (mfotl_of_ptra \<beta>)"
| "mfotl_of_ptra (PPrev I \<beta>) = Formula.Prev I (mfotl_of_ptra \<beta>)"
| "mfotl_of_ptra (PSince \<alpha> I \<beta>) = Formula.Since (mfotl_of_ptra \<alpha>) I (mfotl_of_ptra \<beta>)"
| "mfotl_of_ptra (PUntil \<alpha> I \<beta>) = Formula.Until (mfotl_of_ptra \<alpha>) I (mfotl_of_ptra \<beta>)"
| "mfotl_of_ptra (PNegSince \<alpha> I \<beta>) = Formula.Since (Formula.Neg (mfotl_of_ptra \<alpha>)) I (mfotl_of_ptra \<beta>)"
| "mfotl_of_ptra (PNegUntil \<alpha> I \<beta>) = Formula.Until (Formula.Neg (mfotl_of_ptra \<alpha>)) I (mfotl_of_ptra \<beta>)"
| "mfotl_of_ptra (POnce I \<beta>) = Formula.Since Formula.TT I (mfotl_of_ptra \<beta>)"
| "mfotl_of_ptra (PEventually I \<beta>) = Formula.Until Formula.TT I (mfotl_of_ptra \<beta>)"

section \<open>Free variables\<close>

fun fvi_ptra :: "nat \<Rightarrow> ptra \<Rightarrow> nat list" where
  "fvi_ptra i (PPred r ts) = sane_remdups (List.maps (fvi_trm i) ts)"
| "fvi_ptra i (PExtendEq \<alpha> x t) = sane_union (fvi_ptra i \<alpha>) (sane_union (fvi_trm i (Formula.Var x)) (fvi_trm i t))"
| "fvi_ptra i (PFilterEq \<alpha> neg t1 t2) = sane_union (sane_union (fvi_ptra i \<alpha>) (fvi_trm i t1)) (fvi_trm i t2)"
| "fvi_ptra i (PEquality t1 t2) = sane_union (fvi_trm i t1) (fvi_trm i t2)"
| "fvi_ptra i (PUnion \<alpha> \<beta>) = sane_union (fvi_ptra i \<alpha>) (fvi_ptra i \<beta>)"
| "fvi_ptra i (PJoin \<alpha> \<beta>) = sane_union (fvi_ptra i \<alpha>) (fvi_ptra i \<beta>)"
| "fvi_ptra i (PAntiJoin \<alpha> \<beta>) = sane_union (fvi_ptra i \<alpha>) (fvi_ptra i \<beta>)"
| "fvi_ptra i (PExists \<alpha>) = fvi_ptra (i + 1) \<alpha>"
| "fvi_ptra i (PNext I \<beta>) = fvi_ptra i \<beta>"
| "fvi_ptra i (PPrev I \<beta>) = fvi_ptra i \<beta>"
| "fvi_ptra i (PSince \<alpha> I \<beta>) = sane_union (fvi_ptra i \<alpha>) (fvi_ptra i \<beta>)"
| "fvi_ptra i (PUntil \<alpha> I \<beta>) = sane_union (fvi_ptra i \<alpha>) (fvi_ptra i \<beta>)"
| "fvi_ptra i (PNegSince \<alpha> I \<beta>) = sane_union (fvi_ptra i \<alpha>) (fvi_ptra i \<beta>)"
| "fvi_ptra i (PNegUntil \<alpha> I \<beta>) = sane_union (fvi_ptra i \<alpha>) (fvi_ptra i \<beta>)"
| "fvi_ptra i (POnce I \<beta>) = fvi_ptra i \<beta>"
| "fvi_ptra i (PEventually I \<beta>) = fvi_ptra i \<beta>"

lemma distinct_fvi_ptra[simp]: "distinct (fvi_ptra i \<alpha>)"
  by (induct \<alpha> arbitrary: i) (auto simp: sane_remdups_def)

definition "fv_ptra \<alpha> = fvi_ptra 0 \<alpha>"

abbreviation "FV_ptra \<alpha> \<equiv> set (fv_ptra \<alpha>)"

lemma distinct_fv_ptra[simp]: "distinct (fv_ptra \<alpha>)"
  unfolding fv_ptra_def by auto

lemma fv_ptra_simps[simp]:
  "fv_ptra (PPred r ts) = sane_remdups (List.maps fv_trm_list ts)"
  "fv_ptra (PJoin \<alpha> \<beta>) = sane_union (fv_ptra \<alpha>) (fv_ptra \<beta>)"
  "fv_ptra (PUnion \<alpha> \<beta>) = sane_union (fv_ptra \<alpha>) (fv_ptra \<beta>)"
  "fv_ptra (PAntiJoin \<alpha> \<beta>) = sane_union (fv_ptra \<alpha>) (fv_ptra \<beta>)"
  "fv_ptra (PSince \<alpha> I \<beta>) = sane_union (fv_ptra \<alpha>) (fv_ptra \<beta>)"
  "fv_ptra (PUntil \<alpha> I \<beta>) = sane_union (fv_ptra \<alpha>) (fv_ptra \<beta>)"
  "fv_ptra (PNegSince \<alpha> I \<beta>) = sane_union (fv_ptra \<alpha>) (fv_ptra \<beta>)"
  "fv_ptra (PNegUntil \<alpha> I \<beta>) = sane_union (fv_ptra \<alpha>) (fv_ptra \<beta>)"
  "fv_ptra (POnce I \<beta>) = fv_ptra \<beta>"
  "fv_ptra (PEventually I \<beta>) = fv_ptra \<beta>"
  by (auto simp: fv_ptra_def fv_trm_list_def)

lemma set_fvi_ptra[simp]: "set (fvi_ptra i \<alpha>) = Formula.fvi i (mfotl_of_ptra \<alpha>)"
  by (induct \<alpha> arbitrary: i) (auto simp: sane_remdups_def sane_union_def Formula.TT_def Formula.FF_def)

lemma set_fv_ptra[simp]: "set (fv_ptra \<alpha>) = Formula.fv (mfotl_of_ptra \<alpha>)"
  unfolding fv_ptra_def by simp

lemma length_fv_ptra[simp]: "length (fv_ptra \<alpha>) = card (fv (mfotl_of_ptra \<alpha>))"
  by (metis distinct_card distinct_fv_ptra set_fv_ptra)

section \<open>Well-formedness\<close>

text \<open>Progress's conditions, with the two new constructors constrained like their child.  The
  Var/Const restriction on predicate arguments and the exclusion of Var = Var equalities are what
  keep every settled set and claim free of diagonals.\<close>

fun wf_ptra where
  "wf_ptra (PPred r ts) = (\<forall>t \<in> set ts. Formula.is_Const t \<or> Formula.is_Var t)"
| "wf_ptra (PExtendEq \<alpha> x t) = (wf_ptra \<alpha> \<and> Formula.fv_trm t \<subseteq> FV_ptra \<alpha>)"
| "wf_ptra (PFilterEq \<alpha> neg t1 t2) = (wf_ptra \<alpha> \<and> Formula.fv_trm t1 \<subseteq> FV_ptra \<alpha> \<and> Formula.fv_trm t2 \<subseteq> FV_ptra \<alpha>)"
| "wf_ptra (PEquality t1 t2) = ((Formula.is_Const t1 \<and> Formula.is_Const t2) \<or> ((Formula.is_Var t1 \<or> Formula.is_Var t2) \<and> (Formula.is_Const t1 \<or> Formula.is_Const t2)))"
| "wf_ptra (PUnion \<alpha> \<beta>) = (wf_ptra \<alpha> \<and> wf_ptra \<beta> \<and> FV_ptra \<alpha> = FV_ptra \<beta>)"
| "wf_ptra (PJoin \<alpha> \<beta>) = (wf_ptra \<alpha> \<and> wf_ptra \<beta>)"
| "wf_ptra (PAntiJoin \<alpha> \<beta>) = (wf_ptra \<alpha> \<and> wf_ptra \<beta> \<and> FV_ptra \<beta> \<subseteq> FV_ptra \<alpha>)"
| "wf_ptra (PExists \<alpha>) = wf_ptra \<alpha>"
| "wf_ptra (PNext I \<beta>) = wf_ptra \<beta>"
| "wf_ptra (PPrev I \<beta>) = wf_ptra \<beta>"
| "wf_ptra (PSince \<alpha> I \<beta>) = (wf_ptra \<alpha> \<and> wf_ptra \<beta> \<and> FV_ptra \<alpha> \<subseteq> FV_ptra \<beta>)"
| "wf_ptra (PUntil \<alpha> I \<beta>) = (wf_ptra \<alpha> \<and> wf_ptra \<beta> \<and> FV_ptra \<alpha> \<subseteq> FV_ptra \<beta>)"
| "wf_ptra (PNegSince \<alpha> I \<beta>) = (wf_ptra \<alpha> \<and> wf_ptra \<beta> \<and> FV_ptra \<alpha> \<subseteq> FV_ptra \<beta>)"
| "wf_ptra (PNegUntil \<alpha> I \<beta>) = (wf_ptra \<alpha> \<and> wf_ptra \<beta> \<and> FV_ptra \<alpha> \<subseteq> FV_ptra \<beta>)"
| "wf_ptra (POnce I \<beta>) = wf_ptra \<beta>"
| "wf_ptra (PEventually I \<beta>) = wf_ptra \<beta>"

section \<open>The reference satisfaction relation\<close>

definition "psat \<sigma> v i \<alpha> = Formula.sat \<sigma> Map.empty v i (mfotl_of_ptra \<alpha>)"

text \<open>The two new constructors mean exactly Since and Until with a true left operand.\<close>

lemma psat_POnce: "psat \<sigma> v i (POnce I \<beta>) \<longleftrightarrow>
  (\<exists>j\<le>i. mem (\<tau> \<sigma> i - \<tau> \<sigma> j) I \<and> psat \<sigma> v j \<beta>)"
  by (auto simp: psat_def)

lemma psat_PEventually: "psat \<sigma> v i (PEventually I \<beta>) \<longleftrightarrow>
  (\<exists>j\<ge>i. mem (\<tau> \<sigma> j - \<tau> \<sigma> i) I \<and> psat \<sigma> v j \<beta>)"
  by (auto simp: psat_def)

end
