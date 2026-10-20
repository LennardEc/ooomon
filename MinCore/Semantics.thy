theory Semantics
  imports RefinedTrace "MFODL_Monitor_Optimized.Formula"
begin

section \<open>Formulas and their specification\<close>

datatype (discs_sels) tra = Pred Formula.name "Formula.trm list"
  | ExtendEq tra nat Formula.trm
  | FilterEq tra bool Formula.trm Formula.trm
  | Equality Formula.trm Formula.trm
  | Union tra tra
  | Join tra tra
  | AntiJoin tra tra
  | Exists tra
  | Next \<I> tra
  | Prev \<I> tra
  | Since tra \<I> tra
  | Until tra \<I> tra
  | NegSince tra \<I> tra
  | NegUntil tra \<I> tra

fun mfotl_of_tra where
  "mfotl_of_tra (Pred r ts) = Formula.Pred r ts"
| "mfotl_of_tra (ExtendEq \<alpha> x t) = Formula.And (mfotl_of_tra \<alpha>) (Formula.Eq (Formula.Var x) t)"
| "mfotl_of_tra (FilterEq \<alpha> neg t1 t2) = Formula.And (mfotl_of_tra \<alpha>) ((if neg then Formula.Neg else id) (Formula.Eq t1 t2))"
| "mfotl_of_tra (Equality t1 t2) = (Formula.Eq t1 t2)"
| "mfotl_of_tra (Union \<alpha> \<beta>) = Formula.Or (mfotl_of_tra \<alpha>) (mfotl_of_tra \<beta>)"
| "mfotl_of_tra (Join \<alpha> \<beta>) = Formula.And (mfotl_of_tra \<alpha>) (mfotl_of_tra \<beta>)"
| "mfotl_of_tra (AntiJoin \<alpha> \<beta>) = Formula.And (mfotl_of_tra \<alpha>) (Formula.Neg (mfotl_of_tra \<beta>))"
| "mfotl_of_tra (Exists \<alpha>) = Formula.Exists (mfotl_of_tra \<alpha>)"
| "mfotl_of_tra (Next I \<beta>) = Formula.Next I (mfotl_of_tra \<beta>)"
| "mfotl_of_tra (Prev I \<beta>) = Formula.Prev I (mfotl_of_tra \<beta>)"
| "mfotl_of_tra (Since \<alpha> I \<beta>) = Formula.Since (mfotl_of_tra \<alpha>) I (mfotl_of_tra \<beta>)"
| "mfotl_of_tra (Until \<alpha> I \<beta>) = Formula.Until (mfotl_of_tra \<alpha>) I (mfotl_of_tra \<beta>)"
| "mfotl_of_tra (NegSince \<alpha> I \<beta>) = Formula.Since (Formula.Neg (mfotl_of_tra \<alpha>)) I (mfotl_of_tra \<beta>)"
| "mfotl_of_tra (NegUntil \<alpha> I \<beta>) = Formula.Until (Formula.Neg (mfotl_of_tra \<alpha>)) I (mfotl_of_tra \<beta>)"

text \<open>A formula holds at a valuation and a time-point of a complete trace when its translation to
  MFODL does.  Valuations are de Bruijn lists, as in @{const Formula.sat}.\<close>

definition "ooosat \<sigma> v i \<alpha> = Formula.sat \<sigma> Map.empty v i (mfotl_of_tra \<alpha>)"

section \<open>The semantics on refined traces\<close>

text \<open>A settledness family assigns to every formula the pairs of a valuation and a time-point at
  which its verdict is final.\<close>

type_synonym 'a settled = "tra \<Rightarrow> ('a list \<times> nat) set"

text \<open>The semantics reads facts through @{const r\<Gamma>} and quantifies over every time-stamp the
  trace admits.  A time-point lies at distance 0 from itself whatever its time-stamp, so it is
  a certain candidate of its own window when the interval contains 0.  The semantics consults
  the family exactly where a verdict rests on absence, at the
  negated argument of @{const AntiJoin} and at every point of the window of @{const NegSince}
  and @{const NegUntil}.\<close>

primrec ooomon_rt ::
  "event_data settled \<Rightarrow> (Formula.name \<times> event_data list) rtrace \<Rightarrow>
   event_data list \<Rightarrow> nat \<Rightarrow> tra \<Rightarrow> bool" where
  "ooomon_rt S \<pi> v i (Pred r ts) = ((r, map (Formula.eval_trm v) ts) \<in> r\<Gamma> \<pi> i)"
| "ooomon_rt S \<pi> v i (ExtendEq \<alpha> x t) = (ooomon_rt S \<pi> v i \<alpha> \<and> v ! x = Formula.eval_trm v t)"
| "ooomon_rt S \<pi> v i (FilterEq \<alpha> neg t1 t2) = (ooomon_rt S \<pi> v i \<alpha> \<and> (if neg then Not else id) (Formula.eval_trm v t1 = Formula.eval_trm v t2))"
| "ooomon_rt S \<pi> v i (Equality t1 t2) = (known \<pi> i \<and> Formula.eval_trm v t1 = Formula.eval_trm v t2)"
| "ooomon_rt S \<pi> v i (Union \<alpha> \<beta>) = (ooomon_rt S \<pi> v i \<alpha> \<or> ooomon_rt S \<pi> v i \<beta>)"
| "ooomon_rt S \<pi> v i (Join \<alpha> \<beta>) = (ooomon_rt S \<pi> v i \<alpha> \<and> ooomon_rt S \<pi> v i \<beta>)"
| "ooomon_rt S \<pi> v i (AntiJoin \<alpha> \<beta>) = (ooomon_rt S \<pi> v i \<alpha> \<and> \<not> ooomon_rt S \<pi> v i \<beta> \<and> (v, i) \<in> S \<beta>)"
| "ooomon_rt S \<pi> v i (Exists \<alpha>) = (\<exists>z. ooomon_rt S \<pi> (z # v) i \<alpha>)"
| "ooomon_rt S \<pi> v i (Since \<alpha> I \<beta>) = (\<exists>j\<le>i.
((i = j \<and> mem 0 I) \<or> (\<forall>\<tau> \<tau>'. rlower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> rupper \<pi> i \<longrightarrow> rlower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> rupper \<pi> j \<longrightarrow> mem(\<tau> - \<tau>') I)) \<and>
 ooomon_rt S \<pi> v j \<beta> \<and> (\<forall>k \<in> {j <.. i}. ooomon_rt S \<pi> v k \<alpha>))"
| "ooomon_rt S \<pi> v i (Until \<alpha> I \<beta>) = (\<exists>j\<ge>i.
((i = j \<and> mem 0 I) \<or> (\<forall>\<tau> \<tau>'. rlower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> rupper \<pi> i \<longrightarrow> rlower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> rupper \<pi> j \<longrightarrow> mem(\<tau>' - \<tau>) I)) \<and>
 ooomon_rt S \<pi> v j \<beta> \<and> (\<forall>k \<in> {i ..< j}. ooomon_rt S \<pi> v k \<alpha>))"
| "ooomon_rt S \<pi> v i (NegSince \<alpha> I \<beta>) = (\<exists>j\<le>i.
((i = j \<and> mem 0 I) \<or> (\<forall>\<tau> \<tau>'. rlower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> rupper \<pi> i \<longrightarrow> rlower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> rupper \<pi> j \<longrightarrow> mem(\<tau> - \<tau>') I)) \<and>
 ooomon_rt S \<pi> v j \<beta> \<and> (\<forall>k \<in> {j <.. i}. (v, k) \<in> S \<alpha> \<and> \<not> ooomon_rt S \<pi> v k \<alpha>))"
| "ooomon_rt S \<pi> v i (NegUntil \<alpha> I \<beta>) = (\<exists>j\<ge>i.
((i = j \<and> mem 0 I) \<or> (\<forall>\<tau> \<tau>'. rlower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> rupper \<pi> i \<longrightarrow> rlower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> rupper \<pi> j \<longrightarrow> mem(\<tau>' - \<tau>) I)) \<and>
 ooomon_rt S \<pi> v j \<beta> \<and> (\<forall>k \<in> {i ..< j}. (v, k) \<in> S \<alpha> \<and> \<not> ooomon_rt S \<pi> v k \<alpha>))"
| "ooomon_rt S \<pi> v i (Prev I \<beta>) = (case i of 0 \<Rightarrow> False | Suc j \<Rightarrow>
(\<forall>\<tau> \<tau>'. rlower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> rupper \<pi> i \<longrightarrow> rlower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> rupper \<pi> j \<longrightarrow> mem(\<tau> - \<tau>') I) \<and>
 ooomon_rt S \<pi> v j \<beta>)"
| "ooomon_rt S \<pi> v i (Next I \<beta>) = (
(\<forall>\<tau> \<tau>'. rlower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> rupper \<pi> i \<longrightarrow> rlower \<pi> (Suc i) \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> rupper \<pi> (Suc i) \<longrightarrow> mem(\<tau>' - \<tau>) I) \<and>
 ooomon_rt S \<pi> v (Suc i) \<beta>)"

end
