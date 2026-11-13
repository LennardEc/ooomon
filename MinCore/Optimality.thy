theory Optimality
  imports Persistence
begin

text \<open>The evaluator leaves a predicate open only where the completions disagree on it.  At union,
  join, anti-join, the existential quantifier and the one-candidate windows of the previous and
  the next operator it computes the value of a formula from the three values of its arguments,
  and no rule that sees only these values does better.  A rule that is sound on every trace is
  open wherever the evaluator is, and agrees with it wherever it decides.  The windows of
  @{const Since}, @{const Until} and their negated forms read many candidates whose windows are
  linked through the time-stamps, and their rules are not treated here.\<close>

section \<open>Predicates\<close>

theorem Pred_open_disagree:
  assumes "eval_rt \<pi> v i (Pred r ts) = Open"
  shows "(\<exists>\<sigma>. rembed \<pi> \<sigma> \<and> ooosat \<sigma> v i (Pred r ts)) \<and>
         (\<exists>\<sigma>. rembed \<pi> \<sigma> \<and> \<not> ooosat \<sigma> v i (Pred r ts))"
proof -
  let ?x = "(r, map (Formula.eval_trm v) ts)"
  have nx: "?x \<notin> r\<Gamma> \<pi> i" and ns: "(?x, i) \<notin> rsettled \<pi>" using assms by simp_all
  have e1: "rembed \<pi> (rwit \<pi> (\<lambda>k. if k = i then {?x} else {}))"
    by (rule rembed_rwit) (use ns in \<open>auto split: if_splits\<close>)
  have e0: "rembed \<pi> (rwit \<pi> (\<lambda>_. {}))" by (rule rembed_rwit) simp
  have s1: "ooosat (rwit \<pi> (\<lambda>k. if k = i then {?x} else {})) v i (Pred r ts)"
    by (simp add: ooosat_def)
  have s0: "\<not> ooosat (rwit \<pi> (\<lambda>_. {})) v i (Pred r ts)" using nx by (simp add: ooosat_def)
  show ?thesis using e1 s1 e0 s0 by blast
qed

section \<open>Consistent truth values\<close>

definition cons3 :: "value3 \<Rightarrow> bool \<Rightarrow> bool" where
  "cons3 x b \<longleftrightarrow> (x = Confirmed \<longrightarrow> b) \<and> (x = Refuted \<longrightarrow> \<not> b)"

lemma cons3_simps [simp]: "cons3 Confirmed b \<longleftrightarrow> b" "cons3 Refuted b \<longleftrightarrow> \<not> b" "cons3 Open b"
  by (simp_all add: cons3_def)

lemma cons3_self: "cons3 x (x = Confirmed)"
  by (cases x) simp_all

text \<open>The table of a binary connective confirms when the connective holds for all truth values
  consistent with the values of the arguments, and refutes when it holds for none of them.\<close>

definition table2 :: "(bool \<Rightarrow> bool \<Rightarrow> bool) \<Rightarrow> value3 \<Rightarrow> value3 \<Rightarrow> value3" where
  "table2 f x y =
     (if \<forall>a b. cons3 x a \<longrightarrow> cons3 y b \<longrightarrow> f a b then Confirmed
      else if \<forall>a b. cons3 x a \<longrightarrow> cons3 y b \<longrightarrow> \<not> f a b then Refuted else Open)"

text \<open>A rule that confirms only where the connective holds for all consistent truth values and
  refutes only where it holds for none is open or agrees with the table.\<close>

lemma table2_le:
  assumes C: "\<And>a b. g x y = Confirmed \<Longrightarrow> cons3 x a \<Longrightarrow> cons3 y b \<Longrightarrow> f a b"
      and R: "\<And>a b. g x y = Refuted \<Longrightarrow> cons3 x a \<Longrightarrow> cons3 y b \<Longrightarrow> \<not> f a b"
  shows "g x y = Open \<or> g x y = table2 f x y"
proof (cases "g x y")
  case Confirmed
  hence "\<forall>a b. cons3 x a \<longrightarrow> cons3 y b \<longrightarrow> f a b" using C by blast
  thus ?thesis using Confirmed unfolding table2_def by simp
next
  case Refuted
  hence n: "\<forall>a b. cons3 x a \<longrightarrow> cons3 y b \<longrightarrow> \<not> f a b" using R by blast
  hence "\<not> (\<forall>a b. cons3 x a \<longrightarrow> cons3 y b \<longrightarrow> f a b)"
    using cons3_self[of x] cons3_self[of y] by blast
  thus ?thesis using Refuted n unfolding table2_def by simp
next
  case Open thus ?thesis by simp
qed

text \<open>The evaluator reads union, join and anti-join through the tables of disjunction, conjunction
  and conjunction with a negated second argument.\<close>

lemma eval_rt_Union_table:
  "eval_rt \<pi> v i (tra.Union \<alpha> \<beta>) = table2 (\<or>) (eval_rt \<pi> v i \<alpha>) (eval_rt \<pi> v i \<beta>)"
  by (cases "eval_rt \<pi> v i \<alpha>"; cases "eval_rt \<pi> v i \<beta>") (simp_all add: table2_def all_bool_eq)

lemma eval_rt_Join_table:
  "eval_rt \<pi> v i (Join \<alpha> \<beta>) = table2 (\<and>) (eval_rt \<pi> v i \<alpha>) (eval_rt \<pi> v i \<beta>)"
  by (cases "eval_rt \<pi> v i \<alpha>"; cases "eval_rt \<pi> v i \<beta>") (simp_all add: table2_def all_bool_eq)

lemma eval_rt_AntiJoin_table:
  "eval_rt \<pi> v i (AntiJoin \<alpha> \<beta>) = table2 (\<lambda>a b. a \<and> \<not> b) (eval_rt \<pi> v i \<alpha>) (eval_rt \<pi> v i \<beta>)"
  by (cases "eval_rt \<pi> v i \<alpha>"; cases "eval_rt \<pi> v i \<beta>") (simp_all add: table2_def all_bool_eq)

section \<open>A trace that realises given values\<close>

text \<open>The trace has one time-point with time-stamp 0.  It carries the facts mapped to Confirmed and
  settles there the facts mapped to Refuted.  Every choice of facts consistent with the map is
  the first time-point of a completion.\<close>

lift_definition wt :: "(Formula.name \<times> event_data list \<Rightarrow> value3) \<Rightarrow>
    (Formula.name \<times> event_data list) rtrace" is
  "\<lambda>F. ([({x. F x = Confirmed}, Some 0)], {(x, k). k = 0 \<and> F x = Refuted})"
  by auto

lemma r\<Gamma>_wt: "r\<Gamma> (wt F) i = (if i = 0 then {x. F x = Confirmed} else {})"
  by transfer simp

lemma rsettled_wt: "rsettled (wt F) = {(x, k). k = 0 \<and> F x = Refuted}"
  by transfer simp

lemma eval_rt_wt: "eval_rt (wt F) v 0 (Pred r ts) = F (r, map (Formula.eval_trm v) ts)"
  by (cases "F (r, map (Formula.eval_trm v) ts)") (simp_all add: r\<Gamma>_wt rsettled_wt)

definition wc :: "(Formula.name \<times> event_data list \<Rightarrow> value3) \<Rightarrow>
    (Formula.name \<times> event_data list \<Rightarrow> bool) \<Rightarrow> (Formula.name \<times> event_data list) trace" where
  "wc F A = rwit (wt F) (\<lambda>k. if k = 0 then {x. A x} else {})"

lemma rembed_wc:
  assumes c: "\<And>x. cons3 (F x) (A x)"
  shows "rembed (wt F) (wc F A)"
  unfolding wc_def
proof (rule rembed_rwit)
  fix i :: nat and x assume "x \<in> (if i = 0 then {x. A x} else {})"
  hence i: "i = 0" and a: "A x" by (auto split: if_splits)
  have "F x \<noteq> Refuted" using c[of x] a by (auto simp: cons3_def)
  thus "(x, i) \<notin> rsettled (wt F)" using i by (simp add: rsettled_wt)
qed

lemma \<Gamma>_wc:
  assumes c: "\<And>x. cons3 (F x) (A x)"
  shows "\<Gamma> (wc F A) 0 = {x. A x}"
proof -
  have "F x = Confirmed \<Longrightarrow> A x" for x using c[of x] by (simp add: cons3_def)
  thus ?thesis unfolding wc_def by (auto simp: r\<Gamma>_wt)
qed

section \<open>Union, join and anti-join\<close>

text \<open>A rule for a binary operator maps the values of the two arguments to a value.  It is sound
  when on every trace it confirms only pairs that hold in every completion and refutes only
  pairs that hold in none.\<close>

definition sound2 :: "(tra \<Rightarrow> tra \<Rightarrow> tra) \<Rightarrow> (value3 \<Rightarrow> value3 \<Rightarrow> value3) \<Rightarrow> bool" where
  "sound2 opr g \<longleftrightarrow> (\<forall>\<pi> \<sigma> v i \<alpha> \<beta>. rembed \<pi> \<sigma> \<longrightarrow>
      (g (eval_rt \<pi> v i \<alpha>) (eval_rt \<pi> v i \<beta>) = Confirmed \<longrightarrow> ooosat \<sigma> v i (opr \<alpha> \<beta>)) \<and>
      (g (eval_rt \<pi> v i \<alpha>) (eval_rt \<pi> v i \<beta>) = Refuted \<longrightarrow> \<not> ooosat \<sigma> v i (opr \<alpha> \<beta>)))"

theorem sound2_le:
  assumes sem: "\<And>\<sigma> v i \<alpha> \<beta>. ooosat \<sigma> v i (opr \<alpha> \<beta>) \<longleftrightarrow> f (ooosat \<sigma> v i \<alpha>) (ooosat \<sigma> v i \<beta>)"
      and g: "sound2 opr g"
  shows "g x y = Open \<or> g x y = table2 f x y"
proof -
  define F where "F z = (if z = (STR ''p'', []) then x
                         else if z = (STR ''q'', []) then y else Refuted)"
    for z :: "Formula.name \<times> event_data list"
  let ?\<alpha> = "Pred (STR ''p'') []" and ?\<beta> = "Pred (STR ''q'') []"
  have ea: "eval_rt (wt F) [] 0 ?\<alpha> = x" by (simp only: eval_rt_wt) (simp add: F_def)
  have eb: "eval_rt (wt F) [] 0 ?\<beta> = y" by (simp only: eval_rt_wt) (simp add: F_def)
  have real: "\<exists>\<sigma>. rembed (wt F) \<sigma> \<and> (ooosat \<sigma> [] 0 ?\<alpha> \<longleftrightarrow> a) \<and> (ooosat \<sigma> [] 0 ?\<beta> \<longleftrightarrow> b)"
    if ca: "cons3 x a" and cb: "cons3 y b" for a b
  proof -
    define A where "A z = (if z = (STR ''p'', []) then a
                           else if z = (STR ''q'', []) then b else False)"
      for z :: "Formula.name \<times> event_data list"
    have c: "cons3 (F z) (A z)" for z using ca cb by (simp add: F_def A_def)
    have e: "rembed (wt F) (wc F A)" by (rule rembed_wc[OF c])
    have \<Gamma>: "\<Gamma> (wc F A) 0 = {z. A z}" by (rule \<Gamma>_wc[OF c])
    have "(ooosat (wc F A) [] 0 ?\<alpha> \<longleftrightarrow> a) \<and> (ooosat (wc F A) [] 0 ?\<beta> \<longleftrightarrow> b)"
      using \<Gamma> by (simp add: ooosat_def A_def)
    thus ?thesis using e by blast
  qed
  have s: "(g x y = Confirmed \<longrightarrow> ooosat \<sigma> [] 0 (opr ?\<alpha> ?\<beta>)) \<and>
           (g x y = Refuted \<longrightarrow> \<not> ooosat \<sigma> [] 0 (opr ?\<alpha> ?\<beta>))"
    if "rembed (wt F) \<sigma>" for \<sigma>
  proof -
    have "(g (eval_rt (wt F) [] 0 ?\<alpha>) (eval_rt (wt F) [] 0 ?\<beta>) = Confirmed \<longrightarrow>
             ooosat \<sigma> [] 0 (opr ?\<alpha> ?\<beta>)) \<and>
          (g (eval_rt (wt F) [] 0 ?\<alpha>) (eval_rt (wt F) [] 0 ?\<beta>) = Refuted \<longrightarrow>
             \<not> ooosat \<sigma> [] 0 (opr ?\<alpha> ?\<beta>))"
      using g that unfolding sound2_def by blast
    thus ?thesis unfolding ea eb .
  qed
  show ?thesis
  proof (rule table2_le)
    fix a b assume gc: "g x y = Confirmed" and "cons3 x a" "cons3 y b"
    then obtain \<sigma> where e: "rembed (wt F) \<sigma>"
      and sa: "ooosat \<sigma> [] 0 ?\<alpha> \<longleftrightarrow> a" and sb: "ooosat \<sigma> [] 0 ?\<beta> \<longleftrightarrow> b"
      using real by blast
    have "ooosat \<sigma> [] 0 (opr ?\<alpha> ?\<beta>)" using s[OF e] gc by blast
    thus "f a b" unfolding sem sa sb .
  next
    fix a b assume gr: "g x y = Refuted" and "cons3 x a" "cons3 y b"
    then obtain \<sigma> where e: "rembed (wt F) \<sigma>"
      and sa: "ooosat \<sigma> [] 0 ?\<alpha> \<longleftrightarrow> a" and sb: "ooosat \<sigma> [] 0 ?\<beta> \<longleftrightarrow> b"
      using real by blast
    have "\<not> ooosat \<sigma> [] 0 (opr ?\<alpha> ?\<beta>)" using s[OF e] gr by blast
    thus "\<not> f a b" unfolding sem sa sb .
  qed
qed

lemma sound2_eval_rt:
  assumes tab: "\<And>\<pi> v i \<alpha> \<beta>. eval_rt \<pi> v i (opr \<alpha> \<beta>) = g (eval_rt \<pi> v i \<alpha>) (eval_rt \<pi> v i \<beta>)"
  shows "sound2 opr g"
  unfolding sound2_def
proof (intro allI impI)
  fix \<pi> :: "(Formula.name \<times> event_data list) rtrace" and \<sigma> v i \<alpha> \<beta>
  assume emb: "rembed \<pi> \<sigma>"
  show "(g (eval_rt \<pi> v i \<alpha>) (eval_rt \<pi> v i \<beta>) = Confirmed \<longrightarrow> ooosat \<sigma> v i (opr \<alpha> \<beta>)) \<and>
        (g (eval_rt \<pi> v i \<alpha>) (eval_rt \<pi> v i \<beta>) = Refuted \<longrightarrow> \<not> ooosat \<sigma> v i (opr \<alpha> \<beta>))"
    using eval_rt_sound[OF emb, of v i "opr \<alpha> \<beta>"] unfolding tab .
qed

text \<open>For each of the three operators the rule of the evaluator is sound, and every sound rule is
  open or agrees with it.\<close>

theorem Union_rule_greatest:
  "sound2 tra.Union (table2 (\<or>)) \<and>
   (\<forall>g. sound2 tra.Union g \<longrightarrow> (\<forall>x y. g x y = Open \<or> g x y = table2 (\<or>) x y))"
proof (intro conjI allI impI)
  show "sound2 tra.Union (table2 (\<or>))" by (rule sound2_eval_rt) (rule eval_rt_Union_table)
next
  fix g x y assume "sound2 tra.Union g"
  thus "g x y = Open \<or> g x y = table2 (\<or>) x y" by (rule sound2_le[rotated]) (simp add: ooosat_def)
qed

theorem Join_rule_greatest:
  "sound2 Join (table2 (\<and>)) \<and>
   (\<forall>g. sound2 Join g \<longrightarrow> (\<forall>x y. g x y = Open \<or> g x y = table2 (\<and>) x y))"
proof (intro conjI allI impI)
  show "sound2 Join (table2 (\<and>))" by (rule sound2_eval_rt) (rule eval_rt_Join_table)
next
  fix g x y assume "sound2 Join g"
  thus "g x y = Open \<or> g x y = table2 (\<and>) x y" by (rule sound2_le[rotated]) (simp add: ooosat_def)
qed

theorem AntiJoin_rule_greatest:
  "sound2 AntiJoin (table2 (\<lambda>a b. a \<and> \<not> b)) \<and>
   (\<forall>g. sound2 AntiJoin g \<longrightarrow> (\<forall>x y. g x y = Open \<or> g x y = table2 (\<lambda>a b. a \<and> \<not> b) x y))"
proof (intro conjI allI impI)
  show "sound2 AntiJoin (table2 (\<lambda>a b. a \<and> \<not> b))"
    by (rule sound2_eval_rt) (rule eval_rt_AntiJoin_table)
next
  fix g x y assume "sound2 AntiJoin g"
  thus "g x y = Open \<or> g x y = table2 (\<lambda>a b. a \<and> \<not> b) x y"
    by (rule sound2_le[rotated]) (simp add: ooosat_def)
qed

section \<open>The existential quantifier\<close>

text \<open>A rule for the existential quantifier maps the values of the argument at all values of the
  bound variable to a value.\<close>

definition table_ex :: "(event_data \<Rightarrow> value3) \<Rightarrow> value3" where
  "table_ex G =
     (if \<forall>A. (\<forall>z. cons3 (G z) (A z)) \<longrightarrow> (\<exists>z. A z) then Confirmed
      else if \<forall>A. (\<forall>z. cons3 (G z) (A z)) \<longrightarrow> \<not> (\<exists>z. A z) then Refuted else Open)"

lemma table_ex_eq:
  "table_ex G =
     (if \<exists>z. G z = Confirmed then Confirmed else if \<forall>z. G z = Refuted then Refuted else Open)"
proof (cases "\<exists>z. G z = Confirmed")
  case True
  then obtain z0 where z0: "G z0 = Confirmed" by blast
  have c: "\<forall>A. (\<forall>z. cons3 (G z) (A z)) \<longrightarrow> (\<exists>z. A z)"
  proof (intro allI impI)
    fix A assume "\<forall>z. cons3 (G z) (A z)"
    hence "A z0" using z0 by (metis cons3_simps(1))
    thus "\<exists>z. A z" by blast
  qed
  have "table_ex G = Confirmed" unfolding table_ex_def by (rule if_P[OF c])
  thus ?thesis using True by simp
next
  case False
  have c0: "\<forall>z. cons3 (G z) False" using False by (simp add: cons3_def)
  have nC: "\<not> (\<forall>A. (\<forall>z. cons3 (G z) (A z)) \<longrightarrow> (\<exists>z. A z))"
  proof
    assume a: "\<forall>A. (\<forall>z. cons3 (G z) (A z)) \<longrightarrow> (\<exists>z. A z)"
    have "(\<forall>z. cons3 (G z) False) \<longrightarrow> (\<exists>z::event_data. False)" using spec[OF a, of "\<lambda>_. False"] by simp
    thus False using c0 by simp
  qed
  show ?thesis
  proof (cases "\<forall>z. G z = Refuted")
    case True
    have r: "\<forall>A. (\<forall>z. cons3 (G z) (A z)) \<longrightarrow> \<not> (\<exists>z. A z)" using True by simp
    have "table_ex G = Refuted" unfolding table_ex_def by (simp only: if_not_P[OF nC] if_P[OF r])
    thus ?thesis using False True by simp
  next
    case NR: False
    then obtain z0 where z0: "G z0 \<noteq> Refuted" by blast
    have c1: "\<forall>z. cons3 (G z) (z = z0)" using False z0 by (auto simp: cons3_def)
    have nR: "\<not> (\<forall>A. (\<forall>z. cons3 (G z) (A z)) \<longrightarrow> \<not> (\<exists>z. A z))"
    proof
      assume a: "\<forall>A. (\<forall>z. cons3 (G z) (A z)) \<longrightarrow> \<not> (\<exists>z. A z)"
      have "(\<forall>z. cons3 (G z) (z = z0)) \<longrightarrow> \<not> (\<exists>z. z = z0)" using spec[OF a, of "\<lambda>z. z = z0"] by simp
      thus False using c1 by simp
    qed
    have "table_ex G = Open" unfolding table_ex_def by (simp only: if_not_P[OF nC] if_not_P[OF nR])
    thus ?thesis using False NR by simp
  qed
qed

lemma eval_rt_Exists_table: "eval_rt \<pi> v i (Exists \<alpha>) = table_ex (\<lambda>z. eval_rt \<pi> (z # v) i \<alpha>)"
  by (simp add: table_ex_eq)

definition sound_ex :: "((event_data \<Rightarrow> value3) \<Rightarrow> value3) \<Rightarrow> bool" where
  "sound_ex g \<longleftrightarrow> (\<forall>\<pi> \<sigma> v i \<alpha>. rembed \<pi> \<sigma> \<longrightarrow>
      (g (\<lambda>z. eval_rt \<pi> (z # v) i \<alpha>) = Confirmed \<longrightarrow> ooosat \<sigma> v i (Exists \<alpha>)) \<and>
      (g (\<lambda>z. eval_rt \<pi> (z # v) i \<alpha>) = Refuted \<longrightarrow> \<not> ooosat \<sigma> v i (Exists \<alpha>)))"

theorem sound_ex_le:
  assumes g: "sound_ex g"
  shows "g G = Open \<or> g G = table_ex G"
proof -
  define F where "F w = (if fst w = STR ''p'' \<and> length (snd w) = 1 then G (hd (snd w)) else Refuted)"
    for w :: "Formula.name \<times> event_data list"
  let ?\<alpha> = "Pred (STR ''p'') [Formula.Var 0]"
  have ev: "(\<lambda>z. eval_rt (wt F) [z] 0 ?\<alpha>) = G"
  proof
    fix z show "eval_rt (wt F) [z] 0 ?\<alpha> = G z" by (simp only: eval_rt_wt) (simp add: F_def)
  qed
  have real: "\<exists>\<sigma>. rembed (wt F) \<sigma> \<and> (\<forall>z. ooosat \<sigma> [z] 0 ?\<alpha> \<longleftrightarrow> A z)"
    if c: "\<forall>z. cons3 (G z) (A z)" for A
  proof -
    define A' where "A' w = (fst w = STR ''p'' \<and> length (snd w) = 1 \<and> A (hd (snd w)))"
      for w :: "Formula.name \<times> event_data list"
    have c': "cons3 (F w) (A' w)" for w using c by (auto simp: F_def A'_def)
    have e: "rembed (wt F) (wc F A')" by (rule rembed_wc[OF c'])
    have \<Gamma>: "\<Gamma> (wc F A') 0 = {w. A' w}" by (rule \<Gamma>_wc[OF c'])
    have "\<forall>z. ooosat (wc F A') [z] 0 ?\<alpha> \<longleftrightarrow> A z" using \<Gamma> by (simp add: ooosat_def A'_def)
    thus ?thesis using e by blast
  qed
  have s: "(g G = Confirmed \<longrightarrow> ooosat \<sigma> [] 0 (Exists ?\<alpha>)) \<and>
           (g G = Refuted \<longrightarrow> \<not> ooosat \<sigma> [] 0 (Exists ?\<alpha>))"
    if "rembed (wt F) \<sigma>" for \<sigma>
  proof -
    have "(g (\<lambda>z. eval_rt (wt F) [z] 0 ?\<alpha>) = Confirmed \<longrightarrow> ooosat \<sigma> [] 0 (Exists ?\<alpha>)) \<and>
          (g (\<lambda>z. eval_rt (wt F) [z] 0 ?\<alpha>) = Refuted \<longrightarrow> \<not> ooosat \<sigma> [] 0 (Exists ?\<alpha>))"
      using g that unfolding sound_ex_def by blast
    thus ?thesis unfolding ev .
  qed
  have ex: "ooosat \<sigma> [] 0 (Exists ?\<alpha>) \<longleftrightarrow> (\<exists>z. ooosat \<sigma> [z] 0 ?\<alpha>)" for \<sigma>
    by (simp add: ooosat_def)
  show ?thesis
  proof (cases "g G")
    case Confirmed
    have "\<forall>A. (\<forall>z. cons3 (G z) (A z)) \<longrightarrow> (\<exists>z. A z)"
    proof (intro allI impI)
      fix A assume "\<forall>z. cons3 (G z) (A z)"
      then obtain \<sigma> where e: "rembed (wt F) \<sigma>" and sa: "\<forall>z. ooosat \<sigma> [z] 0 ?\<alpha> \<longleftrightarrow> A z"
        using real by blast
      have "ooosat \<sigma> [] 0 (Exists ?\<alpha>)" using s[OF e] Confirmed by blast
      thus "\<exists>z. A z" using ex sa by blast
    qed
    thus ?thesis using Confirmed by (simp add: table_ex_def)
  next
    case Refuted
    have n: "\<forall>A. (\<forall>z. cons3 (G z) (A z)) \<longrightarrow> \<not> (\<exists>z. A z)"
    proof (intro allI impI)
      fix A assume "\<forall>z. cons3 (G z) (A z)"
      then obtain \<sigma> where e: "rembed (wt F) \<sigma>" and sa: "\<forall>z. ooosat \<sigma> [z] 0 ?\<alpha> \<longleftrightarrow> A z"
        using real by blast
      have "\<not> ooosat \<sigma> [] 0 (Exists ?\<alpha>)" using s[OF e] Refuted by blast
      thus "\<not> (\<exists>z. A z)" using ex sa by blast
    qed
    have nC: "\<not> (\<forall>A. (\<forall>z. cons3 (G z) (A z)) \<longrightarrow> (\<exists>z. A z))"
    proof
      assume a: "\<forall>A. (\<forall>z. cons3 (G z) (A z)) \<longrightarrow> (\<exists>z. A z)"
      have c: "\<forall>z. cons3 (G z) (G z = Confirmed)" by (simp add: cons3_self)
      have "\<exists>z. G z = Confirmed" using spec[OF a, of "\<lambda>z. G z = Confirmed"] c by simp
      moreover have "\<not> (\<exists>z. G z = Confirmed)" using spec[OF n, of "\<lambda>z. G z = Confirmed"] c by simp
      ultimately show False by blast
    qed
    have "table_ex G = Refuted" unfolding table_ex_def by (simp only: if_not_P[OF nC] if_P[OF n])
    thus ?thesis using Refuted by simp
  next
    case Open thus ?thesis by simp
  qed
qed

theorem Exists_rule_greatest:
  "sound_ex table_ex \<and> (\<forall>g. sound_ex g \<longrightarrow> (\<forall>G. g G = Open \<or> g G = table_ex G))"
proof (intro conjI allI impI)
  show "sound_ex table_ex"
    unfolding sound_ex_def
  proof (intro allI impI)
    fix \<pi> :: "(Formula.name \<times> event_data list) rtrace" and \<sigma> v i \<alpha>
    assume emb: "rembed \<pi> \<sigma>"
    show "(table_ex (\<lambda>z. eval_rt \<pi> (z # v) i \<alpha>) = Confirmed \<longrightarrow> ooosat \<sigma> v i (Exists \<alpha>)) \<and>
          (table_ex (\<lambda>z. eval_rt \<pi> (z # v) i \<alpha>) = Refuted \<longrightarrow> \<not> ooosat \<sigma> v i (Exists \<alpha>))"
      using eval_rt_sound[OF emb, of v i "Exists \<alpha>"] unfolding eval_rt_Exists_table .
  qed
next
  fix g G assume "sound_ex g"
  thus "g G = Open \<or> g G = table_ex G" by (rule sound_ex_le)
qed

section \<open>The previous and the next operator\<close>

text \<open>The window of the previous and of the next operator has one candidate.  Its value is
  Confirmed when the window is certain, Refuted when the candidate is unreachable, and Open
  otherwise.  The evaluator reads both operators as the conjunction of the window and the
  argument.\<close>

definition pwin :: "'a rtrace \<Rightarrow> \<I> \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> value3" where
  "pwin \<pi> I i j = (if pbox \<pi> I i j then Confirmed
                    else if j \<notin> nreach_past \<pi> I i then Refuted else Open)"

definition fwin :: "'a rtrace \<Rightarrow> \<I> \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> value3" where
  "fwin \<pi> I i j = (if fbox \<pi> I i j then Confirmed
                    else if j \<notin> nreach \<pi> I i then Refuted else Open)"

lemma eval_rt_Prev_table:
  "eval_rt \<pi> v (Suc j) (Prev I \<beta>) = table2 (\<and>) (pwin \<pi> I (Suc j) j) (eval_rt \<pi> v j \<beta>)"
  using pbox_nreach_past[of \<pi> I "Suc j" j]
  by (cases "pbox \<pi> I (Suc j) j"; cases "j \<in> nreach_past \<pi> I (Suc j)"; cases "eval_rt \<pi> v j \<beta>")
     (simp_all add: pwin_def table2_def all_bool_eq)

lemma eval_rt_Next_table:
  "eval_rt \<pi> v i (Next I \<beta>) = table2 (\<and>) (fwin \<pi> I i (Suc i)) (eval_rt \<pi> v (Suc i) \<beta>)"
  using fbox_nreach[of \<pi> I i "Suc i"]
  by (cases "fbox \<pi> I i (Suc i)"; cases "Suc i \<in> nreach \<pi> I i"; cases "eval_rt \<pi> v (Suc i) \<beta>")
     (simp_all add: fwin_def table2_def all_bool_eq)

text \<open>The window trace has two time-points.  Both carry the fact q() when the value of the argument
  is Confirmed, and both settle it when the value is Refuted.  The first has time-stamp 0.  The
  second has time-stamp 0, time-stamp 1 or none, as the value of the window is Confirmed,
  Refuted or Open.\<close>

lift_definition ww :: "value3 \<Rightarrow> value3 \<Rightarrow> (Formula.name \<times> event_data list) rtrace" is
  "\<lambda>w y. ([({x. x = (STR ''q'', []) \<and> y = Confirmed}, Some 0),
           ({x. x = (STR ''q'', []) \<and> y = Confirmed},
            case w of Confirmed \<Rightarrow> Some 0 | Refuted \<Rightarrow> Some 1 | Open \<Rightarrow> None)],
          {(x, k). x = (STR ''q'', []) \<and> k < 2 \<and> y = Refuted})"
  by (auto split: value3.splits)

lemma r\<Gamma>_ww: "r\<Gamma> (ww w y) k = (if k < 2 then {x. x = (STR ''q'', []) \<and> y = Confirmed} else {})"
  by transfer (auto simp: nth_Cons' split: if_splits)

lemma r\<tau>_ww:
  "r\<tau> (ww w y) k = (if k = 0 then Some 0 else if k = Suc 0 then
     (case w of Confirmed \<Rightarrow> Some 0 | Refuted \<Rightarrow> Some 1 | Open \<Rightarrow> None) else None)"
  by transfer (auto simp: nth_Cons' split: if_splits)

lemma rsettled_ww: "rsettled (ww w y) = {(x, k). x = (STR ''q'', []) \<and> k < 2 \<and> y = Refuted}"
  by transfer simp

lemma rlength_ww: "rlength (ww w y) = 2"
  by transfer simp

lemma ww_extends: "extends (ww Open y) (ww w y)"
  unfolding extends_def by (auto simp: rlength_ww r\<Gamma>_ww rsettled_ww r\<tau>_ww split: if_splits)

lemma eval_rt_ww: "k < 2 \<Longrightarrow> eval_rt (ww w y) [] k (Pred (STR ''q'') []) = y"
  by (cases y) (simp_all add: r\<Gamma>_ww rsettled_ww)

definition wwc :: "value3 \<Rightarrow> value3 \<Rightarrow> bool \<Rightarrow> (Formula.name \<times> event_data list) trace" where
  "wwc w y b = rwit (ww w y) (\<lambda>k. if k < 2 \<and> b then {(STR ''q'', [])} else {})"

lemma rembed_wwc:
  assumes "cons3 y b"
  shows "rembed (ww w y) (wwc w y b)"
  unfolding wwc_def
proof (rule rembed_rwit)
  fix k :: nat and x :: "Formula.name \<times> event_data list"
  assume "x \<in> (if k < 2 \<and> b then {(STR ''q'', [])} else {})"
  hence "b" by (auto split: if_splits)
  hence "y \<noteq> Refuted" using assms by (auto simp: cons3_def)
  thus "(x, k) \<notin> rsettled (ww w y)" by (simp add: rsettled_ww)
qed

lemma q_wwc:
  assumes "cons3 y b" and "k < 2"
  shows "(STR ''q'', []) \<in> \<Gamma> (wwc w y b) k \<longleftrightarrow> b"
  using assms unfolding wwc_def by (auto simp: r\<Gamma>_ww cons3_def)

text \<open>Every pair of truth values consistent with the two values is realised by a completion of the
  window trace.  A completion with the second time-stamp 0 puts the candidate into the window
  @{term "point 0"}, one with the second time-stamp 1 puts it out.\<close>

lemma ww_realise:
  assumes ca: "cons3 w a" and cb: "cons3 y b"
  shows "\<exists>\<sigma>. rembed (ww w y) \<sigma> \<and> (mem (\<tau> \<sigma> (Suc 0) - \<tau> \<sigma> 0) (point 0) \<longleftrightarrow> a) \<and>
             (\<forall>k < 2. (STR ''q'', []) \<in> \<Gamma> \<sigma> k \<longleftrightarrow> b)"
proof -
  let ?w = "if a then Confirmed else Refuted"
  let ?\<sigma> = "wwc ?w y b"
  have e: "rembed (ww ?w y) ?\<sigma>" by (rule rembed_wwc[OF cb])
  have e': "rembed (ww w y) ?\<sigma>"
  proof (cases w)
    case Open thus ?thesis using extends_rembed[OF ww_extends e] by simp
  next
    case Confirmed thus ?thesis using ca e by simp
  next
    case Refuted thus ?thesis using ca e by simp
  qed
  have "r\<tau> (ww ?w y) 0 = Some 0" by (simp add: r\<tau>_ww)
  hence t0: "\<tau> ?\<sigma> 0 = 0" by (rule r\<tau>_rembed[OF _ e])
  have t1: "\<tau> ?\<sigma> (Suc 0) = (if a then 0 else 1)"
  proof (cases a)
    case True
    have "r\<tau> (ww ?w y) (Suc 0) = Some 0" using True by (simp add: r\<tau>_ww)
    hence "\<tau> ?\<sigma> (Suc 0) = 0" by (rule r\<tau>_rembed[OF _ e])
    thus ?thesis using True by simp
  next
    case False
    have "r\<tau> (ww ?w y) (Suc 0) = Some 1" using False by (simp add: r\<tau>_ww)
    hence "\<tau> ?\<sigma> (Suc 0) = 1" by (rule r\<tau>_rembed[OF _ e])
    thus ?thesis using False by simp
  qed
  have m: "mem (\<tau> ?\<sigma> (Suc 0) - \<tau> ?\<sigma> 0) (point 0) \<longleftrightarrow> a" using t0 t1 by simp
  have q: "\<forall>k < 2. (STR ''q'', []) \<in> \<Gamma> ?\<sigma> k \<longleftrightarrow> b" using q_wwc[OF cb] by blast
  show ?thesis using e' m q by blast
qed

lemma pwin_ww: "pwin (ww w y) (point 0) (Suc 0) 0 = w"
proof (cases w)
  case Confirmed
  have "pbox (ww w y) (point 0) (Suc 0) 0"
    using pbox_dated[of "ww w y" "Suc 0" 0 0 0 "point 0"] Confirmed by (simp add: r\<tau>_ww)
  thus ?thesis using Confirmed by (simp add: pwin_def)
next
  case Refuted
  have "\<not> pbox (ww w y) (point 0) (Suc 0) 0"
    using pbox_dated[of "ww w y" "Suc 0" 1 0 0 "point 0"] Refuted by (simp add: r\<tau>_ww)
  moreover have "0 \<notin> nreach_past (ww w y) (point 0) (Suc 0)"
    using nreach_past_dated[of "ww w y" "Suc 0" 1 0 0 "point 0"] Refuted by (simp add: r\<tau>_ww)
  ultimately show ?thesis using Refuted by (simp add: pwin_def)
next
  case Open
  obtain \<sigma>1 where e1: "rembed (ww w y) \<sigma>1" and m1: "mem (\<tau> \<sigma>1 (Suc 0) - \<tau> \<sigma>1 0) (point 0)"
    using ww_realise[of w True y "y = Confirmed"] Open cons3_self by auto
  obtain \<sigma>0 where e0: "rembed (ww w y) \<sigma>0" and m0: "\<not> mem (\<tau> \<sigma>0 (Suc 0) - \<tau> \<sigma>0 0) (point 0)"
    using ww_realise[of w False y "y = Confirmed"] Open cons3_self by auto
  have "\<not> pbox (ww w y) (point 0) (Suc 0) 0" using pbox_rembed[OF _ e0] m0 by blast
  moreover have "0 \<in> nreach_past (ww w y) (point 0) (Suc 0)"
    by (rule nreach_past_witness[OF e1 _ m1]) simp
  ultimately show ?thesis using Open by (simp add: pwin_def)
qed

lemma fwin_ww: "fwin (ww w y) (point 0) 0 (Suc 0) = w"
proof (cases w)
  case Confirmed
  have "fbox (ww w y) (point 0) 0 (Suc 0)"
    using fbox_dated[of "ww w y" 0 0 "Suc 0" 0 "point 0"] Confirmed by (simp add: r\<tau>_ww)
  thus ?thesis using Confirmed by (simp add: fwin_def)
next
  case Refuted
  have "\<not> fbox (ww w y) (point 0) 0 (Suc 0)"
    using fbox_dated[of "ww w y" 0 0 "Suc 0" 1 "point 0"] Refuted by (simp add: r\<tau>_ww)
  moreover have "Suc 0 \<notin> nreach (ww w y) (point 0) 0"
    using nreach_dated[of "ww w y" 0 0 "Suc 0" 1 "point 0"] Refuted by (simp add: r\<tau>_ww)
  ultimately show ?thesis using Refuted by (simp add: fwin_def)
next
  case Open
  obtain \<sigma>1 where e1: "rembed (ww w y) \<sigma>1" and m1: "mem (\<tau> \<sigma>1 (Suc 0) - \<tau> \<sigma>1 0) (point 0)"
    using ww_realise[of w True y "y = Confirmed"] Open cons3_self by auto
  obtain \<sigma>0 where e0: "rembed (ww w y) \<sigma>0" and m0: "\<not> mem (\<tau> \<sigma>0 (Suc 0) - \<tau> \<sigma>0 0) (point 0)"
    using ww_realise[of w False y "y = Confirmed"] Open cons3_self by auto
  have "\<not> fbox (ww w y) (point 0) 0 (Suc 0)" using fbox_rembed[OF _ e0] m0 by blast
  moreover have "Suc 0 \<in> nreach (ww w y) (point 0) 0"
    by (rule nreach_witness[OF e1 _ m1]) simp
  ultimately show ?thesis using Open by (simp add: fwin_def)
qed

definition sound_prev :: "(value3 \<Rightarrow> value3 \<Rightarrow> value3) \<Rightarrow> bool" where
  "sound_prev g \<longleftrightarrow> (\<forall>\<pi> \<sigma> v j I \<beta>. rembed \<pi> \<sigma> \<longrightarrow>
      (g (pwin \<pi> I (Suc j) j) (eval_rt \<pi> v j \<beta>) = Confirmed \<longrightarrow> ooosat \<sigma> v (Suc j) (Prev I \<beta>)) \<and>
      (g (pwin \<pi> I (Suc j) j) (eval_rt \<pi> v j \<beta>) = Refuted \<longrightarrow> \<not> ooosat \<sigma> v (Suc j) (Prev I \<beta>)))"

definition sound_next :: "(value3 \<Rightarrow> value3 \<Rightarrow> value3) \<Rightarrow> bool" where
  "sound_next g \<longleftrightarrow> (\<forall>\<pi> \<sigma> v i I \<beta>. rembed \<pi> \<sigma> \<longrightarrow>
      (g (fwin \<pi> I i (Suc i)) (eval_rt \<pi> v (Suc i) \<beta>) = Confirmed \<longrightarrow> ooosat \<sigma> v i (Next I \<beta>)) \<and>
      (g (fwin \<pi> I i (Suc i)) (eval_rt \<pi> v (Suc i) \<beta>) = Refuted \<longrightarrow> \<not> ooosat \<sigma> v i (Next I \<beta>)))"

theorem sound_prev_le:
  assumes g: "sound_prev g"
  shows "g w y = Open \<or> g w y = table2 (\<and>) w y"
proof -
  let ?\<pi> = "ww w y" and ?\<beta> = "Pred (STR ''q'') []" and ?I = "point 0"
  have ew: "pwin ?\<pi> ?I (Suc 0) 0 = w" by (rule pwin_ww)
  have eb: "eval_rt ?\<pi> [] 0 ?\<beta> = y" by (rule eval_rt_ww) simp
  have s: "(g w y = Confirmed \<longrightarrow> ooosat \<sigma> [] (Suc 0) (Prev ?I ?\<beta>)) \<and>
           (g w y = Refuted \<longrightarrow> \<not> ooosat \<sigma> [] (Suc 0) (Prev ?I ?\<beta>))"
    if "rembed ?\<pi> \<sigma>" for \<sigma>
  proof -
    have "(g (pwin ?\<pi> ?I (Suc 0) 0) (eval_rt ?\<pi> [] 0 ?\<beta>) = Confirmed \<longrightarrow>
             ooosat \<sigma> [] (Suc 0) (Prev ?I ?\<beta>)) \<and>
          (g (pwin ?\<pi> ?I (Suc 0) 0) (eval_rt ?\<pi> [] 0 ?\<beta>) = Refuted \<longrightarrow>
             \<not> ooosat \<sigma> [] (Suc 0) (Prev ?I ?\<beta>))"
      using g that unfolding sound_prev_def by blast
    thus ?thesis unfolding ew eb .
  qed
  have truth: "ooosat \<sigma> [] (Suc 0) (Prev ?I ?\<beta>) \<longleftrightarrow>
                 mem (\<tau> \<sigma> (Suc 0) - \<tau> \<sigma> 0) ?I \<and> (STR ''q'', []) \<in> \<Gamma> \<sigma> 0" for \<sigma>
    by (simp add: ooosat_def)
  show ?thesis
  proof (rule table2_le)
    fix a b assume gc: "g w y = Confirmed" and ca: "cons3 w a" and cb: "cons3 y b"
    obtain \<sigma> where e: "rembed ?\<pi> \<sigma>" and m: "mem (\<tau> \<sigma> (Suc 0) - \<tau> \<sigma> 0) ?I \<longleftrightarrow> a"
      and q: "\<forall>k < 2. (STR ''q'', []) \<in> \<Gamma> \<sigma> k \<longleftrightarrow> b"
      using ww_realise[OF ca cb] by blast
    have "ooosat \<sigma> [] (Suc 0) (Prev ?I ?\<beta>)" using s[OF e] gc by blast
    thus "a \<and> b" using truth m q by auto
  next
    fix a b assume gr: "g w y = Refuted" and ca: "cons3 w a" and cb: "cons3 y b"
    obtain \<sigma> where e: "rembed ?\<pi> \<sigma>" and m: "mem (\<tau> \<sigma> (Suc 0) - \<tau> \<sigma> 0) ?I \<longleftrightarrow> a"
      and q: "\<forall>k < 2. (STR ''q'', []) \<in> \<Gamma> \<sigma> k \<longleftrightarrow> b"
      using ww_realise[OF ca cb] by blast
    have "\<not> ooosat \<sigma> [] (Suc 0) (Prev ?I ?\<beta>)" using s[OF e] gr by blast
    thus "\<not> (a \<and> b)" using truth m q by auto
  qed
qed

theorem sound_next_le:
  assumes g: "sound_next g"
  shows "g w y = Open \<or> g w y = table2 (\<and>) w y"
proof -
  let ?\<pi> = "ww w y" and ?\<beta> = "Pred (STR ''q'') []" and ?I = "point 0"
  have ew: "fwin ?\<pi> ?I 0 (Suc 0) = w" by (rule fwin_ww)
  have eb: "eval_rt ?\<pi> [] (Suc 0) ?\<beta> = y" by (rule eval_rt_ww) simp
  have s: "(g w y = Confirmed \<longrightarrow> ooosat \<sigma> [] 0 (Next ?I ?\<beta>)) \<and>
           (g w y = Refuted \<longrightarrow> \<not> ooosat \<sigma> [] 0 (Next ?I ?\<beta>))"
    if "rembed ?\<pi> \<sigma>" for \<sigma>
  proof -
    have "(g (fwin ?\<pi> ?I 0 (Suc 0)) (eval_rt ?\<pi> [] (Suc 0) ?\<beta>) = Confirmed \<longrightarrow>
             ooosat \<sigma> [] 0 (Next ?I ?\<beta>)) \<and>
          (g (fwin ?\<pi> ?I 0 (Suc 0)) (eval_rt ?\<pi> [] (Suc 0) ?\<beta>) = Refuted \<longrightarrow>
             \<not> ooosat \<sigma> [] 0 (Next ?I ?\<beta>))"
      using g that unfolding sound_next_def by blast
    thus ?thesis unfolding ew eb .
  qed
  have truth: "ooosat \<sigma> [] 0 (Next ?I ?\<beta>) \<longleftrightarrow>
                 mem (\<tau> \<sigma> (Suc 0) - \<tau> \<sigma> 0) ?I \<and> (STR ''q'', []) \<in> \<Gamma> \<sigma> (Suc 0)" for \<sigma>
    by (simp add: ooosat_def)
  show ?thesis
  proof (rule table2_le)
    fix a b assume gc: "g w y = Confirmed" and ca: "cons3 w a" and cb: "cons3 y b"
    obtain \<sigma> where e: "rembed ?\<pi> \<sigma>" and m: "mem (\<tau> \<sigma> (Suc 0) - \<tau> \<sigma> 0) ?I \<longleftrightarrow> a"
      and q: "\<forall>k < 2. (STR ''q'', []) \<in> \<Gamma> \<sigma> k \<longleftrightarrow> b"
      using ww_realise[OF ca cb] by blast
    have "ooosat \<sigma> [] 0 (Next ?I ?\<beta>)" using s[OF e] gc by blast
    thus "a \<and> b" using truth m q by auto
  next
    fix a b assume gr: "g w y = Refuted" and ca: "cons3 w a" and cb: "cons3 y b"
    obtain \<sigma> where e: "rembed ?\<pi> \<sigma>" and m: "mem (\<tau> \<sigma> (Suc 0) - \<tau> \<sigma> 0) ?I \<longleftrightarrow> a"
      and q: "\<forall>k < 2. (STR ''q'', []) \<in> \<Gamma> \<sigma> k \<longleftrightarrow> b"
      using ww_realise[OF ca cb] by blast
    have "\<not> ooosat \<sigma> [] 0 (Next ?I ?\<beta>)" using s[OF e] gr by blast
    thus "\<not> (a \<and> b)" using truth m q by auto
  qed
qed

theorem Prev_rule_greatest:
  "sound_prev (table2 (\<and>)) \<and> (\<forall>g. sound_prev g \<longrightarrow> (\<forall>w y. g w y = Open \<or> g w y = table2 (\<and>) w y))"
proof (intro conjI allI impI)
  show "sound_prev (table2 (\<and>))"
    unfolding sound_prev_def
  proof (intro allI impI)
    fix \<pi> :: "(Formula.name \<times> event_data list) rtrace" and \<sigma> v j I \<beta>
    assume emb: "rembed \<pi> \<sigma>"
    show "(table2 (\<and>) (pwin \<pi> I (Suc j) j) (eval_rt \<pi> v j \<beta>) = Confirmed \<longrightarrow>
             ooosat \<sigma> v (Suc j) (Prev I \<beta>)) \<and>
          (table2 (\<and>) (pwin \<pi> I (Suc j) j) (eval_rt \<pi> v j \<beta>) = Refuted \<longrightarrow>
             \<not> ooosat \<sigma> v (Suc j) (Prev I \<beta>))"
      using eval_rt_sound[OF emb, of v "Suc j" "Prev I \<beta>"] unfolding eval_rt_Prev_table .
  qed
next
  fix g w y assume "sound_prev g"
  thus "g w y = Open \<or> g w y = table2 (\<and>) w y" by (rule sound_prev_le)
qed

theorem Next_rule_greatest:
  "sound_next (table2 (\<and>)) \<and> (\<forall>g. sound_next g \<longrightarrow> (\<forall>w y. g w y = Open \<or> g w y = table2 (\<and>) w y))"
proof (intro conjI allI impI)
  show "sound_next (table2 (\<and>))"
    unfolding sound_next_def
  proof (intro allI impI)
    fix \<pi> :: "(Formula.name \<times> event_data list) rtrace" and \<sigma> v i I \<beta>
    assume emb: "rembed \<pi> \<sigma>"
    show "(table2 (\<and>) (fwin \<pi> I i (Suc i)) (eval_rt \<pi> v (Suc i) \<beta>) = Confirmed \<longrightarrow>
             ooosat \<sigma> v i (Next I \<beta>)) \<and>
          (table2 (\<and>) (fwin \<pi> I i (Suc i)) (eval_rt \<pi> v (Suc i) \<beta>) = Refuted \<longrightarrow>
             \<not> ooosat \<sigma> v i (Next I \<beta>))"
      using eval_rt_sound[OF emb, of v i "Next I \<beta>"] unfolding eval_rt_Next_table .
  qed
next
  fix g w y assume "sound_next g"
  thus "g w y = Open \<or> g w y = table2 (\<and>) w y" by (rule sound_next_le)
qed

end
