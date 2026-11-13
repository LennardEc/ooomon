theory WindowOptimality
  imports Optimality Convergence
begin

text \<open>The rule of the evaluator for a window with many candidates reads the window of every
  candidate and the values of the arguments on the stretch the candidates span.  Every rule over
  these values that is sound on every trace is Open or agrees with the rule of the evaluator.  The
  proof realises the values on a fresh trace.  Its time-stamps give every candidate the window it
  has in the given trace, two nullary predicates carry the values of the arguments, and two
  completions settle the open windows either way.\<close>

section \<open>Restricted values\<close>

definition msk :: "(nat \<Rightarrow> bool) \<Rightarrow> (nat \<Rightarrow> value3) \<Rightarrow> nat \<Rightarrow> value3" where
  "msk P f k = (if P k then f k else Open)"

lemma msk_in [simp]: "P k \<Longrightarrow> msk P f k = f k"
  by (simp add: msk_def)

lemma msk_out [simp]: "\<not> P k \<Longrightarrow> msk P f k = Open"
  by (simp add: msk_def)

lemma msk_eq: "(\<And>k. P k \<Longrightarrow> f k = A k) \<Longrightarrow> (\<And>k. \<not> P k \<Longrightarrow> A k = Open) \<Longrightarrow> msk P f = A"
  by (auto simp: msk_def fun_eq_iff)

lemma cons3_notR: "cons3 x (x \<noteq> Refuted)"
  by (cases x) simp_all

text \<open>A rule for a window maps the time-point, the values of the windows of the candidates and
  the values of the two arguments to a value.  A rule for a past window reads the candidates and
  the arguments at or before the time-point.  A rule for a future window reads the candidates at
  or after the time-point and the arguments at the time-point and at the listed time-points
  after it.\<close>

type_synonym window_rule =
  "nat \<Rightarrow> (nat \<Rightarrow> value3) \<Rightarrow> (nat \<Rightarrow> value3) \<Rightarrow> (nat \<Rightarrow> value3) \<Rightarrow> value3"

definition past_app :: "window_rule \<Rightarrow> (Formula.name \<times> event_data list) rtrace \<Rightarrow>
    event_data list \<Rightarrow> nat \<Rightarrow> \<I> \<Rightarrow> tra \<Rightarrow> tra \<Rightarrow> value3" where
  "past_app g \<pi> v i I \<alpha> \<beta> = g i (msk (\<lambda>j. j \<le> i) (pwin \<pi> I i))
     (msk (\<lambda>k. k \<le> i) (\<lambda>k. eval_rt \<pi> v k \<alpha>)) (msk (\<lambda>j. j \<le> i) (\<lambda>j. eval_rt \<pi> v j \<beta>))"

definition fut_app :: "window_rule \<Rightarrow> (Formula.name \<times> event_data list) rtrace \<Rightarrow>
    event_data list \<Rightarrow> nat \<Rightarrow> \<I> \<Rightarrow> tra \<Rightarrow> tra \<Rightarrow> value3" where
  "fut_app g \<pi> v i I \<alpha> \<beta> = g i (msk (\<lambda>j. i \<le> j) (fwin \<pi> I i))
     (msk (\<lambda>k. i \<le> k \<and> (k = i \<or> k < rlength \<pi>)) (\<lambda>k. eval_rt \<pi> v k \<alpha>))
     (msk (\<lambda>k. i \<le> k \<and> (k = i \<or> k < rlength \<pi>)) (\<lambda>k. eval_rt \<pi> v k \<beta>))"

text \<open>A value is sound for a formula at a pair when every completion satisfies the formula there
  if the value is Confirmed and no completion does if it is Refuted.  A rule is sound when the
  value it computes is sound on every trace.\<close>

definition sound_val :: "(Formula.name \<times> event_data list) rtrace \<Rightarrow> event_data list \<Rightarrow> nat \<Rightarrow>
    tra \<Rightarrow> value3 \<Rightarrow> bool" where
  "sound_val \<pi> v i \<phi> x \<longleftrightarrow> (\<forall>\<sigma>. rembed \<pi> \<sigma> \<longrightarrow>
     (x = Confirmed \<longrightarrow> ooosat \<sigma> v i \<phi>) \<and> (x = Refuted \<longrightarrow> \<not> ooosat \<sigma> v i \<phi>))"

lemma sound_val_eval_rt: "sound_val \<pi> v i \<phi> (eval_rt \<pi> v i \<phi>)"
  unfolding sound_val_def using eval_rt_sound by blast

lemma sound_val_Open: "sound_val \<pi> v i \<phi> Open"
  by (simp add: sound_val_def)

definition sound_win :: "(tra \<Rightarrow> \<I> \<Rightarrow> tra \<Rightarrow> tra) \<Rightarrow>
    (window_rule \<Rightarrow> (Formula.name \<times> event_data list) rtrace \<Rightarrow> event_data list \<Rightarrow> nat \<Rightarrow>
     \<I> \<Rightarrow> tra \<Rightarrow> tra \<Rightarrow> value3) \<Rightarrow> window_rule \<Rightarrow> bool" where
  "sound_win opr app g \<longleftrightarrow>
     (\<forall>\<pi> v i I \<alpha> \<beta>. sound_val \<pi> v i (opr \<alpha> I \<beta>) (app g \<pi> v i I \<alpha> \<beta>))"

section \<open>The same time-stamps with other events\<close>

text \<open>The trace @{term "reface \<pi> n G St"} keeps the time-stamps of @{term \<pi>}, lists at least
  @{term n} time-points, carries the facts @{term G} and settles the pairs @{term St}.\<close>

lemma filter_snd_eq:
  "map snd ys = map snd xs \<Longrightarrow>
   map (\<lambda>x. the (snd x)) (filter (\<lambda>x. \<exists>y. snd x = Some y) ys) =
   map (\<lambda>x. the (snd x)) (filter (\<lambda>x. \<exists>y. snd x = Some y) xs)"
  by (induction ys arbitrary: xs) (auto simp: Cons_eq_map_conv)

lemma map_snd_nth: "map (\<lambda>k. snd (xs ! k)) [0..<length xs] = map snd xs"
  by (rule nth_equalityI) auto

lemma stamps_pad:
  assumes "length xs \<le> m"
  shows "filter (\<lambda>x. \<exists>y. snd x = Some y)
           (map (\<lambda>k. (G k, if k < length xs then snd (xs ! k) else None)) [0..<m]) =
         filter (\<lambda>x. \<exists>y. snd x = Some y) (map (\<lambda>k. (G k, snd (xs ! k))) [0..<length xs])"
proof -
  have u: "[0..<m] = [0..<length xs] @ [length xs..<m]"
    using upt_add_eq_append[of 0 "length xs" "m - length xs"] assms by simp
  have f1: "map (\<lambda>k. (G k, if k < length xs then snd (xs ! k) else None)) [0..<length xs] =
            map (\<lambda>k. (G k, snd (xs ! k))) [0..<length xs]"
    by (rule map_cong) auto
  have f2: "filter (\<lambda>x. \<exists>y. snd x = Some y)
              (map (\<lambda>k. (G k, if k < length xs then snd (xs ! k) else None)) [length xs..<m]) = []"
    by (auto simp: filter_empty_conv)
  show ?thesis unfolding u map_append filter_append f1 f2 by simp
qed

lemma sorted_reface:
  assumes "sorted (map (\<lambda>x. the (snd x)) (filter (\<lambda>x. \<exists>y. snd x = Some y) xs))"
  shows "sorted (map (\<lambda>x. the (snd x)) (filter (\<lambda>x. \<exists>y. snd x = Some y)
           (map (\<lambda>k. (G k, if k < length xs then snd (xs ! k) else None))
              [0..<max n (length xs)])))"
proof -
  have "map snd (map (\<lambda>k. (G k, snd (xs ! k))) [0..<length xs]) = map snd xs"
    by (simp add: o_def map_snd_nth)
  hence "map (\<lambda>x. the (snd x)) (filter (\<lambda>x. \<exists>y. snd x = Some y)
           (map (\<lambda>k. (G k, snd (xs ! k))) [0..<length xs])) =
         map (\<lambda>x. the (snd x)) (filter (\<lambda>x. \<exists>y. snd x = Some y) xs)"
    by (rule filter_snd_eq)
  moreover have "filter (\<lambda>x. \<exists>y. snd x = Some y)
      (map (\<lambda>k. (G k, if k < length xs then snd (xs ! k) else None)) [0..<max n (length xs)]) =
    filter (\<lambda>x. \<exists>y. snd x = Some y) (map (\<lambda>k. (G k, snd (xs ! k))) [0..<length xs])"
    by (rule stamps_pad) simp
  ultimately show ?thesis using assms by simp
qed

lift_definition reface :: "'a rtrace \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> 'a set) \<Rightarrow> ('a \<times> nat) set \<Rightarrow> 'a rtrace" is
  "\<lambda>p n G St. (map (\<lambda>k. (G k, if k < length (fst p) then snd (fst p ! k) else None))
                  [0..<max n (length (fst p))],
               {(x, k). (x, k) \<in> St \<and> k < max n (length (fst p))})"
  by (auto simp: o_def intro: sorted_reface)

lemma rlength_reface [simp]: "rlength (reface \<pi> n G St) = max n (rlength \<pi>)"
  by transfer auto

lemma r\<tau>_reface [simp]: "r\<tau> (reface \<pi> n G St) = r\<tau> \<pi>"
  by transfer (auto simp: fun_eq_iff)

lemma r\<Gamma>_reface: "r\<Gamma> (reface \<pi> n G St) i = (if i < max n (rlength \<pi>) then G i else {})"
  by transfer auto

lemma rsettled_reface:
  "rsettled (reface \<pi> n G St) = {(x, k). (x, k) \<in> St \<and> k < max n (rlength \<pi>)}"
  by transfer auto

lemma these_upto:
  assumes "rlength \<pi> \<le> m"
  shows "Option.these (r\<tau> \<pi> ` {x. tp \<le> x \<and> x < m}) =
         Option.these (r\<tau> \<pi> ` {x. tp \<le> x \<and> x < rlength \<pi>})"
proof (rule set_eqI)
  fix t
  show "t \<in> Option.these (r\<tau> \<pi> ` {x. tp \<le> x \<and> x < m}) \<longleftrightarrow>
        t \<in> Option.these (r\<tau> \<pi> ` {x. tp \<le> x \<and> x < rlength \<pi>})"
  proof
    assume "t \<in> Option.these (r\<tau> \<pi> ` {x. tp \<le> x \<and> x < m})"
    then obtain x where x: "tp \<le> x" and t: "r\<tau> \<pi> x = Some t" by (auto simp: in_these_eq)
    have "x < rlength \<pi>" using t by (intro r\<tau>_rlength) simp
    hence "Some t \<in> r\<tau> \<pi> ` {x. tp \<le> x \<and> x < rlength \<pi>}" using x t by (intro image_eqI[of _ _ x]) auto
    thus "t \<in> Option.these (r\<tau> \<pi> ` {x. tp \<le> x \<and> x < rlength \<pi>})" by (simp add: in_these_eq)
  next
    assume "t \<in> Option.these (r\<tau> \<pi> ` {x. tp \<le> x \<and> x < rlength \<pi>})"
    then obtain x where x: "tp \<le> x" "x < rlength \<pi>" and t: "r\<tau> \<pi> x = Some t"
      by (auto simp: in_these_eq)
    hence "Some t \<in> r\<tau> \<pi> ` {x. tp \<le> x \<and> x < m}" using assms by (intro image_eqI[of _ _ x]) auto
    thus "t \<in> Option.these (r\<tau> \<pi> ` {x. tp \<le> x \<and> x < m})" by (simp add: in_these_eq)
  qed
qed

lemma rlower_reface [simp]: "rlower (reface \<pi> n G St) = rlower \<pi>"
  by (simp add: rlower_def fun_eq_iff)

lemma rupper_reface [simp]: "rupper (reface \<pi> n G St) tp = rupper \<pi> tp"
  unfolding rupper_def r\<tau>_reface rlength_reface these_upto[OF max.cobounded2] ..

lemma all_gaps_reface [simp]: "all_gaps (reface \<pi> n G St) i j P = all_gaps \<pi> i j P"
  by (simp add: all_gaps_def)

lemma pbox_reface [simp]: "pbox (reface \<pi> n G St) = pbox \<pi>"
  by (simp add: pbox_def fun_eq_iff)

lemma fbox_reface [simp]: "fbox (reface \<pi> n G St) = fbox \<pi>"
  by (simp add: fbox_def fun_eq_iff)

lemma nreach_past_reface [simp]: "nreach_past (reface \<pi> n G St) = nreach_past \<pi>"
  by (simp add: nreach_past_def fun_eq_iff)

lemma nreach_reface [simp]: "nreach (reface \<pi> n G St) = nreach \<pi>"
  by (simp add: nreach_def fun_eq_iff)

lemma pwin_reface [simp]: "pwin (reface \<pi> n G St) = pwin \<pi>"
  by (simp add: pwin_def fun_eq_iff)

lemma fwin_reface [simp]: "fwin (reface \<pi> n G St) = fwin \<pi>"
  by (simp add: fwin_def fun_eq_iff)

section \<open>The witness\<close>

text \<open>Two nullary predicates carry the values of the two arguments.  The witness trace keeps the
  time-stamps, carries p() and q() where the values are Confirmed and settles them where the
  values are Refuted.  Its completions add p() and q() wherever the values allow.\<close>

abbreviation wp :: "Formula.name \<times> event_data list" where "wp \<equiv> (STR ''p'', [])"
abbreviation wq :: "Formula.name \<times> event_data list" where "wq \<equiv> (STR ''q'', [])"
abbreviation Pp :: tra where "Pp \<equiv> Pred (STR ''p'') []"
abbreviation Pq :: tra where "Pq \<equiv> Pred (STR ''q'') []"

lemma ooosat_Pp: "ooosat \<sigma> v k Pp \<longleftrightarrow> wp \<in> \<Gamma> \<sigma> k"
  by (simp add: ooosat_def)

lemma ooosat_Pq: "ooosat \<sigma> v k Pq \<longleftrightarrow> wq \<in> \<Gamma> \<sigma> k"
  by (simp add: ooosat_def)

lemma ooosat_Since:
  "ooosat \<sigma> v i (Since \<alpha> I \<beta>) \<longleftrightarrow>
     (\<exists>j\<le>i. mem (\<tau> \<sigma> i - \<tau> \<sigma> j) I \<and> ooosat \<sigma> v j \<beta> \<and> (\<forall>k \<in> {j<..i}. ooosat \<sigma> v k \<alpha>))"
  by (simp add: ooosat_def)

lemma ooosat_NegSince:
  "ooosat \<sigma> v i (NegSince \<alpha> I \<beta>) \<longleftrightarrow>
     (\<exists>j\<le>i. mem (\<tau> \<sigma> i - \<tau> \<sigma> j) I \<and> ooosat \<sigma> v j \<beta> \<and> (\<forall>k \<in> {j<..i}. \<not> ooosat \<sigma> v k \<alpha>))"
  by (simp add: ooosat_def)

lemma ooosat_Until:
  "ooosat \<sigma> v i (Until \<alpha> I \<beta>) \<longleftrightarrow>
     (\<exists>j\<ge>i. mem (\<tau> \<sigma> j - \<tau> \<sigma> i) I \<and> ooosat \<sigma> v j \<beta> \<and> (\<forall>k \<in> {i..<j}. ooosat \<sigma> v k \<alpha>))"
  by (simp add: ooosat_def)

lemma ooosat_NegUntil:
  "ooosat \<sigma> v i (NegUntil \<alpha> I \<beta>) \<longleftrightarrow>
     (\<exists>j\<ge>i. mem (\<tau> \<sigma> j - \<tau> \<sigma> i) I \<and> ooosat \<sigma> v j \<beta> \<and> (\<forall>k \<in> {i..<j}. \<not> ooosat \<sigma> v k \<alpha>))"
  by (simp add: ooosat_def)

definition wG :: "(nat \<Rightarrow> value3) \<Rightarrow> (nat \<Rightarrow> value3) \<Rightarrow> nat \<Rightarrow>
    (Formula.name \<times> event_data list) set" where
  "wG A B k = {x. (x = wp \<and> A k = Confirmed) \<or> (x = wq \<and> B k = Confirmed)}"

definition wSt :: "(nat \<Rightarrow> value3) \<Rightarrow> (nat \<Rightarrow> value3) \<Rightarrow>
    ((Formula.name \<times> event_data list) \<times> nat) set" where
  "wSt A B = {(x, k). (x = wp \<and> A k = Refuted) \<or> (x = wq \<and> B k = Refuted)}"

abbreviation wpi :: "(Formula.name \<times> event_data list) rtrace \<Rightarrow> nat \<Rightarrow>
    (nat \<Rightarrow> value3) \<Rightarrow> (nat \<Rightarrow> value3) \<Rightarrow> (Formula.name \<times> event_data list) rtrace" where
  "wpi \<pi> n A B \<equiv> reface \<pi> n (wG A B) (wSt A B)"

lemma eval_wpi_p:
  assumes "\<forall>k\<ge>n. A k = Open"
  shows "eval_rt (wpi \<pi> n A B) v k Pp = A k"
proof (cases "k < max n (rlength \<pi>)")
  case True thus ?thesis by (cases "A k") (auto simp: r\<Gamma>_reface rsettled_reface wG_def wSt_def)
next
  case False
  hence "A k = Open" using assms by simp
  thus ?thesis using False by (auto simp: r\<Gamma>_reface rsettled_reface wG_def wSt_def)
qed

lemma eval_wpi_q:
  assumes "\<forall>k\<ge>n. B k = Open"
  shows "eval_rt (wpi \<pi> n A B) v k Pq = B k"
proof (cases "k < max n (rlength \<pi>)")
  case True thus ?thesis by (cases "B k") (auto simp: r\<Gamma>_reface rsettled_reface wG_def wSt_def)
next
  case False
  hence "B k = Open" using assms by simp
  thus ?thesis using False by (auto simp: r\<Gamma>_reface rsettled_reface wG_def wSt_def)
qed

definition wE :: "(nat \<Rightarrow> bool) \<Rightarrow> (nat \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow>
    (Formula.name \<times> event_data list) set" where
  "wE a b k = {x. (x = wp \<and> a k) \<or> (x = wq \<and> b k)}"

abbreviation wsig :: "(Formula.name \<times> event_data list) rtrace \<Rightarrow> nat \<Rightarrow>
    (nat \<Rightarrow> value3) \<Rightarrow> (nat \<Rightarrow> value3) \<Rightarrow> (nat \<Rightarrow> bool) \<Rightarrow> (nat \<Rightarrow> bool) \<Rightarrow>
    (Formula.name \<times> event_data list) trace" where
  "wsig \<pi> n A B a b \<equiv> rwit (wpi \<pi> n A B) (wE a b)"

lemma rembed_wsig:
  assumes ca: "\<And>k. cons3 (A k) (a k)" and cb: "\<And>k. cons3 (B k) (b k)"
  shows "rembed (wpi \<pi> n A B) (wsig \<pi> n A B a b)"
proof (rule rembed_rwit)
  fix i x assume "x \<in> wE a b i"
  hence xa: "(x = wp \<and> a i) \<or> (x = wq \<and> b i)" by (simp add: wE_def)
  show "(x, i) \<notin> rsettled (wpi \<pi> n A B)"
  proof
    assume "(x, i) \<in> rsettled (wpi \<pi> n A B)"
    hence "(x = wp \<and> A i = Refuted) \<or> (x = wq \<and> B i = Refuted)"
      by (simp add: rsettled_reface wSt_def)
    thus False using xa ca[of i] cb[of i] by (auto simp: cons3_def)
  qed
qed

lemma wp_wsig:
  assumes "cons3 (A k) (a k)"
  shows "wp \<in> \<Gamma> (wsig \<pi> n A B a b) k \<longleftrightarrow> a k"
  using assms by (auto simp: r\<Gamma>_reface wG_def wE_def cons3_def)

lemma wq_wsig:
  assumes "cons3 (B k) (b k)"
  shows "wq \<in> \<Gamma> (wsig \<pi> n A B a b) k \<longleftrightarrow> b k"
  using assms by (auto simp: r\<Gamma>_reface wG_def wE_def cons3_def)

section \<open>Window values\<close>

text \<open>A window is Confirmed exactly when its candidate is certain and Refuted exactly when it is
  unreachable.\<close>

lemma pwin_C: "pwin \<pi> I i j = Confirmed \<longleftrightarrow> pbox \<pi> I i j"
  by (simp add: pwin_def)

lemma pwin_R: "j \<le> i \<Longrightarrow> pwin \<pi> I i j = Refuted \<longleftrightarrow> j \<notin> nreach_past \<pi> I i"
  using pbox_nreach_past[of \<pi> I i j] by (auto simp: pwin_def)

lemma fwin_C: "fwin \<pi> I i j = Confirmed \<longleftrightarrow> fbox \<pi> I i j"
  by (simp add: fwin_def)

lemma fwin_R: "i \<le> j \<Longrightarrow> fwin \<pi> I i j = Refuted \<longleftrightarrow> j \<notin> nreach \<pi> I i"
  using fbox_nreach[of \<pi> I i j] by (auto simp: fwin_def)

text \<open>With a finite right end, a certain future candidate is the time-point itself or listed, since
  an unlisted one admits time-stamps arbitrarily far beyond the window.\<close>

lemma fbox_listed:
  assumes r: "right I \<noteq> \<infinity>" and fb: "fbox \<pi> I i j"
  shows "j = i \<or> j < rlength \<pi>"
proof (rule ccontr)
  assume "\<not> (j = i \<or> j < rlength \<pi>)"
  hence ji: "i \<noteq> j" and "\<not> j < rlength \<pi>" by auto
  hence e: "{x. j \<le> x \<and> x < rlength \<pi>} = {}" by auto
  have up: "rupper \<pi> j = \<infinity>" unfolding rupper_def e by simp
  obtain b where b: "right I = enat b" using r by (cases "right I") auto
  obtain \<sigma> where emb: "rembed \<pi> \<sigma>" using rembed_exists by blast
  have t1: "rlower \<pi> i \<le> \<tau> \<sigma> i" by (rule rembed_rlower_le[OF emb])
  have t2: "enat (\<tau> \<sigma> i) \<le> rupper \<pi> i" by (rule rembed_le_rupper[OF emb])
  have "rlower \<pi> i \<le> \<tau> \<sigma> i \<longrightarrow> enat (\<tau> \<sigma> i) \<le> rupper \<pi> i \<longrightarrow>
        rlower \<pi> j \<le> rlower \<pi> j + \<tau> \<sigma> i + Suc b \<longrightarrow>
        enat (rlower \<pi> j + \<tau> \<sigma> i + Suc b) \<le> rupper \<pi> j \<longrightarrow>
        mem (rlower \<pi> j + \<tau> \<sigma> i + Suc b - \<tau> \<sigma> i) I"
    using fb ji unfolding fbox_def by blast
  hence "mem (rlower \<pi> j + \<tau> \<sigma> i + Suc b - \<tau> \<sigma> i) I" using t1 t2 up by simp
  thus False using b by simp
qed

section \<open>The tables of the windows\<close>

text \<open>The table of a past window confirms when some candidate with a Confirmed window has a
  Confirmed second argument and the first argument has the value @{term c} on the stretch after
  it.  It refutes when every candidate has a Refuted window, a Refuted second argument or the
  value @{term r} of the first argument on that stretch.  The table of a future window reads the
  stretch before the candidate.\<close>

definition ptab :: "value3 \<Rightarrow> value3 \<Rightarrow> window_rule" where
  "ptab c r i W A B =
     (if \<exists>j\<le>i. W j = Confirmed \<and> B j = Confirmed \<and> (\<forall>k \<in> {j<..i}. A k = c) then Confirmed
      else if \<forall>j\<le>i. W j = Refuted \<or> B j = Refuted \<or> (\<exists>k \<in> {j<..i}. A k = r) then Refuted
      else Open)"

definition ftab :: "value3 \<Rightarrow> value3 \<Rightarrow> window_rule" where
  "ftab c r i W A B =
     (if \<exists>j\<ge>i. W j = Confirmed \<and> B j = Confirmed \<and> (\<forall>k \<in> {i..<j}. A k = c) then Confirmed
      else if \<forall>j\<ge>i. W j = Refuted \<or> B j = Refuted \<or> (\<exists>k \<in> {i..<j}. A k = r) then Refuted
      else Open)"

abbreviation since_tab :: window_rule where "since_tab \<equiv> ptab Confirmed Refuted"
abbreviation negsince_tab :: window_rule where "negsince_tab \<equiv> ptab Refuted Confirmed"
abbreviation until_tab :: window_rule where "until_tab \<equiv> ftab Confirmed Refuted"
abbreviation neguntil_tab :: window_rule where "neguntil_tab \<equiv> ftab Refuted Confirmed"

lemma reach_past_iff:
  "(\<forall>j \<in> nreach_past \<pi> I i. X j) \<longleftrightarrow> (\<forall>j\<le>i. pwin \<pi> I i j = Refuted \<or> X j)"
proof
  assume h: "\<forall>j \<in> nreach_past \<pi> I i. X j"
  show "\<forall>j\<le>i. pwin \<pi> I i j = Refuted \<or> X j"
  proof (intro allI impI)
    fix j assume ji: "j \<le> i"
    show "pwin \<pi> I i j = Refuted \<or> X j" using h pwin_R[OF ji] by blast
  qed
next
  assume h: "\<forall>j\<le>i. pwin \<pi> I i j = Refuted \<or> X j"
  show "\<forall>j \<in> nreach_past \<pi> I i. X j"
  proof
    fix j assume j: "j \<in> nreach_past \<pi> I i"
    have ji: "j \<le> i" using j by (simp add: nreach_past_def)
    show "X j" using h ji pwin_R[OF ji] j by blast
  qed
qed

lemma reach_fut_iff:
  "(\<forall>j \<in> nreach \<pi> I i. X j) \<longleftrightarrow> (\<forall>j\<ge>i. fwin \<pi> I i j = Refuted \<or> X j)"
proof
  assume h: "\<forall>j \<in> nreach \<pi> I i. X j"
  show "\<forall>j\<ge>i. fwin \<pi> I i j = Refuted \<or> X j"
  proof (intro allI impI)
    fix j assume ij: "i \<le> j"
    show "fwin \<pi> I i j = Refuted \<or> X j" using h fwin_R[OF ij] by blast
  qed
next
  assume h: "\<forall>j\<ge>i. fwin \<pi> I i j = Refuted \<or> X j"
  show "\<forall>j \<in> nreach \<pi> I i. X j"
  proof
    fix j assume j: "j \<in> nreach \<pi> I i"
    have ij: "i \<le> j" using j by (simp add: nreach_def)
    show "X j" using h ij fwin_R[OF ij] j by blast
  qed
qed

lemma eval_rt_Since_tab:
  "eval_rt \<pi> v i (Since \<alpha> I \<beta>) =
     since_tab i (pwin \<pi> I i) (\<lambda>k. eval_rt \<pi> v k \<alpha>) (\<lambda>j. eval_rt \<pi> v j \<beta>)"
  unfolding ptab_def eval_rt.simps pwin_C[symmetric]
    reach_past_iff[where X = "\<lambda>j. eval_rt \<pi> v j \<beta> = Refuted \<or>
      (\<exists>k \<in> {j<..i}. eval_rt \<pi> v k \<alpha> = Refuted)"]
  by simp

lemma eval_rt_NegSince_tab:
  "eval_rt \<pi> v i (NegSince \<alpha> I \<beta>) =
     negsince_tab i (pwin \<pi> I i) (\<lambda>k. eval_rt \<pi> v k \<alpha>) (\<lambda>j. eval_rt \<pi> v j \<beta>)"
  unfolding ptab_def eval_rt.simps pwin_C[symmetric]
    reach_past_iff[where X = "\<lambda>j. eval_rt \<pi> v j \<beta> = Refuted \<or>
      (\<exists>k \<in> {j<..i}. eval_rt \<pi> v k \<alpha> = Confirmed)"]
  by simp

lemma eval_rt_Until_tab:
  "eval_rt \<pi> v i (Until \<alpha> I \<beta>) =
     until_tab i (fwin \<pi> I i) (\<lambda>k. eval_rt \<pi> v k \<alpha>) (\<lambda>j. eval_rt \<pi> v j \<beta>)"
  unfolding ftab_def eval_rt.simps fwin_C[symmetric]
    reach_fut_iff[where X = "\<lambda>j. eval_rt \<pi> v j \<beta> = Refuted \<or>
      (\<exists>k \<in> {i..<j}. eval_rt \<pi> v k \<alpha> = Refuted)"]
  by simp

lemma eval_rt_NegUntil_tab:
  "eval_rt \<pi> v i (NegUntil \<alpha> I \<beta>) =
     neguntil_tab i (fwin \<pi> I i) (\<lambda>k. eval_rt \<pi> v k \<alpha>) (\<lambda>j. eval_rt \<pi> v j \<beta>)"
  unfolding ftab_def eval_rt.simps fwin_C[symmetric]
    reach_fut_iff[where X = "\<lambda>j. eval_rt \<pi> v j \<beta> = Refuted \<or>
      (\<exists>k \<in> {i..<j}. eval_rt \<pi> v k \<alpha> = Confirmed)"]
  by simp

text \<open>A table reads the arguments only at the candidates whose window is not Refuted and on the
  stretch they span.\<close>

lemma ptab_cong:
  assumes w: "\<And>j. j \<le> i \<Longrightarrow> W j = W' j"
      and ba: "\<And>j. j \<le> i \<Longrightarrow> W j \<noteq> Refuted \<Longrightarrow> B j = B' j \<and> (\<forall>k \<in> {j<..i}. A k = A' k)"
  shows "ptab c r i W A B = ptab c r i W' A' B'"
proof -
  have cj: "(W j = Confirmed \<and> B j = Confirmed \<and> (\<forall>k \<in> {j<..i}. A k = c)) \<longleftrightarrow>
            (W' j = Confirmed \<and> B' j = Confirmed \<and> (\<forall>k \<in> {j<..i}. A' k = c))"
    and rj: "(W j = Refuted \<or> B j = Refuted \<or> (\<exists>k \<in> {j<..i}. A k = r)) \<longleftrightarrow>
             (W' j = Refuted \<or> B' j = Refuted \<or> (\<exists>k \<in> {j<..i}. A' k = r))"
    if j: "j \<le> i" for j
  proof -
    have ww: "W j = W' j" by (rule w[OF j])
    show "(W j = Confirmed \<and> B j = Confirmed \<and> (\<forall>k \<in> {j<..i}. A k = c)) \<longleftrightarrow>
          (W' j = Confirmed \<and> B' j = Confirmed \<and> (\<forall>k \<in> {j<..i}. A' k = c))"
    proof (cases "W j = Refuted")
      case True
      hence "W' j = Refuted" using ww by simp
      thus ?thesis using True by simp
    next
      case False
      hence bj: "B j = B' j" and ak: "\<forall>k \<in> {j<..i}. A k = A' k" using ba[OF j] by simp_all
      show ?thesis using ww bj ak by simp
    qed
    show "(W j = Refuted \<or> B j = Refuted \<or> (\<exists>k \<in> {j<..i}. A k = r)) \<longleftrightarrow>
          (W' j = Refuted \<or> B' j = Refuted \<or> (\<exists>k \<in> {j<..i}. A' k = r))"
    proof (cases "W j = Refuted")
      case True
      hence "W' j = Refuted" using ww by simp
      thus ?thesis using True by simp
    next
      case False
      hence bj: "B j = B' j" and ak: "\<forall>k \<in> {j<..i}. A k = A' k" using ba[OF j] by simp_all
      show ?thesis using ww bj ak by simp
    qed
  qed
  have C: "(\<exists>j\<le>i. W j = Confirmed \<and> B j = Confirmed \<and> (\<forall>k \<in> {j<..i}. A k = c)) \<longleftrightarrow>
           (\<exists>j\<le>i. W' j = Confirmed \<and> B' j = Confirmed \<and> (\<forall>k \<in> {j<..i}. A' k = c))"
    using cj by blast
  have R: "(\<forall>j\<le>i. W j = Refuted \<or> B j = Refuted \<or> (\<exists>k \<in> {j<..i}. A k = r)) \<longleftrightarrow>
           (\<forall>j\<le>i. W' j = Refuted \<or> B' j = Refuted \<or> (\<exists>k \<in> {j<..i}. A' k = r))"
    using rj by blast
  show ?thesis unfolding ptab_def C R ..
qed

lemma ftab_cong:
  assumes w: "\<And>j. i \<le> j \<Longrightarrow> W j = W' j"
      and ba: "\<And>j. i \<le> j \<Longrightarrow> W j \<noteq> Refuted \<Longrightarrow> B j = B' j \<and> (\<forall>k \<in> {i..<j}. A k = A' k)"
  shows "ftab c r i W A B = ftab c r i W' A' B'"
proof -
  have cj: "(W j = Confirmed \<and> B j = Confirmed \<and> (\<forall>k \<in> {i..<j}. A k = c)) \<longleftrightarrow>
            (W' j = Confirmed \<and> B' j = Confirmed \<and> (\<forall>k \<in> {i..<j}. A' k = c))"
    and rj: "(W j = Refuted \<or> B j = Refuted \<or> (\<exists>k \<in> {i..<j}. A k = r)) \<longleftrightarrow>
             (W' j = Refuted \<or> B' j = Refuted \<or> (\<exists>k \<in> {i..<j}. A' k = r))"
    if j: "i \<le> j" for j
  proof -
    have ww: "W j = W' j" by (rule w[OF j])
    show "(W j = Confirmed \<and> B j = Confirmed \<and> (\<forall>k \<in> {i..<j}. A k = c)) \<longleftrightarrow>
          (W' j = Confirmed \<and> B' j = Confirmed \<and> (\<forall>k \<in> {i..<j}. A' k = c))"
    proof (cases "W j = Refuted")
      case True
      hence "W' j = Refuted" using ww by simp
      thus ?thesis using True by simp
    next
      case False
      hence bj: "B j = B' j" and ak: "\<forall>k \<in> {i..<j}. A k = A' k" using ba[OF j] by simp_all
      show ?thesis using ww bj ak by simp
    qed
    show "(W j = Refuted \<or> B j = Refuted \<or> (\<exists>k \<in> {i..<j}. A k = r)) \<longleftrightarrow>
          (W' j = Refuted \<or> B' j = Refuted \<or> (\<exists>k \<in> {i..<j}. A' k = r))"
    proof (cases "W j = Refuted")
      case True
      hence "W' j = Refuted" using ww by simp
      thus ?thesis using True by simp
    next
      case False
      hence bj: "B j = B' j" and ak: "\<forall>k \<in> {i..<j}. A k = A' k" using ba[OF j] by simp_all
      show ?thesis using ww bj ak by simp
    qed
  qed
  have C: "(\<exists>j\<ge>i. W j = Confirmed \<and> B j = Confirmed \<and> (\<forall>k \<in> {i..<j}. A k = c)) \<longleftrightarrow>
           (\<exists>j\<ge>i. W' j = Confirmed \<and> B' j = Confirmed \<and> (\<forall>k \<in> {i..<j}. A' k = c))"
    using cj by blast
  have R: "(\<forall>j\<ge>i. W j = Refuted \<or> B j = Refuted \<or> (\<exists>k \<in> {i..<j}. A k = r)) \<longleftrightarrow>
           (\<forall>j\<ge>i. W' j = Refuted \<or> B' j = Refuted \<or> (\<exists>k \<in> {i..<j}. A' k = r))"
    using rj by blast
  show ?thesis unfolding ftab_def C R ..
qed

text \<open>From less informative values the table of a future window computes a value that is Open
  or agrees.\<close>

lemma ftab_mono:
  assumes cr: "c \<noteq> Open" "r \<noteq> Open" "c \<noteq> r"
      and w: "\<And>j. W j = Open \<or> W j = W' j" and a: "\<And>k. A k = Open \<or> A k = A' k"
      and b: "\<And>j. B j = Open \<or> B j = B' j"
  shows "ftab c r i W A B = Open \<or> ftab c r i W A B = ftab c r i W' A' B'"
proof -
  have wC: "W' j = Confirmed" if "W j = Confirmed" for j using w[of j] that by auto
  have wR: "W' j = Refuted" if "W j = Refuted" for j using w[of j] that by auto
  have bC: "B' j = Confirmed" if "B j = Confirmed" for j using b[of j] that by auto
  have bR: "B' j = Refuted" if "B j = Refuted" for j using b[of j] that by auto
  have ac: "A' k = c" if "A k = c" for k using a[of k] that cr(1) by auto
  have ar: "A' k = r" if "A k = r" for k using a[of k] that cr(2) by auto
  show ?thesis
  proof (cases "\<exists>j\<ge>i. W j = Confirmed \<and> B j = Confirmed \<and> (\<forall>k \<in> {i..<j}. A k = c)")
    case True
    hence c': "\<exists>j\<ge>i. W' j = Confirmed \<and> B' j = Confirmed \<and> (\<forall>k \<in> {i..<j}. A' k = c)"
      using wC bC ac by blast
    show ?thesis unfolding ftab_def if_P[OF True] if_P[OF c'] by simp
  next
    case nc: False
    show ?thesis
    proof (cases "\<forall>j\<ge>i. W j = Refuted \<or> B j = Refuted \<or> (\<exists>k \<in> {i..<j}. A k = r)")
      case True
      hence r': "\<forall>j\<ge>i. W' j = Refuted \<or> B' j = Refuted \<or> (\<exists>k \<in> {i..<j}. A' k = r)"
        using wR bR ar by blast
      have nc': "\<not> (\<exists>j\<ge>i. W' j = Confirmed \<and> B' j = Confirmed \<and> (\<forall>k \<in> {i..<j}. A' k = c))"
        using r' cr(3) by fastforce
      show ?thesis
        unfolding ftab_def if_not_P[OF nc] if_P[OF True] if_not_P[OF nc'] if_P[OF r'] by simp
    next
      case False
      show ?thesis unfolding ftab_def if_not_P[OF nc] if_not_P[OF False] by simp
    qed
  qed
qed

section \<open>The rules of the evaluator\<close>

text \<open>Read through the restricted values, the evaluator applies the tables.  For the past windows
  nothing is lost.  For the future windows the values beyond the listed time-points are lost,
  and the rule is Open or agrees with the evaluator.\<close>

lemma past_app_since: "past_app since_tab \<pi> v i I \<alpha> \<beta> = eval_rt \<pi> v i (Since \<alpha> I \<beta>)"
  unfolding past_app_def eval_rt_Since_tab by (rule ptab_cong) simp_all

lemma past_app_negsince:
  "past_app negsince_tab \<pi> v i I \<alpha> \<beta> = eval_rt \<pi> v i (NegSince \<alpha> I \<beta>)"
  unfolding past_app_def eval_rt_NegSince_tab by (rule ptab_cong) simp_all

lemma fut_app_until:
  "fut_app until_tab \<pi> v i I \<alpha> \<beta> = Open \<or>
   fut_app until_tab \<pi> v i I \<alpha> \<beta> = eval_rt \<pi> v i (Until \<alpha> I \<beta>)"
  unfolding fut_app_def eval_rt_Until_tab by (rule ftab_mono) (auto simp: msk_def)

lemma fut_app_neguntil:
  "fut_app neguntil_tab \<pi> v i I \<alpha> \<beta> = Open \<or>
   fut_app neguntil_tab \<pi> v i I \<alpha> \<beta> = eval_rt \<pi> v i (NegUntil \<alpha> I \<beta>)"
  unfolding fut_app_def eval_rt_NegUntil_tab by (rule ftab_mono) (auto simp: msk_def)

lemma sound_val_le: "x = Open \<or> x = eval_rt \<pi> v i \<phi> \<Longrightarrow> sound_val \<pi> v i \<phi> x"
  by (auto simp: sound_val_Open sound_val_eval_rt)

lemma sound_since_tab: "sound_win Since past_app since_tab"
  unfolding sound_win_def past_app_since by (intro allI) (rule sound_val_eval_rt)

lemma sound_negsince_tab: "sound_win NegSince past_app negsince_tab"
  unfolding sound_win_def past_app_negsince by (intro allI) (rule sound_val_eval_rt)

lemma sound_until_tab: "sound_win Until fut_app until_tab"
  unfolding sound_win_def by (intro allI sound_val_le fut_app_until)

lemma sound_neguntil_tab: "sound_win NegUntil fut_app neguntil_tab"
  unfolding sound_win_def by (intro allI sound_val_le fut_app_neguntil)


section \<open>Bounds of the admissible time-stamps\<close>

lemma rlower_le_rupper: "enat (rlower \<pi> k) \<le> rupper \<pi> k"
proof -
  obtain \<sigma> where e: "rembed \<pi> \<sigma>" using rembed_exists by blast
  have "enat (rlower \<pi> k) \<le> enat (\<tau> \<sigma> k)" using rembed_rlower_le[OF e, of k] by simp
  also have "\<dots> \<le> rupper \<pi> k" by (rule rembed_le_rupper[OF e])
  finally show ?thesis .
qed

lemma le_rlower:
  assumes kj: "k \<le> j" and t: "r\<tau> \<pi> k = Some t"
  shows "t \<le> rlower \<pi> j"
proof -
  have fin: "finite (insert 0 (Option.these (r\<tau> \<pi> ` {x. x \<le> j})))"
    by (simp add: Option.these_def)
  have "Some t \<in> r\<tau> \<pi> ` {x. x \<le> j}" using kj t by (intro image_eqI[of _ _ k]) auto
  hence "t \<in> insert 0 (Option.these (r\<tau> \<pi> ` {x. x \<le> j}))" by (simp add: in_these_eq)
  thus ?thesis unfolding rlower_def by (rule Max_ge[OF fin])
qed

lemma rlower_le:
  assumes c: "\<And>k t. k \<le> j \<Longrightarrow> r\<tau> \<pi> k = Some t \<Longrightarrow> t \<le> c"
  shows "rlower \<pi> j \<le> c"
proof -
  have fin: "finite (insert 0 (Option.these (r\<tau> \<pi> ` {x. x \<le> j})))"
    by (simp add: Option.these_def)
  have "y \<le> c" if "y \<in> insert 0 (Option.these (r\<tau> \<pi> ` {x. x \<le> j}))" for y
    using that c by (auto simp: in_these_eq)
  thus ?thesis unfolding rlower_def using fin by (subst Max_le_iff) auto
qed

lemma rupper_le:
  assumes jk: "j \<le> k" and t: "r\<tau> \<pi> k = Some t"
  shows "rupper \<pi> j \<le> enat t"
proof -
  have k: "k < rlength \<pi>" using t by (intro r\<tau>_rlength) simp
  have "{x. j \<le> x \<and> x < rlength \<pi>} = {j ..< rlength \<pi>}" by auto
  hence fin: "finite (insert \<infinity> (enat ` (Option.these (r\<tau> \<pi> ` {x. x \<ge> j \<and> x < rlength \<pi>}))))"
    by (simp add: Option.these_def)
  have "Some t \<in> r\<tau> \<pi> ` {x. x \<ge> j \<and> x < rlength \<pi>}" using jk k t by (intro image_eqI[of _ _ k]) auto
  hence "enat t \<in> insert \<infinity> (enat ` (Option.these (r\<tau> \<pi> ` {x. x \<ge> j \<and> x < rlength \<pi>})))"
    by (simp add: in_these_eq)
  thus ?thesis unfolding rupper_def by (rule Min_le[OF fin])
qed

lemma le_rupper:
  assumes c: "\<And>k t. j \<le> k \<Longrightarrow> r\<tau> \<pi> k = Some t \<Longrightarrow> c \<le> t"
  shows "enat c \<le> rupper \<pi> j"
proof -
  have "{x. j \<le> x \<and> x < rlength \<pi>} = {j ..< rlength \<pi>}" by auto
  hence fin: "finite (insert \<infinity> (enat ` (Option.these (r\<tau> \<pi> ` {x. x \<ge> j \<and> x < rlength \<pi>}))))"
    by (simp add: Option.these_def)
  have "enat c \<le> y" if "y \<in> insert \<infinity> (enat ` (Option.these (r\<tau> \<pi> ` {x. x \<ge> j \<and> x < rlength \<pi>})))"
    for y using that c by (auto simp: in_these_eq)
  thus ?thesis unfolding rupper_def using fin by (subst Min_ge_iff) auto
qed

lemma rupper_mono_tp:
  assumes jj: "j \<le> j'"
  shows "rupper \<pi> j \<le> rupper \<pi> j'"
proof -
  have "rupper \<pi> j \<le> y" if "y \<in> insert \<infinity> (enat ` (Option.these (r\<tau> \<pi> ` {x. x \<ge> j' \<and> x < rlength \<pi>})))"
    for y
  proof -
    show ?thesis
    proof (cases "y = \<infinity>")
      case True thus ?thesis by simp
    next
      case False
      have "y \<in> enat ` (Option.these (r\<tau> \<pi> ` {x. x \<ge> j' \<and> x < rlength \<pi>}))" using that False by simp
      then obtain t where yt: "y = enat t" and tt: "t \<in> Option.these (r\<tau> \<pi> ` {x. x \<ge> j' \<and> x < rlength \<pi>})"
        by blast
      have "Some t \<in> r\<tau> \<pi> ` {x. x \<ge> j' \<and> x < rlength \<pi>}" using tt by (simp add: in_these_eq)
      then obtain k where k: "j' \<le> k" and kt: "Some t = r\<tau> \<pi> k" by blast
      have "rupper \<pi> j \<le> enat t" by (rule rupper_le[of j k]) (use jj k kt in simp_all)
      thus ?thesis using yt by simp
    qed
  qed
  moreover have "{x. j' \<le> x \<and> x < rlength \<pi>} = {j' ..< rlength \<pi>}" by auto
  hence "finite (insert \<infinity> (enat ` (Option.these (r\<tau> \<pi> ` {x. x \<ge> j' \<and> x < rlength \<pi>}))))"
    by (simp add: Option.these_def)
  ultimately show ?thesis unfolding rupper_def[of \<pi> j'] by (subst Min_ge_iff) auto
qed

section \<open>The differences a window admits\<close>

text \<open>For @{term "j \<le> i"} the admissible time-stamps of @{term i} and @{term j} differ by at
  least @{term "dlo \<pi> i j"} and by at most @{term "dhi \<pi> i j"}, and every difference in between
  is admissible.\<close>

definition dlo :: "'a rtrace \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "dlo \<pi> i j = (case rupper \<pi> j of enat u \<Rightarrow> rlower \<pi> i - u | \<infinity> \<Rightarrow> 0)"

definition dhi :: "'a rtrace \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> enat" where
  "dhi \<pi> i j = rupper \<pi> i - enat (rlower \<pi> j)"

lemma dlo_le_dhi:
  assumes ji: "j \<le> i"
  shows "enat (dlo \<pi> i j) \<le> dhi \<pi> i j"
proof -
  have li: "enat (rlower \<pi> i) \<le> rupper \<pi> i" and lj: "enat (rlower \<pi> j) \<le> rupper \<pi> j"
    by (rule rlower_le_rupper)+
  show ?thesis
  proof (cases "rupper \<pi> j")
    case (enat u)
    show ?thesis
    proof (cases "rupper \<pi> i")
      case (enat w)
      thus ?thesis using li lj \<open>rupper \<pi> j = enat u\<close> by (simp add: dlo_def dhi_def)
    next
      case infinity thus ?thesis using \<open>rupper \<pi> j = enat u\<close> by (simp add: dlo_def dhi_def)
    qed
  next
    case infinity thus ?thesis by (simp add: dlo_def flip: zero_enat_def)
  qed
qed

lemma box_diff:
  assumes ji: "j \<le> i"
  shows "(\<forall>\<tau> \<tau>'. rlower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> rupper \<pi> i \<longrightarrow>
            rlower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> rupper \<pi> j \<longrightarrow> P (\<tau> - \<tau>')) \<longleftrightarrow>
         (\<forall>d. dlo \<pi> i j \<le> d \<longrightarrow> enat d \<le> dhi \<pi> i j \<longrightarrow> P d)"
proof
  assume H: "\<forall>\<tau> \<tau>'. rlower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> rupper \<pi> i \<longrightarrow>
               rlower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> rupper \<pi> j \<longrightarrow> P (\<tau> - \<tau>')"
  show "\<forall>d. dlo \<pi> i j \<le> d \<longrightarrow> enat d \<le> dhi \<pi> i j \<longrightarrow> P d"
  proof (intro allI impI)
    fix d assume d1: "dlo \<pi> i j \<le> d" and d2: "enat d \<le> dhi \<pi> i j"
    have li: "enat (rlower \<pi> i) \<le> rupper \<pi> i" and lj: "enat (rlower \<pi> j) \<le> rupper \<pi> j"
      by (rule rlower_le_rupper)+
    have lji: "rlower \<pi> j \<le> rlower \<pi> i" using ji by (rule rlower_mono_tp)
    show "P d"
    proof (cases "rlower \<pi> i \<le> rlower \<pi> j + d")
      case True
      have u: "enat (rlower \<pi> j + d) \<le> rupper \<pi> i"
      proof (cases "rupper \<pi> i")
        case (enat w)
        hence "d \<le> w - rlower \<pi> j" using d2 by (simp add: dhi_def)
        moreover have "rlower \<pi> j \<le> w" using li lji enat by simp
        ultimately show ?thesis using enat by simp
      qed simp
      have "P (rlower \<pi> j + d - rlower \<pi> j)"
        by (rule H[rule_format]) (use True u lj in simp_all)
      thus ?thesis by simp
    next
      case False
      have u: "enat (rlower \<pi> i - d) \<le> rupper \<pi> j"
      proof (cases "rupper \<pi> j")
        case (enat u)
        hence "rlower \<pi> i - u \<le> d" using d1 by (simp add: dlo_def)
        thus ?thesis using enat by simp
      qed simp
      have "P (rlower \<pi> i - (rlower \<pi> i - d))"
        by (rule H[rule_format]) (use False u li in simp_all)
      moreover have "rlower \<pi> i - (rlower \<pi> i - d) = d" using False by simp
      ultimately show ?thesis by simp
    qed
  qed
next
  assume H: "\<forall>d. dlo \<pi> i j \<le> d \<longrightarrow> enat d \<le> dhi \<pi> i j \<longrightarrow> P d"
  show "\<forall>\<tau> \<tau>'. rlower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> rupper \<pi> i \<longrightarrow>
          rlower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> rupper \<pi> j \<longrightarrow> P (\<tau> - \<tau>')"
  proof (intro allI impI)
    fix \<tau> \<tau>'
    assume t1: "rlower \<pi> i \<le> \<tau>" and t2: "enat \<tau> \<le> rupper \<pi> i"
      and t3: "rlower \<pi> j \<le> \<tau>'" and t4: "enat \<tau>' \<le> rupper \<pi> j"
    have "dlo \<pi> i j \<le> \<tau> - \<tau>'"
    proof (cases "rupper \<pi> j")
      case (enat u)
      hence "\<tau>' \<le> u" using t4 by simp
      thus ?thesis using enat t1 by (simp add: dlo_def)
    qed (simp add: dlo_def)
    moreover have "enat (\<tau> - \<tau>') \<le> dhi \<pi> i j"
    proof (cases "rupper \<pi> i")
      case (enat w)
      hence "\<tau> \<le> w" using t2 by simp
      thus ?thesis using enat t3 by (simp add: dhi_def)
    qed (simp add: dhi_def)
    ultimately show "P (\<tau> - \<tau>')" using H by blast
  qed
qed

lemma box_diff_mem:
  assumes ji: "j \<le> i"
  shows "(\<forall>\<tau> \<tau>'. rlower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> rupper \<pi> i \<longrightarrow>
            rlower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> rupper \<pi> j \<longrightarrow> mem (\<tau> - \<tau>') I) \<longleftrightarrow>
         left I \<le> dlo \<pi> i j \<and> dhi \<pi> i j \<le> right I"
  unfolding box_diff[OF ji, where P = "\<lambda>d. mem d I"]
proof
  assume H: "\<forall>d. dlo \<pi> i j \<le> d \<longrightarrow> enat d \<le> dhi \<pi> i j \<longrightarrow> mem d I"
  have ne: "enat (dlo \<pi> i j) \<le> dhi \<pi> i j" by (rule dlo_le_dhi[OF ji])
  have l: "left I \<le> dlo \<pi> i j" using H ne by blast
  have r: "dhi \<pi> i j \<le> right I"
  proof (cases "dhi \<pi> i j")
    case (enat y)
    hence "dlo \<pi> i j \<le> y" using ne by simp
    hence "mem y I" using H enat by simp
    thus ?thesis using enat by simp
  next
    case infinity
    show ?thesis
    proof (cases "right I")
      case (enat b)
      have "mem (max (dlo \<pi> i j) (Suc b)) I" using H infinity by simp
      thus ?thesis using enat by simp
    qed simp
  qed
  show "left I \<le> dlo \<pi> i j \<and> dhi \<pi> i j \<le> right I" using l r by simp
next
  assume "left I \<le> dlo \<pi> i j \<and> dhi \<pi> i j \<le> right I"
  thus "\<forall>d. dlo \<pi> i j \<le> d \<longrightarrow> enat d \<le> dhi \<pi> i j \<longrightarrow> mem d I"
    using order_trans by fastforce
qed

lemma box_diff_out:
  assumes ji: "j \<le> i"
  shows "(\<forall>\<tau> \<tau>'. rlower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> rupper \<pi> i \<longrightarrow>
            rlower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> rupper \<pi> j \<longrightarrow> \<not> mem (\<tau> - \<tau>') I) \<longleftrightarrow>
         \<not> (enat (dlo \<pi> i j) \<le> right I \<and> enat (left I) \<le> dhi \<pi> i j)"
  unfolding box_diff[OF ji, where P = "\<lambda>d. \<not> mem d I"]
proof
  assume H: "\<forall>d. dlo \<pi> i j \<le> d \<longrightarrow> enat d \<le> dhi \<pi> i j \<longrightarrow> \<not> mem d I"
  show "\<not> (enat (dlo \<pi> i j) \<le> right I \<and> enat (left I) \<le> dhi \<pi> i j)"
  proof
    assume c: "enat (dlo \<pi> i j) \<le> right I \<and> enat (left I) \<le> dhi \<pi> i j"
    have ne: "enat (dlo \<pi> i j) \<le> dhi \<pi> i j" by (rule dlo_le_dhi[OF ji])
    have lr: "enat (left I) \<le> right I" by (rule left_right)
    have "dlo \<pi> i j \<le> max (dlo \<pi> i j) (left I)" by simp
    moreover have "enat (max (dlo \<pi> i j) (left I)) \<le> dhi \<pi> i j" using c ne by (simp add: max_def)
    ultimately have "\<not> mem (max (dlo \<pi> i j) (left I)) I" using H by blast
    moreover have "mem (max (dlo \<pi> i j) (left I)) I" using c lr by (simp add: max_def)
    ultimately show False by contradiction
  qed
next
  assume H: "\<not> (enat (dlo \<pi> i j) \<le> right I \<and> enat (left I) \<le> dhi \<pi> i j)"
  show "\<forall>d. dlo \<pi> i j \<le> d \<longrightarrow> enat d \<le> dhi \<pi> i j \<longrightarrow> \<not> mem d I"
  proof (intro allI impI notI)
    fix d assume d1: "dlo \<pi> i j \<le> d" and d2: "enat d \<le> dhi \<pi> i j" and m: "mem d I"
    have "enat (dlo \<pi> i j) \<le> enat d" using d1 by simp
    also have "\<dots> \<le> right I" using m by simp
    finally have r: "enat (dlo \<pi> i j) \<le> right I" .
    have "enat (left I) \<le> enat d" using m by simp
    also have "\<dots> \<le> dhi \<pi> i j" by (rule d2)
    finally have l: "enat (left I) \<le> dhi \<pi> i j" .
    show False using H r l by blast
  qed
qed

lemma dlo_anti:
  assumes "j \<le> j'"
  shows "dlo \<pi> i j' \<le> dlo \<pi> i j"
proof -
  have u: "rupper \<pi> j \<le> rupper \<pi> j'" using assms by (rule rupper_mono_tp)
  show ?thesis
  proof (cases "rupper \<pi> j'")
    case (enat u')
    then obtain u where "rupper \<pi> j = enat u" and "u \<le> u'" using u by (cases "rupper \<pi> j") auto
    thus ?thesis using enat by (simp add: dlo_def)
  qed (simp add: dlo_def)
qed

lemma dhi_anti:
  assumes "j \<le> j'"
  shows "dhi \<pi> i j' \<le> dhi \<pi> i j"
proof -
  have "rlower \<pi> j \<le> rlower \<pi> j'" using assms by (rule rlower_mono_tp)
  thus ?thesis by (cases "rupper \<pi> i") (simp_all add: dhi_def)
qed

lemma dlo_mono:
  assumes "j \<le> j'"
  shows "dlo \<pi> j i \<le> dlo \<pi> j' i"
proof -
  have "rlower \<pi> j \<le> rlower \<pi> j'" using assms by (rule rlower_mono_tp)
  thus ?thesis by (cases "rupper \<pi> i") (simp_all add: dlo_def)
qed

lemma dhi_mono:
  assumes "j \<le> j'"
  shows "dhi \<pi> j i \<le> dhi \<pi> j' i"
proof -
  have "rupper \<pi> j \<le> rupper \<pi> j'" using assms by (rule rupper_mono_tp)
  thus ?thesis by (cases "rupper \<pi> j"; cases "rupper \<pi> j'") (simp_all add: dhi_def)
qed

section \<open>The windows through the differences\<close>

lemma pwin_diag: "pwin \<pi> I i i = (if mem 0 I then Confirmed else Refuted)"
proof (cases "mem 0 I")
  case True thus ?thesis by (simp add: pwin_def pbox_def)
next
  case False
  have nb: "\<not> pbox \<pi> I i i"
  proof
    assume "pbox \<pi> I i i"
    hence "mem (\<tau> \<sigma> i - \<tau> \<sigma> i) I" if "rembed \<pi> \<sigma>" for \<sigma> using that by (rule pbox_rembed)
    thus False using False rembed_exists by fastforce
  qed
  have "all_gaps \<pi> i i (\<lambda>d. \<not> mem d I)" using False by (simp add: all_gaps_def)
  thus ?thesis using False nb by (simp add: pwin_def nreach_past_def)
qed

lemma fwin_diag: "fwin \<pi> I i i = (if mem 0 I then Confirmed else Refuted)"
proof (cases "mem 0 I")
  case True thus ?thesis by (simp add: fwin_def fbox_def)
next
  case False
  have nb: "\<not> fbox \<pi> I i i"
  proof
    assume "fbox \<pi> I i i"
    hence "mem (\<tau> \<sigma> i - \<tau> \<sigma> i) I" if "rembed \<pi> \<sigma>" for \<sigma> using that by (rule fbox_rembed)
    thus False using False rembed_exists by fastforce
  qed
  have "all_gaps \<pi> i i (\<lambda>d. \<not> mem d I)" using False by (simp add: all_gaps_def)
  thus ?thesis using False nb by (simp add: fwin_def nreach_def)
qed

lemma pwin_diff:
  assumes ji: "j < i"
  shows "pwin \<pi> I i j =
    (if left I \<le> dlo \<pi> i j \<and> dhi \<pi> i j \<le> right I then Confirmed
     else if enat (dlo \<pi> i j) \<le> right I \<and> enat (left I) \<le> dhi \<pi> i j then Open else Refuted)"
proof -
  have j: "j \<le> i" "i \<noteq> j" using ji by auto
  have pb: "pbox \<pi> I i j \<longleftrightarrow> left I \<le> dlo \<pi> i j \<and> dhi \<pi> i j \<le> right I"
    unfolding pbox_def using j box_diff_mem[OF j(1), of \<pi> I] by simp
  have nr: "j \<in> nreach_past \<pi> I i \<longleftrightarrow> enat (dlo \<pi> i j) \<le> right I \<and> enat (left I) \<le> dhi \<pi> i j"
  proof -
    have "j \<in> nreach_past \<pi> I i \<longleftrightarrow> \<not> (\<forall>\<tau> \<tau>'. rlower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> rupper \<pi> i \<longrightarrow>
            rlower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> rupper \<pi> j \<longrightarrow> \<not> mem (\<tau> - \<tau>') I)"
      unfolding nreach_past_def all_gaps_def using j by simp
    thus ?thesis unfolding box_diff_out[OF j(1)] by simp
  qed
  show ?thesis unfolding pwin_def pb nr by simp
qed

lemma fwin_diff:
  assumes ij: "i < j"
  shows "fwin \<pi> I i j =
    (if left I \<le> dlo \<pi> j i \<and> dhi \<pi> j i \<le> right I then Confirmed
     else if enat (dlo \<pi> j i) \<le> right I \<and> enat (left I) \<le> dhi \<pi> j i then Open else Refuted)"
proof -
  have j: "i \<le> j" "i \<noteq> j" using ij by auto
  have sw: "(\<forall>\<tau> \<tau>'. rlower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> rupper \<pi> i \<longrightarrow>
               rlower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> rupper \<pi> j \<longrightarrow> mem (\<tau>' - \<tau>) I) \<longleftrightarrow>
            (\<forall>\<tau> \<tau>'. rlower \<pi> j \<le> \<tau> \<longrightarrow> enat \<tau> \<le> rupper \<pi> j \<longrightarrow>
               rlower \<pi> i \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> rupper \<pi> i \<longrightarrow> mem (\<tau> - \<tau>') I)"
    by blast
  have pb: "fbox \<pi> I i j \<longleftrightarrow> left I \<le> dlo \<pi> j i \<and> dhi \<pi> j i \<le> right I"
  proof -
    have "fbox \<pi> I i j \<longleftrightarrow> (\<forall>\<tau> \<tau>'. rlower \<pi> i \<le> \<tau> \<longrightarrow> enat \<tau> \<le> rupper \<pi> i \<longrightarrow>
            rlower \<pi> j \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> rupper \<pi> j \<longrightarrow> mem (\<tau>' - \<tau>) I)"
      unfolding fbox_def using j by simp
    thus ?thesis unfolding sw box_diff_mem[OF j(1)] .
  qed
  have nr: "j \<in> nreach \<pi> I i \<longleftrightarrow> enat (dlo \<pi> j i) \<le> right I \<and> enat (left I) \<le> dhi \<pi> j i"
  proof -
    have "j \<in> nreach \<pi> I i \<longleftrightarrow> \<not> (\<forall>\<tau> \<tau>'. rlower \<pi> j \<le> \<tau> \<longrightarrow> enat \<tau> \<le> rupper \<pi> j \<longrightarrow>
            rlower \<pi> i \<le> \<tau>' \<longrightarrow> enat \<tau>' \<le> rupper \<pi> i \<longrightarrow> \<not> mem (\<tau> - \<tau>') I)"
      unfolding nreach_def all_gaps_def using j by simp
    thus ?thesis unfolding box_diff_out[OF j(1)] by simp
  qed
  show ?thesis unfolding fwin_def pb nr by simp
qed

section \<open>The shape of the past windows\<close>

lemma pwin_C_diff:
  assumes "j < i"
  shows "pwin \<pi> I i j = Confirmed \<longleftrightarrow> left I \<le> dlo \<pi> i j \<and> dhi \<pi> i j \<le> right I"
  by (simp add: pwin_diff[OF assms])

lemma pwin_reach_diff:
  assumes ji: "j < i"
  shows "pwin \<pi> I i j \<noteq> Refuted \<longleftrightarrow> enat (dlo \<pi> i j) \<le> right I \<and> enat (left I) \<le> dhi \<pi> i j"
proof -
  have ne: "enat (dlo \<pi> i j) \<le> dhi \<pi> i j" using ji by (intro dlo_le_dhi) simp
  have lr: "enat (left I) \<le> right I" by (rule left_right)
  have c: "enat (dlo \<pi> i j) \<le> right I \<and> enat (left I) \<le> dhi \<pi> i j"
    if "left I \<le> dlo \<pi> i j" and "dhi \<pi> i j \<le> right I"
  proof
    show "enat (dlo \<pi> i j) \<le> right I" using ne that(2) by (rule order_trans)
    have "enat (left I) \<le> enat (dlo \<pi> i j)" using that(1) by simp
    thus "enat (left I) \<le> dhi \<pi> i j" using ne by (rule order_trans)
  qed
  show ?thesis unfolding pwin_diff[OF ji] using c by auto
qed

lemma pwin_diag_C: "pwin \<pi> I i i = Confirmed \<longleftrightarrow> left I = 0"
  by (simp add: pwin_diag flip: zero_enat_def)

lemma pwin_diag_R: "pwin \<pi> I i i = Refuted \<longleftrightarrow> 0 < left I"
  by (simp add: pwin_diag flip: zero_enat_def)

lemma pwin_reach_between:
  assumes j12: "j1 < j2" and j23: "j2 < j3" and j3i: "j3 \<le> i"
      and r1: "pwin \<pi> I i j1 \<noteq> Refuted" and r3: "pwin \<pi> I i j3 \<noteq> Refuted"
  shows "pwin \<pi> I i j2 \<noteq> Refuted"
proof -
  have j1: "j1 < i" and j2: "j2 < i" using j12 j23 j3i by simp_all
  have "enat (dlo \<pi> i j2) \<le> enat (dlo \<pi> i j1)" using j12 by (simp add: dlo_anti)
  also have "\<dots> \<le> right I" using pwin_reach_diff[OF j1, where \<pi> = \<pi> and I = I] r1 by simp
  finally have a: "enat (dlo \<pi> i j2) \<le> right I" .
  have b: "enat (left I) \<le> dhi \<pi> i j2"
  proof (cases "j3 = i")
    case True
    hence "left I = 0" using r3 pwin_diag_R[of \<pi> I i] by simp
    thus ?thesis by (simp flip: zero_enat_def)
  next
    case False
    hence j3: "j3 < i" using j3i by simp
    have "enat (left I) \<le> dhi \<pi> i j3" using pwin_reach_diff[OF j3, where \<pi> = \<pi> and I = I] r3 by simp
    also have "\<dots> \<le> dhi \<pi> i j2" using j23 by (simp add: dhi_anti)
    finally show ?thesis .
  qed
  show ?thesis using pwin_reach_diff[OF j2, where \<pi> = \<pi> and I = I] a b by simp
qed

lemma pwin_C_between:
  assumes j12: "j1 < j2" and j23: "j2 < j3" and j3i: "j3 \<le> i"
      and c1: "pwin \<pi> I i j1 = Confirmed" and c3: "pwin \<pi> I i j3 = Confirmed"
  shows "pwin \<pi> I i j2 = Confirmed"
proof -
  have j1: "j1 < i" and j2: "j2 < i" using j12 j23 j3i by simp_all
  have "dhi \<pi> i j2 \<le> dhi \<pi> i j1" using j12 by (simp add: dhi_anti)
  also have "\<dots> \<le> right I" using pwin_C_diff[OF j1, where \<pi> = \<pi> and I = I] c1 by simp
  finally have a: "dhi \<pi> i j2 \<le> right I" .
  have b: "left I \<le> dlo \<pi> i j2"
  proof (cases "j3 = i")
    case True
    hence "left I = 0" using c3 pwin_diag_C[of \<pi> I i] by simp
    thus ?thesis by simp
  next
    case False
    hence j3: "j3 < i" using j3i by simp
    have "left I \<le> dlo \<pi> i j3" using pwin_C_diff[OF j3, where \<pi> = \<pi> and I = I] c3 by simp
    also have "\<dots> \<le> dlo \<pi> i j2" using j23 by (simp add: dlo_anti)
    finally show ?thesis .
  qed
  show ?thesis using pwin_C_diff[OF j2, where \<pi> = \<pi> and I = I] a b by simp
qed

text \<open>An unreachable candidate before a reachable one, or an open candidate before a certain one,
  needs a finite right end.  A reachable candidate before an unreachable one, or a certain
  candidate before an open one, needs a positive left end.\<close>

lemma pwin_old_bounded:
  assumes j12: "j1 < j2" and j2i: "j2 \<le> i"
      and r1: "pwin \<pi> I i j1 = Refuted" and r2: "pwin \<pi> I i j2 \<noteq> Refuted"
  shows "right I \<noteq> \<infinity>"
proof
  assume inf: "right I = \<infinity>"
  have j1: "j1 < i" using j12 j2i by simp
  have l1: "\<not> enat (left I) \<le> dhi \<pi> i j1" using pwin_reach_diff[OF j1, where \<pi> = \<pi> and I = I] r1 inf by simp
  show False
  proof (cases "j2 = i")
    case True
    hence "left I = 0" using r2 pwin_diag_R[of \<pi> I i] by simp
    thus False using l1 by (simp flip: zero_enat_def)
  next
    case False
    hence j2: "j2 < i" using j2i by simp
    have "enat (left I) \<le> dhi \<pi> i j2" using pwin_reach_diff[OF j2, where \<pi> = \<pi> and I = I] r2 by simp
    also have "\<dots> \<le> dhi \<pi> i j1" using j12 by (simp add: dhi_anti)
    finally show False using l1 by simp
  qed
qed

lemma pwin_open_bounded:
  assumes j12: "j1 < j2" and j2i: "j2 \<le> i"
      and o1: "pwin \<pi> I i j1 = Open" and c2: "pwin \<pi> I i j2 = Confirmed"
  shows "right I \<noteq> \<infinity>"
proof
  assume inf: "right I = \<infinity>"
  have j1: "j1 < i" using j12 j2i by simp
  have "left I \<le> dlo \<pi> i j2 \<or> j2 = i \<and> left I = 0"
    using c2 pwin_C_diff[of j2 i \<pi> I] pwin_diag_C[of \<pi> I i] j2i by (cases "j2 = i") auto
  hence "left I \<le> dlo \<pi> i j1"
  proof
    assume "left I \<le> dlo \<pi> i j2"
    also have "dlo \<pi> i j2 \<le> dlo \<pi> i j1" using j12 by (simp add: dlo_anti)
    finally show ?thesis .
  qed simp
  hence "pwin \<pi> I i j1 = Confirmed" using pwin_C_diff[OF j1, where \<pi> = \<pi> and I = I] inf by simp
  thus False using o1 by simp
qed

lemma pwin_new_positive:
  assumes j12: "j1 < j2" and j2i: "j2 \<le> i"
      and r1: "pwin \<pi> I i j1 \<noteq> Refuted" and r2: "pwin \<pi> I i j2 = Refuted"
  shows "0 < left I"
proof (rule ccontr)
  assume "\<not> 0 < left I"
  hence l0: "left I = 0" by simp
  have j1: "j1 < i" using j12 j2i by simp
  show False
  proof (cases "j2 = i")
    case True thus False using r2 l0 pwin_diag_R[of \<pi> I i] by simp
  next
    case False
    hence j2: "j2 < i" using j2i by simp
    have "\<not> enat (dlo \<pi> i j2) \<le> right I" using pwin_reach_diff[OF j2, where \<pi> = \<pi> and I = I] r2 l0 by (simp flip: zero_enat_def)
    moreover have "enat (dlo \<pi> i j2) \<le> enat (dlo \<pi> i j1)" using j12 by (simp add: dlo_anti)
    moreover have "enat (dlo \<pi> i j1) \<le> right I" using pwin_reach_diff[OF j1, where \<pi> = \<pi> and I = I] r1 by simp
    ultimately show False using order_trans by blast
  qed
qed

lemma pwin_open_positive:
  assumes j12: "j1 < j2" and j2i: "j2 \<le> i"
      and c1: "pwin \<pi> I i j1 = Confirmed" and o2: "pwin \<pi> I i j2 = Open"
  shows "0 < left I"
proof -
  have j2: "j2 < i" using o2 j2i pwin_diag[of \<pi> I i] by (cases "j2 = i") (auto split: if_splits)
  have j1: "j1 < i" using j12 j2 by simp
  have "dhi \<pi> i j2 \<le> dhi \<pi> i j1" using j12 by (simp add: dhi_anti)
  also have "\<dots> \<le> right I" using pwin_C_diff[OF j1, where \<pi> = \<pi> and I = I] c1 by simp
  finally have "dhi \<pi> i j2 \<le> right I" .
  hence "\<not> left I \<le> dlo \<pi> i j2" using pwin_C_diff[OF j2, where \<pi> = \<pi> and I = I] o2 by auto
  thus ?thesis by simp
qed

lemma pwin_all_C:
  assumes "left I = 0" and "right I = \<infinity>" and "j \<le> i"
  shows "pwin \<pi> I i j = Confirmed"
proof (cases "j = i")
  case True thus ?thesis using assms(1) by (simp add: pwin_diag_C)
next
  case False
  hence "j < i" using assms(3) by simp
  thus ?thesis using assms(1,2) by (simp add: pwin_C_diff)
qed

section \<open>A trace with chosen time-stamps\<close>

definition dmono :: "nat \<Rightarrow> (nat \<Rightarrow> nat option) \<Rightarrow> bool" where
  "dmono n T \<longleftrightarrow> (\<forall>k1 k2 t1 t2. k1 \<le> k2 \<longrightarrow> k2 < n \<longrightarrow> T k1 = Some t1 \<longrightarrow> T k2 = Some t2 \<longrightarrow> t1 \<le> t2)"

lemma sorted_skel:
  assumes "dmono n T"
  shows "sorted (map (\<lambda>x. the (snd x)) (filter (\<lambda>x. \<exists>y. snd x = Some y)
           (map (\<lambda>k. (G k, T k)) [0..<n])))"
  using assms
proof (induction n)
  case 0 thus ?case by simp
next
  case (Suc n)
  have dm: "dmono n T" using Suc.prems unfolding dmono_def by auto
  have IH: "sorted (map (\<lambda>x. the (snd x)) (filter (\<lambda>x. \<exists>y. snd x = Some y)
              (map (\<lambda>k. (G k, T k)) [0..<n])))"
    by (rule Suc.IH[OF dm])
  show ?case
  proof (cases "T n")
    case None thus ?thesis using IH by simp
  next
    case (Some t)
    have le: "x \<le> t" if "x \<in> set (map (\<lambda>x. the (snd x)) (filter (\<lambda>x. \<exists>y. snd x = Some y)
                (map (\<lambda>k. (G k, T k)) [0..<n])))" for x
    proof -
      from that obtain k u where k: "k < n" and ku: "T k = Some u" and xu: "x = u" by auto
      have kn: "k \<le> n" and nn: "n < Suc n" using k by simp_all
      show ?thesis using Suc.prems Some ku xu kn nn unfolding dmono_def by blast
    qed
    show ?thesis using IH le Some by (auto simp: sorted_append)
  qed
qed

lift_definition skel :: "nat \<Rightarrow> (nat \<Rightarrow> nat option) \<Rightarrow> 'a rtrace" is
  "\<lambda>n T. (if dmono n T then map (\<lambda>k. ({}, T k)) [0..<n] else [], {})"
  by (auto simp: o_def intro: sorted_skel)

lemma rlength_skel: "dmono n T \<Longrightarrow> rlength (skel n T) = n"
  by transfer simp

lemma r\<tau>_skel: "dmono n T \<Longrightarrow> r\<tau> (skel n T) k = (if k < n then T k else None)"
  by transfer simp

section \<open>The witness of a past window\<close>

definition bnd :: "\<I> \<Rightarrow> nat" where
  "bnd I = (case right I of enat b \<Rightarrow> b | \<infinity> \<Rightarrow> 0)"

lemma right_bnd:
  assumes "right I \<noteq> \<infinity>"
  shows "right I = enat (bnd I)" and "left I \<le> bnd I"
proof -
  obtain b where b: "right I = enat b" using assms by (cases "right I") auto
  show "right I = enat (bnd I)" using b by (simp add: bnd_def)
  have "enat (left I) \<le> right I" by (rule left_right)
  thus "left I \<le> bnd I" using b by (simp add: bnd_def)
qed

text \<open>The witness dates the time-point at @{term "left I + bnd I + 2"}.  A certain candidate
  sits at @{term "bnd I + 2"}, an unreachable candidate before a reachable one at
  @{term "left I + 1"}, the other unreachable candidates at @{term "bnd I + 3"}, and an open
  candidate has no time-stamp.\<close>

definition pstamp :: "'a rtrace \<Rightarrow> \<I> \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat option" where
  "pstamp \<pi> I i k =
     (if k = i then Some (left I + bnd I + 2)
      else if pwin \<pi> I i k = Confirmed then Some (bnd I + 2)
      else if pwin \<pi> I i k = Refuted then
        (if \<exists>j. k < j \<and> j \<le> i \<and> pwin \<pi> I i j \<noteq> Refuted then Some (left I + 1) else Some (bnd I + 3))
      else None)"

abbreviation pskel :: "'a rtrace \<Rightarrow> \<I> \<Rightarrow> nat \<Rightarrow> 'a rtrace" where
  "pskel \<pi> I i \<equiv> skel (Suc i) (pstamp \<pi> I i)"

definition old :: "'a rtrace \<Rightarrow> \<I> \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "old \<pi> I i k \<longleftrightarrow> (\<exists>j. k < j \<and> j \<le> i \<and> pwin \<pi> I i j \<noteq> Refuted)"

lemma old_later: "old \<pi> I i k2 \<Longrightarrow> k1 < k2 \<Longrightarrow> old \<pi> I i k1"
  unfolding old_def using less_trans by blast

lemma old_reach: "pwin \<pi> I i k2 \<noteq> Refuted \<Longrightarrow> k1 < k2 \<Longrightarrow> k2 \<le> i \<Longrightarrow> old \<pi> I i k1"
  unfolding old_def by blast

lemma old_between:
  assumes "pwin \<pi> I i k1 \<noteq> Refuted" and "k1 < k2" and "old \<pi> I i k2"
  shows "pwin \<pi> I i k2 \<noteq> Refuted"
proof -
  obtain j where j: "k2 < j" "j \<le> i" "pwin \<pi> I i j \<noteq> Refuted" using assms(3) by (auto simp: old_def)
  show ?thesis by (rule pwin_reach_between[OF assms(2) j(1) j(2) assms(1) j(3)])
qed

lemma old_bounded:
  assumes "k < i" and "pwin \<pi> I i k = Refuted" and "old \<pi> I i k"
  shows "right I = enat (bnd I)" and "left I \<le> bnd I"
proof -
  obtain j where j: "k < j" "j \<le> i" "pwin \<pi> I i j \<noteq> Refuted" using assms(3) by (auto simp: old_def)
  have "right I \<noteq> \<infinity>" by (rule pwin_old_bounded[OF j(1,2) assms(2) j(3)])
  thus "right I = enat (bnd I)" and "left I \<le> bnd I" by (rule right_bnd)+
qed

lemma new_positive:
  assumes "k \<le> i" and "pwin \<pi> I i k = Refuted" and "\<not> old \<pi> I i k"
  shows "0 < left I"
proof (cases "k = i")
  case True thus ?thesis using assms(2) pwin_diag_R[of \<pi> I i] by simp
next
  case False
  hence "pwin \<pi> I i i = Refuted" using assms by (auto simp: old_def)
  thus ?thesis using pwin_diag_R[of \<pi> I i] by simp
qed

lemma pstamp_cases:
  assumes "k < i" and "pstamp \<pi> I i k = Some t"
  shows "(pwin \<pi> I i k = Confirmed \<and> t = bnd I + 2) \<or>
         (pwin \<pi> I i k = Refuted \<and> old \<pi> I i k \<and> t = left I + 1) \<or>
         (pwin \<pi> I i k = Refuted \<and> \<not> old \<pi> I i k \<and> t = bnd I + 3)"
  using assms by (auto simp: pstamp_def old_def split: if_splits)

lemma pstamp_None: "k < i \<Longrightarrow> pstamp \<pi> I i k = None \<longleftrightarrow> pwin \<pi> I i k = Open"
  by (cases "pwin \<pi> I i k") (auto simp: pstamp_def)

lemma pstamp_le_top:
  assumes "k \<le> i" and "pstamp \<pi> I i k = Some t"
  shows "t \<le> left I + bnd I + 2"
proof (cases "k = i")
  case True thus ?thesis using assms(2) by (simp add: pstamp_def)
next
  case False
  hence ki: "k < i" using assms(1) by simp
  show ?thesis
    using pstamp_cases[OF ki assms(2)]
  proof (elim disjE conjE)
    assume r: "pwin \<pi> I i k = Refuted" and n: "\<not> old \<pi> I i k" and t: "t = bnd I + 3"
    have "0 < left I" by (rule new_positive[OF assms(1) r n])
    thus ?thesis using t by simp
  qed simp_all
qed

lemma dmono_pstamp: "dmono (Suc i) (pstamp \<pi> I i)"
  unfolding dmono_def
proof (intro allI impI)
  fix k1 k2 t1 t2
  assume k12: "k1 \<le> k2" and k2: "k2 < Suc i"
    and t1: "pstamp \<pi> I i k1 = Some t1" and t2: "pstamp \<pi> I i k2 = Some t2"
  show "t1 \<le> t2"
  proof (cases "k1 = k2")
    case True thus ?thesis using t1 t2 by simp
  next
    case False
    hence k1: "k1 < k2" using k12 by simp
    hence k1i: "k1 < i" using k2 by simp
    show ?thesis
    proof (cases "k2 = i")
      case True
      hence "t2 = left I + bnd I + 2" using t2 by (simp add: pstamp_def)
      thus ?thesis using pstamp_le_top[of k1 i \<pi> I t1] k1i t1 by simp
    next
      case False
      hence k2i: "k2 < i" using k2 by simp
      show ?thesis
        using pstamp_cases[OF k1i t1]
      proof (elim disjE conjE)
        assume c1: "pwin \<pi> I i k1 = Confirmed" and v1: "t1 = bnd I + 2"
        show ?thesis
          using pstamp_cases[OF k2i t2]
        proof (elim disjE conjE)
          assume r2: "pwin \<pi> I i k2 = Refuted" and o2: "old \<pi> I i k2"
          have "pwin \<pi> I i k1 \<noteq> Refuted" using c1 by simp
          hence "pwin \<pi> I i k2 \<noteq> Refuted" by (rule old_between[OF _ k1 o2])
          thus ?thesis using r2 by simp
        qed (simp_all add: v1)
      next
        assume r1: "pwin \<pi> I i k1 = Refuted" and o1: "old \<pi> I i k1" and v1: "t1 = left I + 1"
        have ab: "left I \<le> bnd I" by (rule old_bounded(2)[OF k1i r1 o1])
        show ?thesis using pstamp_cases[OF k2i t2] ab v1 by auto
      next
        assume r1: "pwin \<pi> I i k1 = Refuted" and n1: "\<not> old \<pi> I i k1" and v1: "t1 = bnd I + 3"
        show ?thesis
          using pstamp_cases[OF k2i t2]
        proof (elim disjE conjE)
          assume c2: "pwin \<pi> I i k2 = Confirmed"
          have "pwin \<pi> I i k2 \<noteq> Refuted" using c2 by simp
          hence "old \<pi> I i k1" by (rule old_reach[OF _ k1]) (use k2i in simp)
          thus ?thesis using n1 by simp
        next
          assume r2: "pwin \<pi> I i k2 = Refuted" and o2: "old \<pi> I i k2"
          have "old \<pi> I i k1" by (rule old_later[OF o2 k1])
          thus ?thesis using n1 by simp
        qed (simp add: v1)
      qed
    qed
  qed
qed

lemma pskel_\<tau>:
  "r\<tau> (pskel \<pi> I i) k = (if k \<le> i then pstamp \<pi> I i k else None)"
  using r\<tau>_skel[OF dmono_pstamp, of i \<pi> I k] by (simp add: less_Suc_eq_le)

lemma pskel_dated:
  assumes "k \<le> i" and "pstamp \<pi> I i k = Some t"
  shows "rlower (pskel \<pi> I i) k = t" and "rupper (pskel \<pi> I i) k = enat t"
proof -
  have d: "r\<tau> (pskel \<pi> I i) k = Some t" using assms by (simp add: pskel_\<tau>)
  show "rlower (pskel \<pi> I i) k = t" using d by (rule rlower_eq_known)
  show "rupper (pskel \<pi> I i) k = enat t" using d by (rule rupper_eq_known)
qed

lemma pskel_top:
  shows "rlower (pskel \<pi> I i) i = left I + bnd I + 2"
    and "rupper (pskel \<pi> I i) i = enat (left I + bnd I + 2)"
  by (rule pskel_dated; simp add: pstamp_def)+

text \<open>Around an open candidate the neighbouring time-stamps bound the admissible ones.\<close>

lemma open_dated_lt:
  assumes ji: "j < i" and o: "pwin \<pi> I i j = Open" and kt: "pstamp \<pi> I i k = Some t"
  shows "k \<noteq> j"
  using kt o pstamp_None[OF ji, of \<pi> I] by auto

lemma open_lo:
  assumes ji: "j < i" and o: "pwin \<pi> I i j = Open"
  shows "rlower (pskel \<pi> I i) j \<le> bnd I + 2"
proof (rule rlower_le)
  fix k t assume kj: "k \<le> j" and kt: "r\<tau> (pskel \<pi> I i) k = Some t"
  have ki: "k < i" using kj ji by simp
  have pk: "pstamp \<pi> I i k = Some t" using kt ki by (simp add: pskel_\<tau>)
  have kj': "k < j" using kj open_dated_lt[OF ji o pk] by simp
  show "t \<le> bnd I + 2"
    using pstamp_cases[OF ki pk]
  proof (elim disjE conjE)
    assume r: "pwin \<pi> I i k = Refuted" and ok: "old \<pi> I i k" and t: "t = left I + 1"
    have "left I \<le> bnd I" by (rule old_bounded(2)[OF ki r ok])
    thus ?thesis using t by simp
  next
    assume "pwin \<pi> I i k = Refuted" and n: "\<not> old \<pi> I i k"
    have "old \<pi> I i k" by (rule old_reach[of \<pi> I i j]) (use o kj' ji in simp_all)
    thus ?thesis using n by simp
  qed simp
qed

lemma open_lo_old:
  assumes ji: "j < i" and o: "pwin \<pi> I i j = Open" and nc: "\<forall>k<j. pwin \<pi> I i k \<noteq> Confirmed"
  shows "rlower (pskel \<pi> I i) j \<le> left I + 1"
proof (rule rlower_le)
  fix k t assume kj: "k \<le> j" and kt: "r\<tau> (pskel \<pi> I i) k = Some t"
  have ki: "k < i" using kj ji by simp
  have pk: "pstamp \<pi> I i k = Some t" using kt ki by (simp add: pskel_\<tau>)
  have kj': "k < j" using kj open_dated_lt[OF ji o pk] by simp
  show "t \<le> left I + 1"
    using pstamp_cases[OF ki pk]
  proof (elim disjE conjE)
    assume "pwin \<pi> I i k = Confirmed" thus ?thesis using nc kj' by simp
  next
    assume "pwin \<pi> I i k = Refuted" and n: "\<not> old \<pi> I i k"
    have "old \<pi> I i k" by (rule old_reach[of \<pi> I i j]) (use o kj' ji in simp_all)
    thus ?thesis using n by simp
  qed simp
qed

lemma open_hi:
  assumes ji: "j < i" and o: "pwin \<pi> I i j = Open"
  shows "enat (bnd I + 2) \<le> rupper (pskel \<pi> I i) j"
proof (rule le_rupper)
  fix k t assume jk: "j \<le> k" and kt: "r\<tau> (pskel \<pi> I i) k = Some t"
  have ki: "k \<le> i" using kt by (simp add: pskel_\<tau> split: if_splits)
  have pk: "pstamp \<pi> I i k = Some t" using kt ki by (simp add: pskel_\<tau>)
  show "bnd I + 2 \<le> t"
  proof (cases "k = i")
    case True thus ?thesis using pk by (simp add: pstamp_def)
  next
    case False
    hence ki': "k < i" using ki by simp
    have jk': "j < k" using jk open_dated_lt[OF ji o pk] by simp
    show ?thesis
      using pstamp_cases[OF ki' pk]
    proof (elim disjE conjE)
      assume r: "pwin \<pi> I i k = Refuted" and ok: "old \<pi> I i k"
      have "pwin \<pi> I i k \<noteq> Refuted" by (rule old_between[of \<pi> I i j k]) (use o jk' ok in simp_all)
      thus ?thesis using r by simp
    qed simp_all
  qed
qed

lemma open_hi_new:
  assumes ji: "j < i" and o: "pwin \<pi> I i j = Open"
      and nc: "\<forall>k. j < k \<longrightarrow> k \<le> i \<longrightarrow> pwin \<pi> I i k \<noteq> Confirmed"
  shows "enat (bnd I + 3) \<le> rupper (pskel \<pi> I i) j"
proof (rule le_rupper)
  have "pwin \<pi> I i i \<noteq> Confirmed" using nc ji by simp
  hence "pwin \<pi> I i i = Refuted" using pwin_diag[of \<pi> I i] by (simp split: if_splits)
  hence pos: "0 < left I" using pwin_diag_R[of \<pi> I i] by simp
  fix k t assume jk: "j \<le> k" and kt: "r\<tau> (pskel \<pi> I i) k = Some t"
  have ki: "k \<le> i" using kt by (simp add: pskel_\<tau> split: if_splits)
  have pk: "pstamp \<pi> I i k = Some t" using kt ki by (simp add: pskel_\<tau>)
  show "bnd I + 3 \<le> t"
  proof (cases "k = i")
    case True thus ?thesis using pk pos by (simp add: pstamp_def)
  next
    case False
    hence ki': "k < i" using ki by simp
    have jk': "j < k" using jk open_dated_lt[OF ji o pk] by simp
    show ?thesis
      using pstamp_cases[OF ki' pk]
    proof (elim disjE conjE)
      assume "pwin \<pi> I i k = Confirmed" thus ?thesis using nc jk' ki by simp
    next
      assume r: "pwin \<pi> I i k = Refuted" and ok: "old \<pi> I i k"
      have "pwin \<pi> I i k \<noteq> Refuted" by (rule old_between[of \<pi> I i j k]) (use o jk' ok in simp_all)
      thus ?thesis using r by simp
    qed simp
  qed
qed

lemma pskel_hi_fin:
  assumes "j \<le> i"
  shows "rupper (pskel \<pi> I i) j \<le> enat (left I + bnd I + 2)"
  by (rule rupper_le[OF assms]) (simp add: pskel_\<tau> pstamp_def)

lemma pwin_dated_eq:
  assumes "r\<tau> \<pi> i = Some a" and "r\<tau> \<pi> j = Some b" and "j \<le> i"
  shows "pwin \<pi> I i j = (if mem (a - b) I then Confirmed else Refuted)"
  using pbox_dated[OF assms(1,2)] nreach_past_dated[OF assms] by (simp add: pwin_def)

text \<open>The witness has the windows of the given trace.\<close>

lemma pwin_pstamp:
  assumes ji: "j \<le> i"
  shows "pwin (pskel \<pi> I i) I i j = pwin \<pi> I i j"
proof (cases "j = i")
  case True thus ?thesis by (simp add: pwin_diag)
next
  case False
  hence j: "j < i" using ji by simp
  have ti: "r\<tau> (pskel \<pi> I i) i = Some (left I + bnd I + 2)" by (simp add: pskel_\<tau> pstamp_def)
  show ?thesis
  proof (cases "pstamp \<pi> I i j")
    case (Some t)
    have tj: "r\<tau> (pskel \<pi> I i) j = Some t" using Some ji by (simp add: pskel_\<tau>)
    have e: "pwin (pskel \<pi> I i) I i j = (if mem (left I + bnd I + 2 - t) I then Confirmed else Refuted)"
      by (rule pwin_dated_eq[OF ti tj ji])
    show ?thesis
      using pstamp_cases[OF j Some]
    proof (elim disjE conjE)
      assume c: "pwin \<pi> I i j = Confirmed" and t: "t = bnd I + 2"
      have "enat (left I) \<le> right I" by (rule left_right)
      thus ?thesis using e c t by simp
    next
      assume r: "pwin \<pi> I i j = Refuted" and ok: "old \<pi> I i j" and t: "t = left I + 1"
      have "right I = enat (bnd I)" by (rule old_bounded(1)[OF j r ok])
      thus ?thesis using e r t by simp
    next
      assume r: "pwin \<pi> I i j = Refuted" and n: "\<not> old \<pi> I i j" and t: "t = bnd I + 3"
      have pos: "0 < left I" by (rule new_positive[OF ji r n])
      have "\<not> left I \<le> left I + bnd I + 2 - t" using pos t by arith
      hence "\<not> mem (left I + bnd I + 2 - t) I" by simp
      thus ?thesis using e r by simp
    qed
  next
    case None
    hence o: "pwin \<pi> I i j = Open" using pstamp_None[OF j, where \<pi> = \<pi> and I = I] by simp
    have lo: "rlower (pskel \<pi> I i) j \<le> bnd I + 2" by (rule open_lo[OF j o])
    have hi: "enat (bnd I + 2) \<le> rupper (pskel \<pi> I i) j" by (rule open_hi[OF j o])
    have hf: "rupper (pskel \<pi> I i) j \<le> enat (left I + bnd I + 2)" using ji by (rule pskel_hi_fin)
    obtain u where u: "rupper (pskel \<pi> I i) j = enat u" using hf by (cases "rupper (pskel \<pi> I i) j") auto
    have ui: "bnd I + 2 \<le> u" "u \<le> left I + bnd I + 2" using hi hf u by simp_all
    have dl: "dlo (pskel \<pi> I i) i j = left I + bnd I + 2 - u"
      using u pskel_top(1)[where \<pi> = \<pi> and I = I and i = i] by (simp add: dlo_def)
    have dh: "dhi (pskel \<pi> I i) i j = enat (left I + bnd I + 2 - rlower (pskel \<pi> I i) j)"
      using pskel_top(2)[where \<pi> = \<pi> and I = I and i = i] by (simp add: dhi_def)
    have lr: "enat (left I) \<le> right I" by (rule left_right)
    have reach: "enat (dlo (pskel \<pi> I i) i j) \<le> right I \<and> enat (left I) \<le> dhi (pskel \<pi> I i) i j"
    proof
      have "dlo (pskel \<pi> I i) i j \<le> left I" using dl ui by simp
      hence "enat (dlo (pskel \<pi> I i) i j) \<le> enat (left I)" by simp
      thus "enat (dlo (pskel \<pi> I i) i j) \<le> right I" using lr by (rule order_trans)
      show "enat (left I) \<le> dhi (pskel \<pi> I i) i j" using dh lo by simp
    qed
    have notC: "\<not> (left I \<le> dlo (pskel \<pi> I i) i j \<and> dhi (pskel \<pi> I i) i j \<le> right I)"
    proof (cases "\<exists>k<j. pwin \<pi> I i k = Confirmed")
      case True
      then obtain k where kj: "k < j" and kc: "pwin \<pi> I i k = Confirmed" by blast
      have pos: "0 < left I" by (rule pwin_open_positive[OF kj ji kc o])
      have nc: "\<forall>k'. j < k' \<longrightarrow> k' \<le> i \<longrightarrow> pwin \<pi> I i k' \<noteq> Confirmed"
      proof (intro allI impI)
        fix k' assume "j < k'" "k' \<le> i"
        thus "pwin \<pi> I i k' \<noteq> Confirmed" using pwin_C_between[OF kj _ _ kc, of k'] o by auto
      qed
      have "enat (bnd I + 3) \<le> rupper (pskel \<pi> I i) j" by (rule open_hi_new[OF j o nc])
      hence "bnd I + 3 \<le> u" using u by simp
      hence "\<not> left I \<le> left I + bnd I + 2 - u" using pos by arith
      thus ?thesis using dl by simp
    next
      case False
      hence ncb: "\<forall>k<j. pwin \<pi> I i k \<noteq> Confirmed" by simp
      have lo': "rlower (pskel \<pi> I i) j \<le> left I + 1" by (rule open_lo_old[OF j o ncb])
      show ?thesis
      proof (cases "\<exists>k. j < k \<and> k \<le> i \<and> pwin \<pi> I i k = Confirmed")
        case True
        then obtain k where "j < k" "k \<le> i" "pwin \<pi> I i k = Confirmed" by blast
        hence "right I \<noteq> \<infinity>" using o by (intro pwin_open_bounded) auto
        hence "right I = enat (bnd I)" by (rule right_bnd)
        moreover have "\<not> left I + bnd I + 2 - rlower (pskel \<pi> I i) j \<le> bnd I" using lo' by arith
        ultimately show ?thesis using dh by simp
      next
        case False
        hence nc: "\<forall>k. j < k \<longrightarrow> k \<le> i \<longrightarrow> pwin \<pi> I i k \<noteq> Confirmed" by blast
        have "pwin \<pi> I i i \<noteq> Confirmed" using nc j by simp
        hence "pwin \<pi> I i i = Refuted" using pwin_diag[of \<pi> I i] by (simp split: if_splits)
        hence pos: "0 < left I" using pwin_diag_R[of \<pi> I i] by simp
        have "enat (bnd I + 3) \<le> rupper (pskel \<pi> I i) j" by (rule open_hi_new[OF j o nc])
        hence "bnd I + 3 \<le> u" using u by simp
        hence "\<not> left I \<le> left I + bnd I + 2 - u" using pos by arith
        thus ?thesis using dl by simp
      qed
    qed
    show ?thesis using pwin_diff[OF j, where \<pi> = "pskel \<pi> I i" and I = I] reach notC o by simp
  qed
qed

section \<open>Completions of the past witness\<close>

text \<open>A completion of the witness gives every candidate a time-stamp in its admissible range.  The
  lower ends before a cut and the upper ends after it keep the time-stamps ordered.\<close>

definition slo :: "'a rtrace \<Rightarrow> \<I> \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "slo \<pi> I i k = rlower (pskel \<pi> I i) k"

definition shi :: "'a rtrace \<Rightarrow> \<I> \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "shi \<pi> I i k = the_enat (rupper (pskel \<pi> I i) k)"

lemma shi_enat: "k \<le> i \<Longrightarrow> rupper (pskel \<pi> I i) k = enat (shi \<pi> I i k)"
  using pskel_hi_fin[of k i \<pi> I] by (cases "rupper (pskel \<pi> I i) k") (simp_all add: shi_def)

lemma slo_le_shi: "k \<le> i \<Longrightarrow> slo \<pi> I i k \<le> shi \<pi> I i k"
  using rlower_le_rupper[of "pskel \<pi> I i" k] shi_enat[of k i \<pi> I] by (simp add: slo_def)

lemma slo_mono: "k \<le> k' \<Longrightarrow> slo \<pi> I i k \<le> slo \<pi> I i k'"
  unfolding slo_def by (rule rlower_mono_tp)

lemma shi_mono: "k \<le> k' \<Longrightarrow> k' \<le> i \<Longrightarrow> shi \<pi> I i k \<le> shi \<pi> I i k'"
  using rupper_mono_tp[of k k' "pskel \<pi> I i"] shi_enat[of k i \<pi> I] shi_enat[of k' i \<pi> I] by simp

lemma s_dated: "k \<le> i \<Longrightarrow> pstamp \<pi> I i k = Some t \<Longrightarrow> slo \<pi> I i k = t \<and> shi \<pi> I i k = t"
  using pskel_dated[of k i \<pi> I t] by (simp add: slo_def shi_def)

lemma s_top: "slo \<pi> I i i = left I + bnd I + 2" "shi \<pi> I i i = left I + bnd I + 2"
  using s_dated[of i i \<pi> I] by (simp_all add: pstamp_def)

text \<open>The completion that keeps every open candidate out of the window.\<close>

definition ccut :: "'a rtrace \<Rightarrow> \<I> \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "ccut \<pi> I i k \<longleftrightarrow> (\<exists>k'<k. pwin \<pi> I i k' = Confirmed) \<or>
     (right I = \<infinity> \<and> \<not> (\<exists>k'\<le>i. pwin \<pi> I i k' = Confirmed))"

definition fC :: "'a rtrace \<Rightarrow> \<I> \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "fC \<pi> I i k = (if ccut \<pi> I i k then shi \<pi> I i k else slo \<pi> I i k)"

lemma ccut_mono: "ccut \<pi> I i k1 \<Longrightarrow> k1 \<le> k2 \<Longrightarrow> ccut \<pi> I i k2"
  unfolding ccut_def using order_less_le_trans by blast

lemma dmono_fC: "dmono (Suc i) (\<lambda>k. Some (fC \<pi> I i k))"
  unfolding dmono_def
proof (intro allI impI)
  fix k1 k2 t1 t2
  assume k12: "k1 \<le> k2" and k2: "k2 < Suc i"
    and t1: "Some (fC \<pi> I i k1) = Some t1" and t2: "Some (fC \<pi> I i k2) = Some t2"
  have k2i: "k2 \<le> i" using k2 by simp
  have "fC \<pi> I i k1 \<le> fC \<pi> I i k2"
  proof (cases "ccut \<pi> I i k1")
    case True
    hence "ccut \<pi> I i k2" using k12 by (rule ccut_mono)
    thus ?thesis using True shi_mono[OF k12 k2i] by (simp add: fC_def)
  next
    case False
    have a: "slo \<pi> I i k1 \<le> slo \<pi> I i k2" using k12 by (rule slo_mono)
    have b: "slo \<pi> I i k2 \<le> shi \<pi> I i k2" using k2i by (rule slo_le_shi)
    show ?thesis using False a b by (auto simp: fC_def)
  qed
  thus "t1 \<le> t2" using t1 t2 by simp
qed

lemma ext_fC: "\<forall>k t. k < Suc i \<longrightarrow> pstamp \<pi> I i k = Some t \<longrightarrow> fC \<pi> I i k = t"
proof (intro allI impI)
  fix k t assume k: "k < Suc i" and kt: "pstamp \<pi> I i k = Some t"
  have "slo \<pi> I i k = t \<and> shi \<pi> I i k = t" by (rule s_dated) (use k kt in simp_all)
  thus "fC \<pi> I i k = t" by (simp add: fC_def)
qed

lemma fC_window:
  assumes ji: "j \<le> i"
  shows "mem (fC \<pi> I i i - fC \<pi> I i j) I \<longleftrightarrow> pwin \<pi> I i j = Confirmed"
proof -
  have ti: "fC \<pi> I i i = left I + bnd I + 2" using s_top[of \<pi> I i] by (simp add: fC_def)
  show ?thesis
  proof (cases "j = i")
    case True thus ?thesis using ti by (simp add: pwin_diag)
  next
    case False
    hence j: "j < i" using ji by simp
    show ?thesis
    proof (cases "pstamp \<pi> I i j")
      case (Some t)
      have fj: "fC \<pi> I i j = t" using ext_fC[of i \<pi> I] Some ji by simp
      have ri: "r\<tau> (pskel \<pi> I i) i = Some (left I + bnd I + 2)" by (simp add: pskel_\<tau> pstamp_def)
      have rj: "r\<tau> (pskel \<pi> I i) j = Some t" using Some ji by (simp add: pskel_\<tau>)
      have "pwin (pskel \<pi> I i) I i j = (if mem (left I + bnd I + 2 - t) I then Confirmed else Refuted)"
        by (rule pwin_dated_eq[OF ri rj ji])
      thus ?thesis using pwin_pstamp[OF ji, of \<pi> I] ti fj by (simp split: if_splits)
    next
      case None
      hence o: "pwin \<pi> I i j = Open" using pstamp_None[OF j, where \<pi> = \<pi> and I = I] by simp
      have "\<not> mem (left I + bnd I + 2 - fC \<pi> I i j) I"
      proof (cases "ccut \<pi> I i j")
        case True
        have nc: "\<forall>k. j < k \<longrightarrow> k \<le> i \<longrightarrow> pwin \<pi> I i k \<noteq> Confirmed"
        proof (intro allI impI notI)
          fix k assume jk: "j < k" and ki: "k \<le> i" and kc: "pwin \<pi> I i k = Confirmed"
          show False
          proof (cases "\<exists>k'<j. pwin \<pi> I i k' = Confirmed")
            case True
            then obtain k' where k'j: "k' < j" and k'c: "pwin \<pi> I i k' = Confirmed" by blast
            have "pwin \<pi> I i j = Confirmed" by (rule pwin_C_between[OF k'j jk ki k'c kc])
            thus False using o by simp
          next
            case False thus False using \<open>ccut \<pi> I i j\<close> ki kc by (auto simp: ccut_def)
          qed
        qed
        have "pwin \<pi> I i i \<noteq> Confirmed" using nc j by simp
        hence "pwin \<pi> I i i = Refuted" using pwin_diag[of \<pi> I i] by (simp split: if_splits)
        hence pos: "0 < left I" using pwin_diag_R[of \<pi> I i] by simp
        have "enat (bnd I + 3) \<le> rupper (pskel \<pi> I i) j" by (rule open_hi_new[OF j o nc])
        hence "bnd I + 3 \<le> fC \<pi> I i j" using True shi_enat[OF ji, of \<pi> I] by (simp add: fC_def)
        hence "\<not> left I \<le> left I + bnd I + 2 - fC \<pi> I i j" using pos by arith
        thus ?thesis by simp
      next
        case False
        hence ncb: "\<forall>k<j. pwin \<pi> I i k \<noteq> Confirmed" by (auto simp: ccut_def)
        have "slo \<pi> I i j \<le> left I + 1" unfolding slo_def by (rule open_lo_old[OF j o ncb])
        hence lo: "fC \<pi> I i j \<le> left I + 1" using False by (simp add: fC_def)
        have "right I \<noteq> \<infinity>"
        proof
          assume inf: "right I = \<infinity>"
          then obtain k where ki: "k \<le> i" and kc: "pwin \<pi> I i k = Confirmed"
            using False by (auto simp: ccut_def)
          have "\<not> k < j" using ncb kc by auto
          moreover have "k \<noteq> j" using kc o by auto
          ultimately have "j < k" by simp
          hence "right I \<noteq> \<infinity>" using o ki kc by (intro pwin_open_bounded) auto
          thus False using inf by simp
        qed
        hence "right I = enat (bnd I)" by (rule right_bnd)
        moreover have "\<not> left I + bnd I + 2 - fC \<pi> I i j \<le> bnd I" using lo by arith
        ultimately show ?thesis by simp
      qed
      thus ?thesis using ti o by simp
    qed
  qed
qed

text \<open>The completion that puts a reachable candidate into the window.\<close>

definition fR :: "'a rtrace \<Rightarrow> \<I> \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "fR \<pi> I i j0 k =
     (if k < j0 then slo \<pi> I i k else if k = j0 then bnd I + 2 else shi \<pi> I i k)"

lemma reach_mid:
  assumes j0i: "j0 \<le> i" and r: "pwin \<pi> I i j0 \<noteq> Refuted"
  shows "slo \<pi> I i j0 \<le> bnd I + 2" and "bnd I + 2 \<le> shi \<pi> I i j0"
    and "j0 = i \<Longrightarrow> left I = 0"
proof -
  have "(slo \<pi> I i j0 \<le> bnd I + 2 \<and> bnd I + 2 \<le> shi \<pi> I i j0) \<and> (j0 = i \<longrightarrow> left I = 0)"
  proof (cases "j0 = i")
    case True
    hence "pwin \<pi> I i i = Confirmed" using r pwin_diag[of \<pi> I i] by (simp split: if_splits)
    hence "left I = 0" using pwin_diag_C[of \<pi> I i] by simp
    thus ?thesis using True s_top[of \<pi> I i] by simp
  next
    case False
    hence j: "j0 < i" using j0i by simp
    show ?thesis
    proof (cases "pwin \<pi> I i j0")
      case Confirmed
      hence "pstamp \<pi> I i j0 = Some (bnd I + 2)" using j by (simp add: pstamp_def)
      thus ?thesis using s_dated[OF j0i, of \<pi> I] False by simp
    next
      case Open
      have "slo \<pi> I i j0 \<le> bnd I + 2" unfolding slo_def by (rule open_lo[OF j Open])
      moreover have "enat (bnd I + 2) \<le> rupper (pskel \<pi> I i) j0" by (rule open_hi[OF j Open])
      ultimately show ?thesis using shi_enat[OF j0i, of \<pi> I] False by simp
    qed (use r in simp)
  qed
  thus "slo \<pi> I i j0 \<le> bnd I + 2" and "bnd I + 2 \<le> shi \<pi> I i j0" and "j0 = i \<Longrightarrow> left I = 0"
    by simp_all
qed

lemma dmono_fR:
  assumes j0i: "j0 \<le> i" and r: "pwin \<pi> I i j0 \<noteq> Refuted"
  shows "dmono (Suc i) (\<lambda>k. Some (fR \<pi> I i j0 k))"
  unfolding dmono_def
proof (intro allI impI)
  fix k1 k2 t1 t2
  assume k12: "k1 \<le> k2" and k2: "k2 < Suc i"
    and t1: "Some (fR \<pi> I i j0 k1) = Some t1" and t2: "Some (fR \<pi> I i j0 k2) = Some t2"
  have k2i: "k2 \<le> i" using k2 by simp
  note m = reach_mid[OF j0i r]
  have lo: "slo \<pi> I i k \<le> bnd I + 2" if "k \<le> j0" for k
    using slo_mono[OF that, of \<pi> I i] m(1) by simp
  have hi: "bnd I + 2 \<le> shi \<pi> I i k" if "j0 \<le> k" "k \<le> i" for k
    using shi_mono[OF that, of \<pi> I] m(2) by simp
  have "fR \<pi> I i j0 k1 \<le> fR \<pi> I i j0 k2"
  proof (cases "k2 < j0")
    case True thus ?thesis using k12 slo_mono[OF k12] by (simp add: fR_def)
  next
    case False
    show ?thesis
    proof (cases "k1 < j0")
      case True
      have "fR \<pi> I i j0 k1 \<le> bnd I + 2" using True lo by (simp add: fR_def)
      moreover have "bnd I + 2 \<le> fR \<pi> I i j0 k2" using False hi k2i by (auto simp: fR_def)
      ultimately show ?thesis by simp
    next
      case k1j: False
      show ?thesis
      proof (cases "k1 = j0")
        case True thus ?thesis using False hi k2i by (auto simp: fR_def)
      next
        case False
        hence "j0 < k1" using k1j by simp
        thus ?thesis using k12 shi_mono[OF k12 k2i] by (simp add: fR_def)
      qed
    qed
  qed
  thus "t1 \<le> t2" using t1 t2 by simp
qed

lemma ext_fR:
  assumes j0i: "j0 \<le> i" and r: "pwin \<pi> I i j0 \<noteq> Refuted"
  shows "\<forall>k t. k < Suc i \<longrightarrow> pstamp \<pi> I i k = Some t \<longrightarrow> fR \<pi> I i j0 k = t"
proof (intro allI impI)
  fix k t assume k: "k < Suc i" and kt: "pstamp \<pi> I i k = Some t"
  have ki: "k \<le> i" using k by simp
  have d: "slo \<pi> I i k = t \<and> shi \<pi> I i k = t" by (rule s_dated[OF ki kt])
  show "fR \<pi> I i j0 k = t"
  proof (cases "k = j0")
    case True
    show ?thesis
    proof (cases "j0 = i")
      case True
      hence "left I = 0" using reach_mid(3)[OF j0i r] by simp
      thus ?thesis using kt \<open>k = j0\<close> True by (simp add: fR_def pstamp_def)
    next
      case False
      hence "k < i" using True j0i by simp
      thus ?thesis using pstamp_cases[OF _ kt] r True by (auto simp: fR_def)
    qed
  qed (use d in \<open>auto simp: fR_def\<close>)
qed

lemma fR_window:
  assumes j0i: "j0 \<le> i" and r: "pwin \<pi> I i j0 \<noteq> Refuted"
  shows "mem (fR \<pi> I i j0 i - fR \<pi> I i j0 j0) I"
proof (cases "j0 = i")
  case True
  hence "left I = 0" using reach_mid(3)[OF j0i r] by simp
  thus ?thesis using True by (simp add: fR_def flip: zero_enat_def)
next
  case False
  hence "fR \<pi> I i j0 i = left I + bnd I + 2" using j0i s_top by (simp add: fR_def)
  moreover have "fR \<pi> I i j0 j0 = bnd I + 2" by (simp add: fR_def)
  moreover have "enat (left I) \<le> right I" by (rule left_right)
  ultimately show ?thesis by simp
qed

section \<open>From the witness to its completions\<close>

lemma restamp:
  assumes dT: "dmono n T" and dF: "dmono n (\<lambda>k. Some (F k))"
      and ext: "\<forall>k t. k < n \<longrightarrow> T k = Some t \<longrightarrow> F k = t"
      and ca: "\<And>k. cons3 (A k) (a k)" and cb: "\<And>k. cons3 (B k) (b k)"
  shows "rembed (wpi (skel n T) n A B) (wsig (skel n (\<lambda>k. Some (F k))) n A B a b)"
    and "\<forall>k<n. \<tau> (wsig (skel n (\<lambda>k. Some (F k))) n A B a b) k = F k"
proof -
  have x: "extends (wpi (skel n T) n A B) (wpi (skel n (\<lambda>k. Some (F k))) n A B)"
    unfolding extends_def using dT dF ext
    by (auto simp: r\<Gamma>_reface rsettled_reface rlength_skel r\<tau>_skel split: if_splits)
  show "rembed (wpi (skel n T) n A B) (wsig (skel n (\<lambda>k. Some (F k))) n A B a b)"
    by (rule extends_rembed[OF x rembed_wsig[OF ca cb]])
  show "\<forall>k<n. \<tau> (wsig (skel n (\<lambda>k. Some (F k))) n A B a b) k = F k"
  proof (intro allI impI)
    fix k assume k: "k < n"
    have "r\<tau> (skel n (\<lambda>k. Some (F k)) :: (Formula.name \<times> event_data list) rtrace) k = Some (F k)"
      using dF k by (simp add: r\<tau>_skel)
    hence "rlower (skel n (\<lambda>k. Some (F k)) :: (Formula.name \<times> event_data list) rtrace) k = F k"
      by (rule rlower_eq_known)
    thus "\<tau> (wsig (skel n (\<lambda>k. Some (F k))) n A B a b) k = F k"
      using k dF by (simp add: rwit_stamp_def rlength_skel)
  qed
qed

section \<open>Optimality for the past windows\<close>

lemma past_realise:
  fixes \<pi> :: "(Formula.name \<times> event_data list) rtrace"
  assumes g: "sound_win opr past_app g"
      and dW: "W = msk (\<lambda>j. j \<le> i) (pwin \<pi> I i)"
      and dA: "A = msk (\<lambda>k. k \<le> i) (\<lambda>k. eval_rt \<pi> v k \<alpha>)"
      and dB: "B = msk (\<lambda>j. j \<le> i) (\<lambda>j. eval_rt \<pi> v j \<beta>)"
      and dF: "dmono (Suc i) (\<lambda>k. Some (F k))"
      and ext: "\<forall>k t. k < Suc i \<longrightarrow> pstamp \<pi> I i k = Some t \<longrightarrow> F k = t"
      and ca: "\<And>k. cons3 (A k) (a k)" and cb: "\<And>k. cons3 (B k) (b k)"
  shows "\<exists>\<sigma>. (g i W A B = Confirmed \<longrightarrow> ooosat \<sigma> [] i (opr Pp I Pq)) \<and>
             (g i W A B = Refuted \<longrightarrow> \<not> ooosat \<sigma> [] i (opr Pp I Pq)) \<and>
             (\<forall>k\<le>i. \<tau> \<sigma> k = F k) \<and>
             (\<forall>k. ooosat \<sigma> [] k Pp \<longleftrightarrow> a k) \<and> (\<forall>k. ooosat \<sigma> [] k Pq \<longleftrightarrow> b k)"
proof -
  have Ao: "\<forall>k\<ge>Suc i. A k = Open" by (auto simp: dA)
  have Bo: "\<forall>k\<ge>Suc i. B k = Open" by (auto simp: dB)
  let ?\<pi> = "wpi (pskel \<pi> I i) (Suc i) A B"
  let ?\<sigma> = "wsig (skel (Suc i) (\<lambda>k. Some (F k))) (Suc i) A B a b"
  have e: "rembed ?\<pi> ?\<sigma>" by (rule restamp(1)[OF dmono_pstamp dF ext ca cb])
  have tau: "\<forall>k<Suc i. \<tau> ?\<sigma> k = F k" by (rule restamp(2)[OF dmono_pstamp dF ext ca cb])
  have eW: "msk (\<lambda>j. j \<le> i) (pwin ?\<pi> I i) = W"
    by (simp add: dW msk_def fun_eq_iff pwin_pstamp)
  have eA: "msk (\<lambda>k. k \<le> i) (\<lambda>k. eval_rt ?\<pi> [] k Pp) = A"
    by (rule msk_eq) (rule eval_wpi_p[OF Ao], simp add: dA)
  have eB: "msk (\<lambda>j. j \<le> i) (\<lambda>j. eval_rt ?\<pi> [] j Pq) = B"
    by (rule msk_eq) (rule eval_wpi_q[OF Bo], simp add: dB)
  have "sound_val ?\<pi> [] i (opr Pp I Pq) (past_app g ?\<pi> [] i I Pp Pq)"
    using g unfolding sound_win_def by blast
  hence s: "sound_val ?\<pi> [] i (opr Pp I Pq) (g i W A B)" unfolding past_app_def eW eA eB .
  have p: "\<forall>k. ooosat ?\<sigma> [] k Pp \<longleftrightarrow> a k"
  proof
    fix k
    have "cons3 (A k) (a k)" by (rule ca)
    thus "ooosat ?\<sigma> [] k Pp \<longleftrightarrow> a k" unfolding ooosat_Pp by (rule wp_wsig)
  qed
  have q: "\<forall>k. ooosat ?\<sigma> [] k Pq \<longleftrightarrow> b k"
  proof
    fix k
    have "cons3 (B k) (b k)" by (rule cb)
    thus "ooosat ?\<sigma> [] k Pq \<longleftrightarrow> b k" unfolding ooosat_Pq by (rule wq_wsig)
  qed
  have "\<forall>k\<le>i. \<tau> ?\<sigma> k = F k" using tau by simp
  thus ?thesis using s e p q unfolding sound_val_def by blast
qed

theorem since_rule_le:
  assumes g: "sound_win Since past_app g"
  shows "past_app g \<pi> v i I \<alpha> \<beta> = Open \<or>
         past_app g \<pi> v i I \<alpha> \<beta> = eval_rt \<pi> v i (Since \<alpha> I \<beta>)"
proof -
  define W where "W = msk (\<lambda>j. j \<le> i) (pwin \<pi> I i)"
  define A where "A = msk (\<lambda>k. k \<le> i) (\<lambda>k. eval_rt \<pi> v k \<alpha>)"
  define B where "B = msk (\<lambda>j. j \<le> i) (\<lambda>j. eval_rt \<pi> v j \<beta>)"
  have app: "past_app g \<pi> v i I \<alpha> \<beta> = g i W A B" unfolding past_app_def W_def A_def B_def ..
  have tab: "eval_rt \<pi> v i (Since \<alpha> I \<beta>) = since_tab i W A B"
    using past_app_since[of \<pi> v i I \<alpha> \<beta>] unfolding past_app_def W_def A_def B_def by (rule sym)
  show ?thesis
  proof (cases "g i W A B")
    case Open thus ?thesis unfolding app by simp
  next
    case Confirmed
    obtain \<sigma> where s: "g i W A B = Confirmed \<longrightarrow> ooosat \<sigma> [] i (Since Pp I Pq)"
      and tau: "\<forall>k\<le>i. \<tau> \<sigma> k = fC \<pi> I i k"
      and p: "\<forall>k. ooosat \<sigma> [] k Pp \<longleftrightarrow> A k = Confirmed"
      and q: "\<forall>k. ooosat \<sigma> [] k Pq \<longleftrightarrow> B k = Confirmed"
      using past_realise[OF g W_def A_def B_def dmono_fC ext_fC cons3_self cons3_self] by blast
    have "ooosat \<sigma> [] i (Since Pp I Pq)" using s Confirmed by blast
    then obtain j where ji: "j \<le> i" and m: "mem (\<tau> \<sigma> i - \<tau> \<sigma> j) I"
      and bj: "B j = Confirmed" and ak: "\<forall>k \<in> {j<..i}. A k = Confirmed"
      using p q by (auto simp: ooosat_Since)
    have "mem (fC \<pi> I i i - fC \<pi> I i j) I" using m tau ji by simp
    hence "pwin \<pi> I i j = Confirmed" using fC_window[OF ji] by blast
    hence c: "\<exists>j\<le>i. W j = Confirmed \<and> B j = Confirmed \<and> (\<forall>k \<in> {j<..i}. A k = Confirmed)"
      using ji bj ak by (auto simp: W_def)
    show ?thesis unfolding app tab ptab_def if_P[OF c] using Confirmed by simp
  next
    case Refuted
    have none: "\<not> (\<exists>j\<le>i. W j \<noteq> Refuted \<and> B j \<noteq> Refuted \<and> (\<forall>k \<in> {j<..i}. A k \<noteq> Refuted))"
    proof
      assume "\<exists>j\<le>i. W j \<noteq> Refuted \<and> B j \<noteq> Refuted \<and> (\<forall>k \<in> {j<..i}. A k \<noteq> Refuted)"
      then obtain j0 where j0i: "j0 \<le> i" and w0: "W j0 \<noteq> Refuted" and b0: "B j0 \<noteq> Refuted"
        and a0: "\<forall>k \<in> {j0<..i}. A k \<noteq> Refuted" by blast
      have r0: "pwin \<pi> I i j0 \<noteq> Refuted" using w0 j0i by (simp add: W_def)
      obtain \<sigma> where s: "g i W A B = Refuted \<longrightarrow> \<not> ooosat \<sigma> [] i (Since Pp I Pq)"
        and tau: "\<forall>k\<le>i. \<tau> \<sigma> k = fR \<pi> I i j0 k"
        and p: "\<forall>k. ooosat \<sigma> [] k Pp \<longleftrightarrow> A k \<noteq> Refuted"
        and q: "\<forall>k. ooosat \<sigma> [] k Pq \<longleftrightarrow> B k \<noteq> Refuted"
        using past_realise[OF g W_def A_def B_def dmono_fR[OF j0i r0] ext_fR[OF j0i r0]
                cons3_notR cons3_notR] by blast
      have "mem (\<tau> \<sigma> i - \<tau> \<sigma> j0) I" using fR_window[OF j0i r0] tau j0i by simp
      hence "ooosat \<sigma> [] i (Since Pp I Pq)" using j0i b0 a0 p q by (auto simp: ooosat_Since)
      thus False using s Refuted by blast
    qed
    have nc: "\<not> (\<exists>j\<le>i. W j = Confirmed \<and> B j = Confirmed \<and> (\<forall>k \<in> {j<..i}. A k = Confirmed))"
      using none by fastforce
    have r: "\<forall>j\<le>i. W j = Refuted \<or> B j = Refuted \<or> (\<exists>k \<in> {j<..i}. A k = Refuted)"
      using none by blast
    show ?thesis unfolding app tab ptab_def if_not_P[OF nc] if_P[OF r] using Refuted by simp
  qed
qed

theorem negsince_rule_le:
  assumes g: "sound_win NegSince past_app g"
  shows "past_app g \<pi> v i I \<alpha> \<beta> = Open \<or>
         past_app g \<pi> v i I \<alpha> \<beta> = eval_rt \<pi> v i (NegSince \<alpha> I \<beta>)"
proof -
  define W where "W = msk (\<lambda>j. j \<le> i) (pwin \<pi> I i)"
  define A where "A = msk (\<lambda>k. k \<le> i) (\<lambda>k. eval_rt \<pi> v k \<alpha>)"
  define B where "B = msk (\<lambda>j. j \<le> i) (\<lambda>j. eval_rt \<pi> v j \<beta>)"
  have app: "past_app g \<pi> v i I \<alpha> \<beta> = g i W A B" unfolding past_app_def W_def A_def B_def ..
  have tab: "eval_rt \<pi> v i (NegSince \<alpha> I \<beta>) = negsince_tab i W A B"
    using past_app_negsince[of \<pi> v i I \<alpha> \<beta>] unfolding past_app_def W_def A_def B_def by (rule sym)
  show ?thesis
  proof (cases "g i W A B")
    case Open thus ?thesis unfolding app by simp
  next
    case Confirmed
    obtain \<sigma> where s: "g i W A B = Confirmed \<longrightarrow> ooosat \<sigma> [] i (NegSince Pp I Pq)"
      and tau: "\<forall>k\<le>i. \<tau> \<sigma> k = fC \<pi> I i k"
      and p: "\<forall>k. ooosat \<sigma> [] k Pp \<longleftrightarrow> A k \<noteq> Refuted"
      and q: "\<forall>k. ooosat \<sigma> [] k Pq \<longleftrightarrow> B k = Confirmed"
      using past_realise[OF g W_def A_def B_def dmono_fC ext_fC cons3_notR cons3_self] by blast
    have "ooosat \<sigma> [] i (NegSince Pp I Pq)" using s Confirmed by blast
    then obtain j where ji: "j \<le> i" and m: "mem (\<tau> \<sigma> i - \<tau> \<sigma> j) I"
      and bj: "B j = Confirmed" and ak: "\<forall>k \<in> {j<..i}. A k = Refuted"
      using p q by (auto simp: ooosat_NegSince)
    have "mem (fC \<pi> I i i - fC \<pi> I i j) I" using m tau ji by simp
    hence "pwin \<pi> I i j = Confirmed" using fC_window[OF ji] by blast
    hence c: "\<exists>j\<le>i. W j = Confirmed \<and> B j = Confirmed \<and> (\<forall>k \<in> {j<..i}. A k = Refuted)"
      using ji bj ak by (auto simp: W_def)
    show ?thesis unfolding app tab ptab_def if_P[OF c] using Confirmed by simp
  next
    case Refuted
    have none: "\<not> (\<exists>j\<le>i. W j \<noteq> Refuted \<and> B j \<noteq> Refuted \<and> (\<forall>k \<in> {j<..i}. A k \<noteq> Confirmed))"
    proof
      assume "\<exists>j\<le>i. W j \<noteq> Refuted \<and> B j \<noteq> Refuted \<and> (\<forall>k \<in> {j<..i}. A k \<noteq> Confirmed)"
      then obtain j0 where j0i: "j0 \<le> i" and w0: "W j0 \<noteq> Refuted" and b0: "B j0 \<noteq> Refuted"
        and a0: "\<forall>k \<in> {j0<..i}. A k \<noteq> Confirmed" by blast
      have r0: "pwin \<pi> I i j0 \<noteq> Refuted" using w0 j0i by (simp add: W_def)
      obtain \<sigma> where s: "g i W A B = Refuted \<longrightarrow> \<not> ooosat \<sigma> [] i (NegSince Pp I Pq)"
        and tau: "\<forall>k\<le>i. \<tau> \<sigma> k = fR \<pi> I i j0 k"
        and p: "\<forall>k. ooosat \<sigma> [] k Pp \<longleftrightarrow> A k = Confirmed"
        and q: "\<forall>k. ooosat \<sigma> [] k Pq \<longleftrightarrow> B k \<noteq> Refuted"
        using past_realise[OF g W_def A_def B_def dmono_fR[OF j0i r0] ext_fR[OF j0i r0]
                cons3_self cons3_notR] by blast
      have "mem (\<tau> \<sigma> i - \<tau> \<sigma> j0) I" using fR_window[OF j0i r0] tau j0i by simp
      hence "ooosat \<sigma> [] i (NegSince Pp I Pq)" using j0i b0 a0 p q by (auto simp: ooosat_NegSince)
      thus False using s Refuted by blast
    qed
    have nc: "\<not> (\<exists>j\<le>i. W j = Confirmed \<and> B j = Confirmed \<and> (\<forall>k \<in> {j<..i}. A k = Refuted))"
      using none by fastforce
    have r: "\<forall>j\<le>i. W j = Refuted \<or> B j = Refuted \<or> (\<exists>k \<in> {j<..i}. A k = Confirmed)"
      using none by blast
    show ?thesis unfolding app tab ptab_def if_not_P[OF nc] if_P[OF r] using Refuted by simp
  qed
qed

section \<open>The shape of the future windows\<close>

lemma fwin_C_diff:
  assumes "i < j"
  shows "fwin \<pi> I i j = Confirmed \<longleftrightarrow> left I \<le> dlo \<pi> j i \<and> dhi \<pi> j i \<le> right I"
  by (simp add: fwin_diff[OF assms])

lemma fwin_reach_diff:
  assumes ij: "i < j"
  shows "fwin \<pi> I i j \<noteq> Refuted \<longleftrightarrow> enat (dlo \<pi> j i) \<le> right I \<and> enat (left I) \<le> dhi \<pi> j i"
proof -
  have ne: "enat (dlo \<pi> j i) \<le> dhi \<pi> j i" using ij by (intro dlo_le_dhi) simp
  have lr: "enat (left I) \<le> right I" by (rule left_right)
  have c: "enat (dlo \<pi> j i) \<le> right I \<and> enat (left I) \<le> dhi \<pi> j i"
    if "left I \<le> dlo \<pi> j i" and "dhi \<pi> j i \<le> right I"
  proof
    show "enat (dlo \<pi> j i) \<le> right I" using ne that(2) by (rule order_trans)
    have "enat (left I) \<le> enat (dlo \<pi> j i)" using that(1) by simp
    thus "enat (left I) \<le> dhi \<pi> j i" using ne by (rule order_trans)
  qed
  show ?thesis unfolding fwin_diff[OF ij] using c by auto
qed

lemma fwin_diag_C: "fwin \<pi> I i i = Confirmed \<longleftrightarrow> left I = 0"
  by (simp add: fwin_diag flip: zero_enat_def)

lemma fwin_diag_R: "fwin \<pi> I i i = Refuted \<longleftrightarrow> 0 < left I"
  by (simp add: fwin_diag flip: zero_enat_def)

lemma fwin_reach_between:
  assumes ij1: "i \<le> j1" and j12: "j1 < j2" and j23: "j2 < j3"
      and r1: "fwin \<pi> I i j1 \<noteq> Refuted" and r3: "fwin \<pi> I i j3 \<noteq> Refuted"
  shows "fwin \<pi> I i j2 \<noteq> Refuted"
proof -
  have j2: "i < j2" and j3: "i < j3" using ij1 j12 j23 by simp_all
  have "enat (dlo \<pi> j2 i) \<le> enat (dlo \<pi> j3 i)" using j23 by (simp add: dlo_mono)
  also have "\<dots> \<le> right I" using fwin_reach_diff[OF j3, where \<pi> = \<pi> and I = I] r3 by simp
  finally have a: "enat (dlo \<pi> j2 i) \<le> right I" .
  have b: "enat (left I) \<le> dhi \<pi> j2 i"
  proof (cases "j1 = i")
    case True
    hence "left I = 0" using r1 fwin_diag_R[of \<pi> I i] by simp
    thus ?thesis by (simp flip: zero_enat_def)
  next
    case False
    hence j1: "i < j1" using ij1 by simp
    have "enat (left I) \<le> dhi \<pi> j1 i" using fwin_reach_diff[OF j1, where \<pi> = \<pi> and I = I] r1 by simp
    also have "\<dots> \<le> dhi \<pi> j2 i" using j12 by (simp add: dhi_mono)
    finally show ?thesis .
  qed
  show ?thesis using fwin_reach_diff[OF j2, where \<pi> = \<pi> and I = I] a b by simp
qed

lemma fwin_C_between:
  assumes ij1: "i \<le> j1" and j12: "j1 < j2" and j23: "j2 < j3"
      and c1: "fwin \<pi> I i j1 = Confirmed" and c3: "fwin \<pi> I i j3 = Confirmed"
  shows "fwin \<pi> I i j2 = Confirmed"
proof -
  have j2: "i < j2" and j3: "i < j3" using ij1 j12 j23 by simp_all
  have "dhi \<pi> j2 i \<le> dhi \<pi> j3 i" using j23 by (simp add: dhi_mono)
  also have "\<dots> \<le> right I" using fwin_C_diff[OF j3, where \<pi> = \<pi> and I = I] c3 by simp
  finally have a: "dhi \<pi> j2 i \<le> right I" .
  have b: "left I \<le> dlo \<pi> j2 i"
  proof (cases "j1 = i")
    case True
    hence "left I = 0" using c1 fwin_diag_C[of \<pi> I i] by simp
    thus ?thesis by simp
  next
    case False
    hence j1: "i < j1" using ij1 by simp
    have "left I \<le> dlo \<pi> j1 i" using fwin_C_diff[OF j1, where \<pi> = \<pi> and I = I] c1 by simp
    also have "\<dots> \<le> dlo \<pi> j2 i" using j12 by (simp add: dlo_mono)
    finally show ?thesis .
  qed
  show ?thesis using fwin_C_diff[OF j2, where \<pi> = \<pi> and I = I] a b by simp
qed

lemma fwin_near_positive:
  assumes ij1: "i \<le> j1" and j12: "j1 < j2"
      and r1: "fwin \<pi> I i j1 = Refuted" and r2: "fwin \<pi> I i j2 \<noteq> Refuted"
  shows "0 < left I"
proof (rule ccontr)
  assume "\<not> 0 < left I"
  hence l0: "left I = 0" by simp
  show False
  proof (cases "j1 = i")
    case True thus False using r1 l0 fwin_diag_R[of \<pi> I i] by simp
  next
    case False
    hence j1: "i < j1" using ij1 by simp
    have j2: "i < j2" using j1 j12 by simp
    have "\<not> enat (dlo \<pi> j1 i) \<le> right I"
      using fwin_reach_diff[OF j1, where \<pi> = \<pi> and I = I] r1 l0 by (simp flip: zero_enat_def)
    moreover have "enat (dlo \<pi> j1 i) \<le> enat (dlo \<pi> j2 i)" using j12 by (simp add: dlo_mono)
    moreover have "enat (dlo \<pi> j2 i) \<le> right I" using fwin_reach_diff[OF j2, where \<pi> = \<pi> and I = I] r2 by simp
    ultimately show False using order_trans by blast
  qed
qed

lemma fwin_open_positive:
  assumes ij1: "i \<le> j1" and j12: "j1 < j2"
      and o1: "fwin \<pi> I i j1 = Open" and c2: "fwin \<pi> I i j2 = Confirmed"
  shows "0 < left I"
proof -
  have j1: "i < j1" using o1 ij1 fwin_diag[of \<pi> I i] by (cases "j1 = i") (auto split: if_splits)
  have j2: "i < j2" using j1 j12 by simp
  have "dhi \<pi> j1 i \<le> dhi \<pi> j2 i" using j12 by (simp add: dhi_mono)
  also have "\<dots> \<le> right I" using fwin_C_diff[OF j2, where \<pi> = \<pi> and I = I] c2 by simp
  finally have "dhi \<pi> j1 i \<le> right I" .
  hence "\<not> left I \<le> dlo \<pi> j1 i" using fwin_C_diff[OF j1, where \<pi> = \<pi> and I = I] o1 by auto
  thus ?thesis by simp
qed

text \<open>Beyond the listed time-points every candidate has the same window.\<close>

lemma rlower_beyond:
  assumes "rlength \<pi> \<le> j" and "rlength \<pi> \<le> j'"
  shows "rlower \<pi> j = rlower \<pi> j'"
proof -
  have "Option.these (r\<tau> \<pi> ` {x. x \<le> j}) = Option.these (r\<tau> \<pi> ` {x. x \<le> j'})"
  proof (rule set_eqI)
    fix t
    have "Some t \<in> r\<tau> \<pi> ` {x. x \<le> j} \<longleftrightarrow> Some t \<in> r\<tau> \<pi> ` {x. x \<le> j'}"
    proof
      assume "Some t \<in> r\<tau> \<pi> ` {x. x \<le> j}"
      then obtain k where k: "k \<le> j" "Some t = r\<tau> \<pi> k" by blast
      have "k < rlength \<pi>" using k(2) by (intro r\<tau>_rlength) (simp add: k(2)[symmetric])
      thus "Some t \<in> r\<tau> \<pi> ` {x. x \<le> j'}" using k assms by (intro image_eqI[of _ _ k]) auto
    next
      assume "Some t \<in> r\<tau> \<pi> ` {x. x \<le> j'}"
      then obtain k where k: "k \<le> j'" "Some t = r\<tau> \<pi> k" by blast
      have "k < rlength \<pi>" using k(2) by (intro r\<tau>_rlength) (simp add: k(2)[symmetric])
      thus "Some t \<in> r\<tau> \<pi> ` {x. x \<le> j}" using k assms by (intro image_eqI[of _ _ k]) auto
    qed
    thus "t \<in> Option.these (r\<tau> \<pi> ` {x. x \<le> j}) \<longleftrightarrow> t \<in> Option.these (r\<tau> \<pi> ` {x. x \<le> j'})"
      by (simp add: in_these_eq)
  qed
  thus ?thesis by (simp add: rlower_def)
qed

lemma rupper_beyond:
  assumes "rlength \<pi> \<le> j"
  shows "rupper \<pi> j = \<infinity>"
proof -
  have e: "{x. j \<le> x \<and> x < rlength \<pi>} = {}" using assms by auto
  show ?thesis unfolding rupper_def e by simp
qed

lemma fwin_tail:
  assumes "max (Suc i) (rlength \<pi>) \<le> j" and "max (Suc i) (rlength \<pi>) \<le> j'"
  shows "fwin \<pi> I i j = fwin \<pi> I i j'"
proof -
  have ij: "i < j" "i < j'" using assms by simp_all
  have l: "rlower \<pi> j = rlower \<pi> j'" using assms by (intro rlower_beyond) simp_all
  have u: "rupper \<pi> j = \<infinity>" "rupper \<pi> j' = \<infinity>" using assms by (simp_all add: rupper_beyond)
  have "dlo \<pi> j i = dlo \<pi> j' i" unfolding dlo_def l ..
  moreover have "dhi \<pi> j i = dhi \<pi> j' i" using u by (simp add: dhi_def)
  ultimately show ?thesis unfolding fwin_diff[OF ij(1)] fwin_diff[OF ij(2)] by simp
qed

section \<open>The witness of a future window\<close>

text \<open>With a finite right end, the witness lists the time-points up to @{term "ftop \<pi> i"}, the first one beyond both
  @{term i} and the listed time-points of @{term \<pi>}.  It dates @{term i} at 0, a certain candidate
  at the left end, an unreachable candidate before a reachable one just below the left end, the
  other unreachable candidates just beyond the right end, and leaves an open candidate
  undated.\<close>

definition ftop :: "'a rtrace \<Rightarrow> nat \<Rightarrow> nat" where
  "ftop \<pi> i = max (Suc i) (rlength \<pi>)"

definition near :: "'a rtrace \<Rightarrow> \<I> \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "near \<pi> I i k \<longleftrightarrow> (\<exists>j>k. fwin \<pi> I i j \<noteq> Refuted)"

definition fstamp :: "'a rtrace \<Rightarrow> \<I> \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat option" where
  "fstamp \<pi> I i k =
     (if k < i then None
      else if k = i then Some 0
      else if fwin \<pi> I i k = Confirmed then Some (left I)
      else if fwin \<pi> I i k = Refuted then
        (if near \<pi> I i k then Some (left I - 1) else Some (bnd I + 1))
      else None)"

abbreviation fskel :: "'a rtrace \<Rightarrow> \<I> \<Rightarrow> nat \<Rightarrow> 'a rtrace" where
  "fskel \<pi> I i \<equiv> skel (Suc (ftop \<pi> i)) (fstamp \<pi> I i)"

lemma near_later: "near \<pi> I i k2 \<Longrightarrow> k1 < k2 \<Longrightarrow> near \<pi> I i k1"
  unfolding near_def using less_trans by blast

lemma near_reach: "fwin \<pi> I i k2 \<noteq> Refuted \<Longrightarrow> k1 < k2 \<Longrightarrow> near \<pi> I i k1"
  unfolding near_def by blast

lemma near_between:
  assumes "i \<le> k1" and "fwin \<pi> I i k1 \<noteq> Refuted" and "k1 < k2" and "near \<pi> I i k2"
  shows "fwin \<pi> I i k2 \<noteq> Refuted"
proof -
  obtain j where j: "k2 < j" "fwin \<pi> I i j \<noteq> Refuted" using assms(4) by (auto simp: near_def)
  show ?thesis by (rule fwin_reach_between[OF assms(1,3) j(1) assms(2) j(2)])
qed

lemma near_positive:
  assumes "i \<le> k" and "fwin \<pi> I i k = Refuted" and "near \<pi> I i k"
  shows "0 < left I"
proof -
  obtain j where j: "k < j" "fwin \<pi> I i j \<noteq> Refuted" using assms(3) by (auto simp: near_def)
  show ?thesis by (rule fwin_near_positive[OF assms(1) j(1) assms(2) j(2)])
qed

lemma fstamp_cases:
  assumes "i < k" and "fstamp \<pi> I i k = Some t"
  shows "(fwin \<pi> I i k = Confirmed \<and> t = left I) \<or>
         (fwin \<pi> I i k = Refuted \<and> near \<pi> I i k \<and> t = left I - 1) \<or>
         (fwin \<pi> I i k = Refuted \<and> \<not> near \<pi> I i k \<and> t = bnd I + 1)"
  using assms by (auto simp: fstamp_def split: if_splits)

lemma fstamp_None: "i < k \<Longrightarrow> fstamp \<pi> I i k = None \<longleftrightarrow> fwin \<pi> I i k = Open"
  by (cases "fwin \<pi> I i k") (auto simp: fstamp_def)

lemma fstamp_dated_ge: "fstamp \<pi> I i k = Some t \<Longrightarrow> i \<le> k"
  by (auto simp: fstamp_def split: if_splits)

lemma dmono_fstamp:
  assumes r: "right I \<noteq> \<infinity>"
  shows "dmono (Suc (ftop \<pi> i)) (fstamp \<pi> I i)"
  unfolding dmono_def
proof (intro allI impI)
  fix k1 k2 t1 t2
  assume k12: "k1 \<le> k2" and k2: "k2 < Suc (ftop \<pi> i)"
    and t1: "fstamp \<pi> I i k1 = Some t1" and t2: "fstamp \<pi> I i k2 = Some t2"
  have ab: "left I \<le> bnd I" by (rule right_bnd(2)[OF r])
  show "t1 \<le> t2"
  proof (cases "k1 = k2")
    case True thus ?thesis using t1 t2 by simp
  next
    case False
    hence k1: "k1 < k2" using k12 by simp
    have ik1: "i \<le> k1" by (rule fstamp_dated_ge[OF t1])
    show ?thesis
    proof (cases "k1 = i")
      case True thus ?thesis using t1 by (simp add: fstamp_def)
    next
      case False
      hence ik1': "i < k1" using ik1 by simp
      hence ik2: "i < k2" using k1 by simp
      show ?thesis
        using fstamp_cases[OF ik1' t1]
      proof (elim disjE conjE)
        assume c1: "fwin \<pi> I i k1 = Confirmed" and v1: "t1 = left I"
        show ?thesis
          using fstamp_cases[OF ik2 t2]
        proof (elim disjE conjE)
          assume r2: "fwin \<pi> I i k2 = Refuted" and n2: "near \<pi> I i k2"
          have "fwin \<pi> I i k1 \<noteq> Refuted" using c1 by simp
          hence "fwin \<pi> I i k2 \<noteq> Refuted" by (rule near_between[OF ik1 _ k1 n2])
          thus ?thesis using r2 by simp
        qed (use v1 ab in simp_all)
      next
        assume "fwin \<pi> I i k1 = Refuted" and "near \<pi> I i k1" and v1: "t1 = left I - 1"
        show ?thesis using fstamp_cases[OF ik2 t2] v1 ab by auto
      next
        assume r1: "fwin \<pi> I i k1 = Refuted" and n1: "\<not> near \<pi> I i k1" and v1: "t1 = bnd I + 1"
        show ?thesis
          using fstamp_cases[OF ik2 t2]
        proof (elim disjE conjE)
          assume "fwin \<pi> I i k2 = Confirmed"
          hence "fwin \<pi> I i k2 \<noteq> Refuted" by simp
          hence "near \<pi> I i k1" by (rule near_reach[OF _ k1])
          thus ?thesis using n1 by simp
        next
          assume "fwin \<pi> I i k2 = Refuted" and n2: "near \<pi> I i k2"
          have "near \<pi> I i k1" by (rule near_later[OF n2 k1])
          thus ?thesis using n1 by simp
        qed (simp add: v1)
      qed
    qed
  qed
qed

lemma fskel_\<tau>:
  assumes "right I \<noteq> \<infinity>"
  shows "r\<tau> (fskel \<pi> I i) k = (if k \<le> ftop \<pi> i then fstamp \<pi> I i k else None)"
  using r\<tau>_skel[OF dmono_fstamp[OF assms], of \<pi> i k] by (simp add: less_Suc_eq_le)

lemma fskel_length:
  assumes "right I \<noteq> \<infinity>"
  shows "rlength (fskel \<pi> I i) = Suc (ftop \<pi> i)"
  by (rule rlength_skel[OF dmono_fstamp[OF assms]])

lemma fskel_dated:
  assumes r: "right I \<noteq> \<infinity>" and "k \<le> ftop \<pi> i" and "fstamp \<pi> I i k = Some t"
  shows "rlower (fskel \<pi> I i) k = t" and "rupper (fskel \<pi> I i) k = enat t"
proof -
  have d: "r\<tau> (fskel \<pi> I i) k = Some t" using assms by (simp add: fskel_\<tau>[OF r])
  show "rlower (fskel \<pi> I i) k = t" using d by (rule rlower_eq_known)
  show "rupper (fskel \<pi> I i) k = enat t" using d by (rule rupper_eq_known)
qed

lemma ftop_gt: "i < ftop \<pi> i" and ftop_len: "rlength \<pi> \<le> ftop \<pi> i"
  by (simp_all add: ftop_def)

lemma fskel_i:
  assumes r: "right I \<noteq> \<infinity>"
  shows "rlower (fskel \<pi> I i) i = 0" and "rupper (fskel \<pi> I i) i = enat 0"
  using fskel_dated[OF r, of i \<pi> i 0] ftop_gt[of i \<pi>] by (simp_all add: fstamp_def)

lemma fwin_dated_eq:
  assumes "r\<tau> \<pi> i = Some a" and "r\<tau> \<pi> j = Some b" and "i \<le> j"
  shows "fwin \<pi> I i j = (if mem (b - a) I then Confirmed else Refuted)"
  using fbox_dated[OF assms(1,2)] nreach_dated[OF assms] by (simp add: fwin_def)

lemma fopen_dated_ne:
  assumes "i < j" and "fwin \<pi> I i j = Open" and "fstamp \<pi> I i k = Some t"
  shows "k \<noteq> j"
  using assms fstamp_None[OF assms(1), of \<pi> I] by auto

lemma fopen_lo:
  assumes r: "right I \<noteq> \<infinity>" and ij: "i < j" and o: "fwin \<pi> I i j = Open"
  shows "rlower (fskel \<pi> I i) j \<le> left I"
proof (rule rlower_le)
  fix k t assume kj: "k \<le> j" and kt: "r\<tau> (fskel \<pi> I i) k = Some t"
  have kf: "k \<le> ftop \<pi> i" using kt by (simp add: fskel_\<tau>[OF r] split: if_splits)
  have pk: "fstamp \<pi> I i k = Some t" using kt kf by (simp add: fskel_\<tau>[OF r])
  have kj': "k < j" using kj fopen_dated_ne[OF ij o pk] by simp
  show "t \<le> left I"
  proof (cases "k = i")
    case True thus ?thesis using pk by (simp add: fstamp_def)
  next
    case False
    hence ik: "i < k" using fstamp_dated_ge[OF pk] by simp
    show ?thesis
      using fstamp_cases[OF ik pk]
    proof (elim disjE conjE)
      assume "fwin \<pi> I i k = Refuted" and n: "\<not> near \<pi> I i k"
      have "fwin \<pi> I i j \<noteq> Refuted" using o by simp
      hence "near \<pi> I i k" by (rule near_reach[OF _ kj'])
      thus ?thesis using n by simp
    qed simp_all
  qed
qed

lemma fopen_lo_near:
  assumes r: "right I \<noteq> \<infinity>" and ij: "i < j" and o: "fwin \<pi> I i j = Open"
      and c: "\<exists>k. j < k \<and> fwin \<pi> I i k = Confirmed"
  shows "rlower (fskel \<pi> I i) j \<le> left I - 1" and "0 < left I"
proof -
  obtain kc where jkc: "j < kc" and ckc: "fwin \<pi> I i kc = Confirmed" using c by blast
  have pos: "0 < left I" by (rule fwin_open_positive[OF less_imp_le[OF ij] jkc o ckc])
  have ncb: "fwin \<pi> I i k \<noteq> Confirmed" if "i \<le> k" "k < j" for k
  proof
    assume "fwin \<pi> I i k = Confirmed"
    hence "fwin \<pi> I i j = Confirmed" by (rule fwin_C_between[OF that(1) that(2) jkc _ ckc])
    thus False using o by simp
  qed
  show "rlower (fskel \<pi> I i) j \<le> left I - 1"
  proof (rule rlower_le)
    fix k t assume kj: "k \<le> j" and kt: "r\<tau> (fskel \<pi> I i) k = Some t"
    have kf: "k \<le> ftop \<pi> i" using kt by (simp add: fskel_\<tau>[OF r] split: if_splits)
    have pk: "fstamp \<pi> I i k = Some t" using kt kf by (simp add: fskel_\<tau>[OF r])
    have kj': "k < j" using kj fopen_dated_ne[OF ij o pk] by simp
    show "t \<le> left I - 1"
    proof (cases "k = i")
      case True thus ?thesis using pk by (simp add: fstamp_def)
    next
      case False
      hence ik: "i < k" using fstamp_dated_ge[OF pk] by simp
      show ?thesis
        using fstamp_cases[OF ik pk]
      proof (elim disjE conjE)
        assume "fwin \<pi> I i k = Confirmed" thus ?thesis using ncb[of k] ik kj' by simp
      next
        assume "fwin \<pi> I i k = Refuted" and n: "\<not> near \<pi> I i k"
        have "fwin \<pi> I i j \<noteq> Refuted" using o by simp
        hence "near \<pi> I i k" by (rule near_reach[OF _ kj'])
        thus ?thesis using n by simp
      qed simp
    qed
  qed
  show "0 < left I" by (rule pos)
qed

lemma fopen_hi:
  assumes r: "right I \<noteq> \<infinity>" and ij: "i < j" and o: "fwin \<pi> I i j = Open"
  shows "enat (left I) \<le> rupper (fskel \<pi> I i) j"
proof (rule le_rupper)
  have ab: "left I \<le> bnd I" by (rule right_bnd(2)[OF r])
  fix k t assume jk: "j \<le> k" and kt: "r\<tau> (fskel \<pi> I i) k = Some t"
  have kf: "k \<le> ftop \<pi> i" using kt by (simp add: fskel_\<tau>[OF r] split: if_splits)
  have pk: "fstamp \<pi> I i k = Some t" using kt kf by (simp add: fskel_\<tau>[OF r])
  have jk': "j < k" using jk fopen_dated_ne[OF ij o pk] by simp
  have ik: "i < k" using ij jk' by simp
  show "left I \<le> t"
    using fstamp_cases[OF ik pk]
  proof (elim disjE conjE)
    assume r2: "fwin \<pi> I i k = Refuted" and n2: "near \<pi> I i k"
    have "fwin \<pi> I i j \<noteq> Refuted" using o by simp
    hence "fwin \<pi> I i k \<noteq> Refuted" by (rule near_between[OF less_imp_le[OF ij] _ jk' n2])
    thus ?thesis using r2 by simp
  qed (use ab in simp_all)
qed

lemma fopen_hi_far:
  assumes r: "right I \<noteq> \<infinity>" and ij: "i < j" and o: "fwin \<pi> I i j = Open"
      and nc: "\<not> (\<exists>k. j < k \<and> fwin \<pi> I i k = Confirmed)"
  shows "enat (bnd I + 1) \<le> rupper (fskel \<pi> I i) j"
proof (rule le_rupper)
  fix k t assume jk: "j \<le> k" and kt: "r\<tau> (fskel \<pi> I i) k = Some t"
  have kf: "k \<le> ftop \<pi> i" using kt by (simp add: fskel_\<tau>[OF r] split: if_splits)
  have pk: "fstamp \<pi> I i k = Some t" using kt kf by (simp add: fskel_\<tau>[OF r])
  have jk': "j < k" using jk fopen_dated_ne[OF ij o pk] by simp
  have ik: "i < k" using ij jk' by simp
  show "bnd I + 1 \<le> t"
    using fstamp_cases[OF ik pk]
  proof (elim disjE conjE)
    assume "fwin \<pi> I i k = Confirmed" thus ?thesis using nc jk' by blast
  next
    assume r2: "fwin \<pi> I i k = Refuted" and n2: "near \<pi> I i k"
    have "fwin \<pi> I i j \<noteq> Refuted" using o by simp
    hence "fwin \<pi> I i k \<noteq> Refuted" by (rule near_between[OF less_imp_le[OF ij] _ jk' n2])
    thus ?thesis using r2 by simp
  qed simp
qed

text \<open>The witness has the windows of the given trace, also beyond its listed time-points.\<close>

lemma fwin_tail_notC:
  assumes r: "right I \<noteq> \<infinity>"
  shows "fwin \<pi> I i (ftop \<pi> i) \<noteq> Confirmed"
proof
  assume "fwin \<pi> I i (ftop \<pi> i) = Confirmed"
  hence "fbox \<pi> I i (ftop \<pi> i)" by (simp add: fwin_C)
  hence "ftop \<pi> i = i \<or> ftop \<pi> i < rlength \<pi>" by (rule fbox_listed[OF r])
  thus False using ftop_gt[of i \<pi>] ftop_len[of \<pi> i] by simp
qed

lemma fwin_fstamp:
  assumes r: "right I \<noteq> \<infinity>" and ij: "i \<le> j"
  shows "fwin (fskel \<pi> I i) I i j = fwin \<pi> I i j"
proof (cases "j = i")
  case True thus ?thesis by (simp add: fwin_diag)
next
  case False
  hence j: "i < j" using ij by simp
  have ab: "left I \<le> bnd I" and rb: "right I = enat (bnd I)" using right_bnd[OF r] by simp_all
  have ti: "r\<tau> (fskel \<pi> I i) i = Some 0" using ftop_gt[of i \<pi>] by (simp add: fskel_\<tau>[OF r] fstamp_def)
  have lr: "enat (left I) \<le> right I" by (rule left_right)
  show ?thesis
  proof (cases "j \<le> ftop \<pi> i")
    case True
    show ?thesis
    proof (cases "fstamp \<pi> I i j")
      case (Some t)
      have tj: "r\<tau> (fskel \<pi> I i) j = Some t" using Some True by (simp add: fskel_\<tau>[OF r])
      have e: "fwin (fskel \<pi> I i) I i j = (if mem (t - 0) I then Confirmed else Refuted)"
        by (rule fwin_dated_eq[OF ti tj ij])
      show ?thesis
        using fstamp_cases[OF j Some]
      proof (elim disjE conjE)
        assume "fwin \<pi> I i j = Confirmed" and "t = left I"
        thus ?thesis using e lr by simp
      next
        assume rj: "fwin \<pi> I i j = Refuted" and n: "near \<pi> I i j" and t: "t = left I - 1"
        have "0 < left I" by (rule near_positive[OF ij rj n])
        hence "\<not> left I \<le> t" using t by simp
        thus ?thesis using e rj by simp
      next
        assume "fwin \<pi> I i j = Refuted" and "t = bnd I + 1"
        thus ?thesis using e rb by simp
      qed
    next
      case None
      hence o: "fwin \<pi> I i j = Open" using fstamp_None[OF j, where \<pi> = \<pi> and I = I] by simp
      have lo: "rlower (fskel \<pi> I i) j \<le> left I" by (rule fopen_lo[OF r j o])
      have hi: "enat (left I) \<le> rupper (fskel \<pi> I i) j" by (rule fopen_hi[OF r j o])
      have dl: "dlo (fskel \<pi> I i) j i = rlower (fskel \<pi> I i) j"
        using fskel_i(2)[OF r, of \<pi> i] by (simp add: dlo_def)
      have dh: "dhi (fskel \<pi> I i) j i = rupper (fskel \<pi> I i) j"
        using fskel_i(1)[OF r, of \<pi> i] by (simp add: dhi_def flip: zero_enat_def)
      have reach: "enat (dlo (fskel \<pi> I i) j i) \<le> right I \<and> enat (left I) \<le> dhi (fskel \<pi> I i) j i"
        using dl dh lo hi ab rb by simp
      have notC: "\<not> (left I \<le> dlo (fskel \<pi> I i) j i \<and> dhi (fskel \<pi> I i) j i \<le> right I)"
      proof (cases "\<exists>k. j < k \<and> fwin \<pi> I i k = Confirmed")
        case True
        have lo1: "rlower (fskel \<pi> I i) j \<le> left I - 1" and pos: "0 < left I"
          by (rule fopen_lo_near[OF r j o True])+
        have "\<not> left I \<le> rlower (fskel \<pi> I i) j" using lo1 pos by arith
        thus ?thesis using dl by simp
      next
        case False
        have "enat (bnd I + 1) \<le> rupper (fskel \<pi> I i) j" by (rule fopen_hi_far[OF r j o False])
        hence "\<not> dhi (fskel \<pi> I i) j i \<le> right I" using dh rb
          by (cases "rupper (fskel \<pi> I i) j") simp_all
        thus ?thesis by simp
      qed
      show ?thesis using fwin_diff[OF j, where \<pi> = "fskel \<pi> I i" and I = I] reach notC o by simp
    qed
  next
    case False
    hence jt: "ftop \<pi> i < j" by simp
    have tail: "fwin \<pi> I i j = fwin \<pi> I i (ftop \<pi> i)"
      using jt by (intro fwin_tail) (simp_all add: ftop_def)
    have u: "rupper (fskel \<pi> I i) j = \<infinity>" using jt fskel_length[OF r, of \<pi> i] by (simp add: rupper_beyond)
    have dl: "dlo (fskel \<pi> I i) j i = rlower (fskel \<pi> I i) j"
      using fskel_i(2)[OF r, of \<pi> i] by (simp add: dlo_def)
    have dh: "dhi (fskel \<pi> I i) j i = \<infinity>" using u by (simp add: dhi_def)
    have notC: "\<not> (left I \<le> dlo (fskel \<pi> I i) j i \<and> dhi (fskel \<pi> I i) j i \<le> right I)"
      using dh rb by simp
    show ?thesis
    proof (cases "fwin \<pi> I i (ftop \<pi> i) = Refuted")
      case True
      have nn: "\<not> near \<pi> I i (ftop \<pi> i)"
      proof
        assume "near \<pi> I i (ftop \<pi> i)"
        then obtain j' where "ftop \<pi> i < j'" and "fwin \<pi> I i j' \<noteq> Refuted" by (auto simp: near_def)
        moreover have "fwin \<pi> I i j' = fwin \<pi> I i (ftop \<pi> i)"
          using \<open>ftop \<pi> i < j'\<close> by (intro fwin_tail) (simp_all add: ftop_def)
        ultimately show False using True by simp
      qed
      have "fstamp \<pi> I i (ftop \<pi> i) = Some (bnd I + 1)"
        using True nn ftop_gt[of i \<pi>] by (simp add: fstamp_def)
      hence "r\<tau> (fskel \<pi> I i) (ftop \<pi> i) = Some (bnd I + 1)" by (simp add: fskel_\<tau>[OF r])
      hence "bnd I + 1 \<le> rlower (fskel \<pi> I i) j" using jt by (intro le_rlower) simp_all
      hence "\<not> enat (dlo (fskel \<pi> I i) j i) \<le> right I" using dl rb by simp
      hence "fwin (fskel \<pi> I i) I i j = Refuted"
        using fwin_diff[OF j, where \<pi> = "fskel \<pi> I i" and I = I] notC by simp
      thus ?thesis using tail True by simp
    next
      case False
      hence ot: "fwin \<pi> I i (ftop \<pi> i) = Open" using fwin_tail_notC[OF r, of \<pi> i] by (cases "fwin \<pi> I i (ftop \<pi> i)") simp_all
      have "rlower (fskel \<pi> I i) j \<le> left I"
      proof (rule rlower_le)
        fix k t assume kj: "k \<le> j" and kt: "r\<tau> (fskel \<pi> I i) k = Some t"
        have kf: "k \<le> ftop \<pi> i" using kt by (simp add: fskel_\<tau>[OF r] split: if_splits)
        have pk: "fstamp \<pi> I i k = Some t" using kt kf by (simp add: fskel_\<tau>[OF r])
        have kne: "k \<noteq> ftop \<pi> i" using pk ot fstamp_None[OF ftop_gt[of i \<pi>], of \<pi> I] by auto
        show "t \<le> left I"
        proof (cases "k = i")
          case True thus ?thesis using pk by (simp add: fstamp_def)
        next
          case False
          hence ik: "i < k" using fstamp_dated_ge[OF pk] by simp
          show ?thesis
            using fstamp_cases[OF ik pk]
          proof (elim disjE conjE)
            assume "fwin \<pi> I i k = Refuted" and n: "\<not> near \<pi> I i k"
            have "k < ftop \<pi> i" using kf kne by simp
            moreover have "fwin \<pi> I i (ftop \<pi> i) \<noteq> Refuted" using ot by simp
            ultimately have "near \<pi> I i k" by (intro near_reach) simp_all
            thus ?thesis using n by simp
          qed simp_all
        qed
      qed
      hence reach: "enat (dlo (fskel \<pi> I i) j i) \<le> right I \<and> enat (left I) \<le> dhi (fskel \<pi> I i) j i"
        using dl dh ab rb by simp
      have "fwin (fskel \<pi> I i) I i j = Open"
        using fwin_diff[OF j, where \<pi> = "fskel \<pi> I i" and I = I] reach notC by simp
      thus ?thesis using tail ot by simp
    qed
  qed
qed

section \<open>Completions of the future witness\<close>

lemma rupper_attained:
  assumes "rupper \<pi> k = enat u"
  shows "\<exists>d\<ge>k. r\<tau> \<pi> d = Some u"
proof -
  let ?S = "insert \<infinity> (enat ` (Option.these (r\<tau> \<pi> ` {x. x \<ge> k \<and> x < rlength \<pi>})))"
  have "{x. k \<le> x \<and> x < rlength \<pi>} = {k ..< rlength \<pi>}" by auto
  hence fin: "finite ?S" by (simp add: Option.these_def)
  have "Min ?S \<in> ?S" using fin by (intro Min_in) simp_all
  hence "enat u \<in> ?S" using assms by (simp add: rupper_def)
  hence "u \<in> Option.these (r\<tau> \<pi> ` {x. x \<ge> k \<and> x < rlength \<pi>})" by auto
  hence "Some u \<in> r\<tau> \<pi> ` {x. x \<ge> k \<and> x < rlength \<pi>}" by (simp add: in_these_eq)
  then obtain d where "k \<le> d" and "Some u = r\<tau> \<pi> d" by blast
  thus ?thesis by (intro exI[of _ d]) simp
qed

definition flo :: "'a rtrace \<Rightarrow> \<I> \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "flo \<pi> I i k = rlower (fskel \<pi> I i) k"

definition fhi :: "'a rtrace \<Rightarrow> \<I> \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "fhi \<pi> I i k = (case rupper (fskel \<pi> I i) k of enat u \<Rightarrow> u
                  | \<infinity> \<Rightarrow> max (rlower (fskel \<pi> I i) k) (bnd I + 1))"

lemma flo_mono: "k \<le> k' \<Longrightarrow> flo \<pi> I i k \<le> flo \<pi> I i k'"
  unfolding flo_def by (rule rlower_mono_tp)

lemma fhi_mono:
  assumes kk: "k \<le> k'"
  shows "fhi \<pi> I i k \<le> fhi \<pi> I i k'"
proof (cases "rupper (fskel \<pi> I i) k'")
  case (enat u')
  have m: "rupper (fskel \<pi> I i) k \<le> rupper (fskel \<pi> I i) k'" using kk by (rule rupper_mono_tp)
  then obtain u where u: "rupper (fskel \<pi> I i) k = enat u" and "u \<le> u'"
    using enat by (cases "rupper (fskel \<pi> I i) k") auto
  thus ?thesis using enat by (simp add: fhi_def)
next
  case infinity
  show ?thesis
  proof (cases "rupper (fskel \<pi> I i) k")
    case (enat u)
    obtain d where d: "k \<le> d" "r\<tau> (fskel \<pi> I i) d = Some u" using rupper_attained[OF enat] by blast
    have "d < k'"
    proof (rule ccontr)
      assume "\<not> d < k'"
      hence "rupper (fskel \<pi> I i) k' \<le> enat u" using d by (intro rupper_le) simp_all
      thus False using infinity by simp
    qed
    hence "u \<le> rlower (fskel \<pi> I i) k'" using d by (intro le_rlower) simp_all
    thus ?thesis using enat infinity by (simp add: fhi_def)
  next
    case inf2: infinity
    have "rlower (fskel \<pi> I i) k \<le> rlower (fskel \<pi> I i) k'" using kk by (rule rlower_mono_tp)
    thus ?thesis using infinity inf2 by (simp add: fhi_def)
  qed
qed

lemma flo_le_fhi: "flo \<pi> I i k \<le> fhi \<pi> I i k"
proof (cases "rupper (fskel \<pi> I i) k")
  case (enat u)
  thus ?thesis using rlower_le_rupper[of "fskel \<pi> I i" k] by (simp add: flo_def fhi_def)
qed (simp add: flo_def fhi_def)

lemma f_dated:
  assumes r: "right I \<noteq> \<infinity>" and "k \<le> ftop \<pi> i" and "fstamp \<pi> I i k = Some t"
  shows "flo \<pi> I i k = t \<and> fhi \<pi> I i k = t"
  using fskel_dated[OF assms] by (simp add: flo_def fhi_def)

lemma f_i:
  assumes r: "right I \<noteq> \<infinity>"
  shows "flo \<pi> I i i = 0" and "fhi \<pi> I i i = 0"
  using fskel_i[OF r, of \<pi> i] by (simp_all add: flo_def fhi_def)

lemma ftail_lo:
  assumes r: "right I \<noteq> \<infinity>" and ot: "fwin \<pi> I i (ftop \<pi> i) = Open"
  shows "rlower (fskel \<pi> I i) j \<le> left I"
proof (rule rlower_le)
  fix k t assume kj: "k \<le> j" and kt: "r\<tau> (fskel \<pi> I i) k = Some t"
  have kf: "k \<le> ftop \<pi> i" using kt by (simp add: fskel_\<tau>[OF r] split: if_splits)
  have pk: "fstamp \<pi> I i k = Some t" using kt kf by (simp add: fskel_\<tau>[OF r])
  have kne: "k \<noteq> ftop \<pi> i" using pk ot fstamp_None[OF ftop_gt[of i \<pi>], of \<pi> I] by auto
  show "t \<le> left I"
  proof (cases "k = i")
    case True thus ?thesis using pk by (simp add: fstamp_def)
  next
    case False
    hence ik: "i < k" using fstamp_dated_ge[OF pk] by simp
    show ?thesis
      using fstamp_cases[OF ik pk]
    proof (elim disjE conjE)
      assume "fwin \<pi> I i k = Refuted" and n: "\<not> near \<pi> I i k"
      have "k < ftop \<pi> i" using kf kne by simp
      moreover have "fwin \<pi> I i (ftop \<pi> i) \<noteq> Refuted" using ot by simp
      ultimately have "near \<pi> I i k" by (intro near_reach) simp_all
      thus ?thesis using n by simp
    qed simp_all
  qed
qed

text \<open>The completion that keeps every listed open candidate out of the window.\<close>

definition fcut :: "'a rtrace \<Rightarrow> \<I> \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "fcut \<pi> I i k \<longleftrightarrow> \<not> (\<exists>k'. k < k' \<and> fwin \<pi> I i k' = Confirmed)"

definition fCf :: "'a rtrace \<Rightarrow> \<I> \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "fCf \<pi> I i k = (if fcut \<pi> I i k then fhi \<pi> I i k else flo \<pi> I i k)"

lemma fcut_mono: "fcut \<pi> I i k1 \<Longrightarrow> k1 \<le> k2 \<Longrightarrow> fcut \<pi> I i k2"
  unfolding fcut_def using order_le_less_trans by blast

lemma dmono_fCf: "dmono n (\<lambda>k. Some (fCf \<pi> I i k))"
  unfolding dmono_def
proof (intro allI impI)
  fix k1 k2 t1 t2
  assume k12: "k1 \<le> k2" and "k2 < n"
    and t1: "Some (fCf \<pi> I i k1) = Some t1" and t2: "Some (fCf \<pi> I i k2) = Some t2"
  have "fCf \<pi> I i k1 \<le> fCf \<pi> I i k2"
  proof (cases "fcut \<pi> I i k1")
    case True
    hence "fcut \<pi> I i k2" using k12 by (rule fcut_mono)
    thus ?thesis using True fhi_mono[OF k12] by (simp add: fCf_def)
  next
    case False
    have a: "flo \<pi> I i k1 \<le> flo \<pi> I i k2" using k12 by (rule flo_mono)
    have b: "flo \<pi> I i k2 \<le> fhi \<pi> I i k2" by (rule flo_le_fhi)
    show ?thesis using False a b by (auto simp: fCf_def)
  qed
  thus "t1 \<le> t2" using t1 t2 by simp
qed

lemma ext_fCf:
  assumes r: "right I \<noteq> \<infinity>"
  shows "\<forall>k t. k < Suc (ftop \<pi> i) \<longrightarrow> fstamp \<pi> I i k = Some t \<longrightarrow> fCf \<pi> I i k = t"
proof (intro allI impI)
  fix k t assume k: "k < Suc (ftop \<pi> i)" and kt: "fstamp \<pi> I i k = Some t"
  have "flo \<pi> I i k = t \<and> fhi \<pi> I i k = t" by (rule f_dated[OF r]) (use k kt in simp_all)
  thus "fCf \<pi> I i k = t" by (simp add: fCf_def)
qed

lemma fCf_window:
  assumes r: "right I \<noteq> \<infinity>" and ij: "i \<le> j" and jt: "j \<le> ftop \<pi> i"
  shows "mem (fCf \<pi> I i j - fCf \<pi> I i i) I \<longleftrightarrow> fwin \<pi> I i j = Confirmed"
proof -
  have ti: "fCf \<pi> I i i = 0" using f_i[OF r, of \<pi> i] by (simp add: fCf_def)
  have ab: "left I \<le> bnd I" and rb: "right I = enat (bnd I)" using right_bnd[OF r] by simp_all
  show ?thesis
  proof (cases "j = i")
    case True thus ?thesis using ti by (simp add: fwin_diag)
  next
    case False
    hence j: "i < j" using ij by simp
    show ?thesis
    proof (cases "fstamp \<pi> I i j")
      case (Some t)
      have fj: "fCf \<pi> I i j = t" using ext_fCf[OF r, of \<pi> i] Some jt by simp
      show ?thesis
        using fstamp_cases[OF j Some]
      proof (elim disjE conjE)
        assume "fwin \<pi> I i j = Confirmed" and "t = left I"
        thus ?thesis using fj ti left_right[of I] by simp
      next
        assume rj: "fwin \<pi> I i j = Refuted" and n: "near \<pi> I i j" and t: "t = left I - 1"
        have "0 < left I" by (rule near_positive[OF ij rj n])
        hence "\<not> left I \<le> t" using t by simp
        thus ?thesis using fj ti rj by simp
      next
        assume "fwin \<pi> I i j = Refuted" and "t = bnd I + 1"
        thus ?thesis using fj ti rb by simp
      qed
    next
      case None
      hence o: "fwin \<pi> I i j = Open" using fstamp_None[OF j, where \<pi> = \<pi> and I = I] by simp
      have "\<not> mem (fCf \<pi> I i j) I"
      proof (cases "fcut \<pi> I i j")
        case True
        hence nc: "\<not> (\<exists>k. j < k \<and> fwin \<pi> I i k = Confirmed)" by (simp add: fcut_def)
        have "bnd I + 1 \<le> fhi \<pi> I i j"
        proof (cases "rupper (fskel \<pi> I i) j")
          case (enat u)
          have "enat (bnd I + 1) \<le> rupper (fskel \<pi> I i) j" by (rule fopen_hi_far[OF r j o nc])
          thus ?thesis using enat by (simp add: fhi_def)
        qed (simp add: fhi_def)
        thus ?thesis using True rb by (simp add: fCf_def)
      next
        case False
        hence c: "\<exists>k. j < k \<and> fwin \<pi> I i k = Confirmed" by (simp add: fcut_def)
        have lo1: "rlower (fskel \<pi> I i) j \<le> left I - 1" and pos: "0 < left I"
          by (rule fopen_lo_near[OF r j o c])+
        have "\<not> left I \<le> flo \<pi> I i j" using lo1 pos by (simp add: flo_def)
        thus ?thesis using False by (simp add: fCf_def)
      qed
      thus ?thesis using ti o by simp
    qed
  qed
qed

text \<open>The completion that puts a reachable candidate into the window.\<close>

definition fRf :: "'a rtrace \<Rightarrow> \<I> \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "fRf \<pi> I i j0 k = (if k < j0 then flo \<pi> I i k else if k = j0 then left I else fhi \<pi> I i k)"

lemma freach_mid:
  assumes r: "right I \<noteq> \<infinity>" and ij0: "i \<le> j0" and w: "fwin \<pi> I i j0 \<noteq> Refuted"
  shows "flo \<pi> I i j0 \<le> left I" and "left I \<le> fhi \<pi> I i j0" and "j0 = i \<Longrightarrow> left I = 0"
proof -
  have ab: "left I \<le> bnd I" using right_bnd[OF r] by simp
  have hiinf: "left I \<le> fhi \<pi> I i j0" if "rupper (fskel \<pi> I i) j0 = \<infinity>"
    using that ab by (simp add: fhi_def)
  have "(flo \<pi> I i j0 \<le> left I \<and> left I \<le> fhi \<pi> I i j0) \<and> (j0 = i \<longrightarrow> left I = 0)"
  proof (cases "j0 = i")
    case True
    hence "fwin \<pi> I i i = Confirmed" using w fwin_diag[of \<pi> I i] by (simp split: if_splits)
    hence "left I = 0" using fwin_diag_C[of \<pi> I i] by simp
    thus ?thesis using True f_i[OF r, of \<pi> i] by simp
  next
    case False
    hence j: "i < j0" using ij0 by simp
    show ?thesis
    proof (cases "j0 \<le> ftop \<pi> i")
      case True
      show ?thesis
      proof (cases "fwin \<pi> I i j0")
        case Confirmed
        hence "fstamp \<pi> I i j0 = Some (left I)" using j by (simp add: fstamp_def)
        thus ?thesis using f_dated[OF r True] False by simp
      next
        case Open
        have lo: "flo \<pi> I i j0 \<le> left I" unfolding flo_def by (rule fopen_lo[OF r j Open])
        have hi: "enat (left I) \<le> rupper (fskel \<pi> I i) j0" by (rule fopen_hi[OF r j Open])
        have "left I \<le> fhi \<pi> I i j0"
        proof (cases "rupper (fskel \<pi> I i) j0")
          case (enat u) thus ?thesis using hi by (simp add: fhi_def)
        qed (rule hiinf)
        thus ?thesis using lo False by simp
      qed (use w in simp)
    next
      case False
      hence jt: "ftop \<pi> i < j0" by simp
      have "fwin \<pi> I i j0 = fwin \<pi> I i (ftop \<pi> i)" using jt by (intro fwin_tail) (simp_all add: ftop_def)
      hence ot: "fwin \<pi> I i (ftop \<pi> i) = Open"
        using w fwin_tail_notC[OF r, of \<pi> i] by (cases "fwin \<pi> I i (ftop \<pi> i)") simp_all
      have lo: "flo \<pi> I i j0 \<le> left I" unfolding flo_def by (rule ftail_lo[OF r ot])
      have "rupper (fskel \<pi> I i) j0 = \<infinity>" using jt fskel_length[OF r, of \<pi> i] by (simp add: rupper_beyond)
      hence "left I \<le> fhi \<pi> I i j0" by (rule hiinf)
      thus ?thesis using lo \<open>j0 \<noteq> i\<close> by simp
    qed
  qed
  thus "flo \<pi> I i j0 \<le> left I" and "left I \<le> fhi \<pi> I i j0" and "j0 = i \<Longrightarrow> left I = 0" by simp_all
qed

lemma dmono_fRf:
  assumes r: "right I \<noteq> \<infinity>" and ij0: "i \<le> j0" and w: "fwin \<pi> I i j0 \<noteq> Refuted"
  shows "dmono n (\<lambda>k. Some (fRf \<pi> I i j0 k))"
  unfolding dmono_def
proof (intro allI impI)
  fix k1 k2 t1 t2
  assume k12: "k1 \<le> k2" and "k2 < n"
    and t1: "Some (fRf \<pi> I i j0 k1) = Some t1" and t2: "Some (fRf \<pi> I i j0 k2) = Some t2"
  note m = freach_mid[OF r ij0 w]
  have lo: "flo \<pi> I i k \<le> left I" if "k \<le> j0" for k
    using flo_mono[OF that, of \<pi> I i] m(1) by simp
  have hi: "left I \<le> fhi \<pi> I i k" if "j0 \<le> k" for k
    using fhi_mono[OF that, of \<pi> I i] m(2) by simp
  have "fRf \<pi> I i j0 k1 \<le> fRf \<pi> I i j0 k2"
  proof (cases "k2 < j0")
    case True thus ?thesis using k12 flo_mono[OF k12] by (simp add: fRf_def)
  next
    case False
    show ?thesis
    proof (cases "k1 < j0")
      case True
      have "fRf \<pi> I i j0 k1 \<le> left I" using True lo by (simp add: fRf_def)
      moreover have "left I \<le> fRf \<pi> I i j0 k2" using False hi by (auto simp: fRf_def)
      ultimately show ?thesis by simp
    next
      case k1j: False
      show ?thesis
      proof (cases "k1 = j0")
        case True thus ?thesis using False hi by (auto simp: fRf_def)
      next
        case False
        hence "j0 < k1" using k1j by simp
        thus ?thesis using k12 fhi_mono[OF k12] by (simp add: fRf_def)
      qed
    qed
  qed
  thus "t1 \<le> t2" using t1 t2 by simp
qed

lemma ext_fRf:
  assumes r: "right I \<noteq> \<infinity>" and ij0: "i \<le> j0" and w: "fwin \<pi> I i j0 \<noteq> Refuted"
  shows "\<forall>k t. k < Suc (ftop \<pi> i) \<longrightarrow> fstamp \<pi> I i k = Some t \<longrightarrow> fRf \<pi> I i j0 k = t"
proof (intro allI impI)
  fix k t assume k: "k < Suc (ftop \<pi> i)" and kt: "fstamp \<pi> I i k = Some t"
  have d: "flo \<pi> I i k = t \<and> fhi \<pi> I i k = t" by (rule f_dated[OF r]) (use k kt in simp_all)
  show "fRf \<pi> I i j0 k = t"
  proof (cases "k = j0")
    case True
    show ?thesis
    proof (cases "j0 = i")
      case True
      hence "left I = 0" using freach_mid(3)[OF r ij0 w] by simp
      thus ?thesis using kt \<open>k = j0\<close> True by (simp add: fRf_def fstamp_def)
    next
      case False
      hence "i < k" using \<open>k = j0\<close> ij0 by simp
      thus ?thesis using fstamp_cases[OF _ kt] w \<open>k = j0\<close> by (auto simp: fRf_def)
    qed
  qed (use d in \<open>auto simp: fRf_def\<close>)
qed

lemma fRf_window:
  assumes r: "right I \<noteq> \<infinity>" and ij0: "i \<le> j0" and w: "fwin \<pi> I i j0 \<noteq> Refuted"
  shows "mem (fRf \<pi> I i j0 j0 - fRf \<pi> I i j0 i) I"
proof (cases "j0 = i")
  case True
  hence "left I = 0" using freach_mid(3)[OF r ij0 w] by simp
  thus ?thesis using True by (simp add: fRf_def flip: zero_enat_def)
next
  case False
  hence "fRf \<pi> I i j0 i = 0" using ij0 f_i[OF r, of \<pi> i] by (simp add: fRf_def)
  moreover have "fRf \<pi> I i j0 j0 = left I" by (simp add: fRf_def)
  moreover have "enat (left I) \<le> right I" by (rule left_right)
  ultimately show ?thesis by simp
qed

lemma restamp2:
  assumes dT: "dmono n T" and dF: "dmono n2 (\<lambda>k. Some (F k))" and nn: "n \<le> n2"
      and ext: "\<forall>k t. k < n \<longrightarrow> T k = Some t \<longrightarrow> F k = t"
      and ca: "\<And>k. cons3 (A k) (a k)" and cb: "\<And>k. cons3 (B k) (b k)"
  shows "rembed (wpi (skel n T) n A B) (wsig (skel n2 (\<lambda>k. Some (F k))) n2 A B a b)"
    and "\<forall>k<n2. \<tau> (wsig (skel n2 (\<lambda>k. Some (F k))) n2 A B a b) k = F k"
proof -
  have x: "extends (wpi (skel n T) n A B) (wpi (skel n2 (\<lambda>k. Some (F k))) n2 A B)"
    unfolding extends_def using dT dF ext nn
    by (auto simp: r\<Gamma>_reface rsettled_reface rlength_skel r\<tau>_skel split: if_splits)
  show "rembed (wpi (skel n T) n A B) (wsig (skel n2 (\<lambda>k. Some (F k))) n2 A B a b)"
    by (rule extends_rembed[OF x rembed_wsig[OF ca cb]])
  show "\<forall>k<n2. \<tau> (wsig (skel n2 (\<lambda>k. Some (F k))) n2 A B a b) k = F k"
  proof (intro allI impI)
    fix k assume k: "k < n2"
    have "r\<tau> (skel n2 (\<lambda>k. Some (F k)) :: (Formula.name \<times> event_data list) rtrace) k = Some (F k)"
      using dF k by (simp add: r\<tau>_skel)
    hence "rlower (skel n2 (\<lambda>k. Some (F k)) :: (Formula.name \<times> event_data list) rtrace) k = F k"
      by (rule rlower_eq_known)
    thus "\<tau> (wsig (skel n2 (\<lambda>k. Some (F k))) n2 A B a b) k = F k"
      using k dF by (simp add: rwit_stamp_def rlength_skel)
  qed
qed

section \<open>Future windows without a right end\<close>

text \<open>Without a right end a candidate falls out of the window only by lying too close to the
  time-point.  The candidates that fall out come first, then the open ones, then the certain ones,
  and no time-point at or beyond @{term "ftop \<pi> i"} falls out.\<close>

lemma fwin_inf:
  assumes r: "right I = \<infinity>" and ij: "i < j"
  shows "fwin \<pi> I i j =
    (if left I \<le> dlo \<pi> j i then Confirmed else if enat (left I) \<le> dhi \<pi> j i then Open else Refuted)"
  using fwin_diff[OF ij, of \<pi> I] r by simp

lemma finf_C_up:
  assumes r: "right I = \<infinity>" and ik: "i < k" and kj: "k \<le> j" and c: "fwin \<pi> I i k = Confirmed"
  shows "fwin \<pi> I i j = Confirmed"
proof -
  have ij: "i < j" using ik kj by simp
  have "left I \<le> dlo \<pi> k i" using c fwin_inf[OF r ik, of \<pi>] by (simp split: if_splits)
  also have "\<dots> \<le> dlo \<pi> j i" using kj by (rule dlo_mono)
  finally show ?thesis using fwin_inf[OF r ij, of \<pi>] by simp
qed

lemma finf_R_down:
  assumes r: "right I = \<infinity>" and ij: "i < j" and jk: "j \<le> k" and rk: "fwin \<pi> I i k = Refuted"
  shows "fwin \<pi> I i j = Refuted"
proof -
  have ik: "i < k" using ij jk by simp
  have hk: "\<not> enat (left I) \<le> dhi \<pi> k i" using rk fwin_inf[OF r ik, of \<pi>] by (simp split: if_splits)
  have hj: "\<not> enat (left I) \<le> dhi \<pi> j i"
  proof
    assume "enat (left I) \<le> dhi \<pi> j i"
    also have "dhi \<pi> j i \<le> dhi \<pi> k i" using jk by (rule dhi_mono)
    finally show False using hk by simp
  qed
  have lj: "\<not> left I \<le> dlo \<pi> j i"
  proof
    assume "left I \<le> dlo \<pi> j i"
    hence "enat (left I) \<le> enat (dlo \<pi> j i)" by simp
    also have "\<dots> \<le> dhi \<pi> j i" using ij by (intro dlo_le_dhi) simp
    finally show False using hj by simp
  qed
  show ?thesis using hj lj fwin_inf[OF r ij, of \<pi>] by simp
qed

lemma finf_beyond:
  assumes r: "right I = \<infinity>" and j: "ftop \<pi> i \<le> j"
  shows "fwin \<pi> I i j \<noteq> Refuted"
proof -
  have ij: "i < j" using ftop_gt[of i \<pi>] j by simp
  have "rlength \<pi> \<le> j" using ftop_len[of \<pi> i] j by simp
  hence "rupper \<pi> j = \<infinity>" by (rule rupper_beyond)
  hence "dhi \<pi> j i = \<infinity>" by (simp add: dhi_def)
  thus ?thesis using fwin_inf[OF r ij, of \<pi>] by simp
qed

lemma finf_R_pos:
  assumes r: "right I = \<infinity>" and ij: "i \<le> j" and rj: "fwin \<pi> I i j = Refuted"
  shows "0 < left I"
proof (cases "j = i")
  case True thus ?thesis using rj fwin_diag_R[of \<pi> I i] by simp
next
  case False
  hence ij': "i < j" using ij by simp
  have "\<not> enat (left I) \<le> dhi \<pi> j i" using rj fwin_inf[OF r ij', of \<pi>] by (simp split: if_splits)
  thus ?thesis by (cases "left I = 0") (simp_all flip: zero_enat_def)
qed

lemma finf_C_zero:
  assumes r: "right I = \<infinity>" and l: "left I = 0" and ij: "i \<le> j"
  shows "fwin \<pi> I i j = Confirmed"
proof (cases "j = i")
  case True thus ?thesis using l fwin_diag_C[of \<pi> I i] by simp
next
  case False
  hence ij': "i < j" using ij by simp
  show ?thesis using l fwin_inf[OF r ij', of \<pi>] by simp
qed

text \<open>The witness dates @{term i} at 0, a certain candidate at the left end, an unreachable one
  just below the left end, and leaves an open candidate undated.\<close>

definition istamp :: "'a rtrace \<Rightarrow> \<I> \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat option" where
  "istamp \<pi> I i k =
     (if k < i then None
      else if k = i then Some 0
      else if fwin \<pi> I i k = Confirmed then Some (left I)
      else if fwin \<pi> I i k = Refuted then Some (left I - 1)
      else None)"

abbreviation iskel :: "'a rtrace \<Rightarrow> \<I> \<Rightarrow> nat \<Rightarrow> 'a rtrace" where
  "iskel \<pi> I i \<equiv> skel (Suc (ftop \<pi> i)) (istamp \<pi> I i)"

lemma istamp_cases:
  assumes "i < k" and "istamp \<pi> I i k = Some t"
  shows "(fwin \<pi> I i k = Confirmed \<and> t = left I) \<or> (fwin \<pi> I i k = Refuted \<and> t = left I - 1)"
  using assms by (auto simp: istamp_def split: if_splits)

lemma istamp_dated_ge: "istamp \<pi> I i k = Some t \<Longrightarrow> i \<le> k"
  by (auto simp: istamp_def split: if_splits)

lemma istamp_le: "istamp \<pi> I i k = Some t \<Longrightarrow> t \<le> left I"
  by (auto simp: istamp_def split: if_splits)

lemma dmono_istamp:
  assumes r: "right I = \<infinity>"
  shows "dmono n (istamp \<pi> I i)"
  unfolding dmono_def
proof (intro allI impI)
  fix k1 k2 t1 t2
  assume k12: "k1 \<le> k2" and "k2 < n"
    and t1: "istamp \<pi> I i k1 = Some t1" and t2: "istamp \<pi> I i k2 = Some t2"
  show "t1 \<le> t2"
  proof (cases "k1 = k2")
    case True thus ?thesis using t1 t2 by simp
  next
    case False
    hence k1: "k1 < k2" using k12 by simp
    have ik1: "i \<le> k1" by (rule istamp_dated_ge[OF t1])
    show ?thesis
    proof (cases "k1 = i")
      case True thus ?thesis using t1 by (simp add: istamp_def)
    next
      case False
      hence ik1': "i < k1" using ik1 by simp
      hence ik2: "i < k2" using k1 by simp
      show ?thesis
        using istamp_cases[OF ik1' t1]
      proof (elim disjE conjE)
        assume c1: "fwin \<pi> I i k1 = Confirmed" and v1: "t1 = left I"
        have "fwin \<pi> I i k2 = Confirmed" by (rule finf_C_up[OF r ik1' k12 c1])
        thus ?thesis using istamp_cases[OF ik2 t2] v1 by auto
      next
        assume "fwin \<pi> I i k1 = Refuted" and v1: "t1 = left I - 1"
        thus ?thesis using istamp_cases[OF ik2 t2] by auto
      qed
    qed
  qed
qed

lemma iskel_\<tau>:
  assumes r: "right I = \<infinity>"
  shows "r\<tau> (iskel \<pi> I i) k = (if k \<le> ftop \<pi> i then istamp \<pi> I i k else None)"
  using r\<tau>_skel[OF dmono_istamp[OF r, of "Suc (ftop \<pi> i)" \<pi> i], of k] by (simp add: less_Suc_eq_le)

lemma iskel_length:
  assumes r: "right I = \<infinity>"
  shows "rlength (iskel \<pi> I i) = Suc (ftop \<pi> i)"
  by (rule rlength_skel[OF dmono_istamp[OF r]])

lemma iskel_dated:
  assumes r: "right I = \<infinity>" and "k \<le> ftop \<pi> i" and "istamp \<pi> I i k = Some t"
  shows "rlower (iskel \<pi> I i) k = t" and "rupper (iskel \<pi> I i) k = enat t"
proof -
  have d: "r\<tau> (iskel \<pi> I i) k = Some t" using assms by (simp add: iskel_\<tau>[OF r])
  show "rlower (iskel \<pi> I i) k = t" using d by (rule rlower_eq_known)
  show "rupper (iskel \<pi> I i) k = enat t" using d by (rule rupper_eq_known)
qed

lemma iskel_i:
  assumes r: "right I = \<infinity>"
  shows "rlower (iskel \<pi> I i) i = 0" and "rupper (iskel \<pi> I i) i = enat 0"
proof -
  have it: "i \<le> ftop \<pi> i" using ftop_gt[of i \<pi>] by simp
  have s: "istamp \<pi> I i i = Some 0" by (simp add: istamp_def)
  show "rlower (iskel \<pi> I i) i = 0" by (rule iskel_dated(1)[OF r it s])
  show "rupper (iskel \<pi> I i) i = enat 0" by (rule iskel_dated(2)[OF r it s])
qed

lemma iskel_le_left:
  assumes r: "right I = \<infinity>"
  shows "rlower (iskel \<pi> I i) k \<le> left I"
proof (rule rlower_le)
  fix k' t assume "k' \<le> k" and kt: "r\<tau> (iskel \<pi> I i) k' = Some t"
  have "istamp \<pi> I i k' = Some t" using kt by (simp add: iskel_\<tau>[OF r] split: if_splits)
  thus "t \<le> left I" by (rule istamp_le)
qed

lemma iskel_lo:
  assumes r: "right I = \<infinity>" and j: "i < j" and nc: "fwin \<pi> I i j \<noteq> Confirmed"
  shows "rlower (iskel \<pi> I i) j \<le> left I - 1"
proof (rule rlower_le)
  fix k t assume kj: "k \<le> j" and kt: "r\<tau> (iskel \<pi> I i) k = Some t"
  have ks: "istamp \<pi> I i k = Some t" using kt by (simp add: iskel_\<tau>[OF r] split: if_splits)
  show "t \<le> left I - 1"
  proof (cases "k = i")
    case True thus ?thesis using ks by (simp add: istamp_def)
  next
    case False
    hence ik: "i < k" using istamp_dated_ge[OF ks] by simp
    have "fwin \<pi> I i k \<noteq> Confirmed"
    proof
      assume "fwin \<pi> I i k = Confirmed"
      hence "fwin \<pi> I i j = Confirmed" by (rule finf_C_up[OF r ik kj])
      thus False using nc by simp
    qed
    thus ?thesis using istamp_cases[OF ik ks] by auto
  qed
qed

text \<open>The witness has the windows of the given trace, also beyond its listed time-points.\<close>

lemma fwin_istamp:
  assumes r: "right I = \<infinity>" and ij: "i \<le> j"
  shows "fwin (iskel \<pi> I i) I i j = fwin \<pi> I i j"
proof (cases "j = i")
  case True thus ?thesis by (simp add: fwin_diag)
next
  case False
  hence j: "i < j" using ij by simp
  have dl: "dlo (iskel \<pi> I i) j i = rlower (iskel \<pi> I i) j" by (simp add: dlo_def iskel_i[OF r])
  have dh: "dhi (iskel \<pi> I i) j i = rupper (iskel \<pi> I i) j"
    by (simp add: dhi_def iskel_i[OF r] flip: zero_enat_def)
  note fs = fwin_inf[OF r j, of "iskel \<pi> I i"]
  show ?thesis
  proof (cases "fwin \<pi> I i j")
    case Confirmed
    obtain k where ik: "i < k" and kj: "k \<le> j" and kt: "k \<le> ftop \<pi> i"
      and ck: "fwin \<pi> I i k = Confirmed"
    proof (cases "j \<le> ftop \<pi> i")
      case True thus ?thesis using that[of j] j Confirmed by simp
    next
      case False
      have "fwin \<pi> I i (ftop \<pi> i) = fwin \<pi> I i j"
        using False by (intro fwin_tail) (simp_all add: ftop_def not_le)
      thus ?thesis using that[of "ftop \<pi> i"] False Confirmed ftop_gt[of i \<pi>] by simp
    qed
    have st: "r\<tau> (iskel \<pi> I i) k = Some (left I)"
      using ik kt ck by (simp add: iskel_\<tau>[OF r] istamp_def)
    have "left I \<le> rlower (iskel \<pi> I i) j" by (rule le_rlower[OF kj st])
    thus ?thesis using fs dl Confirmed by simp
  next
    case Refuted
    have jt: "j < ftop \<pi> i"
    proof (rule ccontr)
      assume "\<not> j < ftop \<pi> i"
      hence "ftop \<pi> i \<le> j" by simp
      hence "fwin \<pi> I i j \<noteq> Refuted" by (rule finf_beyond[OF r])
      thus False using Refuted by simp
    qed
    have pos: "0 < left I" by (rule finf_R_pos[OF r ij Refuted])
    have st: "r\<tau> (iskel \<pi> I i) j = Some (left I - 1)"
      using j jt Refuted by (simp add: iskel_\<tau>[OF r] istamp_def)
    have lo: "rlower (iskel \<pi> I i) j \<le> left I - 1" by (rule iskel_lo[OF r j]) (simp add: Refuted)
    have hi: "rupper (iskel \<pi> I i) j \<le> enat (left I - 1)" by (rule rupper_le[OF le_refl st])
    have n1: "\<not> left I \<le> rlower (iskel \<pi> I i) j" using lo pos by arith
    have n2: "\<not> enat (left I) \<le> rupper (iskel \<pi> I i) j"
    proof
      assume "enat (left I) \<le> rupper (iskel \<pi> I i) j"
      hence "enat (left I) \<le> enat (left I - 1)" using hi by (rule order_trans)
      hence "left I \<le> left I - 1" by simp
      thus False using pos by arith
    qed
    show ?thesis using fs dl dh n1 n2 Refuted by simp
  next
    case Open
    have pos: "0 < left I"
    proof (rule ccontr)
      assume "\<not> 0 < left I"
      hence "fwin \<pi> I i j = Confirmed" using finf_C_zero[OF r _ ij] by simp
      thus False using Open by simp
    qed
    have lo: "rlower (iskel \<pi> I i) j \<le> left I - 1" by (rule iskel_lo[OF r j]) (simp add: Open)
    have n1: "\<not> left I \<le> rlower (iskel \<pi> I i) j" using lo pos by arith
    have up: "enat (left I) \<le> rupper (iskel \<pi> I i) j"
    proof (rule le_rupper)
      fix k t assume jk: "j \<le> k" and kt: "r\<tau> (iskel \<pi> I i) k = Some t"
      have ks: "istamp \<pi> I i k = Some t" using kt by (simp add: iskel_\<tau>[OF r] split: if_splits)
      have ik: "i < k" using j jk by simp
      have "fwin \<pi> I i k \<noteq> Refuted"
      proof
        assume "fwin \<pi> I i k = Refuted"
        hence "fwin \<pi> I i j = Refuted" by (rule finf_R_down[OF r j jk])
        thus False using Open by simp
      qed
      thus "left I \<le> t" using istamp_cases[OF ik ks] by auto
    qed
    show ?thesis using fs dl dh n1 up Open by simp
  qed
qed

text \<open>The completion that keeps every open candidate out of the window takes the least admissible
  time-stamps.  The completion that puts a reachable candidate into the window dates it and every
  later time-point at the left end.\<close>

definition iCf :: "'a rtrace \<Rightarrow> \<I> \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "iCf \<pi> I i k = rlower (iskel \<pi> I i) k"

definition iRf :: "'a rtrace \<Rightarrow> \<I> \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "iRf \<pi> I i j0 k = (if k < j0 then rlower (iskel \<pi> I i) k else left I)"

lemma dmono_iCf: "dmono n (\<lambda>k. Some (iCf \<pi> I i k))"
  unfolding dmono_def
proof (intro allI impI)
  fix k1 k2 t1 t2
  assume k12: "k1 \<le> k2" and "k2 < n"
    and t1: "Some (iCf \<pi> I i k1) = Some t1" and t2: "Some (iCf \<pi> I i k2) = Some t2"
  have "iCf \<pi> I i k1 \<le> iCf \<pi> I i k2" unfolding iCf_def using k12 by (rule rlower_mono_tp)
  thus "t1 \<le> t2" using t1 t2 by simp
qed

lemma ext_iCf:
  assumes r: "right I = \<infinity>"
  shows "\<forall>k t. k < Suc (ftop \<pi> i) \<longrightarrow> istamp \<pi> I i k = Some t \<longrightarrow> iCf \<pi> I i k = t"
proof (intro allI impI)
  fix k t assume k: "k < Suc (ftop \<pi> i)" and kt: "istamp \<pi> I i k = Some t"
  have kf: "k \<le> ftop \<pi> i" using k by simp
  show "iCf \<pi> I i k = t" unfolding iCf_def by (rule iskel_dated(1)[OF r kf kt])
qed

lemma iCf_window:
  assumes r: "right I = \<infinity>" and ij: "i \<le> j"
  shows "mem (iCf \<pi> I i j - iCf \<pi> I i i) I \<longleftrightarrow> fwin \<pi> I i j = Confirmed"
proof (cases "j = i")
  case True thus ?thesis by (simp add: fwin_diag)
next
  case False
  hence j: "i < j" using ij by simp
  have ti: "iCf \<pi> I i i = 0" unfolding iCf_def by (rule iskel_i(1)[OF r])
  have dl: "dlo (iskel \<pi> I i) j i = iCf \<pi> I i j" by (simp add: dlo_def iCf_def iskel_i[OF r])
  have "fwin \<pi> I i j = fwin (iskel \<pi> I i) I i j" by (rule fwin_istamp[OF r ij, symmetric])
  also have "\<dots> = (if left I \<le> iCf \<pi> I i j then Confirmed
                   else if enat (left I) \<le> dhi (iskel \<pi> I i) j i then Open else Refuted)"
    using fwin_inf[OF r j, of "iskel \<pi> I i"] dl by simp
  finally show ?thesis using ti r by auto
qed

lemma dmono_iRf:
  assumes r: "right I = \<infinity>"
  shows "dmono n (\<lambda>k. Some (iRf \<pi> I i j0 k))"
  unfolding dmono_def
proof (intro allI impI)
  fix k1 k2 t1 t2
  assume k12: "k1 \<le> k2" and "k2 < n"
    and t1: "Some (iRf \<pi> I i j0 k1) = Some t1" and t2: "Some (iRf \<pi> I i j0 k2) = Some t2"
  have "iRf \<pi> I i j0 k1 \<le> iRf \<pi> I i j0 k2"
  proof (cases "k2 < j0")
    case True
    hence "k1 < j0" using k12 by simp
    thus ?thesis using True rlower_mono_tp[OF k12, of "iskel \<pi> I i"] by (simp add: iRf_def)
  next
    case False
    thus ?thesis using iskel_le_left[OF r, of \<pi> i k1] by (simp add: iRf_def)
  qed
  thus "t1 \<le> t2" using t1 t2 by simp
qed

lemma finf_reach_i:
  assumes "fwin \<pi> I i i \<noteq> Refuted"
  shows "left I = 0"
proof -
  have "fwin \<pi> I i i = Confirmed" using assms fwin_diag[of \<pi> I i] by (simp split: if_splits)
  thus ?thesis using fwin_diag_C[of \<pi> I i] by simp
qed

lemma ext_iRf:
  assumes r: "right I = \<infinity>" and ij0: "i \<le> j0" and w: "fwin \<pi> I i j0 \<noteq> Refuted"
  shows "\<forall>k t. k < Suc (ftop \<pi> i) \<longrightarrow> istamp \<pi> I i k = Some t \<longrightarrow> iRf \<pi> I i j0 k = t"
proof (intro allI impI)
  fix k t assume k: "k < Suc (ftop \<pi> i)" and kt: "istamp \<pi> I i k = Some t"
  have kf: "k \<le> ftop \<pi> i" using k by simp
  have lo: "rlower (iskel \<pi> I i) k = t" by (rule iskel_dated(1)[OF r kf kt])
  show "iRf \<pi> I i j0 k = t"
  proof (cases "k < j0")
    case True thus ?thesis using lo by (simp add: iRf_def)
  next
    case False
    hence jk: "j0 \<le> k" by simp
    have "t = left I"
    proof (cases "k = i")
      case True
      hence "j0 = i" using jk ij0 by simp
      hence "left I = 0" using w by (intro finf_reach_i) simp
      thus ?thesis using kt True by (simp add: istamp_def)
    next
      case False
      hence ik: "i < k" using istamp_dated_ge[OF kt] by simp
      have "fwin \<pi> I i k \<noteq> Refuted"
      proof
        assume rk: "fwin \<pi> I i k = Refuted"
        show False
        proof (cases "j0 = i")
          case True
          hence "left I = 0" using w by (intro finf_reach_i) simp
          hence "fwin \<pi> I i k = Confirmed" using ik by (intro finf_C_zero[OF r]) simp_all
          thus False using rk by simp
        next
          case False
          hence "i < j0" using ij0 by simp
          hence "fwin \<pi> I i j0 = Refuted" by (rule finf_R_down[OF r _ jk rk])
          thus False using w by simp
        qed
      qed
      thus ?thesis using istamp_cases[OF ik kt] by auto
    qed
    thus ?thesis using False by (simp add: iRf_def)
  qed
qed

lemma iRf_window:
  assumes r: "right I = \<infinity>" and ij0: "i \<le> j0" and w: "fwin \<pi> I i j0 \<noteq> Refuted"
  shows "mem (iRf \<pi> I i j0 j0 - iRf \<pi> I i j0 i) I"
proof (cases "j0 = i")
  case True
  hence "left I = 0" using w by (intro finf_reach_i) simp
  thus ?thesis using True r by (simp add: iRf_def flip: zero_enat_def)
next
  case False
  hence "i < j0" using ij0 by simp
  hence "iRf \<pi> I i j0 i = 0" using iskel_i(1)[OF r, of \<pi> i] by (simp add: iRf_def)
  moreover have "iRf \<pi> I i j0 j0 = left I" by (simp add: iRf_def)
  ultimately show ?thesis using r by simp
qed

section \<open>Optimality for the future windows\<close>

text \<open>A skeleton for a future window is a trace whose windows from @{term i} on are those of
  the given trace.  A witness adds the two completions of the skeleton.\<close>

definition fsk :: "(Formula.name \<times> event_data list) rtrace \<Rightarrow> \<I> \<Rightarrow> nat \<Rightarrow>
    (nat \<Rightarrow> nat option) \<Rightarrow> bool" where
  "fsk \<pi> I i T \<longleftrightarrow> dmono (Suc (ftop \<pi> i)) T \<and>
     (\<forall>j\<ge>i. fwin (skel (Suc (ftop \<pi> i)) T :: (Formula.name \<times> event_data list) rtrace) I i j =
       fwin \<pi> I i j)"

definition fwit :: "(Formula.name \<times> event_data list) rtrace \<Rightarrow> \<I> \<Rightarrow> nat \<Rightarrow>
    (nat \<Rightarrow> nat option) \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> nat) \<Rightarrow> bool" where
  "fwit \<pi> I i T FC FR \<longleftrightarrow> fsk \<pi> I i T \<and>
     (\<forall>n. dmono n (\<lambda>k. Some (FC k))) \<and>
     (\<forall>k t. k < Suc (ftop \<pi> i) \<longrightarrow> T k = Some t \<longrightarrow> FC k = t) \<and>
     (\<forall>j. i \<le> j \<longrightarrow> j \<le> ftop \<pi> i \<longrightarrow> (mem (FC j - FC i) I \<longleftrightarrow> fwin \<pi> I i j = Confirmed)) \<and>
     (\<forall>j0\<ge>i. fwin \<pi> I i j0 \<noteq> Refuted \<longrightarrow>
        (\<forall>n. dmono n (\<lambda>k. Some (FR j0 k))) \<and>
        (\<forall>k t. k < Suc (ftop \<pi> i) \<longrightarrow> T k = Some t \<longrightarrow> FR j0 k = t) \<and>
        mem (FR j0 j0 - FR j0 i) I)"

lemma fwit_fin:
  assumes r: "right I \<noteq> \<infinity>"
  shows "fwit \<pi> I i (fstamp \<pi> I i) (fCf \<pi> I i) (fRf \<pi> I i)"
proof -
  have sk: "fsk \<pi> I i (fstamp \<pi> I i)"
    unfolding fsk_def using dmono_fstamp[OF r] fwin_fstamp[OF r] by blast
  have c: "\<forall>j. i \<le> j \<longrightarrow> j \<le> ftop \<pi> i \<longrightarrow>
      (mem (fCf \<pi> I i j - fCf \<pi> I i i) I \<longleftrightarrow> fwin \<pi> I i j = Confirmed)"
  proof (intro allI impI)
    fix j assume "i \<le> j" and "j \<le> ftop \<pi> i"
    thus "mem (fCf \<pi> I i j - fCf \<pi> I i i) I \<longleftrightarrow> fwin \<pi> I i j = Confirmed" by (rule fCf_window[OF r])
  qed
  have rr: "\<forall>j0\<ge>i. fwin \<pi> I i j0 \<noteq> Refuted \<longrightarrow>
      (\<forall>n. dmono n (\<lambda>k. Some (fRf \<pi> I i j0 k))) \<and>
      (\<forall>k t. k < Suc (ftop \<pi> i) \<longrightarrow> fstamp \<pi> I i k = Some t \<longrightarrow> fRf \<pi> I i j0 k = t) \<and>
      mem (fRf \<pi> I i j0 j0 - fRf \<pi> I i j0 i) I"
  proof (intro allI impI)
    fix j0 assume ij0: "i \<le> j0" and w: "fwin \<pi> I i j0 \<noteq> Refuted"
    have m: "mem (fRf \<pi> I i j0 j0 - fRf \<pi> I i j0 i) I" by (rule fRf_window[OF r ij0 w])
    show "(\<forall>n. dmono n (\<lambda>k. Some (fRf \<pi> I i j0 k))) \<and>
      (\<forall>k t. k < Suc (ftop \<pi> i) \<longrightarrow> fstamp \<pi> I i k = Some t \<longrightarrow> fRf \<pi> I i j0 k = t) \<and>
      mem (fRf \<pi> I i j0 j0 - fRf \<pi> I i j0 i) I"
      using dmono_fRf[OF r ij0 w] ext_fRf[OF r ij0 w] m by blast
  qed
  show ?thesis unfolding fwit_def using sk dmono_fCf ext_fCf[OF r] c rr by blast
qed

lemma fwit_inf:
  assumes r: "right I = \<infinity>"
  shows "fwit \<pi> I i (istamp \<pi> I i) (iCf \<pi> I i) (iRf \<pi> I i)"
proof -
  have sk: "fsk \<pi> I i (istamp \<pi> I i)"
    unfolding fsk_def using dmono_istamp[OF r] fwin_istamp[OF r] by blast
  have c: "\<forall>j. i \<le> j \<longrightarrow> j \<le> ftop \<pi> i \<longrightarrow>
      (mem (iCf \<pi> I i j - iCf \<pi> I i i) I \<longleftrightarrow> fwin \<pi> I i j = Confirmed)"
  proof (intro allI impI)
    fix j assume "i \<le> j"
    thus "mem (iCf \<pi> I i j - iCf \<pi> I i i) I \<longleftrightarrow> fwin \<pi> I i j = Confirmed" by (rule iCf_window[OF r])
  qed
  have rr: "\<forall>j0\<ge>i. fwin \<pi> I i j0 \<noteq> Refuted \<longrightarrow>
      (\<forall>n. dmono n (\<lambda>k. Some (iRf \<pi> I i j0 k))) \<and>
      (\<forall>k t. k < Suc (ftop \<pi> i) \<longrightarrow> istamp \<pi> I i k = Some t \<longrightarrow> iRf \<pi> I i j0 k = t) \<and>
      mem (iRf \<pi> I i j0 j0 - iRf \<pi> I i j0 i) I"
  proof (intro allI impI)
    fix j0 assume ij0: "i \<le> j0" and w: "fwin \<pi> I i j0 \<noteq> Refuted"
    have m: "mem (iRf \<pi> I i j0 j0 - iRf \<pi> I i j0 i) I" by (rule iRf_window[OF r ij0 w])
    show "(\<forall>n. dmono n (\<lambda>k. Some (iRf \<pi> I i j0 k))) \<and>
      (\<forall>k t. k < Suc (ftop \<pi> i) \<longrightarrow> istamp \<pi> I i k = Some t \<longrightarrow> iRf \<pi> I i j0 k = t) \<and>
      mem (iRf \<pi> I i j0 j0 - iRf \<pi> I i j0 i) I"
      using dmono_iRf[OF r] ext_iRf[OF r ij0 w] m by blast
  qed
  show ?thesis unfolding fwit_def using sk dmono_iCf ext_iCf[OF r] c rr by blast
qed

lemma fwit_exists: "\<exists>T FC FR. fwit \<pi> I i T FC FR"
proof (cases "right I = \<infinity>")
  case True thus ?thesis using fwit_inf[OF True] by blast
next
  case False thus ?thesis using fwit_fin[OF False] by blast
qed

lemma fut_realise:
  fixes \<pi> :: "(Formula.name \<times> event_data list) rtrace"
  assumes g: "sound_win opr fut_app g" and sk: "fsk \<pi> I i T"
      and dW: "W = msk (\<lambda>j. i \<le> j) (fwin \<pi> I i)"
      and dA: "A = msk (\<lambda>k. i \<le> k \<and> (k = i \<or> k < rlength \<pi>)) (\<lambda>k. eval_rt \<pi> v k \<alpha>)"
      and dB: "B = msk (\<lambda>k. i \<le> k \<and> (k = i \<or> k < rlength \<pi>)) (\<lambda>k. eval_rt \<pi> v k \<beta>)"
      and nn: "Suc (ftop \<pi> i) \<le> n2" and dF: "dmono n2 (\<lambda>k. Some (F k))"
      and ext: "\<forall>k t. k < Suc (ftop \<pi> i) \<longrightarrow> T k = Some t \<longrightarrow> F k = t"
      and ca: "\<And>k. cons3 (A k) (a k)" and cb: "\<And>k. cons3 (B k) (b k)"
  shows "\<exists>\<sigma>. (g i W A B = Confirmed \<longrightarrow> ooosat \<sigma> [] i (opr Pp I Pq)) \<and>
             (g i W A B = Refuted \<longrightarrow> \<not> ooosat \<sigma> [] i (opr Pp I Pq)) \<and>
             (\<forall>k<n2. \<tau> \<sigma> k = F k) \<and>
             (\<forall>k. ooosat \<sigma> [] k Pp \<longleftrightarrow> a k) \<and> (\<forall>k. ooosat \<sigma> [] k Pq \<longleftrightarrow> b k)"
proof -
  have dT: "dmono (Suc (ftop \<pi> i)) T" using sk by (simp add: fsk_def)
  have wT: "\<forall>j\<ge>i. fwin (skel (Suc (ftop \<pi> i)) T :: (Formula.name \<times> event_data list) rtrace) I i j =
       fwin \<pi> I i j" using sk by (simp add: fsk_def)
  have out: "\<not> (i \<le> k \<and> (k = i \<or> k < rlength \<pi>))" if "Suc (ftop \<pi> i) \<le> k" for k
    using that ftop_gt[of i \<pi>] ftop_len[of \<pi> i] by auto
  have Ao: "\<forall>k\<ge>Suc (ftop \<pi> i). A k = Open"
  proof (intro allI impI)
    fix k assume "Suc (ftop \<pi> i) \<le> k"
    hence "\<not> (i \<le> k \<and> (k = i \<or> k < rlength \<pi>))" by (rule out)
    thus "A k = Open" unfolding dA msk_def by (rule if_not_P)
  qed
  have Bo: "\<forall>k\<ge>Suc (ftop \<pi> i). B k = Open"
  proof (intro allI impI)
    fix k assume "Suc (ftop \<pi> i) \<le> k"
    hence "\<not> (i \<le> k \<and> (k = i \<or> k < rlength \<pi>))" by (rule out)
    thus "B k = Open" unfolding dB msk_def by (rule if_not_P)
  qed
  let ?\<pi> = "wpi (skel (Suc (ftop \<pi> i)) T :: (Formula.name \<times> event_data list) rtrace)
    (Suc (ftop \<pi> i)) A B"
  let ?\<sigma> = "wsig (skel n2 (\<lambda>k. Some (F k))) n2 A B a b"
  have e: "rembed ?\<pi> ?\<sigma>" by (rule restamp2(1)[OF dT dF nn ext ca cb])
  have tau: "\<forall>k<n2. \<tau> ?\<sigma> k = F k" by (rule restamp2(2)[OF dT dF nn ext ca cb])
  have len: "rlength ?\<pi> = Suc (ftop \<pi> i)" by (simp add: rlength_skel[OF dT])
  have eW: "msk (\<lambda>j. i \<le> j) (fwin ?\<pi> I i) = W"
    using wT by (simp add: dW msk_def fun_eq_iff)
  have lenpi: "rlength \<pi> \<le> rlength ?\<pi>" unfolding len using ftop_len[of \<pi> i] by simp
  have shr: "\<not> (i \<le> k \<and> (k = i \<or> k < rlength \<pi>))"
    if "\<not> (i \<le> k \<and> (k = i \<or> k < rlength ?\<pi>))" for k
    using that lenpi by auto
  have eA: "msk (\<lambda>k. i \<le> k \<and> (k = i \<or> k < rlength ?\<pi>)) (\<lambda>k. eval_rt ?\<pi> [] k Pp) = A"
  proof (rule msk_eq)
    fix k show "eval_rt ?\<pi> [] k Pp = A k" by (rule eval_wpi_p[OF Ao])
  next
    fix k assume "\<not> (i \<le> k \<and> (k = i \<or> k < rlength ?\<pi>))"
    hence "\<not> (i \<le> k \<and> (k = i \<or> k < rlength \<pi>))" by (rule shr)
    thus "A k = Open" unfolding dA msk_def by (rule if_not_P)
  qed
  have eB: "msk (\<lambda>k. i \<le> k \<and> (k = i \<or> k < rlength ?\<pi>)) (\<lambda>k. eval_rt ?\<pi> [] k Pq) = B"
  proof (rule msk_eq)
    fix k show "eval_rt ?\<pi> [] k Pq = B k" by (rule eval_wpi_q[OF Bo])
  next
    fix k assume "\<not> (i \<le> k \<and> (k = i \<or> k < rlength ?\<pi>))"
    hence "\<not> (i \<le> k \<and> (k = i \<or> k < rlength \<pi>))" by (rule shr)
    thus "B k = Open" unfolding dB msk_def by (rule if_not_P)
  qed
  have "sound_val ?\<pi> [] i (opr Pp I Pq) (fut_app g ?\<pi> [] i I Pp Pq)"
    using g unfolding sound_win_def by blast
  hence s: "sound_val ?\<pi> [] i (opr Pp I Pq) (g i W A B)" unfolding fut_app_def eW eA eB .
  have p: "\<forall>k. ooosat ?\<sigma> [] k Pp \<longleftrightarrow> a k"
  proof
    fix k
    have "cons3 (A k) (a k)" by (rule ca)
    thus "ooosat ?\<sigma> [] k Pp \<longleftrightarrow> a k" unfolding ooosat_Pp by (rule wp_wsig)
  qed
  have q: "\<forall>k. ooosat ?\<sigma> [] k Pq \<longleftrightarrow> b k"
  proof
    fix k
    have "cons3 (B k) (b k)" by (rule cb)
    thus "ooosat ?\<sigma> [] k Pq \<longleftrightarrow> b k" unfolding ooosat_Pq by (rule wq_wsig)
  qed
  show ?thesis using s e tau p q unfolding sound_val_def by blast
qed

lemma open_or_trans:
  fixes x y z :: value3
  shows "x = Open \<or> x = y \<Longrightarrow> y = Open \<or> y = z \<Longrightarrow> x = Open \<or> x = z"
  by auto

lemma fut_listed:
  assumes "msk (\<lambda>k. i \<le> k \<and> (k = i \<or> k < rlength \<pi>)) f j \<noteq> Open"
  shows "j \<le> ftop \<pi> i"
proof -
  have "i \<le> j \<and> (j = i \<or> j < rlength \<pi>)" using assms by (auto simp: msk_def split: if_splits)
  thus ?thesis using ftop_gt[of i \<pi>] ftop_len[of \<pi> i] by auto
qed

lemma until_rule_le_tab_wit:
  assumes g: "sound_win Until fut_app g" and fw: "fwit \<pi> I i T FC FR"
  shows "fut_app g \<pi> v i I \<alpha> \<beta> = Open \<or>
         fut_app g \<pi> v i I \<alpha> \<beta> = fut_app until_tab \<pi> v i I \<alpha> \<beta>"
proof -
  have sk: "fsk \<pi> I i T" and dC: "\<And>n. dmono n (\<lambda>k. Some (FC k))"
    and eC: "\<forall>k t. k < Suc (ftop \<pi> i) \<longrightarrow> T k = Some t \<longrightarrow> FC k = t"
    and mC: "\<And>j. i \<le> j \<Longrightarrow> j \<le> ftop \<pi> i \<Longrightarrow> mem (FC j - FC i) I \<longleftrightarrow> fwin \<pi> I i j = Confirmed"
    and RR: "\<And>j0. i \<le> j0 \<Longrightarrow> fwin \<pi> I i j0 \<noteq> Refuted \<Longrightarrow>
       (\<forall>n. dmono n (\<lambda>k. Some (FR j0 k))) \<and>
       (\<forall>k t. k < Suc (ftop \<pi> i) \<longrightarrow> T k = Some t \<longrightarrow> FR j0 k = t) \<and>
       mem (FR j0 j0 - FR j0 i) I"
    using fw unfolding fwit_def by blast+
  define W where "W = msk (\<lambda>j. i \<le> j) (fwin \<pi> I i)"
  define A where "A = msk (\<lambda>k. i \<le> k \<and> (k = i \<or> k < rlength \<pi>)) (\<lambda>k. eval_rt \<pi> v k \<alpha>)"
  define B where "B = msk (\<lambda>k. i \<le> k \<and> (k = i \<or> k < rlength \<pi>)) (\<lambda>k. eval_rt \<pi> v k \<beta>)"
  have app: "fut_app g \<pi> v i I \<alpha> \<beta> = g i W A B" unfolding fut_app_def W_def A_def B_def ..
  have tab: "fut_app until_tab \<pi> v i I \<alpha> \<beta> = until_tab i W A B"
    unfolding fut_app_def W_def A_def B_def ..
  show ?thesis
  proof (cases "g i W A B")
    case Open thus ?thesis unfolding app by simp
  next
    case Confirmed
    obtain \<sigma> where s: "g i W A B = Confirmed \<longrightarrow> ooosat \<sigma> [] i (Until Pp I Pq)"
      and tau: "\<forall>k<Suc (ftop \<pi> i). \<tau> \<sigma> k = FC k"
      and p: "\<forall>k. ooosat \<sigma> [] k Pp \<longleftrightarrow> A k = Confirmed"
      and q: "\<forall>k. ooosat \<sigma> [] k Pq \<longleftrightarrow> B k = Confirmed"
      using fut_realise[OF g sk W_def A_def B_def le_refl dC eC cons3_self cons3_self] by blast
    have "ooosat \<sigma> [] i (Until Pp I Pq)" using s Confirmed by blast
    then obtain j where ij: "i \<le> j" and m: "mem (\<tau> \<sigma> j - \<tau> \<sigma> i) I"
      and bj: "B j = Confirmed" and ak: "\<forall>k \<in> {i..<j}. A k = Confirmed"
      using p q by (auto simp: ooosat_Until)
    have "B j \<noteq> Open" using bj by simp
    hence jt: "j \<le> ftop \<pi> i" unfolding B_def by (rule fut_listed)
    have iS: "i < Suc (ftop \<pi> i)" using ftop_gt[of i \<pi>] by linarith
    have jS: "j < Suc (ftop \<pi> i)" using jt by simp
    have ti: "\<tau> \<sigma> i = FC i" using tau iS by blast
    have tj: "\<tau> \<sigma> j = FC j" using tau jS by blast
    have "mem (FC j - FC i) I" using m ti tj by simp
    hence "fwin \<pi> I i j = Confirmed" using mC[OF ij jt] by blast
    hence c: "\<exists>j\<ge>i. W j = Confirmed \<and> B j = Confirmed \<and> (\<forall>k \<in> {i..<j}. A k = Confirmed)"
      using ij bj ak by (auto simp: W_def)
    show ?thesis unfolding app tab ftab_def if_P[OF c] using Confirmed by simp
  next
    case Refuted
    have none: "\<not> (\<exists>j\<ge>i. W j \<noteq> Refuted \<and> B j \<noteq> Refuted \<and> (\<forall>k \<in> {i..<j}. A k \<noteq> Refuted))"
    proof
      assume "\<exists>j\<ge>i. W j \<noteq> Refuted \<and> B j \<noteq> Refuted \<and> (\<forall>k \<in> {i..<j}. A k \<noteq> Refuted)"
      then obtain j0 where ij0: "i \<le> j0" and w0: "W j0 \<noteq> Refuted" and b0: "B j0 \<noteq> Refuted"
        and a0: "\<forall>k \<in> {i..<j0}. A k \<noteq> Refuted" by blast
      have r0: "fwin \<pi> I i j0 \<noteq> Refuted" using w0 ij0 by (simp add: W_def)
      have dR: "\<And>n. dmono n (\<lambda>k. Some (FR j0 k))"
        and eR: "\<forall>k t. k < Suc (ftop \<pi> i) \<longrightarrow> T k = Some t \<longrightarrow> FR j0 k = t"
        and mR: "mem (FR j0 j0 - FR j0 i) I"
        using RR[OF ij0 r0] by blast+
      have nn: "Suc (ftop \<pi> i) \<le> Suc (max (ftop \<pi> i) j0)" by simp
      obtain \<sigma> where s: "g i W A B = Refuted \<longrightarrow> \<not> ooosat \<sigma> [] i (Until Pp I Pq)"
        and tau: "\<forall>k<Suc (max (ftop \<pi> i) j0). \<tau> \<sigma> k = FR j0 k"
        and p: "\<forall>k. ooosat \<sigma> [] k Pp \<longleftrightarrow> A k \<noteq> Refuted"
        and q: "\<forall>k. ooosat \<sigma> [] k Pq \<longleftrightarrow> B k \<noteq> Refuted"
        using fut_realise[OF g sk W_def A_def B_def nn dR eR cons3_notR cons3_notR] by blast
      have iS: "i < Suc (max (ftop \<pi> i) j0)" and jS: "j0 < Suc (max (ftop \<pi> i) j0)"
        using ij0 by simp_all
      have ti: "\<tau> \<sigma> i = FR j0 i" using tau iS by blast
      have tj: "\<tau> \<sigma> j0 = FR j0 j0" using tau jS by blast
      have "mem (\<tau> \<sigma> j0 - \<tau> \<sigma> i) I" using mR ti tj by simp
      hence "ooosat \<sigma> [] i (Until Pp I Pq)" using ij0 b0 a0 p q by (auto simp: ooosat_Until)
      thus False using s Refuted by blast
    qed
    have nc: "\<not> (\<exists>j\<ge>i. W j = Confirmed \<and> B j = Confirmed \<and> (\<forall>k \<in> {i..<j}. A k = Confirmed))"
      using none by fastforce
    have rr: "\<forall>j\<ge>i. W j = Refuted \<or> B j = Refuted \<or> (\<exists>k \<in> {i..<j}. A k = Refuted)"
      using none by blast
    show ?thesis unfolding app tab ftab_def if_not_P[OF nc] if_P[OF rr] using Refuted by simp
  qed
qed

lemma until_rule_le_tab:
  assumes g: "sound_win Until fut_app g"
  shows "fut_app g \<pi> v i I \<alpha> \<beta> = Open \<or>
         fut_app g \<pi> v i I \<alpha> \<beta> = fut_app until_tab \<pi> v i I \<alpha> \<beta>"
proof -
  obtain T FC FR where fw: "fwit \<pi> I i T FC FR" using fwit_exists by blast
  show ?thesis by (rule until_rule_le_tab_wit[OF g fw])
qed

theorem until_rule_le:
  assumes g: "sound_win Until fut_app g"
  shows "fut_app g \<pi> v i I \<alpha> \<beta> = Open \<or>
         fut_app g \<pi> v i I \<alpha> \<beta> = eval_rt \<pi> v i (Until \<alpha> I \<beta>)"
  by (rule open_or_trans[OF until_rule_le_tab[OF g] fut_app_until])

lemma neguntil_rule_le_tab_wit:
  assumes g: "sound_win NegUntil fut_app g" and fw: "fwit \<pi> I i T FC FR"
  shows "fut_app g \<pi> v i I \<alpha> \<beta> = Open \<or>
         fut_app g \<pi> v i I \<alpha> \<beta> = fut_app neguntil_tab \<pi> v i I \<alpha> \<beta>"
proof -
  have sk: "fsk \<pi> I i T" and dC: "\<And>n. dmono n (\<lambda>k. Some (FC k))"
    and eC: "\<forall>k t. k < Suc (ftop \<pi> i) \<longrightarrow> T k = Some t \<longrightarrow> FC k = t"
    and mC: "\<And>j. i \<le> j \<Longrightarrow> j \<le> ftop \<pi> i \<Longrightarrow> mem (FC j - FC i) I \<longleftrightarrow> fwin \<pi> I i j = Confirmed"
    and RR: "\<And>j0. i \<le> j0 \<Longrightarrow> fwin \<pi> I i j0 \<noteq> Refuted \<Longrightarrow>
       (\<forall>n. dmono n (\<lambda>k. Some (FR j0 k))) \<and>
       (\<forall>k t. k < Suc (ftop \<pi> i) \<longrightarrow> T k = Some t \<longrightarrow> FR j0 k = t) \<and>
       mem (FR j0 j0 - FR j0 i) I"
    using fw unfolding fwit_def by blast+
  define W where "W = msk (\<lambda>j. i \<le> j) (fwin \<pi> I i)"
  define A where "A = msk (\<lambda>k. i \<le> k \<and> (k = i \<or> k < rlength \<pi>)) (\<lambda>k. eval_rt \<pi> v k \<alpha>)"
  define B where "B = msk (\<lambda>k. i \<le> k \<and> (k = i \<or> k < rlength \<pi>)) (\<lambda>k. eval_rt \<pi> v k \<beta>)"
  have app: "fut_app g \<pi> v i I \<alpha> \<beta> = g i W A B" unfolding fut_app_def W_def A_def B_def ..
  have tab: "fut_app neguntil_tab \<pi> v i I \<alpha> \<beta> = neguntil_tab i W A B"
    unfolding fut_app_def W_def A_def B_def ..
  show ?thesis
  proof (cases "g i W A B")
    case Open thus ?thesis unfolding app by simp
  next
    case Confirmed
    obtain \<sigma> where s: "g i W A B = Confirmed \<longrightarrow> ooosat \<sigma> [] i (NegUntil Pp I Pq)"
      and tau: "\<forall>k<Suc (ftop \<pi> i). \<tau> \<sigma> k = FC k"
      and p: "\<forall>k. ooosat \<sigma> [] k Pp \<longleftrightarrow> A k \<noteq> Refuted"
      and q: "\<forall>k. ooosat \<sigma> [] k Pq \<longleftrightarrow> B k = Confirmed"
      using fut_realise[OF g sk W_def A_def B_def le_refl dC eC cons3_notR cons3_self] by blast
    have "ooosat \<sigma> [] i (NegUntil Pp I Pq)" using s Confirmed by blast
    then obtain j where ij: "i \<le> j" and m: "mem (\<tau> \<sigma> j - \<tau> \<sigma> i) I"
      and bj: "B j = Confirmed" and ak: "\<forall>k \<in> {i..<j}. A k = Refuted"
      using p q by (auto simp: ooosat_NegUntil)
    have "B j \<noteq> Open" using bj by simp
    hence jt: "j \<le> ftop \<pi> i" unfolding B_def by (rule fut_listed)
    have iS: "i < Suc (ftop \<pi> i)" using ftop_gt[of i \<pi>] by linarith
    have jS: "j < Suc (ftop \<pi> i)" using jt by simp
    have ti: "\<tau> \<sigma> i = FC i" using tau iS by blast
    have tj: "\<tau> \<sigma> j = FC j" using tau jS by blast
    have "mem (FC j - FC i) I" using m ti tj by simp
    hence "fwin \<pi> I i j = Confirmed" using mC[OF ij jt] by blast
    hence c: "\<exists>j\<ge>i. W j = Confirmed \<and> B j = Confirmed \<and> (\<forall>k \<in> {i..<j}. A k = Refuted)"
      using ij bj ak by (auto simp: W_def)
    show ?thesis unfolding app tab ftab_def if_P[OF c] using Confirmed by simp
  next
    case Refuted
    have none: "\<not> (\<exists>j\<ge>i. W j \<noteq> Refuted \<and> B j \<noteq> Refuted \<and> (\<forall>k \<in> {i..<j}. A k \<noteq> Confirmed))"
    proof
      assume "\<exists>j\<ge>i. W j \<noteq> Refuted \<and> B j \<noteq> Refuted \<and> (\<forall>k \<in> {i..<j}. A k \<noteq> Confirmed)"
      then obtain j0 where ij0: "i \<le> j0" and w0: "W j0 \<noteq> Refuted" and b0: "B j0 \<noteq> Refuted"
        and a0: "\<forall>k \<in> {i..<j0}. A k \<noteq> Confirmed" by blast
      have r0: "fwin \<pi> I i j0 \<noteq> Refuted" using w0 ij0 by (simp add: W_def)
      have dR: "\<And>n. dmono n (\<lambda>k. Some (FR j0 k))"
        and eR: "\<forall>k t. k < Suc (ftop \<pi> i) \<longrightarrow> T k = Some t \<longrightarrow> FR j0 k = t"
        and mR: "mem (FR j0 j0 - FR j0 i) I"
        using RR[OF ij0 r0] by blast+
      have nn: "Suc (ftop \<pi> i) \<le> Suc (max (ftop \<pi> i) j0)" by simp
      obtain \<sigma> where s: "g i W A B = Refuted \<longrightarrow> \<not> ooosat \<sigma> [] i (NegUntil Pp I Pq)"
        and tau: "\<forall>k<Suc (max (ftop \<pi> i) j0). \<tau> \<sigma> k = FR j0 k"
        and p: "\<forall>k. ooosat \<sigma> [] k Pp \<longleftrightarrow> A k = Confirmed"
        and q: "\<forall>k. ooosat \<sigma> [] k Pq \<longleftrightarrow> B k \<noteq> Refuted"
        using fut_realise[OF g sk W_def A_def B_def nn dR eR cons3_self cons3_notR] by blast
      have iS: "i < Suc (max (ftop \<pi> i) j0)" and jS: "j0 < Suc (max (ftop \<pi> i) j0)"
        using ij0 by simp_all
      have ti: "\<tau> \<sigma> i = FR j0 i" using tau iS by blast
      have tj: "\<tau> \<sigma> j0 = FR j0 j0" using tau jS by blast
      have "mem (\<tau> \<sigma> j0 - \<tau> \<sigma> i) I" using mR ti tj by simp
      hence "ooosat \<sigma> [] i (NegUntil Pp I Pq)" using ij0 b0 a0 p q by (auto simp: ooosat_NegUntil)
      thus False using s Refuted by blast
    qed
    have nc: "\<not> (\<exists>j\<ge>i. W j = Confirmed \<and> B j = Confirmed \<and> (\<forall>k \<in> {i..<j}. A k = Refuted))"
      using none by fastforce
    have rr: "\<forall>j\<ge>i. W j = Refuted \<or> B j = Refuted \<or> (\<exists>k \<in> {i..<j}. A k = Confirmed)"
      using none by blast
    show ?thesis unfolding app tab ftab_def if_not_P[OF nc] if_P[OF rr] using Refuted by simp
  qed
qed

lemma neguntil_rule_le_tab:
  assumes g: "sound_win NegUntil fut_app g"
  shows "fut_app g \<pi> v i I \<alpha> \<beta> = Open \<or>
         fut_app g \<pi> v i I \<alpha> \<beta> = fut_app neguntil_tab \<pi> v i I \<alpha> \<beta>"
proof -
  obtain T FC FR where fw: "fwit \<pi> I i T FC FR" using fwit_exists by blast
  show ?thesis by (rule neguntil_rule_le_tab_wit[OF g fw])
qed

theorem neguntil_rule_le:
  assumes g: "sound_win NegUntil fut_app g"
  shows "fut_app g \<pi> v i I \<alpha> \<beta> = Open \<or>
         fut_app g \<pi> v i I \<alpha> \<beta> = eval_rt \<pi> v i (NegUntil \<alpha> I \<beta>)"
  by (rule open_or_trans[OF neguntil_rule_le_tab[OF g] fut_app_neguntil])

section \<open>The rules of the evaluator are the greatest sound rules\<close>

text \<open>For each of the four windows the rule of the evaluator is sound, and every sound rule is
  Open or agrees with it.  For the past windows the rule of the evaluator agrees with the
  evaluator.  For the future windows it reads no argument beyond the listed time-points, and the
  evaluator agrees with it wherever it is not Open.\<close>

theorem Since_rule_greatest:
  "sound_win Since past_app since_tab \<and>
   (\<forall>g. sound_win Since past_app g \<longrightarrow> (\<forall>\<pi> v i I \<alpha> \<beta>.
      past_app g \<pi> v i I \<alpha> \<beta> = Open \<or> past_app g \<pi> v i I \<alpha> \<beta> = past_app since_tab \<pi> v i I \<alpha> \<beta>))"
  unfolding past_app_since using sound_since_tab since_rule_le by blast

theorem NegSince_rule_greatest:
  "sound_win NegSince past_app negsince_tab \<and>
   (\<forall>g. sound_win NegSince past_app g \<longrightarrow> (\<forall>\<pi> v i I \<alpha> \<beta>.
      past_app g \<pi> v i I \<alpha> \<beta> = Open \<or>
      past_app g \<pi> v i I \<alpha> \<beta> = past_app negsince_tab \<pi> v i I \<alpha> \<beta>))"
  unfolding past_app_negsince using sound_negsince_tab negsince_rule_le by blast

theorem Until_rule_greatest:
  "sound_win Until fut_app until_tab \<and>
   (\<forall>g. sound_win Until fut_app g \<longrightarrow> (\<forall>\<pi> v i I \<alpha> \<beta>.
      fut_app g \<pi> v i I \<alpha> \<beta> = Open \<or> fut_app g \<pi> v i I \<alpha> \<beta> = fut_app until_tab \<pi> v i I \<alpha> \<beta>))"
  using sound_until_tab until_rule_le_tab by blast

theorem NegUntil_rule_greatest:
  "sound_win NegUntil fut_app neguntil_tab \<and>
   (\<forall>g. sound_win NegUntil fut_app g \<longrightarrow> (\<forall>\<pi> v i I \<alpha> \<beta>.
      fut_app g \<pi> v i I \<alpha> \<beta> = Open \<or>
      fut_app g \<pi> v i I \<alpha> \<beta> = fut_app neguntil_tab \<pi> v i I \<alpha> \<beta>))"
  using sound_neguntil_tab neguntil_rule_le_tab by blast

end
