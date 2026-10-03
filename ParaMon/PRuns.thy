theory PRuns
  imports Main
begin

section \<open>Canonical runs of time-points (F0 item 7)\<close>

text \<open>A finite set of time-points carried as its MAXIMAL half-open runs, sorted and strictly
  separated: consecutive runs @{term "(l1, h1)"} and @{term "(l2, h2)"} satisfy
  @{term "h1 < l2"}, so they neither overlap nor touch.  The representation of a set is then
  unique, and insertion must absorb EVERY run the new interval touches; absorbing only the
  immediate neighbour is the defect TimelyMon's @{text merge_left} had.\<close>

fun canon :: "(nat \<times> nat) list \<Rightarrow> bool" where
  "canon [] = True"
| "canon [(l, h)] = (l < h)"
| "canon ((l1, h1) # (l2, h2) # rs) = (l1 < h1 \<and> h1 < l2 \<and> canon ((l2, h2) # rs))"

definition rset :: "(nat \<times> nat) list \<Rightarrow> nat set" where
  "rset rs = (\<Union>(l, h) \<in> set rs. {l ..< h})"

lemma rset_Nil [simp]: "rset [] = {}"
  by (simp add: rset_def)

lemma rset_Cons [simp]: "rset ((l, h) # rs) = {l ..< h} \<union> rset rs"
  by (simp add: rset_def)

lemma canon_tl: "canon (r # rs) \<Longrightarrow> canon rs"
  by (cases r; cases rs) auto

lemma canon_head: "canon ((l, h) # rs) \<Longrightarrow> l < h"
  by (cases rs) auto

text \<open>Everything in the tail lies strictly above the head run's end.\<close>

lemma canon_rset_gt:
  "canon ((l, h) # rs) \<Longrightarrow> x \<in> rset rs \<Longrightarrow> h < x"
proof (induct rs arbitrary: l h)
  case Nil thus ?case by simp
next
  case (Cons r rs)
  obtain l2 h2 where r: "r = (l2, h2)" by (cases r)
  from Cons.prems(1) r have hl: "h < l2" and c: "canon ((l2, h2) # rs)" by auto
  from Cons.prems(2) r consider "x \<in> {l2 ..< h2}" | "x \<in> rset rs" by auto
  thus ?case
  proof cases
    case 1 thus ?thesis using hl by auto
  next
    case 2 thus ?thesis using Cons.hyps[OF c] canon_head[OF c] hl by fastforce
  qed
qed

section \<open>Insertion\<close>

fun rins :: "nat \<Rightarrow> nat \<Rightarrow> (nat \<times> nat) list \<Rightarrow> (nat \<times> nat) list" where
  "rins lo hi [] = (if lo < hi then [(lo, hi)] else [])"
| "rins lo hi ((l, h) # rs) =
     (if hi \<le> lo then (l, h) # rs
      else if hi < l then (lo, hi) # (l, h) # rs
      else if h < lo then (l, h) # rins lo hi rs
      else rins (min lo l) (max hi h) rs)"

lemma rset_rins: "rset (rins lo hi rs) = rset rs \<union> {lo ..< hi}"
  by (induct lo hi rs rule: rins.induct) (auto simp: min_def max_def)

text \<open>Every run of the result starts at or above @{term "min lo b"} when the input's runs all
  start at or above @{term b}; this is what keeps the head-insertion case canonical.\<close>

lemma rins_lower:
  assumes "\<forall>(l, h) \<in> set rs. b \<le> l"
  shows "\<forall>(l', h') \<in> set (rins lo hi rs). min lo b \<le> l'"
  using assms
proof (induct lo hi rs arbitrary: b rule: rins.induct)
  case (1 lo hi) thus ?case by auto
next
  case (2 lo hi l h rs)
  have bl: "b \<le> l" and brs: "\<forall>(l2, h2) \<in> set rs. b \<le> l2" using 2(3) by auto
  show ?case
  proof (cases "hi \<le> lo")
    case True thus ?thesis using 2(3) by auto
  next
    case nlo: False
    show ?thesis
    proof (cases "hi < l")
      case True thus ?thesis using 2(3) nlo by auto
    next
      case nl: False
      show ?thesis
      proof (cases "h < lo")
        case True
        have ih: "\<forall>(l', h') \<in> set (rins lo hi rs). min lo b \<le> l'" using 2(1)[OF nlo nl True brs] .
        thus ?thesis using nlo nl True bl by auto
      next
        case nh: False
        have ih: "\<forall>(l', h') \<in> set (rins (min lo l) (max hi h) rs). min (min lo l) b \<le> l'"
          using 2(2)[OF nlo nl nh brs] .
        have mm: "min lo b \<le> min (min lo l) b" using bl by (simp add: min_def)
        show ?thesis using ih mm nlo nl nh by fastforce
      qed
    qed
  qed
qed

lemma canon_all_ge: "canon ((l, h) # rs) \<Longrightarrow> \<forall>(l', h') \<in> set rs. h < l'"
proof (induct rs arbitrary: l h)
  case Nil thus ?case by simp
next
  case (Cons r rs)
  obtain l2 h2 where r: "r = (l2, h2)" by (cases r)
  from Cons.prems r have hl: "h < l2" and c: "canon ((l2, h2) # rs)" by auto
  have lh2: "l2 < h2" using canon_head[OF c] .
  have "\<forall>(l', h') \<in> set rs. h2 < l'" using Cons.hyps[OF c] .
  thus ?case using r hl lh2 by fastforce
qed

lemma canon_Cons_iff:
  "canon ((l, h) # rs) \<longleftrightarrow> l < h \<and> canon rs \<and> (\<forall>(l', h') \<in> set rs. h < l')"
proof
  assume c: "canon ((l, h) # rs)"
  thus "l < h \<and> canon rs \<and> (\<forall>(l', h') \<in> set rs. h < l')"
    using canon_head canon_tl canon_all_ge by blast
next
  assume a: "l < h \<and> canon rs \<and> (\<forall>(l', h') \<in> set rs. h < l')"
  thus "canon ((l, h) # rs)" by (cases rs) auto
qed

lemma canon_rins: "canon rs \<Longrightarrow> canon (rins lo hi rs)"
proof (induct lo hi rs rule: rins.induct)
  case (1 lo hi) thus ?case by simp
next
  case (2 lo hi l h rs)
  have c: "canon ((l, h) # rs)" by fact
  hence lh: "l < h" and crs: "canon rs" and ge: "\<forall>(l', h') \<in> set rs. h < l'"
    using canon_Cons_iff by blast+
  show ?case
  proof (cases "hi \<le> lo")
    case True thus ?thesis using c by simp
  next
    case nlo: False
    show ?thesis
    proof (cases "hi < l")
      case True thus ?thesis using c nlo by (simp add: canon_Cons_iff) (use ge lh in fastforce)
    next
      case nl: False
      show ?thesis
      proof (cases "h < lo")
        case True
        have ih: "canon (rins lo hi rs)" using 2(1)[OF nlo nl True crs] .
        have "\<forall>(l', h') \<in> set (rins lo hi rs). h < l'"
        proof
          fix x assume x: "x \<in> set (rins lo hi rs)"
          obtain l' h' where xp: "x = (l', h')" by (cases x)
          have b: "\<forall>(l2, h2) \<in> set rs. Suc h \<le> l2" using ge by auto
          have "min lo (Suc h) \<le> l'"
            using rins_lower[OF b, of lo hi] x xp by fastforce
          thus "case x of (l', h') \<Rightarrow> h < l'" using True xp by (simp add: min_def split: if_splits)
        qed
        thus ?thesis using nlo nl True ih lh by (simp add: canon_Cons_iff)
      next
        case nh: False
        thus ?thesis using 2(2)[OF nlo nl nh crs] nlo nl by simp
      qed
    qed
  qed
qed

section \<open>Open tails (decision D03a)\<close>

text \<open>A claim may run ahead of the data, up to "every time-point from t on".  The carrier is
  therefore finite canonical runs plus an optional open tail @{text "[t, \<infinity>)"}, with every
  finite run ending strictly below @{term t}.  @{text absorb} folds into the tail every run that
  touches it; on a canonical list the absorbed runs form a suffix.\<close>

definition ocanon :: "(nat \<times> nat) list \<Rightarrow> nat option \<Rightarrow> bool" where
  "ocanon rs t \<longleftrightarrow> canon rs \<and> (case t of None \<Rightarrow> True | Some t \<Rightarrow> (\<forall>(l, h) \<in> set rs. h < t))"

definition oset :: "(nat \<times> nat) list \<Rightarrow> nat option \<Rightarrow> nat set" where
  "oset rs t = rset rs \<union> (case t of None \<Rightarrow> {} | Some t \<Rightarrow> {t ..})"

fun absorb :: "(nat \<times> nat) list \<Rightarrow> nat \<Rightarrow> (nat \<times> nat) list \<times> nat" where
  "absorb [] t = ([], t)"
| "absorb ((l, h) # rs) t =
     (case absorb rs t of (rs', t') \<Rightarrow> if h < t' then ((l, h) # rs', t') else ([], min l t'))"

lemma absorb_kept_subset: "canon rs \<Longrightarrow> absorb rs t = (rs', t') \<Longrightarrow> set rs' \<subseteq> set rs"
proof (induct rs arbitrary: rs' t')
  case Nil thus ?case by simp
next
  case (Cons r rs)
  obtain l h where r: "r = (l, h)" by (cases r)
  obtain rs1 t1 where a: "absorb rs t = (rs1, t1)" by (cases "absorb rs t")
  have "set rs1 \<subseteq> set rs" using Cons.hyps[OF canon_tl[OF Cons.prems(1)] a] .
  thus ?case using Cons.prems(2) r a by (auto split: if_splits)
qed

lemma absorb_inv:
  assumes "canon rs" and "absorb rs t = (rs', t')"
  shows "canon rs' \<and> (\<forall>(l, h) \<in> set rs'. h < t') \<and> (rs' \<noteq> [] \<longrightarrow> hd rs' = hd rs) \<and>
         rset rs' \<union> {t' ..} = rset rs \<union> {t ..}"
  using assms
proof (induct rs arbitrary: rs' t')
  case Nil thus ?case by simp
next
  case (Cons r rs)
  obtain l h where r: "r = (l, h)" by (cases r)
  obtain rs1 t1 where a: "absorb rs t = (rs1, t1)" by (cases "absorb rs t")
  have cr: "canon ((l, h) # rs)" using Cons.prems(1) r by simp
  have crs: "canon rs" using canon_tl[OF cr] .
  have lh: "l < h" using canon_head[OF cr] .
  have ge: "\<forall>(l2, h2) \<in> set rs. h < l2" using canon_all_ge[OF cr] .
  have ih: "canon rs1 \<and> (\<forall>(l, h) \<in> set rs1. h < t1) \<and> (rs1 \<noteq> [] \<longrightarrow> hd rs1 = hd rs) \<and>
            rset rs1 \<union> {t1 ..} = rset rs \<union> {t ..}"
    using Cons.hyps[OF crs a] .
  show ?case
  proof (cases "h < t1")
    case True
    have out: "rs' = (l, h) # rs1" "t' = t1" using Cons.prems(2) r a True by simp_all
    have sub: "set rs1 \<subseteq> set rs" by (rule absorb_kept_subset[OF crs a])
    have c: "canon ((l, h) # rs1)"
      unfolding canon_Cons_iff using lh ih ge sub by blast
    have e: "rset rs1 \<union> {t1 ..} = rset rs \<union> {t ..}" using ih by blast
    have s: "rset rs' \<union> {t' ..} = rset (r # rs) \<union> {t ..}" using e by (simp add: out r Un_assoc)
    have b: "\<forall>(l', h') \<in> set rs'. h' < t'" using ih True by (auto simp: out)
    have hd: "rs' \<noteq> [] \<longrightarrow> hd rs' = hd (r # rs)" by (simp add: out r)
    show ?thesis using c s b hd by (simp add: out r)
  next
    case False
    have out: "rs' = []" "t' = min l t1" using Cons.prems(2) r a False by simp_all
    have rs1: "rs1 = []"
    proof (rule ccontr)
      assume ne: "rs1 \<noteq> []"
      then obtain l2 h2 rs2 where rs1c: "rs1 = (l2, h2) # rs2" by (cases rs1) auto
      have "(l2, h2) \<in> set rs" using absorb_kept_subset[OF crs a] rs1c by auto
      hence "h < l2" using ge by blast
      moreover have "h2 < t1" using ih rs1c by simp
      moreover have "l2 < h2" using ih rs1c canon_head by blast
      ultimately show False using False by simp
    qed
    have eq: "{t1 ..} = rset rs \<union> {t ..}" using ih rs1 by simp
    have "{min l t1 ..} = {l ..< h} \<union> {t1 ..}" using False lh by (auto simp: min_def)
    thus ?thesis using out eq r by auto
  qed
qed

lemma rins_upper:
  assumes "\<forall>(l, h) \<in> set rs. h < b" and "hi < b"
  shows "\<forall>(l', h') \<in> set (rins lo hi rs). h' < b"
  using assms
proof (induct lo hi rs rule: rins.induct)
  case (1 lo hi) thus ?case by auto
next
  case (2 lo hi l h rs)
  have hb: "h < b" and rsb: "\<forall>(l2, h2) \<in> set rs. h2 < b" using 2(3) by auto
  show ?case
  proof (cases "hi \<le> lo")
    case True thus ?thesis using 2(3) by auto
  next
    case nlo: False
    show ?thesis
    proof (cases "hi < l")
      case True thus ?thesis using 2(3) 2(4) nlo by auto
    next
      case nl: False
      show ?thesis
      proof (cases "h < lo")
        case True
        have "\<forall>(l', h') \<in> set (rins lo hi rs). h' < b" using 2(1)[OF nlo nl True rsb 2(4)] .
        thus ?thesis using nlo nl True hb by auto
      next
        case nh: False
        have "max hi h < b" using hb 2(4) by simp
        hence "\<forall>(l', h') \<in> set (rins (min lo l) (max hi h) rs). h' < b" using 2(2)[OF nlo nl nh rsb] by blast
        thus ?thesis using nlo nl nh by simp
      qed
    qed
  qed
qed

definition oins :: "nat \<Rightarrow> nat \<Rightarrow> (nat \<times> nat) list \<times> nat option \<Rightarrow> (nat \<times> nat) list \<times> nat option" where
  "oins lo hi x = (case x of (rs, None) \<Rightarrow> (rins lo hi rs, None)
     | (rs, Some t) \<Rightarrow> if hi \<le> lo \<or> hi < t then (rins lo hi rs, Some t)
                     else (case absorb rs (min lo t) of (rs', t') \<Rightarrow> (rs', Some t')))"

definition otail :: "nat \<Rightarrow> (nat \<times> nat) list \<times> nat option \<Rightarrow> (nat \<times> nat) list \<times> nat option" where
  "otail t1 x = (case x of (rs, t) \<Rightarrow>
     (case absorb rs (case t of None \<Rightarrow> t1 | Some t0 \<Rightarrow> min t0 t1) of (rs', t') \<Rightarrow> (rs', Some t')))"

lemma rins_noop: "hi \<le> lo \<Longrightarrow> rins lo hi rs = rs"
  by (cases rs) auto

lemma oins_correct:
  assumes "ocanon rs t" and "oins lo hi (rs, t) = (rs', t')"
  shows "ocanon rs' t' \<and> oset rs' t' = oset rs t \<union> {lo ..< hi}"
proof (cases t)
  case None
  thus ?thesis using assms canon_rins rset_rins
    by (auto simp: oins_def ocanon_def oset_def)
next
  case (Some t0)
  have c: "canon rs" and b: "\<forall>(l, h) \<in> set rs. h < t0" using assms(1) Some by (auto simp: ocanon_def)
  show ?thesis
  proof (cases "hi \<le> lo \<or> hi < t0")
    case True
    have out: "rs' = rins lo hi rs" "t' = Some t0" using assms(2) Some True by (auto simp: oins_def)
    show ?thesis
    proof (cases "hi \<le> lo")
      case True thus ?thesis using out assms(1) Some by (simp add: rins_noop)
    next
      case False
      hence hit: "hi < t0" using \<open>hi \<le> lo \<or> hi < t0\<close> by simp
      have "\<forall>(l', h') \<in> set (rins lo hi rs). h' < t0" by (rule rins_upper[OF b hit])
      thus ?thesis using out canon_rins[OF c] rset_rins Some by (auto simp: ocanon_def oset_def)
    qed
  next
    case False
    hence lh: "lo < hi" and ht: "t0 \<le> hi" by auto
    obtain rs1 t1 where a: "absorb rs (min lo t0) = (rs1, t1)" by (cases "absorb rs (min lo t0)")
    have out: "rs' = rs1" "t' = Some t1" using assms(2) Some False a by (auto simp: oins_def)
    have inv: "canon rs1 \<and> (\<forall>(l, h) \<in> set rs1. h < t1) \<and> (rs1 \<noteq> [] \<longrightarrow> hd rs1 = hd rs) \<and>
               rset rs1 \<union> {t1 ..} = rset rs \<union> {min lo t0 ..}" by (rule absorb_inv[OF c a])
    have m: "{min lo t0 ..} = {lo ..< hi} \<union> {t0 ..}" using lh ht by (auto simp: min_def)
    show ?thesis using inv out Some m by (auto simp: ocanon_def oset_def)
  qed
qed

lemma otail_correct:
  assumes "ocanon rs t" and "otail t1 (rs, t) = (rs', t')"
  shows "ocanon rs' t' \<and> oset rs' t' = oset rs t \<union> {t1 ..}"
proof -
  let ?m = "case t of None \<Rightarrow> t1 | Some t0 \<Rightarrow> min t0 t1"
  have c: "canon rs" using assms(1) by (simp add: ocanon_def)
  obtain rs2 t2 where a: "absorb rs ?m = (rs2, t2)" by (cases "absorb rs ?m")
  have out: "rs' = rs2" "t' = Some t2" using assms(2) a by (auto simp: otail_def)
  have inv: "canon rs2 \<and> (\<forall>(l, h) \<in> set rs2. h < t2) \<and> (rs2 \<noteq> [] \<longrightarrow> hd rs2 = hd rs) \<and>
             rset rs2 \<union> {t2 ..} = rset rs \<union> {?m ..}" by (rule absorb_inv[OF c a])
  have m: "rset rs \<union> {?m ..} = oset rs t \<union> {t1 ..}"
    by (cases t) (auto simp: oset_def min_def)
  show ?thesis using inv out m by (auto simp: ocanon_def oset_def)
qed

section \<open>Set operations, built by verified insertion\<close>

text \<open>Each operation lists intervals (possibly empty, overlapping or unsorted) and an optional
  tail with the right denotation, then canonicalises by inserting the intervals one at a time.
  Correctness holds by construction and needs no canonicity of the inputs; a linear merge is a
  separate refinement step (decision D38).\<close>

definition tset :: "nat option \<Rightarrow> nat set" where
  "tset t = (case t of None \<Rightarrow> {} | Some s \<Rightarrow> {s ..})"

lemma oset_tset: "oset rs t = rset rs \<union> tset t"
  by (simp add: oset_def tset_def)

lemma rset_append [simp]: "rset (xs @ ys) = rset xs \<union> rset ys"
  by (simp add: rset_def)

lemma rset_concat: "rset (concat xss) = (\<Union>xs \<in> set xss. rset xs)"
  by (induct xss) auto

definition obuild :: "(nat \<times> nat) list \<Rightarrow> nat option \<Rightarrow> (nat \<times> nat) list \<times> nat option" where
  "obuild xs t = fold (\<lambda>(l, h) acc. oins l h acc) xs ([], t)"

lemma ofold_correct:
  "ocanon rs t \<Longrightarrow> fold (\<lambda>(l, h) acc. oins l h acc) xs (rs, t) = (rs', t') \<Longrightarrow>
     ocanon rs' t' \<and> oset rs' t' = oset rs t \<union> rset xs"
proof (induct xs arbitrary: rs t)
  case Nil thus ?case by simp
next
  case (Cons x xs)
  obtain l h where x: "x = (l, h)" by (cases x)
  obtain rs1 t1 where o: "oins l h (rs, t) = (rs1, t1)" by (cases "oins l h (rs, t)")
  have c1: "ocanon rs1 t1 \<and> oset rs1 t1 = oset rs t \<union> {l ..< h}"
    by (rule oins_correct[OF Cons.prems(1) o])
  have f: "fold (\<lambda>(l, h) acc. oins l h acc) xs (rs1, t1) = (rs', t')"
    using Cons.prems(2) x o by simp
  show ?case using Cons.hyps[OF c1[THEN conjunct1] f] c1 x by auto
qed

lemma obuild_correct:
  "obuild xs t = (rs', t') \<Longrightarrow> ocanon rs' t' \<and> oset rs' t' = rset xs \<union> tset t"
  unfolding obuild_def using ofold_correct[of "[]" t xs rs' t']
  by (auto simp: ocanon_def oset_tset tset_def split: option.splits)

fun omin :: "nat option \<Rightarrow> nat option \<Rightarrow> nat option" where
  "omin None t = t"
| "omin t None = t"
| "omin (Some a) (Some b) = Some (min a b)"

lemma tset_omin: "tset (omin a b) = tset a \<union> tset b"
  by (cases a; cases b) (auto simp: tset_def min_def)

definition ounion :: "(nat \<times> nat) list \<times> nat option \<Rightarrow> (nat \<times> nat) list \<times> nat option \<Rightarrow>
    (nat \<times> nat) list \<times> nat option" where
  "ounion x y = (case x of (rs1, t1) \<Rightarrow> case y of (rs2, t2) \<Rightarrow> obuild (rs1 @ rs2) (omin t1 t2))"

lemma ounion_correct:
  "ounion (rs1, t1) (rs2, t2) = (rs', t') \<Longrightarrow>
     ocanon rs' t' \<and> oset rs' t' = oset rs1 t1 \<union> oset rs2 t2"
  using obuild_correct[of "rs1 @ rs2" "omin t1 t2" rs' t']
  by (auto simp: ounion_def oset_tset tset_omin)

text \<open>Removing one interval: a run keeps its parts below @{term lo} and from @{term hi} on, and
  the tail keeps @{text "[s, lo)"} as a run and moves to @{text "max s hi"}.  Both identities hold
  for every @{term lo} and @{term hi}, empty removals included.\<close>

definition rpiece :: "nat \<Rightarrow> nat \<Rightarrow> nat \<times> nat \<Rightarrow> (nat \<times> nat) list" where
  "rpiece lo hi r = (case r of (l, h) \<Rightarrow> [(l, min h lo), (max l hi, h)])"

lemma ivl_minus: "{l ..< h} - {lo ..< hi :: nat} = {l ..< min h lo} \<union> {max l hi ..< h}"
  by (rule set_eqI) (auto simp: min_def max_def)

lemma rset_rpiece: "rset (concat (map (rpiece lo hi) rs)) = rset rs - {lo ..< hi}"
proof (induct rs)
  case Nil thus ?case by simp
next
  case (Cons r rs)
  obtain l h where r: "r = (l, h)" by (cases r)
  have "rset (rpiece lo hi (l, h)) = {l ..< h} - {lo ..< hi}"
    by (simp add: rpiece_def ivl_minus)
  thus ?case using Cons.hyps r by (simp add: Un_Diff)
qed

definition odel :: "nat \<Rightarrow> nat \<Rightarrow> (nat \<times> nat) list \<times> nat option \<Rightarrow> (nat \<times> nat) list \<times> nat option" where
  "odel lo hi x = (case x of (rs, t) \<Rightarrow>
     obuild (concat (map (rpiece lo hi) rs) @ (case t of None \<Rightarrow> [] | Some s \<Rightarrow> [(s, lo)]))
            (map_option (max hi) t))"

lemma ivl_tail_minus: "{s ..< lo} \<union> {max hi s ..} = {s ..} - {lo ..< hi :: nat}"
  by (rule set_eqI) (auto simp: max_def)

lemma odel_correct:
  assumes "odel lo hi (rs, t) = (rs', t')"
  shows "ocanon rs' t' \<and> oset rs' t' = oset rs t - {lo ..< hi}"
proof -
  let ?tp = "case t of None \<Rightarrow> [] | Some s \<Rightarrow> [(s, lo)]"
  let ?xs = "concat (map (rpiece lo hi) rs) @ ?tp" and ?t = "map_option (max hi) t"
  have b: "obuild ?xs ?t = (rs', t')" using assms by (simp add: odel_def)
  have tl: "rset ?tp \<union> tset ?t = tset t - {lo ..< hi}"
    by (cases t) (simp_all add: tset_def ivl_tail_minus)
  have "rset ?xs \<union> tset ?t = oset rs t - {lo ..< hi}"
    using tl by (simp add: rset_rpiece oset_tset Un_Diff Un_assoc)
  thus ?thesis using obuild_correct[OF b] by simp
qed

definition otrunc :: "nat \<Rightarrow> (nat \<times> nat) list \<times> nat option \<Rightarrow> (nat \<times> nat) list \<times> nat option" where
  "otrunc s x = (case x of (rs, t) \<Rightarrow>
     obuild (map (\<lambda>(l, h). (l, min h s)) rs @ (case t of None \<Rightarrow> [] | Some t0 \<Rightarrow> [(t0, s)])) None)"

lemma ivl_trunc: "{l ..< min h (s :: nat)} = {l ..< h} - {s ..}"
  by (rule set_eqI) (auto simp: min_def)

lemma rset_trunc: "rset (map (\<lambda>(l, h). (l, min h s)) rs) = rset rs - {s ..}"
proof (induct rs)
  case Nil thus ?case by simp
next
  case (Cons r rs)
  obtain l h where r: "r = (l, h)" by (cases r)
  show ?case using Cons.hyps r by (simp add: ivl_trunc Un_Diff)
qed

lemma ivl_tail_trunc: "{t0 ..< s} = {t0 ..} - {s :: nat ..}"
  by (rule set_eqI) auto

lemma otrunc_correct:
  assumes "otrunc s (rs, t) = (rs', t')"
  shows "ocanon rs' t' \<and> oset rs' t' = oset rs t - {s ..}"
proof -
  let ?tp = "case t of None \<Rightarrow> [] | Some t0 \<Rightarrow> [(t0, s)]"
  let ?xs = "map (\<lambda>(l, h). (l, min h s)) rs @ ?tp"
  have b: "obuild ?xs None = (rs', t')" using assms by (simp add: otrunc_def)
  have tl: "rset ?tp = tset t - {s ..}"
    by (cases t) (simp_all add: tset_def ivl_tail_trunc)
  have "rset ?xs \<union> tset None = oset rs t - {s ..}"
    using tl by (simp add: rset_trunc oset_tset tset_def Un_Diff)
  thus ?thesis using obuild_correct[OF b] by simp
qed

definition ominus :: "(nat \<times> nat) list \<times> nat option \<Rightarrow> (nat \<times> nat) list \<times> nat option \<Rightarrow>
    (nat \<times> nat) list \<times> nat option" where
  "ominus x y = (case y of (rs, t) \<Rightarrow>
     fold (\<lambda>(l, h) acc. odel l h acc) rs (case t of None \<Rightarrow> x | Some s \<Rightarrow> otrunc s x))"

lemma odel_fold_correct:
  "ocanon rs t \<Longrightarrow> fold (\<lambda>(l, h) acc. odel l h acc) xs (rs, t) = (rs', t') \<Longrightarrow>
     ocanon rs' t' \<and> oset rs' t' = oset rs t - rset xs"
proof (induct xs arbitrary: rs t)
  case Nil thus ?case by simp
next
  case (Cons x xs)
  obtain l h where x: "x = (l, h)" by (cases x)
  obtain rs1 t1 where o: "odel l h (rs, t) = (rs1, t1)" by (cases "odel l h (rs, t)")
  have c1: "ocanon rs1 t1 \<and> oset rs1 t1 = oset rs t - {l ..< h}" by (rule odel_correct[OF o])
  have f: "fold (\<lambda>(l, h) acc. odel l h acc) xs (rs1, t1) = (rs', t')"
    using Cons.prems(2) x o by simp
  show ?case using Cons.hyps[OF c1[THEN conjunct1] f] c1 x by auto
qed

lemma ominus_correct:
  assumes "ocanon rs1 t1" and "ominus (rs1, t1) (rs2, t2) = (rs', t')"
  shows "ocanon rs' t' \<and> oset rs' t' = oset rs1 t1 - oset rs2 t2"
proof (cases t2)
  case None
  thus ?thesis using odel_fold_correct[OF assms(1), of rs2 rs' t'] assms(2)
    by (auto simp: ominus_def oset_tset tset_def)
next
  case (Some s)
  obtain rs0 t0 where tr: "otrunc s (rs1, t1) = (rs0, t0)" by (cases "otrunc s (rs1, t1)")
  have c0: "ocanon rs0 t0 \<and> oset rs0 t0 = oset rs1 t1 - {s ..}" by (rule otrunc_correct[OF tr])
  have f: "fold (\<lambda>(l, h) acc. odel l h acc) rs2 (rs0, t0) = (rs', t')"
    using assms(2) Some tr by (simp add: ominus_def)
  show ?thesis using odel_fold_correct[OF c0[THEN conjunct1] f] c0 Some
    by (auto simp: oset_tset tset_def)
qed

definition onull :: "(nat \<times> nat) list \<times> nat option \<Rightarrow> bool" where
  "onull x = (case x of (rs, t) \<Rightarrow> rs = [] \<and> t = None)"

lemma onull_correct: "ocanon rs t \<Longrightarrow> onull (rs, t) \<longleftrightarrow> oset rs t = {}"
proof -
  assume c: "ocanon rs t"
  have ne: "rset rs \<noteq> {}" if "rs \<noteq> []"
  proof -
    obtain l h rs' where rs: "rs = (l, h) # rs'" using \<open>rs \<noteq> []\<close> by (cases rs) auto
    have "l < h" using c rs canon_head by (auto simp: ocanon_def)
    thus ?thesis using rs by auto
  qed
  show ?thesis using ne by (cases t) (auto simp: onull_def oset_def)
qed

definition omem :: "nat \<Rightarrow> (nat \<times> nat) list \<times> nat option \<Rightarrow> bool" where
  "omem i x = (case x of (rs, t) \<Rightarrow>
     list_ex (\<lambda>(l, h). l \<le> i \<and> i < h) rs \<or> (case t of None \<Rightarrow> False | Some s \<Rightarrow> s \<le> i))"

lemma list_ex_rset: "list_ex (\<lambda>(l, h). l \<le> i \<and> i < h) rs \<longleftrightarrow> i \<in> rset rs"
  by (induct rs) auto

lemma omem_correct: "omem i (rs, t) \<longleftrightarrow> i \<in> oset rs t"
  by (cases t) (auto simp: omem_def oset_def list_ex_rset)

section \<open>The abstract carrier\<close>

typedef runs = "{(rs, t). ocanon rs t}"
  by (rule exI[of _ "([], None)"]) (simp add: ocanon_def)

setup_lifting type_definition_runs

lift_definition runs_set :: "runs \<Rightarrow> nat set" is "\<lambda>(rs, t). oset rs t" .

lift_definition runs_empty :: runs is "([], None)" by (simp add: ocanon_def)

lift_definition runs_ins :: "nat \<Rightarrow> nat \<Rightarrow> runs \<Rightarrow> runs" is oins
  using oins_correct by (fastforce split: prod.splits)

lift_definition runs_tail :: "nat \<Rightarrow> runs \<Rightarrow> runs" is otail
  using otail_correct by (fastforce split: prod.splits)

lemma runs_set_empty [simp]: "runs_set runs_empty = {}"
  by transfer (simp add: oset_def)

lemma runs_set_ins [simp]: "runs_set (runs_ins lo hi r) = runs_set r \<union> {lo ..< hi}"
  by transfer (use oins_correct in \<open>fastforce split: prod.splits\<close>)

lemma runs_set_tail [simp]: "runs_set (runs_tail t r) = runs_set r \<union> {t ..}"
  by transfer (use otail_correct in \<open>fastforce split: prod.splits\<close>)

lift_definition runs_union :: "runs \<Rightarrow> runs \<Rightarrow> runs" is ounion
  using ounion_correct by (fastforce split: prod.splits)

lift_definition runs_minus :: "runs \<Rightarrow> runs \<Rightarrow> runs" is ominus
  using ominus_correct by (fastforce split: prod.splits)

lift_definition runs_null :: "runs \<Rightarrow> bool" is onull .

lift_definition runs_mem :: "nat \<Rightarrow> runs \<Rightarrow> bool" is omem .

lemma runs_set_union [simp]: "runs_set (runs_union a b) = runs_set a \<union> runs_set b"
  by transfer (use ounion_correct in \<open>fastforce split: prod.splits\<close>)

lemma runs_set_minus [simp]: "runs_set (runs_minus a b) = runs_set a - runs_set b"
  by transfer (use ominus_correct in \<open>fastforce split: prod.splits\<close>)

lemma runs_null_iff: "runs_null r \<longleftrightarrow> runs_set r = {}"
  by transfer (use onull_correct in \<open>fastforce split: prod.splits\<close>)

lift_definition runs_full :: "runs \<Rightarrow> bool" is "\<lambda>(rs, t). rs = [] \<and> t = Some 0" .

lemma runs_full_set: "runs_full r \<Longrightarrow> runs_set r = UNIV"
  by transfer (auto simp: oset_def)

lemma runs_mem_iff [code_unfold]: "i \<in> runs_set r \<longleftrightarrow> runs_mem i r"
  by transfer (use omem_correct in \<open>fastforce split: prod.splits\<close>)

text \<open>Structural equality of representations, executable through the projection.  Diagram
  construction uses it to drop a branch equal to its default.\<close>

instantiation runs :: equal
begin

definition equal_runs :: "runs \<Rightarrow> runs \<Rightarrow> bool" where
  "equal_runs a b \<longleftrightarrow> Rep_runs a = Rep_runs b"

instance
  by standard (simp add: equal_runs_def Rep_runs_inject)

end

section \<open>Linear run-set operations (refinement R1, decision W1-Q5)\<close>

text \<open>The insertion-built operations above are the proven baseline.  The operations below are
  linear in the run counts: union merges by run start and coalesces in one pass, the complement
  lists the gaps, difference is a complement of a union.  The canonical form is unique, so the
  linear results equal the baseline results as representations, and the code equations of the
  abstract operations switch to them.\<close>

subsection \<open>The canonical representation is unique\<close>

lemma ocanon_head:
  assumes c: "ocanon ((l, h) # rs) t"
  shows "l < h" "l \<in> oset ((l, h) # rs) t" "\<forall>x \<in> oset ((l, h) # rs) t. l \<le> x"
    "{l ..< h} \<subseteq> oset ((l, h) # rs) t" "h \<notin> oset ((l, h) # rs) t" "\<forall>x \<in> oset rs t. h < x"
    "ocanon rs t"
proof -
  have cn: "canon ((l, h) # rs)" and tl: "case t of None \<Rightarrow> True | Some t0 \<Rightarrow> (\<forall>(l', h') \<in> set ((l, h) # rs). h' < t0)"
    using c by (simp_all add: ocanon_def)
  show lh: "l < h" by (rule canon_head[OF cn])
  show gt: "\<forall>x \<in> oset rs t. h < x"
  proof
    fix x assume x: "x \<in> oset rs t"
    show "h < x"
    proof (cases "x \<in> rset rs")
      case True thus ?thesis using canon_rset_gt[OF cn] by blast
    next
      case False
      then obtain t0 where "t = Some t0" "t0 \<le> x" using x by (cases t) (auto simp: oset_def)
      thus ?thesis using tl by auto
    qed
  qed
  show "l \<in> oset ((l, h) # rs) t" using lh by (simp add: oset_def)
  show "\<forall>x \<in> oset ((l, h) # rs) t. l \<le> x"
  proof
    fix x assume "x \<in> oset ((l, h) # rs) t"
    hence "x \<in> {l ..< h} \<or> x \<in> oset rs t" by (auto simp: oset_def)
    thus "l \<le> x" using gt lh by auto
  qed
  show "{l ..< h} \<subseteq> oset ((l, h) # rs) t" by (auto simp: oset_def)
  show "h \<notin> oset ((l, h) # rs) t" using gt by (auto simp: oset_def)
  show "ocanon rs t" using cn tl by (cases t) (auto simp: ocanon_def dest: canon_tl)
qed

lemma tset_inj: "tset t = tset t' \<Longrightarrow> t = t'"
proof (cases t; cases t')
  fix a b assume "t = Some a" "t' = Some b" "tset t = tset t'"
  hence "{a..} = {b..}" by (simp add: tset_def)
  hence "a \<in> {b..}" "b \<in> {a..}" by auto
  thus "t = t'" using \<open>t = Some a\<close> \<open>t' = Some b\<close> by simp
qed (auto simp: tset_def)

lemma ocanon_Nil_Cons:
  assumes c: "ocanon ((l, h) # rs) t'" shows "oset [] t \<noteq> oset ((l, h) # rs) t'"
proof
  assume eq: "oset [] t = oset ((l, h) # rs) t'"
  note hd = ocanon_head[OF c]
  have "l \<in> tset t" using hd(2) eq by (simp add: oset_tset)
  then obtain t0 where t: "t = Some t0" "t0 \<le> l" by (cases t) (auto simp: tset_def)
  hence "h \<in> oset [] t" using hd(1) by (simp add: oset_def)
  thus False using hd(5) eq by simp
qed

theorem ocanon_unique: "ocanon rs t \<Longrightarrow> ocanon rs' t' \<Longrightarrow> oset rs t = oset rs' t' \<Longrightarrow> rs = rs' \<and> t = t'"
proof (induct rs arbitrary: rs')
  case Nil
  show ?case
  proof (cases rs')
    case Nil thus ?thesis using "Nil.prems"(3) tset_inj by (simp add: oset_tset)
  next
    case (Cons r rest)
    obtain l h where r: "r = (l, h)" by (cases r)
    thus ?thesis using ocanon_Nil_Cons[of l h rest t' t] "Nil.prems" Cons by simp
  qed
next
  case (Cons r rs)
  obtain l h where r: "r = (l, h)" by (cases r)
  show ?case
  proof (cases rs')
    case Nil thus ?thesis using ocanon_Nil_Cons[of l h rs t t'] Cons.prems r by simp
  next
    case (Cons r' rest')
    obtain l' h' where r': "r' = (l', h')" by (cases r')
    note A = ocanon_head[OF Cons.prems(1)[unfolded r]] and B = ocanon_head[OF Cons.prems(2)[unfolded Cons r']]
    have eq: "oset ((l, h) # rs) t = oset ((l', h') # rest') t'" using Cons.prems(3) r Cons r' by simp
    have ll: "l = l'" using A(2,3) B(2,3) eq by (metis antisym)
    have hh: "h = h'"
    proof (rule ccontr)
      assume "h \<noteq> h'"
      hence "h < h' \<or> h' < h" by linarith
      thus False
      proof
        assume "h < h'"
        hence "h \<in> oset ((l', h') # rest') t'" using B(4) A(1) ll by auto
        thus False using A(5) eq by simp
      next
        assume "h' < h"
        hence "h' \<in> oset ((l, h) # rs) t" using A(4) B(1) ll by auto
        thus False using B(5) eq by simp
      qed
    qed
    have d1: "\<not> (l \<le> x \<and> x < h)" if "x \<in> oset rs t" for x using A(6) that by fastforce
    have d2: "\<not> (l' \<le> x \<and> x < h')" if "x \<in> oset rest' t'" for x using B(6) that by fastforce
    have s1: "oset rs t = oset ((l, h) # rs) t - {l ..< h}"
    proof (rule set_eqI)
      fix x show "x \<in> oset rs t \<longleftrightarrow> x \<in> oset ((l, h) # rs) t - {l ..< h}"
        using d1[of x] by (auto simp: oset_def)
    qed
    have s2: "oset rest' t' = oset ((l', h') # rest') t' - {l' ..< h'}"
    proof (rule set_eqI)
      fix x show "x \<in> oset rest' t' \<longleftrightarrow> x \<in> oset ((l', h') # rest') t' - {l' ..< h'}"
        using d2[of x] by (auto simp: oset_def)
    qed
    have "oset rs t = oset rest' t'" using s1 s2 eq ll hh by simp
    hence "rs = rest' \<and> t = t'" using Cons.hyps[OF A(7) B(7)] by blast
    thus ?thesis using r r' Cons ll hh by simp
  qed
qed

subsection \<open>Linear union: merge by run start, coalesce, absorb into the tail\<close>

fun rmerge :: "(nat \<times> nat) list \<Rightarrow> (nat \<times> nat) list \<Rightarrow> (nat \<times> nat) list" where
  "rmerge [] ys = ys"
| "rmerge xs [] = xs"
| "rmerge (x # xs) (y # ys) = (if fst x \<le> fst y then x # rmerge xs (y # ys) else y # rmerge (x # xs) ys)"

lemma set_rmerge: "set (rmerge xs ys) = set xs \<union> set ys"
  by (induct xs ys rule: rmerge.induct) auto

lemma sorted_rmerge: "sorted (map fst xs) \<Longrightarrow> sorted (map fst ys) \<Longrightarrow> sorted (map fst (rmerge xs ys))"
  by (induct xs ys rule: rmerge.induct) (auto simp: set_rmerge)

lemma rset_rmerge: "rset (rmerge xs ys) = rset xs \<union> rset ys"
  by (simp add: rset_def set_rmerge)

fun rcoal :: "(nat \<times> nat) list \<Rightarrow> (nat \<times> nat) list" where
  "rcoal [] = []"
| "rcoal [x] = [x]"
| "rcoal ((l1, h1) # (l2, h2) # rs) =
     (if l2 \<le> h1 then rcoal ((l1, max h1 h2) # rs) else (l1, h1) # rcoal ((l2, h2) # rs))"

lemma rcoal_hd: "xs \<noteq> [] \<Longrightarrow> rcoal xs \<noteq> [] \<and> fst (hd (rcoal xs)) = fst (hd xs)"
  by (induct xs rule: rcoal.induct) auto

lemma ivl_join: "l1 \<le> l2 \<Longrightarrow> l2 \<le> h1 \<Longrightarrow> {l1 ..< h1} \<union> {l2 ..< h2} = {l1 ..< max h1 (h2 :: nat)}"
  by (rule set_eqI) (auto simp: max_def)

lemma rset_rcoal: "sorted (map fst xs) \<Longrightarrow> rset (rcoal xs) = rset xs"
proof (induct xs rule: rcoal.induct)
  case (3 l1 h1 l2 h2 rs)
  have s: "l1 \<le> l2" "sorted (map fst ((l2, h2) # rs))" "\<forall>(l, h) \<in> set rs. l1 \<le> l" using "3.prems" by auto
  show ?case
  proof (cases "l2 \<le> h1")
    case True
    have "sorted (map fst ((l1, max h1 h2) # rs))" using "3.prems" by auto
    hence "rset (rcoal ((l1, max h1 h2) # rs)) = {l1 ..< max h1 h2} \<union> rset rs" using "3.hyps"(1)[OF True] by simp
    thus ?thesis using True ivl_join[OF s(1) True, of h2] by auto
  next
    case False thus ?thesis using "3.hyps"(2)[OF False s(2)] by simp
  qed
qed auto

lemma canon_rcoal: "sorted (map fst xs) \<Longrightarrow> \<forall>(l, h) \<in> set xs. l < h \<Longrightarrow> canon (rcoal xs)"
proof (induct xs rule: rcoal.induct)
  case (3 l1 h1 l2 h2 rs)
  show ?case
  proof (cases "l2 \<le> h1")
    case True
    have "sorted (map fst ((l1, max h1 h2) # rs))" "\<forall>(l, h) \<in> set ((l1, max h1 h2) # rs). l < h"
      using "3.prems" by auto
    thus ?thesis using "3.hyps"(1)[OF True] True by simp
  next
    case False
    have c: "canon (rcoal ((l2, h2) # rs))" using "3.hyps"(2)[OF False] "3.prems" by auto
    obtain l' h' ys where e: "rcoal ((l2, h2) # rs) = (l', h') # ys" and l': "l' = l2"
      using rcoal_hd[of "(l2, h2) # rs"] by (cases "rcoal ((l2, h2) # rs)") auto
    show ?thesis using False c e l' "3.prems" by (cases ys) auto
  qed
qed auto

lemma canon_sorted_valid: "canon rs \<Longrightarrow> sorted (map fst rs) \<and> (\<forall>(l, h) \<in> set rs. l < h)"
proof (induct rs)
  case (Cons r rs)
  obtain l h where r: "r = (l, h)" by (cases r)
  have "l < h \<and> canon rs \<and> (\<forall>(l', h') \<in> set rs. h < l')" using Cons.prems r canon_Cons_iff by blast
  thus ?case using Cons.hyps r by fastforce
qed simp

definition ounion_lin :: "(nat \<times> nat) list \<times> nat option \<Rightarrow> (nat \<times> nat) list \<times> nat option \<Rightarrow>
    (nat \<times> nat) list \<times> nat option" where
  "ounion_lin x y = (case x of (rs1, t1) \<Rightarrow> case y of (rs2, t2) \<Rightarrow>
     (let rs = rcoal (rmerge rs1 rs2) in
      case omin t1 t2 of None \<Rightarrow> (rs, None) | Some t \<Rightarrow> (case absorb rs t of (rs', t') \<Rightarrow> (rs', Some t'))))"

lemma ounion_lin_correct:
  assumes c1: "ocanon rs1 t1" and c2: "ocanon rs2 t2" and u: "ounion_lin (rs1, t1) (rs2, t2) = (rs', t')"
  shows "ocanon rs' t' \<and> oset rs' t' = oset rs1 t1 \<union> oset rs2 t2"
proof -
  let ?rs = "rcoal (rmerge rs1 rs2)"
  have v1: "sorted (map fst rs1) \<and> (\<forall>(l, h) \<in> set rs1. l < h)" using c1 canon_sorted_valid[of rs1] by (simp add: ocanon_def)
  have v2: "sorted (map fst rs2) \<and> (\<forall>(l, h) \<in> set rs2. l < h)" using c2 canon_sorted_valid[of rs2] by (simp add: ocanon_def)
  have sm: "sorted (map fst (rmerge rs1 rs2))" using sorted_rmerge v1 v2 by blast
  have vm: "\<forall>(l, h) \<in> set (rmerge rs1 rs2). l < h" using v1 v2 by (auto simp: set_rmerge)
  have cr: "canon ?rs" by (rule canon_rcoal[OF sm vm])
  have sr: "rset ?rs = rset rs1 \<union> rset rs2" using rset_rcoal[OF sm] rset_rmerge by simp
  show ?thesis
  proof (cases "omin t1 t2")
    case None
    hence "t1 = None" "t2 = None" by (cases t1; cases t2; simp)+
    thus ?thesis using u None cr sr by (auto simp: ounion_lin_def ocanon_def oset_def)
  next
    case (Some t)
    obtain rs0 t0 where a: "absorb ?rs t = (rs0, t0)" by (cases "absorb ?rs t")
    have out: "rs' = rs0" "t' = Some t0" using u Some a by (simp_all add: ounion_lin_def Let_def)
    have inv: "canon rs0 \<and> (\<forall>(l, h) \<in> set rs0. h < t0) \<and> (rs0 \<noteq> [] \<longrightarrow> hd rs0 = hd ?rs) \<and>
               rset rs0 \<union> {t0 ..} = rset ?rs \<union> {t ..}" by (rule absorb_inv[OF cr a])
    have tt: "{t ..} = tset t1 \<union> tset t2" using tset_omin[of t1 t2] Some by (simp add: tset_def)
    show ?thesis using out inv sr tt by (auto simp: ocanon_def oset_tset tset_def)
  qed
qed

subsection \<open>Linear complement, then difference by De Morgan\<close>

fun rgaps :: "nat \<Rightarrow> (nat \<times> nat) list \<Rightarrow> (nat \<times> nat) list" where
  "rgaps a [] = []"
| "rgaps a ((l, h) # rs) = (if a < l then [(a, l)] else []) @ rgaps h rs"

fun rlast :: "nat \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat" where
  "rlast a [] = a"
| "rlast a ((l, h) # rs) = rlast h rs"

lemma rlast_mem: "rlast a rs = a \<or> (\<exists>l. (l, rlast a rs) \<in> set rs)"
  by (induct a rs rule: rlast.induct) auto

lemma gaps_step:
  assumes "a \<le> l" "l < h" "h \<le> L" "\<forall>x \<in> R. h < x"
  shows "(if a < l then {a ..< l} else {}) \<union> ({h ..< L} - R) = {a ..< L} - ({l ..< h :: nat} \<union> R)"
proof (rule set_eqI)
  fix x
  have "x \<in> R \<Longrightarrow> h < x" using assms(4) by blast
  thus "x \<in> (if a < l then {a ..< l} else {}) \<union> ({h ..< L} - R) \<longleftrightarrow> x \<in> {a ..< L} - ({l ..< h} \<union> R)"
    using assms(1-3) by (cases "a < l") auto
qed

lemma rgaps_props:
  "canon rs \<Longrightarrow> \<forall>(l, h) \<in> set rs. a \<le> l \<Longrightarrow>
     rset (rgaps a rs) = {a ..< rlast a rs} - rset rs \<and> a \<le> rlast a rs \<and>
     (\<forall>(l, h) \<in> set rs. h \<le> rlast a rs) \<and> canon (rgaps a rs) \<and>
     (\<forall>(l, h) \<in> set (rgaps a rs). a \<le> l \<and> h < rlast a rs)"
proof (induct rs arbitrary: a)
  case Nil thus ?case by simp
next
  case (Cons r rs)
  obtain l h where r: "r = (l, h)" by (cases r)
  have c: "l < h" "canon rs" "\<forall>(l', h') \<in> set rs. h < l'" using Cons.prems(1) r canon_Cons_iff by blast+
  have al: "a \<le> l" using Cons.prems(2) r by auto
  have gt: "\<forall>x \<in> rset rs. h < x" using canon_rset_gt Cons.prems(1) r by blast
  have pre: "\<forall>(l', h') \<in> set rs. h \<le> l'" using c(3) by auto
  note ih = Cons.hyps[OF c(2) pre]
  let ?L = "rlast h rs"
  let ?G = "rgaps h rs"
  have L: "rlast a (r # rs) = ?L" using r by simp
  have g: "rgaps a (r # rs) = (if a < l then [(a, l)] else []) @ ?G" using r by simp
  have hL: "h \<le> ?L" using ih by blast
  have rg: "rset (rgaps a (r # rs)) = (if a < l then {a ..< l} else {}) \<union> rset ?G"
    unfolding g by (cases "a < l") simp_all
  have s1: "rset (rgaps a (r # rs)) = {a ..< ?L} - rset (r # rs)"
    using gaps_step[OF al c(1) hL gt] ih rg r by simp
  have s5: "\<forall>(l', h') \<in> set ?G. h \<le> l' \<and> h' < ?L" using ih by blast
  have s4: "canon (rgaps a (r # rs))"
  proof (cases "a < l")
    case True
    have "canon ((a, l) # ?G)" unfolding canon_Cons_iff using True ih s5 c(1) by fastforce
    thus ?thesis using True g by simp
  next
    case False thus ?thesis using g ih by simp
  qed
  have s6: "\<forall>(l', h') \<in> set (rgaps a (r # rs)). a \<le> l' \<and> h' < ?L"
    using s5 al c(1) hL unfolding g by fastforce
  show ?case using s1 s4 s6 L al c(1) hL ih r by auto
qed

lemma canon_snoc: "canon xs \<Longrightarrow> \<forall>(l, h) \<in> set xs. h < l0 \<Longrightarrow> l0 < h0 \<Longrightarrow> canon (xs @ [(l0, h0)])"
proof (induct xs)
  case (Cons x xs)
  obtain l h where x: "x = (l, h)" by (cases x)
  have c: "l < h" "canon xs" "\<forall>(l', h') \<in> set xs. h < l'" using Cons.prems(1) x canon_Cons_iff by blast+
  have cx: "canon (xs @ [(l0, h0)])" using Cons.hyps c(2) Cons.prems(2,3) by auto
  have hl0: "h < l0" using Cons.prems(2) x by auto
  show ?case using x canon_Cons_iff[of l h "xs @ [(l0, h0)]"] c cx hl0 by auto
qed simp

definition ocomp :: "(nat \<times> nat) list \<times> nat option \<Rightarrow> (nat \<times> nat) list \<times> nat option" where
  "ocomp x = (case x of (rs, None) \<Rightarrow> (rgaps 0 rs, Some (rlast 0 rs))
     | (rs, Some s) \<Rightarrow> (rgaps 0 rs @ (if rlast 0 rs < s then [(rlast 0 rs, s)] else []), None))"

lemma ocomp_correct:
  assumes c: "ocanon rs t" and o: "ocomp (rs, t) = (rs', t')"
  shows "ocanon rs' t' \<and> oset rs' t' = - oset rs t"
proof -
  have cn: "canon rs" using c by (simp add: ocanon_def)
  note g = rgaps_props[OF cn, of 0, simplified]
  let ?L = "rlast 0 rs"
  have below: "x < ?L" if "x \<in> rset rs" for x
  proof -
    from that obtain p where p: "p \<in> set rs" "x \<in> (case p of (l, h) \<Rightarrow> {l ..< h})" by (auto simp: rset_def)
    obtain l h where ph: "p = (l, h)" by (cases p)
    have "h \<le> ?L" using g p(1) ph by fastforce
    thus ?thesis using p(2) ph by simp
  qed
  show ?thesis
  proof (cases t)
    case None
    have out: "rs' = rgaps 0 rs" "t' = Some ?L" using o None by (simp_all add: ocomp_def)
    have "oset rs' t' = - oset rs t"
    proof (rule set_eqI)
      fix x show "x \<in> oset rs' t' \<longleftrightarrow> x \<in> - oset rs t"
        using g below[of x] out None by (auto simp: oset_def)
    qed
    thus ?thesis using out g by (auto simp: ocanon_def)
  next
    case (Some s)
    have hs: "\<forall>(l, h) \<in> set rs. h < s" using c Some by (simp add: ocanon_def)
    have Ls: "?L \<le> s" using rlast_mem[of 0 rs] hs by fastforce
    have out: "rs' = rgaps 0 rs @ (if ?L < s then [(?L, s)] else [])" "t' = None"
      using o Some by (simp_all add: ocomp_def)
    have can: "canon rs'"
    proof (cases "?L < s")
      case True
      have "\<forall>(l, h) \<in> set (rgaps 0 rs). h < ?L" using g by blast
      thus ?thesis using canon_snoc[of "rgaps 0 rs" ?L s] g True out by simp
    next
      case False thus ?thesis using out g by simp
    qed
    have below_s: "x < s" if "x \<in> rset rs" for x using below[OF that] Ls by simp
    have "oset rs' t' = - oset rs t"
    proof (rule set_eqI)
      fix x show "x \<in> oset rs' t' \<longleftrightarrow> x \<in> - oset rs t"
        using g below_s[of x] below[of x] out Some Ls by (auto simp: oset_def rset_def[of "[_]"])
    qed
    thus ?thesis using can out by (simp add: ocanon_def)
  qed
qed

definition ominus_lin :: "(nat \<times> nat) list \<times> nat option \<Rightarrow> (nat \<times> nat) list \<times> nat option \<Rightarrow>
    (nat \<times> nat) list \<times> nat option" where
  "ominus_lin x y = ocomp (ounion_lin (ocomp x) y)"

lemma ominus_lin_correct:
  assumes c1: "ocanon rs1 t1" and c2: "ocanon rs2 t2" and m: "ominus_lin (rs1, t1) (rs2, t2) = (rs', t')"
  shows "ocanon rs' t' \<and> oset rs' t' = oset rs1 t1 - oset rs2 t2"
proof -
  obtain a b where ca: "ocomp (rs1, t1) = (a, b)" by (cases "ocomp (rs1, t1)")
  have A: "ocanon a b \<and> oset a b = - oset rs1 t1" by (rule ocomp_correct[OF c1 ca])
  obtain e f where u: "ounion_lin (a, b) (rs2, t2) = (e, f)" by (cases "ounion_lin (a, b) (rs2, t2)")
  have U: "ocanon e f \<and> oset e f = oset a b \<union> oset rs2 t2" using ounion_lin_correct[of a b rs2 t2 e f] A c2 u by blast
  have "ocomp (e, f) = (rs', t')" using m ca u by (simp add: ominus_lin_def)
  hence "ocanon rs' t' \<and> oset rs' t' = - oset e f" using ocomp_correct U by blast
  thus ?thesis using U A by auto
qed

fun rmem :: "nat \<Rightarrow> (nat \<times> nat) list \<Rightarrow> bool" where
  "rmem i [] = False"
| "rmem i ((l, h) # rs) = (if i < l then False else i < h \<or> rmem i rs)"

lemma rmem_correct: "canon rs \<Longrightarrow> rmem i rs \<longleftrightarrow> i \<in> rset rs"
proof (induct rs)
  case (Cons r rs)
  obtain l h where r: "r = (l, h)" by (cases r)
  have c: "l < h" "canon rs" using Cons.prems r canon_Cons_iff by blast+
  have gt: "\<forall>x \<in> rset rs. h < x" using canon_rset_gt Cons.prems r by blast
  show ?case using Cons.hyps[OF c(2)] gt c(1) r by auto
qed simp

definition omem_lin :: "nat \<Rightarrow> (nat \<times> nat) list \<times> nat option \<Rightarrow> bool" where
  "omem_lin i x = (case x of (rs, t) \<Rightarrow> rmem i rs \<or> (case t of None \<Rightarrow> False | Some s \<Rightarrow> s \<le> i))"

lemma omem_lin_correct: "ocanon rs t \<Longrightarrow> omem_lin i (rs, t) \<longleftrightarrow> i \<in> oset rs t"
  by (cases t) (auto simp: omem_lin_def ocanon_def oset_def rmem_correct)

subsection \<open>The linear operations become the code\<close>

text \<open>Both the insertion-built and the linear results are canonical with the same set, so by
  uniqueness they are the same representation; the code equations switch with no change to any
  statement about runs.\<close>

lemma Rep_runs_ocanon: "Rep_runs r = (rs, t) \<Longrightarrow> ocanon rs t"
  using Rep_runs[of r] by simp

lemma runs_set_Rep: "Rep_runs r = (rs, t) \<Longrightarrow> runs_set r = oset rs t"
  by (simp add: runs_set.rep_eq)

declare [[code drop: runs_union runs_minus runs_mem]]

lemma runs_union_code [code abstract]: "Rep_runs (runs_union a b) = ounion_lin (Rep_runs a) (Rep_runs b)"
proof -
  obtain rs1 t1 where r1: "Rep_runs a = (rs1, t1)" by fastforce
  obtain rs2 t2 where r2: "Rep_runs b = (rs2, t2)" by fastforce
  obtain e f where u: "ounion_lin (rs1, t1) (rs2, t2) = (e, f)" by fastforce
  obtain e' f' where o: "Rep_runs (runs_union a b) = (e', f')" by fastforce
  have U: "ocanon e f \<and> oset e f = oset rs1 t1 \<union> oset rs2 t2"
    by (rule ounion_lin_correct[OF Rep_runs_ocanon[OF r1] Rep_runs_ocanon[OF r2] u])
  have "oset e' f' = oset rs1 t1 \<union> oset rs2 t2"
    using runs_set_Rep[OF o] runs_set_Rep[OF r1] runs_set_Rep[OF r2] by simp
  hence "oset e' f' = oset e f" using U by simp
  hence "e' = e \<and> f' = f" by (rule ocanon_unique[OF Rep_runs_ocanon[OF o] conjunct1[OF U]])
  hence "(e', f') = (e, f)" by simp
  thus ?thesis using o u r1 r2 by simp
qed

lemma runs_minus_code [code abstract]: "Rep_runs (runs_minus a b) = ominus_lin (Rep_runs a) (Rep_runs b)"
proof -
  obtain rs1 t1 where r1: "Rep_runs a = (rs1, t1)" by fastforce
  obtain rs2 t2 where r2: "Rep_runs b = (rs2, t2)" by fastforce
  obtain e f where u: "ominus_lin (rs1, t1) (rs2, t2) = (e, f)" by fastforce
  obtain e' f' where o: "Rep_runs (runs_minus a b) = (e', f')" by fastforce
  have U: "ocanon e f \<and> oset e f = oset rs1 t1 - oset rs2 t2"
    by (rule ominus_lin_correct[OF Rep_runs_ocanon[OF r1] Rep_runs_ocanon[OF r2] u])
  have "oset e' f' = oset rs1 t1 - oset rs2 t2"
    using runs_set_Rep[OF o] runs_set_Rep[OF r1] runs_set_Rep[OF r2] by simp
  hence "oset e' f' = oset e f" using U by simp
  hence "e' = e \<and> f' = f" by (rule ocanon_unique[OF Rep_runs_ocanon[OF o] conjunct1[OF U]])
  hence "(e', f') = (e, f)" by simp
  thus ?thesis using o u r1 r2 by simp
qed

lemma runs_mem_code [code]: "runs_mem i r = omem_lin i (Rep_runs r)"
proof -
  obtain rs t where r: "Rep_runs r = (rs, t)" by fastforce
  show ?thesis using omem_lin_correct[OF Rep_runs_ocanon[OF r]] runs_mem_iff[of i r] runs_set_Rep[OF r] r by simp
qed

end
