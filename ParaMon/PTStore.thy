theory PTStore
  imports PProtocol
begin

section \<open>The timestamp store (wave W1, step 5; decisions D22, D45)\<close>

text \<open>One verified store type, instantiated once per reader (decision D22).  Admission's instance
  keeps only what its box test reads (decision D45): the maximal runs of consecutive dated
  time-points, each with the stamps at its two ends.  At an undated time-point the largest stamp
  below is the end stamp of a run below, and the smallest stamp above is the start stamp of a run
  above, so the end stamps suffice; the stamps inside a run are dropped.\<close>

type_synonym trun = "nat \<times> nat \<times> nat \<times> nat"

text \<open>A run @{text "(l, h, a, b)"} covers @{text "[l, h)"}, with stamp @{term a} at @{term l} and
  @{term b} at @{text "h - 1"}.  Runs are sorted, separated by at least one undated time-point,
  and their stamps never decrease.\<close>

definition tsgap :: "trun \<Rightarrow> trun \<Rightarrow> bool" where
  "tsgap r1 r2 = (case (r1, r2) of ((l1, h1, a1, b1), (l2, h2, a2, b2)) \<Rightarrow> h1 < l2 \<and> b1 \<le> a2)"

definition tsrun :: "trun \<Rightarrow> bool" where
  "tsrun r = (case r of (l, h, a, b) \<Rightarrow> l < h \<and> a \<le> b)"

definition tsw :: "trun list \<Rightarrow> bool" where
  "tsw R \<longleftrightarrow> (\<forall>r \<in> set R. tsrun r) \<and> sorted_wrt tsgap R"

definition tscov :: "trun list \<Rightarrow> nat \<Rightarrow> bool" where
  "tscov R i \<longleftrightarrow> (\<exists>(l, h, a, b) \<in> set R. l \<le> i \<and> i < h)"

text \<open>Coherence with a partial stamp function: the runs cover exactly the dated time-points, and
  their end stamps are the recorded ones.\<close>

definition tscoh :: "trun list \<Rightarrow> (nat \<Rightarrow> nat option) \<Rightarrow> bool" where
  "tscoh R st \<longleftrightarrow> tsw R \<and> (\<forall>i. st i \<noteq> None \<longleftrightarrow> tscov R i) \<and>
     (\<forall>(l, h, a, b) \<in> set R. st l = Some a \<and> st (h - 1) = Some b)"

definition tsmono :: "(nat \<Rightarrow> nat option) \<Rightarrow> bool" where
  "tsmono st \<longleftrightarrow> (\<forall>x y s t. st x = Some s \<longrightarrow> st y = Some t \<longrightarrow> x \<le> y \<longrightarrow> s \<le> t)"

subsection \<open>Queries\<close>

fun ts_dated :: "trun list \<Rightarrow> nat \<Rightarrow> bool" where
  "ts_dated [] i = False"
| "ts_dated ((l, h, a, b) # rs) i = ((l \<le> i \<and> i < h) \<or> ts_dated rs i)"

fun ts_lo :: "trun list \<Rightarrow> nat \<Rightarrow> nat" where
  "ts_lo [] i = 0"
| "ts_lo ((l, h, a, b) # rs) i = (if h \<le> i then max b (ts_lo rs i) else ts_lo rs i)"

fun ts_hi :: "trun list \<Rightarrow> nat \<Rightarrow> enat" where
  "ts_hi [] i = \<infinity>"
| "ts_hi ((l, h, a, b) # rs) i = (if i < l then min (enat a) (ts_hi rs i) else ts_hi rs i)"

lemma ts_dated_tscov: "ts_dated R i \<longleftrightarrow> tscov R i"
  by (induct R i rule: ts_dated.induct) (auto simp: tscov_def)

lemma ts_lo_ge: "(l, h, a, b) \<in> set R \<Longrightarrow> h \<le> i \<Longrightarrow> b \<le> ts_lo R i"
  by (induct R i rule: ts_lo.induct) auto

lemma ts_lo_attained: "ts_lo R i = 0 \<or> (\<exists>l h a. (l, h, a, ts_lo R i) \<in> set R \<and> h \<le> i)"
  by (induct R i rule: ts_lo.induct) (auto simp: max_def)

lemma ts_hi_le: "(l, h, a, b) \<in> set R \<Longrightarrow> i < l \<Longrightarrow> ts_hi R i \<le> enat a"
  by (induct R i rule: ts_hi.induct) (auto simp: min_le_iff_disj)

lemma ts_hi_attained:
  "ts_hi R i = \<infinity> \<or> (\<exists>l h a b. (l, h, a, b) \<in> set R \<and> i < l \<and> ts_hi R i = enat a)"
  by (induct R i rule: ts_hi.induct) (auto simp: min_def)

subsection \<open>The box at an undated time-point\<close>

lemma tscoh_run:
  "tscoh R st \<Longrightarrow> (l, h, a, b) \<in> set R \<Longrightarrow> l < h \<and> a \<le> b \<and> st l = Some a \<and> st (h - 1) = Some b"
  by (auto simp: tscoh_def tsw_def tsrun_def)

lemma tscoh_cov: "tscoh R st \<Longrightarrow> st i \<noteq> None \<longleftrightarrow> tscov R i"
  by (simp add: tscoh_def)

lemma ts_lo_plower:
  assumes coh: "tscoh R (p\<tau> \<pi>)" and und: "p\<tau> \<pi> i = None"
  shows "ts_lo R i = plower \<pi> i"
proof (rule antisym)
  show "ts_lo R i \<le> plower \<pi> i"
    using ts_lo_attained[of R i]
  proof
    assume "ts_lo R i = 0" thus ?thesis by simp
  next
    assume "\<exists>l h a. (l, h, a, ts_lo R i) \<in> set R \<and> h \<le> i"
    then obtain l h a where m: "(l, h, a, ts_lo R i) \<in> set R" and hi: "h \<le> i" by blast
    have r: "l < h" "p\<tau> \<pi> (h - 1) = Some (ts_lo R i)" using tscoh_run[OF coh m] by auto
    show ?thesis using plower_ge_le_r[OF _ r(2), of i] hi r(1) by simp
  qed
next
  show "plower \<pi> i \<le> ts_lo R i"
    unfolding plower_def
  proof (rule Max.boundedI)
    show "finite (insert 0 (Option.these (p\<tau> \<pi> ` {x. x \<le> i})))"
      by (simp add: Option.these_def)
    show "insert 0 (Option.these (p\<tau> \<pi> ` {x. x \<le> i})) \<noteq> {}" by simp
  next
    fix s assume "s \<in> insert 0 (Option.these (p\<tau> \<pi> ` {x. x \<le> i}))"
    then consider "s = 0" | x where "x \<le> i" "p\<tau> \<pi> x = Some s"
      by (auto simp: Option.these_def)
    thus "s \<le> ts_lo R i"
    proof cases
      case 1 thus ?thesis by simp
    next
      case 2
      have "tscov R x" using tscoh_cov[OF coh, of x] 2(2) by simp
      then obtain l h a b where m: "(l, h, a, b) \<in> set R" "l \<le> x" "x < h" by (auto simp: tscov_def)
      have hi: "h \<le> i"
      proof (rule ccontr)
        assume "\<not> h \<le> i"
        hence "tscov R i" unfolding tscov_def using m 2(1) by (intro bexI[of _ "(l, h, a, b)"]) auto
        thus False using tscoh_cov[OF coh, of i] und by simp
      qed
      have r: "p\<tau> \<pi> (h - 1) = Some b" using tscoh_run[OF coh m(1)] by auto
      have "s \<le> b" using p\<tau>_Some_mono[OF 2(2) r] m(3) by simp
      also have "b \<le> ts_lo R i" by (rule ts_lo_ge[OF m(1) hi])
      finally show ?thesis .
    qed
  qed
qed

lemma ts_hi_pupper:
  assumes coh: "tscoh R (p\<tau> \<pi>)" and und: "p\<tau> \<pi> i = None"
  shows "ts_hi R i = pupper \<pi> i"
proof (rule antisym)
  show "pupper \<pi> i \<le> ts_hi R i"
    using ts_hi_attained[of R i]
  proof
    assume "ts_hi R i = \<infinity>" thus ?thesis by simp
  next
    assume "\<exists>l h a b. (l, h, a, b) \<in> set R \<and> i < l \<and> ts_hi R i = enat a"
    then obtain l h a b where m: "(l, h, a, b) \<in> set R" "i < l" "ts_hi R i = enat a" by blast
    have st: "p\<tau> \<pi> l = Some a" using tscoh_run[OF coh m(1)] by auto
    have pl: "l < plength \<pi>" using p\<tau>_plength[of \<pi> l] st by simp
    show ?thesis using pupper_le_ge_r[of i l \<pi> a] m(2,3) pl st by simp
  qed
next
  show "ts_hi R i \<le> pupper \<pi> i"
    unfolding pupper_def
  proof (rule Min.boundedI)
    show "finite (insert \<infinity> (enat ` Option.these (p\<tau> \<pi> ` {x. x \<ge> i \<and> x < plength \<pi>})))"
      by (simp add: Option.these_def)
    show "insert \<infinity> (enat ` Option.these (p\<tau> \<pi> ` {x. x \<ge> i \<and> x < plength \<pi>})) \<noteq> {}" by simp
  next
    fix s assume "s \<in> insert \<infinity> (enat ` Option.these (p\<tau> \<pi> ` {x. x \<ge> i \<and> x < plength \<pi>}))"
    then consider "s = \<infinity>" | x t where "i \<le> x" "p\<tau> \<pi> x = Some t" "s = enat t"
      by (auto simp: Option.these_def)
    thus "ts_hi R i \<le> s"
    proof cases
      case 1 thus ?thesis by simp
    next
      case 2
      have "tscov R x" using tscoh_cov[OF coh, of x] 2(2) by simp
      then obtain l h a b where m: "(l, h, a, b) \<in> set R" "l \<le> x" "x < h" by (auto simp: tscov_def)
      have il: "i < l"
      proof (rule ccontr)
        assume "\<not> i < l"
        hence "tscov R i" unfolding tscov_def using m 2(1) by (intro bexI[of _ "(l, h, a, b)"]) auto
        thus False using tscoh_cov[OF coh, of i] und by simp
      qed
      have r: "p\<tau> \<pi> l = Some a" using tscoh_run[OF coh m(1)] by auto
      have "ts_hi R i \<le> enat a" by (rule ts_hi_le[OF m(1) il])
      also have "a \<le> t" using p\<tau>_Some_mono[OF r 2(2)] m(2) by simp
      finally show ?thesis using 2(3) by simp
    qed
  qed
qed

subsection \<open>Insertion\<close>

text \<open>A new stamp at an undated time-point @{term i}: keep the runs ending below @{term i}, merge
  the run ending at @{term i} (if any), the point itself and the run starting at
  @{text "i + 1"} (if any), and keep the runs starting above @{text "i + 1"}.  Only the end stamps
  of the merged run are kept.\<close>

definition ts_mlo :: "trun list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<times> nat" where
  "ts_mlo R i t = (case find (\<lambda>r. fst (snd r) = i) R of Some (l, h, a, b) \<Rightarrow> (l, a) | None \<Rightarrow> (i, t))"

definition ts_mhi :: "trun list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<times> nat" where
  "ts_mhi R i t = (case find (\<lambda>r. fst r = Suc i) R of Some (l, h, a, b) \<Rightarrow> (h, b) | None \<Rightarrow> (Suc i, t))"

definition ts_ins :: "trun list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> trun list" where
  "ts_ins R i t = filter (\<lambda>r. fst (snd r) < i) R @
     [(fst (ts_mlo R i t), fst (ts_mhi R i t), snd (ts_mlo R i t), snd (ts_mhi R i t))] @
     filter (\<lambda>r. Suc i < fst r) R"

lemma sorted_wrt_two: "sorted_wrt P xs \<Longrightarrow> x \<in> set xs \<Longrightarrow> y \<in> set xs \<Longrightarrow> x \<noteq> y \<Longrightarrow> P x y \<or> P y x"
  by (induct xs) auto

lemma tscoh_gap:
  assumes coh: "tscoh R st" and r1: "r1 \<in> set R" and r2: "r2 \<in> set R" and ne: "r1 \<noteq> r2"
  shows "fst (snd r1) < fst r2 \<or> fst (snd r2) < fst r1"
proof -
  have "sorted_wrt tsgap R" using coh by (simp add: tscoh_def tsw_def)
  from sorted_wrt_two[OF this r1 r2 ne] show ?thesis by (auto simp: tsgap_def split: prod.splits)
qed

lemma tscoh_run':
  "tscoh R st \<Longrightarrow> r \<in> set R \<Longrightarrow>
     fst r < fst (snd r) \<and> st (fst r) = Some (fst (snd (snd r))) \<and> st (fst (snd r) - 1) = Some (snd (snd (snd r)))"
  using tscoh_run[of R st "fst r" "fst (snd r)" "fst (snd (snd r))" "snd (snd (snd r))"] by simp

lemma find_SomeD': "find P xs = Some x \<Longrightarrow> x \<in> set xs \<and> P x"
  by (induct xs) (auto split: if_splits)

lemma find_NoneD': "find P xs = None \<Longrightarrow> x \<in> set xs \<Longrightarrow> \<not> P x"
  by (induct xs) (auto split: if_splits)

lemma tscoh_undated:
  assumes coh: "tscoh R st" and und: "st i = None" and mem: "r \<in> set R"
  shows "fst (snd r) \<le> i \<or> i < fst r"
proof -
  obtain l h a b where r: "r = (l, h, a, b)" by (cases r)
  have "\<not> tscov R i" using tscoh_cov[OF coh, of i] und by simp
  hence "\<not> (l \<le> i \<and> i < h)" using mem r unfolding tscov_def by blast
  thus ?thesis using r by auto
qed

lemma ts_mlo_props:
  assumes coh: "tscoh R st" and und: "st i = None"
  shows "fst (ts_mlo R i t) \<le> i"
    "(st(i := Some t)) (fst (ts_mlo R i t)) = Some (snd (ts_mlo R i t))"
    "\<And>j. j < i \<Longrightarrow> fst (ts_mlo R i t) \<le> j \<longleftrightarrow> (\<exists>r \<in> set R. fst (snd r) = i \<and> fst r \<le> j)"
    "\<And>r. r \<in> set R \<Longrightarrow> fst (snd r) < i \<Longrightarrow> fst (snd r) < fst (ts_mlo R i t)"
proof -
  have all: "(fst (ts_mlo R i t) \<le> i) \<and>
    ((st(i := Some t)) (fst (ts_mlo R i t)) = Some (snd (ts_mlo R i t))) \<and>
    (\<forall>j < i. fst (ts_mlo R i t) \<le> j \<longleftrightarrow> (\<exists>r \<in> set R. fst (snd r) = i \<and> fst r \<le> j)) \<and>
    (\<forall>r \<in> set R. fst (snd r) < i \<longrightarrow> fst (snd r) < fst (ts_mlo R i t))"
  proof (cases "find (\<lambda>r. fst (snd r) = i) R")
    case None
    have nr: "fst (snd r) \<noteq> i" if "r \<in> set R" for r using find_NoneD'[OF None that] by simp
    have tm: "ts_mlo R i t = (i, t)" using None by (simp add: ts_mlo_def)
    show ?thesis using nr by (auto simp: tm)
  next
    case (Some r0)
    obtain l h a b where r0: "r0 = (l, h, a, b)" by (cases r0)
    have m: "r0 \<in> set R" "h = i" using find_SomeD'[OF Some] r0 by auto
    have run: "l < h" "st l = Some a" using tscoh_run[OF coh, of l h a b] m r0 by auto
    have li: "l \<noteq> i" using run m by simp
    have uniq: "r = r0" if "r \<in> set R" "fst (snd r) = i" for r
      using tscoh_gap[OF coh that(1) m(1)] tscoh_run'[OF coh that(1)] tscoh_run'[OF coh m(1)] that(2) m(2) r0
      by (cases "r = r0") auto
    have below: "fst (snd r) < l" if "r \<in> set R" "fst (snd r) < i" for r
    proof -
      have "r \<noteq> r0" using that(2) m(2) r0 by auto
      thus ?thesis using tscoh_gap[OF coh that(1) m(1)] tscoh_run'[OF coh that(1)] that(2) m(2) r0 by auto
    qed
    have tm: "ts_mlo R i t = (l, a)" using Some r0 by (simp add: ts_mlo_def)
    have c3: "\<forall>j < i. l \<le> j \<longleftrightarrow> (\<exists>r \<in> set R. fst (snd r) = i \<and> fst r \<le> j)"
    proof (intro allI impI iffI)
      fix j assume "j < i" "l \<le> j"
      thus "\<exists>r \<in> set R. fst (snd r) = i \<and> fst r \<le> j" using m r0 by (intro bexI[of _ r0]) auto
    next
      fix j assume "j < i" "\<exists>r \<in> set R. fst (snd r) = i \<and> fst r \<le> j"
      then obtain r where "r \<in> set R" "fst (snd r) = i" "fst r \<le> j" by blast
      thus "l \<le> j" using uniq r0 by fastforce
    qed
    show ?thesis unfolding tm using run li m c3 below by simp
  qed
  thus "fst (ts_mlo R i t) \<le> i"
    "(st(i := Some t)) (fst (ts_mlo R i t)) = Some (snd (ts_mlo R i t))"
    "\<And>j. j < i \<Longrightarrow> fst (ts_mlo R i t) \<le> j \<longleftrightarrow> (\<exists>r \<in> set R. fst (snd r) = i \<and> fst r \<le> j)"
    "\<And>r. r \<in> set R \<Longrightarrow> fst (snd r) < i \<Longrightarrow> fst (snd r) < fst (ts_mlo R i t)"
    by blast+
qed

lemma ts_mhi_props:
  assumes coh: "tscoh R st" and und: "st i = None"
  shows "i < fst (ts_mhi R i t)"
    "(st(i := Some t)) (fst (ts_mhi R i t) - 1) = Some (snd (ts_mhi R i t))"
    "\<And>j. i < j \<Longrightarrow> j < fst (ts_mhi R i t) \<longleftrightarrow> (\<exists>r \<in> set R. fst r = Suc i \<and> j < fst (snd r))"
    "\<And>r. r \<in> set R \<Longrightarrow> Suc i < fst r \<Longrightarrow> fst (ts_mhi R i t) < fst r"
proof -
  have all: "(i < fst (ts_mhi R i t)) \<and>
    ((st(i := Some t)) (fst (ts_mhi R i t) - 1) = Some (snd (ts_mhi R i t))) \<and>
    (\<forall>j. i < j \<longrightarrow> (j < fst (ts_mhi R i t) \<longleftrightarrow> (\<exists>r \<in> set R. fst r = Suc i \<and> j < fst (snd r)))) \<and>
    (\<forall>r \<in> set R. Suc i < fst r \<longrightarrow> fst (ts_mhi R i t) < fst r)"
  proof (cases "find (\<lambda>r. fst r = Suc i) R")
    case None
    have nr: "fst r \<noteq> Suc i" if "r \<in> set R" for r using find_NoneD'[OF None that] by simp
    have tm: "ts_mhi R i t = (Suc i, t)" using None by (simp add: ts_mhi_def)
    show ?thesis using nr by (auto simp: tm)
  next
    case (Some r0)
    obtain l h a b where r0: "r0 = (l, h, a, b)" by (cases r0)
    have m: "r0 \<in> set R" "l = Suc i" using find_SomeD'[OF Some] r0 by auto
    have run: "l < h" "st (h - 1) = Some b" using tscoh_run[OF coh, of l h a b] m r0 by auto
    have hi: "h - 1 \<noteq> i" using run m by simp
    have uniq: "r = r0" if "r \<in> set R" "fst r = Suc i" for r
      using tscoh_gap[OF coh that(1) m(1)] tscoh_run'[OF coh that(1)] tscoh_run'[OF coh m(1)] that(2) m(2) r0
      by (cases "r = r0") auto
    have above: "h < fst r" if "r \<in> set R" "Suc i < fst r" for r
    proof -
      have "r \<noteq> r0" using that(2) m(2) r0 by auto
      thus ?thesis using tscoh_gap[OF coh that(1) m(1)] tscoh_run'[OF coh that(1)] that(2) m(2) r0 by auto
    qed
    have tm: "ts_mhi R i t = (h, b)" using Some r0 by (simp add: ts_mhi_def)
    have c3: "\<forall>j. i < j \<longrightarrow> (j < h \<longleftrightarrow> (\<exists>r \<in> set R. fst r = Suc i \<and> j < fst (snd r)))"
    proof (intro allI impI iffI)
      fix j assume "i < j" "j < h"
      thus "\<exists>r \<in> set R. fst r = Suc i \<and> j < fst (snd r)" using m r0 by (intro bexI[of _ r0]) auto
    next
      fix j assume "i < j" "\<exists>r \<in> set R. fst r = Suc i \<and> j < fst (snd r)"
      then obtain r where "r \<in> set R" "fst r = Suc i" "j < fst (snd r)" by blast
      thus "j < h" using uniq r0 by fastforce
    qed
    show ?thesis unfolding tm using run hi m c3 above by auto
  qed
  thus "i < fst (ts_mhi R i t)"
    "(st(i := Some t)) (fst (ts_mhi R i t) - 1) = Some (snd (ts_mhi R i t))"
    "\<And>j. i < j \<Longrightarrow> j < fst (ts_mhi R i t) \<longleftrightarrow> (\<exists>r \<in> set R. fst r = Suc i \<and> j < fst (snd r))"
    "\<And>r. r \<in> set R \<Longrightarrow> Suc i < fst r \<Longrightarrow> fst (ts_mhi R i t) < fst r"
    by blast+
qed

lemma tsmono_le: "tsmono st \<Longrightarrow> st x = Some s \<Longrightarrow> st y = Some s' \<Longrightarrow> x \<le> y \<Longrightarrow> s \<le> s'"
  by (auto simp: tsmono_def)

theorem ts_ins_coh:
  assumes coh: "tscoh R st" and und: "st i = None" and mono: "tsmono (st(i := Some t))"
  shows "tscoh (ts_ins R i t) (st(i := Some t))"
proof -
  let ?st = "st(i := Some t)"
  let ?B = "filter (\<lambda>r. fst (snd r) < i) R" and ?A = "filter (\<lambda>r. Suc i < fst r) R"
  let ?lm = "fst (ts_mlo R i t)" and ?am = "snd (ts_mlo R i t)"
  let ?hm = "fst (ts_mhi R i t)" and ?bm = "snd (ts_mhi R i t)"
  let ?M = "(?lm, ?hm, ?am, ?bm)"
  note lo = ts_mlo_props[OF coh und, where t = t] and hi = ts_mhi_props[OF coh und, where t = t]
  have ins: "ts_ins R i t = ?B @ [?M] @ ?A" by (simp add: ts_ins_def)
  \<comment> \<open>endpoints of the kept runs are not @{term i}, so their stamps are unchanged\<close>
  have keepB: "?st (fst r) = Some (fst (snd (snd r))) \<and> ?st (fst (snd r) - 1) = Some (snd (snd (snd r))) \<and>
      fst r < fst (snd r)" if "r \<in> set ?B" for r
    using that tscoh_run'[OF coh, of r] by auto
  have keepA: "?st (fst r) = Some (fst (snd (snd r))) \<and> ?st (fst (snd r) - 1) = Some (snd (snd (snd r))) \<and>
      fst r < fst (snd r)" if "r \<in> set ?A" for r
    using that tscoh_run'[OF coh, of r] by auto
  have Mrun: "?lm < ?hm" using lo(1) hi(1) by simp
  have Mst: "?st ?lm = Some ?am" "?st (?hm - 1) = Some ?bm" using lo(2) hi(2) .
  \<comment> \<open>coverage\<close>
  have cov: "tscov (ts_ins R i t) j \<longleftrightarrow> (j = i \<or> tscov R j)" for j
  proof
    assume "tscov (ts_ins R i t) j"
    then obtain r where r: "r \<in> set (ts_ins R i t)" "fst r \<le> j" "j < fst (snd r)"
      unfolding tscov_def by (auto split: prod.splits)
    consider "r \<in> set ?B" | "r = ?M" | "r \<in> set ?A" using r(1) ins by auto
    thus "j = i \<or> tscov R j"
    proof cases
      case 1 thus ?thesis using r unfolding tscov_def by (intro disjI2 bexI[of _ r]) (auto split: prod.splits)
    next
      case 2
      consider "j < i" | "j = i" | "i < j" by linarith
      thus ?thesis
      proof cases
        case 1
        then obtain r' where "r' \<in> set R" "fst (snd r') = i" "fst r' \<le> j" using lo(3)[OF 1] r 2 by auto
        thus ?thesis using 1 unfolding tscov_def by (intro disjI2 bexI[of _ r']) (auto split: prod.splits)
      next
        case 2 thus ?thesis by simp
      next
        case 3
        then obtain r' where "r' \<in> set R" "fst r' = Suc i" "j < fst (snd r')" using hi(3)[OF 3] r 2 by auto
        thus ?thesis using 3 unfolding tscov_def by (intro disjI2 bexI[of _ r']) (auto split: prod.splits)
      qed
    next
      case 3 thus ?thesis using r unfolding tscov_def by (intro disjI2 bexI[of _ r]) (auto split: prod.splits)
    qed
  next
    assume "j = i \<or> tscov R j"
    thus "tscov (ts_ins R i t) j"
    proof
      assume "j = i"
      thus ?thesis using lo(1) hi(1) ins unfolding tscov_def by (intro bexI[of _ ?M]) auto
    next
      assume "tscov R j"
      then obtain r where r: "r \<in> set R" "fst r \<le> j" "j < fst (snd r)"
        unfolding tscov_def by (auto split: prod.splits)
      have part: "fst (snd r) < i \<or> fst (snd r) = i \<or> fst r = Suc i \<or> Suc i < fst r"
        using tscoh_undated[OF coh und r(1)] by linarith
      show ?thesis
      proof (cases "fst (snd r) < i \<or> Suc i < fst r")
        case True
        hence "r \<in> set (ts_ins R i t)" using r(1) ins by auto
        thus ?thesis using r unfolding tscov_def by (intro bexI[of _ r]) (auto split: prod.splits)
      next
        case False
        hence "fst (snd r) = i \<or> fst r = Suc i" using part by blast
        hence "?lm \<le> j \<and> j < ?hm"
        proof
          assume h: "fst (snd r) = i"
          have "j < i" using r h by simp
          thus ?thesis using lo(3)[of j] r h hi(1) by auto
        next
          assume l: "fst r = Suc i"
          have "i < j" using r l by simp
          thus ?thesis using hi(3)[of j] r l lo(1) by auto
        qed
        thus ?thesis using ins unfolding tscov_def by (intro bexI[of _ ?M]) auto
      qed
    qed
  qed
  \<comment> \<open>well-formedness: positions, then stamps from monotonicity\<close>
  have gapB: "fst (snd r) < ?lm" if "r \<in> set ?B" for r using that lo(4) by auto
  have gapA: "?hm < fst r" if "r \<in> set ?A" for r using that hi(4) by auto
  have sortedR: "sorted_wrt tsgap R" using coh by (simp add: tscoh_def tsw_def)
  have stamp: "b1 \<le> a2" if "?st (h1 - 1) = Some b1" "?st l2 = Some a2" "h1 \<le> l2" for h1 b1 l2 a2
    using tsmono_le[OF mono that(1,2)] that(3) by simp
  have gap_tsgap: "tsgap r1 r2" if "?st (fst (snd r1) - 1) = Some (snd (snd (snd r1)))"
      "?st (fst r2) = Some (fst (snd (snd r2)))" "fst (snd r1) < fst r2" for r1 r2
    using stamp[OF that(1,2)] that(3) by (auto simp: tsgap_def split: prod.splits)
  have tsw': "tsw (ts_ins R i t)"
    unfolding tsw_def ins
  proof (intro conjI ballI)
    fix r assume "r \<in> set (?B @ [?M] @ ?A)"
    then consider "r \<in> set ?B" | "r = ?M" | "r \<in> set ?A" by auto
    thus "tsrun r"
    proof cases
      case 1 thus ?thesis using keepB[OF 1] stamp[of "fst (snd r)" "snd (snd (snd r))" "fst r" "fst (snd (snd r))"]
        tsmono_le[OF mono, of "fst r" "fst (snd (snd r))" "fst (snd r) - 1" "snd (snd (snd r))"]
        by (auto simp: tsrun_def split: prod.splits)
    next
      case 2 thus ?thesis using Mrun tsmono_le[OF mono Mst(1) Mst(2)] by (simp add: tsrun_def)
    next
      case 3 thus ?thesis using keepA[OF 3]
        tsmono_le[OF mono, of "fst r" "fst (snd (snd r))" "fst (snd r) - 1" "snd (snd (snd r))"]
        by (auto simp: tsrun_def split: prod.splits)
    qed
  next
    show "sorted_wrt tsgap (?B @ [?M] @ ?A)"
      unfolding sorted_wrt_append
    proof (intro conjI ballI)
      show "sorted_wrt tsgap ?B" using sortedR by simp
      show "sorted_wrt tsgap ?A" using sortedR by simp
      show "sorted_wrt tsgap [?M]" by simp
    next
      fix x y assume "x \<in> set [?M]" "y \<in> set ?A"
      thus "tsgap x y" using gap_tsgap[of ?M y] Mst keepA gapA by simp
    next
      fix x y assume x: "x \<in> set ?B" and y: "y \<in> set ([?M] @ ?A)"
      from y consider "y = ?M" | "y \<in> set ?A" by auto
      thus "tsgap x y"
      proof cases
        case 1 thus ?thesis using gap_tsgap[of x ?M] keepB[OF x] Mst gapB[OF x] by simp
      next
        case 2
        have "fst (snd x) < fst y" using x 2 by auto
        thus ?thesis using gap_tsgap[of x y] keepB[OF x] keepA[OF 2] by simp
      qed
    qed
  qed
  have ends: "\<forall>(l, h, a, b) \<in> set (ts_ins R i t). ?st l = Some a \<and> ?st (h - 1) = Some b"
  proof
    fix r assume "r \<in> set (ts_ins R i t)"
    then consider "r \<in> set ?B" | "r = ?M" | "r \<in> set ?A" using ins by auto
    thus "case r of (l, h, a, b) \<Rightarrow> ?st l = Some a \<and> ?st (h - 1) = Some b"
    proof cases
      case 1 thus ?thesis using keepB[OF 1] by (auto split: prod.splits)
    next
      case 2 thus ?thesis using Mst by simp
    next
      case 3 thus ?thesis using keepA[OF 3] by (auto split: prod.splits)
    qed
  qed
  have covst: "\<forall>j. ?st j \<noteq> None \<longleftrightarrow> tscov (ts_ins R i t) j"
    using cov tscoh_cov[OF coh] by auto
  show ?thesis unfolding tscoh_def using tsw' covst ends by blast
qed

subsection \<open>The store against the input protocol\<close>

lemma tscoh_empty: "tscoh [] (\<lambda>_. None)"
  by (simp add: tscoh_def tsw_def tscov_def)

lemma p\<tau>_pempty: "p\<tau> pempty = (\<lambda>_. None)"
  by (simp add: p\<tau>.rep_eq pempty.rep_eq fun_eq_iff)

lemma tsmono_p\<tau>: "tsmono (p\<tau> \<pi>)"
  unfolding tsmono_def using p\<tau>_Some_mono by blast

text \<open>The store decides timestamp legality exactly.\<close>

lemma ts_valid_TS:
  assumes coh: "tscoh R (p\<tau> \<pi>)"
  shows "pvalid_pin (PTS i t) \<pi> \<longleftrightarrow> \<not> ts_dated R i \<and> ts_lo R i \<le> t \<and> enat t \<le> ts_hi R i"
proof (cases "p\<tau> \<pi> i = None")
  case True
  have "\<not> ts_dated R i" using tscoh_cov[OF coh, of i] True by (simp add: ts_dated_tscov)
  thus ?thesis using True ts_lo_plower[OF coh True] ts_hi_pupper[OF coh True] by simp
next
  case False
  have "ts_dated R i" using tscoh_cov[OF coh, of i] False by (simp add: ts_dated_tscov)
  thus ?thesis using False by simp
qed

theorem ts_pext_TS:
  assumes coh: "tscoh R (p\<tau> \<pi>)" and ext: "pext (PTS i t) \<pi> = Some \<pi>'"
  shows "tscoh (ts_ins R i t) (p\<tau> \<pi>')"
proof -
  have upd: "p\<tau> \<pi>' = (p\<tau> \<pi>)(i := Some t)"
    using pext_TS_facts(1)[OF ext] by (simp add: fun_eq_iff)
  have und: "p\<tau> \<pi> i = None" using pext_Some_valid[OF ext] by simp
  have mono: "tsmono ((p\<tau> \<pi>)(i := Some t))" using tsmono_p\<tau>[of \<pi>'] upd by simp
  show ?thesis using ts_ins_coh[OF coh und mono] upd by simp
qed

lemma ts_pext_Val: "pext (PVal p i v) \<pi> = Some \<pi>' \<Longrightarrow> p\<tau> \<pi>' = p\<tau> \<pi>"
  by (rule pext_Val_facts(2))

lemma ts_pext_Adv: "pext (PAdv A) \<pi> = Some \<pi>' \<Longrightarrow> p\<tau> \<pi>' = p\<tau> \<pi>"
  by (rule pext_Adv_facts(2))

end
