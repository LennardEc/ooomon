theory Export
  imports Payoff "HOL-Library.Code_Target_Nat" "HOL-Library.Multiset"
begin

section \<open>F6 at the equation level: stable mergesort as the code for sort_key\<close>

fun merge_key :: "('a \<Rightarrow> 'k::linorder) \<Rightarrow> 'a list \<Rightarrow> 'a list \<Rightarrow> 'a list" where
  "merge_key f [] ys = ys"
| "merge_key f xs [] = xs"
| "merge_key f (x # xs) (y # ys) =
     (if f x \<le> f y then x # merge_key f xs (y # ys)
      else y # merge_key f (x # xs) ys)"

fun msort_key :: "('a \<Rightarrow> 'k::linorder) \<Rightarrow> 'a list \<Rightarrow> 'a list" where
  "msort_key f [] = []"
| "msort_key f [x] = [x]"
| "msort_key f xs =
     merge_key f (msort_key f (take (length xs div 2) xs))
                 (msort_key f (drop (length xs div 2) xs))"

lemma mset_merge_key [simp]:
  "mset (merge_key f xs ys) = mset xs + mset ys"
  by (induction f xs ys rule: merge_key.induct) auto

lemma sorted_merge_key:
  "sorted (map f xs) \<Longrightarrow> sorted (map f ys) \<Longrightarrow> sorted (map f (merge_key f xs ys))"
  by (induction f xs ys rule: merge_key.induct)
     (auto simp: set_mset_mset[symmetric] mset_map[symmetric] simp del: set_mset_mset mset_map,
      auto dest: mset_eq_setD)

lemma merge_key_filter_stable:
  "sorted (map f xs) \<Longrightarrow>
   filter (\<lambda>y. f k = f y) (merge_key f xs ys)
     = filter (\<lambda>y. f k = f y) xs @ filter (\<lambda>y. f k = f y) ys"
proof (induction f xs ys rule: merge_key.induct)
  case (1 f ys) thus ?case by simp
next
  case (2 f xs) thus ?case by simp
next
  case (3 f x xs y ys)
  show ?case
  proof (cases "f x \<le> f y")
    case True
    thus ?thesis using 3 by auto
  next
    case False
    have fyx: "f y < f x" using False by simp
    have nofx: "f k = f y \<Longrightarrow> filter (\<lambda>z. f k = f z) (x # xs) = []"
    proof -
      assume ky: "f k = f y"
      have "\<forall>z \<in> set (x # xs). f y < f z"
        using fyx "3.prems" by (auto intro: less_le_trans)
      thus ?thesis using ky by (auto simp: filter_empty_conv)
    qed
    show ?thesis using False 3 nofx by auto
  qed
qed

lemma mset_msort_key: "mset (msort_key f xs) = mset xs"
proof (induction f xs rule: msort_key.induct)
  case (3 f x v va)
  let ?xs = "x # v # va"
  have "mset (msort_key f ?xs)
      = mset (msort_key f (take (length ?xs div 2) ?xs))
        + mset (msort_key f (drop (length ?xs div 2) ?xs))"
    by simp
  also have "\<dots> = mset (take (length ?xs div 2) ?xs) + mset (drop (length ?xs div 2) ?xs)"
    using 3 by simp
  also have "\<dots> = mset ?xs"
    by (metis append_take_drop_id mset_append)
  finally show ?case .
qed simp_all

lemma sorted_msort_key: "sorted (map f (msort_key f xs))"
proof (induction f xs rule: msort_key.induct)
  case (3 f x v va)
  thus ?case by (auto intro!: sorted_merge_key)
qed simp_all

lemma msort_key_stable:
  "filter (\<lambda>y. f k = f y) (msort_key f xs) = filter (\<lambda>y. f k = f y) xs"
proof (induction f xs rule: msort_key.induct)
  case (3 f x v va)
  let ?xs = "x # v # va"
  let ?l = "take (length ?xs div 2) ?xs" and ?r = "drop (length ?xs div 2) ?xs"
  have "filter (\<lambda>y. f k = f y) (msort_key f ?xs)
      = filter (\<lambda>y. f k = f y) (msort_key f ?l) @ filter (\<lambda>y. f k = f y) (msort_key f ?r)"
    by (simp only: msort_key.simps merge_key_filter_stable[OF sorted_msort_key])
  also have "\<dots> = filter (\<lambda>y. f k = f y) ?l @ filter (\<lambda>y. f k = f y) ?r"
    using 3 by simp
  also have "\<dots> = filter (\<lambda>y. f k = f y) ?xs"
    by (metis append_take_drop_id filter_append)
  finally show ?case .
qed simp_all

lemma sort_key_msort_key [code]:
  "sort_key f xs = msort_key f xs"
  by (rule properties_for_sort_key)
     (simp_all add: mset_msort_key sorted_msort_key msort_key_stable)

section \<open>F3 without touching the state type: a certified pointer walk over obs\<close>

text \<open>A piece is DEAD for time-point j if it can cover neither j nor any later
  time-point.  Dead pieces may be dropped from the front of the sequence without
  changing any @{const approximate_ts} query at or above j \<comment> \<open>unconditionally, for
  every list, because deadness is definitional, not an invariant.\<close>\<close>

fun obs_dead :: "nat \<Rightarrow> obs \<Rightarrow> bool" where
  "obs_dead j (Literal a _) = (a < j)"
| "obs_dead j (Interval _ _ b _) = (b < j)"
| "obs_dead j (InfInterval _ _) = False"

lemma obs_dead_not_inside: "obs_dead j ob \<Longrightarrow> j \<le> j' \<Longrightarrow> \<not> inside_tp j' ob"
  by (cases ob) auto

lemma obs_dead_mono: "obs_dead j ob \<Longrightarrow> j \<le> j' \<Longrightarrow> obs_dead j' ob"
  by (cases ob) auto

fun approx_walk :: "obs_seq \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<times> enat) list" where
  "approx_walk rest j 0 = []"
| "approx_walk rest j (Suc n) =
     (let r = dropWhile (obs_dead j) rest in
      to_ts_range (the (List.find (inside_tp j) r)) # approx_walk r (Suc j) n)"

lemma find_skip_dead:
  assumes "\<forall>ob \<in> set d. obs_dead j ob"
  shows "List.find (inside_tp j) (d @ r) = List.find (inside_tp j) r"
proof -
  have nd: "\<forall>ob \<in> set d. \<not> inside_tp j ob"
    using assms obs_dead_not_inside[OF _ order_refl] by blast
  thus ?thesis by (induction d) auto
qed

lemma approx_walk_eq:
  "\<forall>ob \<in> set d. obs_dead j ob \<Longrightarrow> obs = d @ rest \<Longrightarrow>
   approx_walk rest j n = map (\<lambda>k. approximate_ts k obs) [j ..< j + n]"
proof (induction n arbitrary: d rest j)
  case 0 thus ?case by simp
next
  case (Suc n)
  define r where "r = dropWhile (obs_dead j) rest"
  define d' where "d' = d @ takeWhile (obs_dead j) rest"
  have dead': "\<forall>ob \<in> set d'. obs_dead j ob"
    using Suc.prems(1) unfolding d'_def by (auto dest: set_takeWhileD)
  have split': "obs = d' @ r"
    using Suc.prems(2) unfolding d'_def r_def by simp
  have head: "to_ts_range (the (List.find (inside_tp j) r)) = approximate_ts j obs"
    unfolding approximate_ts_def split' find_skip_dead[OF dead'] ..
  have dead'': "\<forall>ob \<in> set d'. obs_dead (Suc j) ob"
    using dead' obs_dead_mono by auto
  have tail: "approx_walk r (Suc j) n = map (\<lambda>k. approximate_ts k obs) [Suc j ..< Suc j + n]"
    by (rule Suc.IH[OF dead'' split'])
  have upt: "[j ..< j + Suc n] = j # [Suc j ..< Suc j + n]"
    by (simp add: upt_conv_Cons)
  show ?case
    unfolding approx_walk.simps Let_def r_def[symmetric] head tail upt by simp
qed

lemma approx_walk_all:
  "approx_walk obs 0 n = map (\<lambda>k. approximate_ts k obs) [0 ..< n]"
  using approx_walk_eq[of "[]" 0 obs obs n] by simp

subsection \<open>Interval tests on prefetched boxes\<close>

definition box_fails :: "nat \<times> enat \<Rightarrow> nat \<times> enat \<Rightarrow> \<I> \<Rightarrow> bool" where
  "box_fails bi bj I = (case bi of (li, ui) \<Rightarrow> case bj of (lj, uj) \<Rightarrow>
     ui < enat li \<or> uj < enat lj \<or> ui - enat lj < enat (left I)
     \<or> (case uj of \<infinity> \<Rightarrow> False | enat u \<Rightarrow> right I < enat (li - u)))"

lemma tp_fails_box:
  "tp_fails I obs j i \<longleftrightarrow>
     (i = j \<and> \<not> mem 0 I) \<or> box_fails (approximate_ts i obs) (approximate_ts j obs) I"
  unfolding since_ok_def
proof -
  show "tp_fails I obs j i \<longleftrightarrow>
     (i = j \<and> \<not> mem 0 I) \<or> box_fails (approximate_ts i obs) (approximate_ts j obs) I"
    unfolding tp_fails_code box_fails_def
    by (cases "approximate_ts i obs"; cases "approximate_ts j obs") simp
qed

lemma list_all_zip_map:
  "list_all (\<lambda>(x, y). P x y) (zip xs (map f xs)) \<longleftrightarrow> (\<forall>x \<in> set xs. P x (f x))"
  by (induction xs) auto

subsection \<open>since_ok with one box pass\<close>

declare since_ok_code [code del]

lemma since_ok_code3 [code]:
  "since_ok dn obs I i \<longleftrightarrow>
     (covered (dn 1) i \<or> covered (dn 2) i) \<and>
     (let bi = approximate_ts i obs; li = fst bi in
      list_all (\<lambda>(j, bj).
         snd bj + right I < enat li \<or>
         (\<not> ((i = j \<and> \<not> mem 0 I) \<or> box_fails bi bj I) \<longrightarrow>
            covered (dn 2) j \<and> (\<forall>k \<in> set [Suc j ..< Suc i]. covered (dn 1) k)))
       (zip [0 ..< Suc i] (approx_walk obs 0 (Suc i))))"
proof -
  have walk: "approx_walk obs 0 (Suc i) = map (\<lambda>k. approximate_ts k obs) [0 ..< Suc i]"
    by (rule approx_walk_all)
  have per: "\<And>j. (snd (approximate_ts j obs) + right I < enat (fst (approximate_ts i obs)) \<or>
       (\<not> ((i = j \<and> \<not> mem 0 I) \<or> box_fails (approximate_ts i obs) (approximate_ts j obs) I) \<longrightarrow>
          covered (dn 2) j \<and> (\<forall>k \<in> set [Suc j ..< Suc i]. covered (dn 1) k)))
     \<longleftrightarrow> (snd (approximate_ts j obs) + right I < enat (fst (approximate_ts i obs)) \<or>
       (\<not> tp_fails I obs j i \<longrightarrow>
          covered (dn 2) j \<and> (\<forall>k \<in> set [Suc j ..< Suc i]. covered (dn 1) k)))"
    unfolding tp_fails_box by simp
  show ?thesis
    unfolding Let_def walk list_all_zip_map per
    using since_ok_code[of dn obs I i] by (simp add: Let_def)
qed

section \<open>F3 continued: the band scans through the pointer walk\<close>

text \<open>One ascending pass over the scanned span, walking the observation pieces in
  lockstep, returning the FIRST and LAST qualifying time-point.  Unconditionally
  equal to the two @{const List.find}s of the current band equations.\<close>

fun walk_scan :: "(nat \<Rightarrow> nat \<times> enat \<Rightarrow> bool) \<Rightarrow> obs_seq \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat option \<times> nat option" where
  "walk_scan P rest j 0 = (None, None)"
| "walk_scan P rest j (Suc n) =
     (let r = dropWhile (obs_dead j) rest;
          bx = to_ts_range (the (List.find (inside_tp j) r));
          lh = walk_scan P r (Suc j) n
      in (if P j bx then (Some j, (case snd lh of None \<Rightarrow> Some j | Some h \<Rightarrow> Some h))
          else lh))"

lemma find_snoc:
  "List.find P (xs @ [x]) =
     (case List.find P xs of None \<Rightarrow> (if P x then Some x else None) | Some y \<Rightarrow> Some y)"
  by (induction xs) auto

lemma walk_scan_eq:
  "\<forall>ob \<in> set d. obs_dead j ob \<Longrightarrow> obs = d @ rest \<Longrightarrow>
   walk_scan P rest j n =
     (List.find (\<lambda>k. P k (approximate_ts k obs)) [j ..< j + n],
      List.find (\<lambda>k. P k (approximate_ts k obs)) (rev [j ..< j + n]))"
proof (induction n arbitrary: d rest j)
  case 0 thus ?case by simp
next
  case (Suc n)
  define r where "r = dropWhile (obs_dead j) rest"
  define d' where "d' = d @ takeWhile (obs_dead j) rest"
  have dead': "\<forall>ob \<in> set d'. obs_dead j ob"
    using Suc.prems(1) unfolding d'_def by (auto dest: set_takeWhileD)
  have split': "obs = d' @ r"
    using Suc.prems(2) unfolding d'_def r_def by simp
  have head: "to_ts_range (the (List.find (inside_tp j) r)) = approximate_ts j obs"
    unfolding approximate_ts_def split' find_skip_dead[OF dead'] ..
  have dead'': "\<forall>ob \<in> set d'. obs_dead (Suc j) ob"
    using dead' obs_dead_mono by auto
  have tail: "walk_scan P r (Suc j) n =
     (List.find (\<lambda>k. P k (approximate_ts k obs)) [Suc j ..< Suc j + n],
      List.find (\<lambda>k. P k (approximate_ts k obs)) (rev [Suc j ..< Suc j + n]))"
    by (rule Suc.IH[OF dead'' split'])
  have upt: "[j ..< j + Suc n] = j # [Suc j ..< Suc j + n]"
    by (simp add: upt_conv_Cons)
  have uptr: "rev [j ..< j + Suc n] = rev [Suc j ..< Suc j + n] @ [j]"
    by (metis rev_eq_Cons_iff upt rev_rev_ident)
  show ?case
  proof (cases "P j (approximate_ts j obs)")
    case True
    have fwd: "List.find (\<lambda>k. P k (approximate_ts k obs)) [j ..< j + Suc n] = Some j"
      unfolding upt using True by simp
    have bwd: "List.find (\<lambda>k. P k (approximate_ts k obs)) (rev [j ..< j + Suc n])
      = (case List.find (\<lambda>k. P k (approximate_ts k obs)) (rev [Suc j ..< Suc j + n]) of
           None \<Rightarrow> Some j | Some h \<Rightarrow> Some h)"
      unfolding uptr find_snoc using True by (simp split: option.splits)
    show ?thesis
      unfolding walk_scan.simps Let_def r_def[symmetric] head tail fwd bwd
      using True by (auto split: option.splits)
  next
    case False
    have fwd: "List.find (\<lambda>k. P k (approximate_ts k obs)) [j ..< j + Suc n]
      = List.find (\<lambda>k. P k (approximate_ts k obs)) [Suc j ..< Suc j + n]"
      unfolding upt using False by simp
    have bwd: "List.find (\<lambda>k. P k (approximate_ts k obs)) (rev [j ..< j + Suc n])
      = List.find (\<lambda>k. P k (approximate_ts k obs)) (rev [Suc j ..< Suc j + n])"
      unfolding uptr find_snoc using False by (simp split: option.splits)
    show ?thesis
      unfolding walk_scan.simps Let_def r_def[symmetric] head tail fwd bwd
      using False by simp
  qed
qed

lemma walk_scan_all:
  "walk_scan P obs j n =
     (List.find (\<lambda>k. P k (approximate_ts k obs)) [j ..< j + n],
      List.find (\<lambda>k. P k (approximate_ts k obs)) (rev [j ..< j + n]))"
  using walk_scan_eq[of "[]" j obs obs P n] by simp

subsection \<open>The qualification test on prefetched boxes\<close>

definition tq_bx :: "\<I> \<Rightarrow> nat \<Rightarrow> nat \<times> enat \<Rightarrow> nat \<Rightarrow> nat \<times> enat \<Rightarrow> bool" where
  "tq_bx I jw bw i bi \<longleftrightarrow> (i = jw \<and> mem 0 I) \<or>
     ((left I = 0 \<or> snd bw + enat (left I) \<le> enat (fst bi)) \<and>
      snd bi \<le> enat (fst bw) + right I)"

lemma tq_bx_eq:
  "tq_bx I jw (approximate_ts jw obs) i (approximate_ts i obs) = tp_qualifies I obs jw i"
  unfolding tq_bx_def tp_qualifies_def by simp

definition tq_bx_fut :: "\<I> \<Rightarrow> nat \<Rightarrow> nat \<times> enat \<Rightarrow> nat \<Rightarrow> nat \<times> enat \<Rightarrow> bool" where
  "tq_bx_fut I jw bw i bi \<longleftrightarrow> (jw = i \<and> mem 0 I) \<or>
     ((left I = 0 \<or> snd bi + enat (left I) \<le> enat (fst bw)) \<and>
      snd bw \<le> enat (fst bi) + right I)"

lemma tq_bx_fut_eq:
  "tq_bx_fut I jw (approximate_ts jw obs) i (approximate_ts i obs) = tp_qualifies I obs i jw"
  unfolding tq_bx_fut_def tp_qualifies_def by simp

subsection \<open>The bands through the walk\<close>

declare qual_band_code [code del]

lemma qual_band_code4 [code]:
  "qual_band I obs j r = (case r of Ranges.Empty \<Rightarrow> Ranges.Empty
     | Ranges.Range a b \<Rightarrow>
        (let bw = approximate_ts j obs in
         case walk_scan (tq_bx I j bw) obs (max a j) (Suc b - max a j) of
           (None, _) \<Rightarrow> Ranges.Empty
         | (Some lo, hi) \<Rightarrow> Ranges.Range lo (the hi)))"
proof (cases r)
  case Empty thus ?thesis by (simp add: qual_band_def)
next
  case (Range a b)
  have P: "(\<lambda>k. tq_bx I j (approximate_ts j obs) k (approximate_ts k obs))
         = (\<lambda>i. tp_qualifies I obs j i)"
    by (rule ext) (rule tq_bx_eq)
  show ?thesis
  proof (cases "max a j \<le> b")
    case True
    have n: "max a j + (Suc b - max a j) = Suc b" using True by simp
    show ?thesis
      unfolding Range qual_band_code Ranges.case Let_def
        walk_scan_all n P
      by (auto split: option.splits)
  next
    case False
    have n: "Suc b - max a j = 0"
      using False by (auto simp: Suc_le_eq not_le less_max_iff_disj)
    have e: "[max a j ..< Suc b] = []"
      using False by (auto simp: upt_eq_Nil_conv Suc_le_eq not_le less_max_iff_disj)
    show ?thesis
      unfolding Range qual_band_code Ranges.case Let_def n e
      by (simp add: walk_scan_all)
  qed
qed

declare qual_band_fut_code [code del]

lemma qual_band_fut_code4 [code]:
  "qual_band_fut I obs j r = (case r of Ranges.Empty \<Rightarrow> Ranges.Empty
     | Ranges.Range a b \<Rightarrow>
        (let bw = approximate_ts j obs in
         case walk_scan (tq_bx_fut I j bw) obs a (Suc (min b j) - a) of
           (None, _) \<Rightarrow> Ranges.Empty
         | (Some lo, hi) \<Rightarrow> Ranges.Range lo (the hi)))"
proof (cases r)
  case Empty thus ?thesis by (simp add: qual_band_fut_def)
next
  case (Range a b)
  have P: "(\<lambda>k. tq_bx_fut I j (approximate_ts j obs) k (approximate_ts k obs))
         = (\<lambda>i. tp_qualifies I obs i j)"
    by (rule ext) (rule tq_bx_fut_eq)
  show ?thesis
  proof (cases "a \<le> min b j")
    case True
    have n: "a + (Suc (min b j) - a) = Suc (min b j)" using True by (auto simp: min_def)
    show ?thesis
      unfolding Range qual_band_fut_code Ranges.case Let_def
        walk_scan_all n P
      by (auto split: option.splits)
  next
    case False
    have n: "Suc (min b j) - a = 0"
      using False by (auto simp: Suc_le_eq not_le min_def)
    have e: "[a ..< Suc (min b j)] = []"
      using False by (auto simp: upt_eq_Nil_conv Suc_le_eq not_le min_def)
    show ?thesis
      unfolding Range qual_band_fut_code Ranges.case Let_def n e
      by (simp add: walk_scan_all)
  qed
qed

section \<open>F6 fast paths: already-sorted and strictly-descending inputs\<close>

fun strict_desc :: "('a \<Rightarrow> 'k::linorder) \<Rightarrow> 'a list \<Rightarrow> bool" where
  "strict_desc f [] = True"
| "strict_desc f [x] = True"
| "strict_desc f (x # y # zs) = (f y < f x \<and> strict_desc f (y # zs))"

lemma strict_desc_sorted_rev: "strict_desc f xs \<Longrightarrow> sorted (map f (rev xs))"
  by (induction f xs rule: strict_desc.induct) (auto simp: sorted_append less_imp_le)

lemma strict_desc_below:
  "strict_desc f (x # xs) \<Longrightarrow> \<forall>z \<in> set xs. f z < f x"
proof (induction xs arbitrary: x)
  case Nil thus ?case by simp
next
  case (Cons y ys)
  have 1: "f y < f x" and 2: "strict_desc f (y # ys)" using Cons.prems by auto
  have "\<forall>z \<in> set ys. f z < f y" using Cons.IH[OF 2] .
  thus ?case using 1 by (auto intro: less_trans)
qed

lemma strict_desc_filter_key:
  "strict_desc f xs \<Longrightarrow> length (filter (\<lambda>y. f k = f y) xs) \<le> 1"
proof (induction f xs rule: strict_desc.induct)
  case (3 f x y zs)
  have hd: "\<forall>z \<in> set (y # zs). f z < f x"
    using strict_desc_below[OF "3.prems"] .
  show ?case
  proof (cases "f k = f x")
    case True
    hence "filter (\<lambda>w. f k = f w) (y # zs) = []"
      using hd by (auto simp: filter_empty_conv)
    thus ?thesis using True by simp
  next
    case False thus ?thesis using 3 by simp
  qed
qed simp_all

lemma filter_rev_short: "length (filter P xs) \<le> 1 \<Longrightarrow> filter P (rev xs) = filter P xs"
proof (induction xs)
  case (Cons x xs)
  show ?case
  proof (cases "P x")
    case True
    hence "filter P xs = []" using Cons.prems by (auto simp: filter_empty_conv)
    thus ?thesis using True by (simp add: filter_empty_conv)
  next
    case False thus ?thesis using Cons by simp
  qed
qed simp

declare sort_key_msort_key [code del]

lemma sort_key_fast [code]:
  "sort_key f xs =
     (if sorted (map f xs) then xs
      else if strict_desc f xs then rev xs
      else msort_key f xs)"
proof (cases "sorted (map f xs)")
  case True
  have "sort_key f xs = xs"
    by (rule properties_for_sort_key) (simp_all add: True)
  thus ?thesis using True by simp
next
  case ns: False
  show ?thesis
  proof (cases "strict_desc f xs")
    case True
    have "sort_key f xs = rev xs"
    proof (rule properties_for_sort_key)
      show "mset (rev xs) = mset xs" by simp
    next
      fix k assume "k \<in> set (rev xs)"
      show "filter (\<lambda>y. f k = f y) (rev xs) = filter (\<lambda>y. f k = f y) xs"
        by (rule filter_rev_short[OF strict_desc_filter_key[OF True]])
    next
      show "sorted (map f (rev xs))" by (rule strict_desc_sorted_rev[OF True])
    qed
    thus ?thesis using ns True by simp
  next
    case False
    thus ?thesis using ns by (simp add: sort_key_msort_key)
  qed
qed

section \<open>The future window in one walk\<close>

text \<open>A profile of the exported monitor on the Nokia case study put most of the time of every
  future policy in \<^const>\<open>newly_until\<close>, through \<^const>\<open>until_set\<close> and
  \<^const>\<open>until_ok\<close>: a membership test on a carrier list for every covered query, a
  linear \<^const>\<open>List.find\<close> over the observation sequence for every box, and the inner
  prefix quantifier recomputed for every candidate.  The equations below replace them by one
  walk, each proved equal to the equation it replaces.  The one invariant they use is the
  typedef invariant of \<^typ>\<open>tpset\<close>: the carrier list is sorted.\<close>

subsection \<open>Membership on the sorted carrier, walked\<close>

definition mem_head :: "nat \<Rightarrow> nat list \<Rightarrow> bool" where
  "mem_head j ys = (case ys of [] \<Rightarrow> False | y # _ \<Rightarrow> y = j)"

lemma sorted_mem_head:
  "sorted xs \<Longrightarrow> j \<in> set xs \<longleftrightarrow> mem_head j (dropWhile (\<lambda>x. x < j) xs)"
proof (induction xs)
  case Nil
  show ?case by (simp add: mem_head_def)
next
  case (Cons x xs)
  have sx: "sorted xs" and hx: "\<forall>y \<in> set xs. x \<le> y" using Cons.prems by simp_all
  show ?case
  proof (cases "x < j")
    case True
    have "j \<in> set (x # xs) \<longleftrightarrow> j \<in> set xs" using True by auto
    thus ?thesis using Cons.IH[OF sx] True by simp
  next
    case False
    have "j \<in> set (x # xs) \<longleftrightarrow> x = j" using False hx by auto
    thus ?thesis using False by (simp add: mem_head_def)
  qed
qed

lemma mem_dropWhile_less:
  "(j :: nat) \<le> k \<Longrightarrow> k \<in> set (dropWhile (\<lambda>x. x < j) xs) \<longleftrightarrow> k \<in> set xs"
proof (induction xs)
  case Nil thus ?case by simp
next
  case (Cons x xs)
  show ?case
  proof (cases "x < j")
    case True
    hence "k \<noteq> x" using Cons.prems by linarith
    thus ?thesis using Cons True by simp
  next
    case False thus ?thesis by simp
  qed
qed

lemma walk_carrier_step:
  assumes "\<forall>k \<ge> j. k \<in> set c \<longleftrightarrow> k \<in> S"
  shows "\<forall>k \<ge> Suc j. k \<in> set (dropWhile (\<lambda>x. x < j) c) \<longleftrightarrow> k \<in> S"
proof (intro allI impI)
  fix k assume "Suc j \<le> k"
  hence jk: "j \<le> k" by simp
  show "k \<in> set (dropWhile (\<lambda>x. x < j) c) \<longleftrightarrow> k \<in> S"
    unfolding mem_dropWhile_less[OF jk] using assms jk by blast
qed

subsection \<open>until_ok\<close>

lemma ball_upt_shift:
  "(\<forall>j' \<in> set [Suc j ..< m]. Q j' \<longrightarrow> R j' \<and> (acc \<and> P j) \<and> (\<forall>k \<in> set [Suc j ..< j']. P k))
   \<longleftrightarrow> (\<forall>j' \<in> set [Suc j ..< m]. Q j' \<longrightarrow> R j' \<and> acc \<and> (\<forall>k \<in> set [j ..< j']. P k))"
proof -
  have split: "\<And>j'. j' \<in> set [Suc j ..< m] \<Longrightarrow>
      (\<forall>k \<in> set [j ..< j']. P k) \<longleftrightarrow> P j \<and> (\<forall>k \<in> set [Suc j ..< j']. P k)"
  proof -
    fix j' assume "j' \<in> set [Suc j ..< m]"
    hence "[j ..< j'] = j # [Suc j ..< j']" by (simp add: upt_conv_Cons)
    thus "(\<forall>k \<in> set [j ..< j']. P k) \<longleftrightarrow> P j \<and> (\<forall>k \<in> set [Suc j ..< j']. P k)"
      by simp
  qed
  show ?thesis using split by blast
qed

text \<open>One ascending pass over \<open>[j, j + n)\<close>: the observation pieces and both carriers are
  walked in lockstep, and the prefix quantifier over \<open>[i, j)\<close> is a running
  conjunction.\<close>

fun until_walk :: "\<I> \<Rightarrow> nat \<Rightarrow> nat \<times> enat \<Rightarrow> obs_seq \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> bool
    \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "until_walk I i bi rest ca cb acc j 0 = True"
| "until_walk I i bi rest ca cb acc j (Suc n) =
     (let r = dropWhile (obs_dead j) rest;
          bj = to_ts_range (the (List.find (inside_tp j) r));
          e1 = dropWhile (\<lambda>x. x < j) ca;
          e2 = dropWhile (\<lambda>x. x < j) cb
      in ((j = i \<and> \<not> mem 0 I) \<or> box_fails bj bi I \<or> (mem_head j e2 \<and> acc)) \<and>
         until_walk I i bi r e1 e2 (acc \<and> mem_head j e1) (Suc j) n)"

lemma until_walk_eq:
  assumes "\<forall>ob \<in> set d. obs_dead j ob" and "obs = d @ rest"
      and "sorted ca" and "sorted cb"
      and "\<forall>k \<ge> j. k \<in> set ca \<longleftrightarrow> k \<in> Sa" and "\<forall>k \<ge> j. k \<in> set cb \<longleftrightarrow> k \<in> Sb"
  shows "until_walk I i bi rest ca cb acc j n \<longleftrightarrow>
     (\<forall>j' \<in> set [j ..< j + n].
        \<not> ((j' = i \<and> \<not> mem 0 I) \<or> box_fails (approximate_ts j' obs) bi I) \<longrightarrow>
          j' \<in> Sb \<and> acc \<and> (\<forall>k \<in> set [j ..< j']. k \<in> Sa))"
  using assms
proof (induction n arbitrary: d rest ca cb acc j)
  case 0 thus ?case by simp
next
  case (Suc n)
  define r where "r = dropWhile (obs_dead j) rest"
  define d' where "d' = d @ takeWhile (obs_dead j) rest"
  define e1 where "e1 = dropWhile (\<lambda>x. x < j) ca"
  define e2 where "e2 = dropWhile (\<lambda>x. x < j) cb"
  have dead': "\<forall>ob \<in> set d'. obs_dead j ob"
    using Suc.prems(1) unfolding d'_def by (auto dest: set_takeWhileD)
  have split': "obs = d' @ r"
    using Suc.prems(2) unfolding d'_def r_def by simp
  have head: "to_ts_range (the (List.find (inside_tp j) r)) = approximate_ts j obs"
    unfolding approximate_ts_def split' find_skip_dead[OF dead'] ..
  have dead'': "\<forall>ob \<in> set d'. obs_dead (Suc j) ob"
    using dead' obs_dead_mono by auto
  have m1: "mem_head j e1 \<longleftrightarrow> j \<in> Sa"
    using sorted_mem_head[OF Suc.prems(3), of j] Suc.prems(5) unfolding e1_def by auto
  have m2: "mem_head j e2 \<longleftrightarrow> j \<in> Sb"
    using sorted_mem_head[OF Suc.prems(4), of j] Suc.prems(6) unfolding e2_def by auto
  have se1: "sorted e1" unfolding e1_def by (rule sorted_dropWhile[OF Suc.prems(3)])
  have se2: "sorted e2" unfolding e2_def by (rule sorted_dropWhile[OF Suc.prems(4)])
  have i1: "\<forall>k \<ge> Suc j. k \<in> set e1 \<longleftrightarrow> k \<in> Sa"
    unfolding e1_def by (rule walk_carrier_step[OF Suc.prems(5)])
  have i2: "\<forall>k \<ge> Suc j. k \<in> set e2 \<longleftrightarrow> k \<in> Sb"
    unfolding e2_def by (rule walk_carrier_step[OF Suc.prems(6)])
  have tail: "until_walk I i bi r e1 e2 (acc \<and> j \<in> Sa) (Suc j) n \<longleftrightarrow>
     (\<forall>j' \<in> set [Suc j ..< Suc j + n].
        \<not> ((j' = i \<and> \<not> mem 0 I) \<or> box_fails (approximate_ts j' obs) bi I) \<longrightarrow>
          j' \<in> Sb \<and> (acc \<and> j \<in> Sa) \<and> (\<forall>k \<in> set [Suc j ..< j']. k \<in> Sa))"
    by (rule Suc.IH[OF dead'' split' se1 se2 i1 i2])
  have upt: "[j ..< j + Suc n] = j # [Suc j ..< Suc j + n]"
    by (simp add: upt_conv_Cons)
  have rest_eq: "(\<forall>j' \<in> set [Suc j ..< Suc j + n].
        F j' \<longrightarrow> j' \<in> Sb \<and> (acc \<and> j \<in> Sa) \<and> (\<forall>k \<in> set [Suc j ..< j']. k \<in> Sa))
     \<longleftrightarrow> (\<forall>j' \<in> set [Suc j ..< Suc j + n].
        F j' \<longrightarrow> j' \<in> Sb \<and> acc \<and> (\<forall>k \<in> set [j ..< j']. k \<in> Sa))" for F
    by (rule ball_upt_shift)
  show ?case
    unfolding until_walk.simps Let_def r_def[symmetric] e1_def[symmetric] e2_def[symmetric]
      head m1 m2 tail upt rest_eq
    by auto
qed

declare until_ok_code [code del]

lemma until_ok_code5 [code]:
  "until_ok dn obs I i =
     (let J0 = Suc (fold max (map obs_end obs) i);
          bi = approximate_ts i obs
      in if box_fails (approximate_ts J0 obs) bi I
         then (covered (dn 1) i \<or> covered (dn 2) i) \<and>
              until_walk I i bi obs (Rep_tpset (dn 1)) (Rep_tpset (dn 2)) True i (J0 - i)
         else False)"
proof -
  define J0 where "J0 = Suc (fold max (map obs_end obs) i)"
  have iJ0: "i < J0" unfolding J0_def by (rule seed_below_horizon)
  have tf: "tp_fails I obs i J0 \<longleftrightarrow> box_fails (approximate_ts J0 obs) (approximate_ts i obs) I"
    using tp_fails_box[of I obs i J0] iJ0 by simp
  have s1: "sorted (Rep_tpset (dn 1))" using Rep_tpset[of "dn 1"] by simp
  have s2: "sorted (Rep_tpset (dn 2))" using Rep_tpset[of "dn 2"] by simp
  have c1: "\<forall>k \<ge> i. k \<in> set (Rep_tpset (dn 1)) \<longleftrightarrow> k \<in> set_of (dn 1)"
    by (simp add: set_of.rep_eq)
  have c2: "\<forall>k \<ge> i. k \<in> set (Rep_tpset (dn 2)) \<longleftrightarrow> k \<in> set_of (dn 2)"
    by (simp add: set_of.rep_eq)
  have e: "i + (J0 - i) = J0" using iJ0 by simp
  have tfj: "\<And>j. tp_fails I obs i j \<longleftrightarrow>
      (j = i \<and> \<not> mem 0 I) \<or> box_fails (approximate_ts j obs) (approximate_ts i obs) I"
    by (rule tp_fails_box)
  have walk: "until_walk I i (approximate_ts i obs) obs (Rep_tpset (dn 1)) (Rep_tpset (dn 2)) True i
                (J0 - i) \<longleftrightarrow>
     (\<forall>j \<in> set [i ..< J0]. \<not> tp_fails I obs i j \<longrightarrow>
        covered (dn 2) j \<and> (\<forall>k \<in> set [i ..< j]. covered (dn 1) k))"
    using until_walk_eq[where d = "[]" and j = i and obs = obs and rest = obs
        and ca = "Rep_tpset (dn 1)" and cb = "Rep_tpset (dn 2)"
        and Sa = "set_of (dn 1)" and Sb = "set_of (dn 2)" and I = I and i = i
        and bi = "approximate_ts i obs" and acc = True and n = "J0 - i", OF _ _ s1 s2 c1 c2]
    unfolding e tfj covered_def by simp
  show ?thesis
    unfolding until_ok_code Let_def J0_def[symmetric] tf walk ..
qed

text \<open>The delta as one filter over the new pool, as for \<^const>\<open>newly_since\<close>: a decided
  anchor is covered (\<open>until_set_subset\<close>), so the set difference is a conjunction.\<close>

lemma newly_until_code [code]:
  "newly_until dn obs dn' obs' I =
     Set.filter (\<lambda>i. until_ok dn' obs' I i \<and> \<not> until_ok dn obs I i)
       (set_of (dn' 1) \<union> set_of (dn' 2))"
  using until_set_subset[of dn' obs' I]
  unfolding newly_until_def until_set_def by auto

subsection \<open>wm_until_op\<close>

text \<open>The least-witness scan of \<^const>\<open>wm_until_op\<close> tested every candidate against every
  \<open>l < m_in\<close>, with a \<^const>\<open>List.find\<close> over the observation sequence per box.  The
  quantifier over \<open>l\<close> does not depend on the candidate: it is one maximum, computed by one
  walk, and the candidates are scanned by a second walk that stops at the first witness.\<close>

fun walk_find :: "(nat \<Rightarrow> nat \<times> enat \<Rightarrow> bool) \<Rightarrow> obs_seq \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat option" where
  "walk_find P rest j 0 = None"
| "walk_find P rest j (Suc n) =
     (let r = dropWhile (obs_dead j) rest;
          bx = to_ts_range (the (List.find (inside_tp j) r))
      in if P j bx then Some j else walk_find P r (Suc j) n)"

lemma walk_find_eq:
  "\<forall>ob \<in> set d. obs_dead j ob \<Longrightarrow> obs = d @ rest \<Longrightarrow>
   walk_find P rest j n = List.find (\<lambda>k. P k (approximate_ts k obs)) [j ..< j + n]"
proof (induction n arbitrary: d rest j)
  case 0 thus ?case by simp
next
  case (Suc n)
  define r where "r = dropWhile (obs_dead j) rest"
  define d' where "d' = d @ takeWhile (obs_dead j) rest"
  have dead': "\<forall>ob \<in> set d'. obs_dead j ob"
    using Suc.prems(1) unfolding d'_def by (auto dest: set_takeWhileD)
  have split': "obs = d' @ r"
    using Suc.prems(2) unfolding d'_def r_def by simp
  have head: "to_ts_range (the (List.find (inside_tp j) r)) = approximate_ts j obs"
    unfolding approximate_ts_def split' find_skip_dead[OF dead'] ..
  have dead'': "\<forall>ob \<in> set d'. obs_dead (Suc j) ob"
    using dead' obs_dead_mono by auto
  have tail: "walk_find P r (Suc j) n
      = List.find (\<lambda>k. P k (approximate_ts k obs)) [Suc j ..< Suc j + n]"
    by (rule Suc.IH[OF dead'' split'])
  have upt: "[j ..< j + Suc n] = j # [Suc j ..< Suc j + n]"
    by (simp add: upt_conv_Cons)
  show ?case
    unfolding walk_find.simps Let_def r_def[symmetric] head tail upt by simp
qed

lemma walk_find_all:
  "walk_find P obs j n = List.find (\<lambda>k. P k (approximate_ts k obs)) [j ..< j + n]"
  using walk_find_eq[of "[]" j obs obs P n] by simp

lemma enat_fold_max_le:
  "enat (fold max xs (0::nat)) \<le> X \<longleftrightarrow> (\<forall>x \<in> set xs. enat x \<le> X)"
proof (cases X)
  case (enat n)
  thus ?thesis using fold_max_le_iff[of xs 0 n] by simp
next
  case infinity
  thus ?thesis by simp
qed

declare wm_until_op_code [code del]

lemma wm_until_op_code5 [code]:
  "wm_until_op I obs m_in =
     (if m_in = 0 then 0
      else let m = fold max (map fst (approx_walk obs 0 m_in)) 0
      in case walk_find (\<lambda>i bx. enat m \<le> snd bx + right I) obs 0
                (Suc (Suc (fold max (map obs_end obs) 0))) of
           Some i \<Rightarrow> i
         | None \<Rightarrow> Code.abort (STR ''wm_until_op: no witness below the horizon'')
                     (\<lambda>_. wm_until_op I obs m_in))"
proof -
  define B where "B = Suc (Suc (fold max (map obs_end obs) 0))"
  define Po where "Po = (\<lambda>i. \<forall>l \<in> set [0 ..< m_in].
     enat (fst (approximate_ts l obs)) \<le> snd (approximate_ts i obs) + right I)"
  have old: "wm_until_op I obs m_in =
     (case List.find Po [0 ..< B] of
        Some i \<Rightarrow> i
      | None \<Rightarrow> Code.abort (STR ''wm_until_op: no witness below the horizon'')
                  (\<lambda>_. wm_until_op I obs m_in))"
    unfolding Po_def B_def by (rule wm_until_op_code)
  show ?thesis
  proof (cases "m_in = 0")
    case True
    have u: "[0 ..< B] = 0 # [Suc 0 ..< B]" unfolding B_def by (rule upt_conv_Cons) simp
    have f0: "List.find Po [0 ..< B] = Some 0" unfolding u Po_def using True by simp
    have w0: "wm_until_op I obs m_in = 0"
      by (rule trans[OF old]) (simp add: f0)
    from True w0 show ?thesis by simp
  next
    case False
    define m where "m = fold max (map fst (approx_walk obs 0 m_in)) 0"
    have PP: "Po = (\<lambda>i. enat m \<le> snd (approximate_ts i obs) + right I)"
    proof (rule ext)
      fix i
      show "Po i \<longleftrightarrow> enat m \<le> snd (approximate_ts i obs) + right I"
        unfolding Po_def m_def enat_fold_max_le approx_walk_all by simp
    qed
    have F: "List.find Po [0 ..< B]
        = walk_find (\<lambda>i bx. enat m \<le> snd bx + right I) obs 0 B"
      unfolding PP walk_find_all by simp
    have new: "(if m_in = 0 then 0
      else let m = fold max (map fst (approx_walk obs 0 m_in)) 0
      in case walk_find (\<lambda>i bx. enat m \<le> snd bx + right I) obs 0
                (Suc (Suc (fold max (map obs_end obs) 0))) of
           Some i \<Rightarrow> i
         | None \<Rightarrow> Code.abort (STR ''wm_until_op: no witness below the horizon'')
                     (\<lambda>_. wm_until_op I obs m_in))
      = (case walk_find (\<lambda>i bx. enat m \<le> snd bx + right I) obs 0 B of
           Some i \<Rightarrow> i
         | None \<Rightarrow> Code.abort (STR ''wm_until_op: no witness below the horizon'')
                     (\<lambda>_. wm_until_op I obs m_in))"
      using False unfolding Let_def m_def[symmetric] B_def[symmetric] by simp
    show ?thesis
      unfolding new by (rule trans[OF old]) (simp only: F)
  qed
qed

section \<open>Runs and holes on sorted lists\<close>

text \<open>The length of the run \<open>k - 1, k - 2, \<dots>\<close> at the front of a descending list,
  duplicates skipped.  A quantifier over an interval that ends at \<open>k\<close> is a comparison
  with this one number.\<close>

fun run_len :: "nat \<Rightarrow> nat list \<Rightarrow> nat" where
  "run_len k [] = 0"
| "run_len k (x # xs) =
     (if Suc x = k then Suc (run_len x xs) else if x = k then run_len k xs else 0)"

lemma run_len_iff:
  assumes "sorted (rev d)" and "\<forall>x \<in> set d. x \<le> k"
  shows "(\<forall>j. n < j \<and> j < k \<longrightarrow> j \<in> set d) \<longleftrightarrow> k \<le> Suc (n + run_len k d)"
  using assms
proof (induction d arbitrary: k)
  case Nil
  have "(\<forall>j. n < j \<and> j < k \<longrightarrow> False) \<longleftrightarrow> k \<le> Suc n"
  proof
    assume L: "\<forall>j. n < j \<and> j < k \<longrightarrow> False"
    show "k \<le> Suc n"
    proof (rule ccontr)
      assume "\<not> k \<le> Suc n"
      hence "n < Suc n \<and> Suc n < k" by simp
      thus False using L by blast
    qed
  next
    assume "k \<le> Suc n"
    thus "\<forall>j. n < j \<and> j < k \<longrightarrow> False" by auto
  qed
  thus ?case by simp
next
  case (Cons x xs)
  have sxs: "sorted (rev xs)" and below: "\<forall>y \<in> set xs. y \<le> x"
    using Cons.prems(1) by (auto simp: sorted_append)
  have xk: "x \<le> k" using Cons.prems(2) by simp
  show ?case
  proof (cases "Suc x = k")
    case True
    have ih: "(\<forall>j. n < j \<and> j < x \<longrightarrow> j \<in> set xs) \<longleftrightarrow> x \<le> Suc (n + run_len x xs)"
      using Cons.IH[OF sxs below] .
    have L: "(\<forall>j. n < j \<and> j < k \<longrightarrow> j \<in> set (x # xs)) \<longleftrightarrow> (\<forall>j. n < j \<and> j < x \<longrightarrow> j \<in> set xs)"
    proof
      assume L: "\<forall>j. n < j \<and> j < k \<longrightarrow> j \<in> set (x # xs)"
      show "\<forall>j. n < j \<and> j < x \<longrightarrow> j \<in> set xs"
      proof (intro allI impI)
        fix j assume j: "n < j \<and> j < x"
        hence "j \<in> set (x # xs)" using L True by auto
        thus "j \<in> set xs" using j by auto
      qed
    next
      assume R: "\<forall>j. n < j \<and> j < x \<longrightarrow> j \<in> set xs"
      show "\<forall>j. n < j \<and> j < k \<longrightarrow> j \<in> set (x # xs)"
      proof (intro allI impI)
        fix j assume j: "n < j \<and> j < k"
        show "j \<in> set (x # xs)"
        proof (cases "j = x")
          case True thus ?thesis by simp
        next
          case False
          hence "j < x" using j \<open>Suc x = k\<close> by auto
          thus ?thesis using R j by auto
        qed
      qed
    qed
    have k: "k = Suc x" using True by simp
    show ?thesis using L ih unfolding k by simp
  next
    case F1: False
    show ?thesis
    proof (cases "x = k")
      case True
      have bk: "\<forall>y \<in> set xs. y \<le> k" using below True by simp
      have ih: "(\<forall>j. n < j \<and> j < k \<longrightarrow> j \<in> set xs) \<longleftrightarrow> k \<le> Suc (n + run_len k xs)"
        using Cons.IH[OF sxs bk] .
      have L: "(\<forall>j. n < j \<and> j < k \<longrightarrow> j \<in> set (x # xs)) \<longleftrightarrow>
          (\<forall>j. n < j \<and> j < k \<longrightarrow> j \<in> set xs)"
        using True by auto
      show ?thesis using L ih F1 True by simp
    next
      case False
      have xk': "Suc x < k" using xk F1 False by arith
      have notin: "k - 1 \<notin> set (x # xs)"
      proof
        assume "k - 1 \<in> set (x # xs)"
        hence "k - 1 \<le> x" using below by auto
        thus False using xk' by arith
      qed
      have L: "(\<forall>j. n < j \<and> j < k \<longrightarrow> j \<in> set (x # xs)) \<longleftrightarrow> k \<le> Suc n"
      proof
        assume L: "\<forall>j. n < j \<and> j < k \<longrightarrow> j \<in> set (x # xs)"
        show "k \<le> Suc n"
        proof (rule ccontr)
          assume "\<not> k \<le> Suc n"
          hence "n < k - 1 \<and> k - 1 < k" by simp
          hence "k - 1 \<in> set (x # xs)" using L by blast
          thus False using notin by simp
        qed
      next
        assume "k \<le> Suc n"
        thus "\<forall>j. n < j \<and> j < k \<longrightarrow> j \<in> set (x # xs)" by auto
      qed
      show ?thesis using L F1 False by simp
    qed
  qed
qed

subsection \<open>clean_up_pseq_fut_pos and get_pseq\<close>

text \<open>The cleaner kept \<open>n\<close> when every point strictly between \<open>n\<close> and the frontier is in
  the list, which it tested by membership for every \<open>n\<close> and every point.  That is one
  comparison with the run below the frontier.\<close>

declare clean_up_pseq_fut_pos_code [code del]

lemma clean_up_pseq_fut_pos_code5 [code]:
  "clean_up_pseq_fut_pos f_tp pseq =
     (let c = run_len f_tp (filter (\<lambda>n. n < f_tp) (rev (sort pseq)))
      in filter (\<lambda>n. f_tp \<le> Suc (n + c)) pseq)"
proof -
  define d where "d = filter (\<lambda>n. n < f_tp) (rev (sort pseq))"
  have sd: "sorted (rev d)" unfolding d_def by (simp add: rev_filter sorted_wrt_filter)
  have bd: "\<forall>x \<in> set d. x \<le> f_tp" unfolding d_def by auto
  have md: "\<And>j. j < f_tp \<Longrightarrow> j \<in> set d \<longleftrightarrow> j \<in> set pseq" unfolding d_def by auto
  have per: "\<And>n. (f_tp \<le> n \<or> (\<forall>k. n < k \<and> k < f_tp \<longrightarrow> k \<in> set pseq))
               \<longleftrightarrow> f_tp \<le> Suc (n + run_len f_tp d)"
  proof -
    fix n
    have "(\<forall>k. n < k \<and> k < f_tp \<longrightarrow> k \<in> set pseq) \<longleftrightarrow> (\<forall>k. n < k \<and> k < f_tp \<longrightarrow> k \<in> set d)"
      using md by auto
    also have "\<dots> \<longleftrightarrow> f_tp \<le> Suc (n + run_len f_tp d)"
      by (rule run_len_iff[OF sd bd])
    finally show "(f_tp \<le> n \<or> (\<forall>k. n < k \<and> k < f_tp \<longrightarrow> k \<in> set pseq))
               \<longleftrightarrow> f_tp \<le> Suc (n + run_len f_tp d)"
      by auto
  qed
  show ?thesis
    unfolding clean_up_pseq_fut_pos_def Let_def d_def[symmetric] per ..
qed

text \<open>\<^const>\<open>get_pseq\<close> uses only the length of the run that \<^const>\<open>collect_seq\<close> builds
  with \<open>acc @ [x]\<close>; the run is counted instead.\<close>

fun count_seq :: "Temporal \<Rightarrow> tp \<Rightarrow> tp list \<Rightarrow> (tp \<Rightarrow> tp \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> nat" where
  "count_seq mode tp [] cmp n = n"
| "count_seq mode tp (x # xs) cmp n =
     (if cmp tp x
      then count_seq mode (if mode = Temporal.Past then tp + 1 else tp - 1) xs cmp (Suc n)
      else n)"

lemma length_collect_seq:
  "length (collect_seq mode tp xs cmp acc) = count_seq mode tp xs cmp (length acc)"
  by (induction xs arbitrary: tp acc) simp_all

lemma get_pseq_code [code]:
  "get_pseq mode tp sequences =
    (if mode = Temporal.Past
     then Ranges.Range tp
            (tp + count_seq mode tp (filter (\<lambda>i. i > tp) (sort sequences)) (\<lambda>i x. i + 1 = x) 0)
     else Ranges.Range
            (tp - count_seq mode tp (filter (\<lambda>i. i < tp) (rev (sort sequences)))
                    (\<lambda>i x. i - 1 = x) 0)
            tp)"
  unfolding get_pseq_def Let_def length_collect_seq by simp

subsection \<open>tps_top and tps_holes\<close>

text \<open>Both went through \<^const>\<open>set_of\<close>, which builds a fresh set from the carrier on every
  call, and \<^const>\<open>tps_holes\<close> did so once per candidate.  On the sorted carrier the top is
  a fold and the holes are one merge walk.\<close>

lemma tps_top_code [code]: "tps_top t = fold max (Rep_tpset t) 0"
proof -
  have F: "fold max (Rep_tpset t) 0 = Max (set (0 # Rep_tpset t))"
    by (rule Max.set_eq_fold[symmetric])
  show ?thesis
  proof (cases "set_of t = {}")
    case True
    hence "Rep_tpset t = []" by (simp add: set_of.rep_eq)
    thus ?thesis unfolding tps_top_def using True by simp
  next
    case False
    have ne: "set (Rep_tpset t) \<noteq> {}" using False by (simp add: set_of.rep_eq)
    have "Max (set (0 # Rep_tpset t)) = max 0 (Max (set (Rep_tpset t)))"
      using ne by (simp add: Max_insert)
    also have "\<dots> = Max (set_of t)" by (simp add: set_of.rep_eq)
    finally have M: "Max (set (0 # Rep_tpset t)) = Max (set_of t)" .
    show ?thesis unfolding tps_top_def F M using False by simp
  qed
qed

fun holes_walk :: "nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list" where
  "holes_walk xs k 0 = []"
| "holes_walk xs k (Suc n) =
     (let ys = dropWhile (\<lambda>x. x < k) xs
      in if mem_head k ys then holes_walk ys (Suc k) n else k # holes_walk ys (Suc k) n)"

lemma holes_walk_eq:
  assumes "sorted xs" and "\<forall>j \<ge> k. j \<in> set xs \<longleftrightarrow> j \<in> S"
  shows "holes_walk xs k n = filter (\<lambda>j. j \<notin> S) [k ..< k + n]"
  using assms
proof (induction n arbitrary: xs k)
  case 0 thus ?case by simp
next
  case (Suc n)
  define ys where "ys = dropWhile (\<lambda>x. x < k) xs"
  have m: "mem_head k ys \<longleftrightarrow> k \<in> S"
    using sorted_mem_head[OF Suc.prems(1), of k] Suc.prems(2) unfolding ys_def by auto
  have sy: "sorted ys" unfolding ys_def by (rule sorted_dropWhile[OF Suc.prems(1)])
  have iy: "\<forall>j \<ge> Suc k. j \<in> set ys \<longleftrightarrow> j \<in> S"
    unfolding ys_def by (rule walk_carrier_step[OF Suc.prems(2)])
  have tail: "holes_walk ys (Suc k) n = filter (\<lambda>j. j \<notin> S) [Suc k ..< Suc k + n]"
    by (rule Suc.IH[OF sy iy])
  have upt: "[k ..< k + Suc n] = k # [Suc k ..< Suc k + n]" by (simp add: upt_conv_Cons)
  show ?case
    unfolding holes_walk.simps Let_def ys_def[symmetric] m tail upt by simp
qed

lemma tps_holes_code [code]:
  "tps_holes t = holes_walk (Rep_tpset t) 0 (Suc (tps_top t))"
proof -
  have s: "sorted (Rep_tpset t)" using Rep_tpset[of t] by simp
  have c: "\<forall>j \<ge> 0. j \<in> set (Rep_tpset t) \<longleftrightarrow> j \<in> set_of t" by (simp add: set_of.rep_eq)
  show ?thesis
    unfolding tps_holes_def using holes_walk_eq[OF s c, of "Suc (tps_top t)"] by simp
qed

section \<open>since_ok in one walk\<close>

text \<open>\<^const>\<open>since_ok\<close> still tested the suffix \<open>(j, i]\<close> by membership for every
  \<open>j\<close>.  The suffix property holds exactly from the last hole of the first channel at or
  below the anchor on, which is one run length; the second channel is walked along its
  sorted carrier in lockstep with the boxes.\<close>

fun since_walk :: "\<I> \<Rightarrow> nat \<Rightarrow> nat \<times> enat \<Rightarrow> nat \<Rightarrow> obs_seq \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "since_walk I i bi c rest cb j 0 = True"
| "since_walk I i bi c rest cb j (Suc n) =
     (let r = dropWhile (obs_dead j) rest;
          bj = to_ts_range (the (List.find (inside_tp j) r));
          e2 = dropWhile (\<lambda>x. x < j) cb
      in (snd bj + right I < enat (fst bi) \<or> (i = j \<and> \<not> mem 0 I) \<or> box_fails bi bj I \<or>
          (mem_head j e2 \<and> i \<le> j + c)) \<and>
         since_walk I i bi c r e2 (Suc j) n)"

lemma since_walk_eq:
  assumes "\<forall>ob \<in> set d. obs_dead j ob" and "obs = d @ rest"
      and "sorted cb" and "\<forall>k \<ge> j. k \<in> set cb \<longleftrightarrow> k \<in> Sb"
  shows "since_walk I i bi c rest cb j n \<longleftrightarrow>
     (\<forall>j' \<in> set [j ..< j + n].
        snd (approximate_ts j' obs) + right I < enat (fst bi) \<or>
        (\<not> ((i = j' \<and> \<not> mem 0 I) \<or> box_fails bi (approximate_ts j' obs) I) \<longrightarrow>
           j' \<in> Sb \<and> i \<le> j' + c))"
  using assms
proof (induction n arbitrary: d rest cb j)
  case 0 thus ?case by simp
next
  case (Suc n)
  define r where "r = dropWhile (obs_dead j) rest"
  define d' where "d' = d @ takeWhile (obs_dead j) rest"
  define e2 where "e2 = dropWhile (\<lambda>x. x < j) cb"
  have dead': "\<forall>ob \<in> set d'. obs_dead j ob"
    using Suc.prems(1) unfolding d'_def by (auto dest: set_takeWhileD)
  have split': "obs = d' @ r"
    using Suc.prems(2) unfolding d'_def r_def by simp
  have head: "to_ts_range (the (List.find (inside_tp j) r)) = approximate_ts j obs"
    unfolding approximate_ts_def split' find_skip_dead[OF dead'] ..
  have dead'': "\<forall>ob \<in> set d'. obs_dead (Suc j) ob"
    using dead' obs_dead_mono by auto
  have m2: "mem_head j e2 \<longleftrightarrow> j \<in> Sb"
    using sorted_mem_head[OF Suc.prems(3), of j] Suc.prems(4) unfolding e2_def by auto
  have se2: "sorted e2" unfolding e2_def by (rule sorted_dropWhile[OF Suc.prems(3)])
  have i2: "\<forall>k \<ge> Suc j. k \<in> set e2 \<longleftrightarrow> k \<in> Sb"
    unfolding e2_def by (rule walk_carrier_step[OF Suc.prems(4)])
  have tail: "since_walk I i bi c r e2 (Suc j) n \<longleftrightarrow>
     (\<forall>j' \<in> set [Suc j ..< Suc j + n].
        snd (approximate_ts j' obs) + right I < enat (fst bi) \<or>
        (\<not> ((i = j' \<and> \<not> mem 0 I) \<or> box_fails bi (approximate_ts j' obs) I) \<longrightarrow>
           j' \<in> Sb \<and> i \<le> j' + c))"
    by (rule Suc.IH[OF dead'' split' se2 i2])
  have upt: "[j ..< j + Suc n] = j # [Suc j ..< Suc j + n]"
    by (simp add: upt_conv_Cons)
  show ?case
    unfolding since_walk.simps Let_def r_def[symmetric] e2_def[symmetric] head m2 tail upt
    by auto
qed

declare since_ok_code3 [code del]

lemma since_ok_code5 [code]:
  "since_ok dn obs I i \<longleftrightarrow>
     (covered (dn 1) i \<or> covered (dn 2) i) \<and>
     (let bi = approximate_ts i obs;
          c = run_len (Suc i) (rev (filter (\<lambda>x. x \<le> i) (Rep_tpset (dn 1))))
      in since_walk I i bi c obs (Rep_tpset (dn 2)) 0 (Suc i))"
proof -
  define c where "c = run_len (Suc i) (rev (filter (\<lambda>x. x \<le> i) (Rep_tpset (dn 1))))"
  have s1: "sorted (Rep_tpset (dn 1))" using Rep_tpset[of "dn 1"] by simp
  have s2: "sorted (Rep_tpset (dn 2))" using Rep_tpset[of "dn 2"] by simp
  have sd: "sorted (rev (rev (filter (\<lambda>x. x \<le> i) (Rep_tpset (dn 1)))))"
    using s1 by (simp add: sorted_wrt_filter)
  have bd: "\<forall>x \<in> set (rev (filter (\<lambda>x. x \<le> i) (Rep_tpset (dn 1)))). x \<le> Suc i" by auto
  have suffix: "\<And>j. (\<forall>k \<in> set [Suc j ..< Suc i]. k \<in> set_of (dn 1)) \<longleftrightarrow> i \<le> j + c"
  proof -
    fix j
    have "(\<forall>k \<in> set [Suc j ..< Suc i]. k \<in> set_of (dn 1))
        \<longleftrightarrow> (\<forall>k. j < k \<and> k < Suc i \<longrightarrow> k \<in> set (rev (filter (\<lambda>x. x \<le> i) (Rep_tpset (dn 1)))))"
    proof -
      have r: "\<And>k. k \<in> set [Suc j ..< Suc i] \<longleftrightarrow> j < k \<and> k < Suc i" by auto
      have m: "\<And>k. k < Suc i \<Longrightarrow>
          k \<in> set_of (dn 1) \<longleftrightarrow> k \<in> set (rev (filter (\<lambda>x. x \<le> i) (Rep_tpset (dn 1))))"
        by (auto simp: set_of.rep_eq)
      show ?thesis using r m by blast
    qed
    also have "\<dots> \<longleftrightarrow> Suc i \<le> Suc (j + c)"
      unfolding c_def by (rule run_len_iff[OF sd bd])
    finally show "(\<forall>k \<in> set [Suc j ..< Suc i]. k \<in> set_of (dn 1)) \<longleftrightarrow> i \<le> j + c" by simp
  qed
  have c2: "\<forall>k \<ge> 0. k \<in> set (Rep_tpset (dn 2)) \<longleftrightarrow> k \<in> set_of (dn 2)"
    by (simp add: set_of.rep_eq)
  have walk: "since_walk I i (approximate_ts i obs) c obs (Rep_tpset (dn 2)) 0 (Suc i) \<longleftrightarrow>
      list_all (\<lambda>(j, bj). snd bj + right I < enat (fst (approximate_ts i obs)) \<or>
         (\<not> ((i = j \<and> \<not> mem 0 I) \<or> box_fails (approximate_ts i obs) bj I) \<longrightarrow>
            covered (dn 2) j \<and> (\<forall>k \<in> set [Suc j ..< Suc i]. covered (dn 1) k)))
       (zip [0 ..< Suc i] (approx_walk obs 0 (Suc i)))"
    using since_walk_eq[where d = "[]" and j = 0 and obs = obs and rest = obs
        and cb = "Rep_tpset (dn 2)" and Sb = "set_of (dn 2)" and I = I and i = i
        and bi = "approximate_ts i obs" and c = c and n = "Suc i", OF _ _ s2 c2]
    unfolding approx_walk_all list_all_zip_map covered_def suffix by simp
  show ?thesis
    unfolding since_ok_code3 Let_def c_def[symmetric] walk ..
qed

section \<open>Buffer cleaning as one closure\<close>

text \<open>Both cleaners folded one point update per cleared time-point into the buffer function,
  so every later lookup walked through all of them.  Each is one update.\<close>

lemma clean_up_buffer_code [code]:
  "clean_up_buffer buf frontier = (\<lambda>k. if k < frontier then None else buf k)"
proof (rule ext)
  fix k
  show "clean_up_buffer buf frontier k = (if k < frontier then None else buf k)"
  proof (cases "k < frontier")
    case True
    thus ?thesis by simp
  next
    case False
    show ?thesis
    proof (cases "buf k")
      case None thus ?thesis using False by simp
    next
      case (Some a) thus ?thesis using False by simp
    qed
  qed
qed

lemma buf_clear_range_apply:
  "buf_clear_range k lo hi bufs k' j =
     (if k' = k \<and> lo \<le> j \<and> j < hi then None else bufs k' j)"
proof (induction hi)
  case 0 thus ?case by (simp add: buf_clear_range_def)
next
  case (Suc h)
  show ?case
  proof (cases "lo \<le> h")
    case True
    have u: "buf_clear_range k lo (Suc h) bufs = buf_clear k h (buf_clear_range k lo h bufs)"
      using True by (simp add: buf_clear_range_def)
    show ?thesis unfolding u using Suc.IH True by (auto simp: buf_clear_def)
  next
    case False
    have u: "buf_clear_range k lo (Suc h) bufs = bufs"
      using False by (simp add: buf_clear_range_def)
    show ?thesis unfolding u using False by auto
  qed
qed

lemma buf_clear_range_code [code]:
  "buf_clear_range k lo hi bufs = bufs(k := (\<lambda>j. if lo \<le> j \<and> j < hi then None else bufs k j))"
  by (rule ext, rule ext) (simp add: buf_clear_range_apply)

section \<open>Code export of the out-of-order reference monitor\<close>

text \<open>The interface a frontend needs: \<^const>\<open>wf_tra\<close> to gate policies,
  \<^const>\<open>fv_tra\<close> for the column order of emitted tuples, \<^const>\<open>build\<close> to
  compile a policy into an operator, \<^const>\<open>step\<close> to feed one token and collect the
  outputs, \<^const>\<open>steps\<close> for batch runs, \<^const>\<open>interval\<close> and \<^const>\<open>enat\<close>
  to assemble windows, the datatype constructors to assemble policies and tokens, and the
  integer conversions of the target mapping.  The pattern is Monitor\_Code of the
  MFODL entry, which VeriMon's frontend consumes.\<close>

text \<open>Executability smoke tests: the well-formedness gate runs, and accepts the two
  witness formulas.\<close>

lemma wf_gate_phiA: "wf_tra (phiA (STR ''p'') (STR ''q''))"
  by eval

lemma wf_gate_phiC: "wf_tra (phiC (STR ''p'') (STR ''q''))"
  by eval

export_code build step steps wf_tra fv_tra checking OCaml?

export_code
  (* conversions of the target mapping *)
  nat_of_integer integer_of_nat
  (* window assembly *)
  enat interval
  (* event data *)
  EInt EFloat EString
  (* terms *)
  Formula.Var Formula.Const
  (* policy constructors *)
  tra.Pred Equality FilterEq ExtendEq Exists tra.Union Join AntiJoin
  Prev Next Since Until NegSince NegUntil
  (* tokens and outputs *)
  pVal pTS pCmp oVal oCmp
  (* the monitor *)
  wf_tra fv_tra build step steps
  in OCaml module_name OOOMon file_prefix "ooomon"

end
