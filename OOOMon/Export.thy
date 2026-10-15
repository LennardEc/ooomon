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

subsection \<open>get_pseq\<close>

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

subsection \<open>tps_top\<close>

text \<open>\<^const>\<open>tps_top\<close> went through \<^const>\<open>set_of\<close>, which builds a fresh set from the
  carrier on every call.  On the sorted carrier the top is a fold.\<close>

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
      using ne by simp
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
    using s1 by simp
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

section \<open>The closed-pair liveness in one sweep\<close>

text \<open>The settlement-based clean-up asks \<^const>\<open>live_pt\<close> of every stored alpha time-point
  and \<^const>\<open>keep_wit\<close> of every stored witness, per key, at every step.  The equations of
  \<^const>\<open>live_pt_l\<close> and \<^const>\<open>keep_wit_l\<close> answer one query by testing all pairs below the
  bound, building the three sets anew for every pair, and the operators rebuilt the stored set of
  the key for every settled time-point.  The equations below answer all queries of a key from two
  sets computed once: one sweep over the time-points below the bound finds, for every time-point
  \<open>i\<close>, the farthest \<open>j\<close> with \<open>pair_open j i\<close>, walking away from \<open>i\<close> and
  keeping the chain conditions as running flags; the live points and the kept witnesses follow by
  one more pass each.  A walk stops at the first breaker and at the first pair whose interval test
  fails for being too far apart, which then fails for every farther pair, and no walk starts where
  every pair is closed or too far from the first time-point not settled for both children.  That
  needs the boxes of the observations to grow with the time-point below the bound, and the
  equations check it at run time, with every box covered.  When the check fails, or for a query
  above the bound, the previous equations answer.\<close>

datatype tpi = TPI (tpi_k: nat) (tpi_box: "nat \<times> enat") (tpi_s1: bool) (tpi_s2: bool) (tpi_bk: bool)

definition tpi_of :: "obs_seq \<Rightarrow> nat set \<Rightarrow> nat set \<Rightarrow> nat set \<Rightarrow> nat \<Rightarrow> tpi" where
  "tpi_of obs S1 S2 Bk k = TPI k (approximate_ts k obs) (k \<in> S1) (k \<in> S2) (k \<in> Bk)"

definition far_bx :: "\<I> \<Rightarrow> nat \<times> enat \<Rightarrow> nat \<times> enat \<Rightarrow> bool" where
  "far_bx I be bl \<longleftrightarrow> (case snd be of \<infinity> \<Rightarrow> False | enat u \<Rightarrow> right I < enat (fst bl - u))"

definition cand_bx :: "\<I> \<Rightarrow> tpi \<Rightarrow> tpi \<Rightarrow> bool" where
  "cand_bx I e l \<longleftrightarrow> \<not> ((tpi_k e = tpi_k l \<and> \<not> mem 0 I) \<or> box_fails (tpi_box l) (tpi_box e) I)"

definition far_a :: "bool \<Rightarrow> \<I> \<Rightarrow> tpi \<Rightarrow> tpi \<Rightarrow> bool" where
  "far_a lat I a r = (if lat then far_bx I (tpi_box r) (tpi_box a) else far_bx I (tpi_box a) (tpi_box r))"

definition cand_a :: "bool \<Rightarrow> \<I> \<Rightarrow> tpi \<Rightarrow> tpi \<Rightarrow> bool" where
  "cand_a lat I a r = (if lat then cand_bx I r a else cand_bx I a r)"

fun ext_scan :: "bool \<Rightarrow> \<I> \<Rightarrow> tpi \<Rightarrow> tpi list \<Rightarrow> bool \<Rightarrow> nat option \<Rightarrow> nat option" where
  "ext_scan lat I a [] c best = best"
| "ext_scan lat I a (r # rs) c best =
     (if far_a lat I a r then best
      else let best' = (if cand_a lat I a r \<and> (\<not> c \<or> \<not> tpi_s2 r \<or> \<not> (tpi_s1 a \<or> tpi_s2 a))
                        then Some (tpi_k r) else best)
           in if tpi_bk r then best' else ext_scan lat I a rs (c \<and> tpi_s1 r) best')"

definition box_le :: "nat \<times> enat \<Rightarrow> nat \<times> enat \<Rightarrow> bool" where
  "box_le b b' \<longleftrightarrow> fst b \<le> fst b' \<and> snd b \<le> snd b'"

definition mono_upto :: "obs_seq \<Rightarrow> nat \<Rightarrow> bool" where
  "mono_upto obs N \<longleftrightarrow>
     (\<forall>k k'. k \<le> k' \<longrightarrow> k' < N \<longrightarrow> box_le (approximate_ts k obs) (approximate_ts k' obs))"

lemma cand_bx_tpi_of:
  "cand_bx I (tpi_of obs S1 S2 Bk j) (tpi_of obs S1 S2' Bk' i) \<longleftrightarrow> \<not> tp_fails I obs j i"
  unfolding cand_bx_def tpi_of_def tp_fails_box[of I obs j i] by auto

lemma far_bx_tp_fails:
  "far_bx I (approximate_ts j obs) (approximate_ts i obs) \<Longrightarrow> tp_fails I obs j i"
  unfolding tp_fails_box[of I obs j i] far_bx_def box_fails_def
  by (auto split: prod.splits enat.splits)

lemma far_bx_mono:
  assumes mono: "mono_upto obs N" and x: "x' \<le> x" "x < N" and y: "y \<le> y'" "y' < N"
      and far: "far_bx I (approximate_ts x obs) (approximate_ts y obs)"
  shows "far_bx I (approximate_ts x' obs) (approximate_ts y' obs)"
proof -
  have bxx: "box_le (approximate_ts x' obs) (approximate_ts x obs)"
    and byy: "box_le (approximate_ts y obs) (approximate_ts y' obs)"
    using mono x y unfolding mono_upto_def by auto
  obtain u where u: "snd (approximate_ts x obs) = enat u" and ru: "right I < enat (fst (approximate_ts y obs) - u)"
    using far unfolding far_bx_def by (auto split: enat.splits)
  obtain u' where u': "snd (approximate_ts x' obs) = enat u'" and uu: "u' \<le> u"
    using bxx u unfolding box_le_def by (cases "snd (approximate_ts x' obs)") auto
  have "fst (approximate_ts y obs) - u \<le> fst (approximate_ts y' obs) - u'"
    using byy uu unfolding box_le_def by auto
  hence "right I < enat (fst (approximate_ts y' obs) - u')"
    using ru by (meson enat_ord_simps(1) le_less_trans not_le order.strict_trans1)
  thus ?thesis unfolding far_bx_def u' by simp
qed

lemma tpi_of_sel [simp]:
  "tpi_k (tpi_of obs S1 S2 Bk k) = k"
  "tpi_box (tpi_of obs S1 S2 Bk k) = approximate_ts k obs"
  "tpi_s1 (tpi_of obs S1 S2 Bk k) = (k \<in> S1)"
  "tpi_s2 (tpi_of obs S1 S2 Bk k) = (k \<in> S2)"
  "tpi_bk (tpi_of obs S1 S2 Bk k) = (k \<in> Bk)"
  unfolding tpi_of_def by simp_all

lemma pair_open_past_iff:
  "pair_open Temporal.Past I obs S1 S2 Bk j i \<longleftrightarrow>
     j \<le> i \<and> \<not> tp_fails I obs j i \<and> {j<..i} \<inter> Bk = {} \<and>
     \<not> (j \<in> S2 \<and> {j<..i} \<subseteq> S1 \<and> i \<in> S1 \<union> S2)"
  unfolding pair_open_def pair_cand_def pair_chain_def pair_closed_def by simp

lemma pair_open_fut_iff:
  "pair_open Temporal.Future I obs S1 S2 Bk j i \<longleftrightarrow>
     i \<le> j \<and> \<not> tp_fails I obs i j \<and> {i..<j} \<inter> Bk = {} \<and>
     \<not> (j \<in> S2 \<and> {i..<j} \<subseteq> S1 \<and> i \<in> S1 \<union> S2)"
  unfolding pair_open_def pair_cand_def pair_chain_def pair_closed_def by simp

lemma ext_scan_past:
  assumes mono: "mono_upto obs N" and iN: "i < N"
  shows "k \<le> Suc i \<Longrightarrow> (c \<longleftrightarrow> {k..i} \<subseteq> S1) \<Longrightarrow> {k..i} \<inter> Bk = {} \<Longrightarrow>
    ext_scan True I (tpi_of obs S1 S2 Bk i) (map (tpi_of obs S1 S2 Bk) (rev [0..<k])) c best =
     (if \<exists>j < k. pair_open Temporal.Past I obs S1 S2 Bk j i
      then Some (Min {j. pair_open Temporal.Past I obs S1 S2 Bk j i}) else best)"
proof (induction k arbitrary: c best)
  case 0
  show ?case by simp
next
  case (Suc k)
  let ?op = "\<lambda>j. pair_open Temporal.Past I obs S1 S2 Bk j i"
  have ki: "k \<le> i" using Suc.prems(1) by simp
  have fin: "finite {j. ?op j}"
    by (rule finite_subset[of _ "{..i}"]) (auto simp: pair_open_past_iff)
  have ch: "{k<..i} = {Suc k..i}" by auto
  have opk: "?op k \<longleftrightarrow> \<not> tp_fails I obs k i \<and> \<not> (k \<in> S2 \<and> c \<and> i \<in> S1 \<union> S2)"
    using ki Suc.prems(2,3) unfolding pair_open_past_iff ch by auto
  have ins: "{k..i} = insert k {Suc k..i}" using ki by auto
  show ?case
  proof (cases "far_bx I (approximate_ts k obs) (approximate_ts i obs)")
    case True
    have none: "\<not> ?op j" if "j < Suc k" for j
    proof -
      have "far_bx I (approximate_ts j obs) (approximate_ts i obs)"
        by (rule far_bx_mono[OF mono _ _ order_refl iN True]) (use that ki iN in auto)
      thus ?thesis using far_bx_tp_fails pair_open_past_iff by blast
    qed
    hence E: "(\<exists>j < Suc k. ?op j) = False" by blast
    show ?thesis unfolding E using True by (simp add: far_a_def)
  next
    case nf: False
    define best' where "best' = (if ?op k then Some k else best)"
    have cond: "(cand_a True I (tpi_of obs S1 S2 Bk i) (tpi_of obs S1 S2 Bk k) \<and>
        (\<not> c \<or> \<not> k \<in> S2 \<or> \<not> (i \<in> S1 \<or> i \<in> S2))) \<longleftrightarrow> ?op k"
      using opk cand_bx_tpi_of[of I obs S1 S2 Bk k S2 Bk i] by (auto simp: cand_a_def)
    have lst: "map (tpi_of obs S1 S2 Bk) (rev [0..<Suc k]) =
        tpi_of obs S1 S2 Bk k # map (tpi_of obs S1 S2 Bk) (rev [0..<k])" by simp
    have fa: "\<not> far_a True I (tpi_of obs S1 S2 Bk i) (tpi_of obs S1 S2 Bk k)"
      using nf by (simp add: far_a_def)
    have step: "ext_scan True I (tpi_of obs S1 S2 Bk i) (map (tpi_of obs S1 S2 Bk) (rev [0..<Suc k])) c best =
        (if k \<in> Bk then best'
         else ext_scan True I (tpi_of obs S1 S2 Bk i) (map (tpi_of obs S1 S2 Bk) (rev [0..<k])) (c \<and> k \<in> S1) best')"
      by (simp only: lst ext_scan.simps if_not_P[OF fa] Let_def tpi_of_sel cond best'_def)
    show ?thesis
    proof (cases "k \<in> Bk")
      case True
      have below: "\<not> ?op j" if "j < k" for j
      proof -
        have "k \<in> {j<..i} \<inter> Bk" using that True ki by auto
        thus ?thesis unfolding pair_open_past_iff by blast
      qed
      have ex: "(\<exists>j < Suc k. ?op j) \<longleftrightarrow> ?op k" using below less_Suc_eq by auto
      have mn: "?op k \<Longrightarrow> Min {j. ?op j} = k"
        by (rule Min_eqI[OF fin]) (use below in \<open>auto simp: not_less[symmetric]\<close>)
      show ?thesis unfolding step using True ex mn by (simp add: best'_def)
    next
      case False
      have c': "(c \<and> k \<in> S1) \<longleftrightarrow> {k..i} \<subseteq> S1"
        using Suc.prems(2) unfolding ins by auto
      have nb': "{k..i} \<inter> Bk = {}"
        using Suc.prems(3) False unfolding ins by auto
      have ih: "ext_scan True I (tpi_of obs S1 S2 Bk i) (map (tpi_of obs S1 S2 Bk) (rev [0..<k])) (c \<and> k \<in> S1) best' =
          (if \<exists>j < k. ?op j then Some (Min {j. ?op j}) else best')"
        by (rule Suc.IH[OF _ c' nb']) (use ki in simp)
      have mn: "\<not> (\<exists>j < k. ?op j) \<Longrightarrow> ?op k \<Longrightarrow> Min {j. ?op j} = k"
        by (rule Min_eqI[OF fin]) (auto simp: not_less[symmetric])
      show ?thesis unfolding step ih using False mn
        by (auto simp: best'_def less_Suc_eq)
    qed
  qed
qed

lemma ext_scan_fut:
  assumes mono: "mono_upto obs N" and iN: "i < N"
  shows "i \<le> k \<Longrightarrow> (c \<longleftrightarrow> {i..<k} \<subseteq> S1) \<Longrightarrow> {i..<k} \<inter> Bk = {} \<Longrightarrow>
    ext_scan False I (tpi_of obs S1 S2 Bk i) (map (tpi_of obs S1 S2 Bk) [k..<N]) c best =
     (if \<exists>j. k \<le> j \<and> j < N \<and> pair_open Temporal.Future I obs S1 S2 Bk j i
      then Some (Max {j. j < N \<and> pair_open Temporal.Future I obs S1 S2 Bk j i}) else best)"
proof (induction "N - k" arbitrary: k c best)
  case 0
  hence "N \<le> k" by simp
  thus ?case by auto
next
  case (Suc n)
  let ?op = "\<lambda>j. pair_open Temporal.Future I obs S1 S2 Bk j i"
  have kN: "k < N" using Suc.hyps(2) by simp
  have fin: "finite {j. j < N \<and> ?op j}" by simp
  have ins: "{i..<Suc k} = insert k {i..<k}" using Suc.prems(1) by auto
  have opk: "?op k \<longleftrightarrow> \<not> tp_fails I obs i k \<and> \<not> (k \<in> S2 \<and> c \<and> i \<in> S1 \<union> S2)"
    using Suc.prems unfolding pair_open_fut_iff by auto
  have lst: "map (tpi_of obs S1 S2 Bk) [k..<N] =
      tpi_of obs S1 S2 Bk k # map (tpi_of obs S1 S2 Bk) [Suc k..<N]"
    using kN by (simp add: upt_conv_Cons)
  show ?case
  proof (cases "far_bx I (approximate_ts i obs) (approximate_ts k obs)")
    case True
    have none: "\<not> ?op j" if "k \<le> j" "j < N" for j
    proof -
      have "far_bx I (approximate_ts i obs) (approximate_ts j obs)"
        by (rule far_bx_mono[OF mono order_refl iN that True])
      thus ?thesis using far_bx_tp_fails pair_open_fut_iff by blast
    qed
    hence E: "(\<exists>j. k \<le> j \<and> j < N \<and> ?op j) = False" by blast
    show ?thesis unfolding E lst using True by (simp add: far_a_def)
  next
    case nf: False
    define best' where "best' = (if ?op k then Some k else best)"
    have cond: "(cand_a False I (tpi_of obs S1 S2 Bk i) (tpi_of obs S1 S2 Bk k) \<and>
        (\<not> c \<or> \<not> k \<in> S2 \<or> \<not> (i \<in> S1 \<or> i \<in> S2))) \<longleftrightarrow> ?op k"
      using opk cand_bx_tpi_of[of I obs S1 S2 Bk i S2 Bk k] by (auto simp: cand_a_def)
    have fa: "\<not> far_a False I (tpi_of obs S1 S2 Bk i) (tpi_of obs S1 S2 Bk k)"
      using nf by (simp add: far_a_def)
    have step: "ext_scan False I (tpi_of obs S1 S2 Bk i) (map (tpi_of obs S1 S2 Bk) [k..<N]) c best =
        (if k \<in> Bk then best'
         else ext_scan False I (tpi_of obs S1 S2 Bk i) (map (tpi_of obs S1 S2 Bk) [Suc k..<N]) (c \<and> k \<in> S1) best')"
      by (simp only: lst ext_scan.simps if_not_P[OF fa] Let_def tpi_of_sel cond best'_def)
    show ?thesis
    proof (cases "k \<in> Bk")
      case True
      have above: "\<not> ?op j" if "k < j" for j
      proof -
        have "k \<in> {i..<j} \<inter> Bk" using that True Suc.prems(1) by auto
        thus ?thesis unfolding pair_open_fut_iff by blast
      qed
      have ex: "(\<exists>j. k \<le> j \<and> j < N \<and> ?op j) \<longleftrightarrow> ?op k"
        using above kN le_neq_implies_less by blast
      have mx: "?op k \<Longrightarrow> Max {j. j < N \<and> ?op j} = k"
        by (rule Max_eqI[OF fin]) (use above kN in \<open>auto simp: not_less[symmetric]\<close>)
      show ?thesis unfolding step using True ex mx by (simp add: best'_def)
    next
      case False
      have c': "(c \<and> k \<in> S1) \<longleftrightarrow> {i..<Suc k} \<subseteq> S1"
        using Suc.prems(2) unfolding ins by auto
      have nb': "{i..<Suc k} \<inter> Bk = {}"
        using Suc.prems(3) False unfolding ins by auto
      have ih: "ext_scan False I (tpi_of obs S1 S2 Bk i) (map (tpi_of obs S1 S2 Bk) [Suc k..<N]) (c \<and> k \<in> S1) best' =
          (if \<exists>j. Suc k \<le> j \<and> j < N \<and> ?op j then Some (Max {j. j < N \<and> ?op j}) else best')"
        by (rule Suc.hyps(1)[OF _ _ c' nb']) (use Suc.hyps(2) Suc.prems(1) in simp_all)
      have mx: "\<not> (\<exists>j. Suc k \<le> j \<and> j < N \<and> ?op j) \<Longrightarrow> ?op k \<Longrightarrow> Max {j. j < N \<and> ?op j} = k"
        by (rule Max_eqI[OF fin]) (use kN in \<open>auto simp: not_less[symmetric] Suc_le_eq\<close>)
      show ?thesis
      proof (cases "\<exists>j. Suc k \<le> j \<and> j < N \<and> ?op j")
        case True
        hence "\<exists>j. k \<le> j \<and> j < N \<and> ?op j" by (meson Suc_leD)
        thus ?thesis unfolding step ih using True False by simp
      next
        case F2: False
        have ex: "(\<exists>j. k \<le> j \<and> j < N \<and> ?op j) \<longleftrightarrow> ?op k"
          using F2 kN by (metis Suc_leI le_neq_implies_less order_refl)
        have E2: "(\<exists>j. Suc k \<le> j \<and> j < N \<and> ?op j) = False" using F2 by blast
        show ?thesis unfolding step ih E2 ex using False mx[OF F2] by (simp add: best'_def)
      qed
    qed
  qed
qed

fun keep_scan :: "bool \<Rightarrow> \<I> \<Rightarrow> tpi \<Rightarrow> (tpi \<times> bool) list \<Rightarrow> bool" where
  "keep_scan lat I a [] = False"
| "keep_scan lat I a ((r, lo) # rs) = (\<not> far_a lat I a r \<and> (cand_a lat I a r \<and> lo \<or> keep_scan lat I a rs))"

lemma ex_upt_split:
  assumes "k < N"
  shows "(\<exists>i. k \<le> i \<and> i < N \<and> P i) \<longleftrightarrow> P k \<or> (\<exists>i. Suc k \<le> i \<and> i < N \<and> P i)"
proof
  assume "\<exists>i. k \<le> i \<and> i < N \<and> P i"
  then obtain i where "k \<le> i" "i < N" "P i" by blast
  thus "P k \<or> (\<exists>i. Suc k \<le> i \<and> i < N \<and> P i)" by (cases "i = k") auto
next
  assume "P k \<or> (\<exists>i. Suc k \<le> i \<and> i < N \<and> P i)"
  thus "\<exists>i. k \<le> i \<and> i < N \<and> P i" using assms Suc_leD by blast
qed

lemma keep_scan_past:
  assumes mono: "mono_upto obs N" and jN: "j < N"
  shows "keep_scan False I (tpi_of obs S1 S2 Bk j) (map (\<lambda>i. (tpi_of obs S1 S2 Bk i, LO i)) [k..<N]) \<longleftrightarrow>
     (\<exists>i. k \<le> i \<and> i < N \<and> \<not> tp_fails I obs j i \<and> LO i)"
proof (induction "N - k" arbitrary: k)
  case 0
  thus ?case by auto
next
  case (Suc n)
  have kN: "k < N" using Suc.hyps(2) by simp
  have lst: "map (\<lambda>i. (tpi_of obs S1 S2 Bk i, LO i)) [k..<N] =
      (tpi_of obs S1 S2 Bk k, LO k) # map (\<lambda>i. (tpi_of obs S1 S2 Bk i, LO i)) [Suc k..<N]"
    using kN by (simp add: upt_conv_Cons)
  have ih: "keep_scan False I (tpi_of obs S1 S2 Bk j) (map (\<lambda>i. (tpi_of obs S1 S2 Bk i, LO i)) [Suc k..<N]) \<longleftrightarrow>
     (\<exists>i. Suc k \<le> i \<and> i < N \<and> \<not> tp_fails I obs j i \<and> LO i)"
    by (rule Suc.hyps(1)) (use Suc.hyps(2) in simp)
  show ?case
  proof (cases "far_bx I (approximate_ts j obs) (approximate_ts k obs)")
    case True
    have "tp_fails I obs j i" if "k \<le> i" "i < N" for i
      by (rule far_bx_tp_fails, rule far_bx_mono[OF mono order_refl jN that True])
    thus ?thesis unfolding lst using True by (auto simp: far_a_def)
  next
    case False
    have cd: "cand_a False I (tpi_of obs S1 S2 Bk j) (tpi_of obs S1 S2 Bk k) \<longleftrightarrow> \<not> tp_fails I obs j k"
      unfolding cand_a_def using cand_bx_tpi_of by simp
    have split: "(\<exists>i. k \<le> i \<and> i < N \<and> \<not> tp_fails I obs j i \<and> LO i) \<longleftrightarrow>
        (\<not> tp_fails I obs j k \<and> LO k) \<or> (\<exists>i. Suc k \<le> i \<and> i < N \<and> \<not> tp_fails I obs j i \<and> LO i)"
      by (rule ex_upt_split[OF kN])
    show ?thesis unfolding lst keep_scan.simps ih cd split using False
      by (simp add: far_a_def)
  qed
qed

lemma keep_scan_fut:
  assumes mono: "mono_upto obs N" and jN: "j < N"
  shows "k \<le> Suc j \<Longrightarrow>
    keep_scan True I (tpi_of obs S1 S2 Bk j) (map (\<lambda>i. (tpi_of obs S1 S2 Bk i, LO i)) (rev [0..<k])) \<longleftrightarrow>
     (\<exists>i < k. \<not> tp_fails I obs i j \<and> LO i)"
proof (induction k)
  case 0
  thus ?case by simp
next
  case (Suc k)
  have kj: "k \<le> j" using Suc.prems by simp
  have lst: "map (\<lambda>i. (tpi_of obs S1 S2 Bk i, LO i)) (rev [0..<Suc k]) =
      (tpi_of obs S1 S2 Bk k, LO k) # map (\<lambda>i. (tpi_of obs S1 S2 Bk i, LO i)) (rev [0..<k])"
    by simp
  show ?case
  proof (cases "far_bx I (approximate_ts k obs) (approximate_ts j obs)")
    case True
    have "tp_fails I obs i j" if "i < Suc k" for i
      by (rule far_bx_tp_fails, rule far_bx_mono[OF mono _ _ order_refl jN True]) (use that kj jN in auto)
    thus ?thesis unfolding lst using True by (auto simp: far_a_def)
  next
    case False
    have cd: "cand_a True I (tpi_of obs S1 S2 Bk j) (tpi_of obs S1 S2 Bk k) \<longleftrightarrow> \<not> tp_fails I obs k j"
      unfolding cand_a_def using cand_bx_tpi_of by simp
    show ?thesis unfolding lst keep_scan.simps Suc.IH[OF Suc_leD[OF Suc.prems]] cd using False
      by (auto simp: far_a_def less_Suc_eq)
  qed
qed

subsection \<open>The passes\<close>

text \<open>Below the first time-point that is not settled for both children every pair is closed, so
  the passes skip what lies too far below it.\<close>

definition first_open :: "tpi list \<Rightarrow> tpi option" where
  "first_open R = List.find (\<lambda>r. \<not> (tpi_s1 r \<and> tpi_s2 r)) R"

definition skip_far :: "\<I> \<Rightarrow> tpi option \<Rightarrow> tpi \<Rightarrow> bool" where
  "skip_far I fo r = (case fo of None \<Rightarrow> True | Some f \<Rightarrow> far_bx I (tpi_box r) (tpi_box f))"

fun exts_past :: "\<I> \<Rightarrow> nat \<Rightarrow> tpi list \<Rightarrow> tpi list \<Rightarrow> (nat \<times> nat option) list" where
  "exts_past I F acc [] = []"
| "exts_past I F acc (r # rs) =
     (let acc' = r # acc
      in (tpi_k r, if tpi_k r < F then None else ext_scan True I r acc' True None) # exts_past I F acc' rs)"

fun exts_fut :: "\<I> \<Rightarrow> tpi option \<Rightarrow> tpi list \<Rightarrow> (nat \<times> nat option) list" where
  "exts_fut I fo [] = []"
| "exts_fut I fo (r # rs) =
     (tpi_k r, if skip_far I fo r then None else ext_scan False I r (r # rs) True None) # exts_fut I fo rs"

lemma exts_past_eq:
  "exts_past I F (map f (rev [0..<n])) (map f [n..<N]) =
     map (\<lambda>i. (tpi_k (f i), if tpi_k (f i) < F then None
                          else ext_scan True I (f i) (map f (rev [0..<Suc i])) True None)) [n..<N]"
proof (induction "N - n" arbitrary: n)
  case 0
  thus ?case by simp
next
  case (Suc m)
  hence nN: "n < N" by simp
  have "exts_past I F (map f (rev [0..<Suc n])) (map f [Suc n..<N]) =
     map (\<lambda>i. (tpi_k (f i), if tpi_k (f i) < F then None
                          else ext_scan True I (f i) (map f (rev [0..<Suc i])) True None)) [Suc n..<N]"
    by (rule Suc.hyps(1)) (use Suc.hyps(2) in simp)
  thus ?case using nN by (simp add: upt_conv_Cons)
qed

lemma exts_fut_eq:
  "exts_fut I fo (map f [n..<N]) =
     map (\<lambda>i. (tpi_k (f i), if skip_far I fo (f i) then None
                          else ext_scan False I (f i) (map f [i..<N]) True None)) [n..<N]"
proof (induction "N - n" arbitrary: n)
  case 0
  thus ?case by simp
next
  case (Suc m)
  hence nN: "n < N" by simp
  have "exts_fut I fo (map f [Suc n..<N]) =
     map (\<lambda>i. (tpi_k (f i), if skip_far I fo (f i) then None
                          else ext_scan False I (f i) (map f [i..<N]) True None)) [Suc n..<N]"
    by (rule Suc.hyps(1)) (use Suc.hyps(2) in simp)
  thus ?case using nN by (simp add: upt_conv_Cons)
qed

lemma first_open_tpi:
  shows "first_open (map (tpi_of obs S1 S2 Bk) [0..<N]) = None \<Longrightarrow> \<forall>k < N. k \<in> S1 \<and> k \<in> S2"
    and "first_open (map (tpi_of obs S1 S2 Bk) [0..<N]) = Some r \<Longrightarrow>
       \<exists>F < N. r = tpi_of obs S1 S2 Bk F \<and> \<not> (F \<in> S1 \<and> F \<in> S2) \<and> (\<forall>k < F. k \<in> S1 \<and> k \<in> S2)"
proof -
  show "first_open (map (tpi_of obs S1 S2 Bk) [0..<N]) = None \<Longrightarrow> \<forall>k < N. k \<in> S1 \<and> k \<in> S2"
    unfolding first_open_def find_None_iff by auto
  assume "first_open (map (tpi_of obs S1 S2 Bk) [0..<N]) = Some r"
  then obtain F where "F < N" "\<not> (F \<in> S1 \<and> F \<in> S2)" "r = tpi_of obs S1 S2 Bk F"
      "\<forall>k < F. k \<in> S1 \<and> k \<in> S2"
    unfolding first_open_def find_Some_iff by auto
  thus "\<exists>F < N. r = tpi_of obs S1 S2 Bk F \<and> \<not> (F \<in> S1 \<and> F \<in> S2) \<and> (\<forall>k < F. k \<in> S1 \<and> k \<in> S2)"
    by blast
qed

lemma past_closed_below:
  assumes "\<forall>k < F. k \<in> S1 \<and> k \<in> S2" and "i < F"
  shows "\<not> pair_open Temporal.Past I obs S1 S2 Bk j i"
  using assms unfolding pair_open_past_iff by auto

lemma fut_closed_below:
  assumes "\<forall>k < F. k \<in> S1 \<and> k \<in> S2" and "j < F"
  shows "\<not> pair_open Temporal.Future I obs S1 S2 Bk j i"
  using assms unfolding pair_open_fut_iff by auto

lemma fut_far_none:
  assumes mono: "mono_upto obs N" and iN: "i < N" and jN: "j < N"
      and below: "\<forall>k < F. k \<in> S1 \<and> k \<in> S2"
      and far: "far_bx I (approximate_ts i obs) (approximate_ts F obs)"
  shows "\<not> pair_open Temporal.Future I obs S1 S2 Bk j i"
proof (cases "j < F")
  case True
  thus ?thesis by (rule fut_closed_below[OF below])
next
  case False
  have "far_bx I (approximate_ts i obs) (approximate_ts j obs)"
    by (rule far_bx_mono[OF mono order_refl iN _ jN far]) (use False in simp)
  thus ?thesis using far_bx_tp_fails pair_open_fut_iff by blast
qed

definition below :: "nat option \<Rightarrow> nat \<Rightarrow> bool" where
  "below e y = (case e of None \<Rightarrow> False | Some x \<Rightarrow> x < y)"

definition above :: "nat option \<Rightarrow> nat \<Rightarrow> bool" where
  "above e y = (case e of None \<Rightarrow> False | Some x \<Rightarrow> y < x)"

fun min_opt :: "nat option \<Rightarrow> nat option \<Rightarrow> nat option" where
  "min_opt None m = m"
| "min_opt (Some x) None = Some x"
| "min_opt (Some x) (Some y) = Some (min x y)"

fun max_opt :: "nat option \<Rightarrow> nat option \<Rightarrow> nat option" where
  "max_opt None m = m"
| "max_opt (Some x) None = Some x"
| "max_opt (Some x) (Some y) = Some (max x y)"

lemma below_min_opt: "below (min_opt a b) y \<longleftrightarrow> below a y \<or> below b y"
  by (cases a; cases b) (auto simp: below_def)

lemma above_max_opt: "above (max_opt a b) y \<longleftrightarrow> above a y \<or> above b y"
  by (cases a; cases b) (auto simp: above_def)

fun live_past :: "(nat \<times> nat option) list \<Rightarrow> nat list \<times> nat option" where
  "live_past [] = ([], None)"
| "live_past ((i, e) # xs) =
     (case live_past xs of (L, m) \<Rightarrow> let m' = min_opt e m in (if below m' i then i # L else L, m'))"

fun live_fut :: "nat option \<Rightarrow> (nat \<times> nat option) list \<Rightarrow> nat list" where
  "live_fut m [] = []"
| "live_fut m ((i, e) # xs) =
     (let m' = max_opt e m in if above m' i then i # live_fut m' xs else live_fut m' xs)"

lemma live_past_eq:
  "set (fst (live_past (map (\<lambda>i. (i, e i)) [n..<N]))) =
     {p. n \<le> p \<and> p < N \<and> (\<exists>i. p \<le> i \<and> i < N \<and> below (e i) p)} \<and>
   (\<forall>y. below (snd (live_past (map (\<lambda>i. (i, e i)) [n..<N]))) y \<longleftrightarrow> (\<exists>i. n \<le> i \<and> i < N \<and> below (e i) y))"
proof (induction "N - n" arbitrary: n)
  case 0
  thus ?case by (simp add: below_def)
next
  case (Suc m)
  hence nN: "n < N" by simp
  obtain L mo where lp: "live_past (map (\<lambda>i. (i, e i)) [Suc n..<N]) = (L, mo)" by fastforce
  have ih: "set L = {p. Suc n \<le> p \<and> p < N \<and> (\<exists>i. p \<le> i \<and> i < N \<and> below (e i) p)}"
    "\<And>y. below mo y \<longleftrightarrow> (\<exists>i. Suc n \<le> i \<and> i < N \<and> below (e i) y)"
    using Suc.hyps(1)[of "Suc n"] Suc.hyps(2) lp by auto
  have bm: "below (min_opt (e n) mo) y \<longleftrightarrow> (\<exists>i. n \<le> i \<and> i < N \<and> below (e i) y)" for y
    unfolding below_min_opt ih(2) using ex_upt_split[OF nN, of "\<lambda>i. below (e i) y"] by blast
  show ?case
    using nN unfolding upt_conv_Cons[OF nN] list.map live_past.simps lp prod.case Let_def
    by (auto simp: ih(1) bm Suc_le_eq) (metis le_neq_implies_less)
qed

lemma ex_le_split:
  assumes "n \<le> p"
  shows "(\<exists>i. n \<le> i \<and> i \<le> p \<and> P i) \<longleftrightarrow> P n \<or> (\<exists>i. Suc n \<le> i \<and> i \<le> p \<and> P i)"
  using ex_upt_split[of n "Suc p" P] assms by (simp add: less_Suc_eq_le)

lemma live_fut_eq:
  "set (live_fut m (map (\<lambda>i. (i, e i)) [n..<N])) =
     {p. n \<le> p \<and> p < N \<and> (above m p \<or> (\<exists>i. n \<le> i \<and> i \<le> p \<and> above (e i) p))}"
proof (induction "N - n" arbitrary: n m)
  case 0
  thus ?case by auto
next
  case (Suc k)
  hence nN: "n < N" by simp
  have ih: "set (live_fut (max_opt (e n) m) (map (\<lambda>i. (i, e i)) [Suc n..<N])) =
     {p. Suc n \<le> p \<and> p < N \<and> (above (max_opt (e n) m) p \<or> (\<exists>i. Suc n \<le> i \<and> i \<le> p \<and> above (e i) p))}"
    by (rule Suc.hyps(1)) (use Suc.hyps(2) in simp)
  have A: "set (live_fut m (map (\<lambda>i. (i, e i)) [n..<N])) =
      (if above (max_opt (e n) m) n then {n} else {}) \<union>
      set (live_fut (max_opt (e n) m) (map (\<lambda>i. (i, e i)) [Suc n..<N]))"
    by (simp add: upt_conv_Cons[OF nN] Let_def)
  show ?case
  proof (intro set_eqI)
    fix p
    show "p \<in> set (live_fut m (map (\<lambda>i. (i, e i)) [n..<N])) \<longleftrightarrow>
        p \<in> {p. n \<le> p \<and> p < N \<and> (above m p \<or> (\<exists>i. n \<le> i \<and> i \<le> p \<and> above (e i) p))}"
    proof (cases "p = n")
      case True
      have "(\<exists>i. n \<le> i \<and> i \<le> n \<and> above (e i) n) \<longleftrightarrow> above (e n) n" by auto
      thus ?thesis unfolding A ih using True nN by (auto simp: above_max_opt)
    next
      case False
      show ?thesis
      proof (cases "n \<le> p")
        case True
        hence np: "Suc n \<le> p" using False by simp
        show ?thesis unfolding A ih mem_Collect_eq ex_le_split[OF True] using False np
          by (auto simp: above_max_opt)
      next
        case False
        thus ?thesis unfolding A ih by auto
      qed
    qed
  qed
qed

fun keeps_past :: "\<I> \<Rightarrow> tpi option \<Rightarrow> (tpi \<times> bool) list \<Rightarrow> nat list" where
  "keeps_past I fo [] = []"
| "keeps_past I fo (x # xs) =
     (if \<not> skip_far I fo (fst x) \<and> keep_scan False I (fst x) (x # xs)
      then tpi_k (fst x) # keeps_past I fo xs else keeps_past I fo xs)"

fun keeps_fut :: "\<I> \<Rightarrow> tpi option \<Rightarrow> (tpi \<times> bool) list \<Rightarrow> (tpi \<times> bool) list \<Rightarrow> nat list" where
  "keeps_fut I fo acc [] = []"
| "keeps_fut I fo acc (x # xs) =
     (let acc' = x # acc in
      if \<not> skip_far I fo (fst x) \<and> keep_scan True I (fst x) acc'
      then tpi_k (fst x) # keeps_fut I fo acc' xs else keeps_fut I fo acc' xs)"

lemma keeps_past_eq:
  "set (keeps_past I fo (map (\<lambda>i. (f i, LO i)) [n..<N])) =
     tpi_k ` f ` {j. n \<le> j \<and> j < N \<and> \<not> skip_far I fo (f j) \<and>
                     keep_scan False I (f j) (map (\<lambda>i. (f i, LO i)) [j..<N])}"
proof (induction "N - n" arbitrary: n)
  case 0
  thus ?case by auto
next
  case (Suc m)
  hence nN: "n < N" by simp
  have ih: "set (keeps_past I fo (map (\<lambda>i. (f i, LO i)) [Suc n..<N])) =
     tpi_k ` f ` {j. Suc n \<le> j \<and> j < N \<and> \<not> skip_far I fo (f j) \<and>
                     keep_scan False I (f j) (map (\<lambda>i. (f i, LO i)) [j..<N])}"
    by (rule Suc.hyps(1)) (use Suc.hyps(2) in simp)
  have S: "{j. n \<le> j \<and> j < N \<and> \<not> skip_far I fo (f j) \<and>
                keep_scan False I (f j) (map (\<lambda>i. (f i, LO i)) [j..<N])} =
      (if \<not> skip_far I fo (f n) \<and> keep_scan False I (f n) (map (\<lambda>i. (f i, LO i)) [n..<N]) then {n} else {}) \<union>
      {j. Suc n \<le> j \<and> j < N \<and> \<not> skip_far I fo (f j) \<and>
          keep_scan False I (f j) (map (\<lambda>i. (f i, LO i)) [j..<N])}"
    using nN by (auto simp: Suc_le_eq le_less)
  show ?case
    unfolding S using nN by (simp add: upt_conv_Cons[OF nN] ih[symmetric] del: upt.simps)
qed

lemma keeps_fut_eq:
  "set (keeps_fut I fo (map (\<lambda>i. (f i, LO i)) (rev [0..<n])) (map (\<lambda>i. (f i, LO i)) [n..<N])) =
     tpi_k ` f ` {j. n \<le> j \<and> j < N \<and> \<not> skip_far I fo (f j) \<and>
                     keep_scan True I (f j) (map (\<lambda>i. (f i, LO i)) (rev [0..<Suc j]))}"
proof (induction "N - n" arbitrary: n)
  case 0
  thus ?case by auto
next
  case (Suc m)
  hence nN: "n < N" by simp
  have ih: "set (keeps_fut I fo (map (\<lambda>i. (f i, LO i)) (rev [0..<Suc n])) (map (\<lambda>i. (f i, LO i)) [Suc n..<N])) =
     tpi_k ` f ` {j. Suc n \<le> j \<and> j < N \<and> \<not> skip_far I fo (f j) \<and>
                     keep_scan True I (f j) (map (\<lambda>i. (f i, LO i)) (rev [0..<Suc j]))}"
    by (rule Suc.hyps(1)) (use Suc.hyps(2) in simp)
  have S: "{j. n \<le> j \<and> j < N \<and> \<not> skip_far I fo (f j) \<and>
                keep_scan True I (f j) (map (\<lambda>i. (f i, LO i)) (rev [0..<Suc j]))} =
      (if \<not> skip_far I fo (f n) \<and> keep_scan True I (f n) (map (\<lambda>i. (f i, LO i)) (rev [0..<Suc n])) then {n} else {}) \<union>
      {j. Suc n \<le> j \<and> j < N \<and> \<not> skip_far I fo (f j) \<and>
          keep_scan True I (f j) (map (\<lambda>i. (f i, LO i)) (rev [0..<Suc j]))}"
    using nN by (auto simp: Suc_le_eq le_less)
  have r: "(f n, LO n) # map (\<lambda>i. (f i, LO i)) (rev [0..<n]) = map (\<lambda>i. (f i, LO i)) (rev [0..<Suc n])"
    by simp
  show ?case
    unfolding S using nN
    by (simp add: upt_conv_Cons[OF nN] Let_def r ih[symmetric] del: upt.simps)
qed

subsection \<open>The two sets\<close>

definition exts :: "bool \<Rightarrow> \<I> \<Rightarrow> tpi list \<Rightarrow> (nat \<times> nat option) list" where
  "exts lat I R =
     (let fo = first_open R
      in if lat then exts_past I (case fo of None \<Rightarrow> length R | Some f \<Rightarrow> tpi_k f) [] R
         else exts_fut I fo R)"

definition live_list :: "bool \<Rightarrow> \<I> \<Rightarrow> tpi list \<Rightarrow> nat list" where
  "live_list lat I R = (if lat then fst (live_past (exts lat I R)) else live_fut None (exts lat I R))"

definition keep_list :: "bool \<Rightarrow> \<I> \<Rightarrow> tpi list \<Rightarrow> nat list" where
  "keep_list lat I R =
     (let fo = first_open R; Z = zip R (map (\<lambda>x. snd x \<noteq> None) (exts lat I R))
      in if lat then keeps_past I fo Z else keeps_fut I fo [] Z)"

lemma exts_past_tpi:
  assumes mono: "mono_upto obs N"
  shows "exts True I (map (tpi_of obs S1 S2 Bk) [0..<N]) =
     map (\<lambda>i. (i, if \<exists>j. pair_open Temporal.Past I obs S1 S2 Bk j i
                  then Some (Min {j. pair_open Temporal.Past I obs S1 S2 Bk j i}) else None)) [0..<N]"
proof -
  let ?R = "map (tpi_of obs S1 S2 Bk) [0..<N]"
  define F where "F = (case first_open ?R of None \<Rightarrow> length ?R | Some f \<Rightarrow> tpi_k f)"
  have below: "\<forall>k < F. k \<in> S1 \<and> k \<in> S2"
  proof (cases "first_open ?R")
    case None
    thus ?thesis using first_open_tpi(1)[OF None] unfolding F_def by simp
  next
    case (Some r)
    thus ?thesis using first_open_tpi(2)[OF Some] unfolding F_def by auto
  qed
  have e: "(if i < F then None else ext_scan True I (tpi_of obs S1 S2 Bk i)
                (map (tpi_of obs S1 S2 Bk) (rev [0..<Suc i])) True None) =
      (if \<exists>j. pair_open Temporal.Past I obs S1 S2 Bk j i
       then Some (Min {j. pair_open Temporal.Past I obs S1 S2 Bk j i}) else None)" if "i < N" for i
  proof (cases "i < F")
    case True
    thus ?thesis using past_closed_below[OF below True] by simp
  next
    case False
    have ex: "(\<exists>j < Suc i. pair_open Temporal.Past I obs S1 S2 Bk j i) \<longleftrightarrow>
        (\<exists>j. pair_open Temporal.Past I obs S1 S2 Bk j i)"
      by (auto simp: pair_open_past_iff less_Suc_eq_le)
    show ?thesis using ext_scan_past[OF mono that, where k = "Suc i" and c = True and best = None] ex False
      by simp
  qed
  show ?thesis
    using exts_past_eq[of I F "tpi_of obs S1 S2 Bk" 0 N] e unfolding exts_def Let_def F_def by simp
qed

lemma exts_fut_tpi:
  assumes mono: "mono_upto obs N"
  shows "exts False I (map (tpi_of obs S1 S2 Bk) [0..<N]) =
     map (\<lambda>i. (i, if \<exists>j. j < N \<and> pair_open Temporal.Future I obs S1 S2 Bk j i
                  then Some (Max {j. j < N \<and> pair_open Temporal.Future I obs S1 S2 Bk j i}) else None)) [0..<N]"
proof -
  let ?R = "map (tpi_of obs S1 S2 Bk) [0..<N]"
  have skip: "\<not> pair_open Temporal.Future I obs S1 S2 Bk j i"
    if "skip_far I (first_open ?R) (tpi_of obs S1 S2 Bk i)" "i < N" "j < N" for i j
  proof (cases "first_open ?R")
    case None
    thus ?thesis using first_open_tpi(1)[OF None] fut_closed_below[of N S1 S2 j] that(3) by blast
  next
    case (Some r)
    then obtain F where F: "F < N" "r = tpi_of obs S1 S2 Bk F" "\<forall>k < F. k \<in> S1 \<and> k \<in> S2"
      using first_open_tpi(2) by blast
    have far: "far_bx I (approximate_ts i obs) (approximate_ts F obs)"
      using that(1) Some F(2) unfolding skip_far_def by simp
    show ?thesis by (rule fut_far_none[OF mono that(2,3) F(3) far])
  qed
  have e: "(if skip_far I (first_open ?R) (tpi_of obs S1 S2 Bk i) then None
            else ext_scan False I (tpi_of obs S1 S2 Bk i) (map (tpi_of obs S1 S2 Bk) [i..<N]) True None) =
      (if \<exists>j. j < N \<and> pair_open Temporal.Future I obs S1 S2 Bk j i
       then Some (Max {j. j < N \<and> pair_open Temporal.Future I obs S1 S2 Bk j i}) else None)" if "i < N" for i
  proof (cases "skip_far I (first_open ?R) (tpi_of obs S1 S2 Bk i)")
    case True
    thus ?thesis using skip[OF True that] by simp
  next
    case False
    have ex: "(\<exists>j. i \<le> j \<and> j < N \<and> pair_open Temporal.Future I obs S1 S2 Bk j i) \<longleftrightarrow>
        (\<exists>j. j < N \<and> pair_open Temporal.Future I obs S1 S2 Bk j i)"
      by (auto simp: pair_open_fut_iff)
    show ?thesis using ext_scan_fut[OF mono that, where k = i and c = True and best = None] ex False
      by simp
  qed
  show ?thesis
    using exts_fut_eq[of I "first_open ?R" "tpi_of obs S1 S2 Bk" 0 N] e unfolding exts_def Let_def by simp
qed

lemma zip_tpi_flags:
  "zip (map f [0..<N]) (map (\<lambda>x. snd x \<noteq> None) (map (\<lambda>i. (i, e i)) [0..<N])) =
     map (\<lambda>i. (f i, e i \<noteq> None)) [0..<N]"
  by (rule nth_equalityI) auto

lemma tpi_k_image [simp]: "tpi_k ` tpi_of obs S1 S2 Bk ` A = A"
  by (force simp: image_iff)

lemma above_None [simp]: "above None p = False"
  by (simp add: above_def)

theorem live_list_past_iff:
  assumes mono: "mono_upto obs N"
  shows "p \<in> set (live_list True I (map (tpi_of obs S1 S2 Bk) [0..<N])) \<longleftrightarrow>
     p < N \<and> (\<exists>i j. j < p \<and> p \<le> i \<and> i < N \<and> pair_open Temporal.Past I obs S1 S2 Bk j i)"
proof -
  let ?op = "pair_open Temporal.Past I obs S1 S2 Bk"
  define e where "e i = (if \<exists>j. ?op j i then Some (Min {j. ?op j i}) else None)" for i
  have b: "below (e i) p \<longleftrightarrow> (\<exists>j < p. ?op j i)" for i
  proof (cases "\<exists>j. ?op j i")
    case True
    have fin: "finite {j. ?op j i}"
      by (rule finite_subset[of _ "{..i}"]) (auto simp: pair_open_past_iff)
    show ?thesis using True Min_less_iff[OF fin] unfolding e_def below_def by auto
  next
    case False
    thus ?thesis unfolding e_def below_def by auto
  qed
  have "exts True I (map (tpi_of obs S1 S2 Bk) [0..<N]) = map (\<lambda>i. (i, e i)) [0..<N]"
    unfolding e_def by (rule exts_past_tpi[OF mono])
  hence "set (live_list True I (map (tpi_of obs S1 S2 Bk) [0..<N])) =
      {p. 0 \<le> p \<and> p < N \<and> (\<exists>i. p \<le> i \<and> i < N \<and> below (e i) p)}"
    unfolding live_list_def using live_past_eq[of e 0 N] by simp
  thus ?thesis by (auto simp: b)
qed

theorem live_list_fut_iff:
  assumes mono: "mono_upto obs N"
  shows "p \<in> set (live_list False I (map (tpi_of obs S1 S2 Bk) [0..<N])) \<longleftrightarrow>
     p < N \<and> (\<exists>i j. i \<le> p \<and> p < j \<and> j < N \<and> pair_open Temporal.Future I obs S1 S2 Bk j i)"
proof -
  let ?op = "pair_open Temporal.Future I obs S1 S2 Bk"
  define e where "e i = (if \<exists>j. j < N \<and> ?op j i then Some (Max {j. j < N \<and> ?op j i}) else None)" for i
  have a: "above (e i) p \<longleftrightarrow> (\<exists>j. p < j \<and> j < N \<and> ?op j i)" for i
  proof (cases "\<exists>j. j < N \<and> ?op j i")
    case True
    have fin: "finite {j. j < N \<and> ?op j i}" by simp
    show ?thesis using True Max_gr_iff[OF fin] unfolding e_def above_def by auto
  next
    case False
    thus ?thesis unfolding e_def above_def by auto
  qed
  have "exts False I (map (tpi_of obs S1 S2 Bk) [0..<N]) = map (\<lambda>i. (i, e i)) [0..<N]"
    unfolding e_def by (rule exts_fut_tpi[OF mono])
  hence "set (live_list False I (map (tpi_of obs S1 S2 Bk) [0..<N])) =
      {p. 0 \<le> p \<and> p < N \<and> (above None p \<or> (\<exists>i. 0 \<le> i \<and> i \<le> p \<and> above (e i) p))}"
    unfolding live_list_def using live_fut_eq[of None e 0 N] by simp
  thus ?thesis by (auto simp: a)
qed

theorem keep_list_past_iff:
  assumes mono: "mono_upto obs N"
  shows "j \<in> set (keep_list True I (map (tpi_of obs S1 S2 Bk) [0..<N])) \<longleftrightarrow>
     j < N \<and> (\<exists>i. j \<le> i \<and> i < N \<and> \<not> tp_fails I obs j i \<and> (\<exists>j'. pair_open Temporal.Past I obs S1 S2 Bk j' i))"
proof -
  let ?op = "pair_open Temporal.Past I obs S1 S2 Bk"
  let ?f = "tpi_of obs S1 S2 Bk"
  let ?R = "map ?f [0..<N]"
  define e where "e i = (if \<exists>j. ?op j i then Some (Min {j. ?op j i}) else None)" for i
  have lo: "(e i \<noteq> None) \<longleftrightarrow> (\<exists>j. ?op j i)" for i unfolding e_def by simp
  have ex: "exts True I ?R = map (\<lambda>i. (i, e i)) [0..<N]"
    unfolding e_def by (rule exts_past_tpi[OF mono])
  have ks: "keep_scan False I (?f j) (map (\<lambda>i. (?f i, e i \<noteq> None)) [j..<N]) \<longleftrightarrow>
      (\<exists>i. j \<le> i \<and> i < N \<and> \<not> tp_fails I obs j i \<and> e i \<noteq> None)" if "j < N" for j
    by (rule keep_scan_past[OF mono that])
  have skip: "\<not> (\<exists>i. j \<le> i \<and> i < N \<and> \<not> tp_fails I obs j i \<and> e i \<noteq> None)"
    if "skip_far I (first_open ?R) (?f j)" "j < N" for j
  proof (cases "first_open ?R")
    case None
    thus ?thesis using first_open_tpi(1)[OF None] past_closed_below[of N S1 S2] unfolding lo by blast
  next
    case (Some r)
    then obtain F where F: "F < N" "r = ?f F" "\<forall>k < F. k \<in> S1 \<and> k \<in> S2"
      using first_open_tpi(2) by blast
    have far: "far_bx I (approximate_ts j obs) (approximate_ts F obs)"
      using that(1) Some F(2) unfolding skip_far_def by simp
    have "tp_fails I obs j i" if "F \<le> i" "i < N" for i
      by (rule far_bx_tp_fails, rule far_bx_mono[OF mono order_refl \<open>j < N\<close> that far])
    thus ?thesis using past_closed_below[OF F(3)] unfolding lo by (meson not_le)
  qed
  have "set (keep_list True I ?R) =
      tpi_k ` ?f ` {j. 0 \<le> j \<and> j < N \<and> \<not> skip_far I (first_open ?R) (?f j) \<and>
         keep_scan False I (?f j) (map (\<lambda>i. (?f i, e i \<noteq> None)) [j..<N])}"
    unfolding keep_list_def Let_def ex zip_tpi_flags using keeps_past_eq by simp
  also have "{j. 0 \<le> j \<and> j < N \<and> \<not> skip_far I (first_open ?R) (?f j) \<and>
         keep_scan False I (?f j) (map (\<lambda>i. (?f i, e i \<noteq> None)) [j..<N])} =
      {j. j < N \<and> (\<exists>i. j \<le> i \<and> i < N \<and> \<not> tp_fails I obs j i \<and> e i \<noteq> None)}"
    using ks skip by blast
  also have "tpi_k ` ?f ` \<dots> = {j. j < N \<and> (\<exists>i. j \<le> i \<and> i < N \<and> \<not> tp_fails I obs j i \<and> e i \<noteq> None)}"
    by simp
  finally show ?thesis unfolding lo by simp
qed

theorem keep_list_fut_iff:
  assumes mono: "mono_upto obs N"
  shows "j \<in> set (keep_list False I (map (tpi_of obs S1 S2 Bk) [0..<N])) \<longleftrightarrow>
     j < N \<and> (\<exists>i \<le> j. \<not> tp_fails I obs i j \<and> (\<exists>j'. j' < N \<and> pair_open Temporal.Future I obs S1 S2 Bk j' i))"
proof -
  let ?op = "pair_open Temporal.Future I obs S1 S2 Bk"
  let ?f = "tpi_of obs S1 S2 Bk"
  let ?R = "map ?f [0..<N]"
  define e where "e i = (if \<exists>j. j < N \<and> ?op j i then Some (Max {j. j < N \<and> ?op j i}) else None)" for i
  have lo: "(e i \<noteq> None) \<longleftrightarrow> (\<exists>j. j < N \<and> ?op j i)" for i unfolding e_def by simp
  have ex: "exts False I ?R = map (\<lambda>i. (i, e i)) [0..<N]"
    unfolding e_def by (rule exts_fut_tpi[OF mono])
  have ks: "keep_scan True I (?f j) (map (\<lambda>i. (?f i, e i \<noteq> None)) (rev [0..<Suc j])) \<longleftrightarrow>
      (\<exists>i < Suc j. \<not> tp_fails I obs i j \<and> e i \<noteq> None)" if "j < N" for j
    by (rule keep_scan_fut[OF mono that]) simp
  have skip: "\<not> (\<exists>i < Suc j. \<not> tp_fails I obs i j \<and> e i \<noteq> None)"
    if "skip_far I (first_open ?R) (?f j)" "j < N" for j
  proof (cases "first_open ?R")
    case None
    thus ?thesis using first_open_tpi(1)[OF None] fut_closed_below[of N S1 S2] unfolding lo by blast
  next
    case (Some r)
    then obtain F where F: "F < N" "r = ?f F" "\<forall>k < F. k \<in> S1 \<and> k \<in> S2"
      using first_open_tpi(2) by blast
    have far: "far_bx I (approximate_ts j obs) (approximate_ts F obs)"
      using that(1) Some F(2) unfolding skip_far_def by simp
    have "\<not> ?op j' i" if "i < Suc j" "j' < N" for i j'
    proof -
      have iN: "i < N" using that(1) \<open>j < N\<close> by simp
      have "far_bx I (approximate_ts i obs) (approximate_ts F obs)"
        by (rule far_bx_mono[OF mono _ \<open>j < N\<close> order_refl F(1) far]) (use that(1) in simp)
      thus ?thesis by (rule fut_far_none[OF mono iN that(2) F(3)])
    qed
    thus ?thesis unfolding lo by blast
  qed
  have "set (keep_list False I ?R) =
      tpi_k ` ?f ` {j. 0 \<le> j \<and> j < N \<and> \<not> skip_far I (first_open ?R) (?f j) \<and>
         keep_scan True I (?f j) (map (\<lambda>i. (?f i, e i \<noteq> None)) (rev [0..<Suc j]))}"
    unfolding keep_list_def Let_def ex zip_tpi_flags
    using keeps_fut_eq[of I "first_open ?R" ?f "\<lambda>i. e i \<noteq> None" 0 N] by simp
  also have "{j. 0 \<le> j \<and> j < N \<and> \<not> skip_far I (first_open ?R) (?f j) \<and>
         keep_scan True I (?f j) (map (\<lambda>i. (?f i, e i \<noteq> None)) (rev [0..<Suc j]))} =
      {j. j < N \<and> (\<exists>i < Suc j. \<not> tp_fails I obs i j \<and> e i \<noteq> None)}"
    using ks skip by blast
  also have "tpi_k ` ?f ` \<dots> = {j. j < N \<and> (\<exists>i < Suc j. \<not> tp_fails I obs i j \<and> e i \<noteq> None)}"
    by simp
  finally show ?thesis unfolding lo by (auto simp: less_Suc_eq_le)
qed

theorem live_pt_by_list:
  assumes mono: "mono_upto obs N" and B: "liv_bound obs (xs @ ys @ zs) p < N"
  shows "live_pt mode I obs (set xs) (set ys) (set zs) p \<longleftrightarrow>
     p \<in> set (live_list (mode = Temporal.Past) I (map (tpi_of obs (set xs) (set ys) (set zs)) [0..<N]))"
proof (cases mode)
  case Past
  let ?op = "pair_open Temporal.Past I obs (set xs) (set ys) (set zs)"
  have bnd: "live_pt mode I obs (set xs) (set ys) (set zs) p \<longleftrightarrow>
      (\<exists>j \<in> set [0 ..< p]. \<exists>i \<in> set [p ..< Suc (liv_bound obs (xs @ ys @ zs) p)]. ?op j i)"
    using live_pt_bounded[of mode I obs xs ys zs p] Past by (simp add: Let_def)
  have "live_pt mode I obs (set xs) (set ys) (set zs) p \<longleftrightarrow>
      p < N \<and> (\<exists>i j. j < p \<and> p \<le> i \<and> i < N \<and> ?op j i)"
  proof
    assume "live_pt mode I obs (set xs) (set ys) (set zs) p"
    then obtain j i where o: "j < p" "p \<le> i" "i < Suc (liv_bound obs (xs @ ys @ zs) p)" "?op j i"
      unfolding bnd by auto
    have "i < N" using o(3) B by simp
    thus "p < N \<and> (\<exists>i j. j < p \<and> p \<le> i \<and> i < N \<and> ?op j i)" using o by auto
  next
    assume "p < N \<and> (\<exists>i j. j < p \<and> p \<le> i \<and> i < N \<and> ?op j i)"
    thus "live_pt mode I obs (set xs) (set ys) (set zs) p"
      unfolding live_pt_def Past pair_chain_def by auto
  qed
  thus ?thesis using live_list_past_iff[OF mono] Past by simp
next
  case Future
  let ?op = "pair_open Temporal.Future I obs (set xs) (set ys) (set zs)"
  have bnd: "live_pt mode I obs (set xs) (set ys) (set zs) p \<longleftrightarrow>
      (\<exists>i \<in> set [0 ..< Suc p]. \<exists>j \<in> set [Suc p ..< Suc (liv_bound obs (xs @ ys @ zs) p)]. ?op j i)"
    using live_pt_bounded[of mode I obs xs ys zs p] Future by (simp add: Let_def)
  have "live_pt mode I obs (set xs) (set ys) (set zs) p \<longleftrightarrow>
      p < N \<and> (\<exists>i j. i \<le> p \<and> p < j \<and> j < N \<and> ?op j i)"
  proof
    assume L: "live_pt mode I obs (set xs) (set ys) (set zs) p"
    obtain j i where o: "i \<in> set [0 ..< Suc p]" "j \<in> set [Suc p ..< Suc (liv_bound obs (xs @ ys @ zs) p)]" "?op j i"
      using L unfolding bnd by blast
    have "j < N" "i \<le> p" "p < j" using o(1,2) B by auto
    thus "p < N \<and> (\<exists>i j. i \<le> p \<and> p < j \<and> j < N \<and> ?op j i)" using o(3) by auto
  next
    assume "p < N \<and> (\<exists>i j. i \<le> p \<and> p < j \<and> j < N \<and> ?op j i)"
    thus "live_pt mode I obs (set xs) (set ys) (set zs) p"
      unfolding live_pt_def Future pair_chain_def by auto
  qed
  thus ?thesis using live_list_fut_iff[OF mono] Future by simp
qed

theorem keep_wit_by_list:
  assumes mono: "mono_upto obs N" and B: "Suc (liv_bound obs (xs @ ys @ zs) j) < N"
  shows "keep_wit mode I obs (set xs) (set ys) (set zs) j \<longleftrightarrow>
     j \<in> set (keep_list (mode = Temporal.Past) I (map (tpi_of obs (set xs) (set ys) (set zs)) [0..<N]))"
proof (cases mode)
  case Past
  let ?op = "pair_open Temporal.Past I obs (set xs) (set ys) (set zs)"
  have bnd: "keep_wit mode I obs (set xs) (set ys) (set zs) j \<longleftrightarrow>
      (\<exists>i \<in> set [j ..< Suc (Suc (liv_bound obs (xs @ ys @ zs) j))]. pair_cand Temporal.Past I obs j i \<and>
              (\<exists>j' \<in> set [0 ..< Suc i]. ?op j' i))"
    using keep_wit_bounded[of mode I obs xs ys zs j] Past by (simp add: Let_def)
  have "keep_wit mode I obs (set xs) (set ys) (set zs) j \<longleftrightarrow>
      j < N \<and> (\<exists>i. j \<le> i \<and> i < N \<and> \<not> tp_fails I obs j i \<and> (\<exists>j'. ?op j' i))"
  proof
    assume L: "keep_wit mode I obs (set xs) (set ys) (set zs) j"
    obtain i j' where o: "i \<in> set [j ..< Suc (Suc (liv_bound obs (xs @ ys @ zs) j))]"
        "pair_cand Temporal.Past I obs j i" "?op j' i"
      using L unfolding bnd by blast
    have "i < N" "j \<le> i" "\<not> tp_fails I obs j i"
      using o(1,2) B unfolding pair_cand_def by auto
    thus "j < N \<and> (\<exists>i. j \<le> i \<and> i < N \<and> \<not> tp_fails I obs j i \<and> (\<exists>j'. ?op j' i))"
      using o(3) by auto
  next
    assume "j < N \<and> (\<exists>i. j \<le> i \<and> i < N \<and> \<not> tp_fails I obs j i \<and> (\<exists>j'. ?op j' i))"
    thus "keep_wit mode I obs (set xs) (set ys) (set zs) j"
      unfolding keep_wit_def live_out_def Past pair_cand_def by auto
  qed
  thus ?thesis using keep_list_past_iff[OF mono] Past by simp
next
  case Future
  let ?op = "pair_open Temporal.Future I obs (set xs) (set ys) (set zs)"
  have bnd: "keep_wit mode I obs (set xs) (set ys) (set zs) j \<longleftrightarrow>
      (\<exists>i \<in> set [0 ..< Suc j]. pair_cand Temporal.Future I obs j i \<and>
              (\<exists>j' \<in> set [i ..< Suc (liv_bound obs (xs @ ys @ zs) j)]. ?op j' i))"
    using keep_wit_bounded[of mode I obs xs ys zs j] Future by (simp add: Let_def)
  have jB: "j < liv_bound obs (xs @ ys @ zs) j" by (rule liv_bound_gt(1))
  have "keep_wit mode I obs (set xs) (set ys) (set zs) j \<longleftrightarrow>
      j < N \<and> (\<exists>i \<le> j. \<not> tp_fails I obs i j \<and> (\<exists>j'. j' < N \<and> ?op j' i))"
  proof
    assume L: "keep_wit mode I obs (set xs) (set ys) (set zs) j"
    obtain i j' where o: "i \<in> set [0 ..< Suc j]" "j' \<in> set [i ..< Suc (liv_bound obs (xs @ ys @ zs) j)]"
        "pair_cand Temporal.Future I obs j i" "?op j' i"
      using L unfolding bnd by blast
    have "j' < N" "i \<le> j" "j < N" "\<not> tp_fails I obs i j"
      using o(1,2,3) B jB unfolding pair_cand_def by auto
    thus "j < N \<and> (\<exists>i \<le> j. \<not> tp_fails I obs i j \<and> (\<exists>j'. j' < N \<and> ?op j' i))"
      using o(4) by auto
  next
    assume "j < N \<and> (\<exists>i \<le> j. \<not> tp_fails I obs i j \<and> (\<exists>j'. j' < N \<and> ?op j' i))"
    thus "keep_wit mode I obs (set xs) (set ys) (set zs) j"
      unfolding keep_wit_def live_out_def Future pair_cand_def by auto
  qed
  thus ?thesis using keep_list_fut_iff[OF mono] Future by simp
qed
subsection \<open>The time-point records, walked\<close>

fun info_walk :: "obs_seq \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> tpi list" where
  "info_walk rest c1 c2 j 0 = []"
| "info_walk rest c1 c2 j (Suc n) =
     (let r = dropWhile (obs_dead j) rest;
          e1 = dropWhile (\<lambda>x. x < j) c1;
          e2 = dropWhile (\<lambda>x. x < j) c2
      in TPI j (to_ts_range (the (List.find (inside_tp j) r))) (mem_head j e1) (mem_head j e2) False
         # info_walk r e1 e2 (Suc j) n)"

lemma info_walk_eq:
  assumes "\<forall>ob \<in> set d. obs_dead j ob" and "obs = d @ rest"
      and "sorted c1" and "sorted c2"
      and "\<forall>k \<ge> j. k \<in> set c1 \<longleftrightarrow> k \<in> S1" and "\<forall>k \<ge> j. k \<in> set c2 \<longleftrightarrow> k \<in> S2"
  shows "info_walk rest c1 c2 j n = map (tpi_of obs S1 S2 {}) [j ..< j + n]"
  using assms
proof (induction n arbitrary: d rest c1 c2 j)
  case 0 thus ?case by simp
next
  case (Suc n)
  define r where "r = dropWhile (obs_dead j) rest"
  define d' where "d' = d @ takeWhile (obs_dead j) rest"
  define e1 where "e1 = dropWhile (\<lambda>x. x < j) c1"
  define e2 where "e2 = dropWhile (\<lambda>x. x < j) c2"
  have dead': "\<forall>ob \<in> set d'. obs_dead j ob"
    using Suc.prems(1) unfolding d'_def by (auto dest: set_takeWhileD)
  have split': "obs = d' @ r"
    using Suc.prems(2) unfolding d'_def r_def by simp
  have head: "to_ts_range (the (List.find (inside_tp j) r)) = approximate_ts j obs"
    unfolding approximate_ts_def split' find_skip_dead[OF dead'] ..
  have dead'': "\<forall>ob \<in> set d'. obs_dead (Suc j) ob"
    using dead' obs_dead_mono by auto
  have m1: "mem_head j e1 \<longleftrightarrow> j \<in> S1"
    using sorted_mem_head[OF Suc.prems(3), of j] Suc.prems(5) unfolding e1_def by auto
  have m2: "mem_head j e2 \<longleftrightarrow> j \<in> S2"
    using sorted_mem_head[OF Suc.prems(4), of j] Suc.prems(6) unfolding e2_def by auto
  have se1: "sorted e1" unfolding e1_def by (rule sorted_dropWhile[OF Suc.prems(3)])
  have se2: "sorted e2" unfolding e2_def by (rule sorted_dropWhile[OF Suc.prems(4)])
  have i1: "\<forall>k \<ge> Suc j. k \<in> set e1 \<longleftrightarrow> k \<in> S1"
    unfolding e1_def by (rule walk_carrier_step[OF Suc.prems(5)])
  have i2: "\<forall>k \<ge> Suc j. k \<in> set e2 \<longleftrightarrow> k \<in> S2"
    unfolding e2_def by (rule walk_carrier_step[OF Suc.prems(6)])
  have tail: "info_walk r e1 e2 (Suc j) n = map (tpi_of obs S1 S2 {}) [Suc j ..< Suc j + n]"
    by (rule Suc.IH[OF dead'' split' se1 se2 i1 i2])
  have upt: "[j ..< j + Suc n] = j # [Suc j ..< Suc j + n]"
    by (simp add: upt_conv_Cons)
  show ?case
    unfolding info_walk.simps Let_def r_def[symmetric] e1_def[symmetric] e2_def[symmetric]
      head m1 m2 tail upt
    by (simp add: tpi_of_def)
qed

text \<open>A guard, so that no box is ever taken of a time-point the observations do not cover.\<close>

fun cover_walk :: "obs_seq \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "cover_walk rest j 0 = True"
| "cover_walk rest j (Suc n) =
     (let r = dropWhile (obs_dead j) rest in List.find (inside_tp j) r \<noteq> None \<and> cover_walk r (Suc j) n)"

definition mono_tpis :: "tpi list \<Rightarrow> bool" where
  "mono_tpis T = successively (\<lambda>r s. box_le (tpi_box r) (tpi_box s)) T"

lemma mono_tpis_upto:
  assumes "mono_tpis (map (tpi_of obs S1 S2 Bk) [0..<N])"
  shows "mono_upto obs N"
proof -
  have tr: "transp (\<lambda>x y. box_le (approximate_ts x obs) (approximate_ts y obs))"
    by (rule transpI) (auto simp: box_le_def intro: order_trans)
  have "sorted_wrt (\<lambda>x y. box_le (approximate_ts x obs) (approximate_ts y obs)) [0..<N]"
    using assms successively_conv_sorted_wrt[OF tr]
    unfolding mono_tpis_def successively_map by simp
  hence lt: "box_le (approximate_ts k obs) (approximate_ts k' obs)" if "k < k'" "k' < N" for k k'
    using that unfolding sorted_wrt_iff_nth_less by auto
  show ?thesis
    unfolding mono_upto_def using lt by (auto simp: box_le_def le_less)
qed

subsection \<open>Once per step, once per key\<close>

definition liv_top :: "(2 \<Rightarrow> tpset) \<Rightarrow> obs_seq \<Rightarrow> nat" where
  "liv_top dn obs = fold max (map obs_end obs) (fold max (tps_list (dn 2)) (fold max (tps_list (dn 1)) 0))"

definition liv_prep :: "(2 \<Rightarrow> tpset) \<Rightarrow> obs_seq \<Rightarrow> tpi list option" where
  "liv_prep dn obs =
     (let N = liv_top dn obs + 3
      in if cover_walk obs 0 N
         then (let T = info_walk obs (tps_list (dn 1)) (tps_list (dn 2)) 0 N
               in if mono_tpis T then Some T else None)
         else None)"

definition with_bk :: "(tpi \<Rightarrow> bool) \<Rightarrow> tpi list \<Rightarrow> tpi list" where
  "with_bk P T = map (\<lambda>r. TPI (tpi_k r) (tpi_box r) (tpi_s1 r) (tpi_s2 r) (P r)) T"

lemma sorted_tps_list: "sorted (tps_list t)"
  by transfer simp

lemma liv_top_ge:
  "x \<in> set_of (dn 1) \<Longrightarrow> x \<le> liv_top dn obs"
  "x \<in> set_of (dn 2) \<Longrightarrow> x \<le> liv_top dn obs"
  "ob \<in> set obs \<Longrightarrow> obs_end ob \<le> liv_top dn obs"
proof -
  let ?a = "fold max (tps_list (dn 1)) 0"
  let ?b = "fold max (tps_list (dn 2)) ?a"
  have ab: "?a \<le> ?b" "\<forall>x \<in> set (tps_list (dn 2)). x \<le> ?b"
    using fold_max_le_iff[of "tps_list (dn 2)" ?a ?b] by simp_all
  have a: "\<forall>x \<in> set (tps_list (dn 1)). x \<le> ?a"
    using fold_max_le_iff[of "tps_list (dn 1)" 0 ?a] by simp
  have c: "?b \<le> liv_top dn obs" "\<forall>x \<in> set (map obs_end obs). x \<le> liv_top dn obs"
    using fold_max_le_iff[of "map obs_end obs" ?b "liv_top dn obs"] unfolding liv_top_def by simp_all
  show "x \<in> set_of (dn 1) \<Longrightarrow> x \<le> liv_top dn obs" using a ab c by fastforce
  show "x \<in> set_of (dn 2) \<Longrightarrow> x \<le> liv_top dn obs" using ab c by fastforce
  show "ob \<in> set obs \<Longrightarrow> obs_end ob \<le> liv_top dn obs" using c by simp
qed

lemma liv_prep_Some:
  assumes "liv_prep dn obs = Some T"
  shows "T = map (tpi_of obs (set_of (dn 1)) (set_of (dn 2)) {}) [0..<liv_top dn obs + 3]"
    and "mono_upto obs (liv_top dn obs + 3)"
proof -
  have T: "T = info_walk obs (tps_list (dn 1)) (tps_list (dn 2)) 0 (liv_top dn obs + 3)"
    and m: "mono_tpis T"
    using assms unfolding liv_prep_def Let_def by (auto split: if_splits)
  show TT: "T = map (tpi_of obs (set_of (dn 1)) (set_of (dn 2)) {}) [0..<liv_top dn obs + 3]"
    unfolding T by (rule trans[OF info_walk_eq[of "[]" 0 obs obs "tps_list (dn 1)" "tps_list (dn 2)" "set_of (dn 1)" "set_of (dn 2)"]]) (simp_all add: sorted_tps_list)
  show "mono_upto obs (liv_top dn obs + 3)"
    by (rule mono_tpis_upto) (use m TT in simp)
qed

lemma with_bk_tpi_of:
  assumes "\<And>k. P (tpi_of obs S1 S2 {} k) \<longleftrightarrow> k \<in> Bk"
  shows "with_bk P (map (tpi_of obs S1 S2 {}) xs) = map (tpi_of obs S1 S2 Bk) xs"
  using assms unfolding with_bk_def by (simp add: tpi_of_def)

lemma liv_bound_le_top:
  assumes "\<forall>z \<in> set zs. z \<le> liv_top dn obs" and "p \<le> liv_top dn obs"
  shows "liv_bound obs (tps_list (dn 1) @ tps_list (dn 2) @ zs) p \<le> Suc (liv_top dn obs)"
proof -
  let ?M = "liv_top dn obs"
  have ws: "\<forall>x \<in> set (tps_list (dn 1) @ tps_list (dn 2) @ zs). x \<le> ?M"
    using assms(1) liv_top_ge(1,2)[of _ dn obs] by auto
  have f1: "fold max (tps_list (dn 1) @ tps_list (dn 2) @ zs) p \<le> ?M"
    using fold_max_le_iff[of "tps_list (dn 1) @ tps_list (dn 2) @ zs" p ?M] ws assms(2) by blast
  have "fold max (map obs_end obs) (fold max (tps_list (dn 1) @ tps_list (dn 2) @ zs) p) \<le> ?M"
    using fold_max_le_iff[of "map obs_end obs" "fold max (tps_list (dn 1) @ tps_list (dn 2) @ zs) p" ?M]
      f1 liv_top_ge(3)[of _ obs dn] by auto
  thus ?thesis unfolding liv_bound_def by simp
qed

lemma live_fast_eq:
  assumes G: "liv_prep dn obs = Some T" and p: "p \<le> liv_top dn obs"
      and zs: "\<forall>z \<in> set zs. z \<le> liv_top dn obs"
      and P: "\<And>k. P (tpi_of obs (set_of (dn 1)) (set_of (dn 2)) {} k) \<longleftrightarrow> k \<in> set zs"
  shows "live_pt mode I obs (set_of (dn 1)) (set_of (dn 2)) (set zs) p \<longleftrightarrow>
     p \<in> set (live_list (mode = Temporal.Past) I (with_bk P T))"
proof -
  have b: "liv_bound obs (tps_list (dn 1) @ tps_list (dn 2) @ zs) p < liv_top dn obs + 3"
    using liv_bound_le_top[OF zs p] by simp
  show ?thesis
    using live_pt_by_list[OF liv_prep_Some(2)[OF G] b, of mode I]
    unfolding liv_prep_Some(1)[OF G] with_bk_tpi_of[of P, OF P] by simp
qed

lemma keep_fast_eq:
  assumes G: "liv_prep dn obs = Some T" and j: "j \<le> liv_top dn obs"
      and zs: "\<forall>z \<in> set zs. z \<le> liv_top dn obs"
      and P: "\<And>k. P (tpi_of obs (set_of (dn 1)) (set_of (dn 2)) {} k) \<longleftrightarrow> k \<in> set zs"
  shows "keep_wit mode I obs (set_of (dn 1)) (set_of (dn 2)) (set zs) j \<longleftrightarrow>
     j \<in> set (keep_list (mode = Temporal.Past) I (with_bk P T))"
proof -
  have b: "Suc (liv_bound obs (tps_list (dn 1) @ tps_list (dn 2) @ zs) j) < liv_top dn obs + 3"
    using liv_bound_le_top[OF zs j] by simp
  show ?thesis
    using keep_wit_by_list[OF liv_prep_Some(2)[OF G] b, of mode I]
    unfolding liv_prep_Some(1)[OF G] with_bk_tpi_of[of P, OF P] by simp
qed

lemma live_l_fast:
  assumes G: "liv_prep dn obs = Some T" and p: "p \<le> liv_top dn obs"
      and zs: "set zs \<subseteq> set_of (dn 1)"
      and P: "\<And>k. P (tpi_of obs (set_of (dn 1)) (set_of (dn 2)) {} k) \<longleftrightarrow> k \<in> set zs"
  shows "live_pt_l mode I obs (tps_list (dn 1)) (tps_list (dn 2)) zs p \<longleftrightarrow>
     p \<in> set (live_list (mode = Temporal.Past) I (with_bk P T))"
  unfolding live_pt_l_def set_tps_list
  by (rule live_fast_eq[OF G p _ P]) (use zs liv_top_ge(1) in blast)

lemma keep_l_fast:
  assumes G: "liv_prep dn obs = Some T" and j: "j \<le> liv_top dn obs"
      and zs: "set zs \<subseteq> set_of (dn 1)"
      and P: "\<And>k. P (tpi_of obs (set_of (dn 1)) (set_of (dn 2)) {} k) \<longleftrightarrow> k \<in> set zs"
  shows "keep_wit_l mode I obs (tps_list (dn 1)) (tps_list (dn 2)) zs j \<longleftrightarrow>
     j \<in> set (keep_list (mode = Temporal.Past) I (with_bk P T))"
  unfolding keep_wit_l_def set_tps_list
  by (rule keep_fast_eq[OF G j _ P]) (use zs liv_top_ge(1) in blast)

subsection \<open>The code equations\<close>

declare op_LA_code [code del]

lemma op_LA_fast [code]:
  "op_LA I dn obs sats =
     (let M = liv_top dn obs; G = liv_prep dn obs
      in (\<lambda>a. let st = stored_alphas sats a in
            case G of
              None \<Rightarrow> live_pt_l Temporal.Past I obs (tps_list (dn 1)) (tps_list (dn 2))
                        (filter (\<lambda>k. k \<notin> st) (tps_list (dn 1)))
            | Some T \<Rightarrow>
                (let L = set (live_list True I (with_bk (\<lambda>r. tpi_s1 r \<and> tpi_k r \<notin> st) T))
                 in (\<lambda>p. if p \<le> M then p \<in> L
                         else live_pt_l Temporal.Past I obs (tps_list (dn 1)) (tps_list (dn 2))
                                (filter (\<lambda>k. k \<notin> st) (tps_list (dn 1))) p))))"
proof (intro ext)
  fix a p
  let ?zs = "filter (\<lambda>k. k \<notin> stored_alphas sats a) (tps_list (dn 1))"
  have base: "op_LA I dn obs sats a p = live_pt_l Temporal.Past I obs (tps_list (dn 1)) (tps_list (dn 2)) ?zs p"
    by (simp add: op_LA_code)
  have fast: "live_pt_l Temporal.Past I obs (tps_list (dn 1)) (tps_list (dn 2)) ?zs p \<longleftrightarrow>
      p \<in> set (live_list True I (with_bk (\<lambda>r. tpi_s1 r \<and> tpi_k r \<notin> stored_alphas sats a) T))"
    if "liv_prep dn obs = Some T" "p \<le> liv_top dn obs" for T
    using live_l_fast[OF that, of ?zs "\<lambda>r. tpi_s1 r \<and> tpi_k r \<notin> stored_alphas sats a" Temporal.Past I]
    by auto
  show "op_LA I dn obs sats a p = (let M = liv_top dn obs; G = liv_prep dn obs
      in (\<lambda>a. let st = stored_alphas sats a in
            case G of
              None \<Rightarrow> live_pt_l Temporal.Past I obs (tps_list (dn 1)) (tps_list (dn 2))
                        (filter (\<lambda>k. k \<notin> st) (tps_list (dn 1)))
            | Some T \<Rightarrow>
                (let L = set (live_list True I (with_bk (\<lambda>r. tpi_s1 r \<and> tpi_k r \<notin> st) T))
                 in (\<lambda>p. if p \<le> M then p \<in> L
                         else live_pt_l Temporal.Past I obs (tps_list (dn 1)) (tps_list (dn 2))
                                (filter (\<lambda>k. k \<notin> st) (tps_list (dn 1))) p)))) a p"
    unfolding base by (cases "liv_prep dn obs") (auto simp: Let_def fast)
qed

declare op_LB_code [code del]

lemma op_LB_fast [code]:
  "op_LB I dn obs sats =
     (let M = liv_top dn obs; G = liv_prep dn obs
      in (\<lambda>a. let st = stored_alphas sats a in
            case G of
              None \<Rightarrow> keep_wit_l Temporal.Past I obs (tps_list (dn 1)) (tps_list (dn 2))
                        (filter (\<lambda>k. k \<notin> st) (tps_list (dn 1)))
            | Some T \<Rightarrow>
                (let K = set (keep_list True I (with_bk (\<lambda>r. tpi_s1 r \<and> tpi_k r \<notin> st) T))
                 in (\<lambda>j. if j \<le> M then j \<in> K
                         else keep_wit_l Temporal.Past I obs (tps_list (dn 1)) (tps_list (dn 2))
                                (filter (\<lambda>k. k \<notin> st) (tps_list (dn 1))) j))))"
proof (intro ext)
  fix a j
  let ?zs = "filter (\<lambda>k. k \<notin> stored_alphas sats a) (tps_list (dn 1))"
  have base: "op_LB I dn obs sats a j = keep_wit_l Temporal.Past I obs (tps_list (dn 1)) (tps_list (dn 2)) ?zs j"
    by (simp add: op_LB_code)
  have fast: "keep_wit_l Temporal.Past I obs (tps_list (dn 1)) (tps_list (dn 2)) ?zs j \<longleftrightarrow>
      j \<in> set (keep_list True I (with_bk (\<lambda>r. tpi_s1 r \<and> tpi_k r \<notin> stored_alphas sats a) T))"
    if "liv_prep dn obs = Some T" "j \<le> liv_top dn obs" for T
    using keep_l_fast[OF that, of ?zs "\<lambda>r. tpi_s1 r \<and> tpi_k r \<notin> stored_alphas sats a" Temporal.Past I]
    by auto
  show "op_LB I dn obs sats a j = (let M = liv_top dn obs; G = liv_prep dn obs
      in (\<lambda>a. let st = stored_alphas sats a in
            case G of
              None \<Rightarrow> keep_wit_l Temporal.Past I obs (tps_list (dn 1)) (tps_list (dn 2))
                        (filter (\<lambda>k. k \<notin> st) (tps_list (dn 1)))
            | Some T \<Rightarrow>
                (let K = set (keep_list True I (with_bk (\<lambda>r. tpi_s1 r \<and> tpi_k r \<notin> st) T))
                 in (\<lambda>j. if j \<le> M then j \<in> K
                         else keep_wit_l Temporal.Past I obs (tps_list (dn 1)) (tps_list (dn 2))
                                (filter (\<lambda>k. k \<notin> st) (tps_list (dn 1))) j)))) a j"
    unfolding base by (cases "liv_prep dn obs") (auto simp: Let_def fast)
qed

declare op_LA_fut_code [code del]

lemma op_LA_fut_fast [code]:
  "op_LA_fut I dn obs sats =
     (let M = liv_top dn obs; G = liv_prep dn obs
      in (\<lambda>a. let st = stored_alphas sats a in
            case G of
              None \<Rightarrow> live_pt_l Temporal.Future I obs (tps_list (dn 1)) (tps_list (dn 2))
                        (filter (\<lambda>k. k \<notin> st) (tps_list (dn 1)))
            | Some T \<Rightarrow>
                (let L = set (live_list False I (with_bk (\<lambda>r. tpi_s1 r \<and> tpi_k r \<notin> st) T))
                 in (\<lambda>p. if p \<le> M then p \<in> L
                         else live_pt_l Temporal.Future I obs (tps_list (dn 1)) (tps_list (dn 2))
                                (filter (\<lambda>k. k \<notin> st) (tps_list (dn 1))) p))))"
proof (intro ext)
  fix a p
  let ?zs = "filter (\<lambda>k. k \<notin> stored_alphas sats a) (tps_list (dn 1))"
  have base: "op_LA_fut I dn obs sats a p = live_pt_l Temporal.Future I obs (tps_list (dn 1)) (tps_list (dn 2)) ?zs p"
    by (simp add: op_LA_fut_code)
  have fast: "live_pt_l Temporal.Future I obs (tps_list (dn 1)) (tps_list (dn 2)) ?zs p \<longleftrightarrow>
      p \<in> set (live_list False I (with_bk (\<lambda>r. tpi_s1 r \<and> tpi_k r \<notin> stored_alphas sats a) T))"
    if "liv_prep dn obs = Some T" "p \<le> liv_top dn obs" for T
    using live_l_fast[OF that, of ?zs "\<lambda>r. tpi_s1 r \<and> tpi_k r \<notin> stored_alphas sats a" Temporal.Future I]
    by auto
  show "op_LA_fut I dn obs sats a p = (let M = liv_top dn obs; G = liv_prep dn obs
      in (\<lambda>a. let st = stored_alphas sats a in
            case G of
              None \<Rightarrow> live_pt_l Temporal.Future I obs (tps_list (dn 1)) (tps_list (dn 2))
                        (filter (\<lambda>k. k \<notin> st) (tps_list (dn 1)))
            | Some T \<Rightarrow>
                (let L = set (live_list False I (with_bk (\<lambda>r. tpi_s1 r \<and> tpi_k r \<notin> st) T))
                 in (\<lambda>p. if p \<le> M then p \<in> L
                         else live_pt_l Temporal.Future I obs (tps_list (dn 1)) (tps_list (dn 2))
                                (filter (\<lambda>k. k \<notin> st) (tps_list (dn 1))) p)))) a p"
    unfolding base by (cases "liv_prep dn obs") (auto simp: Let_def fast)
qed

declare op_LB_fut_code [code del]

lemma op_LB_fut_fast [code]:
  "op_LB_fut I dn obs sats =
     (let M = liv_top dn obs; G = liv_prep dn obs
      in (\<lambda>a. let st = stored_alphas sats a in
            case G of
              None \<Rightarrow> keep_wit_l Temporal.Future I obs (tps_list (dn 1)) (tps_list (dn 2))
                        (filter (\<lambda>k. k \<notin> st) (tps_list (dn 1)))
            | Some T \<Rightarrow>
                (let K = set (keep_list False I (with_bk (\<lambda>r. tpi_s1 r \<and> tpi_k r \<notin> st) T))
                 in (\<lambda>j. if j \<le> M then j \<in> K
                         else keep_wit_l Temporal.Future I obs (tps_list (dn 1)) (tps_list (dn 2))
                                (filter (\<lambda>k. k \<notin> st) (tps_list (dn 1))) j))))"
proof (intro ext)
  fix a j
  let ?zs = "filter (\<lambda>k. k \<notin> stored_alphas sats a) (tps_list (dn 1))"
  have base: "op_LB_fut I dn obs sats a j = keep_wit_l Temporal.Future I obs (tps_list (dn 1)) (tps_list (dn 2)) ?zs j"
    by (simp add: op_LB_fut_code)
  have fast: "keep_wit_l Temporal.Future I obs (tps_list (dn 1)) (tps_list (dn 2)) ?zs j \<longleftrightarrow>
      j \<in> set (keep_list False I (with_bk (\<lambda>r. tpi_s1 r \<and> tpi_k r \<notin> stored_alphas sats a) T))"
    if "liv_prep dn obs = Some T" "j \<le> liv_top dn obs" for T
    using keep_l_fast[OF that, of ?zs "\<lambda>r. tpi_s1 r \<and> tpi_k r \<notin> stored_alphas sats a" Temporal.Future I]
    by auto
  show "op_LB_fut I dn obs sats a j = (let M = liv_top dn obs; G = liv_prep dn obs
      in (\<lambda>a. let st = stored_alphas sats a in
            case G of
              None \<Rightarrow> keep_wit_l Temporal.Future I obs (tps_list (dn 1)) (tps_list (dn 2))
                        (filter (\<lambda>k. k \<notin> st) (tps_list (dn 1)))
            | Some T \<Rightarrow>
                (let K = set (keep_list False I (with_bk (\<lambda>r. tpi_s1 r \<and> tpi_k r \<notin> st) T))
                 in (\<lambda>j. if j \<le> M then j \<in> K
                         else keep_wit_l Temporal.Future I obs (tps_list (dn 1)) (tps_list (dn 2))
                                (filter (\<lambda>k. k \<notin> st) (tps_list (dn 1))) j)))) a j"
    unfolding base by (cases "liv_prep dn obs") (auto simp: Let_def fast)
qed

declare op_LB_neg_code [code del]

lemma op_LB_neg_fast [code]:
  "op_LB_neg mode I dn obs sats =
     (let M = liv_top dn obs; G = liv_prep dn obs
      in (\<lambda>a. let st = stored_alphas sats a in
            case G of
              None \<Rightarrow> keep_wit_l mode I obs (tps_list (dn 1)) (tps_list (dn 2))
                        (filter (\<lambda>k. k \<in> st) (tps_list (dn 1)))
            | Some T \<Rightarrow>
                (let K = set (keep_list (mode = Temporal.Past) I (with_bk (\<lambda>r. tpi_s1 r \<and> tpi_k r \<in> st) T))
                 in (\<lambda>j. if j \<le> M then j \<in> K
                         else keep_wit_l mode I obs (tps_list (dn 1)) (tps_list (dn 2))
                                (filter (\<lambda>k. k \<in> st) (tps_list (dn 1))) j))))"
proof (intro ext)
  fix a j
  let ?zs = "filter (\<lambda>k. k \<in> stored_alphas sats a) (tps_list (dn 1))"
  have base: "op_LB_neg mode I dn obs sats a j = keep_wit_l mode I obs (tps_list (dn 1)) (tps_list (dn 2)) ?zs j"
    by (simp add: op_LB_neg_code)
  have fast: "keep_wit_l mode I obs (tps_list (dn 1)) (tps_list (dn 2)) ?zs j \<longleftrightarrow>
      j \<in> set (keep_list (mode = Temporal.Past) I (with_bk (\<lambda>r. tpi_s1 r \<and> tpi_k r \<in> stored_alphas sats a) T))"
    if "liv_prep dn obs = Some T" "j \<le> liv_top dn obs" for T
    using keep_l_fast[OF that, of ?zs "\<lambda>r. tpi_s1 r \<and> tpi_k r \<in> stored_alphas sats a" mode I]
    by auto
  show "op_LB_neg mode I dn obs sats a j = (let M = liv_top dn obs; G = liv_prep dn obs
      in (\<lambda>a. let st = stored_alphas sats a in
            case G of
              None \<Rightarrow> keep_wit_l mode I obs (tps_list (dn 1)) (tps_list (dn 2))
                        (filter (\<lambda>k. k \<in> st) (tps_list (dn 1)))
            | Some T \<Rightarrow>
                (let K = set (keep_list (mode = Temporal.Past) I (with_bk (\<lambda>r. tpi_s1 r \<and> tpi_k r \<in> st) T))
                 in (\<lambda>j. if j \<le> M then j \<in> K
                         else keep_wit_l mode I obs (tps_list (dn 1)) (tps_list (dn 2))
                                (filter (\<lambda>k. k \<in> st) (tps_list (dn 1))) j)))) a j"
    unfolding base by (cases "liv_prep dn obs") (auto simp: Let_def fast)
qed

declare neg_LP_code [code del]

lemma neg_LP_fast [code]:
  "neg_LP mode I dn obs =
     (let M = liv_top dn obs
      in case liv_prep dn obs of
           None \<Rightarrow> live_pt_l mode I obs (tps_list (dn 1)) (tps_list (dn 2)) []
         | Some T \<Rightarrow>
             (let L = set (live_list (mode = Temporal.Past) I T)
              in (\<lambda>p. if p \<le> M then p \<in> L
                      else live_pt_l mode I obs (tps_list (dn 1)) (tps_list (dn 2)) [] p)))"
proof (intro ext)
  fix p
  have base: "neg_LP mode I dn obs p = live_pt_l mode I obs (tps_list (dn 1)) (tps_list (dn 2)) [] p"
    by (simp add: neg_LP_code)
  have wb: "with_bk (\<lambda>r. False) T = T" if "liv_prep dn obs = Some T" for T
    using liv_prep_Some(1)[OF that] by (simp add: with_bk_def tpi_of_def)
  have fast: "live_pt_l mode I obs (tps_list (dn 1)) (tps_list (dn 2)) [] p \<longleftrightarrow>
      p \<in> set (live_list (mode = Temporal.Past) I T)"
    if "liv_prep dn obs = Some T" "p \<le> liv_top dn obs" for T
    using live_l_fast[OF that, of "[]" "\<lambda>r. False" mode I] wb[OF that(1)] by simp
  show "neg_LP mode I dn obs p = (let M = liv_top dn obs
      in case liv_prep dn obs of
           None \<Rightarrow> live_pt_l mode I obs (tps_list (dn 1)) (tps_list (dn 2)) []
         | Some T \<Rightarrow>
             (let L = set (live_list (mode = Temporal.Past) I T)
              in (\<lambda>p. if p \<le> M then p \<in> L
                      else live_pt_l mode I obs (tps_list (dn 1)) (tps_list (dn 2)) [] p))) p"
    unfolding base by (cases "liv_prep dn obs") (auto simp: Let_def fast)
qed

declare neg_run_code [code del]

lemma neg_run_fast [code]:
  "neg_run mode I dn obs P t =
     (let M = liv_top dn obs; Ps = set P
      in case liv_prep dn obs of
           None \<Rightarrow> filter (\<lambda>k. k \<notin> Ps \<and>
                     live_pt_l mode I obs (tps_list (dn 1)) (tps_list (dn 2)) (filter (\<lambda>k. k \<in> Ps) (tps_list (dn 1))) k)
                   (tps_list t)
         | Some T \<Rightarrow>
             (let L = set (live_list (mode = Temporal.Past) I (with_bk (\<lambda>r. tpi_s1 r \<and> tpi_k r \<in> Ps) T))
              in filter (\<lambda>k. k \<notin> Ps \<and>
                   (if k \<le> M then k \<in> L
                    else live_pt_l mode I obs (tps_list (dn 1)) (tps_list (dn 2))
                           (filter (\<lambda>k. k \<in> Ps) (tps_list (dn 1))) k))
                 (tps_list t)))"
proof -
  let ?zs = "filter (\<lambda>k. k \<in> set P) (tps_list (dn 1))"
  have fast: "live_pt_l mode I obs (tps_list (dn 1)) (tps_list (dn 2)) ?zs k \<longleftrightarrow>
      k \<in> set (live_list (mode = Temporal.Past) I (with_bk (\<lambda>r. tpi_s1 r \<and> tpi_k r \<in> set P) T))"
    if "liv_prep dn obs = Some T" "k \<le> liv_top dn obs" for T k
    using live_l_fast[OF that, of ?zs "\<lambda>r. tpi_s1 r \<and> tpi_k r \<in> set P" mode I] by auto
  show ?thesis
    unfolding neg_run_code
    by (cases "liv_prep dn obs") (auto simp: Let_def fast intro!: filter_cong)
qed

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
  pVal pTS pStl oVal oStl
  (* the monitor *)
  wf_tra fv_tra build step steps
  in OCaml module_name OOOMon file_prefix "ooomon"

end
