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
