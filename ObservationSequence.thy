theory ObservationSequence
  imports "HOL-Library.Extended_Nat"
begin

type_synonym tp = "nat"
type_synonym ts = "nat"

datatype obs = Literal tp ts | Interval tp ts tp ts | InfInterval tp ts
type_synonym obs_seq = "obs list"

fun to_ts_range :: "obs \<Rightarrow> nat \<times> enat" where
  "to_ts_range (Literal _ ts)     = (ts, ts)"
| "to_ts_range (Interval _ a _ b) = (a, b)"
| "to_ts_range (InfInterval _ a)  = (a, \<infinity>)"

fun inside_tp :: "tp \<Rightarrow> obs \<Rightarrow> bool" where
  "inside_tp tp interval = (case interval of
          Literal a x \<Rightarrow> (a = tp)
        | Interval a x b y \<Rightarrow> (tp \<ge> a \<and> tp \<le> b)
        | InfInterval a x \<Rightarrow> (tp \<ge> a))"

definition approximate_ts :: "tp \<Rightarrow> obs_seq \<Rightarrow> (nat \<times> enat)" where
  "approximate_ts tp obs = to_ts_range (the (find (\<lambda>ob. inside_tp tp ob) obs))"


definition between :: "enat \<Rightarrow> enat \<Rightarrow> nat \<Rightarrow> bool" where
  "between low up val \<equiv> (case low of \<infinity> \<Rightarrow> False | enat m \<Rightarrow> val \<ge> m) \<and> (case up of \<infinity> \<Rightarrow> True | enat n \<Rightarrow> val \<le> n)"

lemma between_introI: "lo \<le> enat t \<Longrightarrow> enat t \<le> up \<Longrightarrow> between lo up t"
  by (auto simp: between_def split: enat.splits)

definition acc_merge :: "nat \<Rightarrow> nat \<Rightarrow> (nat \<times> nat) option \<Rightarrow> (nat \<times> nat) option" where
  "acc_merge low up acc = (case acc of
      None \<Rightarrow> Some (low, up)
    | Some (l, u) \<Rightarrow> Some (min low l, max u up)    
)"

fun find_assoc_tps_inner :: "enat \<Rightarrow> enat \<Rightarrow> obs_seq \<Rightarrow> (nat \<times> nat) option \<Rightarrow> (nat \<times> nat) option" where
  "find_assoc_tps_inner low up [] acc = acc"
| "find_assoc_tps_inner low up (x#xs) acc = (case x of 
    Literal tp ts \<Rightarrow> 
      find_assoc_tps_inner low up xs (if between low up ts then acc_merge tp tp acc else acc)
  | Interval l_tp l_ts u_tp u_ts \<Rightarrow> find_assoc_tps_inner low up xs (if between low up l_ts \<and> between low up u_ts 
                     then acc_merge l_tp u_tp acc else acc)
  | InfInterval tp ts \<Rightarrow> find_assoc_tps_inner low up xs (if between low up ts \<and> up = \<infinity> then acc_merge tp tp acc else acc))"

(* used *)
definition associated_time_points :: "enat \<Rightarrow> enat \<Rightarrow> obs_seq \<Rightarrow> (nat \<times> nat) option" where
  "associated_time_points low up obs = find_assoc_tps_inner low up obs None"

fun qtps :: "enat \<Rightarrow> enat \<Rightarrow> obs \<Rightarrow> nat set" where
  "qtps low up (Literal tp ts)               = (if between low up ts then {tp} else {})"
| "qtps low up (Interval l_tp l_ts u_tp u_ts) = (if between low up l_ts \<and> between low up u_ts then {l_tp, u_tp} else {})"
| "qtps low up (InfInterval tp ts)           = (if between low up ts \<and> up = \<infinity> then {tp} else {})"

definition "qtps_seq low up obs = (\<Union>ob \<in> set obs. qtps low up ob)"

lemma qtps_finite[simp]: "finite (qtps low up ob)"          by (cases ob) auto
lemma qtps_seq_finite[simp]: "finite (qtps_seq low up obs)" by (auto simp: qtps_seq_def)
lemma qtps_seq_Nil[simp]: "qtps_seq low up [] = {}"         by (simp add: qtps_seq_def)
lemma qtps_seq_Cons: "qtps_seq low up (x # xs) = qtps low up x \<union> qtps_seq low up xs"
  by (simp add: qtps_seq_def)

lemma find_assoc_tps_inner_acc_mono:
  "find_assoc_tps_inner low up obs (Some (l, u)) = Some (a, b) \<Longrightarrow> a \<le> l \<and> u \<le> b"
proof (induct obs arbitrary: l u)
  case Nil
  thus ?case by simp
next
  case (Cons x xs)
  show ?case
  proof (cases x)
    case (Literal n t)
    show ?thesis
    proof (cases "between low up t")
      case True
      from True Cons.prems Literal
      have "find_assoc_tps_inner low up xs (Some (min n l, max u n)) = Some (a, b)"
        by (simp add: acc_merge_def)
      with Cons.hyps[of "min n l" "max u n"]
      show ?thesis by (meson min.cobounded2 max.cobounded1 dual_order.trans)
    next
      case False
      from False Cons.prems Literal
      have "find_assoc_tps_inner low up xs (Some (l, u)) = Some (a, b)" by simp
      with Cons.hyps[of l u] show ?thesis by blast
    qed
  next
    case (Interval n1 t1 n2 t2)
    show ?thesis
    proof (cases "between low up t1 \<and> between low up t2")
      case True
      from True Cons.prems Interval
      have "find_assoc_tps_inner low up xs (Some (min n1 l, max u n2)) = Some (a, b)"
        by (simp add: acc_merge_def)
      with Cons.hyps[of "min n1 l" "max u n2"]
      show ?thesis by (meson min.cobounded2 max.cobounded1 dual_order.trans)
    next
      case False
      from False Cons.prems Interval
      have "find_assoc_tps_inner low up xs (Some (l, u)) = Some (a, b)" by auto
      with Cons.hyps[of l u] show ?thesis by blast
    qed
  next
    case (InfInterval n t)
    show ?thesis
    proof (cases "between low up t \<and> up = \<infinity>")
      case True
      from Cons.prems InfInterval
      have "find_assoc_tps_inner low up xs (Some (min n l, max u n)) = Some (a, b)"
        by (simp add: acc_merge_def if_P[OF True])
      with Cons.hyps[of "min n l" "max u n"]
      show ?thesis by (meson min.cobounded2 max.cobounded1 dual_order.trans)
    next
      case False
      from Cons.prems InfInterval
      have "find_assoc_tps_inner low up xs (Some (l, u)) = Some (a, b)" by (simp add: if_not_P[OF False])
      with Cons.hyps[of l u] show ?thesis by blast
    qed
  qed
qed


fun wf_obs :: "obs \<Rightarrow> bool" where
  "wf_obs (Interval l_tp l_ts u_tp u_ts) = (l_tp \<le> u_tp \<and> l_ts \<le> u_ts)"
| "wf_obs _ = True"

fun obs_start :: "obs \<Rightarrow> nat" where
  "obs_start (Literal a _) = a"
| "obs_start (Interval a _ _ _) = a"
| "obs_start (InfInterval a _) = a"

fun obs_end :: "obs \<Rightarrow> nat" where
  "obs_end (Literal a _) = a"
| "obs_end (Interval _ _ b _) = b"
| "obs_end (InfInterval a _) = a"

fun is_Inf :: "obs \<Rightarrow> bool" where
  "is_Inf (InfInterval _ _) = True"
| "is_Inf _ = False"

lemma acc_merge_lb: "acc_merge lo hi acc = Some (l', u') \<Longrightarrow> l' \<le> lo \<and> hi \<le> u'"
  by (cases acc) (auto simp: acc_merge_def)

lemma qualifying_bound:
  assumes "find_assoc_tps_inner low up xs (acc_merge LO HI acc) = Some (a, b)"
      and "LO \<le> tp" "tp \<le> HI"
  shows "a \<le> tp \<and> tp \<le> b"
proof -
  obtain l' u' where m: "acc_merge LO HI acc = Some (l', u')"
    by (cases acc) (auto simp: acc_merge_def)
  from acc_merge_lb[OF m] have lb: "l' \<le> LO" "HI \<le> u'" by auto
  from assms(1) m have "find_assoc_tps_inner low up xs (Some (l', u')) = Some (a, b)" by simp
  from find_assoc_tps_inner_acc_mono[OF this] have "a \<le> l'" "u' \<le> b" by auto
  with lb assms(2,3) show ?thesis by (meson order_trans)
qed

lemma find_assoc_tps_inner_bounds:
  "list_all wf_obs obs \<Longrightarrow> find_assoc_tps_inner low up obs acc = Some (a, b) \<Longrightarrow>
   tp \<in> qtps_seq low up obs \<Longrightarrow> a \<le> tp \<and> tp \<le> b"
proof (induct obs arbitrary: acc)
  case Nil
  thus ?case by simp
next
  case (Cons x xs)
  have wf_xs: "list_all wf_obs xs" using Cons.prems(1) by simp
  from Cons.prems(3) have disj: "tp \<in> qtps low up x \<or> tp \<in> qtps_seq low up xs"
    by (simp add: qtps_seq_Cons)
  show ?case
  proof (cases x)
    case (Literal n t)
    show ?thesis
    proof (cases "between low up t")
      case True
      have rec: "find_assoc_tps_inner low up xs (acc_merge n n acc) = Some (a, b)"
        using True Literal Cons.prems(2) by simp
      from disj True Literal have "tp = n \<or> tp \<in> qtps_seq low up xs" by auto
      thus ?thesis
      proof (elim disjE)
        assume "tp = n" thus ?thesis using qualifying_bound[OF rec] by auto
      next
        assume "tp \<in> qtps_seq low up xs" thus ?thesis using Cons.hyps[OF wf_xs rec] by blast
      qed
    next
      case False
      have rec: "find_assoc_tps_inner low up xs acc = Some (a, b)"
        using False Literal Cons.prems(2) by simp
      from disj False Literal have "tp \<in> qtps_seq low up xs" by auto
      thus ?thesis using Cons.hyps[OF wf_xs rec] by blast
    qed
  next
    case (Interval n1 t1 n2 t2)
    have wf_x: "n1 \<le> n2" using Cons.prems(1) Interval by simp
    show ?thesis
    proof (cases "between low up t1 \<and> between low up t2")
      case True
      have rec: "find_assoc_tps_inner low up xs (acc_merge n1 n2 acc) = Some (a, b)"
        using True Interval Cons.prems(2) by simp
      from disj True Interval have "tp = n1 \<or> tp = n2 \<or> tp \<in> qtps_seq low up xs" by auto
      thus ?thesis
      proof (elim disjE)
        assume "tp = n1" thus ?thesis using qualifying_bound[OF rec] wf_x by auto
      next
        assume "tp = n2" thus ?thesis using qualifying_bound[OF rec] wf_x by auto
      next
        assume "tp \<in> qtps_seq low up xs" thus ?thesis using Cons.hyps[OF wf_xs rec] by blast
      qed
    next
      case False
      have rec: "find_assoc_tps_inner low up xs acc = Some (a, b)"
        using False Interval Cons.prems(2) by auto
      from disj False Interval have "tp \<in> qtps_seq low up xs" by auto
      thus ?thesis using Cons.hyps[OF wf_xs rec] by blast
    qed
  next
    case (InfInterval n t)
    show ?thesis
    proof (cases "between low up t \<and> up = \<infinity>")
      case True
      have rec: "find_assoc_tps_inner low up xs (acc_merge n n acc) = Some (a, b)"
        using InfInterval Cons.prems(2) by (simp add: if_P[OF True])
      from disj InfInterval have "tp = n \<or> tp \<in> qtps_seq low up xs" by (auto simp: if_P[OF True])
      thus ?thesis
      proof (elim disjE)
        assume "tp = n" thus ?thesis using qualifying_bound[OF rec] by auto
      next
        assume "tp \<in> qtps_seq low up xs" thus ?thesis using Cons.hyps[OF wf_xs rec] by blast
      qed
    next
      case False
      have rec: "find_assoc_tps_inner low up xs acc = Some (a, b)"
        using InfInterval Cons.prems(2) by (simp add: if_not_P[OF False])
      from disj InfInterval have "tp \<in> qtps_seq low up xs" by (auto simp: if_not_P[OF False])
      thus ?thesis using Cons.hyps[OF wf_xs rec] by blast
    qed
  qed
qed

lemma between_subsume:
  assumes "lo1 \<le> loj" "loj \<le> lo2" "up1 \<le> upj" "upj \<le> up2"
      and "between lo1 up1 ts" and "between lo2 up2 ts"
  shows "between loj upj ts"
  using assms by (auto simp: between_def enat_ile split: enat.splits)

definition "literal_seq obs \<equiv> list_all (\<lambda>i. \<exists>p t. i = Literal p t) obs"

definition obs_lt :: "obs \<Rightarrow> obs \<Rightarrow> bool" where
"obs_lt o1 o2 = (
  let (a,x) = (case o1 of Literal a x \<Rightarrow> (a,x) | Interval _ _ b y \<Rightarrow> (b,y) | InfInterval a x \<Rightarrow> (a,\<infinity>)) in
  let (b,y) = (case o2 of Literal a x \<Rightarrow> (a,x) | Interval a x _ _ \<Rightarrow> (a,x) | InfInterval a x \<Rightarrow> (a,x)) in
  a < b \<and> x \<le> y
)"

fun obs_sorted where
  "obs_sorted (o1#o2#os) = (obs_lt o1 o2 \<and> obs_sorted (o2#os))" |
  "obs_sorted _ = True"

lemma obs_sorted_literal_dom:
  "obs_sorted (Literal p t # rest) \<Longrightarrow> literal_seq rest \<Longrightarrow> Literal q s \<in> set rest \<Longrightarrow> p < q \<and> t \<le> s"
proof (induct rest arbitrary: p t)
  case Nil thus ?case by simp
next
  case (Cons o2 rest)
  from Cons.prems(2) obtain p2 t2 where o2: "o2 = Literal p2 t2" by (auto simp: literal_seq_def)
  have lt: "p < p2 \<and> t \<le> t2" using Cons.prems(1) o2 
    by (auto simp: obs_lt_def)
  from Cons.prems(3) o2 consider "q = p2 \<and> s = t2" | "Literal q s \<in> set rest" by auto
  thus ?case
  proof cases
    case 1 thus ?thesis using lt by auto
  next
    case 2
    have s1: "obs_sorted (Literal p2 t2 # rest)" using Cons.prems(1) o2 by simp
    have s2: "literal_seq rest" using Cons.prems(2) by (simp add: literal_seq_def)
    from Cons.hyps[OF s1 s2 2] have "p2 < q \<and> t2 \<le> s" .
    with lt show ?thesis by auto
  qed
qed

lemma literal_ts_mono:
  "obs_sorted obs \<Longrightarrow> literal_seq obs \<Longrightarrow>
   Literal q1 s1 \<in> set obs \<Longrightarrow> Literal q2 s2 \<in> set obs \<Longrightarrow> q1 \<le> q2 \<Longrightarrow> s1 \<le> s2"
proof (induct obs)
  case Nil thus ?case by simp
next
  case (Cons ob rest)
  from Cons.prems(2) obtain p t where ob: "ob = Literal p t" by (auto simp: literal_seq_def)
  have srt: "obs_sorted rest" using Cons.prems(1) by (cases rest) auto
  have lit: "literal_seq rest" using Cons.prems(2) by (simp add: literal_seq_def)
  have hd_sorted: "obs_sorted (Literal p t # rest)" using Cons.prems(1) ob by simp
  from Cons.prems(3) ob have m1: "(q1 = p \<and> s1 = t) \<or> Literal q1 s1 \<in> set rest" by auto
  from Cons.prems(4) ob have m2: "(q2 = p \<and> s2 = t) \<or> Literal q2 s2 \<in> set rest" by auto
  from m1 m2 show ?case
  proof (elim disjE)
    assume "q1 = p \<and> s1 = t" "q2 = p \<and> s2 = t" thus ?thesis by simp
  next
    assume A: "q1 = p \<and> s1 = t" and B: "Literal q2 s2 \<in> set rest"
    from obs_sorted_literal_dom[OF hd_sorted lit B] A show ?thesis by simp
  next
    assume A: "Literal q1 s1 \<in> set rest" and B: "q2 = p \<and> s2 = t"
    from obs_sorted_literal_dom[OF hd_sorted lit A] B Cons.prems(5) show ?thesis by simp
  next
    assume A: "Literal q1 s1 \<in> set rest" and B: "Literal q2 s2 \<in> set rest"
    from Cons.hyps[OF srt lit A B Cons.prems(5)] show ?thesis .
  qed
qed

lemma approximate_ts_mono:
  assumes "obs_sorted obs" "literal_seq obs"
      and "find (inside_tp j1) obs = Some ob1"
      and "find (inside_tp j2) obs = Some ob2"
      and "j1 \<le> j2"
  shows "fst (approximate_ts j1 obs) \<le> fst (approximate_ts j2 obs)
       \<and> snd (approximate_ts j1 obs) \<le> snd (approximate_ts j2 obs)"
proof -
  from find_Some_iff have c1: "inside_tp j1 ob1" "ob1 \<in> set obs" 
     apply auto
     apply (metis (lifting) assms(3) find_Some_iff inside_tp.simps)
    by (metis assms(3) find_Some_iff2 nth_mem)
  from find_Some_iff have c2: "inside_tp j2 ob2" "ob2 \<in> set obs" 
     apply auto
     apply (metis (lifting) assms(4) find_Some_iff inside_tp.simps)
    by (metis assms(4) find_Some_iff2 in_set_conv_nth)
  from c1(2) assms(2) obtain p1 t1 where e1: "ob1 = Literal p1 t1"
    by (auto simp: literal_seq_def list_all_iff)
  from c2(2) assms(2) obtain p2 t2 where e2: "ob2 = Literal p2 t2"
    by (auto simp: literal_seq_def list_all_iff)
  have j1: "p1 = j1" using c1(1) by (simp add: e1)
  have j2: "p2 = j2" using c2(1) by (simp add: e2)
  have m1: "Literal j1 t1 \<in> set obs" using c1(2) e1 j1 by simp
  have m2: "Literal j2 t2 \<in> set obs" using c2(2) e2 j2 by simp
  have le: "t1 \<le> t2" using literal_ts_mono[OF assms(1,2) m1 m2 assms(5)] .
  have a1: "approximate_ts j1 obs = (t1, t1)"
  proof -
    have f: "find (\<lambda>ob. inside_tp j1 ob) obs = Some ob1" using assms(3) 
      by auto (metis (mono_tags, lifting) find_cong inside_tp.elims(1))
    have "approximate_ts j1 obs = to_ts_range (the (find (\<lambda>ob. inside_tp j1 ob) obs))"
      by (simp add: approximate_ts_def)
    also have "\<dots> = to_ts_range ob1" using f by auto
    also have "\<dots> = (t1, t1)" by (simp add: e1)
    finally show ?thesis .
  qed
  have a2: "approximate_ts j2 obs = (t2, t2)"
  proof -
    have f: "find (\<lambda>ob. inside_tp j2 ob) obs = Some ob2" using assms(4) 
      by auto (metis (mono_tags, lifting) find_cong inside_tp.elims(1))
    have "approximate_ts j2 obs = to_ts_range (the (find (\<lambda>ob. inside_tp j2 ob) obs))"
      by (simp add: approximate_ts_def)
    also have "\<dots> = to_ts_range ob2" using f by auto
    also have "\<dots> = (t2, t2)" by (simp add: e2)
    finally show ?thesis .
  qed
  from le a1 a2 show ?thesis by simp
qed

lemma qtps_seq_literal_iff:
  assumes "literal_seq obs"
  shows "(tp \<in> qtps_seq lo up obs) = (\<exists>t. Literal tp t \<in> set obs \<and> between lo up t)"
proof
  assume "tp \<in> qtps_seq lo up obs"
  then obtain ob where ob: "ob \<in> set obs" "tp \<in> qtps lo up ob" by (auto simp: qtps_seq_def)
  from ob(1) assms obtain p t where e: "ob = Literal p t"
    by (auto simp: literal_seq_def list_all_iff)
  from ob(2) e have "tp = p \<and> between lo up t" by (auto split: if_splits)
  with e ob(1) show "\<exists>t. Literal tp t \<in> set obs \<and> between lo up t" by auto
next
  assume "\<exists>t. Literal tp t \<in> set obs \<and> between lo up t"
  then obtain t where "Literal tp t \<in> set obs" "between lo up t" by auto
  thus "tp \<in> qtps_seq lo up obs"
    by (auto simp: qtps_seq_def) force
qed

lemma qtps_subsume:
  assumes "obs_sorted obs" "literal_seq obs"
      and "lo1 \<le> loj" "loj \<le> lo2" "up1 \<le> upj" "upj \<le> up2"
      and "tp \<in> qtps_seq lo1 up1 obs" "tp \<in> qtps_seq lo2 up2 obs"
  shows "tp \<in> qtps_seq loj upj obs"
proof -
  obtain t1 where t1: "Literal tp t1 \<in> set obs" "between lo1 up1 t1"
    using assms(7) qtps_seq_literal_iff[OF assms(2)] by auto
  obtain t2 where t2: "Literal tp t2 \<in> set obs" "between lo2 up2 t2"
    using assms(8) qtps_seq_literal_iff[OF assms(2)] by auto
  have "t1 \<le> t2" using literal_ts_mono[OF assms(1,2) t1(1) t2(1) order_refl] .
  moreover have "t2 \<le> t1" using literal_ts_mono[OF assms(1,2) t2(1) t1(1) order_refl] .
  ultimately have eq: "t1 = t2" by simp
  have "between loj upj t1"
    using between_subsume[OF assms(3,4,5,6) t1(2)] t2(2) eq by simp
  with t1(1) show ?thesis by (auto simp: qtps_seq_literal_iff[OF assms(2)])
qed

definition "wf_obs_seq obs \<equiv>
   obs \<noteq> [] \<and> obs_sorted obs \<and> list_all wf_obs obs \<and>
   obs_start (hd obs) = 0 \<and>
   (\<forall>k. Suc k < length obs \<longrightarrow> obs_end (obs ! k) + 1 = obs_start (obs ! (Suc k))) \<and>
   is_Inf (last obs) \<and> (\<forall>e \<in> set (butlast obs). \<not> is_Inf e)"

lemma between_mid:
  "between lo up ta \<Longrightarrow> between lo up tb \<Longrightarrow> ta \<le> ti \<Longrightarrow> ti \<le> tb \<Longrightarrow> between lo up ti"
  by (auto simp: between_def split: enat.splits)

fun accset :: "(nat \<times> nat) option \<Rightarrow> nat set" where
  "accset None = {}"
| "accset (Some (l, u)) = {l, u}"

lemma find_assoc_acc_realized:
  "find_assoc_tps_inner low up obs acc = Some (a, b) \<Longrightarrow>
   a \<in> qtps_seq low up obs \<union> accset acc \<and> b \<in> qtps_seq low up obs \<union> accset acc"
proof (induct obs arbitrary: acc)
  case Nil
  thus ?case by (auto simp: qtps_seq_def)
next
  case (Cons x xs)
  show ?case
  proof (cases x)
    case (Literal n t)
    show ?thesis
    proof (cases "between low up t")
      case True
      have rec: "find_assoc_tps_inner low up xs (acc_merge n n acc) = Some (a, b)"
        using True Literal Cons.prems by simp
      have sub: "accset (acc_merge n n acc) \<subseteq> {n} \<union> accset acc"
        apply (cases acc) 
         apply (auto simp: acc_merge_def min_def max_def)
         apply argo
        by argo
      from Cons.hyps[OF rec] sub True Literal show ?thesis by (auto simp: qtps_seq_Cons)
    next
      case False
      have rec: "find_assoc_tps_inner low up xs acc = Some (a, b)"
        using False Literal Cons.prems by simp
      from Cons.hyps[OF rec] False Literal show ?thesis by (auto simp: qtps_seq_Cons)
    qed
  next
    case (Interval n1 t1 n2 t2)
    show ?thesis
    proof (cases "between low up t1 \<and> between low up t2")
      case True
      have rec: "find_assoc_tps_inner low up xs (acc_merge n1 n2 acc) = Some (a, b)"
        using True Interval Cons.prems by simp
      have sub: "accset (acc_merge n1 n2 acc) \<subseteq> {n1, n2} \<union> accset acc"
        apply (cases acc) 
         apply (auto simp: acc_merge_def min_def max_def)
        by argo
      from Cons.hyps[OF rec] sub True Interval show ?thesis by (auto simp: qtps_seq_Cons)
    next
      case False
      have rec: "find_assoc_tps_inner low up xs acc = Some (a, b)"
        using False Interval Cons.prems by auto
      from Cons.hyps[OF rec] False Interval show ?thesis by (auto simp: qtps_seq_Cons)
    qed
  next
    case (InfInterval n t)
    show ?thesis
    proof (cases "between low up t \<and> up = \<infinity>")
      case True
      have rec: "find_assoc_tps_inner low up xs (acc_merge n n acc) = Some (a, b)"
        using InfInterval Cons.prems by (simp add: if_P[OF True])
      have sub: "accset (acc_merge n n acc) \<subseteq> {n} \<union> accset acc"
        apply (cases acc) 
         apply (auto simp: acc_merge_def min_def max_def)
        by argo+
      from Cons.hyps[OF rec] sub InfInterval show ?thesis by (auto simp: qtps_seq_Cons if_P[OF True])
    next
      case False
      have rec: "find_assoc_tps_inner low up xs acc = Some (a, b)"
        using InfInterval Cons.prems by (simp add: if_not_P[OF False])
      from Cons.hyps[OF rec] InfInterval show ?thesis by (auto simp: qtps_seq_Cons if_not_P[OF False])
    qed
  qed
qed

lemma find_assoc_tps_inner_achieved:
  "find_assoc_tps_inner low up obs None = Some (a, b) \<Longrightarrow>
   a \<in> qtps_seq low up obs \<and> b \<in> qtps_seq low up obs"
  using find_assoc_acc_realized[where acc = None] by simp

(* NOTE (2026-06-06 obs-model fix): wf_obs_seq_nth / wf_obs_seq_mem_lt (dense-literal-index)
   and find_assoc_tps_inner_converse (a\<le>i\<le>b \<Longrightarrow> i\<in>qtps_seq, FALSE for interval interiors)
   were DELETED \<emdash> they are unsound under the contiguous-partition obs model. *)

lemma wf_obs_seq_InfInterval[simp]: "wf_obs_seq [InfInterval 0 t]"
  by (simp add: wf_obs_seq_def)

lemma inside_tp_iff: "inside_tp j e = (obs_start e \<le> j \<and> (is_Inf e \<or> j \<le> obs_end e))"
  by (cases e) auto

lemma wf_obs_seq_covers:  (* obs-model: the partition tiles [0,\<infinity>) \<Longrightarrow> every tp is covered *)
  assumes wf: "wf_obs_seq obs"
  shows "\<exists>e \<in> set obs. inside_tp j e"
proof -
  have ne: "obs \<noteq> []" and st0: "obs_start (hd obs) = 0"
    and contig: "\<forall>k. Suc k < length obs \<longrightarrow> obs_end (obs ! k) + 1 = obs_start (obs ! Suc k)"
    and lastInf: "is_Inf (last obs)" and butl: "\<forall>e \<in> set (butlast obs). \<not> is_Inf e"
    using wf by (auto simp: wf_obs_seq_def)
  have len0: "0 < length obs" using ne by auto
  have s0: "obs_start (obs ! 0) \<le> j" using st0 ne by (simp add: hd_conv_nth)
  let ?K = "{k. k < length obs \<and> obs_start (obs ! k) \<le> j}"
  have K0: "0 \<in> ?K" using len0 s0 by simp
  have finK: "finite ?K" by auto
  define k where "k = Max ?K"
  have kK: "k \<in> ?K" unfolding k_def
  proof (rule Max_in[OF finK])
    show "?K \<noteq> {}" using K0 by blast
  qed
  have klen: "k < length obs" and ksj: "obs_start (obs ! k) \<le> j" using kK by auto
  have inside: "inside_tp j (obs ! k)"
  proof (cases "Suc k < length obs")
    case True
    have notK: "Suc k \<notin> ?K"
    proof
      assume a: "Suc k \<in> ?K"
      have "Suc k \<le> Max ?K" by (rule Max_ge[OF finK a])
      thus False using k_def by simp
    qed
    hence gtj: "j < obs_start (obs ! Suc k)" using True by auto
    have "obs_end (obs ! k) + 1 = obs_start (obs ! Suc k)" using contig True by blast
    hence jend: "j \<le> obs_end (obs ! k)" using gtj by linarith
    have klb: "k < length (butlast obs)" using True by simp
    hence "obs ! k = butlast obs ! k" by (simp add: nth_butlast)
    hence "obs ! k \<in> set (butlast obs)" using klb by (metis nth_mem)
    hence "\<not> is_Inf (obs ! k)" using butl by blast
    thus ?thesis using ksj jend unfolding inside_tp_iff by simp
  next
    case False
    hence lk: "Suc k = length obs" using klen by linarith
    hence "obs ! k = last obs" using ne by (metis last_conv_nth diff_Suc_1)
    hence "is_Inf (obs ! k)" using lastInf by simp
    thus ?thesis using ksj unfolding inside_tp_iff by simp
  qed
  show ?thesis using inside klen nth_mem by blast
qed


lemma obs_lt_ts: "obs_lt o1 o2 \<Longrightarrow> snd (to_ts_range o1) \<le> enat (fst (to_ts_range o2))"
  by (cases o1; cases o2) (auto simp: obs_lt_def)

lemma wf_obs_ts_le: "wf_obs e \<Longrightarrow> enat (fst (to_ts_range e)) \<le> snd (to_ts_range e)"
  by (cases e) auto

lemma obs_sorted_nth:
  "obs_sorted obs \<Longrightarrow> Suc i < length obs \<Longrightarrow> obs_lt (obs ! i) (obs ! Suc i)"
proof (induct obs arbitrary: i)
  case Nil thus ?case by simp
next
  case (Cons x xs)
  obtain y ys where xs: "xs = y # ys" using Cons.prems(2) by (cases xs) auto
  have srt: "obs_lt x y \<and> obs_sorted xs" using Cons.prems(1) xs by simp
  show ?case
  proof (cases i)
    case 0 thus ?thesis using srt xs by simp
  next
    case (Suc i')
    have "Suc i' < length xs" using Cons.prems(2) Suc by simp
    hence "obs_lt (xs ! i') (xs ! Suc i')" using Cons.hyps srt by simp
    thus ?thesis using Suc by simp
  qed
qed

lemma to_ts_mono_idx:  (* obs-model: to_ts_range bounds are monotone along a sorted obs *)
  assumes srt: "obs_sorted obs" and wfo: "list_all wf_obs obs"
  shows "i \<le> i' \<Longrightarrow> i' < length obs \<Longrightarrow>
    fst (to_ts_range (obs!i)) \<le> fst (to_ts_range (obs!i')) \<and> snd (to_ts_range (obs!i)) \<le> snd (to_ts_range (obs!i'))"
proof (induct i' arbitrary: i)
  case 0 thus ?case by simp
next
  case (Suc i')
  show ?case
  proof (cases "i = Suc i'")
    case True thus ?thesis by simp
  next
    case False
    hence ii': "i \<le> i'" using Suc.prems(1) by simp
    have i'l: "i' < length obs" using Suc.prems(2) by simp
    have IH: "fst (to_ts_range (obs!i)) \<le> fst (to_ts_range (obs!i')) \<and> snd (to_ts_range (obs!i)) \<le> snd (to_ts_range (obs!i'))"
      using Suc.hyps[OF ii' i'l] .
    have step: "obs_lt (obs!i') (obs!Suc i')" by (rule obs_sorted_nth[OF srt Suc.prems(2)])
    have a: "snd (to_ts_range (obs!i')) \<le> enat (fst (to_ts_range (obs!Suc i')))" by (rule obs_lt_ts[OF step])
    have "wf_obs (obs ! i')" using wfo i'l by (simp add: list_all_length)
    hence wfi': "enat (fst (to_ts_range (obs!i'))) \<le> snd (to_ts_range (obs!i'))" by (rule wf_obs_ts_le)
    have "wf_obs (obs ! Suc i')" using wfo Suc.prems(2) by (simp add: list_all_length)
    hence wfSi': "enat (fst (to_ts_range (obs!Suc i'))) \<le> snd (to_ts_range (obs!Suc i'))" by (rule wf_obs_ts_le)
    have "enat (fst (to_ts_range (obs!i'))) \<le> enat (fst (to_ts_range (obs!Suc i')))"
      using wfi' a by (rule order_trans)
    hence fst_si: "fst (to_ts_range (obs!i')) \<le> fst (to_ts_range (obs!Suc i'))" by simp
    have snd_si: "snd (to_ts_range (obs!i')) \<le> snd (to_ts_range (obs!Suc i'))"
      using a wfSi' by (rule order_trans)
    show ?thesis using IH fst_si snd_si by (meson order_trans)
  qed
qed

lemma obs_start_le_end: "wf_obs e \<Longrightarrow> obs_start e \<le> obs_end e"
  by (cases e) auto

lemma obs_start_mono:
  assumes srt: "obs_sorted obs" and wfo: "list_all wf_obs obs"
  shows "i \<le> i' \<Longrightarrow> i' < length obs \<Longrightarrow> obs_start (obs!i) \<le> obs_start (obs!i')"
proof (induct i' arbitrary: i)
  case 0 thus ?case by simp
next
  case (Suc i')
  show ?case
  proof (cases "i = Suc i'")
    case True thus ?thesis by simp
  next
    case False
    hence ii': "i \<le> i'" using Suc.prems(1) by simp
    have i'l: "i' < length obs" using Suc.prems(2) by simp
    have IH: "obs_start (obs!i) \<le> obs_start (obs!i')" using Suc.hyps[OF ii' i'l] .
    have step: "obs_lt (obs!i') (obs!Suc i')" by (rule obs_sorted_nth[OF srt Suc.prems(2)])
    hence lt: "obs_end (obs!i') < obs_start (obs!Suc i')"
      by (cases "obs!i'"; cases "obs!Suc i'") (auto simp: obs_lt_def)
    have "wf_obs (obs!i')" using wfo i'l by (simp add: list_all_length)
    hence "obs_start (obs!i') \<le> obs_end (obs!i')" by (rule obs_start_le_end)
    thus ?thesis using IH lt by linarith
  qed
qed

lemma cover_idx_mono:  (* obs-model: covering-entry index is monotone in the tp *)
  assumes wf: "wf_obs_seq obs"
      and i1l: "i1 < length obs" and in1: "inside_tp j1 (obs!i1)"
      and i2l: "i2 < length obs" and in2: "inside_tp j2 (obs!i2)"
      and jle: "j1 \<le> j2"
  shows "i1 \<le> i2"
proof (rule ccontr)
  assume "\<not> i1 \<le> i2"
  hence i21: "i2 < i1" by simp
  from wf have srt: "obs_sorted obs" and wfo: "list_all wf_obs obs"
    and contig: "\<forall>k. Suc k < length obs \<longrightarrow> obs_end (obs ! k) + 1 = obs_start (obs ! Suc k)"
    and butl: "\<forall>e \<in> set (butlast obs). \<not> is_Inf e"
    by (auto simp: wf_obs_seq_def)
  have Si2: "Suc i2 < length obs" using i21 i1l by linarith
  have "i2 < length (butlast obs)" using Si2 by simp
  hence "obs!i2 \<in> set (butlast obs)" by (metis nth_butlast nth_mem)
  hence ni2: "\<not> is_Inf (obs!i2)" using butl by blast
  have "j2 \<le> obs_end (obs!i2)" using in2[unfolded inside_tp_iff] ni2 by blast
  also have "obs_end (obs!i2) < obs_start (obs!Suc i2)" using contig Si2 by (metis less_add_one)
  also have "obs_start (obs!Suc i2) \<le> obs_start (obs!i1)"
    using obs_start_mono[OF srt wfo, of "Suc i2" i1] i21 i1l by simp
  also have "obs_start (obs!i1) \<le> j1" using in1[unfolded inside_tp_iff] by blast
  finally have "j2 < j1" by simp
  thus False using jle by simp
qed

lemma approximate_ts_mono_wf:  (* obs-model layer 2: window monotone in j (no literal_seq) *)
  assumes wf: "wf_obs_seq obs" and jle: "j1 \<le> j2"
  shows "fst (approximate_ts j1 obs) \<le> fst (approximate_ts j2 obs)
       \<and> snd (approximate_ts j1 obs) \<le> snd (approximate_ts j2 obs)"
proof -
  from wf have srt: "obs_sorted obs" and wfo: "list_all wf_obs obs" by (auto simp: wf_obs_seq_def)
  have c1: "\<exists>e\<in>set obs. inside_tp j1 e" by (rule wf_obs_seq_covers[OF wf])
  hence "find (inside_tp j1) obs \<noteq> None" by (auto simp: find_None_iff)
  then obtain y1 where y1: "find (inside_tp j1) obs = Some y1" by auto
  from y1 obtain i1 where i1l: "i1 < length obs" and in1: "inside_tp j1 (obs!i1)" and y1e: "y1 = obs!i1"
    by (auto simp: find_Some_iff)
  have c2: "\<exists>e\<in>set obs. inside_tp j2 e" by (rule wf_obs_seq_covers[OF wf])
  hence "find (inside_tp j2) obs \<noteq> None" by (auto simp: find_None_iff)
  then obtain y2 where y2: "find (inside_tp j2) obs = Some y2" by auto
  from y2 obtain i2 where i2l: "i2 < length obs" and in2: "inside_tp j2 (obs!i2)" and y2e: "y2 = obs!i2"
    by (auto simp: find_Some_iff)
  have a1: "approximate_ts j1 obs = to_ts_range (obs!i1)"
    using y1 y1e by (simp add: approximate_ts_def del: inside_tp.simps)
  have a2: "approximate_ts j2 obs = to_ts_range (obs!i2)"
    using y2 y2e by (simp add: approximate_ts_def del: inside_tp.simps)
  have "i1 \<le> i2" by (rule cover_idx_mono[OF wf i1l in1 i2l in2 jle])
  from to_ts_mono_idx[OF srt wfo this i2l] show ?thesis using a1 a2 by simp
qed

fun eps :: "obs \<Rightarrow> (nat \<times> nat) set" where  (* (tp, ts) endpoint pairs of one entry *)
  "eps (Literal p t) = {(p, t)}"
| "eps (Interval l_tp l_ts u_tp u_ts) = {(l_tp, l_ts), (u_tp, u_ts)}"
| "eps (InfInterval p t) = {(p, t)}"

definition "eps_seq obs = (\<Union>e \<in> set obs. eps e)"

lemma eps_tp_range: "wf_obs e \<Longrightarrow> (q, \<tau>) \<in> eps e \<Longrightarrow> obs_start e \<le> q \<and> q \<le> obs_end e"
  by (cases e) auto

lemma eps_ts_range: "wf_obs e \<Longrightarrow> (q, \<tau>) \<in> eps e \<Longrightarrow> enat \<tau> \<le> snd (to_ts_range e) \<and> fst (to_ts_range e) \<le> \<tau>"
  by (cases e) auto

lemma eps_same_entry_mono:
  "wf_obs e \<Longrightarrow> (q1, \<tau>1) \<in> eps e \<Longrightarrow> (q2, \<tau>2) \<in> eps e \<Longrightarrow> q1 < q2 \<Longrightarrow> \<tau>1 \<le> \<tau>2"
  by (cases e) auto

lemma qtps_imp_eps:
  assumes "q \<in> qtps_seq lo up obs"
  shows "\<exists>\<tau>. (q, \<tau>) \<in> eps_seq obs \<and> between lo up \<tau>"
proof -
  from assms obtain e where e: "e \<in> set obs" "q \<in> qtps lo up e" by (auto simp: qtps_seq_def)
  from e(2) obtain \<tau> where "(q, \<tau>) \<in> eps e \<and> between lo up \<tau>"
    by (cases e) (auto split: if_splits)
  thus ?thesis using e(1) by (auto simp: eps_seq_def)
qed

lemma eps_mono_strict:  (* obs-model: endpoint (tp,ts) pairs are jointly monotone *)
  assumes wf: "wf_obs_seq obs"
      and p1: "(q1, \<tau>1) \<in> eps_seq obs" and p2: "(q2, \<tau>2) \<in> eps_seq obs" and qlt: "q1 < q2"
  shows "\<tau>1 \<le> \<tau>2"
proof -
  from wf have srt: "obs_sorted obs" and wfo: "list_all wf_obs obs"
    and contig: "\<forall>k. Suc k < length obs \<longrightarrow> obs_end (obs ! k) + 1 = obs_start (obs ! Suc k)"
    by (auto simp: wf_obs_seq_def)
  from p1 obtain k1 where k1: "k1 < length obs" "(q1, \<tau>1) \<in> eps (obs!k1)"
    by (auto simp: eps_seq_def in_set_conv_nth)
  from p2 obtain k2 where k2: "k2 < length obs" "(q2, \<tau>2) \<in> eps (obs!k2)"
    by (auto simp: eps_seq_def in_set_conv_nth)
  have wf1: "wf_obs (obs!k1)" using wfo k1(1) by (simp add: list_all_length)
  have wf2: "wf_obs (obs!k2)" using wfo k2(1) by (simp add: list_all_length)
  have q1r: "q1 \<le> obs_end (obs!k1)" using eps_tp_range[OF wf1 k1(2)] by simp
  have q2r: "obs_start (obs!k2) \<le> q2" using eps_tp_range[OF wf2 k2(2)] by simp
  have k1k2: "k1 \<le> k2"
  proof (rule ccontr)
    assume "\<not> k1 \<le> k2" hence k21: "k2 < k1" by simp
    have Sk2: "Suc k2 < length obs" using k21 k1(1) by linarith
    have "obs_end (obs!k2) < obs_start (obs!Suc k2)" using contig Sk2 by (metis less_add_one)
    also have "obs_start (obs!Suc k2) \<le> obs_start (obs!k1)"
      using obs_start_mono[OF srt wfo, of "Suc k2" k1] k21 k1(1) by simp
    also have "obs_start (obs!k1) \<le> q1" using eps_tp_range[OF wf1 k1(2)] by simp
    finally have "obs_end (obs!k2) < q1" .
    moreover have "q2 \<le> obs_end (obs!k2)" using eps_tp_range[OF wf2 k2(2)] by simp
    ultimately show False using qlt by simp
  qed
  show "\<tau>1 \<le> \<tau>2"
  proof (cases "k1 = k2")
    case True
    thus ?thesis using eps_same_entry_mono[OF wf1] k1(2) k2(2) qlt by simp
  next
    case False
    hence klt: "k1 < k2" using k1k2 by simp
    have seam0: "snd (to_ts_range (obs!k1)) \<le> enat (fst (to_ts_range (obs!Suc k1)))"
      by (rule obs_lt_ts[OF obs_sorted_nth[OF srt]]) (use klt k2(1) in linarith)
    have f12: "fst (to_ts_range (obs!Suc k1)) \<le> fst (to_ts_range (obs!k2))"
      using to_ts_mono_idx[OF srt wfo, of "Suc k1" k2] klt k2(1) by simp
    have seam: "snd (to_ts_range (obs!k1)) \<le> enat (fst (to_ts_range (obs!k2)))"
      using seam0 f12 by (meson enat_ord_simps(1) order_trans)
    have "enat \<tau>1 \<le> snd (to_ts_range (obs!k1))" using eps_ts_range[OF wf1 k1(2)] by simp
    also note seam
    also have "enat (fst (to_ts_range (obs!k2))) \<le> enat \<tau>2"
      using eps_ts_range[OF wf2 k2(2)] by simp
    finally show "\<tau>1 \<le> \<tau>2" by simp
  qed
qed

lemma entry_gap:
  assumes wf: "wf_obs_seq obs" and lt: "k1 < k2" and k2l: "k2 < length obs"
  shows "obs_end (obs!k1) < obs_start (obs!k2)"
proof -
  from wf have srt: "obs_sorted obs" and wfo: "list_all wf_obs obs"
    and contig: "\<forall>k. Suc k < length obs \<longrightarrow> obs_end (obs!k) + 1 = obs_start (obs!Suc k)"
    by (auto simp: wf_obs_seq_def)
  have s1: "Suc k1 < length obs" using lt k2l by linarith
  have eq: "obs_end (obs!k1) + 1 = obs_start (obs!Suc k1)" using contig s1 by blast
  have "obs_end (obs!k1) < obs_start (obs!Suc k1)" using eq by linarith
  also have "obs_start (obs!Suc k1) \<le> obs_start (obs!k2)"
    using obs_start_mono[OF srt wfo, of "Suc k1" k2] lt k2l by simp
  finally show ?thesis .
qed

lemma cover_unique:
  assumes wf: "wf_obs_seq obs" and k1: "k1 < length obs" and k2: "k2 < length obs"
      and t1a: "obs_start (obs!k1) \<le> t" and t1b: "t \<le> obs_end (obs!k1)"
      and t2a: "obs_start (obs!k2) \<le> t" and t2b: "t \<le> obs_end (obs!k2)"
  shows "k1 = k2"
proof (rule ccontr)
  assume "k1 \<noteq> k2"
  then consider "k1 < k2" | "k2 < k1" by linarith
  thus False
  proof cases
    case 1 thus False using entry_gap[OF wf 1 k2] t1b t2a by linarith
  next
    case 2 thus False using entry_gap[OF wf 2 k1] t2b t1a by linarith
  qed
qed

lemma qtps_entry:
  "(q \<in> qtps lo up e) = (q \<in> fst ` eps e \<and> (\<forall>\<rho> \<in> snd ` eps e. between lo up \<rho>) \<and> (is_Inf e \<longrightarrow> up = \<infinity>))"
  by (cases e) auto

lemma between_bounds: "between lo up t \<Longrightarrow> lo \<le> enat t \<and> enat t \<le> up"
  by (auto simp: between_def split: enat.splits)

lemma cross_lo:  (* obs-model: a w2-qualifier below a w1-qualifier also qualifies w1 *)
  assumes wf: "wf_obs_seq obs"
      and qw2: "q \<in> qtps_seq lo2 up2 obs" and rw1: "r \<in> qtps_seq lo1 up1 obs"
      and lo: "lo1 \<le> lo2" and up: "up1 \<le> up2" and qr: "q < r"
  shows "q \<in> qtps_seq lo1 up1 obs"
proof -
  have wfo: "list_all wf_obs obs" using wf by (simp add: wf_obs_seq_def)
  from qw2 obtain k2 where k2l: "k2 < length obs" and k2q: "q \<in> qtps lo2 up2 (obs!k2)"
    by (auto simp: qtps_seq_def in_set_conv_nth)
  from rw1 obtain k1 where k1l: "k1 < length obs" and k1q: "r \<in> qtps lo1 up1 (obs!k1)"
    by (auto simp: qtps_seq_def in_set_conv_nth)
  have k2e: "q \<in> fst ` eps (obs!k2)" and k2qual: "\<forall>\<rho> \<in> snd ` eps (obs!k2). between lo2 up2 \<rho>"
    using k2q qtps_entry by blast+
  have k1e: "r \<in> fst ` eps (obs!k1)" and k1qual: "\<forall>\<rho> \<in> snd ` eps (obs!k1). between lo1 up1 \<rho>"
    using k1q qtps_entry by blast+
  have wf2: "wf_obs (obs!k2)" using wfo k2l by (simp add: list_all_length)
  have wf1: "wf_obs (obs!k1)" using wfo k1l by (simp add: list_all_length)
  from k2e obtain \<sigma>q where sq: "(q, \<sigma>q) \<in> eps (obs!k2)" by (auto simp: image_iff)
  from k1e obtain \<tau>r where tr: "(r, \<tau>r) \<in> eps (obs!k1)" by (auto simp: image_iff)
  have "between lo1 up1 \<tau>r" using k1qual tr by force
  hence btr: "enat \<tau>r \<le> up1" using between_bounds by blast
  have q_ge: "obs_start (obs!k2) \<le> q" using eps_tp_range[OF wf2 sq] by simp
  have r_in: "obs_start (obs!k1) \<le> r" "r \<le> obs_end (obs!k1)" using eps_tp_range[OF wf1 tr] by auto
  have qual1: "\<forall>\<rho> \<in> snd ` eps (obs!k2). between lo1 up1 \<rho>"
  proof (rule ballI)
    fix \<rho> assume "\<rho> \<in> snd ` eps (obs!k2)"
    then obtain s where ss: "(s, \<rho>) \<in> eps (obs!k2)" by (auto simp: image_iff)
    have rho2: "between lo2 up2 \<rho>" using k2qual ss by force
    have lo_rho: "lo1 \<le> enat \<rho>" using between_bounds[OF rho2] lo by (meson order_trans)
    have s_le: "s \<le> obs_end (obs!k2)" using eps_tp_range[OF wf2 ss] by simp
    have "enat \<rho> \<le> up1"
    proof (cases "k1 = k2")
      case True
      have "(s, \<rho>) \<in> eps (obs!k1)" using ss True by simp
      hence "\<rho> \<in> snd ` eps (obs!k1)" by force
      hence "between lo1 up1 \<rho>" using k1qual by blast
      thus ?thesis using between_bounds by blast
    next
      case False
      have "obs_end (obs!k2) < r"
      proof (rule ccontr)
        assume "\<not> obs_end (obs!k2) < r" hence rle: "r \<le> obs_end (obs!k2)" by simp
        have "obs_start (obs!k2) \<le> r" using q_ge qr by simp
        hence "k1 = k2" using cover_unique[OF wf k1l k2l r_in(1) r_in(2)] rle by simp
        thus False using False by simp
      qed
      hence slr: "s < r" using s_le by simp
      have "(s, \<rho>) \<in> eps_seq obs" using ss k2l by (force simp: eps_seq_def in_set_conv_nth)
      moreover have "(r, \<tau>r) \<in> eps_seq obs" using tr k1l by (force simp: eps_seq_def in_set_conv_nth)
      ultimately have "\<rho> \<le> \<tau>r" using eps_mono_strict[OF wf _ _ slr] by blast
      thus ?thesis using btr by (metis enat_ord_simps(1) order_trans)
    qed
    thus "between lo1 up1 \<rho>" using lo_rho between_introI by blast
  qed
  have ninf: "\<not> is_Inf (obs!k2)"
  proof
    assume inf: "is_Inf (obs!k2)"
    have q_eq: "q = obs_start (obs!k2)" using k2e inf by (cases "obs!k2") auto
    have k2last: "Suc k2 = length obs"
    proof (rule ccontr)
      assume "Suc k2 \<noteq> length obs"
      hence "Suc k2 < length obs" using k2l by linarith
      hence "k2 < length (butlast obs)" by simp
      hence "obs!k2 \<in> set (butlast obs)" by (metis nth_butlast nth_mem)
      thus False using inf wf by (auto simp: wf_obs_seq_def)
    qed
    hence kle: "k1 \<le> k2" using k1l by linarith
    show False
    proof (cases "k1 = k2")
      case True
      have "r = obs_start (obs!k2)" using k1q inf True by (cases "obs!k2") (auto split: if_splits)
      thus False using q_eq qr by simp
    next
      case False
      hence "k1 < k2" using kle by simp
      have "obs_end (obs!k1) < obs_start (obs!k2)" using entry_gap[OF wf \<open>k1 < k2\<close> k2l] .
      thus False using r_in(2) q_eq qr by linarith
    qed
  qed
  have qm: "q \<in> qtps lo1 up1 (obs!k2)" using k2e qual1 ninf qtps_entry by blast
  have "obs!k2 \<in> set obs" using k2l by simp
  thus "q \<in> qtps_seq lo1 up1 obs" using qm by (auto simp: qtps_seq_def)
qed

lemma cross_hi:  (* obs-model: a w1-qualifier above a w2-qualifier also qualifies w2 *)
  assumes wf: "wf_obs_seq obs"
      and qw1: "q \<in> qtps_seq lo1 up1 obs" and rw2: "r \<in> qtps_seq lo2 up2 obs"
      and lo: "lo1 \<le> lo2" and up: "up1 \<le> up2" and rq: "r < q"
  shows "q \<in> qtps_seq lo2 up2 obs"
proof -
  have wfo: "list_all wf_obs obs" using wf by (simp add: wf_obs_seq_def)
  from qw1 obtain kq where kql: "kq < length obs" and kqq: "q \<in> qtps lo1 up1 (obs!kq)"
    by (auto simp: qtps_seq_def in_set_conv_nth)
  from rw2 obtain kr where krl: "kr < length obs" and krq: "r \<in> qtps lo2 up2 (obs!kr)"
    by (auto simp: qtps_seq_def in_set_conv_nth)
  have kqe: "q \<in> fst ` eps (obs!kq)" and kqual: "\<forall>\<rho> \<in> snd ` eps (obs!kq). between lo1 up1 \<rho>"
    using kqq qtps_entry by blast+
  have kre: "r \<in> fst ` eps (obs!kr)" and krual: "\<forall>\<rho> \<in> snd ` eps (obs!kr). between lo2 up2 \<rho>"
    using krq qtps_entry by blast+
  have wfq: "wf_obs (obs!kq)" using wfo kql by (simp add: list_all_length)
  have wfr: "wf_obs (obs!kr)" using wfo krl by (simp add: list_all_length)
  from kqe obtain \<sigma>q where sq: "(q, \<sigma>q) \<in> eps (obs!kq)" by (auto simp: image_iff)
  from kre obtain \<tau>r where tr: "(r, \<tau>r) \<in> eps (obs!kr)" by (auto simp: image_iff)
  have "between lo2 up2 \<tau>r" using krual tr by force
  hence ltr: "lo2 \<le> enat \<tau>r" using between_bounds by blast
  have q_le: "q \<le> obs_end (obs!kq)" using eps_tp_range[OF wfq sq] by simp
  have r_in: "obs_start (obs!kr) \<le> r" "r \<le> obs_end (obs!kr)" using eps_tp_range[OF wfr tr] by auto
  have qual2: "\<forall>\<rho> \<in> snd ` eps (obs!kq). between lo2 up2 \<rho>"
  proof (rule ballI)
    fix \<rho> assume "\<rho> \<in> snd ` eps (obs!kq)"
    then obtain s where ss: "(s, \<rho>) \<in> eps (obs!kq)" by (auto simp: image_iff)
    have rho1: "between lo1 up1 \<rho>" using kqual ss by force
    have up_rho: "enat \<rho> \<le> up2" using between_bounds[OF rho1] up by (meson order_trans)
    have s_ge: "obs_start (obs!kq) \<le> s" using eps_tp_range[OF wfq ss] by simp
    have "lo2 \<le> enat \<rho>"
    proof (cases "kq = kr")
      case True
      have "(s, \<rho>) \<in> eps (obs!kr)" using ss True by simp
      hence "\<rho> \<in> snd ` eps (obs!kr)" by force
      hence "between lo2 up2 \<rho>" using krual by blast
      thus ?thesis using between_bounds by blast
    next
      case False
      have rqe: "r \<le> obs_end (obs!kq)" using q_le rq by simp
      have "r < obs_start (obs!kq)"
      proof (rule ccontr)
        assume "\<not> r < obs_start (obs!kq)" hence rge: "obs_start (obs!kq) \<le> r" by simp
        have "kq = kr" by (rule cover_unique[OF wf kql krl rge rqe r_in(1) r_in(2)])
        thus False using False by simp
      qed
      hence rls: "r < s" using s_ge by simp
      have "(r, \<tau>r) \<in> eps_seq obs" using tr krl by (force simp: eps_seq_def in_set_conv_nth)
      moreover have "(s, \<rho>) \<in> eps_seq obs" using ss kql by (force simp: eps_seq_def in_set_conv_nth)
      ultimately have "\<tau>r \<le> \<rho>" using eps_mono_strict[OF wf _ _ rls] by blast
      hence "enat \<tau>r \<le> enat \<rho>" by simp
      thus ?thesis using ltr by (meson order_trans)
    qed
    thus "between lo2 up2 \<rho>" using up_rho between_introI by blast
  qed
  have kqinf: "is_Inf (obs!kq) \<longrightarrow> up2 = \<infinity>"
  proof
    assume "is_Inf (obs!kq)"
    hence "up1 = \<infinity>" using kqq qtps_entry by blast
    thus "up2 = \<infinity>" using up by (cases up2) auto
  qed
  have qm: "q \<in> qtps lo2 up2 (obs!kq)" using kqe qual2 kqinf qtps_entry by blast
  have "obs!kq \<in> set obs" using kql by simp
  thus "q \<in> qtps_seq lo2 up2 obs" using qm by (auto simp: qtps_seq_def)
qed

lemma find_assoc_window_mono:
  assumes wf: "wf_obs_seq obs"
      and r1: "find_assoc_tps_inner lo1 up1 obs None = Some (a1, b1)"
      and r2: "find_assoc_tps_inner lo2 up2 obs None = Some (a2, b2)"
      and lo: "lo1 \<le> lo2" and up: "up1 \<le> up2"
  shows "a1 \<le> a2 \<and> b1 \<le> b2"
proof -
  have wfo: "list_all wf_obs obs" using wf by (simp add: wf_obs_seq_def)
  have a1q: "a1 \<in> qtps_seq lo1 up1 obs" and b1q: "b1 \<in> qtps_seq lo1 up1 obs"
    using find_assoc_tps_inner_achieved[OF r1] by auto
  have a2q: "a2 \<in> qtps_seq lo2 up2 obs" and b2q: "b2 \<in> qtps_seq lo2 up2 obs"
    using find_assoc_tps_inner_achieved[OF r2] by auto
  have a1le: "a1 \<le> a2"
  proof (rule ccontr)
    assume "\<not> a1 \<le> a2" hence "a2 < a1" by simp
    hence "a2 \<in> qtps_seq lo1 up1 obs" using cross_lo[OF wf a2q a1q lo up] by simp
    hence "a1 \<le> a2" using find_assoc_tps_inner_bounds[OF wfo r1] by blast
    thus False using \<open>a2 < a1\<close> by simp
  qed
  have b1le: "b1 \<le> b2"
  proof (rule ccontr)
    assume "\<not> b1 \<le> b2" hence "b2 < b1" by simp
    hence "b1 \<in> qtps_seq lo2 up2 obs" using cross_hi[OF wf b1q b2q lo up] by simp
    hence "b1 \<le> b2" using find_assoc_tps_inner_bounds[OF wfo r2] by blast
    thus False using \<open>b2 < b1\<close> by simp
  qed
  show ?thesis using a1le b1le by simp
qed

text \<open>Window-WIDENING containment (toward obs-refinement monotonicity): a wider ts-window
  yields a wider associated tp-range (distinct from find_assoc_window_mono's same-direction shift).\<close>
lemma between_mono:
  "lo2 \<le> lo1 \<Longrightarrow> up1 \<le> up2 \<Longrightarrow> between lo1 up1 t \<Longrightarrow> between lo2 up2 t"
  by (cases lo1; cases lo2; cases up1; cases up2) (auto simp: between_def)

lemma qtps_widen_mono:
  assumes "lo2 \<le> lo1" "up1 \<le> up2" shows "qtps lo1 up1 ob \<subseteq> qtps lo2 up2 ob"
  using assms by (cases ob) (auto dest: between_mono)

lemma qtps_seq_widen_mono:
  "lo2 \<le> lo1 \<Longrightarrow> up1 \<le> up2 \<Longrightarrow> qtps_seq lo1 up1 obs \<subseteq> qtps_seq lo2 up2 obs"
  using qtps_widen_mono by (fastforce simp: qtps_seq_def)

lemma find_assoc_window_widen:
  assumes wf: "wf_obs_seq obs"
      and r1: "find_assoc_tps_inner lo1 up1 obs None = Some (a1, b1)"
      and r2: "find_assoc_tps_inner lo2 up2 obs None = Some (a2, b2)"
      and lo: "lo2 \<le> lo1" and up: "up1 \<le> up2"
  shows "a2 \<le> a1 \<and> b1 \<le> b2"
proof -
  have wfo: "list_all wf_obs obs" using wf by (simp add: wf_obs_seq_def)
  have sub: "qtps_seq lo1 up1 obs \<subseteq> qtps_seq lo2 up2 obs" using lo up by (rule qtps_seq_widen_mono)
  have "a1 \<in> qtps_seq lo1 up1 obs" "b1 \<in> qtps_seq lo1 up1 obs"
    using find_assoc_tps_inner_achieved[OF r1] by auto
  hence "a1 \<in> qtps_seq lo2 up2 obs" "b1 \<in> qtps_seq lo2 up2 obs" using sub by auto
  thus ?thesis using find_assoc_tps_inner_bounds[OF wfo r2] by blast
qed

lemma to_ts_seam:
  assumes wf: "wf_obs_seq obs" and lt: "k1 < k2" and k2l: "k2 < length obs"
  shows "snd (to_ts_range (obs!k1)) \<le> enat (fst (to_ts_range (obs!k2)))"
proof -
  from wf have srt: "obs_sorted obs" and wfo: "list_all wf_obs obs" by (auto simp: wf_obs_seq_def)
  have sk1: "Suc k1 < length obs" using lt k2l by linarith
  have s1: "snd (to_ts_range (obs!k1)) \<le> enat (fst (to_ts_range (obs!Suc k1)))"
    by (rule obs_lt_ts[OF obs_sorted_nth[OF srt sk1]])
  have s2: "fst (to_ts_range (obs!Suc k1)) \<le> fst (to_ts_range (obs!k2))"
    using to_ts_mono_idx[OF srt wfo, of "Suc k1" k2] lt k2l by simp
  show ?thesis using s1 s2 by (meson enat_ord_simps(1) order_trans)
qed

lemma fst_ts_in_eps: "fst (to_ts_range e) \<in> snd ` eps e"
  by (cases e) (auto simp: image_iff)

lemma eps_idx_mono:
  assumes wf: "wf_obs_seq obs" and ka: "ka < length obs" and kb: "kb < length obs"
      and qa: "qa \<in> fst ` eps (obs!ka)" and qb: "qb \<in> fst ` eps (obs!kb)" and le: "qa \<le> qb"
  shows "ka \<le> kb"
proof (rule ccontr)
  assume "\<not> ka \<le> kb" hence kba: "kb < ka" by simp
  from wf have wfo: "list_all wf_obs obs" by (simp add: wf_obs_seq_def)
  have wfa: "wf_obs (obs!ka)" using wfo ka by (simp add: list_all_length)
  have wfb: "wf_obs (obs!kb)" using wfo kb by (simp add: list_all_length)
  from qa obtain \<sigma>a where "(qa, \<sigma>a) \<in> eps (obs!ka)" by (auto simp: image_iff)
  hence qal: "obs_start (obs!ka) \<le> qa" using eps_tp_range[OF wfa] by simp
  from qb obtain \<sigma>b where "(qb, \<sigma>b) \<in> eps (obs!kb)" by (auto simp: image_iff)
  hence qbu: "qb \<le> obs_end (obs!kb)" using eps_tp_range[OF wfb] by simp
  have "obs_end (obs!kb) < obs_start (obs!ka)" by (rule entry_gap[OF wf kba ka])
  thus False using qal qbu le by linarith
qed

lemma find_assoc_window_between_nonempty:
  assumes wf: "wf_obs_seq obs"
      and fa1: "find_assoc_tps_inner lo1 up1 obs None = Some (a1, b1)"
      and fa2: "find_assoc_tps_inner lo2 up2 obs None = Some (a2, b2)"
      and lom1: "lo1 \<le> lom" and lom2: "lom \<le> lo2" and upm1: "up1 \<le> upm" and upm2: "upm \<le> up2"
      and ab: "a2 \<le> b1"
  shows "qtps_seq lom upm obs \<noteq> {}"
proof -
  have wfo: "list_all wf_obs obs" using wf by (simp add: wf_obs_seq_def)
  have a2q: "a2 \<in> qtps_seq lo2 up2 obs" using find_assoc_tps_inner_achieved[OF fa2] by simp
  have b1q: "b1 \<in> qtps_seq lo1 up1 obs" using find_assoc_tps_inner_achieved[OF fa1] by simp
  from a2q obtain ka where ka: "ka < length obs" and a2k: "a2 \<in> qtps lo2 up2 (obs!ka)"
    by (auto simp: qtps_seq_def in_set_conv_nth)
  have a2e: "a2 \<in> fst ` eps (obs!ka)" and kaqual: "\<forall>\<rho>\<in>snd`eps(obs!ka). between lo2 up2 \<rho>"
    using a2k qtps_entry by blast+
  from b1q obtain kb where kb: "kb < length obs" and b1k: "b1 \<in> qtps lo1 up1 (obs!kb)"
    by (auto simp: qtps_seq_def in_set_conv_nth)
  have b1e: "b1 \<in> fst ` eps (obs!kb)" and kbqual: "\<forall>\<rho>\<in>snd`eps(obs!kb). between lo1 up1 \<rho>"
    using b1k qtps_entry by blast+
  have wfa: "wf_obs (obs!ka)" using wfo ka by (simp add: list_all_length)
  have kab: "ka \<le> kb" by (rule eps_idx_mono[OF wf ka kb a2e b1e ab])
  have qual: "\<forall>\<rho>\<in>snd`eps(obs!ka). between lom upm \<rho>"
  proof (rule ballI)
    fix \<rho> assume rmem: "\<rho> \<in> snd`eps(obs!ka)"
    have rlo2: "between lo2 up2 \<rho>" using kaqual rmem by blast
    have lor: "lom \<le> enat \<rho>" using between_bounds[OF rlo2] lom2 by (meson order_trans)
    from rmem obtain qq where qqr: "(qq, \<rho>) \<in> eps (obs!ka)" by (auto simp: image_iff)
    have rsnd: "enat \<rho> \<le> snd (to_ts_range (obs!ka))" using eps_ts_range[OF wfa qqr] by simp
    have "enat \<rho> \<le> upm"
    proof (cases "ka = kb")
      case True
      have "\<rho> \<in> snd ` eps (obs!kb)" using rmem True by simp
      hence "between lo1 up1 \<rho>" using kbqual by blast
      hence "enat \<rho> \<le> up1" using between_bounds by blast
      thus ?thesis using upm1 by (meson order_trans)
    next
      case False
      hence kab': "ka < kb" using kab by simp
      have seam: "snd (to_ts_range (obs!ka)) \<le> enat (fst (to_ts_range (obs!kb)))"
        by (rule to_ts_seam[OF wf kab' kb])
      have "fst (to_ts_range (obs!kb)) \<in> snd`eps(obs!kb)" by (rule fst_ts_in_eps)
      hence "between lo1 up1 (fst (to_ts_range (obs!kb)))" using kbqual by blast
      hence "enat (fst (to_ts_range (obs!kb))) \<le> up1" using between_bounds by blast
      hence "snd (to_ts_range (obs!ka)) \<le> up1" using seam by (meson order_trans)
      hence "enat \<rho> \<le> up1" using rsnd by (meson order_trans)
      thus ?thesis using upm1 by (meson order_trans)
    qed
    thus "between lom upm \<rho>" using lor between_introI by blast
  qed
  have qm: "a2 \<in> qtps lom upm (obs!ka)"
    apply (auto simp: a2e qual qtps_entry)
    by (metis a2k antisym_conv2 b1k enat_ord_code(5) is_Inf.elims(2) kab kb
        local.wf nle_le qtps_entry snd_conv to_ts_range.simps(3) to_ts_seam upm1
        upm2)
  have "obs!ka \<in> set obs" using ka by simp
  thus "qtps_seq lom upm obs \<noteq> {}" using qm by (auto simp: qtps_seq_def)
qed

lemma between_imp_le: "between lo up t \<Longrightarrow> lo \<le> up"
  by (auto simp: between_def split: enat.splits)

lemma between_False: "\<not> lo \<le> up \<Longrightarrow> \<not> between lo up t"
  using between_imp_le by blast

lemma qtps_empty_window: "\<not> lo \<le> up \<Longrightarrow> qtps_seq lo up obs = {}"
  apply (auto simp: qtps_seq_def between_def split: obs.splits if_splits enat.splits)
  by (metis between_False empty_iff qtps.elims)

lemma literal_seq_wf_obs: "literal_seq obs \<Longrightarrow> list_all wf_obs obs"
  by (auto simp: literal_seq_def list_all_iff)

lemma find_assoc_Some_acc:
  "\<exists>a b. find_assoc_tps_inner low up obs (Some (l, u)) = Some (a, b)"
proof (induct obs arbitrary: l u)
  case Nil thus ?case by simp
next
  case (Cons x xs)
  show ?case
  proof (cases x)
    case (Literal n t)
    thus ?thesis using Cons.hyps by (cases "between low up t") (auto simp: acc_merge_def)
  next
    case (Interval n1 t1 n2 t2)
    thus ?thesis using Cons.hyps by (cases "between low up t1 \<and> between low up t2") (auto simp: acc_merge_def)
  next
    case (InfInterval n t)
    thus ?thesis using Cons.hyps by (cases "between low up t") (auto simp: acc_merge_def)
  qed
qed

lemma find_assoc_None_imp_empty:
  "find_assoc_tps_inner low up obs None = None \<Longrightarrow> qtps_seq low up obs = {}"
proof (induct obs)
  case Nil thus ?case by (simp add: qtps_seq_def)
next
  case (Cons x xs)
  have key: "qtps low up x = {} \<and> find_assoc_tps_inner low up xs None = None"
  proof (cases x)
    case (Literal n t)
    show ?thesis
    proof (cases "between low up t")
      case True
      have "find_assoc_tps_inner low up xs (Some (n, n)) = None"
        using True Literal Cons.prems by (simp add: acc_merge_def)
      thus ?thesis using find_assoc_Some_acc by (metis option.distinct(1))
    next
      case False thus ?thesis using Literal Cons.prems by simp
    qed
  next
    case (Interval n1 t1 n2 t2)
    show ?thesis
    proof (cases "between low up t1 \<and> between low up t2")
      case True
      have "find_assoc_tps_inner low up xs (Some (n1, n2)) = None"
        using True Interval Cons.prems by (simp add: acc_merge_def)
      thus ?thesis using find_assoc_Some_acc by (metis option.distinct(1))
    next
      case False thus ?thesis using Interval Cons.prems by auto
    qed
  next
    case (InfInterval n t)
    show ?thesis
    proof (cases "between low up t \<and> up = \<infinity>")
      case True
      have "find_assoc_tps_inner low up xs (Some (n, n)) = None"
        using InfInterval Cons.prems by (simp add: acc_merge_def if_P[OF True])
      thus ?thesis using find_assoc_Some_acc by (metis option.distinct(1))
    next
      case False thus ?thesis using InfInterval Cons.prems by (simp add: if_not_P[OF False])
    qed
  qed
  thus ?case using Cons.hyps by (auto simp: qtps_seq_Cons)
qed


(* used*)
datatype order = less | equal | greater
type_synonym comp =  "obs \<Rightarrow> tp \<Rightarrow> order"

fun find_index_helper :: "nat \<Rightarrow> nat \<Rightarrow> comp \<Rightarrow> obs_seq \<Rightarrow> nat" where
  "find_index_helper tp index compare [] = index"
| "find_index_helper tp index compare (x#[]) = (if compare x tp = greater then index+1 else index)"
| "find_index_helper tp index compare (x#xs) = (let comp = compare x tp in 
    if comp = greater then find_index_helper tp (index+1) compare xs else if comp=less then index-1 else index)"
fun find_index_obs :: "nat \<Rightarrow> comp \<Rightarrow> obs_seq \<Rightarrow> nat" where
  "find_index_obs tp compare pseq = find_index_helper tp 0 compare pseq"

definition compare_tp :: "obs \<Rightarrow> tp \<Rightarrow> order" where
 "compare_tp interval tp = (case interval of
       Literal a _ \<Rightarrow> if tp < a then less else if tp > a then greater else equal
     | Interval a _ b _ \<Rightarrow> if tp < a then less else if tp > b then greater else equal
     | InfInterval a _ \<Rightarrow> if tp < a then less else equal)"

definition insert_into_obsseq :: "tp \<Rightarrow> ts \<Rightarrow> obs_seq \<Rightarrow> obs_seq" where
 "insert_into_obsseq tp ts obs = (
    (if tp=0 then 
     (let elems = (case (obs ! 0) of
         Literal tp ts \<Rightarrow> [Literal tp ts] 
       | Interval tp' ts' tp'' ts'' \<Rightarrow> (if tp'' = tp then [Literal tp ts] else [Literal tp ts, Interval (tp+1) ts tp'' ts''])
       | InfInterval tp' ts' \<Rightarrow> [Literal tp ts, InfInterval (tp+1) ts] )
     in
      elems @ (if length obs > 1 then rev (butlast (rev obs)) else []))
    else
     (let index = find_index_obs tp compare_tp obs; 
        elems = case nth obs index of
        Literal tp' ts' \<Rightarrow> (if tp'< tp then [Literal tp' ts', Literal tp ts] else [Literal tp ts, Literal tp' ts']) 
      | Interval tp' ts' tp'' ts'' \<Rightarrow> (if tp'=tp then if tp'=tp'' then [Literal tp ts] else [Literal tp ts, Interval (tp+1) ts tp'' ts''] 
                                     else if tp''=tp+1 then [Interval tp' ts' (tp-1) ts, Literal tp ts, Interval (tp+1) ts tp'' ts'']
                                     else if tp''=tp then [Interval tp' ts' (tp-1) ts , Literal tp ts]
                                     else [Interval tp' ts' (tp-1) ts, Literal tp ts, Interval (tp+1) ts tp'' ts''])
      | InfInterval tp' ts' \<Rightarrow> (if tp'=tp then [Literal tp ts, InfInterval (tp+1) ts] else [Interval tp' ts' (tp-1) ts, Literal tp ts, InfInterval (tp+1) ts]);
      prefix = take index obs;
      suffix = (if index+1 = length obs then [] else  rev (take (length obs - index -1) (rev obs)))
     in 
      prefix @ elems @ suffix
)))"

value "insert_into_obsseq 1 1 [InfInterval 0 0]"
value "insert_into_obsseq 4 5 [InfInterval 0 0]"
value "insert_into_obsseq 0 0 [InfInterval 0 0]"
value "insert_into_obsseq 4 4 [Literal 0 0, Interval 1 0 4 5, Literal 5 5, InfInterval 6 5]"
value "insert_into_obsseq 2 2 [Literal 0 0, Interval 1 0 3 4, Literal 4 4, Literal 5 5, InfInterval 6 5]"
value "insert_into_obsseq 3 3 [Literal 0 0, Interval 1 0 1 2, Literal 2 2, Interval 3 2 3 4, Literal 4 4, Literal 5 5, InfInterval 6 5]"

(* ================= insert_into_obsseq preserves wf_obs_seq ================= *)

lemma obs_lt_alt:
  "obs_lt o1 o2 = (obs_end o1 < obs_start o2 \<and> snd (to_ts_range o1) \<le> enat (fst (to_ts_range o2)))"
  by (cases o1; cases o2) (auto simp: obs_lt_def)

text \<open>Generic adjacent-pairs predicate: unifies @{term obs_sorted} and the contiguity clause.\<close>
fun adj :: "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> 'a list \<Rightarrow> bool" where
  "adj P (x # y # zs) = (P x y \<and> adj P (y # zs))"
| "adj P _ = True"

lemma adj_Cons: "adj P (x # xs) = ((xs \<noteq> [] \<longrightarrow> P x (hd xs)) \<and> adj P xs)"
  by (cases xs) auto

lemma adj_append:
  "adj P (xs @ ys) = (adj P xs \<and> adj P ys \<and> (xs \<noteq> [] \<and> ys \<noteq> [] \<longrightarrow> P (last xs) (hd ys)))"
proof (induct xs)
  case Nil show ?case by simp
next
  case (Cons x xs)
  note IH = Cons.hyps
  show ?case
  proof (cases xs)
    case Nil thus ?thesis by (auto simp: adj_Cons)
  next
    case (Cons a list)
    have "adj P ((x # xs) @ ys) = (P x a \<and> adj P (xs @ ys))" by (simp add: Cons)
    also have "\<dots> = (P x a \<and> adj P xs \<and> adj P ys \<and> (xs \<noteq> [] \<and> ys \<noteq> [] \<longrightarrow> P (last xs) (hd ys)))"
      using IH by simp
    also have "\<dots> = (adj P (x # xs) \<and> adj P ys \<and> (x # xs \<noteq> [] \<and> ys \<noteq> [] \<longrightarrow> P (last (x # xs)) (hd ys)))"
      by (simp add: Cons adj_Cons)
    finally show ?thesis .
  qed
qed

lemma adj_nth: "adj P xs = (\<forall>i. Suc i < length xs \<longrightarrow> P (xs ! i) (xs ! Suc i))"
proof (induct xs)
  case Nil show ?case by simp
next
  case (Cons x xs)
  have "adj P (x # xs) = ((xs \<noteq> [] \<longrightarrow> P x (hd xs)) \<and> (\<forall>i. Suc i < length xs \<longrightarrow> P (xs!i) (xs!Suc i)))"
    by (simp add: adj_Cons Cons.hyps)
  also have "\<dots> = (\<forall>i. Suc i < length (x#xs) \<longrightarrow> P ((x#xs)!i) ((x#xs)!Suc i))"
    apply auto
    apply (metis One_nat_def Suc_pred hd_conv_nth length_greater_0_conv
        linorder_neqE_nat not_less_zero nth_Cons')
    using hd_conv_nth by fastforce
  finally show ?case .
qed

lemma obs_sorted_adj: "obs_sorted xs = adj obs_lt xs"
  by (induct xs rule: obs_sorted.induct) auto

lemma wf_obs_seq_adj:
  "wf_obs_seq obs \<longleftrightarrow>
     obs \<noteq> [] \<and> adj obs_lt obs \<and> list_all wf_obs obs \<and> obs_start (hd obs) = 0 \<and>
     adj (\<lambda>a b. obs_end a + 1 = obs_start b) obs \<and>
     is_Inf (last obs) \<and> (\<forall>e \<in> set (butlast obs). \<not> is_Inf e)"
  by (simp add: wf_obs_seq_def obs_sorted_adj adj_nth)

text \<open>Splice: replacing one entry @{term e} of a well-formed obs-seq by a locally-valid
  refinement @{term elems} (same tp-span, ts compatible at the seams, internally well-formed)
  preserves @{const wf_obs_seq}.\<close>
lemma wf_obs_seq_splice:
  assumes wf:    "wf_obs_seq (pre @ e # suf)"
    and ne:      "elems \<noteq> []"
    and hd_tp:   "obs_start (hd elems) = obs_start e"
    and hd_ts:   "pre \<noteq> [] \<Longrightarrow> fst (to_ts_range e) \<le> fst (to_ts_range (hd elems))"
    and lt_tp:   "suf \<noteq> [] \<Longrightarrow> obs_end (last elems) = obs_end e"
    and lt_ts:   "suf \<noteq> [] \<Longrightarrow> snd (to_ts_range (last elems)) \<le> snd (to_ts_range e)"
    and el_srt:  "adj obs_lt elems"
    and el_wf:   "list_all wf_obs elems"
    and el_gap:  "adj (\<lambda>a b. obs_end a + 1 = obs_start b) elems"
    and el_inf:  "is_Inf (last elems) = is_Inf e"
    and el_binf: "\<forall>x \<in> set (butlast elems). \<not> is_Inf x"
  shows "wf_obs_seq (pre @ elems @ suf)"
proof -
  let ?gp = "\<lambda>a b. obs_end a + 1 = obs_start b"
  from wf have
      srt:  "adj obs_lt (pre @ e # suf)"
    and wfo:  "list_all wf_obs (pre @ e # suf)"
    and st0:  "obs_start (hd (pre @ e # suf)) = 0"
    and gap:  "adj ?gp (pre @ e # suf)"
    and inf:  "is_Inf (last (pre @ e # suf))"
    and binf: "\<forall>x \<in> set (butlast (pre @ e # suf)). \<not> is_Inf x"
    by (simp_all add: wf_obs_seq_adj)
  have srt_pre: "adj obs_lt pre" and srt_suf: "adj obs_lt suf"
    and lt_pre_e: "pre \<noteq> [] \<Longrightarrow> obs_lt (last pre) e"
    and lt_e_suf: "suf \<noteq> [] \<Longrightarrow> obs_lt e (hd suf)"
    using srt by (auto simp: adj_append adj_Cons)
  have gp_pre: "adj ?gp pre" and gp_suf: "adj ?gp suf"
    and gp_pre_e: "pre \<noteq> [] \<Longrightarrow> ?gp (last pre) e"
    and gp_e_suf: "suf \<noteq> [] \<Longrightarrow> ?gp e (hd suf)"
    using gap by (auto simp: adj_append adj_Cons)
  have wf_pre: "list_all wf_obs pre" and wf_suf: "list_all wf_obs suf"
    using wfo by auto
  have seam_lt_L: "pre \<noteq> [] \<Longrightarrow> obs_lt (last pre) (hd elems)"
  proof -
    assume p: "pre \<noteq> []"
    have a: "obs_end (last pre) < obs_start e"
      and b: "snd (to_ts_range (last pre)) \<le> enat (fst (to_ts_range e))"
      using lt_pre_e[OF p] by (simp_all add: obs_lt_alt)
    have "obs_end (last pre) < obs_start (hd elems)" using a hd_tp by simp
    moreover have "snd (to_ts_range (last pre)) \<le> enat (fst (to_ts_range (hd elems)))"
      using b hd_ts[OF p] by (metis enat_ord_simps(1) order_trans)
    ultimately show ?thesis by (simp add: obs_lt_alt)
  qed
  have seam_lt_R: "suf \<noteq> [] \<Longrightarrow> obs_lt (last elems) (hd suf)"
  proof -
    assume s: "suf \<noteq> []"
    have a: "obs_end e < obs_start (hd suf)"
      and b: "snd (to_ts_range e) \<le> enat (fst (to_ts_range (hd suf)))"
      using lt_e_suf[OF s] by (simp_all add: obs_lt_alt)
    have "obs_end (last elems) < obs_start (hd suf)" using a lt_tp[OF s] by simp
    moreover have "snd (to_ts_range (last elems)) \<le> enat (fst (to_ts_range (hd suf)))"
      using b lt_ts[OF s] by (meson order_trans)
    ultimately show ?thesis by (simp add: obs_lt_alt)
  qed
  have seam_gp_L: "pre \<noteq> [] \<Longrightarrow> ?gp (last pre) (hd elems)"
  proof - assume p: "pre \<noteq> []" show "?gp (last pre) (hd elems)" using gp_pre_e[OF p] hd_tp by simp qed
  have seam_gp_R: "suf \<noteq> [] \<Longrightarrow> ?gp (last elems) (hd suf)"
  proof - assume s: "suf \<noteq> []" show "?gp (last elems) (hd suf)" using gp_e_suf[OF s] lt_tp[OF s] by simp qed
  have C_srt: "adj obs_lt (pre @ elems @ suf)"
    using srt_pre srt_suf el_srt seam_lt_L seam_lt_R ne
    by (auto simp: adj_append adj_Cons hd_append last_append)
  have C_gap: "adj ?gp (pre @ elems @ suf)"
    using gp_pre gp_suf el_gap seam_gp_L seam_gp_R ne
    by (auto simp: adj_append adj_Cons hd_append last_append)
  have C_wf: "list_all wf_obs (pre @ elems @ suf)" using wf_pre wf_suf el_wf by auto
  have C_st0: "obs_start (hd (pre @ elems @ suf)) = 0"
    using st0 hd_tp ne by (cases "pre = []") (auto simp: hd_append)
  have C_inf: "is_Inf (last (pre @ elems @ suf))"
    using inf el_inf ne by (cases "suf = []") (auto simp: last_append)
  have pre_ni: "\<forall>x \<in> set pre. \<not> is_Inf x" using binf by (auto simp: butlast_append split: if_splits)
  have e_ni: "suf \<noteq> [] \<Longrightarrow> \<not> is_Inf e" using binf by (auto simp: butlast_append)
  have bsuf_ni: "\<forall>x \<in> set (butlast suf). \<not> is_Inf x" using binf by (auto simp: butlast_append split: if_splits)
  have C_binf: "\<forall>x \<in> set (butlast (pre @ elems @ suf)). \<not> is_Inf x"
  proof (cases "suf = []")
    case True
    have "set (butlast (pre @ elems @ suf)) \<subseteq> set pre \<union> set (butlast elems)"
      using True ne by (auto simp: butlast_append)
    thus ?thesis using pre_ni el_binf by auto
  next
    case False
    have elems_ni: "\<forall>x \<in> set elems. \<not> is_Inf x"
      using el_binf el_inf e_ni False
      by auto (metis Un_iff append_butlast_last_id insert_iff list.simps(15) set_append)
     have "set (butlast (pre @ elems @ suf)) \<subseteq> set pre \<union> set elems \<union> set (butlast suf)"
      using False by (auto simp: butlast_append)
    thus ?thesis using pre_ni elems_ni bsuf_ni by auto
  qed
  have C_ne: "pre @ elems @ suf \<noteq> []" using ne by simp
  show ?thesis
    unfolding wf_obs_seq_adj
    using C_ne C_srt C_wf C_st0 C_gap C_inf C_binf by blast
qed

text \<open>Correctness of @{const find_index_obs} with @{const compare_tp}: in a well-formed
  obs-seq it returns the index of the (unique) entry whose span contains @{term tp}.\<close>

lemma compare_tp_not_less: "obs_start x \<le> tp \<Longrightarrow> compare_tp x tp \<noteq> less"
  by (cases x) (auto simp: compare_tp_def)

lemma compare_tp_equal_inside: "compare_tp x tp = equal \<Longrightarrow> inside_tp tp x"
  by (cases x) (auto simp: compare_tp_def split: if_splits)

lemma compare_tp_greater: "compare_tp x tp = greater \<Longrightarrow> obs_end x < tp"
  by (cases x) (auto simp: compare_tp_def split: if_splits)

lemma fih_correct:
  "obs_sorted obs \<Longrightarrow> obs \<noteq> [] \<Longrightarrow> is_Inf (last obs) \<Longrightarrow>
   (\<forall>k. Suc k < length obs \<longrightarrow> obs_end (obs!k) + 1 = obs_start (obs!Suc k)) \<Longrightarrow>
   obs_start (hd obs) \<le> tp \<Longrightarrow>
   \<exists>j. j < length obs \<and> find_index_helper tp idx compare_tp obs = idx + j \<and> inside_tp tp (obs ! j)"
proof (induct obs arbitrary: idx)
  case Nil thus ?case by simp
next
  case (Cons x xs)
  have srt: "obs_sorted (x#xs)" and inf: "is_Inf (last (x#xs))"
    and cont: "\<forall>k. Suc k < length (x#xs) \<longrightarrow> obs_end ((x#xs)!k)+1 = obs_start ((x#xs)!Suc k)"
    and st: "obs_start (hd (x#xs)) \<le> tp" using Cons.prems by auto
  have stx: "obs_start x \<le> tp" using st by simp
  have nl: "compare_tp x tp \<noteq> less" using stx by (rule compare_tp_not_less)
  show ?case
  proof (cases xs)
    case Nil
    have "is_Inf x" using inf Nil by simp
    then obtain a b where x: "x = InfInterval a b" by (cases x) auto
    have "compare_tp x tp = equal" using stx x by (simp add: compare_tp_def)
    hence "find_index_helper tp idx compare_tp (x#xs) = idx" using Nil by simp
    moreover have "inside_tp tp x" using stx x by simp
    ultimately show ?thesis using Nil by auto
  next
    case (Cons y ys)
    have srt_xs: "obs_sorted xs" using srt Cons by simp
    have inf_xs: "is_Inf (last xs)" using inf Cons by simp
    have cg: "\<forall>k. Suc k < length xs \<longrightarrow> obs_end (xs!k)+1 = obs_start (xs!Suc k)"
    proof (intro allI impI)
      fix k assume "Suc k < length xs"
      hence "Suc (Suc k) < length (x#xs)" by simp
      thus "obs_end (xs!k)+1 = obs_start (xs!Suc k)" using cont by auto
    qed
    consider (E) "compare_tp x tp = equal" | (G) "compare_tp x tp = greater"
      using nl by (cases "compare_tp x tp") auto
    thus ?thesis
    proof cases
      case E
      hence "find_index_helper tp idx compare_tp (x#xs) = idx" using Cons by simp
      moreover have "inside_tp tp x" using E by (rule compare_tp_equal_inside)
      ultimately show ?thesis by auto
    next
      case G
      hence rec: "find_index_helper tp idx compare_tp (x#xs) = find_index_helper tp (Suc idx) compare_tp xs"
        using Cons by simp
      have oend: "obs_end x < tp" using G by (rule compare_tp_greater)
      have sy: "obs_start (hd xs) \<le> tp"
      proof -
        have "obs_end x + 1 = obs_start y" using cont[rule_format, of 0] Cons by simp
        thus ?thesis using oend Cons by simp
      qed
      obtain j where j: "j < length xs"
        "find_index_helper tp (Suc idx) compare_tp xs = Suc idx + j" "inside_tp tp (xs ! j)"
        using Cons.hyps[OF srt_xs _ inf_xs cg sy] Cons by blast
      have "Suc j < length (x#xs)" using j(1) by simp
      moreover have "find_index_helper tp idx compare_tp (x#xs) = idx + Suc j" using rec j(2) by simp
      moreover have "inside_tp tp ((x#xs) ! Suc j)" using j(3) by simp
      ultimately show ?thesis by blast
    qed
  qed
qed

lemma find_index_obs_inside:
  assumes "wf_obs_seq obs"
  shows "find_index_obs tp compare_tp obs < length obs
         \<and> inside_tp tp (obs ! find_index_obs tp compare_tp obs)"
proof -
  have "obs_sorted obs" "obs \<noteq> []" "is_Inf (last obs)"
    "\<forall>k. Suc k < length obs \<longrightarrow> obs_end (obs!k)+1 = obs_start (obs!Suc k)"
    "obs_start (hd obs) = 0"
    using assms by (auto simp: wf_obs_seq_def)
  from fih_correct[OF this(1) this(2) this(3) this(4), of tp 0] this(5)
  obtain j where "j < length obs" "find_index_helper tp 0 compare_tp obs = j" "inside_tp tp (obs ! j)"
    by auto
  thus ?thesis by simp
qed

text \<open>Main result: a valid TS-input (timepoint @{term tp} currently unresolved, timestamp
  @{term ts} consistent with the bounds of the entry covering @{term tp}) keeps the obs-seq
  well-formed.\<close>
lemma wf_obs_seq_insert_into_obsseq:
  assumes wf:     "wf_obs_seq obs"
    and notlit:   "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
    and tslo:     "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
    and tshi:     "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
  shows "wf_obs_seq (insert_into_obsseq tp ts obs)"
proof -
  define i where "i \<equiv> find_index_obs tp compare_tp obs"
  from find_index_obs_inside[OF wf] have il: "i < length obs" and ins: "inside_tp tp (obs ! i)"
    by (simp_all add: i_def)
  have wfe: "wf_obs (obs ! i)" using wf il by (simp add: wf_obs_seq_def list_all_length)
  have notlit': "\<And>t. obs ! i \<noteq> Literal tp t" using notlit by (simp add: i_def)
  have tslo': "fst (to_ts_range (obs ! i)) \<le> ts" using tslo by (simp add: i_def)
  have tshi': "enat ts \<le> snd (to_ts_range (obs ! i))" using tshi by (simp add: i_def)
  have decomp: "obs = take i obs @ (obs ! i) # drop (Suc i) obs"
    using il by (simp add: id_take_nth_drop)
  have wf': "wf_obs_seq (take i obs @ (obs ! i) # drop (Suc i) obs)" using wf decomp by simp
  have dropeq: "drop (Suc i) obs = (if Suc i = length obs then [] else rev (take (length obs - i - 1) (rev obs)))"
    using il by (cases "Suc i = length obs") (auto simp: rev_take)
  have lastch: "is_Inf (obs ! i) \<longleftrightarrow> Suc i = length obs"
  proof
    assume inf: "is_Inf (obs ! i)"
    show "Suc i = length obs"
    proof (rule ccontr)
      assume "Suc i \<noteq> length obs"
      hence il2: "i < length (butlast obs)" using il by simp
      hence "obs ! i \<in> set (butlast obs)" by (metis nth_butlast nth_mem)
      thus False using wf inf by (auto simp: wf_obs_seq_def)
    qed
  next
    assume sl: "Suc i = length obs"
    have ne': "obs \<noteq> []" using il by auto
    have "last obs = obs ! (length obs - 1)" using ne' by (rule last_conv_nth)
    moreover have "length obs - 1 = i" using sl by simp
    ultimately have "last obs = obs ! i" by simp
    thus "is_Inf (obs ! i)" using wf by (simp add: wf_obs_seq_def)
  qed
  have sufch: "(drop (Suc i) obs = []) = is_Inf (obs ! i)" using lastch il by auto
  have insI: "obs_start (obs!i) \<le> tp" "is_Inf (obs!i) \<or> tp \<le> obs_end (obs!i)"
    using ins[unfolded inside_tp_iff] by auto
  show ?thesis
  proof (cases "tp = 0")
    case False
    let ?E = "(case obs ! i of
        Literal tp' ts' \<Rightarrow> (if tp'< tp then [Literal tp' ts', Literal tp ts] else [Literal tp ts, Literal tp' ts'])
      | Interval tp' ts' tp'' ts'' \<Rightarrow> (if tp'=tp then if tp'=tp'' then [Literal tp ts] else [Literal tp ts, Interval (tp+1) ts tp'' ts'']
                                     else if tp''=tp+1 then [Interval tp' ts' (tp-1) ts, Literal tp ts, Interval (tp+1) ts tp'' ts'']
                                     else if tp''=tp then [Interval tp' ts' (tp-1) ts , Literal tp ts]
                                     else [Interval tp' ts' (tp-1) ts, Literal tp ts, Interval (tp+1) ts tp'' ts''])
      | InfInterval tp' ts' \<Rightarrow> (if tp'=tp then [Literal tp ts, InfInterval (tp+1) ts] else [Interval tp' ts' (tp-1) ts, Literal tp ts, InfInterval (tp+1) ts]))"
    have idef2: "find_index_helper tp 0 compare_tp obs = i" by (simp add: i_def)
    have ins_eq: "insert_into_obsseq tp ts obs = take i obs @ ?E @ drop (Suc i) obs"
      using False by (simp add: insert_into_obsseq_def Let_def idef2 dropeq)
    have tp1: "1 \<le> tp" using False by simp
    have "wf_obs_seq (take i obs @ ?E @ drop (Suc i) obs)"
    proof (rule wf_obs_seq_splice[OF wf'])
      show "?E \<noteq> []" using notlit' insI by (cases "obs!i") (auto split: if_splits)
      show "obs_start (hd ?E) = obs_start (obs!i)"
        using notlit' insI tp1 by (cases "obs!i") (auto split: if_splits)
      show "take i obs \<noteq> [] \<Longrightarrow> fst (to_ts_range (obs!i)) \<le> fst (to_ts_range (hd ?E))"
        using notlit' insI tslo' by (cases "obs!i") (auto split: if_splits)
      show "drop (Suc i) obs \<noteq> [] \<Longrightarrow> obs_end (last ?E) = obs_end (obs!i)"
        using notlit' insI sufch tp1 by (cases "obs!i") (auto split: if_splits)
      show "drop (Suc i) obs \<noteq> [] \<Longrightarrow> snd (to_ts_range (last ?E)) \<le> snd (to_ts_range (obs!i))"
        using notlit' insI sufch tshi' by (cases "obs!i") (auto split: if_splits)
      show "adj obs_lt ?E"
        using notlit' insI tslo' tshi' wfe tp1 by (cases "obs!i") (auto simp: adj_Cons obs_lt_alt split: if_splits)
      show "list_all wf_obs ?E"
        using notlit' insI tslo' tshi' wfe tp1 by (cases "obs!i") (auto split: if_splits)
      show "adj (\<lambda>a b. obs_end a + 1 = obs_start b) ?E"
        using notlit' insI tp1 by (cases "obs!i") (auto simp: adj_Cons split: if_splits)
      show "is_Inf (last ?E) = is_Inf (obs!i)"
        using notlit' insI by (cases "obs!i") (auto split: if_splits)
      show "\<forall>x \<in> set (butlast ?E). \<not> is_Inf x"
        using notlit' insI by (cases "obs!i") (auto split: if_splits)
    qed
    thus ?thesis using ins_eq by simp
  next
    case True
    have srt: "obs_sorted obs" and wfo: "list_all wf_obs obs"
      and contig: "\<forall>k. Suc k < length obs \<longrightarrow> obs_end (obs!k)+1 = obs_start (obs!Suc k)"
      and ne0: "obs \<noteq> []" and st0: "obs_start (hd obs) = 0"
      using wf by (auto simp: wf_obs_seq_def)
    have i0: "i = 0"
    proof (rule ccontr)
      assume "i \<noteq> 0"
      hence i1: "Suc 0 \<le> i" by simp
      have len2: "Suc 0 < length obs" using i1 il by linarith
      have c0: "obs_end (obs!0)+1 = obs_start (obs!Suc 0)" using contig[rule_format, of 0] len2 by simp
      have s0: "obs_start (obs!0) = 0" using st0 ne0 by (simp add: hd_conv_nth)
      have wf0: "wf_obs (obs!0)" using wfo ne0 by (simp add: list_all_length)
      have m: "obs_start (obs!Suc 0) \<le> obs_start (obs!i)" using obs_start_mono[OF srt wfo i1 il] .
      have "obs_start (obs!i) \<le> 0" using insI(1) True by simp
      thus False using c0 s0 m obs_start_le_end[OF wf0] by linarith
    qed
    let ?E0 = "(case obs ! i of
        Literal tp' ts' \<Rightarrow> [Literal tp' ts']
      | Interval tp' ts' tp'' ts'' \<Rightarrow> (if tp'' = 0 then [Literal 0 ts] else [Literal 0 ts, Interval (Suc 0) ts tp'' ts''])
      | InfInterval tp' ts' \<Rightarrow> [Literal 0 ts, InfInterval (Suc 0) ts])"
    have e0: "(if 1 < length obs then tl obs else []) = drop (Suc i) obs"
      using i0 by (cases obs) auto
    have ins_eq: "insert_into_obsseq tp ts obs = take i obs @ ?E0 @ drop (Suc i) obs"
      using True i0 e0 by (cases "obs ! i") (auto simp: insert_into_obsseq_def Let_def)
    have "wf_obs_seq (take i obs @ ?E0 @ drop (Suc i) obs)"
    proof (rule wf_obs_seq_splice[OF wf'])
      show "?E0 \<noteq> []" using notlit' insI by (cases "obs!i") (auto split: if_splits)
      show "obs_start (hd ?E0) = obs_start (obs!i)"
        using notlit' insI True by (cases "obs!i") (auto split: if_splits)
      show "take i obs \<noteq> [] \<Longrightarrow> fst (to_ts_range (obs!i)) \<le> fst (to_ts_range (hd ?E0))"
        using i0 by simp
      show "drop (Suc i) obs \<noteq> [] \<Longrightarrow> obs_end (last ?E0) = obs_end (obs!i)"
        using notlit' insI sufch True by (cases "obs!i") (auto split: if_splits)
      show "drop (Suc i) obs \<noteq> [] \<Longrightarrow> snd (to_ts_range (last ?E0)) \<le> snd (to_ts_range (obs!i))"
        using notlit' insI sufch tshi' True by (cases "obs!i") (auto split: if_splits)
      show "adj obs_lt ?E0"
        using notlit' insI tslo' tshi' wfe True by (cases "obs!i") (auto simp: adj_Cons obs_lt_alt split: if_splits)
      show "list_all wf_obs ?E0"
        using notlit' insI tslo' tshi' wfe True by (cases "obs!i") (auto split: if_splits)
      show "adj (\<lambda>a b. obs_end a + 1 = obs_start b) ?E0"
        using notlit' insI True by (cases "obs!i") (auto simp: adj_Cons split: if_splits)
      show "is_Inf (last ?E0) = is_Inf (obs!i)"
        using notlit' insI by (cases "obs!i") (auto split: if_splits)
      show "\<forall>x \<in> set (butlast ?E0). \<not> is_Inf x"
        using notlit' insI by (cases "obs!i") (auto split: if_splits)
    qed
    thus ?thesis using ins_eq by simp
  qed
qed

text \<open>@{const insert_into_obsseq} refines the obs-seq: every entry of the result is
  covered by, and has ts-range contained in, some entry of the input.  This is the
  structural fact underlying obs-refinement monotonicity of @{const approximate_ts}.\<close>
lemma insert_into_obsseq_refines:
  assumes wf:     "wf_obs_seq obs"
    and notlit:   "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
    and tslo:     "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
    and tshi:     "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
    and e':       "e' \<in> set (insert_into_obsseq tp ts obs)"
  shows "\<exists>e \<in> set obs. (\<forall>j. inside_tp j e' \<longrightarrow> inside_tp j e)
                     \<and> fst (to_ts_range e) \<le> fst (to_ts_range e')
                     \<and> snd (to_ts_range e') \<le> snd (to_ts_range e)"
proof -
  define i where "i \<equiv> find_index_obs tp compare_tp obs"
  from find_index_obs_inside[OF wf] have il: "i < length obs" and ins: "inside_tp tp (obs ! i)"
    by (simp_all add: i_def)
  have notlit': "\<And>t. obs ! i \<noteq> Literal tp t" using notlit by (simp add: i_def)
  have tslo': "fst (to_ts_range (obs ! i)) \<le> ts" using tslo by (simp add: i_def)
  have tshi': "enat ts \<le> snd (to_ts_range (obs ! i))" using tshi by (simp add: i_def)
  have insI: "obs_start (obs!i) \<le> tp" "is_Inf (obs!i) \<or> tp \<le> obs_end (obs!i)"
    using ins[unfolded inside_tp_iff] by auto
  have dropeq: "drop (Suc i) obs = (if Suc i = length obs then [] else rev (take (length obs - i - 1) (rev obs)))"
    using il by (cases "Suc i = length obs") (auto simp: rev_take)
  have mi: "obs ! i \<in> set obs" using il by (rule nth_mem)
  show ?thesis
  proof (cases "tp = 0")
    case False
    have tp1: "1 \<le> tp" using False by simp
    define E where "E \<equiv> (case obs ! i of
        Literal tp' ts' \<Rightarrow> (if tp'< tp then [Literal tp' ts', Literal tp ts] else [Literal tp ts, Literal tp' ts'])
      | Interval tp' ts' tp'' ts'' \<Rightarrow> (if tp'=tp then if tp'=tp'' then [Literal tp ts] else [Literal tp ts, Interval (tp+1) ts tp'' ts'']
                                     else if tp''=tp+1 then [Interval tp' ts' (tp-1) ts, Literal tp ts, Interval (tp+1) ts tp'' ts'']
                                     else if tp''=tp then [Interval tp' ts' (tp-1) ts , Literal tp ts]
                                     else [Interval tp' ts' (tp-1) ts, Literal tp ts, Interval (tp+1) ts tp'' ts''])
      | InfInterval tp' ts' \<Rightarrow> (if tp'=tp then [Literal tp ts, InfInterval (tp+1) ts] else [Interval tp' ts' (tp-1) ts, Literal tp ts, InfInterval (tp+1) ts]))"
    have idef2: "find_index_helper tp 0 compare_tp obs = i" by (simp add: i_def)
    have ins_eq: "insert_into_obsseq tp ts obs = take i obs @ E @ drop (Suc i) obs"
      using False by (simp add: insert_into_obsseq_def Let_def idef2 dropeq E_def)
    from e'[unfolded ins_eq]
    have "e' \<in> set (take i obs) \<or> e' \<in> set E \<or> e' \<in> set (drop (Suc i) obs)" by auto
    then show ?thesis
    proof (elim disjE)
      assume "e' \<in> set (take i obs)" hence "e' \<in> set obs" by (meson in_set_takeD)
      thus ?thesis by (intro bexI[of _ e']) auto
    next
      assume "e' \<in> set (drop (Suc i) obs)" hence "e' \<in> set obs" by (meson in_set_dropD)
      thus ?thesis by (intro bexI[of _ e']) auto
    next
      assume eE: "e' \<in> set E"
      have "(\<forall>j. inside_tp j e' \<longrightarrow> inside_tp j (obs!i))
            \<and> fst (to_ts_range (obs!i)) \<le> fst (to_ts_range e')
            \<and> snd (to_ts_range e') \<le> snd (to_ts_range (obs!i))"
        using eE[unfolded E_def] notlit' insI tslo' tshi' tp1
        by (cases "obs!i") (auto split: if_splits)
      thus ?thesis using mi by blast
    qed
  next
    case True
    have srt: "obs_sorted obs" and wfo: "list_all wf_obs obs"
      and contig: "\<forall>k. Suc k < length obs \<longrightarrow> obs_end (obs!k)+1 = obs_start (obs!Suc k)"
      and ne0: "obs \<noteq> []" and st0: "obs_start (hd obs) = 0"
      using wf by (auto simp: wf_obs_seq_def)
    have i0: "i = 0"
    proof (rule ccontr)
      assume "i \<noteq> 0"
      hence i1: "Suc 0 \<le> i" by simp
      have len2: "Suc 0 < length obs" using i1 il by linarith
      have c0: "obs_end (obs!0)+1 = obs_start (obs!Suc 0)" using contig[rule_format, of 0] len2 by simp
      have s0: "obs_start (obs!0) = 0" using st0 ne0 by (simp add: hd_conv_nth)
      have wf0: "wf_obs (obs!0)" using wfo ne0 by (simp add: list_all_length)
      have m: "obs_start (obs!Suc 0) \<le> obs_start (obs!i)" using obs_start_mono[OF srt wfo i1 il] .
      have "obs_start (obs!i) \<le> 0" using insI(1) True by simp
      thus False using c0 s0 m obs_start_le_end[OF wf0] by linarith
    qed
    define E0 where "E0 \<equiv> (case obs ! i of
        Literal tp' ts' \<Rightarrow> [Literal tp' ts']
      | Interval tp' ts' tp'' ts'' \<Rightarrow> (if tp'' = 0 then [Literal 0 ts] else [Literal 0 ts, Interval (Suc 0) ts tp'' ts''])
      | InfInterval tp' ts' \<Rightarrow> [Literal 0 ts, InfInterval (Suc 0) ts])"
    have e0: "(if 1 < length obs then tl obs else []) = drop (Suc i) obs"
      using i0 by (cases obs) auto
    have ins_eq: "insert_into_obsseq tp ts obs = take i obs @ E0 @ drop (Suc i) obs"
      using True i0 e0 by (cases "obs ! i") (auto simp: insert_into_obsseq_def Let_def E0_def)
    from e'[unfolded ins_eq]
    have "e' \<in> set (take i obs) \<or> e' \<in> set E0 \<or> e' \<in> set (drop (Suc i) obs)" by auto
    then show ?thesis
    proof (elim disjE)
      assume "e' \<in> set (take i obs)" hence "e' \<in> set obs" by (meson in_set_takeD)
      thus ?thesis by (intro bexI[of _ e']) auto
    next
      assume "e' \<in> set (drop (Suc i) obs)" hence "e' \<in> set obs" by (meson in_set_dropD)
      thus ?thesis by (intro bexI[of _ e']) auto
    next
      assume eE: "e' \<in> set E0"
      have "(\<forall>j. inside_tp j e' \<longrightarrow> inside_tp j (obs!i))
            \<and> fst (to_ts_range (obs!i)) \<le> fst (to_ts_range e')
            \<and> snd (to_ts_range e') \<le> snd (to_ts_range (obs!i))"
        using eE[unfolded E0_def] notlit' insI tslo' tshi' True
        by (cases "obs!i") (auto split: if_splits)      thus ?thesis using mi by blast
    qed
  qed
qed

lemma qtps_seq_append: "qtps_seq lo up (xs @ ys) = qtps_seq lo up xs \<union> qtps_seq lo up ys"
  by (auto simp: qtps_seq_def)

lemma between_inf_mono: "up = \<infinity> \<Longrightarrow> between lo up a \<Longrightarrow> a \<le> b \<Longrightarrow> between lo up b"
  by (auto simp: between_def split: enat.splits)

text \<open>(B-obs) Obs-refinement only ADDS qualifying timepoints: the split entry's qtps endpoints
  reappear as endpoints of the (ts-narrower, hence still-qualifying) pieces.\<close>
lemma qtps_seq_insert_mono:
  assumes wf:     "wf_obs_seq obs"
    and notlit:   "\<And>t. obs ! (find_index_obs tp compare_tp obs) \<noteq> Literal tp t"
    and tslo:     "fst (to_ts_range (obs ! (find_index_obs tp compare_tp obs))) \<le> ts"
    and tshi:     "enat ts \<le> snd (to_ts_range (obs ! (find_index_obs tp compare_tp obs)))"
  shows "qtps_seq lo up obs \<subseteq> qtps_seq lo up (insert_into_obsseq tp ts obs)"
proof -
  define i where "i \<equiv> find_index_obs tp compare_tp obs"
  from find_index_obs_inside[OF wf] have il: "i < length obs" and ins: "inside_tp tp (obs ! i)"
    by (simp_all add: i_def)
  have notlit': "\<And>t. obs ! i \<noteq> Literal tp t" using notlit by (simp add: i_def)
  have tslo': "fst (to_ts_range (obs ! i)) \<le> ts" using tslo by (simp add: i_def)
  have tshi': "enat ts \<le> snd (to_ts_range (obs ! i))" using tshi by (simp add: i_def)
  have insI: "obs_start (obs!i) \<le> tp" "is_Inf (obs!i) \<or> tp \<le> obs_end (obs!i)"
    using ins[unfolded inside_tp_iff] by auto
  have dropeq: "drop (Suc i) obs = (if Suc i = length obs then [] else rev (take (length obs - i - 1) (rev obs)))"
    using il by (cases "Suc i = length obs") (auto simp: rev_take)
  have obs_dec: "obs = take i obs @ (obs!i) # drop (Suc i) obs" using il by (simp add: id_take_nth_drop)
  show ?thesis
  proof (cases "tp = 0")
    case False
    have tp1: "1 \<le> tp" using False by simp
    define E where "E \<equiv> (case obs ! i of
        Literal tp' ts' \<Rightarrow> (if tp'< tp then [Literal tp' ts', Literal tp ts] else [Literal tp ts, Literal tp' ts'])
      | Interval tp' ts' tp'' ts'' \<Rightarrow> (if tp'=tp then if tp'=tp'' then [Literal tp ts] else [Literal tp ts, Interval (tp+1) ts tp'' ts'']
                                     else if tp''=tp+1 then [Interval tp' ts' (tp-1) ts, Literal tp ts, Interval (tp+1) ts tp'' ts'']
                                     else if tp''=tp then [Interval tp' ts' (tp-1) ts , Literal tp ts]
                                     else [Interval tp' ts' (tp-1) ts, Literal tp ts, Interval (tp+1) ts tp'' ts''])
      | InfInterval tp' ts' \<Rightarrow> (if tp'=tp then [Literal tp ts, InfInterval (tp+1) ts] else [Interval tp' ts' (tp-1) ts, Literal tp ts, InfInterval (tp+1) ts]))"
    have idef2: "find_index_helper tp 0 compare_tp obs = i" by (simp add: i_def)
    have ins_eq: "insert_into_obsseq tp ts obs = take i obs @ E @ drop (Suc i) obs"
      using False by (simp add: insert_into_obsseq_def Let_def idef2 dropeq E_def)
    have core: "qtps lo up (obs!i) \<subseteq> qtps_seq lo up E"
      using notlit' insI tslo' tshi' tp1
      unfolding E_def by (cases "obs!i") (auto split: if_splits simp: qtps_seq_Cons intro: between_mid between_inf_mono)
    have A: "qtps_seq lo up obs = qtps_seq lo up (take i obs) \<union> qtps lo up (obs!i) \<union> qtps_seq lo up (drop (Suc i) obs)"
      by (subst arg_cong[where f="qtps_seq lo up", OF obs_dec]) (simp add: qtps_seq_append qtps_seq_Cons sup_assoc)
    have B: "qtps_seq lo up (insert_into_obsseq tp ts obs) = qtps_seq lo up (take i obs) \<union> qtps_seq lo up E \<union> qtps_seq lo up (drop (Suc i) obs)"
      by (subst ins_eq) (simp add: qtps_seq_append sup_assoc)
    show ?thesis using A B core by auto
  next
    case True
    have srt: "obs_sorted obs" and wfo: "list_all wf_obs obs"
      and contig: "\<forall>k. Suc k < length obs \<longrightarrow> obs_end (obs!k)+1 = obs_start (obs!Suc k)"
      and ne0: "obs \<noteq> []" and st0: "obs_start (hd obs) = 0"
      using wf by (auto simp: wf_obs_seq_def)
    have i0: "i = 0"
    proof (rule ccontr)
      assume "i \<noteq> 0"
      hence i1: "Suc 0 \<le> i" by simp
      have len2: "Suc 0 < length obs" using i1 il by linarith
      have c0: "obs_end (obs!0)+1 = obs_start (obs!Suc 0)" using contig[rule_format, of 0] len2 by simp
      have s0: "obs_start (obs!0) = 0" using st0 ne0 by (simp add: hd_conv_nth)
      have wf0: "wf_obs (obs!0)" using wfo ne0 by (simp add: list_all_length)
      have m: "obs_start (obs!Suc 0) \<le> obs_start (obs!i)" using obs_start_mono[OF srt wfo i1 il] .
      have "obs_start (obs!i) \<le> 0" using insI(1) True by simp
      thus False using c0 s0 m obs_start_le_end[OF wf0] by linarith
    qed
    define E0 where "E0 \<equiv> (case obs ! i of
        Literal tp' ts' \<Rightarrow> [Literal tp' ts']
      | Interval tp' ts' tp'' ts'' \<Rightarrow> (if tp'' = 0 then [Literal 0 ts] else [Literal 0 ts, Interval (Suc 0) ts tp'' ts''])
      | InfInterval tp' ts' \<Rightarrow> [Literal 0 ts, InfInterval (Suc 0) ts])"
    have e0: "(if 1 < length obs then tl obs else []) = drop (Suc i) obs"
      using i0 by (cases obs) auto
    have ins_eq: "insert_into_obsseq tp ts obs = take i obs @ E0 @ drop (Suc i) obs"
      using True i0 e0 by (cases "obs ! i") (auto simp: insert_into_obsseq_def Let_def E0_def)
    have core: "qtps lo up (obs!i) \<subseteq> qtps_seq lo up E0"
      using notlit' insI tslo' tshi' True
      unfolding E0_def by (cases "obs!i") (auto split: if_splits simp: qtps_seq_Cons intro: between_mid between_inf_mono)
    have A: "qtps_seq lo up obs = qtps_seq lo up (take i obs) \<union> qtps lo up (obs!i) \<union> qtps_seq lo up (drop (Suc i) obs)"
      by (subst arg_cong[where f="qtps_seq lo up", OF obs_dec]) (simp add: qtps_seq_append qtps_seq_Cons sup_assoc)
    have B: "qtps_seq lo up (insert_into_obsseq tp ts obs) = qtps_seq lo up (take i obs) \<union> qtps_seq lo up E0 \<union> qtps_seq lo up (drop (Suc i) obs)"
      by (subst ins_eq) (simp add: qtps_seq_append sup_assoc)
    show ?thesis using A B core by auto
  qed
qed


end