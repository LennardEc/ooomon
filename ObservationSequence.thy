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

definition associated_time_points :: "enat \<Rightarrow> enat \<Rightarrow> obs_seq \<Rightarrow> (nat \<times> nat) option" where
  "associated_time_points low up obs = find_assoc_tps_inner low up obs None"

fun qtps :: "enat \<Rightarrow> enat \<Rightarrow> obs \<Rightarrow> nat set" where
  "qtps low up (Literal tp ts)               = (if between low up ts then {tp} else {})"
| "qtps low up (Interval l_tp l_ts u_tp u_ts) = (if between low up l_ts \<and> between low up u_ts then {l_tp, u_tp} else {})"
| "qtps low up (InfInterval tp ts)           = (if between low up ts \<and> up = \<infinity> then {tp} else {})"

definition "qtps_seq low up obs = (\<Union>ob \<in> set obs. qtps low up ob)"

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
    by (metis (lifting) assms(3) find_Some_iff inside_tp.simps)
       (metis assms(3) find_Some_iff2 nth_mem)
  from find_Some_iff have c2: "inside_tp j2 ob2" "ob2 \<in> set obs"
    by (metis (lifting) assms(4) find_Some_iff inside_tp.simps)
       (metis assms(4) find_Some_iff2 in_set_conv_nth)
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



definition "wf_obs_seq obs \<equiv>
   obs \<noteq> [] \<and> obs_sorted obs \<and> list_all wf_obs obs \<and>
   obs_start (hd obs) = 0 \<and>
   (\<forall>k. Suc k < length obs \<longrightarrow> obs_end (obs ! k) + 1 = obs_start (obs ! (Suc k))) \<and>
   is_Inf (last obs) \<and> (\<forall>e \<in> set (butlast obs). \<not> is_Inf e)"


fun accset :: "(nat \<times> nat) option \<Rightarrow> nat set" where
  "accset None = {}"
| "accset (Some (l, u)) = {l, u}"


lemma inside_tp_iff: "inside_tp j e = (obs_start e \<le> j \<and> (is_Inf e \<or> j \<le> obs_end e))"
  by (cases e) auto

lemma wf_obs_seq_covers:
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

lemma to_ts_mono_idx: 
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

lemma cover_idx_mono: 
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

lemma approximate_ts_mono_wf:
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

lemma obs_lt_alt:
  "obs_lt o1 o2 = (obs_end o1 < obs_start o2 \<and> snd (to_ts_range o1) \<le> enat (fst (to_ts_range o2)))"
  by (cases o1; cases o2) (auto simp: obs_lt_def)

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
    by (auto; (metis One_nat_def Suc_pred hd_conv_nth length_greater_0_conv
        linorder_neqE_nat not_less_zero nth_Cons'
      | use hd_conv_nth in fastforce))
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

end
